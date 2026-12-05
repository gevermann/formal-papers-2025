module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Marques Alves, Kangming Chen, Ellen H.
   Fukuda, "An inertial iteratively regularized extragradient method for bilevel variational
   inequality problems", arXiv:2507.16640 (v1), https://arxiv.org/abs/2507.16640. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_16640.MonotoneRegimes
public import Papers.arxiv_2507_16640.StrongConstantReg

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Best Nash Equilibrium Selection and Joint Main-Theorem Complexity Instantiations

This module formalizes the planar two-player zero-sum game Nash equilibrium selection problem from
the numerical experiments section and instantiates every ergodic iteration-complexity regime of
`IneIREG` with non-zero inertia on this concrete non-degenerate domain:

1. **Zero-sum game, Nash-to-VI equivalence, and weak sharpness**: bilinear payoffs
   `example1Payoff1`, `example1Payoff2` on `example1Box = [11, 60] × [10, 50]`, equivalence with
   `VIP(example1LowerOp, example1Box)`, non-singleton lower-level solution segment
   `Q = [11, 60] × {10}`, unique bilevel solution `example1Opt = !₂[11, 10]` minimizing
   `(1 / 2) * ‖x‖ ^ 2` over `Q`, `IsBilevelVIP`, `1`-strong monotonicity of `example1UpperOp`,
   positive box diameter, and `(11 / 10)`-weak sharpness of order `1`.
2. **Joint main-theorem instantiations with non-zero inertia**: concrete instantiations on
   `example1Box` of diminishing regularization with online adaptive inertia
   (`diminishingReg_optimality`, `diminishingReg_feasibility`,
   `diminishingReg_lowerBound_of_weaklySharp`), tuned constant regularization with strictly
   positive shifted summable inertia (`constantReg_optimality`, `constantReg_feasibility`,
   `constantReg_lowerBound_of_weaklySharp`, `constantReg_eps_complexity`,
   `constantReg_eps_lowerBound_of_weaklySharp`), and strongly monotone constant regularization
   with strictly positive damped inertia (`ineIregStrong_optimality_rate_of_constantReg`,
   `ineIregStrong_feasibility_rate_of_constantReg`,
   `ineIregStrong_optimality_and_feasibility_complexity_of_constantReg`,
   `ineIregStrong_weakSharp_lower_bound_complexity_of_constantReg`, plus unconditional existence
   of an iteration `k ≥ 1` satisfying the implicit logarithmic complexity threshold).

## Main declarations

- `example1Payoff1`, `example1Payoff2`, `example1Payoff1_add_example1Payoff2`, `example1Box`,
  `example1Init`, `example1Opt`, `example1LowerOp`, `example1UpperOp`,
  `example1_nash_iff_isVariationalInequalitySol`, `mem_lowerLevelSolSet_example1_iff`,
  `nontrivial_lowerLevelSolSet_example1`, `isBilevelVISol_example1_iff`,
  `example1Opt_unique_minimizer_half_norm_sq`, `example1_isBilevelVIP`,
  `example1_stronglyMonotone`, `example1Box_isBounded`, `example1Box_diam_pos`,
  `example1_isWeaklySharp`.
- `example1DimEta`, `example1AdaptiveAlpha`, `example1_diminishingReg_optimality`,
  `example1_diminishingReg_feasibility`, `example1_diminishingReg_lowerBound_of_weaklySharp`,
  `example1D0`, `example1ConstEta`, `example1ShiftedAlpha`, `example1_constantReg_optimality`,
  `example1_constantReg_feasibility`, `example1_constantReg_lowerBound_of_weaklySharp`,
  `example1_constantReg_eps_complexity`, `example1_constantReg_eps_lowerBound_of_weaklySharp`,
  `example1StrongAlpha`, `example1_strong_optimality_rate`, `example1_strong_feasibility_rate`,
  `example1_strong_optimality_and_feasibility_complexity`,
  `example1_strong_weakSharp_lowerBound_complexity`, `example1_exists_strong_eps_complexity_iter`.

## Source correspondence

Anchored to `Bilevel2025.tex` (`arXiv:2507.16640v1`):

- `\label{sec:ne}`, `\label{eq:game01}`, `\label{fig: example1}`: `example1Payoff1`,
  `example1Payoff2`, `example1Box`, `example1Init`, `example1Opt`, `example1LowerOp`,
  `example1UpperOp`, `example1_nash_iff_isVariationalInequalitySol`,
  `mem_lowerLevelSolSet_example1_iff`, `isBilevelVISol_example1_iff`,
  `example1Opt_unique_minimizer_half_norm_sq`, `example1_isBilevelVIP`, `example1_isWeaklySharp`,
  and the regime instantiations `example1_diminishingReg_*`, `example1_constantReg_*`,
  `example1_strong_*`, `example1_exists_strong_eps_complexity_iter`.
-/

public section

namespace Papers.arxiv_2507_16640

open Set Matrix
open scoped InnerProductSpace RealInnerProductSpace

private theorem inner_fin2 (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply, conj_trivial]; ring

private theorem norm_sq_fin2 (u : EuclideanSpace ℝ (Fin 2)) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-! ### Two-player zero-sum Nash equilibrium selection model -/

section Example1Model

/-- First player's bilinear cost function $f_1(x_1, x_2) = 20 - \frac{1}{10} x_1 x_2 + x_1$. -/
noncomputable def example1Payoff1 (x₁ x₂ : ℝ) : ℝ := 20 - (1 / 10) * x₁ * x₂ + x₁

@[simp, grind =] theorem example1Payoff1_apply (x₁ x₂ : ℝ) :
    example1Payoff1 x₁ x₂ = 20 - (1 / 10) * x₁ * x₂ + x₁ := by rfl

/-- Second player's bilinear cost function $f_2(x_1, x_2) = -20 + \frac{1}{10} x_1 x_2 - x_1$. -/
noncomputable def example1Payoff2 (x₁ x₂ : ℝ) : ℝ := -20 + (1 / 10) * x₁ * x₂ - x₁

@[simp, grind =] theorem example1Payoff2_apply (x₁ x₂ : ℝ) :
    example1Payoff2 x₁ x₂ = -20 + (1 / 10) * x₁ * x₂ - x₁ := by rfl

/-- Zero-sum identity $f_1(x_1, x_2) + f_2(x_1, x_2) = 0$ on $\mathbb{R}^2$. -/
theorem example1Payoff1_add_example1Payoff2 (x₁ x₂ : ℝ) :
    example1Payoff1 x₁ x₂ + example1Payoff2 x₁ x₂ = 0 := by
  simp only [example1Payoff1_apply, example1Payoff2_apply]; ring

/-- Compact rectangular strategy box $X = [11, 60] \times [10, 50] \subseteq \mathbb{R}^2$. -/
def example1Box : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc 11 60 ∧ x 1 ∈ Set.Icc 10 50}

/-- Explicit set-builder formula for `example1Box`. -/
theorem example1Box_def :
    example1Box = {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc 11 60 ∧ x 1 ∈ Set.Icc 10 50} :=
  by rfl

@[simp, grind =] theorem mem_example1Box_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ example1Box ↔ x 0 ∈ Set.Icc 11 60 ∧ x 1 ∈ Set.Icc 10 50 := Iff.rfl

/-- Initial feasible point $x_0 = (40, 40)^\top \in [11, 60] \times [10, 50]$. -/
noncomputable def example1Init : EuclideanSpace ℝ (Fin 2) := !₂[40, 40]

/-- Explicit coordinate formula for `example1Init`. -/
theorem example1Init_def : example1Init = !₂[40, 40] := by rfl

@[simp, grind =] theorem example1Init_zero : example1Init 0 = 40 := by rfl
@[simp, grind =] theorem example1Init_one : example1Init 1 = 40 := by rfl

/-- The initial iterate `example1Init` belongs to `example1Box`. -/
theorem example1Init_mem_example1Box : example1Init ∈ example1Box := by
  rw [mem_example1Box_iff, example1Init_zero, example1Init_one]; norm_num

/-- Minimum-norm Nash equilibrium $x^* = (11, 10)^\top \in [11, 60] \times [10, 50]$. -/
noncomputable def example1Opt : EuclideanSpace ℝ (Fin 2) := !₂[11, 10]

/-- Explicit coordinate formula for `example1Opt`. -/
theorem example1Opt_def : example1Opt = !₂[11, 10] := by rfl

@[simp, grind =] theorem example1Opt_zero : example1Opt 0 = 11 := by rfl
@[simp, grind =] theorem example1Opt_one : example1Opt 1 = 10 := by rfl

/-- The optimal point `example1Opt` belongs to `example1Box`. -/
theorem example1Opt_mem_example1Box : example1Opt ∈ example1Box := by
  rw [mem_example1Box_iff, example1Opt_zero, example1Opt_one]; norm_num

/-- Pseudo-gradient operator $F(x) = (1 - \frac{1}{10} x_2,\; \frac{1}{10} x_1)^\top$ of the
two-player zero-sum game on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def example1LowerOp (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[1 - (1 / 10) * x 1, (1 / 10) * x 0]

/-- Explicit formula for `example1LowerOp`. -/
theorem example1LowerOp_def (x : EuclideanSpace ℝ (Fin 2)) :
    example1LowerOp x = !₂[1 - (1 / 10) * x 1, (1 / 10) * x 0] := by rfl

@[simp, grind =] theorem example1LowerOp_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    example1LowerOp x 0 = 1 - (1 / 10) * x 1 := by rfl

@[simp, grind =] theorem example1LowerOp_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    example1LowerOp x 1 = (1 / 10) * x 0 := by rfl

/-- Skew-affine matrix representation $F(x) = A x + b$ of `example1LowerOp`. -/
theorem example1LowerOp_eq_affine (x : EuclideanSpace ℝ (Fin 2)) :
    example1LowerOp x =
      WithLp.toLp 2 (Matrix.of ![![0, -(1 / 10 : ℝ)], ![1 / 10, 0]] *ᵥ x.ofLp + ![1, 0]) := by
  ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, example1LowerOp_apply_zero, example1LowerOp_apply_one,
      Pi.add_apply, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, of_apply, cons_val_zero,
      cons_val_one] <;> ring

/-- Upper-level identity operator $H(x) = x$ on `EuclideanSpace ℝ (Fin 2)`. -/
def example1UpperOp (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := x

@[simp, grind =]
theorem example1UpperOp_apply (x : EuclideanSpace ℝ (Fin 2)) : example1UpperOp x = x := by rfl

/-- Equivalence between Nash equilibrium profiles of `(example1Payoff1, example1Payoff2)` on
`[11, 60] × [10, 50]` and solutions of `VIP(example1LowerOp, example1Box)`. -/
theorem example1_nash_iff_isVariationalInequalitySol (x : EuclideanSpace ℝ (Fin 2)) :
    (x 0 ∈ Set.Icc 11 60 ∧ x 1 ∈ Set.Icc 10 50 ∧
      (∀ y₁ ∈ Set.Icc 11 60, example1Payoff1 (x 0) (x 1) ≤ example1Payoff1 y₁ (x 1)) ∧
      (∀ y₂ ∈ Set.Icc 10 50, example1Payoff2 (x 0) (x 1) ≤ example1Payoff2 (x 0) y₂)) ↔
      GameTheory.IsVariationalInequalitySol example1Box example1LowerOp x := by
  rw [GameTheory.isVariationalInequalitySol_iff, mem_example1Box_iff]; constructor
  · rintro ⟨hx0, hx1, h1, h2⟩; refine ⟨⟨hx0, hx1⟩, fun y hy ↦ ?_⟩
    have hp1 := h1 (y 0) hy.1; have hp2 := h2 (y 1) hy.2
    simp only [example1Payoff1_apply, example1Payoff2_apply] at hp1 hp2
    rw [inner_fin2]
    simp only [example1LowerOp_apply_zero, example1LowerOp_apply_one, PiLp.sub_apply]; nlinarith
  · rintro ⟨⟨hx0, hx1⟩, hvi⟩; refine ⟨hx0, hx1, fun y₁ hy₁ ↦ ?_, fun y₂ hy₂ ↦ ?_⟩
    · have h := hvi !₂[y₁, x 1] (mem_example1Box_iff.mpr ⟨hy₁, hx1⟩); rw [inner_fin2] at h
      simp only [example1LowerOp_apply_zero, example1LowerOp_apply_one, PiLp.sub_apply,
        cons_val_zero, cons_val_one, sub_self, mul_zero, add_zero] at h
      simp only [example1Payoff1_apply]; nlinarith
    · have h := hvi !₂[x 0, y₂] (mem_example1Box_iff.mpr ⟨hx0, hy₂⟩); rw [inner_fin2] at h
      simp only [example1LowerOp_apply_zero, example1LowerOp_apply_one, PiLp.sub_apply,
        cons_val_zero, cons_val_one, sub_self, mul_zero, zero_add] at h
      simp only [example1Payoff2_apply]; nlinarith

/-- Exact characterization of the lower-level solution set $Q = [11, 60] \times \{10\}$. -/
theorem mem_lowerLevelSolSet_example1_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ lowerLevelSolSet example1Box example1LowerOp ↔ x 0 ∈ Set.Icc 11 60 ∧ x 1 = 10 := by
  rw [mem_lowerLevelSolSet_iff, GameTheory.isVariationalInequalitySol_iff, mem_example1Box_iff]
  constructor
  · rintro ⟨⟨hx0, hx1⟩, hvi⟩
    have h := hvi !₂[x 0, 10] (mem_example1Box_iff.mpr ⟨hx0, by norm_num⟩); rw [inner_fin2] at h
    simp only [example1LowerOp_apply_zero, example1LowerOp_apply_one, PiLp.sub_apply,
      cons_val_zero, cons_val_one, sub_self, mul_zero, zero_add] at h
    exact ⟨hx0, by nlinarith [hx0.1, hx1.1]⟩
  · rintro ⟨hx0, hx1⟩; refine ⟨⟨hx0, by rw [hx1]; norm_num⟩, fun y hy ↦ ?_⟩; rw [inner_fin2]
    simp only [example1LowerOp_apply_zero, example1LowerOp_apply_one, PiLp.sub_apply, hx1]
    nlinarith [hx0.1, hy.2.1]

/-- The point `example1Opt = !₂[11, 10]` belongs to the lower-level solution set. -/
theorem example1Opt_mem_lowerLevelSolSet :
    example1Opt ∈ lowerLevelSolSet example1Box example1LowerOp := by
  rw [mem_lowerLevelSolSet_example1_iff, example1Opt_zero, example1Opt_one]; norm_num

/-- The right endpoint `!₂[60, 10]` also belongs to the lower-level solution set. -/
theorem example1RightEndpoint_mem_lowerLevelSolSet :
    (!₂[(60 : ℝ), 10] : EuclideanSpace ℝ (Fin 2)) ∈
      lowerLevelSolSet example1Box example1LowerOp := by
  rw [mem_lowerLevelSolSet_example1_iff]; norm_num

/-- `lowerLevelSolSet example1Box example1LowerOp` contains at least two distinct equilibria. -/
theorem nontrivial_lowerLevelSolSet_example1 :
    (lowerLevelSolSet example1Box example1LowerOp).Nontrivial := by
  refine ⟨example1Opt, example1Opt_mem_lowerLevelSolSet, !₂[60, 10],
    example1RightEndpoint_mem_lowerLevelSolSet, fun h ↦ ?_⟩
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  norm_num [example1Opt_zero] at h0

/-- Unique solvability: `IsBilevelVISol example1Box example1LowerOp example1UpperOp x ↔
x = example1Opt`. -/
theorem isBilevelVISol_example1_iff (x : EuclideanSpace ℝ (Fin 2)) :
    IsBilevelVISol example1Box example1LowerOp example1UpperOp x ↔ x = example1Opt := by
  rw [isBilevelVISol_iff, GameTheory.isVariationalInequalitySol_iff]; constructor
  · rintro ⟨hxQ, hvi⟩; rw [mem_lowerLevelSolSet_example1_iff] at hxQ
    have h := hvi example1Opt example1Opt_mem_lowerLevelSolSet; rw [inner_fin2] at h
    simp only [example1UpperOp_apply, PiLp.sub_apply, example1Opt_zero, example1Opt_one, hxQ.2,
      sub_self, mul_zero, add_zero] at h
    ext i; fin_cases i
    · simpa only [Fin.zero_eta, example1Opt_zero] using (by nlinarith [hxQ.1.1] : x 0 = 11)
    · simpa only [Fin.mk_one, example1Opt_one] using hxQ.2
  · rintro rfl; refine ⟨example1Opt_mem_lowerLevelSolSet, fun y hy ↦ ?_⟩
    rw [mem_lowerLevelSolSet_example1_iff] at hy; rw [inner_fin2]
    simp only [example1UpperOp_apply, PiLp.sub_apply, example1Opt_zero, example1Opt_one, hy.2]
    nlinarith [hy.1.1]

/-- `example1Opt` uniquely minimizes $\frac{1}{2} \|x\|^2$ over `lowerLevelSolSet`. -/
theorem example1Opt_unique_minimizer_half_norm_sq (x : EuclideanSpace ℝ (Fin 2)) :
    (x ∈ lowerLevelSolSet example1Box example1LowerOp ∧
      ∀ y ∈ lowerLevelSolSet example1Box example1LowerOp,
        (1 / 2 : ℝ) * ‖x‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖y‖ ^ 2) ↔ x = example1Opt := by
  constructor
  · rintro ⟨hxQ, hmin⟩; have hle := hmin example1Opt example1Opt_mem_lowerLevelSolSet
    rw [mem_lowerLevelSolSet_example1_iff] at hxQ
    rw [norm_sq_fin2, norm_sq_fin2, example1Opt_zero, example1Opt_one, hxQ.2] at hle
    ext i; fin_cases i
    · simpa only [Fin.zero_eta, example1Opt_zero] using (by nlinarith [hxQ.1.1] : x 0 = 11)
    · simpa only [Fin.mk_one, example1Opt_one] using hxQ.2
  · rintro rfl; refine ⟨example1Opt_mem_lowerLevelSolSet, fun y hy ↦ ?_⟩
    rw [mem_lowerLevelSolSet_example1_iff] at hy
    rw [norm_sq_fin2, norm_sq_fin2, example1Opt_zero, example1Opt_one, hy.2]; nlinarith [hy.1.1]

/-- Closedness of the strategy box `example1Box`. -/
theorem example1Box_isClosed : IsClosed example1Box :=
  (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 0)).inter
    (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 1))

/-- Convexity of the strategy box `example1Box`. -/
theorem example1Box_convex : Convex ℝ example1Box := fun _ hx _ hy _ _ ha hb hab ↦
  mem_example1Box_iff.mpr ⟨(convex_Icc 11 60) hx.1 hy.1 ha hb hab,
    (convex_Icc 10 50) hx.2 hy.2 ha hb hab⟩

/-- Metric boundedness of `example1Box`. -/
theorem example1Box_isBounded : Bornology.IsBounded example1Box := by
  rw [isBounded_iff_forall_norm_le]; refine ⟨100, fun x hx ↦ ?_⟩; rw [mem_example1Box_iff] at hx
  have hsq : ‖x‖ ^ 2 ≤ 100 ^ 2 := by rw [norm_sq_fin2]; nlinarith [hx.1.1, hx.1.2, hx.2.1, hx.2.2]
  nlinarith [norm_nonneg x]

/-- Strict positivity `0 < Metric.diam example1Box` of the diameter of `example1Box`. -/
theorem example1Box_diam_pos : 0 < Metric.diam example1Box := by
  have hne : example1Opt ≠ example1Init := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num [example1Opt_zero, example1Init_zero] at h0
  exact (dist_pos.mpr hne).trans_le (Metric.dist_le_diam_of_mem example1Box_isBounded
    example1Opt_mem_example1Box example1Init_mem_example1Box)

/-- Global `1`-strong monotonicity of `example1UpperOp` on `Set.univ`. -/
theorem example1_stronglyMonotone :
    GameTheory.IsStronglyMonotoneOperatorOn Set.univ 1 example1UpperOp := by
  rw [GameTheory.isStronglyMonotoneOperatorOn_iff]
  intro x _ y _; simp only [example1UpperOp_apply, real_inner_self_eq_norm_sq, one_mul, le_rfl]

/-- Verification of all standing bilevel VIP hypotheses `IsBilevelVIP` for the planar game. -/
theorem example1_isBilevelVIP :
    IsBilevelVIP example1Box Set.univ Set.univ Set.univ example1LowerOp example1UpperOp
      (1 / 10) 1 := by
  rw [isBilevelVIP_iff]
  refine ⟨by norm_num, by norm_num, ?_,
    (example1_stronglyMonotone.isStrictlyMonotoneOperatorOn one_pos).isMonotoneOperatorOn, ?_,
    fun _ _ _ _ ↦ by simp only [example1UpperOp_apply, one_mul, le_rfl],
    ⟨example1Init, example1Init_mem_example1Box⟩, example1Box_isClosed, example1Box_convex,
    Set.univ_nonempty, isClosed_univ, convex_univ, Set.subset_univ _, by simp,
    ⟨example1Opt, example1Opt_mem_lowerLevelSolSet⟩⟩
  · rw [GameTheory.isMonotoneOperatorOn_iff]; intro u _ v _; rw [inner_fin2]
    simp only [PiLp.sub_apply, example1LowerOp_apply_zero, example1LowerOp_apply_one]; linarith
  · intro u _ v _; refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, norm_sq_fin2, norm_sq_fin2]
    simp only [PiLp.sub_apply, example1LowerOp_apply_zero, example1LowerOp_apply_one]; linarith

/-- Weak sharpness of order $M = 1$ with modulus $\sigma = 11 / 10$ for `example1Box`. -/
theorem example1_isWeaklySharp :
    IsWeaklySharpVISolSet example1LowerOp example1Box
      (lowerLevelSolSet example1Box example1LowerOp) (11 / 10) 1 := by
  rw [isWeaklySharpVISolSet_iff]; refine ⟨by norm_num, le_rfl, fun x hx y hy ↦ ?_⟩
  rw [Real.rpow_one]
  have hx' := (mem_lowerLevelSolSet_example1_iff x).mp hx; have hy' := mem_example1Box_iff.mp hy
  let z : EuclideanSpace ℝ (Fin 2) := !₂[y 0, 10]
  have hzQ : z ∈ lowerLevelSolSet example1Box example1LowerOp :=
    (mem_lowerLevelSolSet_example1_iff z).mpr ⟨hy'.1, rfl⟩
  have hdist_le : dist y z ≤ y 1 - 10 := by
    rw [dist_eq_norm]; refine le_of_sq_le_sq ?_ (by linarith [hy'.2.1]); rw [norm_sq_fin2]
    simp only [z, PiLp.sub_apply, cons_val_zero, cons_val_one, sub_self]; linarith
  have hinf : Metric.infDist y (lowerLevelSolSet example1Box example1LowerOp) ≤ y 1 - 10 :=
    (Metric.infDist_le_dist_of_mem hzQ).trans hdist_le
  rw [inner_fin2]
  simp only [example1LowerOp_apply_zero, example1LowerOp_apply_one, PiLp.sub_apply, hx'.2]
  nlinarith [hx'.1.1, hy'.2.1]

end Example1Model

/-! ### Concrete end-to-end instantiations of all complexity regimes -/

section Example1Instantiations

/-- Diminishing regularization sequence $\eta_k = \frac{1}{10} (k + 1)^{-1 / 2}$ for the planar
game benchmark. -/
noncomputable def example1DimEta : ℕ → ℝ := diminishingReg (1 / 10) (1 / 2)

/-- Explicit formula for `example1DimEta`. -/
theorem example1DimEta_def : example1DimEta = diminishingReg (1 / 10) (1 / 2) := by rfl

/-- Online adaptive inertial sequence with initial weight $\alpha_0 = 1 / 2$, $m = 1$,
$\rho = 10^{-4}$, and $\theta = 1 / 10$ for the planar game benchmark. -/
noncomputable def example1AdaptiveAlpha : ℕ → ℝ :=
  ineIregAdaptiveAlpha example1Box Set.univ example1LowerOp example1UpperOp (fun _ ↦ 1)
    example1DimEta example1Init (1 / 2) 1 (1 / 10000) (1 / 10)

/-- Explicit formula for `example1AdaptiveAlpha`. -/
theorem example1AdaptiveAlpha_def :
    example1AdaptiveAlpha =
      ineIregAdaptiveAlpha example1Box Set.univ example1LowerOp example1UpperOp (fun _ ↦ 1)
        example1DimEta example1Init (1 / 2) 1 (1 / 10000) (1 / 10) := by rfl

/-- Non-zero initial inertia $\alpha_0 = 1 / 2$ of `example1AdaptiveAlpha`. -/
@[simp] theorem example1AdaptiveAlpha_zero : example1AdaptiveAlpha 0 = 1 / 2 :=
  ineIregAdaptiveAlpha_zero _ _ _ _ _ _ _ _ _ _ _

/-- Verification of `IsDiminishingReg` for `example1DimEta`. -/
theorem example1_isDiminishingReg : IsDiminishingReg example1DimEta (1 / 10) (1 / 2) :=
  isDiminishingReg_iff.mpr ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun _ ↦ rfl⟩

/-- Verification of `IsMonotoneStepsize` with unit stepsize $\lambda_k = 1$ under
`example1DimEta`. -/
theorem example1_diminishingReg_stepsize :
    IsMonotoneStepsize (1 / 10) 1 (fun _ ↦ 1) example1DimEta 1 1 := by
  rw [isMonotoneStepsize_iff, ineIregLipConst_apply, show example1DimEta 0 = 1 / 10 from
    diminishingReg_zero (1 / 10) (1 / 2)]
  exact ⟨one_pos, le_rfl, by norm_num, fun _ ↦ ⟨le_rfl, le_rfl⟩⟩

private theorem example1AdaptiveAlpha_props :
    (∀ k, 0 ≤ example1AdaptiveAlpha k) ∧ example1AdaptiveAlpha 0 ∈ Set.Icc 0 1 ∧
      Antitone (fun k ↦ example1AdaptiveAlpha k / example1DimEta k) ∧
      Summable (fun k ↦ ineIregDelta example1Box Set.univ example1LowerOp example1UpperOp
        example1AdaptiveAlpha (fun _ ↦ 1) example1DimEta example1Init k / example1DimEta k) :=
  ineIregAdaptiveAlpha_schedule_props example1_isDiminishingReg.eta_pos
    example1_isDiminishingReg.eta_antitone (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩

/-- Instantiation of `diminishingReg_optimality` with non-zero adaptive inertia for $k \ge 1$. -/
theorem example1_diminishingReg_optimality {k : ℕ} (hk : 1 ≤ k) :
    let ybar := ineIregErgodicY example1Box Set.univ example1LowerOp example1UpperOp
      example1AdaptiveAlpha (fun _ ↦ 1) example1DimEta example1Init k;
    let Q := lowerLevelSolSet example1Box example1LowerOp;
    -opNormSup example1UpperOp Q * Metric.infDist ybar Q ≤ dualGap example1UpperOp Q ybar ∧
      dualGap example1UpperOp Q ybar ≤
        1 / (k : ℝ) ^ (1 - (1 / 2 : ℝ)) *
            (Metric.diam example1Box ^ 2 / ((2 : ℝ) ^ (1 - (1 / 2 : ℝ)) * 1 * (1 / 10))) +
          1 / (k : ℝ) * ((∑' j, ineIregDelta example1Box Set.univ example1LowerOp example1UpperOp
            example1AdaptiveAlpha (fun _ ↦ 1) example1DimEta example1Init j /
              example1DimEta j) / (2 * 1)) := by
  obtain ⟨hα_nn, hα0, hαη, hsum⟩ := example1AdaptiveAlpha_props
  exact diminishingReg_optimality example1_isBilevelVIP example1Box_isBounded
    example1Init_mem_example1Box example1_isDiminishingReg hα_nn hα0 hαη
    example1_diminishingReg_stepsize hsum hk

/-- Instantiation of `diminishingReg_feasibility` with non-zero adaptive inertia for $k \ge 1$. -/
theorem example1_diminishingReg_feasibility {k : ℕ} (hk : 1 ≤ k) :
    let ybar := ineIregErgodicY example1Box Set.univ example1LowerOp example1UpperOp
      example1AdaptiveAlpha (fun _ ↦ 1) example1DimEta example1Init k;
    0 ≤ dualGap example1LowerOp example1Box ybar ∧
      dualGap example1LowerOp example1Box ybar ≤
        1 / (k : ℝ) * (Metric.diam example1Box ^ 2 / (2 * 1)) +
          1 / (k : ℝ) * ((∑' j, ineIregDelta example1Box Set.univ example1LowerOp example1UpperOp
            example1AdaptiveAlpha (fun _ ↦ 1) example1DimEta example1Init j /
              example1DimEta j) / (2 * 1)) +
          1 / (k : ℝ) ^ (1 / 2 : ℝ) * ((1 / 10) * 1 * opNormSup example1UpperOp example1Box *
            Metric.diam example1Box / ((1 - (1 / 2 : ℝ)) * 1)) := by
  obtain ⟨hα_nn, hα0, hαη, hsum⟩ := example1AdaptiveAlpha_props
  exact diminishingReg_feasibility example1_isBilevelVIP example1Box_isBounded
    example1Init_mem_example1Box example1_isDiminishingReg hα_nn hα0 hαη
    example1_diminishingReg_stepsize hsum hk

/-- Instantiation of `diminishingReg_lowerBound_of_weaklySharp` with $\sigma = 11 / 10$, $M = 1$,
and non-zero adaptive inertia for $k \ge 1$. -/
theorem example1_diminishingReg_lowerBound_of_weaklySharp {k : ℕ} (hk : 1 ≤ k) :
    let ybar := ineIregErgodicY example1Box Set.univ example1LowerOp example1UpperOp
      example1AdaptiveAlpha (fun _ ↦ 1) example1DimEta example1Init k;
    let Q := lowerLevelSolSet example1Box example1LowerOp;
    -(opNormSup example1UpperOp Q / (11 / 10 : ℝ) ^ (1 / (1 : ℝ))) *
        (1 / (k : ℝ) * (Metric.diam example1Box ^ 2 / (2 * 1)) +
          1 / (k : ℝ) * ((∑' j, ineIregDelta example1Box Set.univ example1LowerOp example1UpperOp
            example1AdaptiveAlpha (fun _ ↦ 1) example1DimEta example1Init j /
              example1DimEta j) / (2 * 1)) +
          1 / (k : ℝ) ^ (1 / 2 : ℝ) * ((1 / 10) * 1 * opNormSup example1UpperOp example1Box *
            Metric.diam example1Box / ((1 - (1 / 2 : ℝ)) * 1))) ^ (1 / (1 : ℝ)) ≤
      dualGap example1UpperOp Q ybar := by
  obtain ⟨hα_nn, hα0, hαη, hsum⟩ := example1AdaptiveAlpha_props
  exact diminishingReg_lowerBound_of_weaklySharp example1_isBilevelVIP example1Box_isBounded
    example1Init_mem_example1Box example1_isDiminishingReg hα_nn hα0 hαη
    example1_diminishingReg_stepsize hsum example1_isWeaklySharp hk

/-- Diameter-norm scaling constant $\mathcal{D}_0(\varepsilon) =
\max(\sup_{x \in X} \|H(x)\| \cdot \mathrm{diam}(X),\; \varepsilon + 1)$. -/
noncomputable def example1D0 (ε : ℝ) : ℝ :=
  max (opNormSup example1UpperOp example1Box * Metric.diam example1Box) (ε + 1)

@[simp, grind =] theorem example1D0_apply (ε : ℝ) :
    example1D0 ε =
      max (opNormSup example1UpperOp example1Box * Metric.diam example1Box) (ε + 1) := by rfl

/-- Tuned constant regularization $\eta_k = \varepsilon / (2 \mathcal{D}_0(\varepsilon))$. -/
noncomputable def example1ConstEta (ε : ℝ) : ℕ → ℝ := fun _ ↦ ε / (2 * example1D0 ε)

@[simp, grind =] theorem example1ConstEta_apply (ε : ℝ) (k : ℕ) :
    example1ConstEta ε k = ε / (2 * example1D0 ε) := by rfl

/-- Shifted geometric inertial schedule $\alpha = \mathrm{ineIregShiftedAlpha}(k \mapsto
2^{-(k+1)}, 1)$ with $\alpha_0 = \alpha_1 = 1 / 2$. -/
noncomputable def example1ShiftedAlpha : ℕ → ℝ :=
  ineIregShiftedAlpha (fun k ↦ (1 / 2 : ℝ) ^ (k + 1)) 1

/-- Explicit formula for `example1ShiftedAlpha`. -/
theorem example1ShiftedAlpha_def :
    example1ShiftedAlpha = ineIregShiftedAlpha (fun k ↦ (1 / 2 : ℝ) ^ (k + 1)) 1 := by rfl

/-- Every inertial weight in `example1ShiftedAlpha` is strictly positive. -/
theorem example1ShiftedAlpha_pos (k : ℕ) : 0 < example1ShiftedAlpha k := by
  rw [example1ShiftedAlpha_def, ineIregShiftedAlpha_apply]; split_ifs <;> positivity

private theorem example1D0_gt {ε : ℝ} : ε < example1D0 ε :=
  (lt_add_one ε).trans_le (le_max_right _ _)

private theorem example1D0_pos {ε : ℝ} (hε : 0 < ε) : 0 < example1D0 ε := hε.trans example1D0_gt

private theorem example1D0_bound (ε : ℝ) :
    1 * opNormSup example1UpperOp example1Box * Metric.diam example1Box / 1 ≤ example1D0 ε := by
  rw [one_mul, div_one]; exact le_max_left _ (ε + 1)

private theorem example1_constEta_bounds {ε : ℝ} (hε : 0 < ε) :
    0 < ε / (2 * example1D0 ε) ∧ ε / (2 * example1D0 ε) < 1 / 2 := by
  have hD0 := example1D0_pos hε
  exact ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr (by linarith [example1D0_gt (ε := ε)])⟩

private theorem example1_isConstantReg {ε : ℝ} (hε : 0 < ε) :
    IsConstantReg (example1ConstEta ε) (ε / (2 * example1D0 ε)) :=
  isConstantReg_iff.mpr ⟨(example1_constEta_bounds hε).1, fun _ ↦ rfl⟩

private theorem example1_constReg_stepsize {ε : ℝ} (hε : 0 < ε) :
    IsMonotoneStepsize (1 / 10) 1 (fun _ ↦ 1) (example1ConstEta ε) 1 1 := by
  obtain ⟨hη_pos, hη_lt⟩ := example1_constEta_bounds hε
  rw [isMonotoneStepsize_iff, ineIregLipConst_apply, example1ConstEta_apply]
  have hL : 0 < (1 / 10 : ℝ) + ε / (2 * example1D0 ε) * 1 := by positivity
  exact ⟨one_pos, le_rfl, (le_div_iff₀ hL).mpr (by linarith), fun _ ↦ ⟨le_rfl, le_rfl⟩⟩

private theorem example1ShiftedAlpha_props {ε : ℝ} (hε : 0 < ε) :
    (∀ k, 0 ≤ example1ShiftedAlpha k) ∧ example1ShiftedAlpha 0 ∈ Set.Icc 0 1 ∧
      Antitone example1ShiftedAlpha ∧
      Summable (ineIregDelta example1Box Set.univ example1LowerOp example1UpperOp
        example1ShiftedAlpha (fun _ ↦ 1) (example1ConstEta ε) example1Init) := by
  have hconst := example1_isConstantReg hε
  have hξ_anti : Antitone (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) := fun _ _ hij ↦
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.add_le_add_right hij 1)
  have hξ_mem : ∀ k : ℕ, (1 / 2 : ℝ) ^ (k + 1) ∈ Set.Icc 0 1 := fun _ ↦
    ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  have hξ_sum : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) :=
    ((summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left
      (1 / 2 : ℝ)).congr fun k ↦ (pow_succ' (1 / 2 : ℝ) k).symm
  obtain ⟨hnn, h0, hdiv_anti, hsum, -⟩ :=
    ineIregShiftedAlpha_schedule_props (X := example1Box) (Ω := Set.univ) (F := example1LowerOp)
      (H := example1UpperOp) (lam := fun _ ↦ 1) (m := 1) (example1_constEta_bounds hε).1
      (fun _ ↦ rfl) hξ_anti hξ_mem hξ_sum example1Box_isClosed example1Box_convex
      example1Box_isBounded example1Init_mem_example1Box
  exact ⟨hnn, h0, (hconst.antitone_div_iff example1ShiftedAlpha).mp hdiv_anti, hsum⟩

/-- Instantiation of `constantReg_optimality` with shifted summable inertia for $k \ge 1$. -/
theorem example1_constantReg_optimality {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : 1 ≤ k) :
    let ybar := ineIregErgodicY example1Box Set.univ example1LowerOp example1UpperOp
      example1ShiftedAlpha (fun _ ↦ 1) (example1ConstEta ε) example1Init k;
    let Q := lowerLevelSolSet example1Box example1LowerOp;
    -opNormSup example1UpperOp Q * Metric.infDist ybar Q ≤ dualGap example1UpperOp Q ybar ∧
      dualGap example1UpperOp Q ybar ≤
        1 / (k : ℝ) * ((Metric.diam example1Box ^ 2 +
          ∑' j, ineIregDelta example1Box Set.univ example1LowerOp example1UpperOp
            example1ShiftedAlpha (fun _ ↦ 1) (example1ConstEta ε) example1Init j) /
          (2 * 1 * (ε / (2 * example1D0 ε)))) := by
  obtain ⟨hnn, h0, hanti, hsum⟩ := example1ShiftedAlpha_props hε
  exact constantReg_optimality example1_isBilevelVIP example1Box_isBounded
    example1Init_mem_example1Box (example1_isConstantReg hε) hnn h0 hanti
    (example1_constReg_stepsize hε) hsum hk

/-- Instantiation of `constantReg_feasibility` with shifted summable inertia for $k \ge 1$. -/
theorem example1_constantReg_feasibility {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : 1 ≤ k) :
    let ybar := ineIregErgodicY example1Box Set.univ example1LowerOp example1UpperOp
      example1ShiftedAlpha (fun _ ↦ 1) (example1ConstEta ε) example1Init k;
    0 ≤ dualGap example1LowerOp example1Box ybar ∧
      dualGap example1LowerOp example1Box ybar ≤
        1 / (k : ℝ) * ((Metric.diam example1Box ^ 2 +
          ∑' j, ineIregDelta example1Box Set.univ example1LowerOp example1UpperOp
            example1ShiftedAlpha (fun _ ↦ 1) (example1ConstEta ε) example1Init j) / (2 * 1)) +
          (ε / (2 * example1D0 ε)) *
            (1 * opNormSup example1UpperOp example1Box * Metric.diam example1Box / 1) := by
  obtain ⟨hnn, h0, hanti, hsum⟩ := example1ShiftedAlpha_props hε
  exact constantReg_feasibility example1_isBilevelVIP example1Box_isBounded
    example1Init_mem_example1Box (example1_isConstantReg hε) hnn h0 hanti
    (example1_constReg_stepsize hε) hsum hk

/-- Instantiation of `constantReg_lowerBound_of_weaklySharp` with $\sigma = 11 / 10$, $M = 1$, and
shifted summable inertia for $\varepsilon > 0$ and $k \ge 1$. -/
theorem example1_constantReg_lowerBound_of_weaklySharp {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : 1 ≤ k) :
    let ybar := ineIregErgodicY example1Box Set.univ example1LowerOp example1UpperOp
      example1ShiftedAlpha (fun _ ↦ 1) (example1ConstEta ε) example1Init k;
    let Q := lowerLevelSolSet example1Box example1LowerOp;
    -(opNormSup example1UpperOp Q / (11 / 10 : ℝ) ^ (1 / (1 : ℝ))) *
        (1 / (k : ℝ) * ((Metric.diam example1Box ^ 2 +
          ∑' j, ineIregDelta example1Box Set.univ example1LowerOp example1UpperOp
            example1ShiftedAlpha (fun _ ↦ 1) (example1ConstEta ε) example1Init j) / (2 * 1)) +
          (ε / (2 * example1D0 ε)) *
            (1 * opNormSup example1UpperOp example1Box * Metric.diam example1Box / 1)) ^
          (1 / (1 : ℝ)) ≤
      dualGap example1UpperOp Q ybar := by
  obtain ⟨hnn, h0, hanti, hsum⟩ := example1ShiftedAlpha_props hε
  exact constantReg_lowerBound_of_weaklySharp example1_isBilevelVIP example1Box_isBounded
    example1Init_mem_example1Box (example1_isConstantReg hε) hnn h0 hanti
    (example1_constReg_stepsize hε) hsum example1_isWeaklySharp hk

/-- Instantiation of `constantReg_eps_complexity` with shifted summable inertia ($\varepsilon >
0$). -/
theorem example1_constantReg_eps_complexity {ε : ℝ} (hε : 0 < ε) {k : ℕ}
    (hk : max
      ⌈1 / ε ^ 2 * (example1D0 ε * (Metric.diam example1Box ^ 2 +
        ∑' j, ineIregDelta example1Box Set.univ example1LowerOp example1UpperOp
          example1ShiftedAlpha (fun _ ↦ 1) (example1ConstEta ε) example1Init j) / 1)⌉
      ⌈1 / ε * ((Metric.diam example1Box ^ 2 +
        ∑' j, ineIregDelta example1Box Set.univ example1LowerOp example1UpperOp
          example1ShiftedAlpha (fun _ ↦ 1) (example1ConstEta ε) example1Init j) / 1)⌉ ≤
        (k : ℤ)) :
    let ybar := ineIregErgodicY example1Box Set.univ example1LowerOp example1UpperOp
      example1ShiftedAlpha (fun _ ↦ 1) (example1ConstEta ε) example1Init k;
    let Q := lowerLevelSolSet example1Box example1LowerOp;
    -opNormSup example1UpperOp Q * Metric.infDist ybar Q ≤ dualGap example1UpperOp Q ybar ∧
      dualGap example1UpperOp Q ybar ≤ ε ∧
      0 ≤ dualGap example1LowerOp example1Box ybar ∧
      dualGap example1LowerOp example1Box ybar ≤ ε := by
  obtain ⟨hnn, h0, hanti, hsum⟩ := example1ShiftedAlpha_props hε
  exact constantReg_eps_complexity example1_isBilevelVIP example1Box_isBounded
    example1Init_mem_example1Box (example1_isConstantReg hε) hnn h0 hanti
    (example1_constReg_stepsize hε) hsum hε (example1D0_pos hε) (example1D0_bound ε) rfl
    (one_le_of_ceil_max_le_of_diam_pos example1Box_diam_pos hε one_pos hnn hk) hk

/-- Instantiation of `constantReg_eps_lowerBound_of_weaklySharp` with $\sigma = 11 / 10$, $M = 1$,
and shifted summable inertia for $\varepsilon > 0$. -/
theorem example1_constantReg_eps_lowerBound_of_weaklySharp {ε : ℝ} (hε : 0 < ε) {k : ℕ}
    (hk : max
      ⌈1 / ε ^ 2 * (example1D0 ε * (Metric.diam example1Box ^ 2 +
        ∑' j, ineIregDelta example1Box Set.univ example1LowerOp example1UpperOp
          example1ShiftedAlpha (fun _ ↦ 1) (example1ConstEta ε) example1Init j) / 1)⌉
      ⌈1 / ε * ((Metric.diam example1Box ^ 2 +
        ∑' j, ineIregDelta example1Box Set.univ example1LowerOp example1UpperOp
          example1ShiftedAlpha (fun _ ↦ 1) (example1ConstEta ε) example1Init j) / 1)⌉ ≤
        (k : ℤ)) :
    let ybar := ineIregErgodicY example1Box Set.univ example1LowerOp example1UpperOp
      example1ShiftedAlpha (fun _ ↦ 1) (example1ConstEta ε) example1Init k;
    let Q := lowerLevelSolSet example1Box example1LowerOp;
    -(opNormSup example1UpperOp Q / (11 / 10 : ℝ) ^ (1 / (1 : ℝ))) * ε ^ (1 / (1 : ℝ)) ≤
      dualGap example1UpperOp Q ybar := by
  obtain ⟨hnn, h0, hanti, hsum⟩ := example1ShiftedAlpha_props hε
  exact constantReg_eps_lowerBound_of_weaklySharp example1_isBilevelVIP example1Box_isBounded
    example1Init_mem_example1Box (example1_isConstantReg hε) hnn h0 hanti
    (example1_constReg_stepsize hε) hsum example1_isWeaklySharp hε (example1D0_pos hε)
    (example1D0_bound ε) rfl
    (one_le_of_ceil_max_le_of_diam_pos example1Box_diam_pos hε one_pos hnn hk) hk

/-- Boundary damped inertial sequence `ineIregMaxAlpha` initialized at $\alpha_0 = 1 / 2$. -/
noncomputable def example1StrongAlpha (ε : ℝ) : ℕ → ℝ :=
  ineIregMaxAlpha (1 / 10) 1 1 (fun _ ↦ 1) (example1ConstEta ε) (1 / 2)

/-- Explicit formula for `example1StrongAlpha`. -/
theorem example1StrongAlpha_def (ε : ℝ) :
    example1StrongAlpha ε =
      ineIregMaxAlpha (1 / 10) 1 1 (fun _ ↦ 1) (example1ConstEta ε) (1 / 2) := by rfl

/-- Verification of `IsStrongConstantReg` on the planar game benchmark for $\varepsilon > 0$ with
unit stepsize $\lambda_k = 1$. -/
theorem example1_isStrongConstantReg {ε : ℝ} (hε : 0 < ε) :
    IsStrongConstantReg (1 / 10) 1 (fun _ ↦ 1) (example1ConstEta ε) 1 1
      (ε / (2 * example1D0 ε)) := by
  obtain ⟨hη_pos, hη_lt⟩ := example1_constEta_bounds hε
  have hL : 0 < (1 / 10 : ℝ) + ε / (2 * example1D0 ε) * 1 := by positivity
  rw [isStrongConstantReg_iff]
  exact ⟨hη_pos, fun _ ↦ rfl, one_pos, le_rfl, (lt_div_iff₀ hL).mpr (by linarith),
    fun _ ↦ ⟨le_rfl, le_rfl⟩⟩

/-- Verification of `IsStrongMonotoneSchedule` for `example1StrongAlpha ε` ($\varepsilon > 0$). -/
theorem example1_isStrongMonotoneSchedule {ε : ℝ} (hε : 0 < ε) :
    IsStrongMonotoneSchedule (1 / 10) 1 1 (example1StrongAlpha ε) (fun _ ↦ 1)
      (example1ConstEta ε) := by
  have hreg := example1_isStrongConstantReg hε
  exact isStrongMonotoneSchedule_ineIregMaxAlpha (by norm_num) one_pos one_pos hreg.eta_pos
    hreg.lam_pos_and_lt ⟨by norm_num, by norm_num⟩

/-- Strict positivity $0 < \alpha_k$ at every iteration $k \ge 0$ for `example1StrongAlpha ε`. -/
theorem example1StrongAlpha_pos {ε : ℝ} (hε : 0 < ε) (k : ℕ) : 0 < example1StrongAlpha ε k := by
  have hreg := example1_isStrongConstantReg hε; rw [example1StrongAlpha_def]
  induction k with
  | zero => rw [ineIregMaxAlpha_zero]; norm_num
  | succ k ih =>
    rw [ineIregMaxAlpha_succ]
    exact mul_pos (one_sub_ineIregBeta_pos (by norm_num) one_pos one_pos (hreg.eta_pos k)
      (hreg.lam_pos_and_lt k).1 (hreg.lam_pos_and_lt k).2) ih

/-- Instantiation of `ineIregStrong_optimality_rate_of_constantReg` with strictly positive damped
inertia on the planar game benchmark for $\varepsilon > 0$ and $k \ge 1$. -/
theorem example1_strong_optimality_rate {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : 1 ≤ k) :
    let ybar := ineIregStrongErgodicY example1Box Set.univ example1LowerOp example1UpperOp
      (1 / 10) 1 1 (example1StrongAlpha ε) (fun _ ↦ 1) (example1ConstEta ε) example1Init k;
    let Q := lowerLevelSolSet example1Box example1LowerOp;
    let ηConst := ε / (2 * example1D0 ε);
    -opNormSup example1UpperOp Q * Metric.infDist ybar Q ≤ dualGap example1UpperOp Q ybar ∧
      dualGap example1UpperOp Q ybar ≤
        ((k : ℝ) + 1) * (1 - ineIregConstBeta (1 / 10) 1 1 1 1 ηConst) ^ k *
          (Metric.diam example1Box ^ 2 / (1 * ηConst)) :=
  ineIregStrong_optimality_rate_of_constantReg example1_isBilevelVIP example1Box_isBounded
    example1Init_mem_example1Box one_pos example1_stronglyMonotone
    (example1_isStrongMonotoneSchedule hε) (example1_isStrongConstantReg hε) hk

/-- Instantiation of `ineIregStrong_feasibility_rate_of_constantReg` with strictly positive damped
inertia on the planar game benchmark for $\varepsilon > 0$ and $k \ge 1$. -/
theorem example1_strong_feasibility_rate {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : 1 ≤ k) :
    let ybar := ineIregStrongErgodicY example1Box Set.univ example1LowerOp example1UpperOp
      (1 / 10) 1 1 (example1StrongAlpha ε) (fun _ ↦ 1) (example1ConstEta ε) example1Init k;
    let ηConst := ε / (2 * example1D0 ε);
    0 ≤ dualGap example1LowerOp example1Box ybar ∧
      dualGap example1LowerOp example1Box ybar ≤
        ((k : ℝ) + 1) * (1 - ineIregConstBeta (1 / 10) 1 1 1 1 ηConst) ^ k *
            (Metric.diam example1Box ^ 2 / 1) +
          ηConst * (1 * opNormSup example1UpperOp example1Box * Metric.diam example1Box / 1) :=
  ineIregStrong_feasibility_rate_of_constantReg example1_isBilevelVIP example1Box_isBounded
    example1Init_mem_example1Box one_pos example1_stronglyMonotone
    (example1_isStrongMonotoneSchedule hε) (example1_isStrongConstantReg hε) hk

/-- Instantiation of `ineIregStrong_optimality_and_feasibility_complexity_of_constantReg` with
strictly positive damped inertia on the planar game benchmark. -/
theorem example1_strong_optimality_and_feasibility_complexity {ε : ℝ} (hε : 0 < ε) {k : ℕ}
    (hk : 1 ≤ k)
    (hk_bound : ⌈(1 / (1 - 1 ^ 2 * (1 / 10 + ε / (2 * example1D0 ε) * 1) ^ 2) +
        example1D0 ε / (1 * 1 * ε)) *
      Real.log (2 * ((k : ℝ) + 1) * Metric.diam example1Box ^ 2 * example1D0 ε /
        (1 * ε ^ 2))⌉ ≤ (k : ℤ)) :
    let ybar := ineIregStrongErgodicY example1Box Set.univ example1LowerOp example1UpperOp
      (1 / 10) 1 1 (example1StrongAlpha ε) (fun _ ↦ 1) (example1ConstEta ε) example1Init k;
    let Q := lowerLevelSolSet example1Box example1LowerOp;
    -opNormSup example1UpperOp Q * Metric.infDist ybar Q ≤ dualGap example1UpperOp Q ybar ∧
      dualGap example1UpperOp Q ybar ≤ ε ∧
      0 ≤ dualGap example1LowerOp example1Box ybar ∧
      dualGap example1LowerOp example1Box ybar ≤ ε :=
  ineIregStrong_optimality_and_feasibility_complexity_of_constantReg example1_isBilevelVIP
    example1Box_isBounded example1Box_diam_pos example1Init_mem_example1Box one_pos
    example1_stronglyMonotone (example1_isStrongMonotoneSchedule hε)
    (example1_isStrongConstantReg hε) hε (example1D0_pos hε) example1D0_gt (example1D0_bound ε)
    rfl hk hk_bound

/-- Instantiation of `ineIregStrong_weakSharp_lower_bound_complexity_of_constantReg` with
$\sigma = 11 / 10$, $M = 1$, and strictly positive damped inertia on the planar game benchmark. -/
theorem example1_strong_weakSharp_lowerBound_complexity {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : 1 ≤ k)
    (hk_bound : ⌈(1 / (1 - 1 ^ 2 * (1 / 10 + ε / (2 * example1D0 ε) * 1) ^ 2) +
        example1D0 ε / (1 * 1 * ε)) *
      Real.log (2 * ((k : ℝ) + 1) * Metric.diam example1Box ^ 2 * example1D0 ε /
        (1 * ε ^ 2))⌉ ≤ (k : ℤ)) :
    let ybar := ineIregStrongErgodicY example1Box Set.univ example1LowerOp example1UpperOp
      (1 / 10) 1 1 (example1StrongAlpha ε) (fun _ ↦ 1) (example1ConstEta ε) example1Init k;
    let Q := lowerLevelSolSet example1Box example1LowerOp;
    -(opNormSup example1UpperOp Q / (11 / 10 : ℝ) ^ (1 / (1 : ℝ))) * ε ^ (1 / (1 : ℝ)) ≤
      dualGap example1UpperOp Q ybar :=
  ineIregStrong_weakSharp_lower_bound_complexity_of_constantReg example1_isBilevelVIP
    example1Box_isBounded example1Box_diam_pos example1Init_mem_example1Box one_pos
    example1_stronglyMonotone (example1_isStrongMonotoneSchedule hε)
    (example1_isStrongConstantReg hε) hε (example1D0_pos hε) example1D0_gt (example1D0_bound ε)
    rfl example1_isWeaklySharp hk hk_bound

/-- Unconditional threshold satisfiability witness: for every $\varepsilon > 0$, there exists an
iteration index $k \ge 1$ satisfying the implicit logarithmic complexity bound and achieving joint
$\varepsilon$-optimality, $\varepsilon$-feasibility, and the weak-sharpness optimality lower bound
on the planar Nash equilibrium benchmark. -/
theorem example1_exists_strong_eps_complexity_iter {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, 1 ≤ k ∧
      let ybar := ineIregStrongErgodicY example1Box Set.univ example1LowerOp example1UpperOp
        (1 / 10) 1 1 (example1StrongAlpha ε) (fun _ ↦ 1) (example1ConstEta ε) example1Init k;
      let Q := lowerLevelSolSet example1Box example1LowerOp;
      dualGap example1UpperOp Q ybar ≤ ε ∧
      0 ≤ dualGap example1LowerOp example1Box ybar ∧
      dualGap example1LowerOp example1Box ybar ≤ ε ∧
      -(opNormSup example1UpperOp Q / (11 / 10 : ℝ)) * ε ≤ dualGap example1UpperOp Q ybar := by
  obtain ⟨hη_pos, hη_lt⟩ := example1_constEta_bounds hε
  have hD0_pos := example1D0_pos hε; have hdiam_pos := example1Box_diam_pos
  set A : ℝ := 1 / (1 - 1 ^ 2 * (1 / 10 + ε / (2 * example1D0 ε) * 1) ^ 2) +
    example1D0 ε / (1 * 1 * ε)
  set B : ℝ := 2 * Metric.diam example1Box ^ 2 * example1D0 ε / (1 * ε ^ 2)
  have h1_sub : 0 < 1 - 1 ^ 2 * (1 / 10 + ε / (2 * example1D0 ε) * 1) ^ 2 := by nlinarith
  have hA : 0 < A := by positivity
  have hB : 0 < B := by positivity
  let k : ℕ := max 1 ⌈2 * A * Real.log (2 * A * B) + 1⌉₊
  have hk1 : 1 ≤ k := le_max_left 1 _
  have hk_ge : 2 * A * Real.log (2 * A * B) + 1 ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
  have hk_bound : ⌈A * Real.log (2 * ((k : ℝ) + 1) * Metric.diam example1Box ^ 2 * example1D0 ε /
      (1 * ε ^ 2))⌉ ≤ (k : ℤ) := by
    have harg_eq : 2 * ((k : ℝ) + 1) * Metric.diam example1Box ^ 2 * example1D0 ε / (1 * ε ^ 2) =
        (2 * A * B) * (((k : ℝ) + 1) / (2 * A)) := by dsimp only [B]; field_simp [hA.ne', hε.ne']
    have hlog_le : Real.log ((2 * A * B) * (((k : ℝ) + 1) / (2 * A))) ≤
        Real.log (2 * A * B) + ((k : ℝ) + 1) / (2 * A) - 1 := by
      rw [Real.log_mul (by positivity) (by positivity)]
      linarith [Real.log_le_sub_one_of_pos (show 0 < ((k : ℝ) + 1) / (2 * A) by positivity)]
    have hmul : A * Real.log ((2 * A * B) * (((k : ℝ) + 1) / (2 * A))) ≤ (k : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hlog_le hA.le
      have hexp : A * (Real.log (2 * A * B) + ((k : ℝ) + 1) / (2 * A) - 1) =
          A * Real.log (2 * A * B) + ((k : ℝ) + 1) / 2 - A := by field_simp [hA.ne']
      linarith
    rw [harg_eq]; exact Int.ceil_le.mpr (by exact_mod_cast hmul)
  obtain ⟨_, hopt, hfeas1, hfeas2⟩ :=
    example1_strong_optimality_and_feasibility_complexity hε hk1 hk_bound
  have hws := example1_strong_weakSharp_lowerBound_complexity hε hk1 hk_bound
  simp only [div_one, Real.rpow_one] at hws
  exact ⟨k, hk1, hopt, hfeas1, hfeas2, hws⟩

end Example1Instantiations

end Papers.arxiv_2507_16640
