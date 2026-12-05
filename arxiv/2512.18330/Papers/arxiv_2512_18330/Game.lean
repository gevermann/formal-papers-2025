module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tatiana Tatarenko and Lucas Wey Hacker, "Learning Generalized Nash Equilibria in Non-Monotone Games
with Quadratic Costs", arXiv:2512.18330 (v1), https://arxiv.org/abs/2512.18330. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2512_18330/README.md. -/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Generalized Nash Equilibrium Problem and KKT Characterization

This module formalizes the game setup and KKT characterization in Section 2 of Tatiana Tatarenko
and Lucas Wey Hacker, *"Learning Generalized Nash Equilibria in Non-Monotone Games with Quadratic
Costs"* (`arXiv:2512.18330v1`): Euclidean joint action, dual, and primal-dual spaces; smallest
positive singular value spectral lower bounds; quadratic GNE games with individual linear equality
constraints; and the KKT characterization of generalized Nash equilibria.

## Main declarations

- `Papers.arxiv_2512_18330.ActionSpace`, `Papers.arxiv_2512_18330.DualSpace`,
  `Papers.arxiv_2512_18330.PrimalDualSpace`, `Papers.arxiv_2512_18330.playerBlock`,
  `Papers.arxiv_2512_18330.updateBlock`, `Papers.arxiv_2512_18330.dualBlock`,
  `Papers.arxiv_2512_18330.mkPrimalDual`, `Papers.arxiv_2512_18330.primalPart`,
  `Papers.arxiv_2512_18330.dualPart`.
- `Papers.arxiv_2512_18330.smallestPosSingularValue`,
  `Papers.arxiv_2512_18330.norm_sq_transpose_mul_ge_of_mem_range`.
- `Papers.arxiv_2512_18330.QuadraticGNEGame`,
  `Papers.arxiv_2512_18330.QuadraticGNEGame.IsStandingGame`,
  `Papers.arxiv_2512_18330.QuadraticGNEGame.isStandingGame_iff_posSemidef`,
  `Papers.arxiv_2512_18330.QuadraticGNEGame.IsGNE`,
  `Papers.arxiv_2512_18330.QuadraticGNEGame.IsKKT`,
  `Papers.arxiv_2512_18330.QuadraticGNEGame.isGNE_iff_exists_isKKT`,
  `Papers.arxiv_2512_18330.QuadraticGNEGame.lagrangian_add_sub_sub`.

## Source correspondence

Anchored to `main.tex`:

- `\label{assum:standing}`: `Papers.arxiv_2512_18330.QuadraticGNEGame.IsStandingGame`,
  `Papers.arxiv_2512_18330.QuadraticGNEGame.isStandingGame_iff_posSemidef`.
- `\label{def:GNE}`: `Papers.arxiv_2512_18330.QuadraticGNEGame.IsGNE`.
- `\label{assum:exist}`: `Papers.arxiv_2512_18330.QuadraticGNEGame.HasGNE`.
- `\label{prop:1}`, `\eqref{eq:GNE}`: `Papers.arxiv_2512_18330.QuadraticGNEGame.IsKKT`,
  `Papers.arxiv_2512_18330.QuadraticGNEGame.isGNE_iff_exists_isKKT`.
- `\eqref{eq:Lagr}`, `\eqref{eq:Delta1}`:
  `Papers.arxiv_2512_18330.QuadraticGNEGame.lagrangian`,
  `Papers.arxiv_2512_18330.QuadraticGNEGame.lagrangian_add_sub_sub`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix InnerProductSpace
open scoped RealInnerProductSpace BigOperators Gradient Topology

namespace Papers.arxiv_2512_18330

/-! ### Part 1: Euclidean Action, Dual, and Primal-Dual Spaces -/

/-- Joint action space `ℝ^{nd}` of `n` players with `d`-dimensional actions. -/
abbrev ActionSpace (n d : ℕ) : Type := EuclideanSpace ℝ (Fin n × Fin d)

/-- Stacked dual multiplier space `ℝ^{∑_i m_i}` for individual equality constraints. -/
abbrev DualSpace {n : ℕ} (m : Fin n → ℕ) : Type := EuclideanSpace ℝ (Σ i : Fin n, Fin (m i))

/-- Stacked primal-dual space `ℝ^{nd + ∑_i m_i}` combining joint actions and dual multipliers. -/
abbrev PrimalDualSpace (n d : ℕ) (m : Fin n → ℕ) : Type :=
  EuclideanSpace ℝ ((Fin n × Fin d) ⊕ (Σ i : Fin n, Fin (m i)))

/-- Projection `x ↦ x^i ∈ ℝ^d` onto player `i`'s action block. -/
noncomputable def playerBlock {n d : ℕ} (x : ActionSpace n d) (i : Fin n) :
    EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun a ↦ x (i, a)

theorem playerBlock_def {n d : ℕ} (x : ActionSpace n d) (i : Fin n) :
    playerBlock x i = WithLp.toLp 2 fun a ↦ x (i, a) := rfl

@[simp] theorem playerBlock_apply {n d : ℕ} (x : ActionSpace n d) (i : Fin n) (a : Fin d) :
    playerBlock x i a = x (i, a) := rfl
@[simp] theorem playerBlock_zero {n d : ℕ} (i : Fin n) :
    playerBlock (0 : ActionSpace n d) i = 0 := by ext; rfl
@[simp] theorem playerBlock_add {n d : ℕ} (x y : ActionSpace n d) (i : Fin n) :
    playerBlock (x + y) i = playerBlock x i + playerBlock y i := by ext; rfl
@[simp] theorem playerBlock_sub {n d : ℕ} (x y : ActionSpace n d) (i : Fin n) :
    playerBlock (x - y) i = playerBlock x i - playerBlock y i := by ext; rfl
@[simp] theorem playerBlock_neg {n d : ℕ} (x : ActionSpace n d) (i : Fin n) :
    playerBlock (-x) i = -playerBlock x i := by ext; rfl
@[simp] theorem playerBlock_smul {n d : ℕ} (c : ℝ) (x : ActionSpace n d) (i : Fin n) :
    playerBlock (c • x) i = c • playerBlock x i := by ext; rfl

/-- Linear map extracting player `i`'s action block. -/
noncomputable def playerBlockLM (n d : ℕ) (i : Fin n) :
    ActionSpace n d →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
  { toFun := fun x ↦ playerBlock x i, map_add' := fun x y ↦ playerBlock_add x y i
    map_smul' := fun c x ↦ playerBlock_smul c x i }

@[simp] theorem playerBlockLM_apply {n d : ℕ} (i : Fin n) (x : ActionSpace n d) :
    playerBlockLM n d i x = playerBlock x i := rfl

/-- Unilateral block update `(x^{-i}, y)` replacing player `i`'s block by `y`. -/
noncomputable def updateBlock {n d : ℕ} (x : ActionSpace n d) (i : Fin n)
    (y : EuclideanSpace ℝ (Fin d)) : ActionSpace n d :=
  WithLp.toLp 2 fun p ↦ if p.1 = i then y p.2 else x p

theorem updateBlock_def {n d : ℕ} (x : ActionSpace n d) (i : Fin n)
    (y : EuclideanSpace ℝ (Fin d)) :
    updateBlock x i y = WithLp.toLp 2 fun p ↦ if p.1 = i then y p.2 else x p := rfl

@[simp] theorem updateBlock_apply_same {n d : ℕ} (x : ActionSpace n d) (i : Fin n)
    (y : EuclideanSpace ℝ (Fin d)) (a : Fin d) : updateBlock x i y (i, a) = y a := by
  simp [updateBlock]

@[simp] theorem updateBlock_apply_ne {n d : ℕ} (x : ActionSpace n d) {i j : Fin n}
    (y : EuclideanSpace ℝ (Fin d)) (a : Fin d) (h : j ≠ i) :
    updateBlock x i y (j, a) = x (j, a) := by simp [updateBlock, h]

@[simp] theorem updateBlock_playerBlock {n d : ℕ} (x : ActionSpace n d) (i : Fin n) :
    updateBlock x i (playerBlock x i) = x := by
  ext ⟨j, a⟩; by_cases h : j = i <;> [subst h; skip] <;> simp [*]

@[simp] theorem playerBlock_updateBlock_same {n d : ℕ} (x : ActionSpace n d) (i : Fin n)
    (y : EuclideanSpace ℝ (Fin d)) : playerBlock (updateBlock x i y) i = y := by ext; simp

@[simp] theorem playerBlock_updateBlock_ne {n d : ℕ} (x : ActionSpace n d) {i j : Fin n}
    (y : EuclideanSpace ℝ (Fin d)) (h : j ≠ i) :
    playerBlock (updateBlock x i y) j = playerBlock x j := by ext; simp [h]

@[simp] theorem updateBlock_updateBlock_same {n d : ℕ} (x : ActionSpace n d) (i : Fin n)
    (y y' : EuclideanSpace ℝ (Fin d)) :
    updateBlock (updateBlock x i y) i y' = updateBlock x i y' := by
  ext ⟨j, a⟩; by_cases h : j = i <;> [subst h; skip] <;> simp [*]

/-- Embedding `y ↦ (0^{-i}, y)` of player `i`'s action space into the joint action space. -/
noncomputable def embedBlock {n d : ℕ} (i : Fin n) (y : EuclideanSpace ℝ (Fin d)) :
    ActionSpace n d := updateBlock 0 i y

@[simp] theorem embedBlock_apply_same {n d : ℕ} (i : Fin n) (y : EuclideanSpace ℝ (Fin d))
    (a : Fin d) : embedBlock i y (i, a) = y a := by simp [embedBlock]

@[simp] theorem embedBlock_apply_ne {n d : ℕ} {i j : Fin n} (y : EuclideanSpace ℝ (Fin d))
    (a : Fin d) (h : j ≠ i) : embedBlock i y (j, a) = 0 := by simp [embedBlock, h]

theorem updateBlock_eq_add_embedBlock {n d : ℕ} (x : ActionSpace n d) (i : Fin n)
    (y : EuclideanSpace ℝ (Fin d)) :
    updateBlock x i y = x + embedBlock i (y - playerBlock x i) := by
  ext ⟨j, a⟩; by_cases h : j = i <;> [subst h; skip] <;> simp [*]

@[simp] theorem inner_embedBlock_right {n d : ℕ} (x : ActionSpace n d) (i : Fin n)
    (y : EuclideanSpace ℝ (Fin d)) : ⟪x, embedBlock i y⟫_ℝ = ⟪playerBlock x i, y⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro hi; exact absurd (Finset.mem_univ i) hi

@[simp] theorem inner_embedBlock_left {n d : ℕ} (i : Fin n) (y : EuclideanSpace ℝ (Fin d))
    (x : ActionSpace n d) : ⟪embedBlock i y, x⟫_ℝ = ⟪y, playerBlock x i⟫_ℝ := by
  rw [real_inner_comm, inner_embedBlock_right, real_inner_comm]

/-- Projection `λ ↦ λ^i ∈ ℝ^{m_i}` onto player `i`'s dual multiplier block. -/
noncomputable def dualBlock {n : ℕ} {m : Fin n → ℕ} (lam : DualSpace m) (i : Fin n) :
    EuclideanSpace ℝ (Fin (m i)) := WithLp.toLp 2 fun l ↦ lam ⟨i, l⟩

theorem dualBlock_def {n : ℕ} {m : Fin n → ℕ} (lam : DualSpace m) (i : Fin n) :
    dualBlock lam i = WithLp.toLp 2 fun l ↦ lam ⟨i, l⟩ := rfl

@[simp] theorem dualBlock_apply {n : ℕ} {m : Fin n → ℕ} (lam : DualSpace m) (i : Fin n)
    (l : Fin (m i)) : dualBlock lam i l = lam ⟨i, l⟩ := rfl
@[simp] theorem dualBlock_zero {n : ℕ} {m : Fin n → ℕ} (i : Fin n) :
    dualBlock (0 : DualSpace m) i = 0 := by ext; rfl
@[simp] theorem dualBlock_add {n : ℕ} {m : Fin n → ℕ} (lam mu : DualSpace m) (i : Fin n) :
    dualBlock (lam + mu) i = dualBlock lam i + dualBlock mu i := by ext; rfl
@[simp] theorem dualBlock_sub {n : ℕ} {m : Fin n → ℕ} (lam mu : DualSpace m) (i : Fin n) :
    dualBlock (lam - mu) i = dualBlock lam i - dualBlock mu i := by ext; rfl
@[simp] theorem dualBlock_neg {n : ℕ} {m : Fin n → ℕ} (lam : DualSpace m) (i : Fin n) :
    dualBlock (-lam) i = -dualBlock lam i := by ext; rfl
@[simp] theorem dualBlock_smul {n : ℕ} {m : Fin n → ℕ} (c : ℝ) (lam : DualSpace m) (i : Fin n) :
    dualBlock (c • lam) i = c • dualBlock lam i := by ext; rfl

/-- Linear map extracting player `i`'s dual multiplier block. -/
noncomputable def dualBlockLM {n : ℕ} (m : Fin n → ℕ) (i : Fin n) :
    DualSpace m →ₗ[ℝ] EuclideanSpace ℝ (Fin (m i)) :=
  { toFun := fun lam ↦ dualBlock lam i, map_add' := fun lam mu ↦ dualBlock_add lam mu i
    map_smul' := fun c lam ↦ dualBlock_smul c lam i }

@[simp] theorem dualBlockLM_apply {n : ℕ} {m : Fin n → ℕ} (i : Fin n) (lam : DualSpace m) :
    dualBlockLM m i lam = dualBlock lam i := rfl

/-- Assemble a family of dual blocks `i ↦ λ^i ∈ ℝ^{m_i}` into `DualSpace m`. -/
noncomputable def mkDualSpace {n : ℕ} {m : Fin n → ℕ}
    (f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (m i))) : DualSpace m :=
  WithLp.toLp 2 fun q ↦ f q.1 q.2

@[simp] theorem mkDualSpace_apply {n : ℕ} {m : Fin n → ℕ}
    (f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (m i))) (i : Fin n) (l : Fin (m i)) :
    mkDualSpace f ⟨i, l⟩ = f i l := rfl

@[simp] theorem dualBlock_mkDualSpace {n : ℕ} {m : Fin n → ℕ}
    (f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (m i))) (i : Fin n) :
    dualBlock (mkDualSpace f) i = f i := by ext; rfl

/-- Assemble a primal vector `x` and a dual vector `lam` into `z = [x, lam]`. -/
noncomputable def mkPrimalDual {n d : ℕ} {m : Fin n → ℕ}
    (x : ActionSpace n d) (lam : DualSpace m) : PrimalDualSpace n d m :=
  WithLp.toLp 2 (Sum.elim (WithLp.ofLp x) (WithLp.ofLp lam))

theorem mkPrimalDual_def {n d : ℕ} {m : Fin n → ℕ}
    (x : ActionSpace n d) (lam : DualSpace m) :
    mkPrimalDual x lam = WithLp.toLp 2 (Sum.elim (WithLp.ofLp x) (WithLp.ofLp lam)) := rfl

/-- Primal action component `x` of a primal-dual vector `z = [x, lam]`. -/
noncomputable def primalPart {n d : ℕ} {m : Fin n → ℕ} (z : PrimalDualSpace n d m) :
    ActionSpace n d := WithLp.toLp 2 fun p ↦ z (Sum.inl p)

theorem primalPart_def {n d : ℕ} {m : Fin n → ℕ} (z : PrimalDualSpace n d m) :
    primalPart z = WithLp.toLp 2 fun p ↦ z (Sum.inl p) := rfl

/-- Dual multiplier component `lam` of a primal-dual vector `z = [x, lam]`. -/
noncomputable def dualPart {n d : ℕ} {m : Fin n → ℕ} (z : PrimalDualSpace n d m) :
    DualSpace m := WithLp.toLp 2 fun q ↦ z (Sum.inr q)

theorem dualPart_def {n d : ℕ} {m : Fin n → ℕ} (z : PrimalDualSpace n d m) :
    dualPart z = WithLp.toLp 2 fun q ↦ z (Sum.inr q) := rfl

@[simp] theorem mkPrimalDual_inl {n d : ℕ} {m : Fin n → ℕ}
    (x : ActionSpace n d) (lam : DualSpace m) (p : Fin n × Fin d) :
    mkPrimalDual x lam (Sum.inl p) = x p := rfl
@[simp] theorem mkPrimalDual_inr {n d : ℕ} {m : Fin n → ℕ}
    (x : ActionSpace n d) (lam : DualSpace m) (q : Σ i : Fin n, Fin (m i)) :
    mkPrimalDual x lam (Sum.inr q) = lam q := rfl
@[simp] theorem primalPart_apply {n d : ℕ} {m : Fin n → ℕ} (z : PrimalDualSpace n d m)
    (p : Fin n × Fin d) : primalPart z p = z (Sum.inl p) := rfl
@[simp] theorem dualPart_apply {n d : ℕ} {m : Fin n → ℕ} (z : PrimalDualSpace n d m)
    (q : Σ i : Fin n, Fin (m i)) : dualPart z q = z (Sum.inr q) := rfl
@[simp] theorem primalPart_mkPrimalDual {n d : ℕ} {m : Fin n → ℕ}
    (x : ActionSpace n d) (lam : DualSpace m) : primalPart (mkPrimalDual x lam) = x := by ext; rfl
@[simp] theorem dualPart_mkPrimalDual {n d : ℕ} {m : Fin n → ℕ}
    (x : ActionSpace n d) (lam : DualSpace m) : dualPart (mkPrimalDual x lam) = lam := by ext; rfl
@[simp] theorem mkPrimalDual_primalPart_dualPart {n d : ℕ} {m : Fin n → ℕ}
    (z : PrimalDualSpace n d m) : mkPrimalDual (primalPart z) (dualPart z) = z := by
  ext k; cases k <;> rfl

@[simp] theorem primalPart_zero {n d : ℕ} {m : Fin n → ℕ} :
    primalPart (0 : PrimalDualSpace n d m) = 0 := by ext; rfl
@[simp] theorem primalPart_add {n d : ℕ} {m : Fin n → ℕ} (z w : PrimalDualSpace n d m) :
    primalPart (z + w) = primalPart z + primalPart w := by ext; rfl
@[simp] theorem primalPart_sub {n d : ℕ} {m : Fin n → ℕ} (z w : PrimalDualSpace n d m) :
    primalPart (z - w) = primalPart z - primalPart w := by ext; rfl
@[simp] theorem primalPart_neg {n d : ℕ} {m : Fin n → ℕ} (z : PrimalDualSpace n d m) :
    primalPart (-z) = -primalPart z := by ext; rfl
@[simp] theorem primalPart_smul {n d : ℕ} {m : Fin n → ℕ} (c : ℝ) (z : PrimalDualSpace n d m) :
    primalPart (c • z) = c • primalPart z := by ext; rfl

@[simp] theorem dualPart_zero {n d : ℕ} {m : Fin n → ℕ} :
    dualPart (0 : PrimalDualSpace n d m) = 0 := by ext; rfl
@[simp] theorem dualPart_add {n d : ℕ} {m : Fin n → ℕ} (z w : PrimalDualSpace n d m) :
    dualPart (z + w) = dualPart z + dualPart w := by ext; rfl
@[simp] theorem dualPart_sub {n d : ℕ} {m : Fin n → ℕ} (z w : PrimalDualSpace n d m) :
    dualPart (z - w) = dualPart z - dualPart w := by ext; rfl
@[simp] theorem dualPart_neg {n d : ℕ} {m : Fin n → ℕ} (z : PrimalDualSpace n d m) :
    dualPart (-z) = -dualPart z := by ext; rfl
@[simp] theorem dualPart_smul {n d : ℕ} {m : Fin n → ℕ} (c : ℝ) (z : PrimalDualSpace n d m) :
    dualPart (c • z) = c • dualPart z := by ext; rfl

@[simp] theorem mkPrimalDual_zero {n d : ℕ} {m : Fin n → ℕ} :
    mkPrimalDual (0 : ActionSpace n d) (0 : DualSpace m) = 0 := by ext k; cases k <;> rfl
@[simp] theorem mkPrimalDual_add {n d : ℕ} {m : Fin n → ℕ}
    (x₁ x₂ : ActionSpace n d) (lam₁ lam₂ : DualSpace m) :
    mkPrimalDual (x₁ + x₂) (lam₁ + lam₂) = mkPrimalDual x₁ lam₁ + mkPrimalDual x₂ lam₂ := by
  ext k; cases k <;> rfl
@[simp] theorem mkPrimalDual_sub {n d : ℕ} {m : Fin n → ℕ}
    (x₁ x₂ : ActionSpace n d) (lam₁ lam₂ : DualSpace m) :
    mkPrimalDual (x₁ - x₂) (lam₁ - lam₂) = mkPrimalDual x₁ lam₁ - mkPrimalDual x₂ lam₂ := by
  ext k; cases k <;> rfl
@[simp] theorem mkPrimalDual_neg {n d : ℕ} {m : Fin n → ℕ}
    (x : ActionSpace n d) (lam : DualSpace m) :
    mkPrimalDual (-x) (-lam) = -mkPrimalDual x lam := by ext k; cases k <;> rfl
@[simp] theorem mkPrimalDual_smul {n d : ℕ} {m : Fin n → ℕ}
    (c : ℝ) (x : ActionSpace n d) (lam : DualSpace m) :
    mkPrimalDual (c • x) (c • lam) = c • mkPrimalDual x lam := by ext k; cases k <;> rfl

/-- Continuous linear map extracting the primal part of a primal-dual vector. -/
noncomputable def primalPartCLM (n d : ℕ) (m : Fin n → ℕ) :
    PrimalDualSpace n d m →L[ℝ] ActionSpace n d :=
  LinearMap.toContinuousLinearMap
    { toFun := primalPart, map_add' := primalPart_add, map_smul' := primalPart_smul }

@[simp] theorem primalPartCLM_apply {n d : ℕ} {m : Fin n → ℕ} (z : PrimalDualSpace n d m) :
    primalPartCLM n d m z = primalPart z := rfl

/-- Continuous linear map extracting the dual part of a primal-dual vector. -/
noncomputable def dualPartCLM (n d : ℕ) (m : Fin n → ℕ) :
    PrimalDualSpace n d m →L[ℝ] DualSpace m :=
  LinearMap.toContinuousLinearMap
    { toFun := dualPart, map_add' := dualPart_add, map_smul' := dualPart_smul }

@[simp] theorem dualPartCLM_apply {n d : ℕ} {m : Fin n → ℕ} (z : PrimalDualSpace n d m) :
    dualPartCLM n d m z = dualPart z := rfl

/-- Continuity of `primalPart`. -/
theorem continuous_primalPart {n d : ℕ} {m : Fin n → ℕ} :
    Continuous (primalPart : PrimalDualSpace n d m → ActionSpace n d) :=
  (primalPartCLM n d m).continuous

/-- Continuity of `dualPart`. -/
theorem continuous_dualPart {n d : ℕ} {m : Fin n → ℕ} :
    Continuous (dualPart : PrimalDualSpace n d m → DualSpace m) :=
  (dualPartCLM n d m).continuous

/-- Continuity of `mkPrimalDual` on `ActionSpace n d × DualSpace m`. -/
theorem continuous_mkPrimalDual {n d : ℕ} {m : Fin n → ℕ} :
    Continuous (fun p : ActionSpace n d × DualSpace m ↦ mkPrimalDual p.1 p.2) := by
  let L : ActionSpace n d × DualSpace m →ₗ[ℝ] PrimalDualSpace n d m :=
    { toFun := fun p ↦ mkPrimalDual p.1 p.2
      map_add' := fun p q ↦ mkPrimalDual_add p.1 q.1 p.2 q.2
      map_smul' := fun c p ↦ mkPrimalDual_smul c p.1 p.2 }
  exact L.continuous_of_finiteDimensional

@[simp] theorem inner_mkPrimalDual {n d : ℕ} {m : Fin n → ℕ}
    (x₁ x₂ : ActionSpace n d) (lam₁ lam₂ : DualSpace m) :
    ⟪mkPrimalDual x₁ lam₁, mkPrimalDual x₂ lam₂⟫_ℝ = ⟪x₁, x₂⟫_ℝ + ⟪lam₁, lam₂⟫_ℝ := by
  simp [PiLp.inner_apply, Fintype.sum_sum_type]

@[simp] theorem norm_sq_mkPrimalDual {n d : ℕ} {m : Fin n → ℕ}
    (x : ActionSpace n d) (lam : DualSpace m) :
    ‖mkPrimalDual x lam‖ ^ 2 = ‖x‖ ^ 2 + ‖lam‖ ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]

/-- Squared Euclidean norm on `ActionSpace n d` decomposes into player blocks. -/
theorem norm_sq_actionSpace_eq_sum_playerBlock {n d : ℕ} (x : ActionSpace n d) :
    ‖x‖ ^ 2 = ∑ i : Fin n, ‖playerBlock x i‖ ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]

/-- Inner product on `ActionSpace n d` decomposes into player blocks. -/
theorem inner_actionSpace_eq_sum_playerBlock {n d : ℕ} (x y : ActionSpace n d) :
    ⟪x, y⟫_ℝ = ∑ i : Fin n, ⟪playerBlock x i, playerBlock y i⟫_ℝ := by
  simp [PiLp.inner_apply, Fintype.sum_prod_type]

/-- Squared Euclidean norm on `DualSpace m` decomposes into dual player blocks. -/
theorem norm_sq_dualSpace_eq_sum_dualBlock {n : ℕ} {m : Fin n → ℕ} (lam : DualSpace m) :
    ‖lam‖ ^ 2 = ∑ i : Fin n, ‖dualBlock lam i‖ ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fintype.sum_sigma]

/-- Inner product on `DualSpace m` decomposes into dual player blocks. -/
theorem inner_dualSpace_eq_sum_dualBlock {n : ℕ} {m : Fin n → ℕ} (lam mu : DualSpace m) :
    ⟪lam, mu⟫_ℝ = ∑ i : Fin n, ⟪dualBlock lam i, dualBlock mu i⟫_ℝ := by
  simp [PiLp.inner_apply, Fintype.sum_sigma]

/-! ### Part 2: Euclidean Matrix Calculus and Smallest Positive Singular Value -/

private theorem inner_toEuclideanLin_transpose {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (M : Matrix α β ℝ) (x : EuclideanSpace ℝ β)
    (y : EuclideanSpace ℝ α) : ⟪M.toEuclideanLin x, y⟫_ℝ = ⟪x, Mᵀ.toEuclideanLin y⟫_ℝ := by
  have hct : Mᵀ = Mᴴ := by ext; simp
  rw [hct, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  exact (LinearMap.adjoint_inner_right M.toEuclideanLin x y).symm

private theorem inner_toEuclideanLin_right {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (M : Matrix α β ℝ) (y : EuclideanSpace ℝ α)
    (x : EuclideanSpace ℝ β) : ⟪y, M.toEuclideanLin x⟫_ℝ = ⟪Mᵀ.toEuclideanLin y, x⟫_ℝ := by
  rw [real_inner_comm, inner_toEuclideanLin_transpose, real_inner_comm]

private theorem inner_toEuclideanLin_symm {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} (hM : M.IsSymm) (x y : EuclideanSpace ℝ α) :
    ⟪M.toEuclideanLin x, y⟫_ℝ = ⟪x, M.toEuclideanLin y⟫_ℝ := by
  rw [inner_toEuclideanLin_transpose, hM.eq]

private theorem hasGradientAt_of_quadratic_remainder {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {g x : E} {C : ℝ}
    (hrem : ∀ h : E, |f (x + h) - f x - ⟪g, h⟫_ℝ| ≤ C * ‖h‖ ^ 2) : HasGradientAt f g x := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero]
  have h1 : (fun h : E ↦ f (x + h) - f x - ⟪g, h⟫_ℝ) =O[𝓝 0] (fun h : E ↦ ‖h‖ ^ 2) :=
    Asymptotics.IsBigO.of_bound C <| Filter.Eventually.of_forall fun h ↦ by
      simpa [Real.norm_eq_abs, sq_abs] using hrem h
  exact h1.trans_isLittleO (Asymptotics.isLittleO_norm_pow_id one_lt_two)

private theorem quad_bound_of_continuousLinearMap {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (T : E →L[ℝ] E) (h : E) : |⟪h, T h⟫_ℝ| ≤ ‖T‖ * ‖h‖ ^ 2 := by
  calc
    |⟪h, T h⟫_ℝ| ≤ ‖h‖ * ‖T h‖ := abs_real_inner_le_norm h (T h)
    _ ≤ ‖h‖ * (‖T‖ * ‖h‖) := mul_le_mul_of_nonneg_left (T.le_opNorm h) (norm_nonneg h)
    _ = ‖T‖ * ‖h‖ ^ 2 := by ring

/-- Smallest positive singular value `σ_min^+(M)` of a real matrix `M`, defined as the `(r - 1)`-th
singular value of `M.toEuclideanLin` when `r = rank(M) > 0`, and `0` when `M = 0`. -/
noncomputable def smallestPosSingularValue {α β : Type*} [Fintype α]
    [Fintype β] [DecidableEq β] (M : Matrix α β ℝ) : ℝ :=
  let T := M.toEuclideanLin
  let r := Module.finrank ℝ (LinearMap.range T)
  if r = 0 then 0 else T.singularValues (r - 1)

theorem smallestPosSingularValue_def {α β : Type*} [Fintype α]
    [Fintype β] [DecidableEq β] (M : Matrix α β ℝ) :
    smallestPosSingularValue M =
      if Module.finrank ℝ (LinearMap.range M.toEuclideanLin) = 0 then 0
      else M.toEuclideanLin.singularValues
        (Module.finrank ℝ (LinearMap.range M.toEuclideanLin) - 1) := rfl

/-- Nonnegativity of `smallestPosSingularValue M`. -/
theorem smallestPosSingularValue_nonneg {α β : Type*} [Fintype α]
    [Fintype β] [DecidableEq β] (M : Matrix α β ℝ) : 0 ≤ smallestPosSingularValue M := by
  rw [smallestPosSingularValue_def]; split_ifs
  · exact le_rfl
  · exact M.toEuclideanLin.singularValues_nonneg _

/-- Positivity of `smallestPosSingularValue M` for any nonzero matrix `M ≠ 0`. -/
theorem smallestPosSingularValue_pos_of_ne_zero {α β : Type*} [Fintype α]
    [Fintype β] [DecidableEq β] {M : Matrix α β ℝ} (hM : M ≠ 0) :
    0 < smallestPosSingularValue M := by
  rw [smallestPosSingularValue_def]
  have hT : M.toEuclideanLin ≠ 0 :=
    fun h0 ↦ hM (Matrix.toEuclideanLin.injective (by simpa using h0))
  have hr : Module.finrank ℝ (LinearMap.range M.toEuclideanLin) ≠ 0 := by
    rw [ne_eq, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]; exact hT
  split_ifs with h0
  · exact absurd h0 hr
  · rw [LinearMap.singularValues_pos_iff_lt_finrank_range]
    exact Nat.sub_lt (Nat.pos_of_ne_zero hr) Nat.one_pos

private theorem inner_ge_of_mem_range_of_pos_eigenvalues_ge {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {S : E →ₗ[ℝ] E} (hS : S.IsPositive) {c : ℝ}
    (heig : ∀ i : Fin (Module.finrank ℝ E),
      0 < hS.isSymmetric.eigenvalues rfl i → c ≤ hS.isSymmetric.eigenvalues rfl i)
    {u : E} (hu : u ∈ LinearMap.range S) : c * ‖u‖ ^ 2 ≤ ⟪u, S u⟫_ℝ := by
  obtain ⟨v, rfl⟩ := hu
  set b := hS.isSymmetric.eigenvectorBasis rfl
  set eig := hS.isSymmetric.eigenvalues rfl
  have hnorm : ‖S v‖ ^ 2 = ∑ i, (b.repr (S v) i) ^ 2 := by
    rw [← b.repr.norm_map (S v), EuclideanSpace.real_norm_sq_eq]
  have hinner : ⟪S v, S (S v)⟫_ℝ = ∑ i, (b.repr (S v) i) * (b.repr (S (S v)) i) := by
    rw [← b.repr.inner_map_map (S v) (S (S v)), PiLp.inner_apply]; simp [mul_comm]
  rw [hnorm, hinner, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hrepr1 : b.repr (S v) i = eig i * b.repr v i :=
    hS.isSymmetric.eigenvectorBasis_apply_self_apply rfl v i
  have hrepr2 : b.repr (S (S v)) i = eig i * b.repr (S v) i :=
    hS.isSymmetric.eigenvectorBasis_apply_self_apply rfl (S v) i
  have hnn : 0 ≤ eig i := hS.nonneg_eigenvalues rfl i
  rcases eq_or_lt_of_le hnn with h0 | hpos
  · have hzero : b.repr (S v) i = 0 := by rw [hrepr1, ← h0, zero_mul]
    simp [hzero]
  · rw [hrepr2]
    calc
      c * (b.repr (S v) i) ^ 2 ≤ eig i * (b.repr (S v) i) ^ 2 :=
        mul_le_mul_of_nonneg_right (heig i hpos) (sq_nonneg _)
      _ = b.repr (S v) i * (eig i * b.repr (S v) i) := by ring

/-- Spectral lower bound on `range(M)`: for every `w ∈ range(M.toEuclideanLin)`,
`(σ_min^+(M))^2 ‖w‖^2 ≤ ‖M^T w‖^2`. -/
theorem norm_sq_transpose_mul_ge_of_mem_range {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (M : Matrix α β ℝ) {w : EuclideanSpace ℝ α}
    (hw : w ∈ LinearMap.range M.toEuclideanLin) :
    (smallestPosSingularValue M) ^ 2 * ‖w‖ ^ 2 ≤ ‖Mᵀ.toEuclideanLin w‖ ^ 2 := by
  let T := M.toEuclideanLin
  have hadj : Mᵀ.toEuclideanLin = T.adjoint := by
    have hct : Mᵀ = Mᴴ := by ext; simp
    rw [hct, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  rw [smallestPosSingularValue_def]
  split_ifs with hr
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
    exact sq_nonneg _
  · obtain ⟨x, rfl⟩ := hw
    let S := T.adjoint ∘ₗ T
    have hS_pos : S.IsPositive := T.isPositive_adjoint_comp_self
    let u := (LinearMap.range S).starProjection x
    have hu_mem : u ∈ LinearMap.range S := Submodule.starProjection_apply_mem _ x
    have hTx : T x = T u := by
      have horth : x - u ∈ (LinearMap.range S)ᗮ := Submodule.sub_starProjection_mem_orthogonal x
      have hker : (LinearMap.range S)ᗮ = LinearMap.ker T := by
        rw [LinearMap.orthogonal_range, hS_pos.adjoint_eq, LinearMap.ker_adjoint_comp_self]
      have hsub : T (x - u) = 0 := LinearMap.mem_ker.mp (hker ▸ horth)
      rwa [map_sub, sub_eq_zero] at hsub
    let r := Module.finrank ℝ (LinearMap.range T)
    have hsig_pos : ∀ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ β)),
        0 < hS_pos.isSymmetric.eigenvalues rfl i →
          T.singularValues (r - 1) ^ 2 ≤ hS_pos.isSymmetric.eigenvalues rfl i := by
      intro i hi
      have hsq : T.singularValues i ^ 2 = hS_pos.isSymmetric.eigenvalues rfl i :=
        T.sq_singularValues_fin rfl i
      have hi_lt : (i : ℕ) < r := by
        rw [← T.singularValues_pos_iff_lt_finrank_range]
        by_contra hle; push Not at hle
        rw [le_antisymm hle (T.singularValues_nonneg i)] at hsq; linarith
      rw [← hsq]
      exact (sq_le_sq₀ (T.singularValues_nonneg _) (T.singularValues_nonneg _)).mpr
        (T.singularValues_antitone (Nat.le_sub_one_of_lt hi_lt))
    have hS_bound : T.singularValues (r - 1) ^ 2 * ‖u‖ ^ 2 ≤ ⟪u, S u⟫_ℝ :=
      inner_ge_of_mem_range_of_pos_eigenvalues_ge hS_pos hsig_pos hu_mem
    have hTu_norm : ⟪u, S u⟫_ℝ = ‖T u‖ ^ 2 := by
      change ⟪u, T.adjoint (T u)⟫_ℝ = ‖T u‖ ^ 2
      rw [LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
    have hcs : ‖T u‖ ^ 2 ≤ ‖u‖ * ‖S u‖ := by
      rw [← hTu_norm]; exact (le_abs_self _).trans (abs_real_inner_le_norm u (S u))
    have hTt : ‖Mᵀ.toEuclideanLin (T x)‖ = ‖S u‖ := by
      change ‖Mᵀ.toEuclideanLin (T x)‖ = ‖T.adjoint (T u)‖; rw [hTx, hadj]
    change T.singularValues (r - 1) ^ 2 * ‖T x‖ ^ 2 ≤ ‖Mᵀ.toEuclideanLin (T x)‖ ^ 2
    rw [hTt, hTx]
    by_cases hTu0 : ‖T u‖ = 0
    · simp [hTu0]
    · have hTu_pos : 0 < ‖T u‖ ^ 2 := sq_pos_of_ne_zero hTu0
      have hsq_cs : ‖T u‖ ^ 4 ≤ ‖u‖ ^ 2 * ‖S u‖ ^ 2 := by
        have hmul := mul_self_le_mul_self (sq_nonneg ‖T u‖) hcs
        linarith [show ‖T u‖ ^ 2 * ‖T u‖ ^ 2 = ‖T u‖ ^ 4 by ring,
          show (‖u‖ * ‖S u‖) * (‖u‖ * ‖S u‖) = ‖u‖ ^ 2 * ‖S u‖ ^ 2 by ring]
      have hS_bound' : T.singularValues (r - 1) ^ 2 * ‖u‖ ^ 2 ≤ ‖T u‖ ^ 2 := hTu_norm ▸ hS_bound
      nlinarith [sq_nonneg (T.singularValues (r - 1)), sq_nonneg ‖S u‖]

/-! ### Part 3: Quadratic GNE Game Structure, Convexity, and Gradients -/

/-- An `n`-player game with `d`-dimensional actions, quadratic cost functions
`J_i(x) = (1/2) ⟨x, Q_i x⟩ + ⟨r_i, x⟩ + k_i`, and individual linear equality constraints
`A_i x - b_i = 0` in `ℝ^{m_i}`. -/
@[ext]
structure QuadraticGNEGame (n d : ℕ) (m : Fin n → ℕ) where
  /-- Quadratic cost Hessian matrices `Q_i ∈ ℝ^{nd × nd}` for each player `i`. -/
  Q : Fin n → Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ
  /-- Linear cost vectors `r_i ∈ ℝ^{nd}` for each player `i`. -/
  r : Fin n → ActionSpace n d
  /-- Constant cost offsets `k_i ∈ ℝ` for each player `i`. -/
  k : Fin n → ℝ
  /-- Individual coupling constraint matrices `A_i ∈ ℝ^{m_i × nd}` for each player `i`. -/
  A : ∀ i : Fin n, Matrix (Fin (m i)) (Fin n × Fin d) ℝ
  /-- Individual coupling constraint right-hand sides `b_i ∈ ℝ^{m_i}` for each player `i`. -/
  b : ∀ i : Fin n, EuclideanSpace ℝ (Fin (m i))

namespace QuadraticGNEGame

section GameSection

variable {n d : ℕ} {m : Fin n → ℕ} (Γ : QuadraticGNEGame n d m)

/-- Player `i`'s quadratic cost function `J_i(x) = (1/2) ⟨x, Q_i x⟩ + ⟨r_i, x⟩ + k_i`. -/
noncomputable def cost (i : Fin n) (x : ActionSpace n d) : ℝ :=
  (1 / 2 : ℝ) * ⟪x, (Γ.Q i).toEuclideanLin x⟫_ℝ + ⟪Γ.r i, x⟫_ℝ + Γ.k i

theorem cost_def (i : Fin n) (x : ActionSpace n d) :
    Γ.cost i x = (1 / 2 : ℝ) * ⟪x, (Γ.Q i).toEuclideanLin x⟫_ℝ + ⟪Γ.r i, x⟫_ℝ + Γ.k i := rfl

/-- Player `i`'s linear equality constraint residual `A_i x - b_i ∈ ℝ^{m_i}`. -/
noncomputable def constraintResidual (i : Fin n) (x : ActionSpace n d) :
    EuclideanSpace ℝ (Fin (m i)) := (Γ.A i).toEuclideanLin x - Γ.b i

theorem constraintResidual_def (i : Fin n) (x : ActionSpace n d) :
    Γ.constraintResidual i x = (Γ.A i).toEuclideanLin x - Γ.b i := rfl

/-- Player `i`'s coupled feasible set `C_i(x^{-i}) = {y ∈ ℝ^d | A_i(x^{-i}, y) - b_i = 0}`. -/
def feasibleSet (i : Fin n) (x : ActionSpace n d) : Set (EuclideanSpace ℝ (Fin d)) :=
  {y : EuclideanSpace ℝ (Fin d) | Γ.constraintResidual i (updateBlock x i y) = 0}

theorem feasibleSet_def (i : Fin n) (x : ActionSpace n d) :
    Γ.feasibleSet i x =
      {y : EuclideanSpace ℝ (Fin d) | Γ.constraintResidual i (updateBlock x i y) = 0} := rfl

@[simp] theorem mem_feasibleSet_iff {i : Fin n} {x : ActionSpace n d}
    {y : EuclideanSpace ℝ (Fin d)} :
    y ∈ Γ.feasibleSet i x ↔ Γ.constraintResidual i (updateBlock x i y) = 0 := Iff.rfl

/-- Joint feasibility `x ∈ ⋂_i C_i`, meaning `A_i x - b_i = 0` for every player `i`. -/
def IsFeasible (x : ActionSpace n d) : Prop := ∀ i : Fin n, Γ.constraintResidual i x = 0

theorem isFeasible_def (x : ActionSpace n d) :
    Γ.IsFeasible x ↔ ∀ i : Fin n, Γ.constraintResidual i x = 0 := Iff.rfl

/-- Standing game structure assumption: each `Q_i` is symmetric and each
player's cost `y ↦ J_i(y, x^{-i})` is convex on `ℝ^d` for every joint profile `x`. -/
def IsStandingGame : Prop :=
  (∀ i : Fin n, (Γ.Q i).IsSymm) ∧
    ∀ (i : Fin n) (x : ActionSpace n d), ConvexOn ℝ Set.univ (fun y ↦ Γ.cost i (updateBlock x i y))

theorem isStandingGame_def :
    Γ.IsStandingGame ↔
      (∀ i : Fin n, (Γ.Q i).IsSymm) ∧
        ∀ (i : Fin n) (x : ActionSpace n d),
          ConvexOn ℝ Set.univ (fun y ↦ Γ.cost i (updateBlock x i y)) := Iff.rfl

/-- Player `i`'s own diagonal Hessian block `Q_{i,(i,i)} ∈ ℝ^{d × d}`. -/
def diagBlock (i : Fin n) : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun a b ↦ Γ.Q i (i, a) (i, b)

theorem diagBlock_def (i : Fin n) :
    Γ.diagBlock i = Matrix.of fun a b ↦ Γ.Q i (i, a) (i, b) := rfl

@[simp] theorem diagBlock_apply (i : Fin n) (a b : Fin d) :
    Γ.diagBlock i a b = Γ.Q i (i, a) (i, b) := rfl

/-- Generalized Nash equilibrium: a jointly feasible action profile `x` from
which no player `i` can strictly decrease `J_i` by unilaterally deviating within `C_i(x^{-i})`. -/
def IsGNE (x : ActionSpace n d) : Prop :=
  Γ.IsFeasible x ∧
    ∀ (i : Fin n) (y : EuclideanSpace ℝ (Fin d)),
      y ∈ Γ.feasibleSet i x → Γ.cost i x ≤ Γ.cost i (updateBlock x i y)

theorem isGNE_def (x : ActionSpace n d) :
    Γ.IsGNE x ↔
      Γ.IsFeasible x ∧
        ∀ (i : Fin n) (y : EuclideanSpace ℝ (Fin d)),
          y ∈ Γ.feasibleSet i x → Γ.cost i x ≤ Γ.cost i (updateBlock x i y) := Iff.rfl

/-- Existence of a generalized Nash equilibrium. -/
def HasGNE : Prop := ∃ x : ActionSpace n d, Γ.IsGNE x

theorem hasGNE_def : Γ.HasGNE ↔ ∃ x : ActionSpace n d, Γ.IsGNE x := Iff.rfl

/-- Player `i`'s local Lagrangian `L_i(x, λ^i) = J_i(x) + ⟨λ^i, A_i x - b_i⟩`
(`\eqref{eq:Lagr}`). -/
noncomputable def lagrangian (i : Fin n) (x : ActionSpace n d)
    (lam_i : EuclideanSpace ℝ (Fin (m i))) : ℝ :=
  Γ.cost i x + ⟪lam_i, Γ.constraintResidual i x⟫_ℝ

theorem lagrangian_def (i : Fin n) (x : ActionSpace n d)
    (lam_i : EuclideanSpace ℝ (Fin (m i))) :
    Γ.lagrangian i x lam_i = Γ.cost i x + ⟪lam_i, Γ.constraintResidual i x⟫_ℝ := rfl

/-- Symmetrized `i`-th row block `H_i = (1/2)[Q_i + Q_i^T]_{(i,:)} ∈ ℝ^{d × nd}`. -/
noncomputable def H (i : Fin n) : Matrix (Fin d) (Fin n × Fin d) ℝ :=
  Matrix.of fun a p ↦ (1 / 2 : ℝ) * (Γ.Q i (i, a) p + Γ.Q i p (i, a))

theorem H_def (i : Fin n) :
    Γ.H i = Matrix.of fun a p ↦ (1 / 2 : ℝ) * (Γ.Q i (i, a) p + Γ.Q i p (i, a)) := rfl

@[simp] theorem H_apply (i : Fin n) (a : Fin d) (p : Fin n × Fin d) :
    Γ.H i a p = (1 / 2 : ℝ) * (Γ.Q i (i, a) p + Γ.Q i p (i, a)) := rfl

/-- Column block `A_{i(i,:)} ∈ ℝ^{m_i × d}` of `A_i` corresponding to player `i`'s action. -/
def blockA (i : Fin n) : Matrix (Fin (m i)) (Fin d) ℝ := Matrix.of fun l a ↦ Γ.A i l (i, a)

theorem blockA_def (i : Fin n) : Γ.blockA i = Matrix.of fun l a ↦ Γ.A i l (i, a) := rfl

@[simp] theorem blockA_apply (i : Fin n) (l : Fin (m i)) (a : Fin d) :
    Γ.blockA i l a = Γ.A i l (i, a) := rfl

/-- Partial gradient `∇_{x^i} J_i(x) = H_i x + r_i^i ∈ ℝ^d` of player `i`'s cost. -/
noncomputable def gradCostBlock (i : Fin n) (x : ActionSpace n d) : EuclideanSpace ℝ (Fin d) :=
  (Γ.H i).toEuclideanLin x + playerBlock (Γ.r i) i

theorem gradCostBlock_def (i : Fin n) (x : ActionSpace n d) :
    Γ.gradCostBlock i x = (Γ.H i).toEuclideanLin x + playerBlock (Γ.r i) i := rfl

/-- Partial gradient `∇_{x^i} L_i(x, λ^i) = H_i x + r_i^i + A_{i(i,:)}^T λ^i ∈ ℝ^d`. -/
noncomputable def gradLagrangianBlock (i : Fin n) (x : ActionSpace n d)
    (lam_i : EuclideanSpace ℝ (Fin (m i))) : EuclideanSpace ℝ (Fin d) :=
  Γ.gradCostBlock i x + (Γ.blockA i)ᵀ.toEuclideanLin lam_i

theorem gradLagrangianBlock_def (i : Fin n) (x : ActionSpace n d)
    (lam_i : EuclideanSpace ℝ (Fin (m i))) :
    Γ.gradLagrangianBlock i x lam_i =
      Γ.gradCostBlock i x + (Γ.blockA i)ᵀ.toEuclideanLin lam_i := rfl

/-- Full primal gradient `∇_x L_i(x, λ^i) = Q_i x + r_i + A_i^T λ^i ∈ ℝ^{nd}`. -/
noncomputable def gradLagrangian (i : Fin n) (x : ActionSpace n d)
    (lam_i : EuclideanSpace ℝ (Fin (m i))) : ActionSpace n d :=
  (Γ.Q i).toEuclideanLin x + Γ.r i + (Γ.A i)ᵀ.toEuclideanLin lam_i

theorem gradLagrangian_def (i : Fin n) (x : ActionSpace n d)
    (lam_i : EuclideanSpace ℝ (Fin (m i))) :
    Γ.gradLagrangian i x lam_i =
      (Γ.Q i).toEuclideanLin x + Γ.r i + (Γ.A i)ᵀ.toEuclideanLin lam_i := rfl

private theorem playerBlock_symm_Q_eq_H (i : Fin n) (x : ActionSpace n d) :
    playerBlock ((1 / 2 : ℝ) • ((Γ.Q i).toEuclideanLin x + (Γ.Q i)ᵀ.toEuclideanLin x)) i =
      (Γ.H i).toEuclideanLin x := by
  ext a
  simp only [playerBlock_smul, PiLp.smul_apply, smul_eq_mul, playerBlock_add, PiLp.add_apply,
    playerBlock_apply, Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, H_apply]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by ring

/-- Under symmetric `Q_i`, player `i`'s block of `gradLagrangian` equals `gradLagrangianBlock`. -/
theorem playerBlock_gradLagrangian_eq {i : Fin n} (hQ : (Γ.Q i).IsSymm) (x : ActionSpace n d)
    (lam_i : EuclideanSpace ℝ (Fin (m i))) :
    playerBlock (Γ.gradLagrangian i x lam_i) i = Γ.gradLagrangianBlock i x lam_i := by
  have hQx : playerBlock ((Γ.Q i).toEuclideanLin x) i = (Γ.H i).toEuclideanLin x := by
    rw [← playerBlock_symm_Q_eq_H, hQ.eq]; congr 1; module
  have hAt : playerBlock ((Γ.A i)ᵀ.toEuclideanLin lam_i) i =
      (Γ.blockA i)ᵀ.toEuclideanLin lam_i := by
    ext a; simp [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  simp [gradLagrangian_def, gradLagrangianBlock_def, gradCostBlock_def, hQx, hAt]

private theorem inner_embedBlock_Q_embedBlock (i : Fin n) (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪embedBlock i u, (Γ.Q i).toEuclideanLin (embedBlock i v)⟫_ℝ =
      ⟪u, (Γ.diagBlock i).toEuclideanLin v⟫_ℝ := by
  rw [inner_embedBlock_left]; congr 1; ext a
  simp only [playerBlock_apply, Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec,
    dotProduct, Fintype.sum_prod_type, diagBlock_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; exact Finset.sum_eq_zero fun b _ ↦ by simp [hj]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Action of `A_i` on an embedded block `embedBlock i w` equals `blockA i w`. -/
theorem toEuclideanLin_A_embedBlock (i : Fin n) (w : EuclideanSpace ℝ (Fin d)) :
    (Γ.A i).toEuclideanLin (embedBlock i w) = (Γ.blockA i).toEuclideanLin w := by
  ext l
  simp only [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, blockA_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; exact Finset.sum_eq_zero fun b _ ↦ by simp [hj]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Exact second-order expansion of `cost` along `embedBlock i w`. -/
theorem cost_add_embedBlock (i : Fin n) (x : ActionSpace n d) (w : EuclideanSpace ℝ (Fin d)) :
    Γ.cost i (x + embedBlock i w) =
      Γ.cost i x + ⟪Γ.gradCostBlock i x, w⟫_ℝ +
        (1 / 2 : ℝ) * ⟪w, (Γ.diagBlock i).toEuclideanLin w⟫_ℝ := by
  have hbil : ⟪x + embedBlock i w, (Γ.Q i).toEuclideanLin (x + embedBlock i w)⟫_ℝ =
      ⟪x, (Γ.Q i).toEuclideanLin x⟫_ℝ +
        (⟪x, (Γ.Q i).toEuclideanLin (embedBlock i w)⟫_ℝ +
          ⟪embedBlock i w, (Γ.Q i).toEuclideanLin x⟫_ℝ) +
        ⟪embedBlock i w, (Γ.Q i).toEuclideanLin (embedBlock i w)⟫_ℝ := by
    simp only [map_add, inner_add_left, inner_add_right]; ring
  have hcross : (1 / 2 : ℝ) * (⟪x, (Γ.Q i).toEuclideanLin (embedBlock i w)⟫_ℝ +
        ⟪embedBlock i w, (Γ.Q i).toEuclideanLin x⟫_ℝ) = ⟪(Γ.H i).toEuclideanLin x, w⟫_ℝ := by
    have ht1 : ⟪x, (Γ.Q i).toEuclideanLin (embedBlock i w)⟫_ℝ =
        ⟪w, playerBlock ((Γ.Q i)ᵀ.toEuclideanLin x) i⟫_ℝ := by
      rw [inner_toEuclideanLin_right, inner_embedBlock_right, real_inner_comm]
    have ht2 : ⟪embedBlock i w, (Γ.Q i).toEuclideanLin x⟫_ℝ =
        ⟪w, playerBlock ((Γ.Q i).toEuclideanLin x) i⟫_ℝ := inner_embedBlock_left i w _
    rw [ht1, ht2, ← inner_add_right, ← inner_smul_right, real_inner_comm w,
      ← playerBlock_add, ← playerBlock_smul, add_comm ((Γ.Q i)ᵀ.toEuclideanLin x),
      playerBlock_symm_Q_eq_H]
  rw [cost_def, cost_def, hbil, inner_embedBlock_Q_embedBlock, inner_add_right,
    inner_embedBlock_right, gradCostBlock_def, inner_add_left]
  linarith [hcross]

/-- Exact Taylor expansion of `y ↦ cost i (updateBlock x i y)` around any `y₀ ∈ ℝ^d`. -/
theorem cost_updateBlock_eq (i : Fin n) (x : ActionSpace n d)
    (y₀ y : EuclideanSpace ℝ (Fin d)) :
    Γ.cost i (updateBlock x i y) =
      Γ.cost i (updateBlock x i y₀) +
        ⟪Γ.gradCostBlock i (updateBlock x i y₀), y - y₀⟫_ℝ +
        (1 / 2 : ℝ) * ⟪y - y₀, (Γ.diagBlock i).toEuclideanLin (y - y₀)⟫_ℝ := by
  have hupd : updateBlock x i y = updateBlock x i y₀ + embedBlock i (y - y₀) := by
    rw [← updateBlock_updateBlock_same x i y₀ y, updateBlock_eq_add_embedBlock,
      playerBlock_updateBlock_same]
  rw [hupd, cost_add_embedBlock]

theorem isSymm_diagBlock_of_isSymm {i : Fin n} (hQ : (Γ.Q i).IsSymm) :
    (Γ.diagBlock i).IsSymm := by
  ext a b; simp only [Matrix.transpose_apply, diagBlock_apply]
  exact congr_fun (congr_fun hQ (i, a)) (i, b)

/-- Under symmetric `Q_i` for all `i`, the standing blockwise convexity condition holds if and only
if every diagonal block `diagBlock i` is positive semidefinite. -/
theorem isStandingGame_iff_posSemidef (hSymm : ∀ i : Fin n, (Γ.Q i).IsSymm) :
    Γ.IsStandingGame ↔ ∀ i : Fin n, (Γ.diagBlock i).PosSemidef := by
  rw [isStandingGame_def, and_iff_right hSymm]
  constructor
  · intro hConv i
    have hSymmD : (Γ.diagBlock i).IsHermitian :=
      Matrix.isHermitian_iff_isSymm.mpr (Γ.isSymm_diagBlock_of_isSymm (hSymm i))
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hSymmD, fun v ↦ ?_⟩
    let w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v
    have hc := (hConv i 0).2 (Set.mem_univ w) (Set.mem_univ (-w))
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    have hmid : (1 / 2 : ℝ) • w + (1 / 2 : ℝ) • (-w) = 0 := by module
    rw [hmid] at hc
    change Γ.cost i (updateBlock 0 i 0) ≤
      (1 / 2 : ℝ) * Γ.cost i (updateBlock 0 i w) +
        (1 / 2 : ℝ) * Γ.cost i (updateBlock 0 i (-w)) at hc
    have h1 := Γ.cost_updateBlock_eq i 0 0 w
    have h2 := Γ.cost_updateBlock_eq i 0 0 (-w)
    simp only [sub_zero, map_neg, inner_neg_right, inner_neg_left, neg_neg] at h1 h2
    have hquad : 0 ≤ ⟪w, (Γ.diagBlock i).toEuclideanLin w⟫_ℝ := by linarith
    simpa [w, PiLp.inner_apply, dotProduct, mul_comm] using hquad
  · intro hPSD i x
    refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
    let y₀ := a • y₁ + b • y₂
    have h1 := Γ.cost_updateBlock_eq i x y₀ y₁
    have h2 := Γ.cost_updateBlock_eq i x y₀ y₂
    have hlin : a * ⟪Γ.gradCostBlock i (updateBlock x i y₀), y₁ - y₀⟫_ℝ +
        b * ⟪Γ.gradCostBlock i (updateBlock x i y₀), y₂ - y₀⟫_ℝ = 0 := by
      rw [← inner_smul_right, ← inner_smul_right, ← inner_add_right]
      have hzero : a • (y₁ - y₀) + b • (y₂ - y₀) = 0 := by
        calc
          a • (y₁ - y₀) + b • (y₂ - y₀) = (a • y₁ + b • y₂) - (a + b) • y₀ := by module
          _ = y₀ - (1 : ℝ) • y₀ := by rw [hab]
          _ = 0 := by simp
      rw [hzero, inner_zero_right]
    have hpsd_vec (u : EuclideanSpace ℝ (Fin d)) :
        0 ≤ ⟪u, (Γ.diagBlock i).toEuclideanLin u⟫_ℝ :=
      (Matrix.isPositive_toEuclideanLin_iff.mpr (hPSD i)).inner_nonneg_right u
    have hnn1 : 0 ≤ a * ((1 / 2 : ℝ) * ⟪y₁ - y₀, (Γ.diagBlock i).toEuclideanLin (y₁ - y₀)⟫_ℝ) :=
      mul_nonneg ha (mul_nonneg (by norm_num) (hpsd_vec (y₁ - y₀)))
    have hnn2 : 0 ≤ b * ((1 / 2 : ℝ) * ⟪y₂ - y₀, (Γ.diagBlock i).toEuclideanLin (y₂ - y₀)⟫_ℝ) :=
      mul_nonneg hb (mul_nonneg (by norm_num) (hpsd_vec (y₂ - y₀)))
    change Γ.cost i (updateBlock x i y₀) ≤
      a * Γ.cost i (updateBlock x i y₁) + b * Γ.cost i (updateBlock x i y₂)
    calc
      Γ.cost i (updateBlock x i y₀) = (a + b) * Γ.cost i (updateBlock x i y₀) := by
        rw [hab, one_mul]
      _ ≤ (a + b) * Γ.cost i (updateBlock x i y₀) +
          (a * ⟪Γ.gradCostBlock i (updateBlock x i y₀), y₁ - y₀⟫_ℝ +
            b * ⟪Γ.gradCostBlock i (updateBlock x i y₀), y₂ - y₀⟫_ℝ) +
          (a * ((1 / 2 : ℝ) * ⟪y₁ - y₀, (Γ.diagBlock i).toEuclideanLin (y₁ - y₀)⟫_ℝ) +
            b * ((1 / 2 : ℝ) * ⟪y₂ - y₀, (Γ.diagBlock i).toEuclideanLin (y₂ - y₀)⟫_ℝ)) := by
        linarith
      _ = a * Γ.cost i (updateBlock x i y₁) + b * Γ.cost i (updateBlock x i y₂) := by
        rw [h1, h2]; ring

/-- Gradient of `y ↦ J_i(updateBlock x i y)` at `y` is `gradCostBlock i (updateBlock x i y)`. -/
theorem hasGradientAt_cost_updateBlock (i : Fin n) (x : ActionSpace n d)
    (y : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun y' ↦ Γ.cost i (updateBlock x i y'))
      (Γ.gradCostBlock i (updateBlock x i y)) y := by
  let T := (Γ.diagBlock i).toEuclideanLin.toContinuousLinearMap
  refine hasGradientAt_of_quadratic_remainder (C := (1 / 2 : ℝ) * ‖T‖) fun h ↦ ?_
  have hexp := Γ.cost_updateBlock_eq i x y (y + h)
  rw [add_sub_cancel_left] at hexp
  have hdiff : Γ.cost i (updateBlock x i (y + h)) - Γ.cost i (updateBlock x i y) -
      ⟪Γ.gradCostBlock i (updateBlock x i y), h⟫_ℝ = (1 / 2 : ℝ) * ⟪h, T h⟫_ℝ := by
    change _ = (1 / 2 : ℝ) * ⟪h, (Γ.diagBlock i).toEuclideanLin h⟫_ℝ; linarith
  rw [hdiff, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_assoc]
  exact mul_le_mul_of_nonneg_left (quad_bound_of_continuousLinearMap T h) (by norm_num)

/-- Exact Taylor expansion of `x ↦ L_i(x, λ^i)` for symmetric `Q_i`. -/
theorem lagrangian_add_eq {i : Fin n} (hQ : (Γ.Q i).IsSymm) (x h : ActionSpace n d)
    (lam_i : EuclideanSpace ℝ (Fin (m i))) :
    Γ.lagrangian i (x + h) lam_i =
      Γ.lagrangian i x lam_i + ⟪Γ.gradLagrangian i x lam_i, h⟫_ℝ +
        (1 / 2 : ℝ) * ⟪h, (Γ.Q i).toEuclideanLin h⟫_ℝ := by
  have hsym : ⟪h, (Γ.Q i).toEuclideanLin x⟫_ℝ = ⟪(Γ.Q i).toEuclideanLin x, h⟫_ℝ :=
    real_inner_comm _ _
  have hsym2 : ⟪x, (Γ.Q i).toEuclideanLin h⟫_ℝ = ⟪(Γ.Q i).toEuclideanLin x, h⟫_ℝ := by
    rw [← inner_toEuclideanLin_symm hQ]
  have hquad : ⟪x + h, (Γ.Q i).toEuclideanLin (x + h)⟫_ℝ =
      ⟪x, (Γ.Q i).toEuclideanLin x⟫_ℝ + 2 * ⟪(Γ.Q i).toEuclideanLin x, h⟫_ℝ +
        ⟪h, (Γ.Q i).toEuclideanLin h⟫_ℝ := by
    simp only [map_add, inner_add_left, inner_add_right]; linarith [hsym, hsym2]
  have hres : ⟪lam_i, Γ.constraintResidual i (x + h)⟫_ℝ =
      ⟪lam_i, Γ.constraintResidual i x⟫_ℝ + ⟪(Γ.A i)ᵀ.toEuclideanLin lam_i, h⟫_ℝ := by
    rw [constraintResidual_def, constraintResidual_def, map_add, add_sub_right_comm,
      inner_add_right, inner_toEuclideanLin_right]
  rw [lagrangian_def, lagrangian_def, cost_def, cost_def, hquad, hres, inner_add_right,
    gradLagrangian_def, inner_add_left, inner_add_left]
  ring

/-- Full primal gradient of `x ↦ L_i(x, λ^i)` when `Q_i` is symmetric. -/
theorem hasGradientAt_lagrangian {i : Fin n} (hQ : (Γ.Q i).IsSymm) (x : ActionSpace n d)
    (lam_i : EuclideanSpace ℝ (Fin (m i))) :
    HasGradientAt (fun x' ↦ Γ.lagrangian i x' lam_i) (Γ.gradLagrangian i x lam_i) x := by
  let T := (Γ.Q i).toEuclideanLin.toContinuousLinearMap
  refine hasGradientAt_of_quadratic_remainder (C := (1 / 2 : ℝ) * ‖T‖) fun h ↦ ?_
  have hexp := Γ.lagrangian_add_eq hQ x h lam_i
  have hdiff : Γ.lagrangian i (x + h) lam_i - Γ.lagrangian i x lam_i -
      ⟪Γ.gradLagrangian i x lam_i, h⟫_ℝ = (1 / 2 : ℝ) * ⟪h, T h⟫_ℝ := by
    change _ = (1 / 2 : ℝ) * ⟪h, (Γ.Q i).toEuclideanLin h⟫_ℝ; linarith
  rw [hdiff, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_assoc]
  exact mul_le_mul_of_nonneg_left (quad_bound_of_continuousLinearMap T h) (by norm_num)

/-- Exact two-point symmetric difference identity for the quadratic Lagrangian
(`\eqref{eq:Delta1}`): for symmetric `Q_i` and any nonzero step `σ ≠ 0`,
`(L_i(x + σ η, λ^i) - L_i(x - σ η, λ^i)) / (2 σ) = ⟨∇_x L_i(x, λ^i), η⟩`. -/
theorem lagrangian_add_sub_sub {i : Fin n} (hQ : (Γ.Q i).IsSymm) (x η : ActionSpace n d)
    (lam_i : EuclideanSpace ℝ (Fin (m i))) {σ : ℝ} (hσ : σ ≠ 0) :
    (Γ.lagrangian i (x + σ • η) lam_i - Γ.lagrangian i (x - σ • η) lam_i) / (2 * σ) =
      ⟪Γ.gradLagrangian i x lam_i, η⟫_ℝ := by
  have h1 := Γ.lagrangian_add_eq hQ x (σ • η) lam_i
  have h2 := Γ.lagrangian_add_eq hQ x (-(σ • η)) lam_i
  rw [← sub_eq_add_neg] at h2
  simp only [inner_smul_right, inner_neg_right, inner_neg_left, map_neg, map_smul,
    inner_smul_left, RCLike.conj_to_real] at h1 h2
  have hnum : Γ.lagrangian i (x + σ • η) lam_i - Γ.lagrangian i (x - σ • η) lam_i =
      (2 * σ) * ⟪Γ.gradLagrangian i x lam_i, η⟫_ℝ := by linarith
  rw [hnum, mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero hσ)]

/-! ### Part 4: KKT Conditions and Proposition 1 (`isGNE_iff_exists_isKKT`) -/

/-- KKT optimality conditions (`\eqref{eq:GNE}`) for joint action `x` and dual vector `lam`:
for every player `i`, `∇_{x^i} L_i(x, λ^i) = 0` and `A_i x - b_i = 0`. -/
def IsKKT (x : ActionSpace n d) (lam : DualSpace m) : Prop :=
  ∀ i : Fin n, Γ.gradLagrangianBlock i x (dualBlock lam i) = 0 ∧ Γ.constraintResidual i x = 0

theorem isKKT_def (x : ActionSpace n d) (lam : DualSpace m) :
    Γ.IsKKT x lam ↔
      ∀ i : Fin n,
        Γ.gradLagrangianBlock i x (dualBlock lam i) = 0 ∧ Γ.constraintResidual i x = 0 := Iff.rfl

/-- Equivalence between generalized Nash equilibria and KKT points:
under `IsStandingGame`, `x` is a GNE if and only if `∃ lam, IsKKT x lam`. -/
theorem isGNE_iff_exists_isKKT (hStand : Γ.IsStandingGame) (x : ActionSpace n d) :
    Γ.IsGNE x ↔ ∃ lam : DualSpace m, Γ.IsKKT x lam := by
  have hPSD := (Γ.isStandingGame_iff_posSemidef hStand.1).mp hStand
  constructor
  · rintro ⟨hFeas, hOpt⟩
    have hexists_i : ∀ i : Fin n, ∃ lam_i : EuclideanSpace ℝ (Fin (m i)),
        Γ.gradLagrangianBlock i x lam_i = 0 := by
      intro i
      let B := (Γ.blockA i).toEuclideanLin
      have hfeas_dir : ∀ w ∈ LinearMap.ker B, ⟪Γ.gradCostBlock i x, w⟫_ℝ = 0 := by
        intro w hw
        have hker : B w = 0 := LinearMap.mem_ker.mp hw
        have hineq : ∀ t : ℝ, 0 ≤ t * ⟪Γ.gradCostBlock i x, w⟫_ℝ +
            (1 / 2 : ℝ) * t ^ 2 * ⟪w, (Γ.diagBlock i).toEuclideanLin w⟫_ℝ := by
          intro t
          let y := playerBlock x i + t • w
          have hy_feas : y ∈ Γ.feasibleSet i x := by
            rw [mem_feasibleSet_iff, constraintResidual_def, updateBlock_eq_add_embedBlock,
              add_sub_cancel_left, map_add, toEuclideanLin_A_embedBlock, map_smul, hker,
              smul_zero, add_zero, ← constraintResidual_def]
            exact hFeas i
          have hle := hOpt i y hy_feas
          have hexp := Γ.cost_updateBlock_eq i x (playerBlock x i) y
          have hsub : y - playerBlock x i = t • w := add_sub_cancel_left _ _
          rw [updateBlock_playerBlock, hsub] at hexp
          simp only [inner_smul_right, map_smul, inner_smul_left, RCLike.conj_to_real] at hexp
          linarith
        by_contra hne
        let q := ⟪w, (Γ.diagBlock i).toEuclideanLin w⟫_ℝ
        let g := ⟪Γ.gradCostBlock i x, w⟫_ℝ
        by_cases hq : q ≤ 0
        · nlinarith [hineq (-g), sq_pos_of_ne_zero hne]
        · push Not at hq
          have ht := hineq (-g / q)
          have hval : (-g / q) * g + (1 / 2 : ℝ) * (-g / q) ^ 2 * q = -g ^ 2 / (2 * q) := by
            field_simp [hq.ne']; ring
          have hneg : -g ^ 2 / (2 * q) < 0 :=
            div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_ne_zero hne)) (by linarith)
          linarith
      have horth : -Γ.gradCostBlock i x ∈ (LinearMap.ker B)ᗮ := by
        rw [Submodule.mem_orthogonal']
        intro w hw
        rw [inner_neg_left, hfeas_dir w hw, neg_zero]
      rw [LinearMap.orthogonal_ker] at horth
      have hadj : B.adjoint = (Γ.blockA i)ᵀ.toEuclideanLin := by
        have hct : (Γ.blockA i)ᵀ = (Γ.blockA i)ᴴ := by ext; simp
        rw [hct, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
      rw [hadj] at horth
      obtain ⟨lam_i, hlam_i⟩ := horth
      exact ⟨lam_i, by rw [gradLagrangianBlock_def, hlam_i, add_neg_cancel]⟩
    choose f hf using hexists_i
    refine ⟨mkDualSpace f, fun i ↦ ?_⟩
    rw [dualBlock_mkDualSpace]; exact ⟨hf i, hFeas i⟩
  · rintro ⟨lam, hKKT⟩
    refine ⟨fun i ↦ (hKKT i).2, fun i y hy ↦ ?_⟩
    have hB_zero : (Γ.blockA i).toEuclideanLin (y - playerBlock x i) = 0 := by
      have hdiff : Γ.constraintResidual i (updateBlock x i y) - Γ.constraintResidual i x = 0 := by
        rw [hy, (hKKT i).2, sub_self]
      rw [constraintResidual_def, constraintResidual_def, updateBlock_eq_add_embedBlock, map_add,
        toEuclideanLin_A_embedBlock] at hdiff
      calc
        (Γ.blockA i).toEuclideanLin (y - playerBlock x i) =
            ((Γ.A i).toEuclideanLin x +
              (Γ.blockA i).toEuclideanLin (y - playerBlock x i) - Γ.b i) -
            ((Γ.A i).toEuclideanLin x - Γ.b i) := by abel
        _ = 0 := hdiff
    have hexp := Γ.cost_updateBlock_eq i x (playerBlock x i) y
    rw [updateBlock_playerBlock] at hexp
    have hinner_grad : ⟪Γ.gradCostBlock i x, y - playerBlock x i⟫_ℝ = 0 := by
      have h0 : ⟪Γ.gradLagrangianBlock i x (dualBlock lam i), y - playerBlock x i⟫_ℝ = 0 := by
        rw [(hKKT i).1, inner_zero_left]
      have hadj : ⟪(Γ.blockA i)ᵀ.toEuclideanLin (dualBlock lam i),
          y - playerBlock x i⟫_ℝ = 0 := by
        rw [← inner_toEuclideanLin_right, hB_zero, inner_zero_right]
      rw [gradLagrangianBlock_def, inner_add_left, hadj, add_zero] at h0; exact h0
    have hquad_nn : 0 ≤ ⟪y - playerBlock x i,
        (Γ.diagBlock i).toEuclideanLin (y - playerBlock x i)⟫_ℝ :=
      (Matrix.isPositive_toEuclideanLin_iff.mpr (hPSD i)).inner_nonneg_right _
    linarith

end GameSection

end QuadraticGNEGame

end Papers.arxiv_2512_18330
