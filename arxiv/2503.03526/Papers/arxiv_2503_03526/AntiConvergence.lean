module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Varner, Vivak Patel, "A Novel
   First-order Method with Event-driven Objective Evaluations", arXiv:2503.03526 (v1),
   https://arxiv.org/abs/2503.03526v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2503_03526.Frankenstein

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Catastrophic Anti-Convergence of Objective-Function-Free First-Order Methods

Formalization of the one-dimensional objective-function-free first-order (OFFO) algorithm model,
Conditions 1 and 2, algorithmic examples (gradient descent with diminishing step sizes, WNGrad,
and Barzilai–Borwein), the motivating smooth strictly convex objective, the merged node sequence,
and Proposition 1 under standard Lean axioms.

## Main declarations

- **1D OFFO oracle models and trajectories**: `FirstOrderOracle`, `FunctionalOracle`,
  `FirstOrderOracle.toFunctional`, `oracleSeq`, `oracleFunSeq`, `functionalOracleSeq`,
  `functionalOracleFunSeq`.
- **OFFO structural conditions**: `SatisfiesOutputSame`, `SatisfiesFunctionalOutputSame`,
  `satisfiesFunctionalOutputSame_iff_exists_firstOrderOracle`, `SatisfiesIterateDiverging`,
  `SatisfiesFunctionalIterateDiverging`.
- **Examples and motivating convex objective**: `diminishingGDOracle`,
  `satisfiesIterateDiverging_diminishingGDOracle`,
  `satisfiesIterateDiverging_diminishingGDOracle_inv_succ`, `wngradOracle`,
  `satisfiesIterateDiverging_wngradOracle`, `bbLiteralFunctional`,
  `not_satisfiesFunctionalOutputSame_bbLiteralFunctional`, `barzilaiBorweinOracle`,
  `satisfiesIterateDiverging_barzilaiBorweinOracle`, `expQuadObjective`,
  `isLocallyLipSmooth_expQuadObjective`, `convexOn_expQuadObjective`.
- **Merged nodes and Proposition 1**: `mergedNodes`, `sharpSlopes`, `unitSlopes`,
  `prop_catastrophic_divergence`, `prop_catastrophic_divergence_firstOrder`,
  `prop_catastrophic_divergence_of_orbit`, `prop_catastrophic_divergence_unit_fill`,
  `shiftOracle`, `unit_fill_liminf_lt_dPrime_counterexample`.

## Source correspondence

Read against `sections/counter.tex` (`arXiv:2503.03526v1`):
`\label{eq-deterministic-offo-method}`, Examples 1–3, and `\label{prop-catastrophic-divergence}`.

## Formalization Notes

1. **Barzilai–Borwein single-scalar state display (`counter.tex`, Example 3, lines 97–100,
   `arXiv:2503.03526v1`)**: writing the update with `m = 1` state `μ ∈ ℝ` evaluates the derivative
   map at `θ - μ * H(θ) ≠ ψ`, violating Condition 1 on smooth, lower-bounded, strictly convex
   quadratics (`not_satisfiesFunctionalOutputSame_bbLiteralFunctional`). Buffering the previous
   iterate and derivative in `m = 3` state (`barzilaiBorweinOracle`) satisfies Condition 1 and
   Condition 2 with `θ_k = α₀ * k` for `d'_k = -(1 / 2) ^ k`.
2. **Slope assignment at non-ancillary iterates (`counter.tex`, Proposition 1, lines 307, 336–341,
   362–363, `arXiv:2503.03526v1`)**: setting `d_j = 1` whenever `φ_j ∉ {ψ_ℓ}` establishes the
   literal bound `liminf |d_j| ≤ liminf |F'(θ_k)|` (`prop_catastrophic_divergence_unit_fill`),
   whereas disjoint `θ_k` and `ψ_ℓ` streams with `|d'_k| = 2` yield
   `liminf |F'(θ_k)| = 1 < 2 = liminf |d'_k|` (`unit_fill_liminf_lt_dPrime_counterexample`).
   Assigning `-d'_r` at remaining nodes `φ_j = θ_r` (`sharpSlopes`) establishes
   `liminf |d'_k| ≤ liminf |F'(θ_k)|` (`prop_catastrophic_divergence`).
-/

public section

open Filter Set Metric
open scoped Gradient Topology BigOperators

namespace Papers.arxiv_2503_03526

/-! ### 1. One-dimensional OFFO oracle models and trajectories -/

section OracleFramework

/-- Pointwise one-dimensional first-order optimization oracle mapping `(k, θ, ψ, μ, d)` to updated
`(θ₊, ψ₊, μ₊)`. -/
abbrev FirstOrderOracle (m : ℕ) : Type :=
  ℕ → ℝ → ℝ → EuclideanSpace ℝ (Fin m) → ℝ → ℝ × ℝ × EuclideanSpace ℝ (Fin m)

/-- Functional-input one-dimensional optimization oracle mapping `(k, θ, ψ, μ)` and `H : ℝ → ℝ`
to updated `(θ₊, ψ₊, μ₊)`. -/
abbrev FunctionalOracle (m : ℕ) : Type :=
  ℕ → ℝ → ℝ → EuclideanSpace ℝ (Fin m) → (ℝ → ℝ) → ℝ × ℝ × EuclideanSpace ℝ (Fin m)

/-- Canonical lifting of a `FirstOrderOracle` to a `FunctionalOracle` evaluating `H` at `ψ`. -/
def FirstOrderOracle.toFunctional {m : ℕ} (A : FirstOrderOracle m) : FunctionalOracle m :=
  fun k θ ψ μ H ↦ A k θ ψ μ (H ψ)

theorem FirstOrderOracle.toFunctional_def {m : ℕ} (A : FirstOrderOracle m) :
    A.toFunctional = fun k θ ψ μ H ↦ A k θ ψ μ (H ψ) := by
  delta FirstOrderOracle.toFunctional; rfl

@[simp, grind =]
theorem FirstOrderOracle.toFunctional_apply {m : ℕ} (A : FirstOrderOracle m) (k : ℕ)
    (θ ψ : ℝ) (μ : EuclideanSpace ℝ (Fin m)) (H : ℝ → ℝ) :
    A.toFunctional k θ ψ μ H = A k θ ψ μ (H ψ) := by
  rw [FirstOrderOracle.toFunctional_def]

/-- Open-loop trajectory of a `FirstOrderOracle` driven by scalar derivatives `d' : ℕ → ℝ`. -/
def oracleSeq {m : ℕ} (A : FirstOrderOracle m) (θ₀ ψ₀ : ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin m)) (d' : ℕ → ℝ) : ℕ → ℝ × ℝ × EuclideanSpace ℝ (Fin m)
  | 0 => (θ₀, ψ₀, μ₀)
  | k + 1 =>
    let s := oracleSeq A θ₀ ψ₀ μ₀ d' k
    A k s.1 s.2.1 s.2.2 (d' k)

theorem oracleSeq_def {m : ℕ} (A : FirstOrderOracle m) (θ₀ ψ₀ : ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin m)) (d' : ℕ → ℝ) (k : ℕ) :
    oracleSeq A θ₀ ψ₀ μ₀ d' k =
      if k = 0 then (θ₀, ψ₀, μ₀)
      else
        let s := oracleSeq A θ₀ ψ₀ μ₀ d' (k - 1)
        A (k - 1) s.1 s.2.1 s.2.2 (d' (k - 1)) := by
  cases k <;> rfl

@[simp, grind =]
theorem oracleSeq_zero {m : ℕ} (A : FirstOrderOracle m) (θ₀ ψ₀ : ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin m)) (d' : ℕ → ℝ) :
    oracleSeq A θ₀ ψ₀ μ₀ d' 0 = (θ₀, ψ₀, μ₀) := by
  rw [oracleSeq_def]; simp

@[simp, grind =]
theorem oracleSeq_succ {m : ℕ} (A : FirstOrderOracle m) (θ₀ ψ₀ : ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin m)) (d' : ℕ → ℝ) (k : ℕ) :
    oracleSeq A θ₀ ψ₀ μ₀ d' (k + 1) =
      let s := oracleSeq A θ₀ ψ₀ μ₀ d' k
      A k s.1 s.2.1 s.2.2 (d' k) := by
  rw [oracleSeq_def]; simp

/-- Closed-loop trajectory of a `FirstOrderOracle` on `F : ℝ → ℝ` querying `deriv F` at `ψ_k`. -/
noncomputable def oracleFunSeq {m : ℕ} (A : FirstOrderOracle m) (θ₀ ψ₀ : ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin m)) (F : ℝ → ℝ) : ℕ → ℝ × ℝ × EuclideanSpace ℝ (Fin m)
  | 0 => (θ₀, ψ₀, μ₀)
  | k + 1 =>
    let s := oracleFunSeq A θ₀ ψ₀ μ₀ F k
    A k s.1 s.2.1 s.2.2 (deriv F s.2.1)

theorem oracleFunSeq_def {m : ℕ} (A : FirstOrderOracle m) (θ₀ ψ₀ : ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin m)) (F : ℝ → ℝ) (k : ℕ) :
    oracleFunSeq A θ₀ ψ₀ μ₀ F k =
      if k = 0 then (θ₀, ψ₀, μ₀)
      else
        let s := oracleFunSeq A θ₀ ψ₀ μ₀ F (k - 1)
        A (k - 1) s.1 s.2.1 s.2.2 (deriv F s.2.1) := by
  cases k <;> rfl

@[simp, grind =]
theorem oracleFunSeq_zero {m : ℕ} (A : FirstOrderOracle m) (θ₀ ψ₀ : ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin m)) (F : ℝ → ℝ) :
    oracleFunSeq A θ₀ ψ₀ μ₀ F 0 = (θ₀, ψ₀, μ₀) := by
  rw [oracleFunSeq_def]; simp

@[simp, grind =]
theorem oracleFunSeq_succ {m : ℕ} (A : FirstOrderOracle m) (θ₀ ψ₀ : ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin m)) (F : ℝ → ℝ) (k : ℕ) :
    oracleFunSeq A θ₀ ψ₀ μ₀ F (k + 1) =
      let s := oracleFunSeq A θ₀ ψ₀ μ₀ F k
      A k s.1 s.2.1 s.2.2 (deriv F s.2.1) := by
  rw [oracleFunSeq_def]; simp

/-- Gradient formulation of the closed-loop recurrence for `oracleFunSeq`. -/
theorem oracleFunSeq_succ_gradient {m : ℕ} (A : FirstOrderOracle m) (θ₀ ψ₀ : ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin m)) (F : ℝ → ℝ) (k : ℕ) :
    oracleFunSeq A θ₀ ψ₀ μ₀ F (k + 1) =
      let s := oracleFunSeq A θ₀ ψ₀ μ₀ F k
      A k s.1 s.2.1 s.2.2 (∇ F s.2.1) := by
  rw [oracleFunSeq_succ]; dsimp only; rw [gradient_eq_deriv']

/-- Open-loop trajectory of a `FunctionalOracle` driven by constant functions `fun _ ↦ d' k`. -/
def functionalOracleSeq {m : ℕ} (B : FunctionalOracle m) (θ₀ ψ₀ : ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin m)) (d' : ℕ → ℝ) : ℕ → ℝ × ℝ × EuclideanSpace ℝ (Fin m)
  | 0 => (θ₀, ψ₀, μ₀)
  | k + 1 =>
    let s := functionalOracleSeq B θ₀ ψ₀ μ₀ d' k
    B k s.1 s.2.1 s.2.2 (fun _ ↦ d' k)

theorem functionalOracleSeq_def {m : ℕ} (B : FunctionalOracle m) (θ₀ ψ₀ : ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin m)) (d' : ℕ → ℝ) (k : ℕ) :
    functionalOracleSeq B θ₀ ψ₀ μ₀ d' k =
      if k = 0 then (θ₀, ψ₀, μ₀)
      else
        let s := functionalOracleSeq B θ₀ ψ₀ μ₀ d' (k - 1)
        B (k - 1) s.1 s.2.1 s.2.2 (fun _ ↦ d' (k - 1)) := by
  cases k <;> rfl

@[simp, grind =]
theorem functionalOracleSeq_zero {m : ℕ} (B : FunctionalOracle m) (θ₀ ψ₀ : ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin m)) (d' : ℕ → ℝ) :
    functionalOracleSeq B θ₀ ψ₀ μ₀ d' 0 = (θ₀, ψ₀, μ₀) := by
  rw [functionalOracleSeq_def]; simp

@[simp, grind =]
theorem functionalOracleSeq_succ {m : ℕ} (B : FunctionalOracle m) (θ₀ ψ₀ : ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin m)) (d' : ℕ → ℝ) (k : ℕ) :
    functionalOracleSeq B θ₀ ψ₀ μ₀ d' (k + 1) =
      let s := functionalOracleSeq B θ₀ ψ₀ μ₀ d' k
      B k s.1 s.2.1 s.2.2 (fun _ ↦ d' k) := by
  rw [functionalOracleSeq_def]; simp

@[simp, grind =]
theorem functionalOracleSeq_toFunctional {m : ℕ} (A : FirstOrderOracle m) (θ₀ ψ₀ : ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin m)) (d' : ℕ → ℝ) (k : ℕ) :
    functionalOracleSeq A.toFunctional θ₀ ψ₀ μ₀ d' k = oracleSeq A θ₀ ψ₀ μ₀ d' k := by
  induction k with
  | zero => simp
  | succ n ih => simp [ih]

/-- Closed-loop trajectory of a `FunctionalOracle` on `F : ℝ → ℝ` passing `deriv F`. -/
noncomputable def functionalOracleFunSeq {m : ℕ} (B : FunctionalOracle m) (θ₀ ψ₀ : ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin m)) (F : ℝ → ℝ) : ℕ → ℝ × ℝ × EuclideanSpace ℝ (Fin m)
  | 0 => (θ₀, ψ₀, μ₀)
  | k + 1 =>
    let s := functionalOracleFunSeq B θ₀ ψ₀ μ₀ F k
    B k s.1 s.2.1 s.2.2 (deriv F)

theorem functionalOracleFunSeq_def {m : ℕ} (B : FunctionalOracle m) (θ₀ ψ₀ : ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin m)) (F : ℝ → ℝ) (k : ℕ) :
    functionalOracleFunSeq B θ₀ ψ₀ μ₀ F k =
      if k = 0 then (θ₀, ψ₀, μ₀)
      else
        let s := functionalOracleFunSeq B θ₀ ψ₀ μ₀ F (k - 1)
        B (k - 1) s.1 s.2.1 s.2.2 (deriv F) := by
  cases k <;> rfl

@[simp, grind =]
theorem functionalOracleFunSeq_zero {m : ℕ} (B : FunctionalOracle m) (θ₀ ψ₀ : ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin m)) (F : ℝ → ℝ) :
    functionalOracleFunSeq B θ₀ ψ₀ μ₀ F 0 = (θ₀, ψ₀, μ₀) := by
  rw [functionalOracleFunSeq_def]; simp

@[simp, grind =]
theorem functionalOracleFunSeq_succ {m : ℕ} (B : FunctionalOracle m) (θ₀ ψ₀ : ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin m)) (F : ℝ → ℝ) (k : ℕ) :
    functionalOracleFunSeq B θ₀ ψ₀ μ₀ F (k + 1) =
      let s := functionalOracleFunSeq B θ₀ ψ₀ μ₀ F k
      B k s.1 s.2.1 s.2.2 (deriv F) := by
  rw [functionalOracleFunSeq_def]; simp

/-- Gradient formulation of the closed-loop recurrence for `functionalOracleFunSeq`. -/
theorem functionalOracleFunSeq_succ_gradient {m : ℕ} (B : FunctionalOracle m) (θ₀ ψ₀ : ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin m)) (F : ℝ → ℝ) (k : ℕ) :
    functionalOracleFunSeq B θ₀ ψ₀ μ₀ F (k + 1) =
      let s := functionalOracleFunSeq B θ₀ ψ₀ μ₀ F k
      B k s.1 s.2.1 s.2.2 (∇ F) := by
  rw [functionalOracleFunSeq_succ, show ∇ F = deriv F from funext fun _ ↦ gradient_eq_deriv']

@[simp, grind =]
theorem functionalOracleFunSeq_toFunctional {m : ℕ} (A : FirstOrderOracle m) (θ₀ ψ₀ : ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin m)) (F : ℝ → ℝ) (k : ℕ) :
    functionalOracleFunSeq A.toFunctional θ₀ ψ₀ μ₀ F k = oracleFunSeq A θ₀ ψ₀ μ₀ F k := by
  induction k with
  | zero => simp
  | succ n ih => rw [functionalOracleFunSeq_succ, oracleFunSeq_succ, ih,
      FirstOrderOracle.toFunctional_apply]

end OracleFramework

/-! ### 2. Structural OFFO conditions -/

section Conditions

/-- Pointwise output invariance for a `FirstOrderOracle` when `H₁ ψ = H₂ ψ`. -/
def SatisfiesOutputSame {m : ℕ} (A : FirstOrderOracle m) : Prop :=
  ∀ (k : ℕ) (θ ψ : ℝ) (μ : EuclideanSpace ℝ (Fin m)) (H₁ H₂ : ℝ → ℝ),
    H₁ ψ = H₂ ψ → A k θ ψ μ (H₁ ψ) = A k θ ψ μ (H₂ ψ)

theorem satisfiesOutputSame_def {m : ℕ} (A : FirstOrderOracle m) :
    SatisfiesOutputSame A =
      (∀ (k : ℕ) (θ ψ : ℝ) (μ : EuclideanSpace ℝ (Fin m)) (H₁ H₂ : ℝ → ℝ),
        H₁ ψ = H₂ ψ → A k θ ψ μ (H₁ ψ) = A k θ ψ μ (H₂ ψ)) := by
  delta SatisfiesOutputSame; rfl

@[simp, grind =]
theorem satisfiesOutputSame_iff {m : ℕ} {A : FirstOrderOracle m} :
    SatisfiesOutputSame A ↔
      ∀ (k : ℕ) (θ ψ : ℝ) (μ : EuclideanSpace ℝ (Fin m)) (H₁ H₂ : ℝ → ℝ),
        H₁ ψ = H₂ ψ → A k θ ψ μ (H₁ ψ) = A k θ ψ μ (H₂ ψ) := by
  rw [satisfiesOutputSame_def]

/-- Every pointwise `FirstOrderOracle` satisfies `SatisfiesOutputSame`. -/
theorem satisfiesOutputSame_firstOrderOracle {m : ℕ} (A : FirstOrderOracle m) :
    SatisfiesOutputSame A :=
  fun _ _ _ _ _ _ h ↦ congrArg (A _ _ _ _) h

/-- Functional output-invariance condition: `B k θ ψ μ H` depends on `H` only through `H ψ`. -/
def SatisfiesFunctionalOutputSame {m : ℕ} (B : FunctionalOracle m) : Prop :=
  ∀ (k : ℕ) (θ ψ : ℝ) (μ : EuclideanSpace ℝ (Fin m)) (H₁ H₂ : ℝ → ℝ),
    H₁ ψ = H₂ ψ → B k θ ψ μ H₁ = B k θ ψ μ H₂

theorem satisfiesFunctionalOutputSame_def {m : ℕ} (B : FunctionalOracle m) :
    SatisfiesFunctionalOutputSame B =
      (∀ (k : ℕ) (θ ψ : ℝ) (μ : EuclideanSpace ℝ (Fin m)) (H₁ H₂ : ℝ → ℝ),
        H₁ ψ = H₂ ψ → B k θ ψ μ H₁ = B k θ ψ μ H₂) := by
  delta SatisfiesFunctionalOutputSame; rfl

@[simp, grind =]
theorem satisfiesFunctionalOutputSame_iff {m : ℕ} {B : FunctionalOracle m} :
    SatisfiesFunctionalOutputSame B ↔
      ∀ (k : ℕ) (θ ψ : ℝ) (μ : EuclideanSpace ℝ (Fin m)) (H₁ H₂ : ℝ → ℝ),
        H₁ ψ = H₂ ψ → B k θ ψ μ H₁ = B k θ ψ μ H₂ := by
  rw [satisfiesFunctionalOutputSame_def]

/-- Every lifted `FirstOrderOracle` satisfies `SatisfiesFunctionalOutputSame`. -/
theorem satisfiesFunctionalOutputSame_toFunctional {m : ℕ} (A : FirstOrderOracle m) :
    SatisfiesFunctionalOutputSame A.toFunctional := by
  rw [satisfiesFunctionalOutputSame_iff]
  intro k θ ψ μ H₁ H₂ h
  simp [h]

/-- `SatisfiesFunctionalOutputSame B` holds iff `B` factors through evaluation at `ψ` via a
`FirstOrderOracle`. -/
theorem satisfiesFunctionalOutputSame_iff_exists_firstOrderOracle {m : ℕ}
    {B : FunctionalOracle m} :
    SatisfiesFunctionalOutputSame B ↔
      ∃ A : FirstOrderOracle m, ∀ k θ ψ μ H, B k θ ψ μ H = A k θ ψ μ (H ψ) := by
  rw [satisfiesFunctionalOutputSame_iff]
  constructor
  · intro hB
    exact ⟨fun k θ ψ μ d ↦ B k θ ψ μ (fun _ ↦ d), fun k θ ψ μ H ↦ hB k θ ψ μ H (fun _ ↦ H ψ) rfl⟩
  · rintro ⟨A, hA⟩ k θ ψ μ H₁ H₂ hEq
    rw [hA, hA, hEq]

/-- Existence of an open-loop sequence `d' : ℕ → ℝ` driving `A` along strictly increasing
unbounded primary and ancillary iterate streams. -/
def SatisfiesIterateDiverging {m : ℕ} (A : FirstOrderOracle m) (θ₀ ψ₀ : ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin m)) : Prop :=
  ∃ d' : ℕ → ℝ, StrictMono (fun k ↦ (oracleSeq A θ₀ ψ₀ μ₀ d' k).1) ∧
    Tendsto (fun k ↦ (oracleSeq A θ₀ ψ₀ μ₀ d' k).1) atTop atTop ∧
    StrictMono (fun k ↦ (oracleSeq A θ₀ ψ₀ μ₀ d' k).2.1) ∧
    Tendsto (fun k ↦ (oracleSeq A θ₀ ψ₀ μ₀ d' k).2.1) atTop atTop

theorem satisfiesIterateDiverging_def {m : ℕ} (A : FirstOrderOracle m) (θ₀ ψ₀ : ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin m)) :
    SatisfiesIterateDiverging A θ₀ ψ₀ μ₀ =
      (∃ d' : ℕ → ℝ, StrictMono (fun k ↦ (oracleSeq A θ₀ ψ₀ μ₀ d' k).1) ∧
        Tendsto (fun k ↦ (oracleSeq A θ₀ ψ₀ μ₀ d' k).1) atTop atTop ∧
        StrictMono (fun k ↦ (oracleSeq A θ₀ ψ₀ μ₀ d' k).2.1) ∧
        Tendsto (fun k ↦ (oracleSeq A θ₀ ψ₀ μ₀ d' k).2.1) atTop atTop) := by
  delta SatisfiesIterateDiverging; rfl

@[simp, grind =]
theorem satisfiesIterateDiverging_iff {m : ℕ} {A : FirstOrderOracle m} {θ₀ ψ₀ : ℝ}
    {μ₀ : EuclideanSpace ℝ (Fin m)} :
    SatisfiesIterateDiverging A θ₀ ψ₀ μ₀ ↔
      ∃ d' : ℕ → ℝ, StrictMono (fun k ↦ (oracleSeq A θ₀ ψ₀ μ₀ d' k).1) ∧
        Tendsto (fun k ↦ (oracleSeq A θ₀ ψ₀ μ₀ d' k).1) atTop atTop ∧
        StrictMono (fun k ↦ (oracleSeq A θ₀ ψ₀ μ₀ d' k).2.1) ∧
        Tendsto (fun k ↦ (oracleSeq A θ₀ ψ₀ μ₀ d' k).2.1) atTop atTop := by
  rw [satisfiesIterateDiverging_def]

/-- Functional-oracle counterpart of `SatisfiesIterateDiverging` along `functionalOracleSeq`. -/
def SatisfiesFunctionalIterateDiverging {m : ℕ} (B : FunctionalOracle m) (θ₀ ψ₀ : ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin m)) : Prop :=
  ∃ d' : ℕ → ℝ, StrictMono (fun k ↦ (functionalOracleSeq B θ₀ ψ₀ μ₀ d' k).1) ∧
    Tendsto (fun k ↦ (functionalOracleSeq B θ₀ ψ₀ μ₀ d' k).1) atTop atTop ∧
    StrictMono (fun k ↦ (functionalOracleSeq B θ₀ ψ₀ μ₀ d' k).2.1) ∧
    Tendsto (fun k ↦ (functionalOracleSeq B θ₀ ψ₀ μ₀ d' k).2.1) atTop atTop

theorem satisfiesFunctionalIterateDiverging_def {m : ℕ} (B : FunctionalOracle m) (θ₀ ψ₀ : ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin m)) :
    SatisfiesFunctionalIterateDiverging B θ₀ ψ₀ μ₀ =
      (∃ d' : ℕ → ℝ, StrictMono (fun k ↦ (functionalOracleSeq B θ₀ ψ₀ μ₀ d' k).1) ∧
        Tendsto (fun k ↦ (functionalOracleSeq B θ₀ ψ₀ μ₀ d' k).1) atTop atTop ∧
        StrictMono (fun k ↦ (functionalOracleSeq B θ₀ ψ₀ μ₀ d' k).2.1) ∧
        Tendsto (fun k ↦ (functionalOracleSeq B θ₀ ψ₀ μ₀ d' k).2.1) atTop atTop) := by
  delta SatisfiesFunctionalIterateDiverging; rfl

@[simp, grind =]
theorem satisfiesFunctionalIterateDiverging_iff {m : ℕ} {B : FunctionalOracle m} {θ₀ ψ₀ : ℝ}
    {μ₀ : EuclideanSpace ℝ (Fin m)} :
    SatisfiesFunctionalIterateDiverging B θ₀ ψ₀ μ₀ ↔
      ∃ d' : ℕ → ℝ, StrictMono (fun k ↦ (functionalOracleSeq B θ₀ ψ₀ μ₀ d' k).1) ∧
        Tendsto (fun k ↦ (functionalOracleSeq B θ₀ ψ₀ μ₀ d' k).1) atTop atTop ∧
        StrictMono (fun k ↦ (functionalOracleSeq B θ₀ ψ₀ μ₀ d' k).2.1) ∧
        Tendsto (fun k ↦ (functionalOracleSeq B θ₀ ψ₀ μ₀ d' k).2.1) atTop atTop := by
  rw [satisfiesFunctionalIterateDiverging_def]

theorem satisfiesFunctionalIterateDiverging_toFunctional_iff {m : ℕ} (A : FirstOrderOracle m)
    (θ₀ ψ₀ : ℝ) (μ₀ : EuclideanSpace ℝ (Fin m)) :
    SatisfiesFunctionalIterateDiverging A.toFunctional θ₀ ψ₀ μ₀ ↔
      SatisfiesIterateDiverging A θ₀ ψ₀ μ₀ := by
  simp [satisfiesFunctionalIterateDiverging_iff, satisfiesIterateDiverging_iff]

end Conditions

/-! ### 3. Examples of OFFO algorithms and motivating convex smooth objective -/

section Examples

private lemma not_summable_inv_add_one : ¬ Summable (fun i : ℕ ↦ (1 : ℝ) / ((i : ℝ) + 1)) := by
  intro hsum
  apply Real.not_summable_one_div_natCast
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) (hsum.mul_left 2)
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have hpos_n : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn1
    rw [show 2 * (1 / ((n : ℝ) + 1)) = 2 / ((n : ℝ) + 1) by ring,
      div_le_div_iff₀ hpos_n (by positivity)]
    linarith

/-- Gradient descent with pre-specified step-size schedule `μSeq : ℕ → ℝ` modeled as a
`FirstOrderOracle 1`. -/
noncomputable def diminishingGDOracle (μSeq : ℕ → ℝ) : FirstOrderOracle 1 :=
  fun k θ _ μ d ↦ (θ - μ 0 * d, θ - μ 0 * d, WithLp.toLp 2 ![μSeq (k + 1)])

theorem diminishingGDOracle_def (μSeq : ℕ → ℝ) :
    diminishingGDOracle μSeq =
      fun k θ _ μ d ↦ (θ - μ 0 * d, θ - μ 0 * d, WithLp.toLp 2 ![μSeq (k + 1)]) := by
  delta diminishingGDOracle; rfl

@[simp, grind =]
theorem diminishingGDOracle_apply (μSeq : ℕ → ℝ) (k : ℕ) (θ ψ : ℝ)
    (μ : EuclideanSpace ℝ (Fin 1)) (d : ℝ) :
    diminishingGDOracle μSeq k θ ψ μ d =
      (θ - μ 0 * d, θ - μ 0 * d, WithLp.toLp 2 ![μSeq (k + 1)]) := by
  rw [diminishingGDOracle_def]

/-- `diminishingGDOracle` satisfies `SatisfiesOutputSame`. -/
theorem satisfiesOutputSame_diminishingGDOracle (μSeq : ℕ → ℝ) :
    SatisfiesOutputSame (diminishingGDOracle μSeq) :=
  satisfiesOutputSame_firstOrderOracle _

/-- Closed-form open-loop iterates of `diminishingGDOracle μSeq` under `d' k = -1`. -/
theorem oracleSeq_diminishingGDOracle_neg_one {μSeq : ℕ → ℝ} {θ₀ : ℝ}
    {μ₀ : EuclideanSpace ℝ (Fin 1)} (hμ₀ : μ₀ 0 = μSeq 0) (k : ℕ) :
    (oracleSeq (diminishingGDOracle μSeq) θ₀ θ₀ μ₀ (fun _ ↦ -1) k).1 =
        θ₀ + ∑ i ∈ Finset.range k, μSeq i ∧
      (oracleSeq (diminishingGDOracle μSeq) θ₀ θ₀ μ₀ (fun _ ↦ -1) k).2.1 =
        θ₀ + ∑ i ∈ Finset.range k, μSeq i ∧
      (oracleSeq (diminishingGDOracle μSeq) θ₀ θ₀ μ₀ (fun _ ↦ -1) k).2.2 0 = μSeq k := by
  induction k with
  | zero => simp [hμ₀]
  | succ n ih =>
    rcases ih with ⟨hθ, _, hμ⟩
    simp only [oracleSeq_succ, diminishingGDOracle_apply, Finset.sum_range_succ,
      WithLp.ofLp_toLp, Matrix.cons_val_zero]
    refine ⟨by linarith, by linarith, trivial⟩

/-- Gradient descent with positive non-summable step sizes satisfies
`SatisfiesIterateDiverging`. -/
theorem satisfiesIterateDiverging_diminishingGDOracle {μSeq : ℕ → ℝ} {θ₀ : ℝ}
    {μ₀ : EuclideanSpace ℝ (Fin 1)} (hμ₀ : μ₀ 0 = μSeq 0) (hpos : ∀ k, 0 < μSeq k)
    (hnsum : ¬ Summable μSeq) :
    SatisfiesIterateDiverging (diminishingGDOracle μSeq) θ₀ θ₀ μ₀ := by
  rw [satisfiesIterateDiverging_iff]
  have hθ : (fun k ↦ (oracleSeq (diminishingGDOracle μSeq) θ₀ θ₀ μ₀ (fun _ ↦ -1) k).1) =
      fun k ↦ θ₀ + ∑ i ∈ Finset.range k, μSeq i :=
    funext fun k ↦ (oracleSeq_diminishingGDOracle_neg_one hμ₀ k).1
  have hψ : (fun k ↦ (oracleSeq (diminishingGDOracle μSeq) θ₀ θ₀ μ₀ (fun _ ↦ -1) k).2.1) =
      fun k ↦ θ₀ + ∑ i ∈ Finset.range k, μSeq i :=
    funext fun k ↦ (oracleSeq_diminishingGDOracle_neg_one hμ₀ k).2.1
  have hmono : StrictMono (fun k ↦ θ₀ + ∑ i ∈ Finset.range k, μSeq i) :=
    strictMono_nat_of_lt_succ fun k ↦ by rw [Finset.sum_range_succ]; linarith [hpos k]
  have htop : Tendsto (fun k ↦ θ₀ + ∑ i ∈ Finset.range k, μSeq i) atTop atTop :=
    tendsto_atTop_add_const_left atTop θ₀
      ((not_summable_iff_tendsto_nat_atTop_of_nonneg fun k ↦ (hpos k).le).mp hnsum)
  exact ⟨fun _ ↦ -1, hθ ▸ hmono, hθ ▸ htop, hψ ▸ hmono, hψ ▸ htop⟩

/-- Harmonic step-size specialization `μSeq k = 1 / (k + 1)` for `diminishingGDOracle`. -/
theorem satisfiesIterateDiverging_diminishingGDOracle_inv_succ (θ₀ : ℝ) :
    SatisfiesIterateDiverging (diminishingGDOracle (fun k : ℕ ↦ 1 / ((k : ℝ) + 1))) θ₀ θ₀
      (WithLp.toLp 2 ![1]) :=
  satisfiesIterateDiverging_diminishingGDOracle (by simp) (fun _ ↦ by positivity)
    not_summable_inv_add_one

/-- One-dimensional WNGrad method modeled as a `FirstOrderOracle 1`. -/
noncomputable def wngradOracle : FirstOrderOracle 1 :=
  fun _ θ _ μ d ↦ (θ - (μ 0)⁻¹ * d, θ - (μ 0)⁻¹ * d, WithLp.toLp 2 ![μ 0 + d ^ 2 / μ 0])

theorem wngradOracle_def :
    wngradOracle =
      fun _ θ _ μ d ↦ (θ - (μ 0)⁻¹ * d, θ - (μ 0)⁻¹ * d, WithLp.toLp 2 ![μ 0 + d ^ 2 / μ 0]) := by
  delta wngradOracle; rfl

@[simp, grind =]
theorem wngradOracle_apply (k : ℕ) (θ ψ : ℝ) (μ : EuclideanSpace ℝ (Fin 1)) (d : ℝ) :
    wngradOracle k θ ψ μ d =
      (θ - (μ 0)⁻¹ * d, θ - (μ 0)⁻¹ * d, WithLp.toLp 2 ![μ 0 + d ^ 2 / μ 0]) := by
  rw [wngradOracle_def]

/-- `wngradOracle` satisfies `SatisfiesOutputSame`. -/
theorem satisfiesOutputSame_wngradOracle : SatisfiesOutputSame wngradOracle :=
  satisfiesOutputSame_firstOrderOracle _

/-- Sum representation and linear bounds `1 ≤ μ_k 0 ≤ k + 1` for `wngradOracle` under
`d' k = -1`. -/
theorem oracleSeq_wngradOracle_neg_one_bounds (k : ℕ) :
    let orb := oracleSeq wngradOracle 0 0 (WithLp.toLp 2 ![1]) (fun _ ↦ -1)
    (orb k).1 = ∑ i ∈ Finset.range k, ((orb i).2.2 0)⁻¹ ∧
      (orb k).2.1 = (orb k).1 ∧ 1 ≤ (orb k).2.2 0 ∧ (orb k).2.2 0 ≤ (k : ℝ) + 1 := by
  induction k with
  | zero => simp
  | succ n ih =>
    rcases ih with ⟨hθ, _, hge1, hle⟩
    set μn := (oracleSeq wngradOracle 0 0 (WithLp.toLp 2 ![1]) (fun _ ↦ -1) n).2.2 0
    have hpos : 0 < μn := lt_of_lt_of_le zero_lt_one hge1
    have hinv_le : μn⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge1
    have hinv_pos : 0 < μn⁻¹ := inv_pos.mpr hpos
    simp only [oracleSeq_succ, wngradOracle_apply, Finset.sum_range_succ, WithLp.ofLp_toLp,
      Matrix.cons_val_zero]
    refine ⟨by linarith, trivial, ?_, ?_⟩
    · rw [neg_one_sq, one_div]; linarith
    · rw [neg_one_sq, one_div]; push_cast; linarith

/-- `wngradOracle` satisfies `SatisfiesIterateDiverging` from `(0, 0, ![1])`. -/
theorem satisfiesIterateDiverging_wngradOracle :
    SatisfiesIterateDiverging wngradOracle 0 0 (WithLp.toLp 2 ![1]) := by
  rw [satisfiesIterateDiverging_iff]
  set orb := oracleSeq wngradOracle 0 0 (WithLp.toLp 2 ![1]) (fun _ ↦ -1)
  have hθ_eq_ψ : (fun k ↦ (orb k).2.1) = fun k ↦ (orb k).1 :=
    funext fun k ↦ (oracleSeq_wngradOracle_neg_one_bounds k).2.1
  have hmono : StrictMono (fun k ↦ (orb k).1) := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    rw [(oracleSeq_wngradOracle_neg_one_bounds k).1,
      (oracleSeq_wngradOracle_neg_one_bounds (k + 1)).1, Finset.sum_range_succ]
    linarith [inv_pos.mpr (lt_of_lt_of_le zero_lt_one
      (oracleSeq_wngradOracle_neg_one_bounds k).2.2.1)]
  have htop : Tendsto (fun k ↦ (orb k).1) atTop atTop := by
    refine tendsto_atTop_mono (fun k ↦ ?_)
      ((not_summable_iff_tendsto_nat_atTop_of_nonneg fun _ ↦ by positivity).mp
        not_summable_inv_add_one)
    rw [(oracleSeq_wngradOracle_neg_one_bounds k).1]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [one_div]
    exact inv_anti₀ (lt_of_lt_of_le zero_lt_one (oracleSeq_wngradOracle_neg_one_bounds i).2.2.1)
      (oracleSeq_wngradOracle_neg_one_bounds i).2.2.2
  exact ⟨fun _ ↦ -1, hmono, htop, hθ_eq_ψ ▸ hmono, hθ_eq_ψ ▸ htop⟩

/-- Verbatim single-scalar-state Barzilai–Borwein functional display querying `H` at both `θ`
and `θ - μ 0 * H θ`. -/
noncomputable def bbLiteralFunctional : FunctionalOracle 1 :=
  fun _ θ _ μ H ↦
    (θ - μ 0 * H θ, θ - μ 0 * H θ,
      WithLp.toLp 2 ![(μ 0 * H θ) ^ 2 / (-μ 0 * H θ * (H (θ - μ 0 * H θ) - H θ))])

theorem bbLiteralFunctional_def :
    bbLiteralFunctional =
      fun _ θ _ μ H ↦
        (θ - μ 0 * H θ, θ - μ 0 * H θ,
          WithLp.toLp 2 ![(μ 0 * H θ) ^ 2 / (-μ 0 * H θ * (H (θ - μ 0 * H θ) - H θ))]) := by
  delta bbLiteralFunctional; rfl

@[simp, grind =]
theorem bbLiteralFunctional_apply (k : ℕ) (θ ψ : ℝ) (μ : EuclideanSpace ℝ (Fin 1))
    (H : ℝ → ℝ) :
    bbLiteralFunctional k θ ψ μ H =
      (θ - μ 0 * H θ, θ - μ 0 * H θ,
        WithLp.toLp 2 ![(μ 0 * H θ) ^ 2 / (-μ 0 * H θ * (H (θ - μ 0 * H θ) - H θ))]) := by
  rw [bbLiteralFunctional_def]

private lemma quad_div_properties {c : ℝ} (hc : 2 ≤ c) :
    let F : ℝ → ℝ := fun x ↦ -x + x ^ 2 / c
    deriv F = (fun x ↦ -1 + 2 * x / c) ∧ IsLocallyLipSmooth F ∧
      IsLowerBounded F (-c / 4) ∧ StrictConvexOn ℝ Set.univ F := by
  intro F
  have hc_pos : 0 < c := by linarith
  have hd : ∀ x, HasDerivAt F (-1 + 2 * x / c) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ -t) (-1) x := (hasDerivAt_id x).neg
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / c) (2 * x / c) x := by
      simpa [pow_one] using ((hasDerivAt_pow 2 x).div_const c)
    exact h1.add h2
  have hderiv : deriv F = fun x ↦ -1 + 2 * x / c := funext fun x ↦ (hd x).deriv
  have hdiff : Differentiable ℝ F := fun x ↦ (hd x).differentiableAt
  have hlip : LipschitzWith 1 (deriv F) := by
    rw [hderiv, lipschitzWith_iff_dist_le_mul]
    intro x y
    simp only [NNReal.coe_one, one_mul, Real.dist_eq]
    rw [show -1 + 2 * x / c - (-1 + 2 * y / c) = 2 * (x - y) / c by ring, abs_div, abs_mul,
      abs_of_pos two_pos, abs_of_pos hc_pos, div_le_iff₀ hc_pos]
    nlinarith [abs_nonneg (x - y)]
  have hsm : IsLocallyLipSmooth F := by
    rw [isLocallyLipSmooth_iff, show ∇ F = deriv F from funext fun _ ↦ gradient_eq_deriv']
    exact ⟨hdiff, hlip.locallyLipschitz⟩
  have hlb : IsLowerBounded F (-c / 4) := by
    rw [isLowerBounded_iff]
    refine ⟨hdiff.continuous, fun x ↦ ?_⟩
    have hsq : 0 ≤ (x - c / 2) ^ 2 / c := div_nonneg (sq_nonneg _) hc_pos.le
    have hid : -x + x ^ 2 / c - (-c / 4) = (x - c / 2) ^ 2 / c := by
      field_simp [hc_pos.ne']; ring
    change -c / 4 ≤ -x + x ^ 2 / c
    linarith
  have hsc : StrictConvexOn ℝ Set.univ F := by
    refine StrictMonoOn.strictConvexOn_of_deriv convex_univ hdiff.continuous.continuousOn ?_
    intro x _ y _ hxy
    rw [hderiv]; dsimp only
    linarith [div_lt_div_of_pos_right (show 2 * x < 2 * y by linarith) hc_pos]
  exact ⟨hderiv, hsm, hlb, hsc⟩

/-- Real-carrier counterexample showing `bbLiteralFunctional` violates
`SatisfiesFunctionalOutputSame` on smooth, lower-bounded, strictly convex quadratics
`F₁(x) = -x + x^2 / 4` and `F₂(x) = -x + x^2 / 8` with `deriv F₁ 0 = deriv F₂ 0 = -1` yet
distinct positive Barzilai–Borwein step sizes `2 ≠ 4`. -/
theorem not_satisfiesFunctionalOutputSame_bbLiteralFunctional :
    let F₁ : ℝ → ℝ := fun x ↦ -x + x ^ 2 / 4
    let F₂ : ℝ → ℝ := fun x ↦ -x + x ^ 2 / 8
    let μ₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    IsLocallyLipSmooth F₁ ∧ IsLowerBounded F₁ (-1) ∧ StrictConvexOn ℝ Set.univ F₁ ∧
      IsLocallyLipSmooth F₂ ∧ IsLowerBounded F₂ (-2) ∧ StrictConvexOn ℝ Set.univ F₂ ∧
      deriv F₁ 0 = -1 ∧ deriv F₂ 0 = -1 ∧
      (bbLiteralFunctional 0 0 0 μ₀ (deriv F₁)).2.2 0 = 2 ∧
      (bbLiteralFunctional 0 0 0 μ₀ (deriv F₂)).2.2 0 = 4 ∧
      bbLiteralFunctional 0 0 0 μ₀ (deriv F₁) ≠
        bbLiteralFunctional 0 0 0 μ₀ (deriv F₂) ∧
      ¬ SatisfiesFunctionalOutputSame bbLiteralFunctional := by
  intro F₁ F₂ μ₀
  obtain ⟨hd₁, hsm₁, hlb₁, hsc₁⟩ := quad_div_properties (c := 4) (by norm_num)
  obtain ⟨hd₂, hsm₂, hlb₂, hsc₂⟩ := quad_div_properties (c := 8) (by norm_num)
  rw [show (-4 : ℝ) / 4 = -1 by norm_num] at hlb₁
  rw [show (-8 : ℝ) / 4 = -2 by norm_num] at hlb₂
  have hd₁0 : deriv F₁ 0 = -1 := by rw [hd₁]; norm_num
  have hd₂0 : deriv F₂ 0 = -1 := by rw [hd₂]; norm_num
  have hbb₁ : (bbLiteralFunctional 0 0 0 μ₀ (deriv F₁)).2.2 0 = 2 := by
    change (bbLiteralFunctional 0 0 0 μ₀ (deriv (fun x ↦ -x + x ^ 2 / 4))).2.2 0 = 2
    rw [bbLiteralFunctional_apply, hd₁]; simp [μ₀]; norm_num
  have hbb₂ : (bbLiteralFunctional 0 0 0 μ₀ (deriv F₂)).2.2 0 = 4 := by
    change (bbLiteralFunctional 0 0 0 μ₀ (deriv (fun x ↦ -x + x ^ 2 / 8))).2.2 0 = 4
    rw [bbLiteralFunctional_apply, hd₂]; simp [μ₀]; norm_num
  have hne : bbLiteralFunctional 0 0 0 μ₀ (deriv F₁) ≠
      bbLiteralFunctional 0 0 0 μ₀ (deriv F₂) := fun heq ↦ by
    have hval := congrArg (fun p ↦ p.2.2 0) heq
    dsimp only at hval; linarith [hbb₁, hbb₂]
  have hnot : ¬ SatisfiesFunctionalOutputSame bbLiteralFunctional := by
    rw [satisfiesFunctionalOutputSame_iff]
    exact fun hall ↦ hne (hall 0 0 0 μ₀ (deriv F₁) (deriv F₂) (hd₁0.trans hd₂0.symm))
  exact ⟨hsm₁, hlb₁, hsc₁, hsm₂, hlb₂, hsc₂, hd₁0, hd₂0, hbb₁, hbb₂, hne, hnot⟩

/-- Repaired memory-buffered Barzilai–Borwein method modeled as a genuine `FirstOrderOracle 3`
with state `μ = ![α_cur, θ_prev, d_prev]`. -/
noncomputable def barzilaiBorweinOracle : FirstOrderOracle 3 :=
  fun k θ _ μ d ↦
    if k = 0 then (θ - μ 0 * d, θ - μ 0 * d, WithLp.toLp 2 ![μ 0, θ, d])
    else
      let α_bb := (θ - μ 1) ^ 2 / ((θ - μ 1) * (d - μ 2))
      (θ - α_bb * d, θ - α_bb * d, WithLp.toLp 2 ![α_bb, θ, d])

theorem barzilaiBorweinOracle_def :
    barzilaiBorweinOracle =
      fun k θ _ μ d ↦
        if k = 0 then (θ - μ 0 * d, θ - μ 0 * d, WithLp.toLp 2 ![μ 0, θ, d])
        else
          let α_bb := (θ - μ 1) ^ 2 / ((θ - μ 1) * (d - μ 2))
          (θ - α_bb * d, θ - α_bb * d, WithLp.toLp 2 ![α_bb, θ, d]) := by
  delta barzilaiBorweinOracle; rfl

@[simp, grind =]
theorem barzilaiBorweinOracle_zero_apply (θ ψ : ℝ) (μ : EuclideanSpace ℝ (Fin 3)) (d : ℝ) :
    barzilaiBorweinOracle 0 θ ψ μ d =
      (θ - μ 0 * d, θ - μ 0 * d, WithLp.toLp 2 ![μ 0, θ, d]) := by
  rw [barzilaiBorweinOracle_def]; simp

@[simp, grind =]
theorem barzilaiBorweinOracle_succ_apply (k : ℕ) (θ ψ : ℝ) (μ : EuclideanSpace ℝ (Fin 3))
    (d : ℝ) :
    barzilaiBorweinOracle (k + 1) θ ψ μ d =
      let α_bb := (θ - μ 1) ^ 2 / ((θ - μ 1) * (d - μ 2))
      (θ - α_bb * d, θ - α_bb * d, WithLp.toLp 2 ![α_bb, θ, d]) := by
  rw [barzilaiBorweinOracle_def]; simp

/-- `barzilaiBorweinOracle` satisfies `SatisfiesOutputSame`. -/
theorem satisfiesOutputSame_barzilaiBorweinOracle :
    SatisfiesOutputSame barzilaiBorweinOracle :=
  satisfiesOutputSame_firstOrderOracle _

/-- Closed-loop `barzilaiBorweinOracle` executes the classical two-point Barzilai–Borwein update
at every step `k + 1`. -/
theorem oracleFunSeq_barzilaiBorweinOracle_succ_step (θ₀ : ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin 3)) (F : ℝ → ℝ) (k : ℕ) :
    let sPrev := oracleFunSeq barzilaiBorweinOracle θ₀ θ₀ μ₀ F k
    let sCur := oracleFunSeq barzilaiBorweinOracle θ₀ θ₀ μ₀ F (k + 1)
    let sNext := oracleFunSeq barzilaiBorweinOracle θ₀ θ₀ μ₀ F (k + 2)
    let α_bb := (sCur.1 - sPrev.1) ^ 2 /
      ((sCur.1 - sPrev.1) * (deriv F sCur.1 - deriv F sPrev.1))
    sNext.1 = sCur.1 - α_bb * deriv F sCur.1 ∧ sNext.2.1 = sNext.1 := by
  have hψ : ∀ j, (oracleFunSeq barzilaiBorweinOracle θ₀ θ₀ μ₀ F j).2.1 =
      (oracleFunSeq barzilaiBorweinOracle θ₀ θ₀ μ₀ F j).1 := by
    intro j; cases j with
    | zero => simp
    | succ m => cases m <;> simp
  have hbuf :
      (oracleFunSeq barzilaiBorweinOracle θ₀ θ₀ μ₀ F (k + 1)).2.2 1 =
        (oracleFunSeq barzilaiBorweinOracle θ₀ θ₀ μ₀ F k).1 ∧
      (oracleFunSeq barzilaiBorweinOracle θ₀ θ₀ μ₀ F (k + 1)).2.2 2 =
        deriv F (oracleFunSeq barzilaiBorweinOracle θ₀ θ₀ μ₀ F k).1 := by
    cases k with
    | zero =>
      rw [oracleFunSeq_succ, oracleFunSeq_zero, barzilaiBorweinOracle_zero_apply]
      exact ⟨rfl, rfl⟩
    | succ m =>
      rw [oracleFunSeq_succ, barzilaiBorweinOracle_succ_apply, hψ (m + 1)]
      exact ⟨rfl, rfl⟩
  dsimp only
  rw [oracleFunSeq_succ, barzilaiBorweinOracle_succ_apply, hψ (k + 1), hbuf.1, hbuf.2]
  exact ⟨rfl, rfl⟩

/-- Exact trajectory of `barzilaiBorweinOracle` for `d' k = -(1 / 2) ^ k` from
`(0, 0, ![α₀, 0, 0])` with `0 < α₀`, giving `θ_k = α₀ * k`. -/
theorem oracleSeq_barzilaiBorweinOracle_neg_half_pow {α₀ : ℝ} (hα₀ : 0 < α₀) (k : ℕ) :
    (oracleSeq barzilaiBorweinOracle 0 0 (WithLp.toLp 2 ![α₀, 0, 0])
        (fun j ↦ -((1 / 2 : ℝ) ^ j)) k).1 = α₀ * (k : ℝ) ∧
      (oracleSeq barzilaiBorweinOracle 0 0 (WithLp.toLp 2 ![α₀, 0, 0])
        (fun j ↦ -((1 / 2 : ℝ) ^ j)) k).2.1 = α₀ * (k : ℝ) := by
  have hfull : ∀ m : ℕ,
      oracleSeq barzilaiBorweinOracle 0 0 (WithLp.toLp 2 ![α₀, 0, 0])
          (fun j ↦ -((1 / 2 : ℝ) ^ j)) (m + 1) =
        (α₀ * ((m + 1 : ℕ) : ℝ), α₀ * ((m + 1 : ℕ) : ℝ),
          WithLp.toLp 2 ![(2 : ℝ) ^ m * α₀, α₀ * (m : ℝ), -((1 / 2 : ℝ) ^ m)]) := by
    intro m
    induction m with
    | zero => rw [oracleSeq_succ, oracleSeq_zero, barzilaiBorweinOracle_zero_apply]; simp
    | succ n ih =>
      rw [oracleSeq_succ, ih, barzilaiBorweinOracle_succ_apply]
      dsimp only
      have h1 : (![(2 : ℝ) ^ n * α₀, α₀ * (n : ℝ), -((1 / 2 : ℝ) ^ n)] : Fin 3 → ℝ) 1 =
          α₀ * (n : ℝ) := rfl
      have h2 : (![(2 : ℝ) ^ n * α₀, α₀ * (n : ℝ), -((1 / 2 : ℝ) ^ n)] : Fin 3 → ℝ) 2 =
          -((1 / 2 : ℝ) ^ n) := rfl
      rw [h1, h2]
      have hmul : (2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ (n + 1) = 1 := by
        rw [← mul_pow]; norm_num
      have hpow_ne : ((1 / 2 : ℝ) ^ (n + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hα_bb : (α₀ * ((n + 1 : ℕ) : ℝ) - α₀ * (n : ℝ)) ^ 2 /
          ((α₀ * ((n + 1 : ℕ) : ℝ) - α₀ * (n : ℝ)) *
            (-((1 / 2 : ℝ) ^ (n + 1)) - -((1 / 2 : ℝ) ^ n))) = (2 : ℝ) ^ (n + 1) * α₀ := by
        rw [show α₀ * ((n + 1 : ℕ) : ℝ) - α₀ * (n : ℝ) = α₀ by push_cast; ring,
          show -((1 / 2 : ℝ) ^ (n + 1)) - -((1 / 2 : ℝ) ^ n) = (1 / 2 : ℝ) ^ (n + 1) by ring]
        rw [div_eq_iff (mul_ne_zero hα₀.ne' hpow_ne)]
        calc
          α₀ ^ 2 = α₀ * α₀ * 1 := by ring
          _ = α₀ * α₀ * ((2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ (n + 1)) := by rw [hmul]
          _ = (2 : ℝ) ^ (n + 1) * α₀ * (α₀ * (1 / 2 : ℝ) ^ (n + 1)) := by ring
      have hstep : α₀ * ((n + 1 : ℕ) : ℝ) -
          ((2 : ℝ) ^ (n + 1) * α₀) * (-((1 / 2 : ℝ) ^ (n + 1))) = α₀ * ((n + 2 : ℕ) : ℝ) := by
        calc
          α₀ * ((n + 1 : ℕ) : ℝ) - ((2 : ℝ) ^ (n + 1) * α₀) * (-((1 / 2 : ℝ) ^ (n + 1))) =
              α₀ * ((n + 1 : ℕ) : ℝ) + α₀ * ((2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ (n + 1)) := by ring
          _ = α₀ * ((n + 1 : ℕ) : ℝ) + α₀ * 1 := by rw [hmul]
          _ = α₀ * ((n + 2 : ℕ) : ℝ) := by push_cast; ring
      rw [hα_bb, hstep]
  cases k with
  | zero => simp
  | succ m => rw [hfull m]; exact ⟨rfl, rfl⟩

/-- For `0 < α₀`, `barzilaiBorweinOracle` satisfies `SatisfiesIterateDiverging` from
`(0, 0, ![α₀, 0, 0])`. -/
theorem satisfiesIterateDiverging_barzilaiBorweinOracle {α₀ : ℝ} (hα₀ : 0 < α₀) :
    SatisfiesIterateDiverging barzilaiBorweinOracle 0 0 (WithLp.toLp 2 ![α₀, 0, 0]) := by
  rw [satisfiesIterateDiverging_iff]
  have hθ : (fun k ↦ (oracleSeq barzilaiBorweinOracle 0 0 (WithLp.toLp 2 ![α₀, 0, 0])
      (fun j ↦ -((1 / 2 : ℝ) ^ j)) k).1) = fun k : ℕ ↦ α₀ * (k : ℝ) :=
    funext fun k ↦ (oracleSeq_barzilaiBorweinOracle_neg_half_pow hα₀ k).1
  have hψ : (fun k ↦ (oracleSeq barzilaiBorweinOracle 0 0 (WithLp.toLp 2 ![α₀, 0, 0])
      (fun j ↦ -((1 / 2 : ℝ) ^ j)) k).2.1) = fun k : ℕ ↦ α₀ * (k : ℝ) :=
    funext fun k ↦ (oracleSeq_barzilaiBorweinOracle_neg_half_pow hα₀ k).2
  have hmono : StrictMono (fun k : ℕ ↦ α₀ * (k : ℝ)) :=
    strictMono_nat_of_lt_succ fun k ↦ by push_cast; linarith
  have htop : Tendsto (fun k : ℕ ↦ α₀ * (k : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop hα₀ tendsto_natCast_atTop_atTop
  exact ⟨fun j ↦ -((1 / 2 : ℝ) ^ j), hθ ▸ hmono, hθ ▸ htop, hψ ▸ hmono, hψ ▸ htop⟩

/-- Motivating smooth strictly convex objective equal to `exp (-θ)` for `0 < θ` and
`(1 / 2) * (θ - 1) ^ 2 + 1 / 2` for `θ ≤ 0`. -/
noncomputable def expQuadObjective (θ : ℝ) : ℝ :=
  if 0 < θ then Real.exp (-θ) else (1 / 2) * (θ - 1) ^ 2 + 1 / 2

theorem expQuadObjective_def :
    expQuadObjective =
      fun θ ↦ if 0 < θ then Real.exp (-θ) else (1 / 2) * (θ - 1) ^ 2 + 1 / 2 := by
  delta expQuadObjective; rfl

@[simp, grind =]
theorem expQuadObjective_apply (θ : ℝ) :
    expQuadObjective θ =
      if 0 < θ then Real.exp (-θ) else (1 / 2) * (θ - 1) ^ 2 + 1 / 2 := by
  rw [expQuadObjective_def]

/-- Pointwise derivative formula for `expQuadObjective` at every `θ : ℝ`. -/
theorem hasDerivAt_expQuadObjective (θ : ℝ) :
    HasDerivAt expQuadObjective (if 0 < θ then -Real.exp (-θ) else θ - 1) θ := by
  have hquad : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ (1 / 2) * (t - 1) ^ 2 + 1 / 2) (x - 1) x := by
    intro x
    have hsub : HasDerivAt (fun t : ℝ ↦ t - 1) 1 x := (hasDerivAt_id x).sub_const 1
    have hmul : HasDerivAt (fun t : ℝ ↦ (t - 1) * (t - 1)) (1 * (x - 1) + (x - 1) * 1) x :=
      hsub.mul hsub
    have hpow : HasDerivAt (fun t : ℝ ↦ (t - 1) ^ 2) (2 * (x - 1)) x :=
      (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by ring)).congr_deriv
        (by ring)
    exact ((hpow.const_mul (1 / 2 : ℝ)).add_const (1 / 2 : ℝ)).congr_deriv (by ring)
  have hexp : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x :=
    fun x ↦ by simpa using (hasDerivAt_id x).neg.exp
  rcases lt_trichotomy θ 0 with hlt | rfl | hgt
  · rw [ite_eq_right_iff.mpr fun h ↦ (lt_asymm hlt h).elim]
    refine (hquad θ).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with x hx
    rw [expQuadObjective_apply, ite_eq_right_iff.mpr fun hpos ↦ (lt_asymm hx hpos).elim]
  · rw [ite_eq_right_iff.mpr fun h ↦ (lt_irrefl (0 : ℝ) h).elim, zero_sub]
    have hleft : HasDerivWithinAt expQuadObjective (-1) (Set.Iic 0) 0 := by
      refine ((hquad 0).congr_deriv (by ring : (0 : ℝ) - 1 = -1)).hasDerivWithinAt.congr
        (fun x hx ↦ ?_) (by simp)
      rw [expQuadObjective_apply, ite_eq_right_iff.mpr fun hpos ↦ (not_lt_of_ge hx hpos).elim]
    have hright : HasDerivWithinAt expQuadObjective (-1) (Set.Ici 0) 0 := by
      refine ((hexp 0).congr_deriv (by simp : -Real.exp (-(0 : ℝ)) = -1)).hasDerivWithinAt.congr
        (fun x hx ↦ ?_) (by simp; norm_num)
      rw [expQuadObjective_apply]
      rcases eq_or_lt_of_le hx with rfl | hpos
      · simp; norm_num
      · exact ite_eq_left_iff.mpr fun hnp ↦ (hnp hpos).elim
    have hunion := hleft.union hright
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hgt).elim]
    refine (hexp θ).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with x hx
    rw [expQuadObjective_apply,
      ite_eq_left_iff.mpr fun hnp ↦ (hnp (mem_Ioi.mp hx)).elim]

@[simp, grind =]
theorem deriv_expQuadObjective (θ : ℝ) :
    deriv expQuadObjective θ = if 0 < θ then -Real.exp (-θ) else θ - 1 :=
  (hasDerivAt_expQuadObjective θ).deriv

/-- `expQuadObjective` is continuous and bounded below by `0`. -/
theorem isLowerBounded_expQuadObjective : IsLowerBounded expQuadObjective 0 := by
  rw [isLowerBounded_iff]
  have hdiff : Differentiable ℝ expQuadObjective :=
    fun θ ↦ (hasDerivAt_expQuadObjective θ).differentiableAt
  refine ⟨hdiff.continuous, fun θ ↦ ?_⟩
  rw [expQuadObjective_apply]
  split_ifs with h
  · exact (Real.exp_pos (-θ)).le
  · nlinarith [sq_nonneg (θ - 1)]

/-- The derivative of `expQuadObjective` is globally `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_deriv_expQuadObjective : LipschitzWith 1 (deriv expQuadObjective) := by
  have hd_left : ∀ x ≤ (0 : ℝ), deriv expQuadObjective x = x - 1 := fun x hx ↦ by
    rw [deriv_expQuadObjective, ite_eq_right_iff.mpr fun h ↦ (not_lt_of_ge hx h).elim]
  have hd_right : ∀ x ≥ (0 : ℝ), deriv expQuadObjective x = -Real.exp (-x) := fun x hx ↦ by
    rw [deriv_expQuadObjective]
    rcases eq_or_lt_of_le hx with rfl | hpos
    · simp
    · exact ite_eq_left_iff.mpr fun h ↦ (h hpos).elim
  have hlip_right : ∀ x ≥ (0 : ℝ), ∀ y ≥ (0 : ℝ),
      dist (deriv expQuadObjective x) (deriv expQuadObjective y) ≤ dist x y := by
    intro x hx y hy
    rw [hd_right x hx, hd_right y hy, Real.dist_eq, Real.dist_eq, ← Real.norm_eq_abs,
      ← Real.norm_eq_abs]
    have hbd : ∀ t ∈ Set.Ici (0 : ℝ), ‖Real.exp (-t)‖ ≤ (1 : ℝ) := fun t ht ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos (-t)).le]
      exact Real.exp_le_one_iff.mpr (by linarith [mem_Ici.mp ht])
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun u : ℝ ↦ -Real.exp (-u)) (f' := fun t : ℝ ↦ Real.exp (-t))
      (fun t _ ↦ (((hasDerivAt_id t).neg.exp.neg).congr_deriv (by simp)).hasDerivWithinAt)
      hbd (convex_Ici 0) hy hx
    simpa [one_mul, norm_sub_rev] using hmv
  have hlip_left : ∀ x ≤ (0 : ℝ), ∀ y ≤ (0 : ℝ),
      dist (deriv expQuadObjective x) (deriv expQuadObjective y) ≤ dist x y := fun x hx y hy ↦ by
    rw [hd_left x hx, hd_left y hy, Real.dist_eq, Real.dist_eq,
      show x - 1 - (y - 1) = x - y by ring]
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [NNReal.coe_one, one_mul]
  rcases le_total x 0 with hx | hx <;> rcases le_total y 0 with hy | hy
  · exact hlip_left x hx y hy
  · refine (dist_triangle _ (deriv expQuadObjective 0) _).trans
      ((add_le_add (hlip_left x hx 0 le_rfl) (hlip_right 0 le_rfl y hy)).trans_eq ?_)
    simp only [Real.dist_eq, sub_zero, zero_sub, abs_neg]
    rw [abs_of_nonpos hx, abs_of_nonneg hy, abs_of_nonpos (sub_nonpos.mpr (hx.trans hy))]; ring
  · refine (dist_triangle _ (deriv expQuadObjective 0) _).trans
      ((add_le_add (hlip_right x hx 0 le_rfl) (hlip_left 0 le_rfl y hy)).trans_eq ?_)
    simp only [Real.dist_eq, sub_zero, zero_sub, abs_neg]
    rw [abs_of_nonneg hx, abs_of_nonpos hy, abs_of_nonneg (sub_nonneg.mpr (hy.trans hx))]; ring
  · exact hlip_right x hx y hy

/-- `expQuadObjective` satisfies `IsLocallyLipSmooth`. -/
theorem isLocallyLipSmooth_expQuadObjective : IsLocallyLipSmooth expQuadObjective := by
  rw [isLocallyLipSmooth_iff,
    show ∇ expQuadObjective = deriv expQuadObjective from funext fun _ ↦ gradient_eq_deriv']
  exact ⟨fun θ ↦ (hasDerivAt_expQuadObjective θ).differentiableAt,
    lipschitzWith_deriv_expQuadObjective.locallyLipschitz⟩

/-- `expQuadObjective` is strictly convex on `ℝ`. -/
theorem strictConvexOn_expQuadObjective : StrictConvexOn ℝ Set.univ expQuadObjective := by
  refine StrictMonoOn.strictConvexOn_of_deriv convex_univ
    isLocallyLipSmooth_expQuadObjective.continuous.continuousOn fun x _ y _ hxy ↦ ?_
  rw [deriv_expQuadObjective, deriv_expQuadObjective]
  split_ifs with hx hy hy
  · linarith [Real.exp_lt_exp.mpr (show -y < -x by linarith)]
  · linarith
  · linarith [Real.exp_lt_one_iff.mpr (show -y < 0 by linarith)]
  · linarith

/-- `expQuadObjective` is convex on `ℝ`. -/
theorem convexOn_expQuadObjective : ConvexOn ℝ Set.univ expQuadObjective :=
  strictConvexOn_expQuadObjective.convexOn

end Examples

/-! ### 4. Merged node sequence and catastrophic anti-convergence -/

section CatastrophicDivergence

/-- Sorted union sequence merging two sequences `θ, ψ : ℕ → ℝ` into an ordered node sequence. -/
noncomputable def mergedNodes (θ ψ : ℕ → ℝ) : ℕ → ℝ
  | 0 => min (θ 0) (ψ 0)
  | j + 1 =>
    let prev := mergedNodes θ ψ j
    @dite ℝ ((∃ k, prev < θ k) ∧ (∃ k, prev < ψ k)) (Classical.propDecidable _)
      (fun h ↦ min (θ (@Nat.find _ (Classical.decPred _) h.1))
        (ψ (@Nat.find _ (Classical.decPred _) h.2)))
      (fun _ ↦ prev + 1)

theorem mergedNodes_def (θ ψ : ℕ → ℝ) (j : ℕ) :
    mergedNodes θ ψ j =
      if j = 0 then min (θ 0) (ψ 0)
      else
        let prev := mergedNodes θ ψ (j - 1)
        @dite ℝ ((∃ k, prev < θ k) ∧ (∃ k, prev < ψ k)) (Classical.propDecidable _)
          (fun h ↦ min (θ (@Nat.find _ (Classical.decPred _) h.1))
            (ψ (@Nat.find _ (Classical.decPred _) h.2)))
          (fun _ ↦ prev + 1) := by
  cases j <;> rfl

@[simp, grind =]
theorem mergedNodes_zero (θ ψ : ℕ → ℝ) : mergedNodes θ ψ 0 = min (θ 0) (ψ 0) := by
  rw [mergedNodes_def]; simp

theorem mergedNodes_succ {θ ψ : ℕ → ℝ} (hθ_top : Tendsto θ atTop atTop)
    (hψ_top : Tendsto ψ atTop atTop) (j : ℕ) :
    mergedNodes θ ψ (j + 1) =
      min (θ (@Nat.find _ (Classical.decPred _)
          (hθ_top.eventually_gt_atTop (mergedNodes θ ψ j)).exists))
        (ψ (@Nat.find _ (Classical.decPred _)
          (hψ_top.eventually_gt_atTop (mergedNodes θ ψ j)).exists)) := by
  classical
  have h : (∃ k, mergedNodes θ ψ j < θ k) ∧ (∃ k, mergedNodes θ ψ j < ψ k) :=
    ⟨(hθ_top.eventually_gt_atTop (mergedNodes θ ψ j)).exists,
      (hψ_top.eventually_gt_atTop (mergedNodes θ ψ j)).exists⟩
  simp [mergedNodes, h]

/-- Symmetry of `mergedNodes` in its two input sequences. -/
theorem mergedNodes_comm (θ ψ : ℕ → ℝ) : mergedNodes θ ψ = mergedNodes ψ θ := by
  classical
  ext j
  induction j with
  | zero => exact min_comm (θ 0) (ψ 0)
  | succ m ih =>
    simp only [mergedNodes, ih]
    split_ifs with h₁ h₂ h₂
    · exact min_comm _ _
    · exact (h₂ ⟨h₁.2, h₁.1⟩).elim
    · exact (h₁ ⟨h₂.2, h₂.1⟩).elim
    · rfl

/-- `mergedNodes θ ψ` is strictly increasing whenever `θ` and `ψ` tend to `+∞`. -/
theorem strictMono_mergedNodes {θ ψ : ℕ → ℝ} (hθ_top : Tendsto θ atTop atTop)
    (hψ_top : Tendsto ψ atTop atTop) : StrictMono (mergedNodes θ ψ) := by
  classical
  refine strictMono_nat_of_lt_succ fun j ↦ ?_
  rw [mergedNodes_succ hθ_top hψ_top j]
  exact lt_min
    (@Nat.find_spec _ (Classical.decPred _)
      (hθ_top.eventually_gt_atTop (mergedNodes θ ψ j)).exists)
    (@Nat.find_spec _ (Classical.decPred _)
      (hψ_top.eventually_gt_atTop (mergedNodes θ ψ j)).exists)

/-- Every value of `mergedNodes θ ψ` belongs to the range of `θ` or the range of `ψ`. -/
theorem mergedNodes_eq_left_or_right {θ ψ : ℕ → ℝ} (hθ_top : Tendsto θ atTop atTop)
    (hψ_top : Tendsto ψ atTop atTop) (j : ℕ) :
    (∃ k, mergedNodes θ ψ j = θ k) ∨ (∃ k, mergedNodes θ ψ j = ψ k) := by
  classical
  cases j with
  | zero =>
    rcases min_choice (θ 0) (ψ 0) with h | h
    · exact Or.inl ⟨0, by rw [mergedNodes_zero, h]⟩
    · exact Or.inr ⟨0, by rw [mergedNodes_zero, h]⟩
  | succ m =>
    rw [mergedNodes_succ hθ_top hψ_top m]
    rcases min_choice
        (θ (@Nat.find _ (Classical.decPred _)
          (hθ_top.eventually_gt_atTop (mergedNodes θ ψ m)).exists))
        (ψ (@Nat.find _ (Classical.decPred _)
          (hψ_top.eventually_gt_atTop (mergedNodes θ ψ m)).exists)) with h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr ⟨_, h⟩

/-- `mergedNodes θ ψ` diverges to `+∞` whenever `θ` and `ψ` tend to `+∞`. -/
theorem tendsto_mergedNodes_atTop {θ ψ : ℕ → ℝ} (hθ_top : Tendsto θ atTop atTop)
    (hψ_top : Tendsto ψ atTop atTop) : Tendsto (mergedNodes θ ψ) atTop atTop := by
  classical
  have hmono := strictMono_mergedNodes hθ_top hψ_top
  rw [hmono.monotone.tendsto_atTop_atTop_iff]
  intro b
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (hθ_top.eventually_gt_atTop b)
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp (hψ_top.eventually_gt_atTop b)
  let S : Finset ℝ := (Finset.range K₁).image θ ∪ (Finset.range K₂).image ψ
  refine ⟨S.card, ?_⟩
  by_contra hlt
  push Not at hlt
  have hsub : (Finset.range (S.card + 1)).image (mergedNodes θ ψ) ⊆ S := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hval_lt : mergedNodes θ ψ i < b :=
      (hmono.monotone (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).trans_lt hlt
    rcases mergedNodes_eq_left_or_right hθ_top hψ_top i with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr ?_, hk.symm⟩)
      by_contra hk_ge; linarith [hK₁ k (le_of_not_gt hk_ge), hk]
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr ?_, hk.symm⟩)
      by_contra hk_ge; linarith [hK₂ k (le_of_not_gt hk_ge), hk]
  have hcard := (Finset.card_image_of_injective _ hmono.injective).symm ▸
    Finset.card_le_card hsub
  simp at hcard

/-- Every term `θ k` occurs as a node `mergedNodes θ ψ j`. -/
theorem exists_mergedNodes_eq_left {θ ψ : ℕ → ℝ} (hθ_mono : StrictMono θ)
    (hθ_top : Tendsto θ atTop atTop) (hψ_top : Tendsto ψ atTop atTop) (k : ℕ) :
    ∃ j, mergedNodes θ ψ j = θ k := by
  classical
  have h0_le : mergedNodes θ ψ 0 ≤ θ k := by
    rw [mergedNodes_zero]
    exact (min_le_left (θ 0) (ψ 0)).trans (hθ_mono.monotone (Nat.zero_le k))
  rcases eq_or_lt_of_le h0_le with heq | hlt0
  · exact ⟨0, heq⟩
  · have hex : ∃ j, θ k ≤ mergedNodes θ ψ j :=
      ((tendsto_mergedNodes_atTop hθ_top hψ_top).eventually_ge_atTop (θ k)).exists
    have hj_ne : Nat.find hex ≠ 0 := fun hj0 ↦ by
      have hge := Nat.find_spec hex; rw [hj0] at hge; exact not_lt_of_ge hge hlt0
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hj_ne
    have hm_lt : mergedNodes θ ψ m < θ k :=
      lt_of_not_ge (Nat.find_min hex (by omega))
    have hge : θ k ≤ mergedNodes θ ψ (m + 1) := by
      have hspec := Nat.find_spec hex; rwa [hm] at hspec
    have hle : mergedNodes θ ψ (m + 1) ≤ θ k := by
      rw [mergedNodes_succ hθ_top hψ_top m]
      exact (min_le_left _ _).trans
        (hθ_mono.monotone (@Nat.find_min' _ (Classical.decPred _) _ _ hm_lt))
    exact ⟨m + 1, le_antisymm hle hge⟩

/-- Every term `ψ k` occurs as a node `mergedNodes θ ψ j`. -/
theorem exists_mergedNodes_eq_right {θ ψ : ℕ → ℝ} (hθ_top : Tendsto θ atTop atTop)
    (hψ_mono : StrictMono ψ) (hψ_top : Tendsto ψ atTop atTop) (k : ℕ) :
    ∃ j, mergedNodes θ ψ j = ψ k := by
  rw [mergedNodes_comm]; exact exists_mergedNodes_eq_left hψ_mono hψ_top hθ_top k

/-- Repaired node-slope assignment on `φ`: `-d' ℓ` when `φ j = ψ ℓ`, `-d' r` when `φ j = θ r`
is outside the range of `ψ`, and `1` otherwise. -/
noncomputable def sharpSlopes (φ θ ψ d' : ℕ → ℝ) (j : ℕ) : ℝ :=
  @dite ℝ (∃ ℓ, φ j = ψ ℓ) (Classical.propDecidable _)
    (fun h ↦ -d' (@Nat.find _ (Classical.decPred _) h))
    (fun _ ↦ @dite ℝ (∃ r, φ j = θ r) (Classical.propDecidable _)
      (fun hθ ↦ -d' (@Nat.find _ (Classical.decPred _) hθ)) (fun _ ↦ 1))

theorem sharpSlopes_def (φ θ ψ d' : ℕ → ℝ) :
    sharpSlopes φ θ ψ d' = fun j ↦
      @dite ℝ (∃ ℓ, φ j = ψ ℓ) (Classical.propDecidable _)
        (fun h ↦ -d' (@Nat.find _ (Classical.decPred _) h))
        (fun _ ↦ @dite ℝ (∃ r, φ j = θ r) (Classical.propDecidable _)
          (fun hθ ↦ -d' (@Nat.find _ (Classical.decPred _) hθ)) (fun _ ↦ 1)) := by
  delta sharpSlopes; rfl

@[simp, grind =]
theorem sharpSlopes_apply (φ θ ψ d' : ℕ → ℝ) (j : ℕ) :
    sharpSlopes φ θ ψ d' j =
      @dite ℝ (∃ ℓ, φ j = ψ ℓ) (Classical.propDecidable _)
        (fun h ↦ -d' (@Nat.find _ (Classical.decPred _) h))
        (fun _ ↦ @dite ℝ (∃ r, φ j = θ r) (Classical.propDecidable _)
          (fun hθ ↦ -d' (@Nat.find _ (Classical.decPred _) hθ)) (fun _ ↦ 1)) := by
  rw [sharpSlopes_def]

/-- Unit-fill node-slope assignment on `φ`: `-d' ℓ` when `φ j = ψ ℓ` and `1` otherwise. -/
noncomputable def unitSlopes (φ ψ d' : ℕ → ℝ) (j : ℕ) : ℝ :=
  @dite ℝ (∃ ℓ, φ j = ψ ℓ) (Classical.propDecidable _)
    (fun h ↦ -d' (@Nat.find _ (Classical.decPred _) h)) (fun _ ↦ 1)

theorem unitSlopes_def (φ ψ d' : ℕ → ℝ) :
    unitSlopes φ ψ d' = fun j ↦
      @dite ℝ (∃ ℓ, φ j = ψ ℓ) (Classical.propDecidable _)
        (fun h ↦ -d' (@Nat.find _ (Classical.decPred _) h)) (fun _ ↦ 1) := by
  delta unitSlopes; rfl

@[simp, grind =]
theorem unitSlopes_apply (φ ψ d' : ℕ → ℝ) (j : ℕ) :
    unitSlopes φ ψ d' j =
      @dite ℝ (∃ ℓ, φ j = ψ ℓ) (Classical.propDecidable _)
        (fun h ↦ -d' (@Nat.find _ (Classical.decPred _) h)) (fun _ ↦ 1) := by
  rw [unitSlopes_def]

private lemma liminf_ereal_coe_eq_top_of_tendsto_atTop {g : ℕ → ℝ} (hg : Tendsto g atTop atTop) :
    Filter.liminf (fun k ↦ ((g k : ℝ) : EReal)) atTop = ⊤ := by
  have hle : ∀ M : ℝ, ((M : ℝ) : EReal) ≤ Filter.liminf (fun k ↦ ((g k : ℝ) : EReal)) atTop := by
    intro M
    rw [Filter.liminf_eq]
    refine le_sSup ?_
    filter_upwards [hg.eventually_ge_atTop M] with k hk
    exact EReal.coe_le_coe_iff.mpr hk
  generalize hL : Filter.liminf (fun k ↦ ((g k : ℝ) : EReal)) atTop = L at hle
  cases L using EReal.rec with
  | bot => exact (not_le_of_gt EReal.bot_lt_zero (hle 0)).elim
  | coe c => linarith [EReal.coe_le_coe_iff.mp (hle (c + 1))]
  | top => rfl

private lemma liminf_ereal_comp_ge {u : ℕ → EReal} {idx : ℕ → ℕ}
    (hidx : Tendsto idx atTop atTop) :
    Filter.liminf u atTop ≤ Filter.liminf (fun k ↦ u (idx k)) atTop := by
  rw [Filter.liminf_eq, Filter.liminf_eq]
  exact sSup_le_sSup fun a ha ↦ hidx.eventually ha

private lemma closed_loop_concat_base {m : ℕ} (A : FirstOrderOracle m) (θ₀ ψ₀ : ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin m)) (d' : ℕ → ℝ)
    (hθ_mono : StrictMono (fun k ↦ (oracleSeq A θ₀ ψ₀ μ₀ d' k).1))
    (hθ_top : Tendsto (fun k ↦ (oracleSeq A θ₀ ψ₀ μ₀ d' k).1) atTop atTop)
    (hψ_top : Tendsto (fun k ↦ (oracleSeq A θ₀ ψ₀ μ₀ d' k).2.1) atTop atTop)
    {dSlope : ℕ → ℝ}
    (hderiv_ψ : ∀ k, deriv (concatObjective
        (mergedNodes (fun i ↦ (oracleSeq A θ₀ ψ₀ μ₀ d' i).1)
          (fun i ↦ (oracleSeq A θ₀ ψ₀ μ₀ d' i).2.1)) dSlope)
      (oracleSeq A θ₀ ψ₀ μ₀ d' k).2.1 = d' k) :
    let φ := mergedNodes (fun i ↦ (oracleSeq A θ₀ ψ₀ μ₀ d' i).1)
      (fun i ↦ (oracleSeq A θ₀ ψ₀ μ₀ d' i).2.1)
    let F := concatObjective φ dSlope
    IsLocallyLipSmooth F ∧ IsLowerBounded F (-(1 / 8 : ℝ)) ∧ HasLowerBound F ∧
      (∀ k, oracleFunSeq A θ₀ ψ₀ μ₀ F k = oracleSeq A θ₀ ψ₀ μ₀ d' k) ∧
      Tendsto (fun k ↦ F ((oracleFunSeq A θ₀ ψ₀ μ₀ F k).1)) atTop atTop ∧
      Filter.liminf (fun k ↦ ((F ((oracleFunSeq A θ₀ ψ₀ μ₀ F k).1) : ℝ) : EReal)) atTop = ⊤ := by
  intro φ F
  have hφ_mono : StrictMono φ := strictMono_mergedNodes hθ_top hψ_top
  have hφ_top : Tendsto φ atTop atTop := tendsto_mergedNodes_atTop hθ_top hψ_top
  have hsm : IsLocallyLipSmooth F := isLocallyLipSmooth_concatObjective hφ_mono hφ_top dSlope
  have hlb : IsLowerBounded F (-(1 / 8 : ℝ)) :=
    isLowerBounded_iff.mpr ⟨hsm.continuous,
      concatObjective_ge_neg_div_eight hφ_mono hφ_top dSlope⟩
  have horb : ∀ k : ℕ, oracleFunSeq A θ₀ ψ₀ μ₀ F k = oracleSeq A θ₀ ψ₀ μ₀ d' k := by
    intro k; induction k with
    | zero => rw [oracleFunSeq_zero, oracleSeq_zero]
    | succ n ih => rw [oracleFunSeq_succ, oracleSeq_succ, ih]; dsimp only; rw [hderiv_ψ n]
  have hF_top : Tendsto (fun k ↦ F ((oracleFunSeq A θ₀ ψ₀ μ₀ F k).1)) atTop atTop := by
    refine tendsto_atTop_mono (fun k ↦ ?_)
      ((tendsto_atTop_add_const_right atTop (-φ 0) hθ_top).atTop_div_const two_pos)
    rw [horb k]
    obtain ⟨j, hj⟩ := exists_mergedNodes_eq_left hθ_mono hθ_top hψ_top k
    have hj' : φ j = (oracleSeq A θ₀ ψ₀ μ₀ d' k).1 := hj
    have hge : (φ j - φ 0) / 2 ≤ F (φ j) := concatObjective_at_node_ge hφ_mono hφ_top dSlope j
    rw [hj'] at hge; linarith
  exact ⟨hsm, hlb, hlb.hasLowerBound, horb, hF_top,
    liminf_ereal_coe_eq_top_of_tendsto_atTop hF_top⟩

/-- Orbit-level catastrophic anti-convergence theorem for a `FirstOrderOracle`: given `d' : ℕ → ℝ`
whose open-loop trajectory has strictly increasing unbounded `θ_k` and `ψ_k`, the objective
`F = concatObjective φ (sharpSlopes ...)` reproduces the trajectory in closed loop, drives
`F(θ_k) → +∞`, and satisfies `liminf |d'_k| ≤ liminf |deriv F (θ_k)|`. -/
theorem prop_catastrophic_divergence_of_orbit {m : ℕ} (A : FirstOrderOracle m)
    (θ₀ ψ₀ : ℝ) (μ₀ : EuclideanSpace ℝ (Fin m)) (d' : ℕ → ℝ)
    (hθ_mono : StrictMono (fun k ↦ (oracleSeq A θ₀ ψ₀ μ₀ d' k).1))
    (hθ_top : Tendsto (fun k ↦ (oracleSeq A θ₀ ψ₀ μ₀ d' k).1) atTop atTop)
    (hψ_mono : StrictMono (fun k ↦ (oracleSeq A θ₀ ψ₀ μ₀ d' k).2.1))
    (hψ_top : Tendsto (fun k ↦ (oracleSeq A θ₀ ψ₀ μ₀ d' k).2.1) atTop atTop) :
    ∃ F : ℝ → ℝ, IsLocallyLipSmooth F ∧ IsLowerBounded F (-(1 / 8 : ℝ)) ∧ HasLowerBound F ∧
      (∀ k, oracleFunSeq A θ₀ ψ₀ μ₀ F k = oracleSeq A θ₀ ψ₀ μ₀ d' k) ∧
      Tendsto (fun k ↦ F ((oracleFunSeq A θ₀ ψ₀ μ₀ F k).1)) atTop atTop ∧
      Filter.liminf (fun k ↦ ((F ((oracleFunSeq A θ₀ ψ₀ μ₀ F k).1) : ℝ) : EReal)) atTop = ⊤ ∧
      Filter.liminf (fun k ↦ ((|d' k| : ℝ) : EReal)) atTop ≤
        Filter.liminf
          (fun k ↦ ((|deriv F ((oracleFunSeq A θ₀ ψ₀ μ₀ F k).1)| : ℝ) : EReal)) atTop := by
  classical
  set θSeq : ℕ → ℝ := fun k ↦ (oracleSeq A θ₀ ψ₀ μ₀ d' k).1
  set ψSeq : ℕ → ℝ := fun k ↦ (oracleSeq A θ₀ ψ₀ μ₀ d' k).2.1
  set φ : ℕ → ℝ := mergedNodes θSeq ψSeq
  have hφ_mono : StrictMono φ := strictMono_mergedNodes hθ_top hψ_top
  have hφ_top : Tendsto φ atTop atTop := tendsto_mergedNodes_atTop hθ_top hψ_top
  set dSharp : ℕ → ℝ := sharpSlopes φ θSeq ψSeq d'
  set F : ℝ → ℝ := concatObjective φ dSharp
  have hderiv_ψ : ∀ k : ℕ, deriv F (oracleSeq A θ₀ ψ₀ μ₀ d' k).2.1 = d' k := fun k ↦ by
    obtain ⟨j, hj⟩ := exists_mergedNodes_eq_right hθ_top hψ_mono hψ_top k
    have hex : ∃ ℓ, φ j = ψSeq ℓ := ⟨k, hj⟩
    have hfind : Nat.find hex = k := hψ_mono.injective ((Nat.find_spec hex).symm.trans hj)
    have hd_eq : dSharp j = -d' k := by simp [dSharp, sharpSlopes_apply, hex, hfind]
    change deriv F (ψSeq k) = d' k
    rw [← hj, deriv_concatObjective_at_node hφ_mono hφ_top dSharp j, hd_eq, neg_neg]
  obtain ⟨hsm, hlb, hhlb, horb, hF_top, hliminf_F⟩ :=
    closed_loop_concat_base A θ₀ ψ₀ μ₀ d' hθ_mono hθ_top hψ_top hderiv_ψ
  have hidx_spec : ∀ k : ℕ, ∃ m : ℕ,
      |deriv F ((oracleFunSeq A θ₀ ψ₀ μ₀ F k).1)| = |d' m| ∧ (ψSeq m = θSeq k ∨ m = k) := by
    intro k
    rw [horb k]
    obtain ⟨j, hj⟩ := exists_mergedNodes_eq_left hθ_mono hθ_top hψ_top k
    have hj' : (oracleSeq A θ₀ ψ₀ μ₀ d' k).1 = φ j := hj.symm
    rw [hj', deriv_concatObjective_at_node hφ_mono hφ_top dSharp j]
    by_cases hψ_ex : ∃ ℓ, φ j = ψSeq ℓ
    · refine ⟨Nat.find hψ_ex, ?_, Or.inl ((Nat.find_spec hψ_ex).symm.trans hj)⟩
      simp [dSharp, sharpSlopes_apply, hψ_ex]
    · have hθ_ex : ∃ r, φ j = θSeq r := ⟨k, hj⟩
      have hfind_θ : Nat.find hθ_ex = k := hθ_mono.injective ((Nat.find_spec hθ_ex).symm.trans hj)
      refine ⟨k, ?_, Or.inr rfl⟩
      simp [dSharp, sharpSlopes_apply, hψ_ex, hθ_ex, hfind_θ]
  let idx : ℕ → ℕ := fun k ↦ Classical.choose (hidx_spec k)
  have hidx_eq : ∀ k : ℕ, |deriv F ((oracleFunSeq A θ₀ ψ₀ μ₀ F k).1)| = |d' (idx k)| :=
    fun k ↦ (Classical.choose_spec (hidx_spec k)).1
  have hidx_top : Tendsto idx atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro N
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hθ_top.eventually_ge_atTop (ψSeq N))
    refine ⟨max K N, fun k hk ↦ ?_⟩
    rcases (Classical.choose_spec (hidx_spec k)).2 with hψ_eq | hm_eq
    · exact hψ_mono.le_iff_le.mp ((hK k ((le_max_left K N).trans hk)).trans hψ_eq.symm.le)
    · dsimp only [idx]; rw [hm_eq]; exact (le_max_right K N).trans hk
  have hliminf_d :
      Filter.liminf (fun k ↦ ((|d' k| : ℝ) : EReal)) atTop ≤
        Filter.liminf
          (fun k ↦ ((|deriv F ((oracleFunSeq A θ₀ ψ₀ μ₀ F k).1)| : ℝ) : EReal)) atTop := by
    rw [show (fun k ↦ ((|deriv F ((oracleFunSeq A θ₀ ψ₀ μ₀ F k).1)| : ℝ) : EReal)) =
        fun k ↦ ((|d' (idx k)| : ℝ) : EReal) from funext fun k ↦ by rw [hidx_eq k]]
    exact liminf_ereal_comp_ge hidx_top
  exact ⟨F, hsm, hlb, hhlb, horb, hF_top, hliminf_F, hliminf_d⟩

/-- Catastrophic anti-convergence theorem for a `FirstOrderOracle` satisfying
`SatisfiesIterateDiverging`. -/
theorem prop_catastrophic_divergence_firstOrder {m : ℕ} (A : FirstOrderOracle m)
    (θ₀ ψ₀ : ℝ) (μ₀ : EuclideanSpace ℝ (Fin m))
    (hcond₂ : SatisfiesIterateDiverging A θ₀ ψ₀ μ₀) :
    ∃ d' : ℕ → ℝ, StrictMono (fun k ↦ (oracleSeq A θ₀ ψ₀ μ₀ d' k).1) ∧
      Tendsto (fun k ↦ (oracleSeq A θ₀ ψ₀ μ₀ d' k).1) atTop atTop ∧
      StrictMono (fun k ↦ (oracleSeq A θ₀ ψ₀ μ₀ d' k).2.1) ∧
      Tendsto (fun k ↦ (oracleSeq A θ₀ ψ₀ μ₀ d' k).2.1) atTop atTop ∧
      ∃ F : ℝ → ℝ, IsLocallyLipSmooth F ∧ IsLowerBounded F (-(1 / 8 : ℝ)) ∧ HasLowerBound F ∧
        (∀ k, oracleFunSeq A θ₀ ψ₀ μ₀ F k = oracleSeq A θ₀ ψ₀ μ₀ d' k) ∧
        Tendsto (fun k ↦ F ((oracleFunSeq A θ₀ ψ₀ μ₀ F k).1)) atTop atTop ∧
        Filter.liminf (fun k ↦ ((F ((oracleFunSeq A θ₀ ψ₀ μ₀ F k).1) : ℝ) : EReal)) atTop = ⊤ ∧
        Filter.liminf (fun k ↦ ((|d' k| : ℝ) : EReal)) atTop ≤
          Filter.liminf
            (fun k ↦ ((|deriv F ((oracleFunSeq A θ₀ ψ₀ μ₀ F k).1)| : ℝ) : EReal)) atTop := by
  obtain ⟨d', hθ_mono, hθ_top, hψ_mono, hψ_top⟩ := satisfiesIterateDiverging_iff.mp hcond₂
  exact ⟨d', hθ_mono, hθ_top, hψ_mono, hψ_top,
    prop_catastrophic_divergence_of_orbit A θ₀ ψ₀ μ₀ d' hθ_mono hθ_top hψ_mono hψ_top⟩

/-- Catastrophic anti-convergence theorem for a `FunctionalOracle` satisfying both
`SatisfiesFunctionalOutputSame` and `SatisfiesFunctionalIterateDiverging`. -/
theorem prop_catastrophic_divergence {m : ℕ} (B : FunctionalOracle m)
    (θ₀ ψ₀ : ℝ) (μ₀ : EuclideanSpace ℝ (Fin m))
    (hcond₁ : SatisfiesFunctionalOutputSame B)
    (hcond₂ : SatisfiesFunctionalIterateDiverging B θ₀ ψ₀ μ₀) :
    ∃ d' : ℕ → ℝ, StrictMono (fun k ↦ (functionalOracleSeq B θ₀ ψ₀ μ₀ d' k).1) ∧
      Tendsto (fun k ↦ (functionalOracleSeq B θ₀ ψ₀ μ₀ d' k).1) atTop atTop ∧
      StrictMono (fun k ↦ (functionalOracleSeq B θ₀ ψ₀ μ₀ d' k).2.1) ∧
      Tendsto (fun k ↦ (functionalOracleSeq B θ₀ ψ₀ μ₀ d' k).2.1) atTop atTop ∧
      ∃ F : ℝ → ℝ, IsLocallyLipSmooth F ∧ IsLowerBounded F (-(1 / 8 : ℝ)) ∧ HasLowerBound F ∧
        (∀ k, functionalOracleFunSeq B θ₀ ψ₀ μ₀ F k = functionalOracleSeq B θ₀ ψ₀ μ₀ d' k) ∧
        Tendsto (fun k ↦ F ((functionalOracleFunSeq B θ₀ ψ₀ μ₀ F k).1)) atTop atTop ∧
        Filter.liminf
          (fun k ↦ ((F ((functionalOracleFunSeq B θ₀ ψ₀ μ₀ F k).1) : ℝ) : EReal)) atTop = ⊤ ∧
        Filter.liminf (fun k ↦ ((|d' k| : ℝ) : EReal)) atTop ≤
          Filter.liminf
            (fun k ↦
              ((|deriv F ((functionalOracleFunSeq B θ₀ ψ₀ μ₀ F k).1)| : ℝ) : EReal)) atTop := by
  obtain ⟨A, hA⟩ := satisfiesFunctionalOutputSame_iff_exists_firstOrderOracle.mp hcond₁
  have hseq_eq : ∀ (d' : ℕ → ℝ) (k : ℕ),
      functionalOracleSeq B θ₀ ψ₀ μ₀ d' k = oracleSeq A θ₀ ψ₀ μ₀ d' k := by
    intro d' k; induction k with
    | zero => rw [functionalOracleSeq_zero, oracleSeq_zero]
    | succ n ih => rw [functionalOracleSeq_succ, oracleSeq_succ, ih]; dsimp only; rw [hA]
  have hfun_eq : ∀ (F : ℝ → ℝ) (k : ℕ),
      functionalOracleFunSeq B θ₀ ψ₀ μ₀ F k = oracleFunSeq A θ₀ ψ₀ μ₀ F k := by
    intro F k; induction k with
    | zero => rw [functionalOracleFunSeq_zero, oracleFunSeq_zero]
    | succ n ih => rw [functionalOracleFunSeq_succ, oracleFunSeq_succ, ih]; dsimp only; rw [hA]
  obtain ⟨d', hθ_mono, hθ_top, hψ_mono, hψ_top⟩ :=
    satisfiesFunctionalIterateDiverging_iff.mp hcond₂
  have hθ_eq : (fun k ↦ (oracleSeq A θ₀ ψ₀ μ₀ d' k).1) =
      fun k ↦ (functionalOracleSeq B θ₀ ψ₀ μ₀ d' k).1 := funext fun k ↦ by rw [hseq_eq]
  have hψ_eq : (fun k ↦ (oracleSeq A θ₀ ψ₀ μ₀ d' k).2.1) =
      fun k ↦ (functionalOracleSeq B θ₀ ψ₀ μ₀ d' k).2.1 := funext fun k ↦ by rw [hseq_eq]
  obtain ⟨F, hsm, hlb, hhlb, horb, hF_top, hliminf_F, hliminf_d⟩ :=
    prop_catastrophic_divergence_of_orbit A θ₀ ψ₀ μ₀ d'
      (hθ_eq ▸ hθ_mono) (hθ_eq ▸ hθ_top) (hψ_eq ▸ hψ_mono) (hψ_eq ▸ hψ_top)
  have hF_fn : (fun k ↦ F ((functionalOracleFunSeq B θ₀ ψ₀ μ₀ F k).1)) =
      fun k ↦ F ((oracleFunSeq A θ₀ ψ₀ μ₀ F k).1) := funext fun k ↦ by rw [hfun_eq]
  have hd_fn : (fun k ↦ ((|deriv F ((functionalOracleFunSeq B θ₀ ψ₀ μ₀ F k).1)| : ℝ) : EReal)) =
      fun k ↦ ((|deriv F ((oracleFunSeq A θ₀ ψ₀ μ₀ F k).1)| : ℝ) : EReal) :=
    funext fun k ↦ by rw [hfun_eq]
  refine ⟨d', hθ_mono, hθ_top, hψ_mono, hψ_top, F, hsm, hlb, hhlb,
    fun k ↦ (hfun_eq F k).trans ((horb k).trans (hseq_eq d' k).symm), ?_, ?_, ?_⟩
  · rwa [hF_fn]
  · rw [show (fun k ↦ ((F ((functionalOracleFunSeq B θ₀ ψ₀ μ₀ F k).1) : ℝ) : EReal)) =
        fun k ↦ ((F ((oracleFunSeq A θ₀ ψ₀ μ₀ F k).1) : ℝ) : EReal) from
          funext fun k ↦ by rw [hfun_eq]]
    exact hliminf_F
  · rwa [hd_fn]

/-- Verbatim unit-fill anti-convergence statement using `dUnit := unitSlopes φ ψSeq d'`, proving
closed-loop trajectory agreement, `FUnit(θ_k) → +∞`, and
`liminf |dUnit j| ≤ liminf |deriv FUnit (θ_k)|`. -/
theorem prop_catastrophic_divergence_unit_fill {m : ℕ} (A : FirstOrderOracle m)
    (θ₀ ψ₀ : ℝ) (μ₀ : EuclideanSpace ℝ (Fin m)) (d' : ℕ → ℝ)
    (hθ_mono : StrictMono (fun k ↦ (oracleSeq A θ₀ ψ₀ μ₀ d' k).1))
    (hθ_top : Tendsto (fun k ↦ (oracleSeq A θ₀ ψ₀ μ₀ d' k).1) atTop atTop)
    (hψ_mono : StrictMono (fun k ↦ (oracleSeq A θ₀ ψ₀ μ₀ d' k).2.1))
    (hψ_top : Tendsto (fun k ↦ (oracleSeq A θ₀ ψ₀ μ₀ d' k).2.1) atTop atTop) :
    let θSeq : ℕ → ℝ := fun k ↦ (oracleSeq A θ₀ ψ₀ μ₀ d' k).1
    let ψSeq : ℕ → ℝ := fun k ↦ (oracleSeq A θ₀ ψ₀ μ₀ d' k).2.1
    let φ : ℕ → ℝ := mergedNodes θSeq ψSeq
    let dUnit : ℕ → ℝ := unitSlopes φ ψSeq d'
    let FUnit : ℝ → ℝ := concatObjective φ dUnit
    IsLocallyLipSmooth FUnit ∧ IsLowerBounded FUnit (-(1 / 8 : ℝ)) ∧ HasLowerBound FUnit ∧
      (∀ k, oracleFunSeq A θ₀ ψ₀ μ₀ FUnit k = oracleSeq A θ₀ ψ₀ μ₀ d' k) ∧
      Tendsto (fun k ↦ FUnit ((oracleFunSeq A θ₀ ψ₀ μ₀ FUnit k).1)) atTop atTop ∧
      Filter.liminf
        (fun k ↦ ((FUnit ((oracleFunSeq A θ₀ ψ₀ μ₀ FUnit k).1) : ℝ) : EReal)) atTop = ⊤ ∧
      Filter.liminf (fun j ↦ ((|dUnit j| : ℝ) : EReal)) atTop ≤
        Filter.liminf
          (fun k ↦ ((|deriv FUnit ((oracleFunSeq A θ₀ ψ₀ μ₀ FUnit k).1)| : ℝ) : EReal))
          atTop := by
  intro θSeq ψSeq φ dUnit FUnit
  classical
  have hφ_mono : StrictMono φ := strictMono_mergedNodes hθ_top hψ_top
  have hφ_top : Tendsto φ atTop atTop := tendsto_mergedNodes_atTop hθ_top hψ_top
  have hderiv_ψ : ∀ k : ℕ, deriv FUnit (oracleSeq A θ₀ ψ₀ μ₀ d' k).2.1 = d' k := fun k ↦ by
    obtain ⟨j, hj⟩ := exists_mergedNodes_eq_right hθ_top hψ_mono hψ_top k
    have hex : ∃ ℓ, φ j = ψSeq ℓ := ⟨k, hj⟩
    have hfind : Nat.find hex = k := hψ_mono.injective ((Nat.find_spec hex).symm.trans hj)
    have hd_eq : dUnit j = -d' k := by simp [dUnit, unitSlopes_apply, hex, hfind]
    have hj' : (oracleSeq A θ₀ ψ₀ μ₀ d' k).2.1 = φ j := hj.symm
    rw [hj', deriv_concatObjective_at_node hφ_mono hφ_top dUnit j, hd_eq, neg_neg]
  obtain ⟨hsm, hlb, hhlb, horb, hF_top, hliminf_F⟩ :=
    closed_loop_concat_base A θ₀ ψ₀ μ₀ d' hθ_mono hθ_top hψ_top hderiv_ψ
  let jIdx : ℕ → ℕ := fun k ↦ Nat.find (exists_mergedNodes_eq_left hθ_mono hθ_top hψ_top k)
  have hjIdx_spec : ∀ k : ℕ, φ (jIdx k) = θSeq k :=
    fun k ↦ Nat.find_spec (exists_mergedNodes_eq_left hθ_mono hθ_top hψ_top k)
  have hjIdx_top : Tendsto jIdx atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro N
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hθ_top.eventually_ge_atTop (φ N))
    exact ⟨K, fun k hk ↦ hφ_mono.le_iff_le.mp ((hK k hk).trans (hjIdx_spec k).symm.le)⟩
  have hderiv_θ : ∀ k : ℕ,
      |deriv FUnit ((oracleFunSeq A θ₀ ψ₀ μ₀ FUnit k).1)| = |dUnit (jIdx k)| := fun k ↦ by
    rw [horb k]
    change |deriv FUnit (θSeq k)| = |dUnit (jIdx k)|
    rw [← hjIdx_spec k, deriv_concatObjective_at_node hφ_mono hφ_top dUnit (jIdx k), abs_neg]
  have hliminf_d :
      Filter.liminf (fun j ↦ ((|dUnit j| : ℝ) : EReal)) atTop ≤
        Filter.liminf
          (fun k ↦ ((|deriv FUnit ((oracleFunSeq A θ₀ ψ₀ μ₀ FUnit k).1)| : ℝ) : EReal))
          atTop := by
    rw [show (fun k ↦ ((|deriv FUnit ((oracleFunSeq A θ₀ ψ₀ μ₀ FUnit k).1)| : ℝ) : EReal)) =
        fun k ↦ ((|dUnit (jIdx k)| : ℝ) : EReal) from funext fun k ↦ by rw [hderiv_θ k]]
    exact liminf_ereal_comp_ge hjIdx_top
  exact ⟨hsm, hlb, hhlb, horb, hF_top, hliminf_F, hliminf_d⟩

/-- Constant unit-translation `FirstOrderOracle 1` advancing both `θ` and `ψ` by `1`. -/
def shiftOracle : FirstOrderOracle 1 := fun _ θ ψ μ _ ↦ (θ + 1, ψ + 1, μ)

theorem shiftOracle_def : shiftOracle = fun _ θ ψ μ _ ↦ (θ + 1, ψ + 1, μ) := by
  delta shiftOracle; rfl

@[simp, grind =]
theorem shiftOracle_apply (k : ℕ) (θ ψ : ℝ) (μ : EuclideanSpace ℝ (Fin 1)) (d : ℝ) :
    shiftOracle k θ ψ μ d = (θ + 1, ψ + 1, μ) := by
  rw [shiftOracle_def]

/-- Real-carrier counterexample showing that for the unit-fill construction `FUnit` built from
`unitSlopes`, disjoint streams `θ_k = k` and `ψ_k = k + 1 / 2` with `d'_k = 2` satisfy
`|deriv FUnit (θ_k)| = 1` for all `k`, giving
`liminf |deriv FUnit (θ_k)| = 1 < 2 = liminf |d'_k|`. -/
theorem unit_fill_liminf_lt_dPrime_counterexample :
    let d' : ℕ → ℝ := fun _ ↦ 2
    let θSeq : ℕ → ℝ := fun k ↦ (oracleSeq shiftOracle 0 (1 / 2) 0 d' k).1
    let ψSeq : ℕ → ℝ := fun k ↦ (oracleSeq shiftOracle 0 (1 / 2) 0 d' k).2.1
    let φ : ℕ → ℝ := mergedNodes θSeq ψSeq
    let dUnit : ℕ → ℝ := unitSlopes φ ψSeq d'
    let FUnit : ℝ → ℝ := concatObjective φ dUnit
    SatisfiesOutputSame shiftOracle ∧
      SatisfiesIterateDiverging shiftOracle 0 (1 / 2) 0 ∧
      IsLocallyLipSmooth FUnit ∧ IsLowerBounded FUnit (-(1 / 8 : ℝ)) ∧
      (∀ k, θSeq k = (k : ℝ) ∧ ψSeq k = (k : ℝ) + 1 / 2) ∧
      (∀ k, oracleFunSeq shiftOracle 0 (1 / 2) 0 FUnit k =
        oracleSeq shiftOracle 0 (1 / 2) 0 d' k) ∧
      (∀ k, |deriv FUnit ((oracleFunSeq shiftOracle 0 (1 / 2) 0 FUnit k).1)| = 1) ∧
      (∀ k, |d' k| = 2) ∧
      Filter.liminf
          (fun k ↦ ((|deriv FUnit ((oracleFunSeq shiftOracle 0 (1 / 2) 0 FUnit k).1)| : ℝ) :
            EReal)) atTop <
        Filter.liminf (fun k ↦ ((|d' k| : ℝ) : EReal)) atTop := by
  intro d' θSeq ψSeq φ dUnit FUnit
  classical
  have horb_val : ∀ k : ℕ,
      oracleSeq shiftOracle 0 (1 / 2) 0 d' k = ((k : ℝ), (k : ℝ) + 1 / 2, 0) := by
    intro k; induction k with
    | zero => rw [oracleSeq_zero]; norm_num
    | succ n ih =>
      rw [oracleSeq_succ, ih, shiftOracle_apply, Nat.cast_add, Nat.cast_one]
      exact Prod.ext rfl (Prod.ext (by ring) rfl)
  have hθ_eq : θSeq = fun k : ℕ ↦ (k : ℝ) := funext fun k ↦ by dsimp only [θSeq]; rw [horb_val k]
  have hψ_eq : ψSeq = fun k : ℕ ↦ (k : ℝ) + 1 / 2 :=
    funext fun k ↦ by dsimp only [ψSeq]; rw [horb_val k]
  have hθ_mono : StrictMono θSeq := by
    rw [hθ_eq]; exact strictMono_nat_of_lt_succ fun k ↦ by push_cast; linarith
  have hθ_top : Tendsto θSeq atTop atTop := hθ_eq ▸ tendsto_natCast_atTop_atTop
  have hψ_mono : StrictMono ψSeq := by
    rw [hψ_eq]; exact strictMono_nat_of_lt_succ fun k ↦ by push_cast; linarith
  have hψ_top : Tendsto ψSeq atTop atTop :=
    hψ_eq ▸ tendsto_atTop_add_const_right atTop (1 / 2 : ℝ) tendsto_natCast_atTop_atTop
  have hφ_mono : StrictMono φ := strictMono_mergedNodes hθ_top hψ_top
  have hφ_top : Tendsto φ atTop atTop := tendsto_mergedNodes_atTop hθ_top hψ_top
  obtain ⟨hsm, hlb, _, horb, _, _, _⟩ :=
    prop_catastrophic_divergence_unit_fill shiftOracle 0 (1 / 2) 0 d'
      hθ_mono hθ_top hψ_mono hψ_top
  have hderiv_one : ∀ k : ℕ,
      |deriv FUnit ((oracleFunSeq shiftOracle 0 (1 / 2) 0 FUnit k).1)| = 1 := fun k ↦ by
    rw [horb k]
    obtain ⟨j, hj⟩ := exists_mergedNodes_eq_left hθ_mono hθ_top hψ_top k
    have hnot_ψ : ¬ ∃ ℓ, φ j = ψSeq ℓ := by
      rintro ⟨ℓ, hℓ⟩
      have heq_r : (k : ℝ) = (ℓ : ℝ) + 1 / 2 := by
        calc
          (k : ℝ) = θSeq k := by rw [hθ_eq]
          _ = φ j := hj.symm
          _ = ψSeq ℓ := hℓ
          _ = (ℓ : ℝ) + 1 / 2 := by rw [hψ_eq]
      have heq_nat : 2 * k = 2 * ℓ + 1 := by
        exact_mod_cast (show (2 * (k : ℝ) : ℝ) = 2 * (ℓ : ℝ) + 1 by linarith)
      omega
    have hd_one : dUnit j = 1 := by simp [dUnit, unitSlopes_apply, hnot_ψ]
    change |deriv FUnit (θSeq k)| = 1
    rw [← hj, deriv_concatObjective_at_node hφ_mono hφ_top dUnit j, hd_one, abs_neg, abs_one]
  have hd_two : ∀ k : ℕ, |d' k| = 2 := fun _ ↦ by norm_num [d']
  have hlim_lt :
      Filter.liminf
          (fun k ↦ ((|deriv FUnit ((oracleFunSeq shiftOracle 0 (1 / 2) 0 FUnit k).1)| : ℝ) :
            EReal)) atTop <
        Filter.liminf (fun k ↦ ((|d' k| : ℝ) : EReal)) atTop := by
    simp only [hderiv_one, hd_two, Filter.liminf_const]
    exact EReal.coe_lt_coe_iff.mpr one_lt_two
  refine ⟨satisfiesOutputSame_firstOrderOracle _,
    satisfiesIterateDiverging_iff.mpr ⟨d', hθ_mono, hθ_top, hψ_mono, hψ_top⟩,
    hsm, hlb, fun k ↦ ?_, horb, hderiv_one, hd_two, hlim_lt⟩
  dsimp only [θSeq, ψSeq]; rw [horb_val k]; exact ⟨rfl, rfl⟩

end CatastrophicDivergence

end Papers.arxiv_2503_03526
