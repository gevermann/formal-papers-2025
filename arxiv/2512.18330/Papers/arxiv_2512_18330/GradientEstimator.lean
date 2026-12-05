module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tatiana Tatarenko and Lucas Wey Hacker, "Learning Generalized Nash Equilibria in Non-Monotone Games
with Quadratic Costs", arXiv:2512.18330 (v1), https://arxiv.org/abs/2512.18330. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2512_18330/README.md. -/

public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2512_18330.GapFunction
public import Papers.arxiv_2512_18330.GaussianMoments
public import TauCeti.Probability.Independence.CondExp

import Mathlib.Probability.Independence.Integration

/-!
# Zero-Order Gradient Estimator: Definitions, Algebraic Identities, and L^2 Bounds

This module formalizes the four-point zero-order constructions, algebraic identities, parity
splitting, and polynomial `L^p` / `L^2` integrability bounds from Section 3.1 (Equations
`\eqref{eq:4p}`–`\eqref{eq:grEst}` and the algebraic steps of Lemma 1 `\label{lem:grEst}`) of
Tatiana Tatarenko and Lucas Wey Hacker, *"Learning Generalized Nash Equilibria in Non-Monotone
Games with Quadratic Costs"* (`arXiv:2512.18330v1`).

## Main declarations

- `Papers.arxiv_2512_18330.NoiseSpace`, `Papers.arxiv_2512_18330.noiseMeasure`,
  `Papers.arxiv_2512_18330.hasLaw_noiseMeasure_of_indepFun`: canonical Gaussian perturbation space
  `((ξ_x, ξ_λ), η)` and its product standard Gaussian law.
- `Papers.arxiv_2512_18330.queryX1`, `Papers.arxiv_2512_18330.queryX2`,
  `Papers.arxiv_2512_18330.queryX3`, `Papers.arxiv_2512_18330.queryX4`,
  `Papers.arxiv_2512_18330.queryLamPlus`, `Papers.arxiv_2512_18330.delta1`,
  `Papers.arxiv_2512_18330.delta2`, `Papers.arxiv_2512_18330.delta3`,
  `Papers.arxiv_2512_18330.incS1`, `Papers.arxiv_2512_18330.incS2`,
  `Papers.arxiv_2512_18330.localAgg`, `Papers.arxiv_2512_18330.aggS`,
  `Papers.arxiv_2512_18330.aggD`, `Papers.arxiv_2512_18330.gradEstXBlock`,
  `Papers.arxiv_2512_18330.gradEstLamBlock`, `Papers.arxiv_2512_18330.gradEst`: exact
  four-point zero-order constructions and aggregator gradient estimator.
- `Papers.arxiv_2512_18330.delta1_eq`, `Papers.arxiv_2512_18330.delta2_eq`,
  `Papers.arxiv_2512_18330.delta3_eq`, `Papers.arxiv_2512_18330.incS1_eq`,
  `Papers.arxiv_2512_18330.localAgg_eq`,
  `Papers.arxiv_2512_18330.gradEst_eq_mainPart_add_quadBiasPart`: closed-form algebraic
  identities showing independence from `σ` and parity decomposition in `δ`.
- `Papers.arxiv_2512_18330.gradEst_continuous`,
  `Papers.arxiv_2512_18330.exists_norm_gradEst_le`,
  `Papers.arxiv_2512_18330.memLp_gradEst_noise`,
  `Papers.arxiv_2512_18330.integrable_gradEst_noise`,
  `Papers.arxiv_2512_18330.memLp_two_gradEst_comp`: regularity, polynomial growth, and `L^p`/`L^2`
  integrability.

## Source correspondence

Anchored to `main.tex`:

- `\eqref{eq:4p}`: `Papers.arxiv_2512_18330.queryX1`, `Papers.arxiv_2512_18330.queryX2`,
  `Papers.arxiv_2512_18330.queryX3`, `Papers.arxiv_2512_18330.queryX4`,
  `Papers.arxiv_2512_18330.queryLamPlus`.
- `\eqref{eq:Delta}`: `Papers.arxiv_2512_18330.delta1`, `Papers.arxiv_2512_18330.delta2`,
  `Papers.arxiv_2512_18330.delta3`.
- `\eqref{eq:S}`: `Papers.arxiv_2512_18330.incS1`, `Papers.arxiv_2512_18330.incS2`.
- `\eqref{eq:SD}`: `Papers.arxiv_2512_18330.localAgg`, `Papers.arxiv_2512_18330.aggS`,
  `Papers.arxiv_2512_18330.aggD`.
- `\eqref{eq:grEst}`: `Papers.arxiv_2512_18330.gradEstXBlock`,
  `Papers.arxiv_2512_18330.gradEstLamBlock`, `Papers.arxiv_2512_18330.gradEst`.
- `\eqref{eq:Delta1}`–`\eqref{eq:zeta}`: `Papers.arxiv_2512_18330.delta1_eq`,
  `Papers.arxiv_2512_18330.delta2_eq`, `Papers.arxiv_2512_18330.delta3_eq`,
  `Papers.arxiv_2512_18330.incS1_eq`, `Papers.arxiv_2512_18330.localAgg_eq`,
  `Papers.arxiv_2512_18330.gradEstXBlock_eq_main_add_bias`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix InnerProductSpace WithLp
open scoped ENNReal RealInnerProductSpace BigOperators

namespace Papers.arxiv_2512_18330

/-! ### Part 1: Gaussian Perturbation Space and Product Law -/

/-- Joint Gaussian perturbation space `((ξ_x, ξ_λ), η)` for the four-point zero-order estimator. -/
abbrev NoiseSpace (n d : ℕ) (m : Fin n → ℕ) : Type :=
  (ActionSpace n d × DualSpace m) × ActionSpace n d

/-- Product standard Gaussian law on `NoiseSpace n d m` for independent `ξ_x`, `ξ_λ`, and `η`. -/
def noiseMeasure (n d : ℕ) (m : Fin n → ℕ) : Measure (NoiseSpace n d m) :=
  ((stdGaussian (ActionSpace n d)).prod (stdGaussian (DualSpace m))).prod
    (stdGaussian (ActionSpace n d))

theorem noiseMeasure_def (n d : ℕ) (m : Fin n → ℕ) :
    noiseMeasure n d m =
      ((stdGaussian (ActionSpace n d)).prod (stdGaussian (DualSpace m))).prod
        (stdGaussian (ActionSpace n d)) := rfl

/-- `noiseMeasure n d m` is a probability measure. -/
instance instIsProbabilityMeasureNoiseMeasure (n d : ℕ) (m : Fin n → ℕ) :
    IsProbabilityMeasure (noiseMeasure n d m) := by
  rw [noiseMeasure_def]; infer_instance

/-- If `ξ_x`, `ξ_λ`, and `η` have standard Gaussian marginals with `ξ_x ⟂ᵢ ξ_λ` and
`(ξ_x, ξ_λ) ⟂ᵢ η`, then `ω ↦ ((ξ_x ω, ξ_λ ω), η ω)` has law `noiseMeasure n d m`. -/
theorem hasLaw_noiseMeasure_of_indepFun {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {n d : ℕ} {m : Fin n → ℕ}
    {ξx : Ω → ActionSpace n d} {ξlam : Ω → DualSpace m} {η : Ω → ActionSpace n d}
    (hξx : HasLaw ξx (stdGaussian (ActionSpace n d)) P)
    (hξlam : HasLaw ξlam (stdGaussian (DualSpace m)) P)
    (hη : HasLaw η (stdGaussian (ActionSpace n d)) P)
    (h12 : ξx ⟂ᵢ[P] ξlam) (h123 : (fun ω ↦ (ξx ω, ξlam ω)) ⟂ᵢ[P] η) :
    HasLaw (fun ω ↦ ((ξx ω, ξlam ω), η ω)) (noiseMeasure n d m) P :=
  h123.hasLaw_prod (h12.hasLaw_prod hξx hξlam) hη

/-! ### Part 2: Four-Point Query Constructions and Gradient Estimator -/

section EstimatorDefs

variable {n d : ℕ} {m : Fin n → ℕ}

/-- First query action point `x̃_1 = x - σ η` (`\eqref{eq:4p}`). -/
def queryX1 (σ : ℝ) (z : PrimalDualSpace n d m) (w : NoiseSpace n d m) : ActionSpace n d :=
  primalPart z - σ • w.2

/-- Second query action point `x̃_2 = x + σ η` (`\eqref{eq:4p}`). -/
def queryX2 (σ : ℝ) (z : PrimalDualSpace n d m) (w : NoiseSpace n d m) : ActionSpace n d :=
  primalPart z + σ • w.2

/-- Third query action point `x̃_3 = x + δ ξ_x - σ η` (`\eqref{eq:4p}`). -/
def queryX3 (σ δ : ℝ) (z : PrimalDualSpace n d m) (w : NoiseSpace n d m) : ActionSpace n d :=
  primalPart z + δ • w.1.1 - σ • w.2

/-- Fourth query action point `x̃_4 = x + δ ξ_x + σ η` (`\eqref{eq:4p}`). -/
def queryX4 (σ δ : ℝ) (z : PrimalDualSpace n d m) (w : NoiseSpace n d m) : ActionSpace n d :=
  primalPart z + δ • w.1.1 + σ • w.2

/-- Perturbed local dual multiplier `λ^i + δ ξ_λ^i` (`\eqref{eq:4p}`). -/
def queryLamPlus (δ : ℝ) (z : PrimalDualSpace n d m) (w : NoiseSpace n d m) (i : Fin n) :
    EuclideanSpace ℝ (Fin (m i)) :=
  dualBlock (dualPart z) i + δ • dualBlock w.1.2 i

/-- First two-point Lagrangian difference `Δ_1^{(i)}` (`\eqref{eq:Delta}`). -/
def delta1 (Γ : QuadraticGNEGame n d m) (σ : ℝ) (z : PrimalDualSpace n d m)
    (w : NoiseSpace n d m) (i : Fin n) : ℝ :=
  (Γ.lagrangian i (queryX2 σ z w) (dualBlock (dualPart z) i) -
    Γ.lagrangian i (queryX1 σ z w) (dualBlock (dualPart z) i)) / (2 * σ)

/-- Second two-point Lagrangian difference `Δ_2^{(i)}` at the shifted point (`\eqref{eq:Delta}`). -/
def delta2 (Γ : QuadraticGNEGame n d m) (σ δ : ℝ) (z : PrimalDualSpace n d m)
    (w : NoiseSpace n d m) (i : Fin n) : ℝ :=
  (Γ.lagrangian i (queryX4 σ δ z w) (queryLamPlus δ z w i) -
    Γ.lagrangian i (queryX3 σ δ z w) (queryLamPlus δ z w i)) / (2 * σ)

/-- Two-point difference `Δ_3^{(i)}` of player `i`'s squared constraint violation
(`\eqref{eq:Delta}`). -/
def delta3 (Γ : QuadraticGNEGame n d m) (σ : ℝ) (z : PrimalDualSpace n d m)
    (w : NoiseSpace n d m) (i : Fin n) : ℝ :=
  (Γ.localConstraintSq i (queryX2 σ z w) - Γ.localConstraintSq i (queryX1 σ z w)) / (2 * σ)

/-- First squared directional increment `S_1^{(i)} = ((Δ_2^{(i)})^2 - (Δ_1^{(i)})^2) / δ`
(`\eqref{eq:S}`). -/
def incS1 (Γ : QuadraticGNEGame n d m) (σ δ : ℝ) (z : PrimalDualSpace n d m)
    (w : NoiseSpace n d m) (i : Fin n) : ℝ :=
  ((delta2 Γ σ δ z w i) ^ 2 - (delta1 Γ σ z w i) ^ 2) / δ

/-- Second squared directional increment `S_2^{(i)} = S_1^{(i)} ‖η^i‖^2` (`\eqref{eq:S}`). -/
def incS2 (Γ : QuadraticGNEGame n d m) (σ δ : ℝ) (z : PrimalDualSpace n d m)
    (w : NoiseSpace n d m) (i : Fin n) : ℝ :=
  incS1 Γ σ δ z w i * blockNormSq i w.2

/-- Local centered increment `(1/2)(S_2^{(i)} - d S_1^{(i)})` sent to the aggregator
(`\eqref{eq:SD}`). -/
def localAgg (Γ : QuadraticGNEGame n d m) (σ δ : ℝ) (z : PrimalDualSpace n d m)
    (w : NoiseSpace n d m) (i : Fin n) : ℝ :=
  (1 / 2 : ℝ) * (incS2 Γ σ δ z w i - (d : ℝ) * incS1 Γ σ δ z w i)

/-- Aggregated stationarity scalar `S = (1/2) ∑_j (S_2^{(j)} - d S_1^{(j)})` (`\eqref{eq:SD}`). -/
def aggS (Γ : QuadraticGNEGame n d m) (σ δ : ℝ) (z : PrimalDualSpace n d m)
    (w : NoiseSpace n d m) : ℝ :=
  ∑ j : Fin n, localAgg Γ σ δ z w j

/-- Aggregated constraint-violation difference `D = ∑_j Δ_3^{(j)}` (`\eqref{eq:SD}`). -/
def aggD (Γ : QuadraticGNEGame n d m) (σ : ℝ) (z : PrimalDualSpace n d m)
    (w : NoiseSpace n d m) : ℝ :=
  ∑ j : Fin n, delta3 Γ σ z w j

/-- Player `i`'s primal gradient estimator `ζ_{x^i} = S ξ_x^i + D η^i` (`\eqref{eq:grEst}`). -/
def gradEstXBlock (Γ : QuadraticGNEGame n d m) (σ δ : ℝ) (z : PrimalDualSpace n d m)
    (w : NoiseSpace n d m) (i : Fin n) : EuclideanSpace ℝ (Fin d) :=
  aggS Γ σ δ z w • playerBlock w.1.1 i + aggD Γ σ z w • playerBlock w.2 i

/-- Player `i`'s dual gradient estimator `ζ_{λ^i} = (1/2)(S_2^{(i)} - d S_1^{(i)}) ξ_λ^i`
(`\eqref{eq:grEst}`). -/
def gradEstLamBlock (Γ : QuadraticGNEGame n d m) (σ δ : ℝ) (z : PrimalDualSpace n d m)
    (w : NoiseSpace n d m) (i : Fin n) : EuclideanSpace ℝ (Fin (m i)) :=
  localAgg Γ σ δ z w i • dualBlock w.1.2 i

/-- Full stacked primal-dual gradient estimator `ζ(z, w)` assembling all primal and dual blocks
(`\eqref{eq:grEst}`). -/
def gradEst (Γ : QuadraticGNEGame n d m) (σ δ : ℝ) (z : PrimalDualSpace n d m)
    (w : NoiseSpace n d m) : PrimalDualSpace n d m :=
  mkPrimalDual
    (toLp 2 fun p : Fin n × Fin d ↦ gradEstXBlock Γ σ δ z w p.1 p.2)
    (toLp 2 fun q : Σ i : Fin n, Fin (m i) ↦ gradEstLamBlock Γ σ δ z w q.1 q.2)

@[simp]
theorem playerBlock_primalPart_gradEst (Γ : QuadraticGNEGame n d m) (σ δ : ℝ)
    (z : PrimalDualSpace n d m) (w : NoiseSpace n d m) (i : Fin n) :
    playerBlock (primalPart (gradEst Γ σ δ z w)) i = gradEstXBlock Γ σ δ z w i := by
  ext a; rfl

@[simp]
theorem dualBlock_dualPart_gradEst (Γ : QuadraticGNEGame n d m) (σ δ : ℝ)
    (z : PrimalDualSpace n d m) (w : NoiseSpace n d m) (i : Fin n) :
    dualBlock (dualPart (gradEst Γ σ δ z w)) i = gradEstLamBlock Γ σ δ z w i := by
  ext l; rfl

/-- Direction vector `p_i(ξ_x, ξ_λ) = Q_i ξ_x + A_i^T ξ_λ^i` in `Δ_2^{(i)} - Δ_1^{(i)}`. -/
def shiftGradVec (Γ : QuadraticGNEGame n d m) (ξ : ActionSpace n d × DualSpace m) (i : Fin n) :
    ActionSpace n d :=
  (Γ.Q i).toEuclideanLin ξ.1 + (Γ.A i)ᵀ.toEuclideanLin (dualBlock ξ.2 i)

/-- Constraint-gradient vector `q_i(x) = 2 A_i^T (A_i x - b_i)` appearing in `Δ_3^{(i)}`. -/
def constraintGradVec (Γ : QuadraticGNEGame n d m) (x : ActionSpace n d) (i : Fin n) :
    ActionSpace n d :=
  (2 : ℝ) • (Γ.A i)ᵀ.toEuclideanLin (Γ.constraintResidual i x)

/-- Leading `δ`-independent part of `gradEstXBlock` (affine in `z`, even in `(ξ_x, ξ_λ)`). -/
def mainXBlock (Γ : QuadraticGNEGame n d m) (z : PrimalDualSpace n d m)
    (w : NoiseSpace n d m) (i : Fin n) : EuclideanSpace ℝ (Fin d) :=
  (∑ j : Fin n,
      ⟪Γ.gradLagrangian j (primalPart z) (dualBlock (dualPart z) j), w.2⟫_ℝ *
        ⟪shiftGradVec Γ w.1 j, w.2⟫_ℝ * (blockNormSq j w.2 - (d : ℝ))) • playerBlock w.1.1 i +
    (∑ j : Fin n, ⟪constraintGradVec Γ (primalPart z) j, w.2⟫_ℝ) • playerBlock w.2 i

/-- `O(δ)` bias coefficient of `gradEstXBlock` (independent of `z`, odd in `(ξ_x, ξ_λ)`). -/
def quadBiasXBlock (Γ : QuadraticGNEGame n d m) (w : NoiseSpace n d m) (i : Fin n) :
    EuclideanSpace ℝ (Fin d) :=
  ((1 / 2 : ℝ) * ∑ j : Fin n,
      ⟪shiftGradVec Γ w.1 j, w.2⟫_ℝ ^ 2 * (blockNormSq j w.2 - (d : ℝ))) • playerBlock w.1.1 i

/-- Leading `δ`-independent part of `gradEstLamBlock` (affine in `z`, even in `(ξ_x, ξ_λ)`). -/
def mainLamBlock (Γ : QuadraticGNEGame n d m) (z : PrimalDualSpace n d m)
    (w : NoiseSpace n d m) (i : Fin n) : EuclideanSpace ℝ (Fin (m i)) :=
  (⟪Γ.gradLagrangian i (primalPart z) (dualBlock (dualPart z) i), w.2⟫_ℝ *
      ⟪shiftGradVec Γ w.1 i, w.2⟫_ℝ * (blockNormSq i w.2 - (d : ℝ))) • dualBlock w.1.2 i

/-- `O(δ)` bias coefficient of `gradEstLamBlock` (independent of `z`, odd in `(ξ_x, ξ_λ)`). -/
def quadBiasLamBlock (Γ : QuadraticGNEGame n d m) (w : NoiseSpace n d m) (i : Fin n) :
    EuclideanSpace ℝ (Fin (m i)) :=
  ((1 / 2 : ℝ) *
      (⟪shiftGradVec Γ w.1 i, w.2⟫_ℝ ^ 2 * (blockNormSq i w.2 - (d : ℝ)))) • dualBlock w.1.2 i

/-- Full stacked leading part of `gradEst` (affine in `z`, even in `(ξ_x, ξ_λ)`). -/
def mainPart (Γ : QuadraticGNEGame n d m) (z : PrimalDualSpace n d m)
    (w : NoiseSpace n d m) : PrimalDualSpace n d m :=
  mkPrimalDual
    (toLp 2 fun p : Fin n × Fin d ↦ mainXBlock Γ z w p.1 p.2)
    (toLp 2 fun q : Σ i : Fin n, Fin (m i) ↦ mainLamBlock Γ z w q.1 q.2)

/-- Full stacked `O(δ)` bias coefficient of `gradEst` (independent of `z`, odd in `(ξ_x, ξ_λ)`). -/
def quadBiasPart (Γ : QuadraticGNEGame n d m) (w : NoiseSpace n d m) : PrimalDualSpace n d m :=
  mkPrimalDual
    (toLp 2 fun p : Fin n × Fin d ↦ quadBiasXBlock Γ w p.1 p.2)
    (toLp 2 fun q : Σ i : Fin n, Fin (m i) ↦ quadBiasLamBlock Γ w q.1 q.2)

end EstimatorDefs

/-! ### Part 3: Closed-Form Algebraic Identities and Parity Properties -/

section AlgebraicIdentities

variable {n d : ℕ} {m : Fin n → ℕ}

/-- Closed-form expression `Δ_1^{(i)} = ⟨∇_x L_i(x, λ^i), η⟩` (`\eqref{eq:Delta1}`). -/
theorem delta1_eq (Γ : QuadraticGNEGame n d m) {σ : ℝ} (hσ : σ ≠ 0)
    {i : Fin n} (hQ : (Γ.Q i).IsSymm) (z : PrimalDualSpace n d m) (w : NoiseSpace n d m) :
    delta1 Γ σ z w i =
      ⟪Γ.gradLagrangian i (primalPart z) (dualBlock (dualPart z) i), w.2⟫_ℝ :=
  Γ.lagrangian_add_sub_sub hQ (primalPart z) w.2 (dualBlock (dualPart z) i) hσ

/-- Closed-form expression `Δ_2^{(i)} = ⟨∇_x L_i(x, λ^i), η⟩ + δ ⟨p_i, η⟩`
(`\eqref{eq:Delta2}`). -/
theorem delta2_eq (Γ : QuadraticGNEGame n d m) {σ : ℝ} (hσ : σ ≠ 0) (δ : ℝ)
    {i : Fin n} (hQ : (Γ.Q i).IsSymm) (z : PrimalDualSpace n d m) (w : NoiseSpace n d m) :
    delta2 Γ σ δ z w i =
      ⟪Γ.gradLagrangian i (primalPart z) (dualBlock (dualPart z) i), w.2⟫_ℝ +
        δ * ⟪shiftGradVec Γ w.1 i, w.2⟫_ℝ := by
  have h1 := Γ.lagrangian_add_sub_sub hQ (primalPart z + δ • w.1.1) w.2 (queryLamPlus δ z w i) hσ
  change (Γ.lagrangian i (queryX4 σ δ z w) (queryLamPlus δ z w i) -
      Γ.lagrangian i (queryX3 σ δ z w) (queryLamPlus δ z w i)) / (2 * σ) = _
  rw [show queryX4 σ δ z w = (primalPart z + δ • w.1.1) + σ • w.2 from rfl,
    show queryX3 σ δ z w = (primalPart z + δ • w.1.1) - σ • w.2 from rfl, h1]
  have hlin : Γ.gradLagrangian i (primalPart z + δ • w.1.1) (queryLamPlus δ z w i) =
      Γ.gradLagrangian i (primalPart z) (dualBlock (dualPart z) i) + δ • shiftGradVec Γ w.1 i := by
    simp only [QuadraticGNEGame.gradLagrangian_def, queryLamPlus, shiftGradVec, map_add, map_smul,
      smul_add]; abel
  rw [hlin, inner_add_left, inner_smul_left, RCLike.conj_to_real]

/-- Closed-form expression `Δ_3^{(i)} = ⟨2 A_i^T (A_i x - b_i), η⟩` (`\eqref{eq:Delta1}`). -/
theorem delta3_eq (Γ : QuadraticGNEGame n d m) {σ : ℝ} (hσ : σ ≠ 0)
    (z : PrimalDualSpace n d m) (w : NoiseSpace n d m) (i : Fin n) :
    delta3 Γ σ z w i = ⟪constraintGradVec Γ (primalPart z) i, w.2⟫_ℝ :=
  Γ.localConstraintSq_add_sub_sub i (primalPart z) w.2 hσ

/-- Closed-form expression `S_1^{(i)} = 2 ⟨n_i, η⟩ ⟨p_i, η⟩ + δ ⟨p_i, η⟩^2`
(`\eqref{eq:S1}`). -/
theorem incS1_eq (Γ : QuadraticGNEGame n d m) {σ δ : ℝ} (hσ : σ ≠ 0) (hδ : δ ≠ 0)
    {i : Fin n} (hQ : (Γ.Q i).IsSymm) (z : PrimalDualSpace n d m) (w : NoiseSpace n d m) :
    incS1 Γ σ δ z w i =
      2 * ⟪Γ.gradLagrangian i (primalPart z) (dualBlock (dualPart z) i), w.2⟫_ℝ *
          ⟪shiftGradVec Γ w.1 i, w.2⟫_ℝ +
        δ * ⟪shiftGradVec Γ w.1 i, w.2⟫_ℝ ^ 2 := by
  rw [incS1, delta2_eq Γ hσ δ hQ z w, delta1_eq Γ hσ hQ z w]; field_simp [hδ]; ring

/-- Closed-form expression for `(1/2)(S_2^{(i)} - d S_1^{(i)})`. -/
theorem localAgg_eq (Γ : QuadraticGNEGame n d m) {σ δ : ℝ} (hσ : σ ≠ 0) (hδ : δ ≠ 0)
    {i : Fin n} (hQ : (Γ.Q i).IsSymm) (z : PrimalDualSpace n d m) (w : NoiseSpace n d m) :
    localAgg Γ σ δ z w i =
      (⟪Γ.gradLagrangian i (primalPart z) (dualBlock (dualPart z) i), w.2⟫_ℝ *
          ⟪shiftGradVec Γ w.1 i, w.2⟫_ℝ +
        (δ / 2 : ℝ) * ⟪shiftGradVec Γ w.1 i, w.2⟫_ℝ ^ 2) *
          (blockNormSq i w.2 - (d : ℝ)) := by
  rw [localAgg, incS2, incS1_eq Γ hσ hδ hQ z w]; ring

/-- Parity splitting of `gradEstXBlock` into its `δ`-independent main part and `δ`-linear bias
part (`\eqref{eq:zeta}`). -/
theorem gradEstXBlock_eq_main_add_bias (Γ : QuadraticGNEGame n d m)
    (hSymm : ∀ j : Fin n, (Γ.Q j).IsSymm) {σ δ : ℝ} (hσ : σ ≠ 0) (hδ : δ ≠ 0)
    (z : PrimalDualSpace n d m) (w : NoiseSpace n d m) (i : Fin n) :
    gradEstXBlock Γ σ δ z w i = mainXBlock Γ z w i + δ • quadBiasXBlock Γ w i := by
  rw [gradEstXBlock, aggS, aggD, mainXBlock, quadBiasXBlock]
  have hS : (∑ j : Fin n, localAgg Γ σ δ z w j) =
      (∑ j : Fin n,
          ⟪Γ.gradLagrangian j (primalPart z) (dualBlock (dualPart z) j), w.2⟫_ℝ *
            ⟪shiftGradVec Γ w.1 j, w.2⟫_ℝ * (blockNormSq j w.2 - (d : ℝ))) +
        δ * ((1 / 2 : ℝ) * ∑ j : Fin n,
          ⟪shiftGradVec Γ w.1 j, w.2⟫_ℝ ^ 2 * (blockNormSq j w.2 - (d : ℝ))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [localAgg_eq Γ hσ hδ (hSymm j) z w]; ring
  have hD : (∑ j : Fin n, delta3 Γ σ z w j) =
      ∑ j : Fin n, ⟪constraintGradVec Γ (primalPart z) j, w.2⟫_ℝ :=
    Finset.sum_congr rfl fun j _ ↦ delta3_eq Γ hσ z w j
  rw [hS, hD, add_smul, mul_smul]; abel

/-- Parity splitting of `gradEstLamBlock` into its `δ`-independent main part and `δ`-linear bias
part. -/
theorem gradEstLamBlock_eq_main_add_bias (Γ : QuadraticGNEGame n d m)
    {i : Fin n} (hQ : (Γ.Q i).IsSymm) {σ δ : ℝ} (hσ : σ ≠ 0) (hδ : δ ≠ 0)
    (z : PrimalDualSpace n d m) (w : NoiseSpace n d m) :
    gradEstLamBlock Γ σ δ z w i = mainLamBlock Γ z w i + δ • quadBiasLamBlock Γ w i := by
  rw [gradEstLamBlock, localAgg_eq Γ hσ hδ hQ z w, mainLamBlock, quadBiasLamBlock, smul_smul,
    ← add_smul]
  congr 1; ring

/-- Full stacked parity splitting `gradEst Γ σ δ z w = mainPart Γ z w + δ • quadBiasPart Γ w`. -/
theorem gradEst_eq_mainPart_add_quadBiasPart (Γ : QuadraticGNEGame n d m)
    (hSymm : ∀ j : Fin n, (Γ.Q j).IsSymm) {σ δ : ℝ} (hσ : σ ≠ 0) (hδ : δ ≠ 0)
    (z : PrimalDualSpace n d m) (w : NoiseSpace n d m) :
    gradEst Γ σ δ z w = mainPart Γ z w + δ • quadBiasPart Γ w := by
  ext k
  cases k with
  | inl p =>
    change gradEstXBlock Γ σ δ z w p.1 p.2 =
      mainXBlock Γ z w p.1 p.2 + δ * quadBiasXBlock Γ w p.1 p.2
    rw [gradEstXBlock_eq_main_add_bias Γ hSymm hσ hδ z w p.1, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
  | inr q =>
    change gradEstLamBlock Γ σ δ z w q.1 q.2 =
      mainLamBlock Γ z w q.1 q.2 + δ * quadBiasLamBlock Γ w q.1 q.2
    rw [gradEstLamBlock_eq_main_add_bias Γ (hSymm q.1) hσ hδ z w, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]

theorem gradEstXBlock_def (Γ : QuadraticGNEGame n d m) (σ δ : ℝ) (z : PrimalDualSpace n d m)
    (w : NoiseSpace n d m) (i : Fin n) :
    gradEstXBlock Γ σ δ z w i =
      aggS Γ σ δ z w • playerBlock w.1.1 i + aggD Γ σ z w • playerBlock w.2 i := rfl

theorem gradEstLamBlock_def (Γ : QuadraticGNEGame n d m) (σ δ : ℝ) (z : PrimalDualSpace n d m)
    (w : NoiseSpace n d m) (i : Fin n) :
    gradEstLamBlock Γ σ δ z w i = localAgg Γ σ δ z w i • dualBlock w.1.2 i := rfl

theorem gradEst_def (Γ : QuadraticGNEGame n d m) (σ δ : ℝ) (z : PrimalDualSpace n d m)
    (w : NoiseSpace n d m) :
    gradEst Γ σ δ z w =
      mkPrimalDual
        (toLp 2 fun p : Fin n × Fin d ↦ gradEstXBlock Γ σ δ z w p.1 p.2)
        (toLp 2 fun q : Σ i : Fin n, Fin (m i) ↦ gradEstLamBlock Γ σ δ z w q.1 q.2) := rfl

theorem shiftGradVec_def (Γ : QuadraticGNEGame n d m) (ξ : ActionSpace n d × DualSpace m)
    (i : Fin n) :
    shiftGradVec Γ ξ i =
      (Γ.Q i).toEuclideanLin ξ.1 + (Γ.A i)ᵀ.toEuclideanLin (dualBlock ξ.2 i) := rfl

theorem constraintGradVec_def (Γ : QuadraticGNEGame n d m) (x : ActionSpace n d) (i : Fin n) :
    constraintGradVec Γ x i =
      (2 : ℝ) • (Γ.A i)ᵀ.toEuclideanLin (Γ.constraintResidual i x) := rfl

theorem mainXBlock_def (Γ : QuadraticGNEGame n d m) (z : PrimalDualSpace n d m)
    (w : NoiseSpace n d m) (i : Fin n) :
    mainXBlock Γ z w i =
      (∑ j : Fin n,
          ⟪Γ.gradLagrangian j (primalPart z) (dualBlock (dualPart z) j), w.2⟫_ℝ *
            ⟪shiftGradVec Γ w.1 j, w.2⟫_ℝ * (blockNormSq j w.2 - (d : ℝ))) • playerBlock w.1.1 i +
        (∑ j : Fin n, ⟪constraintGradVec Γ (primalPart z) j, w.2⟫_ℝ) • playerBlock w.2 i := rfl

theorem quadBiasXBlock_def (Γ : QuadraticGNEGame n d m) (w : NoiseSpace n d m) (i : Fin n) :
    quadBiasXBlock Γ w i =
      ((1 / 2 : ℝ) * ∑ j : Fin n,
          ⟪shiftGradVec Γ w.1 j, w.2⟫_ℝ ^ 2 * (blockNormSq j w.2 - (d : ℝ))) •
        playerBlock w.1.1 i := rfl

theorem mainLamBlock_def (Γ : QuadraticGNEGame n d m) (z : PrimalDualSpace n d m)
    (w : NoiseSpace n d m) (i : Fin n) :
    mainLamBlock Γ z w i =
      (⟪Γ.gradLagrangian i (primalPart z) (dualBlock (dualPart z) i), w.2⟫_ℝ *
          ⟪shiftGradVec Γ w.1 i, w.2⟫_ℝ * (blockNormSq i w.2 - (d : ℝ))) • dualBlock w.1.2 i := rfl

theorem quadBiasLamBlock_def (Γ : QuadraticGNEGame n d m) (w : NoiseSpace n d m) (i : Fin n) :
    quadBiasLamBlock Γ w i =
      ((1 / 2 : ℝ) *
          (⟪shiftGradVec Γ w.1 i, w.2⟫_ℝ ^ 2 * (blockNormSq i w.2 - (d : ℝ)))) •
        dualBlock w.1.2 i := rfl

theorem mainPart_def (Γ : QuadraticGNEGame n d m) (z : PrimalDualSpace n d m)
    (w : NoiseSpace n d m) :
    mainPart Γ z w =
      mkPrimalDual
        (toLp 2 fun p : Fin n × Fin d ↦ mainXBlock Γ z w p.1 p.2)
        (toLp 2 fun q : Σ i : Fin n, Fin (m i) ↦ mainLamBlock Γ z w q.1 q.2) := rfl

theorem quadBiasPart_def (Γ : QuadraticGNEGame n d m) (w : NoiseSpace n d m) :
    quadBiasPart Γ w =
      mkPrimalDual
        (toLp 2 fun p : Fin n × Fin d ↦ quadBiasXBlock Γ w p.1 p.2)
        (toLp 2 fun q : Σ i : Fin n, Fin (m i) ↦ quadBiasLamBlock Γ w q.1 q.2) := rfl

@[simp]
theorem playerBlock_primalPart_mainPart (Γ : QuadraticGNEGame n d m)
    (z : PrimalDualSpace n d m) (w : NoiseSpace n d m) (i : Fin n) :
    playerBlock (primalPart (mainPart Γ z w)) i = mainXBlock Γ z w i := by
  ext a; rfl

@[simp]
theorem dualBlock_dualPart_mainPart (Γ : QuadraticGNEGame n d m)
    (z : PrimalDualSpace n d m) (w : NoiseSpace n d m) (i : Fin n) :
    dualBlock (dualPart (mainPart Γ z w)) i = mainLamBlock Γ z w i := by
  ext l; rfl

@[simp]
theorem playerBlock_primalPart_quadBiasPart (Γ : QuadraticGNEGame n d m)
    (w : NoiseSpace n d m) (i : Fin n) :
    playerBlock (primalPart (quadBiasPart Γ w)) i = quadBiasXBlock Γ w i := by
  ext a; rfl

@[simp]
theorem dualBlock_dualPart_quadBiasPart (Γ : QuadraticGNEGame n d m)
    (w : NoiseSpace n d m) (i : Fin n) :
    dualBlock (dualPart (quadBiasPart Γ w)) i = quadBiasLamBlock Γ w i := by
  ext l; rfl

/-- Oddness of `shiftGradVec` in the outer perturbation `ξ = (ξ_x, ξ_λ)`. -/
theorem shiftGradVec_neg (Γ : QuadraticGNEGame n d m)
    (ξ : ActionSpace n d × DualSpace m) (i : Fin n) :
    shiftGradVec Γ (-ξ) i = -shiftGradVec Γ ξ i := by
  simp only [shiftGradVec, Prod.fst_neg, Prod.snd_neg, dualBlock_neg, map_neg]; abel

/-- Evenness of `mainXBlock` in the outer perturbation `ξ = (ξ_x, ξ_λ)`. -/
theorem mainXBlock_neg_fst (Γ : QuadraticGNEGame n d m) (z : PrimalDualSpace n d m)
    (ξ : ActionSpace n d × DualSpace m) (η : ActionSpace n d) (i : Fin n) :
    mainXBlock Γ z (-ξ, η) i = mainXBlock Γ z (ξ, η) i := by
  simp only [mainXBlock, shiftGradVec_neg, inner_neg_left, Prod.fst_neg, playerBlock_neg]
  have hsum : (∑ j : Fin n,
        ⟪Γ.gradLagrangian j (primalPart z) (dualBlock (dualPart z) j), η⟫_ℝ *
          -⟪shiftGradVec Γ ξ j, η⟫_ℝ * (blockNormSq j η - (d : ℝ))) =
      -(∑ j : Fin n,
        ⟪Γ.gradLagrangian j (primalPart z) (dualBlock (dualPart z) j), η⟫_ℝ *
          ⟪shiftGradVec Γ ξ j, η⟫_ℝ * (blockNormSq j η - (d : ℝ))) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum, neg_smul, smul_neg, neg_neg]

/-- Oddness of `quadBiasXBlock` in the outer perturbation `ξ = (ξ_x, ξ_λ)`. -/
theorem quadBiasXBlock_neg_fst (Γ : QuadraticGNEGame n d m)
    (ξ : ActionSpace n d × DualSpace m) (η : ActionSpace n d) (i : Fin n) :
    quadBiasXBlock Γ (-ξ, η) i = -quadBiasXBlock Γ (ξ, η) i := by
  simp only [quadBiasXBlock, shiftGradVec_neg, inner_neg_left, neg_sq, Prod.fst_neg,
    playerBlock_neg, smul_neg]

/-- Evenness of `mainLamBlock` in the outer perturbation `ξ = (ξ_x, ξ_λ)`. -/
theorem mainLamBlock_neg_fst (Γ : QuadraticGNEGame n d m) (z : PrimalDualSpace n d m)
    (ξ : ActionSpace n d × DualSpace m) (η : ActionSpace n d) (i : Fin n) :
    mainLamBlock Γ z (-ξ, η) i = mainLamBlock Γ z (ξ, η) i := by
  simp only [mainLamBlock, shiftGradVec_neg, inner_neg_left, Prod.snd_neg, dualBlock_neg]
  have hscal : ⟪Γ.gradLagrangian i (primalPart z) (dualBlock (dualPart z) i), η⟫_ℝ *
      -⟪shiftGradVec Γ ξ i, η⟫_ℝ * (blockNormSq i η - (d : ℝ)) =
    -(⟪Γ.gradLagrangian i (primalPart z) (dualBlock (dualPart z) i), η⟫_ℝ *
      ⟪shiftGradVec Γ ξ i, η⟫_ℝ * (blockNormSq i η - (d : ℝ))) := by ring
  rw [hscal, neg_smul, smul_neg, neg_neg]

/-- Oddness of `quadBiasLamBlock` in the outer perturbation `ξ = (ξ_x, ξ_λ)`. -/
theorem quadBiasLamBlock_neg_fst (Γ : QuadraticGNEGame n d m)
    (ξ : ActionSpace n d × DualSpace m) (η : ActionSpace n d) (i : Fin n) :
    quadBiasLamBlock Γ (-ξ, η) i = -quadBiasLamBlock Γ (ξ, η) i := by
  simp only [quadBiasLamBlock, shiftGradVec_neg, inner_neg_left, neg_sq, Prod.snd_neg,
    dualBlock_neg, smul_neg]

/-- Evenness of `mainPart` in the outer perturbation `ξ = (ξ_x, ξ_λ)`. -/
theorem mainPart_neg_fst (Γ : QuadraticGNEGame n d m) (z : PrimalDualSpace n d m)
    (ξ : ActionSpace n d × DualSpace m) (η : ActionSpace n d) :
    mainPart Γ z (-ξ, η) = mainPart Γ z (ξ, η) := by
  ext k; cases k with
  | inl p =>
    change mainXBlock Γ z (-ξ, η) p.1 p.2 = mainXBlock Γ z (ξ, η) p.1 p.2
    rw [mainXBlock_neg_fst]
  | inr q =>
    change mainLamBlock Γ z (-ξ, η) q.1 q.2 = mainLamBlock Γ z (ξ, η) q.1 q.2
    rw [mainLamBlock_neg_fst]

/-- Oddness of `quadBiasPart` in the outer perturbation `ξ = (ξ_x, ξ_λ)`. -/
theorem quadBiasPart_neg_fst (Γ : QuadraticGNEGame n d m)
    (ξ : ActionSpace n d × DualSpace m) (η : ActionSpace n d) :
    quadBiasPart Γ (-ξ, η) = -quadBiasPart Γ (ξ, η) := by
  ext k; cases k with
  | inl p =>
    change quadBiasXBlock Γ (-ξ, η) p.1 p.2 = -(quadBiasXBlock Γ (ξ, η) p.1 p.2)
    rw [quadBiasXBlock_neg_fst, PiLp.neg_apply]
  | inr q =>
    change quadBiasLamBlock Γ (-ξ, η) q.1 q.2 = -(quadBiasLamBlock Γ (ξ, η) q.1 q.2)
    rw [quadBiasLamBlock_neg_fst, PiLp.neg_apply]

end AlgebraicIdentities

/-! ### Part 4: Continuity, Polynomial Growth, and `L^p` / `L^2` Integrability -/

section ContinuityAndIntegrability

variable {n d : ℕ} {m : Fin n → ℕ}

private lemma continuous_playerBlock (i : Fin n) :
    Continuous (fun x : ActionSpace n d ↦ playerBlock x i) :=
  (playerBlockLM n d i).continuous_of_finiteDimensional

private lemma continuous_dualBlock (i : Fin n) :
    Continuous (fun lam : DualSpace m ↦ dualBlock lam i) :=
  (dualBlockLM m i).continuous_of_finiteDimensional

private lemma continuous_blockNormSq (j : Fin n) :
    Continuous (fun η : ActionSpace n d ↦ blockNormSq j η) := by
  simp_rw [blockNormSq_eq_norm_sq_blockProj]; fun_prop

private lemma continuous_shiftGradVec (Γ : QuadraticGNEGame n d m) (i : Fin n) :
    Continuous (fun ξ : ActionSpace n d × DualSpace m ↦ shiftGradVec Γ ξ i) := by
  simp only [shiftGradVec]
  have hQ : Continuous (fun x : ActionSpace n d ↦ (Γ.Q i).toEuclideanLin x) :=
    (Γ.Q i).toEuclideanLin.continuous_of_finiteDimensional
  have hA : Continuous (fun lam_i : EuclideanSpace ℝ (Fin (m i)) ↦
      (Γ.A i)ᵀ.toEuclideanLin lam_i) :=
    (Γ.A i)ᵀ.toEuclideanLin.continuous_of_finiteDimensional
  exact (hQ.comp continuous_fst).add (hA.comp ((continuous_dualBlock i).comp continuous_snd))

private lemma continuous_lagrangian (Γ : QuadraticGNEGame n d m) (i : Fin n) :
    Continuous (fun p : ActionSpace n d × EuclideanSpace ℝ (Fin (m i)) ↦
      Γ.lagrangian i p.1 p.2) := by
  simp only [QuadraticGNEGame.lagrangian_def, QuadraticGNEGame.cost_def,
    QuadraticGNEGame.constraintResidual_def]
  have hQ : Continuous (fun x : ActionSpace n d ↦ (Γ.Q i).toEuclideanLin x) :=
    (Γ.Q i).toEuclideanLin.continuous_of_finiteDimensional
  have hA : Continuous (fun x : ActionSpace n d ↦ (Γ.A i).toEuclideanLin x) :=
    (Γ.A i).toEuclideanLin.continuous_of_finiteDimensional
  have h1 : Continuous (fun p : ActionSpace n d × EuclideanSpace ℝ (Fin (m i)) ↦
      (1 / 2 : ℝ) * ⟪p.1, (Γ.Q i).toEuclideanLin p.1⟫_ℝ) :=
    continuous_const.mul (continuous_fst.inner (hQ.comp continuous_fst))
  have h2 : Continuous (fun p : ActionSpace n d × EuclideanSpace ℝ (Fin (m i)) ↦
      ⟪Γ.r i, p.1⟫_ℝ) := continuous_const.inner continuous_fst
  have h3 : Continuous (fun p : ActionSpace n d × EuclideanSpace ℝ (Fin (m i)) ↦
      ⟪p.2, (Γ.A i).toEuclideanLin p.1 - Γ.b i⟫_ℝ) :=
    continuous_snd.inner ((hA.comp continuous_fst).sub continuous_const)
  exact ((h1.add h2).add continuous_const).add h3

private lemma continuous_localConstraintSq (Γ : QuadraticGNEGame n d m) (i : Fin n) :
    Continuous (fun x : ActionSpace n d ↦ Γ.localConstraintSq i x) := by
  simp only [QuadraticGNEGame.localConstraintSq_def, QuadraticGNEGame.constraintResidual_def]
  have hA : Continuous (fun x : ActionSpace n d ↦ (Γ.A i).toEuclideanLin x) :=
    (Γ.A i).toEuclideanLin.continuous_of_finiteDimensional
  exact ((hA.sub continuous_const).norm).pow 2

private lemma continuous_delta1 (Γ : QuadraticGNEGame n d m) (σ : ℝ) (i : Fin n) :
    Continuous (fun p : PrimalDualSpace n d m × NoiseSpace n d m ↦ delta1 Γ σ p.1 p.2 i) := by
  have hp : Continuous (fun p : PrimalDualSpace n d m × NoiseSpace n d m ↦ primalPart p.1) :=
    continuous_primalPart.comp continuous_fst
  have hη : Continuous (fun p : PrimalDualSpace n d m × NoiseSpace n d m ↦ p.2.2) :=
    continuous_snd.comp continuous_snd
  have hq1 : Continuous (fun p : PrimalDualSpace n d m × NoiseSpace n d m ↦ queryX1 σ p.1 p.2) :=
    hp.sub ((continuous_const : Continuous fun _ ↦ σ).smul hη)
  have hq2 : Continuous (fun p : PrimalDualSpace n d m × NoiseSpace n d m ↦ queryX2 σ p.1 p.2) :=
    hp.add ((continuous_const : Continuous fun _ ↦ σ).smul hη)
  have hlam : Continuous (fun p : PrimalDualSpace n d m × NoiseSpace n d m ↦
      dualBlock (dualPart p.1) i) :=
    (continuous_dualBlock i).comp (continuous_dualPart.comp continuous_fst)
  exact (((continuous_lagrangian Γ i).comp (hq2.prodMk hlam)).sub
    ((continuous_lagrangian Γ i).comp (hq1.prodMk hlam))).div_const (2 * σ)

private lemma continuous_delta2 (Γ : QuadraticGNEGame n d m) (σ δ : ℝ) (i : Fin n) :
    Continuous (fun p : PrimalDualSpace n d m × NoiseSpace n d m ↦ delta2 Γ σ δ p.1 p.2 i) := by
  have hp : Continuous (fun p : PrimalDualSpace n d m × NoiseSpace n d m ↦ primalPart p.1) :=
    continuous_primalPart.comp continuous_fst
  have hξx : Continuous (fun p : PrimalDualSpace n d m × NoiseSpace n d m ↦ p.2.1.1) :=
    continuous_fst.comp (continuous_fst.comp continuous_snd)
  have hη : Continuous (fun p : PrimalDualSpace n d m × NoiseSpace n d m ↦ p.2.2) :=
    continuous_snd.comp continuous_snd
  have hshift := hp.add ((continuous_const : Continuous fun _ ↦ δ).smul hξx)
  have hq3 : Continuous (fun p : PrimalDualSpace n d m × NoiseSpace n d m ↦ queryX3 σ δ p.1 p.2) :=
    hshift.sub ((continuous_const : Continuous fun _ ↦ σ).smul hη)
  have hq4 : Continuous (fun p : PrimalDualSpace n d m × NoiseSpace n d m ↦ queryX4 σ δ p.1 p.2) :=
    hshift.add ((continuous_const : Continuous fun _ ↦ σ).smul hη)
  have hξl : Continuous (fun p : PrimalDualSpace n d m × NoiseSpace n d m ↦ dualBlock p.2.1.2 i) :=
    (continuous_dualBlock i).comp (continuous_snd.comp (continuous_fst.comp continuous_snd))
  have hlam : Continuous (fun p : PrimalDualSpace n d m × NoiseSpace n d m ↦
      queryLamPlus δ p.1 p.2 i) :=
    ((continuous_dualBlock i).comp (continuous_dualPart.comp continuous_fst)).add
      ((continuous_const : Continuous fun _ ↦ δ).smul hξl)
  exact (((continuous_lagrangian Γ i).comp (hq4.prodMk hlam)).sub
    ((continuous_lagrangian Γ i).comp (hq3.prodMk hlam))).div_const (2 * σ)

private lemma continuous_delta3 (Γ : QuadraticGNEGame n d m) (σ : ℝ) (i : Fin n) :
    Continuous (fun p : PrimalDualSpace n d m × NoiseSpace n d m ↦ delta3 Γ σ p.1 p.2 i) := by
  have hp : Continuous (fun p : PrimalDualSpace n d m × NoiseSpace n d m ↦ primalPart p.1) :=
    continuous_primalPart.comp continuous_fst
  have hη : Continuous (fun p : PrimalDualSpace n d m × NoiseSpace n d m ↦ p.2.2) :=
    continuous_snd.comp continuous_snd
  have hq1 : Continuous (fun p : PrimalDualSpace n d m × NoiseSpace n d m ↦ queryX1 σ p.1 p.2) :=
    hp.sub ((continuous_const : Continuous fun _ ↦ σ).smul hη)
  have hq2 : Continuous (fun p : PrimalDualSpace n d m × NoiseSpace n d m ↦ queryX2 σ p.1 p.2) :=
    hp.add ((continuous_const : Continuous fun _ ↦ σ).smul hη)
  exact (((continuous_localConstraintSq Γ i).comp hq2).sub
    ((continuous_localConstraintSq Γ i).comp hq1)).div_const (2 * σ)

private lemma continuous_localAgg (Γ : QuadraticGNEGame n d m) (σ δ : ℝ) (i : Fin n) :
    Continuous (fun p : PrimalDualSpace n d m × NoiseSpace n d m ↦ localAgg Γ σ δ p.1 p.2 i) := by
  have hs1 : Continuous (fun p : PrimalDualSpace n d m × NoiseSpace n d m ↦
      incS1 Γ σ δ p.1 p.2 i) :=
    (((continuous_delta2 Γ σ δ i).pow 2).sub ((continuous_delta1 Γ σ i).pow 2)).div_const δ
  have hs2 : Continuous (fun p : PrimalDualSpace n d m × NoiseSpace n d m ↦
      incS2 Γ σ δ p.1 p.2 i) :=
    hs1.mul ((continuous_blockNormSq i).comp (continuous_snd.comp continuous_snd))
  exact continuous_const.mul (hs2.sub (continuous_const.mul hs1))

/-- Joint continuity of `gradEstXBlock` in `(z, w)`. -/
theorem gradEstXBlock_continuous (Γ : QuadraticGNEGame n d m) (σ δ : ℝ) (i : Fin n) :
    Continuous (fun p : PrimalDualSpace n d m × NoiseSpace n d m ↦
      gradEstXBlock Γ σ δ p.1 p.2 i) := by
  have hS : Continuous (fun p : PrimalDualSpace n d m × NoiseSpace n d m ↦ aggS Γ σ δ p.1 p.2) :=
    continuous_finsetSum Finset.univ fun j _ ↦ continuous_localAgg Γ σ δ j
  have hD : Continuous (fun p : PrimalDualSpace n d m × NoiseSpace n d m ↦ aggD Γ σ p.1 p.2) :=
    continuous_finsetSum Finset.univ fun j _ ↦ continuous_delta3 Γ σ j
  have hξ : Continuous (fun p : PrimalDualSpace n d m × NoiseSpace n d m ↦ playerBlock p.2.1.1 i) :=
    (continuous_playerBlock i).comp (continuous_fst.comp (continuous_fst.comp continuous_snd))
  have hη : Continuous (fun p : PrimalDualSpace n d m × NoiseSpace n d m ↦ playerBlock p.2.2 i) :=
    (continuous_playerBlock i).comp (continuous_snd.comp continuous_snd)
  exact (hS.smul hξ).add (hD.smul hη)

/-- Joint continuity of `gradEstLamBlock` in `(z, w)`. -/
theorem gradEstLamBlock_continuous (Γ : QuadraticGNEGame n d m) (σ δ : ℝ) (i : Fin n) :
    Continuous (fun p : PrimalDualSpace n d m × NoiseSpace n d m ↦
      gradEstLamBlock Γ σ δ p.1 p.2 i) :=
  (continuous_localAgg Γ σ δ i).smul
    ((continuous_dualBlock i).comp (continuous_snd.comp (continuous_fst.comp continuous_snd)))

/-- Joint continuity of the full gradient estimator `gradEst Γ σ δ` in `(z, w)`. -/
theorem gradEst_continuous (Γ : QuadraticGNEGame n d m) (σ δ : ℝ) :
    Continuous (fun p : PrimalDualSpace n d m × NoiseSpace n d m ↦ gradEst Γ σ δ p.1 p.2) := by
  have hx : Continuous (fun p : PrimalDualSpace n d m × NoiseSpace n d m ↦
      (toLp 2 fun q : Fin n × Fin d ↦ gradEstXBlock Γ σ δ p.1 p.2 q.1 q.2 : ActionSpace n d)) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun q ↦ ?_)
    exact (EuclideanSpace.proj q.2).continuous.comp (gradEstXBlock_continuous Γ σ δ q.1)
  have hlam : Continuous (fun p : PrimalDualSpace n d m × NoiseSpace n d m ↦
      (toLp 2 fun q : Σ i : Fin n, Fin (m i) ↦
        gradEstLamBlock Γ σ δ p.1 p.2 q.1 q.2 : DualSpace m)) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun q ↦ ?_)
    exact (EuclideanSpace.proj q.2).continuous.comp (gradEstLamBlock_continuous Γ σ δ q.1)
  exact continuous_mkPrimalDual.comp (hx.prodMk hlam)

attribute [local irreducible] gradEst

/-- Polynomial-growth bound helper: any function on `NoiseSpace n d m` with bi-polynomial norm
growth in `(w.1, w.2)` belongs to `L^p(noiseMeasure n d m)` for all `p ≠ ⊤`. -/
theorem memLp_of_norm_le_poly_noise {F : Type*} [NormedAddCommGroup F]
    {f : NoiseSpace n d m → F} {C : ℝ} {k₁ k₂ : ℕ}
    (hf : AEStronglyMeasurable f (noiseMeasure n d m))
    (hbound : ∀ w, ‖f w‖ ≤ C * ((1 + ‖w.1‖) ^ k₁ * (1 + ‖w.2‖) ^ k₂))
    {p : ℝ≥0∞} (hp : p ≠ ⊤) :
    MemLp f p (noiseMeasure n d m) := by
  let μ₁ := stdGaussian (ActionSpace n d)
  let μ₂ := stdGaussian (DualSpace m)
  let μ₃ := stdGaussian (ActionSpace n d)
  rcases eq_or_ne p 0 with rfl | hp₀
  · exact memLp_zero_iff_aestronglyMeasurable.mpr hf
  · have h2p : 2 * p ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top hp
    have h₁₂ : MemLp (fun w : NoiseSpace n d m ↦ (1 + ‖w.1‖) ^ k₁) (2 * p)
        (noiseMeasure n d m) := by
      have hbase : MemLp (fun ξ : ActionSpace n d × DualSpace m ↦ (1 + ‖ξ‖) ^ k₁) (2 * p)
          (μ₁.prod μ₂) := by
        refine memLp_of_norm_le_poly_stdGaussian_prod (C := 1) (k₁ := k₁) (k₂ := k₁)
          (by fun_prop) (fun ξ ↦ ?_) h2p
        have hpos : 0 ≤ (1 + ‖ξ‖) ^ k₁ := by positivity
        rw [Real.norm_eq_abs, abs_of_nonneg hpos, one_mul, ← mul_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ k₁
        have hmax : ‖ξ‖ ≤ ‖ξ.1‖ + ‖ξ.2‖ :=
          (Prod.norm_def ξ).symm ▸ max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)
        nlinarith [norm_nonneg ξ.1, norm_nonneg ξ.2]
      exact hbase.comp_fst μ₃
    have h₃ : MemLp (fun w : NoiseSpace n d m ↦ (1 + ‖w.2‖) ^ k₂) (2 * p)
        (noiseMeasure n d m) := by
      have hbase : MemLp (fun η : ActionSpace n d ↦ (1 + ‖η‖) ^ k₂) (2 * p) μ₃ := by
        refine memLp_of_norm_le_poly_stdGaussian (C := 1) (k := k₂) (by fun_prop) (fun η ↦ ?_) h2p
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), one_mul]
      exact hbase.comp_snd (μ₁.prod μ₂)
    have htriple : ENNReal.HolderTriple (2 * p) (2 * p) p := by
      refine ⟨?_⟩
      rw [ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← two_mul,
        ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    have hdom := (MemLp.fun_mul h₁₂ h₃ (hpqr := htriple)).const_mul |C|
    refine MemLp.mono hdom hf (ae_of_all _ fun w ↦ ?_)
    have hpos : 0 ≤ (1 + ‖w.1‖) ^ k₁ * (1 + ‖w.2‖) ^ k₂ := by positivity
    calc
      ‖f w‖ ≤ C * ((1 + ‖w.1‖) ^ k₁ * (1 + ‖w.2‖) ^ k₂) := hbound w
      _ ≤ |C| * ((1 + ‖w.1‖) ^ k₁ * (1 + ‖w.2‖) ^ k₂) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) hpos
      _ = ‖|C| * ((1 + ‖w.1‖) ^ k₁ * (1 + ‖w.2‖) ^ k₂)‖ := by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg C) hpos)]

private lemma norm_playerBlock_le (x : ActionSpace n d) (i : Fin n) :
    ‖playerBlock x i‖ ≤ ‖x‖ := by
  have hsq : ‖playerBlock x i‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_actionSpace_eq_sum_playerBlock]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖playerBlock x j‖) (Finset.mem_univ i)
  nlinarith [norm_nonneg (playerBlock x i), norm_nonneg x]

private lemma norm_dualBlock_le (lam : DualSpace m) (i : Fin n) :
    ‖dualBlock lam i‖ ≤ ‖lam‖ := by
  have hsq : ‖dualBlock lam i‖ ^ 2 ≤ ‖lam‖ ^ 2 := by
    rw [norm_sq_dualSpace_eq_sum_dualBlock]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖dualBlock lam j‖) (Finset.mem_univ i)
  nlinarith [norm_nonneg (dualBlock lam i), norm_nonneg lam]

private lemma norm_primalPart_le (z : PrimalDualSpace n d m) : ‖primalPart z‖ ≤ ‖z‖ := by
  have hsq : ‖primalPart z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    conv_rhs => rw [← mkPrimalDual_primalPart_dualPart z, norm_sq_mkPrimalDual]
    linarith [sq_nonneg ‖dualPart z‖]
  nlinarith [norm_nonneg (primalPart z), norm_nonneg z]

private lemma norm_dualPart_le (z : PrimalDualSpace n d m) : ‖dualPart z‖ ≤ ‖z‖ := by
  have hsq : ‖dualPart z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    conv_rhs => rw [← mkPrimalDual_primalPart_dualPart z, norm_sq_mkPrimalDual]
    linarith [sq_nonneg ‖primalPart z‖]
  nlinarith [norm_nonneg (dualPart z), norm_nonneg z]

private lemma abs_blockNormSq_sub_le (j : Fin n) (η : ActionSpace n d) :
    |blockNormSq j η - (d : ℝ)| ≤ (1 + (d : ℝ)) * (1 + ‖η‖) ^ 2 := by
  have hbn : blockNormSq j η ≤ ‖η‖ ^ 2 := by
    rw [blockNormSq_eq_norm_sq_blockProj]
    have h1 : ‖blockProj j η‖ ^ 2 = ‖playerBlock η j‖ ^ 2 := by
      rw [norm_sq_blockProj, EuclideanSpace.real_norm_sq_eq]; rfl
    rw [h1]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_playerBlock_le η j) 2
  have hnn := blockNormSq_nonneg j η
  have hle : |blockNormSq j η - (d : ℝ)| ≤ blockNormSq j η + (d : ℝ) := by
    rw [abs_le]; constructor <;> linarith
  have hd : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  nlinarith [norm_nonneg η, sq_nonneg ‖η‖]

private lemma exists_norm_gradLagrangian_le (Γ : QuadraticGNEGame n d m) (i : Fin n) :
    ∃ C ≥ 0, ∀ z : PrimalDualSpace n d m,
      ‖Γ.gradLagrangian i (primalPart z) (dualBlock (dualPart z) i)‖ ≤ C * (1 + ‖z‖) := by
  let TQ := (Γ.Q i).toEuclideanLin.toContinuousLinearMap
  let TA := (Γ.A i)ᵀ.toEuclideanLin.toContinuousLinearMap
  refine ⟨‖TQ‖ + ‖TA‖ + ‖Γ.r i‖, by positivity, fun z ↦ ?_⟩
  rw [QuadraticGNEGame.gradLagrangian_def]
  have h1 : ‖TQ (primalPart z)‖ ≤ ‖TQ‖ * ‖z‖ :=
    (TQ.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_primalPart_le z) (norm_nonneg _))
  have h2 : ‖TA (dualBlock (dualPart z) i)‖ ≤ ‖TA‖ * ‖z‖ :=
    (TA.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((norm_dualBlock_le (dualPart z) i).trans (norm_dualPart_le z)) (norm_nonneg _))
  have h3 := (norm_add_le (TQ (primalPart z) + Γ.r i) (TA (dualBlock (dualPart z) i))).trans
    (add_le_add (norm_add_le (TQ (primalPart z)) (Γ.r i)) le_rfl)
  change ‖TQ (primalPart z) + Γ.r i + TA (dualBlock (dualPart z) i)‖ ≤ _
  nlinarith [norm_nonneg TQ, norm_nonneg TA, norm_nonneg (Γ.r i), norm_nonneg z]

private lemma exists_norm_shiftGradVec_le (Γ : QuadraticGNEGame n d m) (i : Fin n) :
    ∃ C ≥ 0, ∀ ξ : ActionSpace n d × DualSpace m, ‖shiftGradVec Γ ξ i‖ ≤ C * (1 + ‖ξ‖) := by
  let TQ := (Γ.Q i).toEuclideanLin.toContinuousLinearMap
  let TA := (Γ.A i)ᵀ.toEuclideanLin.toContinuousLinearMap
  refine ⟨‖TQ‖ + ‖TA‖, by positivity, fun ξ ↦ ?_⟩
  rw [shiftGradVec]
  have h1 : ‖TQ ξ.1‖ ≤ ‖TQ‖ * ‖ξ‖ :=
    (TQ.le_opNorm ξ.1).trans (mul_le_mul_of_nonneg_left (norm_fst_le ξ) (norm_nonneg _))
  have h2 : ‖TA (dualBlock ξ.2 i)‖ ≤ ‖TA‖ * ‖ξ‖ :=
    (TA.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((norm_dualBlock_le ξ.2 i).trans (norm_snd_le ξ)) (norm_nonneg _))
  have h3 := norm_add_le (TQ ξ.1) (TA (dualBlock ξ.2 i))
  change ‖TQ ξ.1 + TA (dualBlock ξ.2 i)‖ ≤ _
  nlinarith [norm_nonneg TQ, norm_nonneg TA, norm_nonneg ξ]

private lemma exists_norm_constraintGradVec_le (Γ : QuadraticGNEGame n d m) (i : Fin n) :
    ∃ C ≥ 0, ∀ z : PrimalDualSpace n d m,
      ‖constraintGradVec Γ (primalPart z) i‖ ≤ C * (1 + ‖z‖) := by
  let TA := (Γ.A i)ᵀ.toEuclideanLin.toContinuousLinearMap
  let TB := (Γ.A i).toEuclideanLin.toContinuousLinearMap
  refine ⟨2 * ‖TA‖ * (‖TB‖ + ‖Γ.b i‖), by positivity, fun z ↦ ?_⟩
  rw [constraintGradVec, QuadraticGNEGame.constraintResidual_def, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg zero_le_two]
  have hB : ‖TB (primalPart z) - Γ.b i‖ ≤ (‖TB‖ + ‖Γ.b i‖) * (1 + ‖z‖) := by
    have h1 := norm_sub_le (TB (primalPart z)) (Γ.b i)
    have h2 : ‖TB (primalPart z)‖ ≤ ‖TB‖ * ‖z‖ :=
      (TB.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_primalPart_le z) (norm_nonneg _))
    nlinarith [norm_nonneg TB, norm_nonneg (Γ.b i), norm_nonneg z]
  have hA := TA.le_opNorm (TB (primalPart z) - Γ.b i)
  change 2 * ‖TA (TB (primalPart z) - Γ.b i)‖ ≤ _
  nlinarith [norm_nonneg TA]

private lemma poly_mono_noise {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂)
    (w : NoiseSpace n d m) :
    (1 + ‖w.1‖) ^ a₁ * (1 + ‖w.2‖) ^ b₁ ≤ (1 + ‖w.1‖) ^ a₂ * (1 + ‖w.2‖) ^ b₂ :=
  mul_le_mul
    (pow_le_pow_right₀ (by linarith [norm_nonneg w.1]) ha)
    (pow_le_pow_right₀ (by linarith [norm_nonneg w.2]) hb)
    (by positivity) (by positivity)

theorem exists_norm_mainXBlock_le (Γ : QuadraticGNEGame n d m) (i : Fin n) :
    ∃ C ≥ 0, ∀ (z : PrimalDualSpace n d m) (w : NoiseSpace n d m),
      ‖mainXBlock Γ z w i‖ ≤ C * (1 + ‖z‖) * ((1 + ‖w.1‖) ^ 2 * (1 + ‖w.2‖) ^ 4) := by
  have hterm : ∀ j : Fin n, ∃ Cj ≥ 0, ∀ (z : PrimalDualSpace n d m) (w : NoiseSpace n d m),
      |⟪Γ.gradLagrangian j (primalPart z) (dualBlock (dualPart z) j), w.2⟫_ℝ *
        ⟪shiftGradVec Γ w.1 j, w.2⟫_ℝ * (blockNormSq j w.2 - (d : ℝ))| ≤
          Cj * (1 + ‖z‖) * ((1 + ‖w.1‖) * (1 + ‖w.2‖) ^ 4) := by
    intro j
    obtain ⟨Cn, hCn, hn⟩ := exists_norm_gradLagrangian_le Γ j
    obtain ⟨Cp, hCp, hp⟩ := exists_norm_shiftGradVec_le Γ j
    refine ⟨Cn * Cp * (1 + (d : ℝ)), by positivity, fun z w ↦ ?_⟩
    have h1 : |⟪Γ.gradLagrangian j (primalPart z) (dualBlock (dualPart z) j), w.2⟫_ℝ| ≤
        Cn * (1 + ‖z‖) * (1 + ‖w.2‖) :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul (hn z) (by linarith) (norm_nonneg _) (by positivity))
    have h2 : |⟪shiftGradVec Γ w.1 j, w.2⟫_ℝ| ≤ Cp * (1 + ‖w.1‖) * (1 + ‖w.2‖) :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul (hp w.1) (by linarith) (norm_nonneg _) (by positivity))
    have h3 := abs_blockNormSq_sub_le j w.2
    rw [abs_mul, abs_mul]
    have hmul := mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)) h3
      (abs_nonneg _) (by positivity)
    linarith [show (Cn * (1 + ‖z‖) * (1 + ‖w.2‖)) * (Cp * (1 + ‖w.1‖) * (1 + ‖w.2‖)) *
        ((1 + (d : ℝ)) * (1 + ‖w.2‖) ^ 2) =
        Cn * Cp * (1 + (d : ℝ)) * (1 + ‖z‖) * ((1 + ‖w.1‖) * (1 + ‖w.2‖) ^ 4) by ring]
  have hqterm : ∀ j : Fin n, ∃ Cq ≥ 0, ∀ (z : PrimalDualSpace n d m) (w : NoiseSpace n d m),
      |⟪constraintGradVec Γ (primalPart z) j, w.2⟫_ℝ| ≤ Cq * (1 + ‖z‖) * (1 + ‖w.2‖) := by
    intro j
    obtain ⟨Cq, hCq, hq⟩ := exists_norm_constraintGradVec_le Γ j
    exact ⟨Cq, hCq, fun z w ↦ (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hq z) (by linarith) (norm_nonneg _) (by positivity))⟩
  choose C1 hC1 h1 using hterm
  choose C2 hC2 h2 using hqterm
  refine ⟨(∑ j, C1 j) + (∑ j, C2 j),
    add_nonneg (Finset.sum_nonneg fun j _ ↦ hC1 j) (Finset.sum_nonneg fun j _ ↦ hC2 j),
    fun z w ↦ ?_⟩
  rw [mainXBlock]
  have hS1 : 0 ≤ ∑ j, C1 j := Finset.sum_nonneg fun j _ ↦ hC1 j
  have hS2 : 0 ≤ ∑ j, C2 j := Finset.sum_nonneg fun j _ ↦ hC2 j
  have hp1 : ‖(∑ j : Fin n,
        ⟪Γ.gradLagrangian j (primalPart z) (dualBlock (dualPart z) j), w.2⟫_ℝ *
          ⟪shiftGradVec Γ w.1 j, w.2⟫_ℝ * (blockNormSq j w.2 - (d : ℝ))) • playerBlock w.1.1 i‖ ≤
      (∑ j, C1 j) * (1 + ‖z‖) * ((1 + ‖w.1‖) ^ 2 * (1 + ‖w.2‖) ^ 4) := by
    rw [norm_smul, Real.norm_eq_abs]
    have hsum : |∑ j : Fin n,
          ⟪Γ.gradLagrangian j (primalPart z) (dualBlock (dualPart z) j), w.2⟫_ℝ *
            ⟪shiftGradVec Γ w.1 j, w.2⟫_ℝ * (blockNormSq j w.2 - (d : ℝ))| ≤
        (∑ j, C1 j) * (1 + ‖z‖) * ((1 + ‖w.1‖) * (1 + ‖w.2‖) ^ 4) := by
      calc
        _ ≤ ∑ j : Fin n, |⟪Γ.gradLagrangian j (primalPart z) (dualBlock (dualPart z) j), w.2⟫_ℝ *
              ⟪shiftGradVec Γ w.1 j, w.2⟫_ℝ * (blockNormSq j w.2 - (d : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin n, C1 j * (1 + ‖z‖) * ((1 + ‖w.1‖) * (1 + ‖w.2‖) ^ 4) :=
          Finset.sum_le_sum fun j _ ↦ h1 j z w
        _ = (∑ j, C1 j) * (1 + ‖z‖) * ((1 + ‖w.1‖) * (1 + ‖w.2‖) ^ 4) := by
          simp_rw [← Finset.sum_mul]
    have hblk : ‖playerBlock w.1.1 i‖ ≤ 1 + ‖w.1‖ :=
      (norm_playerBlock_le w.1.1 i).trans ((norm_fst_le w.1).trans (by linarith))
    have hmul := mul_le_mul hsum hblk (norm_nonneg _) (by positivity)
    linarith [show (∑ j, C1 j) * (1 + ‖z‖) * ((1 + ‖w.1‖) * (1 + ‖w.2‖) ^ 4) * (1 + ‖w.1‖) =
      (∑ j, C1 j) * (1 + ‖z‖) * ((1 + ‖w.1‖) ^ 2 * (1 + ‖w.2‖) ^ 4) by ring]
  have hp2 : ‖(∑ j : Fin n, ⟪constraintGradVec Γ (primalPart z) j, w.2⟫_ℝ) • playerBlock w.2 i‖ ≤
      (∑ j, C2 j) * (1 + ‖z‖) * ((1 + ‖w.1‖) ^ 2 * (1 + ‖w.2‖) ^ 4) := by
    rw [norm_smul, Real.norm_eq_abs]
    have hsum : |∑ j : Fin n, ⟪constraintGradVec Γ (primalPart z) j, w.2⟫_ℝ| ≤
        (∑ j, C2 j) * (1 + ‖z‖) * (1 + ‖w.2‖) := by
      calc
        _ ≤ ∑ j : Fin n, |⟪constraintGradVec Γ (primalPart z) j, w.2⟫_ℝ| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin n, C2 j * (1 + ‖z‖) * (1 + ‖w.2‖) := Finset.sum_le_sum fun j _ ↦ h2 j z w
        _ = (∑ j, C2 j) * (1 + ‖z‖) * (1 + ‖w.2‖) := by simp_rw [← Finset.sum_mul]
    have hblk : ‖playerBlock w.2 i‖ ≤ 1 + ‖w.2‖ := (norm_playerBlock_le w.2 i).trans (by linarith)
    have hmul := mul_le_mul hsum hblk (norm_nonneg _) (by positivity)
    have hgrow := poly_mono_noise (a₁ := 0) (a₂ := 2) (b₁ := 2) (b₂ := 4)
      (by norm_num) (by norm_num) w
    rw [pow_zero, one_mul] at hgrow
    have hscale := mul_le_mul_of_nonneg_left hgrow (show 0 ≤ (∑ j, C2 j) * (1 + ‖z‖) by positivity)
    linarith [show (∑ j, C2 j) * (1 + ‖z‖) * (1 + ‖w.2‖) * (1 + ‖w.2‖) =
      (∑ j, C2 j) * (1 + ‖z‖) * (1 + ‖w.2‖) ^ 2 by ring]
  calc
    ‖_ + _‖ ≤ _ + _ := norm_add_le _ _
    _ ≤ _ := add_le_add hp1 hp2
    _ = ((∑ j, C1 j) + (∑ j, C2 j)) * (1 + ‖z‖) * ((1 + ‖w.1‖) ^ 2 * (1 + ‖w.2‖) ^ 4) := by ring

theorem exists_norm_quadBiasXBlock_le (Γ : QuadraticGNEGame n d m) (i : Fin n) :
    ∃ C ≥ 0, ∀ w : NoiseSpace n d m,
      ‖quadBiasXBlock Γ w i‖ ≤ C * ((1 + ‖w.1‖) ^ 3 * (1 + ‖w.2‖) ^ 4) := by
  have hterm : ∀ j : Fin n, ∃ Cj ≥ 0, ∀ w : NoiseSpace n d m,
      |⟪shiftGradVec Γ w.1 j, w.2⟫_ℝ ^ 2 * (blockNormSq j w.2 - (d : ℝ))| ≤
        Cj * ((1 + ‖w.1‖) ^ 2 * (1 + ‖w.2‖) ^ 4) := by
    intro j
    obtain ⟨Cp, hCp, hp⟩ := exists_norm_shiftGradVec_le Γ j
    refine ⟨Cp ^ 2 * (1 + (d : ℝ)), by positivity, fun w ↦ ?_⟩
    have h2 : |⟪shiftGradVec Γ w.1 j, w.2⟫_ℝ| ≤ Cp * (1 + ‖w.1‖) * (1 + ‖w.2‖) :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul (hp w.1) (by linarith) (norm_nonneg _) (by positivity))
    have hsq : |⟪shiftGradVec Γ w.1 j, w.2⟫_ℝ ^ 2| ≤ (Cp * (1 + ‖w.1‖) * (1 + ‖w.2‖)) ^ 2 := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    have h3 := abs_blockNormSq_sub_le j w.2
    rw [abs_mul]
    have hmul := mul_le_mul hsq h3 (abs_nonneg _) (by positivity)
    linarith [show (Cp * (1 + ‖w.1‖) * (1 + ‖w.2‖)) ^ 2 * ((1 + (d : ℝ)) * (1 + ‖w.2‖) ^ 2) =
      Cp ^ 2 * (1 + (d : ℝ)) * ((1 + ‖w.1‖) ^ 2 * (1 + ‖w.2‖) ^ 4) by ring]
  choose C hC hterm' using hterm
  have hS : 0 ≤ ∑ j, C j := Finset.sum_nonneg fun j _ ↦ hC j
  refine ⟨(1 / 2 : ℝ) * ∑ j, C j, by positivity, fun w ↦ ?_⟩
  rw [quadBiasXBlock, norm_smul, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
  have hsum : |∑ j : Fin n, ⟪shiftGradVec Γ w.1 j, w.2⟫_ℝ ^ 2 * (blockNormSq j w.2 - (d : ℝ))| ≤
      (∑ j, C j) * ((1 + ‖w.1‖) ^ 2 * (1 + ‖w.2‖) ^ 4) := by
    calc
      _ ≤ ∑ j : Fin n, |⟪shiftGradVec Γ w.1 j, w.2⟫_ℝ ^ 2 * (blockNormSq j w.2 - (d : ℝ))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin n, C j * ((1 + ‖w.1‖) ^ 2 * (1 + ‖w.2‖) ^ 4) :=
        Finset.sum_le_sum fun j _ ↦ hterm' j w
      _ = (∑ j, C j) * ((1 + ‖w.1‖) ^ 2 * (1 + ‖w.2‖) ^ 4) := by simp_rw [← Finset.sum_mul]
  have hblk : ‖playerBlock w.1.1 i‖ ≤ 1 + ‖w.1‖ :=
    (norm_playerBlock_le w.1.1 i).trans ((norm_fst_le w.1).trans (by linarith))
  have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ 1 / 2 by norm_num))
    hblk (norm_nonneg _) (by positivity)
  linarith [show (1 / 2 : ℝ) * ((∑ j, C j) * ((1 + ‖w.1‖) ^ 2 * (1 + ‖w.2‖) ^ 4)) * (1 + ‖w.1‖) =
    (1 / 2 : ℝ) * (∑ j, C j) * ((1 + ‖w.1‖) ^ 3 * (1 + ‖w.2‖) ^ 4) by ring]

theorem exists_norm_mainLamBlock_le (Γ : QuadraticGNEGame n d m) (i : Fin n) :
    ∃ C ≥ 0, ∀ (z : PrimalDualSpace n d m) (w : NoiseSpace n d m),
      ‖mainLamBlock Γ z w i‖ ≤ C * (1 + ‖z‖) * ((1 + ‖w.1‖) ^ 2 * (1 + ‖w.2‖) ^ 4) := by
  obtain ⟨Cn, hCn, hn⟩ := exists_norm_gradLagrangian_le Γ i
  obtain ⟨Cp, hCp, hp⟩ := exists_norm_shiftGradVec_le Γ i
  refine ⟨Cn * Cp * (1 + (d : ℝ)), by positivity, fun z w ↦ ?_⟩
  rw [mainLamBlock, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul]
  have h1 : |⟪Γ.gradLagrangian i (primalPart z) (dualBlock (dualPart z) i), w.2⟫_ℝ| ≤
      Cn * (1 + ‖z‖) * (1 + ‖w.2‖) :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hn z) (by linarith) (norm_nonneg _) (by positivity))
  have h2 : |⟪shiftGradVec Γ w.1 i, w.2⟫_ℝ| ≤ Cp * (1 + ‖w.1‖) * (1 + ‖w.2‖) :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hp w.1) (by linarith) (norm_nonneg _) (by positivity))
  have h3 := abs_blockNormSq_sub_le i w.2
  have h4 : ‖dualBlock w.1.2 i‖ ≤ 1 + ‖w.1‖ :=
    (norm_dualBlock_le w.1.2 i).trans ((norm_snd_le w.1).trans (by linarith))
  have hmul := mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)) h3
    (abs_nonneg _) (by positivity)) h4 (norm_nonneg _) (by positivity)
  linarith [show (Cn * (1 + ‖z‖) * (1 + ‖w.2‖)) * (Cp * (1 + ‖w.1‖) * (1 + ‖w.2‖)) *
      ((1 + (d : ℝ)) * (1 + ‖w.2‖) ^ 2) * (1 + ‖w.1‖) =
      Cn * Cp * (1 + (d : ℝ)) * (1 + ‖z‖) * ((1 + ‖w.1‖) ^ 2 * (1 + ‖w.2‖) ^ 4) by ring]

theorem exists_norm_quadBiasLamBlock_le (Γ : QuadraticGNEGame n d m) (i : Fin n) :
    ∃ C ≥ 0, ∀ w : NoiseSpace n d m,
      ‖quadBiasLamBlock Γ w i‖ ≤ C * ((1 + ‖w.1‖) ^ 3 * (1 + ‖w.2‖) ^ 4) := by
  obtain ⟨Cp, hCp, hp⟩ := exists_norm_shiftGradVec_le Γ i
  refine ⟨(1 / 2 : ℝ) * Cp ^ 2 * (1 + (d : ℝ)), by positivity, fun w ↦ ?_⟩
  rw [quadBiasLamBlock, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
  have h2 : |⟪shiftGradVec Γ w.1 i, w.2⟫_ℝ| ≤ Cp * (1 + ‖w.1‖) * (1 + ‖w.2‖) :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hp w.1) (by linarith) (norm_nonneg _) (by positivity))
  have hsq : |⟪shiftGradVec Γ w.1 i, w.2⟫_ℝ ^ 2| ≤ (Cp * (1 + ‖w.1‖) * (1 + ‖w.2‖)) ^ 2 := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  have h3 := abs_blockNormSq_sub_le i w.2
  have h4 : ‖dualBlock w.1.2 i‖ ≤ 1 + ‖w.1‖ :=
    (norm_dualBlock_le w.1.2 i).trans ((norm_snd_le w.1).trans (by linarith))
  have hmul := mul_le_mul (mul_le_mul_of_nonneg_left
    (mul_le_mul hsq h3 (abs_nonneg _) (by positivity)) (show (0 : ℝ) ≤ 1 / 2 by norm_num))
    h4 (norm_nonneg _) (by positivity)
  linarith [show (1 / 2 : ℝ) * ((Cp * (1 + ‖w.1‖) * (1 + ‖w.2‖)) ^ 2 *
      ((1 + (d : ℝ)) * (1 + ‖w.2‖) ^ 2)) * (1 + ‖w.1‖) =
      (1 / 2 : ℝ) * Cp ^ 2 * (1 + (d : ℝ)) * ((1 + ‖w.1‖) ^ 3 * (1 + ‖w.2‖) ^ 4) by ring]

/-- Uniform polynomial growth bound on `gradEst Γ σ δ z w` in `z` and `w = ((ξ_x, ξ_λ), η)`. -/
theorem exists_norm_gradEst_le (Γ : QuadraticGNEGame n d m)
    (hSymm : ∀ j : Fin n, (Γ.Q j).IsSymm) {σ δ : ℝ} (hσ : σ ≠ 0) (hδ : δ ≠ 0) :
    ∃ C ≥ 0, ∀ (z : PrimalDualSpace n d m) (w : NoiseSpace n d m),
      ‖gradEst Γ σ δ z w‖ ≤ C * (1 + ‖z‖) * ((1 + ‖w.1‖) ^ 3 * (1 + ‖w.2‖) ^ 4) := by
  have hx : ∀ i : Fin n, ∃ Ci ≥ 0, ∀ (z : PrimalDualSpace n d m) (w : NoiseSpace n d m),
      ‖gradEstXBlock Γ σ δ z w i‖ ≤ Ci * (1 + ‖z‖) * ((1 + ‖w.1‖) ^ 3 * (1 + ‖w.2‖) ^ 4) := by
    intro i
    obtain ⟨Cm, hCm, hm⟩ := exists_norm_mainXBlock_le Γ i
    obtain ⟨Cb, hCb, hb⟩ := exists_norm_quadBiasXBlock_le Γ i
    refine ⟨Cm + |δ| * Cb, by positivity, fun z w ↦ ?_⟩
    rw [gradEstXBlock_eq_main_add_bias Γ hSymm hσ hδ z w i]
    set P := (1 + ‖w.1‖) ^ 3 * (1 + ‖w.2‖) ^ 4
    have hP : 0 ≤ P := by positivity
    have h1 : ‖mainXBlock Γ z w i‖ ≤ Cm * (1 + ‖z‖) * P :=
      (hm z w).trans (mul_le_mul_of_nonneg_left
        (poly_mono_noise (by norm_num) le_rfl w) (by positivity))
    have h2 : ‖δ • quadBiasXBlock Γ w i‖ ≤ |δ| * Cb * (1 + ‖z‖) * P := by
      rw [norm_smul, Real.norm_eq_abs]
      have hb' : |δ| * ‖quadBiasXBlock Γ w i‖ ≤ |δ| * (Cb * P) :=
        mul_le_mul_of_nonneg_left (hb w) (abs_nonneg δ)
      have hz1 : 1 ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
      have hscale := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hz1 (show 0 ≤ |δ| * Cb by positivity)) hP
      linarith
    calc
      ‖_ + _‖ ≤ _ + _ := norm_add_le _ _
      _ ≤ _ := add_le_add h1 h2
      _ = (Cm + |δ| * Cb) * (1 + ‖z‖) * P := by ring
  have hlam : ∀ i : Fin n, ∃ Ci ≥ 0, ∀ (z : PrimalDualSpace n d m) (w : NoiseSpace n d m),
      ‖gradEstLamBlock Γ σ δ z w i‖ ≤ Ci * (1 + ‖z‖) * ((1 + ‖w.1‖) ^ 3 * (1 + ‖w.2‖) ^ 4) := by
    intro i
    obtain ⟨Cm, hCm, hm⟩ := exists_norm_mainLamBlock_le Γ i
    obtain ⟨Cb, hCb, hb⟩ := exists_norm_quadBiasLamBlock_le Γ i
    refine ⟨Cm + |δ| * Cb, by positivity, fun z w ↦ ?_⟩
    rw [gradEstLamBlock_eq_main_add_bias Γ (hSymm i) hσ hδ z w]
    set P := (1 + ‖w.1‖) ^ 3 * (1 + ‖w.2‖) ^ 4
    have hP : 0 ≤ P := by positivity
    have h1 : ‖mainLamBlock Γ z w i‖ ≤ Cm * (1 + ‖z‖) * P :=
      (hm z w).trans (mul_le_mul_of_nonneg_left
        (poly_mono_noise (by norm_num) le_rfl w) (by positivity))
    have h2 : ‖δ • quadBiasLamBlock Γ w i‖ ≤ |δ| * Cb * (1 + ‖z‖) * P := by
      rw [norm_smul, Real.norm_eq_abs]
      have hb' : |δ| * ‖quadBiasLamBlock Γ w i‖ ≤ |δ| * (Cb * P) :=
        mul_le_mul_of_nonneg_left (hb w) (abs_nonneg δ)
      have hz1 : 1 ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
      have hscale := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hz1 (show 0 ≤ |δ| * Cb by positivity)) hP
      linarith
    calc
      ‖_ + _‖ ≤ _ + _ := norm_add_le _ _
      _ ≤ _ := add_le_add h1 h2
      _ = (Cm + |δ| * Cb) * (1 + ‖z‖) * P := by ring
  choose Cx hCx hx' using hx
  choose Cl hCl hl' using hlam
  have hSx : 0 ≤ ∑ i, Cx i := Finset.sum_nonneg fun i _ ↦ hCx i
  have hSl : 0 ≤ ∑ i, Cl i := Finset.sum_nonneg fun i _ ↦ hCl i
  refine ⟨(∑ i, Cx i) + (∑ i, Cl i), add_nonneg hSx hSl, fun z w ↦ ?_⟩
  set M := (1 + ‖z‖) * ((1 + ‖w.1‖) ^ 3 * (1 + ‖w.2‖) ^ 4)
  have hM : 0 ≤ M := by positivity
  have hsq : ‖gradEst Γ σ δ z w‖ ^ 2 ≤ (((∑ i, Cx i) + (∑ i, Cl i)) * M) ^ 2 := by
    have hdecomp : ‖gradEst Γ σ δ z w‖ ^ 2 =
        (∑ i : Fin n, ‖gradEstXBlock Γ σ δ z w i‖ ^ 2) +
          (∑ i : Fin n, ‖gradEstLamBlock Γ σ δ z w i‖ ^ 2) := by
      conv_lhs => rw [← mkPrimalDual_primalPart_dualPart (gradEst Γ σ δ z w),
        norm_sq_mkPrimalDual, norm_sq_actionSpace_eq_sum_playerBlock,
        norm_sq_dualSpace_eq_sum_dualBlock]
      simp only [playerBlock_primalPart_gradEst, dualBlock_dualPart_gradEst]
    rw [hdecomp]
    have hsum_x : (∑ i : Fin n, ‖gradEstXBlock Γ σ δ z w i‖ ^ 2) ≤ ((∑ i, Cx i) * M) ^ 2 := by
      calc
        ∑ i : Fin n, ‖gradEstXBlock Γ σ δ z w i‖ ^ 2 ≤ ∑ i : Fin n, (Cx i * M) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦
            pow_le_pow_left₀ (norm_nonneg _) (by simpa only [M, mul_assoc] using hx' i z w) 2
        _ = (∑ i, (Cx i) ^ 2) * M ^ 2 := by simp_rw [mul_pow, ← Finset.sum_mul]
        _ ≤ (∑ i, Cx i) ^ 2 * M ^ 2 :=
          mul_le_mul_of_nonneg_right (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ hCx i)
            (sq_nonneg M)
        _ = ((∑ i, Cx i) * M) ^ 2 := (mul_pow _ _ 2).symm
    have hsum_l : (∑ i : Fin n, ‖gradEstLamBlock Γ σ δ z w i‖ ^ 2) ≤ ((∑ i, Cl i) * M) ^ 2 := by
      calc
        ∑ i : Fin n, ‖gradEstLamBlock Γ σ δ z w i‖ ^ 2 ≤ ∑ i : Fin n, (Cl i * M) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦
            pow_le_pow_left₀ (norm_nonneg _) (by simpa only [M, mul_assoc] using hl' i z w) 2
        _ = (∑ i, (Cl i) ^ 2) * M ^ 2 := by simp_rw [mul_pow, ← Finset.sum_mul]
        _ ≤ (∑ i, Cl i) ^ 2 * M ^ 2 :=
          mul_le_mul_of_nonneg_right (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ hCl i)
            (sq_nonneg M)
        _ = ((∑ i, Cl i) * M) ^ 2 := (mul_pow _ _ 2).symm
    have hcross : 0 ≤ 2 * (((∑ i, Cx i) * M) * ((∑ i, Cl i) * M)) :=
      mul_nonneg zero_le_two (mul_nonneg (mul_nonneg hSx hM) (mul_nonneg hSl hM))
    linarith [show (((∑ i, Cx i) + (∑ i, Cl i)) * M) ^ 2 =
      ((∑ i, Cx i) * M) ^ 2 + ((∑ i, Cl i) * M) ^ 2 +
        2 * (((∑ i, Cx i) * M) * ((∑ i, Cl i) * M)) by ring]
  have hrhs : 0 ≤ ((∑ i, Cx i) + (∑ i, Cl i)) * M := mul_nonneg (add_nonneg hSx hSl) hM
  have hnorm : ‖gradEst Γ σ δ z w‖ ≤ ((∑ i, Cx i) + (∑ i, Cl i)) * M :=
    (sq_le_sq₀ (norm_nonneg _) hrhs).mp hsq
  simpa only [M, mul_assoc] using hnorm

/-- For fixed `z`, the gradient estimator belongs to `L^p(noiseMeasure n d m)` for all `p ≠ ⊤`. -/
theorem memLp_gradEst_noise (Γ : QuadraticGNEGame n d m)
    (hSymm : ∀ j : Fin n, (Γ.Q j).IsSymm) {σ δ : ℝ} (hσ : σ ≠ 0) (hδ : δ ≠ 0)
    (z : PrimalDualSpace n d m) {p : ℝ≥0∞} (hp : p ≠ ⊤) :
    MemLp (fun w ↦ gradEst Γ σ δ z w) p (noiseMeasure n d m) := by
  obtain ⟨C, _, hC⟩ := exists_norm_gradEst_le Γ hSymm hσ hδ
  have hcont : Continuous (fun w ↦ gradEst Γ σ δ z w) :=
    (gradEst_continuous Γ σ δ).comp (continuous_const.prodMk continuous_id)
  rw [← memLp_norm_iff hcont.aestronglyMeasurable]
  exact memLp_of_norm_le_poly_noise (f := fun w ↦ ‖gradEst Γ σ δ z w‖)
    (C := C * (1 + ‖z‖)) (k₁ := 3) (k₂ := 4)
    hcont.norm.aestronglyMeasurable
    (fun w ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hC z w) hp

/-- For fixed `z`, `w ↦ gradEst Γ σ δ z w` is Bochner integrable under `noiseMeasure n d m`. -/
theorem integrable_gradEst_noise (Γ : QuadraticGNEGame n d m)
    (hSymm : ∀ j : Fin n, (Γ.Q j).IsSymm) {σ δ : ℝ} (hσ : σ ≠ 0) (hδ : δ ≠ 0)
    (z : PrimalDualSpace n d m) :
    Integrable (fun w ↦ gradEst Γ σ δ z w) (noiseMeasure n d m) :=
  memLp_one_iff_integrable.mp (memLp_gradEst_noise Γ hSymm hσ hδ z ENNReal.one_ne_top)

private lemma exists_noise_poly_bound (n d : ℕ) (m : Fin n → ℕ) {C : ℝ} (hC : 0 ≤ C) :
    ∃ M : NoiseSpace n d m → ℝ,
      Measurable M ∧ MemLp M 2 (noiseMeasure n d m) ∧
      ∀ w, M w = C * ((1 + ‖w.1‖) ^ 3 * (1 + ‖w.2‖) ^ 4) := by
  refine ⟨fun w ↦ C * ((1 + ‖w.1‖) ^ 3 * (1 + ‖w.2‖) ^ 4), ?_, ?_, fun _ ↦ rfl⟩
  · exact measurable_const.mul
      (((measurable_const.add continuous_fst.norm.measurable).pow_const 3).mul
        ((measurable_const.add continuous_snd.norm.measurable).pow_const 4))
  · refine memLp_of_norm_le_poly_noise
      (f := fun w : NoiseSpace n d m ↦ C * ((1 + ‖w.1‖) ^ 3 * (1 + ‖w.2‖) ^ 4))
      (C := C) (k₁ := 3) (k₂ := 4)
      ((measurable_const.mul
        (((measurable_const.add continuous_fst.norm.measurable).pow_const 3).mul
          ((measurable_const.add
            continuous_snd.norm.measurable).pow_const 4))).aestronglyMeasurable)
      (fun w ↦ ?_) ENNReal.ofNat_ne_top
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]

/-- If `Z ∈ L^2(P)` is `m₀`-measurable and `W` is independent of `m₀` with law `noiseMeasure n d m`,
then `ω ↦ gradEst Γ σ δ (Z ω) (W ω)` belongs to `L^2(P)`. -/
theorem memLp_two_gradEst_comp {Ω : Type*} {m₀ mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (Γ : QuadraticGNEGame n d m)
    (hSymm : ∀ j : Fin n, (Γ.Q j).IsSymm) {σ δ : ℝ} (hσ : σ ≠ 0) (hδ : δ ≠ 0)
    (hm₀ : m₀ ≤ mΩ) {Z : Ω → PrimalDualSpace n d m} {W : Ω → NoiseSpace n d m}
    (hZ_meas : Measurable[m₀] Z) (hZ_lp : MemLp Z 2 P)
    (hW_meas : Measurable W) (hW_ind : Indep (MeasurableSpace.comap W inferInstance) m₀ P)
    (hW_law : HasLaw W (noiseMeasure n d m) P) :
    MemLp (fun ω ↦ gradEst Γ σ δ (Z ω) (W ω)) 2 P := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_gradEst_le Γ hSymm hσ hδ
  obtain ⟨M, hM_meas, hM_lp_noise, hM_eq⟩ := exists_noise_poly_bound n d m hC
  have hZ_mΩ : Measurable Z := hZ_meas.mono hm₀ le_rfl
  have hcomp_meas : Measurable (fun ω ↦ gradEst Γ σ δ (Z ω) (W ω)) :=
    (gradEst_continuous Γ σ δ).measurable.comp (hZ_mΩ.prodMk hW_meas)
  have hM_lp : MemLp (M ∘ W) 2 P := hW_law.memLp_comp hM_lp_noise
  have h1Z_lp : MemLp (fun ω ↦ 1 + ‖Z ω‖) 2 P := (memLp_const (1 : ℝ)).add hZ_lp.norm
  have hZ_ind_W : IndepFun Z W P :=
    indep_of_indep_of_le_left hW_ind.symm (measurable_iff_comap_le.mp hZ_meas)
  have hg1 : Measurable (fun z : PrimalDualSpace n d m ↦ ENNReal.ofReal ((1 + ‖z‖) ^ 2)) :=
    ENNReal.measurable_ofReal.comp
      ((measurable_const.add continuous_norm.measurable).pow_const 2)
  have hg2 : Measurable (fun w : NoiseSpace n d m ↦ ENNReal.ofReal ((M w) ^ 2)) :=
    ENNReal.measurable_ofReal.comp (hM_meas.pow_const 2)
  have h1Z_ind_M : IndepFun (fun ω ↦ ENNReal.ofReal ((1 + ‖Z ω‖) ^ 2))
      (fun ω ↦ ENNReal.ofReal ((M (W ω)) ^ 2)) P := hZ_ind_W.comp hg1 hg2
  have hlint_mul :
      ∫⁻ ω, ENNReal.ofReal ((1 + ‖Z ω‖) ^ 2) * ENNReal.ofReal ((M (W ω)) ^ 2) ∂P =
        (∫⁻ ω, ENNReal.ofReal ((1 + ‖Z ω‖) ^ 2) ∂P) *
          (∫⁻ ω, ENNReal.ofReal ((M (W ω)) ^ 2) ∂P) :=
    lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
      (hg1.comp hZ_mΩ) (hg2.comp hW_meas) h1Z_ind_M
  have hfin1 : ∫⁻ ω, ENNReal.ofReal ((1 + ‖Z ω‖) ^ 2) ∂P < ⊤ := by
    have h := h1Z_lp.integrable_sq.hasFiniteIntegral
    rw [HasFiniteIntegral] at h
    simpa [Real.eNorm_eq_ofReal (sq_nonneg _)] using h
  have hfin2 : ∫⁻ ω, ENNReal.ofReal ((M (W ω)) ^ 2) ∂P < ⊤ := by
    have h := hM_lp.integrable_sq.hasFiniteIntegral
    rw [HasFiniteIntegral] at h
    simpa [Real.eNorm_eq_ofReal (sq_nonneg _)] using h
  rw [memLp_two_iff_integrable_sq_norm hcomp_meas.aestronglyMeasurable]
  refine ⟨(hcomp_meas.norm.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  calc
    ∫⁻ ω, ‖‖gradEst Γ σ δ (Z ω) (W ω)‖ ^ 2‖ₑ ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal ((1 + ‖Z ω‖) ^ 2) * ENNReal.ofReal ((M (W ω)) ^ 2) ∂P := by
      refine lintegral_mono fun ω ↦ ?_
      rw [Real.eNorm_eq_ofReal (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hb : ‖gradEst Γ σ δ (Z ω) (W ω)‖ ≤ (1 + ‖Z ω‖) * M (W ω) := by
        have := hbound (Z ω) (W ω)
        rw [hM_eq]; linarith
      calc
        ‖gradEst Γ σ δ (Z ω) (W ω)‖ ^ 2 ≤ ((1 + ‖Z ω‖) * M (W ω)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hb 2
        _ = (1 + ‖Z ω‖) ^ 2 * (M (W ω)) ^ 2 := mul_pow _ _ 2
    _ = (∫⁻ ω, ENNReal.ofReal ((1 + ‖Z ω‖) ^ 2) ∂P) *
          (∫⁻ ω, ENNReal.ofReal ((M (W ω)) ^ 2) ∂P) := hlint_mul
    _ < ⊤ := ENNReal.mul_lt_top hfin1 hfin2

end ContinuityAndIntegrability

end Papers.arxiv_2512_18330
