module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Ranganath, Mukesh Singhal, Roummel
   Marcia, "Symmetric Rank-One Quasi-Newton Methods for Deep Learning Using Cubic
   Regularization", arXiv:2502.12298, https://arxiv.org/abs/2502.12298v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.SecondOrder.CubicRegularization.Convergence
public import PaperLib.Optimization.SecondOrder.CubicRegularization.SR1
public import PaperLib.Optimization.SecondOrder.CubicRegularization.ShapeNorm
public import PaperLib.Probability.StochasticApproximation.VarianceReduction
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Core Definitions for ARCs-LSR1 (`arXiv:2502.12298`)

Core paper-specific definitions, subproblem formulas, Algorithm 1 predicates, and standing
assumptions **A1**–**A4** for *Symmetric Rank-One Quasi-Newton Methods for Deep Learning Using Cubic
Regularization* (`arXiv:2502.12298`, Ranganath–Singhal–Marcia, 2025), stated directly on
canonical `Mathlib` and `PaperLib` carriers inside `namespace Papers.arxiv_2502_12298`.

## Main declarations

- **Empirical risk & minibatch gradients**: `empiricalRisk`, `empiricalRiskWithData`,
  `batchGradient`, `secantStep`, `secantGradDiff`, `stochasticSecantDiff`.
- **Limited-memory SR1 window & linear operator**: `lsr1WindowPairs`, `lsr1ApproxMatrix`,
  `lsr1LinOp`, `IsGenEigenpair`, `IsMinGenEigenvalue`.
- **Subproblem formulas & termination**: `paperCubicCoeff`, `paperCubic1DStep`,
  `paperFullCubicStep`, `paperPracticalCubicStep`, `lsr1TerminateCond`.
- **Algorithm 1 transitions & bounded loop**: `arcsLsr1TrialStep`, `arcsLsr1Step`,
  `arcsLsr1BoundedIter`.
- **Assumptions A1–A4**: `IsObjC1`, `IsObjBddBelow`, `SubseqGradEquicont`,
  `IsStochasticBatchSchedule`.

## Source correspondence

- `Sections/Intro.tex` (`\label{eq:emp}`, secant condition): `empiricalRisk`,
  `empiricalRiskWithData`, `secantStep`, `secantGradDiff`.
- `Sections/LimitedSimRank1.tex`:
  - Limited-memory pairs & `\label{eq:SR1_B0}`: `lsr1WindowPairs`, `lsr1ApproxMatrix`, `lsr1LinOp`.
  - `\label{eq:Ck}`, `\label{eq:sstar}`: `paperCubicCoeff`, `paperCubic1DStep`,
    `paperFullCubicStep`.
  - `\label{eq:Cparallel}`, `\label{eq:alphastar}`:
    `paperPracticalCubicStep`.
  - `\label{eq:acceptance2}`, `\label{alg:LSR1ARC}`: `lsr1TerminateCond`, `IsGenEigenpair`,
    `IsMinGenEigenvalue`, `arcsLsr1TrialStep`, `arcsLsr1Step`, `arcsLsr1BoundedIter`.
  - **A1**–**A3**: `IsObjC1`, `IsObjBddBelow`, `SubseqGradEquicont`.
  - Stochastic gradient, secant difference, and **A4**: `batchGradient`, `stochasticSecantDiff`,
    `IsStochasticBatchSchedule`.

## Formalization notes

See `Papers/arxiv_2502_12298/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2502_12298/Errata.lean`.
-/

public section

namespace Papers.arxiv_2502_12298

open Filter Finset Matrix PaperLib.Optimization ProbabilityTheory
open scoped Topology

section EmpiricalRisk

/-- Empirical risk objective `f(θ) = (#α)⁻¹ ∑ i, f_i θ`. -/
noncomputable def empiricalRisk {α : Type*} [Fintype α] {n : ℕ}
    (loss : α → EuclideanSpace ℝ (Fin n) → ℝ) (θ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  miniBatchAvg (fun i ↦ loss i θ) Finset.univ

/-- Definitional unfolding of `empiricalRisk`. -/
theorem empiricalRisk_def {α : Type*} [Fintype α] {n : ℕ}
    (loss : α → EuclideanSpace ℝ (Fin n) → ℝ) :
    empiricalRisk loss = fun θ ↦ miniBatchAvg (fun i ↦ loss i θ) Finset.univ := by
  rfl

/-- Evaluation of `empiricalRisk` as a cardinality-normalized sum. -/
@[simp, grind =]
theorem empiricalRisk_apply {α : Type*} [Fintype α] {n : ℕ}
    (loss : α → EuclideanSpace ℝ (Fin n) → ℝ) (θ : EuclideanSpace ℝ (Fin n)) :
    empiricalRisk loss θ = (Fintype.card α : ℝ)⁻¹ * ∑ i : α, loss i θ := by
  dsimp [empiricalRisk]
  rw [miniBatchAvg_def, Finset.card_univ, smul_eq_mul]

/-- Data-indexed empirical risk `N⁻¹ ∑_{i=1}^N f_i(x_i, y_i; θ)` for `data : Fin N → X × Y`. -/
noncomputable def empiricalRiskWithData {X Y : Type*} {n N : ℕ}
    (data : Fin N → X × Y) (loss : X → Y → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  empiricalRisk (fun i θ' ↦ loss (data i).1 (data i).2 θ') θ

/-- Definitional unfolding of `empiricalRiskWithData`. -/
theorem empiricalRiskWithData_def {X Y : Type*} {n N : ℕ}
    (data : Fin N → X × Y) (loss : X → Y → EuclideanSpace ℝ (Fin n) → ℝ) :
    empiricalRiskWithData data loss =
      fun θ ↦ empiricalRisk (fun i θ' ↦ loss (data i).1 (data i).2 θ') θ := by
  rfl

/-- Evaluation of `empiricalRiskWithData`. -/
@[simp, grind =]
theorem empiricalRiskWithData_apply {X Y : Type*} {n N : ℕ}
    (data : Fin N → X × Y) (loss : X → Y → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) :
    empiricalRiskWithData data loss θ =
      (N : ℝ)⁻¹ * ∑ i : Fin N, loss (data i).1 (data i).2 θ := by
  dsimp [empiricalRiskWithData]
  rw [empiricalRisk_apply, Fintype.card_fin]

/-- Minibatch stochastic gradient `(|B|⁻¹) ∑_{i ∈ B} ∇ f_i(θ)`. -/
noncomputable def batchGradient {α : Type*} {n : ℕ}
    (loss : α → EuclideanSpace ℝ (Fin n) → ℝ) (batch : Finset α)
    (θ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  miniBatchAvg (fun i ↦ gradient (loss i) θ) batch

/-- Definitional unfolding of `batchGradient`. -/
theorem batchGradient_def {α : Type*} {n : ℕ}
    (loss : α → EuclideanSpace ℝ (Fin n) → ℝ) (batch : Finset α) :
    batchGradient loss batch = fun θ ↦ miniBatchAvg (fun i ↦ gradient (loss i) θ) batch := by
  rfl

/-- Evaluation of `batchGradient`. -/
@[simp, grind =]
theorem batchGradient_apply {α : Type*} {n : ℕ}
    (loss : α → EuclideanSpace ℝ (Fin n) → ℝ) (batch : Finset α)
    (θ : EuclideanSpace ℝ (Fin n)) :
    batchGradient loss batch θ = (#batch : ℝ)⁻¹ • ∑ i ∈ batch, gradient (loss i) θ := by
  dsimp [batchGradient]
  rw [miniBatchAvg_def]

end EmpiricalRisk

section SecantAndWindow

/-- Secant iterate difference `s_k = θ_{k+1} - θ_k` in coordinate coordinates `Fin n → ℝ`. -/
def secantStep {n : ℕ} (θ : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) : Fin n → ℝ :=
  (θ (k + 1) - θ k).ofLp

/-- Definitional unfolding of `secantStep`. -/
theorem secantStep_def {n : ℕ} (θ : ℕ → EuclideanSpace ℝ (Fin n)) :
    secantStep θ = fun k ↦ (θ (k + 1) - θ k).ofLp := by
  rfl

/-- Evaluation of `secantStep`. -/
@[simp, grind =]
theorem secantStep_apply {n : ℕ} (θ : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    secantStep θ k = (θ (k + 1) - θ k).ofLp := by
  rfl

/-- Secant gradient difference `y_k = ∇ f(θ_{k+1}) - ∇ f(θ_k)` in coordinate coordinates. -/
noncomputable def secantGradDiff {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) : Fin n → ℝ :=
  (gradient f (θ (k + 1)) - gradient f (θ k)).ofLp

/-- Definitional unfolding of `secantGradDiff`. -/
theorem secantGradDiff_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : ℕ → EuclideanSpace ℝ (Fin n)) :
    secantGradDiff f θ = fun k ↦ (gradient f (θ (k + 1)) - gradient f (θ k)).ofLp := by
  rfl

/-- Evaluation of `secantGradDiff`. -/
@[simp, grind =]
theorem secantGradDiff_apply {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    secantGradDiff f θ k = (gradient f (θ (k + 1)) - gradient f (θ k)).ofLp := by
  rfl

/-- Stochastic secant gradient difference `ỹ_k = g̃_{k+1} - g̃_k`. -/
noncomputable def stochasticSecantDiff {α : Type*} {n : ℕ}
    (loss : α → EuclideanSpace ℝ (Fin n) → ℝ) (batch : ℕ → Finset α)
    (θ : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) : Fin n → ℝ :=
  (batchGradient loss (batch (k + 1)) (θ (k + 1)) - batchGradient loss (batch k) (θ k)).ofLp

/-- Definitional unfolding of `stochasticSecantDiff`. -/
theorem stochasticSecantDiff_def {α : Type*} {n : ℕ}
    (loss : α → EuclideanSpace ℝ (Fin n) → ℝ) (batch : ℕ → Finset α)
    (θ : ℕ → EuclideanSpace ℝ (Fin n)) :
    stochasticSecantDiff loss batch θ = fun k ↦
      (batchGradient loss (batch (k + 1)) (θ (k + 1)) -
        batchGradient loss (batch k) (θ k)).ofLp := by
  rfl

/-- Evaluation of `stochasticSecantDiff`. -/
@[simp, grind =]
theorem stochasticSecantDiff_apply {α : Type*} {n : ℕ}
    (loss : α → EuclideanSpace ℝ (Fin n) → ℝ) (batch : ℕ → Finset α)
    (θ : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    stochasticSecantDiff loss batch θ k =
      (batchGradient loss (batch (k + 1)) (θ (k + 1)) -
        batchGradient loss (batch k) (θ k)).ofLp := by
  rfl

/-- Chronological window of the most recent `min m k` pairs `(s_j, y_j)` before index `k`. -/
def lsr1WindowPairs {n : ℕ} (s y : ℕ → Fin n → ℝ) (m k : ℕ) :
    List ((Fin n → ℝ) × (Fin n → ℝ)) :=
  (List.range (min m k)).map fun i ↦ (s (k - min m k + i), y (k - min m k + i))

/-- Definitional unfolding of `lsr1WindowPairs`. -/
theorem lsr1WindowPairs_def {n : ℕ} (s y : ℕ → Fin n → ℝ) (m k : ℕ) :
    lsr1WindowPairs s y m k =
      (List.range (min m k)).map fun i ↦ (s (k - min m k + i), y (k - min m k + i)) := by
  rfl

/-- Empty window `lsr1WindowPairs s y m 0 = []`. -/
@[simp, grind =]
theorem lsr1WindowPairs_zero {n : ℕ} (s y : ℕ → Fin n → ℝ) (m : ℕ) :
    lsr1WindowPairs s y m 0 = [] := by
  simp [lsr1WindowPairs_def]

/-- Window length equals `min m k`. -/
@[simp, grind =]
theorem length_lsr1WindowPairs {n : ℕ} (s y : ℕ → Fin n → ℝ) (m k : ℕ) :
    (lsr1WindowPairs s y m k).length = min m k := by
  simp [lsr1WindowPairs_def]

/-- Limited-memory SR1 Hessian approximation matrix formed by folding `sr1Update` over the last
`min m k` pairs starting from `B₀`. -/
noncomputable def lsr1ApproxMatrix {n : ℕ} (B₀ : Matrix (Fin n) (Fin n) ℝ)
    (s y : ℕ → Fin n → ℝ) (m k : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  sr1Window B₀ (lsr1WindowPairs s y m k)

/-- Definitional unfolding of `lsr1ApproxMatrix`. -/
theorem lsr1ApproxMatrix_def {n : ℕ} (B₀ : Matrix (Fin n) (Fin n) ℝ)
    (s y : ℕ → Fin n → ℝ) (m k : ℕ) :
    lsr1ApproxMatrix B₀ s y m k = sr1Window B₀ (lsr1WindowPairs s y m k) := by
  rfl

/-- At `k = 0`, `lsr1ApproxMatrix B₀ s y m 0 = B₀`. -/
@[simp, grind =]
theorem lsr1ApproxMatrix_zero {n : ℕ} (B₀ : Matrix (Fin n) (Fin n) ℝ)
    (s y : ℕ → Fin n → ℝ) (m : ℕ) :
    lsr1ApproxMatrix B₀ s y m 0 = B₀ := by
  simp [lsr1ApproxMatrix_def]

/-- Continuous Euclidean linear operator induced by `lsr1ApproxMatrix B₀ s y m k`. -/
noncomputable def lsr1LinOp {n : ℕ} (B₀ : Matrix (Fin n) (Fin n) ℝ)
    (s y : ℕ → Fin n → ℝ) (m k : ℕ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) (n := Fin n)).trans LinearMap.toContinuousLinearMap
    (lsr1ApproxMatrix B₀ s y m k)

/-- Definitional unfolding of `lsr1LinOp`. -/
theorem lsr1LinOp_def {n : ℕ} (B₀ : Matrix (Fin n) (Fin n) ℝ)
    (s y : ℕ → Fin n → ℝ) (m k : ℕ) :
    lsr1LinOp B₀ s y m k =
      (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) (n := Fin n)).trans
        LinearMap.toContinuousLinearMap (lsr1ApproxMatrix B₀ s y m k) := by
  rfl

/-- Generalized eigenvalue relation `(Sᵀ * Y) *ᵥ u = λ • ((Sᵀ * S) *ᵥ u)` with `u ≠ 0`. -/
def IsGenEigenpair {n k : ℕ} (S Y : Matrix (Fin n) (Fin k) ℝ)
    (lam : ℝ) (u : Fin k → ℝ) : Prop :=
  u ≠ 0 ∧ (Sᵀ * Y) *ᵥ u = lam • ((Sᵀ * S) *ᵥ u)

/-- Definitional unfolding of `IsGenEigenpair`. -/
theorem isGenEigenpair_def {n k : ℕ} (S Y : Matrix (Fin n) (Fin k) ℝ)
    (lam : ℝ) (u : Fin k → ℝ) :
    IsGenEigenpair S Y lam u ↔ u ≠ 0 ∧ (Sᵀ * Y) *ᵥ u = lam • ((Sᵀ * S) *ᵥ u) := by
  rfl

/-- Simplification characterization of `IsGenEigenpair`. -/
@[simp, grind =]
theorem isGenEigenpair_iff {n k : ℕ} (S Y : Matrix (Fin n) (Fin k) ℝ)
    (lam : ℝ) (u : Fin k → ℝ) :
    IsGenEigenpair S Y lam u ↔ u ≠ 0 ∧ (Sᵀ * Y) *ᵥ u = lam • ((Sᵀ * S) *ᵥ u) := by
  rfl

/-- Minimal generalized eigenvalue `δ = min {λ̂_i}` of `(Sᵀ * Y, Sᵀ * S)`. -/
def IsMinGenEigenvalue {n k : ℕ} (S Y : Matrix (Fin n) (Fin k) ℝ) (δ : ℝ) : Prop :=
  (∃ u, IsGenEigenpair S Y δ u) ∧ ∀ lam u, IsGenEigenpair S Y lam u → δ ≤ lam

/-- Definitional unfolding of `IsMinGenEigenvalue`. -/
theorem isMinGenEigenvalue_def {n k : ℕ} (S Y : Matrix (Fin n) (Fin k) ℝ) (δ : ℝ) :
    IsMinGenEigenvalue S Y δ ↔
      (∃ u, IsGenEigenpair S Y δ u) ∧ ∀ lam u, IsGenEigenpair S Y lam u → δ ≤ lam := by
  rfl

/-- Simplification characterization of `IsMinGenEigenvalue`. -/
@[simp, grind =]
theorem isMinGenEigenvalue_iff {n k : ℕ} (S Y : Matrix (Fin n) (Fin k) ℝ) (δ : ℝ) :
    IsMinGenEigenvalue S Y δ ↔
      (∃ u, IsGenEigenpair S Y δ u) ∧ ∀ lam u, IsGenEigenpair S Y lam u → δ ≤ lam := by
  rfl

end SecantAndWindow

section CubicSubproblemAndAlgorithm

/-- Unconditional smooth-branch step coefficient `2 / (lam + √(lam^2 + 4 * |g| * mu))`,
reusing `Optimization.smoothCubicCoeff`. -/
noncomputable def paperCubicCoeff (g lam mu : ℝ) : ℝ :=
  smoothCubicCoeff g lam mu

/-- Definitional unfolding of `paperCubicCoeff`. -/
theorem paperCubicCoeff_def (g lam mu : ℝ) :
    paperCubicCoeff g lam mu = smoothCubicCoeff g lam mu := by rfl

/-- Explicit square-root formula for `paperCubicCoeff`. -/
theorem paperCubicCoeff_eq (g lam mu : ℝ) :
    paperCubicCoeff g lam mu = 2 / (lam + Real.sqrt (lam ^ 2 + 4 * |g| * mu)) :=
  smoothCubicCoeff_def g lam mu

/-- `paperCubicCoeff` is nonnegative whenever `0 ≤ mu`. -/
theorem paperCubicCoeff_nonneg (g lam : ℝ) {mu : ℝ} (hmu : 0 ≤ mu) :
    0 ≤ paperCubicCoeff g lam mu :=
  smoothCubicCoeff_nonneg g lam hmu

/-- Unconditional smooth-branch 1D step `-paperCubicCoeff g lam mu * g`. -/
noncomputable def paperCubic1DStep (g lam mu : ℝ) : ℝ :=
  -paperCubicCoeff g lam mu * g

/-- Definitional unfolding of `paperCubic1DStep`. -/
theorem paperCubic1DStep_def (g lam mu : ℝ) :
    paperCubic1DStep g lam mu = -paperCubicCoeff g lam mu * g := by rfl

/-- Evaluating `paperCubic1DStep` at `g = 0` yields `0`. -/
@[simp, grind =]
theorem paperCubic1DStep_zero (lam mu : ℝ) : paperCubic1DStep 0 lam mu = 0 := by
  simp [paperCubic1DStep_def]

/-- Full diagonalized closed-form step `-U *ᵥ (C_k *ᵥ (Uᵀ *ᵥ g))`. -/
noncomputable def paperFullCubicStep {n : ℕ} (g lam : Fin n → ℝ)
    (U : Matrix (Fin n) (Fin n) ℝ) (mu : ℝ) : Fin n → ℝ :=
  -(U *ᵥ (Matrix.diagonal (fun i ↦ paperCubicCoeff ((Uᵀ *ᵥ g) i) (lam i) mu) *ᵥ (Uᵀ *ᵥ g)))

/-- Definitional unfolding of `paperFullCubicStep`. -/
theorem paperFullCubicStep_def {n : ℕ} (g lam : Fin n → ℝ)
    (U : Matrix (Fin n) (Fin n) ℝ) (mu : ℝ) :
    paperFullCubicStep g lam U mu =
      -(U *ᵥ (Matrix.diagonal (fun i ↦ paperCubicCoeff ((Uᵀ *ᵥ g) i) (lam i) mu) *ᵥ
        (Uᵀ *ᵥ g))) := by
  rfl

/-- Practical `U_⊥`-free closed-form step `-α* g + U_par (α* I - C_par) U_parᵀ g`. -/
noncomputable def paperPracticalCubicStep {n k : ℕ} (U_par : Matrix (Fin n) (Fin k) ℝ)
    (g : Fin n → ℝ) (lam_hat : Fin k → ℝ) (delta mu : ℝ) : Fin n → ℝ :=
  let gPar := U_parᵀ *ᵥ g;
  let gPerpNorm := Real.sqrt (max 0 (g ⬝ᵥ g - gPar ⬝ᵥ gPar));
  let α := practicalAlphaStar delta mu gPerpNorm;
  let CPar := Matrix.diagonal (fun i ↦ paperCubicCoeff (gPar i) (delta + lam_hat i) mu);
  (-α) • g + U_par *ᵥ ((α • (1 : Matrix (Fin k) (Fin k) ℝ) - CPar) *ᵥ gPar)

/-- Definitional unfolding of `paperPracticalCubicStep`. -/
theorem paperPracticalCubicStep_def {n k : ℕ} (U_par : Matrix (Fin n) (Fin k) ℝ)
    (g : Fin n → ℝ) (lam_hat : Fin k → ℝ) (delta mu : ℝ) :
    paperPracticalCubicStep U_par g lam_hat delta mu =
      let gPar := U_parᵀ *ᵥ g;
      let gPerpNorm := Real.sqrt (max 0 (g ⬝ᵥ g - gPar ⬝ᵥ gPar));
      let α := practicalAlphaStar delta mu gPerpNorm;
      let CPar := Matrix.diagonal (fun i ↦ paperCubicCoeff (gPar i) (delta + lam_hat i) mu);
      (-α) • g + U_par *ᵥ ((α • (1 : Matrix (Fin k) (Fin k) ℝ) - CPar) *ᵥ gPar) := by
  rfl

/-- Small-step termination condition `‖s‖₂ < ε̃ ‖y - B s‖₂`. -/
def lsr1TerminateCond {n : ℕ} (εtilde : ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (s y : Fin n → ℝ) : Prop :=
  ‖WithLp.toLp 2 s‖ < εtilde * ‖WithLp.toLp 2 (sr1Residual B s y)‖

/-- Definitional unfolding of `lsr1TerminateCond`. -/
theorem lsr1TerminateCond_def {n : ℕ} (εtilde : ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (s y : Fin n → ℝ) :
    lsr1TerminateCond εtilde B s y ↔
      ‖WithLp.toLp 2 s‖ < εtilde * ‖WithLp.toLp 2 (sr1Residual B s y)‖ := by
  rfl

/-- Simplification characterization of `lsr1TerminateCond`. -/
@[simp, grind =]
theorem lsr1TerminateCond_iff {n : ℕ} (εtilde : ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (s y : Fin n → ℝ) :
    lsr1TerminateCond εtilde B s y ↔
      ‖WithLp.toLp 2 s‖ < εtilde * ‖WithLp.toLp 2 (sr1Residual B s y)‖ := by
  rfl

/-- Practical ARCs-LSR1 trial step (repaired via `cubicPracticalStep` to cover `(g_par)_i = 0`,
`δ + λ̂_i < 0`) in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def arcsLsr1TrialStep {n k : ℕ} (U_par : Matrix (Fin n) (Fin k) ℝ)
    (g : EuclideanSpace ℝ (Fin n)) (lam_hat : Fin k → ℝ) (delta mu : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (cubicPracticalStep U_par g.ofLp lam_hat delta mu)

/-- Definitional unfolding of `arcsLsr1TrialStep`. -/
theorem arcsLsr1TrialStep_def {n k : ℕ} (U_par : Matrix (Fin n) (Fin k) ℝ)
    (g : EuclideanSpace ℝ (Fin n)) (lam_hat : Fin k → ℝ) (delta mu : ℝ) :
    arcsLsr1TrialStep U_par g lam_hat delta mu =
      WithLp.toLp 2 (cubicPracticalStep U_par g.ofLp lam_hat delta mu) := by
  rfl

/-- Coordinate extraction for `arcsLsr1TrialStep`. -/
@[simp, grind =]
theorem arcsLsr1TrialStep_ofLp {n k : ℕ} (U_par : Matrix (Fin n) (Fin k) ℝ)
    (g : EuclideanSpace ℝ (Fin n)) (lam_hat : Fin k → ℝ) (delta mu : ℝ) :
    (arcsLsr1TrialStep U_par g lam_hat delta mu).ofLp =
      cubicPracticalStep U_par g.ofLp lam_hat delta mu := by
  rfl

/-- Single iteration transition `(θ, μ) ↦ (θ⁺, μ⁺)` of ARCs-LSR1 using the repaired signed ratio
`arcsRatio f θ mVal s` and `arcsNextTheta` / `arcsNextMu`. -/
noncomputable def arcsLsr1Step {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (η₁ η₂ γ₁ γ₂ : ℝ) (θ s : EuclideanSpace ℝ (Fin n)) (mu : ℝ) :
    EuclideanSpace ℝ (Fin n) × ℝ :=
  let g := gradient f θ;
  let mVal := cubicModel 0 g.ofLp B U mu s.ofLp;
  let ρ := arcsRatio f θ mVal s;
  (arcsNextTheta θ s η₁ ρ, arcsNextMu mu γ₁ γ₂ η₁ η₂ ρ)

/-- Definitional unfolding of `arcsLsr1Step`. -/
theorem arcsLsr1Step_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (B U : Matrix (Fin n) (Fin n) ℝ) (η₁ η₂ γ₁ γ₂ : ℝ) (θ s : EuclideanSpace ℝ (Fin n))
    (mu : ℝ) :
    arcsLsr1Step f B U η₁ η₂ γ₁ γ₂ θ s mu =
      let g := gradient f θ;
      let mVal := cubicModel 0 g.ofLp B U mu s.ofLp;
      let ρ := arcsRatio f θ mVal s;
      (arcsNextTheta θ s η₁ ρ, arcsNextMu mu γ₁ γ₂ η₁ η₂ ρ) := by
  rfl

/-- Bounded `kMax`-step recursion executing ARCs-LSR1 up to `kMax`, freezing `(θ, μ)` once
`kMax ≤ k` or `lsr1TerminateCond` holds (`‖s‖₂ < ε̃ ‖y - B s‖₂`). -/
noncomputable def arcsLsr1BoundedIter {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (B U : ℕ → Matrix (Fin n) (Fin n) ℝ) (step : ℕ → EuclideanSpace ℝ (Fin n) → ℝ →
      EuclideanSpace ℝ (Fin n))
    (εtilde η₁ η₂ γ₁ γ₂ : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) (μ₀ : ℝ) (kMax : ℕ) :
    ℕ → EuclideanSpace ℝ (Fin n) × ℝ
  | 0 => (θ₀, μ₀)
  | k + 1 =>
    let cur := arcsLsr1BoundedIter f B U step εtilde η₁ η₂ γ₁ γ₂ θ₀ μ₀ kMax k;
    let s := step k cur.1 cur.2;
    let y := (gradient f (cur.1 + s) - gradient f cur.1).ofLp;
    by
      classical
      exact if k < kMax ∧ ¬lsr1TerminateCond εtilde (B k) s.ofLp y then
        arcsLsr1Step f (B k) (U k) η₁ η₂ γ₁ γ₂ cur.1 s cur.2
      else
        cur

/-- Base case of `arcsLsr1BoundedIter`. -/
@[simp]
theorem arcsLsr1BoundedIter_zero {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (B U : ℕ → Matrix (Fin n) (Fin n) ℝ) (step : ℕ → EuclideanSpace ℝ (Fin n) → ℝ →
      EuclideanSpace ℝ (Fin n))
    (εtilde η₁ η₂ γ₁ γ₂ : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) (μ₀ : ℝ) (kMax : ℕ) :
    arcsLsr1BoundedIter f B U step εtilde η₁ η₂ γ₁ γ₂ θ₀ μ₀ kMax 0 = (θ₀, μ₀) := by
  rfl

/-- Active transition of `arcsLsr1BoundedIter` when `k < kMax` and the termination condition
does not hold. -/
theorem arcsLsr1BoundedIter_succ_active {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (B U : ℕ → Matrix (Fin n) (Fin n) ℝ) (step : ℕ → EuclideanSpace ℝ (Fin n) → ℝ →
      EuclideanSpace ℝ (Fin n))
    (εtilde η₁ η₂ γ₁ γ₂ : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) (μ₀ : ℝ) (kMax k : ℕ)
    (hk : k < kMax)
    (hterm : ¬lsr1TerminateCond εtilde (B k)
      (step k (arcsLsr1BoundedIter f B U step εtilde η₁ η₂ γ₁ γ₂ θ₀ μ₀ kMax k).1
        (arcsLsr1BoundedIter f B U step εtilde η₁ η₂ γ₁ γ₂ θ₀ μ₀ kMax k).2).ofLp
      (gradient f ((arcsLsr1BoundedIter f B U step εtilde η₁ η₂ γ₁ γ₂ θ₀ μ₀ kMax k).1 +
        step k (arcsLsr1BoundedIter f B U step εtilde η₁ η₂ γ₁ γ₂ θ₀ μ₀ kMax k).1
          (arcsLsr1BoundedIter f B U step εtilde η₁ η₂ γ₁ γ₂ θ₀ μ₀ kMax k).2) -
        gradient f (arcsLsr1BoundedIter f B U step εtilde η₁ η₂ γ₁ γ₂ θ₀ μ₀ kMax k).1).ofLp) :
    arcsLsr1BoundedIter f B U step εtilde η₁ η₂ γ₁ γ₂ θ₀ μ₀ kMax (k + 1) =
      let cur := arcsLsr1BoundedIter f B U step εtilde η₁ η₂ γ₁ γ₂ θ₀ μ₀ kMax k;
      arcsLsr1Step f (B k) (U k) η₁ η₂ γ₁ γ₂ cur.1 (step k cur.1 cur.2) cur.2 := by
  classical
  change (if k < kMax ∧ ¬lsr1TerminateCond εtilde (B k) _ _ then _ else _) = _
  split_ifs with h
  · rfl
  · exact absurd ⟨hk, hterm⟩ h

/-- Frozen transition of `arcsLsr1BoundedIter` when `kMax ≤ k` or the termination condition
holds. -/
theorem arcsLsr1BoundedIter_succ_stop {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (B U : ℕ → Matrix (Fin n) (Fin n) ℝ) (step : ℕ → EuclideanSpace ℝ (Fin n) → ℝ →
      EuclideanSpace ℝ (Fin n))
    (εtilde η₁ η₂ γ₁ γ₂ : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) (μ₀ : ℝ) (kMax k : ℕ)
    (hstop : kMax ≤ k ∨ lsr1TerminateCond εtilde (B k)
      (step k (arcsLsr1BoundedIter f B U step εtilde η₁ η₂ γ₁ γ₂ θ₀ μ₀ kMax k).1
        (arcsLsr1BoundedIter f B U step εtilde η₁ η₂ γ₁ γ₂ θ₀ μ₀ kMax k).2).ofLp
      (gradient f ((arcsLsr1BoundedIter f B U step εtilde η₁ η₂ γ₁ γ₂ θ₀ μ₀ kMax k).1 +
        step k (arcsLsr1BoundedIter f B U step εtilde η₁ η₂ γ₁ γ₂ θ₀ μ₀ kMax k).1
          (arcsLsr1BoundedIter f B U step εtilde η₁ η₂ γ₁ γ₂ θ₀ μ₀ kMax k).2) -
        gradient f (arcsLsr1BoundedIter f B U step εtilde η₁ η₂ γ₁ γ₂ θ₀ μ₀ kMax k).1).ofLp) :
    arcsLsr1BoundedIter f B U step εtilde η₁ η₂ γ₁ γ₂ θ₀ μ₀ kMax (k + 1) =
      arcsLsr1BoundedIter f B U step εtilde η₁ η₂ γ₁ γ₂ θ₀ μ₀ kMax k := by
  classical
  change (if k < kMax ∧ ¬lsr1TerminateCond εtilde (B k) _ _ then _ else _) = _
  split_ifs with h
  · rcases hstop with hk | ht
    · exact absurd h.1 (not_lt_of_ge hk)
    · exact absurd ht h.2
  · rfl

end CubicSubproblemAndAlgorithm

section Assumptions

/-- Continuous differentiability predicate `ContDiff ℝ 1 f` on `EuclideanSpace ℝ (Fin n)`. -/
def IsObjC1 {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiff ℝ 1 f

/-- Definitional unfolding of `IsObjC1`. -/
theorem isObjC1_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsObjC1 f ↔ ContDiff ℝ 1 f := by
  rfl

/-- Simplification characterization of `IsObjC1`. -/
@[simp, grind =]
theorem isObjC1_iff {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsObjC1 f ↔ ContDiff ℝ 1 f := by
  rfl

/-- Objective lower-boundedness predicate `BddBelow (Set.range f)`. -/
def IsObjBddBelow {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  BddBelow (Set.range f)

/-- Definitional unfolding of `IsObjBddBelow`. -/
theorem isObjBddBelow_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsObjBddBelow f ↔ BddBelow (Set.range f) := by
  rfl

/-- Simplification characterization of `IsObjBddBelow`. -/
@[simp, grind =]
theorem isObjBddBelow_iff {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsObjBddBelow f ↔ BddBelow (Set.range f) := by
  rfl

/-- Subsequence gradient equicontinuity: gradients of `f` vanish in difference along any pair of
strictly increasing subsequences `(θ ∘ t, θ ∘ l)` whose iterate difference tends to `0`. -/
def SubseqGradEquicont {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : ℕ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ t l : ℕ → ℕ, StrictMono t → StrictMono l →
    Tendsto (fun i ↦ θ (t i) - θ (l i)) atTop (𝓝 0) →
    Tendsto (fun i ↦ gradient f (θ (t i)) - gradient f (θ (l i))) atTop (𝓝 0)

/-- Definitional unfolding of `SubseqGradEquicont`. -/
theorem subseqGradEquicont_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : ℕ → EuclideanSpace ℝ (Fin n)) :
    SubseqGradEquicont f θ ↔
      ∀ t l : ℕ → ℕ, StrictMono t → StrictMono l →
        Tendsto (fun i ↦ θ (t i) - θ (l i)) atTop (𝓝 0) →
        Tendsto (fun i ↦ gradient f (θ (t i)) - gradient f (θ (l i))) atTop (𝓝 0) := by
  rfl

/-- Simplification characterization of `SubseqGradEquicont`. -/
@[simp, grind =]
theorem subseqGradEquicont_iff {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : ℕ → EuclideanSpace ℝ (Fin n)) :
    SubseqGradEquicont f θ ↔
      ∀ t l : ℕ → ℕ, StrictMono t → StrictMono l →
        Tendsto (fun i ↦ θ (t i) - θ (l i)) atTop (𝓝 0) →
        Tendsto (fun i ↦ gradient f (θ (t i)) - gradient f (θ (l i))) atTop (𝓝 0) := by
  rfl

/-- Repaired stochastic minibatch schedule enforcing strict integer batch increase when below full
dataset cardinality: along `J_ℓ = J₀ + ℓ * J` (`1 < J`, `J₀ < J`), batches are nonempty and
non-decreasing in `k`, and strictly increase whenever `#(batch J_ℓ) < |α|` and
`f (θ J_{ℓ+1}) > f (θ J_ℓ) - τ` (`0 < τ`). -/
def IsStochasticBatchSchedule {α : Type*} [Fintype α] {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℕ → EuclideanSpace ℝ (Fin n))
    (batch : ℕ → Finset α) (J₀ J : ℕ) (τ : ℝ) : Prop :=
  1 < J ∧ J₀ < J ∧ 0 < τ ∧
    (∀ k, (batch k).Nonempty) ∧
    (∀ k, #(batch k) ≤ #(batch (k + 1))) ∧
    (∀ ℓ : ℕ, #(batch (J₀ + ℓ * J)) < Fintype.card α →
      f (θ (J₀ + ℓ * J)) - τ < f (θ (J₀ + (ℓ + 1) * J)) →
      #(batch (J₀ + ℓ * J)) < #(batch (J₀ + (ℓ + 1) * J)))

/-- Definitional unfolding of `IsStochasticBatchSchedule`. -/
theorem isStochasticBatchSchedule_def {α : Type*} [Fintype α] {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℕ → EuclideanSpace ℝ (Fin n))
    (batch : ℕ → Finset α) (J₀ J : ℕ) (τ : ℝ) :
    IsStochasticBatchSchedule f θ batch J₀ J τ ↔
      1 < J ∧ J₀ < J ∧ 0 < τ ∧
        (∀ k, (batch k).Nonempty) ∧
        (∀ k, #(batch k) ≤ #(batch (k + 1))) ∧
        (∀ ℓ : ℕ, #(batch (J₀ + ℓ * J)) < Fintype.card α →
          f (θ (J₀ + ℓ * J)) - τ < f (θ (J₀ + (ℓ + 1) * J)) →
          #(batch (J₀ + ℓ * J)) < #(batch (J₀ + (ℓ + 1) * J))) := by
  rfl

/-- Simplification characterization of `IsStochasticBatchSchedule`. -/
@[simp, grind =]
theorem isStochasticBatchSchedule_iff {α : Type*} [Fintype α] {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℕ → EuclideanSpace ℝ (Fin n))
    (batch : ℕ → Finset α) (J₀ J : ℕ) (τ : ℝ) :
    IsStochasticBatchSchedule f θ batch J₀ J τ ↔
      1 < J ∧ J₀ < J ∧ 0 < τ ∧
        (∀ k, (batch k).Nonempty) ∧
        (∀ k, #(batch k) ≤ #(batch (k + 1))) ∧
        (∀ ℓ : ℕ, #(batch (J₀ + ℓ * J)) < Fintype.card α →
          f (θ (J₀ + ℓ * J)) - τ < f (θ (J₀ + (ℓ + 1) * J)) →
          #(batch (J₀ + ℓ * J)) < #(batch (J₀ + (ℓ + 1) * J))) := by
  rfl

end Assumptions

end Papers.arxiv_2502_12298
