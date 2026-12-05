module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Fradkov, "Estimated optimality
   and robustness of nonlinear adaptive control systems under bounded disturbances",
   arXiv:2503.20378 (v1), https://arxiv.org/abs/2503.20378. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Definitions and problem classes for robustified speed-gradient adaptive control

Core definitions and structural predicates from Sections 2 and 3 of Alexander Fradkov,
*Estimated optimality and robustness of nonlinear adaptive control systems under bounded
disturbances* (`arXiv:2503.20378v1`):

* Speed-gradient velocity `speedFunction` (`w(x, θ, t) = ⟪∇ Q(x), F(x, θ, t)⟫`), undisturbed
  plant trajectories (`sg1`), asymptotic goal (`sg2`), and exact speed-gradient law (`sg3`);
* Disturbed nonlinear plant (`sg4`), repaired ultimate boundedness goal (`sg5`, guarded
  `IsBoundedUnder (· ≤ ·) atTop` + `limsup ≤ Δ`), additive feedback (`2.43`) and combined
  pseudogradient (`2.44`) adaptation laws, pseudogradient condition (`2.19`), and negative
  parametric feedback (`ConditionNF`) with concrete examples and relay counterexample;
* Control problem tuple `ControlProblem` (`ξ = (F, f, Q, A_ξ)`), `EReal`-valued objective
  functional `goalLimsup` (`J(ξ, Θ)`), Definitions 1–2 (`IsEstimateOfOptimum`,
  `IsEstimatedOptimal`, `IsEstimatedEpsOptimal`), Assumptions A1–A7 (`ProblemAssumptions`), and
  problem classes `XiClass` (`Ξ`), `Xi1Class` (`Ξ₁(Δ_*)`), and `Xi1NFClass`.

## Main declarations

* `Papers.«arxiv-2503.20378».speedFunction`, `Papers.«arxiv-2503.20378».IsUndisturbedPlantSol`,
  `Papers.«arxiv-2503.20378».IsSpeedGradientLaw`, `Papers.«arxiv-2503.20378».IsDisturbedPlantSol`,
  `Papers.«arxiv-2503.20378».achievesUltimateBoundedness`.
* `Papers.«arxiv-2503.20378».IsAdditiveFeedbackSGLaw`,
  `Papers.«arxiv-2503.20378».IsCombinedFeedbackSGLaw`,
  `Papers.«arxiv-2503.20378».PseudogradientCondition`, `Papers.«arxiv-2503.20378».ConditionNF`.
* `Papers.«arxiv-2503.20378».ControlProblem`, `Papers.«arxiv-2503.20378».goalLimsup`,
  `Papers.«arxiv-2503.20378».IsEstimateOfOptimum`, `Papers.«arxiv-2503.20378».IsEstimatedOptimal`,
  `Papers.«arxiv-2503.20378».IsEstimatedEpsOptimal`,
  `Papers.«arxiv-2503.20378».ProblemAssumptions`, `Papers.«arxiv-2503.20378».XiClass`,
  `Papers.«arxiv-2503.20378».Xi1Class`, `Papers.«arxiv-2503.20378».Xi1NFClass`.
-/

public section

namespace Papers.arxiv_2503_20378

open Filter Matrix Real Set
open scoped Topology InnerProductSpace

section SpeedGradientLaws

/-- Speed-gradient velocity `w(x, θ, t) = ⟪∇ Q(x), F(x, θ, t)⟫` (Section 2). -/
noncomputable def speedFunction {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin m)) (t : ℝ) : ℝ :=
  ⟪gradient Q x, F x θ t⟫_ℝ

/-- Definitional unfolding of `speedFunction`. -/
lemma speedFunction_def {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    speedFunction F Q x θ t = ⟪gradient Q x, F x θ t⟫_ℝ := by
  unfold speedFunction
  rfl

/-- Goal (2) (`sg2`): `lim_{t → ∞} Q(x(t)) = 0`. -/
def achievesAsymptoticGoal {n : ℕ} (Q : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  Tendsto (fun t ↦ Q (x t)) atTop (𝓝 0)

@[simp]
lemma achievesAsymptoticGoal_iff {n : ℕ} (Q : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) :
    achievesAsymptoticGoal Q x ↔ Tendsto (fun t ↦ Q (x t)) atTop (𝓝 0) := Iff.rfl

/-- Undisturbed plant (1) (`sg1`): `ẋ(t) = F(x(t), θ(t), t)` for `t ≥ 0`. -/
def IsUndisturbedPlantSol {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (θ : ℝ → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ t ∈ Ici (0 : ℝ), HasDerivAt x (F (x t) (θ t) t) t

@[simp]
lemma isUndisturbedPlantSol_iff {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (θ : ℝ → EuclideanSpace ℝ (Fin m)) :
    IsUndisturbedPlantSol F x θ ↔ ∀ t ∈ Ici (0 : ℝ), HasDerivAt x (F (x t) (θ t) t) t := Iff.rfl

/-- Ideal speed-gradient law (3) (`sg3`): `θ̇(t) = -Γ ∇_θ w(x(t), θ(t), t)`. -/
def IsSpeedGradientLaw {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) → ℝ) (Γ : Matrix (Fin m) (Fin m) ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (θ : ℝ → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ t ∈ Ici (0 : ℝ),
    HasDerivAt θ (-Γ.toEuclideanLin (gradient (fun ϑ ↦ speedFunction F Q (x t) ϑ t) (θ t))) t

@[simp]
lemma isSpeedGradientLaw_iff {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) → ℝ) (Γ : Matrix (Fin m) (Fin m) ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (θ : ℝ → EuclideanSpace ℝ (Fin m)) :
    IsSpeedGradientLaw F Q Γ x θ ↔ ∀ t ∈ Ici (0 : ℝ), HasDerivAt θ
      (-Γ.toEuclideanLin (gradient (fun ϑ ↦ speedFunction F Q (x t) ϑ t) (θ t))) t := Iff.rfl

/-- Disturbed plant (4) (`sg4`): `ẋ(t) = F(x(t), θ(t), t) + f(t)` for `t ≥ 0`. -/
def IsDisturbedPlantSol {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (θ : ℝ → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ t ∈ Ici (0 : ℝ), HasDerivAt x (F (x t) (θ t) t + f t) t

@[simp]
lemma isDisturbedPlantSol_iff {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (θ : ℝ → EuclideanSpace ℝ (Fin m)) :
    IsDisturbedPlantSol F f x θ ↔
      ∀ t ∈ Ici (0 : ℝ), HasDerivAt x (F (x t) (θ t) t + f t) t := Iff.rfl

/-- Ultimate boundedness goal (5) (`sg5`, repaired sign): `Q(x(t))` is eventually bounded above
and cobounded below along `atTop`, with `limsup_{t → ∞} Q(x(t)) ≤ Δ`. -/
def achievesUltimateBoundedness {n : ℕ} (Q : EuclideanSpace ℝ (Fin n) → ℝ) (Δ : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  IsBoundedUnder (· ≤ ·) atTop (fun t ↦ Q (x t)) ∧
    IsCoboundedUnder (· ≤ ·) atTop (fun t ↦ Q (x t)) ∧
    limsup (fun t ↦ Q (x t)) atTop ≤ Δ

@[simp]
lemma achievesUltimateBoundedness_iff {n : ℕ} (Q : EuclideanSpace ℝ (Fin n) → ℝ) (Δ : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) :
    achievesUltimateBoundedness Q Δ x ↔
      IsBoundedUnder (· ≤ ·) atTop (fun t ↦ Q (x t)) ∧
        IsCoboundedUnder (· ≤ ·) atTop (fun t ↦ Q (x t)) ∧
        limsup (fun t ↦ Q (x t)) atTop ≤ Δ := Iff.rfl

/-- Additive negative-feedback speed-gradient law (`2.43`):
`θ̇(t) = -Γ [κ ∇_θ w(x(t), θ(t), t) + ζ(θ(t))]`. -/
def IsAdditiveFeedbackSGLaw {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) → ℝ) (Γ : Matrix (Fin m) (Fin m) ℝ) (κ : ℝ)
    (ζ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (θ : ℝ → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ t ∈ Ici (0 : ℝ),
    HasDerivAt θ
      (-Γ.toEuclideanLin (κ • gradient (fun ϑ ↦ speedFunction F Q (x t) ϑ t) (θ t) +
        ζ (θ t))) t

@[simp]
lemma isAdditiveFeedbackSGLaw_iff {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) → ℝ) (Γ : Matrix (Fin m) (Fin m) ℝ) (κ : ℝ)
    (ζ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (θ : ℝ → EuclideanSpace ℝ (Fin m)) :
    IsAdditiveFeedbackSGLaw F Q Γ κ ζ x θ ↔ ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt θ (-Γ.toEuclideanLin
        (κ • gradient (fun ϑ ↦ speedFunction F Q (x t) ϑ t) (θ t) + ζ (θ t))) t := Iff.rfl

/-- Combined pseudogradient adaptation law (`2.44`):
`d/dt [θ(t) + ψ(x(t), θ(t), t)] = -Γ [k ∇_θ w(x(t), θ(t), t) + ζ(θ(t) + ψ(x(t), θ(t), t))]`. -/
def IsCombinedFeedbackSGLaw {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) → ℝ) (Γ : Matrix (Fin m) (Fin m) ℝ) (k : ℝ)
    (ζ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (θ : ℝ → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ t ∈ Ici (0 : ℝ),
    HasDerivAt (fun s ↦ θ s + ψ (x s) (θ s) s)
      (-Γ.toEuclideanLin (k • gradient (fun ϑ ↦ speedFunction F Q (x t) ϑ t) (θ t) +
        ζ (θ t + ψ (x t) (θ t) t))) t

@[simp]
lemma isCombinedFeedbackSGLaw_iff {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) → ℝ) (Γ : Matrix (Fin m) (Fin m) ℝ) (k : ℝ)
    (ζ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (θ : ℝ → EuclideanSpace ℝ (Fin m)) :
    IsCombinedFeedbackSGLaw F Q Γ k ζ ψ x θ ↔ ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt (fun s ↦ θ s + ψ (x s) (θ s) s)
        (-Γ.toEuclideanLin (k • gradient (fun ϑ ↦ speedFunction F Q (x t) ϑ t) (θ t) +
          ζ (θ t + ψ (x t) (θ t) t))) t := Iff.rfl

/-- Specializing `IsCombinedFeedbackSGLaw` to `ψ = 0` yields `IsAdditiveFeedbackSGLaw`. -/
lemma isAdditiveFeedbackSGLaw_iff_zero_psi {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) → ℝ) (Γ : Matrix (Fin m) (Fin m) ℝ) (κ : ℝ)
    (ζ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (θ : ℝ → EuclideanSpace ℝ (Fin m)) :
    IsAdditiveFeedbackSGLaw F Q Γ κ ζ x θ ↔
      IsCombinedFeedbackSGLaw F Q Γ κ ζ (fun _ _ _ ↦ 0) x θ := by
  simp

/-- Pseudogradient condition (`2.19`): `⟪ψ(x, θ, t), ∇_θ w(x, θ, t)⟫ ≥ 0`. -/
def PseudogradientCondition {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m)) :
    Prop :=
  ∀ x θ t, 0 ≤ t → 0 ≤ ⟪ψ x θ t, gradient (fun ϑ ↦ speedFunction F Q x ϑ t) θ⟫_ℝ

@[simp]
lemma pseudogradientCondition_iff {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m)) :
    PseudogradientCondition F Q ψ ↔
      ∀ x θ t, 0 ≤ t → 0 ≤ ⟪ψ x θ t, gradient (fun ϑ ↦ speedFunction F Q x ϑ t) θ⟫_ℝ := Iff.rfl

end SpeedGradientLaws

section NegativeFeedbackCondition

/-- Condition NF (`OS1`, Section 3): `⟪ζ(θ), θ - θ_*⟫ ≥ ρ ‖θ - θ_*‖² - ρ'` with `ρ > 0`
and `ρ' > 0`. -/
structure ConditionNF {m : ℕ} (ζ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (θstar : EuclideanSpace ℝ (Fin m)) (ρ ρ' : ℝ) : Prop where
  /-- Coercivity constant `ρ > 0`. -/
  rho_pos : 0 < ρ
  /-- Offset constant `ρ' > 0`. -/
  rhoPrime_pos : 0 < ρ'
  /-- Quadratic coercivity lower bound `ρ ‖θ - θ_*‖² - ρ' ≤ ⟪ζ(θ), θ - θ_*⟫`. -/
  bound : ∀ θ, ρ * ‖θ - θstar‖ ^ 2 - ρ' ≤ ⟪ζ θ, θ - θstar⟫_ℝ

/-- First example of Condition NF (Section 3): `ζ(θ) = α • θ` satisfies Condition NF with
`ρ = α / 2` and any `ρ' > 0` with `α ‖θ_*‖² / 2 ≤ ρ'`. -/
theorem conditionNF_smul {m : ℕ} {α : ℝ} (hα : 0 < α)
    (θstar : EuclideanSpace ℝ (Fin m)) {ρ' : ℝ} (hρ'pos : 0 < ρ')
    (hρ' : α * ‖θstar‖ ^ 2 / 2 ≤ ρ') :
    ConditionNF (fun θ ↦ α • θ) θstar (α / 2) ρ' := by
  refine ⟨by positivity, hρ'pos, fun θ ↦ ?_⟩
  have h_id :
      ⟪α • θ, θ - θstar⟫_ℝ - (α / 2) * ‖θ - θstar‖ ^ 2 + α * ‖θstar‖ ^ 2 / 2 =
        (α / 2) * ‖θ‖ ^ 2 := by
    rw [inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq, norm_sub_sq_real,
      real_inner_comm θstar θ]
    simp only [starRingEnd_apply, star_trivial]
    ring
  have h_nonneg : 0 ≤ (α / 2) * ‖θ‖ ^ 2 := by positivity
  linarith

/-- Second example of Condition NF (Section 3): `ζ(θ) = α • (θ - θ_bar)` satisfies Condition NF
with `ρ = α / 2` and any `ρ' > 0` with `α ‖θ_bar - θ_*‖² / 2 ≤ ρ'`. -/
theorem conditionNF_smul_sub {m : ℕ} {α : ℝ} (hα : 0 < α)
    (θbar θstar : EuclideanSpace ℝ (Fin m)) {ρ' : ℝ} (hρ'pos : 0 < ρ')
    (hρ' : α * ‖θbar - θstar‖ ^ 2 / 2 ≤ ρ') :
    ConditionNF (fun θ ↦ α • (θ - θbar)) θstar (α / 2) ρ' := by
  refine ⟨by positivity, hρ'pos, fun θ ↦ ?_⟩
  have hsplit : θ - θbar = (θ - θstar) - (θbar - θstar) := by abel
  have h_id :
      ⟪α • (θ - θbar), θ - θstar⟫_ℝ - (α / 2) * ‖θ - θstar‖ ^ 2 +
          α * ‖θbar - θstar‖ ^ 2 / 2 =
        (α / 2) * ‖θ - θbar‖ ^ 2 := by
    have hnorm : ‖θ - θbar‖ ^ 2 =
        ‖θ - θstar‖ ^ 2 - 2 * ⟪θ - θstar, θbar - θstar⟫_ℝ + ‖θbar - θstar‖ ^ 2 := by
      rw [hsplit, norm_sub_sq_real]
    have hin : ⟪θ - θbar, θ - θstar⟫_ℝ =
        ‖θ - θstar‖ ^ 2 - ⟪θbar - θstar, θ - θstar⟫_ℝ := by
      rw [hsplit, inner_sub_left, real_inner_self_eq_norm_sq]
    rw [inner_smul_left, hin, hnorm, real_inner_comm (θbar - θstar) (θ - θstar)]
    simp only [starRingEnd_apply, star_trivial]
    ring
  have h_nonneg : 0 ≤ (α / 2) * ‖θ - θbar‖ ^ 2 := by positivity
  linarith

/-- Deadzone variant of `ζ(θ) = α • (θ - θ_bar)` outside radius `d`: satisfies Condition NF
with `ρ = α / 2` and any `ρ' > 0` with `α (‖θ_bar - θ_*‖ + d)² / 2 ≤ ρ'`. -/
theorem conditionNF_deadzone_smul_sub {m : ℕ} {α d : ℝ} (hα : 0 < α) (hd : 0 ≤ d)
    (θbar θstar : EuclideanSpace ℝ (Fin m)) {ρ' : ℝ} (hρ'pos : 0 < ρ')
    (hρ' : α * (‖θbar - θstar‖ + d) ^ 2 / 2 ≤ ρ') :
    ConditionNF (fun θ ↦ if d ≤ ‖θ - θbar‖ then α • (θ - θbar) else 0) θstar (α / 2) ρ' := by
  refine ⟨by positivity, hρ'pos, fun θ ↦ ?_⟩
  by_cases hball : d ≤ ‖θ - θbar‖
  · simp only [hball, ↓reduceIte]
    have hnf := conditionNF_smul_sub hα θbar θstar hρ'pos
      (le_trans (by gcongr; exact le_add_of_nonneg_right hd) hρ')
    exact hnf.bound θ
  · simp only [hball, ↓reduceIte, inner_zero_left]
    have hlt : ‖θ - θbar‖ < d := lt_of_not_ge hball
    have htri : ‖θ - θstar‖ ≤ ‖θ - θbar‖ + ‖θbar - θstar‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (θ - θbar) (θbar - θstar)
    have hsq : ‖θ - θstar‖ ^ 2 ≤ (‖θbar - θstar‖ + d) ^ 2 := by
      nlinarith [norm_nonneg (θ - θstar), norm_nonneg (θbar - θstar)]
    nlinarith

/-- Bounded (e.g. relay/sign) parametric feedback `‖ζ θ‖ ≤ C` cannot satisfy `ConditionNF` in any
nontrivial dimension `0 < m` (Section 3 limiting relay remark). -/
theorem not_conditionNF_of_bounded {m : ℕ} [NeZero m]
    {ζ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} {C : ℝ}
    (hbdd : ∀ θ, ‖ζ θ‖ ≤ C) (θstar : EuclideanSpace ℝ (Fin m)) (ρ ρ' : ℝ) :
    ¬ ConditionNF ζ θstar ρ ρ' := by
  intro hNF
  let e : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 (fun i : Fin m ↦ if i = 0 then (1 : ℝ) else 0)
  have he_norm : ‖e‖ = 1 := by
    rw [PiLp.norm_eq_of_L2]
    simp [e]
  let r : ℝ := max 1 ((max C 0 + ρ' + 1) / ρ)
  have hr_pos : 0 < r := lt_of_lt_of_le one_pos (le_max_left _ _)
  let θ : EuclideanSpace ℝ (Fin m) := θstar + r • e
  have hsub : ‖θ - θstar‖ = r := by
    simp [θ, norm_smul, he_norm, Real.norm_of_nonneg hr_pos.le]
  have h1 := hNF.bound θ
  have h2 : ⟪ζ θ, θ - θstar⟫_ℝ ≤ C * r := by
    calc ⟪ζ θ, θ - θstar⟫_ℝ ≤ ‖ζ θ‖ * ‖θ - θstar‖ := real_inner_le_norm _ _
      _ = ‖ζ θ‖ * r := by rw [hsub]
      _ ≤ C * r := mul_le_mul_of_nonneg_right (hbdd θ) hr_pos.le
  rw [hsub] at h1
  have hr_ge : (max C 0 + ρ' + 1) / ρ ≤ r := le_max_right _ _
  have hmul : max C 0 + ρ' + 1 ≤ ρ * r := by
    rwa [div_le_iff₀ hNF.rho_pos, mul_comm] at hr_ge
  have hsq : r ≤ r ^ 2 := by
    nlinarith [le_max_left 1 ((max C 0 + ρ' + 1) / ρ)]
  have hCr : C * r ≤ max C 0 * r := mul_le_mul_of_nonneg_right (le_max_left _ _) hr_pos.le
  have hmul_r : (max C 0 + ρ' + 1) * r ≤ (ρ * r) * r := mul_le_mul_of_nonneg_right hmul hr_pos.le
  have hrho_r : ρ * r ^ 2 = (ρ * r) * r := by ring
  have h_r_ge_one : 1 ≤ r := le_max_left _ _
  nlinarith [hNF.rho_pos, hNF.rhoPrime_pos, le_max_right C 0]

end NegativeFeedbackCondition

section ProblemClassAndAssumptions

/-- Control problem `ξ = (F, f, Q, A_ξ)` over state space `ℝⁿ` and parameter space `ℝᵐ`
(Definition 1, Section 3). An admissible algorithm `Θ` in `A_ξ` specifies the trajectory law
on `(x, θ)`. -/
@[ext]
structure ControlProblem (n m : ℕ) where
  /-- Nominal plant vector field `F(x, θ, t)`. -/
  F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)
  /-- Additive disturbance `f(t)`. -/
  f : ℝ → EuclideanSpace ℝ (Fin n)
  /-- Goal function `Q(x)`. -/
  Q : EuclideanSpace ℝ (Fin n) → ℝ
  /-- Class `A_ξ` of admissible control laws `Θ(x, θ)`. -/
  admissible : ((ℝ → EuclideanSpace ℝ (Fin n)) → (ℝ → EuclideanSpace ℝ (Fin m)) → Prop) → Prop

/-- Objective functional `J(ξ, Θ) = sup_{sol} limsup_{t → ∞} Q(x(t))` across trajectories
generated by algorithm `Θ` in plant `ξ` (Definition 1), valued in `EReal` (`CompleteLinearOrder`)
so unbounded trajectories evaluate to `⊤` rather than a conditional-completeness default. -/
noncomputable def goalLimsup {n m : ℕ} (ξ : ControlProblem n m)
    (Θ : (ℝ → EuclideanSpace ℝ (Fin n)) → (ℝ → EuclideanSpace ℝ (Fin m)) → Prop) : EReal :=
  sSup { r : EReal | ∃ x θ, IsDisturbedPlantSol ξ.F ξ.f x θ ∧ Θ x θ ∧
    r = limsup (fun t ↦ (ξ.Q (x t) : EReal)) atTop }

/-- Definitional unfolding of `goalLimsup`. -/
lemma goalLimsup_def {n m : ℕ} (ξ : ControlProblem n m)
    (Θ : (ℝ → EuclideanSpace ℝ (Fin n)) → (ℝ → EuclideanSpace ℝ (Fin m)) → Prop) :
    goalLimsup ξ Θ =
      sSup { r : EReal | ∃ x θ, IsDisturbedPlantSol ξ.F ξ.f x θ ∧ Θ x θ ∧
        r = limsup (fun t ↦ (ξ.Q (x t) : EReal)) atTop } := by
  unfold goalLimsup
  rfl

/-- Uniform upper bound on `goalLimsup` when every closed-loop trajectory satisfies the guarded
ultimate boundedness predicate `achievesUltimateBoundedness ξ.Q B x`. -/
lemma goalLimsup_le_of_achievesUltimateBoundedness {n m : ℕ} {ξ : ControlProblem n m}
    {Θ : (ℝ → EuclideanSpace ℝ (Fin n)) → (ℝ → EuclideanSpace ℝ (Fin m)) → Prop}
    {B : ℝ}
    (hbound : ∀ x θ, IsDisturbedPlantSol ξ.F ξ.f x θ → Θ x θ →
      achievesUltimateBoundedness ξ.Q B x) :
    goalLimsup ξ Θ ≤ (B : EReal) := by
  rw [goalLimsup_def, sSup_le_iff]
  rintro r ⟨x, θ, hx, hθ, rfl⟩
  obtain ⟨hbdd, _, hlim⟩ := (achievesUltimateBoundedness_iff ξ.Q B x).1 (hbound x θ hx hθ)
  refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
  induction c with
  | bot => exact (not_lt_bot hc).elim
  | top => exact le_top
  | coe d =>
    have hBd : B < d := EReal.coe_lt_coe_iff.mp hc
    have hev : ∀ᶠ t in atTop, ξ.Q (x t) < d :=
      Filter.eventually_lt_of_limsup_lt (hlim.trans_lt hBd) hbdd
    exact Filter.limsup_le_of_le (isCoboundedUnder_le_of_le atTop fun _ ↦ bot_le)
      (hev.mono fun t ht ↦ EReal.coe_le_coe_iff.mpr ht.le)

/-- Definition 1: `Δ_*` is an estimate of the optimum for `J` in problem class `Ξ`, and each
`ξ ∈ Ξ` admits an estimated-optimal algorithm `Θ^*_ξ ∈ A_ξ`. -/
def IsEstimateOfOptimum {n m : ℕ} (Ξ : Set (ControlProblem n m)) (Δstar : ℝ) : Prop :=
  ∀ ξ ∈ Ξ, ∃ Θ, ξ.admissible Θ ∧ goalLimsup ξ Θ ≤ (Δstar : EReal)

@[simp]
lemma isEstimateOfOptimum_iff {n m : ℕ} (Ξ : Set (ControlProblem n m)) (Δstar : ℝ) :
    IsEstimateOfOptimum Ξ Δstar ↔
      ∀ ξ ∈ Ξ, ∃ Θ, ξ.admissible Θ ∧ goalLimsup ξ Θ ≤ (Δstar : EReal) := Iff.rfl

/-- Definition 1 (estimated optimal family): `Θ^*` assigns to each `ξ ∈ Ξ` an admissible law
in `A_ξ` achieving `J(ξ, Θ^*_ξ) ≤ Δ_*`. -/
def IsEstimatedOptimal {n m : ℕ} (Ξ : Set (ControlProblem n m)) (Δstar : ℝ)
    (Θstar : ControlProblem n m →
      (ℝ → EuclideanSpace ℝ (Fin n)) → (ℝ → EuclideanSpace ℝ (Fin m)) → Prop) : Prop :=
  ∀ ξ ∈ Ξ, ξ.admissible (Θstar ξ) ∧ goalLimsup ξ (Θstar ξ) ≤ (Δstar : EReal)

@[simp]
lemma isEstimatedOptimal_iff {n m : ℕ} (Ξ : Set (ControlProblem n m)) (Δstar : ℝ)
    (Θstar : ControlProblem n m →
      (ℝ → EuclideanSpace ℝ (Fin n)) → (ℝ → EuclideanSpace ℝ (Fin m)) → Prop) :
    IsEstimatedOptimal Ξ Δstar Θstar ↔
      ∀ ξ ∈ Ξ, ξ.admissible (Θstar ξ) ∧ goalLimsup ξ (Θstar ξ) ≤ (Δstar : EReal) := Iff.rfl

/-- Definition 2: algorithm `Θ` is estimated `ε`-optimal in class `Ξ` relative to estimate `Δ_*`
if `J(ξ, Θ_ξ) ≤ Δ_* + ε` for every `ξ ∈ Ξ`. -/
def IsEstimatedEpsOptimal {n m : ℕ} (Ξ : Set (ControlProblem n m)) (Δstar ε : ℝ)
    (Θ : ControlProblem n m →
      (ℝ → EuclideanSpace ℝ (Fin n)) → (ℝ → EuclideanSpace ℝ (Fin m)) → Prop) : Prop :=
  ∀ ξ ∈ Ξ, goalLimsup ξ (Θ ξ) ≤ ((Δstar + ε : ℝ) : EReal)

@[simp]
lemma isEstimatedEpsOptimal_iff {n m : ℕ} (Ξ : Set (ControlProblem n m)) (Δstar ε : ℝ)
    (Θ : ControlProblem n m →
      (ℝ → EuclideanSpace ℝ (Fin n)) → (ℝ → EuclideanSpace ℝ (Fin m)) → Prop) :
    IsEstimatedEpsOptimal Ξ Δstar ε Θ ↔
      ∀ ξ ∈ Ξ, goalLimsup ξ (Θ ξ) ≤ ((Δstar + ε : ℝ) : EReal) := Iff.rfl

/-- Quantitative and structural Assumptions A1–A7 on a control problem `ξ` with parameters
`(α₀, α₁, σ, Δ_f, θ_*)`. Differentiability of `Q` and `θ ↦ w(x, θ, t)` supports the gradients in
(`sg3`)–(`2.44`), and nonnegativity `0 ≤ Q(x)` is from Section 2. -/
structure ProblemAssumptions {n m : ℕ} (ξ : ControlProblem n m)
    (α₀ α₁ σ Δf : ℝ) (θstar : EuclideanSpace ℝ (Fin m)) : Prop where
  /-- Nonnegativity `0 ≤ Q(x)` from Section 2. -/
  Q_nonneg : ∀ x, 0 ≤ ξ.Q x
  /-- Differentiability of `Q` for `∇_x Q` (A1). -/
  Q_diff : Differentiable ℝ ξ.Q
  /-- Differentiability of `θ ↦ w(x, θ, t)` for `∇_θ w` (A1). -/
  w_diff_theta : ∀ x t, 0 ≤ t → Differentiable ℝ (fun θ ↦ speedFunction ξ.F ξ.Q x θ t)
  /-- Local boundedness of `F(x, θ, t)` in `(x, θ)` uniformly in `t ≥ 0` (A1). -/
  F_loc_bdd : ∀ R : ℝ, ∃ M : ℝ, ∀ x θ t, ‖x‖ ≤ R → ‖θ‖ ≤ R → 0 ≤ t → ‖ξ.F x θ t‖ ≤ M
  /-- Local boundedness of `∇_x Q(x)` (A1). -/
  gradQ_loc_bdd : ∀ R : ℝ, ∃ M : ℝ, ∀ x, ‖x‖ ≤ R → ‖gradient ξ.Q x‖ ≤ M
  /-- Local boundedness of `∇_θ w(x, θ, t)` in `(x, θ)` uniformly in `t ≥ 0` (A1). -/
  gradW_loc_bdd : ∀ R : ℝ, ∃ M : ℝ,
    ∀ x θ t, ‖x‖ ≤ R → ‖θ‖ ≤ R → 0 ≤ t → ‖gradient (fun ϑ ↦ speedFunction ξ.F ξ.Q x ϑ t) θ‖ ≤ M
  /-- Continuity of `Q` (A2). -/
  Q_continuous : Continuous ξ.Q
  /-- Radial unboundedness `Q(x) → +∞` as `‖x‖ → ∞` (A2). -/
  Q_coercive : Tendsto ξ.Q (cocompact (EuclideanSpace ℝ (Fin n))) atTop
  /-- Convexity of `θ ↦ w(x, θ, t)` for `t ≥ 0` (A3). -/
  w_convex : ∀ x θ θ' t, 0 ≤ t →
    speedFunction ξ.F ξ.Q x θ' t - speedFunction ξ.F ξ.Q x θ t ≥
      ⟪gradient (fun ϑ ↦ speedFunction ξ.F ξ.Q x ϑ t) θ, θ' - θ⟫_ℝ
  /-- Positivity of attainability constant `α₀ > 0` (A4). -/
  alpha0_pos : 0 < α₀
  /-- Attainability `w(x, θ_*, t) ≤ -α₀ Q(x)` for `t ≥ 0` (A4). -/
  attainability : ∀ x t, 0 ≤ t → speedFunction ξ.F ξ.Q x θstar t ≤ -α₀ * ξ.Q x
  /-- Positivity of `α₁ > 0` (A5). -/
  alpha1_pos : 0 < α₁
  /-- Lower bound `0 ≤ σ` (A5). -/
  sigma_nonneg : 0 ≤ σ
  /-- Upper bound `σ < 1` (A5). -/
  sigma_lt_one : σ < 1
  /-- Gradient growth bound `‖∇_x Q(x)‖ ≤ α₁ Q(x)^σ` (A5). -/
  gradQ_bound : ∀ x, ‖gradient ξ.Q x‖ ≤ α₁ * (ξ.Q x) ^ σ
  /-- Nonnegativity `0 ≤ Δ_f` (A6). -/
  deltaF_nonneg : 0 ≤ Δf
  /-- Disturbance bound `‖f(t)‖ ≤ Δ_f` for `t ≥ 0` (A6). -/
  f_bound : ∀ t, 0 ≤ t → ‖ξ.f t‖ ≤ Δf
  /-- Admissible algorithms `A_ξ` consist of constant controls `θ(t) ≡ θ₀` (A7). -/
  admissible_iff_const : ∀ Θ, ξ.admissible Θ ↔
    ∃ θ₀ : EuclideanSpace ℝ (Fin m), ∀ x θ, Θ x θ ↔ ∀ t, θ t = θ₀

/-- The class `Ξ` (Section 3): problems satisfying Assumptions A1–A7 for parameters
`(α₀, α₁, σ, Δ_f)` and some ideal parameter `θ_*`. -/
def XiClass (n m : ℕ) (α₀ α₁ σ Δf : ℝ) : Set (ControlProblem n m) :=
  { ξ | ∃ θstar, ProblemAssumptions ξ α₀ α₁ σ Δf θstar }

@[simp]
lemma mem_XiClass_iff {n m : ℕ} {ξ : ControlProblem n m} {α₀ α₁ σ Δf : ℝ} :
    ξ ∈ XiClass n m α₀ α₁ σ Δf ↔ ∃ θstar, ProblemAssumptions ξ α₀ α₁ σ Δf θstar := Iff.rfl

/-- The class `Ξ₁(Δ_*)`: problems satisfying Assumptions A1–A7 for parameters
`(α₀, α₁, σ, Δ_f, θ_*)` such that `(Δ_f α₁ / α₀)^(1 / (1 - σ)) ≤ Δ_*`. -/
def Xi1Class (n m : ℕ) (α₀ α₁ σ Δf Δstar : ℝ) : Set (ControlProblem n m) :=
  { ξ | ∃ θstar, ProblemAssumptions ξ α₀ α₁ σ Δf θstar ∧
    (Δf * α₁ / α₀) ^ (1 - σ)⁻¹ ≤ Δstar }

@[simp]
lemma mem_Xi1Class_iff {n m : ℕ} {ξ : ControlProblem n m} {α₀ α₁ σ Δf Δstar : ℝ} :
    ξ ∈ Xi1Class n m α₀ α₁ σ Δf Δstar ↔
      ∃ θstar, ProblemAssumptions ξ α₀ α₁ σ Δf θstar ∧
        (Δf * α₁ / α₀) ^ (1 - σ)⁻¹ ≤ Δstar := Iff.rfl

/-- Subclass of `Ξ₁(Δ_*)` whose ideal parameter `θ_*` satisfies `ConditionNF ζ θ_* ρ ρ'`
for a given parametric feedback map `ζ` (e.g. `ζ(θ) = α(θ - θ̄)` over problems with prior bound
`‖θ_* - θ̄‖ ≤ R_*`, Section 3 Theorem 1). -/
def Xi1NFClass (n m : ℕ) (α₀ α₁ σ Δf Δstar : ℝ)
    (ζ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) (ρ ρ' : ℝ) :
    Set (ControlProblem n m) :=
  { ξ | ∃ θstar, ProblemAssumptions ξ α₀ α₁ σ Δf θstar ∧
    (Δf * α₁ / α₀) ^ (1 - σ)⁻¹ ≤ Δstar ∧ ConditionNF ζ θstar ρ ρ' }

@[simp]
lemma mem_Xi1NFClass_iff {n m : ℕ} {ξ : ControlProblem n m} {α₀ α₁ σ Δf Δstar : ℝ}
    {ζ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} {ρ ρ' : ℝ} :
    ξ ∈ Xi1NFClass n m α₀ α₁ σ Δf Δstar ζ ρ ρ' ↔
      ∃ θstar, ProblemAssumptions ξ α₀ α₁ σ Δf θstar ∧
        (Δf * α₁ / α₀) ^ (1 - σ)⁻¹ ≤ Δstar ∧ ConditionNF ζ θstar ρ ρ' := Iff.rfl

end ProblemClassAndAssumptions

end Papers.arxiv_2503_20378
