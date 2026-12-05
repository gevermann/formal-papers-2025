module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Páez Chávez, Aytül Gökçe, Thomas
   Götz, Burcu Gürbüz, "An SIRS-model considering waning efficiency and periodic
   re-vaccination", arXiv:2501.17305 (v1), https://arxiv.org/abs/2501.17305. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Core Definitions for the SIRSV Waning-Immunity and Periodic Re-Vaccination Model

This module defines the canonical state spaces, parameter ratios, PDE-ODE and discrete-age ODE
formulations, equilibria, basic reproduction numbers, Jacobian matrices, and non-pharmaceutical
intervention (NPI) / cost functionals for the SIRSV model with waning vaccine efficiency and
periodic re-vaccination.

## Main declarations

* `compS`, `compI`, `compR`, `compV`, `mkSIRSVState`, `sum_univ_sirsv`, `sirsvIndexEquiv`:
  compartment accessors, constructor, and sum decomposition on the canonical Hilbert state space
  `EuclideanSpace ℝ (Fin 3 ⊕ Fin P)`.
* `npiTransmission`: NPI-modulated transmission rate `β₀ * (1 - ρ)`.
* `IsSIRSVPDESolution`, `IsSIRSVPDEEquilibrium`: classical continuous vaccination-age PDE-ODE
  system and temporal equilibria.
* `reproRatio`, `scaledVaccRate`, `recoveryLossRatio`, `endemicQuad`, `endemicQuadVertex`,
  `twoEquilibriaLine`, `twoEquilibriaParabola`, `foldBetaPlus`, `foldBetaMinus`: dimensionless
  quantities, the endemic-equilibrium quadratic `f(z)`, and fold-bifurcation thresholds.
* `sirsvVectorField`: discrete vaccination-age SIRSV ODE vector field `Φ(Z)`.
* `dfeZeroVacc`, `dfePosVacc`, `basicReproNum`, `basicReproNumZeroVacc`, `basicReproNumPosVacc`,
  `basicReproNumPosVaccConst`: disease-free equilibria and basic reproduction numbers.
* `cyclicShiftSubId`, `sirsvJacobian`: cyclic `P × P` vaccination block `C_P` and
  `(P + 3) × (P + 3)` Jacobian `J` at the positive-vaccination DFE.
* `IsLockdownControl`, `avgInfections`, `politicalCost`, `vaccinationCost`: NPI feedback rule and
  periodic monitor/cost functionals.

## Source correspondence

Formalizes the definitions and equations of Sections 2, 3, and 4.1–4.3 of
`sirbg.tex` (`arXiv:2501.17305v1`):
* Eqs. `(1a)`–`(1f)`: `IsSIRSVPDESolution`, `IsSIRSVPDEEquilibrium`.
* Eq. `\label{E:NPI}`: `npiTransmission`.
* Eq. `\label{E:quadEqn_for_z}` and Section 2 conditions (1)–(3) and Section 4.1 fold formula:
  `reproRatio`, `scaledVaccRate`, `recoveryLossRatio`, `endemicQuad`, `endemicQuadVertex`,
  `twoEquilibriaLine`, `twoEquilibriaParabola`, `foldBetaPlus`, `foldBetaMinus`,
  `paperFoldBetaPlus`.
* Eqs. `(3a)`–`(3e)`: `sirsvVectorField`.
* Section 3 DFE, basic reproduction number `\calR_0`, and `\label{E:Jacobian}`: `dfeZeroVacc`,
  `dfePosVacc`, `basicReproNum`, `basicReproNumZeroVacc`, `basicReproNumPosVacc`,
  `basicReproNumPosVaccConst`, `cyclicShiftSubId`, `sirsvJacobian`.
* Eqs. `\label{eq-rho}`, `\label{eq-costfun}`: `IsLockdownControl`,
  `avgInfections`, `politicalCost`, `vaccinationCost`.
-/

public section

open Filter Topology

namespace Papers.arxiv_2501_17305

/-! ## 1. State Space Coordinates on `EuclideanSpace ℝ (Fin 3 ⊕ Fin P)` -/

section StateSpace

variable {P : ℕ}

/-- Susceptible compartment `S` of a discrete-age SIRSV state vector. -/
def compS (Z : EuclideanSpace ℝ (Fin 3 ⊕ Fin P)) : ℝ := Z (Sum.inl 0)

/-- Infectious compartment `I` of a discrete-age SIRSV state vector. -/
def compI (Z : EuclideanSpace ℝ (Fin 3 ⊕ Fin P)) : ℝ := Z (Sum.inl 1)

/-- Recovered compartment `R` of a discrete-age SIRSV state vector. -/
def compR (Z : EuclideanSpace ℝ (Fin 3 ⊕ Fin P)) : ℝ := Z (Sum.inl 2)

/-- Vaccinated compartment `V_k` of vaccination age `k : Fin P`. -/
def compV (Z : EuclideanSpace ℝ (Fin 3 ⊕ Fin P)) (k : Fin P) : ℝ := Z (Sum.inr k)

/-- Defining equality for `compS`. -/
theorem compS_def (Z : EuclideanSpace ℝ (Fin 3 ⊕ Fin P)) : compS Z = Z (Sum.inl 0) := by rfl

/-- Defining equality for `compI`. -/
theorem compI_def (Z : EuclideanSpace ℝ (Fin 3 ⊕ Fin P)) : compI Z = Z (Sum.inl 1) := by rfl

/-- Defining equality for `compR`. -/
theorem compR_def (Z : EuclideanSpace ℝ (Fin 3 ⊕ Fin P)) : compR Z = Z (Sum.inl 2) := by rfl

/-- Defining equality for `compV`. -/
theorem compV_def (Z : EuclideanSpace ℝ (Fin 3 ⊕ Fin P)) (k : Fin P) :
    compV Z k = Z (Sum.inr k) := by rfl

/-- Construct a discrete-age SIRSV state vector `(S, I, R, V₀, …, V_{P-1})` in
`EuclideanSpace ℝ (Fin 3 ⊕ Fin P)`. -/
def mkSIRSVState (S I R : ℝ) (V : Fin P → ℝ) : EuclideanSpace ℝ (Fin 3 ⊕ Fin P) :=
  WithLp.toLp 2 (Sum.elim ![S, I, R] V)

/-- Defining equality for `mkSIRSVState`. -/
theorem mkSIRSVState_def (S I R : ℝ) (V : Fin P → ℝ) :
    mkSIRSVState S I R V = WithLp.toLp 2 (Sum.elim ![S, I, R] V) := by rfl

@[simp]
theorem mkSIRSVState_apply_inl_zero (S I R : ℝ) (V : Fin P → ℝ) :
    mkSIRSVState S I R V (Sum.inl 0) = S := by rfl

@[simp]
theorem mkSIRSVState_apply_inl_one (S I R : ℝ) (V : Fin P → ℝ) :
    mkSIRSVState S I R V (Sum.inl 1) = I := by rfl

@[simp]
theorem mkSIRSVState_apply_inl_two (S I R : ℝ) (V : Fin P → ℝ) :
    mkSIRSVState S I R V (Sum.inl 2) = R := by rfl

@[simp]
theorem mkSIRSVState_apply_inr (S I R : ℝ) (V : Fin P → ℝ) (k : Fin P) :
    mkSIRSVState S I R V (Sum.inr k) = V k := by rfl

@[simp]
theorem compS_mkSIRSVState (S I R : ℝ) (V : Fin P → ℝ) :
    compS (mkSIRSVState S I R V) = S := by rfl

@[simp]
theorem compI_mkSIRSVState (S I R : ℝ) (V : Fin P → ℝ) :
    compI (mkSIRSVState S I R V) = I := by rfl

@[simp]
theorem compR_mkSIRSVState (S I R : ℝ) (V : Fin P → ℝ) :
    compR (mkSIRSVState S I R V) = R := by rfl

@[simp]
theorem compV_mkSIRSVState (S I R : ℝ) (V : Fin P → ℝ) (k : Fin P) :
    compV (mkSIRSVState S I R V) k = V k := by rfl

/-- Eta expansion of a state vector in terms of its compartments. -/
theorem mkSIRSVState_eta (Z : EuclideanSpace ℝ (Fin 3 ⊕ Fin P)) :
    mkSIRSVState (compS Z) (compI Z) (compR Z) (compV Z) = Z := by
  ext j
  rcases j with i | k
  · fin_cases i <;> rfl
  · rfl

/-- Extensionality for discrete-age SIRSV states via `compS`, `compI`, `compR`, and `compV`. -/
theorem sirsvState_ext {Z₁ Z₂ : EuclideanSpace ℝ (Fin 3 ⊕ Fin P)}
    (hS : compS Z₁ = compS Z₂) (hI : compI Z₁ = compI Z₂) (hR : compR Z₁ = compR Z₂)
    (hV : ∀ k, compV Z₁ k = compV Z₂ k) : Z₁ = Z₂ := by
  ext j
  rcases j with i | k
  · fin_cases i <;> assumption
  · exact hV k

/-- Sum over all `P + 3` compartments decomposed into `S`, `I`, `R`, and `∑ k, V_k`. -/
theorem sum_univ_sirsv {M : Type*} [AddCommMonoid M] (f : Fin 3 ⊕ Fin P → M) :
    (∑ j : Fin 3 ⊕ Fin P, f j) =
      f (Sum.inl 0) + f (Sum.inl 1) + f (Sum.inl 2) + ∑ k : Fin P, f (Sum.inr k) := by
  rw [Fintype.sum_sum_type, Fin.sum_univ_three]

/-- Total population sum of `mkSIRSVState S I R V`. -/
theorem sum_mkSIRSVState (S I R : ℝ) (V : Fin P → ℝ) :
    (∑ j : Fin 3 ⊕ Fin P, mkSIRSVState S I R V j) = S + I + R + ∑ k : Fin P, V k := by
  rw [sum_univ_sirsv]
  simp only [mkSIRSVState_apply_inl_zero, mkSIRSVState_apply_inl_one,
    mkSIRSVState_apply_inl_two, mkSIRSVState_apply_inr]

/-- Canonical index equivalence between `Fin 3 ⊕ Fin P` and `Fin (P + 3)`. -/
def sirsvIndexEquiv (P : ℕ) : Fin 3 ⊕ Fin P ≃ Fin (P + 3) :=
  finSumFinEquiv.trans (finCongr (Nat.add_comm 3 P))

end StateSpace

/-! ## 2. NPI Modulation and Continuous-Age SIRSV PDE System -/

section ContinuousPDE

/-- Effective transmission rate under non-pharmaceutical interventions (`β₀ * (1 - ρ)`). -/
def npiTransmission (β₀ ρ : ℝ) : ℝ := β₀ * (1 - ρ)

/-- Defining equality for `npiTransmission`. -/
theorem npiTransmission_def (β₀ ρ : ℝ) : npiTransmission β₀ ρ = β₀ * (1 - ρ) := by rfl

@[simp]
theorem npiTransmission_zero (β₀ : ℝ) : npiTransmission β₀ 0 = β₀ := by
  simp [npiTransmission]

@[simp]
theorem npiTransmission_one (β₀ : ℝ) : npiTransmission β₀ 1 = 0 := by
  simp [npiTransmission]

/-- Classical solution predicate for the continuous vaccination-age SIRSV PDE-ODE system
on a time set `T` and vaccination-age interval `[0, P]` with partial derivatives `Vt, Vx`
on `T × (0, P)` and left/right boundary limits at `x = P`. -/
def IsSIRSVPDESolution (α β γ ν N P : ℝ) (ω : ℝ → ℝ) (T : Set ℝ)
    (S I R : ℝ → ℝ) (V Vt Vx : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ∈ T, HasDerivAt S (-β * S t * (I t / N) - ν * S t + α * R t) t) ∧
  (∀ t ∈ T, HasDerivAt I
    (β * (I t / N) * (S t + ∫ x in (0 : ℝ)..P, (1 - ω x) * V t x) - γ * I t) t) ∧
  (∀ t ∈ T, HasDerivAt R (γ * I t - α * R t) t) ∧
  (∀ t ∈ T, ∀ x ∈ Set.Ioo (0 : ℝ) P,
    HasDerivAt (fun s ↦ V s x) (Vt t x) t ∧
    HasDerivAt (fun y ↦ V t y) (Vx t x) x ∧
    Vt t x + Vx t x = -β * (I t / N) * (1 - ω x) * V t x) ∧
  (∀ t ∈ T, ∃ vP : ℝ,
    Tendsto (V t) (𝓝[<] P) (𝓝 vP) ∧ V t 0 = ν * S t + vP) ∧
  (∀ t ∈ T, Tendsto (V t) (𝓝[>] P) (𝓝 0))

/-- Defining equality for `IsSIRSVPDESolution`. -/
theorem isSIRSVPDESolution_def (α β γ ν N P : ℝ) (ω : ℝ → ℝ) (T : Set ℝ)
    (S I R : ℝ → ℝ) (V Vt Vx : ℝ → ℝ → ℝ) :
    IsSIRSVPDESolution α β γ ν N P ω T S I R V Vt Vx =
      ((∀ t ∈ T, HasDerivAt S (-β * S t * (I t / N) - ν * S t + α * R t) t) ∧
      (∀ t ∈ T, HasDerivAt I
        (β * (I t / N) * (S t + ∫ x in (0 : ℝ)..P, (1 - ω x) * V t x) - γ * I t) t) ∧
      (∀ t ∈ T, HasDerivAt R (γ * I t - α * R t) t) ∧
      (∀ t ∈ T, ∀ x ∈ Set.Ioo (0 : ℝ) P,
        HasDerivAt (fun s ↦ V s x) (Vt t x) t ∧
        HasDerivAt (fun y ↦ V t y) (Vx t x) x ∧
        Vt t x + Vx t x = -β * (I t / N) * (1 - ω x) * V t x) ∧
      (∀ t ∈ T, ∃ vP : ℝ,
        Tendsto (V t) (𝓝[<] P) (𝓝 vP) ∧ V t 0 = ν * S t + vP) ∧
      (∀ t ∈ T, Tendsto (V t) (𝓝[>] P) (𝓝 0))) := by rfl

/-- Temporal equilibrium predicate for the continuous vaccination-age SIRSV PDE-ODE system
on `[0, P]` with `V` continuous on `[0, P]`, differentiable on `(0, P)`, vanishing for `x > P`,
and satisfying the periodic re-vaccination boundary condition `V 0 = ν * S + V P`. -/
def IsSIRSVPDEEquilibrium (α β γ ν N P : ℝ) (ω : ℝ → ℝ)
    (S I R : ℝ) (V : ℝ → ℝ) : Prop :=
  0 = -β * S * (I / N) - ν * S + α * R ∧
  0 = β * (I / N) * (S + ∫ x in (0 : ℝ)..P, (1 - ω x) * V x) - γ * I ∧
  0 = γ * I - α * R ∧
  ContinuousOn V (Set.Icc 0 P) ∧
  (∀ x ∈ Set.Ioo (0 : ℝ) P, HasDerivAt V (-β * (I / N) * (1 - ω x) * V x) x) ∧
  V 0 = ν * S + V P ∧
  (∀ x > P, V x = 0)

/-- Defining equality for `IsSIRSVPDEEquilibrium`. -/
theorem isSIRSVPDEEquilibrium_def (α β γ ν N P : ℝ) (ω : ℝ → ℝ)
    (S I R : ℝ) (V : ℝ → ℝ) :
    IsSIRSVPDEEquilibrium α β γ ν N P ω S I R V =
      (0 = -β * S * (I / N) - ν * S + α * R ∧
      0 = β * (I / N) * (S + ∫ x in (0 : ℝ)..P, (1 - ω x) * V x) - γ * I ∧
      0 = γ * I - α * R ∧
      ContinuousOn V (Set.Icc 0 P) ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) P, HasDerivAt V (-β * (I / N) * (1 - ω x) * V x) x) ∧
      V 0 = ν * S + V P ∧
      (∀ x > P, V x = 0)) := by rfl

end ContinuousPDE

/-! ## 3. Dimensionless Endemic Quadratic and Fold Thresholds -/

section EndemicQuadratic

/-- Scaled transmission-to-recovery ratio `R = β / γ`. -/
noncomputable def reproRatio (β γ : ℝ) : ℝ := β / γ

/-- Defining equality for `reproRatio`. -/
theorem reproRatio_def (β γ : ℝ) : reproRatio β γ = β / γ := by rfl

/-- Dimensionless vaccination rate `λ = ν / β`. -/
noncomputable def scaledVaccRate (ν β : ℝ) : ℝ := ν / β

/-- Defining equality for `scaledVaccRate`. -/
theorem scaledVaccRate_def (ν β : ℝ) : scaledVaccRate ν β = ν / β := by rfl

/-- Dimensionless recovery-to-immunity-loss ratio `δ = γ / α`. -/
noncomputable def recoveryLossRatio (γ α : ℝ) : ℝ := γ / α

/-- Defining equality for `recoveryLossRatio`. -/
theorem recoveryLossRatio_def (γ α : ℝ) : recoveryLossRatio γ α = γ / α := by rfl

/-- Endemic-equilibrium quadratic polynomial
`f(z) = z² + ((1 - R) / (R (1 + δ)) + λ) z + (1 / (R (1 - ω)) - 1) (λ / (1 + δ))`. -/
noncomputable def endemicQuad (R lam δ ω z : ℝ) : ℝ :=
  z ^ 2 + ((1 - R) / (R * (1 + δ)) + lam) * z + (1 / (R * (1 - ω)) - 1) * (lam / (1 + δ))

/-- Defining equality for `endemicQuad`. -/
theorem endemicQuad_def (R lam δ ω z : ℝ) :
    endemicQuad R lam δ ω z =
      z ^ 2 + ((1 - R) / (R * (1 + δ)) + lam) * z +
        (1 / (R * (1 - ω)) - 1) * (lam / (1 + δ)) := by rfl

/-- Vertex `z_m = -((1 - R) / (R (1 + δ)) + λ) / 2` minimizing `endemicQuad R lam δ ω`. -/
noncomputable def endemicQuadVertex (R lam δ : ℝ) : ℝ :=
  -(((1 - R) / (R * (1 + δ)) + lam) / 2)

/-- Defining equality for `endemicQuadVertex`. -/
theorem endemicQuadVertex_def (R lam δ : ℝ) :
    endemicQuadVertex R lam δ = -(((1 - R) / (R * (1 + δ)) + lam) / 2) := by rfl

/-- Linear left-hand side `4 λ (1 + δ) / (1 - ω) * (u - (1 - ω))` in the Section 2
two-equilibria condition `f(z_m) < 0` in `u = 1 / R`. -/
noncomputable def twoEquilibriaLine (lam δ ω u : ℝ) : ℝ :=
  4 * (lam * (1 + δ)) / (1 - ω) * (u - (1 - ω))

/-- Defining equality for `twoEquilibriaLine`. -/
theorem twoEquilibriaLine_def (lam δ ω u : ℝ) :
    twoEquilibriaLine lam δ ω u = 4 * (lam * (1 + δ)) / (1 - ω) * (u - (1 - ω)) := by rfl

/-- Quadratic right-hand side `(u - (1 - λ (1 + δ)))²` in the Section 2
two-equilibria condition `f(z_m) < 0` in `u = 1 / R`. -/
def twoEquilibriaParabola (lam δ u : ℝ) : ℝ :=
  (u - (1 - lam * (1 + δ))) ^ 2

/-- Defining equality for `twoEquilibriaParabola`. -/
theorem twoEquilibriaParabola_def (lam δ u : ℝ) :
    twoEquilibriaParabola lam δ u = (u - (1 - lam * (1 + δ))) ^ 2 := by rfl

/-- Upper fold-bifurcation value of `β` for general constant vaccine efficiency `ω < 1`:
`γ - ν (1 + δ) + 2 √(γ ν (1 + δ) ω / (1 - ω))`. -/
noncomputable def foldBetaPlus (γ ν δ ω : ℝ) : ℝ :=
  γ - ν * (1 + δ) + 2 * Real.sqrt (γ * ν * (1 + δ) * (ω / (1 - ω)))

/-- Defining equality for `foldBetaPlus`. -/
theorem foldBetaPlus_def (γ ν δ ω : ℝ) :
    foldBetaPlus γ ν δ ω =
      γ - ν * (1 + δ) + 2 * Real.sqrt (γ * ν * (1 + δ) * (ω / (1 - ω))) := by rfl

/-- Lower fold-bifurcation value of `β` for general constant vaccine efficiency `ω < 1`:
`γ - ν (1 + δ) - 2 √(γ ν (1 + δ) ω / (1 - ω))`. -/
noncomputable def foldBetaMinus (γ ν δ ω : ℝ) : ℝ :=
  γ - ν * (1 + δ) - 2 * Real.sqrt (γ * ν * (1 + δ) * (ω / (1 - ω)))

/-- Defining equality for `foldBetaMinus`. -/
theorem foldBetaMinus_def (γ ν δ ω : ℝ) :
    foldBetaMinus γ ν δ ω =
      γ - ν * (1 + δ) - 2 * Real.sqrt (γ * ν * (1 + δ) * (ω / (1 - ω))) := by rfl

/-- The `ω = 1/2` fold-bifurcation formula printed in Section 4.1 (`sirbg.tex:458`). -/
noncomputable def paperFoldBetaPlus (γ ν δ : ℝ) : ℝ :=
  γ - ν * (1 + δ) + 2 * Real.sqrt (γ * ν * (1 + δ))

/-- Defining equality for `paperFoldBetaPlus`. -/
theorem paperFoldBetaPlus_def (γ ν δ : ℝ) :
    paperFoldBetaPlus γ ν δ = γ - ν * (1 + δ) + 2 * Real.sqrt (γ * ν * (1 + δ)) := by rfl

end EndemicQuadratic

/-! ## 4. Discrete Vaccination-Age SIRSV ODE System, DFE, `R₀`, and Jacobian -/

section DiscreteODE

/-- Vector field `Φ(Z)` of the `(P + 3)`-dimensional discrete vaccination-age SIRSV ODE system
with `P ≥ 1` (`[NeZero P]`). -/
noncomputable def sirsvVectorField (P : ℕ) [NeZero P] (α β γ ν N : ℝ) (ω : Fin P → ℝ)
    (Z : EuclideanSpace ℝ (Fin 3 ⊕ Fin P)) : EuclideanSpace ℝ (Fin 3 ⊕ Fin P) :=
  let S := compS Z
  let I := compI Z
  let R := compR Z
  let V := compV Z
  mkSIRSVState
    (-β * S * (I / N) - ν * S + α * R)
    (β * (I / N) * (S + ∑ k : Fin P, (1 - ω k) * V k) - γ * I)
    (γ * I - α * R)
    (fun k : Fin P ↦
      (1 - β * (1 - ω (k - 1)) * (I / N)) * V (k - 1) - V k + if k = 0 then ν * S else 0)

/-- Defining equality for `sirsvVectorField`. -/
theorem sirsvVectorField_def (P : ℕ) [NeZero P] (α β γ ν N : ℝ) (ω : Fin P → ℝ)
    (Z : EuclideanSpace ℝ (Fin 3 ⊕ Fin P)) :
    sirsvVectorField P α β γ ν N ω Z =
      mkSIRSVState
        (-β * compS Z * (compI Z / N) - ν * compS Z + α * compR Z)
        (β * (compI Z / N) * (compS Z + ∑ k : Fin P, (1 - ω k) * compV Z k) - γ * compI Z)
        (γ * compI Z - α * compR Z)
        (fun k : Fin P ↦
          (1 - β * (1 - ω (k - 1)) * (compI Z / N)) * compV Z (k - 1) - compV Z k +
            if k = 0 then ν * compS Z else 0) := by rfl

@[simp]
theorem compS_sirsvVectorField (P : ℕ) [NeZero P] (α β γ ν N : ℝ) (ω : Fin P → ℝ)
    (Z : EuclideanSpace ℝ (Fin 3 ⊕ Fin P)) :
    compS (sirsvVectorField P α β γ ν N ω Z) =
      -β * compS Z * (compI Z / N) - ν * compS Z + α * compR Z := by rfl

@[simp]
theorem compI_sirsvVectorField (P : ℕ) [NeZero P] (α β γ ν N : ℝ) (ω : Fin P → ℝ)
    (Z : EuclideanSpace ℝ (Fin 3 ⊕ Fin P)) :
    compI (sirsvVectorField P α β γ ν N ω Z) =
      β * (compI Z / N) * (compS Z + ∑ k : Fin P, (1 - ω k) * compV Z k) - γ * compI Z := by
  rfl

@[simp]
theorem compR_sirsvVectorField (P : ℕ) [NeZero P] (α β γ ν N : ℝ) (ω : Fin P → ℝ)
    (Z : EuclideanSpace ℝ (Fin 3 ⊕ Fin P)) :
    compR (sirsvVectorField P α β γ ν N ω Z) = γ * compI Z - α * compR Z := by rfl

@[simp]
theorem compV_sirsvVectorField (P : ℕ) [NeZero P] (α β γ ν N : ℝ) (ω : Fin P → ℝ)
    (Z : EuclideanSpace ℝ (Fin 3 ⊕ Fin P)) (k : Fin P) :
    compV (sirsvVectorField P α β γ ν N ω Z) k =
      (1 - β * (1 - ω (k - 1)) * (compI Z / N)) * compV Z (k - 1) - compV Z k +
        if k = 0 then ν * compS Z else 0 := by rfl

/-- Disease-free equilibrium `(N, 0, 0, 0, …, 0)` in the absence of vaccination (`ν = 0`). -/
def dfeZeroVacc (P : ℕ) (N : ℝ) : EuclideanSpace ℝ (Fin 3 ⊕ Fin P) :=
  mkSIRSVState N 0 0 0

/-- Defining equality for `dfeZeroVacc`. -/
theorem dfeZeroVacc_def (P : ℕ) (N : ℝ) :
    dfeZeroVacc P N = mkSIRSVState N 0 0 (0 : Fin P → ℝ) := by rfl

@[simp]
theorem compS_dfeZeroVacc (P : ℕ) (N : ℝ) : compS (dfeZeroVacc P N) = N := by rfl

@[simp]
theorem compI_dfeZeroVacc (P : ℕ) (N : ℝ) : compI (dfeZeroVacc P N) = 0 := by rfl

@[simp]
theorem compR_dfeZeroVacc (P : ℕ) (N : ℝ) : compR (dfeZeroVacc P N) = 0 := by rfl

@[simp]
theorem compV_dfeZeroVacc (P : ℕ) (N : ℝ) (k : Fin P) : compV (dfeZeroVacc P N) k = 0 := by rfl

/-- Disease-free equilibrium `(0, 0, 0, N/P, …, N/P)` for positive vaccination rate (`ν > 0`). -/
noncomputable def dfePosVacc (P : ℕ) (N : ℝ) : EuclideanSpace ℝ (Fin 3 ⊕ Fin P) :=
  mkSIRSVState 0 0 0 (fun _ ↦ N / P)

/-- Defining equality for `dfePosVacc`. -/
theorem dfePosVacc_def (P : ℕ) (N : ℝ) :
    dfePosVacc P N = mkSIRSVState 0 0 0 (fun _ : Fin P ↦ N / P) := by rfl

@[simp]
theorem compS_dfePosVacc (P : ℕ) (N : ℝ) : compS (dfePosVacc P N) = 0 := by rfl

@[simp]
theorem compI_dfePosVacc (P : ℕ) (N : ℝ) : compI (dfePosVacc P N) = 0 := by rfl

@[simp]
theorem compR_dfePosVacc (P : ℕ) (N : ℝ) : compR (dfePosVacc P N) = 0 := by rfl

@[simp]
theorem compV_dfePosVacc (P : ℕ) (N : ℝ) (k : Fin P) : compV (dfePosVacc P N) k = N / P := by
  rfl

/-- Basic reproduction number `R₀` evaluated at a disease-free equilibrium `Z₀`. -/
noncomputable def basicReproNum (P : ℕ) (β γ N : ℝ) (ω : Fin P → ℝ)
    (Z₀ : EuclideanSpace ℝ (Fin 3 ⊕ Fin P)) : ℝ :=
  (β / (γ * N)) * (compS Z₀ + ∑ k : Fin P, (1 - ω k) * compV Z₀ k)

/-- Defining equality for `basicReproNum`. -/
theorem basicReproNum_def (P : ℕ) (β γ N : ℝ) (ω : Fin P → ℝ)
    (Z₀ : EuclideanSpace ℝ (Fin 3 ⊕ Fin P)) :
    basicReproNum P β γ N ω Z₀ =
      (β / (γ * N)) * (compS Z₀ + ∑ k : Fin P, (1 - ω k) * compV Z₀ k) := by rfl

/-- Basic reproduction number without vaccination (`ν = 0`): `R_{0,ν=0} = β / γ`. -/
noncomputable def basicReproNumZeroVacc (β γ : ℝ) : ℝ := β / γ

/-- Defining equality for `basicReproNumZeroVacc`. -/
theorem basicReproNumZeroVacc_def (β γ : ℝ) : basicReproNumZeroVacc β γ = β / γ := by rfl

/-- Basic reproduction number under positive vaccination (`ν > 0`):
`R_{0,ν>0} = (β / (P γ)) ∑_{k=0}^{P-1} (1 - ω_k)`. -/
noncomputable def basicReproNumPosVacc (P : ℕ) (β γ : ℝ) (ω : Fin P → ℝ) : ℝ :=
  (β / ((P : ℝ) * γ)) * ∑ k : Fin P, (1 - ω k)

/-- Defining equality for `basicReproNumPosVacc`. -/
theorem basicReproNumPosVacc_def (P : ℕ) (β γ : ℝ) (ω : Fin P → ℝ) :
    basicReproNumPosVacc P β γ ω = (β / ((P : ℝ) * γ)) * ∑ k : Fin P, (1 - ω k) := by rfl

/-- Basic reproduction number under positive vaccination and constant efficiency `ω`:
`R_{0,ν>0} = (β / γ) (1 - ω)`. -/
noncomputable def basicReproNumPosVaccConst (β γ ω : ℝ) : ℝ := (β / γ) * (1 - ω)

/-- Defining equality for `basicReproNumPosVaccConst`. -/
theorem basicReproNumPosVaccConst_def (β γ ω : ℝ) :
    basicReproNumPosVaccConst β γ ω = (β / γ) * (1 - ω) := by rfl

/-- Cyclic `P × P` vaccination transition matrix `C_P` with `-1` on the diagonal and `+1` on the
cyclic subdiagonal `j = i - 1` (summed when `P = 1`). -/
def cyclicShiftSubId (R : Type*) [Ring R] (P : ℕ) [NeZero P] : Matrix (Fin P) (Fin P) R :=
  Matrix.of fun i j ↦ (if i = j then (-1 : R) else 0) + (if j = i - 1 then (1 : R) else 0)

/-- Defining equality for `cyclicShiftSubId`. -/
theorem cyclicShiftSubId_def (R : Type*) [Ring R] (P : ℕ) [NeZero P] :
    cyclicShiftSubId R P =
      Matrix.of fun i j ↦
        (if i = j then (-1 : R) else 0) + (if j = i - 1 then (1 : R) else 0) := by rfl

@[simp]
theorem cyclicShiftSubId_apply (R : Type*) [Ring R] (P : ℕ) [NeZero P] (i j : Fin P) :
    cyclicShiftSubId R P i j =
      (if i = j then (-1 : R) else 0) + (if j = i - 1 then (1 : R) else 0) := by rfl

/-- Diagonal entry `J_{II} = (β / P) ∑_{k=0}^{P-1} (1 - ω_k) - γ` of the infectious block at the
positive-vaccination disease-free equilibrium `dfePosVacc`. -/
noncomputable def jacobianII (P : ℕ) (β γ : ℝ) (ω : Fin P → ℝ) : ℝ :=
  (β / (P : ℝ)) * (∑ k : Fin P, (1 - ω k)) - γ

/-- Defining equality for `jacobianII`. -/
theorem jacobianII_def (P : ℕ) (β γ : ℝ) (ω : Fin P → ℝ) :
    jacobianII P β γ ω = (β / (P : ℝ)) * (∑ k : Fin P, (1 - ω k)) - γ := by rfl

/-- Exact `(P + 3) × (P + 3)` Jacobian matrix `J` of `sirsvVectorField` at `dfePosVacc`. -/
noncomputable def sirsvJacobian (P : ℕ) [NeZero P] (α β γ ν : ℝ) (ω : Fin P → ℝ) :
    Matrix (Fin 3 ⊕ Fin P) (Fin 3 ⊕ Fin P) ℝ :=
  let jSIR : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![-ν, 0, α], ![0, jacobianII P β γ ω, 0], ![0, γ, -α]]
  let jVSIR : Matrix (Fin P) (Fin 3) ℝ :=
    Matrix.of fun k j ↦
      if j = 0 then (if k = 0 then ν else 0)
      else if j = 1 then -((β / (P : ℝ)) * (1 - ω (k - 1)))
      else 0
  Matrix.fromBlocks jSIR 0 jVSIR (cyclicShiftSubId ℝ P)

/-- Defining equality for `sirsvJacobian`. -/
theorem sirsvJacobian_def (P : ℕ) [NeZero P] (α β γ ν : ℝ) (ω : Fin P → ℝ) :
    sirsvJacobian P α β γ ν ω =
      Matrix.fromBlocks
        (Matrix.of ![![-ν, 0, α], ![0, jacobianII P β γ ω, 0], ![0, γ, -α]])
        0
        (Matrix.of fun k j ↦
          if j = 0 then (if k = 0 then ν else 0)
          else if j = 1 then -((β / (P : ℝ)) * (1 - ω (k - 1)))
          else 0)
        (cyclicShiftSubId ℝ P) := by rfl

end DiscreteODE

/-! ## 5. NPI Lockdown Control Rule and Monitor / Cost Functionals -/

section ControlAndCosts

/-- Contact restriction feedback law (`eq-rho`): `0 ≤ ρ 0 ≤ 1`, full lockdown `ρ t = 1` when
`I t = Imax` and `0 < deriv I t`, and exponential decay `ρ' = -η ρ` otherwise on `T`. -/
def IsLockdownControl (η Imax : ℝ) (I ρ : ℝ → ℝ) (T : Set ℝ) : Prop :=
  0 ≤ ρ 0 ∧ ρ 0 ≤ 1 ∧
    ∀ t ∈ T,
      (I t = Imax ∧ 0 < deriv I t → ρ t = 1) ∧
      (¬ (I t = Imax ∧ 0 < deriv I t) → HasDerivAt ρ (-η * ρ t) t)

/-- Defining equality for `IsLockdownControl`. -/
theorem isLockdownControl_def (η Imax : ℝ) (I ρ : ℝ → ℝ) (T : Set ℝ) :
    IsLockdownControl η Imax I ρ T =
      (0 ≤ ρ 0 ∧ ρ 0 ≤ 1 ∧
        ∀ t ∈ T,
          (I t = Imax ∧ 0 < deriv I t → ρ t = 1) ∧
          (¬ (I t = Imax ∧ 0 < deriv I t) → HasDerivAt ρ (-η * ρ t) t)) := by rfl

/-- Average number of infections `I_AVG = (1 / T₀) ∫₀^{T₀} I(t) dt` over a period `T₀`. -/
noncomputable def avgInfections (T₀ : ℝ) (I : ℝ → ℝ) : ℝ :=
  (1 / T₀) * ∫ t in (0 : ℝ)..T₀, I t

/-- Defining equality for `avgInfections`. -/
theorem avgInfections_def (T₀ : ℝ) (I : ℝ → ℝ) :
    avgInfections T₀ I = (1 / T₀) * ∫ t in (0 : ℝ)..T₀, I t := by rfl

/-- Political cost functional `P_COST = (1 / T₀) ∫₀^{T₀} ρ(t) / (I(t) / N) dt`. -/
noncomputable def politicalCost (T₀ N : ℝ) (ρ I : ℝ → ℝ) : ℝ :=
  (1 / T₀) * ∫ t in (0 : ℝ)..T₀, ρ t / (I t / N)

/-- Defining equality for `politicalCost`. -/
theorem politicalCost_def (T₀ N : ℝ) (ρ I : ℝ → ℝ) :
    politicalCost T₀ N ρ I = (1 / T₀) * ∫ t in (0 : ℝ)..T₀, ρ t / (I t / N) := by rfl

/-- Vaccination cost functional `V_COST = (ν / T₀) ∫₀^{T₀} S(t) dt`. -/
noncomputable def vaccinationCost (T₀ ν : ℝ) (S : ℝ → ℝ) : ℝ :=
  (ν / T₀) * ∫ t in (0 : ℝ)..T₀, S t

/-- Defining equality for `vaccinationCost`. -/
theorem vaccinationCost_def (T₀ ν : ℝ) (S : ℝ → ℝ) :
    vaccinationCost T₀ ν S = (ν / T₀) * ∫ t in (0 : ℝ)..T₀, S t := by rfl

end ControlAndCosts

end Papers.arxiv_2501_17305
