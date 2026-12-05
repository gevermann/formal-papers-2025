module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zihan Wang, Vladimir Shikhman, "Ramsey
   model of optimal growth with Allee effect", arXiv:2509.14876v1,
   https://arxiv.org/abs/2509.14876v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.Basic

/-!
# Ramsey Optimal Growth with Allee Effect: Core Types and Solution Predicates

Core model structures, utility and Hamiltonian functionals, steady-state selectors, and ODE
solution predicates for Wang and Shikhman, *"Ramsey model of optimal growth with Allee effect"*
(`arXiv:2509.14876v1`, Sections 2–3).
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2509_14876

/-! ## Neoclassical Production Functions and Parameters -/

/-- A neoclassical constant-returns-to-scale two-factor production function `F(K, L)` whose
per-capita output `f(k) = F(k, 1)` is continuous on `[0, ∞)` with `f(0) ≥ 0` and twice
differentiable on `(0, ∞)` with `f'(k) > 0` and `f''(k) < 0`. -/
@[ext]
structure NeoclassicalProduction where
  /-- Aggregate production function `F(K, L)`. -/
  F : ℝ → ℝ → ℝ
  /-- Constant returns to scale: positive homogeneity of degree one on nonnegative inputs. -/
  homog_one : ∀ {a K L : ℝ}, 0 < a → 0 ≤ K → 0 ≤ L → F (a * K) (a * L) = a * F K L
  /-- Continuity of per-capita output `k ↦ F(k, 1)` on `[0, ∞)`. -/
  continuousOn_perCapita : ContinuousOn (fun k ↦ F k 1) (Ici 0)
  /-- Nonnegativity of per-capita output at zero capital. -/
  nonneg_zero : 0 ≤ F 0 1
  /-- Differentiability of per-capita output on `(0, ∞)`. -/
  differentiableOn_perCapita : DifferentiableOn ℝ (fun k ↦ F k 1) (Ioi 0)
  /-- Positive marginal product of capital on `(0, ∞)`. -/
  deriv_pos : ∀ {k : ℝ}, 0 < k → 0 < deriv (fun x ↦ F x 1) k
  /-- Differentiability of marginal product on `(0, ∞)`. -/
  differentiableOn_deriv : DifferentiableOn ℝ (deriv (fun k ↦ F k 1)) (Ioi 0)
  /-- Strictly diminishing marginal product of capital on `(0, ∞)`. -/
  deriv2_neg : ∀ {k : ℝ}, 0 < k → deriv (deriv (fun x ↦ F x 1)) k < 0

/-- Output per unit of labour `f(k) = F(k, 1)` for a neoclassical production function `P`. -/
@[expose] def perCapitaOutput (P : NeoclassicalProduction) (k : ℝ) : ℝ := P.F k 1

theorem perCapitaOutput_def (P : NeoclassicalProduction) :
    perCapitaOutput P = fun k ↦ P.F k 1 := rfl

@[simp, grind =]
theorem perCapitaOutput_apply (P : NeoclassicalProduction) (k : ℝ) :
    perCapitaOutput P k = P.F k 1 := rfl

/-- Standard Inada boundary conditions for a neoclassical production function `P`:
`lim_{k → 0⁺} f'(k) = +∞` and `lim_{k → ∞} f'(k) = 0`. -/
structure HasInadaConditions (P : NeoclassicalProduction) : Prop where
  /-- Marginal product diverges to `+∞` as `k → 0⁺`. -/
  tendsto_deriv_zero : Tendsto (deriv (perCapitaOutput P)) (𝓝[>] 0) atTop
  /-- Marginal product vanishes as `k → +∞`. -/
  tendsto_deriv_atTop : Tendsto (deriv (perCapitaOutput P)) atTop (𝓝 0)

/-- Canonical Solow–Swan steady state `k*_{ν}` solving `f(k) / k = δ + ν` on `(0, ∞)`. -/
def solowSteadyState (P : NeoclassicalProduction) (δ ν : ℝ) : ℝ :=
  Classical.epsilon (fun k ↦ 0 < k ∧ perCapitaOutput P k / k = δ + ν)

theorem solowSteadyState_def (P : NeoclassicalProduction) (δ ν : ℝ) :
    solowSteadyState P δ ν =
      Classical.epsilon (fun k ↦ 0 < k ∧ perCapitaOutput P k / k = δ + ν) := by rfl

/-- Canonical modified golden-rule steady state `k_{∞, ν} = (f')⁻¹(ρ + δ + ν)` on `(0, ∞)`. -/
def ramseySteadyState (P : NeoclassicalProduction) (ρ δ ν : ℝ) : ℝ :=
  Classical.epsilon (fun k ↦ 0 < k ∧ deriv (perCapitaOutput P) k = ρ + δ + ν)

theorem ramseySteadyState_def (P : NeoclassicalProduction) (ρ δ ν : ℝ) :
    ramseySteadyState P ρ δ ν =
      Classical.epsilon (fun k ↦ 0 < k ∧ deriv (perCapitaOutput P) k = ρ + δ + ν) := by rfl

/-- Isoelastic (CRRA) utility function `u(c) = (c ^ (1 - 1 / σ) - 1) / (1 - 1 / σ)`. -/
@[expose] def crraUtility (σ c : ℝ) : ℝ := (c ^ (1 - 1 / σ) - 1) / (1 - 1 / σ)

theorem crraUtility_def (σ : ℝ) :
    crraUtility σ = fun c ↦ (c ^ (1 - 1 / σ) - 1) / (1 - 1 / σ) := rfl

@[simp, grind =]
theorem crraUtility_apply (σ c : ℝ) :
    crraUtility σ c = (c ^ (1 - 1 / σ) - 1) / (1 - 1 / σ) := rfl

/-- Parameters of the Allee population dynamics `L' = r * L * (1 - L / M) * (L / N - 1)`. -/
@[ext]
structure AlleeParams where
  /-- Intrinsic population growth rate `r > 0`. -/
  r : ℝ
  /-- Critical Allee threshold `N > 0`. -/
  N : ℝ
  /-- Environmental carrying capacity `M > N`. -/
  M : ℝ
  /-- Positivity of `r`. -/
  r_pos : 0 < r
  /-- Positivity of Allee threshold `N`. -/
  N_pos : 0 < N
  /-- Carrying capacity strictly exceeds Allee threshold. -/
  N_lt_M : N < M

/-- Parameters of the Ramsey optimal growth economy (`ρ, δ, σ > 0`). -/
@[ext]
structure RamseyParams where
  /-- Time preference discount rate `ρ > 0`. -/
  ρ : ℝ
  /-- Capital depreciation rate `δ > 0`. -/
  δ : ℝ
  /-- Intertemporal elasticity of substitution `σ > 0`. -/
  σ : ℝ
  /-- Positivity of `ρ`. -/
  ρ_pos : 0 < ρ
  /-- Positivity of `δ`. -/
  δ_pos : 0 < δ
  /-- Positivity of `σ`. -/
  σ_pos : 0 < σ

/-- Allee per-capita population growth rate `n(L) = r * (1 - L / M) * (L / N - 1)`. -/
@[expose] def alleeGrowthRate (A : AlleeParams) (L : ℝ) : ℝ :=
  A.r * (1 - L / A.M) * (L / A.N - 1)

theorem alleeGrowthRate_def (A : AlleeParams) :
    alleeGrowthRate A = fun L ↦ A.r * (1 - L / A.M) * (L / A.N - 1) := rfl

@[simp, grind =]
theorem alleeGrowthRate_apply (A : AlleeParams) (L : ℝ) :
    alleeGrowthRate A L = A.r * (1 - L / A.M) * (L / A.N - 1) := rfl

/-- Pontryagin discounted Hamiltonian
`H(t, k, c, lam) = exp (-ρ * t) * u(c) + lam * (f(k) - c - (δ + n) * k)`. -/
@[expose] def ramseyHamiltonian (P : NeoclassicalProduction) (R : RamseyParams)
    (n t k c lam : ℝ) : ℝ :=
  Real.exp (-R.ρ * t) * crraUtility R.σ c + lam * (perCapitaOutput P k - c - (R.δ + n) * k)

theorem ramseyHamiltonian_def (P : NeoclassicalProduction) (R : RamseyParams) :
    ramseyHamiltonian P R = fun n t k c lam ↦
      Real.exp (-R.ρ * t) * crraUtility R.σ c +
        lam * (perCapitaOutput P k - c - (R.δ + n) * k) := rfl

@[simp, grind =]
theorem ramseyHamiltonian_apply (P : NeoclassicalProduction) (R : RamseyParams)
    (n t k c lam : ℝ) :
    ramseyHamiltonian P R n t k c lam =
      Real.exp (-R.ρ * t) * crraUtility R.σ c +
        lam * (perCapitaOutput P k - c - (R.δ + n) * k) := rfl

/-! ## ODE Solution Predicates, Extremals, and Transversality -/

/-- Solution predicate on `[t₀, ∞)` for the Allee population ODE
`L'(t) = L(t) * alleeGrowthRate A (L(t))` with strictly positive population `L(t) > 0`. -/
def IsAlleePopulationOn (A : AlleeParams) (L : ℝ → ℝ) (t₀ : ℝ) : Prop :=
  ContinuousOn L (Ici t₀) ∧
  (∀ t ∈ Ioi t₀, HasDerivAt L (L t * alleeGrowthRate A (L t)) t) ∧
  (∀ t ∈ Ici t₀, 0 < L t)

theorem isAlleePopulationOn_def (A : AlleeParams) (L : ℝ → ℝ) (t₀ : ℝ) :
    IsAlleePopulationOn A L t₀ =
      (ContinuousOn L (Ici t₀) ∧
      (∀ t ∈ Ioi t₀, HasDerivAt L (L t * alleeGrowthRate A (L t)) t) ∧
      (∀ t ∈ Ici t₀, 0 < L t)) := by rfl

@[simp, grind =]
theorem isAlleePopulationOn_iff (A : AlleeParams) (L : ℝ → ℝ) (t₀ : ℝ) :
    IsAlleePopulationOn A L t₀ ↔
      ContinuousOn L (Ici t₀) ∧
      (∀ t ∈ Ioi t₀, HasDerivAt L (L t * alleeGrowthRate A (L t)) t) ∧
      (∀ t ∈ Ici t₀, 0 < L t) := by rfl

/-- Solution predicate on `[t₀, ∞)` for the coupled Ramsey–Allee ODE system. -/
def IsRamseyAlleeSolOn (P : NeoclassicalProduction) (R : RamseyParams) (A : AlleeParams)
    (k c L : ℝ → ℝ) (t₀ : ℝ) : Prop :=
  IsAlleePopulationOn A L t₀ ∧ ContinuousOn k (Ici t₀) ∧ ContinuousOn c (Ici t₀) ∧
  (∀ t ∈ Ici t₀, 0 < k t) ∧ (∀ t ∈ Ici t₀, 0 ≤ c t) ∧
  (∀ t ∈ Ioi t₀, HasDerivAt k
    (perCapitaOutput P (k t) - (R.δ + alleeGrowthRate A (L t)) * k t - c t) t) ∧
  (∀ t ∈ Ioi t₀, HasDerivAt c
    (R.σ * c t * (deriv (perCapitaOutput P) (k t) - R.ρ - R.δ - alleeGrowthRate A (L t))) t)

theorem isRamseyAlleeSolOn_def (P : NeoclassicalProduction) (R : RamseyParams) (A : AlleeParams)
    (k c L : ℝ → ℝ) (t₀ : ℝ) :
    IsRamseyAlleeSolOn P R A k c L t₀ =
      (IsAlleePopulationOn A L t₀ ∧ ContinuousOn k (Ici t₀) ∧ ContinuousOn c (Ici t₀) ∧
      (∀ t ∈ Ici t₀, 0 < k t) ∧ (∀ t ∈ Ici t₀, 0 ≤ c t) ∧
      (∀ t ∈ Ioi t₀, HasDerivAt k
        (perCapitaOutput P (k t) - (R.δ + alleeGrowthRate A (L t)) * k t - c t) t) ∧
      (∀ t ∈ Ioi t₀, HasDerivAt c
        (R.σ * c t * (deriv (perCapitaOutput P) (k t) - R.ρ - R.δ - alleeGrowthRate A (L t))) t)) :=
  by rfl

@[simp, grind =]
theorem isRamseyAlleeSolOn_iff (P : NeoclassicalProduction) (R : RamseyParams) (A : AlleeParams)
    (k c L : ℝ → ℝ) (t₀ : ℝ) :
    IsRamseyAlleeSolOn P R A k c L t₀ ↔
      IsAlleePopulationOn A L t₀ ∧ ContinuousOn k (Ici t₀) ∧ ContinuousOn c (Ici t₀) ∧
      (∀ t ∈ Ici t₀, 0 < k t) ∧ (∀ t ∈ Ici t₀, 0 ≤ c t) ∧
      (∀ t ∈ Ioi t₀, HasDerivAt k
        (perCapitaOutput P (k t) - (R.δ + alleeGrowthRate A (L t)) * k t - c t) t) ∧
      (∀ t ∈ Ioi t₀, HasDerivAt c
        (R.σ * c t * (deriv (perCapitaOutput P) (k t) - R.ρ - R.δ - alleeGrowthRate A (L t))) t) :=
  by rfl

/-- Discounted transversality condition `lim_{t → ∞} exp (-ρ * t) * c(t) ^ (-1 / σ) * k(t) = 0`. -/
def SatisfiesTransversality (R : RamseyParams) (k c : ℝ → ℝ) : Prop :=
  Tendsto (fun t ↦ Real.exp (-R.ρ * t) * (c t) ^ (-1 / R.σ) * k t) atTop (𝓝 0)

theorem satisfiesTransversality_def (R : RamseyParams) (k c : ℝ → ℝ) :
    SatisfiesTransversality R k c =
      Tendsto (fun t ↦ Real.exp (-R.ρ * t) * (c t) ^ (-1 / R.σ) * k t) atTop (𝓝 0) := by rfl

@[simp, grind =]
theorem satisfiesTransversality_iff (R : RamseyParams) (k c : ℝ → ℝ) :
    SatisfiesTransversality R k c ↔
      Tendsto (fun t ↦ Real.exp (-R.ρ * t) * (c t) ^ (-1 / R.σ) * k t) atTop (𝓝 0) := by rfl

/-- Pontryagin first-order optimality conditions on `(t₀, ∞)` for `(k, c, lam)`. -/
def IsPontryaginExtremalOn (P : NeoclassicalProduction) (R : RamseyParams) (A : AlleeParams)
    (k c lam L : ℝ → ℝ) (t₀ : ℝ) : Prop :=
  IsAlleePopulationOn A L t₀ ∧ ContinuousOn k (Ici t₀) ∧ ContinuousOn c (Ici t₀) ∧
  (∀ t ∈ Ici t₀, 0 < k t) ∧ (∀ t ∈ Ici t₀, 0 < c t) ∧
  (∀ t ∈ Ici t₀, lam t = Real.exp (-R.ρ * t) * (c t) ^ (-1 / R.σ)) ∧
  (∀ t ∈ Ioi t₀, HasDerivAt lam (-lam t * (deriv (perCapitaOutput P) (k t) - R.δ -
    alleeGrowthRate A (L t))) t) ∧
  (∀ t ∈ Ioi t₀, HasDerivAt k
    (perCapitaOutput P (k t) - (R.δ + alleeGrowthRate A (L t)) * k t - c t) t)

theorem isPontryaginExtremalOn_def (P : NeoclassicalProduction) (R : RamseyParams)
    (A : AlleeParams) (k c lam L : ℝ → ℝ) (t₀ : ℝ) :
    IsPontryaginExtremalOn P R A k c lam L t₀ =
      (IsAlleePopulationOn A L t₀ ∧ ContinuousOn k (Ici t₀) ∧ ContinuousOn c (Ici t₀) ∧
      (∀ t ∈ Ici t₀, 0 < k t) ∧ (∀ t ∈ Ici t₀, 0 < c t) ∧
      (∀ t ∈ Ici t₀, lam t = Real.exp (-R.ρ * t) * (c t) ^ (-1 / R.σ)) ∧
      (∀ t ∈ Ioi t₀, HasDerivAt lam (-lam t * (deriv (perCapitaOutput P) (k t) - R.δ -
        alleeGrowthRate A (L t))) t) ∧
      (∀ t ∈ Ioi t₀, HasDerivAt k
        (perCapitaOutput P (k t) - (R.δ + alleeGrowthRate A (L t)) * k t - c t) t)) := by rfl

@[simp, grind =]
theorem isPontryaginExtremalOn_iff (P : NeoclassicalProduction) (R : RamseyParams)
    (A : AlleeParams) (k c lam L : ℝ → ℝ) (t₀ : ℝ) :
    IsPontryaginExtremalOn P R A k c lam L t₀ ↔
      IsAlleePopulationOn A L t₀ ∧ ContinuousOn k (Ici t₀) ∧ ContinuousOn c (Ici t₀) ∧
      (∀ t ∈ Ici t₀, 0 < k t) ∧ (∀ t ∈ Ici t₀, 0 < c t) ∧
      (∀ t ∈ Ici t₀, lam t = Real.exp (-R.ρ * t) * (c t) ^ (-1 / R.σ)) ∧
      (∀ t ∈ Ioi t₀, HasDerivAt lam (-lam t * (deriv (perCapitaOutput P) (k t) - R.δ -
        alleeGrowthRate A (L t))) t) ∧
      (∀ t ∈ Ioi t₀, HasDerivAt k
        (perCapitaOutput P (k t) - (R.δ + alleeGrowthRate A (L t)) * k t - c t) t) := by rfl

/-- Solution predicate on `[t₀, ∞)` for the Solow–Swan capital ODE with Allee population
dynamics: `k'(t) = f(k(t)) - (δ + alleeGrowthRate A (L(t))) * k(t)` with `k(t) > 0`. -/
def IsSolowAlleeSolOn (P : NeoclassicalProduction) (R : RamseyParams) (A : AlleeParams)
    (k L : ℝ → ℝ) (t₀ : ℝ) : Prop :=
  IsAlleePopulationOn A L t₀ ∧ ContinuousOn k (Ici t₀) ∧ (∀ t ∈ Ici t₀, 0 < k t) ∧
  ∀ t ∈ Ioi t₀, HasDerivAt k (perCapitaOutput P (k t) - (R.δ + alleeGrowthRate A (L t)) * k t) t

theorem isSolowAlleeSolOn_def (P : NeoclassicalProduction) (R : RamseyParams) (A : AlleeParams)
    (k L : ℝ → ℝ) (t₀ : ℝ) :
    IsSolowAlleeSolOn P R A k L t₀ =
      (IsAlleePopulationOn A L t₀ ∧ ContinuousOn k (Ici t₀) ∧ (∀ t ∈ Ici t₀, 0 < k t) ∧
      ∀ t ∈ Ioi t₀,
        HasDerivAt k (perCapitaOutput P (k t) - (R.δ + alleeGrowthRate A (L t)) * k t) t) :=
  by rfl

@[simp, grind =]
theorem isSolowAlleeSolOn_iff (P : NeoclassicalProduction) (R : RamseyParams) (A : AlleeParams)
    (k L : ℝ → ℝ) (t₀ : ℝ) :
    IsSolowAlleeSolOn P R A k L t₀ ↔
      IsAlleePopulationOn A L t₀ ∧ ContinuousOn k (Ici t₀) ∧ (∀ t ∈ Ici t₀, 0 < k t) ∧
      ∀ t ∈ Ioi t₀,
        HasDerivAt k (perCapitaOutput P (k t) - (R.δ + alleeGrowthRate A (L t)) * k t) t := by rfl

/-- Solution predicate on `[t₀, ∞)` for the classical constant-growth-rate Solow–Swan ODE
`k'(t) = f(k(t)) - (δ + ν) * k(t)` with `k(t) > 0`. -/
def IsConstSolowSolOn (P : NeoclassicalProduction) (R : RamseyParams) (ν : ℝ)
    (k : ℝ → ℝ) (t₀ : ℝ) : Prop :=
  ContinuousOn k (Ici t₀) ∧ (∀ t ∈ Ici t₀, 0 < k t) ∧
  ∀ t ∈ Ioi t₀, HasDerivAt k (perCapitaOutput P (k t) - (R.δ + ν) * k t) t

theorem isConstSolowSolOn_def (P : NeoclassicalProduction) (R : RamseyParams) (ν : ℝ)
    (k : ℝ → ℝ) (t₀ : ℝ) :
    IsConstSolowSolOn P R ν k t₀ =
      (ContinuousOn k (Ici t₀) ∧ (∀ t ∈ Ici t₀, 0 < k t) ∧
      ∀ t ∈ Ioi t₀, HasDerivAt k (perCapitaOutput P (k t) - (R.δ + ν) * k t) t) := by rfl

@[simp, grind =]
theorem isConstSolowSolOn_iff (P : NeoclassicalProduction) (R : RamseyParams) (ν : ℝ)
    (k : ℝ → ℝ) (t₀ : ℝ) :
    IsConstSolowSolOn P R ν k t₀ ↔
      ContinuousOn k (Ici t₀) ∧ (∀ t ∈ Ici t₀, 0 < k t) ∧
      ∀ t ∈ Ioi t₀, HasDerivAt k (perCapitaOutput P (k t) - (R.δ + ν) * k t) t := by rfl

/-- Solution predicate on `[t₀, ∞)` for the zero-investment lower capital ODE
`k'(t) = -(δ + alleeGrowthRate A (L(t))) * k(t)` with `k(t) > 0`. -/
def IsLowerCapSolOn (R : RamseyParams) (A : AlleeParams) (k L : ℝ → ℝ) (t₀ : ℝ) : Prop :=
  IsAlleePopulationOn A L t₀ ∧ ContinuousOn k (Ici t₀) ∧ (∀ t ∈ Ici t₀, 0 < k t) ∧
  ∀ t ∈ Ioi t₀, HasDerivAt k (-(R.δ + alleeGrowthRate A (L t)) * k t) t

theorem isLowerCapSolOn_def (R : RamseyParams) (A : AlleeParams) (k L : ℝ → ℝ) (t₀ : ℝ) :
    IsLowerCapSolOn R A k L t₀ =
      (IsAlleePopulationOn A L t₀ ∧ ContinuousOn k (Ici t₀) ∧ (∀ t ∈ Ici t₀, 0 < k t) ∧
      ∀ t ∈ Ioi t₀, HasDerivAt k (-(R.δ + alleeGrowthRate A (L t)) * k t) t) := by rfl

@[simp, grind =]
theorem isLowerCapSolOn_iff (R : RamseyParams) (A : AlleeParams) (k L : ℝ → ℝ) (t₀ : ℝ) :
    IsLowerCapSolOn R A k L t₀ ↔
      IsAlleePopulationOn A L t₀ ∧ ContinuousOn k (Ici t₀) ∧ (∀ t ∈ Ici t₀, 0 < k t) ∧
      ∀ t ∈ Ioi t₀, HasDerivAt k (-(R.δ + alleeGrowthRate A (L t)) * k t) t := by rfl

end Papers.arxiv_2509_14876

end
