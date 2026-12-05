module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. O. Tijani, I. Ghosh, S. D. Oloniiju, H.
   O. Fatoyinbo, "Disrupting the scammer lifecycle: A dynamically-consistent numerical analysis
   of a compartment model for scam-victim dynamics", arXiv:2508.19817,
   https://arxiv.org/abs/2508.19817. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scam-Victim Compartmental ODE Model, Invariant Region, and Basic Reproduction Number

This module formalizes the five-compartment deterministic scam-victim model $(S, V, R, A_s, R_s)$
from Section 2 and Section 3 of Tijani, Ghosh, Oloniiju, and Fatoyinbo (`arXiv:2508.19817`):

- `Params`: non-negative parameters $(\beta, \sigma, \gamma, \psi, \delta, \mu, \lambda)$.
- `totalPop`: total population $N(x) = S + V + R + A_s + R_s$.
- `rhs`: the five-dimensional vector field of system (2.1).
- `IsSolution`: differentiability on $[0, \infty)$ solving $x'(t) = f(x(t))$.
- `nonnegOrthant5`, `gammaAt`: the non-negative orthant $\mathbb{R}_+^5$ and the invariant region
  $\Gamma(t) = \{x \in \mathbb{R}_+^5 : 0 < N(x) \le N_0 e^{\delta t}\}$.
- `sfe`, `nextGenF`, `nextGenV`, `nextGenVInv`, `nextGenK`, `basicReproNum`: the scam-free
  equilibrium $\phi_0 = (N, 0, 0, 0, 0)$, the next-generation matrices $F, V, K = FV^{-1}$, and
  the basic reproduction number
  $\mathcal{R}_0 = \frac{\beta \psi N}{(\gamma + \psi)(\mu + \lambda - \delta)}$.
- `nominalParams`: the fitted posterior-mean parameter set from Table 2.

## Main declarations

- `Papers.arxiv_2508_19817.Params`: parameter structure with non-negativity fields.
- `Papers.arxiv_2508_19817.totalPop`, `Papers.arxiv_2508_19817.rhs`,
  `Papers.arxiv_2508_19817.IsSolution`, `Papers.arxiv_2508_19817.gammaAt`.
- `Papers.arxiv_2508_19817.sfe`, `Papers.arxiv_2508_19817.nextGenF`,
  `Papers.arxiv_2508_19817.nextGenV`, `Papers.arxiv_2508_19817.nextGenVInv`,
  `Papers.arxiv_2508_19817.nextGenK`, `Papers.arxiv_2508_19817.basicReproNum`.
- `Papers.arxiv_2508_19817.hasDerivWithinAt_totalPop`: $\frac{dN}{dt} = (\delta - \mu) A_s$.
- `Papers.arxiv_2508_19817.rhs_sfe`: $\phi_0 = (N, 0, 0, 0, 0)$ is an equilibrium for all $N$.

## Source correspondence

- `scammain.tex` (`arXiv:2508.19817`):
  - Section 2, `\label{eq:model}` (lines 153, 233–243): `totalPop`, `rhs`, `IsSolution`, `Params`.
  - Section 3.1, `\label{eqn:Gamma}`, `\label{eq:dNdt}` (lines 274–286, 338–347): `nonnegOrthant5`,
    `gammaAt`, `hasDerivWithinAt_totalPop`, `rhs_boundary_nonneg`.
  - Section 3.2, `\label{eq:sfe}`, `\label{eq:R0}` (lines 354–390): `sfe`, `nextGenF`, `nextGenV`,
    `nextGenVInv`, `nextGenK`, `basicReproNum`, `rhs_sfe`.
  - Section 4.1, Table 2 (`\label{tab:posterior}`, lines 523–529): `nominalParams`.
-/

public section

namespace Papers.arxiv_2508_19817

open Set

/-- Non-negative rate parameters $(\beta, \sigma, \gamma, \psi, \delta, \mu, \lambda)$ of the
five-compartment scam-victim model (`lam` denotes $\lambda$). -/
@[ext]
structure Params where
  /-- Rate $\beta \ge 0$ at which susceptible individuals fall victim upon scammer contact. -/
  β : ℝ
  /-- Rate $\sigma \ge 0$ at which recovered individuals lose resistance and become susceptible. -/
  σ : ℝ
  /-- Rate $\gamma \ge 0$ at which victims recover and gain awareness/resistance. -/
  γ : ℝ
  /-- Rate $\psi \ge 0$ at which victims transition into active scammers. -/
  ψ : ℝ
  /-- Rate $\delta \ge 0$ at which new active scammers are recruited. -/
  δ : ℝ
  /-- Rate $\mu \ge 0$ at which active scammers voluntarily quit scamming. -/
  μ : ℝ
  /-- Rate $\lambda \ge 0$ at which active scammers are arrested/removed by law enforcement. -/
  lam : ℝ
  hβ : 0 ≤ β
  hσ : 0 ≤ σ
  hγ : 0 ≤ γ
  hψ : 0 ≤ ψ
  hδ : 0 ≤ δ
  hμ : 0 ≤ μ
  hlam : 0 ≤ lam

/-- Total population $N(x) = S + V + R + A_s + R_s$ across the five compartments
`(0 = S, 1 = V, 2 = R, 3 = A_s, 4 = R_s)`. -/
def totalPop (x : Fin 5 → ℝ) : ℝ :=
  x 0 + x 1 + x 2 + x 3 + x 4

/-- Definition lemma for `totalPop`. -/
theorem totalPop_def (x : Fin 5 → ℝ) :
    totalPop x = x 0 + x 1 + x 2 + x 3 + x 4 := by rfl

@[simp]
theorem totalPop_apply (x : Fin 5 → ℝ) :
    totalPop x = x 0 + x 1 + x 2 + x 3 + x 4 := by rfl

/-- Vector field of the five-compartment scam-victim ODE system on `Fin 5 → ℝ`. -/
def rhs (p : Params) (x : Fin 5 → ℝ) : Fin 5 → ℝ
  | 0 => -p.β * x 0 * x 3 + p.σ * x 2
  | 1 => p.β * x 0 * x 3 - p.γ * x 1 - p.ψ * x 1
  | 2 => p.γ * x 1 - p.σ * x 2
  | 3 => p.δ * x 3 - p.μ * x 3 - p.lam * x 3 + p.ψ * x 1
  | 4 => p.lam * x 3

/-- Definition lemma for `rhs`. -/
theorem rhs_def (p : Params) (x : Fin 5 → ℝ) :
    rhs p x = fun i : Fin 5 ↦ match i with
      | 0 => -p.β * x 0 * x 3 + p.σ * x 2
      | 1 => p.β * x 0 * x 3 - p.γ * x 1 - p.ψ * x 1
      | 2 => p.γ * x 1 - p.σ * x 2
      | 3 => p.δ * x 3 - p.μ * x 3 - p.lam * x 3 + p.ψ * x 1
      | 4 => p.lam * x 3 := by
  ext i
  fin_cases i <;> rfl

@[simp]
theorem rhs_apply_zero (p : Params) (x : Fin 5 → ℝ) :
    rhs p x 0 = -p.β * x 0 * x 3 + p.σ * x 2 := by rfl

@[simp]
theorem rhs_apply_one (p : Params) (x : Fin 5 → ℝ) :
    rhs p x 1 = p.β * x 0 * x 3 - p.γ * x 1 - p.ψ * x 1 := by rfl

@[simp]
theorem rhs_apply_two (p : Params) (x : Fin 5 → ℝ) :
    rhs p x 2 = p.γ * x 1 - p.σ * x 2 := by rfl

@[simp]
theorem rhs_apply_three (p : Params) (x : Fin 5 → ℝ) :
    rhs p x 3 = p.δ * x 3 - p.μ * x 3 - p.lam * x 3 + p.ψ * x 1 := by rfl

@[simp]
theorem rhs_apply_four (p : Params) (x : Fin 5 → ℝ) :
    rhs p x 4 = p.lam * x 3 := by rfl

/-- A trajectory $x : \mathbb{R} \to \mathbb{R}^5$ solves the scam-victim ODE system on
$[0, \infty)$ if it has right derivative `rhs p (x t)` within `Ici 0` at every $t \ge 0$. -/
def IsSolution (p : Params) (x : ℝ → Fin 5 → ℝ) : Prop :=
  ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (rhs p (x t)) (Ici 0) t

/-- Characterization of `IsSolution`. -/
theorem isSolution_iff {p : Params} {x : ℝ → Fin 5 → ℝ} :
    IsSolution p x ↔ ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (rhs p (x t)) (Ici 0) t := by
  rfl

/-- Every solution on $[0, \infty)$ is continuous on $[0, \infty)$. -/
theorem IsSolution.continuousOn {p : Params} {x : ℝ → Fin 5 → ℝ} (hx : IsSolution p x) :
    ContinuousOn x (Ici 0) :=
  fun t ht ↦ (hx t ht).continuousWithinAt

/-- At any strictly positive time $t > 0$, a solution has full two-sided derivative
`rhs p (x t)`. -/
theorem IsSolution.hasDerivAt_of_pos {p : Params} {x : ℝ → Fin 5 → ℝ} (hx : IsSolution p x)
    {t : ℝ} (ht : 0 < t) : HasDerivAt x (rhs p (x t)) t :=
  (hx t (le_of_lt ht)).hasDerivAt (Ici_mem_nhds ht)

/-- Coordinatewise derivative of a solution on $[0, \infty)$. -/
theorem IsSolution.hasDerivWithinAt_coord {p : Params} {x : ℝ → Fin 5 → ℝ} (hx : IsSolution p x)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin 5) :
    HasDerivWithinAt (fun s ↦ x s i) (rhs p (x t) i) (Ici 0) t :=
  hasDerivWithinAt_pi.mp (hx t ht) i

/-- Coordinatewise two-sided derivative of a solution at any $t > 0$. -/
theorem IsSolution.hasDerivAt_coord_of_pos {p : Params} {x : ℝ → Fin 5 → ℝ} (hx : IsSolution p x)
    {t : ℝ} (ht : 0 < t) (i : Fin 5) :
    HasDerivAt (fun s ↦ x s i) (rhs p (x t) i) t :=
  hasDerivAt_pi.mp (hx.hasDerivAt_of_pos ht) i

/-- The non-negative orthant $\mathbb{R}_+^5 \subset \mathbb{R}^5$. -/
def nonnegOrthant5 : Set (Fin 5 → ℝ) :=
  {x : Fin 5 → ℝ | ∀ i : Fin 5, 0 ≤ x i}

@[simp]
theorem mem_nonnegOrthant5_iff {x : Fin 5 → ℝ} :
    x ∈ nonnegOrthant5 ↔ ∀ i : Fin 5, 0 ≤ x i := by rfl

/-- Time-$t$ slice of the positively invariant region
$\Gamma(t) = \{x \in \mathbb{R}_+^5 : 0 < N(x) \le N_0 e^{\delta t}\}$. -/
def gammaAt (p : Params) (N₀ t : ℝ) : Set (Fin 5 → ℝ) :=
  {x : Fin 5 → ℝ | (∀ i : Fin 5, 0 ≤ x i) ∧ 0 < totalPop x ∧
    totalPop x ≤ N₀ * Real.exp (p.δ * t)}

@[simp]
theorem mem_gammaAt_iff {p : Params} {N₀ t : ℝ} {x : Fin 5 → ℝ} :
    x ∈ gammaAt p N₀ t ↔ (∀ i : Fin 5, 0 ≤ x i) ∧ 0 < totalPop x ∧
      totalPop x ≤ N₀ * Real.exp (p.δ * t) := by
  rfl

/-- Boundary inwardness: whenever $x \in \mathbb{R}_+^5$ has $x_i = 0$, the $i$-th component of the
vector field satisfies $(f(x))_i \ge 0$. -/
theorem rhs_boundary_nonneg (p : Params) {x : Fin 5 → ℝ} (hx : x ∈ nonnegOrthant5)
    (i : Fin 5) (hxi : x i = 0) : 0 ≤ rhs p x i := by
  fin_cases i
  · change 0 ≤ rhs p x 0
    have hx0 : x 0 = 0 := hxi
    simp only [rhs_apply_zero, hx0, mul_zero, zero_mul, zero_add]
    exact mul_nonneg p.hσ (hx 2)
  · change 0 ≤ rhs p x 1
    have hx1 : x 1 = 0 := hxi
    simp only [rhs_apply_one, hx1, mul_zero, sub_zero]
    exact mul_nonneg (mul_nonneg p.hβ (hx 0)) (hx 3)
  · change 0 ≤ rhs p x 2
    have hx2 : x 2 = 0 := hxi
    simp only [rhs_apply_two, hx2, mul_zero, sub_zero]
    exact mul_nonneg p.hγ (hx 1)
  · change 0 ≤ rhs p x 3
    have hx3 : x 3 = 0 := hxi
    simp only [rhs_apply_three, hx3, mul_zero, sub_zero, zero_add]
    exact mul_nonneg p.hψ (hx 1)
  · change 0 ≤ rhs p x 4
    simp only [rhs_apply_four]
    exact mul_nonneg p.hlam (hx 3)

/-- Governing differential equation for the total population:
$\frac{dN}{dt} = (\delta - \mu) A_s(t)$. -/
theorem hasDerivWithinAt_totalPop {p : Params} {x : ℝ → Fin 5 → ℝ} (hx : IsSolution p x)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ totalPop (x s)) ((p.δ - p.μ) * x t 3) (Ici 0) t := by
  have h0 := hx.hasDerivWithinAt_coord ht 0
  have h1 := hx.hasDerivWithinAt_coord ht 1
  have h2 := hx.hasDerivWithinAt_coord ht 2
  have h3 := hx.hasDerivWithinAt_coord ht 3
  have h4 := hx.hasDerivWithinAt_coord ht 4
  have hsum : HasDerivWithinAt
      (fun s ↦ x s 0 + x s 1 + x s 2 + x s 3 + x s 4)
      (rhs p (x t) 0 + rhs p (x t) 1 + rhs p (x t) 2 + rhs p (x t) 3 + rhs p (x t) 4)
      (Ici 0) t := (((h0.add h1).add h2).add h3).add h4
  have hval : rhs p (x t) 0 + rhs p (x t) 1 + rhs p (x t) 2 + rhs p (x t) 3 + rhs p (x t) 4 =
      (p.δ - p.μ) * x t 3 := by
    simp only [rhs_apply_zero, rhs_apply_one, rhs_apply_two, rhs_apply_three, rhs_apply_four]
    ring
  rw [hval] at hsum
  exact hsum

/-- Scam-free equilibrium (SFE) $\phi_0 = (N, 0, 0, 0, 0)$ with susceptible population $N$. -/
def sfe (N : ℝ) : Fin 5 → ℝ
  | 0 => N
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0

/-- Definition lemma for `sfe`. -/
theorem sfe_def (N : ℝ) :
    sfe N = fun i : Fin 5 ↦ match i with
      | 0 => N
      | 1 => 0
      | 2 => 0
      | 3 => 0
      | 4 => 0 := by
  ext i
  fin_cases i <;> rfl

@[simp]
theorem sfe_apply_zero (N : ℝ) : sfe N 0 = N := by rfl

@[simp]
theorem sfe_apply_one (N : ℝ) : sfe N 1 = 0 := by rfl

@[simp]
theorem sfe_apply_two (N : ℝ) : sfe N 2 = 0 := by rfl

@[simp]
theorem sfe_apply_three (N : ℝ) : sfe N 3 = 0 := by rfl

@[simp]
theorem sfe_apply_four (N : ℝ) : sfe N 4 = 0 := by rfl

theorem totalPop_sfe (N : ℝ) : totalPop (sfe N) = N := by
  simp [totalPop]

/-- The scam-free state $\phi_0 = (N, 0, 0, 0, 0)$ is an equilibrium of system (2.1) for every
$N \in \mathbb{R}$. -/
@[simp]
theorem rhs_sfe (p : Params) (N : ℝ) : rhs p (sfe N) = 0 := by
  ext i
  fin_cases i <;> simp

/-- New-infection rate matrix $F$ on the scammed compartments $(V, A_s)$ evaluated at $S^*$. -/
def nextGenF (p : Params) (Sstar : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 1 => p.β * Sstar
    | _, _ => 0

@[simp]
theorem nextGenF_apply (p : Params) (Sstar : ℝ) (i j : Fin 2) :
    nextGenF p Sstar i j = match i, j with
      | 0, 1 => p.β * Sstar
      | _, _ => 0 := by rfl

/-- Transition/removal rate matrix $V$ on the scammed compartments $(V, A_s)$. -/
def nextGenV (p : Params) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => p.γ + p.ψ
    | 0, 1 => 0
    | 1, 0 => -p.ψ
    | 1, 1 => p.μ + p.lam - p.δ

@[simp]
theorem nextGenV_apply (p : Params) (i j : Fin 2) :
    nextGenV p i j = match i, j with
      | 0, 0 => p.γ + p.ψ
      | 0, 1 => 0
      | 1, 0 => -p.ψ
      | 1, 1 => p.μ + p.lam - p.δ := by rfl

/-- Explicit inverse $V^{-1}$ of the transition matrix $V$ when
$(\gamma + \psi)(\mu + \lambda - \delta) \ne 0$. -/
noncomputable def nextGenVInv (p : Params) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 / (p.γ + p.ψ)
    | 0, 1 => 0
    | 1, 0 => p.ψ / ((p.γ + p.ψ) * (p.μ + p.lam - p.δ))
    | 1, 1 => 1 / (p.μ + p.lam - p.δ)

@[simp]
theorem nextGenVInv_apply (p : Params) (i j : Fin 2) :
    nextGenVInv p i j = match i, j with
      | 0, 0 => 1 / (p.γ + p.ψ)
      | 0, 1 => 0
      | 1, 0 => p.ψ / ((p.γ + p.ψ) * (p.μ + p.lam - p.δ))
      | 1, 1 => 1 / (p.μ + p.lam - p.δ) := by rfl

/-- Next-generation matrix $K = F V^{-1}$ on the scammed compartments $(V, A_s)$. -/
noncomputable def nextGenK (p : Params) (Sstar : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => (p.β * Sstar * p.ψ) / ((p.γ + p.ψ) * (p.μ + p.lam - p.δ))
    | 0, 1 => (p.β * Sstar * (p.γ + p.ψ)) / ((p.γ + p.ψ) * (p.μ + p.lam - p.δ))
    | 1, 0 => 0
    | 1, 1 => 0

@[simp]
theorem nextGenK_apply (p : Params) (Sstar : ℝ) (i j : Fin 2) :
    nextGenK p Sstar i j = match i, j with
      | 0, 0 => (p.β * Sstar * p.ψ) / ((p.γ + p.ψ) * (p.μ + p.lam - p.δ))
      | 0, 1 => (p.β * Sstar * (p.γ + p.ψ)) / ((p.γ + p.ψ) * (p.μ + p.lam - p.δ))
      | 1, 0 => 0
      | 1, 1 => 0 := by rfl

/-- Basic (scam) reproduction number
$\mathcal{R}_0 = \frac{\beta \psi N}{(\gamma + \psi)(\mu + \lambda - \delta)}$. -/
noncomputable def basicReproNum (p : Params) (N : ℝ) : ℝ :=
  (p.β * p.ψ * N) / ((p.γ + p.ψ) * (p.μ + p.lam - p.δ))

/-- Definition lemma for `basicReproNum`. -/
theorem basicReproNum_def (p : Params) (N : ℝ) :
    basicReproNum p N = (p.β * p.ψ * N) / ((p.γ + p.ψ) * (p.μ + p.lam - p.δ)) := by rfl

/-- Nominal posterior-mean parameter set fitted to Canadian Anti-Fraud Centre data (Table 2). -/
def nominalParams : Params where
  β := 0.008425
  σ := 0.023868
  γ := 0.059366
  ψ := 0.000004
  δ := 0.026109
  μ := 0.016590
  lam := 0.016003
  hβ := by norm_num
  hσ := by norm_num
  hγ := by norm_num
  hψ := by norm_num
  hδ := by norm_num
  hμ := by norm_num
  hlam := by norm_num

@[simp] theorem nominalParams_β : nominalParams.β = 0.008425 := by rfl
@[simp] theorem nominalParams_σ : nominalParams.σ = 0.023868 := by rfl
@[simp] theorem nominalParams_γ : nominalParams.γ = 0.059366 := by rfl
@[simp] theorem nominalParams_ψ : nominalParams.ψ = 0.000004 := by rfl
@[simp] theorem nominalParams_δ : nominalParams.δ = 0.026109 := by rfl
@[simp] theorem nominalParams_μ : nominalParams.μ = 0.016590 := by rfl
@[simp] theorem nominalParams_lam : nominalParams.lam = 0.016003 := by rfl

end Papers.arxiv_2508_19817
