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

public import Papers.arxiv_2508_19817.Model
public import PaperLib.NumericalAnalysis.TimeIntegration.NonstandardFiniteDifference

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dynamically-Consistent Nonstandard Finite Difference (NSFD) Scheme: Construction and Positivity

This module formalizes Definition 4.1, Eqs. (4.30)–(4.33), and Theorem 4.1 of Tijani, Ghosh,
Oloniiju, and Fatoyinbo (`arXiv:2508.19817`), constructing the semi-implicit nonstandard finite
difference (NSFD) discretization of the five-compartment scam-victim ODE system
`(S, V, R, A_s, R_s)` and proving its unconditional non-negativity and first-order temporal
consistency (SFE invariance and Schur stability are proved in `NsfdStability.lean`; note that
`\setcounter{equation}{0}` is commented out in `scammain.tex`):

- `scamNsfdDenom`, `isNsfdDenominator_scamNsfdDenom`: the exponential denominator function
  $\theta(h) = \frac{1 - e^{-(\sigma + \mu + \gamma + \lambda + \psi)h}}{\sigma + \mu + \gamma +
  \lambda + \psi}$ (Definition 4.1, Eq. (4.30)).
- `scamGain`, `scamLoss`, `scamGain_sub_scamLoss_mul`: gain-loss decomposition of `rhs p`.
- `nsfdStep`, `nsfdOrbit`, `nsfdStep_eq_iff`, `nsfdStepVariant`: the explicit closed-form NSFD
  update, its iterated trajectory, equivalence with the semi-implicit difference equations
  (4.31), and the sequentially updated $R_{s,k+1}$ variant (4.33).
- `nsfdStep_nonneg`, `nsfdOrbit_nonneg`, `nsfdStepVariant_nonneg`: unconditional preservation of
  the non-negative orthant $\mathbb{R}_+^5$ for all $h > 0$ (Theorem 4.1).
- `nsfdStep_oneStepError_isBigO`: first-order temporal consistency $O(h^2)$ for $C^2$ trajectories.

## Main declarations

- `Papers.arxiv_2508_19817.scamNsfdDenom`,
  `Papers.arxiv_2508_19817.isNsfdDenominator_scamNsfdDenom`,
  `Papers.arxiv_2508_19817.scamNsfdDenom_pos`,
  `Papers.arxiv_2508_19817.scamNsfdDenom_nonneg`.
- `Papers.arxiv_2508_19817.scamGain`, `Papers.arxiv_2508_19817.scamLoss`,
  `Papers.arxiv_2508_19817.nsfdStep`, `Papers.arxiv_2508_19817.nsfdOrbit`,
  `Papers.arxiv_2508_19817.nsfdStep_eq_iff`, `Papers.arxiv_2508_19817.nsfdStepVariant`.
- `Papers.arxiv_2508_19817.nsfdStep_nonneg`, `Papers.arxiv_2508_19817.nsfdOrbit_nonneg`,
  `Papers.arxiv_2508_19817.nsfdStepVariant_nonneg`,
  `Papers.arxiv_2508_19817.nsfdStep_oneStepError_isBigO`.

## Source correspondence

- `scammain.tex` (`arXiv:2508.19817`):
  - Section 4.2, Definition 4.1 & Eqs. (4.30)–(4.33) (`\label{DefNSFD}`, `\label{eq:nsfd}`,
    `\label{eq:nsfd1}`, lines 549–608): `scamNsfdDenom`, `isNsfdDenominator_scamNsfdDenom`,
    `scamGain`, `scamLoss`, `nsfdStep`, `nsfdOrbit`, `nsfdStep_eq_iff`, `nsfdStepVariant`.
  - Section 4.2.2, Theorem 4.1 (`\label{pos+nsfd}`, lines 587–609): `nsfdStep_nonneg`,
    `nsfdOrbit_nonneg`, `nsfdStepVariant_nonneg`, `nsfdStep_oneStepError_isBigO`.
-/

public section

namespace Papers.arxiv_2508_19817

open Filter Asymptotics
open scoped Topology

/-! ### 1. Exponential NSFD Denominator and Gain-Loss Decomposition -/

/-- Exponential NSFD denominator function
$\theta(h) = \frac{1 - e^{-(\sigma + \mu + \gamma + \lambda + \psi)h}}
{\sigma + \mu + \gamma + \lambda + \psi}$. -/
noncomputable def scamNsfdDenom (p : Params) (h : ℝ) : ℝ :=
  NumericalAnalysis.expNsfdDenominator (p.σ + p.μ + p.γ + p.lam + p.ψ) h

/-- Function-level unfolding of `scamNsfdDenom`. -/
theorem scamNsfdDenom_def (p : Params) :
    scamNsfdDenom p =
      NumericalAnalysis.expNsfdDenominator (p.σ + p.μ + p.γ + p.lam + p.ψ) := by rfl

/-- Pointwise evaluation of `scamNsfdDenom`. -/
@[simp]
theorem scamNsfdDenom_apply (p : Params) (h : ℝ) :
    scamNsfdDenom p h =
      (1 - Real.exp (-(p.σ + p.μ + p.γ + p.lam + p.ψ) * h)) /
        (p.σ + p.μ + p.γ + p.lam + p.ψ) := by dsimp [scamNsfdDenom]

/-- Admissibility of `scamNsfdDenom p` as an NSFD denominator whenever
$\sigma + \mu + \gamma + \lambda + \psi > 0$. -/
theorem isNsfdDenominator_scamNsfdDenom (p : Params)
    (hpos : 0 < p.σ + p.μ + p.γ + p.lam + p.ψ) :
    NumericalAnalysis.IsNsfdDenominator (scamNsfdDenom p) :=
  NumericalAnalysis.isNsfdDenominator_expNsfdDenominator hpos

/-- Positivity of `scamNsfdDenom p h` for $h > 0$ and
$\sigma + \mu + \gamma + \lambda + \psi > 0$. -/
theorem scamNsfdDenom_pos (p : Params)
    (hpos : 0 < p.σ + p.μ + p.γ + p.lam + p.ψ) {h : ℝ} (hh : 0 < h) :
    0 < scamNsfdDenom p h :=
  (isNsfdDenominator_scamNsfdDenom p hpos).pos hh

/-- Non-negativity of `scamNsfdDenom p h` for all $h \ge 0$ and all parameter choices. -/
theorem scamNsfdDenom_nonneg (p : Params) {h : ℝ} (hh : 0 ≤ h) :
    0 ≤ scamNsfdDenom p h := by
  rcases eq_or_lt_of_le hh with rfl | hhpos
  · simp
  · have hlam : 0 ≤ p.σ + p.μ + p.γ + p.lam + p.ψ := by
      linarith [p.hσ, p.hμ, p.hγ, p.hlam, p.hψ]
    rcases eq_or_lt_of_le hlam with hzero | hpos
    · simp [← hzero]
    · exact (isNsfdDenominator_scamNsfdDenom p hpos).nonneg hhpos

/-- Production (gain) vector $G(x, t)$ in the gain-loss splitting of `rhs p`. -/
def scamGain (p : Params) (x : Fin 5 → ℝ) (_t : ℝ) : Fin 5 → ℝ
  | 0 => p.σ * x 2
  | 1 => p.β * x 0 * x 3
  | 2 => p.γ * x 1
  | 3 => p.δ * x 3 + p.ψ * x 1
  | 4 => p.lam * x 3

/-- Definition lemma for `scamGain`. -/
theorem scamGain_def (p : Params) (x : Fin 5 → ℝ) (t : ℝ) :
    scamGain p x t = fun i : Fin 5 ↦ match i with
      | 0 => p.σ * x 2
      | 1 => p.β * x 0 * x 3
      | 2 => p.γ * x 1
      | 3 => p.δ * x 3 + p.ψ * x 1
      | 4 => p.lam * x 3 := by
  ext i; fin_cases i <;> rfl

@[simp] theorem scamGain_apply_zero (p : Params) (x : Fin 5 → ℝ) (t : ℝ) :
    scamGain p x t 0 = p.σ * x 2 := by dsimp [scamGain]

@[simp] theorem scamGain_apply_one (p : Params) (x : Fin 5 → ℝ) (t : ℝ) :
    scamGain p x t 1 = p.β * x 0 * x 3 := by dsimp [scamGain]

@[simp] theorem scamGain_apply_two (p : Params) (x : Fin 5 → ℝ) (t : ℝ) :
    scamGain p x t 2 = p.γ * x 1 := by dsimp [scamGain]

@[simp] theorem scamGain_apply_three (p : Params) (x : Fin 5 → ℝ) (t : ℝ) :
    scamGain p x t 3 = p.δ * x 3 + p.ψ * x 1 := by dsimp [scamGain]

@[simp] theorem scamGain_apply_four (p : Params) (x : Fin 5 → ℝ) (t : ℝ) :
    scamGain p x t 4 = p.lam * x 3 := by dsimp [scamGain]

/-- Per-capita destruction (loss) rate vector $L(x, t)$ in the gain-loss splitting of `rhs p`. -/
def scamLoss (p : Params) (x : Fin 5 → ℝ) (_t : ℝ) : Fin 5 → ℝ
  | 0 => p.β * x 3
  | 1 => p.γ + p.ψ
  | 2 => p.σ
  | 3 => p.μ + p.lam
  | 4 => 0

/-- Definition lemma for `scamLoss`. -/
theorem scamLoss_def (p : Params) (x : Fin 5 → ℝ) (t : ℝ) :
    scamLoss p x t = fun i : Fin 5 ↦ match i with
      | 0 => p.β * x 3
      | 1 => p.γ + p.ψ
      | 2 => p.σ
      | 3 => p.μ + p.lam
      | 4 => 0 := by
  ext i; fin_cases i <;> rfl

@[simp] theorem scamLoss_apply_zero (p : Params) (x : Fin 5 → ℝ) (t : ℝ) :
    scamLoss p x t 0 = p.β * x 3 := by dsimp [scamLoss]

@[simp] theorem scamLoss_apply_one (p : Params) (x : Fin 5 → ℝ) (t : ℝ) :
    scamLoss p x t 1 = p.γ + p.ψ := by dsimp [scamLoss]

@[simp] theorem scamLoss_apply_two (p : Params) (x : Fin 5 → ℝ) (t : ℝ) :
    scamLoss p x t 2 = p.σ := by dsimp [scamLoss]

@[simp] theorem scamLoss_apply_three (p : Params) (x : Fin 5 → ℝ) (t : ℝ) :
    scamLoss p x t 3 = p.μ + p.lam := by dsimp [scamLoss]

@[simp] theorem scamLoss_apply_four (p : Params) (x : Fin 5 → ℝ) (t : ℝ) :
    scamLoss p x t 4 = 0 := by dsimp [scamLoss]

/-- Exact gain-loss decomposition $G_i(x, t) - L_i(x, t) x_i = f_i(x)$ of `rhs p`. -/
theorem scamGain_sub_scamLoss_mul (p : Params) (x : Fin 5 → ℝ) (t : ℝ) (i : Fin 5) :
    scamGain p x t i - scamLoss p x t i * x i = rhs p x i := by
  fin_cases i <;> simp <;> ring

/-- Componentwise non-negativity of `scamGain` on `nonnegOrthant5`. -/
theorem scamGain_nonneg (p : Params) {x : Fin 5 → ℝ} (hx : x ∈ nonnegOrthant5)
    (t : ℝ) (i : Fin 5) : 0 ≤ scamGain p x t i := by
  rw [mem_nonnegOrthant5_iff] at hx
  fin_cases i
  · exact mul_nonneg p.hσ (hx 2)
  · exact mul_nonneg (mul_nonneg p.hβ (hx 0)) (hx 3)
  · exact mul_nonneg p.hγ (hx 1)
  · exact add_nonneg (mul_nonneg p.hδ (hx 3)) (mul_nonneg p.hψ (hx 1))
  · exact mul_nonneg p.hlam (hx 3)

/-- Componentwise non-negativity of `scamLoss` on `nonnegOrthant5`. -/
theorem scamLoss_nonneg (p : Params) {x : Fin 5 → ℝ} (hx : x ∈ nonnegOrthant5)
    (t : ℝ) (i : Fin 5) : 0 ≤ scamLoss p x t i := by
  rw [mem_nonnegOrthant5_iff] at hx
  fin_cases i
  · exact mul_nonneg p.hβ (hx 3)
  · exact add_nonneg p.hγ p.hψ
  · exact p.hσ
  · exact add_nonneg p.hμ p.hlam
  · exact le_rfl

/-! ### 2. Closed-Form NSFD Step, Orbit, and Implicit Difference Equivalence -/

/-- One-step NSFD update map $\mathbf{\Omega}_{k+1} = \mathrm{nsfdStep}(p, h, \mathbf{\Omega}_k)$
defined via `NumericalAnalysis.nsfdGainLossStep`. -/
noncomputable def nsfdStep (p : Params) (h : ℝ) (x : Fin 5 → ℝ) : Fin 5 → ℝ :=
  NumericalAnalysis.nsfdGainLossStep (scamGain p) (scamLoss p) (scamNsfdDenom p) h 0 x

/-- Function-level unfolding of `nsfdStep`. -/
theorem nsfdStep_def (p : Params) (h : ℝ) (x : Fin 5 → ℝ) :
    nsfdStep p h x =
      NumericalAnalysis.nsfdGainLossStep (scamGain p) (scamLoss p) (scamNsfdDenom p) h 0 x := by
  dsimp [nsfdStep]

@[simp]
theorem nsfdStep_apply_zero (p : Params) (h : ℝ) (x : Fin 5 → ℝ) :
    nsfdStep p h x 0 =
      (x 0 + scamNsfdDenom p h * p.σ * x 2) / (1 + scamNsfdDenom p h * p.β * x 3) := by
  simp [nsfdStep, mul_assoc]

@[simp]
theorem nsfdStep_apply_one (p : Params) (h : ℝ) (x : Fin 5 → ℝ) :
    nsfdStep p h x 1 =
      (x 1 + scamNsfdDenom p h * p.β * x 0 * x 3) /
        (1 + scamNsfdDenom p h * p.γ + scamNsfdDenom p h * p.ψ) := by
  simp [nsfdStep]; ring

@[simp]
theorem nsfdStep_apply_two (p : Params) (h : ℝ) (x : Fin 5 → ℝ) :
    nsfdStep p h x 2 =
      (x 2 + scamNsfdDenom p h * p.γ * x 1) / (1 + scamNsfdDenom p h * p.σ) := by
  simp [nsfdStep, mul_assoc]

@[simp]
theorem nsfdStep_apply_three (p : Params) (h : ℝ) (x : Fin 5 → ℝ) :
    nsfdStep p h x 3 =
      (x 3 * (1 + scamNsfdDenom p h * p.δ) + scamNsfdDenom p h * p.ψ * x 1) /
        (1 + scamNsfdDenom p h * (p.μ + p.lam)) := by
  simp [nsfdStep]; ring

@[simp]
theorem nsfdStep_apply_four (p : Params) (h : ℝ) (x : Fin 5 → ℝ) :
    nsfdStep p h x 4 = x 4 + scamNsfdDenom p h * p.lam * x 3 := by
  simp [nsfdStep, mul_assoc]

/-- Iterated NSFD trajectory $k \mapsto \mathbf{\Omega}_k$ from initial state $x_0$. -/
noncomputable def nsfdOrbit (p : Params) (h : ℝ) (x₀ : Fin 5 → ℝ) : ℕ → (Fin 5 → ℝ) :=
  NumericalAnalysis.nsfdGainLossIter (scamGain p) (scamLoss p) (scamNsfdDenom p) h x₀

/-- Function-level unfolding of `nsfdOrbit`. -/
theorem nsfdOrbit_def (p : Params) (h : ℝ) (x₀ : Fin 5 → ℝ) :
    nsfdOrbit p h x₀ =
      NumericalAnalysis.nsfdGainLossIter (scamGain p) (scamLoss p) (scamNsfdDenom p) h x₀ := by
  dsimp [nsfdOrbit]

@[simp] theorem nsfdOrbit_zero (p : Params) (h : ℝ) (x₀ : Fin 5 → ℝ) :
    nsfdOrbit p h x₀ 0 = x₀ := by dsimp [nsfdOrbit]

@[simp]
theorem nsfdOrbit_succ (p : Params) (h : ℝ) (x₀ : Fin 5 → ℝ) (k : ℕ) :
    nsfdOrbit p h x₀ (k + 1) = nsfdStep p h (nsfdOrbit p h x₀ k) := by
  ext i; fin_cases i <;>
    simp [nsfdOrbit, nsfdStep, NumericalAnalysis.nsfdGainLossStep_apply, mul_assoc]

/-- Equivalence between the explicit update `y = nsfdStep p h x` and the five semi-implicit NSFD
difference equations (4.31) whenever $\theta(h) \ne 0$ and all update denominators are nonzero. -/
theorem nsfdStep_eq_iff (p : Params) {h : ℝ} (hθ : scamNsfdDenom p h ≠ 0)
    (x y : Fin 5 → ℝ)
    (hden : ∀ i : Fin 5, 1 + scamNsfdDenom p h * scamLoss p x 0 i ≠ 0) :
    y = nsfdStep p h x ↔
      (y 0 - x 0) / scamNsfdDenom p h = -p.β * y 0 * x 3 + p.σ * x 2 ∧
      (y 1 - x 1) / scamNsfdDenom p h = p.β * x 0 * x 3 - p.γ * y 1 - p.ψ * y 1 ∧
      (y 2 - x 2) / scamNsfdDenom p h = p.γ * x 1 - p.σ * y 2 ∧
      (y 3 - x 3) / scamNsfdDenom p h = p.δ * x 3 - p.μ * y 3 - p.lam * y 3 + p.ψ * x 1 ∧
      (y 4 - x 4) / scamNsfdDenom p h = p.lam * x 3 := by
  have hi (i : Fin 5) : y i = nsfdStep p h x i ↔
      (y i - x i) / scamNsfdDenom p h = scamGain p x 0 i - scamLoss p x 0 i * y i :=
    NumericalAnalysis.nsfdGainLossStep_eq_iff (scamGain p) (scamLoss p)
      (scamNsfdDenom p) hθ x i (hden i) (y i)
  constructor
  · intro hy
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have h0 := (hi 0).mp (congr_fun hy 0)
      simp only [scamGain_apply_zero, scamLoss_apply_zero] at h0; linarith
    · have h1 := (hi 1).mp (congr_fun hy 1)
      simp only [scamGain_apply_one, scamLoss_apply_one] at h1; linarith
    · have h2 := (hi 2).mp (congr_fun hy 2)
      simp only [scamGain_apply_two, scamLoss_apply_two] at h2; linarith
    · have h3 := (hi 3).mp (congr_fun hy 3)
      simp only [scamGain_apply_three, scamLoss_apply_three] at h3; linarith
    · have h4 := (hi 4).mp (congr_fun hy 4)
      simp only [scamGain_apply_four, scamLoss_apply_four] at h4; linarith
  · rintro ⟨h0, h1, h2, h3, h4⟩
    ext i; fin_cases i
    · exact (hi 0).mpr (by simp only [scamGain_apply_zero, scamLoss_apply_zero]; linarith)
    · exact (hi 1).mpr (by simp only [scamGain_apply_one, scamLoss_apply_one]; linarith)
    · exact (hi 2).mpr (by simp only [scamGain_apply_two, scamLoss_apply_two]; linarith)
    · exact (hi 3).mpr (by simp only [scamGain_apply_three, scamLoss_apply_three]; linarith)
    · exact (hi 4).mpr (by simp only [scamGain_apply_four, scamLoss_apply_four]; linarith)

/-- Variant NSFD step from Eq. (4.33) using the newly computed $A_{s,k+1} = \mathrm{nsfdStep}_3$ in
the $R_{s,k+1}$ update $R_{s,k+1} = R_{s,k} + \theta(h) \lambda A_{s,k+1}$. -/
noncomputable def nsfdStepVariant (p : Params) (h : ℝ) (x : Fin 5 → ℝ) : Fin 5 → ℝ
  | 0 => nsfdStep p h x 0
  | 1 => nsfdStep p h x 1
  | 2 => nsfdStep p h x 2
  | 3 => nsfdStep p h x 3
  | 4 => x 4 + scamNsfdDenom p h * p.lam * nsfdStep p h x 3

/-- Definition lemma for `nsfdStepVariant`. -/
theorem nsfdStepVariant_def (p : Params) (h : ℝ) (x : Fin 5 → ℝ) :
    nsfdStepVariant p h x = fun i : Fin 5 ↦ match i with
      | 0 => nsfdStep p h x 0
      | 1 => nsfdStep p h x 1
      | 2 => nsfdStep p h x 2
      | 3 => nsfdStep p h x 3
      | 4 => x 4 + scamNsfdDenom p h * p.lam * nsfdStep p h x 3 := by
  ext i; fin_cases i <;> rfl

@[simp] theorem nsfdStepVariant_apply_zero (p : Params) (h : ℝ) (x : Fin 5 → ℝ) :
    nsfdStepVariant p h x 0 = nsfdStep p h x 0 := by dsimp [nsfdStepVariant]

@[simp] theorem nsfdStepVariant_apply_one (p : Params) (h : ℝ) (x : Fin 5 → ℝ) :
    nsfdStepVariant p h x 1 = nsfdStep p h x 1 := by dsimp [nsfdStepVariant]

@[simp] theorem nsfdStepVariant_apply_two (p : Params) (h : ℝ) (x : Fin 5 → ℝ) :
    nsfdStepVariant p h x 2 = nsfdStep p h x 2 := by dsimp [nsfdStepVariant]

@[simp] theorem nsfdStepVariant_apply_three (p : Params) (h : ℝ) (x : Fin 5 → ℝ) :
    nsfdStepVariant p h x 3 = nsfdStep p h x 3 := by dsimp [nsfdStepVariant]

@[simp] theorem nsfdStepVariant_apply_four (p : Params) (h : ℝ) (x : Fin 5 → ℝ) :
    nsfdStepVariant p h x 4 = x 4 + scamNsfdDenom p h * p.lam * nsfdStep p h x 3 := by
  dsimp [nsfdStepVariant]

/-! ### 3. Unconditional Positivity and First-Order Consistency (Theorem 4.1) -/

/-- **Theorem 4.1 (Single-step non-negativity)**: for every step size $h > 0$, `nsfdStep p h` maps
the non-negative orthant `nonnegOrthant5` into itself. -/
theorem nsfdStep_nonneg (p : Params) {h : ℝ} (hh : 0 < h)
    {x : Fin 5 → ℝ} (hx : x ∈ nonnegOrthant5) :
    nsfdStep p h x ∈ nonnegOrthant5 := by
  rw [mem_nonnegOrthant5_iff]
  intro i
  exact NumericalAnalysis.nsfdGainLossStep_nonneg (scamNsfdDenom_nonneg p hh.le)
    (mem_nonnegOrthant5_iff.mp hx) (scamGain_nonneg p hx 0) (scamLoss_nonneg p hx 0) i

/-- **Theorem 4.1 (Trajectory non-negativity)**: for every step size $h > 0$, initial state
$x_0 \in \mathbb{R}_+^5$, and step $k \in \mathbb{N}$, $\mathbf{\Omega}_k \in \mathbb{R}_+^5$. -/
theorem nsfdOrbit_nonneg (p : Params) {h : ℝ} (hh : 0 < h)
    {x₀ : Fin 5 → ℝ} (hx₀ : x₀ ∈ nonnegOrthant5) (k : ℕ) :
    nsfdOrbit p h x₀ k ∈ nonnegOrthant5 := by
  rw [mem_nonnegOrthant5_iff]
  intro i
  exact NumericalAnalysis.nsfdGainLossIter_nonneg (scamNsfdDenom_nonneg p hh.le)
    (fun y hy t j ↦ ⟨scamGain_nonneg p (mem_nonnegOrthant5_iff.mpr hy) t j,
      scamLoss_nonneg p (mem_nonnegOrthant5_iff.mpr hy) t j⟩)
    (mem_nonnegOrthant5_iff.mp hx₀) k i

/-- **Theorem 4.1 (Variant update non-negativity)**: the sequentially updated variant
`nsfdStepVariant p h` also preserves `nonnegOrthant5` for every $h > 0$. -/
theorem nsfdStepVariant_nonneg (p : Params) {h : ℝ} (hh : 0 < h)
    {x : Fin 5 → ℝ} (hx : x ∈ nonnegOrthant5) :
    nsfdStepVariant p h x ∈ nonnegOrthant5 := by
  have hstep := nsfdStep_nonneg p hh hx
  rw [mem_nonnegOrthant5_iff] at hx hstep ⊢
  intro i; fin_cases i
  · exact hstep 0
  · exact hstep 1
  · exact hstep 2
  · exact hstep 3
  · change 0 ≤ x 4 + scamNsfdDenom p h * p.lam * nsfdStep p h x 3
    exact add_nonneg (hx 4)
      (mul_nonneg (mul_nonneg (scamNsfdDenom_nonneg p hh.le) p.hlam) (hstep 3))

/-- **First-order temporal consistency**: along any $C^2$ trajectory $x$ solving `rhs p` at time
$t$ with $x(t) \in \mathbb{R}_+^5$, the one-step local truncation error satisfies
$x_i(t + h) - (\mathrm{nsfdStep}(p, h, x(t)))_i = O(h^2)$ as $h \to 0^+$. -/
theorem nsfdStep_oneStepError_isBigO (p : Params)
    (hpos : 0 < p.σ + p.μ + p.γ + p.lam + p.ψ)
    {x : ℝ → Fin 5 → ℝ} {t : ℝ} (i : Fin 5)
    (hc2 : ContDiffAt ℝ 2 (fun s ↦ x s i) t)
    (hode : HasDerivAt (fun s ↦ x s i) (rhs p (x t) i) t)
    (hx : x t ∈ nonnegOrthant5) :
    (fun h : ℝ ↦ x (t + h) i - nsfdStep p h (x t) i) =O[𝓝[>] (0 : ℝ)]
      (fun h : ℝ ↦ h ^ 2) := by
  rw [← scamGain_sub_scamLoss_mul p (x t) t i] at hode
  exact NumericalAnalysis.nsfdGainLossStep_oneStepError_isBigO_of_contDiffAt
    (isNsfdDenominator_scamNsfdDenom p hpos) hc2 hode (scamLoss_nonneg p hx t i)

end Papers.arxiv_2508_19817
