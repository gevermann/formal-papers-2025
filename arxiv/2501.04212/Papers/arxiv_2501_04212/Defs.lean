module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junde Wu, Hao Xu, Yuehong Zhuang, "Analysis
   of a nonlinear free boundary problem modeling the radial growth of two-layer tumors",
   arXiv:2501.04212, https://arxiv.org/abs/2501.04212v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Problem Setup, Standing Biological Conditions, and Core Operators

This module formalizes the biological parameter hypotheses `(A1)`–`(A3)`, the radial Laplacian
`Δ_r u = u'' + (2 / r) u'` in `ℝ³`, the Heaviside step function `H`, the stationary two-layer
quiescent-core free boundary problem `(2.1)`, the stationary one-layer proliferating problem
`(2.2)`, the transient radial free boundary problem `(1.1)`, the necrotic-core model `(4.1)`, and
the auxiliary shooting boundary value problem `(4.3)` from Junde Wu, Hao Xu, and Yuehong Zhuang,
*Analysis of a nonlinear free boundary problem modeling the radial growth of two-layer tumors*
(`arXiv:2501.04212`), together with radial divergence-form integration identities, 1D radial
maximum and comparison principles, and concrete instanced linear prototype rate functions `(1.2)`.

## Main declarations

- `Papers.arxiv_2501_04212.heaviside`, `Papers.arxiv_2501_04212.radialLaplacian`:
  Heaviside step function `H(s) = 1` (`s > 0`), `0` (`s ≤ 0`), and three-dimensional radial
  Laplacian `u''(r) + (2 / r) u'(r)`.
- `Papers.arxiv_2501_04212.ConditionA1`, `Papers.arxiv_2501_04212.ConditionA2`,
  `Papers.arxiv_2501_04212.ConditionA3`: standing biological rate-function conditions `(A1)`,
  `(A2)`, and `(A3)` on `[σ₀, +∞)`.
- `Papers.arxiv_2501_04212.IsQuiescentBVP`, `Papers.arxiv_2501_04212.IsProliferatingIVP`,
  `Papers.arxiv_2501_04212.IsScaledTwoLayerBVP`: boundary and initial value problem predicates
  `(2.3)`, `(2.5)`, and `(2.7)`.
- `Papers.arxiv_2501_04212.IsTwoLayerStationarySol`,
  `Papers.arxiv_2501_04212.IsOneLayerStationarySol`,
  `Papers.arxiv_2501_04212.IsTransientTumorSol`,
  `Papers.arxiv_2501_04212.IsNecroticTransientSol`,
  `Papers.arxiv_2501_04212.IsNecroticStationarySol`,
  `Papers.arxiv_2501_04212.IsAuxShootingSol`: full stationary and transient free boundary
  solution predicates `(2.1)`, `(2.2)`, `(1.1)`, `(4.1)`, and `(4.3)`.
- `Papers.arxiv_2501_04212.linearConsumption`, `Papers.arxiv_2501_04212.linearProliferation`,
  `Papers.arxiv_2501_04212.conditionA1_linear`, `Papers.arxiv_2501_04212.conditionA2_linear`,
  `Papers.arxiv_2501_04212.conditionA3_linear`: concrete linear prototype functions `(1.2)` and
  `(4.24)` satisfying `(A1)`–`(A3)`.

## Source correspondence

- `main.tex`, Section 1 (`\label{1.1}`, conditions
  `(A1)`–`(A3)`), Section 2, and Section 4.

## Formalization Notes

See `README.md#formalization-notes` for the minor typographical `f` vs. `h` right-hand side in
the proof equation `(3.1)` of Theorem 3.1 when `σ₀ < σ̄ ≤ σ_Q`.
-/

@[expose] public section

open Filter MeasureTheory Real Set
open scoped Topology ContDiff

namespace Papers.arxiv_2501_04212

/-! ### 1. Heaviside Step Function and Radial Laplacian -/

/-- The Heaviside step function `H(s)` equal to `1` for `s > 0` and `0` for `s ≤ 0`. -/
noncomputable def heaviside (s : ℝ) : ℝ :=
  if 0 < s then 1 else 0

/-- Definitional unfolding of `heaviside`. -/
theorem heaviside_def (s : ℝ) : heaviside s = if 0 < s then 1 else 0 := rfl

@[simp, grind =]
theorem heaviside_of_pos {s : ℝ} (hs : 0 < s) : heaviside s = 1 :=
  ite_eq_left hs

@[simp, grind =]
theorem heaviside_of_nonpos {s : ℝ} (hs : s ≤ 0) : heaviside s = 0 :=
  ite_eq_right (not_lt.mpr hs)

theorem heaviside_nonneg (s : ℝ) : 0 ≤ heaviside s := by
  unfold heaviside; split_ifs <;> norm_num

theorem heaviside_le_one (s : ℝ) : heaviside s ≤ 1 := by
  unfold heaviside; split_ifs <;> norm_num

theorem one_sub_heaviside_of_pos {s : ℝ} (hs : 0 < s) : 1 - heaviside s = 0 := by
  simp [hs]

theorem one_sub_heaviside_of_nonpos {s : ℝ} (hs : s ≤ 0) : 1 - heaviside s = 1 := by
  simp [hs]

/-- Two-phase nutrient consumption rate `f(s) H(s - σ_Q) + h(s) (1 - H(s - σ_Q))` appearing in the
first equation of `(1.1)`. -/
noncomputable def twoPhaseConsumption (f h : ℝ → ℝ) (σQ s : ℝ) : ℝ :=
  f s * heaviside (s - σQ) + h s * (1 - heaviside (s - σQ))

/-- Definitional unfolding of `twoPhaseConsumption`. -/
theorem twoPhaseConsumption_def (f h : ℝ → ℝ) (σQ s : ℝ) :
    twoPhaseConsumption f h σQ s =
      f s * heaviside (s - σQ) + h s * (1 - heaviside (s - σQ)) := rfl

@[simp, grind =]
theorem twoPhaseConsumption_of_gt (f h : ℝ → ℝ) {σQ s : ℝ} (hs : σQ < s) :
    twoPhaseConsumption f h σQ s = f s := by
  have hpos : 0 < s - σQ := sub_pos.mpr hs
  simp [twoPhaseConsumption, hpos]

@[simp, grind =]
theorem twoPhaseConsumption_of_le (f h : ℝ → ℝ) {σQ s : ℝ} (hs : s ≤ σQ) :
    twoPhaseConsumption f h σQ s = h s := by
  have hnp : s - σQ ≤ 0 := sub_nonpos.mpr hs
  simp [twoPhaseConsumption, hnp]

/-- The radial Laplacian `Δ_r u(r) = u''(r) + (2 / r) u'(r)` in `ℝ³` for `r > 0`. -/
noncomputable def radialLaplacian (u : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv (deriv u) r + 2 / r * deriv u r

/-- Definitional unfolding of `radialLaplacian`. -/
theorem radialLaplacian_def (u : ℝ → ℝ) (r : ℝ) :
    radialLaplacian u r = deriv (deriv u) r + 2 / r * deriv u r := rfl

@[simp]
theorem radialLaplacian_const (c r : ℝ) : radialLaplacian (fun _ ↦ c) r = 0 := by
  simp [radialLaplacian]

/-! ### 2. Standing Biological Conditions (A1)–(A3) -/

/-- Standing assumption `(A1)`: `f` and `h` are strictly increasing `C¹` functions on `[σ₀, +∞)`
with bounded derivatives on `[σ₀, +∞)`, satisfying `f(σ₀) = h(σ₀) = 0` and `h(σ_Q) ≤ f(σ_Q)`. -/
structure ConditionA1 (f h : ℝ → ℝ) (σ₀ σQ : ℝ) : Prop where
  /-- `f` is `C¹` on `[σ₀, +∞)`. -/
  contDiffOn_f : ContDiffOn ℝ 1 f (Ici σ₀)
  /-- `h` is `C¹` on `[σ₀, +∞)`. -/
  contDiffOn_h : ContDiffOn ℝ 1 h (Ici σ₀)
  /-- `f` is strictly increasing on `[σ₀, +∞)`. -/
  strictMonoOn_f : StrictMonoOn f (Ici σ₀)
  /-- `h` is strictly increasing on `[σ₀, +∞)`. -/
  strictMonoOn_h : StrictMonoOn h (Ici σ₀)
  /-- The derivative of `f` within `[σ₀, +∞)` is bounded on `[σ₀, +∞)`. -/
  bdd_deriv_f : ∃ Mf : ℝ, 0 ≤ Mf ∧ ∀ s ∈ Ici σ₀, |derivWithin f (Ici σ₀) s| ≤ Mf
  /-- The derivative of `h` within `[σ₀, +∞)` is bounded on `[σ₀, +∞)`. -/
  bdd_deriv_h : ∃ Mh : ℝ, 0 ≤ Mh ∧ ∀ s ∈ Ici σ₀, |derivWithin h (Ici σ₀) s| ≤ Mh
  /-- Nutrient balance `f(σ₀) = 0` at `σ₀`. -/
  f_at_zero_level : f σ₀ = 0
  /-- Nutrient balance `h(σ₀) = 0` at `σ₀`. -/
  h_at_zero_level : h σ₀ = 0
  /-- Proliferating cells consume at least as much nutrient as quiescent cells at `σ_Q`:
  `h(σ_Q) ≤ f(σ_Q)`. -/
  h_le_f_at_Q : h σQ ≤ f σQ

/-- Standing assumption `(A2)`: `g` is a strictly increasing `C¹` function on `[σ₀, +∞)` with a
unique zero `σ̃ ∈ [σ₀, +∞)` satisfying `g(σ̃) = 0` (uniqueness on `[σ₀, +∞)` follows automatically
from strict monotonicity and is recorded explicitly). -/
structure ConditionA2 (g : ℝ → ℝ) (σ₀ σTilde : ℝ) : Prop where
  /-- `g` is `C¹` on `[σ₀, +∞)`. -/
  contDiffOn_g : ContDiffOn ℝ 1 g (Ici σ₀)
  /-- `g` is strictly increasing on `[σ₀, +∞)`. -/
  strictMonoOn_g : StrictMonoOn g (Ici σ₀)
  /-- `σ̃` lies in `[σ₀, +∞)`. -/
  sigmaTilde_mem : σTilde ∈ Ici σ₀
  /-- `g(σ̃) = 0`, and `σ̃` is the unique root of `g` on `[σ₀, +∞)`. -/
  g_eq_zero_iff : ∀ s ∈ Ici σ₀, g s = 0 ↔ s = σTilde

/-- Standing assumption `(A3)`: `0 ≤ σ₀ < σ_Q < σ̃`, `ν > 0`, and `0 ≤ g(σ_Q) + ν`. -/
structure ConditionA3 (g : ℝ → ℝ) (σ₀ σQ σTilde ν : ℝ) : Prop where
  /-- Nonnegativity `0 ≤ σ₀`. -/
  sigma0_nonneg : 0 ≤ σ₀
  /-- Threshold ordering `σ₀ < σ_Q`. -/
  sigma0_lt_sigmaQ : σ₀ < σQ
  /-- Threshold ordering `σ_Q < σ̃`. -/
  sigmaQ_lt_sigmaTilde : σQ < σTilde
  /-- Positive removal rate `0 < ν` of quiescent cells. -/
  nu_pos : 0 < ν
  /-- Proliferating cells grow faster than quiescent cells at `σ_Q`: `0 ≤ g(σ_Q) + ν`. -/
  g_sigmaQ_add_nu_nonneg : 0 ≤ g σQ + ν

/-! ### Basic Consequences of Conditions (A1)–(A3) -/

theorem ConditionA1.f_pos {f h : ℝ → ℝ} {σ₀ σQ s : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hs : σ₀ < s) : 0 < f s := by
  rw [← hA1.f_at_zero_level]
  exact hA1.strictMonoOn_f self_mem_Ici (le_of_lt hs) hs

theorem ConditionA1.h_pos {f h : ℝ → ℝ} {σ₀ σQ s : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hs : σ₀ < s) : 0 < h s := by
  rw [← hA1.h_at_zero_level]
  exact hA1.strictMonoOn_h self_mem_Ici (le_of_lt hs) hs

theorem ConditionA1.f_nonneg {f h : ℝ → ℝ} {σ₀ σQ s : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hs : σ₀ ≤ s) : 0 ≤ f s := by
  rw [← hA1.f_at_zero_level]
  exact hA1.strictMonoOn_f.monotoneOn self_mem_Ici hs hs

theorem ConditionA1.h_nonneg {f h : ℝ → ℝ} {σ₀ σQ s : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hs : σ₀ ≤ s) : 0 ≤ h s := by
  rw [← hA1.h_at_zero_level]
  exact hA1.strictMonoOn_h.monotoneOn self_mem_Ici hs hs

theorem ConditionA2.g_at_tilde {g : ℝ → ℝ} {σ₀ σTilde : ℝ}
    (hA2 : ConditionA2 g σ₀ σTilde) : g σTilde = 0 :=
  (hA2.g_eq_zero_iff σTilde hA2.sigmaTilde_mem).mpr rfl

theorem ConditionA2.g_pos_of_gt {g : ℝ → ℝ} {σ₀ σTilde s : ℝ}
    (hA2 : ConditionA2 g σ₀ σTilde) (hs : σTilde < s) : 0 < g s := by
  rw [← hA2.g_at_tilde]
  exact hA2.strictMonoOn_g hA2.sigmaTilde_mem (le_trans hA2.sigmaTilde_mem hs.le) hs

theorem ConditionA2.g_neg_of_lt {g : ℝ → ℝ} {σ₀ σTilde s : ℝ}
    (hA2 : ConditionA2 g σ₀ σTilde) (hs0 : σ₀ ≤ s) (hs : s < σTilde) : g s < 0 := by
  rw [← hA2.g_at_tilde]
  exact hA2.strictMonoOn_g hs0 hA2.sigmaTilde_mem hs

/-! ### 3. Problem Predicates: Stationary, Transient, Necrotic, and Auxiliary BVPs -/

/-- Solution predicate for the quiescent-core elliptic boundary value problem `(2.3)` on `[0, ρ]`:
`v ∈ C⁰([0, ρ]) ∩ C²((0, ρ])`, `v'(0⁺) = 0` (right derivative `0` at `0`), `v(ρ) = σ_Q`,
`v(r) ≥ σ₀` on `[0, ρ]`, and `v''(r) + (2 / r) v'(r) = h(v(r))` for `0 < r < ρ`. -/
structure IsQuiescentBVP (h : ℝ → ℝ) (σ₀ σQ ρ : ℝ) (v : ℝ → ℝ) : Prop where
  /-- Continuity on `[0, ρ]`. -/
  continuousOn : ContinuousOn v (Icc 0 ρ)
  /-- `C²` regularity on `(0, ρ]`. -/
  contDiffOn_Ioc : ContDiffOn ℝ 2 v (Ioc 0 ρ)
  /-- Lower threshold bound `σ₀ ≤ v(r)` on `[0, ρ]` ensuring `v` lies in the domain `[σ₀, +∞)` of
  `h`. -/
  ge_sigma0 : ∀ r ∈ Icc 0 ρ, σ₀ ≤ v r
  /-- Symmetry boundary condition `v'(0) = 0` (right-hand derivative within `[0, ρ]`). -/
  derivWithin_zero : HasDerivWithinAt v 0 (Icc 0 ρ) 0
  /-- Outer boundary condition `v(ρ) = σ_Q`. -/
  at_rho : v ρ = σQ
  /-- Radial elliptic ODE `v''(r) + (2 / r) v'(r) = h(v(r))` on `(0, ρ)`. -/
  ode : ∀ r ∈ Ioo 0 ρ, radialLaplacian v r = h (v r)

/-- Solution predicate for the proliferating-region radial Cauchy problem `(2.5)` on `[ρ, R_∞)`:
for `ρ > 0`, `v ∈ C²([ρ, b))` with `v(ρ) = σ_Q`, right derivative `Φ_ρ` at `ρ`, `v ≥ σ₀`, and
`v''(r) + (2 / r) v'(r) = f(v(r))` on `(ρ, b)` (at `ρ = 0`, `v ∈ C⁰([0, b)) ∩ C²((0, b))` with
`v(0) = σ_Q` and `v'(0⁺) = Φ_ρ`). -/
structure IsProliferatingIVP (f : ℝ → ℝ) (σ₀ σQ ρ Φρ b : ℝ) (v : ℝ → ℝ) : Prop where
  /-- Positivity of interval length `ρ < b`. -/
  rho_lt : ρ < b
  /-- Continuity on `[ρ, b)`. -/
  continuousOn : ContinuousOn v (Ico ρ b)
  /-- `C²` regularity on `(ρ, b)` (and at `ρ` when `ρ > 0`). -/
  contDiffOn_Ioo : ContDiffOn ℝ 2 v (Ioo ρ b)
  /-- Domain bound `σ₀ ≤ v(r)` on `[ρ, b)`. -/
  ge_sigma0 : ∀ r ∈ Ico ρ b, σ₀ ≤ v r
  /-- Initial value `v(ρ) = σ_Q`. -/
  at_rho : v ρ = σQ
  /-- Initial slope `v'(ρ⁺) = Φ_ρ` within `[ρ, b)`. -/
  derivWithin_rho : HasDerivWithinAt v Φρ (Ico ρ b) ρ
  /-- Radial ODE `v''(r) + (2 / r) v'(r) = f(v(r))` on `(ρ, b)`. -/
  ode : ∀ r ∈ Ioo ρ b, radialLaplacian v r = f (v r)

/-- Rescaled proliferating-layer boundary value problem `(2.7)` on `[η, 1]` for `(u, η)` at given
radius `R > 0` and flux functional `Φ : ℝ → ℝ`: `0 ≤ η < 1`, `u ∈ C⁰([η, 1]) ∩ C²((η, 1])`,
`u(η) = σ_Q`, `u'(η⁺) = R Φ(η R)`, `u(1) = σ̄`, and `u''(s) + (2 / s) u'(s) = R² f(u(s))` on
`(η, 1)`. -/
structure IsScaledTwoLayerBVP (f Φ : ℝ → ℝ) (σ₀ σQ σBar R : ℝ)
    (u : ℝ → ℝ) (η : ℝ) : Prop where
  /-- Interface ratio bounds `0 ≤ η` and `η < 1`. -/
  eta_nonneg : 0 ≤ η
  eta_lt_one : η < 1
  /-- Continuity on `[η, 1]`. -/
  continuousOn : ContinuousOn u (Icc η 1)
  /-- `C²` regularity on `(η, 1]`. -/
  contDiffOn_Ioc : ContDiffOn ℝ 2 u (Ioc η 1)
  /-- Domain bound `σ₀ ≤ u(s)` on `[η, 1]`. -/
  ge_sigma0 : ∀ s ∈ Icc η 1, σ₀ ≤ u s
  /-- Inner interface value `u(η) = σ_Q`. -/
  at_eta : u η = σQ
  /-- Inner interface flux `u'(η⁺) = R Φ(η R)`. -/
  derivWithin_eta : HasDerivWithinAt u (R * Φ (η * R)) (Icc η 1) η
  /-- Outer boundary condition `u(1) = σ̄`. -/
  at_one : u 1 = σBar
  /-- Rescaled radial ODE `u''(s) + (2 / s) u'(s) = R² f(u(s))` on `(η, 1)`. -/
  ode : ∀ s ∈ Ioo η 1, radialLaplacian u s = R ^ 2 * f (u s)

/-- Stationary solution `(σ, ρ, R)` with a quiescent core (`0 < ρ < R`) satisfying problem `(2.1)`.
`σ` is `C¹` across the free interface `r = ρ` (encoding `σ'(ρ - 0) = σ'(ρ + 0)`), `C²` on each open
layer `(0, ρ)` and `(ρ, R)`, satisfies `σ(r) ≤ σ_Q` on `[0, ρ]` and `σ(r) > σ_Q` on `(ρ, R]`, and
satisfies the volume balance `∫_ρ^R g(σ(r)) r² dr - (ν / 3) ρ³ = 0`. -/
structure IsTwoLayerStationarySol (f h g : ℝ → ℝ) (σ₀ σQ σBar ν : ℝ)
    (σ : ℝ → ℝ) (ρ R : ℝ) : Prop where
  /-- Positive inner core radius `0 < ρ`. -/
  rho_pos : 0 < ρ
  /-- Outer tumor radius exceeds core radius: `ρ < R`. -/
  rho_lt_R : ρ < R
  /-- Global `C¹` regularity on `[0, R]` (hence `σ'(ρ - 0) = σ'(ρ + 0)`). -/
  contDiffOn_one : ContDiffOn ℝ 1 σ (Icc 0 R)
  /-- `C²` regularity in the quiescent core `(0, ρ)`. -/
  contDiffOn_core : ContDiffOn ℝ 2 σ (Ioo 0 ρ)
  /-- `C²` regularity in the proliferating shell `(ρ, R)`. -/
  contDiffOn_shell : ContDiffOn ℝ 2 σ (Ioo ρ R)
  /-- Domain bound `σ₀ ≤ σ(r)` on `[0, R]`. -/
  ge_sigma0 : ∀ r ∈ Icc 0 R, σ₀ ≤ σ r
  /-- Symmetry boundary condition `σ'(0⁺) = 0`. -/
  derivWithin_zero : HasDerivWithinAt σ 0 (Icc 0 R) 0
  /-- Interface value `σ(ρ) = σ_Q`. -/
  at_rho : σ ρ = σQ
  /-- Quiescent phase characterization `σ(r) ≤ σ_Q` on `[0, ρ]`. -/
  le_sigmaQ_core : ∀ r ∈ Icc 0 ρ, σ r ≤ σQ
  /-- Proliferating phase characterization `σ_Q < σ(r)` on `(ρ, R]`. -/
  gt_sigmaQ_shell : ∀ r ∈ Ioc ρ R, σQ < σ r
  /-- Outer boundary value `σ(R) = σ̄`. -/
  at_R : σ R = σBar
  /-- Quiescent-core elliptic equation `σ'' + (2 / r) σ' = h(σ)` on `(0, ρ)`. -/
  ode_core : ∀ r ∈ Ioo 0 ρ, radialLaplacian σ r = h (σ r)
  /-- Proliferating-shell elliptic equation `σ'' + (2 / r) σ' = f(σ)` on `(ρ, R)`. -/
  ode_shell : ∀ r ∈ Ioo ρ R, radialLaplacian σ r = f (σ r)
  /-- Stationary volume balance `∫_ρ^R g(σ(r)) r² dr - (ν / 3) ρ³ = 0`. -/
  volume_balance : (∫ r in ρ..R, g (σ r) * r ^ 2) - ν / 3 * ρ ^ 3 = 0

/-- Stationary solution `(σ, R)` with only proliferating cells (`R > 0`, no quiescent core)
satisfying problem `(2.2)`: `σ(0) ≥ σ_Q`, `σ(r) > σ_Q` on `(0, R]`, `σ'(0⁺) = 0`, `σ(R) = σ̄`,
`σ'' + (2 / r) σ' = f(σ)` on `(0, R)`, and `∫_0^R g(σ(r)) r² dr = 0`. -/
structure IsOneLayerStationarySol (f g : ℝ → ℝ) (σ₀ σQ σBar : ℝ)
    (σ : ℝ → ℝ) (R : ℝ) : Prop where
  /-- Positive tumor radius `0 < R`. -/
  R_pos : 0 < R
  /-- Continuity on `[0, R]`. -/
  continuousOn : ContinuousOn σ (Icc 0 R)
  /-- `C²` regularity on `(0, R)`. -/
  contDiffOn_Ioo : ContDiffOn ℝ 2 σ (Ioo 0 R)
  /-- Domain bound `σ₀ ≤ σ(r)` on `[0, R]`. -/
  ge_sigma0 : ∀ r ∈ Icc 0 R, σ₀ ≤ σ r
  /-- Symmetry condition `σ'(0⁺) = 0`. -/
  derivWithin_zero : HasDerivWithinAt σ 0 (Icc 0 R) 0
  /-- Outer boundary value `σ(R) = σ̄`. -/
  at_R : σ R = σBar
  /-- Absence of quiescent core: `σ(0) ≥ σ_Q` and `σ(r) > σ_Q` for `0 < r ≤ R`. -/
  at_zero_ge_sigmaQ : σQ ≤ σ 0
  gt_sigmaQ_Ioc : ∀ r ∈ Ioc 0 R, σQ < σ r
  /-- Proliferating elliptic equation `σ'' + (2 / r) σ' = f(σ)` on `(0, R)`. -/
  ode : ∀ r ∈ Ioo 0 R, radialLaplacian σ r = f (σ r)
  /-- Stationary volume balance `∫_0^R g(σ(r)) r² dr = 0`. -/
  volume_balance : (∫ r in (0 : ℝ)..R, g (σ r) * r ^ 2) = 0

/-- At any fixed time `t ≥ 0` with radius `R > 0`, `IsEllipticNutrientProfile f h σ₀ σQ σBar R w`
states that `w : ℝ → ℝ` is a classical radial `C¹` (and piecewise `C²` away from `{r | w r = σ_Q}`)
solution of the elliptic nutrient equation in `(1.1)` on `[0, R]`:
`(r² w'(r))' = r² (f(w(r)) H(w(r) - σ_Q) + h(w(r)) (1 - H(w(r) - σ_Q)))` via its integral flux
form `r² w'(r) = ∫_0^r s² twoPhaseConsumption f h σ_Q (w s) ds` for `0 < r ≤ R`, with `w'(0⁺) = 0`
and `w(R) = σ̄`. Across any interface where `w = σ_Q`, writing `(r² w')'` in integral form is
equivalent to piecewise classical `Δ_r w = f(w) H(w - σ_Q) + h(w) (1 - H(w - σ_Q))` with `C¹`
matching `w'(ρ - 0) = w'(ρ + 0)`. -/
structure IsEllipticNutrientProfile (f h : ℝ → ℝ) (σ₀ σQ σBar R : ℝ) (w : ℝ → ℝ) : Prop where
  /-- `C¹` regularity on `[0, R]`. -/
  contDiffOn_one : ContDiffOn ℝ 1 w (Icc 0 R)
  /-- Domain bound `σ₀ ≤ w(r)` on `[0, R]`. -/
  ge_sigma0 : ∀ r ∈ Icc 0 R, σ₀ ≤ w r
  /-- Symmetry boundary condition `w'(0⁺) = 0`. -/
  derivWithin_zero : HasDerivWithinAt w 0 (Icc 0 R) 0
  /-- Outer boundary condition `w(R) = σ̄`. -/
  at_R : w R = σBar
  /-- Radial divergence-form equation `r² w'(r) = ∫_0^r s² twoPhaseConsumption f h σ_Q (w s) ds`
  for all `r ∈ (0, R]`, which differentiates to `Δ_r w = twoPhaseConsumption f h σ_Q (w r)` on
  every open subinterval where `w ≠ σ_Q`. -/
  flux_eq : ∀ r ∈ Ioc 0 R,
    r ^ 2 * derivWithin w (Icc 0 R) r =
      ∫ s in (0 : ℝ)..r, s ^ 2 * twoPhaseConsumption f h σQ (w s)

/-- Global-in-time transient solution `(σ, R)` of the free boundary problem `(1.1)` on `t ≥ 0` with
initial radius `R₀`: `R : ℝ → ℝ` is continuous on `[0, +∞)`, differentiable on `(0, +∞)` with
`R(t) > 0` for all `t ≥ 0` and `R(0) = R₀`, for every `t > 0` the spatial profile `r ↦ σ r t`
solves the elliptic nutrient BVP of `(1.1)` on `[0, R(t)]` (and also at `t = 0`), and `R` satisfies
the free boundary evolution equation
`R(t)² R'(t) = ∫_{r ∈ (0, R(t)), σ(r,t) > σ_Q} g(σ(r,t)) r² dr`
`  - ∫_{r ∈ (0, R(t)), σ(r,t) ≤ σ_Q} ν r² dr`
for all `t > 0`. -/
structure IsTransientTumorSol (f h g : ℝ → ℝ) (σ₀ σQ σBar ν R₀ : ℝ)
    (σ : ℝ → ℝ → ℝ) (R : ℝ → ℝ) : Prop where
  /-- Positivity `R(t) > 0` for all `t ≥ 0`. -/
  R_pos : ∀ t ∈ Ici (0 : ℝ), 0 < R t
  /-- Continuity of `R` on `[0, +∞)`. -/
  continuousOn_R : ContinuousOn R (Ici 0)
  /-- Initial condition `R(0) = R₀`. -/
  R_zero : R 0 = R₀
  /-- Elliptic nutrient profile at every time `t ≥ 0`. -/
  nutrient_profile : ∀ t ∈ Ici (0 : ℝ),
    IsEllipticNutrientProfile f h σ₀ σQ σBar (R t) (fun r ↦ σ r t)
  /-- Volume evolution ODE `(1.1)_3` for `t > 0`. -/
  radius_ode : ∀ t ∈ Ioi (0 : ℝ),
    HasDerivAt R
      (((∫ r in {r ∈ Ioo 0 (R t) | σQ < σ r t}, g (σ r t) * r ^ 2) -
        (∫ r in {r ∈ Ioo 0 (R t) | σ r t ≤ σQ}, ν * r ^ 2)) / (R t) ^ 2) t

/-- Global-in-time transient solution of the necrotic tumor model `(4.1)`, which is `(1.1)` with
`h ≡ 0` and necrosis threshold `σ̂`. -/
abbrev IsNecroticTransientSol (f g : ℝ → ℝ) (σ₀ σHat σBar ν R₀ : ℝ)
    (σ : ℝ → ℝ → ℝ) (R : ℝ → ℝ) : Prop :=
  IsTransientTumorSol f (fun _ ↦ 0) g σ₀ σHat σBar ν R₀ σ R

/-- Stationary solution `(σ_nec, ρ_nec, R_nec)` with a necrotic core (`0 < ρ_nec < R_nec`) for the
necrotic tumor model `(4.1)`, i.e. `(2.1)` with `h ≡ 0` (so `σ_nec(r) = σ̂` on `[0, ρ_nec]` and
`σ_nec'(ρ_nec) = 0`). -/
abbrev IsNecroticStationarySol (f g : ℝ → ℝ) (σ₀ σHat σBar ν : ℝ)
    (σ : ℝ → ℝ) (ρ R : ℝ) : Prop :=
  IsTwoLayerStationarySol f (fun _ ↦ 0) g σ₀ σHat σBar ν σ ρ R

/-- Auxiliary shooting boundary value problem `(4.3)` on `[ρ, R]` with flux slope parameter
`K ≥ 0`: `ρ < R`, `σ ∈ C⁰([ρ, R]) ∩ C²((ρ, R])`, `σ ≥ σ₀`, `σ(ρ) = σ̂`, `σ'(ρ⁺) = K ρ`,
`σ(R) = σ̄`, and `σ''(r) + (2 / r) σ'(r) = f(σ(r))` for `ρ < r < R`. -/
structure IsAuxShootingSol (f : ℝ → ℝ) (σ₀ σHat σBar ρ K : ℝ)
    (σ : ℝ → ℝ) (R : ℝ) : Prop where
  /-- Outer radius exceeds inner radius: `ρ < R`. -/
  rho_lt_R : ρ < R
  /-- Continuity on `[ρ, R]`. -/
  continuousOn : ContinuousOn σ (Icc ρ R)
  /-- `C²` regularity on `(ρ, R]`. -/
  contDiffOn_Ioc : ContDiffOn ℝ 2 σ (Ioc ρ R)
  /-- Domain bound `σ₀ ≤ σ(r)` on `[ρ, R]`. -/
  ge_sigma0 : ∀ r ∈ Icc ρ R, σ₀ ≤ σ r
  /-- Inner value `σ(ρ) = σ̂`. -/
  at_rho : σ ρ = σHat
  /-- Inner slope `σ'(ρ⁺) = K ρ` within `[ρ, R]`. -/
  derivWithin_rho : HasDerivWithinAt σ (K * ρ) (Icc ρ R) ρ
  /-- Outer boundary condition `σ(R) = σ̄`. -/
  at_R : σ R = σBar
  /-- Proliferating radial ODE `σ''(r) + (2 / r) σ'(r) = f(σ(r))` on `(ρ, R)`. -/
  ode : ∀ r ∈ Ioo ρ R, radialLaplacian σ r = f (σ r)

/-- Uniform norm `‖h‖ = sup_{σ ∈ [σ₀, σ̂]} |h(σ)|` on `[σ₀, σ̂]` defined in `(4.2)`. -/
noncomputable def quiescentNorm (h : ℝ → ℝ) (σ₀ σHat : ℝ) : ℝ :=
  sSup ((fun s ↦ |h s|) '' Icc σ₀ σHat)

/-- Definitional unfolding of `quiescentNorm`. -/
theorem quiescentNorm_def (h : ℝ → ℝ) (σ₀ σHat : ℝ) :
    quiescentNorm h σ₀ σHat = sSup ((fun s ↦ |h s|) '' Icc σ₀ σHat) := rfl

/-- Under `(A1)` and `σ₀ ≤ σ̂`, the uniform norm `‖h‖` on `[σ₀, σ̂]` equals `h(σ̂)`. -/
theorem quiescentNorm_eq_at_right {f h : ℝ → ℝ} {σ₀ σHat : ℝ}
    (hA1 : ConditionA1 f h σ₀ σHat) (hle : σ₀ ≤ σHat) :
    quiescentNorm h σ₀ σHat = h σHat := by
  rw [quiescentNorm_def]
  have hne : ((fun s ↦ |h s|) '' Icc σ₀ σHat).Nonempty :=
    ⟨|h σHat|, σHat, right_mem_Icc.mpr hle, rfl⟩
  apply le_antisymm
  · refine csSup_le hne ?_
    rintro _ ⟨s, hs, rfl⟩
    dsimp only
    rw [abs_of_nonneg (hA1.h_nonneg hs.1)]
    exact hA1.strictMonoOn_h.monotoneOn hs.1 hle hs.2
  · have hmem : |h σHat| ∈ (fun s ↦ |h s|) '' Icc σ₀ σHat :=
      ⟨σHat, right_mem_Icc.mpr hle, rfl⟩
    have hbdd : BddAbove ((fun s ↦ |h s|) '' Icc σ₀ σHat) :=
      (isCompact_Icc.image_of_continuousOn
        ((hA1.contDiffOn_h.continuousOn.mono Icc_subset_Ici_self).abs)).bddAbove
    calc h σHat = |h σHat| := (abs_of_nonneg (hA1.h_nonneg hle)).symm
      _ ≤ sSup ((fun s ↦ |h s|) '' Icc σ₀ σHat) := le_csSup hbdd hmem

/-! ### 4. Radial Divergence Identity and 1D Radial Maximum/Comparison Lemmas -/

/-- Divergence-form derivative identity: if `u'` has derivative `u''(r)` at `r ≠ 0`, then
`s ↦ s² u'(s)` has derivative `r² (u''(r) + (2 / r) u'(r))` at `r`. -/
theorem hasDerivAt_sq_mul_deriv {u' : ℝ → ℝ} {r u'' : ℝ} (hr : r ≠ 0)
    (hu' : HasDerivAt u' u'' r) :
    HasDerivAt (fun s ↦ s ^ 2 * u' s) (r ^ 2 * (u'' + 2 / r * u' r)) r := by
  have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  convert hpow.mul hu' using 1
  field_simp [hr]
  ring

/-- Helper extracting `HasDerivAt (deriv u) (deriv (deriv u) r) r` from `ContDiffOn ℝ 2 u s` on an
open set `s` containing `r`. -/
theorem hasDerivAt_deriv_of_contDiffOn_isOpen {u : ℝ → ℝ} {s : Set ℝ} {r : ℝ}
    (hs : IsOpen s) (hu : ContDiffOn ℝ 2 u s) (hr : r ∈ s) :
    HasDerivAt (deriv u) (deriv (deriv u) r) r :=
  (((hu.deriv_of_isOpen hs (m := 1) (by norm_num)).differentiableOn
    one_ne_zero).differentiableAt (hs.mem_nhds hr)).hasDerivAt

/-- Helper extracting `HasDerivAt u (deriv u r) r` from `ContDiffOn ℝ 2 u s` on an open set `s`
containing `r`. -/
theorem hasDerivAt_of_contDiffOn_isOpen {u : ℝ → ℝ} {s : Set ℝ} {r : ℝ}
    (hs : IsOpen s) (hu : ContDiffOn ℝ 2 u s) (hr : r ∈ s) :
    HasDerivAt u (deriv u r) r :=
  ((hu.differentiableOn (by decide)).differentiableAt (hs.mem_nhds hr)).hasDerivAt

/-- For a `C²` function `u` on an open set `s` containing `r ≠ 0`, `x ↦ x² deriv u x` has
derivative `r² radialLaplacian u r` at `r`. -/
theorem hasDerivAt_sq_mul_deriv_of_contDiffOn {u : ℝ → ℝ} {s : Set ℝ} {r : ℝ}
    (hs : IsOpen s) (hr_mem : r ∈ s) (hr : r ≠ 0) (hu : ContDiffOn ℝ 2 u s) :
    HasDerivAt (fun x ↦ x ^ 2 * deriv u x) (r ^ 2 * radialLaplacian u r) r := by
  rw [radialLaplacian_def]
  exact hasDerivAt_sq_mul_deriv hr (hasDerivAt_deriv_of_contDiffOn_isOpen hs hu hr_mem)

/-- Private helper: at an interior local maximum `r₀ ∈ (a, b)` of `w ∈ C²((a, b))`, `w'(r₀) = 0`
and `w''(r₀) ≤ 0`. -/
private lemma deriv_eq_zero_and_deriv2_nonpos_of_isLocalMax_Ioo {w : ℝ → ℝ} {a b r₀ : ℝ}
    (hc2 : ContDiffOn ℝ 2 w (Ioo a b)) (hr₀ : r₀ ∈ Ioo a b) (hlmax : IsLocalMax w r₀) :
    deriv w r₀ = 0 ∧ deriv (deriv w) r₀ ≤ 0 := by
  have hmem_nhds : Ioo a b ∈ 𝓝 r₀ := isOpen_Ioo.mem_nhds hr₀
  have hd1 : HasDerivAt w (deriv w r₀) r₀ := hasDerivAt_of_contDiffOn_isOpen isOpen_Ioo hc2 hr₀
  have hd1_zero : deriv w r₀ = 0 := hlmax.hasDerivAt_eq_zero hd1
  refine ⟨hd1_zero, ?_⟩
  by_contra hd2_pos
  push Not at hd2_pos
  have hd2 : HasDerivAt (deriv w) (deriv (deriv w) r₀) r₀ :=
    hasDerivAt_deriv_of_contDiffOn_isOpen isOpen_Ioo hc2 hr₀
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff.mp
    ((Filter.eventually_of_mem hmem_nhds fun x hx ↦
      hasDerivAt_of_contDiffOn_isOpen isOpen_Ioo hc2 hx).and hlmax)
  obtain ⟨δ₂, hδ₂, hball₂⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp hd2.tendsto_slope_zero_right _ hd2_pos
  let δ := min δ₁ δ₂ / 2
  have hδ : 0 < δ := by positivity
  have hδ₁' : δ < δ₁ := by dsimp [δ]; linarith [min_le_left δ₁ δ₂]
  have hδ₂' : δ < δ₂ := by dsimp [δ]; linarith [min_le_right δ₁ δ₂]
  have hu_Icc : ∀ t ∈ Icc r₀ (r₀ + δ), HasDerivAt w (deriv w t) t := fun t ht ↦
    (hball₁ (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith [ht.2])).1
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope w (deriv w) (by linarith : r₀ < r₀ + δ)
    (fun t ht ↦ (hu_Icc t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hu_Icc t (Ioo_subset_Icc_self ht))
  have hcd : 0 < c - r₀ := sub_pos.mpr hc.1
  have hlt := hball₂ hcd (by rw [Real.dist_eq, sub_zero, abs_of_pos hcd]; linarith [hc.2])
  rw [Real.dist_eq, smul_eq_mul, add_sub_cancel, hd1_zero, sub_zero] at hlt
  have huc : 0 < deriv w c :=
    (mul_pos_iff_of_pos_left (inv_pos.mpr hcd)).mp (by linarith [(abs_lt.mp hlt).1])
  have hle : w (r₀ + δ) ≤ w r₀ :=
    (hball₁ (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]; exact hδ₁')).2
  linarith [div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (by linarith : 0 ≤ r₀ + δ - r₀)]

/-- **Interior extremum test on `[a, b]`**: if `w ∈ C⁰([a, b]) ∩ C²((a, b))`
satisfies `w(a) ≤ 0`, `w(b) ≤ 0`, and `radialLaplacian w r > 0` whenever `r ∈ (a, b)` and
`w(r) > 0`, then `w(r) ≤ 0` for all `r ∈ [a, b]`. -/
theorem radial_nonpos_on_Icc {w : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn w (Icc a b))
    (hc2 : ContDiffOn ℝ 2 w (Ioo a b))
    (hwa : w a ≤ 0) (hwb : w b ≤ 0)
    (hode : ∀ r ∈ Ioo a b, 0 < w r → 0 < radialLaplacian w r) :
    ∀ r ∈ Icc a b, w r ≤ 0 := by
  by_contra hnot
  push Not at hnot
  obtain ⟨r₁, hr₁, hwr₁⟩ := hnot
  obtain ⟨r₀, hr₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨r₁, hr₁⟩ hcont
  have hpos : 0 < w r₀ := lt_of_lt_of_le hwr₁ (hmax hr₁)
  have hr₀_gt : a < r₀ := lt_of_le_of_ne hr₀.1 fun h ↦ by linarith [h ▸ hpos]
  have hr₀_lt : r₀ < b := lt_of_le_of_ne hr₀.2 fun h ↦ by linarith [h ▸ hpos]
  have hmem_nhds : Ioo a b ∈ 𝓝 r₀ := isOpen_Ioo.mem_nhds ⟨hr₀_gt, hr₀_lt⟩
  have hlmax : IsLocalMax w r₀ := (hmax.of_subset Ioo_subset_Icc_self).isLocalMax hmem_nhds
  obtain ⟨hd1_zero, hd2_nonpos⟩ :=
    deriv_eq_zero_and_deriv2_nonpos_of_isLocalMax_Ioo hc2 ⟨hr₀_gt, hr₀_lt⟩ hlmax
  have hlap_nonpos : radialLaplacian w r₀ ≤ 0 := by
    rw [radialLaplacian_def, hd1_zero, mul_zero, add_zero]
    exact hd2_nonpos
  linarith [hode r₀ ⟨hr₀_gt, hr₀_lt⟩ hpos]

/-- **Weak radial maximum principle on `[0, ρ]`**: if `w ∈ C⁰([0, ρ]) ∩ C²((0, ρ))` satisfies
`w(ρ) ≤ 0`, `radialLaplacian w r ≥ 0` with `radialLaplacian w r > 0` whenever `r ∈ (0, ρ)` and
`w(r) > 0`, and either `w(0) ≤ 0` or `w'(0⁺) = 0` with `s ↦ s² deriv w s` strictly increasing near
`0` when `w(0) > 0` (encoded as `∃ ε > 0, ∀ r ∈ Ioo 0 (min ρ ε), 0 < deriv w r`), then `w(r) ≤ 0`
for all `r ∈ [0, ρ]`. -/
theorem radial_nonpos_on_Icc_zero {w : ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hcont : ContinuousOn w (Icc 0 ρ))
    (hc2 : ContDiffOn ℝ 2 w (Ioo 0 ρ))
    (hρ_le : w ρ ≤ 0)
    (hode_zero : w 0 > 0 → ∃ ε > 0, ∀ r ∈ Ioo 0 (min ρ ε), 0 < deriv w r)
    (hode : ∀ r ∈ Ioo 0 ρ, 0 < w r → 0 < radialLaplacian w r) :
    ∀ r ∈ Icc 0 ρ, w r ≤ 0 := by
  by_contra hnot
  push Not at hnot
  obtain ⟨r₁, hr₁, hwr₁⟩ := hnot
  obtain ⟨r₀, hr₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨r₁, hr₁⟩ hcont
  have hpos : 0 < w r₀ := lt_of_lt_of_le hwr₁ (hmax hr₁)
  have hr₀_lt : r₀ < ρ := lt_of_le_of_ne hr₀.2 fun h ↦ by linarith [h ▸ hpos]
  rcases eq_or_lt_of_le hr₀.1 with rfl | hr₀_pos
  · obtain ⟨ε, hε, hderiv_pos⟩ := hode_zero hpos
    set δ := min ρ ε / 2
    have hδ_pos : 0 < δ := by positivity
    have hδ_lt_min : δ < min ρ ε := half_lt_self (lt_min hρ hε)
    have hδ_le_ρ : δ ≤ ρ := hδ_lt_min.le.trans (min_le_left _ _)
    have hd_on : DifferentiableOn ℝ w (Ioo 0 δ) :=
      (hc2.mono (Ioo_subset_Ioo_right hδ_le_ρ)).differentiableOn (by decide)
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope w hδ_pos
      (hcont.mono (Icc_subset_Icc_right hδ_le_ρ)) hd_on
    have hc_pos : 0 < deriv w c := hderiv_pos c ⟨hc.1, lt_trans hc.2 hδ_lt_min⟩
    have hle : w δ ≤ w 0 := hmax ⟨hδ_pos.le, hδ_le_ρ⟩
    have hsl_nonpos : (w δ - w 0) / (δ - 0) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (by linarith)
    linarith
  · have hmem_nhds : Ioo 0 ρ ∈ 𝓝 r₀ := isOpen_Ioo.mem_nhds ⟨hr₀_pos, hr₀_lt⟩
    have hlmax : IsLocalMax w r₀ := (hmax.of_subset Ioo_subset_Icc_self).isLocalMax hmem_nhds
    obtain ⟨hd1_zero, hd2_nonpos⟩ :=
      deriv_eq_zero_and_deriv2_nonpos_of_isLocalMax_Ioo hc2 ⟨hr₀_pos, hr₀_lt⟩ hlmax
    have hlap_nonpos : radialLaplacian w r₀ ≤ 0 := by
      rw [radialLaplacian_def, hd1_zero, mul_zero, add_zero]
      exact hd2_nonpos
    linarith [hode r₀ ⟨hr₀_pos, hr₀_lt⟩ hpos]

/-! ### 5. Concrete Linear Prototype Rate Functions `(1.2)` and Non-Vacuity Instantiation -/

/-- Linear nutrient consumption function `s ↦ λ (s - σ₀)` generalizing `(1.2)` (`σ₀ = 0`:
`f(σ) = λ₁ σ`, `h(σ) = λ₂ σ`). -/
def linearConsumption (lam σ₀ s : ℝ) : ℝ :=
  lam * (s - σ₀)

theorem linearConsumption_def (lam σ₀ s : ℝ) :
    linearConsumption lam σ₀ s = lam * (s - σ₀) := rfl

@[simp, grind =]
theorem linearConsumption_apply (lam σ₀ s : ℝ) :
    linearConsumption lam σ₀ s = lam * (s - σ₀) := rfl

/-- Linear cell proliferation rate function `g(s) = μ (s - σ̃)` from `(1.2)`. -/
def linearProliferation (μ σTilde s : ℝ) : ℝ :=
  μ * (s - σTilde)

theorem linearProliferation_def (μ σTilde s : ℝ) :
    linearProliferation μ σTilde s = μ * (s - σTilde) := rfl

@[simp, grind =]
theorem linearProliferation_apply (μ σTilde s : ℝ) :
    linearProliferation μ σTilde s = μ * (s - σTilde) := rfl

private lemma hasDerivWithinAt_linearConsumption (lam σ₀ s : ℝ) :
    HasDerivWithinAt (linearConsumption lam σ₀) lam (Ici σ₀) s := by
  have h1 : HasDerivWithinAt (fun y : ℝ ↦ y - σ₀) 1 (Ici σ₀) s :=
    (hasDerivWithinAt_id s (Ici σ₀)).sub_const σ₀
  have h2 := h1.const_mul lam
  rw [mul_one] at h2
  exact h2

/-- The linear prototype consumption functions `f(s) = λ₁ (s - σ₀)` and `h(s) = λ₂ (s - σ₀)`
satisfy `ConditionA1` whenever `0 < λ₂ ≤ λ₁` and `σ₀ ≤ σ_Q`. -/
theorem conditionA1_linear {lam1 lam2 σ₀ σQ : ℝ}
    (hlam2 : 0 < lam2) (hlam12 : lam2 ≤ lam1) (hQ : σ₀ ≤ σQ) :
    ConditionA1 (linearConsumption lam1 σ₀) (linearConsumption lam2 σ₀) σ₀ σQ where
  contDiffOn_f := contDiff_const.mul (contDiff_id.sub contDiff_const) |>.contDiffOn
  contDiffOn_h := contDiff_const.mul (contDiff_id.sub contDiff_const) |>.contDiffOn
  strictMonoOn_f := fun _ _ _ _ hab ↦
    mul_lt_mul_of_pos_left (sub_lt_sub_right hab σ₀) (lt_of_lt_of_le hlam2 hlam12)
  strictMonoOn_h := fun _ _ _ _ hab ↦
    mul_lt_mul_of_pos_left (sub_lt_sub_right hab σ₀) hlam2
  bdd_deriv_f := ⟨lam1, le_of_lt (lt_of_lt_of_le hlam2 hlam12), fun s hs ↦ by
    rw [(hasDerivWithinAt_linearConsumption lam1 σ₀ s).derivWithin (uniqueDiffOn_Ici σ₀ s hs),
      abs_of_pos (lt_of_lt_of_le hlam2 hlam12)]⟩
  bdd_deriv_h := ⟨lam2, hlam2.le, fun s hs ↦ by
    rw [(hasDerivWithinAt_linearConsumption lam2 σ₀ s).derivWithin (uniqueDiffOn_Ici σ₀ s hs),
      abs_of_pos hlam2]⟩
  f_at_zero_level := by simp
  h_at_zero_level := by simp
  h_le_f_at_Q := mul_le_mul_of_nonneg_right hlam12 (sub_nonneg.mpr hQ)

/-- The linear proliferation rate `g(s) = μ (s - σ̃)` satisfies `ConditionA2` whenever `0 < μ`
and `σ₀ ≤ σ̃`. -/
theorem conditionA2_linear {μ σ₀ σTilde : ℝ} (hμ : 0 < μ) (ht : σ₀ ≤ σTilde) :
    ConditionA2 (linearProliferation μ σTilde) σ₀ σTilde where
  contDiffOn_g := contDiff_const.mul (contDiff_id.sub contDiff_const) |>.contDiffOn
  strictMonoOn_g := fun _ _ _ _ hab ↦ mul_lt_mul_of_pos_left (sub_lt_sub_right hab σTilde) hμ
  sigmaTilde_mem := ht
  g_eq_zero_iff := fun s _ ↦ by
    simp [linearProliferation, hμ.ne', sub_eq_zero]

/-- The linear prototype `(1.2)` satisfies `ConditionA3` whenever `0 ≤ σ₀ < σ_Q < σ̃`, `0 < ν`,
and `μ (σ̃ - σ_Q) ≤ ν`. -/
theorem conditionA3_linear {μ σ₀ σQ σTilde ν : ℝ}
    (h0 : 0 ≤ σ₀) (hQ : σ₀ < σQ) (ht : σQ < σTilde) (hν : 0 < ν)
    (hbal : μ * (σTilde - σQ) ≤ ν) :
    ConditionA3 (linearProliferation μ σTilde) σ₀ σQ σTilde ν where
  sigma0_nonneg := h0
  sigma0_lt_sigmaQ := hQ
  sigmaQ_lt_sigmaTilde := ht
  nu_pos := hν
  g_sigmaQ_add_nu_nonneg := by
    simp only [linearProliferation_apply]
    linarith

/-- Joint non-vacuity witness: concrete biological parameters `(σ₀, σ_Q, σ̃, ν) = (0, 1, 2, 2)` and
linear rate functions `f(s) = s`, `h(s) = (1/2) s`, `g(s) = s - 2` simultaneously satisfy
`ConditionA1`, `ConditionA2`, and `ConditionA3`. -/
theorem exists_linear_prototype_conditions :
    ConditionA1 (linearConsumption 1 0) (linearConsumption (1 / 2) 0) 0 1 ∧
      ConditionA2 (linearProliferation 1 2) 0 2 ∧
      ConditionA3 (linearProliferation 1 2) 0 1 2 2 :=
  ⟨conditionA1_linear (by norm_num) (by norm_num) (by norm_num),
    conditionA2_linear (by norm_num) (by norm_num),
    conditionA3_linear (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Papers.arxiv_2501_04212
