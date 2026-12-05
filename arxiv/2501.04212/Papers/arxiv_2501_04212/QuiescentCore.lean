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

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2501_04212.RadialVolterra

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Quiescent-Core Radial Elliptic Boundary Value Problem (Lemma 2.1)

This module constructs and analyzes the canonical quiescent-core radial nutrient profile
`V(r, ρ)` and interface slope functional `Φ(ρ)` for the boundary value problem `(2.3)` from
Junde Wu, Hao Xu, and Yuehong Zhuang, *Analysis of a nonlinear free boundary problem modeling the
radial growth of two-layer tumors* (`arXiv:2501.04212`), establishing Lemma 2.1 existence,
uniqueness, monotonicity in `r`, and strict convexity in `r`.

## Main declarations

- `Papers.arxiv_2501_04212.quiescentIVP`: even radial initial-value solution `W(r, a)` solving
  `W'' + (2 / r) W' = h(W)`, `W(0) = a`, `W'(0) = 0`.
- `Papers.arxiv_2501_04212.quiescentShootParam`: center shooting value `a(ρ) ∈ (σ₀, σ_Q)` with
  `W(ρ, a(ρ)) = σ_Q`.
- `Papers.arxiv_2501_04212.quiescentProfile`: canonical unique solution `V(r, ρ)` of `(2.3)`.
- `Papers.arxiv_2501_04212.quiescentFlux`: interface flux slope `Φ(ρ) = V_r(ρ, ρ)` (`Φ(0) = 0`).
- `Papers.arxiv_2501_04212.quiescentRhoDeriv`, `Papers.arxiv_2501_04212.quiescentFluxPsi`:
  `ρ`-derivative `V_ρ(r, ρ)` and variational integral `Ψ(ρ)`.
- `Papers.arxiv_2501_04212.lem2_1_existsUnique`,
  `Papers.arxiv_2501_04212.strictMonoOn_quiescentProfile_r`,
  `Papers.arxiv_2501_04212.deriv2_quiescentProfile_pos`,
  `Papers.arxiv_2501_04212.strictConvexOn_quiescentProfile`: Lemma 2.1 existence, uniqueness,
  and `(i)`–`(ii)` in `r`.

## Source correspondence

- `main.tex`, Section 2.
-/

@[expose] public section

open Filter MeasureTheory Real Set
open scoped Topology ContDiff Interval

namespace Papers.arxiv_2501_04212

/-! ### 1. Public Definitions and Unfolding API -/

/-- Picard iterate for the radial quiescent-core initial-value problem `W'' + (2 / r) W' = h(W)`
with `W(0) = a` and `W'(0) = 0`. -/
noncomputable def quiescentIVPIter (h : ℝ → ℝ) (σ₀ a : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => a
  | n + 1, r => a + ∫ τ in (0 : ℝ)..r,
      τ * ∫ u in (0 : ℝ)..1, u ^ 2 * h (max σ₀ (quiescentIVPIter h σ₀ a n (τ * u)))

@[simp]
theorem quiescentIVPIter_zero (h : ℝ → ℝ) (σ₀ a r : ℝ) :
    quiescentIVPIter h σ₀ a 0 r = a := rfl

theorem quiescentIVPIter_succ (h : ℝ → ℝ) (σ₀ a : ℝ) (n : ℕ) (r : ℝ) :
    quiescentIVPIter h σ₀ a (n + 1) r = a + ∫ τ in (0 : ℝ)..r,
      τ * ∫ u in (0 : ℝ)..1, u ^ 2 * h (max σ₀ (quiescentIVPIter h σ₀ a n (τ * u))) := rfl

/-- Even radial initial-value solution `W(r, a)` starting at `W(0, a) = a` with `W_r(0, a) = 0`,
constructed as the telescoping Picard limit on `|r|`. -/
noncomputable def quiescentIVP (h : ℝ → ℝ) (σ₀ a r : ℝ) : ℝ :=
  a + ∑' n : ℕ, (quiescentIVPIter h σ₀ a (n + 1) |r| - quiescentIVPIter h σ₀ a n |r|)

/-- Definitional unfolding of `quiescentIVP`. -/
theorem quiescentIVP_def (h : ℝ → ℝ) (σ₀ a r : ℝ) :
    quiescentIVP h σ₀ a r =
      a + ∑' n : ℕ, (quiescentIVPIter h σ₀ a (n + 1) |r| - quiescentIVPIter h σ₀ a n |r|) := rfl

/-- Center shooting value `a(ρ) ∈ (σ₀, σ_Q)` solving `quiescentIVP h σ₀ a ρ = σ_Q` for `ρ > 0`. -/
noncomputable def quiescentShootParam (h : ℝ → ℝ) (σ₀ σQ ρ : ℝ) : ℝ :=
  sInf {a ∈ Icc σ₀ σQ | σQ ≤ quiescentIVP h σ₀ a ρ}

/-- Definitional unfolding of `quiescentShootParam`. -/
theorem quiescentShootParam_def (h : ℝ → ℝ) (σ₀ σQ ρ : ℝ) :
    quiescentShootParam h σ₀ σQ ρ = sInf {a ∈ Icc σ₀ σQ | σQ ≤ quiescentIVP h σ₀ a ρ} := rfl

/-- Canonical solution `V(r, ρ)` of the quiescent-core radial boundary value problem for `ρ > 0`
(extended evenly in `r` to all of `ℝ`, and set to the constant `σ_Q` for `ρ ≤ 0`). -/
noncomputable def quiescentProfile (h : ℝ → ℝ) (σ₀ σQ ρ r : ℝ) : ℝ :=
  if 0 < ρ then quiescentIVP h σ₀ (quiescentShootParam h σ₀ σQ ρ) r else σQ

/-- Definitional unfolding of `quiescentProfile`. -/
theorem quiescentProfile_def (h : ℝ → ℝ) (σ₀ σQ ρ r : ℝ) :
    quiescentProfile h σ₀ σQ ρ r =
      if 0 < ρ then quiescentIVP h σ₀ (quiescentShootParam h σ₀ σQ ρ) r else σQ := rfl

/-- For `ρ ≤ 0`, `quiescentProfile` takes the default value `σ_Q`. -/
theorem quiescentProfile_of_nonpos {h : ℝ → ℝ} {σ₀ σQ ρ r : ℝ} (hρ : ρ ≤ 0) :
    quiescentProfile h σ₀ σQ ρ r = σQ :=
  ite_eq_right (not_lt.mpr hρ)

/-- Outer-interface flux functional `Φ(ρ) = V_r(ρ, ρ)` for `ρ > 0` and `Φ(ρ) = 0` for `ρ ≤ 0`. -/
noncomputable def quiescentFlux (h : ℝ → ℝ) (σ₀ σQ ρ : ℝ) : ℝ :=
  if 0 < ρ then deriv (quiescentProfile h σ₀ σQ ρ) ρ else 0

/-- Definitional unfolding of `quiescentFlux`. -/
theorem quiescentFlux_def (h : ℝ → ℝ) (σ₀ σQ ρ : ℝ) :
    quiescentFlux h σ₀ σQ ρ = if 0 < ρ then deriv (quiescentProfile h σ₀ σQ ρ) ρ else 0 := rfl

/-- At `ρ ≤ 0`, `quiescentFlux` vanishes. -/
theorem quiescentFlux_of_nonpos {h : ℝ → ℝ} {σ₀ σQ ρ : ℝ} (hρ : ρ ≤ 0) :
    quiescentFlux h σ₀ σQ ρ = 0 :=
  ite_eq_right (not_lt.mpr hρ)

/-- By continuity, `Φ(0) = 0`. -/
@[simp]
theorem quiescentFlux_zero (h : ℝ → ℝ) (σ₀ σQ : ℝ) :
    quiescentFlux h σ₀ σQ 0 = 0 :=
  quiescentFlux_of_nonpos le_rfl

/-- Derivative `∂V/∂ρ(r, ρ)` of the quiescent-core profile with respect to the core radius `ρ`. -/
noncomputable def quiescentRhoDeriv (h : ℝ → ℝ) (σ₀ σQ ρ r : ℝ) : ℝ :=
  deriv (fun τ ↦ quiescentProfile h σ₀ σQ τ r) ρ

/-- Definitional unfolding of `quiescentRhoDeriv`. -/
theorem quiescentRhoDeriv_def (h : ℝ → ℝ) (σ₀ σQ ρ r : ℝ) :
    quiescentRhoDeriv h σ₀ σQ ρ r = deriv (fun τ ↦ quiescentProfile h σ₀ σQ τ r) ρ := rfl

/-- Variational integral `Ψ(ρ) = (1 / ρ²) ∫₀^ρ s² h'(V(s, ρ)) V_ρ(s, ρ) ds` appearing in `Φ'(ρ)`.
-/
noncomputable def quiescentFluxPsi (h : ℝ → ℝ) (σ₀ σQ ρ : ℝ) : ℝ :=
  (1 / ρ ^ 2) * ∫ s in (0 : ℝ)..ρ,
    s ^ 2 * derivWithin h (Ici σ₀) (quiescentProfile h σ₀ σQ ρ s) *
      quiescentRhoDeriv h σ₀ σQ ρ s

/-- Definitional unfolding of `quiescentFluxPsi`. -/
theorem quiescentFluxPsi_def (h : ℝ → ℝ) (σ₀ σQ ρ : ℝ) :
    quiescentFluxPsi h σ₀ σQ ρ =
      (1 / ρ ^ 2) * ∫ s in (0 : ℝ)..ρ,
        s ^ 2 * derivWithin h (Ici σ₀) (quiescentProfile h σ₀ σQ ρ s) *
          quiescentRhoDeriv h σ₀ σQ ρ s := rfl

/-! ### 2. IVP Properties, `C²` Regularity, and Shooting -/

private lemma quiescentIVPIter_eq (h : ℝ → ℝ) (σ₀ a : ℝ) (n : ℕ) (r : ℝ) :
    quiescentIVPIter h σ₀ a n r = radialVolterraIter (fun _ y ↦ hExt h σ₀ y) a n r := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    simp only [quiescentIVPIter_succ, radialVolterraIter_succ]
    congr 1; refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    congr 1; refine intervalIntegral.integral_congr fun u _ ↦ ?_; rw [ih (τ * u), hExt_def]

private lemma quiescentIVP_eq_radialVolterra (h : ℝ → ℝ) (σ₀ a r : ℝ) :
    quiescentIVP h σ₀ a r = radialVolterra (fun _ y ↦ hExt h σ₀ y) a r := by
  rw [quiescentIVP_def, radialVolterra_def]; simp_rw [quiescentIVPIter_eq]

private lemma quiescentIVPIter_at_zero (h : ℝ → ℝ) (σ₀ a : ℝ) :
    ∀ n : ℕ, quiescentIVPIter h σ₀ a n 0 = a
  | 0 => rfl
  | _ + 1 => by simp [quiescentIVPIter_succ]

@[simp]
theorem quiescentIVP_zero (h : ℝ → ℝ) (σ₀ a : ℝ) : quiescentIVP h σ₀ a 0 = a := by
  simp [quiescentIVP_def, quiescentIVPIter_at_zero]

@[simp]
theorem quiescentIVP_neg (h : ℝ → ℝ) (σ₀ a r : ℝ) :
    quiescentIVP h σ₀ a (-r) = quiescentIVP h σ₀ a r := by
  simp [quiescentIVP_def, abs_neg]

theorem hExt_cont_prod {f h : ℝ → ℝ} {σ₀ σQ T : ℝ} (hA1 : ConditionA1 f h σ₀ σQ) :
    ContinuousOn (Function.uncurry (fun _ y ↦ hExt h σ₀ y)) (Icc 0 T ×ˢ univ) :=
  (hExt_continuous hA1).comp_continuousOn continuousOn_snd

theorem quiescentIVP_integral_eq_nonneg {f h : ℝ → ℝ} {σ₀ σQ a r : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hr : 0 ≤ r) :
    quiescentIVP h σ₀ a r = a + ∫ τ in (0 : ℝ)..r,
      τ * ∫ u in (0 : ℝ)..1, u ^ 2 * hExt h σ₀ (quiescentIVP h σ₀ a (τ * u)) := by
  obtain ⟨Mh, hMh0, _, hlip⟩ := hExt_lipschitz hA1
  simpa [quiescentIVP_eq_radialVolterra] using
    radialVolterra_integral_eq hr hMh0 (hExt_cont_prod hA1) (fun _ _ x y ↦ hlip x y)
      (a := a) r (right_mem_Icc.mpr hr)

theorem continuousOn_quiescentIVP {f h : ℝ → ℝ} {σ₀ σQ a T : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hT : 0 ≤ T) :
    ContinuousOn (quiescentIVP h σ₀ a) (Icc 0 T) := by
  obtain ⟨Mh, hMh0, _, hlip⟩ := hExt_lipschitz hA1
  exact (continuousOn_radialVolterra hT hMh0 (hExt_cont_prod hA1) (fun _ _ x y ↦ hlip x y)
    (a := a)).congr fun r _ ↦ quiescentIVP_eq_radialVolterra h σ₀ a r

theorem continuous_quiescentIVP_r {f h : ℝ → ℝ} {σ₀ σQ a : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) : Continuous (quiescentIVP h σ₀ a) := by
  rw [continuous_iff_continuousAt]; intro r
  have hc := continuousOn_quiescentIVP hA1 (a := a) (T := |r| + 1) (by positivity) |r|
    ⟨abs_nonneg r, by linarith⟩
  have hev : ∀ᶠ x in 𝓝 r, |x| ∈ Icc 0 (|r| + 1) := by
    filter_upwards [Metric.ball_mem_nhds r one_pos] with x hx
    rw [Metric.mem_ball, Real.dist_eq] at hx
    exact ⟨abs_nonneg x, by linarith [abs_sub_abs_le_abs_sub x r]⟩
  have hlim : ContinuousAt (fun x : ℝ ↦ quiescentIVP h σ₀ a |x|) r :=
    hc.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨continuous_abs.continuousAt, hev⟩)
  have heq : (fun x : ℝ ↦ quiescentIVP h σ₀ a |x|) = quiescentIVP h σ₀ a := by
    ext x; simp [quiescentIVP_def]
  rwa [heq] at hlim

private lemma quiescentIVP_integral_eq {f h : ℝ → ℝ} {σ₀ σQ a : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (r : ℝ) :
    quiescentIVP h σ₀ a r = a + ∫ τ in (0 : ℝ)..r,
      τ * ∫ u in (0 : ℝ)..1, u ^ 2 * hExt h σ₀ (quiescentIVP h σ₀ a (τ * u)) := by
  rcases le_total 0 r with hr | hr
  · exact quiescentIVP_integral_eq_nonneg hA1 hr
  · have hnn := quiescentIVP_integral_eq_nonneg hA1 (neg_nonneg.mpr hr) (a := a)
    rw [quiescentIVP_neg] at hnn; rw [hnn]; congr 1
    let g : ℝ → ℝ := fun τ ↦ τ * ∫ u in (0 : ℝ)..1, u ^ 2 * hExt h σ₀ (quiescentIVP h σ₀ a (τ * u))
    have hcomp := intervalIntegral.integral_comp_neg g (a := 0) (b := -r)
    simp only [neg_zero, neg_neg] at hcomp
    calc ∫ τ in (0 : ℝ)..-r, g τ = ∫ τ in (0 : ℝ)..-r, -g (-τ) :=
          intervalIntegral.integral_congr fun τ _ ↦ by
            dsimp [g]; simp_rw [neg_mul, quiescentIVP_neg]; ring
      _ = - ∫ τ in (0 : ℝ)..-r, g (-τ) := intervalIntegral.integral_neg
      _ = - ∫ τ in r..0, g τ := by rw [hcomp]
      _ = ∫ τ in (0 : ℝ)..r, g τ := (intervalIntegral.integral_symm r 0).symm

private lemma quiescentIVP_eq_of_integral_eq {f h : ℝ → ℝ} {σ₀ σQ a T : ℝ} {v : ℝ → ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hT : 0 ≤ T) (hv_cont : ContinuousOn v (Icc 0 T))
    (hv_eq : ∀ r ∈ Icc 0 T, v r = a + ∫ τ in (0 : ℝ)..r,
      τ * ∫ u in (0 : ℝ)..1, u ^ 2 * hExt h σ₀ (v (τ * u))) :
    ∀ r ∈ Icc 0 T, v r = quiescentIVP h σ₀ a r := by
  obtain ⟨Mh, hMh0, _, hlip⟩ := hExt_lipschitz hA1
  have hstab := radialVolterra_stability (G₁ := fun _ y ↦ hExt h σ₀ y)
    (G₂ := fun _ y ↦ hExt h σ₀ y) (v₁ := v) (v₂ := quiescentIVP h σ₀ a)
    (a₁ := a) (a₂ := a) (T := T) (M := Mh) (C₀ := 0) (ε := 0) hT hMh0 le_rfl le_rfl (by simp)
    (hExt_cont_prod hA1)
    ((hExt_continuous hA1).comp_continuousOn (continuousOn_quiescentIVP hA1 hT))
    hv_cont (continuousOn_quiescentIVP hA1 hT) (fun _ _ x y ↦ hlip x y) (fun _ _ ↦ by simp)
    hv_eq (fun r hr ↦ quiescentIVP_integral_eq_nonneg hA1 hr.1)
  intro r hr; have h0 := hstab r hr; simp only [add_zero, mul_zero, zero_mul] at h0
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)

theorem quiescentIVP_lipschitz_a {f h : ℝ → ℝ} {σ₀ σQ T : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 < C ∧ ∀ a₁ a₂ : ℝ, ∀ r ∈ Icc 0 T,
      |quiescentIVP h σ₀ a₁ r - quiescentIVP h σ₀ a₂ r| ≤ C * |a₁ - a₂| := by
  obtain ⟨Mh, hMh0, _, hlip⟩ := hExt_lipschitz hA1
  refine ⟨2 * Real.exp (2 * (Mh * T + 1) * T), by positivity, fun a₁ a₂ r hr ↦ ?_⟩
  have hstab := radialVolterra_stability (G₁ := fun _ y ↦ hExt h σ₀ y)
    (G₂ := fun _ y ↦ hExt h σ₀ y) (v₁ := quiescentIVP h σ₀ a₁) (v₂ := quiescentIVP h σ₀ a₂)
    (a₁ := a₁) (a₂ := a₂) (T := T) (M := Mh) (C₀ := |a₁ - a₂|) (ε := 0) hT hMh0
    (abs_nonneg _) le_rfl le_rfl (hExt_cont_prod hA1)
    ((hExt_continuous hA1).comp_continuousOn (continuousOn_quiescentIVP hA1 hT))
    (continuousOn_quiescentIVP hA1 hT) (continuousOn_quiescentIVP hA1 hT)
    (fun _ _ x y ↦ hlip x y) (fun _ _ ↦ by simp)
    (fun s hs ↦ quiescentIVP_integral_eq_nonneg hA1 hs.1)
    (fun s hs ↦ quiescentIVP_integral_eq_nonneg hA1 hs.1) r hr
  simp only [mul_zero, add_zero] at hstab
  have h1 : 2 * Real.exp (2 * (Mh * T + 1) * r) ≤ 2 * Real.exp (2 * (Mh * T + 1) * T) := by
    gcongr; exact hr.2
  exact hstab.trans ((by ring : 2 * |a₁ - a₂| * Real.exp (2 * (Mh * T + 1) * r) =
    2 * Real.exp (2 * (Mh * T + 1) * r) * |a₁ - a₂|).symm ▸
    mul_le_mul_of_nonneg_right h1 (abs_nonneg _))

theorem continuous_quiescentIVP_a {f h : ℝ → ℝ} {σ₀ σQ r : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) : Continuous (fun a ↦ quiescentIVP h σ₀ a r) := by
  obtain ⟨C, hC0, hC⟩ := quiescentIVP_lipschitz_a hA1 (abs_nonneg r)
  rw [Metric.continuous_iff]; intro a₀ ε hε
  refine ⟨ε / C, div_pos hε hC0, fun a ha ↦ ?_⟩
  have hle : |quiescentIVP h σ₀ a r - quiescentIVP h σ₀ a₀ r| ≤ C * |a - a₀| := by
    simpa [quiescentIVP_def] using hC a a₀ |r| (right_mem_Icc.mpr (abs_nonneg r))
  rw [Real.dist_eq] at ha ⊢
  exact hle.trans_lt ((mul_lt_mul_of_pos_left ha hC0).trans_eq (mul_div_cancel₀ _ hC0.ne'))

theorem quiescentIVP_monotone_r {f h : ℝ → ℝ} {σ₀ σQ a : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) : MonotoneOn (quiescentIVP h σ₀ a) (Ici 0) := by
  intro r₁ hr₁ r₂ hr₂ hr12
  rw [quiescentIVP_integral_eq_nonneg hA1 hr₁, quiescentIVP_integral_eq_nonneg hA1 hr₂]
  have hf_cont := continuousOn_radialVolterraKernel hr₂ (hExt_cont_prod hA1)
    (continuousOn_quiescentIVP hA1 hr₂ (a := a))
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hf_cont.mono (Icc_subset_Icc_right hr12) |>.intervalIntegrable_of_Icc (μ := volume) hr₁)
    (hf_cont.mono (Icc_subset_Icc_left hr₁) |>.intervalIntegrable_of_Icc (μ := volume) hr12)
  have hnn : 0 ≤ ∫ τ in r₁..r₂,
      τ * ∫ u in (0 : ℝ)..1, u ^ 2 * hExt h σ₀ (quiescentIVP h σ₀ a (τ * u)) :=
    intervalIntegral.integral_nonneg hr12 fun τ hτ ↦ mul_nonneg (hr₁.trans hτ.1)
      (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦
        mul_nonneg (sq_nonneg _) (hExt_nonneg hA1 _))
  linarith

theorem quiescentIVP_ge_init {f h : ℝ → ℝ} {σ₀ σQ a : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (r : ℝ) : a ≤ quiescentIVP h σ₀ a r := by
  calc a = quiescentIVP h σ₀ a 0 := (quiescentIVP_zero h σ₀ a).symm
    _ ≤ quiescentIVP h σ₀ a |r| :=
        quiescentIVP_monotone_r hA1 (mem_Ici.mpr le_rfl) (abs_nonneg r) (abs_nonneg r)
    _ = quiescentIVP h σ₀ a r := by simp [quiescentIVP_def]

private lemma quiescentIVP_at_sigma0 {f h : ℝ → ℝ} {σ₀ σQ : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (r : ℝ) : quiescentIVP h σ₀ σ₀ r = σ₀ := by
  have heq := quiescentIVP_eq_of_integral_eq hA1 (abs_nonneg r) continuousOn_const
    (a := σ₀) (v := fun _ ↦ σ₀) fun s _ ↦ by simp [hA1.h_at_zero_level]
  simpa [quiescentIVP_def] using (heq |r| (right_mem_Icc.mpr (abs_nonneg r))).symm

private lemma quiescentIVP_at_sigmaQ_gt {f h : ℝ → ℝ} {σ₀ σQ r : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) (hr : 0 < r) :
    σQ < quiescentIVP h σ₀ σQ r := by
  rw [quiescentIVP_integral_eq_nonneg hA1 hr.le]
  have hcont := continuousOn_radialVolterraKernel hr.le (hExt_cont_prod hA1)
    (continuousOn_quiescentIVP hA1 hr.le (a := σQ))
  have hc1 : ContinuousOn (fun u : ℝ ↦ u ^ 2 * h σQ) (Icc 0 1) := by fun_prop
  have hc_r : ContinuousOn (fun τ : ℝ ↦ τ * ((1 / 3 : ℝ) * h σQ)) (Icc 0 r) := by fun_prop
  have hmono := intervalIntegral.integral_mono_on hr.le
    (hc_r.intervalIntegrable_of_Icc (μ := volume) hr.le)
    (hcont.intervalIntegrable_of_Icc (μ := volume) hr.le) fun τ hτ ↦ by
      refine mul_le_mul_of_nonneg_left ?_ hτ.1
      rw [show (1 / 3 : ℝ) * h σQ = ∫ u in (0 : ℝ)..1, u ^ 2 * h σQ by
        rw [intervalIntegral.integral_mul_const, integral_pow]; ring]
      have hc2 := (continuousOn_id.pow 2).mul (continuousOn_unit_slice hτ le_rfl
        (hExt_cont_prod hA1) (continuousOn_quiescentIVP hA1 hr.le (a := σQ)))
      refine intervalIntegral.integral_mono_on zero_le_one
        (hc1.intervalIntegrable_of_Icc zero_le_one)
        (hc2.intervalIntegrable_of_Icc zero_le_one) fun u _ ↦
        mul_le_mul_of_nonneg_left ?_ (sq_nonneg u)
      have hge := quiescentIVP_ge_init hA1 (τ * u) (a := σQ)
      rw [hExt_eq_h (hQ.le.trans hge)]
      exact hA1.strictMonoOn_h.monotoneOn hQ.le (hQ.le.trans hge) hge
  have hint_lb : ∫ τ in (0 : ℝ)..r, τ * ((1 / 3 : ℝ) * h σQ) = r ^ 2 / 6 * h σQ := by
    rw [intervalIntegral.integral_mul_const, integral_id]; ring
  have hhQ : 0 < h σQ := hA1.h_pos hQ
  have hpos_val : 0 < r ^ 2 / 6 * h σQ := by positivity
  linarith

theorem quiescentIVP_strictMono_a {f h : ℝ → ℝ} {σ₀ σQ r : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hr : 0 ≤ r) :
    StrictMono (fun a ↦ quiescentIVP h σ₀ a r) := by
  intro a₁ a₂ ha; by_contra hnot; push Not at hnot
  let S : Set ℝ := Icc 0 r ∩ (fun s ↦ quiescentIVP h σ₀ a₂ s - quiescentIVP h σ₀ a₁ s) ⁻¹' Iic 0
  have hS_ne : S.Nonempty := ⟨r, right_mem_Icc.mpr hr, sub_nonpos.mpr hnot⟩
  have hS_closed : IsClosed S :=
    ((continuousOn_quiescentIVP hA1 hr).fun_sub
      (continuousOn_quiescentIVP hA1 hr)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1⟩
  let r₀ := sInf S
  have hr₀_mem : r₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have hr₀_le : quiescentIVP h σ₀ a₂ r₀ ≤ quiescentIVP h σ₀ a₁ r₀ := sub_nonpos.mp hr₀_mem.2
  have hr₀_pos : 0 < r₀ := lt_of_le_of_ne hr₀_mem.1.1 fun h0 ↦ by
    rw [← h0, quiescentIVP_zero, quiescentIVP_zero] at hr₀_le; linarith
  have hlt_before : ∀ s ∈ Ico 0 r₀, quiescentIVP h σ₀ a₁ s < quiescentIVP h σ₀ a₂ s :=
    fun s hs ↦ by
      by_contra hge; push Not at hge
      exact (csInf_le hS_bdd ⟨⟨hs.1, hs.2.le.trans hr₀_mem.1.2⟩, sub_nonpos.mpr hge⟩).not_gt hs.2
  have hr₀_eq : quiescentIVP h σ₀ a₁ r₀ ≤ quiescentIVP h σ₀ a₂ r₀ := by
    have hc : Continuous (fun s ↦ quiescentIVP h σ₀ a₂ s - quiescentIVP h σ₀ a₁ s) :=
      (continuous_quiescentIVP_r hA1).sub (continuous_quiescentIVP_r hA1)
    have hmem : 0 ≤ quiescentIVP h σ₀ a₂ r₀ - quiescentIVP h σ₀ a₁ r₀ :=
      isClosed_Ici.mem_of_tendsto (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (mem_of_superset (Ioo_mem_nhdsLT hr₀_pos) fun s hs ↦
          sub_nonneg.mpr (hlt_before s ⟨hs.1.le, hs.2⟩).le)
    linarith
  have hcont1 := continuousOn_radialVolterraKernel hr₀_pos.le (hExt_cont_prod hA1)
    (continuousOn_quiescentIVP hA1 hr₀_pos.le (a := a₁))
  have hcont2 := continuousOn_radialVolterraKernel hr₀_pos.le (hExt_cont_prod hA1)
    (continuousOn_quiescentIVP hA1 hr₀_pos.le (a := a₂))
  have hint_le :
      ∫ τ in (0 : ℝ)..r₀,
        τ * ∫ u in (0 : ℝ)..1,
          u ^ 2 * hExt h σ₀ (quiescentIVP h σ₀ a₁ (τ * u)) ≤
      ∫ τ in (0 : ℝ)..r₀,
        τ * ∫ u in (0 : ℝ)..1,
          u ^ 2 * hExt h σ₀ (quiescentIVP h σ₀ a₂ (τ * u)) := by
    refine intervalIntegral.integral_mono_on hr₀_pos.le
      (hcont1.intervalIntegrable_of_Icc hr₀_pos.le)
      (hcont2.intervalIntegrable_of_Icc hr₀_pos.le) fun τ hτ ↦ mul_le_mul_of_nonneg_left ?_ hτ.1
    have hu1 := (continuousOn_id.pow 2).mul (continuousOn_unit_slice hτ le_rfl (hExt_cont_prod hA1)
      (continuousOn_quiescentIVP hA1 hr₀_pos.le (a := a₁)))
    have hu2 := (continuousOn_id.pow 2).mul (continuousOn_unit_slice hτ le_rfl (hExt_cont_prod hA1)
      (continuousOn_quiescentIVP hA1 hr₀_pos.le (a := a₂)))
    refine intervalIntegral.integral_mono_on zero_le_one (hu1.intervalIntegrable_of_Icc zero_le_one)
      (hu2.intervalIntegrable_of_Icc zero_le_one) fun u hu ↦
        mul_le_mul_of_nonneg_left (hExt_monotone hA1 ?_) (sq_nonneg u)
    rcases eq_or_lt_of_le ((mul_le_of_le_one_right hτ.1 hu.2).trans hτ.2) with h_eq | h_lt
    · rw [h_eq]; exact hr₀_eq
    · exact (hlt_before (τ * u) ⟨mul_nonneg hτ.1 hu.1, h_lt⟩).le
  have h1 := quiescentIVP_integral_eq_nonneg hA1 hr₀_pos.le (a := a₁)
  have h2 := quiescentIVP_integral_eq_nonneg hA1 hr₀_pos.le (a := a₂)
  linarith

private lemma quiescentIVP_hasDerivAt_r {f h : ℝ → ℝ} {σ₀ σQ a : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (r : ℝ) :
    HasDerivAt (quiescentIVP h σ₀ a)
      (r * ∫ u in (0 : ℝ)..1, u ^ 2 * hExt h σ₀ (quiescentIVP h σ₀ a (r * u))) r := by
  let g : ℝ → ℝ := fun τ ↦ τ * ∫ u in (0 : ℝ)..1, u ^ 2 * hExt h σ₀ (quiescentIVP h σ₀ a (τ * u))
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]; intro τ₀
    have hc : ContinuousOn g (Icc (-|τ₀| - 1) (|τ₀| + 1)) :=
      continuousOn_id.mul (continuousOn_integral_unit ((continuousOn_snd.pow 2).mul
        ((hExt_continuous hA1).comp ((continuous_quiescentIVP_r hA1).comp
          continuous_mul)).continuousOn) isCompact_Icc)
    exact (hc τ₀ ⟨by linarith [neg_abs_le τ₀], by linarith [le_abs_self τ₀]⟩).continuousAt
      (Icc_mem_nhds (by linarith [neg_abs_le τ₀]) (by linarith [le_abs_self τ₀]))
  exact ((intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 r)
    hg_cont.stronglyMeasurable.stronglyMeasurableAtFilter hg_cont.continuousAt).const_add
    a).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ quiescentIVP_integral_eq hA1 x)

theorem quiescentIVP_contDiff_two {f h : ℝ → ℝ} {σ₀ σQ a : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (ha : σ₀ < a) :
    ContDiff ℝ 2 (quiescentIVP h σ₀ a) := by
  have hc1 : ContDiff ℝ 1 (quiescentIVP h σ₀ a) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun r ↦ (quiescentIVP_hasDerivAt_r hA1 r).differentiableAt, ?_⟩
    have hder : deriv (quiescentIVP h σ₀ a) = fun r ↦
        r * ∫ u in (0 : ℝ)..1, u ^ 2 * hExt h σ₀ (quiescentIVP h σ₀ a (r * u)) :=
      funext fun r ↦ (quiescentIVP_hasDerivAt_r hA1 r).deriv
    rw [hder]; refine continuous_id.mul ?_; rw [continuous_iff_continuousAt]; intro τ₀
    let K : ℝ → ℝ → ℝ := fun τ u ↦ u ^ 2 * hExt h σ₀ (quiescentIVP h σ₀ a (τ * u))
    have hc := continuousOn_integral_unit (F := K) (s := Icc (-|τ₀| - 1) (|τ₀| + 1))
      ((continuous_snd.pow 2).mul ((hExt_continuous hA1).comp
        ((continuous_quiescentIVP_r hA1).comp continuous_mul))).continuousOn isCompact_Icc
    exact (hc τ₀ ⟨by linarith [neg_abs_le τ₀], by linarith [le_abs_self τ₀]⟩).continuousAt
      (Icc_mem_nhds (by linarith [neg_abs_le τ₀]) (by linarith [le_abs_self τ₀]))
  let F : ℝ → ℝ → ℝ := fun τ u ↦ u ^ 2 * h (quiescentIVP h σ₀ a (τ * u))
  have hder_eq : deriv (quiescentIVP h σ₀ a) = fun r ↦ r * ∫ u in (0 : ℝ)..1, F r u := by
    ext r; rw [(quiescentIVP_hasDerivAt_r hA1 r).deriv]; congr 1
    exact intervalIntegral.integral_congr fun u _ ↦ by
      rw [hExt_eq_h (ha.le.trans (quiescentIVP_ge_init hA1 _))]
  have h_int_c1 : ContDiff ℝ 1 (fun r ↦ ∫ u in (0 : ℝ)..1, F r u) := by
    rw [← contDiffOn_univ]
    exact ContDiffOn.parametric_intervalIntegral isOpen_univ
      ((contDiff_snd.pow 2).contDiffOn.mul ((hA1.contDiffOn_h.mono Ioi_subset_Ici_self).comp
        ((hc1.comp (contDiff_fst.mul contDiff_snd)).contDiffOn)
        fun p _ ↦ lt_of_lt_of_le ha (quiescentIVP_ge_init hA1 _)))
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  exact ⟨hc1.differentiable one_ne_zero, fun h ↦ by simp at h,
    by rw [hder_eq]; exact contDiff_id.mul h_int_c1⟩

private lemma quiescentIVP_deriv_sq_eq {f h : ℝ → ℝ} {σ₀ σQ a r : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (ha : σ₀ < a) (hr : r ≠ 0) :
    deriv (quiescentIVP h σ₀ a) r =
      (1 / r ^ 2) * ∫ s in (0 : ℝ)..r, s ^ 2 * h (quiescentIVP h σ₀ a s) := by
  rw [(quiescentIVP_hasDerivAt_r hA1 r).deriv]
  have heq : ∫ u in (0 : ℝ)..1, u ^ 2 * hExt h σ₀ (quiescentIVP h σ₀ a (r * u)) =
      ∫ u in (0 : ℝ)..1, u ^ 2 * h (quiescentIVP h σ₀ a (r * u)) :=
    intervalIntegral.integral_congr fun u _ ↦ by
      rw [hExt_eq_h (ha.le.trans (quiescentIVP_ge_init hA1 _))]
  rw [heq]; exact r_mul_integral_unit_sq (fun s ↦ h (quiescentIVP h σ₀ a s)) hr

private lemma quiescentIVP_ode {f h : ℝ → ℝ} {σ₀ σQ a r : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (ha : σ₀ < a) (hr : r ≠ 0) :
    radialLaplacian (quiescentIVP h σ₀ a) r = h (quiescentIVP h σ₀ a r) := by
  have hc2 := quiescentIVP_contDiff_two hA1 ha
  have hsq_deriv := hasDerivAt_sq_mul_deriv hr (hc2.differentiable_deriv_two r).hasDerivAt
  have hcont : Continuous (fun s ↦ s ^ 2 * h (quiescentIVP h σ₀ a s)) :=
    (continuous_id.pow 2).mul (hA1.contDiffOn_h.continuousOn.comp_continuous
      (continuous_quiescentIVP_r hA1) fun s ↦ ha.le.trans (quiescentIVP_ge_init hA1 s))
  have hftc := intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 r)
    hcont.stronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt
  have heq : (fun s ↦ ∫ x in (0 : ℝ)..s, x ^ 2 * h (quiescentIVP h σ₀ a x)) =ᶠ[𝓝 r]
      fun s ↦ s ^ 2 * deriv (quiescentIVP h σ₀ a) s := by
    filter_upwards [isOpen_ne.mem_nhds hr] with x hx
    rw [quiescentIVP_deriv_sq_eq hA1 ha hx]; field_simp [hx]
  exact mul_left_cancel₀ (pow_ne_zero 2 hr)
    (HasDerivAt.unique (hsq_deriv.congr_of_eventuallyEq heq) hftc)

private lemma quiescentIVP_deriv2_pos {f h : ℝ → ℝ} {σ₀ σQ a r : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (ha : σ₀ < a) (hr : 0 ≤ r) :
    0 < deriv (deriv (quiescentIVP h σ₀ a)) r := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · let F : ℝ → ℝ := fun τ ↦ ∫ u in (0 : ℝ)..1, u ^ 2 * hExt h σ₀ (quiescentIVP h σ₀ a (τ * u))
    have hF_cont : ContinuousAt F 0 := by
      let K : ℝ → ℝ → ℝ := fun τ u ↦ u ^ 2 * hExt h σ₀ (quiescentIVP h σ₀ a (τ * u))
      have hc := continuousOn_integral_unit (F := K) (s := Icc (-1) 1)
        ((continuous_snd.pow 2).mul ((hExt_continuous hA1).comp
          ((continuous_quiescentIVP_r hA1).comp continuous_mul))).continuousOn isCompact_Icc
      exact (hc 0 ⟨by norm_num, by norm_num⟩).continuousAt
        (Icc_mem_nhds (by norm_num) (by norm_num))
    have hd0 : HasDerivAt (fun τ ↦ τ * F τ) (F 0) 0 := by
      rw [hasDerivAt_iff_tendsto_slope]
      refine (hF_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with τ hτ
      have hne : τ ≠ 0 := hτ
      rw [slope_def_field]; field_simp [hne]; simp
    have heq : (fun τ ↦ τ * F τ) = deriv (quiescentIVP h σ₀ a) :=
      funext fun τ ↦ ((quiescentIVP_hasDerivAt_r hA1 τ).deriv).symm
    rw [← heq, hd0.deriv]
    dsimp [F]; simp only [zero_mul, quiescentIVP_zero, hExt_eq_h ha.le]
    rw [intervalIntegral.integral_mul_const, integral_pow]; norm_num; exact hA1.h_pos ha
  · have hode := quiescentIVP_ode hA1 ha hr_pos.ne'
    have hder := quiescentIVP_deriv_sq_eq hA1 ha hr_pos.ne'
    have hcont : ContinuousOn (fun s ↦ s ^ 2 * h (quiescentIVP h σ₀ a s)) (Icc 0 r) :=
      (continuous_id.pow 2).continuousOn.mul (hA1.contDiffOn_h.continuousOn.comp
        (continuousOn_quiescentIVP hA1 hr_pos.le)
        fun s _ ↦ ha.le.trans (quiescentIVP_ge_init hA1 s))
    have hc_rhs : ContinuousOn (fun s : ℝ ↦ s ^ 2 * h (quiescentIVP h σ₀ a r)) (Icc 0 r) :=
      (continuous_id.pow 2).continuousOn.mul continuousOn_const
    have hint_le : ∫ s in (0 : ℝ)..r, s ^ 2 * h (quiescentIVP h σ₀ a s) ≤
        r ^ 3 / 3 * h (quiescentIVP h σ₀ a r) :=
      (intervalIntegral.integral_mono_on hr_pos.le (hcont.intervalIntegrable_of_Icc hr_pos.le)
        (hc_rhs.intervalIntegrable_of_Icc hr_pos.le) fun s hs ↦ mul_le_mul_of_nonneg_left
          (hA1.strictMonoOn_h.monotoneOn (ha.le.trans (quiescentIVP_ge_init hA1 s))
            (ha.le.trans (quiescentIVP_ge_init hA1 r))
            (quiescentIVP_monotone_r hA1 hs.1 hr_pos.le hs.2)) (sq_nonneg s)).trans_eq
        (by rw [intervalIntegral.integral_mul_const, integral_pow]; ring)
    have h2r_le : 2 / r * deriv (quiescentIVP h σ₀ a) r ≤
        2 / 3 * h (quiescentIVP h σ₀ a r) := by
      rw [hder]
      have h1 : 2 / r * (1 / r ^ 2 * ∫ s in (0 : ℝ)..r, s ^ 2 * h (quiescentIVP h σ₀ a s)) ≤
          2 / r * (1 / r ^ 2 * (r ^ 3 / 3 * h (quiescentIVP h σ₀ a r))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint_le (by positivity))
          (by positivity)
      refine h1.trans_eq ?_; field_simp [hr_pos.ne']
    have hhW : 0 < h (quiescentIVP h σ₀ a r) :=
      hA1.h_pos (lt_of_lt_of_le ha (quiescentIVP_ge_init hA1 r))
    rw [radialLaplacian_def] at hode; linarith

theorem quiescentShootParam_spec {f h : ℝ → ℝ} {σ₀ σQ ρ : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) (hρ : 0 < ρ) :
    let a := quiescentShootParam h σ₀ σQ ρ
    a ∈ Ioo σ₀ σQ ∧ quiescentIVP h σ₀ a ρ = σQ := by
  let S : Set ℝ := {a ∈ Icc σ₀ σQ | σQ ≤ quiescentIVP h σ₀ a ρ}
  have hS_ne : S.Nonempty := ⟨σQ, right_mem_Icc.mpr hQ.le, (quiescentIVP_at_sigmaQ_gt hA1 hQ hρ).le⟩
  have hS_bdd : BddBelow S := ⟨σ₀, fun _ hx ↦ hx.1.1⟩
  have hS_closed : IsClosed S :=
    isClosed_Icc.inter (isClosed_Ici.preimage (continuous_quiescentIVP_a hA1))
  let a := sInf S; have ha_mem : a ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have ha_eq : quiescentIVP h σ₀ a ρ = σQ := by
    refine le_antisymm ?_ ha_mem.2; by_contra hlt; push Not at hlt
    have ha_gt : σ₀ < a := lt_of_le_of_ne ha_mem.1.1 fun h0 ↦ by
      rw [← h0, quiescentIVP_at_sigma0 hA1] at hlt; linarith
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (continuous_quiescentIVP_a hA1).continuousAt
      (quiescentIVP h σ₀ a ρ - σQ) (by linarith)
    let a' := max σ₀ (a - min (δ / 2) ((a - σ₀) / 2))
    have ha'_lt : a' < a := by
      simp only [a', max_lt_iff]
      exact ⟨ha_gt, by linarith [lt_min (half_pos hδ) (half_pos (sub_pos.mpr ha_gt))]⟩
    have ha'_dist : dist a' a < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ha'_lt)]
      linarith [le_max_right σ₀ (a - min (δ / 2) ((a - σ₀) / 2)),
        min_le_left (δ / 2) ((a - σ₀) / 2)]
    have hlt_a' := hball ha'_dist; rw [Real.dist_eq] at hlt_a'
    exact (csInf_le hS_bdd ⟨⟨le_max_left _ _, ha'_lt.le.trans ha_mem.1.2⟩,
      by linarith [(abs_lt.mp hlt_a').1]⟩).not_gt ha'_lt
  have ha_gt : σ₀ < a := lt_of_le_of_ne ha_mem.1.1 fun h0 ↦ by
    rw [← h0, quiescentIVP_at_sigma0 hA1] at ha_eq; linarith
  have ha_lt : a < σQ := lt_of_le_of_ne ha_mem.1.2 fun h1 ↦ by
    have := quiescentIVP_at_sigmaQ_gt hA1 hQ hρ; rw [← h1, ha_eq] at this; linarith
  exact ⟨⟨ha_gt, ha_lt⟩, ha_eq⟩

private lemma eq_quiescentShootParam_of_eq {f h : ℝ → ℝ} {σ₀ σQ ρ a : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) (hρ : 0 < ρ)
    (ha : quiescentIVP h σ₀ a ρ = σQ) :
    a = quiescentShootParam h σ₀ σQ ρ :=
  (quiescentIVP_strictMono_a hA1 hρ.le).injective
    (ha.trans (quiescentShootParam_spec hA1 hQ hρ).2.symm)

/-! ### 3. Lemma 2.1 Existence, Uniqueness, and Properties (i)–(ii) in `r` -/

theorem quiescentProfile_eq_ivp {h : ℝ → ℝ} {σ₀ σQ ρ : ℝ} (hρ : 0 < ρ) :
    quiescentProfile h σ₀ σQ ρ = quiescentIVP h σ₀ (quiescentShootParam h σ₀ σQ ρ) := by
  ext r; simp [quiescentProfile_def, hρ]

/-- Under `(A1)` and `σ₀ < σ_Q`, `quiescentProfile h σ₀ σQ ρ` is `C²` on all of `ℝ` (even in `r`)
for any `ρ > 0`. -/
theorem contDiff_two_quiescentProfile {f h : ℝ → ℝ} {σ₀ σQ ρ : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) (hρ : 0 < ρ) :
    ContDiff ℝ 2 (quiescentProfile h σ₀ σQ ρ) := by
  rw [quiescentProfile_eq_ivp hρ]
  exact quiescentIVP_contDiff_two hA1 (quiescentShootParam_spec hA1 hQ hρ).1.1

/-- Under `(A1)` and `σ₀ < σ_Q`, `quiescentProfile h σ₀ σQ ρ` is `C²` on `[0, ρ]` for `ρ > 0`. -/
theorem contDiffOn_two_quiescentProfile {f h : ℝ → ℝ} {σ₀ σQ ρ : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) (hρ : 0 < ρ) :
    ContDiffOn ℝ 2 (quiescentProfile h σ₀ σQ ρ) (Icc 0 ρ) :=
  (contDiff_two_quiescentProfile hA1 hQ hρ).contDiffOn

/-- Under `(A1)` and `σ₀ < σ_Q`, `quiescentProfile h σ₀ σQ ρ` satisfies the strict lower bound
`σ₀ < V(r, ρ)` for all `r ∈ [0, ρ]`. -/
theorem quiescentProfile_gt_sigma0 {f h : ℝ → ℝ} {σ₀ σQ ρ : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) (hρ : 0 < ρ) :
    ∀ r ∈ Icc 0 ρ, σ₀ < quiescentProfile h σ₀ σQ ρ r := fun r _ ↦ by
  rw [quiescentProfile_def, ite_eq_left hρ]
  exact lt_of_lt_of_le (quiescentShootParam_spec hA1 hQ hρ).1.1 (quiescentIVP_ge_init hA1 r)

/-- Outer boundary condition `V(ρ, ρ) = σ_Q` for `ρ > 0`. -/
theorem quiescentProfile_at_rho {f h : ℝ → ℝ} {σ₀ σQ ρ : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) (hρ : 0 < ρ) :
    quiescentProfile h σ₀ σQ ρ ρ = σQ := by
  rw [quiescentProfile_def, ite_eq_left hρ]; exact (quiescentShootParam_spec hA1 hQ hρ).2

/-- Symmetry condition `V_r(0, ρ) = 0` for `ρ > 0`. -/
theorem deriv_quiescentProfile_zero {f h : ℝ → ℝ} {σ₀ σQ ρ : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hρ : 0 < ρ) :
    deriv (quiescentProfile h σ₀ σQ ρ) 0 = 0 := by
  rw [quiescentProfile_eq_ivp hρ, (quiescentIVP_hasDerivAt_r hA1 0).deriv, zero_mul]

/-- Integral representation `(2.4)` of the radial derivative:
`V_r(r, ρ) = (1 / r²) ∫₀^r s² h(V(s, ρ)) ds` for `r ∈ (0, ρ]`. -/
theorem deriv_quiescentProfile_eq_integral {f h : ℝ → ℝ} {σ₀ σQ ρ : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) (hρ : 0 < ρ) :
    ∀ r ∈ Ioc 0 ρ, deriv (quiescentProfile h σ₀ σQ ρ) r =
      (1 / r ^ 2) * ∫ s in (0 : ℝ)..r, s ^ 2 * h (quiescentProfile h σ₀ σQ ρ s) := by
  intro r hr; rw [quiescentProfile_eq_ivp hρ]
  exact quiescentIVP_deriv_sq_eq hA1 (quiescentShootParam_spec hA1 hQ hρ).1.1 hr.1.ne'

/-- Positivity of the radial derivative `V_r(r, ρ) > 0` for `r ∈ (0, ρ]`. -/
theorem deriv_quiescentProfile_pos {f h : ℝ → ℝ} {σ₀ σQ ρ : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) (hρ : 0 < ρ) :
    ∀ r ∈ Ioc 0 ρ, 0 < deriv (quiescentProfile h σ₀ σQ ρ) r := by
  intro r hr; rw [deriv_quiescentProfile_eq_integral hA1 hQ hρ r hr]
  refine mul_pos (div_pos one_pos (sq_pos_of_pos hr.1)) ?_
  have hcont : ContinuousOn (fun s ↦ s ^ 2 * h (quiescentProfile h σ₀ σQ ρ s)) (Icc 0 r) :=
    (continuousOn_id.pow 2).mul (hA1.contDiffOn_h.continuousOn.comp
      ((contDiffOn_two_quiescentProfile hA1 hQ hρ).continuousOn.mono (Icc_subset_Icc_right hr.2))
      fun s hs ↦ (quiescentProfile_gt_sigma0 hA1 hQ hρ s ⟨hs.1, hs.2.trans hr.2⟩).le)
  exact intervalIntegral.integral_pos hr.1 hcont
    (fun s hs ↦ mul_nonneg (sq_nonneg s)
      (hA1.h_nonneg (quiescentProfile_gt_sigma0 hA1 hQ hρ s ⟨hs.1.le, hs.2.trans hr.2⟩).le))
    ⟨r / 2, ⟨(half_pos hr.1).le, half_le_self hr.1.le⟩, mul_pos (sq_pos_of_pos (half_pos hr.1))
      (hA1.h_pos (quiescentProfile_gt_sigma0 hA1 hQ hρ _
        ⟨(half_pos hr.1).le, (half_le_self hr.1.le).trans hr.2⟩))⟩

/-- Under `(A1)` and `σ₀ < σ_Q`, `V(·, ρ)` is strictly increasing on `[0, ρ]`. -/
theorem strictMonoOn_quiescentProfile_r {f h : ℝ → ℝ} {σ₀ σQ ρ : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) (hρ : 0 < ρ) :
    StrictMonoOn (quiescentProfile h σ₀ σQ ρ) (Icc 0 ρ) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 ρ)
    (contDiffOn_two_quiescentProfile hA1 hQ hρ).continuousOn fun r hr ↦ ?_
  rw [interior_Icc] at hr; exact deriv_quiescentProfile_pos hA1 hQ hρ r (Ioo_subset_Ioc_self hr)

/-- Strict upper bound `V(r, ρ) < σ_Q` for `r ∈ [0, ρ)`. -/
theorem quiescentProfile_lt_sigmaQ {f h : ℝ → ℝ} {σ₀ σQ ρ : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) (hρ : 0 < ρ) :
    ∀ r ∈ Ico 0 ρ, quiescentProfile h σ₀ σQ ρ r < σQ := fun _ hr ↦
  (strictMonoOn_quiescentProfile_r hA1 hQ hρ ⟨hr.1, hr.2.le⟩
    (right_mem_Icc.mpr hρ.le) hr.2).trans_eq (quiescentProfile_at_rho hA1 hQ hρ)

/-- Upper bound `V(r, ρ) ≤ σ_Q` for `r ∈ [0, ρ]`. -/
theorem quiescentProfile_le_sigmaQ {f h : ℝ → ℝ} {σ₀ σQ ρ : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) (hρ : 0 < ρ) :
    ∀ r ∈ Icc 0 ρ, quiescentProfile h σ₀ σQ ρ r ≤ σQ := fun _ hr ↦
  ((strictMonoOn_quiescentProfile_r hA1 hQ hρ).monotoneOn hr
    (right_mem_Icc.mpr hρ.le) hr.2).trans_eq (quiescentProfile_at_rho hA1 hQ hρ)

/-- Strict positivity of the second radial derivative `V_{rr}(r, ρ) > 0` for all `r ∈ [0, ρ]`. -/
theorem deriv2_quiescentProfile_pos {f h : ℝ → ℝ} {σ₀ σQ ρ : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) (hρ : 0 < ρ) :
    ∀ r ∈ Icc 0 ρ, 0 < deriv (deriv (quiescentProfile h σ₀ σQ ρ)) r := fun r hr ↦ by
  rw [quiescentProfile_eq_ivp hρ]
  exact quiescentIVP_deriv2_pos hA1 (quiescentShootParam_spec hA1 hQ hρ).1.1 hr.1

/-- Strict convexity of `V(·, ρ)` on `[0, ρ]`. -/
theorem strictConvexOn_quiescentProfile {f h : ℝ → ℝ} {σ₀ σQ ρ : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) (hρ : 0 < ρ) :
    StrictConvexOn ℝ (Icc 0 ρ) (quiescentProfile h σ₀ σQ ρ) := by
  refine strictConvexOn_of_deriv2_pos (convex_Icc 0 ρ)
    (contDiffOn_two_quiescentProfile hA1 hQ hρ).continuousOn fun r hr ↦ ?_
  rw [interior_Icc] at hr
  simpa [Function.iterate_succ, Function.iterate_zero] using
    deriv2_quiescentProfile_pos hA1 hQ hρ r (Ioo_subset_Icc_self hr)

/-- Existence: `quiescentProfile h σ₀ σQ ρ` solves the quiescent-core elliptic boundary value
problem on `[0, ρ]` for every `ρ > 0` under `(A1)` and `σ₀ < σ_Q`. -/
theorem quiescentProfile_isQuiescentBVP {f h : ℝ → ℝ} {σ₀ σQ ρ : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) (hρ : 0 < ρ) :
    IsQuiescentBVP h σ₀ σQ ρ (quiescentProfile h σ₀ σQ ρ) where
  continuousOn := (contDiffOn_two_quiescentProfile hA1 hQ hρ).continuousOn
  contDiffOn_Ioc := (contDiff_two_quiescentProfile hA1 hQ hρ).contDiffOn
  ge_sigma0 := fun r hr ↦ (quiescentProfile_gt_sigma0 hA1 hQ hρ r hr).le
  derivWithin_zero := by
    have hd := ((contDiff_two_quiescentProfile hA1 hQ hρ).differentiable
      (by decide) 0).hasDerivAt.hasDerivWithinAt (s := Icc 0 ρ)
    rwa [deriv_quiescentProfile_zero hA1 hρ] at hd
  at_rho := quiescentProfile_at_rho hA1 hQ hρ
  ode := fun r hr ↦ by
    rw [quiescentProfile_eq_ivp hρ]
    exact quiescentIVP_ode hA1 (quiescentShootParam_spec hA1 hQ hρ).1.1 hr.1.ne'

private lemma tendsto_sq_mul_deriv_zero_right {v : ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hcont : ContinuousOn v (Icc 0 ρ)) (hc2 : ContDiffOn ℝ 2 v (Ioo 0 ρ))
    (hmono : MonotoneOn (fun s ↦ s ^ 2 * deriv v s) (Ioo 0 ρ)) :
    Tendsto (fun s ↦ s ^ 2 * deriv v s) (𝓝[>] 0) (𝓝 0) := by
  let ψ : ℝ → ℝ := fun s ↦ s ^ 2 * deriv v s
  have hc0 : ContinuousWithinAt v (Icc 0 ρ) 0 := hcont 0 (left_mem_Icc.mpr hρ.le)
  have h_blow : ∀ (sgn : ℝ) {c δ : ℝ}, sgn = 1 ∨ sgn = -1 → 0 < c → δ ∈ Ioo 0 ρ →
      (∀ s ∈ Ioo 0 δ, c ≤ sgn * ψ s) → False := by
    intro sgn c δ hsgn hc hδ hbd
    have hg_mono : MonotoneOn (fun s ↦ sgn * v s + c / s) (Ioo 0 δ) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 δ)
        ((continuousOn_const.mul ((hcont.mono (Icc_subset_Icc_right hδ.2.le)).mono
          Ioo_subset_Icc_self)).add (continuousOn_const.div continuousOn_id fun x hx ↦ hx.1.ne'))
        (fun s hs ↦ by
          rw [interior_Ioo] at hs
          exact (((hasDerivAt_of_contDiffOn_isOpen isOpen_Ioo hc2
            ⟨hs.1, hs.2.trans hδ.2⟩).const_mul sgn).add
            ((hasDerivAt_inv hs.1.ne').const_mul c)).differentiableAt.differentiableWithinAt)
        fun s hs ↦ by
          rw [interior_Ioo] at hs
          have hsum : HasDerivAt (fun x ↦ sgn * v x + c / x)
              (sgn * deriv v s + c * -(s ^ 2)⁻¹) s := by
            simpa [div_eq_mul_inv] using ((hasDerivAt_of_contDiffOn_isOpen isOpen_Ioo hc2
              ⟨hs.1, hs.2.trans hδ.2⟩).const_mul sgn).fun_add
              ((hasDerivAt_inv hs.1.ne').const_mul c)
          have hdv : c / s ^ 2 ≤ sgn * deriv v s := by
            rw [div_le_iff₀ (sq_pos_of_pos hs.1)]; linarith [hbd s hs, show
              sgn * (s ^ 2 * deriv v s) = sgn * deriv v s * s ^ 2 by ring]
          rw [hsum.deriv]
          linarith [hdv, show c * -(s ^ 2)⁻¹ = -(c / s ^ 2) by rw [div_eq_mul_inv]; ring]
    obtain ⟨δ₁, hδ₁, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hc0.tendsto 1 one_pos
    let M0 := |sgn * v (δ / 2) + c / (δ / 2)| + |v 0| + 2
    have hM0_pos : 0 < M0 := by dsimp [M0]; positivity
    let s := min (δ / 2) (min (δ₁ / 2) (c / (2 * M0)))
    have hs_pos : 0 < s := lt_min (half_pos hδ.1) (lt_min (half_pos hδ₁) (by positivity))
    have hs_lt_d : s < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ.1)
    have hs_lt_d1 : s < δ₁ :=
      lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hδ₁)
    have hvs := hg_mono ⟨hs_pos, hs_lt_d⟩ ⟨half_pos hδ.1, half_lt_self hδ.1⟩ (min_le_left _ _)
    have hdist := hball ⟨hs_pos.le, hs_lt_d.le.trans hδ.2.le⟩
      (by simpa [Real.dist_eq, abs_of_pos hs_pos] using hs_lt_d1)
    rw [Real.dist_eq] at hdist
    have hsgn_abs : |sgn * v s| = |v s| := by rcases hsgn with rfl | rfl <;> simp
    have hv_abs : |sgn * v s| ≤ |v 0| + 1 := by
      rw [hsgn_abs]
      calc |v s| = |(v s - v 0) + v 0| := by ring_nf
        _ ≤ |v s - v 0| + |v 0| := abs_add_le _ _
        _ ≤ 1 + |v 0| := add_le_add hdist.le le_rfl
        _ = |v 0| + 1 := add_comm _ _
    have hc_le : c / s ≤ M0 := by
      dsimp only at hvs; dsimp [M0]
      linarith [le_abs_self (sgn * v (δ / 2) + c / (δ / 2)), neg_le_abs (sgn * v s), hv_abs]
    have h1 : 2 * M0 * s ≤ c :=
      (le_div_iff₀' (by positivity : 0 < 2 * M0)).mp ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : c ≤ M0 * s := (div_le_iff₀ hs_pos).mp hc_le
    have hM0s_pos : 0 < M0 * s := mul_pos hM0_pos hs_pos
    linarith
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  have h_not_neg : ∀ δ ∈ Ioo 0 ρ, -ε < ψ δ := fun δ hδ ↦ by
    by_contra hle; push Not at hle
    exact h_blow (-1) (Or.inr rfl) hε hδ fun s hs ↦ by
      have := (hmono ⟨hs.1, hs.2.trans hδ.2⟩ hδ hs.2.le).trans hle; dsimp [ψ]; linarith
  obtain ⟨δ, hδ, hδ_lt⟩ : ∃ δ ∈ Ioo 0 ρ, ψ δ < ε := by
    by_contra h_all; push Not at h_all
    exact h_blow 1 (Or.inl rfl) hε ⟨half_pos hρ, half_lt_self hρ⟩ fun s hs ↦ by
      simpa using h_all s ⟨hs.1, hs.2.trans (half_lt_self hρ)⟩
  refine ⟨δ, hδ.1, fun s hs_gt hs_dist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hs_gt] at hs_dist
  have hs_mem : s ∈ Ioo 0 ρ := ⟨hs_gt, hs_dist.trans hδ.2⟩
  simpa [Real.dist_eq, ψ] using abs_lt.mpr
    ⟨h_not_neg s hs_mem, (hmono hs_mem hδ hs_dist.le).trans_lt hδ_lt⟩

/-- Uniqueness: any solution `v` of the quiescent-core elliptic boundary value problem on `[0, ρ]`
agrees with `quiescentProfile h σ₀ σQ ρ` on `[0, ρ]`. -/
theorem eqOn_quiescentProfile_of_isQuiescentBVP {f h : ℝ → ℝ} {σ₀ σQ ρ : ℝ} {v : ℝ → ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) (hρ : 0 < ρ)
    (hv : IsQuiescentBVP h σ₀ σQ ρ v) :
    EqOn v (quiescentProfile h σ₀ σQ ρ) (Icc 0 ρ) := by
  let ψ : ℝ → ℝ := fun s ↦ s ^ 2 * deriv v s
  have hc2_Ioo : ContDiffOn ℝ 2 v (Ioo 0 ρ) := hv.contDiffOn_Ioc.mono Ioo_subset_Ioc_self
  have hψ_deriv : ∀ s ∈ Ioo 0 ρ, HasDerivAt ψ (s ^ 2 * h (v s)) s := fun s hs ↦ by
    rw [← hv.ode s hs]; exact hasDerivAt_sq_mul_deriv_of_contDiffOn isOpen_Ioo hs hs.1.ne' hc2_Ioo
  have hψ_mono : MonotoneOn ψ (Ioo 0 ρ) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 ρ)
      (fun s hs ↦ (hψ_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ by
        rw [interior_Ioo] at hs
        exact (hψ_deriv s hs).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
    rw [interior_Ioo] at hs; rw [(hψ_deriv s hs).deriv]
    exact mul_nonneg (sq_nonneg s) (hA1.h_nonneg (hv.ge_sigma0 s (Ioo_subset_Icc_self hs)))
  have hψ_lim := tendsto_sq_mul_deriv_zero_right hρ hv.continuousOn hc2_Ioo hψ_mono
  have hv_deriv_eq : ∀ r ∈ Ioo 0 ρ,
      deriv v r = (1 / r ^ 2) * ∫ s in (0 : ℝ)..r, s ^ 2 * h (v s) := by
    intro r hr; let F : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..x, s ^ 2 * h (v s)
    have hcont : ContinuousOn (fun s ↦ s ^ 2 * h (v s)) (Icc 0 r) :=
      (continuousOn_id.pow 2).mul (hA1.contDiffOn_h.continuousOn.comp
        (hv.continuousOn.mono (Icc_subset_Icc_right hr.2.le))
        fun s hs ↦ hv.ge_sigma0 s ⟨hs.1, hs.2.trans hr.2.le⟩)
    have hftc : ∀ ε ∈ Ioo 0 r, ψ r - ψ ε = F r - F ε := fun ε hε ↦ by
      have hi1 : IntervalIntegrable (fun s ↦ s ^ 2 * h (v s)) volume 0 ε :=
        (hcont.mono (Icc_subset_Icc_right hε.2.le)).intervalIntegrable_of_Icc hε.1.le
      have hi2 : IntervalIntegrable (fun s ↦ s ^ 2 * h (v s)) volume ε r :=
        (hcont.mono (Icc_subset_Icc hε.1.le le_rfl)).intervalIntegrable_of_Icc hε.2.le
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := ψ) (f' := fun s ↦ s ^ 2 * h (v s)) (a := ε) (b := r) (fun s hs ↦ by
          rw [uIcc_of_le hε.2.le] at hs
          exact hψ_deriv s ⟨hε.1.trans_le hs.1, hs.2.trans_lt hr.2⟩) hi2
      dsimp [F]
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, add_sub_cancel_left]
      exact hint.symm
    have hF_lim : Tendsto (fun ε ↦ F r - F ε) (𝓝[>] 0) (𝓝 (F r)) := by
      have hev : ∀ᶠ ε in 𝓝[>] 0, ε ∈ Icc 0 r :=
        mem_of_superset (Ioo_mem_nhdsGT hr.1) fun _ h ↦ ⟨h.1.le, h.2.le⟩
      have hF0 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
        simpa [F] using ((continuousOn_primitive_Icc hr.1.le hcont) 0
          (left_mem_Icc.mpr hr.1.le)).tendsto.comp
          (tendsto_nhdsWithin_iff.mpr ⟨continuousWithinAt_id.tendsto, hev⟩)
      simpa using tendsto_const_nhds.sub hF0
    have hψr : ψ r = F r := tendsto_nhds_unique
      ((by simpa using tendsto_const_nhds.sub hψ_lim : Tendsto (fun ε ↦ ψ r - ψ ε) (𝓝[>] 0)
        (𝓝 (ψ r))).congr' (mem_of_superset (Ioo_mem_nhdsGT hr.1) hftc)) hF_lim
    dsimp [ψ, F] at hψr; rw [← hψr]; field_simp [hr.1.ne']
  have hv_int_eq : ∀ r ∈ Icc 0 ρ, v r = v 0 + ∫ τ in (0 : ℝ)..r,
      τ * ∫ u in (0 : ℝ)..1, u ^ 2 * hExt h σ₀ (v (τ * u)) := by
    let g : ℝ → ℝ := fun τ ↦ τ * ∫ u in (0 : ℝ)..1, u ^ 2 * hExt h σ₀ (v (τ * u))
    have hg_cont := continuousOn_radialVolterraKernel hρ.le (hExt_cont_prod hA1) hv.continuousOn
    let G : ℝ → ℝ := fun r ↦ v 0 + ∫ τ in (0 : ℝ)..r, g τ
    have hG_cont : ContinuousOn G (Icc 0 ρ) :=
      continuousOn_const.add (continuousOn_primitive_Icc hρ.le hg_cont)
    have h_Ioo : ∀ r ∈ Ioo 0 ρ, v r = G r := fun r hr ↦ by
      have hG_eq : ∀ ε ∈ Ioo 0 r, v r - v ε = G r - G ε := fun ε hε ↦ by
        have hi1 : IntervalIntegrable g volume 0 ε :=
          (hg_cont.mono (Icc_subset_Icc_right (hε.2.le.trans hr.2.le))).intervalIntegrable_of_Icc
            hε.1.le
        have hi2 : IntervalIntegrable g volume ε r :=
          (hg_cont.mono (Icc_subset_Icc hε.1.le hr.2.le)).intervalIntegrable_of_Icc hε.2.le
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := v) (f' := g)
          (a := ε) (b := r) (fun τ hτ ↦ by
            rw [uIcc_of_le hε.2.le] at hτ
            have hτ_ρ : τ ∈ Ioo 0 ρ := ⟨hε.1.trans_le hτ.1, hτ.2.trans_lt hr.2⟩
            have hd := hasDerivAt_of_contDiffOn_isOpen isOpen_Ioo hc2_Ioo hτ_ρ
            rw [hv_deriv_eq τ hτ_ρ,
              ← r_mul_integral_unit_sq (fun s ↦ h (v s)) hτ_ρ.1.ne'] at hd
            refine hd.congr_deriv ?_; congr 1; refine intervalIntegral.integral_congr fun u hu ↦ ?_
            rw [uIcc_of_le zero_le_one] at hu
            rw [hExt_eq_h (hv.ge_sigma0 (τ * u) ⟨mul_nonneg hτ_ρ.1.le hu.1,
              (mul_le_of_le_one_right hτ_ρ.1.le hu.2).trans hτ_ρ.2.le⟩)]) hi2
        dsimp [G]; rw [add_sub_add_left_eq_sub,
          ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, add_sub_cancel_left]
        exact hftc.symm
      have hev : ∀ᶠ ε in 𝓝[>] 0, ε ∈ Icc 0 ρ :=
        mem_of_superset (Ioo_mem_nhdsGT hρ) fun _ h ↦ ⟨h.1.le, h.2.le⟩
      have hv_lim : Tendsto (fun ε ↦ v r - v ε) (𝓝[>] 0) (𝓝 (v r - v 0)) :=
        tendsto_const_nhds.sub ((hv.continuousOn 0 (left_mem_Icc.mpr hρ.le)).tendsto.comp
          (tendsto_nhdsWithin_iff.mpr ⟨continuousWithinAt_id.tendsto, hev⟩))
      have hG_lim : Tendsto (fun ε ↦ G r - G ε) (𝓝[>] 0) (𝓝 (G r - v 0)) := by
        have hG0 : G 0 = v 0 := by simp [G]
        rw [← hG0]
        exact tendsto_const_nhds.sub ((hG_cont 0 (left_mem_Icc.mpr hρ.le)).tendsto.comp
          (tendsto_nhdsWithin_iff.mpr ⟨continuousWithinAt_id.tendsto, hev⟩))
      linarith [tendsto_nhds_unique
        (hv_lim.congr' (mem_of_superset (Ioo_mem_nhdsGT hr.1) hG_eq)) hG_lim]
    have hclosed : IsClosed (Icc 0 ρ ∩ (fun r ↦ v r - G r) ⁻¹' {0}) :=
      (hv.continuousOn.fun_sub hG_cont).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_singleton
    have hsub : closure (Ioo 0 ρ) ⊆ Icc 0 ρ ∩ (fun r ↦ v r - G r) ⁻¹' {0} :=
      hclosed.closure_subset_iff.mpr fun r hr ↦
        ⟨Ioo_subset_Icc_self hr, sub_eq_zero.mpr (h_Ioo r hr)⟩
    intro r hr; rw [← closure_Ioo hρ.ne] at hr; exact sub_eq_zero.mp (hsub hr).2
  have hv_ivp := quiescentIVP_eq_of_integral_eq hA1 hρ.le hv.continuousOn hv_int_eq
  have h_shoot : v 0 = quiescentShootParam h σ₀ σQ ρ :=
    eq_quiescentShootParam_of_eq hA1 hQ hρ (by rw [← hv_ivp ρ (right_mem_Icc.mpr hρ.le), hv.at_rho])
  intro r hr; rw [hv_ivp r hr, h_shoot, quiescentProfile_def, ite_eq_left hρ]

/-- Existence and uniqueness for the quiescent-core elliptic boundary value problem:
under `(A1)` and `σ₀ < σ_Q`, for every `ρ > 0` there is a unique solution on `[0, ρ]`, given
canonically by `quiescentProfile h σ₀ σQ ρ`. -/
theorem lem2_1_existsUnique {f h : ℝ → ℝ} {σ₀ σQ ρ : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) (hρ : 0 < ρ) :
    IsQuiescentBVP h σ₀ σQ ρ (quiescentProfile h σ₀ σQ ρ) ∧
      ∀ v : ℝ → ℝ, IsQuiescentBVP h σ₀ σQ ρ v →
        EqOn v (quiescentProfile h σ₀ σQ ρ) (Icc 0 ρ) :=
  ⟨quiescentProfile_isQuiescentBVP hA1 hQ hρ,
    fun _ hv ↦ eqOn_quiescentProfile_of_isQuiescentBVP hA1 hQ hρ hv⟩

end Papers.arxiv_2501_04212
