module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Cheridito, Jean-Loup Dupret,
   Donatien Hainaut, "Deep Learning for Continuous-Time Stochastic Control with Jumps",
   arXiv:2505.15602 (v3), https://arxiv.org/abs/2505.15602. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_15602.JumpLqr

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Nonlinear Jump-LQR Riccati ODE Existence, Uniqueness, and Infimum `\label{vv2}` Disproof

Unconditional existence, uniqueness, positivity, and smoothness of the nonlinear Riccati ODE pair
`(h, f)` solving `h'(t) = h(t)² / (2c₁ + h(t) ζ Λ₂)`, `h(T) = 2c₂` and
`f'(t) = -(1 / 2) h(t) (Tr(Σ Σᵀ) + Λ₁ ζ)`, `f(T) = 0` for all `c₁ > 0`, `c₂ > 0`, `ζ ≥ 0`,
`Λ₂ ≥ 0` (matching Appendix C Eqs. `\label{solg}`–`\label{ODEh}` of `GPI2.tex`, where the
diffusion matrix is denoted `B`, the jump second moment `υ`, and the offset `g`), together with the
resulting unconditional nonlinear jump-LQR verification theorems and an infimum-level disproof of
the literal `∫_0^T` lower integration limit in Appendix C (`\label{vv2}`, `GPI2.tex:830`,
`arXiv:2505.15602v3`), proved under standard Lean axioms.

## Main declarations

* `jumpLqrRiccatiPsi`, `jumpLqrNonlinearH`, `jumpLqrNonlinearF`.
* `jumpLqrNonlinearH_pos`, `jumpLqrNonlinearH_le_two_mul`, `jumpLqrNonlinearH_terminal`,
  `hasDerivAt_jumpLqrNonlinearH`, `jumpLqrNonlinearH_unique`,
  `hasDerivAt_jumpLqrNonlinearF`, `jumpLqrNonlinearF_terminal`.
* `isJumpCtrlHJBSolution_jumpLqrNonlinear`, `jumpLqr_nonlinear_verification`,
  `jumpLqr_nonlinear_cost_verification`.
* `jumpLqrLiteralCost_inf_vv2_counterexample` (see `JumpLqrWitness` for unconditional `d = 2`
  realizations).

## Source correspondence

* `GPI2.tex`:
  * Section 5.1 (`\label{Sec:LQR}`, `\label{LQR}` line 591, `\label{Xa}` line 596; lines 587–606)
    and Appendix C (`\label{lqr2}`, `\label{vv2}` line 830, `\label{solg}` line 845, `\label{ODEh}`
    line 849, `\label{gh}` line 859; lines 826–861).

## Formalization notes

* Appendix C (`\label{vv2}`, `GPI2.tex:830`, `arXiv:2505.15602v3`): strengthens
  `jumpLqrLiteralCost_vv2_counterexample` to the infimum over all `L²` controls steering
  `X_0 = 0` to `X_T = e_0` (`jumpLqrLiteralCost_inf_vv2_counterexample`).
-/

public section

noncomputable section

namespace Papers.arxiv_2505_15602

open Filter MeasureTheory Topology
open scoped Matrix RealInnerProductSpace

/-! ### Separable primitive and nonlinear Riccati ODE solution `(h, f)` -/

section NonlinearRiccati

/-- Separable antiderivative `Ψ(u) := -(2 c₁) / u + ζ Λ₂ log u` of
`(2 c₁ + u ζ Λ₂) / u²` on `(0, ∞)`. -/
def jumpLqrRiccatiPsi (c₁ Λ₂ ζ u : ℝ) : ℝ := -(2 * c₁) / u + ζ * Λ₂ * Real.log u

theorem jumpLqrRiccatiPsi_def (c₁ Λ₂ ζ : ℝ) :
    jumpLqrRiccatiPsi c₁ Λ₂ ζ = fun u ↦ -(2 * c₁) / u + ζ * Λ₂ * Real.log u := by
  ext u; rw [jumpLqrRiccatiPsi]

@[simp, grind =]
theorem jumpLqrRiccatiPsi_apply (c₁ Λ₂ ζ u : ℝ) :
    jumpLqrRiccatiPsi c₁ Λ₂ ζ u = -(2 * c₁) / u + ζ * Λ₂ * Real.log u := by
  rw [jumpLqrRiccatiPsi]

/-- Derivative of `jumpLqrRiccatiPsi` at any `u > 0`. -/
theorem hasDerivAt_jumpLqrRiccatiPsi (c₁ Λ₂ ζ : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (jumpLqrRiccatiPsi c₁ Λ₂ ζ) ((2 * c₁ + u * ζ * Λ₂) / u ^ 2) u := by
  have h1 : HasDerivAt (fun x : ℝ ↦ -(2 * c₁) / x) (2 * c₁ / u ^ 2) u := by
    have hinv := (hasDerivAt_inv hu.ne').const_mul (-(2 * c₁))
    refine (hinv.congr_of_eventuallyEq (.of_forall fun x ↦ by simp [div_eq_mul_inv])).congr_deriv ?_
    ring
  have h2 : HasDerivAt (fun x : ℝ ↦ ζ * Λ₂ * Real.log x) (ζ * Λ₂ / u) u := by
    convert (Real.hasDerivAt_log hu.ne').const_mul (ζ * Λ₂) using 1; ring
  refine (h1.add h2).congr_deriv ?_
  field_simp [hu.ne']

/-- On `(0, ∞)`, `jumpLqrRiccatiPsi` is strictly increasing whenever `c₁ > 0`, `Λ₂ ≥ 0`, `ζ ≥ 0`. -/
theorem strictMonoOn_jumpLqrRiccatiPsi {c₁ Λ₂ ζ : ℝ} (hc₁ : 0 < c₁) (hΛ₂ : 0 ≤ Λ₂)
    (hζ : 0 ≤ ζ) : StrictMonoOn (jumpLqrRiccatiPsi c₁ Λ₂ ζ) (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ)) ?_ ?_
  · intro u hu
    exact (hasDerivAt_jumpLqrRiccatiPsi c₁ Λ₂ ζ hu).continuousAt.continuousWithinAt
  · intro u hu
    rw [interior_Ioi] at hu
    have hu0 : 0 < u := hu
    rw [(hasDerivAt_jumpLqrRiccatiPsi c₁ Λ₂ ζ hu0).deriv]
    have hmul : 0 ≤ u * ζ * Λ₂ := mul_nonneg (mul_nonneg hu0.le hζ) hΛ₂
    exact div_pos (by linarith) (sq_pos_of_pos hu0)

/-- `jumpLqrRiccatiPsi c₁ Λ₂ ζ u → -∞` as `u → 0⁺` whenever `c₁ > 0`, `Λ₂ ≥ 0`, `ζ ≥ 0`. -/
theorem tendsto_jumpLqrRiccatiPsi_atBot {c₁ Λ₂ ζ : ℝ} (hc₁ : 0 < c₁) (hΛ₂ : 0 ≤ Λ₂)
    (hζ : 0 ≤ ζ) : Tendsto (jumpLqrRiccatiPsi c₁ Λ₂ ζ) (𝓝[>] 0) atBot := by
  have hbase : Tendsto (fun u : ℝ ↦ -(2 * c₁) / u) (𝓝[>] 0) atBot := by
    have hinv : Tendsto (fun u : ℝ ↦ u⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
    have hmul : Tendsto (fun u : ℝ ↦ (2 * c₁) * u⁻¹) (𝓝[>] 0) atTop :=
      hinv.const_mul_atTop (by linarith)
    have hneg : Tendsto (fun u : ℝ ↦ -((2 * c₁) * u⁻¹)) (𝓝[>] 0) atBot :=
      tendsto_neg_atTop_atBot.comp hmul
    refine hneg.congr fun u ↦ ?_
    ring
  refine tendsto_atBot_mono' (𝓝[>] 0) ?_ hbase
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
  rw [jumpLqrRiccatiPsi_apply]
  have hlog : Real.log u ≤ 0 := Real.log_nonpos hu.1.le hu.2.le
  have hterm : ζ * Λ₂ * Real.log u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hζ hΛ₂) hlog
  linarith

/-- Right-hand margin `ε = Ψ(4 c₂) - Ψ(2 c₂) > 0` up to which the inverse Riccati solution
remains smooth beyond terminal time `T`. -/
def jumpLqrRiccatiMargin (c₁ c₂ Λ₂ ζ : ℝ) : ℝ :=
  jumpLqrRiccatiPsi c₁ Λ₂ ζ (4 * c₂) - jumpLqrRiccatiPsi c₁ Λ₂ ζ (2 * c₂)

theorem jumpLqrRiccatiMargin_pos {c₁ c₂ Λ₂ ζ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hΛ₂ : 0 ≤ Λ₂) (hζ : 0 ≤ ζ) : 0 < jumpLqrRiccatiMargin c₁ c₂ Λ₂ ζ := by
  rw [jumpLqrRiccatiMargin, sub_pos]
  exact strictMonoOn_jumpLqrRiccatiPsi hc₁ hΛ₂ hζ
    (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity)) (by linarith)

private lemma exists_unique_psi_root {c₁ c₂ Λ₂ ζ y : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hΛ₂ : 0 ≤ Λ₂) (hζ : 0 ≤ ζ) (hy : y < jumpLqrRiccatiPsi c₁ Λ₂ ζ (4 * c₂)) :
    ∃! u : ℝ, u ∈ Set.Ioo (0 : ℝ) (4 * c₂) ∧ jumpLqrRiccatiPsi c₁ Λ₂ ζ u = y := by
  have hmono := strictMonoOn_jumpLqrRiccatiPsi hc₁ hΛ₂ hζ
  have hev1 : ∀ᶠ a in 𝓝[>] (0 : ℝ), a ∈ Set.Ioo (0 : ℝ) (4 * c₂) :=
    Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 4 * c₂)
  have hev2 : ∀ᶠ a in 𝓝[>] (0 : ℝ), jumpLqrRiccatiPsi c₁ Λ₂ ζ a < y :=
    (tendsto_jumpLqrRiccatiPsi_atBot hc₁ hΛ₂ hζ).eventually (eventually_lt_atBot y)
  obtain ⟨a, ha_mem, hψa⟩ := (hev1.and hev2).exists
  have hcont : ContinuousOn (jumpLqrRiccatiPsi c₁ Λ₂ ζ) (Set.Icc a (4 * c₂)) := fun u hu ↦
    (hasDerivAt_jumpLqrRiccatiPsi c₁ Λ₂ ζ
      (lt_of_lt_of_le ha_mem.1 hu.1)).continuousAt.continuousWithinAt
  obtain ⟨u, huIcc, hψu⟩ := intermediate_value_Icc ha_mem.2.le hcont ⟨hψa.le, hy.le⟩
  have hu_pos : 0 < u := lt_of_lt_of_le ha_mem.1 huIcc.1
  have hu_lt : u < 4 * c₂ := lt_of_le_of_ne huIcc.2 fun heq ↦ by
    rw [heq] at hψu; exact hy.ne hψu.symm
  refine ⟨u, ⟨⟨hu_pos, hu_lt⟩, hψu⟩, fun v ⟨hv, hψv⟩ ↦ ?_⟩
  exact hmono.injOn hv.1 hu_pos (hψv.trans hψu.symm)

/-- Unique smooth solution `h(t)` of the nonlinear jump-LQR Riccati ODE
`h'(t) = h(t)² / (2 c₁ + h(t) ζ Λ₂)`, `h(T) = 2 c₂`, defined implicitly via
`Ψ(h(t)) = Ψ(2 c₂) - (T - t)` on `(-∞, T + jumpLqrRiccatiMargin c₁ c₂ Λ₂ ζ)`. -/
def jumpLqrNonlinearH (c₁ c₂ Λ₂ ζ T t : ℝ) : ℝ :=
  if h : 0 < c₁ ∧ 0 < c₂ ∧ 0 ≤ Λ₂ ∧ 0 ≤ ζ ∧ t < T + jumpLqrRiccatiMargin c₁ c₂ Λ₂ ζ then
    (exists_unique_psi_root (y := jumpLqrRiccatiPsi c₁ Λ₂ ζ (2 * c₂) - (T - t))
      h.1 h.2.1 h.2.2.1 h.2.2.2.1 (by
        have := h.2.2.2.2; rw [jumpLqrRiccatiMargin] at this; linarith)).choose
  else 2 * c₂

private lemma jumpLqrNonlinearH_spec {c₁ c₂ Λ₂ ζ T t : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hΛ₂ : 0 ≤ Λ₂) (hζ : 0 ≤ ζ) (ht : t < T + jumpLqrRiccatiMargin c₁ c₂ Λ₂ ζ) :
    jumpLqrNonlinearH c₁ c₂ Λ₂ ζ T t ∈ Set.Ioo (0 : ℝ) (4 * c₂) ∧
      jumpLqrRiccatiPsi c₁ Λ₂ ζ (jumpLqrNonlinearH c₁ c₂ Λ₂ ζ T t) =
        jumpLqrRiccatiPsi c₁ Λ₂ ζ (2 * c₂) - (T - t) := by
  have hcond : 0 < c₁ ∧ 0 < c₂ ∧ 0 ≤ Λ₂ ∧ 0 ≤ ζ ∧ t < T + jumpLqrRiccatiMargin c₁ c₂ Λ₂ ζ :=
    ⟨hc₁, hc₂, hΛ₂, hζ, ht⟩
  rw [jumpLqrNonlinearH, dite_eq_left hcond]
  exact (exists_unique_psi_root (y := jumpLqrRiccatiPsi c₁ Λ₂ ζ (2 * c₂) - (T - t))
    hc₁ hc₂ hΛ₂ hζ (by rw [jumpLqrRiccatiMargin] at ht; linarith)).choose_spec.1

theorem jumpLqrNonlinearH_pos {c₁ c₂ Λ₂ ζ T t : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hΛ₂ : 0 ≤ Λ₂) (hζ : 0 ≤ ζ) (ht : t < T + jumpLqrRiccatiMargin c₁ c₂ Λ₂ ζ) :
    0 < jumpLqrNonlinearH c₁ c₂ Λ₂ ζ T t :=
  (jumpLqrNonlinearH_spec hc₁ hc₂ hΛ₂ hζ ht).1.1

theorem jumpLqrNonlinearH_le_two_mul {c₁ c₂ Λ₂ ζ T t : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hΛ₂ : 0 ≤ Λ₂) (hζ : 0 ≤ ζ) (ht : t ≤ T) :
    jumpLqrNonlinearH c₁ c₂ Λ₂ ζ T t ≤ 2 * c₂ := by
  have ht' : t < T + jumpLqrRiccatiMargin c₁ c₂ Λ₂ ζ := by
    linarith [jumpLqrRiccatiMargin_pos hc₁ hc₂ hΛ₂ hζ]
  have ⟨hmem, hpsi⟩ := jumpLqrNonlinearH_spec hc₁ hc₂ hΛ₂ hζ ht'
  by_contra hgt
  push Not at hgt
  have hlt := strictMonoOn_jumpLqrRiccatiPsi hc₁ hΛ₂ hζ
    (Set.mem_Ioi.2 (by positivity)) hmem.1 hgt
  linarith

theorem jumpLqrNonlinearH_terminal {c₁ c₂ Λ₂ ζ T : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hΛ₂ : 0 ≤ Λ₂) (hζ : 0 ≤ ζ) :
    jumpLqrNonlinearH c₁ c₂ Λ₂ ζ T T = 2 * c₂ := by
  have ht' : T < T + jumpLqrRiccatiMargin c₁ c₂ Λ₂ ζ := by
    linarith [jumpLqrRiccatiMargin_pos hc₁ hc₂ hΛ₂ hζ]
  have ⟨hmem, hpsi⟩ := jumpLqrNonlinearH_spec hc₁ hc₂ hΛ₂ hζ ht'
  rw [sub_self, sub_zero] at hpsi
  exact (strictMonoOn_jumpLqrRiccatiPsi hc₁ hΛ₂ hζ).injOn hmem.1
    (Set.mem_Ioi.2 (by positivity)) hpsi

theorem jumpLqrNonlinearH_denom_pos {c₁ c₂ Λ₂ ζ T t : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hΛ₂ : 0 ≤ Λ₂) (hζ : 0 ≤ ζ) (ht : t < T + jumpLqrRiccatiMargin c₁ c₂ Λ₂ ζ) :
    0 < 2 * c₁ + jumpLqrNonlinearH c₁ c₂ Λ₂ ζ T t * ζ * Λ₂ := by
  have hpos := jumpLqrNonlinearH_pos hc₁ hc₂ hΛ₂ hζ ht
  have hmul : 0 ≤ jumpLqrNonlinearH c₁ c₂ Λ₂ ζ T t * ζ * Λ₂ :=
    mul_nonneg (mul_nonneg hpos.le hζ) hΛ₂
  linarith

theorem continuousAt_jumpLqrNonlinearH {c₁ c₂ Λ₂ ζ T t : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hΛ₂ : 0 ≤ Λ₂) (hζ : 0 ≤ ζ) (ht : t < T + jumpLqrRiccatiMargin c₁ c₂ Λ₂ ζ) :
    ContinuousAt (jumpLqrNonlinearH c₁ c₂ Λ₂ ζ T) t := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  have ⟨⟨hu0, hu4⟩, hpsi_t⟩ := jumpLqrNonlinearH_spec hc₁ hc₂ hΛ₂ hζ ht
  set u := jumpLqrNonlinearH c₁ c₂ Λ₂ ζ T t
  set δu := min (ε / 2) (min (u / 2) ((4 * c₂ - u) / 2))
  have hδu_pos : 0 < δu := lt_min (half_pos hε) (lt_min (half_pos hu0) (half_pos (sub_pos.2 hu4)))
  have hδu_le_ε : δu < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hu_lo_pos : 0 < u - δu := by
    have : δu ≤ u / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hu_hi_lt : u + δu < 4 * c₂ := by
    have : δu ≤ (4 * c₂ - u) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hmono := strictMonoOn_jumpLqrRiccatiPsi hc₁ hΛ₂ hζ
  have hlo_lt : jumpLqrRiccatiPsi c₁ Λ₂ ζ (u - δu) < jumpLqrRiccatiPsi c₁ Λ₂ ζ u :=
    hmono (Set.mem_Ioi.2 hu_lo_pos) (Set.mem_Ioi.2 hu0) (by linarith)
  have hhi_gt : jumpLqrRiccatiPsi c₁ Λ₂ ζ u < jumpLqrRiccatiPsi c₁ Λ₂ ζ (u + δu) :=
    hmono (Set.mem_Ioi.2 hu0) (Set.mem_Ioi.2 (by linarith)) (by linarith)
  set m := min (T + jumpLqrRiccatiMargin c₁ c₂ Λ₂ ζ - t)
    (min (jumpLqrRiccatiPsi c₁ Λ₂ ζ u - jumpLqrRiccatiPsi c₁ Λ₂ ζ (u - δu))
      (jumpLqrRiccatiPsi c₁ Λ₂ ζ (u + δu) - jumpLqrRiccatiPsi c₁ Λ₂ ζ u))
  have hm_pos : 0 < m := lt_min (sub_pos.2 ht) (lt_min (sub_pos.2 hlo_lt) (sub_pos.2 hhi_gt))
  refine ⟨m, hm_pos, fun s hs ↦ ?_⟩
  rw [Real.dist_eq] at hs ⊢
  have hs_lt : s < T + jumpLqrRiccatiMargin c₁ c₂ Λ₂ ζ := by
    have hm1 : m ≤ T + jumpLqrRiccatiMargin c₁ c₂ Λ₂ ζ - t := min_le_left _ _
    linarith [(abs_lt.1 hs).2]
  have ⟨hs_mem, hpsi_s⟩ := jumpLqrNonlinearH_spec hc₁ hc₂ hΛ₂ hζ hs_lt
  have hdiff : jumpLqrRiccatiPsi c₁ Λ₂ ζ (jumpLqrNonlinearH c₁ c₂ Λ₂ ζ T s) -
      jumpLqrRiccatiPsi c₁ Λ₂ ζ u = s - t := by linarith
  have hm2 : m ≤ jumpLqrRiccatiPsi c₁ Λ₂ ζ u - jumpLqrRiccatiPsi c₁ Λ₂ ζ (u - δu) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hm3 : m ≤ jumpLqrRiccatiPsi c₁ Λ₂ ζ (u + δu) - jumpLqrRiccatiPsi c₁ Λ₂ ζ u :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hgt_lo : u - δu < jumpLqrNonlinearH c₁ c₂ Λ₂ ζ T s := by
    by_contra hle; push Not at hle
    have hψle := hmono.monotoneOn hs_mem.1 (Set.mem_Ioi.2 hu_lo_pos) hle
    linarith [(abs_lt.1 hs).1]
  have hlt_hi : jumpLqrNonlinearH c₁ c₂ Λ₂ ζ T s < u + δu := by
    by_contra hge; push Not at hge
    have hψge := hmono.monotoneOn (Set.mem_Ioi.2 (by linarith)) hs_mem.1 hge
    linarith [(abs_lt.1 hs).2]
  exact lt_trans (abs_lt.2 ⟨by linarith, by linarith⟩) hδu_le_ε

/-- `jumpLqrNonlinearH` solves the nonlinear jump-LQR Riccati ODE
`h'(t) = h(t)² / (2 c₁ + h(t) ζ Λ₂)` at every `t < T + jumpLqrRiccatiMargin c₁ c₂ Λ₂ ζ`. -/
theorem hasDerivAt_jumpLqrNonlinearH {c₁ c₂ Λ₂ ζ T t : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hΛ₂ : 0 ≤ Λ₂) (hζ : 0 ≤ ζ) (ht : t < T + jumpLqrRiccatiMargin c₁ c₂ Λ₂ ζ) :
    HasDerivAt (jumpLqrNonlinearH c₁ c₂ Λ₂ ζ T)
      ((jumpLqrNonlinearH c₁ c₂ Λ₂ ζ T t) ^ 2 /
        (2 * c₁ + jumpLqrNonlinearH c₁ c₂ Λ₂ ζ T t * ζ * Λ₂)) t := by
  let f : ℝ → ℝ := fun u ↦ T + jumpLqrRiccatiPsi c₁ Λ₂ ζ u - jumpLqrRiccatiPsi c₁ Λ₂ ζ (2 * c₂)
  have hu_pos := jumpLqrNonlinearH_pos hc₁ hc₂ hΛ₂ hζ ht
  have hf : HasDerivAt f ((2 * c₁ + jumpLqrNonlinearH c₁ c₂ Λ₂ ζ T t * ζ * Λ₂) /
      (jumpLqrNonlinearH c₁ c₂ Λ₂ ζ T t) ^ 2) (jumpLqrNonlinearH c₁ c₂ Λ₂ ζ T t) := by
    have hpsi := hasDerivAt_jumpLqrRiccatiPsi c₁ Λ₂ ζ hu_pos
    simpa [f] using (hpsi.const_add T).sub_const (jumpLqrRiccatiPsi c₁ Λ₂ ζ (2 * c₂))
  have hf'_ne : (2 * c₁ + jumpLqrNonlinearH c₁ c₂ Λ₂ ζ T t * ζ * Λ₂) /
      (jumpLqrNonlinearH c₁ c₂ Λ₂ ζ T t) ^ 2 ≠ 0 :=
    (div_pos (jumpLqrNonlinearH_denom_pos hc₁ hc₂ hΛ₂ hζ ht) (sq_pos_of_pos hu_pos)).ne'
  have hfg : ∀ᶠ s in 𝓝 t, f (jumpLqrNonlinearH c₁ c₂ Λ₂ ζ T s) = s := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    have hpsi_s := (jumpLqrNonlinearH_spec hc₁ hc₂ hΛ₂ hζ hs).2
    dsimp only [f]; linarith
  have hinv := hf.of_local_left_inverse (continuousAt_jumpLqrNonlinearH hc₁ hc₂ hΛ₂ hζ ht)
    hf'_ne hfg
  simpa [inv_div] using hinv

theorem deriv_jumpLqrNonlinearH {c₁ c₂ Λ₂ ζ T t : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hΛ₂ : 0 ≤ Λ₂) (hζ : 0 ≤ ζ) (ht : t < T + jumpLqrRiccatiMargin c₁ c₂ Λ₂ ζ) :
    deriv (jumpLqrNonlinearH c₁ c₂ Λ₂ ζ T) t =
      (jumpLqrNonlinearH c₁ c₂ Λ₂ ζ T t) ^ 2 /
        (2 * c₁ + jumpLqrNonlinearH c₁ c₂ Λ₂ ζ T t * ζ * Λ₂) :=
  (hasDerivAt_jumpLqrNonlinearH hc₁ hc₂ hΛ₂ hζ ht).deriv

private lemma jumpLqrNonlinearH_psi_eq_sub {c₁ c₂ Λ₂ ζ T a s : ℝ} {h₁ : ℝ → ℝ}
    (hc₁ : 0 < c₁) (hΛ₂ : 0 ≤ Λ₂) (hζ : 0 ≤ ζ)
    (hcont : ContinuousOn h₁ (Set.Icc a T))
    (hpos : ∀ τ ∈ Set.Icc s T, 0 < h₁ τ)
    (hdiff : ∀ τ ∈ Set.Ioo a T, DifferentiableAt ℝ h₁ τ)
    (hode : ∀ τ ∈ Set.Ioo a T, deriv h₁ τ = h₁ τ ^ 2 / (2 * c₁ + h₁ τ * ζ * Λ₂))
    (hT : h₁ T = 2 * c₂) (has : a ≤ s) (hsT : s ≤ T) :
    jumpLqrRiccatiPsi c₁ Λ₂ ζ (h₁ s) = jumpLqrRiccatiPsi c₁ Λ₂ ζ (2 * c₂) - (T - s) := by
  let g : ℝ → ℝ := fun τ ↦ jumpLqrRiccatiPsi c₁ Λ₂ ζ (h₁ τ) - τ
  have hsub : Set.Icc s T ⊆ Set.Icc a T := fun τ hτ ↦ ⟨has.trans hτ.1, hτ.2⟩
  have hsub_oo : Set.Ioo s T ⊆ Set.Ioo a T := fun τ hτ ↦ ⟨lt_of_le_of_lt has hτ.1, hτ.2⟩
  have hg_cont : ContinuousOn g (Set.Icc s T) := by
    refine ContinuousOn.sub ?_ continuousOn_id
    intro τ hτ
    exact (hasDerivAt_jumpLqrRiccatiPsi c₁ Λ₂ ζ
      (hpos τ hτ)).continuousAt.comp_continuousWithinAt (hcont.mono hsub τ hτ)
  have hg_deriv : ∀ τ ∈ Set.Ioo s T, HasDerivAt g 0 τ := fun τ hτ ↦ by
    have hτ_cc : τ ∈ Set.Icc s T := Set.Ioo_subset_Icc_self hτ
    have hτ_a : τ ∈ Set.Ioo a T := hsub_oo hτ
    have h1 : HasDerivAt (fun x ↦ jumpLqrRiccatiPsi c₁ Λ₂ ζ (h₁ x))
        (((2 * c₁ + h₁ τ * ζ * Λ₂) / h₁ τ ^ 2) * deriv h₁ τ) τ :=
      (hasDerivAt_jumpLqrRiccatiPsi c₁ Λ₂ ζ (hpos τ hτ_cc)).comp τ (hdiff τ hτ_a).hasDerivAt
    have hden_ne : 2 * c₁ + h₁ τ * ζ * Λ₂ ≠ 0 := by
      have : 0 ≤ h₁ τ * ζ * Λ₂ := mul_nonneg (mul_nonneg (hpos τ hτ_cc).le hζ) hΛ₂
      linarith
    have h1' : HasDerivAt (fun x ↦ jumpLqrRiccatiPsi c₁ Λ₂ ζ (h₁ x)) 1 τ := by
      refine h1.congr_deriv ?_
      rw [hode τ hτ_a]
      field_simp [(hpos τ hτ_cc).ne', hden_ne]
    exact (h1'.sub (hasDerivAt_id τ)).congr_deriv (sub_self 1)
  have hg_eq : g s = g T := by
    rcases eq_or_lt_of_le hsT with rfl | hlt
    · rfl
    · obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope g hlt hg_cont
        (fun τ hτ ↦ (hg_deriv τ hτ).differentiableAt.differentiableWithinAt)
      rw [(hg_deriv c hc).deriv] at hslope
      have hsub0 : g T - g s = 0 :=
        (div_eq_zero_iff.1 hslope.symm).resolve_right (sub_ne_zero.2 hlt.ne')
      linarith
  dsimp only [g] at hg_eq
  rw [hT] at hg_eq
  linarith

/-- Uniqueness of solutions to the nonlinear jump-LQR Riccati terminal-value problem on
`[a, T]` (positivity on `[a, T]` follows automatically from `h₁ T = 2 c₂ > 0`). -/
theorem jumpLqrNonlinearH_unique {c₁ c₂ Λ₂ ζ T a : ℝ} {h₁ : ℝ → ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hΛ₂ : 0 ≤ Λ₂) (hζ : 0 ≤ ζ) (hcont : ContinuousOn h₁ (Set.Icc a T))
    (hdiff : ∀ s ∈ Set.Ioo a T, DifferentiableAt ℝ h₁ s)
    (hode : ∀ s ∈ Set.Ioo a T, deriv h₁ s = h₁ s ^ 2 / (2 * c₁ + h₁ s * ζ * Λ₂))
    (hT : h₁ T = 2 * c₂) {t : ℝ} (ht : t ∈ Set.Icc a T) :
    h₁ t = jumpLqrNonlinearH c₁ c₂ Λ₂ ζ T t := by
  have hpos : ∀ s ∈ Set.Icc a T, 0 < h₁ s := by
    by_contra hnot
    push Not at hnot
    let S : Set ℝ := Set.Icc a T ∩ h₁ ⁻¹' Set.Iic 0
    have hS_ne : S.Nonempty := by
      obtain ⟨s, hs, hle⟩ := hnot
      exact ⟨s, hs, hle⟩
    have hS_closed : IsClosed S := hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hS_bdd : BddAbove S := ⟨T, fun _ hs ↦ hs.1.2⟩
    let t₀ : ℝ := sSup S
    have ht₀_mem : t₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
    have ht₀_Icc : t₀ ∈ Set.Icc a T := ht₀_mem.1
    have ht₀_le : h₁ t₀ ≤ 0 := ht₀_mem.2
    have ht₀_lt : t₀ < T := lt_of_le_of_ne ht₀_Icc.2 fun heq ↦ by
      have : h₁ T ≤ 0 := heq ▸ ht₀_le
      linarith
    have hpos_Ioc : ∀ s ∈ Set.Ioc t₀ T, 0 < h₁ s := fun s hs ↦ by
      by_contra hle
      push Not at hle
      have hs_S : s ∈ S := ⟨⟨ht₀_Icc.1.trans hs.1.le, hs.2⟩, hle⟩
      exact hs.1.not_ge (le_csSup hS_bdd hs_S)
    have hle_nhds : 𝓝[>] t₀ ≤ 𝓝[Set.Icc a T] t₀ :=
      nhdsWithin_le_iff.2 (mem_of_superset (Ioo_mem_nhdsGT ht₀_lt)
        fun s hs ↦ ⟨ht₀_Icc.1.trans hs.1.le, hs.2.le⟩)
    have htend_0 : Tendsto h₁ (𝓝[>] t₀) (𝓝 (h₁ t₀)) :=
      (hcont t₀ ht₀_Icc).tendsto.mono_left hle_nhds
    have hev_pos : ∀ᶠ s in 𝓝[>] t₀, h₁ s ∈ Set.Ioi (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhdsGT ht₀_lt] with s hs
      exact hpos_Ioc s ⟨hs.1, hs.2.le⟩
    have ht₀_ge : 0 ≤ h₁ t₀ :=
      ge_of_tendsto htend_0 (hev_pos.mono fun _ h ↦ h.le)
    have ht₀_eq : h₁ t₀ = 0 := le_antisymm ht₀_le ht₀_ge
    have htend_gt0 : Tendsto h₁ (𝓝[>] t₀) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨ht₀_eq ▸ htend_0, hev_pos⟩
    have hbot : Tendsto (fun s ↦ jumpLqrRiccatiPsi c₁ Λ₂ ζ (h₁ s)) (𝓝[>] t₀) atBot :=
      (tendsto_jumpLqrRiccatiPsi_atBot hc₁ hΛ₂ hζ).comp htend_gt0
    have hev_lb : ∀ᶠ s in 𝓝[>] t₀,
        jumpLqrRiccatiPsi c₁ Λ₂ ζ (2 * c₂) - (T - a) ≤ jumpLqrRiccatiPsi c₁ Λ₂ ζ (h₁ s) := by
      filter_upwards [Ioo_mem_nhdsGT ht₀_lt] with s hs
      have hψ := jumpLqrNonlinearH_psi_eq_sub hc₁ hΛ₂ hζ hcont
        (fun τ hτ ↦ hpos_Ioc τ ⟨lt_of_lt_of_le hs.1 hτ.1, hτ.2⟩)
        hdiff hode hT (ht₀_Icc.1.trans hs.1.le) hs.2.le
      have : a ≤ s := ht₀_Icc.1.trans hs.1.le
      linarith
    have hev_lt : ∀ᶠ s in 𝓝[>] t₀,
        jumpLqrRiccatiPsi c₁ Λ₂ ζ (h₁ s) < jumpLqrRiccatiPsi c₁ Λ₂ ζ (2 * c₂) - (T - a) :=
      hbot.eventually (eventually_lt_atBot _)
    obtain ⟨s, hs_lb, hs_lt⟩ := (hev_lb.and hev_lt).exists
    linarith
  have ht_margin : t < T + jumpLqrRiccatiMargin c₁ c₂ Λ₂ ζ := by
    linarith [ht.2, jumpLqrRiccatiMargin_pos hc₁ hc₂ hΛ₂ hζ]
  have ⟨hmem, hpsi_h⟩ := jumpLqrNonlinearH_spec hc₁ hc₂ hΛ₂ hζ ht_margin
  have hpsi_eq : jumpLqrRiccatiPsi c₁ Λ₂ ζ (h₁ t) =
      jumpLqrRiccatiPsi c₁ Λ₂ ζ (jumpLqrNonlinearH c₁ c₂ Λ₂ ζ T t) := by
    rw [jumpLqrNonlinearH_psi_eq_sub hc₁ hΛ₂ hζ hcont
      (fun τ hτ ↦ hpos τ ⟨ht.1.trans hτ.1, hτ.2⟩) hdiff hode hT ht.1 ht.2, hpsi_h]
  exact (strictMonoOn_jumpLqrRiccatiPsi hc₁ hΛ₂ hζ).injOn (hpos t ht) hmem.1 hpsi_eq

/-- Companion scalar solution `f(t) := (1 / 2) (tr + Λ₁ ζ) ∫_t^T jumpLqrNonlinearH(s) ds`
satisfying `f'(t) = -(1 / 2) h(t) (tr + Λ₁ ζ)` and `f(T) = 0`. -/
def jumpLqrNonlinearF (c₁ c₂ Λ₁ Λ₂ ζ tr T t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (tr + Λ₁ * ζ) * ∫ s in t..T, jumpLqrNonlinearH c₁ c₂ Λ₂ ζ T s

theorem jumpLqrNonlinearF_def (c₁ c₂ Λ₁ Λ₂ ζ tr T : ℝ) :
    jumpLqrNonlinearF c₁ c₂ Λ₁ Λ₂ ζ tr T = fun t ↦
      (1 / 2 : ℝ) * (tr + Λ₁ * ζ) * ∫ s in t..T, jumpLqrNonlinearH c₁ c₂ Λ₂ ζ T s := by
  ext t; rw [jumpLqrNonlinearF]

@[simp, grind =]
theorem jumpLqrNonlinearF_apply (c₁ c₂ Λ₁ Λ₂ ζ tr T t : ℝ) :
    jumpLqrNonlinearF c₁ c₂ Λ₁ Λ₂ ζ tr T t =
      (1 / 2 : ℝ) * (tr + Λ₁ * ζ) * ∫ s in t..T, jumpLqrNonlinearH c₁ c₂ Λ₂ ζ T s := by
  rw [jumpLqrNonlinearF]

theorem jumpLqrNonlinearF_terminal (c₁ c₂ Λ₁ Λ₂ ζ tr T : ℝ) :
    jumpLqrNonlinearF c₁ c₂ Λ₁ Λ₂ ζ tr T T = 0 := by
  rw [jumpLqrNonlinearF_apply, intervalIntegral.integral_same, mul_zero]

theorem hasDerivAt_jumpLqrNonlinearF {c₁ c₂ Λ₁ Λ₂ ζ tr T t : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hΛ₂ : 0 ≤ Λ₂) (hζ : 0 ≤ ζ) (ht : t < T + jumpLqrRiccatiMargin c₁ c₂ Λ₂ ζ) :
    HasDerivAt (jumpLqrNonlinearF c₁ c₂ Λ₁ Λ₂ ζ tr T)
      (-(1 / 2 : ℝ) * jumpLqrNonlinearH c₁ c₂ Λ₂ ζ T t * (tr + Λ₁ * ζ)) t := by
  have hT_lt : T < T + jumpLqrRiccatiMargin c₁ c₂ Λ₂ ζ := by
    linarith [jumpLqrRiccatiMargin_pos hc₁ hc₂ hΛ₂ hζ]
  have hcont_h : ContinuousOn (jumpLqrNonlinearH c₁ c₂ Λ₂ ζ T)
      (Set.Iio (T + jumpLqrRiccatiMargin c₁ c₂ Λ₂ ζ)) := fun s hs ↦
    (continuousAt_jumpLqrNonlinearH hc₁ hc₂ hΛ₂ hζ hs).continuousWithinAt
  have hint_tT : IntervalIntegrable (jumpLqrNonlinearH c₁ c₂ Λ₂ ζ T) volume t T := by
    refine (hcont_h.mono ?_).intervalIntegrable
    intro s hs
    rw [Set.mem_uIcc] at hs
    rcases hs with ⟨_, hs2⟩ | ⟨_, hs2⟩ <;> exact lt_of_le_of_lt hs2 (by linarith)
  have hftc : HasDerivAt (fun s ↦ ∫ τ in s..T, jumpLqrNonlinearH c₁ c₂ Λ₂ ζ T τ)
      (-jumpLqrNonlinearH c₁ c₂ Λ₂ ζ T t) t := by
    have hflip := intervalIntegral.integral_hasDerivAt_right
      (f := jumpLqrNonlinearH c₁ c₂ Λ₂ ζ T) (a := T) (b := t) hint_tT.symm
      (hcont_h.stronglyMeasurableAtFilter isOpen_Iio t ht)
      (continuousAt_jumpLqrNonlinearH hc₁ hc₂ hΛ₂ hζ ht)
    exact hflip.neg.congr_of_eventuallyEq
      (.of_forall fun s ↦ intervalIntegral.integral_symm T s)
  refine (hftc.const_mul ((1 / 2 : ℝ) * (tr + Λ₁ * ζ))).congr_of_eventuallyEq
    (.of_forall fun s ↦ (jumpLqrNonlinearF_apply ..).symm) |>.congr_deriv ?_
  ring

theorem deriv_jumpLqrNonlinearF {c₁ c₂ Λ₁ Λ₂ ζ tr T t : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hΛ₂ : 0 ≤ Λ₂) (hζ : 0 ≤ ζ) (ht : t < T + jumpLqrRiccatiMargin c₁ c₂ Λ₂ ζ) :
    deriv (jumpLqrNonlinearF c₁ c₂ Λ₁ Λ₂ ζ tr T) t =
      -(1 / 2 : ℝ) * jumpLqrNonlinearH c₁ c₂ Λ₂ ζ T t * (tr + Λ₁ * ζ) :=
  (hasDerivAt_jumpLqrNonlinearF hc₁ hc₂ hΛ₂ hζ ht).deriv

/-- Classical HJB solution theorem for the general nonlinear (`Λ₂ ≥ 0`) jump-LQR problem without
assuming Riccati ODE existence. -/
theorem isJumpCtrlHJBSolution_jumpLqrNonlinear {d : ℕ}
    (μZ : Measure (EuclideanSpace ℝ (Fin d))) {T c₁ c₂ Λ₁ Λ₂ ζ : ℝ}
    (Sigma : Matrix (Fin d) (Fin d) ℝ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hΛ₂ : 0 ≤ Λ₂) (hζ : 0 ≤ ζ)
    (hint_z : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ z) μZ)
    (hint_sq : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2) μZ)
    (hmean : ∫ z, z ∂μZ = 0) (hvar : ∫ z, ‖z‖ ^ 2 ∂μZ = ζ) :
    IsJumpCtrlHJBSolution μZ T Set.univ Set.univ (fun _ _ a ↦ -c₁ * ‖a‖ ^ 2)
      (fun y ↦ -jumpLqrTerminalCost c₂ y) (fun _ _ a ↦ a) (fun _ _ _ ↦ Sigma)
      (fun _ _ a ↦ jumpLqrIntensity Λ₁ Λ₂ a) (fun _ _ z _ ↦ z)
      (jumpLqrNegValueAnsatz (jumpLqrNonlinearH c₁ c₂ Λ₂ ζ T)
        (jumpLqrNonlinearF c₁ c₂ Λ₁ Λ₂ ζ (Sigma * Sigmaᵀ).trace T)) := by
  have hm := jumpLqrRiccatiMargin_pos hc₁ hc₂ hΛ₂ hζ
  refine isJumpCtrlHJBSolution_jumpLqrNegValueAnsatz μZ Sigma hint_z hint_sq hmean hvar
    (fun s hs ↦ ⟨
      (hasDerivAt_jumpLqrNonlinearH hc₁ hc₂ hΛ₂ hζ (by linarith [hs.2])).differentiableAt,
      (hasDerivAt_jumpLqrNonlinearF hc₁ hc₂ hΛ₂ hζ (by linarith [hs.2])).differentiableAt⟩)
    (fun s hs ↦ jumpLqrNonlinearH_denom_pos hc₁ hc₂ hΛ₂ hζ (by linarith [hs.2]))
    (fun s hs ↦ deriv_jumpLqrNonlinearH hc₁ hc₂ hΛ₂ hζ (by linarith [hs.2]))
    (fun s hs ↦ deriv_jumpLqrNonlinearF hc₁ hc₂ hΛ₂ hζ (by linarith [hs.2]))
    (jumpLqrNonlinearH_terminal hc₁ hc₂ hΛ₂ hζ)
    (jumpLqrNonlinearF_terminal c₁ c₂ Λ₁ Λ₂ ζ (Sigma * Sigmaᵀ).trace T)

/-- Unconditional nonlinear (`Λ₂ ≥ 0`) jump-LQR verification theorem on `[0, T] × ℝ^d` via
`jumpLqr_verification`, eliminating all Riccati ODE existence hypotheses. -/
theorem jumpLqr_nonlinear_verification {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (μZ : Measure (EuclideanSpace ℝ (Fin d))) {T c₁ c₂ Λ₁ Λ₂ ζ : ℝ}
    (Sigma : Matrix (Fin d) (Fin d) ℝ)
    {𝒟 : Set (ℝ × EuclideanSpace ℝ (Fin d) → ℝ)}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hΛ₂ : 0 ≤ Λ₂) (hζ : 0 ≤ ζ)
    (hint_z : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ z) μZ)
    (hint_sq : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2) μZ)
    (hmean : ∫ z, z ∂μZ = 0) (hvar : ∫ z, ‖z‖ ^ 2 ∂μZ = ζ)
    (hvD : jumpLqrNegValueAnsatz (jumpLqrNonlinearH c₁ c₂ Λ₂ ζ T)
      (jumpLqrNonlinearF c₁ c₂ Λ₁ Λ₂ ζ (Sigma * Sigmaᵀ).trace T) ∈ 𝒟)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) {x : EuclideanSpace ℝ (Fin d)}
    {XHat : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hAdmHat : IsAdmissibleJumpControl P μZ T Set.univ Set.univ
      (𝒟 ∩ {w | IsInJumpCtrlSpace μZ T Set.univ
        (Set.univ : Set (EuclideanSpace ℝ (Fin d))) (fun _ _ z _ ↦ z) w})
      (fun _ _ a ↦ -c₁ * ‖a‖ ^ 2) (fun y ↦ -jumpLqrTerminalCost c₂ y)
      (fun _ _ a ↦ a) (fun _ _ _ ↦ Sigma) (fun _ _ a ↦ jumpLqrIntensity Λ₁ Λ₂ a)
      (fun _ _ z _ ↦ z) XHat
      (fun s ω ↦ jumpLqrOptimalControl c₁ Λ₂ ζ (jumpLqrNonlinearH c₁ c₂ Λ₂ ζ T) s (XHat s ω))
      t x) :
    jumpCtrlPolicyReward P T (fun _ _ a ↦ -c₁ * ‖a‖ ^ 2) (fun y ↦ -jumpLqrTerminalCost c₂ y)
      XHat (jumpLqrOptimalControl c₁ Λ₂ ζ (jumpLqrNonlinearH c₁ c₂ Λ₂ ζ T)) t =
      jumpLqrNegValueAnsatz (jumpLqrNonlinearH c₁ c₂ Λ₂ ζ T)
        (jumpLqrNonlinearF c₁ c₂ Λ₁ Λ₂ ζ (Sigma * Sigmaᵀ).trace T) (t, x) ∧
    (∀ (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (α : ℝ → Ω → EuclideanSpace ℝ (Fin d)),
      IsAdmissibleJumpControl P μZ T Set.univ Set.univ
        (𝒟 ∩ {w | IsInJumpCtrlSpace μZ T Set.univ
          (Set.univ : Set (EuclideanSpace ℝ (Fin d))) (fun _ _ z _ ↦ z) w})
        (fun _ _ a ↦ -c₁ * ‖a‖ ^ 2) (fun y ↦ -jumpLqrTerminalCost c₂ y)
        (fun _ _ a ↦ a) (fun _ _ _ ↦ Sigma) (fun _ _ a ↦ jumpLqrIntensity Λ₁ Λ₂ a)
        (fun _ _ z _ ↦ z) X α t x →
      jumpCtrlProcessReward P T (fun _ _ a ↦ -c₁ * ‖a‖ ^ 2)
        (fun y ↦ -jumpLqrTerminalCost c₂ y) X α t ≤
        jumpLqrNegValueAnsatz (jumpLqrNonlinearH c₁ c₂ Λ₂ ζ T)
          (jumpLqrNonlinearF c₁ c₂ Λ₁ Λ₂ ζ (Sigma * Sigmaᵀ).trace T) (t, x)) ∧
    jumpLqrNegValueAnsatz (jumpLqrNonlinearH c₁ c₂ Λ₂ ζ T)
        (jumpLqrNonlinearF c₁ c₂ Λ₁ Λ₂ ζ (Sigma * Sigmaᵀ).trace T) (t, x) =
      jumpCtrlValueFunction P μZ T Set.univ Set.univ
        (𝒟 ∩ {w | IsInJumpCtrlSpace μZ T Set.univ
          (Set.univ : Set (EuclideanSpace ℝ (Fin d))) (fun _ _ z _ ↦ z) w})
        (fun _ _ a ↦ -c₁ * ‖a‖ ^ 2) (fun y ↦ -jumpLqrTerminalCost c₂ y)
        (fun _ _ a ↦ a) (fun _ _ _ ↦ Sigma) (fun _ _ a ↦ jumpLqrIntensity Λ₁ Λ₂ a)
        (fun _ _ z _ ↦ z) t x := by
  have hm := jumpLqrRiccatiMargin_pos hc₁ hc₂ hΛ₂ hζ
  have hh_cont : ContinuousOn (jumpLqrNonlinearH c₁ c₂ Λ₂ ζ T) (Set.Icc 0 T) := fun s hs ↦
    (continuousAt_jumpLqrNonlinearH hc₁ hc₂ hΛ₂ hζ (by linarith [hs.2])).continuousWithinAt
  have hf_cont : ContinuousOn (jumpLqrNonlinearF c₁ c₂ Λ₁ Λ₂ ζ (Sigma * Sigmaᵀ).trace T)
      (Set.Icc 0 T) := fun s hs ↦
    (hasDerivAt_jumpLqrNonlinearF hc₁ hc₂ hΛ₂ hζ
      (by linarith [hs.2])).continuousAt.continuousWithinAt
  have hh_der_cont : ContinuousOn (deriv (jumpLqrNonlinearH c₁ c₂ Λ₂ ζ T)) (Set.Ico 0 T) := by
    have heq : Set.EqOn (deriv (jumpLqrNonlinearH c₁ c₂ Λ₂ ζ T))
        (fun s ↦ jumpLqrNonlinearH c₁ c₂ Λ₂ ζ T s ^ 2 /
          (2 * c₁ + jumpLqrNonlinearH c₁ c₂ Λ₂ ζ T s * ζ * Λ₂)) (Set.Ico 0 T) :=
      fun s hs ↦ deriv_jumpLqrNonlinearH hc₁ hc₂ hΛ₂ hζ (by linarith [hs.2])
    refine ContinuousOn.congr ?_ heq
    refine (hh_cont.mono Set.Ico_subset_Icc_self |>.pow 2).div ?_
      (fun s hs ↦ (jumpLqrNonlinearH_denom_pos hc₁ hc₂ hΛ₂ hζ (by linarith [hs.2])).ne')
    exact continuousOn_const.add (((hh_cont.mono Set.Ico_subset_Icc_self).mul
      continuousOn_const).mul continuousOn_const)
  have hf_der_cont : ContinuousOn
      (deriv (jumpLqrNonlinearF c₁ c₂ Λ₁ Λ₂ ζ (Sigma * Sigmaᵀ).trace T)) (Set.Ico 0 T) := by
    have heq : Set.EqOn (deriv (jumpLqrNonlinearF c₁ c₂ Λ₁ Λ₂ ζ (Sigma * Sigmaᵀ).trace T))
        (fun s ↦ -(1 / 2 : ℝ) * jumpLqrNonlinearH c₁ c₂ Λ₂ ζ T s *
          ((Sigma * Sigmaᵀ).trace + Λ₁ * ζ)) (Set.Ico 0 T) :=
      fun s hs ↦ deriv_jumpLqrNonlinearF hc₁ hc₂ hΛ₂ hζ (by linarith [hs.2])
    refine ContinuousOn.congr ?_ heq
    exact (continuousOn_const.mul (hh_cont.mono Set.Ico_subset_Icc_self)).mul continuousOn_const
  exact jumpLqr_verification μZ Sigma hint_z hint_sq hmean hvar hh_cont hf_cont
    (fun s hs ↦ ⟨
      (hasDerivAt_jumpLqrNonlinearH hc₁ hc₂ hΛ₂ hζ (by linarith [hs.2])).differentiableAt,
      (hasDerivAt_jumpLqrNonlinearF hc₁ hc₂ hΛ₂ hζ (by linarith [hs.2])).differentiableAt⟩)
    hh_der_cont hf_der_cont
    (fun s hs ↦ jumpLqrNonlinearH_denom_pos hc₁ hc₂ hΛ₂ hζ (by linarith [hs.2]))
    (fun s hs ↦ deriv_jumpLqrNonlinearH hc₁ hc₂ hΛ₂ hζ (by linarith [hs.2]))
    (fun s hs ↦ deriv_jumpLqrNonlinearF hc₁ hc₂ hΛ₂ hζ (by linarith [hs.2]))
    (jumpLqrNonlinearH_terminal hc₁ hc₂ hΛ₂ hζ)
    (jumpLqrNonlinearF_terminal c₁ c₂ Λ₁ Λ₂ ζ (Sigma * Sigmaᵀ).trace T) hvD ht hAdmHat

/-- Cost-minimization form of `jumpLqr_nonlinear_verification` for general `Λ₂ ≥ 0`. -/
theorem jumpLqr_nonlinear_cost_verification {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (μZ : Measure (EuclideanSpace ℝ (Fin d))) {T c₁ c₂ Λ₁ Λ₂ ζ : ℝ}
    (Sigma : Matrix (Fin d) (Fin d) ℝ)
    {𝒟 : Set (ℝ × EuclideanSpace ℝ (Fin d) → ℝ)}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hΛ₂ : 0 ≤ Λ₂) (hζ : 0 ≤ ζ)
    (hint_z : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ z) μZ)
    (hint_sq : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2) μZ)
    (hmean : ∫ z, z ∂μZ = 0) (hvar : ∫ z, ‖z‖ ^ 2 ∂μZ = ζ)
    (hvD : jumpLqrNegValueAnsatz (jumpLqrNonlinearH c₁ c₂ Λ₂ ζ T)
      (jumpLqrNonlinearF c₁ c₂ Λ₁ Λ₂ ζ (Sigma * Sigmaᵀ).trace T) ∈ 𝒟)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) {x : EuclideanSpace ℝ (Fin d)}
    {XHat : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hAdmHat : IsAdmissibleJumpControl P μZ T Set.univ Set.univ
      (𝒟 ∩ {w | IsInJumpCtrlSpace μZ T Set.univ
        (Set.univ : Set (EuclideanSpace ℝ (Fin d))) (fun _ _ z _ ↦ z) w})
      (fun _ _ a ↦ -c₁ * ‖a‖ ^ 2) (fun y ↦ -jumpLqrTerminalCost c₂ y)
      (fun _ _ a ↦ a) (fun _ _ _ ↦ Sigma) (fun _ _ a ↦ jumpLqrIntensity Λ₁ Λ₂ a)
      (fun _ _ z _ ↦ z) XHat
      (fun s ω ↦ jumpLqrOptimalControl c₁ Λ₂ ζ (jumpLqrNonlinearH c₁ c₂ Λ₂ ζ T) s (XHat s ω))
      t x) :
    (∫ ω, ((∫ s in t..T, c₁ *
          ‖jumpLqrOptimalControl c₁ Λ₂ ζ (jumpLqrNonlinearH c₁ c₂ Λ₂ ζ T) s (XHat s ω)‖ ^ 2) +
        jumpLqrTerminalCost c₂ (XHat T ω)) ∂P) =
      jumpLqrValueAnsatz (jumpLqrNonlinearH c₁ c₂ Λ₂ ζ T)
        (jumpLqrNonlinearF c₁ c₂ Λ₁ Λ₂ ζ (Sigma * Sigmaᵀ).trace T) t x ∧
    (∀ (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (α : ℝ → Ω → EuclideanSpace ℝ (Fin d)),
      IsAdmissibleJumpControl P μZ T Set.univ Set.univ
        (𝒟 ∩ {w | IsInJumpCtrlSpace μZ T Set.univ
          (Set.univ : Set (EuclideanSpace ℝ (Fin d))) (fun _ _ z _ ↦ z) w})
        (fun _ _ a ↦ -c₁ * ‖a‖ ^ 2) (fun y ↦ -jumpLqrTerminalCost c₂ y)
        (fun _ _ a ↦ a) (fun _ _ _ ↦ Sigma) (fun _ _ a ↦ jumpLqrIntensity Λ₁ Λ₂ a)
        (fun _ _ z _ ↦ z) X α t x →
      jumpLqrValueAnsatz (jumpLqrNonlinearH c₁ c₂ Λ₂ ζ T)
          (jumpLqrNonlinearF c₁ c₂ Λ₁ Λ₂ ζ (Sigma * Sigmaᵀ).trace T) t x ≤
        ∫ ω, ((∫ s in t..T, c₁ * ‖α s ω‖ ^ 2) + jumpLqrTerminalCost c₂ (X T ω)) ∂P) ∧
    jumpLqrValueAnsatz (jumpLqrNonlinearH c₁ c₂ Λ₂ ζ T)
        (jumpLqrNonlinearF c₁ c₂ Λ₁ Λ₂ ζ (Sigma * Sigmaᵀ).trace T) t x =
      -jumpCtrlValueFunction P μZ T Set.univ Set.univ
        (𝒟 ∩ {w | IsInJumpCtrlSpace μZ T Set.univ
          (Set.univ : Set (EuclideanSpace ℝ (Fin d))) (fun _ _ z _ ↦ z) w})
        (fun _ _ a ↦ -c₁ * ‖a‖ ^ 2) (fun y ↦ -jumpLqrTerminalCost c₂ y)
        (fun _ _ a ↦ a) (fun _ _ _ ↦ Sigma) (fun _ _ a ↦ jumpLqrIntensity Λ₁ Λ₂ a)
        (fun _ _ z _ ↦ z) t x := by
  have hm := jumpLqrRiccatiMargin_pos hc₁ hc₂ hΛ₂ hζ
  have hh_cont : ContinuousOn (jumpLqrNonlinearH c₁ c₂ Λ₂ ζ T) (Set.Icc 0 T) := fun s hs ↦
    (continuousAt_jumpLqrNonlinearH hc₁ hc₂ hΛ₂ hζ (by linarith [hs.2])).continuousWithinAt
  have hf_cont : ContinuousOn (jumpLqrNonlinearF c₁ c₂ Λ₁ Λ₂ ζ (Sigma * Sigmaᵀ).trace T)
      (Set.Icc 0 T) := fun s hs ↦
    (hasDerivAt_jumpLqrNonlinearF hc₁ hc₂ hΛ₂ hζ
      (by linarith [hs.2])).continuousAt.continuousWithinAt
  have hh_der_cont : ContinuousOn (deriv (jumpLqrNonlinearH c₁ c₂ Λ₂ ζ T)) (Set.Ico 0 T) := by
    have heq : Set.EqOn (deriv (jumpLqrNonlinearH c₁ c₂ Λ₂ ζ T))
        (fun s ↦ jumpLqrNonlinearH c₁ c₂ Λ₂ ζ T s ^ 2 /
          (2 * c₁ + jumpLqrNonlinearH c₁ c₂ Λ₂ ζ T s * ζ * Λ₂)) (Set.Ico 0 T) :=
      fun s hs ↦ deriv_jumpLqrNonlinearH hc₁ hc₂ hΛ₂ hζ (by linarith [hs.2])
    refine ContinuousOn.congr ?_ heq
    refine (hh_cont.mono Set.Ico_subset_Icc_self |>.pow 2).div ?_
      (fun s hs ↦ (jumpLqrNonlinearH_denom_pos hc₁ hc₂ hΛ₂ hζ (by linarith [hs.2])).ne')
    exact continuousOn_const.add (((hh_cont.mono Set.Ico_subset_Icc_self).mul
      continuousOn_const).mul continuousOn_const)
  have hf_der_cont : ContinuousOn
      (deriv (jumpLqrNonlinearF c₁ c₂ Λ₁ Λ₂ ζ (Sigma * Sigmaᵀ).trace T)) (Set.Ico 0 T) := by
    have heq : Set.EqOn (deriv (jumpLqrNonlinearF c₁ c₂ Λ₁ Λ₂ ζ (Sigma * Sigmaᵀ).trace T))
        (fun s ↦ -(1 / 2 : ℝ) * jumpLqrNonlinearH c₁ c₂ Λ₂ ζ T s *
          ((Sigma * Sigmaᵀ).trace + Λ₁ * ζ)) (Set.Ico 0 T) :=
      fun s hs ↦ deriv_jumpLqrNonlinearF hc₁ hc₂ hΛ₂ hζ (by linarith [hs.2])
    refine ContinuousOn.congr ?_ heq
    exact (continuousOn_const.mul (hh_cont.mono Set.Ico_subset_Icc_self)).mul continuousOn_const
  exact jumpLqr_cost_verification μZ Sigma hint_z hint_sq hmean hvar hh_cont hf_cont
    (fun s hs ↦ ⟨
      (hasDerivAt_jumpLqrNonlinearH hc₁ hc₂ hΛ₂ hζ (by linarith [hs.2])).differentiableAt,
      (hasDerivAt_jumpLqrNonlinearF hc₁ hc₂ hΛ₂ hζ (by linarith [hs.2])).differentiableAt⟩)
    hh_der_cont hf_der_cont
    (fun s hs ↦ jumpLqrNonlinearH_denom_pos hc₁ hc₂ hΛ₂ hζ (by linarith [hs.2]))
    (fun s hs ↦ deriv_jumpLqrNonlinearH hc₁ hc₂ hΛ₂ hζ (by linarith [hs.2]))
    (fun s hs ↦ deriv_jumpLqrNonlinearF hc₁ hc₂ hΛ₂ hζ (by linarith [hs.2]))
    (jumpLqrNonlinearH_terminal hc₁ hc₂ hΛ₂ hζ)
    (jumpLqrNonlinearF_terminal c₁ c₂ Λ₁ Λ₂ ζ (Sigma * Sigmaᵀ).trace T) hvD ht hAdmHat

end NonlinearRiccati

/-! ### Infimum-level disproof of literal `\label{vv2}` (`∫_0^T` vs `∫_t^T`) -/

section InfimumVv2Counterexample

/-- Infimum-level disproof of literal `\label{vv2}` (`GPI2.tex:830`, `arXiv:2505.15602v3`):
for `d = 1`, `T = 1`, `c₁ = 1`, `c₂ = 1 / 4`, diffusion `B = 0`, `Λ₁ = Λ₂ = 0`, at terminal time
`t = 1` and state `x = e₀`, even the **infimum** of the literal `∫_0^T` cost functional over all
`L²` controls steering `X_0 = 0` to `X_1 = e₀` (`∫_0^1 α_s ds = e₀`) equals `5 / 4`, strictly
exceeding the true terminal value `V(1, e₀) = c₂ ‖e₀‖² = 1 / 4`. -/
theorem jumpLqrLiteralCost_inf_vv2_counterexample :
    let e₀ := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    let P : Measure Unit := Measure.dirac ()
    let S : Set ℝ := {J | ∃ (X α : ℝ → Unit → EuclideanSpace ℝ (Fin 1)),
      X 0 () = 0 ∧ X 1 () = e₀ ∧
      IntervalIntegrable (fun s ↦ α s () 0) volume 0 1 ∧
      IntervalIntegrable (fun s ↦ ‖α s ()‖ ^ 2) volume 0 1 ∧
      (∫ s in (0 : ℝ)..1, α s () 0) = 1 ∧
      J = jumpLqrLiteralCost P 1 1 (1 / 4) X α}
    S.Nonempty ∧ BddBelow S ∧
    sInf S = 5 / 4 ∧
    jumpLqrTerminalCost (1 / 4) e₀ < sInf S := by
  intro e₀ P S
  have he₀_norm : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).1 0
  have hterm : jumpLqrTerminalCost (1 / 4) e₀ = 1 / 4 := by
    rw [jumpLqrTerminalCost_apply, he₀_norm]; norm_num
  have hmem : (5 / 4 : ℝ) ∈ S := by
    refine ⟨fun s _ ↦ s • e₀, fun _ _ ↦ e₀, by simp, by simp, intervalIntegrable_const,
      intervalIntegrable_const, ?_, ?_⟩
    · simp [e₀]
    · rw [jumpLqrLiteralCost_apply, integral_dirac]
      simp [he₀_norm, jumpLqrTerminalCost_apply]
      norm_num
  have hlb : ∀ J ∈ S, (5 / 4 : ℝ) ≤ J := by
    rintro J ⟨X, α, _, hX1, hInt1, hInt2, hsteer, rfl⟩
    have hnorm_eq : ∀ s : ℝ, ‖α s ()‖ ^ 2 = (α s () 0) ^ 2 := fun s ↦ by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_one]
      simp [sq]
    have hsq_int : IntervalIntegrable (fun s ↦ (α s () 0) ^ 2) volume 0 1 :=
      hInt2.congr_ae (.of_forall fun s ↦ hnorm_eq s)
    have hnonneg : 0 ≤ ∫ s in (0 : ℝ)..1, (α s () 0 - 1) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun s _ ↦ sq_nonneg _
    have hexpand : (∫ s in (0 : ℝ)..1, (α s () 0 - 1) ^ 2) =
        (∫ s in (0 : ℝ)..1, (α s () 0) ^ 2) - 2 * (∫ s in (0 : ℝ)..1, α s () 0) + 1 := by
      have hsub : (fun s ↦ (α s () 0 - 1) ^ 2) =
          fun s ↦ ((α s () 0) ^ 2 - 2 * α s () 0) + 1 := by ext s; ring
      rw [hsub, intervalIntegral.integral_add (hsq_int.sub (hInt1.const_mul 2))
          intervalIntegrable_const,
        intervalIntegral.integral_sub hsq_int (hInt1.const_mul 2),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
      simp
    have hge1 : (1 : ℝ) ≤ ∫ s in (0 : ℝ)..1, 1 * ‖α s ()‖ ^ 2 := by
      have heq : (∫ s in (0 : ℝ)..1, 1 * ‖α s ()‖ ^ 2) =
          ∫ s in (0 : ℝ)..1, (α s () 0) ^ 2 :=
        intervalIntegral.integral_congr fun s _ ↦ by rw [one_mul, hnorm_eq s]
      rw [heq]; linarith
    rw [jumpLqrLiteralCost_apply, integral_dirac, hX1, hterm]
    linarith
  have hinf : sInf S = 5 / 4 :=
    le_antisymm (csInf_le ⟨5 / 4, hlb⟩ hmem) (le_csInf ⟨_, hmem⟩ hlb)
  exact ⟨⟨_, hmem⟩, ⟨5 / 4, hlb⟩, hinf, by linarith⟩

end InfimumVv2Counterexample

end Papers.arxiv_2505_15602

end
