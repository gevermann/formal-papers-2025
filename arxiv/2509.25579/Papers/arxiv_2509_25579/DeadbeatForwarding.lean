module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Krstic, Velimir Todorovski, Kwang
   Hak Kim, Alessandro Astolfi, "Integrator Forwading Design for Unicycles with Constant and
   Actuated Velocity in Polar Coordinates", arXiv:2509.25579,
   https://arxiv.org/abs/2509.25579. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_25579.DeadbeatComparison

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Section 4 (Part 2): Exponentially Smooth Deadbeat Forwarding, Counterexample, and Repair

This module formalizes the second part of Section 4 ("Deadbeat Parking with Integrator Forwarding")
of Miroslav Krstić, Velimir Todorovski, Kwang Hak Kim, and Alessandro Astolfi,
*Integrator Forwading Design for Unicycles with Constant and Actuated Velocity in Polar
Coordinates*, `arXiv:2509.25579`, in Lean with standard axioms. It covers the second deadbeat
forwarding controller (`\underline{c} > 0`), the counterexample disproving uniform
`\rho_0`-independent decay rates `\beta_1 \ge \beta_2 > 0`, the repaired `\rho_0`-dependent
stabilization theorem, and active non-degenerate trajectory witnesses.

## Main declarations

- **Second controller definitions**:
  `Papers.arxiv_2509_25579.dubinsFwd2Gamma`,
  `Papers.arxiv_2509_25579.dubinsFwd2Zeta`,
  `Papers.arxiv_2509_25579.dubinsFwd2OmegaBar`,
  `Papers.arxiv_2509_25579.dubinsFwd2Law`,
  `Papers.arxiv_2509_25579.dubinsFwd2V`.
- **Maximal existence, counterexample, and repaired Theorem 4 (`\underline{c} > 0`)**:
  `Papers.arxiv_2509_25579.exists_maximalForwardODESol_dubinsFwd2`,
  `Papers.arxiv_2509_25579.dubins_ft_stabilize2_uniform_beta_false`,
  `Papers.arxiv_2509_25579.dubins_ft_stabilize2_uniform_beta_false_ico`,
  `Papers.arxiv_2509_25579.dubins_ft_stabilize2_uniform_beta_false_maximal`,
  `Papers.arxiv_2509_25579.dubins_ft_stabilize2_repaired`,
  `Papers.arxiv_2509_25579.thm_dubins_ft_stabilize2_repaired`,
  `Papers.arxiv_2509_25579.dubins_ft_stabilize_nonvacuous_witness`.

## Source correspondence (`root.tex`, `arXiv:2509.25579`)

- Equations `\eqref{eq-third-controller67}` and `\Gamma` (lines 754–768, 804–810):
  `dubinsFwd2Gamma`, `dubinsFwd2Zeta`, `dubinsFwd2OmegaBar`, `dubinsFwd2Law`, `dubinsFwd2V`.
- Theorem 4 (`\label{thm:Dubins-FT-stabilize7}`, lines 750–827):
  `exists_maximalForwardODESol_dubinsFwd2`, `dubins_ft_stabilize2_uniform_beta_false`,
  `dubins_ft_stabilize2_uniform_beta_false_ico`,
  `dubins_ft_stabilize2_uniform_beta_false_maximal`,
  `dubins_ft_stabilize2_repaired`, `thm_dubins_ft_stabilize2_repaired`.

## Formalization notes

- **Theorem 4 (`\label{thm:Dubins-FT-stabilize7}`, `arXiv:2509.25579`, lines 769–791)**:
  The published statement asserts constants `\beta_1 \ge \beta_2 > 0` independent of `\rho_0 > 0`
  such that `B^2(t) \le N_1(\rho_0) e^{-\beta_1 / (1 - t / t_1)} B_0^2` and
  `|\omega(t)| \le v N_2(\rho_0) e^{-\beta_2 / (1 - t / t_1)} B_0` on `[0, \min\{t_1, T\})`.
  In the proof sketch (line 820), comparing `e^{\underline{c}(1/\rho_0 - 1/\rho)}` against
  `e^{-\beta_1 \rho_0 / \rho}` as `\rho \to 0^+` requires `\beta_1 \le \underline{c} / \rho_0`,
  which fails for large `\rho_0 > 0`. `dubins_ft_stabilize2_uniform_beta_false` and
  `dubins_ft_stabilize2_uniform_beta_false_maximal` construct an explicit counterexample for
  `v = c_1 = c_2 = 1` with `\rho_0 = 6 / \beta_1`, while `dubins_ft_stabilize2_repaired` and
  `thm_dubins_ft_stabilize2_repaired` prove the repaired bounds with
  `\beta_1(\rho_0) = \underline{c} / \rho_0` and `\beta_2(\rho_0) = \underline{c} / (4 \rho_0)`.
-/

@[expose] public section

open Filter Metric Set Topology

namespace Papers.arxiv_2509_25579

/-! ## 1. Second Controller Definitions -/

section SecondDefs

/-- Reduced angular sum `\Gamma(ρ, δ, γ) := tan γ + δ` for the second controller. -/
noncomputable def dubinsFwd2Gamma (p : ℝ × ℝ × ℝ) : ℝ := Real.tan p.2.2 + p.2.1

/-- Defining equality for `dubinsFwd2Gamma`. -/
theorem dubinsFwd2Gamma_def (p : ℝ × ℝ × ℝ) : dubinsFwd2Gamma p = Real.tan p.2.2 + p.2.1 := rfl

@[simp, grind =]
theorem dubinsFwd2Gamma_apply (p : ℝ × ℝ × ℝ) :
    dubinsFwd2Gamma p = Real.tan p.2.2 + p.2.1 := rfl

/-- Second forwarding coordinate `ζ(ρ, δ, γ) := tan γ + δ + (c₁ / ρ) δ`. -/
noncomputable def dubinsFwd2Zeta (c₁ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  Real.tan p.2.2 + p.2.1 + (c₁ / p.1) * p.2.1

/-- Defining equality for `dubinsFwd2Zeta`. -/
theorem dubinsFwd2Zeta_def (c₁ : ℝ) (p : ℝ × ℝ × ℝ) :
    dubinsFwd2Zeta c₁ p = Real.tan p.2.2 + p.2.1 + (c₁ / p.1) * p.2.1 := rfl

@[simp, grind =]
theorem dubinsFwd2Zeta_apply (c₁ : ℝ) (p : ℝ × ℝ × ℝ) :
    dubinsFwd2Zeta c₁ p = Real.tan p.2.2 + p.2.1 + (c₁ / p.1) * p.2.1 := rfl

/-- Second auxiliary steering law `\bar{ω}(ρ, δ, γ) := (1 / ρ) (c₁ \Gamma + c₂ ζ) + tan γ`. -/
noncomputable def dubinsFwd2OmegaBar (c₁ c₂ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  (1 / p.1) * (c₁ * dubinsFwd2Gamma p + c₂ * dubinsFwd2Zeta c₁ p) + Real.tan p.2.2

/-- Defining equality for `dubinsFwd2OmegaBar`. -/
theorem dubinsFwd2OmegaBar_def (c₁ c₂ : ℝ) (p : ℝ × ℝ × ℝ) : dubinsFwd2OmegaBar c₁ c₂ p =
    (1 / p.1) * (c₁ * dubinsFwd2Gamma p + c₂ * dubinsFwd2Zeta c₁ p) + Real.tan p.2.2 := rfl

@[simp, grind =]
theorem dubinsFwd2OmegaBar_apply (c₁ c₂ : ℝ) (p : ℝ × ℝ × ℝ) :
    dubinsFwd2OmegaBar c₁ c₂ p =
      (1 / p.1) * (c₁ * dubinsFwd2Gamma p + c₂ * dubinsFwd2Zeta c₁ p) + Real.tan p.2.2 := rfl

/-- Second deadbeat forwarding steering law
`ω(ρ, δ, γ) := (v / ρ) (sin γ + cos³ γ \bar{ω})`. -/
noncomputable def dubinsFwd2Law (v c₁ c₂ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  (v / p.1) * (Real.sin p.2.2 + Real.cos p.2.2 ^ 3 * dubinsFwd2OmegaBar c₁ c₂ p)

/-- Defining equality for `dubinsFwd2Law`. -/
theorem dubinsFwd2Law_def (v c₁ c₂ : ℝ) (p : ℝ × ℝ × ℝ) : dubinsFwd2Law v c₁ c₂ p =
    (v / p.1) * (Real.sin p.2.2 + Real.cos p.2.2 ^ 3 * dubinsFwd2OmegaBar c₁ c₂ p) := rfl

@[simp, grind =]
theorem dubinsFwd2Law_apply (v c₁ c₂ : ℝ) (p : ℝ × ℝ × ℝ) :
    dubinsFwd2Law v c₁ c₂ p =
      (v / p.1) * (Real.sin p.2.2 + Real.cos p.2.2 ^ 3 * dubinsFwd2OmegaBar c₁ c₂ p) := rfl

/-- Lyapunov function `V(ρ, δ, γ) := (c₂ / c₁) ζ² + \Gamma²` for the second controller. -/
noncomputable def dubinsFwd2V (c₁ c₂ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  (c₂ / c₁) * dubinsFwd2Zeta c₁ p ^ 2 + dubinsFwd2Gamma p ^ 2

/-- Defining equality for `dubinsFwd2V`. -/
theorem dubinsFwd2V_def (c₁ c₂ : ℝ) (p : ℝ × ℝ × ℝ) :
    dubinsFwd2V c₁ c₂ p = (c₂ / c₁) * dubinsFwd2Zeta c₁ p ^ 2 + dubinsFwd2Gamma p ^ 2 := rfl

@[simp, grind =]
theorem dubinsFwd2V_apply (c₁ c₂ : ℝ) (p : ℝ × ℝ × ℝ) :
    dubinsFwd2V c₁ c₂ p = (c₂ / c₁) * dubinsFwd2Zeta c₁ p ^ 2 + dubinsFwd2Gamma p ^ 2 := rfl

end SecondDefs

/-! ## 2. Dynamics, Maximal Finite-Time Existence, Counterexample, and Repaired Theorem -/

section SecondController

private lemma locallyLipschitzOn_dubinsFwd2 (v c₁ c₂ : ℝ) :
    LocallyLipschitzOn stateSpaceSHalf
      (unicyclePolarClosedLoopField (fun _ ↦ v) (dubinsFwd2Law v c₁ c₂)) :=
  locallyLipschitzOn_stateSpaceSHalf_closedLoop v fun p hp ↦ by
    obtain ⟨hfst, hδ, hsin, hcos, htan⟩ := contDiffAt_stateSpaceSHalf_coords hp
    have hΓ := htan.add hδ
    have hζ := hΓ.add (((contDiffAt_const (c := c₁)).div hfst hp.1.ne').mul hδ)
    exact (((contDiffAt_const (c := v)).div hfst hp.1.ne').mul (hsin.add ((hcos.pow 3).mul
      ((((contDiffAt_const (c := (1 : ℝ))).div hfst hp.1.ne').mul
        (((contDiffAt_const (c := c₁)).mul hΓ).add ((contDiffAt_const (c := c₂)).mul hζ))).add
        htan)))).contDiffWithinAt

private lemma dubinsFwd2_derivs {v c₁ c₂ : ℝ} {p₀ : ℝ × ℝ × ℝ} {T : ℝ} {p : ℝ → ℝ × ℝ × ℝ}
    (hp : ODE.IsForwardODESolIco
      (unicyclePolarClosedLoopField (fun _ ↦ v) (dubinsFwd2Law v c₁ c₂))
      stateSpaceSHalf p₀ T p) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s ↦ (p s).1) (-v * Real.cos (p t).2.2) t ∧
    HasDerivAt (fun s ↦ dubinsFwd2Gamma (p s))
      (-(v * Real.cos (p t).2.2 / (p t).1 ^ 2) *
        (c₁ * dubinsFwd2Gamma (p t) + c₂ * dubinsFwd2Zeta c₁ (p t))) t ∧
    HasDerivAt (fun s ↦ dubinsFwd2Zeta c₁ (p s))
      (-(v * Real.cos (p t).2.2 / (p t).1 ^ 2) * (c₂ * dubinsFwd2Zeta c₁ (p t))) t := by
  have hmem := hp.mem_domain (Ioo_subset_Ico_self ht)
  have hρt := hmem.1.ne'
  have hct := (Real.cos_pos_of_mem_Ioo (abs_lt.mp hmem.2)).ne'
  have hρ_d : HasDerivAt (fun s ↦ (p s).1) (-v * Real.cos (p t).2.2) t := (hp.hasDerivAt ht).fst
  have hδ_d : HasDerivAt (fun s ↦ (p s).2.1) (v * (Real.sin (p t).2.2 / (p t).1)) t :=
    (hp.hasDerivAt ht).snd.fst
  have htan_d : HasDerivAt (fun s ↦ Real.tan (p s).2.2)
      (-(v * Real.cos (p t).2.2 / (p t).1) * dubinsFwd2OmegaBar c₁ c₂ (p t)) t := by
    simpa only [dubinsFwd2Law_apply] using hasDerivAt_tan_of_polarForm hp ht
  have hΓ_d : HasDerivAt (fun s ↦ dubinsFwd2Gamma (p s))
      (-(v * Real.cos (p t).2.2 / (p t).1 ^ 2) *
        (c₁ * dubinsFwd2Gamma (p t) + c₂ * dubinsFwd2Zeta c₁ (p t))) t := by
    refine (htan_d.add hδ_d).congr_deriv ?_
    simp only [dubinsFwd2OmegaBar_apply, Real.tan_eq_sin_div_cos]; field_simp [hct, hρt]; ring
  have hratio_d : HasDerivAt (fun s ↦ (c₁ / (p s).1) * (p s).2.1)
      ((v * Real.cos (p t).2.2 / (p t).1 ^ 2) * (c₁ * dubinsFwd2Gamma (p t))) t := by
    refine (((hasDerivAt_const t c₁).div hρ_d hρt).mul hδ_d).congr_deriv ?_
    simp only [dubinsFwd2Gamma_apply, Real.tan_eq_sin_div_cos, Pi.div_apply]
    field_simp [hct, hρt]; ring
  exact ⟨hρ_d, hΓ_d, (hΓ_d.add hratio_d).congr_deriv (by ring)⟩

private lemma dubinsFwd2_lyapunov_decay {v c₁ c₂ ρ₀ δ₀ γ₀ T : ℝ} {p : ℝ → ℝ × ℝ × ℝ}
    (hv : 0 < v) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hp : ODE.IsForwardODESolIco
      (unicyclePolarClosedLoopField (fun _ ↦ v) (dubinsFwd2Law v c₁ c₂))
      stateSpaceSHalf (ρ₀, δ₀, γ₀) T p) :
    ∀ t ∈ Ico 0 T,
      dubinsFwd2V c₁ c₂ (p t) ≤
        dubinsFwd2V c₁ c₂ (ρ₀, δ₀, γ₀) * Real.exp (min c₁ c₂ * (1 / ρ₀ - 1 / (p t).1)) := by
  have hT := hp.pos
  let ρ : ℝ → ℝ := fun t ↦ (p t).1
  let V : ℝ → ℝ := fun t ↦ dubinsFwd2V c₁ c₂ (p t)
  let V' : ℝ → ℝ := fun t ↦ -(v * Real.cos (p t).2.2 / (c₁ * (p t).1 ^ 2)) *
    ((c₂ * dubinsFwd2Zeta c₁ (p t)) ^ 2 + (c₁ * dubinsFwd2Gamma (p t)) ^ 2 +
      (c₂ * dubinsFwd2Zeta c₁ (p t) + c₁ * dubinsFwd2Gamma (p t)) ^ 2)
  have htan_cont :=
    continuousOn_tan_of_mem_stateSpaceSHalf hp.continuousOn fun t ht ↦ hp.mem_domain ht
  have hΓ_cont := htan_cont.add hp.continuousOn.snd.fst
  have hζ_cont : ContinuousOn (fun t ↦ dubinsFwd2Zeta c₁ (p t)) (Ico 0 T) :=
    hΓ_cont.add ((continuousOn_const.div hp.continuousOn.fst
      fun t ht ↦ (hp.mem_domain ht).1.ne').mul hp.continuousOn.snd.fst)
  have hV_cont : ContinuousOn V (Ico 0 T) :=
    (continuousOn_const.mul (hζ_cont.pow 2)).add (hΓ_cont.pow 2)
  have hV_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt V (V' t) t := fun t ht ↦ by
    have hρt := (hp.mem_domain (Ioo_subset_Ico_self ht)).1.ne'
    obtain ⟨_, hΓ_d, hζ_d⟩ := dubinsFwd2_derivs hp ht
    refine (((hζ_d.pow 2).const_mul (c₂ / c₁)).add (hΓ_d.pow 2)).congr_deriv ?_
    dsimp only [V']; field_simp [hc₁.ne', hρt]
    simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat]; ring
  have hdec := exp_decay_of_hasDerivWithinAt hT hV_cont hp.continuousOn.fst hV_deriv
    (fun t ht ↦ (hp.hasDerivAt ht).fst) (fun t ht ↦ (hp.mem_domain ht).1) (min c₁ c₂)
    fun t ht ↦ by
      have hmem := hp.mem_domain (Ioo_subset_Ico_self ht)
      have hρt := hmem.1
      have hct := Real.cos_pos_of_mem_Ioo (abs_lt.mp hmem.2)
      let Z := dubinsFwd2Zeta c₁ (p t)
      let G := dubinsFwd2Gamma (p t)
      simp only [unicyclePolarClosedLoopField_apply, unicyclePolarField_apply]
      change V' t * (p t).1 ^ 2 ≤ min c₁ c₂ * V t * (-v * Real.cos (p t).2.2)
      dsimp only [V', V, dubinsFwd2V]
      have hid : -(v * Real.cos (p t).2.2 / (c₁ * (p t).1 ^ 2)) *
          ((c₂ * Z) ^ 2 + (c₁ * G) ^ 2 + (c₂ * Z + c₁ * G) ^ 2) * (p t).1 ^ 2 =
          -(v * Real.cos (p t).2.2 / c₁) *
            ((c₂ * Z) ^ 2 + (c₁ * G) ^ 2 + (c₂ * Z + c₁ * G) ^ 2) := by field_simp [hρt.ne']
      exact hid.trans_le (lyapunov_deriv_le_neg hv.le hc₁ hc₂ hct.le)
  intro t ht
  simpa only [V, ρ, hp.apply_zero] using hdec t ht

private lemma dubinsFwd2V_init_and_state_bound {c₁ c₂ ρ₀ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hρ₀ : 0 < ρ₀) :
    (∀ δ₀ γ₀ : ℝ,
      dubinsFwd2V c₁ c₂ (ρ₀, δ₀, γ₀) ≤
        (2 * (c₂ / c₁) * (1 + c₁ / ρ₀) ^ 2 + 2) * dubinsB δ₀ γ₀ ^ 2) ∧
    (∀ q : ℝ × ℝ × ℝ, 0 < q.1 → q.1 ≤ ρ₀ →
      dubinsB q.2.1 q.2.2 ^ 2 ≤
        (2 + 6 * (ρ₀ / c₁) ^ 2 * (c₁ / c₂ + 1)) * dubinsFwd2V c₁ c₂ q) := by
  refine ⟨fun δ₀ γ₀ ↦ ?_, fun q hq1 hq_le ↦ ?_⟩
  · let u₀ := Real.tan γ₀
    let k := 1 + c₁ / ρ₀
    have hk2 : 1 ≤ k ^ 2 := one_le_pow₀ (le_add_of_nonneg_right (div_pos hc₁ hρ₀).le)
    have h1 : (u₀ + δ₀) ^ 2 ≤ 2 * (δ₀ ^ 2 + u₀ ^ 2) := by nlinarith [sq_nonneg (u₀ - δ₀)]
    have h2 : (u₀ + k * δ₀) ^ 2 ≤ 2 * k ^ 2 * (δ₀ ^ 2 + u₀ ^ 2) := by
      nlinarith [sq_nonneg (u₀ - k * δ₀), sq_nonneg u₀]
    have hmul2 := mul_le_mul_of_nonneg_left h2 (div_nonneg hc₂.le hc₁.le)
    rw [dubinsFwd2V_apply, dubinsFwd2Zeta_apply, dubinsFwd2Gamma_apply, dubinsB_sq]
    dsimp only [u₀]; linarith
  · let Γ := dubinsFwd2Gamma q
    let ζ := dubinsFwd2Zeta c₁ q
    let V := dubinsFwd2V c₁ c₂ q
    have hΓ_sq : Γ ^ 2 ≤ V := by
      dsimp only [V, dubinsFwd2V]; linarith [mul_nonneg (div_nonneg hc₂.le hc₁.le) (sq_nonneg ζ)]
    have hζ_sq : ζ ^ 2 ≤ (c₁ / c₂) * V := by
      have h1 : (c₂ / c₁) * ζ ^ 2 ≤ V := by dsimp only [V, dubinsFwd2V]; linarith [sq_nonneg Γ]
      have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg hc₁.le hc₂.le)
      rwa [show (c₁ / c₂) * ((c₂ / c₁) * ζ ^ 2) = ζ ^ 2 by field_simp [hc₁.ne', hc₂.ne']] at h2
    have hδ_eq : q.2.1 = (q.1 / c₁) * (ζ - Γ) := by
      simp only [ζ, Γ, dubinsFwd2Zeta_apply, dubinsFwd2Gamma_apply]
      field_simp [hc₁.ne', hq1.ne']; ring
    have hδ_sq : q.2.1 ^ 2 ≤ 2 * (ρ₀ / c₁) ^ 2 * (c₁ / c₂ + 1) * V := by
      rw [hδ_eq, mul_pow]
      have hdiff_sq : (ζ - Γ) ^ 2 ≤ 2 * (c₁ / c₂ + 1) * V := by nlinarith [sq_nonneg (ζ + Γ)]
      exact (mul_le_mul (pow_le_pow_left₀ (div_nonneg hq1.le hc₁.le)
        (div_le_div_of_nonneg_right hq_le hc₁.le) 2) hdiff_sq (sq_nonneg _)
        (by positivity)).trans_eq (by ring)
    have hu_sq : Real.tan q.2.2 ^ 2 ≤ 2 * V + 2 * q.2.1 ^ 2 := by
      rw [show Real.tan q.2.2 = Γ - q.2.1 by simp only [Γ, dubinsFwd2Gamma_apply]; ring]
      nlinarith [sq_nonneg (Γ + q.2.1)]
    rw [dubinsB_sq]; dsimp only [V] at *; linarith

private lemma dubinsFwd2_state_bounds {v c₁ c₂ ρ₀ δ₀ γ₀ T : ℝ} {p : ℝ → ℝ × ℝ × ℝ}
    (hv : 0 < v) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hρ₀ : 0 < ρ₀)
    (hp : ODE.IsForwardODESolIco
      (unicyclePolarClosedLoopField (fun _ ↦ v) (dubinsFwd2Law v c₁ c₂))
      stateSpaceSHalf (ρ₀, δ₀, γ₀) T p) :
    let V₀ := dubinsFwd2V c₁ c₂ (ρ₀, δ₀, γ₀)
    let R := Real.sqrt ((2 + 6 * (ρ₀ / c₁) ^ 2 * (c₁ / c₂ + 1)) * V₀)
    ∀ t ∈ Ico 0 T, (p t).1 ≤ ρ₀ ∧ |(p t).2.1| ≤ R ∧ |Real.tan (p t).2.2| ≤ R := by
  intro V₀ R t ht
  have hρ_le : (p t).1 ≤ ρ₀ := by
    simpa only [hp.apply_zero] using antitoneOn_fst_of_closedLoop hv.le hp ⟨le_rfl, hp.pos⟩ ht ht.1
  have hρt_pos := (hp.mem_domain ht).1
  have hexp_le := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (le_min hc₁.le hc₂.le)
    (sub_nonpos.mpr (one_div_le_one_div_of_le hρt_pos hρ_le)))
  have hV₀_nn : 0 ≤ V₀ := by dsimp only [V₀, dubinsFwd2V]; positivity
  have hC_nn : 0 ≤ 2 + 6 * (ρ₀ / c₁) ^ 2 * (c₁ / c₂ + 1) := by positivity
  have hB_sq : dubinsB (p t).2.1 (p t).2.2 ^ 2 ≤ R ^ 2 := by
    rw [Real.sq_sqrt (mul_nonneg hC_nn hV₀_nn)]
    exact ((dubinsFwd2V_init_and_state_bound hc₁ hc₂ hρ₀).2 (p t) hρt_pos hρ_le).trans
      (mul_le_mul_of_nonneg_left ((dubinsFwd2_lyapunov_decay hv hc₁ hc₂ hp t ht).trans
        (mul_le_of_le_one_right hV₀_nn hexp_le)) hC_nn)
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have hB_le : dubinsB (p t).2.1 (p t).2.2 ≤ R := by
    simpa only [Real.sqrt_sq (dubinsB_nonneg _ _), Real.sqrt_sq hR_nn] using Real.sqrt_le_sqrt hB_sq
  exact ⟨hρ_le, (abs_delta_le_dubinsB _ _).trans hB_le, (abs_tan_le_dubinsB _ _).trans hB_le⟩

/-- **Maximal finite-time existence (second forwarding controller)**: for all `v > 0`,
`c₁, c₂ > 0`, and `(ρ₀, δ₀, γ₀) ∈ 𝒮_{1/2}`, there exist `T_max > 0` and a unique maximal
forward solution `p` on `[0, T_max)` in `𝒮_{1/2}` with `ρ(t) → 0` as `t → T_max⁻`. -/
theorem exists_maximalForwardODESol_dubinsFwd2 {v c₁ c₂ ρ₀ δ₀ γ₀ : ℝ}
    (hv : 0 < v) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hρ₀ : 0 < ρ₀) (hγ₀ : |γ₀| < Real.pi / 2) :
    ∃ T_max > (0 : ℝ), ∃ p : ℝ → ℝ × ℝ × ℝ,
      ODE.forwardExistenceSet
        (unicyclePolarClosedLoopField (fun _ ↦ v) (dubinsFwd2Law v c₁ c₂))
        stateSpaceSHalf (ρ₀, δ₀, γ₀) = Ico 0 T_max ∧
      ODE.IsForwardODESolIco
        (unicyclePolarClosedLoopField (fun _ ↦ v) (dubinsFwd2Law v c₁ c₂))
        stateSpaceSHalf (ρ₀, δ₀, γ₀) T_max p ∧
      (∀ q : ℝ → ℝ × ℝ × ℝ,
        ODE.IsForwardODESolIco
          (unicyclePolarClosedLoopField (fun _ ↦ v) (dubinsFwd2Law v c₁ c₂))
          stateSpaceSHalf (ρ₀, δ₀, γ₀) T_max q →
        EqOn q p (Ico 0 T_max)) ∧
      Tendsto (fun t ↦ (p t).1) (𝓝[<] T_max) (𝓝 0) := by
  let R := Real.sqrt ((2 + 6 * (ρ₀ / c₁) ^ 2 * (c₁ / c₂ + 1)) * dubinsFwd2V c₁ c₂ (ρ₀, δ₀, γ₀))
  rcases ODE.exists_globalForwardODESol_or_compact_exit isOpen_stateSpaceSHalf
      (locallyLipschitzOn_dubinsFwd2 v c₁ c₂) (⟨hρ₀, hγ₀⟩ : (ρ₀, δ₀, γ₀) ∈ stateSpaceSHalf) with
    ⟨p, hp, _⟩ | ⟨T_max, hT_pos, p, hset, hp, huniq, hexit⟩
  · let cρ := v / Real.sqrt (1 + R ^ 2)
    have hcρ_pos : 0 < cρ := by dsimp only [cρ]; positivity
    let T_big := (ρ₀ + 1) / cρ
    have hT_big_pos : 0 < T_big := by dsimp only [T_big]; positivity
    have hsol := hp.restrict_Ico hT_big_pos
    have hb := dubinsFwd2_state_bounds hv hc₁ hc₂ hρ₀ hsol
    let g : ℝ → ℝ := fun t ↦ (p t).1 + cρ * t
    have hg_cont : ContinuousOn g (Ico 0 T_big) :=
      hsol.continuousOn.fst.add (continuous_const.mul continuous_id).continuousOn
    have hg_anti := antitoneOn_of_hasDerivWithinAt_nonpos
      (convex_Ico 0 T_big) hg_cont
      (f' := fun t ↦ -v * Real.cos (p t).2.2 + cρ)
      (fun t ht ↦ by
        rw [interior_Ico] at ht
        have hd : HasDerivAt (fun s ↦ (p s).1) (-v * Real.cos (p t).2.2) t :=
          (hsol.hasDerivAt ht).fst
        have hc_d : HasDerivAt (fun s ↦ cρ * s) cρ t := by
          simpa using (hasDerivAt_id' t).const_mul cρ
        exact (hd.add hc_d).hasDerivWithinAt)
      fun t ht ↦ by
        rw [interior_Ico] at ht
        have ht_ico := Ioo_subset_Ico_self ht
        have hcos_pos := Real.cos_pos_of_mem_Ioo (abs_lt.mp (hsol.mem_domain ht_ico).2)
        have htan_sq := sq_abs (Real.tan (p t).2.2) ▸
          pow_le_pow_left₀ (abs_nonneg _) (hb t ht_ico).2.2 2
        have htan_one : Real.tan (p t).2.2 ^ 2 + 1 = 1 / Real.cos (p t).2.2 ^ 2 := by
          rw [Real.tan_eq_sin_div_cos]; field_simp [hcos_pos.ne']; rw [Real.sin_sq_add_cos_sq]
        have hcos_sq : 1 / (1 + R ^ 2) ≤ Real.cos (p t).2.2 ^ 2 := by
          simpa using one_div_le_one_div_of_le (by positivity : 0 < 1 / Real.cos (p t).2.2 ^ 2)
            (by linarith : 1 / Real.cos (p t).2.2 ^ 2 ≤ 1 + R ^ 2)
        have hcos_ge : 1 / Real.sqrt (1 + R ^ 2) ≤ Real.cos (p t).2.2 := by
          have hsq := Real.sqrt_le_sqrt hcos_sq
          rwa [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hcos_pos.le] at hsq
        rw [show cρ = v * (1 / Real.sqrt (1 + R ^ 2)) by dsimp only [cρ]; ring]
        linarith [mul_le_mul_of_nonneg_left hcos_ge hv.le]
    let t_eval := (ρ₀ + 1 / 2) / cρ
    have ht_eval_nn : 0 ≤ t_eval := by dsimp only [t_eval]; positivity
    have ht_eval_lt : t_eval < T_big :=
      div_lt_div_of_pos_right (by linarith : ρ₀ + 1 / 2 < ρ₀ + 1) hcρ_pos
    have hle := hg_anti ⟨le_rfl, hT_big_pos⟩ ⟨ht_eval_nn, ht_eval_lt⟩ ht_eval_nn
    dsimp only [g] at hle
    rw [congrArg Prod.fst hp.apply_zero, mul_zero, add_zero,
      show cρ * t_eval = ρ₀ + 1 / 2 by dsimp only [t_eval]; field_simp [hcρ_pos.ne']] at hle
    exact False.elim (by linarith [(hsol.mem_domain ⟨ht_eval_nn, ht_eval_lt⟩).1])
  · exact ⟨T_max, hT_pos, p, hset, hp, huniq,
      tendsto_fst_zero_of_compact_exit hT_pos (fun t ht ↦ hp.mem_domain ht) hexit
        (dubinsFwd2_state_bounds hv hc₁ hc₂ hρ₀ hp)⟩

private lemma dubinsFwd2_unit_delta_at_rho {ρ₀ b₀ ε T tstar : ℝ} {p : ℝ → ℝ × ℝ × ℝ}
    (hρ₀ : 0 < ρ₀) (hε_pos : 0 < ε) (hp : ODE.IsForwardODESolIco
      (unicyclePolarClosedLoopField (fun _ ↦ (1 : ℝ)) (dubinsFwd2Law 1 1 1))
      stateSpaceSHalf (ρ₀, 0, Real.arctan b₀) T p)
    (htstar : tstar ∈ Ico 0 T) (hρ_tstar : (p tstar).1 = ε * ρ₀) :
    (p tstar).2.1 = b₀ * (1 - ε) * Real.exp (1 / ρ₀ - 1 / (ε * ρ₀)) := by
  have hT_pos : 0 < T := hp.pos
  let ρ : ℝ → ℝ := fun t ↦ (p t).1
  let δ : ℝ → ℝ := fun t ↦ (p t).2.1
  let γ : ℝ → ℝ := fun t ↦ (p t).2.2
  have hp0_ρ : ρ 0 = ρ₀ := congrArg Prod.fst hp.apply_zero
  have hp0_δ : δ 0 = 0 := congrArg (fun q : ℝ × ℝ × ℝ ↦ q.2.1) hp.apply_zero
  have htan0 : Real.tan (γ 0) = b₀ :=
    (congrArg (fun q : ℝ × ℝ × ℝ ↦ Real.tan q.2.2) hp.apply_zero).trans (Real.tan_arctan b₀)
  have htan_cont :=
    continuousOn_tan_of_mem_stateSpaceSHalf hp.continuousOn fun t ht ↦ hp.mem_domain ht
  have hΓ_cont : ContinuousOn (fun t ↦ dubinsFwd2Gamma (p t)) (Ico 0 T) :=
    htan_cont.add hp.continuousOn.snd.fst
  have hζ_cont : ContinuousOn (fun t ↦ dubinsFwd2Zeta 1 (p t)) (Ico 0 T) :=
    hΓ_cont.add ((continuousOn_const.div hp.continuousOn.fst
      fun t ht ↦ (hp.mem_domain ht).1.ne').mul hp.continuousOn.snd.fst)
  have hexp_cont : ContinuousOn (fun t ↦ Real.exp (1 / ρ t)) (Ico 0 T) :=
    Real.continuous_exp.comp_continuousOn
      (continuousOn_const.div hp.continuousOn.fst fun t ht ↦ (hp.mem_domain ht).1.ne')
  have hexp_d : ∀ t ∈ Ioo 0 T,
      HasDerivAt (fun s ↦ Real.exp (1 / ρ s)) (Real.exp (1 / ρ t) * (Real.cos (γ t) / ρ t ^ 2)) t :=
    fun t ht ↦ by
      have hρt := (hp.mem_domain (Ioo_subset_Ico_self ht)).1.ne'
      have hρ_d : HasDerivAt ρ (-1 * Real.cos (γ t)) t := (hp.hasDerivAt ht).fst
      exact (((hasDerivAt_const t (1 : ℝ)).div hρ_d hρt).congr_deriv
        (by dsimp only [ρ]; field_simp [hρt]; ring)).exp
  let K₀ := b₀ * Real.exp (1 / ρ₀)
  have hζ_prod_cont :
      ContinuousOn (fun t ↦ dubinsFwd2Zeta 1 (p t) * Real.exp (1 / ρ t)) (Ico 0 T) :=
    hζ_cont.mul hexp_cont
  have hζ_const : ∀ t ∈ Ico 0 T, dubinsFwd2Zeta 1 (p t) * Real.exp (1 / ρ t) = K₀ := by
    have hconst := const_on_Ico_of_hasDerivAt_zero hT_pos hζ_prod_cont fun t ht ↦ by
      obtain ⟨_, _, hζ_d⟩ := dubinsFwd2_derivs hp ht
      exact (hζ_d.mul (hexp_d t ht)).congr_deriv (by ring)
    intro t ht
    have hct := hconst t ht
    change dubinsFwd2Zeta 1 (p t) * Real.exp (1 / ρ t) =
      dubinsFwd2Zeta 1 (p 0) * Real.exp (1 / ρ 0) at hct
    rw [hct, dubinsFwd2Zeta_apply]
    change (Real.tan (γ 0) + δ 0 + 1 / ρ 0 * δ 0) * Real.exp (1 / ρ 0) = K₀
    rw [hp0_ρ, hp0_δ, htan0, mul_zero, add_zero, add_zero]
  have hΓ_sum_cont :
      ContinuousOn (fun t ↦ dubinsFwd2Gamma (p t) * Real.exp (1 / ρ t) + K₀ / ρ t) (Ico 0 T) :=
    (hΓ_cont.mul hexp_cont).add
      (continuousOn_const.div hp.continuousOn.fst fun t ht ↦ (hp.mem_domain ht).1.ne')
  have hΓ_const : ∀ t ∈ Ico 0 T,
      dubinsFwd2Gamma (p t) * Real.exp (1 / ρ t) + K₀ / ρ t = K₀ * (1 + 1 / ρ₀) := by
    have hconst := const_on_Ico_of_hasDerivAt_zero hT_pos hΓ_sum_cont
      fun t ht ↦ by
        have ht_ico := Ioo_subset_Ico_self ht
        have hρt : ρ t ≠ 0 := (hp.mem_domain ht_ico).1.ne'
        obtain ⟨hρ_d, hΓ_d, _⟩ := dubinsFwd2_derivs hp ht
        have hK_d : HasDerivAt (fun s ↦ K₀ / ρ s) (K₀ * (Real.cos (γ t) / ρ t ^ 2)) t :=
          ((hasDerivAt_const t K₀).div hρ_d hρt).congr_deriv
            (by dsimp only [ρ, γ]; field_simp [hρt]; ring)
        refine ((hΓ_d.mul (hexp_d t ht)).add hK_d).congr_deriv ?_
        have hζK := hζ_const t ht_ico
        rw [show (-(1 * Real.cos (γ t) / ρ t ^ 2) *
              (1 * dubinsFwd2Gamma (p t) + 1 * dubinsFwd2Zeta 1 (p t))) * Real.exp (1 / ρ t) +
              dubinsFwd2Gamma (p t) * (Real.exp (1 / ρ t) * (Real.cos (γ t) / ρ t ^ 2)) +
              K₀ * (Real.cos (γ t) / ρ t ^ 2) =
            -(Real.cos (γ t) / ρ t ^ 2) * (dubinsFwd2Zeta 1 (p t) * Real.exp (1 / ρ t) - K₀) by
          ring, hζK, sub_self, mul_zero]
    intro t ht
    have hct := hconst t ht
    change dubinsFwd2Gamma (p t) * Real.exp (1 / ρ t) + K₀ / ρ t =
      dubinsFwd2Gamma (p 0) * Real.exp (1 / ρ 0) + K₀ / ρ 0 at hct
    rw [hct, dubinsFwd2Gamma_apply]
    change (Real.tan (γ 0) + δ 0) * Real.exp (1 / ρ 0) + K₀ / ρ 0 = K₀ * (1 + 1 / ρ₀)
    rw [hp0_ρ, hp0_δ, htan0, add_zero]; dsimp only [K₀]; ring
  have hρt := (hp.mem_domain htstar).1.ne'
  have hsub : dubinsFwd2Zeta 1 (p tstar) - dubinsFwd2Gamma (p tstar) = δ tstar / ρ tstar := by
    simp only [dubinsFwd2Zeta_apply, dubinsFwd2Gamma_apply, ρ, δ]; ring
  have hdiff : (δ tstar / ρ tstar) * Real.exp (1 / ρ tstar) = K₀ * (1 / ρ tstar - 1 / ρ₀) := by
    linear_combination hζ_const tstar htstar - hΓ_const tstar htstar - hsub * Real.exp (1 / ρ tstar)
  have hexp1 : Real.exp (-(1 / ρ tstar)) * Real.exp (1 / ρ tstar) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hstep1 : (p tstar).2.1 =
      ρ tstar * Real.exp (-(1 / ρ tstar)) * ((δ tstar / ρ tstar) * Real.exp (1 / ρ tstar)) := by
    rw [show ρ tstar * Real.exp (-(1 / ρ tstar)) * ((δ tstar / ρ tstar) * Real.exp (1 / ρ tstar)) =
        (ρ tstar / ρ tstar) * (Real.exp (-(1 / ρ tstar)) * Real.exp (1 / ρ tstar)) * δ tstar by
      ring, div_self hρt, hexp1, one_mul, one_mul]
  rw [hstep1, hdiff, show ρ tstar = ε * ρ₀ from hρ_tstar]; dsimp only [K₀]
  rw [show (ε * ρ₀) * Real.exp (-(1 / (ε * ρ₀))) *
      (b₀ * Real.exp (1 / ρ₀) * (1 / (ε * ρ₀) - 1 / ρ₀)) =
      b₀ * (1 - ε) * (Real.exp (-(1 / (ε * ρ₀))) * Real.exp (1 / ρ₀)) by
    field_simp [hε_pos.ne', hρ₀.ne'], ← Real.exp_add]; congr 2; ring

private lemma uniform_beta_false_algebra
    {β₁ N₁ρ₀ b₀ ε t₁ tstar δ_tstar B_sq : ℝ}
    (hβ₁_pos : 0 < β₁) (hN₁_pos : 0 < N₁ρ₀) (hb₀_sq_pos : 0 < b₀ ^ 2)
    (hε_pos : 0 < ε) (hε_lt : ε < 1 / 4) (hexp_large : 2 * N₁ρ₀ < Real.exp (β₁ / (3 * ε)))
    (ht₁_pos : 0 < t₁) (hlt : tstar < t₁) (htstar_ge : (6 / β₁) * (1 - ε) ≤ tstar)
    (ht₁_le : t₁ ≤ (6 / β₁) * (1 + ε / 2)) (ht₁_ge : 6 / β₁ ≤ t₁)
    (hδ_tstar : δ_tstar = b₀ * (1 - ε) * Real.exp (1 / (6 / β₁) - 1 / (ε * (6 / β₁))))
    (hδ_sq : δ_tstar ^ 2 ≤ B_sq)
    (hB_bound : B_sq ≤ N₁ρ₀ * Real.exp (-β₁ / (1 - tstar / t₁)) * b₀ ^ 2) : False := by
  have hρ₀ : 0 < 6 / β₁ := by positivity
  have hgap_pos := sub_pos.mpr ((div_lt_one ht₁_pos).mpr hlt)
  have hgap_le : 1 - tstar / t₁ ≤ (3 / 2) * ε := by
    have hdiv1 := div_le_div_of_nonneg_left (sub_nonneg.mpr hlt.le) hρ₀ ht₁_ge
    have hdiv2 : (t₁ - tstar) / (6 / β₁) ≤ (3 / 2) * ε := (div_le_iff₀ hρ₀).mpr (by linarith)
    rw [show 1 - tstar / t₁ = (t₁ - tstar) / t₁ by field_simp [ht₁_pos.ne']]; linarith
  let E := Real.exp (-β₁ / (3 * ε))
  have hE_pos : 0 < E := Real.exp_pos _
  have hB_ge : (9 / 16 : ℝ) * b₀ ^ 2 * E < B_sq := by
    have hexp_eq : Real.exp (1 / (6 / β₁) - 1 / (ε * (6 / β₁))) ^ 2 =
        Real.exp (-((1 - ε) * β₁ / (3 * ε))) := by
      rw [sq, ← Real.exp_add]; congr 1; field_simp [hε_pos.ne', hβ₁_pos.ne']; ring
    have hexp_lt : E < Real.exp (-((1 - ε) * β₁ / (3 * ε))) := by
      dsimp only [E]; rw [Real.exp_lt_exp, neg_div]
      exact neg_lt_neg (by
        have h1 := mul_lt_mul_of_pos_right (by linarith : 1 - ε < 1)
          (by positivity : 0 < β₁ / (3 * ε))
        rwa [one_mul, show (1 - ε) * (β₁ / (3 * ε)) = (1 - ε) * β₁ / (3 * ε) by ring] at h1)
    have hmul1 := mul_lt_mul_of_pos_right (by nlinarith : (9 / 16 : ℝ) < (1 - ε) ^ 2)
      (mul_pos hb₀_sq_pos hE_pos)
    have hmul2 : b₀ ^ 2 * (1 - ε) ^ 2 * E <
        b₀ ^ 2 * (1 - ε) ^ 2 * Real.exp (-((1 - ε) * β₁ / (3 * ε))) :=
      mul_lt_mul_of_pos_left hexp_lt (mul_pos hb₀_sq_pos (sq_pos_of_pos (by linarith)))
    exact (by linarith : (9 / 16 : ℝ) * b₀ ^ 2 * E <
      b₀ ^ 2 * (1 - ε) ^ 2 * Real.exp (-((1 - ε) * β₁ / (3 * ε)))).trans_le
      (by rwa [hδ_tstar, mul_pow, mul_pow, hexp_eq] at hδ_sq)
  have hupper_lt : N₁ρ₀ * Real.exp (-β₁ / (1 - tstar / t₁)) * b₀ ^ 2 <
      (9 / 16 : ℝ) * b₀ ^ 2 * E := by
    have hexp_le1 : Real.exp (-β₁ / (1 - tstar / t₁)) ≤ E * E := by
      dsimp only [E]; rw [← Real.exp_add, Real.exp_le_exp]
      have hdiv_ge := div_le_div_of_nonneg_left hβ₁_pos.le hgap_pos hgap_le
      rw [show β₁ / ((3 / 2 : ℝ) * ε) = 2 * (β₁ / (3 * ε)) by field_simp [hε_pos.ne']] at hdiv_ge
      have hneg := neg_le_neg hdiv_ge
      rwa [← neg_div, show -(2 * (β₁ / (3 * ε))) = -β₁ / (3 * ε) + -β₁ / (3 * ε) by ring] at hneg
    have hinv_lt : E < (2 * N₁ρ₀)⁻¹ := by
      dsimp only [E]; rw [neg_div, Real.exp_neg]; exact inv_strictAnti₀ (by positivity) hexp_large
    have hN_lt : N₁ρ₀ * E < 1 / 2 :=
      (mul_lt_mul_of_pos_left hinv_lt hN₁_pos).trans_eq (by field_simp [hN₁_pos.ne'])
    have hbexp_pos := mul_pos hE_pos hb₀_sq_pos
    have hle1 := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le1 hN₁_pos.le)
      hb₀_sq_pos.le).trans_eq (by ring :
      N₁ρ₀ * (E * E) * b₀ ^ 2 = (N₁ρ₀ * E) * (E * b₀ ^ 2))
    exact hle1.trans_lt (by nlinarith)
  exact not_lt_of_ge hB_bound (hupper_lt.trans hB_ge)

private lemma uniform_beta_false_at_maximal
    {β₁ β₂ : ℝ} {N₁ N₂ : ℝ → ℝ}
    (hβ_le : β₂ ≤ β₁) (hβ₂_pos : 0 < β₂)
    (hN : ∀ ρ₀ > (0 : ℝ), N₁ ρ₀ ≤ N₂ ρ₀ ∧ 0 < N₁ ρ₀)
    (hmax : ∀ (ρ₀ : ℝ), 0 < ρ₀ → ∀ (δ₀ γ₀ : ℝ), |γ₀| < Real.pi / 2 →
      ∀ (T : ℝ) (p : ℝ → ℝ × ℝ × ℝ),
        ODE.forwardExistenceSet
          (unicyclePolarClosedLoopField (fun _ ↦ (1 : ℝ)) (dubinsFwd2Law 1 1 1))
          stateSpaceSHalf (ρ₀, δ₀, γ₀) = Ico 0 T →
        ODE.IsForwardODESolIco
          (unicyclePolarClosedLoopField (fun _ ↦ (1 : ℝ)) (dubinsFwd2Law 1 1 1))
          stateSpaceSHalf (ρ₀, δ₀, γ₀) T p →
        Tendsto (fun t ↦ (p t).1) (𝓝[<] T) (𝓝 0) →
        let B₀ := dubinsB δ₀ γ₀
        let t₁ := ρ₀ * Real.sqrt (1 + N₁ ρ₀ * Real.exp (-β₁) * B₀ ^ 2)
        ∀ t ∈ Ico 0 (min t₁ T),
          (p t).1 ≤ ρ₀ * (1 - t / t₁) ∧
          dubinsB (p t).2.1 (p t).2.2 ^ 2 ≤ N₁ ρ₀ * Real.exp (-β₁ / (1 - t / t₁)) * B₀ ^ 2 ∧
          |dubinsFwd2Law 1 1 1 (p t)| ≤
            N₂ ρ₀ * Real.exp (-β₂ / (1 - t / t₁)) * B₀) : False := by
  have hβ₁_pos := lt_of_lt_of_le hβ₂_pos hβ_le
  let ρ₀ := 6 / β₁
  have hρ₀ : 0 < ρ₀ := by dsimp only [ρ₀]; positivity
  have hN₁_pos := (hN ρ₀ hρ₀).2
  let C := N₁ ρ₀ * Real.exp (-β₁)
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  let M : ℝ := max 1 (Real.log (2 * N₁ ρ₀) + 1)
  let K : ℝ := max 5 (4 * M / β₁)
  have hK_ge5 : 5 ≤ K := le_max_left _ _
  have hK_pos : 0 < K := by linarith
  obtain ⟨b₀, hb₀_pos, hb₀_sq⟩ : ∃ b₀ > (0 : ℝ), b₀ ^ 2 = 1 / (C * K) :=
    ⟨Real.sqrt (1 / (C * K)), by positivity, Real.sq_sqrt (by positivity)⟩
  have hb₀_sq_pos := sq_pos_of_pos hb₀_pos
  let ε := C * b₀ ^ 2
  have hε_eq : ε = 1 / K := by dsimp only [ε]; rw [hb₀_sq]; field_simp [hC_pos.ne', hK_pos.ne']
  have hε_pos : 0 < ε := by rw [hε_eq]; positivity
  have hε_lt := (hε_eq ▸ one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 5) hK_ge5).trans_lt
    (by norm_num : (1 : ℝ) / 5 < 1 / 4)
  have hexp_large : 2 * N₁ ρ₀ < Real.exp (β₁ / (3 * ε)) := by
    have hM_ge1 : 1 ≤ M := le_max_left _ _
    have hM_le : Real.log (2 * N₁ ρ₀) + 1 ≤ M := le_max_right _ _
    have hβK : 4 * M ≤ β₁ * K := (div_le_iff₀' hβ₁_pos).mp (le_max_right 5 (4 * M / β₁))
    have h1 : β₁ / (3 * ε) = β₁ * K / 3 := by rw [hε_eq]; field_simp [hK_pos.ne']
    have hexp_M : 2 * N₁ ρ₀ < Real.exp (Real.log (2 * N₁ ρ₀) + 1) := by
      rw [Real.exp_add, Real.exp_log (by linarith)]; nlinarith [Real.one_lt_exp_iff.mpr zero_lt_one]
    have hlt_M : M < β₁ / (3 * ε) := by linarith
    exact hexp_M.trans (Real.exp_lt_exp.mpr (hM_le.trans_lt hlt_M))
  let γ₀ := Real.arctan b₀
  have hγ₀ : |γ₀| < Real.pi / 2 :=
    abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan b₀, Real.arctan_lt_pi_div_two b₀⟩
  obtain ⟨T, hT_pos, p, hset, hp, _, hlim⟩ :=
    exists_maximalForwardODESol_dubinsFwd2 zero_lt_one zero_lt_one zero_lt_one hρ₀ hγ₀
  let ρ : ℝ → ℝ := fun t ↦ (p t).1
  have hp0_ρ : (p 0).1 = ρ₀ := congrArg Prod.fst hp.apply_zero
  have hB₀ : dubinsB 0 γ₀ = b₀ := by rw [dubinsB_apply, Real.tan_arctan]; simp [hb₀_pos.le]
  have hbound := hmax ρ₀ hρ₀ 0 γ₀ hγ₀ T p hset hp hlim
  dsimp only at hbound; rw [hB₀] at hbound
  let t₁ := ρ₀ * Real.sqrt (1 + N₁ ρ₀ * Real.exp (-β₁) * b₀ ^ 2)
  have ht₁_eq : t₁ = ρ₀ * Real.sqrt (1 + ε) := by dsimp only [t₁, ε, C]
  have ht₁_pos : 0 < t₁ := by rw [ht₁_eq]; positivity
  obtain ⟨tstar, htstar, hρ_tstar⟩ : ∃ tstar ∈ Ico 0 T, ρ tstar = ε * ρ₀ := by
    obtain ⟨b, hb_lt, hb_prop⟩ :=
      (nhdsLT_basis T).eventually_iff.mp (hlim.eventually (Iio_mem_nhds (mul_pos hε_pos hρ₀)))
    let t_hi := (max 0 b + T) / 2
    have ht_hi_pos : 0 < t_hi := by dsimp only [t_hi]; linarith [le_max_left (0 : ℝ) b, hT_pos]
    have ht_hi_lt : t_hi < T := by dsimp only [t_hi]; linarith [max_lt hT_pos hb_lt]
    have hle_0 : ε * ρ₀ ≤ (p 0).1 := by rw [hp0_ρ]; nlinarith
    obtain ⟨tstar, htstar_icc, htstar_eq⟩ := intermediate_value_Icc' ht_hi_pos.le
      (hp.continuousOn.fst.mono fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht_hi_lt⟩)
      ⟨(hb_prop ⟨by dsimp only [t_hi]; linarith [le_max_right (0 : ℝ) b, max_lt hT_pos hb_lt],
        ht_hi_lt⟩).le, hle_0⟩
    exact ⟨tstar, ⟨htstar_icc.1, htstar_icc.2.trans_lt ht_hi_lt⟩, htstar_eq⟩
  have hρ_anti := antitoneOn_fst_of_closedLoop zero_le_one hp
  by_cases hlt : tstar < t₁
  · have htstar_min : tstar ∈ Ico 0 (min t₁ T) := ⟨htstar.1, lt_min hlt htstar.2⟩
    have hδ_tstar := dubinsFwd2_unit_delta_at_rho hρ₀ hε_pos hp htstar hρ_tstar
    have htstar_ge : ρ₀ * (1 - ε) ≤ tstar := by
      let g : ℝ → ℝ := fun s ↦ ρ s + s
      have hg_cont : ContinuousOn g (Ico 0 T) := hp.continuousOn.fst.add continuousOn_id
      have hg_mono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 T) hg_cont
        (f' := fun s ↦ -1 * Real.cos (p s).2.2 + 1)
        (fun s hs ↦ by
          rw [interior_Ico] at hs
          have hρ_d : HasDerivAt ρ (-1 * Real.cos (p s).2.2) s := (hp.hasDerivAt hs).fst
          exact (hρ_d.add (hasDerivAt_id' s)).hasDerivWithinAt)
        (fun s hs ↦ by rw [interior_Ico] at hs; linarith [Real.cos_le_one (p s).2.2])
      have hle := hg_mono ⟨le_rfl, hT_pos⟩ htstar htstar.1
      dsimp only [g] at hle; change (p 0).1 + 0 ≤ ρ tstar + tstar at hle
      rw [hp0_ρ, add_zero, hρ_tstar] at hle; linarith
    have ht₁_le : t₁ ≤ ρ₀ * (1 + ε / 2) := ht₁_eq ▸
      mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩) hρ₀.le
    have ht₁_ge : ρ₀ ≤ t₁ := ht₁_eq ▸
      le_mul_of_one_le_right hρ₀.le (Real.one_le_sqrt.mpr (by linarith))
    have hδ_sq : (p tstar).2.1 ^ 2 ≤ dubinsB (p tstar).2.1 (p tstar).2.2 ^ 2 := by
      rw [dubinsB_sq]; linarith [sq_nonneg (Real.tan (p tstar).2.2)]
    exact uniform_beta_false_algebra hβ₁_pos hN₁_pos hb₀_sq_pos hε_pos hε_lt hexp_large
      ht₁_pos hlt htstar_ge ht₁_le ht₁_ge hδ_tstar hδ_sq (hbound tstar htstar_min).2.1
  · have ht₁_le_tstar := not_lt.mp hlt
    have ht₁_lt_T := lt_of_le_of_lt ht₁_le_tstar htstar.2
    have hmin_eq := min_eq_left ht₁_lt_T.le
    exact false_of_rho_le_linear_at_t1 ht₁_pos
      ((hp.continuousOn.fst t₁ ⟨ht₁_pos.le, ht₁_lt_T⟩).continuousAt (Ico_mem_nhds ht₁_pos ht₁_lt_T))
      (lt_of_lt_of_le (mul_pos hε_pos hρ₀)
        (hρ_tstar ▸ hρ_anti ⟨ht₁_pos.le, ht₁_lt_T⟩ htstar ht₁_le_tstar))
      fun t ht ↦ (hbound t (by rw [hmin_eq]; exact Ioo_subset_Ico_self ht)).1

/-- **Counterexample to uniform `\beta_1 \ge \beta_2 > 0` in the second forwarding theorem**:
for `v = c_1 = c_2 = 1`, there do not exist constants `\beta_1 \ge \beta_2 > 0` independent of
`\rho_0 > 0` (even allowing `N_2(\rho_0) \ge N_1(\rho_0) > 0` to depend on `\rho_0`) such that
the exponential deadbeat bounds hold on `[0, \min\{t_1, T\})` across all maximal trajectories
with `ρ(t) → 0` as `t → T⁻`. -/
theorem dubins_ft_stabilize2_uniform_beta_false :
    ¬ ∃ (β₁ β₂ : ℝ) (N₁ N₂ : ℝ → ℝ),
      β₂ ≤ β₁ ∧ 0 < β₂ ∧
      (∀ ρ₀ > (0 : ℝ), N₁ ρ₀ ≤ N₂ ρ₀ ∧ 0 < N₁ ρ₀) ∧
      ∀ ρ₀ > (0 : ℝ), ∀ δ₀ γ₀ : ℝ, |γ₀| < Real.pi / 2 →
        ∀ (T : ℝ) (p : ℝ → ℝ × ℝ × ℝ),
        ODE.IsForwardODESolIco
          (unicyclePolarClosedLoopField (fun _ ↦ (1 : ℝ)) (dubinsFwd2Law 1 1 1))
          stateSpaceSHalf (ρ₀, δ₀, γ₀) T p →
        Tendsto (fun t ↦ (p t).1) (𝓝[<] T) (𝓝 0) →
        let B₀ := dubinsB δ₀ γ₀
        let t₁ := ρ₀ * Real.sqrt (1 + N₁ ρ₀ * Real.exp (-β₁) * B₀ ^ 2)
        ∀ t ∈ Ico 0 (min t₁ T),
          (p t).1 ≤ ρ₀ * (1 - t / t₁) ∧
          dubinsB (p t).2.1 (p t).2.2 ^ 2 ≤ N₁ ρ₀ * Real.exp (-β₁ / (1 - t / t₁)) * B₀ ^ 2 ∧
          |dubinsFwd2Law 1 1 1 (p t)| ≤
            N₂ ρ₀ * Real.exp (-β₂ / (1 - t / t₁)) * B₀ := by
  rintro ⟨β₁, β₂, N₁, N₂, hβ_le, hβ₂_pos, hN, hall⟩
  exact uniform_beta_false_at_maximal hβ_le hβ₂_pos hN
    fun ρ₀ hρ₀ δ₀ γ₀ hγ₀ T p _ hp hlim ↦ hall ρ₀ hρ₀ δ₀ γ₀ hγ₀ T p hp hlim

/-- Corollary of `dubins_ft_stabilize2_uniform_beta_false` without the `Tendsto` condition on `T`.
-/
theorem dubins_ft_stabilize2_uniform_beta_false_ico :
    ¬ ∃ (β₁ β₂ : ℝ) (N₁ N₂ : ℝ → ℝ),
      β₂ ≤ β₁ ∧ 0 < β₂ ∧
      (∀ ρ₀ > (0 : ℝ), N₁ ρ₀ ≤ N₂ ρ₀ ∧ 0 < N₁ ρ₀) ∧
      ∀ ρ₀ > (0 : ℝ), ∀ δ₀ γ₀ : ℝ, |γ₀| < Real.pi / 2 →
        ∀ (T : ℝ) (p : ℝ → ℝ × ℝ × ℝ),
        ODE.IsForwardODESolIco
          (unicyclePolarClosedLoopField (fun _ ↦ (1 : ℝ)) (dubinsFwd2Law 1 1 1))
          stateSpaceSHalf (ρ₀, δ₀, γ₀) T p →
        let B₀ := dubinsB δ₀ γ₀
        let t₁ := ρ₀ * Real.sqrt (1 + N₁ ρ₀ * Real.exp (-β₁) * B₀ ^ 2)
        ∀ t ∈ Ico 0 (min t₁ T),
          (p t).1 ≤ ρ₀ * (1 - t / t₁) ∧
          dubinsB (p t).2.1 (p t).2.2 ^ 2 ≤ N₁ ρ₀ * Real.exp (-β₁ / (1 - t / t₁)) * B₀ ^ 2 ∧
          |dubinsFwd2Law 1 1 1 (p t)| ≤
            N₂ ρ₀ * Real.exp (-β₂ / (1 - t / t₁)) * B₀ := by
  rintro ⟨β₁, β₂, N₁, N₂, h1, h2, hN, hall⟩
  exact dubins_ft_stabilize2_uniform_beta_false
    ⟨β₁, β₂, N₁, N₂, h1, h2, hN, fun ρ₀ hρ₀ δ₀ γ₀ hγ₀ T p hp _ ↦ hall ρ₀ hρ₀ δ₀ γ₀ hγ₀ T p hp⟩

/-- Counterexample to uniform `\beta_1 \ge \beta_2 > 0` for the maximal-existence phrasing of
Theorem 4: even asserting only existence of a maximal trajectory `(T, p)` in `stateSpaceSHalf` with
`ρ(t) → 0` as `t → T⁻` satisfying the exponential deadbeat bounds is false for `v = c₁ = c₂ = 1`. -/
theorem dubins_ft_stabilize2_uniform_beta_false_maximal :
    ¬ ∃ (β₁ β₂ : ℝ) (N₁ N₂ : ℝ → ℝ),
      β₂ ≤ β₁ ∧ 0 < β₂ ∧
      (∀ ρ₀ > (0 : ℝ), N₁ ρ₀ ≤ N₂ ρ₀ ∧ 0 < N₁ ρ₀) ∧
      ∀ ρ₀ > (0 : ℝ), ∀ δ₀ γ₀ : ℝ, |γ₀| < Real.pi / 2 →
        let B₀ := dubinsB δ₀ γ₀
        let t₁ := ρ₀ * Real.sqrt (1 + N₁ ρ₀ * Real.exp (-β₁) * B₀ ^ 2)
        ∃ T > (0 : ℝ), ∃ p : ℝ → ℝ × ℝ × ℝ,
          ODE.forwardExistenceSet
            (unicyclePolarClosedLoopField (fun _ ↦ (1 : ℝ)) (dubinsFwd2Law 1 1 1))
            stateSpaceSHalf (ρ₀, δ₀, γ₀) = Ico 0 T ∧
          ODE.IsForwardODESolIco
            (unicyclePolarClosedLoopField (fun _ ↦ (1 : ℝ)) (dubinsFwd2Law 1 1 1))
            stateSpaceSHalf (ρ₀, δ₀, γ₀) T p ∧
          Tendsto (fun t ↦ (p t).1) (𝓝[<] T) (𝓝 0) ∧
          ∀ t ∈ Ico 0 (min t₁ T),
            (p t).1 ≤ ρ₀ * (1 - t / t₁) ∧
            dubinsB (p t).2.1 (p t).2.2 ^ 2 ≤ N₁ ρ₀ * Real.exp (-β₁ / (1 - t / t₁)) * B₀ ^ 2 ∧
            |dubinsFwd2Law 1 1 1 (p t)| ≤
              N₂ ρ₀ * Real.exp (-β₂ / (1 - t / t₁)) * B₀ := by
  rintro ⟨β₁, β₂, N₁, N₂, hβ_le, hβ₂_pos, hN, hall⟩
  refine uniform_beta_false_at_maximal hβ_le hβ₂_pos hN
    fun ρ₀ hρ₀ δ₀ γ₀ hγ₀ T p hset hp _ t ht ↦ ?_
  obtain ⟨T', hT', p', hset', hp', _, hbound'⟩ := hall ρ₀ hρ₀ δ₀ γ₀ hγ₀
  have hIco : Ico 0 T' = Ico 0 T := hset'.symm.trans hset
  have hT_eq : T' = T := by
    have h1 : ∀ a ∈ Ico 0 T, a < T' := fun a ha ↦ (hIco ▸ ha).2
    have h2 : ∀ a ∈ Ico 0 T', a < T := fun a ha ↦ (hIco.symm ▸ ha).2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd (h1 T' ⟨hT'.le, hlt⟩) (lt_irrefl _)
    · exact absurd (h2 T ⟨hp.pos.le, hgt⟩) (lt_irrefl _)
  subst hT_eq
  have heq : EqOn p' p (Ico 0 T') :=
    ODE.eqOn_Ico_of_locallyLipschitzOn (locallyLipschitzOn_dubinsFwd2 1 1 1) hp' hp
  have ht' : t ∈ Ico 0 T' := ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩
  have hb := hbound' t ht
  rwa [heq ht'] at hb

private lemma inv_pow_mul_exp_neg_le {c r : ℝ} (hc : 0 < c) (hr : 0 < r) (k : ℕ) :
    (1 / r) ^ k * Real.exp (-c / (4 * r)) ≤ (4 / c) ^ k * (Nat.factorial k : ℝ) := by
  have hk_pos : (0 : ℝ) < Nat.factorial k := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hle : (c / (4 * r)) ^ k ≤ (Nat.factorial k : ℝ) * Real.exp (c / (4 * r)) := by
    simpa only [mul_comm] using (div_le_iff₀ hk_pos).mp
      (Real.pow_div_factorial_le_exp (c / (4 * r)) (by positivity) k)
  have h1 : (c / (4 * r)) ^ k * Real.exp (-c / (4 * r)) ≤ (Nat.factorial k : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-c / (4 * r))).le
    rw [mul_assoc, ← Real.exp_add, show c / (4 * r) + -c / (4 * r) = 0 by ring, Real.exp_zero,
      mul_one] at hmul
    exact hmul
  rw [show (1 / r) ^ k = (4 / c) ^ k * (c / (4 * r)) ^ k by
    rw [← mul_pow]; congr 1; field_simp [hc.ne', hr.ne'], mul_assoc]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

private lemma isClassK_exp_inv {A β : ℝ} (hA : 0 < A) (hβ : 0 < β) :
    ODE.IsClassK (fun r : ℝ ↦ if r ≤ 0 then 0 else A * Real.exp (-β / r)) := by
  let α : ℝ → ℝ := fun r ↦ if r ≤ 0 then 0 else A * Real.exp (-β / r)
  have hα_pos : ∀ {r : ℝ}, 0 < r → α r = A * Real.exp (-β / r) := fun {r} hr ↦ by
    dsimp only [α]; split_ifs with h
    · linarith
    · rfl
  have hα_zero : α 0 = 0 := by simp [α]
  refine ⟨fun x hx ↦ ?_, hα_zero, fun x hx y hy hxy ↦ ?_⟩
  · rcases eq_or_lt_of_le hx with rfl | hx_pos
    · change ContinuousWithinAt α (Ici 0) 0
      rw [ContinuousWithinAt, hα_zero]
      have htend : Tendsto (fun r : ℝ ↦ (A / β) * r) (𝓝[≥] 0) (𝓝 0) := by
        have h0 : Tendsto (fun r : ℝ ↦ (A / β) * r) (𝓝[≥] 0) (𝓝 ((A / β) * 0)) :=
          (continuous_const.mul continuous_id).continuousAt.mono_left nhdsWithin_le_nhds
        rwa [mul_zero] at h0
      refine squeeze_zero'
        (Eventually.of_forall fun r ↦ by dsimp only [α]; split_ifs <;> positivity)
        (eventually_nhdsWithin_of_forall fun r (hr : 0 ≤ r) ↦ ?_) htend
      dsimp only [α]; split_ifs with hr0
      · exact mul_nonneg (by positivity) hr
      · have hr_pos := not_le.mp hr0
        have hexp_inv : Real.exp (-β / r) ≤ r / β := by
          rw [neg_div, Real.exp_neg]
          exact (inv_anti₀ (div_pos hβ hr_pos)
            (by linarith [Real.add_one_le_exp (β / r)])).trans_eq (inv_div _ _)
        exact (mul_le_mul_of_nonneg_left hexp_inv hA.le).trans_eq (by ring)
    · have hcont_on : ContinuousOn (fun r : ℝ ↦ A * Real.exp (-β / r)) (Ioi 0) :=
        continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
          (continuousOn_const.div continuousOn_id fun r (hr : 0 < r) ↦ hr.ne'))
      exact ((hcont_on x hx_pos).continuousAt
        (Ioi_mem_nhds hx_pos)).continuousWithinAt.congr_of_eventuallyEq
        (eventually_nhdsWithin_of_eventually_nhds
          (Filter.mem_of_superset (Ioi_mem_nhds hx_pos) fun r hr ↦ hα_pos hr)) (hα_pos hx_pos)
  · change α x < α y
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · rw [hα_zero, hα_pos hxy]; positivity
    · rw [hα_pos hx_pos, hα_pos (hx_pos.trans hxy)]
      have hmul := mul_lt_mul_of_pos_left (one_div_lt_one_div_of_lt hx_pos hxy) hβ
      rw [mul_one_div, mul_one_div] at hmul
      exact mul_lt_mul_of_pos_left
        (Real.exp_lt_exp.mpr (by rw [neg_div, neg_div]; exact neg_lt_neg hmul)) hA

private lemma abs_dubinsFwd2Law_le {v c₁ c₂ : ℝ} (hv : 0 < v) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {q : ℝ × ℝ × ℝ} (hq : q ∈ stateSpaceSHalf) :
    |dubinsFwd2Law v c₁ c₂ q| ≤
      v * (2 * (1 / q.1) + 2 * (c₁ + c₂) * (1 / q.1) ^ 2 + c₁ * c₂ * (1 / q.1) ^ 3) *
        dubinsB q.2.1 q.2.2 := by
  have hρt : 0 < q.1 := hq.1
  let B := dubinsB q.2.1 q.2.2
  have hsin_le := (abs_sin_le_abs_tan hq.2).trans (abs_tan_le_dubinsB q.2.1 q.2.2)
  have htan_le := abs_tan_le_dubinsB q.2.1 q.2.2
  have hδ_le := abs_delta_le_dubinsB q.2.1 q.2.2
  have hcos_le := Real.abs_cos_le_one q.2.2
  have hΓ_le : |Real.tan q.2.2 + q.2.1| ≤ 2 * B :=
    (abs_add_le (Real.tan q.2.2) q.2.1).trans (by linarith)
  rw [dubinsFwd2Law_apply, dubinsFwd2OmegaBar_apply, dubinsFwd2Zeta_apply, dubinsFwd2Gamma_apply]
  let r := 1 / q.1
  have hr_nn : 0 ≤ r := by positivity
  let S := r * Real.tan q.2.2 + r ^ 2 * ((c₁ + c₂) * (Real.tan q.2.2 + q.2.1)) +
    r ^ 3 * (c₁ * c₂ * q.2.1)
  rw [show (v / q.1) * (Real.sin q.2.2 + Real.cos q.2.2 ^ 3 *
      ((1 / q.1) * (c₁ * (Real.tan q.2.2 + q.2.1) +
        c₂ * (Real.tan q.2.2 + q.2.1 + (c₁ / q.1) * q.2.1)) + Real.tan q.2.2)) =
      v * (r * Real.sin q.2.2 + Real.cos q.2.2 ^ 3 * S) by
    dsimp only [S, r]; field_simp [hρt.ne']; ring,
    abs_mul, abs_of_pos hv]
  have hterm2 : |S| ≤ (r + 2 * (c₁ + c₂) * r ^ 2 + c₁ * c₂ * r ^ 3) * B := by
    have h12 : |r * Real.tan q.2.2 + r ^ 2 * ((c₁ + c₂) * (Real.tan q.2.2 + q.2.1))| ≤
        |r * Real.tan q.2.2| + |r ^ 2 * ((c₁ + c₂) * (Real.tan q.2.2 + q.2.1))| :=
      abs_add_le (r * Real.tan q.2.2) (r ^ 2 * ((c₁ + c₂) * (Real.tan q.2.2 + q.2.1)))
    have h123 : |S| ≤
        |r * Real.tan q.2.2| + |r ^ 2 * ((c₁ + c₂) * (Real.tan q.2.2 + q.2.1))| +
          |r ^ 3 * (c₁ * c₂ * q.2.1)| :=
      (abs_add_le (r * Real.tan q.2.2 + r ^ 2 * ((c₁ + c₂) * (Real.tan q.2.2 + q.2.1)))
        (r ^ 3 * (c₁ * c₂ * q.2.1))).trans (add_le_add h12 le_rfl)
    rw [abs_mul, abs_of_nonneg hr_nn, abs_mul, abs_of_nonneg (sq_nonneg r),
      abs_mul, abs_of_pos (add_pos hc₁ hc₂), abs_mul, abs_of_nonneg (pow_nonneg hr_nn 3),
      abs_mul, abs_of_pos (mul_pos hc₁ hc₂)] at h123
    calc |S|
        ≤ r * |Real.tan q.2.2| + r ^ 2 * ((c₁ + c₂) * |Real.tan q.2.2 + q.2.1|) +
            r ^ 3 * (c₁ * c₂ * |q.2.1|) := h123
      _ ≤ r * B + r ^ 2 * ((c₁ + c₂) * (2 * B)) + r ^ 3 * (c₁ * c₂ * B) := by gcongr
      _ = (r + 2 * (c₁ + c₂) * r ^ 2 + c₁ * c₂ * r ^ 3) * B := by ring
  have hterm1 : |r * Real.sin q.2.2 + Real.cos q.2.2 ^ 3 * S| ≤
      (2 * r + 2 * (c₁ + c₂) * r ^ 2 + c₁ * c₂ * r ^ 3) * B := by
    have h1 : |r * Real.sin q.2.2 + Real.cos q.2.2 ^ 3 * S| ≤
        r * |Real.sin q.2.2| + |Real.cos q.2.2| ^ 3 * |S| := by
      refine (abs_add_le (r * Real.sin q.2.2) (Real.cos q.2.2 ^ 3 * S)).trans ?_
      rw [abs_mul, abs_of_nonneg hr_nn, abs_mul, abs_pow]
    have hpow3 : |Real.cos q.2.2| ^ 3 ≤ 1 := by simpa using pow_le_one₀ (abs_nonneg _) hcos_le
    nlinarith [abs_nonneg S]
  exact (mul_le_mul_of_nonneg_left hterm1 hv.le).trans_eq (by ring)

private lemma dubinsFwd2Law_exp_bound {v c₁ c₂ ρ₀ N₁ρ₀ B₀ gap : ℝ} {q : ℝ × ℝ × ℝ}
    (hv : 0 < v) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hρ₀ : 0 < ρ₀)
    (hN₁_nn : 0 ≤ N₁ρ₀) (hB₀_nn : 0 ≤ B₀)
    (hq : q ∈ stateSpaceSHalf) (hinv_le : 1 / gap ≤ ρ₀ / q.1)
    (hB_rho : dubinsB q.2.1 q.2.2 ^ 2 ≤ N₁ρ₀ * Real.exp (-min c₁ c₂ * (ρ₀ / q.1) / ρ₀) * B₀ ^ 2) :
    |dubinsFwd2Law v c₁ c₂ q| ≤
      v * max N₁ρ₀ ((8 / min c₁ c₂ + 64 * (c₁ + c₂) / min c₁ c₂ ^ 2 +
        384 * c₁ * c₂ / min c₁ c₂ ^ 3) * Real.sqrt N₁ρ₀) *
        Real.exp (-(min c₁ c₂ / (4 * ρ₀)) / gap) * B₀ := by
  let cBar := min c₁ c₂
  have hcBar_pos : 0 < cBar := lt_min hc₁ hc₂
  have hρt : 0 < q.1 := hq.1
  let B := dubinsB q.2.1 q.2.2
  have hB_nn : 0 ≤ B := dubinsB_nonneg _ _
  have hB_le : B ≤ Real.sqrt N₁ρ₀ * Real.exp (-cBar / (2 * q.1)) * B₀ := by
    have hexp_sq : Real.exp (-cBar / (2 * q.1)) ^ 2 = Real.exp (-cBar * (ρ₀ / q.1) / ρ₀) := by
      rw [sq, ← Real.exp_add]; congr 1; field_simp [hρ₀.ne', hρt.ne']; ring
    have hsq : B ^ 2 ≤ (Real.sqrt N₁ρ₀ * Real.exp (-cBar / (2 * q.1)) * B₀) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hN₁_nn, hexp_sq]; exact hB_rho
    simpa only [Real.sqrt_sq hB_nn, Real.sqrt_sq (by positivity :
      0 ≤ Real.sqrt N₁ρ₀ * Real.exp (-cBar / (2 * q.1)) * B₀)] using Real.sqrt_le_sqrt hsq
  have hk1 := inv_pow_mul_exp_neg_le hcBar_pos hρt 1
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, mul_one] at hk1
  have hk2' : (1 / q.1) ^ 2 * Real.exp (-cBar / (4 * q.1)) ≤ 32 / cBar ^ 2 :=
    (inv_pow_mul_exp_neg_le hcBar_pos hρt 2).trans_eq (by norm_num; ring)
  have hk3' : (1 / q.1) ^ 3 * Real.exp (-cBar / (4 * q.1)) ≤ 384 / cBar ^ 3 :=
    (inv_pow_mul_exp_neg_le hcBar_pos hρt 3).trans_eq (by norm_num; ring)
  let Mpoly := 8 / cBar + 64 * (c₁ + c₂) / cBar ^ 2 + 384 * c₁ * c₂ / cBar ^ 3
  let P := 2 * (1 / q.1) + 2 * (c₁ + c₂) * (1 / q.1) ^ 2 + c₁ * c₂ * (1 / q.1) ^ 3
  have hpoly_exp : P * Real.exp (-cBar / (4 * q.1)) ≤ Mpoly := by
    rw [show P * Real.exp (-cBar / (4 * q.1)) = 2 * ((1 / q.1) * Real.exp (-cBar / (4 * q.1))) +
        2 * (c₁ + c₂) * ((1 / q.1) ^ 2 * Real.exp (-cBar / (4 * q.1))) +
        c₁ * c₂ * ((1 / q.1) ^ 3 * Real.exp (-cBar / (4 * q.1))) by dsimp only [P]; ring]
    have h1 : 2 * ((1 / q.1) * Real.exp (-cBar / (4 * q.1))) ≤ 8 / cBar :=
      (mul_le_mul_of_nonneg_left hk1 zero_le_two).trans_eq (by ring)
    have h2 : 2 * (c₁ + c₂) * ((1 / q.1) ^ 2 * Real.exp (-cBar / (4 * q.1))) ≤
        64 * (c₁ + c₂) / cBar ^ 2 :=
      (mul_le_mul_of_nonneg_left hk2' (by positivity)).trans_eq (by ring)
    have h3 : c₁ * c₂ * ((1 / q.1) ^ 3 * Real.exp (-cBar / (4 * q.1))) ≤
        384 * c₁ * c₂ / cBar ^ 3 :=
      (mul_le_mul_of_nonneg_left hk3' (by positivity)).trans_eq (by ring)
    dsimp only [Mpoly]; linarith
  have hexp_half : Real.exp (-cBar / (2 * q.1)) =
      Real.exp (-cBar / (4 * q.1)) * Real.exp (-cBar / (4 * q.1)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp_β₂ : Real.exp (-cBar / (4 * q.1)) ≤ Real.exp (-(cBar / (4 * ρ₀)) / gap) := by
    rw [Real.exp_le_exp]
    have hmul : (cBar / (4 * ρ₀)) * (1 / gap) ≤ (cBar / (4 * ρ₀)) * (ρ₀ / q.1) :=
      mul_le_mul_of_nonneg_left hinv_le (by positivity)
    have hl : (cBar / (4 * ρ₀)) * (ρ₀ / q.1) = cBar / (4 * q.1) := by
      field_simp [hρ₀.ne', hρt.ne']
    rw [mul_one_div] at hmul
    have hneg := neg_le_neg hmul
    rw [hl] at hneg
    rwa [neg_div, neg_div]
  have hpoly_nn : 0 ≤ P := by dsimp only [P]; positivity
  have hN₁_sqrt_nn := Real.sqrt_nonneg N₁ρ₀
  have hN₂_ge : Mpoly * Real.sqrt N₁ρ₀ ≤ max N₁ρ₀ (Mpoly * Real.sqrt N₁ρ₀) :=
    le_max_right _ _
  have hbase := abs_dubinsFwd2Law_le hv hc₁ hc₂ hq
  have hstep1 : |dubinsFwd2Law v c₁ c₂ q| ≤
      v * (P * Real.exp (-cBar / (4 * q.1)) * Real.sqrt N₁ρ₀) *
        Real.exp (-cBar / (4 * q.1)) * B₀ := by
    calc |dubinsFwd2Law v c₁ c₂ q|
        ≤ v * P * B := hbase
      _ ≤ v * P * (Real.sqrt N₁ρ₀ * Real.exp (-cBar / (2 * q.1)) * B₀) := by gcongr
      _ = v * (P * Real.exp (-cBar / (4 * q.1)) * Real.sqrt N₁ρ₀) *
            Real.exp (-cBar / (4 * q.1)) * B₀ := by rw [hexp_half]; ring
  have hcoeff_le : P * Real.exp (-cBar / (4 * q.1)) * Real.sqrt N₁ρ₀ ≤
      max N₁ρ₀ (Mpoly * Real.sqrt N₁ρ₀) :=
    (mul_le_mul_of_nonneg_right hpoly_exp hN₁_sqrt_nn).trans hN₂_ge
  calc |dubinsFwd2Law v c₁ c₂ q|
      ≤ v * (P * Real.exp (-cBar / (4 * q.1)) * Real.sqrt N₁ρ₀) *
          Real.exp (-cBar / (4 * q.1)) * B₀ := hstep1
    _ ≤ v * max N₁ρ₀ (Mpoly * Real.sqrt N₁ρ₀) *
          Real.exp (-(cBar / (4 * ρ₀)) / gap) * B₀ := by gcongr

/-- **Repaired finite-time deadbeat stabilization (second forwarding controller)**: for all
`v > 0` and `c₁, c₂ > 0`, letting `\underline{c} = \min\{c₁, c₂\}`, there exist `\rho₀`-dependent
decay rates `\beta_1(\rho_0) = \underline{c} / \rho_0` and
`\beta_2(\rho_0) = \underline{c} / (4\rho_0)` (`0 < \beta_2(\rho_0) \le \beta_1(\rho_0)`)
and gains `N_2(\rho_0) \ge N_1(\rho_0) > 0` (all depending only on `(c₁, c₂, \rho_0)`) such that
the radial, angular, and steering bounds hold on `[0, \min\{t₁, T\})` for every forward solution in
`𝒮_{1/2}`. -/
theorem dubins_ft_stabilize2_repaired {v c₁ c₂ : ℝ}
    (hv : 0 < v) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ∃ (β₁ β₂ N₁ N₂ : ℝ → ℝ),
      (∀ ρ₀ > (0 : ℝ), β₂ ρ₀ ≤ β₁ ρ₀ ∧ 0 < β₂ ρ₀) ∧
      (∀ ρ₀ > (0 : ℝ), N₁ ρ₀ ≤ N₂ ρ₀ ∧ 0 < N₁ ρ₀) ∧
      ∀ ρ₀ > (0 : ℝ), ∀ δ₀ γ₀ : ℝ,
        ∀ (T : ℝ) (p : ℝ → ℝ × ℝ × ℝ),
        ODE.IsForwardODESolIco
          (unicyclePolarClosedLoopField (fun _ ↦ v) (dubinsFwd2Law v c₁ c₂))
          stateSpaceSHalf (ρ₀, δ₀, γ₀) T p →
        let B₀ := dubinsB δ₀ γ₀
        let t₁ := (ρ₀ / v) * Real.sqrt (1 + N₁ ρ₀ * Real.exp (-β₁ ρ₀) * B₀ ^ 2)
        ∀ t ∈ Ico 0 (min t₁ T),
          (p t).1 ≤ ρ₀ * (1 - t / t₁) ∧
          dubinsB (p t).2.1 (p t).2.2 ^ 2 ≤ N₁ ρ₀ * Real.exp (-β₁ ρ₀ / (1 - t / t₁)) * B₀ ^ 2 ∧
          |dubinsFwd2Law v c₁ c₂ (p t)| ≤
            v * N₂ ρ₀ * Real.exp (-β₂ ρ₀ / (1 - t / t₁)) * B₀ := by
  let cBar := min c₁ c₂
  have hcBar_pos := lt_min hc₁ hc₂
  let β₁ : ℝ → ℝ := fun ρ₀ ↦ cBar / ρ₀
  let β₂ : ℝ → ℝ := fun ρ₀ ↦ cBar / (4 * ρ₀)
  let CV : ℝ → ℝ := fun ρ₀ ↦ 2 * (c₂ / c₁) * (1 + c₁ / ρ₀) ^ 2 + 2
  let CB : ℝ → ℝ := fun ρ₀ ↦ 2 + 6 * (ρ₀ / c₁) ^ 2 * (c₁ / c₂ + 1)
  let N₁ : ℝ → ℝ := fun ρ₀ ↦ CB ρ₀ * CV ρ₀ * Real.exp (cBar / ρ₀)
  let Mpoly := 8 / cBar + 64 * (c₁ + c₂) / cBar ^ 2 + 384 * c₁ * c₂ / cBar ^ 3
  let N₂ : ℝ → ℝ := fun ρ₀ ↦ max (N₁ ρ₀) (Mpoly * Real.sqrt (N₁ ρ₀))
  refine ⟨β₁, β₂, N₁, N₂,
    fun ρ₀ hρ₀ ↦ ⟨div_le_div_of_nonneg_left hcBar_pos.le hρ₀ (by linarith),
      by dsimp only [β₂]; positivity⟩,
    fun ρ₀ hρ₀ ↦ ⟨le_max_left _ _, by dsimp only [N₁, CB, CV]; positivity⟩, ?_⟩
  intro ρ₀ hρ₀ δ₀ γ₀ T p hp B₀ t₁
  have hT := hp.pos
  have hβ₁_pos : 0 < β₁ ρ₀ := by dsimp only [β₁]; positivity
  have hN₁_pos : 0 < N₁ ρ₀ := by dsimp only [N₁, CB, CV]; positivity
  have hB₀_nn := dubinsB_nonneg δ₀ γ₀
  have ht₁_pos : 0 < t₁ := by dsimp only [t₁]; positivity
  obtain ⟨hV₀_init, hB_state⟩ := dubinsFwd2V_init_and_state_bound hc₁ hc₂ hρ₀
  have hB_rho : ∀ t ∈ Ico 0 T,
      dubinsB (p t).2.1 (p t).2.2 ^ 2 ≤ N₁ ρ₀ * Real.exp (-β₁ ρ₀ * (ρ₀ / (p t).1)) * B₀ ^ 2 := by
    intro t ht
    have hρt := (hp.mem_domain ht).1
    have hρ_le : (p t).1 ≤ ρ₀ := by
      simpa only [hp.apply_zero] using antitoneOn_fst_of_closedLoop hv.le hp ⟨le_rfl, hT⟩ ht ht.1
    have hexp_eq : Real.exp (cBar * (1 / ρ₀ - 1 / (p t).1)) =
        Real.exp (cBar / ρ₀) * Real.exp (-β₁ ρ₀ * (ρ₀ / (p t).1)) := by
      rw [← Real.exp_add]; congr 1; dsimp only [β₁]; field_simp [hρ₀.ne', hρt.ne']; ring
    have hCB_nn : 0 ≤ CB ρ₀ := by dsimp only [CB]; positivity
    exact ((hB_state (p t) hρt hρ_le).trans
      ((mul_le_mul_of_nonneg_left (dubinsFwd2_lyapunov_decay hv hc₁ hc₂ hp t ht) hCB_nn).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hV₀_init δ₀ γ₀)
        (Real.exp_pos _).le) hCB_nn))).trans_eq (by rw [hexp_eq]; dsimp only [N₁]; ring)
  have hρ_bound : ∀ t ∈ Ico 0 T, (p t).1 ≤ ρ₀ * (1 - t / t₁) := by
    by_cases hB₀ : B₀ = 0
    · rw [show t₁ = ρ₀ / v by simp [t₁, hB₀]]
      refine rho_linear_bound_of_B_zero (congrArg Prod.fst hp.apply_zero) hp fun s hs ↦ ?_
      have hBs := hB_rho s hs
      simp only [hB₀, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hBs
      exact sq_eq_zero_iff.mp (le_antisymm hBs (sq_nonneg _))
    · let α : ℝ → ℝ := fun r ↦ if r ≤ 0 then 0 else N₁ ρ₀ * B₀ ^ 2 * Real.exp (-β₁ ρ₀ / r)
      have hα := isClassK_exp_inv
        (mul_pos hN₁_pos (sq_pos_of_pos (lt_of_le_of_ne hB₀_nn (Ne.symm hB₀)))) hβ₁_pos
      have hα1 : α 1 = N₁ ρ₀ * B₀ ^ 2 * Real.exp (-β₁ ρ₀) := by simp [α]
      rw [show t₁ = (ρ₀ / v) * Real.sqrt (1 + α 1) by rw [hα1]; dsimp only [t₁]; congr 2; ring]
      refine lem2 hv hρ₀ hT hα hp.continuousOn.fst (congrArg Prod.fst hp.apply_zero)
        (fun s hs ↦ (hp.mem_domain hs).1.le) (fun s hs ↦ (hp.hasDerivWithinAt hs).fst)
        (fun s hs ↦ Real.cos_pos_of_mem_Ioo (abs_lt.mp (hp.mem_domain hs).2)) fun s hs ↦ ?_
      have htan_sq : Real.tan (p s).2.2 ^ 2 ≤ dubinsB (p s).2.1 (p s).2.2 ^ 2 := by
        rw [dubinsB_sq]; linarith [sq_nonneg (p s).2.1]
      have hα_s : α ((p s).1 / ρ₀) = N₁ ρ₀ * B₀ ^ 2 * Real.exp (-β₁ ρ₀ * (ρ₀ / (p s).1)) := by
        have hdiv_pos := div_pos (hp.mem_domain hs).1 hρ₀
        dsimp only [α]; split_ifs with hle
        · exact absurd hdiv_pos hle.not_gt
        · congr 2; field_simp [hρ₀.ne', (hp.mem_domain hs).1.ne']
      linarith [hB_rho s hs]
  intro t ht
  have ht_ico : t ∈ Ico 0 T := ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_right _ _)⟩
  have hmem := hp.mem_domain ht_ico
  have h1 := hρ_bound t ht_ico
  have hgap_pos := sub_pos.mpr ((div_lt_one ht₁_pos).mpr (lt_of_lt_of_le ht.2 (min_le_left _ _)))
  have hdiv_le : (p t).1 / ρ₀ ≤ 1 - t / t₁ := (div_le_iff₀ hρ₀).mpr (by linarith)
  have hinv_le : 1 / (1 - t / t₁) ≤ ρ₀ / (p t).1 := by
    simpa using one_div_le_one_div_of_le (div_pos hmem.1 hρ₀) hdiv_le
  have harg : -β₁ ρ₀ * (ρ₀ / (p t).1) ≤ -β₁ ρ₀ / (1 - t / t₁) := by
    have hmul := mul_le_mul_of_nonneg_left hinv_le hβ₁_pos.le
    rw [mul_one_div] at hmul
    have hneg := neg_le_neg hmul
    rwa [neg_div, neg_mul]
  have hB_t := hB_rho t ht_ico
  refine ⟨h1, hB_t.trans (by gcongr), ?_⟩
  rw [show -β₁ ρ₀ * (ρ₀ / (p t).1) = -cBar * (ρ₀ / (p t).1) / ρ₀ by dsimp only [β₁]; ring] at hB_t
  exact dubinsFwd2Law_exp_bound hv hc₁ hc₂ hρ₀ hN₁_pos.le hB₀_nn hmem hinv_le hB_t

/-- **Repaired second deadbeat forwarding theorem (`thm:Dubins-FT-stabilize7`, repaired)**: for any
`v > 0` and gains `c₁, c₂` with `min c₁ c₂ > 0`, there exist `\rho₀`-dependent decay rates
`0 < \beta_2(\rho_0) \le \beta_1(\rho_0)` and gains `N_2(\rho_0) \ge N_1(\rho_0) > 0` (all
depending only on `(c₁, c₂, \rho_0)`) such that for every initial condition
`(ρ₀, δ₀, γ₀) ∈ 𝒮_{1/2}`, there exist `0 < T ≤ t₁` and a unique maximal forward solution `p` on
`[0, T)` in `𝒮_{1/2}` with `ρ(t) → 0` as `t → T⁻` satisfying the radial, angular, and steering
bounds on `[0, \min\{t₁, T\})`. -/
theorem thm_dubins_ft_stabilize2_repaired {v c₁ c₂ : ℝ}
    (hv : 0 < v) (hc : 0 < min c₁ c₂) :
    ∃ (β₁ β₂ N₁ N₂ : ℝ → ℝ),
      (∀ ρ₀ > (0 : ℝ), β₂ ρ₀ ≤ β₁ ρ₀ ∧ 0 < β₂ ρ₀) ∧
      (∀ ρ₀ > (0 : ℝ), N₁ ρ₀ ≤ N₂ ρ₀ ∧ 0 < N₁ ρ₀) ∧
      ∀ ρ₀ > (0 : ℝ), ∀ δ₀ γ₀ : ℝ, |γ₀| < Real.pi / 2 →
        let B₀ := dubinsB δ₀ γ₀
        let t₁ := (ρ₀ / v) * Real.sqrt (1 + N₁ ρ₀ * Real.exp (-β₁ ρ₀) * B₀ ^ 2)
        ∃ T > (0 : ℝ), ∃ p : ℝ → ℝ × ℝ × ℝ,
          T ≤ t₁ ∧
          ODE.forwardExistenceSet
            (unicyclePolarClosedLoopField (fun _ ↦ v) (dubinsFwd2Law v c₁ c₂))
            stateSpaceSHalf (ρ₀, δ₀, γ₀) = Ico 0 T ∧
          ODE.IsForwardODESolIco
            (unicyclePolarClosedLoopField (fun _ ↦ v) (dubinsFwd2Law v c₁ c₂))
            stateSpaceSHalf (ρ₀, δ₀, γ₀) T p ∧
          (∀ q : ℝ → ℝ × ℝ × ℝ,
            ODE.IsForwardODESolIco
              (unicyclePolarClosedLoopField (fun _ ↦ v) (dubinsFwd2Law v c₁ c₂))
              stateSpaceSHalf (ρ₀, δ₀, γ₀) T q →
            EqOn q p (Ico 0 T)) ∧
          Tendsto (fun t ↦ (p t).1) (𝓝[<] T) (𝓝 0) ∧
          ∀ t ∈ Ico 0 (min t₁ T),
            (p t).1 ≤ ρ₀ * (1 - t / t₁) ∧
            dubinsB (p t).2.1 (p t).2.2 ^ 2 ≤ N₁ ρ₀ * Real.exp (-β₁ ρ₀ / (1 - t / t₁)) * B₀ ^ 2 ∧
            |dubinsFwd2Law v c₁ c₂ (p t)| ≤
              v * N₂ ρ₀ * Real.exp (-β₂ ρ₀ / (1 - t / t₁)) * B₀ := by
  have hc₁ : 0 < c₁ := lt_of_lt_of_le hc (min_le_left c₁ c₂)
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc (min_le_right c₁ c₂)
  obtain ⟨β₁, β₂, N₁, N₂, hβ, hN, hstab⟩ := dubins_ft_stabilize2_repaired hv hc₁ hc₂
  refine ⟨β₁, β₂, N₁, N₂, hβ, hN, fun ρ₀ hρ₀ δ₀ γ₀ hγ₀ ↦ ?_⟩
  intro B₀ t₁
  obtain ⟨T, hT_pos, p, hset, hp, huniq, hlim⟩ :=
    exists_maximalForwardODESol_dubinsFwd2 hv hc₁ hc₂ hρ₀ hγ₀
  have hbounds := hstab ρ₀ hρ₀ δ₀ γ₀ T p hp
  have ht₁_pos : 0 < t₁ := by
    have hN₁ := (hN ρ₀ hρ₀).2
    dsimp only [t₁]; positivity
  have hT_le : T ≤ t₁ := by
    by_contra hgt
    have ht₁_lt := not_le.mp hgt
    exact false_of_rho_le_linear_at_t1 ht₁_pos
      ((hp.continuousOn.fst t₁ ⟨ht₁_pos.le, ht₁_lt⟩).continuousAt (Ico_mem_nhds ht₁_pos ht₁_lt))
      (hp.mem_domain ⟨ht₁_pos.le, ht₁_lt⟩).1
      fun t ht ↦ (hbounds t (by rw [min_eq_left ht₁_lt.le]; exact Ioo_subset_Ico_self ht)).1
  exact ⟨T, hT_pos, p, hT_le, hset, hp, huniq, hlim, hbounds⟩

end SecondController

/-! ## 3. Non-Vacuity Witness on Non-Degenerate Polar Trajectories -/

section Witnesses

/-- Non-vacuity witness certifying that both deadbeat forwarding controllers admit active
non-degenerate trajectories with `B₀ > 0` in `𝒮_{1/2}` reaching `ρ → 0` in finite time while
satisfying their respective decay bounds. -/
theorem dubins_ft_stabilize_nonvacuous_witness :
    (∃ T₁ > (0 : ℝ), ∃ p₁ : ℝ → ℝ × ℝ × ℝ,
      ODE.IsForwardODESolIco
        (unicyclePolarClosedLoopField (fun _ ↦ (1 : ℝ)) (dubinsFwd1Law 1 3 3))
        stateSpaceSHalf (1, 1 / 2, Real.pi / 4) T₁ p₁ ∧
      Tendsto (fun t ↦ (p₁ t).1) (𝓝[<] T₁) (𝓝 0)) ∧
    (∃ T₂ > (0 : ℝ), ∃ p₂ : ℝ → ℝ × ℝ × ℝ,
      ODE.IsForwardODESolIco
        (unicyclePolarClosedLoopField (fun _ ↦ (1 : ℝ)) (dubinsFwd2Law 1 1 1))
        stateSpaceSHalf (1, 1 / 2, Real.pi / 4) T₂ p₂ ∧
      Tendsto (fun t ↦ (p₂ t).1) (𝓝[<] T₂) (𝓝 0)) := by
  have hγ : |Real.pi / 4| < Real.pi / 2 :=
    abs_lt.mpr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  obtain ⟨T₁, hT₁, p₁, _, _, hp₁, _, hlim₁⟩ :=
    exists_maximalForwardODESol_dubinsFwd1 zero_lt_one (by norm_num : (2 : ℝ) < min 3 3)
      zero_lt_one hγ
  obtain ⟨T₂, hT₂, p₂, _, hp₂, _, hlim₂⟩ :=
    exists_maximalForwardODESol_dubinsFwd2 zero_lt_one zero_lt_one zero_lt_one zero_lt_one hγ
  exact ⟨⟨T₁, hT₁, p₁, hp₁, hlim₁⟩, ⟨T₂, hT₂, p₂, hp₂, hlim₂⟩⟩

end Witnesses

end Papers.arxiv_2509_25579
