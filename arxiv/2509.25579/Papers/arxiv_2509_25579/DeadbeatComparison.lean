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

public import PaperLib.Analysis.ODE.ControlBarrier
public import Papers.arxiv_2509_25579.Kinematics

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Section 4 (Part 1): Deadbeat Comparison Lemmas and First Forwarding Controller

This module formalizes the first part of Section 4 ("Deadbeat Parking with Integrator Forwarding")
of Miroslav Krstić, Velimir Todorovski, Kwang Hak Kim, and Alessandro Astolfi,
*Integrator Forwading Design for Unicycles with Constant and Actuated Velocity in Polar
Coordinates*, `arXiv:2509.25579`, in Lean with standard axioms. It covers the radial
differential comparison lemmas, shared deadbeat trajectory utilities on `stateSpaceSHalf`, and the
first deadbeat forwarding controller (`\underline{c} > 2`).

## Main declarations

- **Differential comparison lemmas**:
  `Papers.arxiv_2509_25579.lem1_pow`,
  `Papers.arxiv_2509_25579.lem1_exp`,
  `Papers.arxiv_2509_25579.lem1`,
  `Papers.arxiv_2509_25579.lem2`.
- **Shared deadbeat norm and trajectory helpers**:
  `Papers.arxiv_2509_25579.dubinsB`,
  `Papers.arxiv_2509_25579.exp_decay_of_hasDerivWithinAt`,
  `Papers.arxiv_2509_25579.const_on_Ico_of_hasDerivAt_zero`,
  `Papers.arxiv_2509_25579.lyapunov_deriv_le_neg`,
  `Papers.arxiv_2509_25579.contDiffAt_stateSpaceSHalf_coords`,
  `Papers.arxiv_2509_25579.locallyLipschitzOn_stateSpaceSHalf_closedLoop`,
  `Papers.arxiv_2509_25579.continuousOn_tan_of_mem_stateSpaceSHalf`,
  `Papers.arxiv_2509_25579.antitoneOn_fst_of_closedLoop`,
  `Papers.arxiv_2509_25579.hasDerivAt_tan_of_polarForm`,
  `Papers.arxiv_2509_25579.tendsto_fst_zero_of_compact_exit`,
  `Papers.arxiv_2509_25579.rho_linear_bound_of_B_zero`,
  `Papers.arxiv_2509_25579.false_of_rho_le_linear_at_t1`.
- **First deadbeat forwarding controller (`\underline{c} > 2`)**:
  `Papers.arxiv_2509_25579.dubinsFwd1Zeta`,
  `Papers.arxiv_2509_25579.dubinsFwd1OmegaBar`,
  `Papers.arxiv_2509_25579.dubinsFwd1Law`,
  `Papers.arxiv_2509_25579.dubinsFwd1V`,
  `Papers.arxiv_2509_25579.dubins_ft_stabilize1`,
  `Papers.arxiv_2509_25579.exists_maximalForwardODESol_dubinsFwd1`,
  `Papers.arxiv_2509_25579.thm_dubins_ft_stabilize1`.

## Source correspondence (`root.tex`, `arXiv:2509.25579`)

- Lemma 1 (`\label{lem1}`, lines 613–621): `lem1_pow`, `lem1_exp`, `lem1`.
- Lemma 2 (`\label{lem2}`, lines 623–630): `lem2`.
- Equations `\eqref{eq-third-controller6}` and `B(\delta,\gamma)` (lines 652–692, 731):
  `dubinsB`, `dubinsFwd1Zeta`, `dubinsFwd1OmegaBar`, `dubinsFwd1Law`, `dubinsFwd1V`.
- Theorem 3 (`\label{thm:Dubins-FT-stabilize6}`, lines 648–742):
  `dubins_ft_stabilize1`, `exists_maximalForwardODESol_dubinsFwd1`, `thm_dubins_ft_stabilize1`.

## Formalization notes

None for the declarations in this module (see `Papers/arxiv_2509_25579/README.md` under
`## Formalization Notes` for Theorem 4 in `DeadbeatForwarding.lean`).
-/

@[expose] public section

open Filter Metric Set Topology

namespace Papers.arxiv_2509_25579

/-! ## 1. Differential Comparison Lemmas -/

section ComparisonLemmas

/-- Power-type differential comparison on `[ρ, ρ₀]`: if `0 < ρ ≤ ρ₀`, `V` is continuous on
`[ρ, ρ₀]`, and `V'(r) ≥ (a / r) V(r)` on `(ρ, ρ₀)`, then `V(ρ) ≤ V(ρ₀) (ρ / ρ₀) ^ a`
(holding for arbitrary `a : ℝ` and real-valued `V`). -/
theorem lem1_pow {a ρ ρ₀ : ℝ} (hρ : 0 < ρ) (hρ₀ : ρ ≤ ρ₀) {V V' : ℝ → ℝ}
    (hV : ContinuousOn V (Icc ρ ρ₀)) (hV' : ∀ r ∈ Ioo ρ ρ₀, HasDerivAt V (V' r) r)
    (hineq : ∀ r ∈ Ioo ρ ρ₀, (a / r) * V r ≤ V' r) : V ρ ≤ V ρ₀ * (ρ / ρ₀) ^ a := by
  have hρ₀_pos := lt_of_lt_of_le hρ hρ₀
  let g : ℝ → ℝ := fun r ↦ V r * r ^ (-a)
  have hg_mono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ρ ρ₀)
    (hV.mul (continuousOn_id.rpow_const fun r hr ↦ Or.inl (lt_of_lt_of_le hρ hr.1).ne'))
    (f' := fun r ↦ V' r * r ^ (-a) + V r * ((-a) * r ^ (-a - 1)))
    (fun r hr ↦ by
      rw [interior_Icc] at hr
      exact ((hV' r hr).mul (((hasDerivAt_id' r).rpow_const
        (Or.inl (lt_of_lt_of_le hρ hr.1.le).ne')).congr_deriv (by ring))).hasDerivWithinAt)
    fun r hr ↦ by
      rw [interior_Icc] at hr
      have hr_pos := lt_of_lt_of_le hρ hr.1.le
      rw [show r ^ (-a - 1) = r ^ (-a) * r⁻¹ by
          rw [sub_eq_add_neg, Real.rpow_add hr_pos, Real.rpow_neg_one],
        show V' r * r ^ (-a) + V r * ((-a) * (r ^ (-a) * r⁻¹)) =
          (V' r - (a / r) * V r) * r ^ (-a) by ring]
      exact mul_nonneg (sub_nonneg.mpr (hineq r hr)) (Real.rpow_nonneg hr_pos.le (-a))
  have hmul : g ρ * ρ ^ a ≤ g ρ₀ * ρ ^ a :=
    mul_le_mul_of_nonneg_right (hg_mono ⟨le_rfl, hρ₀⟩ ⟨hρ₀, le_rfl⟩ hρ₀)
      (Real.rpow_pos_of_pos hρ a).le
  rwa [show g ρ * ρ ^ a = V ρ by
      dsimp only [g]; rw [mul_assoc, ← Real.rpow_add hρ, neg_add_cancel, Real.rpow_zero, mul_one],
    show g ρ₀ * ρ ^ a = V ρ₀ * (ρ / ρ₀) ^ a by
      dsimp only [g]
      rw [Real.div_rpow hρ.le hρ₀_pos.le, Real.rpow_neg hρ₀_pos.le, div_eq_mul_inv]; ring] at hmul

/-- Exponential-type differential comparison on `[ρ, ρ₀]`: if `0 < ρ ≤ ρ₀`, `V` is continuous on
`[ρ, ρ₀]`, and `V'(r) ≥ (a / r ^ 2) V(r)` on `(ρ, ρ₀)`, then
`V(ρ) ≤ V(ρ₀) exp(a (1 / ρ₀ - 1 / ρ))` (holding for arbitrary `a : ℝ` and real-valued `V`). -/
theorem lem1_exp {a ρ ρ₀ : ℝ} (hρ : 0 < ρ) (hρ₀ : ρ ≤ ρ₀) {V V' : ℝ → ℝ}
    (hV : ContinuousOn V (Icc ρ ρ₀)) (hV' : ∀ r ∈ Ioo ρ ρ₀, HasDerivAt V (V' r) r)
    (hineq : ∀ r ∈ Ioo ρ ρ₀, (a / r ^ 2) * V r ≤ V' r) :
    V ρ ≤ V ρ₀ * Real.exp (a * (1 / ρ₀ - 1 / ρ)) := by
  let h : ℝ → ℝ := fun r ↦ V r * Real.exp (a / r)
  have hh_mono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ρ ρ₀)
    (hV.mul (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.div continuousOn_id fun r hr ↦ (lt_of_lt_of_le hρ hr.1).ne')))
    (f' := fun r ↦ V' r * Real.exp (a / r) + V r * (Real.exp (a / r) * (-a / r ^ 2)))
    (fun r hr ↦ by
      rw [interior_Icc] at hr
      exact ((hV' r hr).mul (((hasDerivAt_inv (lt_of_lt_of_le hρ hr.1.le).ne').const_mul
        a).congr_deriv (by simp [div_eq_mul_inv])).exp).hasDerivWithinAt)
    fun r hr ↦ by
      rw [interior_Icc] at hr
      rw [show V' r * Real.exp (a / r) + V r * (Real.exp (a / r) * (-a / r ^ 2)) =
        (V' r - (a / r ^ 2) * V r) * Real.exp (a / r) by ring]
      exact mul_nonneg (sub_nonneg.mpr (hineq r hr)) (Real.exp_pos _).le
  have hmul : h ρ * Real.exp (-a / ρ) ≤ h ρ₀ * Real.exp (-a / ρ) :=
    mul_le_mul_of_nonneg_right (hh_mono ⟨le_rfl, hρ₀⟩ ⟨hρ₀, le_rfl⟩ hρ₀)
      (Real.exp_pos (-a / ρ)).le
  rwa [show h ρ * Real.exp (-a / ρ) = V ρ by
      dsimp only [h]; rw [mul_assoc, ← Real.exp_add, show a / ρ + -a / ρ = 0 by ring,
        Real.exp_zero, mul_one],
    show h ρ₀ * Real.exp (-a / ρ) = V ρ₀ * Real.exp (a * (1 / ρ₀ - 1 / ρ)) by
      dsimp only [h]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring] at hmul

/-- Combined radial differential comparison lemma on `[0, ρ₀]` for both power-law and exponential
integrating factors (generalized to arbitrary `a, ρ₀ : ℝ` and real-valued `V`). -/
theorem lem1 {a ρ₀ : ℝ} {V V' : ℝ → ℝ}
    (hV : ContinuousOn V (Icc 0 ρ₀)) (hV' : ∀ r ∈ Ioo 0 ρ₀, HasDerivAt V (V' r) r) :
    ((∀ r ∈ Ioo 0 ρ₀, (a / r) * V r ≤ V' r) → ∀ ρ ∈ Ioc 0 ρ₀, V ρ ≤ V ρ₀ * (ρ / ρ₀) ^ a) ∧
    ((∀ r ∈ Ioo 0 ρ₀, (a / r ^ 2) * V r ≤ V' r) →
      ∀ ρ ∈ Ioc 0 ρ₀, V ρ ≤ V ρ₀ * Real.exp (a * (1 / ρ₀ - 1 / ρ))) :=
  ⟨fun hineq _ρ hρ ↦ lem1_pow hρ.1 hρ.2 (hV.mono (Icc_subset_Icc_left hρ.1.le))
    (fun r hr ↦ hV' r (Ioo_subset_Ioo_left hρ.1.le hr))
    (fun r hr ↦ hineq r (Ioo_subset_Ioo_left hρ.1.le hr)),
   fun hineq _ρ hρ ↦ lem1_exp hρ.1 hρ.2 (hV.mono (Icc_subset_Icc_left hρ.1.le))
    (fun r hr ↦ hV' r (Ioo_subset_Ioo_left hρ.1.le hr))
    (fun r hr ↦ hineq r (Ioo_subset_Ioo_left hρ.1.le hr))⟩

private lemma pow_decay_of_hasDerivWithinAt {T : ℝ} (hT : 0 < T) {V V' ρ ρ' : ℝ → ℝ}
    (hV_cont : ContinuousOn V (Ico 0 T)) (hρ_cont : ContinuousOn ρ (Ico 0 T))
    (hV_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt V (V' t) t)
    (hρ_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt ρ (ρ' t) t) (hρ_pos : ∀ t ∈ Ico 0 T, 0 < ρ t) (a : ℝ)
    (hineq : ∀ t ∈ Ioo 0 T, V' t * ρ t ≤ a * V t * ρ' t) :
    ∀ t ∈ Ico 0 T, V t ≤ V 0 * (ρ t / ρ 0) ^ a := by
  have hρ₀ := hρ_pos 0 ⟨le_rfl, hT⟩
  let g : ℝ → ℝ := fun t ↦ V t * (ρ t) ^ (-a)
  have hg_anti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico 0 T)
    (hV_cont.mul (hρ_cont.rpow_const fun t ht ↦ Or.inl (hρ_pos t ht).ne'))
    (f' := fun t ↦ V' t * (ρ t) ^ (-a) + V t * ((-a) * (ρ t) ^ (-a - 1) * ρ' t))
    (fun t ht ↦ by
      rw [interior_Ico] at ht
      exact ((hV_deriv t ht).mul (((hρ_deriv t ht).rpow_const
        (Or.inl (hρ_pos t (Ioo_subset_Ico_self ht)).ne')).congr_deriv (by ring))).hasDerivWithinAt)
    fun t ht ↦ by
      rw [interior_Ico] at ht
      have hρt := hρ_pos t (Ioo_subset_Ico_self ht)
      have h1 : (ρ t) ^ (-a - 1) = (ρ t) ^ (-a) * (ρ t)⁻¹ := by
        rw [sub_eq_add_neg, Real.rpow_add hρt, Real.rpow_neg_one]
      have h2 : (ρ t) ^ (-a) = ρ t * (ρ t) ^ (-a - 1) := by
        rw [h1, mul_left_comm, mul_inv_cancel₀ hρt.ne', mul_one]
      rw [show V' t * (ρ t) ^ (-a) + V t * ((-a) * (ρ t) ^ (-a - 1) * ρ' t) =
          (V' t * ρ t - a * V t * ρ' t) * (ρ t) ^ (-a - 1) by
        rw [h2]; generalize (ρ t) ^ (-a - 1) = P; ring]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hineq t ht))
        (Real.rpow_nonneg hρt.le (-a - 1))
  intro t ht
  have hρt := hρ_pos t ht
  have hmul : g t * (ρ t) ^ a ≤ g 0 * (ρ t) ^ a :=
    mul_le_mul_of_nonneg_right (hg_anti ⟨le_rfl, hT⟩ ht ht.1)
      (Real.rpow_pos_of_pos hρt a).le
  rwa [show g t * (ρ t) ^ a = V t by
      dsimp only [g]; rw [mul_assoc, ← Real.rpow_add hρt, neg_add_cancel, Real.rpow_zero, mul_one],
    show g 0 * (ρ t) ^ a = V 0 * (ρ t / ρ 0) ^ a by
      dsimp only [g]; rw [Real.div_rpow hρt.le hρ₀.le, Real.rpow_neg hρ₀.le, div_eq_mul_inv]
      ring] at hmul

/-- Time-parametrized exponential differential comparison along a positive radial trajectory
`ρ > 0` on `[0, T)`: if `V'(t) ρ(t)² ≤ a V(t) ρ'(t)`, then
`V(t) ≤ V(0) exp(a (1 / ρ(0) - 1 / ρ(t)))`. -/
theorem exp_decay_of_hasDerivWithinAt {T : ℝ} (hT : 0 < T) {V V' ρ ρ' : ℝ → ℝ}
    (hV_cont : ContinuousOn V (Ico 0 T)) (hρ_cont : ContinuousOn ρ (Ico 0 T))
    (hV_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt V (V' t) t)
    (hρ_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt ρ (ρ' t) t) (hρ_pos : ∀ t ∈ Ico 0 T, 0 < ρ t) (a : ℝ)
    (hineq : ∀ t ∈ Ioo 0 T, V' t * ρ t ^ 2 ≤ a * V t * ρ' t) :
    ∀ t ∈ Ico 0 T, V t ≤ V 0 * Real.exp (a * (1 / ρ 0 - 1 / ρ t)) := by
  let h : ℝ → ℝ := fun t ↦ V t * Real.exp (a / ρ t)
  have hh_anti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico 0 T)
    (hV_cont.mul (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.div hρ_cont fun t ht ↦ (hρ_pos t ht).ne')))
    (f' := fun t ↦ V' t * Real.exp (a / ρ t) + V t * (Real.exp (a / ρ t) * (-a * ρ' t / ρ t ^ 2)))
    (fun t ht ↦ by
      rw [interior_Ico] at ht
      exact ((hV_deriv t ht).mul ((((hρ_deriv t ht).inv
        (hρ_pos t (Ioo_subset_Ico_self ht)).ne').const_mul a).congr_deriv
        (by ring)).exp).hasDerivWithinAt)
    fun t ht ↦ by
      rw [interior_Ico] at ht
      have hρt := hρ_pos t (Ioo_subset_Ico_self ht)
      rw [show V' t * Real.exp (a / ρ t) + V t * (Real.exp (a / ρ t) * (-a * ρ' t / ρ t ^ 2)) =
          (V' t * ρ t ^ 2 - a * V t * ρ' t) * (Real.exp (a / ρ t) / ρ t ^ 2) by
        field_simp [hρt.ne']; ring]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hineq t ht))
        (div_nonneg (Real.exp_pos _).le (sq_nonneg (ρ t)))
  intro t ht
  have hmul : h t * Real.exp (-a / ρ t) ≤ h 0 * Real.exp (-a / ρ t) :=
    mul_le_mul_of_nonneg_right (hh_anti ⟨le_rfl, hT⟩ ht ht.1)
      (Real.exp_pos (-a / ρ t)).le
  rwa [show h t * Real.exp (-a / ρ t) = V t by
      dsimp only [h]; rw [mul_assoc, ← Real.exp_add, show a / ρ t + -a / ρ t = 0 by ring,
        Real.exp_zero, mul_one],
    show h 0 * Real.exp (-a / ρ t) = V 0 * Real.exp (a * (1 / ρ 0 - 1 / ρ t)) by
      dsimp only [h]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring] at hmul

/-- Any function continuous on `[0, T)` with zero derivative on `(0, T)` is constant on
`[0, T)`. -/
theorem const_on_Ico_of_hasDerivAt_zero {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ico 0 T)) (hf_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt f 0 t) :
    ∀ t ∈ Ico 0 T, f t = f 0 :=
  fun t ht ↦ le_antisymm
    (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico 0 T) hf_cont
      (fun s hs ↦ by rw [interior_Ico] at hs; exact (hf_deriv s hs).hasDerivWithinAt)
      (fun _ _ ↦ le_rfl) ⟨le_rfl, hT⟩ ht ht.1)
    (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 T) hf_cont
      (fun s hs ↦ by rw [interior_Ico] at hs; exact (hf_deriv s hs).hasDerivWithinAt)
      (fun _ _ ↦ le_rfl) ⟨le_rfl, hT⟩ ht ht.1)

/-- Deadbeat radial decay estimate: along `\dot{ρ} = -v cos γ` (`v > 0`) on `[0, T)` with
`cos(γ(t)) > 0` and `tan^2(γ(t)) ≤ α(ρ(t) / ρ₀)` for a class-`\mathcal{K}` function `α`,
`ρ(t) ≤ ρ₀ (1 - t / t₁)` on `[0, T)` where `t₁ = (ρ₀ / v) √(1 + α(1))`. -/
theorem lem2 {v ρ₀ T : ℝ} {α ρ γ : ℝ → ℝ}
    (hv : 0 < v) (hρ₀ : 0 < ρ₀) (hT : 0 < T) (hα : ODE.IsClassK α)
    (hρ_cont : ContinuousOn ρ (Ico 0 T)) (hρ_zero : ρ 0 = ρ₀) (hρ_nonneg : ∀ t ∈ Ico 0 T, 0 ≤ ρ t)
    (hρ_deriv : ∀ t ∈ Ico 0 T, HasDerivWithinAt ρ (-v * Real.cos (γ t)) (Ico 0 T) t)
    (hcos_pos : ∀ t ∈ Ico 0 T, 0 < Real.cos (γ t))
    (htan_le : ∀ t ∈ Ico 0 T, Real.tan (γ t) ^ 2 ≤ α (ρ t / ρ₀)) :
    let t₁ := (ρ₀ / v) * Real.sqrt (1 + α 1)
    ∀ t ∈ Ico 0 T, ρ t ≤ ρ₀ * (1 - t / t₁) := by
  intro t₁
  have hsqrt_pos : 0 < Real.sqrt (1 + α 1) :=
    Real.sqrt_pos.mpr (by linarith [hα.nonneg zero_le_one])
  have ht₁_pos : 0 < t₁ := by dsimp only [t₁]; positivity
  have hsub_ioo : Ioo 0 T ⊆ Ico 0 T := Ioo_subset_Ico_self
  have hρ_anti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico 0 T)
    hρ_cont
    (fun t ht ↦ by rw [interior_Ico] at ht ⊢; exact (hρ_deriv t (hsub_ioo ht)).mono hsub_ioo)
    (fun t ht ↦ by rw [interior_Ico] at ht; have hc := hcos_pos t (hsub_ioo ht); nlinarith)
  have hρ_le : ∀ s ∈ Ico 0 T, ρ s ≤ ρ₀ := fun s hs ↦ by
    simpa only [hρ_zero] using hρ_anti ⟨le_rfl, hT⟩ hs hs.1
  let g : ℝ → ℝ := fun s ↦ ρ s + (ρ₀ / t₁) * s
  have hg_cont : ContinuousOn g (Ico 0 T) :=
    hρ_cont.add (continuous_const.mul continuous_id).continuousOn
  have hg_anti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico 0 T) hg_cont
    (f' := fun s ↦ -v * Real.cos (γ s) + ρ₀ / t₁)
    (fun s hs ↦ by
      rw [interior_Ico] at hs ⊢
      have hc : HasDerivWithinAt (fun u ↦ (ρ₀ / t₁) * u) (ρ₀ / t₁) (Ioo 0 T) s := by
        simpa using ((hasDerivAt_id' s).const_mul (ρ₀ / t₁)).hasDerivWithinAt
      exact ((hρ_deriv s (hsub_ioo hs)).mono hsub_ioo).add hc)
    (fun s hs ↦ by
      rw [interior_Ico] at hs
      have hs_ico := hsub_ioo hs
      have hc_pos := hcos_pos s hs_ico
      have hα_le := hα.monotoneOn
        (div_nonneg (hρ_nonneg s hs_ico) hρ₀.le) zero_le_one
        (div_le_one_of_le₀ (hρ_le s hs_ico) hρ₀.le)
      have htan_one : Real.tan (γ s) ^ 2 + 1 = 1 / Real.cos (γ s) ^ 2 := by
        rw [Real.tan_eq_sin_div_cos]; field_simp [hc_pos.ne']; rw [Real.sin_sq_add_cos_sq]
      have hcos_sq_ge : 1 / (1 + α 1) ≤ Real.cos (γ s) ^ 2 := by
        have hle_inv : 1 / Real.cos (γ s) ^ 2 ≤ 1 + α 1 := by linarith [htan_le s hs_ico]
        simpa using one_div_le_one_div_of_le (by positivity : 0 < 1 / Real.cos (γ s) ^ 2) hle_inv
      have hcos_ge : 1 / Real.sqrt (1 + α 1) ≤ Real.cos (γ s) := by
        have hsq := Real.sqrt_le_sqrt hcos_sq_ge
        rwa [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hc_pos.le] at hsq
      rw [show ρ₀ / t₁ = v / Real.sqrt (1 + α 1) by
        dsimp only [t₁]; field_simp [hρ₀.ne', hv.ne', hsqrt_pos.ne']]
      linarith [show v / Real.sqrt (1 + α 1) ≤ v * Real.cos (γ s) by
        rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hcos_ge hv.le])
  intro t ht
  have hle := hg_anti ⟨le_rfl, hT⟩ ht ht.1
  dsimp only [g] at hle
  rw [hρ_zero, mul_zero, add_zero] at hle
  linarith [show ρ₀ - (ρ₀ / t₁) * t = ρ₀ * (1 - t / t₁) by ring]

end ComparisonLemmas

/-! ## 2. Angular Norm, Shared Helpers, and First Controller Definitions -/

section SharedHelpersAndFirstDefs

/-- Angular state norm `B(δ, γ) := √(δ² + tan² γ)`. -/
noncomputable def dubinsB (δ γ : ℝ) : ℝ := Real.sqrt (δ ^ 2 + Real.tan γ ^ 2)

/-- Defining equality for `dubinsB`. -/
theorem dubinsB_def (δ γ : ℝ) : dubinsB δ γ = Real.sqrt (δ ^ 2 + Real.tan γ ^ 2) := rfl

@[simp, grind =]
theorem dubinsB_apply (δ γ : ℝ) : dubinsB δ γ = Real.sqrt (δ ^ 2 + Real.tan γ ^ 2) := rfl

/-- First forwarding coordinate `ζ(ρ, δ, γ) := tan γ + c₁ δ`. -/
noncomputable def dubinsFwd1Zeta (c₁ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ := Real.tan p.2.2 + c₁ * p.2.1

/-- Defining equality for `dubinsFwd1Zeta`. -/
theorem dubinsFwd1Zeta_def (c₁ : ℝ) (p : ℝ × ℝ × ℝ) :
    dubinsFwd1Zeta c₁ p = Real.tan p.2.2 + c₁ * p.2.1 := rfl

@[simp, grind =]
theorem dubinsFwd1Zeta_apply (c₁ : ℝ) (p : ℝ × ℝ × ℝ) :
    dubinsFwd1Zeta c₁ p = Real.tan p.2.2 + c₁ * p.2.1 := rfl

/-- First auxiliary steering law `\bar{ω}(ρ, δ, γ) := c₁ tan γ + c₂ ζ`. -/
noncomputable def dubinsFwd1OmegaBar (c₁ c₂ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  c₁ * Real.tan p.2.2 + c₂ * dubinsFwd1Zeta c₁ p

/-- Defining equality for `dubinsFwd1OmegaBar`. -/
theorem dubinsFwd1OmegaBar_def (c₁ c₂ : ℝ) (p : ℝ × ℝ × ℝ) :
    dubinsFwd1OmegaBar c₁ c₂ p = c₁ * Real.tan p.2.2 + c₂ * dubinsFwd1Zeta c₁ p := rfl

@[simp, grind =]
theorem dubinsFwd1OmegaBar_apply (c₁ c₂ : ℝ) (p : ℝ × ℝ × ℝ) :
    dubinsFwd1OmegaBar c₁ c₂ p = c₁ * Real.tan p.2.2 + c₂ * dubinsFwd1Zeta c₁ p := rfl

/-- First deadbeat forwarding steering law
`ω(ρ, δ, γ) := (v / ρ) (sin γ + cos³ γ (c₁ tan γ + c₂ ζ))`. -/
noncomputable def dubinsFwd1Law (v c₁ c₂ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  (v / p.1) * (Real.sin p.2.2 + Real.cos p.2.2 ^ 3 * dubinsFwd1OmegaBar c₁ c₂ p)

/-- Defining equality for `dubinsFwd1Law`. -/
theorem dubinsFwd1Law_def (v c₁ c₂ : ℝ) (p : ℝ × ℝ × ℝ) : dubinsFwd1Law v c₁ c₂ p =
    (v / p.1) * (Real.sin p.2.2 + Real.cos p.2.2 ^ 3 * dubinsFwd1OmegaBar c₁ c₂ p) := rfl

@[simp, grind =]
theorem dubinsFwd1Law_apply (v c₁ c₂ : ℝ) (p : ℝ × ℝ × ℝ) :
    dubinsFwd1Law v c₁ c₂ p =
      (v / p.1) * (Real.sin p.2.2 + Real.cos p.2.2 ^ 3 * dubinsFwd1OmegaBar c₁ c₂ p) := rfl

/-- Lyapunov function `V(ρ, δ, γ) := (c₂ / c₁) ζ² + tan² γ` for the first controller. -/
noncomputable def dubinsFwd1V (c₁ c₂ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  (c₂ / c₁) * dubinsFwd1Zeta c₁ p ^ 2 + Real.tan p.2.2 ^ 2

/-- Defining equality for `dubinsFwd1V`. -/
theorem dubinsFwd1V_def (c₁ c₂ : ℝ) (p : ℝ × ℝ × ℝ) :
    dubinsFwd1V c₁ c₂ p = (c₂ / c₁) * dubinsFwd1Zeta c₁ p ^ 2 + Real.tan p.2.2 ^ 2 := rfl

@[simp, grind =]
theorem dubinsFwd1V_apply (c₁ c₂ : ℝ) (p : ℝ × ℝ × ℝ) :
    dubinsFwd1V c₁ c₂ p = (c₂ / c₁) * dubinsFwd1Zeta c₁ p ^ 2 + Real.tan p.2.2 ^ 2 := rfl

/-- Nonnegativity of `dubinsB δ γ`. -/
theorem dubinsB_nonneg (δ γ : ℝ) : 0 ≤ dubinsB δ γ := Real.sqrt_nonneg _

/-- Squared identity `dubinsB δ γ ^ 2 = δ ^ 2 + Real.tan γ ^ 2`. -/
theorem dubinsB_sq (δ γ : ℝ) : dubinsB δ γ ^ 2 = δ ^ 2 + Real.tan γ ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Domination of `|δ|` by `dubinsB δ γ`. -/
theorem abs_delta_le_dubinsB (δ γ : ℝ) : |δ| ≤ dubinsB δ γ := by
  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (Real.tan γ)])

/-- Domination of `|Real.tan γ|` by `dubinsB δ γ`. -/
theorem abs_tan_le_dubinsB (δ γ : ℝ) : |Real.tan γ| ≤ dubinsB δ γ := by
  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])

/-- For `|γ| < π / 2`, `|sin γ| ≤ |tan γ|`. -/
theorem abs_sin_le_abs_tan {γ : ℝ} (hγ : |γ| < Real.pi / 2) :
    |Real.sin γ| ≤ |Real.tan γ| := by
  have hc := Real.cos_pos_of_mem_Ioo (abs_lt.mp hγ)
  rw [Real.tan_eq_sin_div_cos, abs_div, abs_of_pos hc, div_eq_mul_inv]
  exact le_mul_of_one_le_right (abs_nonneg _) ((one_le_inv₀ hc).mpr (Real.cos_le_one γ))

/-- Quadratic lower-to-upper dissipation bound connecting the three-squares Lyapunov derivative to
`-min c₁ c₂ * V`. -/
theorem lyapunov_deriv_le_neg {v c₁ c₂ c Z G : ℝ}
    (hv : 0 ≤ v) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc : 0 ≤ c) :
    -(v * c / c₁) * ((c₂ * Z) ^ 2 + (c₁ * G) ^ 2 + (c₂ * Z + c₁ * G) ^ 2) ≤
      min c₁ c₂ * ((c₂ / c₁) * Z ^ 2 + G ^ 2) * (-v * c) := by
  have h1 : min c₁ c₂ * (c₁ * ((c₂ / c₁) * Z ^ 2 + G ^ 2)) ≤
      (c₂ * Z) ^ 2 + (c₁ * G) ^ 2 + (c₂ * Z + c₁ * G) ^ 2 := by
    have h1' : min c₁ c₂ * (c₁ * ((c₂ / c₁) * Z ^ 2 + G ^ 2)) =
        min c₁ c₂ * c₂ * Z ^ 2 + min c₁ c₂ * c₁ * G ^ 2 := by field_simp [hc₁.ne']
    have h2 : min c₁ c₂ * c₂ * Z ^ 2 ≤ (c₂ * Z) ^ 2 := (mul_pow c₂ Z 2).symm ▸
      mul_le_mul_of_nonneg_right (sq c₂ ▸ mul_le_mul_of_nonneg_right (min_le_right c₁ c₂) hc₂.le)
        (sq_nonneg _)
    have h3 : min c₁ c₂ * c₁ * G ^ 2 ≤ (c₁ * G) ^ 2 := (mul_pow c₁ G 2).symm ▸
      mul_le_mul_of_nonneg_right (sq c₁ ▸ mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) hc₁.le)
        (sq_nonneg _)
    linarith [sq_nonneg (c₂ * Z + c₁ * G)]
  rw [show min c₁ c₂ * ((c₂ / c₁) * Z ^ 2 + G ^ 2) * (-v * c) =
      -(v * c / c₁) * (min c₁ c₂ * (c₁ * ((c₂ / c₁) * Z ^ 2 + G ^ 2))) by
    field_simp [hc₁.ne']]
  exact mul_le_mul_of_nonpos_left h1 (neg_nonpos.mpr (div_nonneg (mul_nonneg hv hc) hc₁.le))

/-- Convexity of the open forward-cone polar state space `stateSpaceSHalf`. -/
theorem convex_stateSpaceSHalf : Convex ℝ stateSpaceSHalf := by
  intro p hp q hq a b ha hb hab
  simp only [mem_stateSpaceSHalf_iff, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul]
  rcases abs_lt.mp hp.2 with ⟨hp1, hp2⟩
  rcases abs_lt.mp hq.2 with ⟨hq1, hq2⟩
  refine ⟨by rcases eq_or_lt_of_le ha with rfl | ha' <;> nlinarith [hp.1, hq.1],
    abs_lt.mpr ⟨?_, ?_⟩⟩
  · have h1 : a * p.2.2 + b * q.2.2 + Real.pi / 2 =
        a * (p.2.2 + Real.pi / 2) + b * (q.2.2 + Real.pi / 2) := by
      linear_combination -(Real.pi / 2) * hab
    rcases eq_or_lt_of_le ha with rfl | ha' <;> nlinarith
  · have h1 : Real.pi / 2 - (a * p.2.2 + b * q.2.2) =
        a * (Real.pi / 2 - p.2.2) + b * (Real.pi / 2 - q.2.2) := by
      linear_combination -(Real.pi / 2) * hab
    rcases eq_or_lt_of_le ha with rfl | ha' <;> nlinarith

/-- `C¹`-regularity of the polar coordinates and trigonometric observables on `stateSpaceSHalf`. -/
theorem contDiffAt_stateSpaceSHalf_coords {p : ℝ × ℝ × ℝ} (hp : p ∈ stateSpaceSHalf) :
    ContDiffAt ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ q.1) p ∧
    ContDiffAt ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ q.2.1) p ∧
    ContDiffAt ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ Real.sin q.2.2) p ∧
    ContDiffAt ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ Real.cos q.2.2) p ∧
    ContDiffAt ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ Real.tan q.2.2) p := by
  have hsin : ContDiffAt ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ Real.sin q.2.2) p :=
    (Real.contDiff_sin.comp
      ((contDiff_snd : ContDiff ℝ 1 _).comp contDiff_snd)).contDiffAt
  have hcos_at : ContDiffAt ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ Real.cos q.2.2) p :=
    (Real.contDiff_cos.comp
      ((contDiff_snd : ContDiff ℝ 1 _).comp contDiff_snd)).contDiffAt
  refine ⟨contDiff_fst.contDiffAt, (contDiff_fst.comp contDiff_snd).contDiffAt, hsin, hcos_at, ?_⟩
  exact (hsin.div hcos_at (Real.cos_pos_of_mem_Ioo (abs_lt.mp hp.2)).ne').congr_of_eventuallyEq
    (Eventually.of_forall fun q ↦ Real.tan_eq_sin_div_cos q.2.2)

/-- Local Lipschitz continuity of any constant-velocity closed-loop polar vector field whose
steering law `ωLaw` is `C¹` on `stateSpaceSHalf`. -/
theorem locallyLipschitzOn_stateSpaceSHalf_closedLoop (v : ℝ)
    {ωLaw : (ℝ × ℝ × ℝ) → ℝ} (hω : ContDiffOn ℝ 1 ωLaw stateSpaceSHalf) :
    LocallyLipschitzOn stateSpaceSHalf (unicyclePolarClosedLoopField (fun _ ↦ v) ωLaw) := by
  have h1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ -v * Real.cos q.2.2) stateSpaceSHalf :=
    ((contDiff_const (c := -v)).mul
      (Real.contDiff_cos.comp (contDiff_snd.comp contDiff_snd))).contDiffOn
  have h2 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ v * (Real.sin q.2.2 / q.1)) stateSpaceSHalf :=
    (contDiffOn_const (c := v)).mul
      ((Real.contDiff_sin.comp (contDiff_snd.comp contDiff_snd)).contDiffOn.div
        contDiff_fst.contDiffOn fun q hq ↦ hq.1.ne')
  exact ContDiffOn.locallyLipschitzOn convex_stateSpaceSHalf (h1.prodMk (h2.prodMk (h2.sub hω)))

/-- Continuity of `t ↦ tan (p t).2.2` along any continuous trajectory in `stateSpaceSHalf`. -/
theorem continuousOn_tan_of_mem_stateSpaceSHalf {p : ℝ → ℝ × ℝ × ℝ} {s : Set ℝ}
    (hp_cont : ContinuousOn p s) (hp_mem : ∀ t ∈ s, p t ∈ stateSpaceSHalf) :
    ContinuousOn (fun t ↦ Real.tan (p t).2.2) s :=
  ((Real.continuous_sin.comp_continuousOn hp_cont.snd.snd).div
    (Real.continuous_cos.comp_continuousOn hp_cont.snd.snd)
    fun t ht ↦ (Real.cos_pos_of_mem_Ioo (abs_lt.mp (hp_mem t ht).2)).ne').congr
    fun t _ ↦ Real.tan_eq_sin_div_cos (p t).2.2

/-- Radial monotonicity: along any forward solution of constant-velocity (`v ≥ 0`) polar dynamics in
`stateSpaceSHalf`, the range coordinate `t ↦ (p t).1` is antitone on `[0, T)`. -/
theorem antitoneOn_fst_of_closedLoop {v : ℝ} (hv : 0 ≤ v)
    {ωLaw : (ℝ × ℝ × ℝ) → ℝ} {p₀ : ℝ × ℝ × ℝ} {T : ℝ} {p : ℝ → ℝ × ℝ × ℝ}
    (hp : ODE.IsForwardODESolIco (unicyclePolarClosedLoopField (fun _ ↦ v) ωLaw)
      stateSpaceSHalf p₀ T p) :
    AntitoneOn (fun t ↦ (p t).1) (Ico 0 T) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico 0 T) hp.continuousOn.fst
    (fun t ht ↦ by
      rw [interior_Ico] at ht
      exact HasDerivAt.hasDerivWithinAt (hp.hasDerivAt ht).fst)
    fun t ht ↦ by
      rw [interior_Ico] at ht
      have hc := Real.cos_pos_of_mem_Ioo (abs_lt.mp (hp.mem_domain (Ioo_subset_Ico_self ht)).2)
      change (unicyclePolarClosedLoopField (fun _ ↦ v) ωLaw (p t)).1 ≤ 0
      simp only [unicyclePolarClosedLoopField_apply, unicyclePolarField_apply]
      nlinarith

/-- Time derivative of `tan (γ(t))` under the polar feedback structure
`ω = (v / ρ)(sin γ + cos³ γ · ωBar)`. -/
theorem hasDerivAt_tan_of_polarForm {ωBar : (ℝ × ℝ × ℝ) → ℝ} {v : ℝ}
    {p₀ : ℝ × ℝ × ℝ} {T : ℝ} {p : ℝ → ℝ × ℝ × ℝ}
    (hp : ODE.IsForwardODESolIco (unicyclePolarClosedLoopField (fun _ ↦ v)
      (fun q ↦ (v / q.1) * (Real.sin q.2.2 + Real.cos q.2.2 ^ 3 * ωBar q)))
      stateSpaceSHalf p₀ T p) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s ↦ Real.tan (p s).2.2)
      (-(v * Real.cos (p t).2.2 / (p t).1) * ωBar (p t)) t := by
  have hmem := hp.mem_domain (Ioo_subset_Ico_self ht)
  have hρ := hmem.1.ne'
  have hc := (Real.cos_pos_of_mem_Ioo (abs_lt.mp hmem.2)).ne'
  refine ((Real.hasDerivAt_tan hc).comp t (hp.hasDerivAt ht).snd.snd).congr_deriv ?_
  simp only [unicyclePolarClosedLoopField_apply, unicyclePolarField_apply]
  field_simp [hc, hρ]; ring

/-- Compact-exit forcing of `ρ(t) → 0` as `t → T_max⁻` when `ρ ≤ ρ₀`, `|δ| ≤ Rδ`, and
`|tan γ| ≤ Rγ` along the maximal solution in `stateSpaceSHalf`. -/
theorem tendsto_fst_zero_of_compact_exit {T_max ρ₀ : ℝ} (hT : 0 < T_max)
    {p : ℝ → ℝ × ℝ × ℝ} (hmem : ∀ t ∈ Ico 0 T_max, p t ∈ stateSpaceSHalf)
    (hexit : ∀ K : Set (ℝ × ℝ × ℝ), IsCompact K → K ⊆ stateSpaceSHalf →
      ∃ t₀ ∈ Ico 0 T_max, ∀ t ∈ Ico t₀ T_max, p t ∉ K)
    {Rδ Rγ : ℝ} (hbound : ∀ t ∈ Ico 0 T_max,
      (p t).1 ≤ ρ₀ ∧ |(p t).2.1| ≤ Rδ ∧ |Real.tan (p t).2.2| ≤ Rγ) :
    Tendsto (fun t ↦ (p t).1) (𝓝[<] T_max) (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  by_cases hlt : ρ₀ < ε
  · filter_upwards [Ioo_mem_nhdsLT hT] with t ht
    have ht_ico := Ioo_subset_Ico_self ht
    rw [Real.dist_eq, sub_zero, abs_of_pos (hmem t ht_ico).1]
    exact (hbound t ht_ico).1.trans_lt hlt
  · push Not at hlt
    let K := Icc ε ρ₀ ×ˢ (Icc (-Rδ) Rδ ×ˢ Icc (-(Real.arctan Rγ)) (Real.arctan Rγ))
    obtain ⟨t₀, ht₀, hout⟩ := hexit K (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
      fun q hq ↦ ⟨lt_of_lt_of_le hε hq.1.1, abs_lt.mpr
        ⟨(neg_lt_neg (Real.arctan_lt_pi_div_two Rγ)).trans_le hq.2.2.1,
          hq.2.2.2.trans_lt (Real.arctan_lt_pi_div_two Rγ)⟩⟩
    filter_upwards [Ioo_mem_nhdsLT ht₀.2] with t ht
    have ht_ico : t ∈ Ico 0 T_max := ⟨ht₀.1.trans ht.1.le, ht.2⟩
    have hb := hbound t ht_ico
    have hγ_mem : (p t).2.2 ∈ Icc (-(Real.arctan Rγ)) (Real.arctan Rγ) := by
      rcases abs_lt.mp (hmem t ht_ico).2 with ⟨hlo, hhi⟩
      rcases abs_le.mp hb.2.2 with ⟨htan_lo, htan_hi⟩
      rw [← Real.arctan_tan hlo hhi]
      exact ⟨by simpa only [Real.arctan_neg] using Real.arctan_strictMono.monotone htan_lo,
        Real.arctan_strictMono.monotone htan_hi⟩
    have hρ_lt : (p t).1 < ε := by
      by_contra hge; exact hout t ⟨ht.1.le, ht.2⟩ ⟨⟨not_lt.mp hge, hb.1⟩, abs_le.mp hb.2.1, hγ_mem⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (hmem t ht_ico).1]; exact hρ_lt

/-- Exact linear decay `ρ(t) ≤ ρ₀ (1 - t / (ρ₀ / v))` on `[0, T)` whenever `B(δ(s), γ(s)) = 0`
along the trajectory (`sin γ = 0`, `cos γ = 1`). -/
theorem rho_linear_bound_of_B_zero {v ρ₀ T : ℝ} {ωLaw : (ℝ × ℝ × ℝ) → ℝ}
    {p₀ : ℝ × ℝ × ℝ} {p : ℝ → ℝ × ℝ × ℝ} (hp0 : (p 0).1 = ρ₀)
    (hp : ODE.IsForwardODESolIco (unicyclePolarClosedLoopField (fun _ ↦ v) ωLaw)
      stateSpaceSHalf p₀ T p)
    (hB_zero : ∀ s ∈ Ico 0 T, dubinsB (p s).2.1 (p s).2.2 = 0) :
    ∀ t ∈ Ico 0 T, (p t).1 ≤ ρ₀ * (1 - t / (ρ₀ / v)) := by
  let g : ℝ → ℝ := fun s ↦ (p s).1 + v * s
  have hg_cont : ContinuousOn g (Ico 0 T) :=
    hp.continuousOn.fst.add (continuous_const.mul continuous_id).continuousOn
  have hg_anti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico 0 T) hg_cont
    (f' := fun s ↦ -v * Real.cos (p s).2.2 + v)
    (fun s hs ↦ by
      rw [interior_Ico] at hs
      have h1 : HasDerivAt (fun u ↦ (p u).1) (-v * Real.cos (p s).2.2) s :=
        (hp.hasDerivAt hs).fst
      have h2 : HasDerivAt (fun u ↦ v * u) v s := by
        simpa using (hasDerivAt_id' s).const_mul v
      exact (h1.add h2).hasDerivWithinAt)
    fun s hs ↦ by
      rw [interior_Ico] at hs
      have hs_ico := Ioo_subset_Ico_self hs
      have htan0 : Real.tan (p s).2.2 = 0 :=
        abs_eq_zero.mp (le_antisymm (hB_zero s hs_ico ▸ abs_tan_le_dubinsB _ _) (abs_nonneg _))
      have hcos_pos := Real.cos_pos_of_mem_Ioo (abs_lt.mp (hp.mem_domain hs_ico).2)
      have hsin0 : Real.sin (p s).2.2 = 0 :=
        (div_eq_zero_iff.mp (Real.tan_eq_sin_div_cos _ ▸ htan0)).resolve_right hcos_pos.ne'
      have hcos1 : Real.cos (p s).2.2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq (p s).2.2]
      rw [hcos1]; linarith
  intro t ht
  have hle := hg_anti ⟨le_rfl, hp.pos⟩ ht ht.1
  dsimp only [g] at hle
  rw [hp0, mul_zero, add_zero] at hle
  have hρ₀ : 0 < ρ₀ := hp0 ▸ (hp.mem_domain ⟨le_rfl, hp.pos⟩).1
  linarith [show ρ₀ - v * t = ρ₀ * (1 - t / (ρ₀ / v)) by field_simp [hρ₀.ne']]

/-- Contradiction when a positive continuous range coordinate `ρ` satisfies `ρ(t) ≤ ρ₀ (1 - t/t₁)`
on `(0, t₁)` while remaining positive at `t₁`. -/
theorem false_of_rho_le_linear_at_t1 {ρ₀ t₁ : ℝ} {ρ : ℝ → ℝ}
    (ht₁_pos : 0 < t₁) (hcont : ContinuousAt ρ t₁) (hρ_pos : 0 < ρ t₁)
    (hbound : ∀ t ∈ Ioo 0 t₁, ρ t ≤ ρ₀ * (1 - t / t₁)) : False := by
  have hlim2 : Tendsto (fun t ↦ ρ₀ * (1 - t / t₁)) (𝓝[<] t₁) (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ ↦ ρ₀ * (1 - t / t₁)) (𝓝 t₁) (𝓝 (ρ₀ * (1 - t₁ / t₁))) :=
      (continuous_const.mul
        (continuous_const.sub (continuous_id.div_const t₁))).continuousAt.tendsto
    rw [div_self ht₁_pos.ne', sub_self, mul_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  linarith [tendsto_le_of_eventuallyLE (hcont.tendsto.mono_left nhdsWithin_le_nhds) hlim2
    (by filter_upwards [Ioo_mem_nhdsLT ht₁_pos] with t ht; exact hbound t ht)]

end SharedHelpersAndFirstDefs

/-! ## 3. First Deadbeat Forwarding Controller (`\underline{c} > 2`) -/

section FirstController

private lemma dubinsFwd1V_lower_bound {c₁ c₂ : ℝ} (hc₁ : 2 < c₁) (hc₂ : 2 < c₂) (δ u : ℝ) :
    (3 / 4 : ℝ) * (δ ^ 2 + u ^ 2) ≤ (c₂ / c₁) * (u + c₁ * δ) ^ 2 + u ^ 2 := by
  have hc₁_pos : 0 < c₁ := by linarith
  have hc₂_gt :=
    mul_le_mul_of_nonneg_right (by linarith : (8 : ℝ) ≤ 4 * c₂) (sq_nonneg (u + c₁ * δ))
  have hid : (8 + c₁) * (8 * (u + c₁ * δ) ^ 2 + c₁ * u ^ 2 - 3 * c₁ * δ ^ 2) =
      ((8 + c₁) * u + 8 * c₁ * δ) ^ 2 + c₁ * (8 * (c₁ - 2) ^ 2 + 29 * (c₁ - 2) + 2) * δ ^ 2 := by
    ring
  have hpos1 : 0 < 8 + c₁ := by linarith
  have hpos2 : 0 ≤ ((8 + c₁) * u + 8 * c₁ * δ) ^ 2 +
      c₁ * (8 * (c₁ - 2) ^ 2 + 29 * (c₁ - 2) + 2) * δ ^ 2 := by positivity
  have hcore : 3 * c₁ * (δ ^ 2 + u ^ 2) ≤ 8 * (u + c₁ * δ) ^ 2 + 4 * c₁ * u ^ 2 := by nlinarith
  field_simp [hc₁_pos.ne']; linarith

private lemma dubinsFwd1V_upper_bound {c₁ c₂ : ℝ} (hc₁ : 2 < c₁) (hc₂ : 2 < c₂) (δ u : ℝ) :
    (c₂ / c₁) * (u + c₁ * δ) ^ 2 + u ^ 2 ≤ (3 / 2 : ℝ) * c₁ * c₂ * (δ ^ 2 + u ^ 2) := by
  have hc₁_pos : 0 < c₁ := by linarith
  have hc₂_pos : 0 < c₂ := by linarith
  let a := c₁ - 2
  let b := c₂ - 2
  have ha : 0 < a := by dsimp [a]; linarith
  have hb : 0 < b := by dsimp [b]; linarith
  have hid : c₂ * ((3 * c₁ ^ 2 * c₂ - 2 * c₁ - 2 * c₂) * u ^ 2 - 4 * c₁ * c₂ * u * δ +
      c₁ ^ 2 * c₂ * δ ^ 2) = (c₁ * c₂ * δ - 2 * c₂ * u) ^ 2 +
      (2 + b) * (8 + 22 * a + 6 * a ^ 2 + 6 * b + 12 * a * b + 3 * a ^ 2 * b) * u ^ 2 := by
    dsimp [a, b]; ring
  have hnonneg : 0 ≤ (c₁ * c₂ * δ - 2 * c₂ * u) ^ 2 +
      (2 + b) * (8 + 22 * a + 6 * a ^ 2 + 6 * b + 12 * a * b + 3 * a ^ 2 * b) * u ^ 2 := by
    positivity
  have hquad : 0 ≤ (3 * c₁ ^ 2 * c₂ - 2 * c₁ - 2 * c₂) * u ^ 2 - 4 * c₁ * c₂ * u * δ +
      c₁ ^ 2 * c₂ * δ ^ 2 := by nlinarith
  field_simp [hc₁_pos.ne']; linarith

private lemma locallyLipschitzOn_dubinsFwd1 (v c₁ c₂ : ℝ) :
    LocallyLipschitzOn stateSpaceSHalf
      (unicyclePolarClosedLoopField (fun _ ↦ v) (dubinsFwd1Law v c₁ c₂)) :=
  locallyLipschitzOn_stateSpaceSHalf_closedLoop v fun p hp ↦ by
    obtain ⟨hfst, hδ, hsin, hcos, htan⟩ := contDiffAt_stateSpaceSHalf_coords hp
    have hc₁_c : ContDiffAt ℝ 1 (fun _ : ℝ × ℝ × ℝ ↦ c₁) p := contDiffAt_const
    exact (((contDiffAt_const (c := v)).div hfst hp.1.ne').mul (hsin.add ((hcos.pow 3).mul
      ((hc₁_c.mul htan).add
        ((contDiffAt_const (c := c₂)).mul (htan.add (hc₁_c.mul hδ))))))).contDiffWithinAt

private lemma dubinsFwd1_lyapunov_decay {v c₁ c₂ ρ₀ δ₀ γ₀ T : ℝ} {p : ℝ → ℝ × ℝ × ℝ}
    (hv : 0 < v) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hp : ODE.IsForwardODESolIco
      (unicyclePolarClosedLoopField (fun _ ↦ v) (dubinsFwd1Law v c₁ c₂))
      stateSpaceSHalf (ρ₀, δ₀, γ₀) T p) :
    ∀ t ∈ Ico 0 T,
      dubinsFwd1V c₁ c₂ (p t) ≤
        dubinsFwd1V c₁ c₂ (ρ₀, δ₀, γ₀) * ((p t).1 / ρ₀) ^ (min c₁ c₂) := by
  have hT := hp.pos
  let ρ : ℝ → ℝ := fun t ↦ (p t).1
  let V : ℝ → ℝ := fun t ↦ dubinsFwd1V c₁ c₂ (p t)
  let V' : ℝ → ℝ := fun t ↦ -(v * Real.cos (p t).2.2 / (c₁ * (p t).1)) *
    ((c₂ * dubinsFwd1Zeta c₁ (p t)) ^ 2 + (c₁ * Real.tan (p t).2.2) ^ 2 +
      (c₂ * dubinsFwd1Zeta c₁ (p t) + c₁ * Real.tan (p t).2.2) ^ 2)
  have htan_cont : ContinuousOn (fun t ↦ Real.tan (p t).2.2) (Ico 0 T) :=
    continuousOn_tan_of_mem_stateSpaceSHalf hp.continuousOn fun t ht ↦ hp.mem_domain ht
  have hV_cont : ContinuousOn V (Ico 0 T) :=
    ((continuousOn_const (c := c₂ / c₁)).mul
      ((htan_cont.add ((continuousOn_const (c := c₁)).mul hp.continuousOn.snd.fst)).pow 2)).add
      (htan_cont.pow 2)
  have hV_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt V (V' t) t := fun t ht ↦ by
    have hmem := hp.mem_domain (Ioo_subset_Ico_self ht)
    have hρt := hmem.1.ne'
    have hct := (Real.cos_pos_of_mem_Ioo (abs_lt.mp hmem.2)).ne'
    have htan_d : HasDerivAt (fun s ↦ Real.tan (p s).2.2)
        (-(v * Real.cos (p t).2.2 / (p t).1) * dubinsFwd1OmegaBar c₁ c₂ (p t)) t := by
      simpa only [dubinsFwd1Law_apply] using hasDerivAt_tan_of_polarForm hp ht
    have hδ_d : HasDerivAt (fun s ↦ (p s).2.1) (v * (Real.sin (p t).2.2 / (p t).1)) t :=
      (hp.hasDerivAt ht).snd.fst
    have hζ_d : HasDerivAt (fun s ↦ dubinsFwd1Zeta c₁ (p s))
        (-(v * Real.cos (p t).2.2 / (p t).1) * (c₂ * dubinsFwd1Zeta c₁ (p t))) t := by
      refine (htan_d.add (hδ_d.const_mul c₁)).congr_deriv ?_
      simp only [dubinsFwd1OmegaBar_apply, Real.tan_eq_sin_div_cos]; field_simp [hct, hρt]; ring
    refine (((hζ_d.pow 2).const_mul (c₂ / c₁)).add (htan_d.pow 2)).congr_deriv (by
      dsimp only [V', dubinsFwd1OmegaBar]; field_simp [hc₁.ne', hρt]
      simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat]; ring)
  have hdec := pow_decay_of_hasDerivWithinAt hT hV_cont hp.continuousOn.fst hV_deriv
    (fun t ht ↦ (hp.hasDerivAt ht).fst) (fun t ht ↦ (hp.mem_domain ht).1) (min c₁ c₂)
    fun t ht ↦ by
      have hmem := hp.mem_domain (Ioo_subset_Ico_self ht)
      have hρt := hmem.1
      have hct := Real.cos_pos_of_mem_Ioo (abs_lt.mp hmem.2)
      let Z := dubinsFwd1Zeta c₁ (p t)
      let u := Real.tan (p t).2.2
      simp only [unicyclePolarClosedLoopField_apply, unicyclePolarField_apply]
      change V' t * (p t).1 ≤ min c₁ c₂ * V t * (-v * Real.cos (p t).2.2)
      dsimp only [V', V, dubinsFwd1V]
      have hid : -(v * Real.cos (p t).2.2 / (c₁ * (p t).1)) *
          ((c₂ * Z) ^ 2 + (c₁ * u) ^ 2 + (c₂ * Z + c₁ * u) ^ 2) * (p t).1 =
          -(v * Real.cos (p t).2.2 / c₁) *
            ((c₂ * Z) ^ 2 + (c₁ * u) ^ 2 + (c₂ * Z + c₁ * u) ^ 2) := by field_simp [hρt.ne']
      exact hid.trans_le (lyapunov_deriv_le_neg hv.le hc₁ hc₂ hct.le)
  intro t ht
  simpa only [V, ρ, hp.apply_zero] using hdec t ht

private lemma dubinsFwd1Law_pow_bound {v c₁ c₂ ρ₀ B₀ gap : ℝ} {q : ℝ × ℝ × ℝ}
    (hv : 0 < v) (hc₁_pos : 0 < c₁) (hc₂_pos : 0 < c₂) (hρ₀ : 0 < ρ₀)
    (hB₀_nn : 0 ≤ B₀) (hcBar : 2 < min c₁ c₂) (hq : q ∈ stateSpaceSHalf)
    (hdiv_le : q.1 / ρ₀ ≤ gap)
    (hB_rho : dubinsB q.2.1 q.2.2 ^ 2 ≤ 2 * c₁ * c₂ * (q.1 / ρ₀) ^ min c₁ c₂ * B₀ ^ 2) :
    |dubinsFwd1Law v c₁ c₂ q| ≤
      (v / ρ₀) * (1 + c₁ + c₂ + c₁ * c₂) * Real.sqrt (2 * c₁ * c₂) *
        gap ^ (min c₁ c₂ / 2 - 1) * B₀ := by
  let cBar := min c₁ c₂
  have hρt_pos : 0 < q.1 := hq.1
  have hdiv_pos := div_pos hρt_pos hρ₀
  let B := dubinsB q.2.1 q.2.2
  have hB_nn : 0 ≤ B := dubinsB_nonneg _ _
  have hB_le_rho : B ≤ Real.sqrt (2 * c₁ * c₂) * (q.1 / ρ₀) ^ (cBar / 2) * B₀ := by
    have hrpow_sq : ((q.1 / ρ₀) ^ (cBar / 2)) ^ 2 = (q.1 / ρ₀) ^ cBar := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hdiv_pos.le]; norm_num
    have hsq : B ^ 2 ≤ (Real.sqrt (2 * c₁ * c₂) * (q.1 / ρ₀) ^ (cBar / 2) * B₀) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), hrpow_sq]; exact hB_rho
    simpa only [Real.sqrt_sq hB_nn, Real.sqrt_sq (by positivity :
      0 ≤ Real.sqrt (2 * c₁ * c₂) * (q.1 / ρ₀) ^ (cBar / 2) * B₀)] using Real.sqrt_le_sqrt hsq
  have hsin_le := (abs_sin_le_abs_tan hq.2).trans (abs_tan_le_dubinsB q.2.1 q.2.2)
  have htan_le : |Real.tan q.2.2| ≤ B := abs_tan_le_dubinsB q.2.1 q.2.2
  have hδ_le : |q.2.1| ≤ B := abs_delta_le_dubinsB q.2.1 q.2.2
  have hcos_le := Real.abs_cos_le_one q.2.2
  have hζ_abs : |Real.tan q.2.2 + c₁ * q.2.1| ≤ (1 + c₁) * B := by
    have hcδ : |c₁ * q.2.1| ≤ c₁ * B := by
      rw [abs_mul, abs_of_pos hc₁_pos]
      exact mul_le_mul_of_nonneg_left hδ_le hc₁_pos.le
    have h1 := (abs_add_le (Real.tan q.2.2) (c₁ * q.2.1)).trans (add_le_add htan_le hcδ)
    linarith
  have homega_bar : |dubinsFwd1OmegaBar c₁ c₂ q| ≤ (c₁ + c₂ + c₁ * c₂) * B := by
    simp only [dubinsFwd1OmegaBar_apply, dubinsFwd1Zeta_apply]
    have hct : |c₁ * Real.tan q.2.2| ≤ c₁ * B := by
      rw [abs_mul, abs_of_pos hc₁_pos]
      exact mul_le_mul_of_nonneg_left htan_le hc₁_pos.le
    have hcζ : |c₂ * (Real.tan q.2.2 + c₁ * q.2.1)| ≤ c₂ * ((1 + c₁) * B) := by
      rw [abs_mul, abs_of_pos hc₂_pos]
      exact mul_le_mul_of_nonneg_left hζ_abs hc₂_pos.le
    have h1 :=
      (abs_add_le (c₁ * Real.tan q.2.2) (c₂ * (Real.tan q.2.2 + c₁ * q.2.1))).trans
        (add_le_add hct hcζ)
    nlinarith [hc₁_pos, hc₂_pos]
  have hinner : |Real.sin q.2.2 + Real.cos q.2.2 ^ 3 * dubinsFwd1OmegaBar c₁ c₂ q| ≤
      (1 + c₁ + c₂ + c₁ * c₂) * B := by
    have hpow3 : |Real.cos q.2.2| ^ 3 ≤ 1 := by simpa using pow_le_one₀ (abs_nonneg _) hcos_le
    have hmul3 : |Real.cos q.2.2 ^ 3 * dubinsFwd1OmegaBar c₁ c₂ q| ≤
        |dubinsFwd1OmegaBar c₁ c₂ q| := by
      rw [abs_mul, abs_pow]
      exact mul_le_of_le_one_left (abs_nonneg _) hpow3
    have h1 : |Real.sin q.2.2 + Real.cos q.2.2 ^ 3 * dubinsFwd1OmegaBar c₁ c₂ q| ≤
        |Real.sin q.2.2| + |dubinsFwd1OmegaBar c₁ c₂ q| :=
      (abs_add_le (Real.sin q.2.2) (Real.cos q.2.2 ^ 3 * dubinsFwd1OmegaBar c₁ c₂ q)).trans
        (add_le_add le_rfl hmul3)
    linarith [homega_bar, hsin_le]
  have hlaw_le : |dubinsFwd1Law v c₁ c₂ q| ≤ (v / q.1) * (1 + c₁ + c₂ + c₁ * c₂) * B := by
    rw [dubinsFwd1Law_apply, abs_mul, abs_of_pos (div_pos hv hρt_pos)]
    linarith [mul_le_mul_of_nonneg_left hinner (div_pos hv hρt_pos).le]
  have hsplit : (q.1 / ρ₀) ^ (cBar / 2) = (q.1 / ρ₀) * (q.1 / ρ₀) ^ (cBar / 2 - 1) := by
    conv_lhs => rw [show cBar / 2 = 1 + (cBar / 2 - 1) by ring, Real.rpow_add hdiv_pos,
      Real.rpow_one]
  have hpow_sub : (q.1 / ρ₀) ^ (cBar / 2 - 1) ≤ gap ^ (min c₁ c₂ / 2 - 1) :=
    Real.rpow_le_rpow hdiv_pos.le hdiv_le (by change 0 ≤ min c₁ c₂ / 2 - 1; linarith)
  let C := (1 + c₁ + c₂ + c₁ * c₂) * Real.sqrt (2 * c₁ * c₂)
  have hstep1 : |dubinsFwd1Law v c₁ c₂ q| ≤
      (v / q.1) * (1 + c₁ + c₂ + c₁ * c₂) *
        (Real.sqrt (2 * c₁ * c₂) * (q.1 / ρ₀) ^ (cBar / 2) * B₀) := by
    calc |dubinsFwd1Law v c₁ c₂ q|
        ≤ (v / q.1) * (1 + c₁ + c₂ + c₁ * c₂) * B := hlaw_le
      _ ≤ (v / q.1) * (1 + c₁ + c₂ + c₁ * c₂) *
            (Real.sqrt (2 * c₁ * c₂) * (q.1 / ρ₀) ^ (cBar / 2) * B₀) := by gcongr
  have hstep2 : (v / q.1) * (1 + c₁ + c₂ + c₁ * c₂) *
        (Real.sqrt (2 * c₁ * c₂) * (q.1 / ρ₀) ^ (cBar / 2) * B₀) =
      (v / ρ₀) * (1 + c₁ + c₂ + c₁ * c₂) * Real.sqrt (2 * c₁ * c₂) *
        (q.1 / ρ₀) ^ (cBar / 2 - 1) * B₀ := by
    rw [show (v / q.1) * (1 + c₁ + c₂ + c₁ * c₂) *
        (Real.sqrt (2 * c₁ * c₂) * (q.1 / ρ₀) ^ (cBar / 2) * B₀) =
        C * ((v / q.1) * (q.1 / ρ₀) ^ (cBar / 2)) * B₀ by dsimp only [C]; ring, hsplit]
    dsimp only [C]; field_simp [hρt_pos.ne', hρ₀.ne']
  exact (hstep1.trans_eq hstep2).trans (by gcongr)

/-- **Finite-time deadbeat stabilization (first forwarding controller)**: for `v > 0` and
`min c₁ c₂ > 2`, every forward trajectory `(ρ, δ, γ)` in `𝒮_{1/2}` satisfies the linear radial
decay bound, the power-law angular bound `B²(t) ≤ 2 c₁ c₂ (1 - t / t₁)^{\underline{c}} B₀²`,
and the steering bound
`|ω(t)| ≤ (v / ρ₀)(1 + c₁ + c₂ + c₁ c₂) √(2 c₁ c₂) (1 - t / t₁)^{\underline{c}/2 - 1} B₀`
for all `t ∈ [0, \min\{t₁, T\})`. -/
theorem dubins_ft_stabilize1 {v c₁ c₂ ρ₀ δ₀ γ₀ T : ℝ} {p : ℝ → ℝ × ℝ × ℝ}
    (hv : 0 < v) (hc : 2 < min c₁ c₂) (hρ₀ : 0 < ρ₀)
    (hp : ODE.IsForwardODESolIco
      (unicyclePolarClosedLoopField (fun _ ↦ v) (dubinsFwd1Law v c₁ c₂))
      stateSpaceSHalf (ρ₀, δ₀, γ₀) T p) :
    let cBar := min c₁ c₂
    let B₀ := dubinsB δ₀ γ₀
    let t₁ := (ρ₀ / v) * Real.sqrt (1 + 2 * c₁ * c₂ * B₀ ^ 2)
    ∀ t ∈ Ico 0 (min t₁ T),
      (p t).1 ≤ ρ₀ * (1 - t / t₁) ∧
      dubinsB (p t).2.1 (p t).2.2 ^ 2 ≤ 2 * c₁ * c₂ * (1 - t / t₁) ^ cBar * B₀ ^ 2 ∧
      |dubinsFwd1Law v c₁ c₂ (p t)| ≤
        (v / ρ₀) * (1 + c₁ + c₂ + c₁ * c₂) * Real.sqrt (2 * c₁ * c₂) *
          (1 - t / t₁) ^ (cBar / 2 - 1) * B₀ := by
  intro cBar B₀ t₁
  have hc₁ := lt_of_lt_of_le hc (min_le_left c₁ c₂)
  have hc₂ := lt_of_lt_of_le hc (min_le_right c₁ c₂)
  have hc₁_pos : 0 < c₁ := by linarith
  have hc₂_pos : 0 < c₂ := by linarith
  have hcBar_pos : 0 < cBar := by dsimp only [cBar]; linarith
  have hT := hp.pos
  have hB₀_nn : 0 ≤ B₀ := dubinsB_nonneg δ₀ γ₀
  have ht₁_pos : 0 < t₁ := by dsimp only [t₁]; positivity
  have hV_dec := dubinsFwd1_lyapunov_decay hv hc₁_pos hc₂_pos hp
  have hB_rho : ∀ t ∈ Ico 0 T,
      dubinsB (p t).2.1 (p t).2.2 ^ 2 ≤ 2 * c₁ * c₂ * ((p t).1 / ρ₀) ^ cBar * B₀ ^ 2 := by
    intro t ht
    have hlow := dubinsFwd1V_lower_bound hc₁ hc₂ (p t).2.1 (Real.tan (p t).2.2)
    have hup := dubinsFwd1V_upper_bound hc₁ hc₂ δ₀ (Real.tan γ₀)
    have hVt := hV_dec t ht
    have hpow_nn := Real.rpow_nonneg (div_nonneg (hp.mem_domain ht).1.le hρ₀.le) cBar
    rw [dubinsB_sq, dubinsB_sq]
    dsimp only [dubinsFwd1V, dubinsFwd1Zeta] at hVt
    linarith [mul_le_mul_of_nonneg_right hup hpow_nn]
  have hρ_bound : ∀ t ∈ Ico 0 T, (p t).1 ≤ ρ₀ * (1 - t / t₁) := by
    by_cases hB₀ : B₀ = 0
    · rw [show t₁ = ρ₀ / v by simp [t₁, hB₀]]
      refine rho_linear_bound_of_B_zero (congrArg Prod.fst hp.apply_zero) hp fun s hs ↦ ?_
      have hBs := hB_rho s hs
      simp only [hB₀, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hBs
      exact sq_eq_zero_iff.mp (le_antisymm hBs (sq_nonneg _))
    · let α : ℝ → ℝ := fun r ↦ 2 * c₁ * c₂ * B₀ ^ 2 * r ^ cBar
      have hα : ODE.IsClassK α :=
        ⟨continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hcBar_pos.le),
          by dsimp only [α]; rw [Real.zero_rpow hcBar_pos.ne', mul_zero],
          fun x hx y hy hxy ↦ mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hx hxy hcBar_pos)
            (by positivity)⟩
      rw [show t₁ = (ρ₀ / v) * Real.sqrt (1 + α 1) by simp only [t₁, α, Real.one_rpow, mul_one]]
      exact lem2 hv hρ₀ hT hα hp.continuousOn.fst (congrArg Prod.fst hp.apply_zero)
        (fun s hs ↦ (hp.mem_domain hs).1.le) (fun s hs ↦ (hp.hasDerivWithinAt hs).fst)
        (fun s hs ↦ Real.cos_pos_of_mem_Ioo (abs_lt.mp (hp.mem_domain hs).2))
        fun s hs ↦ (show Real.tan (p s).2.2 ^ 2 ≤ dubinsB (p s).2.1 (p s).2.2 ^ 2 by
          rw [dubinsB_sq]; linarith [sq_nonneg (p s).2.1]).trans
          (by dsimp only [α]; linarith [hB_rho s hs])
  intro t ht
  have ht_ico : t ∈ Ico 0 T := ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_right _ _)⟩
  have h1 := hρ_bound t ht_ico
  have hdiv_le : (p t).1 / ρ₀ ≤ 1 - t / t₁ := (div_le_iff₀ hρ₀).mpr (by linarith)
  have hpow_le := Real.rpow_le_rpow (div_pos (hp.mem_domain ht_ico).1 hρ₀).le hdiv_le hcBar_pos.le
  exact ⟨h1, (hB_rho t ht_ico).trans (by gcongr),
    dubinsFwd1Law_pow_bound hv hc₁_pos hc₂_pos hρ₀ hB₀_nn hc (hp.mem_domain ht_ico)
      hdiv_le (hB_rho t ht_ico)⟩

/-- **Maximal finite-time existence and deadbeat convergence (first controller)**: for `v > 0`,
`min c₁ c₂ > 2`, and `(ρ₀, δ₀, γ₀) ∈ 𝒮_{1/2}`, there exist a unique maximal forward solution `p`
on `[0, T_max)` (`0 < T_max ≤ t₁`) in `𝒮_{1/2}` and `ρ(t) → 0` as `t → T_max⁻`. -/
theorem exists_maximalForwardODESol_dubinsFwd1 {v c₁ c₂ ρ₀ δ₀ γ₀ : ℝ}
    (hv : 0 < v) (hc : 2 < min c₁ c₂) (hρ₀ : 0 < ρ₀) (hγ₀ : |γ₀| < Real.pi / 2) :
    let B₀ := dubinsB δ₀ γ₀
    let t₁ := (ρ₀ / v) * Real.sqrt (1 + 2 * c₁ * c₂ * B₀ ^ 2)
    ∃ T_max > (0 : ℝ), ∃ p : ℝ → ℝ × ℝ × ℝ,
      T_max ≤ t₁ ∧
      ODE.forwardExistenceSet
        (unicyclePolarClosedLoopField (fun _ ↦ v) (dubinsFwd1Law v c₁ c₂))
        stateSpaceSHalf (ρ₀, δ₀, γ₀) = Ico 0 T_max ∧
      ODE.IsForwardODESolIco
        (unicyclePolarClosedLoopField (fun _ ↦ v) (dubinsFwd1Law v c₁ c₂))
        stateSpaceSHalf (ρ₀, δ₀, γ₀) T_max p ∧
      (∀ q : ℝ → ℝ × ℝ × ℝ,
        ODE.IsForwardODESolIco
          (unicyclePolarClosedLoopField (fun _ ↦ v) (dubinsFwd1Law v c₁ c₂))
          stateSpaceSHalf (ρ₀, δ₀, γ₀) T_max q →
        EqOn q p (Ico 0 T_max)) ∧
      Tendsto (fun t ↦ (p t).1) (𝓝[<] T_max) (𝓝 0) := by
  intro B₀ t₁
  have hc₁_pos : 0 < c₁ := by linarith [min_le_left c₁ c₂]
  have hc₂_pos : 0 < c₂ := by linarith [min_le_right c₁ c₂]
  have hB₀_nn : 0 ≤ B₀ := dubinsB_nonneg δ₀ γ₀
  have ht₁_pos : 0 < t₁ := by dsimp only [t₁]; positivity
  rcases ODE.exists_globalForwardODESol_or_compact_exit isOpen_stateSpaceSHalf
      (locallyLipschitzOn_dubinsFwd1 v c₁ c₂) (⟨hρ₀, hγ₀⟩ : (ρ₀, δ₀, γ₀) ∈ stateSpaceSHalf) with
    ⟨p, hp, _⟩ | ⟨T_max, hT_pos, p, hset, hp, huniq, hexit⟩
  · have hstab := dubins_ft_stabilize1 hv hc hρ₀ (hp.restrict_Ico (by positivity : 0 < t₁ + 1))
    have hmin := min_eq_left (by linarith : t₁ ≤ t₁ + 1)
    exact (false_of_rho_le_linear_at_t1 ht₁_pos
      ((hp.continuousOn.fst t₁ ht₁_pos.le).continuousAt (Ici_mem_nhds ht₁_pos))
      (hp.mem_domain ht₁_pos.le).1
      (fun t ht ↦ (hstab t (by rw [hmin]; exact Ioo_subset_Ico_self ht)).1)).elim
  · have hstab := dubins_ft_stabilize1 hv hc hρ₀ hp
    have hT_le : T_max ≤ t₁ := by
      by_contra hgt
      have ht₁_lt := not_le.mp hgt
      exact false_of_rho_le_linear_at_t1 ht₁_pos
        ((hp.continuousOn.fst t₁ ⟨ht₁_pos.le, ht₁_lt⟩).continuousAt (Ico_mem_nhds ht₁_pos ht₁_lt))
        (hp.mem_domain ⟨ht₁_pos.le, ht₁_lt⟩).1
        (fun t ht ↦ (hstab t (by rw [min_eq_left ht₁_lt.le]; exact Ioo_subset_Ico_self ht)).1)
    have hmin_eq := min_eq_right hT_le
    let M := Real.sqrt (2 * c₁ * c₂) * B₀
    have hbound : ∀ t ∈ Ico 0 T_max,
        (p t).1 ≤ ρ₀ ∧ |(p t).2.1| ≤ M ∧ |Real.tan (p t).2.2| ≤ M := by
      intro t ht
      have hst := hstab t (by rw [hmin_eq]; exact ht)
      have hst_rad : (p t).1 ≤ ρ₀ * (1 - t / t₁) := hst.1
      have hst_B : dubinsB (p t).2.1 (p t).2.2 ^ 2 ≤
          2 * c₁ * c₂ * (1 - t / t₁) ^ min c₁ c₂ * B₀ ^ 2 := hst.2.1
      have h1_sub : 1 - t / t₁ ≤ 1 := by linarith [div_nonneg ht.1 ht₁_pos.le]
      have h1_pos := sub_pos.mpr ((div_lt_one ht₁_pos).mpr (lt_of_lt_of_le ht.2 hT_le))
      have hpow_le1 := Real.rpow_le_one h1_pos.le h1_sub (by linarith : (0 : ℝ) ≤ min c₁ c₂)
      have hsq : dubinsB (p t).2.1 (p t).2.2 ^ 2 ≤ M ^ 2 := by
        dsimp only [M]; rw [mul_pow, Real.sq_sqrt (by positivity)]
        have hmul : 2 * c₁ * c₂ * (1 - t / t₁) ^ min c₁ c₂ * B₀ ^ 2 ≤
            2 * c₁ * c₂ * 1 * B₀ ^ 2 := by gcongr
        linarith
      have hB_le : dubinsB (p t).2.1 (p t).2.2 ≤ M := by
        simpa only [Real.sqrt_sq (dubinsB_nonneg _ _), Real.sqrt_sq (by positivity : 0 ≤ M)] using
          Real.sqrt_le_sqrt hsq
      refine ⟨hst_rad.trans (mul_le_of_le_one_right hρ₀.le h1_sub),
        (abs_delta_le_dubinsB _ _).trans hB_le, (abs_tan_le_dubinsB _ _).trans hB_le⟩
    exact ⟨T_max, hT_pos, p, hT_le, hset, hp, huniq,
      tendsto_fst_zero_of_compact_exit hT_pos (fun t ht ↦ hp.mem_domain ht) hexit hbound⟩

/-- **First deadbeat forwarding theorem (`thm:Dubins-FT-stabilize6`)**: for any `v > 0`, gains
`c₁, c₂` with `min c₁ c₂ > 2`, and initial condition `(ρ₀, δ₀, γ₀) ∈ 𝒮_{1/2}`, there exist a
finite horizon `0 < T ≤ t₁` and a unique maximal forward solution `p` on `[0, T)` with
`ρ(t) → 0` as `t → T⁻` satisfying the radial, angular, and steering bounds on `[0, min t₁ T)`. -/
theorem thm_dubins_ft_stabilize1 {v c₁ c₂ ρ₀ δ₀ γ₀ : ℝ}
    (hv : 0 < v) (hc : 2 < min c₁ c₂) (hρ₀ : 0 < ρ₀) (hγ₀ : |γ₀| < Real.pi / 2) :
    let cBar := min c₁ c₂
    let B₀ := dubinsB δ₀ γ₀
    let t₁ := (ρ₀ / v) * Real.sqrt (1 + 2 * c₁ * c₂ * B₀ ^ 2)
    ∃ T > (0 : ℝ), ∃ p : ℝ → ℝ × ℝ × ℝ,
      T ≤ t₁ ∧
      ODE.forwardExistenceSet
        (unicyclePolarClosedLoopField (fun _ ↦ v) (dubinsFwd1Law v c₁ c₂))
        stateSpaceSHalf (ρ₀, δ₀, γ₀) = Ico 0 T ∧
      ODE.IsForwardODESolIco
        (unicyclePolarClosedLoopField (fun _ ↦ v) (dubinsFwd1Law v c₁ c₂))
        stateSpaceSHalf (ρ₀, δ₀, γ₀) T p ∧
      (∀ q : ℝ → ℝ × ℝ × ℝ,
        ODE.IsForwardODESolIco
          (unicyclePolarClosedLoopField (fun _ ↦ v) (dubinsFwd1Law v c₁ c₂))
          stateSpaceSHalf (ρ₀, δ₀, γ₀) T q →
        EqOn q p (Ico 0 T)) ∧
      Tendsto (fun t ↦ (p t).1) (𝓝[<] T) (𝓝 0) ∧
      ∀ t ∈ Ico 0 (min t₁ T),
        (p t).1 ≤ ρ₀ * (1 - t / t₁) ∧
        dubinsB (p t).2.1 (p t).2.2 ^ 2 ≤ 2 * c₁ * c₂ * (1 - t / t₁) ^ cBar * B₀ ^ 2 ∧
        |dubinsFwd1Law v c₁ c₂ (p t)| ≤
          (v / ρ₀) * (1 + c₁ + c₂ + c₁ * c₂) * Real.sqrt (2 * c₁ * c₂) *
            (1 - t / t₁) ^ (cBar / 2 - 1) * B₀ := by
  intro cBar B₀ t₁
  obtain ⟨T, hT, p, hT_le, hset, hp, huniq, hlim⟩ :=
    exists_maximalForwardODESol_dubinsFwd1 hv hc hρ₀ hγ₀
  exact ⟨T, hT, p, hT_le, hset, hp, huniq, hlim, dubins_ft_stabilize1 hv hc hρ₀ hp⟩

end FirstController

end Papers.arxiv_2509_25579
