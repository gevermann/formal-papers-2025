module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satish Vedula, "Degradation-based Energy
   Management for Microgrids in the Presence of Energy Storage Elements", arXiv:2503.09028 (v1),
   https://arxiv.org/abs/2503.09028. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09028.Projection
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Optimization.Control.Barbalat
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Low-Level Adaptive IBR Current Control, Lyapunov Analysis, and Power Bounds

Formalization of the low-level adaptive inverter-based resource (IBR) stability, transient, and
power-tracking results in Chapter 6 of Satish Vedula, *Degradation-based Energy Management for
Microgrids in the Presence of Energy Storage Elements* (`arXiv:2503.09028v1`), including sharp
repairs and counterexamples to unstated or false published claims:

- Quadratic Lyapunov candidate `ibrLyapunov` and its exact derivative `ibr_lyapunov_deriv_exact`,
  exhibiting the non-canceling inductance-mismatch cross term `Δl_g ω_g ⟪i_tilde, J i_m⟫`.
- Sharp repaired asymptotic tracking (`theorem1_repaired_asymptotic_tracking`) for `Δl_g = 0`
  and `|r_g| ≤ rBar`, exponential ultimate boundedness for `Δl_g ≠ 0`
  (`theorem1_iss_bound_nonzero_inductance_err`), and three counterexamples
  (`theorem1_counterexample_nonzero_delta_l`, `theorem1_counterexample_full_state_gas_fails`,
  `theorem1_counterexample_missing_true_param_bound`).
- Sharp repaired uniform transient bounds (`prop1_repaired_monotonicity_bound`,
  `prop1_repaired_comparison_envelope`), an exact damped-oscillator counterexample to the
  published transient bound (`prop1_counterexample_false_as_stated`), and single-IBR / `n`-IBR
  power tracking bounds (`single_ibr_power_diff_bounds`, `single_ibr_power_bounds`,
  `multi_ibr_active_power_bound`).

## Source correspondence

From `chapter6.tex` (`arXiv:2503.09028v1`):
- Lines 84-113 (`\label{update_laws}`, `\label{Lyapunov_derivative}`): `ibrLyapunov`,
  `ibr_lyapunov_deriv_exact`, `theorem1_repaired_asymptotic_tracking`,
  `theorem1_iss_bound_nonzero_inductance_err`, and the three stability counterexamples.
- Lines 114-133 (`\label{prop-1}`, `\label{bound_conv}`): `prop1_repaired_monotonicity_bound`,
  `prop1_repaired_comparison_envelope`, `prop1_counterexample_false_as_stated`.
- Lines 136-146: `single_ibr_power_diff_bounds`, `single_ibr_power_bounds`,
  `multi_ibr_active_power_bound`.
-/

public section

namespace Papers.arxiv_2503_09028

open Real Set MeasureTheory
open scoped RealInnerProductSpace BigOperators

/-! ### Part 1: Lyapunov Function and Exact Derivative (`chapter6.tex` lines 84-113) -/

/-- Adaptive IBR Lyapunov candidate `(l_g / 2) ‖i_tilde‖² + (1 / (2 γ_r)) r_tilde²`. -/
noncomputable def ibrLyapunov (l_g γ_r : ℝ) (i_tilde : EuclideanSpace ℝ (Fin 2))
    (r_tilde : ℝ) : ℝ :=
  (l_g / 2) * ‖i_tilde‖ ^ 2 + (1 / (2 * γ_r)) * r_tilde ^ 2

theorem ibrLyapunov_def (l_g γ_r : ℝ) (i_tilde : EuclideanSpace ℝ (Fin 2)) (r_tilde : ℝ) :
    ibrLyapunov l_g γ_r i_tilde r_tilde =
      (l_g / 2) * ‖i_tilde‖ ^ 2 + (1 / (2 * γ_r)) * r_tilde ^ 2 := by rfl

theorem ibrLyapunov_nonneg {l_g γ_r : ℝ} (hlg : 0 ≤ l_g) (hγ : 0 ≤ γ_r)
    (i_tilde : EuclideanSpace ℝ (Fin 2)) (r_tilde : ℝ) :
    0 ≤ ibrLyapunov l_g γ_r i_tilde r_tilde := by
  rw [ibrLyapunov_def]; positivity

private lemma hasDerivAt_norm_sq {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    {x' : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (hx : HasDerivAt x x' t) :
    HasDerivAt (fun s ↦ ‖x s‖ ^ 2) (2 * ⟪x t, x'⟫) t := by
  have h1 := hx.inner ℝ hx
  have hfn : (fun s ↦ ⟪x s, x s⟫) = (fun s ↦ ‖x s‖ ^ 2) := by
    ext s; exact real_inner_self_eq_norm_sq _
  rw [hfn] at h1
  have h2 : ⟪x t, x'⟫ + ⟪x', x t⟫ = 2 * ⟪x t, x'⟫ := by rw [real_inner_comm x']; ring
  rwa [h2] at h1

private lemma hasDerivAt_coord {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    {x' : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (hx : HasDerivAt x x' t) (j : Fin 2) :
    HasDerivAt (fun s ↦ (x s).ofLp j) (x'.ofLp j) t := by
  simpa [Function.comp_def] using (EuclideanSpace.proj j).hasFDerivAt.comp_hasDerivAt t hx

private lemma toLp_pair_zero_eq_smul (a : ℝ) :
    (WithLp.toLp 2 ![a, 0] : EuclideanSpace ℝ (Fin 2)) =
      a • (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) := by
  ext j; fin_cases j <;> simp

private lemma norm_toLp_e0 : ‖(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  have hsq : ‖(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  nlinarith [norm_nonneg (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))]

private lemma ibrLyapunov_norm_sq_le {l_g γ_r : ℝ} (hγ : 0 < γ_r)
    (i_tilde : EuclideanSpace ℝ (Fin 2)) (r_tilde : ℝ) :
    (l_g / 2) * ‖i_tilde‖ ^ 2 ≤ ibrLyapunov l_g γ_r i_tilde r_tilde := by
  rw [ibrLyapunov_def]
  have h : 0 ≤ (1 / (2 * γ_r)) * r_tilde ^ 2 := by positivity
  linarith

private lemma r_hat_err_le_of_ode {rBar ε γ_r r_g : ℝ} {r_hat r_hat' u : ℝ → ℝ}
    (hrBar : 0 < rBar) (hε : 0 < ε) (hγ : 0 < γ_r) (hrg : |r_g| ≤ rBar) (hr0 : |r_hat 0| < rBar)
    (hr_deriv : ∀ t ≥ 0, HasDerivAt r_hat (r_hat' t) t)
    (hr_ode : ∀ t ≥ 0, r_hat' t = γ_r * smoothProj rBar ε (r_hat t) (u t)) :
    (∀ t ≥ 0, |r_hat t| ≤ rBar + ε) ∧ (∀ t ≥ 0, |r_hat t - r_g| ≤ 2 * rBar + ε) := by
  have hinv : ∀ t ≥ 0, |r_hat t| ≤ rBar + ε :=
    smoothProj_abs_le_of_ode hrBar hε hγ (by linarith) fun t ht ↦ by
      rw [← hr_ode t ht]; exact hr_deriv t ht
  refine ⟨hinv, fun t ht ↦ ?_⟩
  calc |r_hat t - r_g| ≤ |r_hat t| + |r_g| := abs_sub _ _
    _ ≤ (rBar + ε) + rBar := add_le_add (hinv t ht) hrg
    _ = 2 * rBar + ε := by ring

/-- Exact time derivative of `ibrLyapunov` along the adaptive closed-loop error dynamics and smooth
projection update law, exhibiting the non-canceling inductance-error term
`Δl_g ω_g ⟪i_tilde(t), J i_m(t)⟫`. -/
theorem ibr_lyapunov_deriv_exact {l_g r_m k γ_r rBar ε r_g Δl_g ω_g t : ℝ}
    {i_tilde i_tilde' i_m : ℝ → EuclideanSpace ℝ (Fin 2)} {r_hat r_hat' : ℝ → ℝ}
    (hγ : γ_r ≠ 0)
    (hi_deriv : HasDerivAt i_tilde (i_tilde' t) t)
    (hr_deriv : HasDerivAt r_hat (r_hat' t) t)
    (hi_ode : l_g • i_tilde' t =
      -(r_m + k) • i_tilde t + (r_hat t - r_g) • (i_tilde t + i_m t) +
        (Δl_g * ω_g) • skewJVec (i_tilde t + i_m t))
    (hr_ode : r_hat' t =
      γ_r * smoothProj rBar ε (r_hat t) (-⟪i_tilde t, i_tilde t + i_m t⟫)) :
    HasDerivAt (fun s ↦ ibrLyapunov l_g γ_r (i_tilde s) (r_hat s - r_g))
      (-(r_m + k) * ‖i_tilde t‖ ^ 2 +
        (r_hat t - r_g) *
          (smoothProj rBar ε (r_hat t) (-⟪i_tilde t, i_tilde t + i_m t⟫) +
            ⟪i_tilde t, i_tilde t + i_m t⟫) +
        Δl_g * ω_g * ⟪i_tilde t, skewJVec (i_m t)⟫) t := by
  have h1 := (hasDerivAt_norm_sq hi_deriv).const_mul (l_g / 2)
  have h2 : HasDerivAt (fun s ↦ (1 / (2 * γ_r)) * (r_hat s - r_g) ^ 2)
      ((1 / (2 * γ_r)) * (2 * (r_hat t - r_g) * r_hat' t)) t := by
    have hsq := ((hr_deriv.sub_const r_g).pow 2).const_mul (1 / (2 * γ_r))
    convert hsq using 1
    ring
  have hsum : HasDerivAt (fun s ↦ ibrLyapunov l_g γ_r (i_tilde s) (r_hat s - r_g))
      ((l_g / 2) * (2 * ⟪i_tilde t, i_tilde' t⟫) +
        (1 / (2 * γ_r)) * (2 * (r_hat t - r_g) * r_hat' t)) t := h1.fun_add h2
  have hinner : l_g * ⟪i_tilde t, i_tilde' t⟫ =
      -(r_m + k) * ‖i_tilde t‖ ^ 2 + (r_hat t - r_g) * ⟪i_tilde t, i_tilde t + i_m t⟫ +
        Δl_g * ω_g * ⟪i_tilde t, skewJVec (i_m t)⟫ := by
    have hsm : ⟪i_tilde t, l_g • i_tilde' t⟫ = l_g * ⟪i_tilde t, i_tilde' t⟫ :=
      inner_smul_right _ _ _
    have hskew : ⟪i_tilde t, skewJVec (i_tilde t + i_m t)⟫ = ⟪i_tilde t, skewJVec (i_m t)⟫ := by
      rw [skewJVec_add, inner_add_right, inner_skewJVec_self, zero_add]
    rw [← hsm, hi_ode, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      inner_smul_right, real_inner_self_eq_norm_sq, hskew]
  convert hsum using 1
  have ht2 : (1 / (2 * γ_r)) * (2 * (r_hat t - r_g) * r_hat' t) =
      (r_hat t - r_g) * smoothProj rBar ε (r_hat t) (-⟪i_tilde t, i_tilde t + i_m t⟫) := by
    rw [hr_ode]; field_simp
  rw [ht2]
  linear_combination -hinner

private lemma ibr_lyapunov_deriv_le_zero_delta_l {l_g r_m k γ_r rBar ε r_g : ℝ}
    {i_tilde i_tilde' i_m : ℝ → EuclideanSpace ℝ (Fin 2)} {r_hat r_hat' : ℝ → ℝ}
    (hγ : 0 < γ_r) (hrBar : 0 < rBar) (hε : 0 < ε) (hrg : |r_g| ≤ rBar)
    (hi_deriv : ∀ t ≥ 0, HasDerivAt i_tilde (i_tilde' t) t)
    (hr_deriv : ∀ t ≥ 0, HasDerivAt r_hat (r_hat' t) t)
    (hi_ode : ∀ t ≥ 0, l_g • i_tilde' t =
      -(r_m + k) • i_tilde t + (r_hat t - r_g) • (i_tilde t + i_m t))
    (hr_ode : ∀ t ≥ 0, r_hat' t =
      γ_r * smoothProj rBar ε (r_hat t) (-⟪i_tilde t, i_tilde t + i_m t⟫)) :
    let V : ℝ → ℝ := fun s ↦ ibrLyapunov l_g γ_r (i_tilde s) (r_hat s - r_g)
    ∀ t ≥ 0, HasDerivAt V (deriv V t) t ∧ deriv V t ≤ -(r_m + k) * ‖i_tilde t‖ ^ 2 := by
  dsimp only
  intro t ht
  have hi0 : l_g • i_tilde' t = -(r_m + k) • i_tilde t + (r_hat t - r_g) • (i_tilde t + i_m t) +
      ((0 : ℝ) * 0) • skewJVec (i_tilde t + i_m t) := by simpa using hi_ode t ht
  have hd := ibr_lyapunov_deriv_exact hγ.ne' (hi_deriv t ht) (hr_deriv t ht) hi0 (hr_ode t ht)
  simp only [zero_mul, add_zero] at hd
  have hproj := smoothProj_lyapunov_nonpos hrBar hε hrg (r_hat t) ⟪i_tilde t, i_tilde t + i_m t⟫
  refine ⟨by rwa [← hd.deriv] at hd, ?_⟩
  rw [hd.deriv]
  linarith

private lemma ibr_lyapunov_le_zero_of_zero_delta_l {l_g r_m k γ_r rBar ε r_g : ℝ}
    {i_tilde i_tilde' i_m : ℝ → EuclideanSpace ℝ (Fin 2)} {r_hat r_hat' : ℝ → ℝ}
    (hrm : 0 < r_m) (hk : 0 < k) (hγ : 0 < γ_r) (hrBar : 0 < rBar) (hε : 0 < ε)
    (hrg : |r_g| ≤ rBar)
    (hi_deriv : ∀ t ≥ 0, HasDerivAt i_tilde (i_tilde' t) t)
    (hr_deriv : ∀ t ≥ 0, HasDerivAt r_hat (r_hat' t) t)
    (hi_ode : ∀ t ≥ 0, l_g • i_tilde' t =
      -(r_m + k) • i_tilde t + (r_hat t - r_g) • (i_tilde t + i_m t))
    (hr_ode : ∀ t ≥ 0, r_hat' t =
      γ_r * smoothProj rBar ε (r_hat t) (-⟪i_tilde t, i_tilde t + i_m t⟫)) :
    ∀ t ≥ 0,
      ibrLyapunov l_g γ_r (i_tilde t) (r_hat t - r_g) ≤
        ibrLyapunov l_g γ_r (i_tilde 0) (r_hat 0 - r_g) := by
  have hd := ibr_lyapunov_deriv_le_zero_delta_l hγ hrBar hε hrg hi_deriv hr_deriv hi_ode hr_ode
  let V : ℝ → ℝ := fun s ↦ ibrLyapunov l_g γ_r (i_tilde s) (r_hat s - r_g)
  intro t ht
  have hanti : AntitoneOn V (Icc 0 t) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
      (fun s hs ↦ (hd s hs.1).1.continuousAt.continuousWithinAt)
      (fun s hs ↦ by
        rw [interior_Icc] at hs
        exact (hd s hs.1.le).1.differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [interior_Icc] at hs
        have hsq : 0 ≤ (r_m + k) * ‖i_tilde s‖ ^ 2 := by positivity
        linarith [(hd s hs.1.le).2])
  exact hanti (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht

private lemma norm_sq_le_of_lyapunov_exp {l_g γ_r e C : ℝ} {i_tilde i0 : EuclideanSpace ℝ (Fin 2)}
    {r_tilde r0 : ℝ} (hlg : 0 < l_g) (hγ : 0 < γ_r)
    (hV : ibrLyapunov l_g γ_r i_tilde r_tilde ≤
      e * ibrLyapunov l_g γ_r i0 r0 + C * (1 - e)) :
    ‖i_tilde‖ ^ 2 ≤
      e * (‖i0‖ ^ 2 + r0 ^ 2 / (l_g * γ_r)) + (2 / l_g * C) * (1 - e) := by
  have h2 := le_trans (ibrLyapunov_norm_sq_le (l_g := l_g) hγ i_tilde r_tilde) hV
  have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 / l_g)
  have hlhs : (2 / l_g) * ((l_g / 2) * ‖i_tilde‖ ^ 2) = ‖i_tilde‖ ^ 2 := by field_simp
  have hrhs : (2 / l_g) * (e * ibrLyapunov l_g γ_r i0 r0 + C * (1 - e)) =
      e * (‖i0‖ ^ 2 + r0 ^ 2 / (l_g * γ_r)) + (2 / l_g * C) * (1 - e) := by
    rw [ibrLyapunov_def]; field_simp
  rwa [hlhs, hrhs] at hmul

/-! ### Part 2: Stability Analysis, ISS Extension, and Three Counterexamples -/

/-- Sharp repaired asymptotic current-tracking theorem when the inductance mismatch vanishes
(`Δl_g = 0`) and the true line resistance lies in the projection region (`|r_g| ≤ rBar`). -/
theorem theorem1_repaired_asymptotic_tracking {l_g r_m k γ_r rBar ε r_g : ℝ}
    {i_tilde i_tilde' i_m : ℝ → EuclideanSpace ℝ (Fin 2)} {r_hat r_hat' : ℝ → ℝ}
    (hlg : 0 < l_g) (hrm : 0 < r_m) (hk : 0 < k) (hγ : 0 < γ_r) (hrBar : 0 < rBar) (hε : 0 < ε)
    (hrg : |r_g| ≤ rBar) (hr0 : |r_hat 0| < rBar)
    (him_bdd : ∃ M_m : ℝ, ∀ t ≥ 0, ‖i_m t‖ ≤ M_m)
    (hi_deriv : ∀ t ≥ 0, HasDerivAt i_tilde (i_tilde' t) t)
    (hr_deriv : ∀ t ≥ 0, HasDerivAt r_hat (r_hat' t) t)
    (hi_ode : ∀ t ≥ 0, l_g • i_tilde' t =
      -(r_m + k) • i_tilde t + (r_hat t - r_g) • (i_tilde t + i_m t))
    (hr_ode : ∀ t ≥ 0, r_hat' t =
      γ_r * smoothProj rBar ε (r_hat t) (-⟪i_tilde t, i_tilde t + i_m t⟫)) :
    let V : ℝ → ℝ := fun t ↦ ibrLyapunov l_g γ_r (i_tilde t) (r_hat t - r_g)
    (∀ t ≥ 0, |r_hat t| ≤ rBar + ε) ∧
      (∀ t ≥ 0, deriv V t ≤ -(r_m + k) * ‖i_tilde t‖ ^ 2) ∧
      (∀ t ≥ 0, V t ≤ V 0) ∧
      (∃ M_i : ℝ, ∀ t ≥ 0, ‖i_tilde t‖ ≤ M_i) ∧
      (∀ t ≥ 0, |r_hat t - r_g| ≤ 2 * rBar + ε) ∧
      (∃ M_tot : ℝ, ∀ t ≥ 0, ‖i_tilde t + i_m t‖ ≤ M_tot) ∧
      (∃ M_d : ℝ, ∀ t ≥ 0, ‖i_tilde' t‖ ≤ M_d) ∧
      (∀ T ≥ 0, (r_m + k) * ∫ t in (0 : ℝ)..T, ‖i_tilde t‖ ^ 2 ≤ V 0) ∧
      IntegrableOn (fun t ↦ ‖i_tilde t‖ ^ 2) (Ici (0 : ℝ)) volume ∧
      UniformContinuousOn i_tilde (Ici (0 : ℝ)) ∧
      Filter.Tendsto i_tilde Filter.atTop (nhds 0) := by
  dsimp only
  let V : ℝ → ℝ := fun t ↦ ibrLyapunov l_g γ_r (i_tilde t) (r_hat t - r_g)
  obtain ⟨hr_inv, hr_err_bdd⟩ :=
    r_hat_err_le_of_ode hrBar hε hγ hrg hr0 hr_deriv hr_ode
  have hV_deriv := ibr_lyapunov_deriv_le_zero_delta_l hγ hrBar hε hrg
    hi_deriv hr_deriv hi_ode hr_ode
  have hV_le : ∀ t ≥ 0, V t ≤ V 0 :=
    ibr_lyapunov_le_zero_of_zero_delta_l hrm hk hγ hrBar hε hrg hi_deriv hr_deriv hi_ode hr_ode
  have hV0_nonneg : 0 ≤ V 0 := ibrLyapunov_nonneg hlg.le hγ.le _ _
  let M_i : ℝ := Real.sqrt (2 * V 0 / l_g)
  have hi_bdd : ∀ t ≥ 0, ‖i_tilde t‖ ≤ M_i := fun t ht ↦ by
    have hsq : ‖i_tilde t‖ ^ 2 ≤ 2 * V 0 / l_g := by
      have h3 := le_trans (ibrLyapunov_norm_sq_le (l_g := l_g) hγ (i_tilde t) (r_hat t - r_g))
        (hV_le t ht)
      rw [le_div_iff₀ hlg]; linarith
    have hMi_sq : M_i ^ 2 = 2 * V 0 / l_g := Real.sq_sqrt (by positivity)
    nlinarith [norm_nonneg (i_tilde t), Real.sqrt_nonneg (2 * V 0 / l_g)]
  rcases him_bdd with ⟨M_m, hMm⟩
  have htot_bdd : ∀ t ≥ 0, ‖i_tilde t + i_m t‖ ≤ M_i + M_m := fun t ht ↦
    le_trans (norm_add_le _ _) (add_le_add (hi_bdd t ht) (hMm t ht))
  let M_d : ℝ := ((r_m + k) * M_i + (2 * rBar + ε) * (M_i + M_m)) / l_g
  have hd_bdd : ∀ t ≥ 0, ‖i_tilde' t‖ ≤ M_d := fun t ht ↦ by
    have hsm : l_g * ‖i_tilde' t‖ = ‖l_g • i_tilde' t‖ := by
      rw [norm_smul, Real.norm_of_nonneg hlg.le]
    have hle : ‖l_g • i_tilde' t‖ ≤ (r_m + k) * M_i + (2 * rBar + ε) * (M_i + M_m) := by
      rw [hi_ode t ht]
      calc ‖-(r_m + k) • i_tilde t + (r_hat t - r_g) • (i_tilde t + i_m t)‖
          ≤ ‖-(r_m + k) • i_tilde t‖ + ‖(r_hat t - r_g) • (i_tilde t + i_m t)‖ := norm_add_le _ _
        _ = (r_m + k) * ‖i_tilde t‖ + |r_hat t - r_g| * ‖i_tilde t + i_m t‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg,
              abs_of_pos (by linarith)]
        _ ≤ (r_m + k) * M_i + (2 * rBar + ε) * (M_i + M_m) :=
            add_le_add (mul_le_mul_of_nonneg_left (hi_bdd t ht) (by linarith))
              (mul_le_mul (hr_err_bdd t ht) (htot_bdd t ht) (norm_nonneg _) (by linarith))
    rw [le_div_iff₀ hlg]; linarith
  have hi_cont : ContinuousOn i_tilde (Ici (0 : ℝ)) := fun t ht ↦
    (hi_deriv t ht).continuousAt.continuousWithinAt
  have hg_cont : ContinuousOn (fun t ↦ ‖i_tilde t‖ ^ 2) (Ici (0 : ℝ)) := (hi_cont.norm).pow 2
  have hL2_bound : ∀ T ≥ 0, (r_m + k) * ∫ t in (0 : ℝ)..T, ‖i_tilde t‖ ^ 2 ≤ V 0 := fun T hT ↦ by
    let g : ℝ → ℝ := fun t ↦ ‖i_tilde t‖ ^ 2
    let F : ℝ → ℝ := fun t ↦ V t + (r_m + k) * ∫ u in (0 : ℝ)..t, g u
    have hIcc_sub : ∀ b : ℝ, Icc (0 : ℝ) b ⊆ Ici 0 := fun _ _ hu ↦ hu.1
    have hprim_cont : ContinuousOn (fun t ↦ ∫ u in (0 : ℝ)..t, g u) (Icc 0 T) := by
      have hint : IntegrableOn g (uIcc 0 T) volume := by
        rw [uIcc_of_le hT]; exact (hg_cont.mono (hIcc_sub T)).integrableOn_Icc
      simpa [uIcc_of_le hT] using intervalIntegral.continuousOn_primitive_interval hint
    have hV_cont : ContinuousOn V (Icc 0 T) := fun s hs ↦
      (hV_deriv s hs.1).1.continuousAt.continuousWithinAt
    have hF_cont : ContinuousOn F (Icc 0 T) :=
      hV_cont.add (hprim_cont.const_mul (r_m + k))
    have hF_deriv : ∀ s ∈ Ioo 0 T,
        HasDerivAt F (deriv V s + (r_m + k) * g s) s := fun s hs ↦ by
      have hint_s : IntervalIntegrable g volume 0 s :=
        (hg_cont.mono (hIcc_sub s)).intervalIntegrable_of_Icc hs.1.le
      have hmeas_s : StronglyMeasurableAtFilter g (nhds s) volume :=
        (hg_cont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi s hs.1
      have hcont_s : ContinuousAt g s := ((hi_deriv s hs.1.le).continuousAt.norm).pow 2
      have hp := intervalIntegral.integral_hasDerivAt_right hint_s hmeas_s hcont_s
      exact (hV_deriv s hs.1.le).1.add (hp.const_mul (r_m + k))
    have hF_anti : AntitoneOn F (Icc 0 T) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hF_cont
        (fun s hs ↦ by
          rw [interior_Icc] at hs; exact (hF_deriv s hs).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by
          rw [interior_Icc] at hs; rw [(hF_deriv s hs).deriv]; linarith [(hV_deriv s hs.1.le).2])
    have hFT : F T ≤ F 0 := hF_anti (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
    have hF0 : F 0 = V 0 := by simp [F]
    have hVT_nonneg : 0 ≤ V T := ibrLyapunov_nonneg hlg.le hγ.le _ _
    dsimp only [F] at hFT; linarith
  have hL2_int : IntegrableOn (fun t ↦ ‖i_tilde t‖ ^ 2) (Ici (0 : ℝ)) volume := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (V 0 / (r_m + k)) 0
      (f := fun t ↦ ‖i_tilde t‖ ^ 2) (b := fun n : ℕ ↦ (n : ℝ)) (l := Filter.atTop)
      (fun n ↦
        (hg_cont.mono (fun _ hs ↦ hs.1 : Icc (0 : ℝ) (n : ℝ) ⊆ Ici 0)).integrableOn_Icc.mono_set
          Ioc_subset_Icc_self)
      tendsto_natCast_atTop_atTop (Filter.Eventually.of_forall fun n ↦ ?_)
    have hnorm : (fun t ↦ ‖‖i_tilde t‖ ^ 2‖) = (fun t ↦ ‖i_tilde t‖ ^ 2) := by
      ext t; exact Real.norm_of_nonneg (sq_nonneg _)
    rw [hnorm, le_div_iff₀ (by linarith : 0 < r_m + k), mul_comm]
    exact hL2_bound (n : ℝ) (Nat.cast_nonneg n)
  have hMd_nonneg : 0 ≤ M_d := le_trans (norm_nonneg (i_tilde' 0)) (hd_bdd 0 le_rfl)
  have huc : UniformContinuousOn i_tilde (Ici (0 : ℝ)) := by
    rw [Metric.uniformContinuousOn_iff]
    intro δ hδ
    refine ⟨δ / (M_d + 1), div_pos hδ (by linarith), fun x hx y hy hxy ↦ ?_⟩
    have hmvt := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht ↦ (hi_deriv t ht).hasDerivWithinAt) (fun t ht ↦ hd_bdd t ht) hy hx
    rw [dist_eq_norm]; rw [Real.dist_eq] at hxy
    have hlt : M_d * |x - y| < δ := by
      calc M_d * |x - y| ≤ (M_d + 1) * |x - y| :=
            mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ < (M_d + 1) * (δ / (M_d + 1)) := mul_lt_mul_of_pos_left hxy (by linarith)
        _ = δ := mul_div_cancel₀ δ (by linarith)
    exact lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using hmvt) hlt
  have htend_coord : ∀ j : Fin 2,
      Filter.Tendsto (fun t ↦ (i_tilde t).ofLp j) Filter.atTop (nhds 0) := fun j ↦ by
    refine Dynamics.tendsto_zero_of_hasDerivAt_bounded_of_integrableOn_sq
      (fun t ht ↦ hasDerivAt_coord (hi_deriv t ht) j)
      (fun t ht ↦ le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (i_tilde' t) j)
        (hd_bdd t ht)) ?_
    refine hL2_int.mono'
      ((((EuclideanSpace.proj j).continuous.comp_continuousOn hi_cont).pow 2).aestronglyMeasurable
        measurableSet_Ici) (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 : |(i_tilde t).ofLp j| ≤ ‖i_tilde t‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (i_tilde t) j
    nlinarith [sq_abs ((i_tilde t).ofLp j), abs_nonneg ((i_tilde t).ofLp j),
      norm_nonneg (i_tilde t)]
  have htend : Filter.Tendsto i_tilde Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsq_tend : Filter.Tendsto (fun t ↦ ‖i_tilde t‖ ^ 2) Filter.atTop (nhds 0) := by
      have hfn : (fun t ↦ ‖i_tilde t‖ ^ 2) =
          (fun t ↦ ((i_tilde t).ofLp 0) ^ 2 + ((i_tilde t).ofLp 1) ^ 2) := by
        ext t; simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      rw [hfn]; simpa using ((htend_coord 0).pow 2).add ((htend_coord 1).pow 2)
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
      (Real.continuous_sqrt.tendsto 0).comp hsq_tend
  exact ⟨hr_inv, fun t ht ↦ (hV_deriv t ht).2, hV_le, ⟨M_i, hi_bdd⟩, hr_err_bdd,
    ⟨M_i + M_m, htot_bdd⟩, ⟨M_d, hd_bdd⟩, hL2_bound, hL2_int, huc, htend⟩

/-- Exponential input-to-state / ultimate boundedness for arbitrary inductance mismatch
`Δl_g` and grid frequency `ω_g`. -/
theorem theorem1_iss_bound_nonzero_inductance_err {l_g r_m k γ_r rBar ε r_g Δl_g ω_g M_m : ℝ}
    {i_tilde i_tilde' i_m : ℝ → EuclideanSpace ℝ (Fin 2)} {r_hat r_hat' : ℝ → ℝ}
    (hlg : 0 < l_g) (hrm : 0 < r_m) (hk : 0 < k) (hγ : 0 < γ_r) (hrBar : 0 < rBar) (hε : 0 < ε)
    (hrg : |r_g| ≤ rBar) (hr0 : |r_hat 0| < rBar)
    (him_bdd : ∀ t ≥ 0, ‖i_m t‖ ≤ M_m)
    (hi_deriv : ∀ t ≥ 0, HasDerivAt i_tilde (i_tilde' t) t)
    (hr_deriv : ∀ t ≥ 0, HasDerivAt r_hat (r_hat' t) t)
    (hi_ode : ∀ t ≥ 0, l_g • i_tilde' t =
      -(r_m + k) • i_tilde t + (r_hat t - r_g) • (i_tilde t + i_m t) +
        (Δl_g * ω_g) • skewJVec (i_tilde t + i_m t))
    (hr_ode : ∀ t ≥ 0, r_hat' t =
      γ_r * smoothProj rBar ε (r_hat t) (-⟪i_tilde t, i_tilde t + i_m t⟫)) :
    let V : ℝ → ℝ := fun t ↦ ibrLyapunov l_g γ_r (i_tilde t) (r_hat t - r_g)
    (∀ t ≥ 0, deriv V t ≤
      -((r_m + k) / 2) * ‖i_tilde t‖ ^ 2 + (Δl_g * ω_g * M_m) ^ 2 / (2 * (r_m + k))) ∧
      (∀ t ≥ 0, V t ≤ Real.exp (-((r_m + k) / l_g) * t) * V 0 +
        ((2 * rBar + ε) ^ 2 / (2 * γ_r) +
          l_g * (Δl_g * ω_g * M_m) ^ 2 / (2 * (r_m + k) ^ 2)) *
          (1 - Real.exp (-((r_m + k) / l_g) * t))) ∧
      (∀ t ≥ 0, ‖i_tilde t‖ ^ 2 ≤
        Real.exp (-((r_m + k) / l_g) * t) *
          (‖i_tilde 0‖ ^ 2 + (r_hat 0 - r_g) ^ 2 / (l_g * γ_r)) +
        ((2 * rBar + ε) ^ 2 / (l_g * γ_r) + (Δl_g * ω_g * M_m) ^ 2 / (r_m + k) ^ 2) *
          (1 - Real.exp (-((r_m + k) / l_g) * t))) := by
  dsimp only
  let V : ℝ → ℝ := fun t ↦ ibrLyapunov l_g γ_r (i_tilde t) (r_hat t - r_g)
  have hrmk : 0 < r_m + k := by linarith
  obtain ⟨_, hr_err⟩ := r_hat_err_le_of_ode hrBar hε hγ hrg hr0 hr_deriv hr_ode
  have hV_hd : ∀ t ≥ 0, HasDerivAt V (deriv V t) t ∧
      deriv V t ≤ -((r_m + k) / 2) * ‖i_tilde t‖ ^ 2 +
        (Δl_g * ω_g * M_m) ^ 2 / (2 * (r_m + k)) := fun t ht ↦ by
    have hd := ibr_lyapunov_deriv_exact hγ.ne' (hi_deriv t ht) (hr_deriv t ht)
      (hi_ode t ht) (hr_ode t ht)
    have hproj := smoothProj_lyapunov_nonpos hrBar hε hrg (r_hat t) ⟪i_tilde t, i_tilde t + i_m t⟫
    have hcs : Δl_g * ω_g * ⟪i_tilde t, skewJVec (i_m t)⟫ ≤
        |Δl_g * ω_g| * M_m * ‖i_tilde t‖ := by
      calc Δl_g * ω_g * ⟪i_tilde t, skewJVec (i_m t)⟫
          ≤ |Δl_g * ω_g| * |⟪i_tilde t, skewJVec (i_m t)⟫| := by
              rw [← abs_mul]; exact le_abs_self _
        _ ≤ |Δl_g * ω_g| * (‖i_tilde t‖ * ‖i_m t‖) := by
            rw [← norm_skewJVec (i_m t)]
            exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
        _ ≤ |Δl_g * ω_g| * (‖i_tilde t‖ * M_m) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (him_bdd t ht) (norm_nonneg _)) (abs_nonneg _)
        _ = |Δl_g * ω_g| * M_m * ‖i_tilde t‖ := by ring
    have hyoung : |Δl_g * ω_g| * M_m * ‖i_tilde t‖ ≤
        ((r_m + k) / 2) * ‖i_tilde t‖ ^ 2 + (Δl_g * ω_g * M_m) ^ 2 / (2 * (r_m + k)) := by
      have habs_sq : (|Δl_g * ω_g| * M_m) ^ 2 = (Δl_g * ω_g * M_m) ^ 2 := by
        rw [mul_pow, sq_abs, ← mul_pow]
      have hdiv : |Δl_g * ω_g| * M_m * ‖i_tilde t‖ ≤
          ((r_m + k) ^ 2 * ‖i_tilde t‖ ^ 2 + (Δl_g * ω_g * M_m) ^ 2) / (2 * (r_m + k)) :=
        (le_div_iff₀ (by linarith : 0 < 2 * (r_m + k))).mpr (by
          nlinarith [sq_nonneg ((r_m + k) * ‖i_tilde t‖ - |Δl_g * ω_g| * M_m), habs_sq])
      have hrew : ((r_m + k) ^ 2 * ‖i_tilde t‖ ^ 2 + (Δl_g * ω_g * M_m) ^ 2) / (2 * (r_m + k)) =
          ((r_m + k) / 2) * ‖i_tilde t‖ ^ 2 + (Δl_g * ω_g * M_m) ^ 2 / (2 * (r_m + k)) := by
        field_simp
      rwa [hrew] at hdiv
    refine ⟨by rwa [← hd.deriv] at hd, ?_⟩
    rw [hd.deriv]; linarith
  let a : ℝ := (r_m + k) / l_g
  let b : ℝ := ((r_m + k) / (2 * l_g * γ_r)) * (2 * rBar + ε) ^ 2 +
    (Δl_g * ω_g * M_m) ^ 2 / (2 * (r_m + k))
  have hcomp : ∀ t ≥ 0, deriv V t ≤ -a * V t + b := fun t ht ↦ by
    have herr_sq : (r_hat t - r_g) ^ 2 ≤ (2 * rBar + ε) ^ 2 := by
      nlinarith [sq_abs (r_hat t - r_g), abs_nonneg (r_hat t - r_g), hr_err t ht]
    have hcoeff : 0 < (r_m + k) / (2 * l_g * γ_r) := by positivity
    have hrew : -a * V t + ((r_m + k) / (2 * l_g * γ_r)) * (r_hat t - r_g) ^ 2 =
        -((r_m + k) / 2) * ‖i_tilde t‖ ^ 2 := by
      dsimp only [a, V]; rw [ibrLyapunov_def]; field_simp; ring
    dsimp only [b]; nlinarith [(hV_hd t ht).2]
  have hV_exp : ∀ t ≥ 0, V t ≤ Real.exp (-((r_m + k) / l_g) * t) * V 0 +
      ((2 * rBar + ε) ^ 2 / (2 * γ_r) +
        l_g * (Δl_g * ω_g * M_m) ^ 2 / (2 * (r_m + k) ^ 2)) *
        (1 - Real.exp (-((r_m + k) / l_g) * t)) := fun t ht ↦ by
    have hlc := linear_comparison_le (div_pos hrmk hlg) (fun s hs ↦ (hV_hd s hs).1) hcomp t ht
    have hba : b / a = (2 * rBar + ε) ^ 2 / (2 * γ_r) +
        l_g * (Δl_g * ω_g * M_m) ^ 2 / (2 * (r_m + k) ^ 2) := by
      dsimp only [a, b]; field_simp
    simpa [a, hba] using hlc
  refine ⟨fun t ht ↦ (hV_hd t ht).2, hV_exp, fun t ht ↦ ?_⟩
  have h := norm_sq_le_of_lyapunov_exp hlg hγ (hV_exp t ht)
  have hC : 2 / l_g * ((2 * rBar + ε) ^ 2 / (2 * γ_r) +
      l_g * (Δl_g * ω_g * M_m) ^ 2 / (2 * (r_m + k) ^ 2)) =
      (2 * rBar + ε) ^ 2 / (l_g * γ_r) + (Δl_g * ω_g * M_m) ^ 2 / (r_m + k) ^ 2 := by
    field_simp
  rwa [hC] at h

/-- Counterexample showing that the stability claim fails when `Δl_g ≠ 0`: a constant nonzero
tracking error solves the closed-loop ODE and projection update law identically. -/
theorem theorem1_counterexample_nonzero_delta_l :
    let l_g : ℝ := 3
    let l_g0 : ℝ := 1
    let Δl_g : ℝ := 2
    let r_g : ℝ := 1
    let r_m : ℝ := 1
    let k : ℝ := 1
    let ω_g : ℝ := 1
    let γ_r : ℝ := 1
    let rBar : ℝ := 2
    let ε : ℝ := 1
    let i_m : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, 0]
    let i_tilde : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![-(1 / 2), -(1 / 2)]
    let r_hat : ℝ → ℝ := fun _ ↦ 1
    (l_g = l_g0 + Δl_g) ∧ (|r_g| ≤ rBar) ∧ (|r_hat 0| < rBar) ∧
      (∀ t ≥ 0, HasDerivAt i_tilde 0 t) ∧ (∀ t ≥ 0, HasDerivAt r_hat 0 t) ∧
      (∀ t ≥ 0, l_g • (0 : EuclideanSpace ℝ (Fin 2)) =
        -(r_m + k) • i_tilde t + (r_hat t - r_g) • (i_tilde t + i_m t) +
          (Δl_g * ω_g) • skewJVec (i_tilde t + i_m t)) ∧
      (∀ t ≥ 0, (0 : ℝ) =
        γ_r * smoothProj rBar ε (r_hat t) (-⟪i_tilde t, i_tilde t + i_m t⟫)) ∧
      (∀ t : ℝ, ‖i_tilde t‖ ^ 2 = 1 / 2) ∧
      ¬ Filter.Tendsto i_tilde Filter.atTop (nhds 0) := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, fun t _ ↦ hasDerivAt_const t _,
    fun t _ ↦ hasDerivAt_const t _, ?_, ?_, ?_, ?_⟩
  · intro t _; ext j; fin_cases j
    · simp [skewJVec_apply_zero]; norm_num
    · simp [skewJVec_apply_one]; norm_num
  · intro t _
    have hinner : ⟪(WithLp.toLp 2 ![-(1 / 2), -(1 / 2)] : EuclideanSpace ℝ (Fin 2)),
        (WithLp.toLp 2 ![-(1 / 2), -(1 / 2)] : EuclideanSpace ℝ (Fin 2)) +
          (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))⟫ = 0 := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_two, PiLp.add_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    rw [hinner, neg_zero, smoothProj_zero_arg, mul_zero]
  · intro t
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · intro htend
    rw [tendsto_const_nhds_iff] at htend
    have h0 := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) htend
    norm_num at h0

/-- Counterexample showing that full-state convergence `(i_tilde, r_hat - r_g) → (0, 0)` fails
even when `Δl_g = 0` and `|r_g| ≤ rBar`, because the zero reference current leaves `r_hat`
unexcited. -/
theorem theorem1_counterexample_full_state_gas_fails :
    let l_g : ℝ := 1
    let r_m : ℝ := 1
    let k : ℝ := 1
    let γ_r : ℝ := 1
    let rBar : ℝ := 2
    let ε : ℝ := 1
    let r_g : ℝ := 1
    let i_m : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let i_tilde : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let r_hat : ℝ → ℝ := fun _ ↦ 0
    (|r_g| ≤ rBar) ∧ (|r_hat 0| < rBar) ∧
      (∀ t ≥ 0, HasDerivAt i_tilde 0 t) ∧ (∀ t ≥ 0, HasDerivAt r_hat 0 t) ∧
      (∀ t ≥ 0, l_g • (0 : EuclideanSpace ℝ (Fin 2)) =
        -(r_m + k) • i_tilde t + (r_hat t - r_g) • (i_tilde t + i_m t)) ∧
      (∀ t ≥ 0, (0 : ℝ) =
        γ_r * smoothProj rBar ε (r_hat t) (-⟪i_tilde t, i_tilde t + i_m t⟫)) ∧
      (∀ t : ℝ, r_hat t - r_g = -1) ∧
      ¬ Filter.Tendsto (fun t ↦ r_hat t - r_g) Filter.atTop (nhds 0) := by
  dsimp only
  refine ⟨by norm_num, by norm_num, fun t _ ↦ hasDerivAt_const t _,
    fun t _ ↦ hasDerivAt_const t _, fun t _ ↦ by simp, fun t _ ↦ by simp,
    fun t ↦ by norm_num, ?_⟩
  intro htend; rw [tendsto_const_nhds_iff] at htend; norm_num at htend

/-- Counterexample showing necessity of the true-parameter bound `|r_g| ≤ rBar` even when
`Δl_g = 0`: for `r_g = 5`, `rBar = 1`, `ε = 1`, and constant reference current `i_m(t) = (1, 0)`,
no differentiable closed-loop trajectory with `|r_hat(0)| < rBar` satisfies `i_tilde(t) → 0`. -/
theorem theorem1_counterexample_missing_true_param_bound
    {i_tilde i_tilde' : ℝ → EuclideanSpace ℝ (Fin 2)} {r_hat r_hat' : ℝ → ℝ}
    (hr0 : |r_hat 0| < 1)
    (hi_deriv : ∀ t ≥ 0, HasDerivAt i_tilde (i_tilde' t) t)
    (hr_deriv : ∀ t ≥ 0, HasDerivAt r_hat (r_hat' t) t)
    (hi_ode : ∀ t ≥ 0, (1 : ℝ) • i_tilde' t =
      -((1 : ℝ) + 1) • i_tilde t +
        (r_hat t - 5) • (i_tilde t + (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))))
    (hr_ode : ∀ t ≥ 0, r_hat' t =
      1 * smoothProj 1 1 (r_hat t)
        (-⟪i_tilde t, i_tilde t + (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))⟫)) :
    ¬ Filter.Tendsto i_tilde Filter.atTop (nhds 0) := by
  have hr_inv : ∀ t ≥ 0, |r_hat t| ≤ 1 + 1 :=
    smoothProj_abs_le_of_ode (rBar := 1) (ε := 1) (γ := 1)
      (by norm_num) (by norm_num) (by norm_num) (by linarith) fun t ht ↦ by
        rw [← hr_ode t ht]; exact hr_deriv t ht
  intro htend
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend (1 / 4) (by norm_num)
  let T : ℝ := max N 0
  have hT0 : 0 ≤ T := le_max_right N 0
  have hsmall : ∀ t ≥ T, |(i_tilde t).ofLp 0| < 1 / 4 := fun t ht ↦ by
    have hdist := hN t (le_trans (le_max_left N 0) ht)
    rw [dist_zero_right] at hdist
    exact lt_of_le_of_lt
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (i_tilde t) 0) hdist
  let g : ℝ → ℝ := fun t ↦ (i_tilde t).ofLp 0 + t
  have hg_deriv : ∀ t ≥ T, HasDerivAt g ((i_tilde' t).ofLp 0 + 1) t ∧
      (i_tilde' t).ofLp 0 + 1 ≤ 0 := fun t ht ↦ by
    have ht0 : 0 ≤ t := le_trans hT0 ht
    refine ⟨(hasDerivAt_coord (hi_deriv t ht0) 0).add (hasDerivAt_id t), ?_⟩
    have hode0 := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) (hi_ode t ht0)
    simp only [one_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.isValue,
      Matrix.cons_val_zero] at hode0
    have hrt : r_hat t ≤ 2 := by linarith [(abs_le.mp (hr_inv t ht0)).2]
    have hxt := abs_lt.mp (hsmall t ht)
    nlinarith
  have hanti : AntitoneOn g (Icc T (T + 2)) :=
    antitoneOn_of_deriv_nonpos (convex_Icc T (T + 2))
      (fun t ht ↦ (hg_deriv t ht.1).1.continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        exact (hg_deriv t ht.1.le).1.differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht; rw [(hg_deriv t ht.1.le).1.deriv]; exact (hg_deriv t ht.1.le).2)
  have hle : g (T + 2) ≤ g T :=
    hanti (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith)) (by linarith)
  have hT_small := abs_lt.mp (hsmall T le_rfl)
  have hT2_small := abs_lt.mp (hsmall (T + 2) (by linarith))
  dsimp only [g] at hle; linarith

/-! ### Part 3: Uniform Transient Bounds, Damped-Oscillator Counterexample, and Power Bounds -/

/-- Sharp repaired uniform transient current-error bounds derived directly from Lyapunov
monotonicity `V(t) ≤ V(0)` when `Δl_g = 0`, `|r_g| ≤ rBar`, and `|r_hat(0)| < rBar`. -/
theorem prop1_repaired_monotonicity_bound {l_g r_m k γ_r rBar ε r_g : ℝ}
    {i_tilde i_tilde' i_m : ℝ → EuclideanSpace ℝ (Fin 2)} {r_hat r_hat' : ℝ → ℝ}
    (hlg : 0 < l_g) (hrm : 0 < r_m) (hk : 0 < k) (hγ : 0 < γ_r) (hrBar : 0 < rBar) (hε : 0 < ε)
    (hrg : |r_g| ≤ rBar) (hr0 : |r_hat 0| < rBar)
    (hi_deriv : ∀ t ≥ 0, HasDerivAt i_tilde (i_tilde' t) t)
    (hr_deriv : ∀ t ≥ 0, HasDerivAt r_hat (r_hat' t) t)
    (hi_ode : ∀ t ≥ 0, l_g • i_tilde' t =
      -(r_m + k) • i_tilde t + (r_hat t - r_g) • (i_tilde t + i_m t))
    (hr_ode : ∀ t ≥ 0, r_hat' t =
      γ_r * smoothProj rBar ε (r_hat t) (-⟪i_tilde t, i_tilde t + i_m t⟫)) :
    ∀ t ≥ 0,
      ‖i_tilde t‖ ^ 2 ≤ ‖i_tilde 0‖ ^ 2 + (r_hat 0 - r_g) ^ 2 / (l_g * γ_r) ∧
        ‖i_tilde t‖ ≤ ‖i_tilde 0‖ + |r_hat 0 - r_g| / Real.sqrt (l_g * γ_r) ∧
        ‖i_tilde t‖ ≤ ‖i_tilde 0‖ + 2 * rBar / Real.sqrt (l_g * γ_r) := by
  have hV_le := ibr_lyapunov_le_zero_of_zero_delta_l hrm hk hγ hrBar hε hrg
    hi_deriv hr_deriv hi_ode hr_ode
  intro t ht
  have hsq : ‖i_tilde t‖ ^ 2 ≤ ‖i_tilde 0‖ ^ 2 + (r_hat 0 - r_g) ^ 2 / (l_g * γ_r) := by
    have h := norm_sq_le_of_lyapunov_exp (e := 1) (C := 0) hlg hγ (by simpa using hV_le t ht)
    simpa using h
  have hsqrt_pos : 0 < Real.sqrt (l_g * γ_r) := Real.sqrt_pos.mpr (mul_pos hlg hγ)
  have hlin : ‖i_tilde t‖ ≤ ‖i_tilde 0‖ + |r_hat 0 - r_g| / Real.sqrt (l_g * γ_r) := by
    have hterm_sq : (|r_hat 0 - r_g| / Real.sqrt (l_g * γ_r)) ^ 2 =
        (r_hat 0 - r_g) ^ 2 / (l_g * γ_r) := by
      rw [div_pow, sq_abs, Real.sq_sqrt (mul_pos hlg hγ).le]
    have hnonneg : 0 ≤ |r_hat 0 - r_g| / Real.sqrt (l_g * γ_r) := by positivity
    nlinarith [norm_nonneg (i_tilde t), norm_nonneg (i_tilde 0)]
  have herr : |r_hat 0 - r_g| ≤ 2 * rBar := by
    calc |r_hat 0 - r_g| ≤ |r_hat 0| + |r_g| := abs_sub _ _
      _ ≤ rBar + rBar := add_le_add hr0.le hrg
      _ = 2 * rBar := by ring
  exact ⟨hsq, hlin, by linarith [div_le_div_of_nonneg_right herr hsqrt_pos.le]⟩

/-- Sharp repaired exponential transient envelope obtained via the scalar comparison lemma with
the corrected `2 rBar + ε` parameter-error bound and `l_g / 2` Lyapunov normalization. -/
theorem prop1_repaired_comparison_envelope {l_g r_m k γ_r rBar ε r_g : ℝ}
    {i_tilde i_tilde' i_m : ℝ → EuclideanSpace ℝ (Fin 2)} {r_hat r_hat' : ℝ → ℝ}
    (hlg : 0 < l_g) (hrm : 0 < r_m) (hk : 0 < k) (hγ : 0 < γ_r) (hrBar : 0 < rBar) (hε : 0 < ε)
    (hrg : |r_g| ≤ rBar) (hr0 : |r_hat 0| < rBar)
    (hi_deriv : ∀ t ≥ 0, HasDerivAt i_tilde (i_tilde' t) t)
    (hr_deriv : ∀ t ≥ 0, HasDerivAt r_hat (r_hat' t) t)
    (hi_ode : ∀ t ≥ 0, l_g • i_tilde' t =
      -(r_m + k) • i_tilde t + (r_hat t - r_g) • (i_tilde t + i_m t))
    (hr_ode : ∀ t ≥ 0, r_hat' t =
      γ_r * smoothProj rBar ε (r_hat t) (-⟪i_tilde t, i_tilde t + i_m t⟫)) :
    let V : ℝ → ℝ := fun t ↦ ibrLyapunov l_g γ_r (i_tilde t) (r_hat t - r_g)
    ∀ t ≥ 0,
      V t ≤ Real.exp (-(2 * k / l_g) * t) * V 0 +
          ((2 * rBar + ε) ^ 2 / (2 * γ_r)) * (1 - Real.exp (-(2 * k / l_g) * t)) ∧
        ‖i_tilde t‖ ^ 2 ≤
          Real.exp (-(2 * k / l_g) * t) *
            (‖i_tilde 0‖ ^ 2 + (r_hat 0 - r_g) ^ 2 / (l_g * γ_r)) +
          ((2 * rBar + ε) ^ 2 / (l_g * γ_r)) * (1 - Real.exp (-(2 * k / l_g) * t)) := by
  dsimp only
  let V : ℝ → ℝ := fun t ↦ ibrLyapunov l_g γ_r (i_tilde t) (r_hat t - r_g)
  obtain ⟨_, hr_err⟩ := r_hat_err_le_of_ode hrBar hε hγ hrg hr0 hr_deriv hr_ode
  have hV_deriv := ibr_lyapunov_deriv_le_zero_delta_l hγ hrBar hε hrg
    hi_deriv hr_deriv hi_ode hr_ode
  let a : ℝ := 2 * k / l_g
  let b : ℝ := (k / (l_g * γ_r)) * (2 * rBar + ε) ^ 2
  have hcomp : ∀ t ≥ 0, deriv V t ≤ -a * V t + b := fun t ht ↦ by
    have herr_sq : (r_hat t - r_g) ^ 2 ≤ (2 * rBar + ε) ^ 2 := by
      nlinarith [sq_abs (r_hat t - r_g), abs_nonneg (r_hat t - r_g), hr_err t ht]
    have hcoeff : 0 < k / (l_g * γ_r) := by positivity
    have hrew : -a * V t + (k / (l_g * γ_r)) * (r_hat t - r_g) ^ 2 = -k * ‖i_tilde t‖ ^ 2 := by
      dsimp only [a, V]; rw [ibrLyapunov_def]; field_simp; ring
    have hrm_sq : 0 ≤ r_m * ‖i_tilde t‖ ^ 2 := by positivity
    dsimp only [b]; nlinarith [(hV_deriv t ht).2]
  intro t ht
  have hV_bound : V t ≤ Real.exp (-(2 * k / l_g) * t) * V 0 +
      ((2 * rBar + ε) ^ 2 / (2 * γ_r)) * (1 - Real.exp (-(2 * k / l_g) * t)) := by
    have hlc := linear_comparison_le (by positivity : 0 < a) (fun s hs ↦ (hV_deriv s hs).1)
      hcomp t ht
    have hba : b / a = (2 * rBar + ε) ^ 2 / (2 * γ_r) := by dsimp only [a, b]; field_simp
    simpa [a, hba] using hlc
  refine ⟨hV_bound, ?_⟩
  have h := norm_sq_le_of_lyapunov_exp hlg hγ hV_bound
  have hC : 2 / l_g * ((2 * rBar + ε) ^ 2 / (2 * γ_r)) = (2 * rBar + ε) ^ 2 / (l_g * γ_r) := by
    field_simp
  rwa [hC] at h

/-- Exact closed-form damped harmonic oscillator counterexample proving that the published uniform
bound `‖i_tilde(t)‖ ≤ ‖i_tilde(0)‖ + rBar / √(2 γ_r)` fails even under all repaired hypotheses
(`Δl_g = 0`, `|r_g| ≤ rBar`, `|r_hat(0)| < rBar`, bounded `i_m`). -/
theorem prop1_counterexample_false_as_stated :
    let l_g : ℝ := 1 / 101
    let r_m : ℝ := 1 / 101
    let k : ℝ := 1 / 101
    let γ_r : ℝ := 1
    let rBar : ℝ := 3
    let ε : ℝ := 1
    let r_g : ℝ := 1
    let x : ℝ → ℝ := fun t ↦ -(101 / 10) * Real.exp (-t) * Real.sin (10 * t)
    let y : ℝ → ℝ := fun t ↦ -Real.exp (-t) * (Real.cos (10 * t) + (1 / 10) * Real.sin (10 * t))
    let i_tilde : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![x t, 0]
    let r_hat : ℝ → ℝ := fun t ↦ 1 + y t
    let i_m : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![1 - x t, 0]
    let x' : ℝ → ℝ := fun t ↦
      (101 / 10) * Real.exp (-t) * Real.sin (10 * t) - 101 * Real.exp (-t) * Real.cos (10 * t)
    let i_tilde' : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![x' t, 0]
    (|r_g| ≤ rBar) ∧ (|r_hat 0| < rBar) ∧ (∀ t ≥ 0, |r_hat t| ≤ rBar) ∧
      (∀ t ≥ 0, ‖i_m t‖ ≤ 12) ∧ (∀ t ≥ 0, HasDerivAt i_tilde (i_tilde' t) t) ∧
      (∀ t ≥ 0, HasDerivAt r_hat (-x t) t) ∧
      (∀ t ≥ 0, l_g • i_tilde' t =
        -(r_m + k) • i_tilde t + (r_hat t - r_g) • (i_tilde t + i_m t)) ∧
      (∀ t ≥ 0, -x t =
        γ_r * smoothProj rBar ε (r_hat t) (-⟪i_tilde t, i_tilde t + i_m t⟫)) ∧
      0 < Real.pi / 20 ∧
      ‖i_tilde 0‖ + rBar / Real.sqrt (2 * γ_r) < ‖i_tilde (Real.pi / 20)‖ := by
  dsimp only
  let x : ℝ → ℝ := fun t ↦ -(101 / 10) * Real.exp (-t) * Real.sin (10 * t)
  let y : ℝ → ℝ := fun t ↦ -Real.exp (-t) * (Real.cos (10 * t) + (1 / 10) * Real.sin (10 * t))
  let x' : ℝ → ℝ := fun t ↦
    (101 / 10) * Real.exp (-t) * Real.sin (10 * t) - 101 * Real.exp (-t) * Real.cos (10 * t)
  let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hsum_e0 : ∀ t : ℝ, (WithLp.toLp 2 ![x t, 0] : EuclideanSpace ℝ (Fin 2)) +
      (WithLp.toLp 2 ![1 - x t, 0] : EuclideanSpace ℝ (Fin 2)) = e0 := fun t ↦ by
    rw [toLp_pair_zero_eq_smul (x t), toLp_pair_zero_eq_smul (1 - x t), ← add_smul]
    norm_num [e0]
  have hexp_le : ∀ t ≥ 0, Real.exp (-t) ≤ 1 := fun t ht ↦ Real.exp_le_one_iff.mpr (by linarith)
  have hr_abs : ∀ t ≥ 0, |1 + y t| ≤ 3 := fun t ht ↦ by
    have hy : |y t| ≤ 11 / 10 := by
      dsimp only [y]; rw [abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
      have htri : |Real.cos (10 * t) + (1 / 10) * Real.sin (10 * t)| ≤ 11 / 10 := by
        calc |Real.cos (10 * t) + (1 / 10) * Real.sin (10 * t)|
            ≤ |Real.cos (10 * t)| + (1 / 10) * |Real.sin (10 * t)| := by
                simpa [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)] using
                  abs_add_le (Real.cos (10 * t)) ((1 / 10) * Real.sin (10 * t))
          _ ≤ 11 / 10 := by linarith [Real.abs_cos_le_one (10 * t), Real.abs_sin_le_one (10 * t)]
      nlinarith [mul_le_mul (hexp_le t ht) htri (abs_nonneg _) zero_le_one]
    have := abs_add_le (1 : ℝ) (y t); norm_num at this; linarith
  have him_bdd : ∀ t ≥ 0, ‖(WithLp.toLp 2 ![1 - x t, 0] : EuclideanSpace ℝ (Fin 2))‖ ≤ 12 :=
    fun t ht ↦ by
      rw [toLp_pair_zero_eq_smul (1 - x t), norm_smul, Real.norm_eq_abs, norm_toLp_e0, mul_one]
      have hx_le : |x t| ≤ 101 / 10 := by
        dsimp only [x]
        rw [abs_mul, abs_mul, abs_of_neg (by norm_num : -(101 / 10 : ℝ) < 0),
          abs_of_pos (Real.exp_pos _)]
        nlinarith [mul_le_mul (hexp_le t ht) (Real.abs_sin_le_one (10 * t)) (abs_nonneg _)
          zero_le_one]
      have := abs_sub (1 : ℝ) (x t); norm_num at this; linarith
  have hx_deriv : ∀ t : ℝ, HasDerivAt x (x' t) t := fun t ↦ by
    have he : HasDerivAt (fun s ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    have hs : HasDerivAt (fun s ↦ Real.sin (10 * s)) (Real.cos (10 * t) * 10) t := by
      simpa using ((hasDerivAt_id t).const_mul 10).sin
    convert (he.const_mul (-(101 / 10 : ℝ))).fun_mul hs using 1
    dsimp only [x']; ring
  have hr_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ 1 + y s) (-x t) t := fun t ↦ by
    have he : HasDerivAt (fun s ↦ -Real.exp (-s)) (Real.exp (-t)) t := by
      simpa using ((hasDerivAt_neg t).exp).fun_neg
    have hc : HasDerivAt (fun s ↦ Real.cos (10 * s)) (-Real.sin (10 * t) * 10) t := by
      simpa using ((hasDerivAt_id t).const_mul 10).cos
    have hs : HasDerivAt (fun s ↦ (1 / 10 : ℝ) * Real.sin (10 * s))
        ((1 / 10 : ℝ) * (Real.cos (10 * t) * 10)) t := by
      simpa using (((hasDerivAt_id t).const_mul 10).sin).const_mul (1 / 10 : ℝ)
    convert (he.fun_mul (hc.fun_add hs)).const_add (1 : ℝ) using 1
    dsimp only [x]; ring
  refine ⟨by norm_num, by norm_num, hr_abs, him_bdd, ?_, fun t _ ↦ hr_deriv t, ?_, ?_,
    by positivity, ?_⟩
  · intro t _
    have hfn : (fun s ↦ (WithLp.toLp 2 ![x s, 0] : EuclideanSpace ℝ (Fin 2))) =
        (fun s ↦ x s • e0) := funext fun s ↦ toLp_pair_zero_eq_smul (x s)
    rw [hfn, toLp_pair_zero_eq_smul (x' t)]
    exact (hx_deriv t).smul_const e0
  · intro t _
    rw [hsum_e0 t, toLp_pair_zero_eq_smul (x' t), toLp_pair_zero_eq_smul (x t),
      smul_smul, smul_smul, ← add_smul]
    congr 1; dsimp only [x, y, x']; ring
  · intro t ht
    rw [smoothProj_of_abs_le (by norm_num) (by norm_num) (hr_abs t ht), hsum_e0 t,
      toLp_pair_zero_eq_smul (x t), inner_smul_left, real_inner_self_eq_norm_sq, norm_toLp_e0]
    simp [x]
  · have h0 : ‖(WithLp.toLp 2 ![x 0, 0] : EuclideanSpace ℝ (Fin 2))‖ = 0 := by
      rw [toLp_pair_zero_eq_smul (x 0)]; simp [x]
    have hpi : ‖(WithLp.toLp 2 ![x (Real.pi / 20), 0] : EuclideanSpace ℝ (Fin 2))‖ =
        (101 / 10) * Real.exp (-(Real.pi / 20)) := by
      rw [toLp_pair_zero_eq_smul (x (Real.pi / 20)), norm_smul, Real.norm_eq_abs, norm_toLp_e0,
        mul_one]
      dsimp only [x]
      have harg : 10 * (Real.pi / 20) = Real.pi / 2 := by ring
      rw [harg, Real.sin_pi_div_two, mul_one, abs_mul,
        abs_of_neg (by norm_num : -(101 / 10 : ℝ) < 0), abs_of_pos (Real.exp_pos _)]
      ring
    have hexp_gt : 4 / 5 < Real.exp (-(Real.pi / 20)) := by
      linarith [Real.add_one_le_exp (-(Real.pi / 20)), Real.pi_lt_four]
    have hrhs_le : (3 : ℝ) / Real.sqrt (2 * 1) ≤ 3 :=
      div_le_self (by norm_num) (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num)
    rw [h0, hpi, zero_add]; linarith

/-- Pointwise single-IBR active and reactive power error bounds from a current tracking error
bound `‖i - i_m‖ ≤ B`. -/
theorem single_ibr_power_diff_bounds {v_g i i_m : EuclideanSpace ℝ (Fin 2)} {B : ℝ}
    (hB : ‖i - i_m‖ ≤ B) :
    |activePower v_g i - activePower v_g i_m| ≤ ‖v_g‖ * B ∧
      |reactivePower v_g i - reactivePower v_g i_m| ≤ ‖v_g‖ * B := by
  constructor
  · rw [activePower_def, activePower_def, ← inner_sub_right]
    exact le_trans (abs_real_inner_le_norm v_g (i - i_m))
      (mul_le_mul_of_nonneg_left hB (norm_nonneg v_g))
  · rw [reactivePower_def, reactivePower_def, ← inner_sub_right, ← skewJVec_sub]
    calc |⟪v_g, skewJVec (i - i_m)⟫|
        ≤ ‖v_g‖ * ‖skewJVec (i - i_m)‖ := abs_real_inner_le_norm _ _
      _ = ‖v_g‖ * ‖i - i_m‖ := by rw [norm_skewJVec]
      _ ≤ ‖v_g‖ * B := mul_le_mul_of_nonneg_left hB (norm_nonneg v_g)

/-- Single-IBR active and reactive power tracking bounds combining a current tracking bound
`‖i(t) - i_m(t)‖ ≤ B` with the fault-free reference model exponential tracking identity. -/
theorem single_ibr_power_bounds {l_m r_m k ω_g p_ref q_ref B : ℝ}
    {v_g : EuclideanSpace ℝ (Fin 2)} {i i_m i_m' : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hlm : 0 < l_m) (hv : v_g ≠ 0)
    (hB : ∀ t ≥ 0, ‖i t - i_m t‖ ≤ B)
    (hderiv : ∀ t ≥ 0, HasDerivAt i_m (i_m' t) t)
    (hode : ∀ t ≥ 0,
      l_m • i_m' t =
        -((r_m + k) • (i_m t - refCurrent v_g p_ref q_ref) -
          (l_m * ω_g) • skewJVec (i_m t - refCurrent v_g p_ref q_ref))) :
    ∀ t ≥ 0,
      |activePower v_g (i t) - activePower v_g (i_m t)| ≤ ‖v_g‖ * B ∧
        |reactivePower v_g (i t) - reactivePower v_g (i_m t)| ≤ ‖v_g‖ * B ∧
        |activePower v_g (i t) - p_ref| ≤
          ‖v_g‖ * (B + ‖i_m 0 - refCurrent v_g p_ref q_ref‖ *
            Real.exp (-((r_m + k) / l_m) * t)) ∧
        |reactivePower v_g (i t) - q_ref| ≤
          ‖v_g‖ * (B + ‖i_m 0 - refCurrent v_g p_ref q_ref‖ *
            Real.exp (-((r_m + k) / l_m) * t)) := by
  intro t ht
  have hdiff := single_ibr_power_diff_bounds (v_g := v_g) (hB t ht)
  have href := single_ibr_power_diff_bounds (v_g := v_g) (i := i_m t)
    (i_m := refCurrent v_g p_ref q_ref) (le_of_eq (refModel_norm_eq hlm hderiv hode t ht))
  rw [activePower_refCurrent hv, reactivePower_refCurrent hv] at href
  refine ⟨hdiff.1, hdiff.2, ?_, ?_⟩
  · have htri := abs_add_le (activePower v_g (i t) - activePower v_g (i_m t))
      (activePower v_g (i_m t) - p_ref)
    rw [sub_add_sub_cancel] at htri; linarith
  · have htri := abs_add_le (reactivePower v_g (i t) - reactivePower v_g (i_m t))
      (reactivePower v_g (i_m t) - q_ref)
    rw [sub_add_sub_cancel] at htri; linarith

/-- Aggregate active-power tracking bound for `n` parallel IBRs sharing the grid voltage `v_g`. -/
theorem multi_ibr_active_power_bound {n : ℕ} {v_g : EuclideanSpace ℝ (Fin 2)}
    {i_k : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)} {p_ref_k R_k : Fin n → ℝ} {t : ℝ}
    (hbound : ∀ k : Fin n, |activePower v_g (i_k k t) - p_ref_k k| ≤ ‖v_g‖ * R_k k) :
    |∑ k : Fin n, activePower v_g (i_k k t) - ∑ k : Fin n, p_ref_k k| ≤
      ‖v_g‖ * ∑ k : Fin n, R_k k := by
  calc |∑ k : Fin n, activePower v_g (i_k k t) - ∑ k : Fin n, p_ref_k k|
      = |∑ k : Fin n, (activePower v_g (i_k k t) - p_ref_k k)| := by rw [Finset.sum_sub_distrib]
    _ ≤ ∑ k : Fin n, |activePower v_g (i_k k t) - p_ref_k k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin n, ‖v_g‖ * R_k k := Finset.sum_le_sum fun k _ ↦ hbound k
    _ = ‖v_g‖ * ∑ k : Fin n, R_k k := (Finset.mul_sum _ _ _).symm

end Papers.arxiv_2503_09028
