module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lin (Franklin) Feng, Yue Hu, and Xu Kuang,
   "Prioritizing Recurrent Services", arXiv:2509.11383 (2025-09-14),
   https://arxiv.org/abs/2509.11383v1.
   Original paper copyright (c) 2025 Lin (Franklin) Feng, Yue Hu, and Xu Kuang, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors or copyright holders is implied.
   See README.md. -/

public import Papers.arxiv_2509_11383.StageFormulas

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Small-Load Clearing-Time and Stage-Duration Expansions

Formalization of the linear Stage-A and Stage-B clearing-time bounds (including the large-load
brackets used in `\eqref{eq:Delta_j_inf}`) and the small-load ($\varepsilon \to 0^+$) asymptotic
expansions for $t_i(\varepsilon)$, $a_i(\varepsilon)$, and $\Delta_j(\varepsilon) = O(x)$ in
Appendix A.2.1 and Appendix A.3 of Lin (Franklin) Feng, Yue Hu, and Xu
Kuang, *Prioritizing Recurrent Services* (`arXiv:2509.11383`, 2025-09-14).

## Main declarations

- `Papers.arxiv_2509_11383.stageA_time_bounds`,
  `Papers.arxiv_2509_11383.stageA_time_power_bounds`,
  `Papers.arxiv_2509_11383.stageA_time_taylor2`,
  `Papers.arxiv_2509_11383.stageA_time_taylor3`,
  `Papers.arxiv_2509_11383.stageA_alloc_taylor2`: linear bounds $x \le t_i \le x/(1 - r_i)$ and
  small-load expansions for $t_i(\varepsilon)$ and $a_i(\varepsilon)$ in $x = \varepsilon/\mu$.
- `Papers.arxiv_2509_11383.stageB_duration_linear_bound`,
  `Papers.arxiv_2509_11383.stageB_duration_power_bounds`,
  `Papers.arxiv_2509_11383.stageB_duration_taylor2`: Lemma `\ref{lem:Delta_j_Ox}` proving
  $\Delta_j(\varepsilon) = O(x)$ as $x = \varepsilon/\mu \to 0^+$ and its second-order
  small-load expansion.

## Source correspondence

- Appendix A.2 (`\eqref{eq:ti_eps}`, `\eqref{eq:Delta_j}`–`\eqref{eq:Delta_j_inf}`), Appendix
  A.2.1 (lines 448–472), & Appendix A.3 (`\label{lem:Delta_j_Ox}`, lines 565–590):
  `stageA_time_bounds`, `stageA_time_power_bounds`, `stageA_time_taylor2`,
  `stageA_time_taylor3`, `stageA_alloc_taylor2`, `stageB_duration_linear_bound`,
  `stageB_duration_power_bounds`, `stageB_duration_taylor2`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace Papers.arxiv_2509_11383

/-! ### 1. Clearing-time bounds and integral identities for Stage A and Stage B -/

/-- Linear bounds $x \le t_i \le x / (1 - r_i)$ and large-load bound
$x / (1 - r_i) - r_i / ((1 - r_i) \gamma_i) \le t_i$ for any solution $t_i \ge 0$ to
$\varepsilon = \mu[(1 - r_i) t_i + (r_i / \gamma_i)(1 - e^{-\gamma_i t_i})]$ with
$x = \varepsilon / \mu$. -/
theorem stageA_time_bounds {ri γi μ eps ti : ℝ}
    (hri₀ : 0 < ri) (hri₁ : ri < 1) (hγi : 0 < γi) (hμ : 0 < μ) (hti : 0 ≤ ti)
    (heq : eps = μ * ((1 - ri) * ti + (ri / γi) * (1 - Real.exp (-γi * ti)))) :
    let x : ℝ := eps / μ
    x ≤ ti ∧ ti ≤ x / (1 - ri) ∧ x / (1 - ri) - ri / ((1 - ri) * γi) ≤ ti := by
  intro x
  have h1mr : 0 < 1 - ri := sub_pos.2 hri₁
  have hx_eq : x = (1 - ri) * ti + (ri / γi) * (1 - Real.exp (-γi * ti)) := by
    dsimp only [x]
    rw [heq, mul_div_cancel_left₀ _ hμ.ne']
  have hexp_le : Real.exp (-γi * ti) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have hexp_ge : 1 - γi * ti ≤ Real.exp (-γi * ti) := by
    have h1 := Real.one_sub_le_exp_neg (γi * ti)
    rw [← neg_mul] at h1
    linarith
  have hterm_nn : 0 ≤ (ri / γi) * (1 - Real.exp (-γi * ti)) :=
    mul_nonneg (div_nonneg hri₀.le hγi.le) (sub_nonneg.2 hexp_le)
  have hterm_le_ti : (ri / γi) * (1 - Real.exp (-γi * ti)) ≤ ri * ti := by
    have hsub : 1 - Real.exp (-γi * ti) ≤ γi * ti := by linarith
    calc (ri / γi) * (1 - Real.exp (-γi * ti))
        ≤ (ri / γi) * (γi * ti) := mul_le_mul_of_nonneg_left hsub (div_nonneg hri₀.le hγi.le)
      _ = ri * ti := by field_simp [hγi.ne']
  have hterm_le_const : (ri / γi) * (1 - Real.exp (-γi * ti)) ≤ ri / γi := by
    have hsub : 1 - Real.exp (-γi * ti) ≤ 1 := sub_le_self 1 (Real.exp_pos _).le
    calc (ri / γi) * (1 - Real.exp (-γi * ti))
        ≤ (ri / γi) * 1 := mul_le_mul_of_nonneg_left hsub (div_nonneg hri₀.le hγi.le)
      _ = ri / γi := mul_one _
  refine ⟨?_, (le_div_iff₀ h1mr).2 (by linarith), ?_⟩
  · linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ h1mr]
    have hmul : (ti + ri / ((1 - ri) * γi)) * (1 - ri) = (1 - ri) * ti + ri / γi := by
      field_simp [h1mr.ne', hγi.ne']
    linarith

private lemma stageB_returnQueue_eq_integral {rj γj lami ai Δ : ℝ} (hγj : γj ≠ 0) :
    (rj / γj) * (1 - Real.exp (-γj * Δ)) - rj * ai * resonantReturnIntegral γj lami Δ =
      rj * ∫ s in (0 : ℝ)..Δ, Real.exp (-γj * (Δ - s)) * (1 - ai * Real.exp (-lami * s)) := by
  have heq : (fun s ↦ Real.exp (-γj * (Δ - s)) * (1 - ai * Real.exp (-lami * s))) =
      fun s ↦ Real.exp (-γj * (Δ - s)) -
        ai * (Real.exp (-γj * (Δ - s)) * Real.exp (-lami * s)) := by
    ext s; ring
  rw [heq, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 Δ)
    (Continuous.intervalIntegrable (by fun_prop) 0 Δ), intervalIntegral.integral_const_mul,
    resonantReturnIntegral_apply]
  have hd : ∀ s, HasDerivAt (fun x ↦ Real.exp (-γj * (Δ - x)) / γj)
      (Real.exp (-γj * (Δ - s))) s := fun s ↦ by
    have hl : HasDerivAt (fun x ↦ -γj * (Δ - x)) γj s := by
      refine (((hasDerivAt_id s).const_sub Δ).const_mul (-γj)).congr_deriv ?_
      ring
    refine (hl.exp.div_const γj).congr_deriv ?_
    field_simp
  have hint : ∫ s in (0 : ℝ)..Δ, Real.exp (-γj * (Δ - s)) = (1 - Real.exp (-γj * Δ)) / γj := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
      (Continuous.intervalIntegrable (by fun_prop) 0 Δ)]
    simp only [sub_self, sub_zero, mul_zero, Real.exp_zero]
    field_simp
  rw [hint]
  ring

private lemma stageB_returnQueue_bounds {rj γj lami ai Δ : ℝ}
    (hrj : 0 < rj) (hγj : 0 < γj) (hlami : 0 < lami)
    (hai₀ : 0 ≤ ai) (hai₁ : ai ≤ 1) (hΔ : 0 ≤ Δ) :
    let qrDivμ : ℝ := (rj / γj) * (1 - Real.exp (-γj * Δ)) -
      rj * ai * resonantReturnIntegral γj lami Δ
    0 ≤ qrDivμ ∧ qrDivμ ≤ rj * Δ ∧ qrDivμ ≤ rj / γj := by
  intro qrDivμ
  have hrew : qrDivμ =
      rj * ∫ s in (0 : ℝ)..Δ, Real.exp (-γj * (Δ - s)) * (1 - ai * Real.exp (-lami * s)) :=
    stageB_returnQueue_eq_integral hγj.ne'
  have hnonneg : 0 ≤ qrDivμ := by
    rw [hrew]
    refine mul_nonneg hrj.le (intervalIntegral.integral_nonneg hΔ fun s hs ↦ ?_)
    have hexp_le : Real.exp (-lami * s) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hs.1])
    exact mul_nonneg (Real.exp_pos _).le (by nlinarith)
  have hle_lin : qrDivμ ≤ rj * Δ := by
    rw [hrew]
    refine mul_le_mul_of_nonneg_left ?_ hrj.le
    calc ∫ s in (0 : ℝ)..Δ, Real.exp (-γj * (Δ - s)) * (1 - ai * Real.exp (-lami * s))
        ≤ ∫ _ in (0 : ℝ)..Δ, (1 : ℝ) := by
          refine intervalIntegral.integral_mono_on hΔ
            (Continuous.intervalIntegrable (by fun_prop) 0 Δ) intervalIntegrable_const ?_
          intro s hs
          have h1 : Real.exp (-γj * (Δ - s)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hs.2])
          have h2 : 1 - ai * Real.exp (-lami * s) ≤ 1 := by
            nlinarith [(Real.exp_pos (-lami * s)).le]
          exact (mul_le_of_le_one_right (Real.exp_pos _).le h2).trans h1
      _ = Δ := by simp
  have hle_const : qrDivμ ≤ rj / γj := by
    dsimp only [qrDivμ]
    have h1 : (rj / γj) * (1 - Real.exp (-γj * Δ)) ≤ rj / γj := by
      have hsub : 1 - Real.exp (-γj * Δ) ≤ 1 := sub_le_self 1 (Real.exp_pos _).le
      calc (rj / γj) * (1 - Real.exp (-γj * Δ))
          ≤ (rj / γj) * 1 := mul_le_mul_of_nonneg_left hsub (div_nonneg hrj.le hγj.le)
        _ = rj / γj := mul_one _
    have h2 : 0 ≤ rj * ai * resonantReturnIntegral γj lami Δ :=
      mul_nonneg (mul_nonneg hrj.le hai₀) (resonantReturnIntegral_nonneg hΔ)
    linarith
  exact ⟨hnonneg, hle_lin, hle_const⟩

/-- Lemma `\ref{lem:Delta_j_Ox}` (plus lower and large-load bounds): linear bounds on the Stage-B
duration $\Delta_j(\varepsilon)$ in terms of $x = \varepsilon / \mu$. -/
theorem stageB_duration_linear_bound {ri rj γi γj μ eps ti Δj : ℝ}
    (hri₀ : 0 < ri) (hri₁ : ri < 1) (hrj₀ : 0 < rj) (hrj₁ : rj < 1)
    (hγi : 0 < γi) (hγj : 0 < γj) (hμ : 0 < μ) (hti : 0 ≤ ti) (hΔj : 0 ≤ Δj)
    (hti_eq : eps = μ * ((1 - ri) * ti + (ri / γi) * (1 - Real.exp (-γi * ti))))
    (hΔj_eq :
      let lami : ℝ := (1 - ri) * γi
      let ai : ℝ := ri * (1 - Real.exp (-γi * ti))
      Δj - (ai / lami) * (1 - Real.exp (-lami * Δj)) =
        (eps - (rj * μ / γj * (1 - Real.exp (-γj * Δj)) -
          rj * μ * ai * resonantReturnIntegral γj lami Δj)) / ((1 - rj) * μ)) :
    let x : ℝ := eps / μ
    let lami : ℝ := (1 - ri) * γi
    let ai : ℝ := ri * (1 - Real.exp (-γi * ti))
    0 ≤ ai ∧ ai ≤ (ri * γi / (1 - ri)) * x ∧
    x ≤ Δj ∧ (1 - ai) * Δj ≤ x / (1 - rj) ∧
    x / (1 - rj) - rj / ((1 - rj) * γj) ≤ Δj ∧ Δj ≤ x / (1 - rj) + ri / lami := by
  intro x lami ai
  have h1mri : 0 < 1 - ri := sub_pos.2 hri₁
  have h1mrj : 0 < 1 - rj := sub_pos.2 hrj₁
  have hlami : 0 < lami := mul_pos h1mri hγi
  obtain ⟨hx_le_ti, hti_le_x, _⟩ := stageA_time_bounds hri₀ hri₁ hγi hμ hti hti_eq
  have hexp_i_le : Real.exp (-γi * ti) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have hexp_i_ge : 1 - γi * ti ≤ Real.exp (-γi * ti) := by
    have h1 := Real.one_sub_le_exp_neg (γi * ti)
    rw [← neg_mul] at h1
    linarith
  have hai_nn : 0 ≤ ai := mul_nonneg hri₀.le (sub_nonneg.2 hexp_i_le)
  have hai_le_ri : ai ≤ ri := by
    dsimp only [ai]
    calc ri * (1 - Real.exp (-γi * ti)) ≤ ri * 1 :=
          mul_le_mul_of_nonneg_left (sub_le_self 1 (Real.exp_pos _).le) hri₀.le
      _ = ri := mul_one ri
  have hai_le_x : ai ≤ (ri * γi / (1 - ri)) * x := by
    have h1 : ai ≤ ri * (γi * ti) := mul_le_mul_of_nonneg_left (by linarith) hri₀.le
    have h2 : ri * (γi * ti) ≤ ri * (γi * (x / (1 - ri))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hti_le_x hγi.le) hri₀.le
    calc ai ≤ ri * (γi * (x / (1 - ri))) := h1.trans h2
      _ = (ri * γi / (1 - ri)) * x := by ring
  obtain ⟨hqr_nn, hqr_le_lin, hqr_le_const⟩ :=
    stageB_returnQueue_bounds hrj₀ hγj hlami hai_nn (hai_le_ri.trans hri₁.le) hΔj
  have hΔ_rew : Δj - (ai / lami) * (1 - Real.exp (-lami * Δj)) =
      x / (1 - rj) - ((rj / γj) * (1 - Real.exp (-γj * Δj)) -
        rj * ai * resonantReturnIntegral γj lami Δj) / (1 - rj) := by
    dsimp only [lami, ai] at hΔj_eq ⊢
    rw [hΔj_eq]
    dsimp only [x]
    have hμne : μ ≠ 0 := hμ.ne'
    have h1mrjne : 1 - rj ≠ 0 := h1mrj.ne'
    field_simp
  have hexp_l_le : Real.exp (-lami * Δj) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have hexp_l_ge : 1 - lami * Δj ≤ Real.exp (-lami * Δj) := by
    have h1 := Real.one_sub_le_exp_neg (lami * Δj)
    rw [← neg_mul] at h1
    linarith
  have ha_term_nn : 0 ≤ (ai / lami) * (1 - Real.exp (-lami * Δj)) :=
    mul_nonneg (div_nonneg hai_nn hlami.le) (sub_nonneg.2 hexp_l_le)
  have ha_term_le_lin : (ai / lami) * (1 - Real.exp (-lami * Δj)) ≤ ai * Δj := by
    calc (ai / lami) * (1 - Real.exp (-lami * Δj))
        ≤ (ai / lami) * (lami * Δj) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hai_nn hlami.le)
      _ = ai * Δj := by field_simp [hlami.ne']
  have ha_term_le_const : (ai / lami) * (1 - Real.exp (-lami * Δj)) ≤ ri / lami := by
    have h1 : (ai / lami) * (1 - Real.exp (-lami * Δj)) ≤ (ai / lami) * 1 :=
      mul_le_mul_of_nonneg_left (sub_le_self 1 (Real.exp_pos _).le) (div_nonneg hai_nn hlami.le)
    have h2 : ai / lami ≤ ri / lami := div_le_div_of_nonneg_right hai_le_ri hlami.le
    linarith
  have hqr_div_nn : 0 ≤ ((rj / γj) * (1 - Real.exp (-γj * Δj)) -
      rj * ai * resonantReturnIntegral γj lami Δj) / (1 - rj) :=
    div_nonneg hqr_nn h1mrj.le
  have hqr_div_lin : ((rj / γj) * (1 - Real.exp (-γj * Δj)) -
      rj * ai * resonantReturnIntegral γj lami Δj) / (1 - rj) ≤ (rj * Δj) / (1 - rj) :=
    div_le_div_of_nonneg_right hqr_le_lin h1mrj.le
  have hqr_div_const : ((rj / γj) * (1 - Real.exp (-γj * Δj)) -
      rj * ai * resonantReturnIntegral γj lami Δj) / (1 - rj) ≤ rj / ((1 - rj) * γj) := by
    calc ((rj / γj) * (1 - Real.exp (-γj * Δj)) -
            rj * ai * resonantReturnIntegral γj lami Δj) / (1 - rj)
        ≤ (rj / γj) / (1 - rj) := div_le_div_of_nonneg_right hqr_le_const h1mrj.le
      _ = rj / ((1 - rj) * γj) := by field_simp [h1mrj.ne', hγj.ne']
  refine ⟨hai_nn, hai_le_x, ?_, ?_, ?_, ?_⟩
  · have h1 : x / (1 - rj) - (rj * Δj) / (1 - rj) ≤ Δj := by linarith
    have h2 : x - rj * Δj ≤ (1 - rj) * Δj := by
      have := (div_le_iff₀ h1mrj).1 (by
        calc (x - rj * Δj) / (1 - rj)
            = x / (1 - rj) - (rj * Δj) / (1 - rj) := sub_div _ _ _
          _ ≤ Δj := h1)
      linarith
    linarith
  · linarith
  · linarith
  · linarith

/-! ### 2. Small-load Taylor expansions (`x = eps / mu -> 0+`) -/

private lemma pow_le_pow_of_le_one {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    x ^ 4 ≤ x ^ 3 ∧ x ^ 3 ≤ x ^ 2 ∧ x ^ 2 ≤ x := by
  have h2 : x ^ 2 ≤ x := by nlinarith
  have h3 : x ^ 3 ≤ x ^ 2 := by
    calc x ^ 3 = x ^ 2 * x := by ring
      _ ≤ x ^ 2 * 1 := mul_le_mul_of_nonneg_left hx₁ (sq_nonneg x)
      _ = x ^ 2 := mul_one _
  have h4 : x ^ 4 ≤ x ^ 3 := by
    calc x ^ 4 = x ^ 3 * x := by ring
      _ ≤ x ^ 3 * 1 := mul_le_mul_of_nonneg_left hx₁ (by positivity)
      _ = x ^ 3 := mul_one _
  exact ⟨h4, h3, h2⟩

/-- Uniform small-load polynomial bounds on the Stage-A clearing time $t_i(\varepsilon)$ and its
differences $t_i - x$, $t_i^2 - x^2$, $t_i^3 - x^3$ for $0 < x = \varepsilon / \mu \le 1$. -/
lemma stageA_time_power_bounds {ri γi μ : ℝ}
    (hri₀ : 0 < ri) (hri₁ : ri < 1) (hγi : 0 < γi) (hμ : 0 < μ) :
    ∃ B C₁ C₂ C₃ : ℝ, 0 < B ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧
      ∀ {eps ti x : ℝ}, 0 ≤ ti →
        eps = μ * ((1 - ri) * ti + (ri / γi) * (1 - Real.exp (-γi * ti))) →
        x = eps / μ → 0 < x → x ≤ 1 →
        x ≤ ti ∧ ti ≤ B * x ∧
        ti - x ≤ C₁ * x ^ 2 ∧
        0 ≤ ti ^ 2 - x ^ 2 ∧ ti ^ 2 - x ^ 2 ≤ C₂ * x ^ 3 ∧
        0 ≤ ti ^ 3 - x ^ 3 ∧ ti ^ 3 - x ^ 3 ≤ C₃ * x ^ 4 ∧
        ti ^ 3 ≤ B ^ 3 * x ^ 3 ∧ ti ^ 4 ≤ B ^ 4 * x ^ 4 := by
  have h1mr : 0 < 1 - ri := sub_pos.2 hri₁
  have hB : 0 < 1 / (1 - ri) := div_pos zero_lt_one h1mr
  refine ⟨1 / (1 - ri), (ri * γi / 2) * (1 / (1 - ri)) ^ 2,
    (ri * γi / 2) * (1 / (1 - ri)) ^ 2 * (1 / (1 - ri) + 1),
    (ri * γi / 2) * (1 / (1 - ri)) ^ 2 * ((1 / (1 - ri)) ^ 2 + 1 / (1 - ri) + 1),
    hB, by positivity, by positivity, by positivity, fun {eps ti x} hti heq hx hx₀ hx₁ ↦ ?_⟩
  obtain ⟨hx_le_ti, hti_le_x, _⟩ := stageA_time_bounds hri₀ hri₁ hγi hμ hti heq
  rw [← hx] at hx_le_ti hti_le_x
  have hti_le_B : ti ≤ (1 / (1 - ri)) * x := by
    calc ti ≤ x / (1 - ri) := hti_le_x
      _ = (1 / (1 - ri)) * x := by ring
  have hti_pow2 : ti ^ 2 ≤ (1 / (1 - ri)) ^ 2 * x ^ 2 := by
    nlinarith [mul_nonneg hB.le hx₀.le]
  have hti_pow3 : ti ^ 3 ≤ (1 / (1 - ri)) ^ 3 * x ^ 3 := by
    calc ti ^ 3 = ti ^ 2 * ti := by ring
      _ ≤ ((1 / (1 - ri)) ^ 2 * x ^ 2) * ((1 / (1 - ri)) * x) :=
          mul_le_mul hti_pow2 hti_le_B hti (by positivity)
      _ = (1 / (1 - ri)) ^ 3 * x ^ 3 := by ring
  have hti_pow4 : ti ^ 4 ≤ (1 / (1 - ri)) ^ 4 * x ^ 4 := by
    calc ti ^ 4 = ti ^ 2 * ti ^ 2 := by ring
      _ ≤ ((1 / (1 - ri)) ^ 2 * x ^ 2) * ((1 / (1 - ri)) ^ 2 * x ^ 2) :=
          mul_le_mul hti_pow2 hti_pow2 (sq_nonneg ti) (by positivity)
      _ = (1 / (1 - ri)) ^ 4 * x ^ 4 := by ring
  obtain ⟨ht3_lo, _⟩ := exp_neg_taylor3_bounds (mul_nonneg hγi.le hti)
  rw [← neg_mul] at ht3_lo
  have hγne : γi ≠ 0 := hγi.ne'
  have hx_eq : x = (1 - ri) * ti + (ri / γi) * (1 - Real.exp (-γi * ti)) := by
    rw [hx, heq, mul_div_cancel_left₀ _ hμ.ne']
  have hid : (1 - ri) * ti + (ri / γi) * (1 - Real.exp (-γi * ti)) =
      ti - (ri * γi / 2) * ti ^ 2 +
      (ri / γi) * ((1 - γi * ti + (γi * ti) ^ 2 / 2) - Real.exp (-γi * ti)) := by
    field_simp; ring
  have hmul : 0 ≤ (ri / γi) * ((1 - γi * ti + (γi * ti) ^ 2 / 2) - Real.exp (-γi * ti)) :=
    mul_nonneg (div_nonneg hri₀.le hγi.le) ht3_lo
  have hdiff1 : ti - x ≤ (ri * γi / 2) * (1 / (1 - ri)) ^ 2 * x ^ 2 := by
    have h1 : ti - x ≤ (ri * γi / 2) * ti ^ 2 := by linarith [hx_eq, hid]
    have h2 : (ri * γi / 2) * ti ^ 2 ≤ (ri * γi / 2) * ((1 / (1 - ri)) ^ 2 * x ^ 2) :=
      mul_le_mul_of_nonneg_left hti_pow2 (by positivity)
    linarith
  have hdiff2_nn : 0 ≤ ti ^ 2 - x ^ 2 := by nlinarith
  have hdiff2 : ti ^ 2 - x ^ 2 ≤
      (ri * γi / 2) * (1 / (1 - ri)) ^ 2 * (1 / (1 - ri) + 1) * x ^ 3 := by
    have hfac : ti ^ 2 - x ^ 2 = (ti - x) * (ti + x) := by ring
    have hsum : ti + x ≤ (1 / (1 - ri) + 1) * x := by linarith
    calc ti ^ 2 - x ^ 2 = (ti - x) * (ti + x) := hfac
      _ ≤ ((ri * γi / 2) * (1 / (1 - ri)) ^ 2 * x ^ 2) * ((1 / (1 - ri) + 1) * x) :=
          mul_le_mul hdiff1 hsum (by positivity) (by positivity)
      _ = (ri * γi / 2) * (1 / (1 - ri)) ^ 2 * (1 / (1 - ri) + 1) * x ^ 3 := by ring
  have hdiff3_nn : 0 ≤ ti ^ 3 - x ^ 3 := by
    have hfac : ti ^ 3 - x ^ 3 = (ti - x) * (ti ^ 2 + ti * x + x ^ 2) := by ring
    rw [hfac]
    exact mul_nonneg (sub_nonneg.2 hx_le_ti) (by positivity)
  have hdiff3 : ti ^ 3 - x ^ 3 ≤
      (ri * γi / 2) * (1 / (1 - ri)) ^ 2 * ((1 / (1 - ri)) ^ 2 + 1 / (1 - ri) + 1) * x ^ 4 := by
    have hfac : ti ^ 3 - x ^ 3 = (ti - x) * (ti ^ 2 + ti * x + x ^ 2) := by ring
    have htx : ti * x ≤ (1 / (1 - ri)) * x ^ 2 := by
      calc ti * x ≤ ((1 / (1 - ri)) * x) * x := mul_le_mul_of_nonneg_right hti_le_B hx₀.le
        _ = (1 / (1 - ri)) * x ^ 2 := by ring
    have hquad : ti ^ 2 + ti * x + x ^ 2 ≤ ((1 / (1 - ri)) ^ 2 + 1 / (1 - ri) + 1) * x ^ 2 := by
      linarith
    calc ti ^ 3 - x ^ 3 = (ti - x) * (ti ^ 2 + ti * x + x ^ 2) := hfac
      _ ≤ ((ri * γi / 2) * (1 / (1 - ri)) ^ 2 * x ^ 2) *
            (((1 / (1 - ri)) ^ 2 + 1 / (1 - ri) + 1) * x ^ 2) :=
          mul_le_mul hdiff1 hquad (by positivity) (by positivity)
      _ = (ri * γi / 2) * (1 / (1 - ri)) ^ 2 *
            ((1 / (1 - ri)) ^ 2 + 1 / (1 - ri) + 1) * x ^ 4 := by ring
  exact ⟨hx_le_ti, hti_le_B, hdiff1, hdiff2_nn, hdiff2, hdiff3_nn, hdiff3, hti_pow3, hti_pow4⟩

/-- Second-order small-load expansion of the Stage-A clearing time:
$|t_i - (x + \frac{r_i \gamma_i}{2} x^2)| \le C x^3$ for $0 < x \le 1$. -/
theorem stageA_time_taylor2 {ri γi μ : ℝ}
    (hri₀ : 0 < ri) (hri₁ : ri < 1) (hγi : 0 < γi) (hμ : 0 < μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {eps ti : ℝ}, 0 ≤ ti →
      eps = μ * ((1 - ri) * ti + (ri / γi) * (1 - Real.exp (-γi * ti))) →
      0 < eps / μ → eps / μ ≤ 1 →
      let x : ℝ := eps / μ
      |ti - (x + (ri * γi / 2) * x ^ 2)| ≤ C * x ^ 3 := by
  obtain ⟨B, C₁, C₂, _, hB, _, _, _, hpow⟩ :=
    stageA_time_power_bounds hri₀ hri₁ hγi hμ
  refine ⟨(ri * γi / 2) * C₂ + (ri * γi ^ 2 / 6) * B ^ 3, by positivity,
    fun {eps ti} hti heq hx₀ hx₁ ↦ ?_⟩
  set x : ℝ := eps / μ
  obtain ⟨_, _, _, hdiff2_nn, hdiff2, _, _, hti_pow3, _⟩ := hpow hti heq rfl hx₀ hx₁
  obtain ⟨ht3_lo, ht3_hi⟩ := exp_neg_taylor3_bounds (mul_nonneg hγi.le hti)
  rw [← neg_mul] at ht3_lo ht3_hi
  have hγne : γi ≠ 0 := hγi.ne'
  have hx_eq : x = (1 - ri) * ti + (ri / γi) * (1 - Real.exp (-γi * ti)) := by
    rw [show x = eps / μ from rfl, heq, mul_div_cancel_left₀ _ hμ.ne']
  have hid : (1 - ri) * ti + (ri / γi) * (1 - Real.exp (-γi * ti)) =
      ti - (ri * γi / 2) * ti ^ 2 +
      (ri / γi) * ((1 - γi * ti + (γi * ti) ^ 2 / 2) - Real.exp (-γi * ti)) := by
    field_simp; ring
  have hg_lo : ti - (ri * γi / 2) * ti ^ 2 ≤ x := by
    have hmul := mul_nonneg (div_nonneg hri₀.le hγi.le) ht3_lo
    linarith [hx_eq, hid]
  have hg_hi : x ≤ ti - (ri * γi / 2) * ti ^ 2 + (ri * γi ^ 2 / 6) * ti ^ 3 := by
    have hmul := mul_le_mul_of_nonneg_left ht3_hi (div_nonneg hri₀.le hγi.le)
    have hsimp3 : (ri / γi) * ((γi * ti) ^ 3 / 6) = (ri * γi ^ 2 / 6) * ti ^ 3 := by
      field_simp
    linarith [hx_eq, hid, hsimp3, hmul]
  have hq_lo : 0 ≤ (ri * γi / 2) * (ti ^ 2 - x ^ 2) := mul_nonneg (by positivity) hdiff2_nn
  have hq_hi : (ri * γi / 2) * (ti ^ 2 - x ^ 2) ≤ (ri * γi / 2) * C₂ * x ^ 3 := by
    calc (ri * γi / 2) * (ti ^ 2 - x ^ 2) ≤ (ri * γi / 2) * (C₂ * x ^ 3) :=
          mul_le_mul_of_nonneg_left hdiff2 (by positivity)
      _ = (ri * γi / 2) * C₂ * x ^ 3 := by ring
  have hc_hi : (ri * γi ^ 2 / 6) * ti ^ 3 ≤ (ri * γi ^ 2 / 6) * B ^ 3 * x ^ 3 := by
    calc (ri * γi ^ 2 / 6) * ti ^ 3 ≤ (ri * γi ^ 2 / 6) * (B ^ 3 * x ^ 3) :=
          mul_le_mul_of_nonneg_left hti_pow3 (by positivity)
      _ = (ri * γi ^ 2 / 6) * B ^ 3 * x ^ 3 := by ring
  rw [abs_le]
  constructor
  · linarith
  · linarith

/-- Third-order small-load expansion of the Stage-A clearing time:
$|t_i - (x + \frac{r_i \gamma_i}{2} x^2 + \frac{\gamma_i^2 r_i (3 r_i - 1)}{6} x^3)| \le C x^4$
for $0 < x \le 1$. -/
theorem stageA_time_taylor3 {ri γi μ : ℝ}
    (hri₀ : 0 < ri) (hri₁ : ri < 1) (hγi : 0 < γi) (hμ : 0 < μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {eps ti : ℝ}, 0 ≤ ti →
      eps = μ * ((1 - ri) * ti + (ri / γi) * (1 - Real.exp (-γi * ti))) →
      0 < eps / μ → eps / μ ≤ 1 →
      let x : ℝ := eps / μ
      |ti - (x + (ri * γi / 2) * x ^ 2 + (γi ^ 2 * ri * (3 * ri - 1) / 6) * x ^ 3)| ≤
        C * x ^ 4 := by
  obtain ⟨K₂, hK₂, ht2⟩ := stageA_time_taylor2 hri₀ hri₁ hγi hμ
  obtain ⟨B, _, _, C₃, hB, _, _, _, hpow⟩ :=
    stageA_time_power_bounds hri₀ hri₁ hγi hμ
  let Q₂ : ℝ := K₂ * (B + 1 + ri * γi / 2) + (ri * γi / 2) ^ 2
  refine ⟨(ri * γi / 2) * Q₂ + (ri * γi ^ 2 / 6) * C₃ + (ri * γi ^ 3 / 24) * B ^ 4,
    by positivity, fun {eps ti} hti heq hx₀ hx₁ ↦ ?_⟩
  set x : ℝ := eps / μ
  obtain ⟨_, hti_le_B, _, _, _, hdiff3_nn, hdiff3, _, hti_pow4⟩ := hpow hti heq rfl hx₀ hx₁
  obtain ⟨ht4_lo, ht4_hi⟩ := exp_neg_taylor4_bounds (mul_nonneg hγi.le hti)
  rw [← neg_mul] at ht4_lo ht4_hi
  have hγne : γi ≠ 0 := hγi.ne'
  have hx_eq : x = (1 - ri) * ti + (ri / γi) * (1 - Real.exp (-γi * ti)) := by
    rw [show x = eps / μ from rfl, heq, mul_div_cancel_left₀ _ hμ.ne']
  have hid : (1 - ri) * ti + (ri / γi) * (1 - Real.exp (-γi * ti)) =
      ti - (ri * γi / 2) * ti ^ 2 + (ri * γi ^ 2 / 6) * ti ^ 3 -
      (ri / γi) * (Real.exp (-γi * ti) -
        (1 - γi * ti + (γi * ti) ^ 2 / 2 - (γi * ti) ^ 3 / 6)) := by
    field_simp; ring
  have hg_lo : ti - (ri * γi / 2) * ti ^ 2 + (ri * γi ^ 2 / 6) * ti ^ 3 -
      (ri * γi ^ 3 / 24) * ti ^ 4 ≤ x := by
    have hmul := mul_le_mul_of_nonneg_left ht4_hi (div_nonneg hri₀.le hγi.le)
    have hsimp4 : (ri / γi) * ((γi * ti) ^ 4 / 24) = (ri * γi ^ 3 / 24) * ti ^ 4 := by
      field_simp
    linarith [hx_eq, hid, hsimp4, hmul]
  have hg_hi : x ≤ ti - (ri * γi / 2) * ti ^ 2 + (ri * γi ^ 2 / 6) * ti ^ 3 := by
    have hmul := mul_nonneg (div_nonneg hri₀.le hγi.le) ht4_lo
    linarith [hx_eq, hid]
  have hquad_bound : |(ti ^ 2 - x ^ 2) - (ri * γi) * x ^ 3| ≤ Q₂ * x ^ 4 := by
    let p : ℝ := x + (ri * γi / 2) * x ^ 2
    have hp_err : |ti - p| ≤ K₂ * x ^ 3 := ht2 hti heq hx₀ hx₁
    have hp_sum : |ti + p| ≤ (B + 1 + ri * γi / 2) * x := by
      rw [abs_of_nonneg (by positivity)]
      have hx2 : x ^ 2 ≤ x := (pow_le_pow_of_le_one hx₀.le hx₁).2.2
      have h1 : ti ≤ B * x := hti_le_B
      have h2 : (ri * γi / 2) * x ^ 2 ≤ (ri * γi / 2) * x :=
        mul_le_mul_of_nonneg_left hx2 (by positivity)
      dsimp only [p]; linarith [h1, h2]
    have hid2 : (ti ^ 2 - x ^ 2) - (ri * γi) * x ^ 3 =
        (ti - p) * (ti + p) + (ri * γi / 2) ^ 2 * x ^ 4 := by
      dsimp only [p]; ring
    rw [hid2]
    calc |(ti - p) * (ti + p) + (ri * γi / 2) ^ 2 * x ^ 4|
        ≤ |(ti - p) * (ti + p)| + |(ri * γi / 2) ^ 2 * x ^ 4| := abs_add_le _ _
      _ = |ti - p| * |ti + p| + (ri * γi / 2) ^ 2 * x ^ 4 := by
          rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (ri * γi / 2) ^ 2 * x ^ 4)]
      _ ≤ (K₂ * x ^ 3) * ((B + 1 + ri * γi / 2) * x) + (ri * γi / 2) ^ 2 * x ^ 4 := by
          gcongr
      _ = Q₂ * x ^ 4 := by dsimp only [Q₂]; ring
  have hmain_id : ti - (x + (ri * γi / 2) * x ^ 2 + (γi ^ 2 * ri * (3 * ri - 1) / 6) * x ^ 3) =
      (ti - (ri * γi / 2) * ti ^ 2 + (ri * γi ^ 2 / 6) * ti ^ 3 - x) +
      (ri * γi / 2) * ((ti ^ 2 - x ^ 2) - (ri * γi) * x ^ 3) -
      (ri * γi ^ 2 / 6) * (ti ^ 3 - x ^ 3) := by ring
  have hq_b := abs_le.1 hquad_bound
  have hq_lo : -(ri * γi / 2) * Q₂ * x ^ 4 ≤
      (ri * γi / 2) * ((ti ^ 2 - x ^ 2) - (ri * γi) * x ^ 3) := by
    have h1 := mul_le_mul_of_nonneg_left hq_b.1 (by positivity : 0 ≤ ri * γi / 2)
    linarith [show (ri * γi / 2) * (-Q₂ * x ^ 4) = -(ri * γi / 2) * Q₂ * x ^ 4 by ring]
  have hq_hi : (ri * γi / 2) * ((ti ^ 2 - x ^ 2) - (ri * γi) * x ^ 3) ≤
      (ri * γi / 2) * Q₂ * x ^ 4 := by
    have h1 := mul_le_mul_of_nonneg_left hq_b.2 (by positivity : 0 ≤ ri * γi / 2)
    linarith [show (ri * γi / 2) * (Q₂ * x ^ 4) = (ri * γi / 2) * Q₂ * x ^ 4 by ring]
  have hc_lo : 0 ≤ (ri * γi ^ 2 / 6) * (ti ^ 3 - x ^ 3) := mul_nonneg (by positivity) hdiff3_nn
  have hc_hi : (ri * γi ^ 2 / 6) * (ti ^ 3 - x ^ 3) ≤ (ri * γi ^ 2 / 6) * C₃ * x ^ 4 := by
    calc (ri * γi ^ 2 / 6) * (ti ^ 3 - x ^ 3) ≤ (ri * γi ^ 2 / 6) * (C₃ * x ^ 4) :=
          mul_le_mul_of_nonneg_left hdiff3 (by positivity)
      _ = (ri * γi ^ 2 / 6) * C₃ * x ^ 4 := by ring
  have h4_hi : (ri * γi ^ 3 / 24) * ti ^ 4 ≤ (ri * γi ^ 3 / 24) * B ^ 4 * x ^ 4 := by
    calc (ri * γi ^ 3 / 24) * ti ^ 4 ≤ (ri * γi ^ 3 / 24) * (B ^ 4 * x ^ 4) :=
          mul_le_mul_of_nonneg_left hti_pow4 (by positivity)
      _ = (ri * γi ^ 3 / 24) * B ^ 4 * x ^ 4 := by ring
  dsimp only
  rw [hmain_id, abs_le]
  constructor
  · linarith
  · linarith

/-- Second-order small-load expansion of $a_i(\varepsilon) = r_i (1 - e^{-\gamma_i t_i})$:
$|a_i - (r_i \gamma_i x - \frac{(1 - r_i) r_i \gamma_i^2}{2} x^2)| \le C x^3$ for $0 < x \le 1$. -/
theorem stageA_alloc_taylor2 {ri γi μ : ℝ}
    (hri₀ : 0 < ri) (hri₁ : ri < 1) (hγi : 0 < γi) (hμ : 0 < μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {eps ti : ℝ}, 0 ≤ ti →
      eps = μ * ((1 - ri) * ti + (ri / γi) * (1 - Real.exp (-γi * ti))) →
      0 < eps / μ → eps / μ ≤ 1 →
      let x : ℝ := eps / μ
      let ai : ℝ := ri * (1 - Real.exp (-γi * ti))
      |ai - (ri * γi * x - ((1 - ri) * ri * γi ^ 2 / 2) * x ^ 2)| ≤ C * x ^ 3 := by
  obtain ⟨K₂, hK₂, ht2⟩ := stageA_time_taylor2 hri₀ hri₁ hγi hμ
  obtain ⟨B, _, C₂, _, hB, _, _, _, hpow⟩ :=
    stageA_time_power_bounds hri₀ hri₁ hγi hμ
  refine ⟨(ri * γi) * K₂ + (ri * γi ^ 2 / 2) * C₂ + (ri * γi ^ 3 / 6) * B ^ 3,
    by positivity, fun {eps ti} hti heq hx₀ hx₁ ↦ ?_⟩
  set x : ℝ := eps / μ
  set ai : ℝ := ri * (1 - Real.exp (-γi * ti))
  obtain ⟨_, _, _, hdiff2_nn, hdiff2, _, _, hti_pow3, _⟩ := hpow hti heq rfl hx₀ hx₁
  obtain ⟨ht3_lo, ht3_hi⟩ := exp_neg_taylor3_bounds (mul_nonneg hγi.le hti)
  rw [← neg_mul] at ht3_lo ht3_hi
  have hai_lo : ri * γi * ti - (ri * γi ^ 2 / 2) * ti ^ 2 ≤ ai := by
    have h1 : γi * ti - (γi * ti) ^ 2 / 2 ≤ 1 - Real.exp (-γi * ti) := by linarith
    calc ri * γi * ti - (ri * γi ^ 2 / 2) * ti ^ 2
        = ri * (γi * ti - (γi * ti) ^ 2 / 2) := by ring
      _ ≤ ri * (1 - Real.exp (-γi * ti)) := mul_le_mul_of_nonneg_left h1 hri₀.le
  have hai_hi : ai ≤ ri * γi * ti - (ri * γi ^ 2 / 2) * ti ^ 2 + (ri * γi ^ 3 / 6) * ti ^ 3 := by
    have h1 : 1 - Real.exp (-γi * ti) ≤ γi * ti - (γi * ti) ^ 2 / 2 + (γi * ti) ^ 3 / 6 := by
      linarith
    calc ri * (1 - Real.exp (-γi * ti))
        ≤ ri * (γi * ti - (γi * ti) ^ 2 / 2 + (γi * ti) ^ 3 / 6) :=
          mul_le_mul_of_nonneg_left h1 hri₀.le
      _ = ri * γi * ti - (ri * γi ^ 2 / 2) * ti ^ 2 + (ri * γi ^ 3 / 6) * ti ^ 3 := by ring
  have ht2_b := abs_le.1 (ht2 hti heq hx₀ hx₁)
  have hid_ai : (ri * γi * ti - (ri * γi ^ 2 / 2) * ti ^ 2) -
      (ri * γi * x - ((1 - ri) * ri * γi ^ 2 / 2) * x ^ 2) =
      (ri * γi) * (ti - (x + (ri * γi / 2) * x ^ 2)) -
      (ri * γi ^ 2 / 2) * (ti ^ 2 - x ^ 2) := by ring
  have ht_lo : -(ri * γi) * K₂ * x ^ 3 ≤ (ri * γi) * (ti - (x + (ri * γi / 2) * x ^ 2)) := by
    have h1 := mul_le_mul_of_nonneg_left ht2_b.1 (by positivity : 0 ≤ ri * γi)
    linarith [show (ri * γi) * (-K₂ * x ^ 3) = -(ri * γi) * K₂ * x ^ 3 by ring]
  have ht_hi : (ri * γi) * (ti - (x + (ri * γi / 2) * x ^ 2)) ≤ (ri * γi) * K₂ * x ^ 3 := by
    have h1 := mul_le_mul_of_nonneg_left ht2_b.2 (by positivity : 0 ≤ ri * γi)
    linarith [show (ri * γi) * (K₂ * x ^ 3) = (ri * γi) * K₂ * x ^ 3 by ring]
  have hq_lo : 0 ≤ (ri * γi ^ 2 / 2) * (ti ^ 2 - x ^ 2) := mul_nonneg (by positivity) hdiff2_nn
  have hq_hi : (ri * γi ^ 2 / 2) * (ti ^ 2 - x ^ 2) ≤ (ri * γi ^ 2 / 2) * C₂ * x ^ 3 := by
    calc (ri * γi ^ 2 / 2) * (ti ^ 2 - x ^ 2) ≤ (ri * γi ^ 2 / 2) * (C₂ * x ^ 3) :=
          mul_le_mul_of_nonneg_left hdiff2 (by positivity)
      _ = (ri * γi ^ 2 / 2) * C₂ * x ^ 3 := by ring
  have hc_hi : (ri * γi ^ 3 / 6) * ti ^ 3 ≤ (ri * γi ^ 3 / 6) * B ^ 3 * x ^ 3 := by
    calc (ri * γi ^ 3 / 6) * ti ^ 3 ≤ (ri * γi ^ 3 / 6) * (B ^ 3 * x ^ 3) :=
          mul_le_mul_of_nonneg_left hti_pow3 (by positivity)
      _ = (ri * γi ^ 3 / 6) * B ^ 3 * x ^ 3 := by ring
  rw [abs_le]
  constructor
  · linarith
  · linarith

private lemma resonantReturnIntegral_ge_sub_sq {γj lami Δ : ℝ}
    (hγj : 0 ≤ γj) (hlami : 0 ≤ lami) (hΔ : 0 ≤ Δ) :
    Δ - (γj + lami) * Δ ^ 2 ≤ resonantReturnIntegral γj lami Δ := by
  rw [resonantReturnIntegral_apply]
  calc Δ - (γj + lami) * Δ ^ 2
      = ∫ _ in (0 : ℝ)..Δ, (1 - (γj + lami) * Δ) := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
    _ ≤ ∫ s in (0 : ℝ)..Δ, Real.exp (-γj * (Δ - s)) * Real.exp (-lami * s) := by
          refine intervalIntegral.integral_mono_on hΔ intervalIntegrable_const
            (Continuous.intervalIntegrable (by fun_prop) 0 Δ) fun s hs ↦ ?_
          rw [← Real.exp_add]
          have harg : -γj * (Δ - s) + -lami * s = -(γj * (Δ - s) + lami * s) := by ring
          rw [harg]
          have hbound : γj * (Δ - s) + lami * s ≤ (γj + lami) * Δ := by
            nlinarith [hs.1, hs.2]
          linarith [Real.one_sub_le_exp_neg (γj * (Δ - s) + lami * s)]

/-- Uniform small-load upper bound $\Delta_j \le D x$ and induced
power bounds $\Delta_j^k \le D^k x^k$ ($k = 2, 3, 4$) for $0 < x = \varepsilon / \mu \le x_0$. -/
lemma stageB_duration_power_bounds {ri rj γi γj μ : ℝ}
    (hri₀ : 0 < ri) (hri₁ : ri < 1) (hrj₀ : 0 < rj) (hrj₁ : rj < 1)
    (hγi : 0 < γi) (hγj : 0 < γj) (hμ : 0 < μ) :
    ∃ (x₀ D : ℝ), 0 < x₀ ∧ x₀ ≤ 1 ∧ 1 ≤ D ∧ ∀ {eps ti Δj : ℝ}, 0 ≤ ti → 0 ≤ Δj →
      eps = μ * ((1 - ri) * ti + (ri / γi) * (1 - Real.exp (-γi * ti))) →
      (let lami : ℝ := (1 - ri) * γi
       let ai : ℝ := ri * (1 - Real.exp (-γi * ti))
       Δj - (ai / lami) * (1 - Real.exp (-lami * Δj)) =
         (eps - (rj * μ / γj * (1 - Real.exp (-γj * Δj)) -
           rj * μ * ai * resonantReturnIntegral γj lami Δj)) / ((1 - rj) * μ)) →
      0 < eps / μ → eps / μ ≤ x₀ →
      let x : ℝ := eps / μ
      let ai : ℝ := ri * (1 - Real.exp (-γi * ti))
      0 ≤ ai ∧ ai ≤ (ri * γi / (1 - ri)) * x ∧ x ≤ Δj ∧ Δj ≤ D * x ∧
      Δj ^ 2 ≤ D ^ 2 * x ^ 2 ∧ Δj ^ 3 ≤ D ^ 3 * x ^ 3 ∧ Δj ^ 4 ≤ D ^ 4 * x ^ 4 := by
  have h1mri : 0 < 1 - ri := sub_pos.2 hri₁
  have h1mrj : 0 < 1 - rj := sub_pos.2 hrj₁
  refine ⟨min 1 ((1 - ri) / (2 * ri * γi)), 2 / (1 - rj),
    lt_min zero_lt_one (div_pos h1mri (by positivity)), min_le_left _ _,
    (le_div_iff₀ h1mrj).2 (by linarith), fun {eps ti Δj} hti hΔj hti_eq hΔj_eq hx₀ hx₁ ↦ ?_⟩
  set x : ℝ := eps / μ
  set ai : ℝ := ri * (1 - Real.exp (-γi * ti))
  have hx_le_half : x ≤ (1 - ri) / (2 * ri * γi) := hx₁.trans (min_le_right _ _)
  obtain ⟨hai_nn, hai_le_x, hx_le_Δj, hΔj_prod_le, _, _⟩ :=
    stageB_duration_linear_bound hri₀ hri₁ hrj₀ hrj₁ hγi hγj hμ hti hΔj hti_eq hΔj_eq
  have hai_half : ai ≤ 1 / 2 := by
    have h1 : (ri * γi / (1 - ri)) * x ≤ 1 / 2 := by
      rw [le_div_iff₀ (by positivity)] at hx_le_half
      rw [div_mul_eq_mul_div, div_le_div_iff₀ h1mri two_pos]
      linarith
    exact hai_le_x.trans h1
  have hD_pos : 0 < 2 / (1 - rj) := div_pos two_pos h1mrj
  have hΔj_le_D : Δj ≤ (2 / (1 - rj)) * x := by
    have h1 : (1 / 2) * Δj ≤ (1 - ai) * Δj := by nlinarith
    have h2 : Δj ≤ 2 * (x / (1 - rj)) := by linarith
    calc Δj ≤ 2 * (x / (1 - rj)) := h2
      _ = (2 / (1 - rj)) * x := by ring
  have hΔj_pow2 : Δj ^ 2 ≤ (2 / (1 - rj)) ^ 2 * x ^ 2 := by
    nlinarith [mul_nonneg hD_pos.le hx₀.le]
  have hΔj_pow3 : Δj ^ 3 ≤ (2 / (1 - rj)) ^ 3 * x ^ 3 := by
    nlinarith [sq_nonneg Δj, sq_nonneg ((2 / (1 - rj)) * x)]
  have hΔj_pow4 : Δj ^ 4 ≤ (2 / (1 - rj)) ^ 4 * x ^ 4 := by
    nlinarith [sq_nonneg (Δj ^ 2), sq_nonneg ((2 / (1 - rj)) ^ 2 * x ^ 2)]
  exact ⟨hai_nn, hai_le_x, hx_le_Δj, hΔj_le_D, hΔj_pow2, hΔj_pow3, hΔj_pow4⟩

/-- Second-order small-load expansion of the Stage-B duration:
$|\Delta_j - (x + (\gamma_i r_i + \frac{1}{2} \gamma_j r_j) x^2)| \le C x^3$ for small $x > 0$. -/
theorem stageB_duration_taylor2 {ri rj γi γj μ : ℝ}
    (hri₀ : 0 < ri) (hri₁ : ri < 1) (hrj₀ : 0 < rj) (hrj₁ : rj < 1)
    (hγi : 0 < γi) (hγj : 0 < γj) (hμ : 0 < μ) :
    ∃ (x₀ C : ℝ), 0 < x₀ ∧ 0 ≤ C ∧ ∀ {eps ti Δj : ℝ}, 0 ≤ ti → 0 ≤ Δj →
      eps = μ * ((1 - ri) * ti + (ri / γi) * (1 - Real.exp (-γi * ti))) →
      (let lami : ℝ := (1 - ri) * γi
       let ai : ℝ := ri * (1 - Real.exp (-γi * ti))
       Δj - (ai / lami) * (1 - Real.exp (-lami * Δj)) =
         (eps - (rj * μ / γj * (1 - Real.exp (-γj * Δj)) -
           rj * μ * ai * resonantReturnIntegral γj lami Δj)) / ((1 - rj) * μ)) →
      0 < eps / μ → eps / μ ≤ x₀ →
      let x : ℝ := eps / μ
      |Δj - (x + (γi * ri + γj * rj / 2) * x ^ 2)| ≤ C * x ^ 3 := by
  obtain ⟨Ka, hKa, ha_t2⟩ := stageA_alloc_taylor2 hri₀ hri₁ hγi hμ
  obtain ⟨x₀, D, hx₀_pos, hx₀_le_one, h1_le_D, hpowB⟩ :=
    stageB_duration_power_bounds hri₀ hri₁ hrj₀ hrj₁ hγi hγj hμ
  have h1mri : 0 < 1 - ri := sub_pos.2 hri₁
  have h1mrj : 0 < 1 - rj := sub_pos.2 hrj₁
  let M : ℝ := (ri * γi / (1 - ri)) * D + (rj * γj / 2) * D ^ 2 +
    rj * ((1 - ri) * γi / 2) * (ri * γi / (1 - ri)) * D ^ 2
  refine ⟨x₀,
    ri * γi * M + Ka * D +
      (1 - ri) * ri * γi ^ 2 / 2 +
      (rj * γj / 2) * (M * (D + 1)) +
      (ri * γi / (1 - ri)) * ((1 - ri) * γi / 2) * D ^ 2 +
      (rj * γj ^ 2 / 6) * D ^ 3 +
      rj * (γj + (1 - ri) * γi) * (ri * γi / (1 - ri)) * D ^ 2 +
      rj * ((1 - ri) * γi / 2) * (ri * γi / (1 - ri)) * D ^ 2,
    hx₀_pos, by positivity, fun {eps ti Δj} hti hΔj hti_eq hΔj_eq hx₀ hx₁ ↦ ?_⟩
  set x : ℝ := eps / μ
  set lami : ℝ := (1 - ri) * γi
  set ai : ℝ := ri * (1 - Real.exp (-γi * ti))
  have hx_le_one : x ≤ 1 := hx₁.trans hx₀_le_one
  have hx_pow := pow_le_pow_of_le_one hx₀.le hx_le_one
  have hlami : 0 < lami := mul_pos h1mri hγi
  obtain ⟨hai_nn, hai_le_x, hx_le_Δj, hΔj_le_D, hΔj_pow2, hΔj_pow3, _⟩ :=
    hpowB hti hΔj hti_eq hΔj_eq hx₀ hx₁
  obtain ⟨_, hl2_hi⟩ := exp_neg_taylor2_bounds (mul_nonneg hlami.le hΔj)
  rw [← neg_mul] at hl2_hi
  have h1m_exp_lami_lo : lami * Δj - (lami * Δj) ^ 2 / 2 ≤ 1 - Real.exp (-lami * Δj) := by
    linarith only [hl2_hi]
  have h1m_exp_lami_hi : 1 - Real.exp (-lami * Δj) ≤ lami * Δj := by
    have h0 := Real.one_sub_le_exp_neg (lami * Δj)
    rw [← neg_mul] at h0
    linarith only [h0]
  have ha_term_lo : ai * Δj - (ai * lami / 2) * Δj ^ 2 ≤
      (ai / lami) * (1 - Real.exp (-lami * Δj)) := by
    calc ai * Δj - (ai * lami / 2) * Δj ^ 2
        = (ai / lami) * (lami * Δj - (lami * Δj) ^ 2 / 2) := by field_simp [hlami.ne']
      _ ≤ (ai / lami) * (1 - Real.exp (-lami * Δj)) :=
          mul_le_mul_of_nonneg_left h1m_exp_lami_lo (div_nonneg hai_nn hlami.le)
  have ha_term_hi : (ai / lami) * (1 - Real.exp (-lami * Δj)) ≤ ai * Δj := by
    calc (ai / lami) * (1 - Real.exp (-lami * Δj))
        ≤ (ai / lami) * (lami * Δj) :=
          mul_le_mul_of_nonneg_left h1m_exp_lami_hi (div_nonneg hai_nn hlami.le)
      _ = ai * Δj := by field_simp [hlami.ne']
  obtain ⟨hg3_lo, hg3_hi⟩ := exp_neg_taylor3_bounds (mul_nonneg hγj.le hΔj)
  rw [← neg_mul] at hg3_lo hg3_hi
  have hγjne : γj ≠ 0 := hγj.ne'
  have hqr1_lo : rj * Δj - (rj * γj / 2) * Δj ^ 2 ≤
      (rj / γj) * (1 - Real.exp (-γj * Δj)) := by
    have h1 : γj * Δj - (γj * Δj) ^ 2 / 2 ≤ 1 - Real.exp (-γj * Δj) := by linarith only [hg3_lo]
    calc rj * Δj - (rj * γj / 2) * Δj ^ 2
        = (rj / γj) * (γj * Δj - (γj * Δj) ^ 2 / 2) := by field_simp
      _ ≤ (rj / γj) * (1 - Real.exp (-γj * Δj)) :=
          mul_le_mul_of_nonneg_left h1 (div_nonneg hrj₀.le hγj.le)
  have hqr1_hi : (rj / γj) * (1 - Real.exp (-γj * Δj)) ≤
      rj * Δj - (rj * γj / 2) * Δj ^ 2 + (rj * γj ^ 2 / 6) * Δj ^ 3 := by
    have h1 : 1 - Real.exp (-γj * Δj) ≤ γj * Δj - (γj * Δj) ^ 2 / 2 + (γj * Δj) ^ 3 / 6 := by
      linarith only [hg3_hi]
    calc (rj / γj) * (1 - Real.exp (-γj * Δj))
        ≤ (rj / γj) * (γj * Δj - (γj * Δj) ^ 2 / 2 + (γj * Δj) ^ 3 / 6) :=
          mul_le_mul_of_nonneg_left h1 (div_nonneg hrj₀.le hγj.le)
      _ = rj * Δj - (rj * γj / 2) * Δj ^ 2 + (rj * γj ^ 2 / 6) * Δj ^ 3 := by field_simp
  have hres_lo : Δj - (γj + lami) * Δj ^ 2 ≤ resonantReturnIntegral γj lami Δj :=
    resonantReturnIntegral_ge_sub_sq hγj.le hlami.le hΔj
  have hres_hi : resonantReturnIntegral γj lami Δj ≤ Δj :=
    resonantReturnIntegral_le_min hγj.le hlami.le hΔj
  have hdiv_lami_lo : Δj - (lami / 2) * Δj ^ 2 ≤ (1 - Real.exp (-lami * Δj)) / lami := by
    calc Δj - (lami / 2) * Δj ^ 2
        = (lami * Δj - (lami * Δj) ^ 2 / 2) / lami := by field_simp [hlami.ne']
      _ ≤ (1 - Real.exp (-lami * Δj)) / lami := div_le_div_of_nonneg_right h1m_exp_lami_lo hlami.le
  have hdiv_lami_hi : (1 - Real.exp (-lami * Δj)) / lami ≤ Δj := by
    calc (1 - Real.exp (-lami * Δj)) / lami
        ≤ (lami * Δj) / lami := div_le_div_of_nonneg_right h1m_exp_lami_hi hlami.le
      _ = Δj := by field_simp [hlami.ne']
  have hΔ_id : Δj = x + (ai / lami) * (1 - Real.exp (-lami * Δj)) +
      (rj * Δj - (rj / γj) * (1 - Real.exp (-γj * Δj))) +
      rj * ai * (resonantReturnIntegral γj lami Δj -
        (1 - Real.exp (-lami * Δj)) / lami) := by
    dsimp only [lami, ai] at hΔj_eq
    have hmul : (1 - rj) * (Δj - (ai / lami) * (1 - Real.exp (-lami * Δj))) =
        x - ((rj / γj) * (1 - Real.exp (-γj * Δj)) -
          rj * ai * resonantReturnIntegral γj lami Δj) := by
      rw [hΔj_eq, show x = eps / μ from rfl]
      dsimp only [lami, ai]
      have hμne : μ ≠ 0 := hμ.ne'
      have h1mrjne : 1 - rj ≠ 0 := h1mrj.ne'
      have hlami_ne : (1 - ri) * γi ≠ 0 := hlami.ne'
      field_simp
    have hsplit_lhs : (1 - rj) * (Δj - (ai / lami) * (1 - Real.exp (-lami * Δj))) =
        Δj - rj * Δj - (ai / lami) * (1 - Real.exp (-lami * Δj)) +
        rj * ai * ((1 - Real.exp (-lami * Δj)) / lami) := by ring
    linarith only [hmul, hsplit_lhs]
  have hres_diff_lo : -rj * (γj + lami) * ai * Δj ^ 2 ≤
      rj * ai * (resonantReturnIntegral γj lami Δj - (1 - Real.exp (-lami * Δj)) / lami) := by
    have h1 : -(γj + lami) * Δj ^ 2 ≤
        resonantReturnIntegral γj lami Δj - (1 - Real.exp (-lami * Δj)) / lami := by
      linarith only [hres_lo, hdiv_lami_hi]
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hrj₀.le hai_nn)
    linarith only [h2, show rj * ai * (-(γj + lami) * Δj ^ 2) =
      -rj * (γj + lami) * ai * Δj ^ 2 by ring]
  have hres_diff_hi :
      rj * ai * (resonantReturnIntegral γj lami Δj - (1 - Real.exp (-lami * Δj)) / lami) ≤
      rj * (lami / 2) * ai * Δj ^ 2 := by
    have h1 : resonantReturnIntegral γj lami Δj - (1 - Real.exp (-lami * Δj)) / lami ≤
        (lami / 2) * Δj ^ 2 := by
      linarith only [hres_hi, hdiv_lami_lo]
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hrj₀.le hai_nn)
    linarith only [h2, show rj * ai * ((lami / 2) * Δj ^ 2) =
      rj * (lami / 2) * ai * Δj ^ 2 by ring]
  have hΔ_lo : x + ai * Δj + (rj * γj / 2) * Δj ^ 2 -
      ((ai * lami / 2) * Δj ^ 2 + (rj * γj ^ 2 / 6) * Δj ^ 3 +
        rj * (γj + lami) * ai * Δj ^ 2) ≤ Δj := by
    linarith only [hΔ_id, ha_term_lo, hqr1_hi, hres_diff_lo]
  have hΔ_hi : Δj ≤ x + ai * Δj + (rj * γj / 2) * Δj ^ 2 +
      rj * (lami / 2) * ai * Δj ^ 2 := by
    linarith only [hΔ_id, ha_term_hi, hqr1_lo, hres_diff_hi]
  have hai_Δ2_hi_res : rj * (lami / 2) * ai * Δj ^ 2 ≤
      rj * ((1 - ri) * γi / 2) * (ri * γi / (1 - ri)) * D ^ 2 * x ^ 3 := by
    calc rj * (lami / 2) * ai * Δj ^ 2 ≤
          rj * (lami / 2) * ((ri * γi / (1 - ri)) * x) * (D ^ 2 * x ^ 2) := by gcongr
      _ = rj * ((1 - ri) * γi / 2) * (ri * γi / (1 - ri)) * D ^ 2 * x ^ 3 := by
          dsimp only [lami]; ring
  have hdiff1_nn : 0 ≤ Δj - x := sub_nonneg.2 hx_le_Δj
  have hdiff1_le : Δj - x ≤ M * x ^ 2 := by
    have h1 : ai * Δj ≤ (ri * γi / (1 - ri)) * D * x ^ 2 := by
      calc ai * Δj ≤ ((ri * γi / (1 - ri)) * x) * (D * x) :=
            mul_le_mul hai_le_x hΔj_le_D hΔj (by positivity)
        _ = (ri * γi / (1 - ri)) * D * x ^ 2 := by ring
    have h2 : (rj * γj / 2) * Δj ^ 2 ≤ (rj * γj / 2) * D ^ 2 * x ^ 2 := by
      calc (rj * γj / 2) * Δj ^ 2 ≤ (rj * γj / 2) * (D ^ 2 * x ^ 2) :=
            mul_le_mul_of_nonneg_left hΔj_pow2 (by positivity)
        _ = (rj * γj / 2) * D ^ 2 * x ^ 2 := by ring
    have h3 : rj * (lami / 2) * ai * Δj ^ 2 ≤
        rj * ((1 - ri) * γi / 2) * (ri * γi / (1 - ri)) * D ^ 2 * x ^ 2 := by
      have hx32 : x ^ 3 ≤ x ^ 2 := hx_pow.2.1
      calc rj * (lami / 2) * ai * Δj ^ 2
          ≤ rj * ((1 - ri) * γi / 2) * (ri * γi / (1 - ri)) * D ^ 2 * x ^ 3 := hai_Δ2_hi_res
        _ ≤ rj * ((1 - ri) * γi / 2) * (ri * γi / (1 - ri)) * D ^ 2 * x ^ 2 := by gcongr
    dsimp only [M]
    linarith only [hΔ_hi, h1, h2, h3]
  have hdiff2_nn : 0 ≤ Δj ^ 2 - x ^ 2 := by nlinarith only [hx_le_Δj, hx₀]
  have hdiff2_le : Δj ^ 2 - x ^ 2 ≤ M * (D + 1) * x ^ 3 := by
    have hfac : Δj ^ 2 - x ^ 2 = (Δj - x) * (Δj + x) := by ring
    have hsum : Δj + x ≤ (D + 1) * x := by linarith only [hΔj_le_D]
    calc Δj ^ 2 - x ^ 2 = (Δj - x) * (Δj + x) := hfac
      _ ≤ (M * x ^ 2) * ((D + 1) * x) :=
          mul_le_mul hdiff1_le hsum (by positivity) (by positivity)
      _ = M * (D + 1) * x ^ 3 := by ring
  have ha_t2_b := abs_le.1 (ha_t2 hti hti_eq hx₀ hx_le_one)
  have hai_Δ_lo : ri * γi * x ^ 2 -
      (Ka * D) * x ^ 3 - ((1 - ri) * ri * γi ^ 2 / 2) * x ^ 3 ≤ ai * Δj := by
    have h1 : ri * γi * x - ((1 - ri) * ri * γi ^ 2 / 2) * x ^ 2 - Ka * x ^ 3 ≤ ai := by
      dsimp only [ai, x]; linarith only [ha_t2_b.1]
    have h2 : (ri * γi * x - ((1 - ri) * ri * γi ^ 2 / 2) * x ^ 2 - Ka * x ^ 3) * x ≤ ai * Δj := by
      calc (ri * γi * x - ((1 - ri) * ri * γi ^ 2 / 2) * x ^ 2 - Ka * x ^ 3) * x
          ≤ ai * x := mul_le_mul_of_nonneg_right h1 hx₀.le
        _ ≤ ai * Δj := mul_le_mul_of_nonneg_left hx_le_Δj hai_nn
    have h3 : Ka * x ^ 4 ≤ (Ka * D) * x ^ 3 := by
      have hx43 : x ^ 4 ≤ x ^ 3 := hx_pow.1
      have hKa1 : Ka ≤ Ka * D := by nlinarith only [hKa, h1_le_D]
      have hKa2 : Ka * x ^ 3 ≤ (Ka * D) * x ^ 3 :=
        mul_le_mul_of_nonneg_right hKa1 (by positivity)
      exact (mul_le_mul_of_nonneg_left hx43 hKa).trans hKa2
    have hmul_eq : (ri * γi * x - ((1 - ri) * ri * γi ^ 2 / 2) * x ^ 2 - Ka * x ^ 3) * x =
        ri * γi * x ^ 2 - ((1 - ri) * ri * γi ^ 2 / 2) * x ^ 3 - Ka * x ^ 4 := by ring
    linarith only [h2, h3, hmul_eq]
  have hai_Δ_hi : ai * Δj ≤ ri * γi * x ^ 2 + (ri * γi * M) * x ^ 3 + (Ka * D) * x ^ 3 := by
    have h1 : ai ≤ ri * γi * x - ((1 - ri) * ri * γi ^ 2 / 2) * x ^ 2 + Ka * x ^ 3 := by
      dsimp only [ai, x]; linarith only [ha_t2_b.2]
    have h2 : ai ≤ ri * γi * x + Ka * x ^ 3 := by
      have : 0 ≤ ((1 - ri) * ri * γi ^ 2 / 2) * x ^ 2 := by positivity
      linarith only [h1, this]
    have hsplit : (ri * γi * x + Ka * x ^ 3) * Δj ≤
        (ri * γi * x) * (x + M * x ^ 2) + (Ka * x ^ 3) * (D * x) := by
      have ha_part : (ri * γi * x) * Δj ≤ (ri * γi * x) * (x + M * x ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith only [hdiff1_le]) (by positivity)
      have kb_part : (Ka * x ^ 3) * Δj ≤ (Ka * x ^ 3) * (D * x) :=
        mul_le_mul_of_nonneg_left hΔj_le_D (by positivity)
      linarith only [ha_part, kb_part, show (ri * γi * x + Ka * x ^ 3) * Δj =
        (ri * γi * x) * Δj + (Ka * x ^ 3) * Δj by ring]
    have hkd : (Ka * x ^ 3) * (D * x) ≤ (Ka * D) * x ^ 3 := by
      have hx43 : x ^ 4 ≤ x ^ 3 := hx_pow.1
      calc (Ka * x ^ 3) * (D * x) = (Ka * D) * x ^ 4 := by ring
        _ ≤ (Ka * D) * x ^ 3 := by gcongr
    have hcalc : (ri * γi * x) * (x + M * x ^ 2) =
        ri * γi * x ^ 2 + (ri * γi * M) * x ^ 3 := by ring
    have hmul := mul_le_mul_of_nonneg_right h2 hΔj
    linarith only [hsplit, hkd, hcalc, hmul]
  have hai_Δ2 : (ai * lami / 2) * Δj ^ 2 ≤
      (ri * γi / (1 - ri)) * ((1 - ri) * γi / 2) * D ^ 2 * x ^ 3 := by
    calc (ai * lami / 2) * Δj ^ 2 ≤
          ((ri * γi / (1 - ri)) * x * lami / 2) * (D ^ 2 * x ^ 2) := by gcongr
      _ = (ri * γi / (1 - ri)) * ((1 - ri) * γi / 2) * D ^ 2 * x ^ 3 := by
          dsimp only [lami]; ring
  have hai_Δ2_res : rj * (γj + lami) * ai * Δj ^ 2 ≤
      rj * (γj + (1 - ri) * γi) * (ri * γi / (1 - ri)) * D ^ 2 * x ^ 3 := by
    calc rj * (γj + lami) * ai * Δj ^ 2 ≤
          rj * (γj + lami) * ((ri * γi / (1 - ri)) * x) * (D ^ 2 * x ^ 2) := by gcongr
      _ = rj * (γj + (1 - ri) * γi) * (ri * γi / (1 - ri)) * D ^ 2 * x ^ 3 := by
          dsimp only [lami]; ring
  have hq3_bound : (rj * γj ^ 2 / 6) * Δj ^ 3 ≤ (rj * γj ^ 2 / 6) * D ^ 3 * x ^ 3 := by
    calc (rj * γj ^ 2 / 6) * Δj ^ 3 ≤ (rj * γj ^ 2 / 6) * (D ^ 3 * x ^ 3) :=
          mul_le_mul_of_nonneg_left hΔj_pow3 (by positivity)
      _ = (rj * γj ^ 2 / 6) * D ^ 3 * x ^ 3 := by ring
  have hquad_d : (rj * γj / 2) * Δj ^ 2 ≤
      (rj * γj / 2) * x ^ 2 + (rj * γj / 2) * (M * (D + 1)) * x ^ 3 := by
    have h1 := mul_le_mul_of_nonneg_left hdiff2_le (by positivity : 0 ≤ rj * γj / 2)
    linarith only [h1, show (rj * γj / 2) * (Δj ^ 2 - x ^ 2) =
      (rj * γj / 2) * Δj ^ 2 - (rj * γj / 2) * x ^ 2 by ring,
      show (rj * γj / 2) * (M * (D + 1) * x ^ 3) =
        (rj * γj / 2) * (M * (D + 1)) * x ^ 3 by ring]
  have hquad_d_lo : (rj * γj / 2) * x ^ 2 ≤ (rj * γj / 2) * Δj ^ 2 :=
    mul_le_mul_of_nonneg_left (by linarith only [hdiff2_nn]) (by positivity)
  have hC_exp :
      (ri * γi * M + Ka * D +
        (1 - ri) * ri * γi ^ 2 / 2 +
        (rj * γj / 2) * (M * (D + 1)) +
        (ri * γi / (1 - ri)) * ((1 - ri) * γi / 2) * D ^ 2 +
        (rj * γj ^ 2 / 6) * D ^ 3 +
        rj * (γj + (1 - ri) * γi) * (ri * γi / (1 - ri)) * D ^ 2 +
        rj * ((1 - ri) * γi / 2) * (ri * γi / (1 - ri)) * D ^ 2) * x ^ 3 =
      (ri * γi * M) * x ^ 3 +
      (Ka * D) * x ^ 3 +
      ((1 - ri) * ri * γi ^ 2 / 2) * x ^ 3 +
      (rj * γj / 2) * (M * (D + 1)) * x ^ 3 +
      (ri * γi / (1 - ri)) * ((1 - ri) * γi / 2) * D ^ 2 * x ^ 3 +
      (rj * γj ^ 2 / 6) * D ^ 3 * x ^ 3 +
      rj * (γj + (1 - ri) * γi) * (ri * γi / (1 - ri)) * D ^ 2 * x ^ 3 +
      rj * ((1 - ri) * γi / 2) * (ri * γi / (1 - ri)) * D ^ 2 * x ^ 3 := by ring
  have hs1 : 0 ≤ (ri * γi * M) * x ^ 3 := by positivity
  have hs2 : 0 ≤ ((1 - ri) * ri * γi ^ 2 / 2) * x ^ 3 := by positivity
  have hs3 : 0 ≤ (rj * γj / 2) * (M * (D + 1)) * x ^ 3 := by positivity
  have hs4 : 0 ≤ (ri * γi / (1 - ri)) * ((1 - ri) * γi / 2) * D ^ 2 * x ^ 3 := by positivity
  have hs5 : 0 ≤ (rj * γj ^ 2 / 6) * D ^ 3 * x ^ 3 := by positivity
  have hs6 : 0 ≤ rj * (γj + (1 - ri) * γi) * (ri * γi / (1 - ri)) * D ^ 2 * x ^ 3 := by positivity
  have hs7 : 0 ≤ rj * ((1 - ri) * γi / 2) * (ri * γi / (1 - ri)) * D ^ 2 * x ^ 3 := by positivity
  rw [abs_le]
  have hq2_eq : (γi * ri + γj * rj / 2) * x ^ 2 = ri * γi * x ^ 2 + (rj * γj / 2) * x ^ 2 := by
    ring
  constructor
  · linarith only [hΔ_lo, hai_Δ_lo, hquad_d_lo, hai_Δ2, hq3_bound, hai_Δ2_res, hq2_eq,
      hC_exp, hs1, hs3, hs7]
  · linarith only [hΔ_hi, hai_Δ_hi, hquad_d, hai_Δ2_hi_res, hq2_eq, hC_exp,
      hs2, hs4, hs5, hs6]


end Papers.arxiv_2509_11383
