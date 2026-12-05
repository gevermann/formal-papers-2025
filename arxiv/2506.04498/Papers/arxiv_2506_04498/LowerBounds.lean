/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Thanh Tung, Le Xuan Truong, Tan Duc
   Do, Nguyen Ngoc Trong, "Blow-up and blow-up-time estimates for a singular pseudo-parabolic
   equation with a space-time variable exponent", arXiv:2506.04498 (v3),
   https://arxiv.org/abs/2506.04498. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_04498.EnergyMonotonicity

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Singular Pseudo-Parabolic Equation: Blow-Up Time Lower Bound

Formalization of Section 4 of `arXiv:2506.04498v3`
(`manuscript_v1.3.tex`) under standard Lean axioms:
- Direct Sobolev-subcritical differential inequality `\eqref{eq:lower-ode}` via
  `\eqref{eq:variable-power}` and Lemma 2.2 (`normEnergyFunctional_deriv_le_rpow_add`).
- Improper integral convergence, positivity, and algebraic lower bound
  (`integrableOn_Ioi_inv_rpow_add`, `integral_Ioi_inv_rpow_add_pos`,
  `integral_Ioi_inv_rpow_add_ge_of_one_le`).
- Theorem 1.5: uniform integral and algebraic lower bounds on the
  blow-up time $T^*$ across the full Sobolev-subcritical range $2 < p^- \le p^+ < 2^*$
  (`Papers.arxiv_2506_04498.blowup_lower_bound_of_mem_Ico`,
  `Papers.arxiv_2506_04498.blowup_lower_bound`).

## Main declarations

- `Papers.arxiv_2506_04498.lowerBoundGamma`
- `Papers.arxiv_2506_04498.lowerBoundGamma_def`
- `Papers.arxiv_2506_04498.lowerBoundGamma_gt_one`
- `Papers.arxiv_2506_04498.normEnergyFunctional_deriv_le_rpow_add`
- `Papers.arxiv_2506_04498.integrableOn_Ioi_inv_rpow_add`
- `Papers.arxiv_2506_04498.integral_Ioi_inv_rpow_add_pos`
- `Papers.arxiv_2506_04498.integral_Ioi_inv_rpow_add_ge_of_one_le`
- `Papers.arxiv_2506_04498.blowup_lower_bound_of_mem_Ico`
- `Papers.arxiv_2506_04498.blowup_lower_bound`

## Source correspondence

- `manuscript_v1.3.tex` (`arXiv:2506.04498v3`),
  Section 4:
  - Exponents $\gamma^\pm = p^\pm / 2$: `lowerBoundGamma`, `lowerBoundGamma_gt_one`.
  - Differential inequality `\eqref{eq:lower-ode}` and variable-power splitting
    `\eqref{eq:variable-power}`: `normEnergyFunctional_deriv_le_rpow_add`.
  - Algebraic estimate for $L(t_0) \ge 1$: `integral_Ioi_inv_rpow_add_ge_of_one_le`.
  - Theorem 1.5: `blowup_lower_bound_of_mem_Ico`,
    `blowup_lower_bound`.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_04498

open Filter MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

private def gradOpLB {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    W1p0 volume Ω 2 →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin n)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
  W1p.gradientL.comp (w1p0Submodule volume Ω 2).toSubmodule.subtypeL

private lemma gradOpLB_apply {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (v : W1p0 volume Ω 2) :
    gradOpLB Ω v = W1p.gradient (v : W1p volume Ω 2) := by
  simp [gradOpLB, W1p.gradientL_apply]

private lemma coeff_nonneg_and_le_kInf_aux {k : ℝ → ℝ} {kInf : ℝ}
    (hk : IsAdmissibleCoeff k kInf) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ k t ∧ k t ≤ kInf := by
  obtain ⟨hk_diff, _, hk0, hk_deriv, hk_tend⟩ := hk
  have hmono : MonotoneOn k (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s hs ↦ (hk_diff s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hk_diff s (interior_subset hs)).differentiableWithinAt)
      (fun s hs ↦ hk_deriv s (interior_subset hs))
  refine ⟨by linarith [hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht], ?_⟩
  refine ge_of_tendsto hk_tend ?_
  filter_upwards [eventually_ge_atTop t] with s hs
  exact hmono (mem_Ici.mpr ht) (mem_Ici.mpr (ht.trans hs)) hs

/-- Blow-up lower-bound exponent $\gamma(q) = \frac{q}{2}$ (`\label{thm:lower}`, Section 4),
giving $\gamma^- = \frac{p^-}{2}$ and $\gamma^+ = \frac{p^+}{2}$. -/
@[expose] def lowerBoundGamma (q : ℝ) : ℝ :=
  q / 2

/-- Definitional unfolding of `lowerBoundGamma`. -/
lemma lowerBoundGamma_def (q : ℝ) :
    lowerBoundGamma q = q / 2 := rfl

/-- For $q > 2$, the exponent `lowerBoundGamma q` satisfies $\gamma(q) > 1$. -/
theorem lowerBoundGamma_gt_one {q : ℝ} (hq2 : 2 < q) :
    1 < lowerBoundGamma q := by
  rw [lowerBoundGamma_def]
  linarith

private lemma norm_grad_rpow_le_normEnergy {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (w : W1p0 volume Ω 2)
    {q : ℝ} (hq : 0 ≤ q) :
    ‖W1p.gradient (w : W1p volume Ω 2)‖ ^ q ≤
      2 ^ (q / 2) * normEnergyFunctional hn w ^ lowerBoundGamma q := by
  have hgrad_le : ‖W1p.gradient (w : W1p volume Ω 2)‖ ^ 2 ≤ 2 * normEnergyFunctional hn w := by
    rw [normEnergyFunctional_def]
    linarith [sq_nonneg ‖hardyL hn Ω w‖]
  have hpow : (‖W1p.gradient (w : W1p volume Ω 2)‖ ^ 2) ^ (q / 2) ≤
      (2 * normEnergyFunctional hn w) ^ (q / 2) :=
    Real.rpow_le_rpow (sq_nonneg _) hgrad_le (by positivity)
  have hL_eq : ‖W1p.gradient (w : W1p volume Ω 2)‖ ^ q =
      (‖W1p.gradient (w : W1p volume Ω 2)‖ ^ 2) ^ (q / 2) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _),
      show (↑(2 : ℕ) : ℝ) * (q / 2) = q by ring]
  rw [hL_eq, lowerBoundGamma_def]
  exact hpow.trans_eq (Real.mul_rpow zero_le_two (normEnergyFunctional_nonneg hn w))

private lemma normEnergyFunctional_deriv_eq_sub {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax)
    {k : ℝ → ℝ} {u₀ : W1p0 volume Ω 2} {u u_t : ℝ → W1p0 volume Ω 2} {Tstar : ℝ}
    (hu : IsWeakSolution Ω p k u₀ u u_t Tstar) {h : ℝ} (hh : h ∈ Ico 0 Tstar) :
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      (W1p.value (u h : W1p volume Ω 2) x * W1p.value (u_t h : W1p volume Ω 2) x) / ‖x‖ ^ 2) +
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ⟪W1p.gradient (u h : W1p volume Ω 2) x, W1p.gradient (u_t h : W1p volume Ω 2) x⟫_ℝ) =
    k h * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      |W1p.value (u h : W1p volume Ω 2) x| ^ p x h) -
    ‖W1p.gradient (u h : W1p volume Ω 2)‖ ^ 2 := by
  have h_eq := (normEnergyFunctional_hasDerivAt_inner hn u u_t (hu.2.2.1 h hh)).unique
    (normEnergyFunctional_hasDerivAt hn hp hu hh)
  rw [h_eq, nehariFunctional_def, ← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
  ring

/-- Differential inequality $L'(h) \le C^* (L(h)^{\gamma^-} + L(h)^{\gamma^+})$ on $[0, T^*)$
(`\eqref{eq:lower-ode}`), across the full Sobolev-subcritical range
$2 < p^- \le p^+ < 2^*$, where $C^* > 0$ depends only on $(n, \Omega, p^-, p^+, k_\infty)$. -/
theorem normEnergyFunctional_deriv_le_rpow_add {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (pMin pMax kInf : ℝ) :
    ∃ Cstar > 0,
      ∀ {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {k : ℝ → ℝ}
        {u₀ : W1p0 volume Ω 2} {u u_t : ℝ → W1p0 volume Ω 2} {Tstar : ℝ},
        IsAdmissibleExponent Ω p pMin pMax →
        IsAdmissibleCoeff k kInf →
        IsWeakSolution Ω p k u₀ u u_t Tstar →
        ∀ h ∈ Ico 0 Tstar,
          (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
            (W1p.value (u h : W1p volume Ω 2) x *
              W1p.value (u_t h : W1p volume Ω 2) x) / ‖x‖ ^ 2) +
          (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
            ⟪W1p.gradient (u h : W1p volume Ω 2) x,
              W1p.gradient (u_t h : W1p volume Ω 2) x⟫_ℝ) ≤
          Cstar *
            (normEnergyFunctional hn (u h) ^ lowerBoundGamma pMin +
              normEnergyFunctional hn (u h) ^ lowerBoundGamma pMax) := by
  by_cases hvalid : 2 < pMin ∧ pMin ≤ pMax ∧ pMax < sobolevStar n ∧ 0 < kInf
  · obtain ⟨hpMin2, hpMinMax, hstar_lt, hkInf_pos⟩ := hvalid
    obtain ⟨C_minus, hC_minus, hsob_min⟩ := integral_abs_value_rpow_le_sobolev hn hΩ
      (by linarith) (hpMinMax.trans_lt hstar_lt)
    obtain ⟨C_plus, hC_plus, hsob_max⟩ := integral_abs_value_rpow_le_sobolev hn hΩ
      (by linarith) hstar_lt
    let Cstar : ℝ := kInf * max (2 ^ (pMin / 2) * C_minus) (2 ^ (pMax / 2) * C_plus)
    have hCstar_pos : 0 < Cstar :=
      mul_pos hkInf_pos (lt_of_lt_of_le (by positivity) (le_max_left _ _))
    refine ⟨Cstar, hCstar_pos, fun {p k u₀ u u_t Tstar} hp hk hu h hh ↦ ?_⟩
    have ⟨_, _, _, hp_bounds, hp_meas, _⟩ := hp
    rw [normEnergyFunctional_deriv_eq_sub hn hp hu hh]
    have hkh := coeff_nonneg_and_le_kInf_aux hk hh.1
    have hsplit := integral_rpow_le_add_of_bounds hn (u h) (hp_meas h hh.1)
      (by linarith) hstar_lt fun x hx ↦ hp_bounds x (subset_closure hx) h hh.1
    have hint_nn : 0 ≤ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        |W1p.value (u h : W1p volume Ω 2) x| ^ p x h :=
      setIntegral_nonneg Ω.isOpen.measurableSet fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hk_le : k h * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        |W1p.value (u h : W1p volume Ω 2) x| ^ p x h) ≤
        kInf * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          |W1p.value (u h : W1p volume Ω 2) x| ^ p x h) :=
      mul_le_mul_of_nonneg_right hkh.2 hint_nn
    have hsob_sum :
        kInf * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          |W1p.value (u h : W1p volume Ω 2) x| ^ p x h) ≤
        kInf * (C_plus * ‖W1p.gradient (u h : W1p volume Ω 2)‖ ^ pMax) +
          kInf * (C_minus * ‖W1p.gradient (u h : W1p volume Ω 2)‖ ^ pMin) := by
      have h_le_s := mul_le_mul_of_nonneg_left hsplit hkInf_pos.le
      have h_plus := mul_le_mul_of_nonneg_left (hsob_max (u h)) hkInf_pos.le
      have h_minus := mul_le_mul_of_nonneg_left (hsob_min (u h)) hkInf_pos.le
      linarith
    have h_min_le :
        kInf * (C_minus * ‖W1p.gradient (u h : W1p volume Ω 2)‖ ^ pMin) ≤
          Cstar * normEnergyFunctional hn (u h) ^ lowerBoundGamma pMin := by
      have hg := norm_grad_rpow_le_normEnergy hn (u h) (by linarith : 0 ≤ pMin)
      calc kInf * (C_minus * ‖W1p.gradient (u h : W1p volume Ω 2)‖ ^ pMin)
          ≤ kInf * (C_minus * (2 ^ (pMin / 2) *
              normEnergyFunctional hn (u h) ^ lowerBoundGamma pMin)) := by gcongr
        _ = kInf * (2 ^ (pMin / 2) * C_minus) *
              normEnergyFunctional hn (u h) ^ lowerBoundGamma pMin := by ring
        _ ≤ Cstar * normEnergyFunctional hn (u h) ^ lowerBoundGamma pMin := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (le_max_left _ _) hkInf_pos.le)
              (Real.rpow_nonneg (normEnergyFunctional_nonneg hn (u h)) _)
    have h_max_le :
        kInf * (C_plus * ‖W1p.gradient (u h : W1p volume Ω 2)‖ ^ pMax) ≤
          Cstar * normEnergyFunctional hn (u h) ^ lowerBoundGamma pMax := by
      have hg := norm_grad_rpow_le_normEnergy hn (u h) (by linarith : 0 ≤ pMax)
      calc kInf * (C_plus * ‖W1p.gradient (u h : W1p volume Ω 2)‖ ^ pMax)
          ≤ kInf * (C_plus * (2 ^ (pMax / 2) *
              normEnergyFunctional hn (u h) ^ lowerBoundGamma pMax)) := by gcongr
        _ = kInf * (2 ^ (pMax / 2) * C_plus) *
              normEnergyFunctional hn (u h) ^ lowerBoundGamma pMax := by ring
        _ ≤ Cstar * normEnergyFunctional hn (u h) ^ lowerBoundGamma pMax := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (le_max_right _ _) hkInf_pos.le)
              (Real.rpow_nonneg (normEnergyFunctional_nonneg hn (u h)) _)
    have hgrad_sq : 0 ≤ ‖W1p.gradient (u h : W1p volume Ω 2)‖ ^ 2 := sq_nonneg _
    linarith
  · refine ⟨1, zero_lt_one, fun hp hk _ _ _ ↦ False.elim (hvalid ?_)⟩
    have hk0 := coeff_nonneg_and_le_kInf_aux hk le_rfl
    exact ⟨hp.1, hp.2.1, hp.2.2.1, by linarith [hk.2.2.1]⟩

/-- Finiteness of the improper blow-up lower-bound integral
$\int_y^\infty \frac{ds}{s^{\gamma_1} + s^{\gamma_2}}$ for $y > 0$ and $\gamma_1 > 1$. -/
theorem integrableOn_Ioi_inv_rpow_add {y γ₁ : ℝ} (γ₂ : ℝ)
    (hy : 0 < y) (hγ₁ : 1 < γ₁) :
    IntegrableOn (fun s : ℝ ↦ (s ^ γ₁ + s ^ γ₂)⁻¹) (Ioi y) := by
  have hdom : IntegrableOn (fun s : ℝ ↦ s ^ (-γ₁)) (Ioi y) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hy
  have hmeas : AEStronglyMeasurable (fun s : ℝ ↦ (s ^ γ₁ + s ^ γ₂)⁻¹)
      (volume.restrict (Ioi y)) :=
    ((measurable_id.pow_const γ₁).add (measurable_id.pow_const γ₂)).inv.aestronglyMeasurable
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs_pos : 0 < s := hy.trans hs
  have hden_pos : 0 < s ^ γ₁ + s ^ γ₂ :=
    add_pos (Real.rpow_pos_of_pos hs_pos _) (Real.rpow_pos_of_pos hs_pos _)
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hden_pos.le), Real.rpow_neg hs_pos.le,
    inv_le_inv₀ hden_pos (Real.rpow_pos_of_pos hs_pos _)]
  linarith [Real.rpow_pos_of_pos hs_pos γ₂]

/-- Strict positivity of the improper blow-up lower-bound integral
$\int_y^\infty \frac{ds}{s^{\gamma_1} + s^{\gamma_2}} > 0$ for $y > 0$, $\gamma_1 > 1$, and
$\gamma_2 \ge 0$. -/
theorem integral_Ioi_inv_rpow_add_pos {y γ₁ γ₂ : ℝ}
    (hy : 0 < y) (hγ₁ : 1 < γ₁) (hγ₂ : 0 ≤ γ₂) :
    0 < ∫ s in Ioi y, (s ^ γ₁ + s ^ γ₂)⁻¹ := by
  have hint_Ioi := integrableOn_Ioi_inv_rpow_add γ₂ hy hγ₁
  have hsub : Ioc y (y + 1) ⊆ Ioi y := fun _ hs ↦ hs.1
  have hint_Ioc : IntegrableOn (fun s : ℝ ↦ (s ^ γ₁ + s ^ γ₂)⁻¹) (Ioc y (y + 1)) :=
    hint_Ioi.mono_set hsub
  have hae_nn : 0 ≤ᵐ[volume.restrict (Ioi y)] fun s : ℝ ↦ (s ^ γ₁ + s ^ γ₂)⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : y < s)
    have hs_pos : 0 < s := hy.trans hs
    exact inv_nonneg.mpr (add_nonneg (Real.rpow_nonneg hs_pos.le _) (Real.rpow_nonneg hs_pos.le _))
  have h_le_Ioi : (∫ s in Ioc y (y + 1), (s ^ γ₁ + s ^ γ₂)⁻¹) ≤
      ∫ s in Ioi y, (s ^ γ₁ + s ^ γ₂)⁻¹ :=
    setIntegral_mono_set hint_Ioi hae_nn (Eventually.of_forall hsub)
  set c : ℝ := ((y + 1) ^ γ₁ + (y + 1) ^ γ₂)⁻¹
  have hy1_pos : 0 < y + 1 := by linarith
  have hc_pos : 0 < c := inv_pos.mpr
    (add_pos (Real.rpow_pos_of_pos hy1_pos _) (Real.rpow_pos_of_pos hy1_pos _))
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ c) (Ioc y (y + 1)) :=
    integrableOn_const measure_Ioc_lt_top.ne
  have h_const_le : (∫ _ in Ioc y (y + 1), c) ≤
      ∫ s in Ioc y (y + 1), (s ^ γ₁ + s ^ γ₂)⁻¹ := by
    refine setIntegral_mono_on hconst_int hint_Ioc measurableSet_Ioc fun s hs ↦ ?_
    have hs_pos : 0 < s := hy.trans hs.1
    exact inv_anti₀ (add_pos (Real.rpow_pos_of_pos hs_pos _) (Real.rpow_pos_of_pos hs_pos _))
      (add_le_add (Real.rpow_le_rpow hs_pos.le hs.2 (by linarith))
        (Real.rpow_le_rpow hs_pos.le hs.2 hγ₂))
  have h_eval : (∫ _ in Ioc y (y + 1), c) = c := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioc,
      show y + 1 - y = 1 by ring, ENNReal.ofReal_one, ENNReal.toReal_one, one_smul]
  linarith

/-- Explicit algebraic lower bound on the improper integral for $y \ge 1$ and
$1 < \gamma_1 \le \gamma_2$:
$$\frac{y^{1 - \gamma_2}}{2(\gamma_2 - 1)} \le \int_y^\infty \frac{ds}{s^{\gamma_1} +
s^{\gamma_2}}.$$
-/
theorem integral_Ioi_inv_rpow_add_ge_of_one_le {y γ₁ γ₂ : ℝ}
    (hy : 1 ≤ y) (hγ₁ : 1 < γ₁) (hγ₁₂ : γ₁ ≤ γ₂) :
    y ^ (1 - γ₂) / (2 * (γ₂ - 1)) ≤ ∫ s in Ioi y, (s ^ γ₁ + s ^ γ₂)⁻¹ := by
  have hy0 : 0 < y := by linarith
  have hγ₂ : 1 < γ₂ := hγ₁.trans_le hγ₁₂
  have hint_rhs : IntegrableOn (fun s : ℝ ↦ (s ^ γ₁ + s ^ γ₂)⁻¹) (Ioi y) :=
    integrableOn_Ioi_inv_rpow_add γ₂ hy0 hγ₁
  have hint_rpow : IntegrableOn (fun s : ℝ ↦ s ^ (-γ₂)) (Ioi y) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hy0
  have hint_lhs : IntegrableOn (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ (-γ₂)) (Ioi y) :=
    hint_rpow.const_mul (1 / 2)
  have hle : (∫ s in Ioi y, (1 / 2 : ℝ) * s ^ (-γ₂)) ≤
      ∫ s in Ioi y, (s ^ γ₁ + s ^ γ₂)⁻¹ := by
    refine integral_mono_ae hint_lhs hint_rhs ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : y < s)
    have hs1 : 1 ≤ s := hy.trans hs.le
    have hs0 : 0 < s := by linarith
    have hrpow_le : s ^ γ₁ ≤ s ^ γ₂ := Real.rpow_le_rpow_of_exponent_le hs1 hγ₁₂
    have hden_pos : 0 < s ^ γ₁ + s ^ γ₂ :=
      add_pos (Real.rpow_pos_of_pos hs0 _) (Real.rpow_pos_of_pos hs0 _)
    calc (1 / 2 : ℝ) * s ^ (-γ₂)
        = (2 * s ^ γ₂)⁻¹ := by
            rw [Real.rpow_neg hs0.le, mul_inv]
            norm_num
      _ ≤ (s ^ γ₁ + s ^ γ₂)⁻¹ := inv_anti₀ hden_pos (by linarith)
  have h_eq : (∫ s in Ioi y, (1 / 2 : ℝ) * s ^ (-γ₂)) = y ^ (1 - γ₂) / (2 * (γ₂ - 1)) := by
    rw [MeasureTheory.integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : -γ₂ < -1) hy0,
      show -γ₂ + 1 = 1 - γ₂ by ring]
    have hne : 1 - γ₂ ≠ 0 := by linarith
    have hne' : γ₂ - 1 ≠ 0 := by linarith
    field_simp
    ring
  exact h_eq.symm.trans_le hle

private lemma continuousOn_normEnergy_deriv_aux {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u u_t : ℝ → W1p0 volume Ω 2} {Tstar : ℝ}
    (hu_deriv : ∀ t ∈ Ico 0 Tstar, HasDerivAt u (u_t t) t)
    (hut_cont : ContinuousOn u_t (Ico 0 Tstar)) :
    ContinuousOn (fun s ↦
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (W1p.value (u s : W1p volume Ω 2) x * W1p.value (u_t s : W1p volume Ω 2) x) / ‖x‖ ^ 2) +
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ⟪W1p.gradient (u s : W1p volume Ω 2) x, W1p.gradient (u_t s : W1p volume Ω 2) x⟫_ℝ))
      (Ico 0 Tstar) := by
  have hu_cont : ContinuousOn u (Ico 0 Tstar) :=
    fun s hs ↦ (hu_deriv s hs).continuousAt.continuousWithinAt
  have h1 : ContinuousOn (fun s ↦
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (W1p.value (u s : W1p volume Ω 2) x * W1p.value (u_t s : W1p volume Ω 2) x) / ‖x‖ ^ 2)
      (Ico 0 Tstar) := by
    have hinner : ContinuousOn (fun s ↦ ⟪hardyL hn Ω (u s), hardyL hn Ω (u_t s)⟫_ℝ)
        (Ico 0 Tstar) :=
      ((hardyL hn Ω).continuous.comp_continuousOn hu_cont).inner
        ((hardyL hn Ω).continuous.comp_continuousOn hut_cont)
    refine hinner.congr fun s _ ↦ ?_
    dsimp only
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hardyL_apply_ae hn (u s), hardyL_apply_ae hn (u_t s)] with x hx1 hx2
    simp only [hx1, hx2, RCLike.inner_apply, conj_trivial]
    ring
  have h2 : ContinuousOn (fun s ↦
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ⟪W1p.gradient (u s : W1p volume Ω 2) x, W1p.gradient (u_t s : W1p volume Ω 2) x⟫_ℝ)
      (Ico 0 Tstar) := by
    have hinner : ContinuousOn (fun s ↦ ⟪gradOpLB Ω (u s), gradOpLB Ω (u_t s)⟫_ℝ)
        (Ico 0 Tstar) :=
      ((gradOpLB Ω).continuous.comp_continuousOn hu_cont).inner
        ((gradOpLB Ω).continuous.comp_continuousOn hut_cont)
    refine hinner.congr fun s _ ↦ ?_
    dsimp only
    rw [L2.inner_def]
    simp only [gradOpLB_apply]
  exact h1.add h2

private lemma blowup_normEnergy_unbounded {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u : ℝ → W1p0 volume Ω 2} {t₀ Tstar : ℝ}
    (ht₀ : t₀ < Tstar) (hblow : BlowsUpAt hn u Tstar) (M : ℝ) :
    ∃ t ∈ Ioo t₀ Tstar, M ≤ normEnergyFunctional hn (u t) := by
  by_contra hall
  push Not at hall
  have h_bdd : ∀ᶠ t in nhdsWithin Tstar (Iio Tstar),
      (normEnergyFunctional hn (u t) : EReal) ≤ (M : EReal) := by
    have h_nhds : Ioo t₀ Tstar ∈ nhdsWithin Tstar (Iio Tstar) :=
      inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds ht₀)) self_mem_nhdsWithin
    filter_upwards [h_nhds] with t ht
    exact_mod_cast (hall t ht).le
  have hlim_le : Filter.limsup
      (fun t ↦ (normEnergyFunctional hn (u t) : EReal)) (nhdsWithin Tstar (Iio Tstar)) ≤
      (M : EReal) := by
    rw [Filter.limsup_le_iff]
    intro y hy
    filter_upwards [h_bdd] with t ht
    exact lt_of_le_of_lt ht hy
  rw [hblow.2] at hlim_le
  exact EReal.coe_ne_top M (top_le_iff.mp hlim_le)

private lemma blowup_normEnergy_pos_all {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax)
    {u : ℝ → W1p0 volume Ω 2} {Tstar : ℝ}
    (hblow : BlowsUpAt hn u Tstar)
    {L L' : ℝ → ℝ}
    (hL_eq : ∀ t, L t = normEnergyFunctional hn (u t))
    {Cstar : ℝ} (hCstar_pos : 0 < Cstar)
    (hL'_le : ∀ h ∈ Ico 0 Tstar,
      L' h ≤ Cstar * (L h ^ lowerBoundGamma pMin + L h ^ lowerBoundGamma pMax))
    (hL_deriv : ∀ t ∈ Ioo 0 Tstar, HasDerivAt L (L' t) t)
    (hL_cont : ContinuousOn L (Ico 0 Tstar)) :
    ∀ t ∈ Ico 0 Tstar, 0 < L t := by
  have hpMin2 : 2 < pMin := hp.1
  have hpMinMax : pMin ≤ pMax := hp.2.1
  have hγ_minus : 1 < lowerBoundGamma pMin := lowerBoundGamma_gt_one hpMin2
  have hγ_plus : 1 < lowerBoundGamma pMax := lowerBoundGamma_gt_one (by linarith)
  intro t₁ ht₁
  by_contra hle
  push Not at hle
  have hLt₁0 : L t₁ = 0 := by
    rw [hL_eq] at hle ⊢
    exact le_antisymm hle (normEnergyFunctional_nonneg hn (u t₁))
  have hL_zero_after : ∀ t₂ ∈ Ioo t₁ Tstar, L t₂ ≤ 0 := by
    intro t₂ ht₂
    have ht₁_lt_t₂ : t₁ < t₂ := ht₂.1
    have hsub : Icc t₁ t₂ ⊆ Ico 0 Tstar := fun s hs ↦ ⟨ht₁.1.trans hs.1, hs.2.trans_lt ht₂.2⟩
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hL_cont.mono hsub)
    let B' : ℝ := max B 1
    let K_lin : ℝ :=
      Cstar * (B' ^ (lowerBoundGamma pMin - 1) + B' ^ (lowerBoundGamma pMax - 1))
    have hK_lin_pos : 0 < K_lin := by dsimp [K_lin]; positivity
    let E_gron : ℝ → ℝ := fun s ↦ Real.exp (-K_lin * (s - t₁)) * L s
    have hE_anti : AntitoneOn E_gron (Icc t₁ t₂) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc t₁ t₂) ?_ ?_ ?_
      · intro s hs
        exact ((Real.continuous_exp.comp
          (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn.mul
          (hL_cont.mono hsub)) s hs
      · intro s hs
        rw [interior_Icc] at hs
        have hd_exp : HasDerivAt (fun τ ↦ Real.exp (-K_lin * (τ - t₁)))
            (Real.exp (-K_lin * (s - t₁)) * (-K_lin)) s := by
          simpa using (((hasDerivAt_id s).sub_const t₁).const_mul (-K_lin)).exp
        have hd_mul := hd_exp.mul (hL_deriv s ⟨ht₁.1.trans_lt hs.1, hs.2.trans ht₂.2⟩)
        exact hd_mul.differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        have hs_cc := Ioo_subset_Icc_self hs
        have hd_exp : HasDerivAt (fun τ ↦ Real.exp (-K_lin * (τ - t₁)))
            (Real.exp (-K_lin * (s - t₁)) * (-K_lin)) s := by
          simpa using (((hasDerivAt_id s).sub_const t₁).const_mul (-K_lin)).exp
        have hd : HasDerivAt E_gron
            (Real.exp (-K_lin * (s - t₁)) * -K_lin * L s + Real.exp (-K_lin * (s - t₁)) * L' s)
            s :=
          hd_exp.mul (hL_deriv s ⟨ht₁.1.trans_lt hs.1, hs.2.trans ht₂.2⟩)
        rw [hd.deriv]
        have hLs_nn : 0 ≤ L s := by rw [hL_eq]; exact normEnergyFunctional_nonneg hn (u s)
        have hLs_le_B' : L s ≤ B' := by
          have := hB s hs_cc
          rw [Real.norm_of_nonneg hLs_nn] at this
          exact this.trans (le_max_left B 1)
        have hL'_s := hL'_le s (hsub hs_cc)
        have hpow_le : L s ^ lowerBoundGamma pMin + L s ^ lowerBoundGamma pMax ≤
            (B' ^ (lowerBoundGamma pMin - 1) + B' ^ (lowerBoundGamma pMax - 1)) * L s := by
          rcases hLs_nn.eq_or_lt with h0 | hpos
          · rw [← h0, Real.zero_rpow (by linarith : lowerBoundGamma pMin ≠ 0),
              Real.zero_rpow (by linarith : lowerBoundGamma pMax ≠ 0)]
            simp
          · have hp1 : L s ^ lowerBoundGamma pMin ≤ B' ^ (lowerBoundGamma pMin - 1) * L s := by
              calc L s ^ lowerBoundGamma pMin
                  = L s ^ (lowerBoundGamma pMin - 1) * L s := by
                      conv_lhs =>
                        rw [show lowerBoundGamma pMin = (lowerBoundGamma pMin - 1) + 1 by ring,
                          Real.rpow_add hpos, Real.rpow_one]
                _ ≤ B' ^ (lowerBoundGamma pMin - 1) * L s :=
                      mul_le_mul_of_nonneg_right
                        (Real.rpow_le_rpow hLs_nn hLs_le_B' (by linarith)) hLs_nn
            have hp2 : L s ^ lowerBoundGamma pMax ≤ B' ^ (lowerBoundGamma pMax - 1) * L s := by
              calc L s ^ lowerBoundGamma pMax
                  = L s ^ (lowerBoundGamma pMax - 1) * L s := by
                      conv_lhs =>
                        rw [show lowerBoundGamma pMax = (lowerBoundGamma pMax - 1) + 1 by ring,
                          Real.rpow_add hpos, Real.rpow_one]
                _ ≤ B' ^ (lowerBoundGamma pMax - 1) * L s :=
                      mul_le_mul_of_nonneg_right
                        (Real.rpow_le_rpow hLs_nn hLs_le_B' (by linarith)) hLs_nn
            linarith
        have hexp_pos : 0 < Real.exp (-K_lin * (s - t₁)) := Real.exp_pos _
        have hfac : L' s - K_lin * L s ≤ 0 := by
          dsimp [K_lin]; nlinarith
        nlinarith
    have h1 := hE_anti ⟨le_rfl, ht₁_lt_t₂.le⟩ ⟨ht₁_lt_t₂.le, le_rfl⟩ ht₁_lt_t₂.le
    dsimp [E_gron] at h1
    rw [hLt₁0, mul_zero] at h1
    have hexp_pos : 0 < Real.exp (-K_lin * (t₂ - t₁)) := Real.exp_pos _
    nlinarith
  have h_bdd : ∀ᶠ t in nhdsWithin Tstar (Iio Tstar),
      (normEnergyFunctional hn (u t) : EReal) ≤ (0 : EReal) := by
    have h_nhds : Ioo t₁ Tstar ∈ nhdsWithin Tstar (Iio Tstar) :=
      inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds ht₁.2)) self_mem_nhdsWithin
    filter_upwards [h_nhds] with t ht
    have hLt_le : L t ≤ 0 := hL_zero_after t ht
    rw [hL_eq] at hLt_le
    exact_mod_cast hLt_le
  have hlim_le : Filter.limsup
      (fun t ↦ (normEnergyFunctional hn (u t) : EReal)) (nhdsWithin Tstar (Iio Tstar)) ≤
      (0 : EReal) := by
    rw [Filter.limsup_le_iff]
    intro y hy
    filter_upwards [h_bdd] with t ht
    exact lt_of_le_of_lt ht hy
  rw [hblow.2] at hlim_le
  exact EReal.coe_ne_top 0 (top_le_iff.mp hlim_le)

private lemma blowup_integral_finite_M {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u : ℝ → W1p0 volume Ω 2} {Tstar : ℝ}
    (hblow : BlowsUpAt hn u Tstar)
    {L L' : ℝ → ℝ}
    (hL_eq : ∀ t, L t = normEnergyFunctional hn (u t))
    {pMin pMax Cstar : ℝ} (hCstar_pos : 0 < Cstar)
    (hL'_le : ∀ h ∈ Ico 0 Tstar,
      L' h ≤ Cstar * (L h ^ lowerBoundGamma pMin + L h ^ lowerBoundGamma pMax))
    (hL_deriv : ∀ t ∈ Ioo 0 Tstar, HasDerivAt L (L' t) t)
    (hL_cont : ContinuousOn L (Ico 0 Tstar))
    (hL'_cont : ContinuousOn L' (Ico 0 Tstar))
    (hL_pos_all : ∀ t ∈ Ico 0 Tstar, 0 < L t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ico 0 Tstar)
    {M : ℝ} (hM : L t₀ < M) :
    (∫ s in (L t₀)..M, (s ^ lowerBoundGamma pMin + s ^ lowerBoundGamma pMax)⁻¹) ≤
      Cstar * (Tstar - t₀) := by
  have hLt₀_pos : 0 < L t₀ := hL_pos_all t₀ ht₀
  let g : ℝ → ℝ := fun s ↦ (s ^ lowerBoundGamma pMin + s ^ lowerBoundGamma pMax)⁻¹
  have hg_pos : ContinuousOn g (Ioi 0) := by
    refine ContinuousOn.inv₀ ?_ fun s (hs : 0 < s) ↦ ?_
    · exact ((continuousOn_id : ContinuousOn (fun x : ℝ ↦ x) _).rpow_const
        fun s (hs : 0 < s) ↦ Or.inl hs.ne').add
        ((continuousOn_id : ContinuousOn (fun x : ℝ ↦ x) _).rpow_const
          fun s (hs : 0 < s) ↦ Or.inl hs.ne')
    · exact (add_pos (Real.rpow_pos_of_pos hs _) (Real.rpow_pos_of_pos hs _)).ne'
  obtain ⟨t_M, ht_M, hLtM_raw⟩ := blowup_normEnergy_unbounded hn ht₀.2 hblow M
  have hLtM : M ≤ L t_M := by rw [hL_eq]; exact hLtM_raw
  have hsub : Icc t₀ t_M ⊆ Ico 0 Tstar := fun s hs ↦ ⟨ht₀.1.trans hs.1, hs.2.trans_lt ht_M.2⟩
  let F : ℝ → ℝ := fun y ↦ ∫ s in (L t₀)..y, g s
  let H : ℝ → ℝ := fun h ↦ F (L h)
  let H' : ℝ → ℝ := fun h ↦ g (L h) * L' h
  have hH_deriv : ∀ h ∈ Ioo t₀ t_M, HasDerivAt H (H' h) h := by
    intro h hh
    have hh_sub := hsub (Ioo_subset_Icc_self hh)
    have hLh_pos := hL_pos_all h hh_sub
    have hF_deriv : HasDerivAt F (g (L h)) (L h) := by
      have h_cont_at : ContinuousAt g (L h) :=
        (hg_pos.continuousWithinAt hLh_pos).continuousAt (Ioi_mem_nhds hLh_pos)
      have hint_local : IntervalIntegrable g volume (L t₀) (L h) :=
        (hg_pos.mono
          ((convex_Ioi (0 : ℝ)).ordConnected.uIcc_subset hLt₀_pos hLh_pos)).intervalIntegrable
      exact intervalIntegral.integral_hasDerivAt_right
        hint_local (hg_pos.stronglyMeasurableAtFilter isOpen_Ioi (L h) hLh_pos) h_cont_at
    exact hF_deriv.comp h (hL_deriv h ⟨ht₀.1.trans_lt hh.1, hh.2.trans ht_M.2⟩)
  have hH_cont : ContinuousOn H (Icc t₀ t_M) := by
    have hF_cont : ContinuousOn F (Ioi 0) := by
      intro y (hy : 0 < y)
      let a0 : ℝ := min (L t₀) y / 2
      have ha0_pos : 0 < a0 := half_pos (lt_min hLt₀_pos hy)
      have hint_a0_y1 : IntegrableOn g (Icc a0 (y + 1)) :=
        (hg_pos.mono fun s (hs : s ∈ Icc a0 (y + 1)) ↦
          show (0 : ℝ) < s from ha0_pos.trans_le hs.1).integrableOn_Icc
      have hprim : ContinuousOn (fun x ↦ ∫ t in Ioc a0 x, g t) (Icc a0 (y + 1)) :=
        intervalIntegral.continuousOn_primitive hint_a0_y1
      have hF_eq : EqOn F (fun x ↦ (∫ s in (L t₀)..a0, g s) + ∫ t in Ioc a0 x, g t)
          (Icc a0 (y + 1)) := by
        intro x hx
        have hint1 : IntervalIntegrable g volume (L t₀) a0 :=
          (hg_pos.mono
            ((convex_Ioi (0 : ℝ)).ordConnected.uIcc_subset hLt₀_pos ha0_pos)).intervalIntegrable
        have hint2 : IntervalIntegrable g volume a0 x :=
          (hg_pos.mono ((convex_Ioi (0 : ℝ)).ordConnected.uIcc_subset ha0_pos
            (ha0_pos.trans_le hx.1))).intervalIntegrable
        exact (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm.trans
          (by rw [intervalIntegral.integral_of_le hx.1])
      have h_nhds : Icc a0 (y + 1) ∈ 𝓝 y :=
        Icc_mem_nhds (by dsimp [a0]; linarith [min_le_right (L t₀) y]) (by linarith)
      exact (((continuousOn_const.add hprim).congr hF_eq).continuousAt h_nhds).continuousWithinAt
    exact hF_cont.comp (hL_cont.mono hsub) fun s hs ↦ hL_pos_all s (hsub hs)
  have hH'_cont : ContinuousOn H' (Icc t₀ t_M) :=
    (hg_pos.comp (hL_cont.mono hsub) fun s hs ↦ hL_pos_all s (hsub hs)).mul (hL'_cont.mono hsub)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht_M.1.le
    hH_cont hH_deriv (hH'_cont.intervalIntegrable_of_Icc ht_M.1.le)
  have hH'_le : ∫ h in t₀..t_M, H' h ≤ Cstar * (t_M - t₀) := by
    have h1 := intervalIntegral.integral_mono_on (μ := volume) ht_M.1.le
      (hH'_cont.intervalIntegrable_of_Icc ht_M.1.le)
      ((continuous_const : Continuous fun _ : ℝ ↦ Cstar).intervalIntegrable t₀ t_M) fun h hh ↦ ?_
    · simpa [mul_comm] using h1
    · have hLh_pos := hL_pos_all h (hsub hh)
      have hden_pos : 0 < L h ^ lowerBoundGamma pMin + L h ^ lowerBoundGamma pMax :=
        add_pos (Real.rpow_pos_of_pos hLh_pos _) (Real.rpow_pos_of_pos hLh_pos _)
      dsimp [H', g]
      rw [inv_mul_eq_div, div_le_iff₀ hden_pos]
      exact hL'_le h (hsub hh)
  have hHt₀ : H t₀ = 0 := by dsimp [H, F]; simp
  have hF_mono : (∫ s in (L t₀)..M, g s) ≤ F (L t_M) := by
    have hint_head : IntervalIntegrable g volume (L t₀) M :=
      (hg_pos.mono fun s (hs : s ∈ Icc (L t₀) M) ↦
        show (0 : ℝ) < s from hLt₀_pos.trans_le hs.1).intervalIntegrable_of_Icc hM.le
    have hint_tail : IntervalIntegrable g volume M (L t_M) :=
      (hg_pos.mono fun s (hs : s ∈ Icc M (L t_M)) ↦
        show (0 : ℝ) < s from hLt₀_pos.trans_le (hM.le.trans hs.1)).intervalIntegrable_of_Icc hLtM
    have hadd := intervalIntegral.integral_add_adjacent_intervals hint_head hint_tail
    have hnonneg_tail : 0 ≤ ∫ s in M..(L t_M), g s := by
      refine intervalIntegral.integral_nonneg hLtM fun s hs ↦ ?_
      have hs_pos : 0 < s := hLt₀_pos.trans_le (hM.le.trans hs.1)
      dsimp [g]; positivity
    dsimp [F]
    linarith
  have h_tM_le : Cstar * (t_M - t₀) ≤ Cstar * (Tstar - t₀) :=
    mul_le_mul_of_nonneg_left (by linarith [ht_M.2]) hCstar_pos.le
  linarith

private lemma blowup_lower_bound_from_aux {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax)
    {k : ℝ → ℝ} {u₀ : W1p0 volume Ω 2} {u u_t : ℝ → W1p0 volume Ω 2} {Tstar : ℝ}
    (hu : IsWeakSolution Ω p k u₀ u u_t Tstar)
    (hblow : BlowsUpAt hn u Tstar)
    {Cstar : ℝ} (hCstar_pos : 0 < Cstar)
    (hL'_le_raw : ∀ h ∈ Ico 0 Tstar,
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (W1p.value (u h : W1p volume Ω 2) x * W1p.value (u_t h : W1p volume Ω 2) x) / ‖x‖ ^ 2) +
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ⟪W1p.gradient (u h : W1p volume Ω 2) x, W1p.gradient (u_t h : W1p volume Ω 2) x⟫_ℝ) ≤
      Cstar *
        (normEnergyFunctional hn (u h) ^ lowerBoundGamma pMin +
          normEnergyFunctional hn (u h) ^ lowerBoundGamma pMax))
    {L L' : ℝ → ℝ}
    (hL_eq : ∀ t, L t = normEnergyFunctional hn (u t))
    (hL'_eq : ∀ t, L' t =
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (W1p.value (u t : W1p volume Ω 2) x * W1p.value (u_t t : W1p volume Ω 2) x) / ‖x‖ ^ 2) +
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ⟪W1p.gradient (u t : W1p volume Ω 2) x, W1p.gradient (u_t t : W1p volume Ω 2) x⟫_ℝ))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ico 0 Tstar) :
    t₀ + (1 / Cstar) *
      (∫ s in Ioi (normEnergyFunctional hn (u t₀)),
        (s ^ lowerBoundGamma pMin + s ^ lowerBoundGamma pMax)⁻¹) ≤ Tstar := by
  have hγ_minus : 1 < lowerBoundGamma pMin := lowerBoundGamma_gt_one hp.1
  have hL'_le : ∀ h ∈ Ico 0 Tstar,
      L' h ≤ Cstar * (L h ^ lowerBoundGamma pMin + L h ^ lowerBoundGamma pMax) := by
    intro h hh; rw [hL'_eq h, hL_eq h]; exact hL'_le_raw h hh
  have hL_deriv : ∀ t ∈ Ioo 0 Tstar, HasDerivAt L (L' t) t := by
    intro t ht; rw [funext hL_eq, hL'_eq]
    exact normEnergyFunctional_hasDerivAt_inner hn u u_t (hu.2.2.1 t ⟨ht.1.le, ht.2⟩)
  have hL_cont : ContinuousOn L (Ico 0 Tstar) := by
    rw [funext hL_eq]; exact fun t ht ↦
      (normEnergyFunctional_hasDerivAt_inner hn u u_t
        (hu.2.2.1 t ht)).continuousAt.continuousWithinAt
  have hL'_cont : ContinuousOn L' (Ico 0 Tstar) := by
    rw [funext hL'_eq]; exact continuousOn_normEnergy_deriv_aux hn hu.2.2.1 hu.2.2.2.1
  have hL_pos_all := blowup_normEnergy_pos_all hn hp hblow hL_eq
    hCstar_pos hL'_le hL_deriv hL_cont
  rw [← hL_eq t₀]
  have hLt₀_pos : 0 < L t₀ := hL_pos_all t₀ ht₀
  let g : ℝ → ℝ := fun s ↦ (s ^ lowerBoundGamma pMin + s ^ lowerBoundGamma pMax)⁻¹
  have hint_Ioi := integrableOn_Ioi_inv_rpow_add (lowerBoundGamma pMax) hLt₀_pos hγ_minus
  have h_imp_le : (∫ s in Ioi (L t₀), g s) ≤ Cstar * (Tstar - t₀) := by
    have h_tend : Tendsto (fun M : ℕ ↦ ∫ s in (L t₀)..((M : ℝ) + L t₀ + 1), g s)
        atTop (𝓝 (∫ s in Ioi (L t₀), g s)) := by
      have h1 := intervalIntegral_tendsto_integral_Ioi (a := L t₀) hint_Ioi
        (tendsto_atTop_add_const_right atTop (L t₀ + 1) tendsto_natCast_atTop_atTop)
      exact h1.congr fun M ↦ by dsimp [g]; ring_nf
    refine le_of_tendsto' h_tend fun M ↦ ?_
    exact blowup_integral_finite_M hn hblow hL_eq hCstar_pos hL'_le hL_deriv hL_cont hL'_cont
      hL_pos_all ht₀ (by linarith [Nat.cast_nonneg (α := ℝ) M])
  have h_div : (1 / Cstar) * (∫ s in Ioi (L t₀), g s) ≤ Tstar - t₀ := by
    rw [one_div_mul_eq_div, div_le_iff₀ hCstar_pos]
    linarith
  linarith

/-- Uniform blow-up time lower bounds from every intermediate time $t_0 \in [0, T^*)$
(Theorem 1.5, Section 4): there exists $C^* > 0$ depending only on
$(n, \Omega, p^-, p^+, k_\infty)$ such that for every weak solution $u$ on $[0, T^*)$
that blows up at $T^*$ and every $t_0 \in [0, T^*)$,
$$t_0 + \frac{1}{C^*} \int_{L(u(t_0))}^\infty \frac{ds}{s^{\gamma^-} + s^{\gamma^+}} \le T^*,$$
and in particular, if $L(u(t_0)) \ge 1$,
$$t_0 + \frac{L(u(t_0))^{1 - \gamma^+}}{2 C^* (\gamma^+ - 1)} \le T^*.$$ -/
theorem blowup_lower_bound_of_mem_Ico {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (pMin pMax kInf : ℝ) :
    ∃ Cstar > 0,
      ∀ {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {k : ℝ → ℝ}
        {u₀ : W1p0 volume Ω 2} {u u_t : ℝ → W1p0 volume Ω 2} {Tstar : ℝ},
        IsAdmissibleExponent Ω p pMin pMax →
        IsAdmissibleCoeff k kInf →
        IsWeakSolution Ω p k u₀ u u_t Tstar →
        BlowsUpAt hn u Tstar →
        ∀ t₀ ∈ Ico 0 Tstar,
          (t₀ + (1 / Cstar) *
            (∫ s in Ioi (normEnergyFunctional hn (u t₀)),
              (s ^ lowerBoundGamma pMin + s ^ lowerBoundGamma pMax)⁻¹) ≤ Tstar) ∧
          (1 ≤ normEnergyFunctional hn (u t₀) →
            t₀ + normEnergyFunctional hn (u t₀) ^ (1 - lowerBoundGamma pMax) /
              (2 * Cstar * (lowerBoundGamma pMax - 1)) ≤ Tstar) := by
  obtain ⟨Cstar, hCstar_pos, hderiv⟩ :=
    normEnergyFunctional_deriv_le_rpow_add hn hΩ pMin pMax kInf
  refine ⟨Cstar, hCstar_pos, fun {p k u₀ u u_t Tstar} hp hk hu hblow t₀ ht₀ ↦ ?_⟩
  have h_int : t₀ + (1 / Cstar) *
      (∫ s in Ioi (normEnergyFunctional hn (u t₀)),
        (s ^ lowerBoundGamma pMin + s ^ lowerBoundGamma pMax)⁻¹) ≤ Tstar :=
    blowup_lower_bound_from_aux hn hp hu hblow hCstar_pos (hderiv hp hk hu)
      (fun _ ↦ rfl) (fun _ ↦ rfl) ht₀
  refine ⟨h_int, fun h_ge1 ↦ ?_⟩
  have hγ_minus : 1 < lowerBoundGamma pMin := lowerBoundGamma_gt_one hp.1
  have hγ_le : lowerBoundGamma pMin ≤ lowerBoundGamma pMax := by
    rw [lowerBoundGamma_def, lowerBoundGamma_def]
    linarith [hp.2.1]
  have h_alg := integral_Ioi_inv_rpow_add_ge_of_one_le h_ge1 hγ_minus hγ_le
  have h_mul := mul_le_mul_of_nonneg_left h_alg (one_div_nonneg.mpr hCstar_pos.le)
  have h_eq : (1 / Cstar) *
      (normEnergyFunctional hn (u t₀) ^ (1 - lowerBoundGamma pMax) /
        (2 * (lowerBoundGamma pMax - 1))) =
      normEnergyFunctional hn (u t₀) ^ (1 - lowerBoundGamma pMax) /
        (2 * Cstar * (lowerBoundGamma pMax - 1)) := by
    have hC_ne : Cstar ≠ 0 := hCstar_pos.ne'
    have hγ_ne : lowerBoundGamma pMax - 1 ≠ 0 := by linarith
    field_simp
  linarith

/-- **Theorem 1.5** — Lower bounds on the blow-up time $T^*$:
there exists $C^* > 0$ depending only on $(n, \Omega, p^-, p^+, k_\infty)$ such that for every
weak solution $u$ on $[0, T^*)$ with initial datum $u_0$ across the full Sobolev-subcritical
range $2 < p^- \le p^+ < 2^*$ that blows up at $T^*$,
$$\frac{1}{C^*} \int_{L(u_0)}^\infty \frac{ds}{s^{\gamma^-} + s^{\gamma^+}} \le T^*,$$
and if $L(u_0) \ge 1$,
$$\frac{L(u_0)^{1 - \gamma^+}}{2 C^* (\gamma^+ - 1)} \le T^*.$$ -/
theorem blowup_lower_bound {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (pMin pMax kInf : ℝ) :
    ∃ Cstar > 0,
      ∀ {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {k : ℝ → ℝ}
        {u₀ : W1p0 volume Ω 2} {u u_t : ℝ → W1p0 volume Ω 2} {Tstar : ℝ},
        IsAdmissibleExponent Ω p pMin pMax →
        IsAdmissibleCoeff k kInf →
        IsWeakSolution Ω p k u₀ u u_t Tstar →
        BlowsUpAt hn u Tstar →
        ((1 / Cstar) *
          (∫ s in Ioi (normEnergyFunctional hn u₀),
            (s ^ lowerBoundGamma pMin + s ^ lowerBoundGamma pMax)⁻¹) ≤ Tstar) ∧
        (1 ≤ normEnergyFunctional hn u₀ →
          normEnergyFunctional hn u₀ ^ (1 - lowerBoundGamma pMax) /
            (2 * Cstar * (lowerBoundGamma pMax - 1)) ≤ Tstar) := by
  obtain ⟨Cstar, hCstar_pos, hall⟩ :=
    blowup_lower_bound_of_mem_Ico hn hΩ pMin pMax kInf
  refine ⟨Cstar, hCstar_pos, fun hp hk hu hblow ↦ ?_⟩
  have h0 := hall hp hk hu hblow 0 ⟨le_rfl, hu.1⟩
  simpa only [zero_add, hu.2.1] using h0

end Papers.arxiv_2506_04498
