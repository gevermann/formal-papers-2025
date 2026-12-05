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

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Singular Pseudo-Parabolic Equation: Negative-Energy Blow-Up Upper Bound

Formalization of the differential inequality `\eqref{eq:L-prime-negative}` and Theorem 1.3 of
Section 3 of `arXiv:2506.04498v3`:
- `Papers.arxiv_2506_04498.normEnergyFunctional_pos_of_ne_zero`: strict positivity $L(u) > 0$
  for nonzero $u \in W^{1,2}_0(\Omega)$.
- `Papers.arxiv_2506_04498.normEnergyFunctional_deriv_ge_sub_energy`: lower bound on $L'(t)$
  in terms of $J(u(t), t)$ and $\|\nabla u(t)\|_2^2$.
- `Papers.arxiv_2506_04498.normEnergyFunctional_deriv_ge_mul_negModifiedEnergy`: lower bound
  $L'(t) \ge p^- (-E(u(t), t))$ (`\eqref{eq:L-prime-negative}`).
- `Papers.arxiv_2506_04498.blowup_upper_bound_neg_energy` and
  `blowup_upper_bound_neg_energy_eq_norm_sq`: Theorem 1.3, blow-up time upper bound for negative
  initial modified energy
  $E(u_0, 0) < 0$.

## Main declarations

- `Papers.arxiv_2506_04498.normEnergyFunctional_pos_of_ne_zero`
- `Papers.arxiv_2506_04498.normEnergyFunctional_zero`
- `Papers.arxiv_2506_04498.ne_zero_of_normEnergyFunctional_pos`
- `Papers.arxiv_2506_04498.normEnergyFunctional_deriv_ge_sub_energy`
- `Papers.arxiv_2506_04498.normEnergyFunctional_deriv_ge_mul_negModifiedEnergy`
- `Papers.arxiv_2506_04498.blowup_upper_bound_neg_energy`
- `Papers.arxiv_2506_04498.blowup_upper_bound_neg_energy_eq_norm_sq`

## Source correspondence

- `manuscript_v1.3.tex` (`arXiv:2506.04498v3`),
  Section 3:
  - Equation `\eqref{eq:L-prime-negative}`: `normEnergyFunctional_deriv_ge_sub_energy`,
    `normEnergyFunctional_deriv_ge_mul_negModifiedEnergy`.
  - Theorem 1.3: `blowup_upper_bound_neg_energy`,
    `blowup_upper_bound_neg_energy_eq_norm_sq`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2506_04498

open Filter MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

private def gradOp {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    W1p0 volume Ω 2 →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin n)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
  (W1p.gradientL (p := 2)).comp (Submodule.subtypeL _)

private lemma gradOp_apply {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (v : W1p0 volume Ω 2) :
    gradOp Ω v = W1p.gradient (v : W1p volume Ω 2) := by
  simp [gradOp, W1p.gradientL_apply]

private lemma coeff_nonneg_and_le_kInf {k : ℝ → ℝ} {kInf : ℝ}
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

/-- Strict positivity $L(u) > 0$ for any nonzero $u \in W^{1,2}_0(\Omega)$ on bounded $\Omega$
with $n \ge 3$. -/
theorem normEnergyFunctional_pos_of_ne_zero {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {u : W1p0 volume Ω 2} (hu : u ≠ 0) :
    0 < normEnergyFunctional hn u := by
  by_contra hle
  push Not at hle
  have h0 : normEnergyFunctional hn u = 0 := le_antisymm hle (normEnergyFunctional_nonneg hn u)
  obtain ⟨C, _, hpoinc⟩ := norm_value_sq_le_normEnergy hn hΩ
  have hval_sq : ‖W1p.value (u : W1p volume Ω 2)‖ ^ 2 = 0 := by
    have h1 := hpoinc u
    rw [h0, mul_zero] at h1
    exact le_antisymm h1 (sq_nonneg _)
  have hval0 : W1p.value (u : W1p volume Ω 2) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp hval_sq)
  have hgrad_sq : ‖W1p.gradient (u : W1p volume Ω 2)‖ ^ 2 = 0 := by
    have h1 := h0
    rw [normEnergyFunctional_def] at h1
    nlinarith [sq_nonneg ‖hardyL hn Ω u‖]
  have hgrad0 : W1p.gradient (u : W1p volume Ω 2) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp hgrad_sq)
  have hval_zero : W1p.value ((0 : W1p0 volume Ω 2) : W1p volume Ω 2) = 0 := by
    change W1p.value (0 : W1p volume Ω 2) = 0
    rw [← W1p.valueL_apply, map_zero]
  have hgrad_zero : W1p.gradient ((0 : W1p0 volume Ω 2) : W1p volume Ω 2) = 0 := by
    change W1p.gradient (0 : W1p volume Ω 2) = 0
    rw [← W1p.gradientL_apply, map_zero]
  apply hu
  ext1
  exact W1p.ext (hval0.trans hval_zero.symm) (hgrad0.trans hgrad_zero.symm)

/-- Vanishing of `normEnergyFunctional` at zero: $L(0) = 0$. -/
@[simp]
lemma normEnergyFunctional_zero {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} :
    normEnergyFunctional hn (0 : W1p0 volume Ω 2) = 0 := by
  rw [normEnergyFunctional_def, map_zero, norm_zero]
  have hgrad : W1p.gradient ((0 : W1p0 volume Ω 2) : W1p volume Ω 2) = 0 := by
    change W1p.gradient (0 : W1p volume Ω 2) = 0
    rw [← W1p.gradientL_apply, map_zero]
  rw [hgrad, norm_zero]
  norm_num

/-- Strict positivity $L(u) > 0$ implies $u \neq 0$. -/
lemma ne_zero_of_normEnergyFunctional_pos {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {u : W1p0 volume Ω 2}
    (hu : 0 < normEnergyFunctional hn u) : u ≠ 0 := by
  intro h0
  rw [h0, normEnergyFunctional_zero] at hu
  exact lt_irrefl 0 hu

private lemma sub_energy_alg {pMin kt Ip Iinvp Igrad : ℝ}
    (hpMin2 : 2 < pMin) (hkt0 : 0 ≤ kt) (hint_le : Iinvp ≤ (1 / pMin) * Ip) :
    -pMin * ((1 / 2) * Igrad - kt * Iinvp) + ((pMin - 2) / 2) * Igrad ≤
      -(Igrad - kt * Ip) := by
  have hpMin0 : pMin ≠ 0 := by linarith
  have hrem_nonneg : 0 ≤ kt * ((1 / pMin) * Ip - Iinvp) :=
    mul_nonneg hkt0 (sub_nonneg.mpr hint_le)
  have hmul : -pMin * ((1 / 2) * Igrad - kt * Iinvp) + ((pMin - 2) / 2) * Igrad =
      -(Igrad - kt * Ip) - pMin * (kt * ((1 / pMin) * Ip - Iinvp)) := by
    field_simp; ring
  nlinarith

/-- Lower bound on the time derivative of $L(u(t))$ in terms of $J(u(t), t)$ and the gradient
energy on $[0, T^*)$ (`\eqref{eq:L-prime-negative}`). -/
theorem normEnergyFunctional_deriv_ge_sub_energy {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax)
    {k : ℝ → ℝ} {kInf : ℝ} (hk : IsAdmissibleCoeff k kInf)
    {u₀ : W1p0 volume Ω 2} {u u_t : ℝ → W1p0 volume Ω 2} {Tstar : ℝ}
    (hu : IsWeakSolution Ω p k u₀ u u_t Tstar) {t : ℝ} (ht : t ∈ Ico 0 Tstar) :
    -pMin * energyFunctional p k (u t) t +
        ((pMin - 2) / 2) * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ‖W1p.gradient (u t : W1p volume Ω 2) x‖ ^ 2 ≤
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (W1p.value (u t : W1p volume Ω 2) x * W1p.value (u_t t : W1p volume Ω 2) x) / ‖x‖ ^ 2) +
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ⟪W1p.gradient (u t : W1p volume Ω 2) x, W1p.gradient (u_t t : W1p volume Ω 2) x⟫_ℝ) := by
  obtain ⟨hpMin2, _, hstar_lt, hp_bounds, hp_meas, _, _, _, _⟩ := hp
  have hkt0 : 0 ≤ k t := (coeff_nonneg_and_le_kInf hk ht.1).1
  have h_eq : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (W1p.value (u t : W1p volume Ω 2) x * W1p.value (u_t t : W1p volume Ω 2) x) / ‖x‖ ^ 2) +
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ⟪W1p.gradient (u t : W1p volume Ω 2) x, W1p.gradient (u_t t : W1p volume Ω 2) x⟫_ℝ) =
      -nehariFunctional p k (u t) t := by
    have hw := hu.2.2.2.2 t ht (u t)
    rw [nehariFunctional_def]
    have hinner_grad : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ⟪W1p.gradient (u t : W1p volume Ω 2) x, W1p.gradient (u t : W1p volume Ω 2) x⟫_ℝ) =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ‖W1p.gradient (u t : W1p volume Ω 2) x‖ ^ 2 :=
      integral_congr_ae (.of_forall fun _ ↦ real_inner_self_eq_norm_sq _)
    have hpow_val : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        |W1p.value (u t : W1p volume Ω 2) x| ^ (p x t - 2) *
          W1p.value (u t : W1p volume Ω 2) x * W1p.value (u t : W1p volume Ω 2) x) =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          |W1p.value (u t : W1p volume Ω 2) x| ^ p x t := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
      have hpx : 2 < p x t := by linarith [(hp_bounds x (subset_closure hx) t ht.1).1]
      let v := W1p.value (u t : W1p volume Ω 2) x
      rcases (abs_nonneg v).eq_or_lt with hv0 | hv0
      · have hv_eq : v = 0 := abs_eq_zero.mp hv0.symm
        simp [v, hv_eq, Real.zero_rpow (by linarith : p x t - 2 ≠ 0),
          Real.zero_rpow (by linarith : p x t ≠ 0)]
      · calc |v| ^ (p x t - 2) * v * v
            = |v| ^ (p x t - 2) * |v| ^ (2 : ℝ) := by
                rw [mul_assoc, ← sq, ← sq_abs, Real.rpow_two]
          _ = |v| ^ ((p x t - 2) + 2) := (Real.rpow_add hv0 _ _).symm
          _ = |v| ^ p x t := by ring_nf
    have hcomm1 : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (W1p.value (u_t t : W1p volume Ω 2) x * W1p.value (u t : W1p volume Ω 2) x) / ‖x‖ ^ 2) =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (W1p.value (u t : W1p volume Ω 2) x * W1p.value (u_t t : W1p volume Ω 2) x) / ‖x‖ ^ 2 :=
      integral_congr_ae (.of_forall fun _ ↦ by dsimp only; rw [mul_comm])
    have hcomm2 : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ⟪W1p.gradient (u_t t : W1p volume Ω 2) x, W1p.gradient (u t : W1p volume Ω 2) x⟫_ℝ) =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ⟪W1p.gradient (u t : W1p volume Ω 2) x, W1p.gradient (u_t t : W1p volume Ω 2) x⟫_ℝ :=
      integral_congr_ae (.of_forall fun _ ↦ real_inner_comm _ _)
    rw [hinner_grad, hpow_val, hcomm1, hcomm2] at hw
    calc (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (W1p.value (u t : W1p volume Ω 2) x * W1p.value (u_t t : W1p volume Ω 2) x) / ‖x‖ ^ 2) +
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ⟪W1p.gradient (u t : W1p volume Ω 2) x, W1p.gradient (u_t t : W1p volume Ω 2) x⟫_ℝ)
      _ = ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
            (W1p.value (u t : W1p volume Ω 2) x * W1p.value (u_t t : W1p volume Ω 2) x) / ‖x‖ ^ 2) +
          (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
            ⟪W1p.gradient (u t : W1p volume Ω 2) x, W1p.gradient (u_t t : W1p volume Ω 2) x⟫_ℝ) +
          (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
            ‖W1p.gradient (u t : W1p volume Ω 2) x‖ ^ 2)) -
          (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
            ‖W1p.gradient (u t : W1p volume Ω 2) x‖ ^ 2) := by ring
      _ = (k t * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
            |W1p.value (u t : W1p volume Ω 2) x| ^ p x t) -
          (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
            ‖W1p.gradient (u t : W1p volume Ω 2) x‖ ^ 2) := by rw [hw]
      _ = -((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
            ‖W1p.gradient (u t : W1p volume Ω 2) x‖ ^ 2) -
          k t * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
            |W1p.value (u t : W1p volume Ω 2) x| ^ p x t) := by ring
  have hint_le : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      (1 / p x t) * |W1p.value (u t : W1p volume Ω 2) x| ^ p x t) ≤
      (1 / pMin) * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        |W1p.value (u t : W1p volume Ω 2) x| ^ p x t := by
    have hi := integrable_abs_value_rpow_of_bounds hn (u t) (hp_meas t ht.1)
      (by linarith) hstar_lt fun x hx ↦ hp_bounds x (subset_closure hx) t ht.1
    have hi_mul : Integrable
        (fun x ↦ (1 / pMin) * |W1p.value (u t : W1p volume Ω 2) x| ^ p x t)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
      hi.const_mul (1 / pMin)
    have hf_meas : AEStronglyMeasurable
        (fun x ↦ (1 / p x t) * |W1p.value (u t : W1p volume Ω 2) x| ^ p x t)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
      (measurable_const.div (hp_meas t ht.1)).aestronglyMeasurable.mul hi.aestronglyMeasurable
    calc (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (1 / p x t) * |W1p.value (u t : W1p volume Ω 2) x| ^ p x t)
        ≤ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
            (1 / pMin) * |W1p.value (u t : W1p volume Ω 2) x| ^ p x t := by
          refine integral_mono_ae (hi_mul.mono' hf_meas ?_) hi_mul ?_
          · filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
            have hxb := hp_bounds x (subset_closure hx) t ht.1
            have hpx : 0 < p x t := by linarith [hxb.1]
            rw [Real.norm_of_nonneg
              (mul_nonneg (by positivity) (Real.rpow_nonneg (abs_nonneg _) _))]
            exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by linarith) hxb.1)
              (Real.rpow_nonneg (abs_nonneg _) _)
          · filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
            have hxb := hp_bounds x (subset_closure hx) t ht.1
            exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by linarith) hxb.1)
              (Real.rpow_nonneg (abs_nonneg _) _)
      _ = (1 / pMin) * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
            |W1p.value (u t : W1p volume Ω 2) x| ^ p x t :=
          integral_const_mul (1 / pMin) _
  exact (sub_energy_alg
    (Ip := ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      |W1p.value (u t : W1p volume Ω 2) x| ^ p x t)
    (Iinvp := ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      (1 / p x t) * |W1p.value (u t : W1p volume Ω 2) x| ^ p x t)
    (Igrad := ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ‖W1p.gradient (u t : W1p volume Ω 2) x‖ ^ 2)
    hpMin2 hkt0 hint_le).trans_eq h_eq.symm

/-- Lower bound $L'(t) \ge p^- K(t) = p^- (-E(u(t), t))$ (`\eqref{eq:L-prime-negative}`). -/
theorem normEnergyFunctional_deriv_ge_mul_negModifiedEnergy {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax)
    {k : ℝ → ℝ} {kInf : ℝ} (hk : IsAdmissibleCoeff k kInf)
    {u₀ : W1p0 volume Ω 2} {u u_t : ℝ → W1p0 volume Ω 2} {Tstar : ℝ}
    (hu : IsWeakSolution Ω p k u₀ u u_t Tstar) {t : ℝ} (ht : t ∈ Ico 0 Tstar) :
    pMin * (-modifiedEnergy p k kInf (u t) t) ≤
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (W1p.value (u t : W1p volume Ω 2) x * W1p.value (u_t t : W1p volume Ω 2) x) / ‖x‖ ^ 2) +
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ⟪W1p.gradient (u t : W1p volume Ω 2) x, W1p.gradient (u_t t : W1p volume Ω 2) x⟫_ℝ) := by
  have h1 := normEnergyFunctional_deriv_ge_sub_energy hn hp hk hu ht
  obtain ⟨hpMin2, _, _, hp_bounds, _, _, _, _, _⟩ := hp
  have hkInf0 : 0 ≤ kInf := by
    have := coeff_nonneg_and_le_kInf hk ht.1
    linarith
  have hgrad_nonneg : 0 ≤ ((pMin - 2) / 2) * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ‖W1p.gradient (u t : W1p volume Ω 2) x‖ ^ 2 :=
    mul_nonneg (by linarith) (setIntegral_nonneg Ω.isOpen.measurableSet fun _ _ ↦ sq_nonneg _)
  have hint_nonneg : 0 ≤ kInf * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), 1 / p x t := by
    refine mul_nonneg hkInf0 (setIntegral_nonneg Ω.isOpen.measurableSet fun x hx ↦ ?_)
    have : 2 < p x t := by linarith [(hp_bounds x (subset_closure hx) t ht.1).1]
    positivity
  rw [modifiedEnergy_def]
  nlinarith

private lemma normEnergyFunctional_deriv_abs_le {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (u u_t : W1p0 volume Ω 2) :
    |(∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (W1p.value (u : W1p volume Ω 2) x * W1p.value (u_t : W1p volume Ω 2) x) / ‖x‖ ^ 2) +
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ⟪W1p.gradient (u : W1p volume Ω 2) x, W1p.gradient (u_t : W1p volume Ω 2) x⟫_ℝ)| ≤
      ‖hardyL hn Ω u‖ * ‖hardyL hn Ω u_t‖ +
      ‖W1p.gradient (u : W1p volume Ω 2)‖ * ‖W1p.gradient (u_t : W1p volume Ω 2)‖ := by
  have h_hardy : |(∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      (W1p.value (u : W1p volume Ω 2) x * W1p.value (u_t : W1p volume Ω 2) x) / ‖x‖ ^ 2)| ≤
      ‖hardyL hn Ω u‖ * ‖hardyL hn Ω u_t‖ := by
    have h_inner : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (W1p.value (u : W1p volume Ω 2) x * W1p.value (u_t : W1p volume Ω 2) x) / ‖x‖ ^ 2) =
        ⟪hardyL hn Ω u, hardyL hn Ω u_t⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hardyL_apply_ae hn u, hardyL_apply_ae hn u_t] with x hx1 hx2
      simp only [hx1, hx2, RCLike.inner_apply, conj_trivial]
      ring
    rw [h_inner]
    exact abs_real_inner_le_norm (hardyL hn Ω u) (hardyL hn Ω u_t)
  have h_grad : |(∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ⟪W1p.gradient (u : W1p volume Ω 2) x, W1p.gradient (u_t : W1p volume Ω 2) x⟫_ℝ)| ≤
      ‖W1p.gradient (u : W1p volume Ω 2)‖ * ‖W1p.gradient (u_t : W1p volume Ω 2)‖ := by
    rw [← L2.inner_def]
    exact abs_real_inner_le_norm _ _
  exact (abs_add_le _ _).trans (add_le_add h_hardy h_grad)

private lemma add_sq_le_two_mul_sq_add_mul {x y a b c d : ℝ}
    (hxy : |x + y| ≤ a * c + b * d) :
    (x + y) ^ 2 ≤ 2 * ((1 / 2 : ℝ) * (a ^ 2 + b ^ 2)) * (c ^ 2 + d ^ 2) := by
  have hsq1 : (x + y) ^ 2 ≤ (a * c + b * d) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hxy 2
  nlinarith [sq_nonneg (a * d - b * c)]

lemma normEnergyFunctional_deriv_sq_le {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (u u_t : W1p0 volume Ω 2) :
    ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (W1p.value (u : W1p volume Ω 2) x * W1p.value (u_t : W1p volume Ω 2) x) / ‖x‖ ^ 2) +
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ⟪W1p.gradient (u : W1p volume Ω 2) x, W1p.gradient (u_t : W1p volume Ω 2) x⟫_ℝ)) ^ 2 ≤
      2 * normEnergyFunctional hn u *
        (‖hardyL hn Ω u_t‖ ^ 2 +
          ‖W1p.gradient (u_t : W1p volume Ω 2)‖ ^ 2) := by
  rw [normEnergyFunctional_def]
  exact add_sq_le_two_mul_sq_add_mul (normEnergyFunctional_deriv_abs_le hn u u_t)

lemma continuousOn_normEnergyFunctional_deriv {n : ℕ} (hn : 3 ≤ n)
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
    have hinner : ContinuousOn (fun s ↦ ⟪gradOp Ω (u s), gradOp Ω (u_t s)⟫_ℝ) (Ico 0 Tstar) :=
      ((gradOp Ω).continuous.comp_continuousOn hu_cont).inner
        ((gradOp Ω).continuous.comp_continuousOn hut_cont)
    refine hinner.congr fun s _ ↦ ?_
    dsimp only
    rw [L2.inner_def]
    simp only [gradOp_apply]
  exact h1.add h2

/-- **Theorem 1.3** — Blow-up time upper bound for negative initial
modified energy: if $0 \ne u_0 \in W^{1,2}_0(\Omega)$, $E(u_0, 0) < 0$, and $u$ is a weak solution
on $[0, T^*)$, then $T^*$ is finite and
$$T^* \le \frac{2 L(0)}{p^- (p^- - 2) [-E(u_0, 0)]}
  = \frac{2 L(0)}{p^- (2 - p^-) E(u_0, 0)}.$$ -/
theorem blowup_upper_bound_neg_energy {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax)
    {k : ℝ → ℝ} {kInf : ℝ} (hk : IsAdmissibleCoeff k kInf)
    {u₀ : W1p0 volume Ω 2} {u u_t : ℝ → W1p0 volume Ω 2} {Tstar : ℝ}
    (hu₀ : u₀ ≠ 0)
    (hE0 : modifiedEnergy p k kInf u₀ 0 < 0)
    (hu : IsWeakSolution Ω p k u₀ u u_t Tstar) :
    Tstar ≤ 2 * normEnergyFunctional hn u₀ /
      (pMin * (2 - pMin) * modifiedEnergy p k kInf u₀ 0) := by
  have hpMin2 : 2 < pMin := hp.1
  have hTstar_pos : 0 < Tstar := hu.1
  have hu0_eq : u 0 = u₀ := hu.2.1
  obtain ⟨L, hL_eq⟩ : ∃ L : ℝ → ℝ, ∀ t, L t = normEnergyFunctional hn (u t) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨K, hK_eq⟩ : ∃ K : ℝ → ℝ, ∀ t, K t = -modifiedEnergy p k kInf (u t) t := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨L', hL'_eq⟩ : ∃ L' : ℝ → ℝ, ∀ t, L' t =
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (W1p.value (u t : W1p volume Ω 2) x * W1p.value (u_t t : W1p volume Ω 2) x) / ‖x‖ ^ 2) +
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ⟪W1p.gradient (u t : W1p volume Ω 2) x, W1p.gradient (u_t t : W1p volume Ω 2) x⟫_ℝ) :=
    ⟨_, fun _ ↦ rfl⟩
  have hL_fn : L = fun t ↦ normEnergyFunctional hn (u t) := funext hL_eq
  have hK_fn : K = fun t ↦ -modifiedEnergy p k kInf (u t) t := funext hK_eq
  have hL'_fn : L' = fun t ↦
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (W1p.value (u t : W1p volume Ω 2) x * W1p.value (u_t t : W1p volume Ω 2) x) / ‖x‖ ^ 2) +
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ⟪W1p.gradient (u t : W1p volume Ω 2) x, W1p.gradient (u_t t : W1p volume Ω 2) x⟫_ℝ) :=
    funext hL'_eq
  have hL0_pos : 0 < L 0 := by
    rw [hL_eq, hu0_eq]; exact normEnergyFunctional_pos_of_ne_zero hn hΩ hu₀
  have hK0_pos : 0 < K 0 := by rw [hK_eq, hu0_eq]; linarith
  have hK_mono : MonotoneOn K (Ico 0 Tstar) := by
    rw [hK_fn]; exact negModifiedEnergy_mono hn hΩ hp hk hu
  have hK_ge : ∀ t ∈ Ico 0 Tstar, K 0 ≤ K t := fun t ht ↦
    hK_mono ⟨le_rfl, hTstar_pos⟩ ht ht.1
  have hL_deriv : ∀ t ∈ Ioo 0 Tstar, HasDerivAt L (L' t) t := by
    intro t ht; rw [hL_fn, hL'_eq]
    exact normEnergyFunctional_hasDerivAt_inner hn u u_t (hu.2.2.1 t ⟨ht.1.le, ht.2⟩)
  have hL'_cont : ContinuousOn L' (Ico 0 Tstar) := by
    rw [hL'_fn]; exact continuousOn_normEnergyFunctional_deriv hn hu.2.2.1 hu.2.2.2.1
  have hL'_ge : ∀ t ∈ Ico 0 Tstar, pMin * K t ≤ L' t := by
    intro t ht; rw [hK_eq, hL'_eq]
    exact normEnergyFunctional_deriv_ge_mul_negModifiedEnergy hn hp hk hu ht
  have hL_cont : ContinuousOn L (Ico 0 Tstar) := by
    rw [hL_fn]; exact fun t ht ↦
      (normEnergyFunctional_hasDerivAt_inner hn u u_t
        (hu.2.2.1 t ht)).continuousAt.continuousWithinAt
  have hL_mono : MonotoneOn L (Ico 0 Tstar) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 Tstar) hL_cont
      (fun t ht ↦ by
        rw [interior_Ico] at ht
        exact (hL_deriv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ ?_)
    rw [interior_Ico] at ht
    rw [(hL_deriv t ht).deriv]
    have hKt_pos : 0 < K t := hK0_pos.trans_le (hK_ge t ⟨ht.1.le, ht.2⟩)
    nlinarith [hL'_ge t ⟨ht.1.le, ht.2⟩]
  have hL_ge : ∀ t ∈ Ico 0 Tstar, L 0 ≤ L t := fun t ht ↦
    hL_mono ⟨le_rfl, hTstar_pos⟩ ht ht.1
  obtain ⟨K', hK'_deriv_raw, hK'_cont, hK'_ge⟩ := negModifiedEnergy_hasDerivAt_ge hn hΩ hp hk hu
  have hK'_deriv : ∀ t ∈ Ioo 0 Tstar, HasDerivAt K (K' t) t := by
    intro t ht; rw [hK_fn]; exact hK'_deriv_raw t ht
  have h_bound_tau : ∀ τ ∈ Ioo 0 Tstar,
      τ ≤ 2 * L 0 / (pMin * (2 - pMin) * (-K 0)) := by
    intro τ hτ
    have hsub : Icc 0 τ ⊆ Ico 0 Tstar := fun t ht ↦ ⟨ht.1, ht.2.trans_lt hτ.2⟩
    have hLt_pos : ∀ t ∈ Icc 0 τ, 0 < L t := fun t ht ↦ hL0_pos.trans_le (hL_ge t (hsub ht))
    let α : ℝ := -pMin / 2
    let φ : ℝ → ℝ := fun t ↦ K t * (L t) ^ α
    let φ' : ℝ → ℝ := fun t ↦ (L t) ^ (α - 1) * (K' t * L t - (pMin / 2) * K t * L' t)
    have hφ_deriv : ∀ t ∈ Ioo 0 τ, HasDerivAt φ (φ' t) t := by
      intro t ht
      have ht_sub := hsub (Ioo_subset_Icc_self ht)
      have hLt := hLt_pos t (Ioo_subset_Icc_self ht)
      have hd1 := hK'_deriv t ⟨ht.1, ht.2.trans hτ.2⟩
      have hd2 := ((Real.hasStrictDerivAt_rpow_const_of_ne hLt.ne' α).hasDerivAt.comp t
        (hL_deriv t ⟨ht.1, ht.2.trans hτ.2⟩))
      refine (hd1.mul hd2).congr_deriv ?_
      dsimp [Function.comp_def, φ', α]
      have hsplit : (L t) ^ (-pMin / 2) = (L t) ^ (-pMin / 2 - 1) * L t := by
        conv_lhs => rw [show -pMin / 2 = (-pMin / 2 - 1) + 1 by ring,
          Real.rpow_add hLt, Real.rpow_one]
      rw [hsplit]
      ring
    have hφ_cont : ContinuousOn φ (Icc 0 τ) := by
      have hK_cont : ContinuousOn K (Icc 0 τ) := by
        rw [hK_fn]
        exact fun t ht ↦ ((negModifiedEnergy_hasDerivWithinAt_ge hn hΩ hp hk hu).choose_spec.1 t
          (hsub ht)).continuousWithinAt.mono Icc_subset_Ici_self
      exact hK_cont.mul ((hL_cont.mono hsub).rpow_const fun t ht ↦ Or.inl (hLt_pos t ht).ne')
    have hφ'_cont : ContinuousOn φ' (Icc 0 τ) := by
      have hK_cont' : ContinuousOn K (Ico 0 Tstar) := by
        rw [hK_fn]
        exact fun t ht ↦ ((negModifiedEnergy_hasDerivWithinAt_ge hn hΩ hp hk hu).choose_spec.1 t
          ht).continuousWithinAt.mono Ico_subset_Ici_self
      refine ((hL_cont.mono hsub).rpow_const fun t ht ↦ Or.inl (hLt_pos t ht).ne').mul ?_
      exact ((hK'_cont.mono hsub).mul (hL_cont.mono hsub)).sub
        (((continuousOn_const (c := pMin / 2)).mul (hK_cont'.mono hsub)).mul (hL'_cont.mono hsub))
    have hφ_ge : ∀ t ∈ Icc 0 τ, φ 0 ≤ φ t := by
      have hφ_mono : MonotoneOn φ (Icc 0 τ) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 τ) hφ_cont
          (fun t ht ↦ by
            rw [interior_Icc] at ht
            exact (hφ_deriv t ht).differentiableAt.differentiableWithinAt)
          (fun t ht ↦ ?_)
        rw [interior_Icc] at ht
        rw [(hφ_deriv t ht).deriv]
        have ht_sub := hsub (Ioo_subset_Icc_self ht)
        have hLt := hLt_pos t (Ioo_subset_Icc_self ht)
        have hKt := hK0_pos.trans_le (hK_ge t ht_sub)
        have hL't := hL'_ge t ht_sub
        have hsq_raw := (normEnergyFunctional_deriv_sq_le hn (u t) (u_t t)).trans
          (mul_le_mul_of_nonneg_left (hK'_ge t ht_sub)
            (mul_nonneg zero_le_two (normEnergyFunctional_nonneg hn (u t))))
        rw [← hL'_eq t, ← hL_eq t] at hsq_raw
        dsimp [φ']
        refine mul_nonneg (Real.rpow_nonneg hLt.le _) ?_
        have hL't_nn : 0 ≤ L' t := by nlinarith
        have hprod : pMin * K t * L' t ≤ L' t ^ 2 := by nlinarith
        linarith
      exact fun t ht ↦ hφ_mono ⟨le_rfl, hτ.1.le⟩ ht ht.1
    let ξ₀ : ℝ := φ 0
    have hξ₀_pos : 0 < ξ₀ := mul_pos hK0_pos (Real.rpow_pos_of_pos hL0_pos _)
    let β : ℝ := (2 - pMin) / 2
    let ψ : ℝ → ℝ := fun t ↦ (2 / (pMin * (2 - pMin))) * (L t) ^ β
    let ψ' : ℝ → ℝ := fun t ↦ (1 / pMin) * L' t * (L t) ^ α
    have hψ_deriv : ∀ t ∈ Ioo 0 τ, HasDerivAt ψ (ψ' t) t := by
      intro t ht
      have hLt := hLt_pos t (Ioo_subset_Icc_self ht)
      have hd := ((Real.hasStrictDerivAt_rpow_const_of_ne hLt.ne' β).hasDerivAt.comp t
        (hL_deriv t ⟨ht.1, ht.2.trans hτ.2⟩)).const_mul (2 / (pMin * (2 - pMin)))
      refine hd.congr_deriv ?_
      dsimp [Function.comp_def, ψ', β, α]
      have hβ1 : (2 - pMin) / 2 - 1 = -pMin / 2 := by ring
      rw [hβ1]
      have hpMin0 : pMin ≠ 0 := by linarith
      have h2p0 : 2 - pMin ≠ 0 := by linarith
      field_simp
    have hψ_cont : ContinuousOn ψ (Icc 0 τ) :=
      continuousOn_const.mul ((hL_cont.mono hsub).rpow_const fun t ht ↦ Or.inl (hLt_pos t ht).ne')
    have hψ'_cont : ContinuousOn ψ' (Icc 0 τ) :=
      (continuousOn_const.mul (hL'_cont.mono hsub)).mul
        ((hL_cont.mono hsub).rpow_const fun t ht ↦ Or.inl (hLt_pos t ht).ne')
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ.1.le hψ_cont hψ_deriv
      (hψ'_cont.intervalIntegrable_of_Icc hτ.1.le)
    have h_int_ge : ξ₀ * τ ≤ ∫ t in (0 : ℝ)..τ, ψ' t := by
      have h1 := intervalIntegral.integral_mono_on (μ := volume) hτ.1.le
        ((continuous_const : Continuous fun _ : ℝ ↦ ξ₀).intervalIntegrable 0 τ)
        (hψ'_cont.intervalIntegrable_of_Icc hτ.1.le) fun t ht ↦ ?_
      · simpa [mul_comm] using h1
      · have hLt := hLt_pos t ht
        have hL't := hL'_ge t (hsub ht)
        have hφt := hφ_ge t ht
        dsimp [ψ', φ, ξ₀] at *
        have h1' : K t * (L t) ^ α ≤ (1 / pMin) * L' t * (L t) ^ α := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hLt.le _)
          rw [one_div_mul_eq_div, le_div_iff₀ (by linarith)]
          linarith
        exact hφt.trans h1'
    have h_diff_ge : ξ₀ * τ ≤ ψ τ - ψ 0 := by linarith
    have hneg_coeff : pMin * (2 - pMin) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
    have hmul_le := mul_le_mul_of_nonpos_left h_diff_ge hneg_coeff.le
    have h_cancel : pMin * (2 - pMin) * (ψ τ - ψ 0) =
        2 * (L τ) ^ β - 2 * (L 0) ^ β := by
      dsimp [ψ]
      have hpMin0 : pMin ≠ 0 := by linarith
      have h2p0 : 2 - pMin ≠ 0 := by linarith
      field_simp
    rw [h_cancel] at hmul_le
    have hLτ_pos : 0 < 2 * (L τ) ^ β :=
      mul_pos zero_lt_two (Real.rpow_pos_of_pos (hLt_pos τ ⟨hτ.1.le, le_rfl⟩) _)
    have h_lin : -2 * (L 0) ^ β ≤ pMin * (2 - pMin) * ξ₀ * τ := by linarith
    have hden_pos : 0 < pMin * (2 - pMin) * (-K 0) :=
      mul_pos_of_neg_of_neg hneg_coeff (by linarith)
    have h_id : -pMin * (2 - pMin) * ξ₀ =
        pMin * (2 - pMin) * (-K 0) * (L 0) ^ α := by
      dsimp [ξ₀, φ]; ring
    have h_pow_split : (L 0) ^ β = (L 0) ^ α * L 0 := by
      dsimp [β, α]
      conv_lhs => rw [show (2 - pMin) / 2 = -pMin / 2 + 1 by ring,
        Real.rpow_add hL0_pos, Real.rpow_one]
    rw [le_div_iff₀ hden_pos]
    have hL0α_pos : 0 < (L 0) ^ α := Real.rpow_pos_of_pos hL0_pos _
    have h_step : τ * (pMin * (2 - pMin) * (-K 0) * (L 0) ^ α) ≤
        2 * L 0 * (L 0) ^ α := by
      calc τ * (pMin * (2 - pMin) * (-K 0) * (L 0) ^ α)
          = -(pMin * (2 - pMin) * ξ₀ * τ) := by rw [← h_id]; ring
        _ ≤ 2 * (L 0) ^ β := by linarith
        _ = 2 * L 0 * (L 0) ^ α := by rw [h_pow_split]; ring
    exact le_of_mul_le_mul_right (by linarith) hL0α_pos
  have h_goal_eq : 2 * normEnergyFunctional hn u₀ /
      (pMin * (2 - pMin) * modifiedEnergy p k kInf u₀ 0) =
      2 * L 0 / (pMin * (2 - pMin) * (-K 0)) := by
    rw [hL_eq, hK_eq, hu0_eq]; ring
  rw [h_goal_eq]
  by_contra hgt
  push Not at hgt
  let B : ℝ := 2 * L 0 / (pMin * (2 - pMin) * (-K 0))
  have hB_pos : 0 < B := div_pos (by positivity)
    (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by linarith) (by linarith)) (by linarith))
  let τ : ℝ := (B + Tstar) / 2
  have hτ_mem : τ ∈ Ioo 0 Tstar := ⟨by dsimp [τ]; linarith, by dsimp [τ]; linarith⟩
  have := h_bound_tau τ hτ_mem
  dsimp [τ] at this
  linarith

/-- **Theorem 1.3** in explicit norm-squared form: if
$0 \ne u_0 \in W^{1,2}_0(\Omega)$, $E(u_0, 0) < 0$, and $u$ is a weak solution on $[0, T^*)$, then
$$T^* \le \frac{\|u_0/|x|\|_{L^2(\Omega)}^2 + \|\nabla u_0\|_{L^2(\Omega)}^2}
  {p^- (p^- - 2) [-E(u_0, 0)]}.$$ -/
theorem blowup_upper_bound_neg_energy_eq_norm_sq {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax)
    {k : ℝ → ℝ} {kInf : ℝ} (hk : IsAdmissibleCoeff k kInf)
    {u₀ : W1p0 volume Ω 2} {u u_t : ℝ → W1p0 volume Ω 2} {Tstar : ℝ}
    (hu₀ : u₀ ≠ 0)
    (hE0 : modifiedEnergy p k kInf u₀ 0 < 0)
    (hu : IsWeakSolution Ω p k u₀ u u_t Tstar) :
    Tstar ≤
      (‖hardyL hn Ω u₀‖ ^ 2 + ‖W1p.gradient (u₀ : W1p volume Ω 2)‖ ^ 2) /
        (pMin * (pMin - 2) * (-modifiedEnergy p k kInf u₀ 0)) := by
  refine (blowup_upper_bound_neg_energy hn hΩ hp hk hu₀ hE0 hu).trans_eq ?_
  rw [normEnergyFunctional_def]
  ring

end Papers.arxiv_2506_04498
