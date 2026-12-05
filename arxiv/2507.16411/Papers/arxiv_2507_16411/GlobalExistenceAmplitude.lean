module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zineb Sabbagh, Ahmad Z. Fino, Mokhtar
   Kirane, "The Fujita exponent for a heat equation with mixed local and nonlocal nonlinearities
   on the Heisenberg group", arXiv:2507.16411, https://arxiv.org/abs/2507.16411. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2507_16411/README.md.
-/

public import Papers.arxiv_2507_16411.GlobalExistenceBootstrap

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Uniform $L^\infty$ Bound and Balanced Global Small-Data Amplitude Control

Establishes uniform-in-time $L^\infty$ small-amplitude bounds $\sup_{t \ge 0} \|u(t)\|_{C_0} \le 1$
on the balanced line $p_2 = \tilde{p}_2(\gamma, p_1)$ when both $\|u_0\|_{L^\infty}$ and
$\|u_0\|_{L^{q_{\mathrm{sc}}}}$ are sufficiently small (`arXiv:2507.16411`, Section 3
`\eqref{vn1}`–`\eqref{vn2}` and Theorem 1.3 `\label{global1}`).

## Main declarations

* `Papers.arxiv_2507_16411.integral_Ioo_mid_sub_rpow_mul_rpow`: uniform time-kernel bound on
  $(t/2, t - 1/2)$ for $t \ge 4$, $a, b > 0$, and $a + b > 1$.
* `Papers.arxiv_2507_16411.global_existence_balanced_bounded_general`: balanced-line global
  existence with uniform $C_0$-amplitude bound $\forall t \ge 0, \|u(t)\|_{C_0} \le 1$ under small
  $\|u_0\|_{C_0}$ and $\|u_0\|_{L^{q_{\mathrm{sc}}}}$.

## Source correspondence

Source file: `FK22072025.tex` (`arXiv:2507.16411`):
* Section 3 (`\eqref{vn1}`–`\eqref{vn2}`, lines 584–613), Theorem 1.3 (`\label{global1}`,
  lines 217–222), and Remark 1.1(a), (c) (lines 225, 228).

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal ZeroAtInfty

namespace Papers.arxiv_2507_16411

open HeisenbergGroupN HeisenbergMixedHeat

/-! ### 1. Uniform Time-Kernel Integral Bounds and $C_0$–$L^p$ Compatibility Helpers -/

section AmplitudeHelpers

variable {n : ℕ}

private instance instSigmaFiniteAmp (n : ℕ) :
    SigmaFinite (volume : Measure (HeisenbergGroupN n)) :=
  haarMeasure_eq_volume (n := n) ▸ inferInstance

/-- Uniform bound on $\int_{t/2}^{t - 1/2} (t - s)^{-a} s^{-b}\,ds$ for $t \ge 4$ when
$a, b > 0$ and $a + b > 1$. -/
theorem integral_Ioo_mid_sub_rpow_mul_rpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : 1 < a + b) :
    ∃ C > 0, ∀ {t : ℝ}, 4 ≤ t →
      IntegrableOn (fun s : ℝ ↦ (t - s) ^ (-a) * s ^ (-b)) (Ioo (t / 2) (t - 1 / 2)) ∧
      ∫ s in Ioo (t / 2) (t - 1 / 2), (t - s) ^ (-a) * s ^ (-b) ≤ C := by
  let C : ℝ :=
    if a < 1 then 1 / (1 - a)
    else if a = 1 then 2 ^ b / (b / 2)
    else 2 ^ (a - 1) / (a - 1)
  have hC_pos : 0 < C := by
    dsimp [C]; split_ifs with h1 h2
    · exact div_pos one_pos (sub_pos.mpr h1)
    · positivity
    · have : 1 < a := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
      exact div_pos (by positivity) (sub_pos.mpr this)
  refine ⟨C, hC_pos, fun {t} ht ↦ ?_⟩
  have ht_pos : 0 < t := by linarith
  have h_mid_lt : t / 2 < t - 1 / 2 := by linarith
  have hcont : ContinuousOn (fun s : ℝ ↦ (t - s) ^ (-a) * s ^ (-b)) (Icc (t / 2) (t - 1 / 2)) :=
    ((continuous_const.sub continuous_id).continuousOn.rpow_const fun s hs ↦
      Or.inl (by linarith [hs.2] : t - s ≠ 0)).mul
      (continuous_id.continuousOn.rpow_const fun s hs ↦ Or.inl (by linarith [hs.1] : s ≠ 0))
  have hint : IntegrableOn (fun s : ℝ ↦ (t - s) ^ (-a) * s ^ (-b))
      (Ioo (t / 2) (t - 1 / 2)) :=
    hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hmaj_int : IntegrableOn (fun s : ℝ ↦ (t - s) ^ (-a) * (t / 2) ^ (-b))
      (Ioo (t / 2) (t - 1 / 2)) :=
    ((continuous_const.sub continuous_id).continuousOn.rpow_const (fun s hs ↦
      Or.inl (by linarith [hs.2] : t - s ≠ 0))).mul_const _ |>.integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
  have hstep1 : ∫ s in Ioo (t / 2) (t - 1 / 2), (t - s) ^ (-a) * s ^ (-b) ≤
      (t / 2) ^ (-b) * ∫ s in (t / 2)..(t - 1 / 2), (t - s) ^ (-a) := by
    calc ∫ s in Ioo (t / 2) (t - 1 / 2), (t - s) ^ (-a) * s ^ (-b)
        ≤ ∫ s in Ioo (t / 2) (t - 1 / 2), (t - s) ^ (-a) * (t / 2) ^ (-b) :=
          setIntegral_mono_on hint hmaj_int measurableSet_Ioo fun s hs ↦
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos (by positivity) hs.1.le (by linarith))
              (Real.rpow_nonneg (by linarith [hs.2] : 0 ≤ t - s) _)
      _ = (t / 2) ^ (-b) * ∫ s in (t / 2)..(t - 1 / 2), (t - s) ^ (-a) := by
          rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h_mid_lt.le,
            intervalIntegral.integral_congr (fun _ _ ↦ mul_comm _ _),
            intervalIntegral.integral_const_mul]
  have hcomp : ∫ s in (t / 2)..(t - 1 / 2), (t - s) ^ (-a) =
      ∫ x in (1 / 2 : ℝ)..(t / 2), x ^ (-a) := by
    have h := intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x ^ (-a)) t
      (a := t / 2) (b := t - 1 / 2)
    simpa [show t - (t - 1 / 2) = 1 / 2 by ring, show t - t / 2 = t / 2 by ring] using h
  rw [hcomp] at hstep1
  have ht2_ge1 : 1 ≤ t / 2 := by linarith
  have h12_lt : (1 / 2 : ℝ) < t / 2 := by linarith
  refine ⟨hint, hstep1.trans ?_⟩
  dsimp [C]; split_ifs with h1 h2
  · have h_rpow : ∫ x in (1 / 2 : ℝ)..(t / 2), x ^ (-a) ≤ (t / 2) ^ (1 - a) / (1 - a) := by
      rw [integral_rpow (Or.inl (by linarith : -1 < -a)), show -a + 1 = 1 - a by ring]
      exact div_le_div_of_nonneg_right
        (sub_le_self _ (Real.rpow_nonneg (by norm_num) _)) (sub_pos.mpr h1).le
    have h_pow_le : (t / 2) ^ (-b) * (t / 2) ^ (1 - a) ≤ 1 := by
      rw [← Real.rpow_add (by positivity)]
      exact Real.rpow_le_one_of_one_le_of_nonpos ht2_ge1 (by linarith)
    calc (t / 2) ^ (-b) * ∫ x in (1 / 2 : ℝ)..(t / 2), x ^ (-a)
        ≤ (t / 2) ^ (-b) * ((t / 2) ^ (1 - a) / (1 - a)) :=
          mul_le_mul_of_nonneg_left h_rpow (Real.rpow_nonneg (by positivity) _)
      _ = ((t / 2) ^ (-b) * (t / 2) ^ (1 - a)) / (1 - a) := by ring
      _ ≤ 1 / (1 - a) := div_le_div_of_nonneg_right h_pow_le (sub_pos.mpr h1).le
  · subst h2
    have h_inv : ∫ x in (1 / 2 : ℝ)..(t / 2), x ^ (-1 : ℝ) = Real.log t := by
      simp_rw [Real.rpow_neg_one]
      rw [integral_inv_of_pos (by norm_num) (by positivity)]
      congr 1; ring
    have h_log : Real.log t ≤ t ^ (b / 2) / (b / 2) :=
      Real.log_le_rpow_div ht_pos.le (half_pos hb)
    have ht2_neg : (t / 2) ^ (-b) = 2 ^ b * t ^ (-b) := by
      have h2inv : (2⁻¹ : ℝ) ^ (-b) = 2 ^ b := by
        rw [Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
      rw [div_eq_mul_inv, Real.mul_rpow ht_pos.le (by positivity), h2inv, mul_comm]
    have ht_pow_le : t ^ (-b) * t ^ (b / 2) ≤ 1 := by
      rw [← Real.rpow_add ht_pos]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    calc (t / 2) ^ (-b) * ∫ x in (1 / 2 : ℝ)..(t / 2), x ^ (-1 : ℝ)
        = (2 ^ b * t ^ (-b)) * Real.log t := by rw [h_inv, ht2_neg]
      _ ≤ (2 ^ b * t ^ (-b)) * (t ^ (b / 2) / (b / 2)) :=
          mul_le_mul_of_nonneg_left h_log (by positivity)
      _ = (2 ^ b / (b / 2)) * (t ^ (-b) * t ^ (b / 2)) := by ring
      _ ≤ 2 ^ b / (b / 2) := mul_le_of_le_one_right (by positivity) ht_pow_le
  · have ha1 : 1 < a := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
    have h_rpow : ∫ x in (1 / 2 : ℝ)..(t / 2), x ^ (-a) ≤ 2 ^ (a - 1) / (a - 1) := by
      rw [integral_rpow (Or.inr ⟨by linarith,
          fun h0 ↦ by rw [uIcc_of_le h12_lt.le] at h0; linarith [h0.1]⟩),
        show -a + 1 = 1 - a by ring]
      have hnonneg : 0 ≤ (t / 2) ^ (1 - a) := Real.rpow_nonneg (by positivity) _
      have heq12 : (1 / 2 : ℝ) ^ (1 - a) = 2 ^ (a - 1) := by
        rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]; ring_nf
      have hdiv : ((t / 2) ^ (1 - a) - (1 / 2) ^ (1 - a)) / (1 - a) =
          ((1 / 2) ^ (1 - a) - (t / 2) ^ (1 - a)) / (a - 1) := by
        have hne : a - 1 ≠ 0 := (sub_pos.mpr ha1).ne'
        have hne' : 1 - a ≠ 0 := (sub_neg.mpr ha1).ne
        field_simp; ring
      rw [hdiv, heq12]
      exact div_le_div_of_nonneg_right (by linarith) (sub_pos.mpr ha1).le
    have ht2_le1 : (t / 2) ^ (-b) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos ht2_ge1 (by linarith)
    calc (t / 2) ^ (-b) * ∫ x in (1 / 2 : ℝ)..(t / 2), x ^ (-a)
        ≤ 1 * (2 ^ (a - 1) / (a - 1)) :=
          mul_le_mul ht2_le1 h_rpow
            (intervalIntegral.integral_nonneg h12_lt.le fun x hx ↦
              Real.rpow_nonneg (by linarith [hx.1] : 0 ≤ x) _) zero_le_one
      _ = 2 ^ (a - 1) / (a - 1) := one_mul _

private lemma integral_Ioo_head_rpow_le {a b : ℝ} (ha : 0 ≤ a) (hb : b < 1)
    (hab : 1 ≤ a + b) {t : ℝ} (ht : 2 ≤ t) :
    IntegrableOn (fun s : ℝ ↦ (t - s) ^ (-a) * s ^ (-b)) (Ioo 0 (t / 2)) ∧
    ∫ s in Ioo 0 (t / 2), (t - s) ^ (-a) * s ^ (-b) ≤ 1 / (1 - b) := by
  have ht2_pos : 0 < t / 2 := by linarith
  have ht2_ge1 : 1 ≤ t / 2 := by linarith
  have h1b : 0 < 1 - b := sub_pos.mpr hb
  have hker : ContinuousOn (fun s : ℝ ↦ (t - s) ^ (-a)) (Ioo 0 (t / 2)) :=
    (continuous_const.sub continuous_id).continuousOn.rpow_const fun s hs ↦
      Or.inl (by linarith [hs.2] : t - s ≠ 0)
  have h_s : IntegrableOn (fun s : ℝ ↦ s ^ (-b)) (Ioo 0 (t / 2)) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le ht2_pos.le]
    exact intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -b)
  have hint : IntegrableOn (fun s : ℝ ↦ (t - s) ^ (-a) * s ^ (-b)) (Ioo 0 (t / 2)) :=
    (h_s.const_mul ((t / 2) ^ (-a))).mono'
      ((hker.aestronglyMeasurable measurableSet_Ioo).mul h_s.aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ by
        have hts : t / 2 ≤ t - s := by linarith [hs.2]
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith [hs.2] : 0 ≤ t - s) _)
          (Real.rpow_nonneg hs.1.le _))]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos ht2_pos hts (neg_nonpos.mpr ha))
          (Real.rpow_nonneg hs.1.le _))
  refine ⟨hint, ?_⟩
  have hcalc_s : ∫ s in Ioo 0 (t / 2), s ^ (-b) = (t / 2) ^ (1 - b) / (1 - b) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht2_pos.le,
      integral_rpow (Or.inl (by linarith : -1 < -b)),
      show -b + 1 = 1 - b by ring, Real.zero_rpow h1b.ne', sub_zero]
  have hpow : (t / 2) ^ (-a) * (t / 2) ^ (1 - b) ≤ 1 := by
    rw [← Real.rpow_add ht2_pos]
    exact Real.rpow_le_one_of_one_le_of_nonpos ht2_ge1 (by linarith)
  calc ∫ s in Ioo 0 (t / 2), (t - s) ^ (-a) * s ^ (-b)
      ≤ ∫ s in Ioo 0 (t / 2), (t / 2) ^ (-a) * s ^ (-b) :=
        setIntegral_mono_on hint (h_s.const_mul _) measurableSet_Ioo fun s hs ↦
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_nonpos ht2_pos (by linarith [hs.2]) (neg_nonpos.mpr ha))
            (Real.rpow_nonneg hs.1.le _)
    _ = (t / 2) ^ (-a) * ((t / 2) ^ (1 - b) / (1 - b)) := by
        rw [integral_const_mul, hcalc_s]
    _ = ((t / 2) ^ (-a) * (t / 2) ^ (1 - b)) / (1 - b) := by ring
    _ ≤ 1 / (1 - b) := div_le_div_of_nonneg_right hpow h1b.le

private lemma integral_Ioo_tail_sub_rpow_le {a t : ℝ} (ha : a < 1) (_ht : 1 ≤ t) :
    IntegrableOn (fun s : ℝ ↦ (t - s) ^ (-a)) (Ioo (t - 1 / 2) t) ∧
    ∫ s in Ioo (t - 1 / 2) t, (t - s) ^ (-a) = (1 / 2) ^ (1 - a) / (1 - a) := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha
  have h_eq : IntegrableOn (fun s : ℝ ↦ (t - s) ^ (-a)) (Ioo (t - 1 / 2) t) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith : t - 1 / 2 ≤ t)]
    have h0 := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1 / 2)
      (by linarith : -1 < -a)).comp_sub_left t
    simpa [show t - (1 / 2 : ℝ) = t - 1 / 2 by ring, sub_zero] using h0.symm
  refine ⟨h_eq, ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith : t - 1 / 2 ≤ t),
    intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x ^ (-a)) t, sub_self,
    show t - (t - 1 / 2) = 1 / 2 by ring,
    integral_rpow (Or.inl (by linarith : -1 < -a)),
    show -a + 1 = 1 - a by ring, Real.zero_rpow h1a.ne', sub_zero]

private lemma norm_intervalIntegral_split3_le {H : ℝ → C₀H n} {t : ℝ} (ht : 4 ≤ t)
    (hH : ContinuousOn H (Icc 0 t))
    {B₁ B₂ B₃ : ℝ → ℝ}
    (hB₁ : IntegrableOn B₁ (Ioo 0 (t / 2)))
    (hB₂ : IntegrableOn B₂ (Ioo (t / 2) (t - 1 / 2)))
    (hB₃ : IntegrableOn B₃ (Ioo (t - 1 / 2) t))
    (hb₁ : ∀ s ∈ Ioo 0 (t / 2), ‖H s‖ ≤ B₁ s)
    (hb₂ : ∀ s ∈ Ioo (t / 2) (t - 1 / 2), ‖H s‖ ≤ B₂ s)
    (hb₃ : ∀ s ∈ Ioo (t - 1 / 2) t, ‖H s‖ ≤ B₃ s) :
    ‖∫ s in (0 : ℝ)..t, H s‖ ≤
      (∫ s in Ioo 0 (t / 2), B₁ s) + (∫ s in Ioo (t / 2) (t - 1 / 2), B₂ s) +
        (∫ s in Ioo (t - 1 / 2) t, B₃ s) := by
  have ht2 : 0 ≤ t / 2 := by linarith
  have ht2_lt : t / 2 ≤ t - 1 / 2 := by linarith
  have ht12_lt : t - 1 / 2 ≤ t := by linarith
  have hint_all : IntervalIntegrable H volume 0 t := by
    refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le (by linarith)]; exact hH
  have hi1 : IntervalIntegrable H volume 0 (t / 2) :=
    hint_all.mono_set (by
      rw [uIcc_of_le ht2, uIcc_of_le (by linarith)]; exact Icc_subset_Icc_right (by linarith))
  have hi23 : IntervalIntegrable H volume (t / 2) t :=
    hint_all.mono_set (by
      rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]; exact Icc_subset_Icc_left ht2)
  have hi2 : IntervalIntegrable H volume (t / 2) (t - 1 / 2) :=
    hi23.mono_set (by
      rw [uIcc_of_le ht2_lt, uIcc_of_le (by linarith)]; exact Icc_subset_Icc_right ht12_lt)
  have hi3 : IntervalIntegrable H volume (t - 1 / 2) t :=
    hi23.mono_set (by
      rw [uIcc_of_le ht12_lt, uIcc_of_le (by linarith)]; exact Icc_subset_Icc_left ht2_lt)
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi23,
    ← intervalIntegral.integral_add_adjacent_intervals hi2 hi3]
  have hbound : ∀ {a b : ℝ} {B : ℝ → ℝ}, a ≤ b →
      IntervalIntegrable H volume a b → IntegrableOn B (Ioo a b) →
      (∀ s ∈ Ioo a b, ‖H s‖ ≤ B s) → ‖∫ s in a..b, H s‖ ≤ ∫ s in Ioo a b, B s := by
    intro a b B hab hHa hB hbB
    rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
    exact norm_integral_le_of_norm_le hB (ae_restrict_of_forall_mem measurableSet_Ioo hbB)
  have h1 := hbound ht2 hi1 hB₁ hb₁
  have h2 := hbound ht2_lt hi2 hB₂ hb₂
  have h3 := hbound ht12_lt hi3 hB₃ hb₃
  calc ‖(∫ s in (0 : ℝ)..(t / 2), H s) +
          ((∫ s in (t / 2)..(t - 1 / 2), H s) + ∫ s in (t - 1 / 2)..t, H s)‖
      ≤ ‖∫ s in (0 : ℝ)..(t / 2), H s‖ +
          (‖∫ s in (t / 2)..(t - 1 / 2), H s‖ + ‖∫ s in (t - 1 / 2)..t, H s‖) :=
        (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ ≤ _ := by linarith

private lemma c0_integrableOn_of_fin_amp {A : Set (HeisenbergGroupN n)} (hA : MeasurableSet A)
    (hA_fin : volume A < ⊤) (ψ : C₀H n) :
    IntegrableOn (ψ : HeisenbergGroupN n → ℝ) A volume := by
  have : IsFiniteMeasure (volume.restrict A) := ⟨by simpa using hA_fin⟩
  exact (integrableOn_const (hs := hA_fin.ne) (C := ‖ψ‖)).mono'
    ψ.continuous.aestronglyMeasurable (ae_restrict_of_forall_mem hA fun η _ ↦ by
      rw [Real.norm_eq_abs]; exact abs_zeroAtInfty_le_norm ψ η)

private noncomputable def c0SetIntegralCLMAmp (A : Set (HeisenbergGroupN n)) (hA : MeasurableSet A)
    (hA_fin : volume A < ⊤) : C₀H n →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦ ∫ η in A, ψ η
      map_add' := fun ψ₁ ψ₂ ↦
        integral_add (c0_integrableOn_of_fin_amp hA hA_fin ψ₁)
          (c0_integrableOn_of_fin_amp hA hA_fin ψ₂)
      map_smul' := fun c ψ ↦ by simpa using integral_smul c (ψ : HeisenbergGroupN n → ℝ) }
    (volume A).toReal fun ψ ↦ by
      have : IsFiniteMeasure (volume.restrict A) := ⟨by simpa using hA_fin⟩
      rw [Real.norm_eq_abs]
      exact (norm_integral_le_of_norm_le (integrableOn_const (hs := hA_fin.ne))
        (ae_restrict_of_forall_mem hA fun η _ ↦
          (Real.norm_eq_abs _).trans_le (abs_zeroAtInfty_le_norm ψ η))).trans_eq
        (by simp [Measure.real])

private lemma lp_setIntegral_clm_amp (A : Set (HeisenbergGroupN n)) (hA : MeasurableSet A)
    (hA_fin : volume A < ⊤) {r : ℝ} (hr : 1 ≤ r) [Fact (1 ≤ ENNReal.ofReal r)] :
    ∃ Γ : LpH n r →L[ℝ] ℝ, ∀ φ, Γ φ = ∫ η in A, φ η := by
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hp1 : 1 ≤ ENNReal.ofReal r := by simpa using ENNReal.ofReal_le_ofReal hr
  have : IsFiniteMeasure (volume.restrict A) := ⟨by simpa using hA_fin⟩
  have h_int : ∀ φ : LpH n r, IntegrableOn (φ : HeisenbergGroupN n → ℝ) A volume :=
    fun φ ↦ MeasureTheory.MemLp.integrable hp1 ((Lp.memLp φ).restrict A)
  refine ⟨LinearMap.mkContinuous
    { toFun := fun φ ↦ ∫ η in A, φ η
      map_add' := fun φ₁ φ₂ ↦
        (setIntegral_congr_ae hA ((Lp.coeFn_add φ₁ φ₂).mono fun _ h _ ↦ h)).trans
          (integral_add (h_int φ₁) (h_int φ₂))
      map_smul' := fun c φ ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        exact (setIntegral_congr_ae hA ((Lp.coeFn_smul c φ).mono fun _ h _ ↦ h)).trans
          (by simpa using integral_smul c (φ : HeisenbergGroupN n → ℝ)) }
    ((volume A).toReal ^ (1 - 1 / r)) fun φ ↦ ?_, fun _ ↦ rfl⟩
  rw [Real.norm_eq_abs]
  have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (f := (φ : HeisenbergGroupN n → ℝ))
    (μ := volume.restrict A) hp1 zero_lt_one
  have hexp_nn : 0 ≤ 1 - 1 / r := by linarith [one_div_le_one_div_of_le zero_lt_one hr]
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ne_top_of_le_ne_top (Lp.eLpNorm_ne_top φ) (eLpNorm_mono_measure _ Measure.restrict_le_self))
    (ENNReal.rpow_ne_top_of_nonneg (by
      rw [ENNReal.toReal_one, div_one, ENNReal.toReal_ofReal hr₀.le]; exact hexp_nn)
      (by simpa using hA_fin.ne))) h1
  have h_lhs : (eLpNorm (φ : HeisenbergGroupN n → ℝ) 1 (volume.restrict A)).toReal =
      ∫ η in A, ‖φ η‖ := by
    rw [eLpNorm_one_eq_lintegral_eNorm]
    · exact (integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable φ).restrict).symm
    · exact (Lp.aestronglyMeasurable φ).restrict
  have h_rhs : (eLpNorm (φ : HeisenbergGroupN n → ℝ) (ENNReal.ofReal r) (volume.restrict A) *
      (volume.restrict A) univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (ENNReal.ofReal r).toReal)).toReal ≤
      (volume A).toReal ^ (1 - 1 / r) * ‖φ‖ := by
    simp only [Measure.restrict_apply_univ, ENNReal.toReal_one, div_one,
      ENNReal.toReal_ofReal hr₀.le, ENNReal.toReal_mul, ENNReal.toReal_rpow]
    rw [mul_comm]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top φ)
      (eLpNorm_mono_measure _ Measure.restrict_le_self)
  calc |∫ η in A, φ η| ≤ ∫ η in A, ‖φ η‖ :=
        norm_integral_le_integral_norm (fun η ↦ (φ : HeisenbergGroupN n → ℝ) η)
    _ = (eLpNorm (φ : HeisenbergGroupN n → ℝ) 1 (volume.restrict A)).toReal := h_lhs.symm
    _ ≤ _ := h2.trans h_rhs

private lemma ae_eq_memoryTerm_katoNonlocalSrc {c₁ p₁ r γ T M : ℝ} {f : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hp₁ : 1 < p₁) (hp₁r : p₁ ≤ r) (hr₁ : 1 ≤ r / p₁)
    (hf₀ : f 0 = 0) (hγ : γ < 1) (hM : 0 ≤ M)
    [Fact (1 ≤ ENNReal.ofReal r)] [Fact (1 ≤ ENNReal.ofReal (r / p₁))]
    {u : ℝ → C₀H n} (hu_cont : ContinuousOn u (Icc 0 T))
    {uLp : ℝ → LpH n r} (huLp_m : AEStronglyMeasurable uLp (volume.restrict (Ioo 0 T)))
    (huLp_b : ∀ τ ∈ Ioo 0 T, ‖uLp τ‖ ≤ M)
    (huae : ∀ τ ∈ Ioo 0 T, (u τ : HeisenbergGroupN n → ℝ) =ᵐ[volume] uLp τ)
    {s : ℝ} (hs : s ∈ Ioo 0 T) :
    (memoryTerm hf hp₁ hf₀ γ u s : HeisenbergGroupN n → ℝ) =ᵐ[volume]
      katoNonlocalSrcGeneral hf hp₁ hp₁r hf₀ γ uLp s := by
  have hsub : Ioo 0 s ⊆ Ioo 0 T := Ioo_subset_Ioo_right hs.2.le
  have ha := intervalIntegrable_memory_integrand hf hp₁ hf₀ hγ hs.1.le hs.2.le hu_cont
  have hb := katoNonlocalSrcGeneral_integrable_of_bound hf hp₁ hp₁r hf₀ hγ hM hs.1.le
    (huLp_m.mono_measure (Measure.restrict_mono hsub le_rfl))
    (fun τ hτ ↦ huLp_b τ (hsub hτ))
  rw [memoryTerm_def, katoNonlocalSrcGeneral_eq, intervalIntegral.integral_of_le hs.1.le,
    integral_Ioc_eq_integral_Ioo]
  have hp1 : 1 ≤ ENNReal.ofReal (r / p₁) := by simpa using ENNReal.ofReal_le_ofReal hr₁
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun A hA hA_fin ↦ c0_integrableOn_of_fin_amp hA hA_fin _)
    (fun A _ hA_fin ↦ by
      have : IsFiniteMeasure (volume.restrict A) := ⟨by simpa using hA_fin⟩
      exact MeasureTheory.MemLp.integrable hp1 ((Lp.memLp _).restrict A))
    fun A hA hA_fin ↦ ?_
  obtain ⟨Γ, hΓ⟩ := lp_setIntegral_clm_amp A hA hA_fin hr₁
  let Λ := c0SetIntegralCLMAmp (n := n) A hA hA_fin
  have ha_ioo : IntegrableOn
      (fun τ : ℝ ↦ ((s - τ) ^ (-γ)) • hf.compZeroAtInfty hp₁ hf₀ (u τ)) (Ioo 0 s) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hs.1.le).mp ha
  calc (∫ η in A, ((∫ τ in Ioo 0 s,
          ((s - τ) ^ (-γ)) • hf.compZeroAtInfty hp₁ hf₀ (u τ) : C₀H n) :
          HeisenbergGroupN n → ℝ) η)
      = Λ (∫ τ in Ioo 0 s, ((s - τ) ^ (-γ)) • hf.compZeroAtInfty hp₁ hf₀ (u τ)) := rfl
    _ = ∫ τ in Ioo 0 s, Λ (((s - τ) ^ (-γ)) • hf.compZeroAtInfty hp₁ hf₀ (u τ)) :=
        (Λ.integral_comp_comm ha_ioo).symm
    _ = ∫ τ in Ioo 0 s, Γ (((s - τ) ^ (-γ)) • nemytskiiLpGeneral hf hp₁ hp₁r hf₀ (uLp τ)) :=
        setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ by
          rw [hΓ]; refine setIntegral_congr_ae hA ?_
          filter_upwards [Lp.coeFn_smul ((s - τ) ^ (-γ))
              (nemytskiiLpGeneral hf hp₁ hp₁r hf₀ (uLp τ)),
            coeFn_nemytskiiLpGeneral hf hp₁ hp₁r hf₀ (uLp τ), huae τ (hsub hτ)] with ξ h1 h2 h3
          intro _
          rw [h1, Pi.smul_apply, smul_eq_mul, h2, ← h3]; rfl
    _ = Γ (∫ τ in Ioo 0 s, ((s - τ) ^ (-γ)) • nemytskiiLpGeneral hf hp₁ hp₁r hf₀ (uLp τ)) :=
        Γ.integral_comp_comm hb
    _ = ∫ η in A, ((∫ τ in Ioo 0 s, ((s - τ) ^ (-γ)) •
          nemytskiiLpGeneral hf hp₁ hp₁r hf₀ (uLp τ) : LpH n (r / p₁)) :
          HeisenbergGroupN n → ℝ) η := hΓ _

private lemma norm_heatSemigroupZeroAtInfty_le_lp (hn : 1 ≤ n) {C_c0 : ℝ}
    (hC_c0 : ∀ {p : ℝ} (hp : 1 ≤ p) {f : HeisenbergGroupN n → ℝ}
      (hf : MemLp f (ENNReal.ofReal p) volume) {t : ℝ} (ht : 0 < t),
      ‖heisenbergHeatSemigroupToZeroAtInftyOfMemLp hn hp hf ht‖ ≤
        C_c0 * t ^ (-((homDimNat n : ℝ) / 2) * (1 / p)) *
          (eLpNorm f (ENNReal.ofReal p) volume).toReal)
    {p_src r : ℝ} (hp_src : 1 ≤ p_src) (hr : 0 < r) (v : C₀H n)
    (φ : LpH n p_src) (hvφ : (v : HeisenbergGroupN n → ℝ) =ᵐ[volume] φ) :
    ‖S₀ n hn r v‖ ≤ C_c0 * r ^ (-((homDimNat n : ℝ) / 2) * (1 / p_src)) * ‖φ‖ := by
  have hmem : MemLp (v : HeisenbergGroupN n → ℝ) (ENNReal.ofReal p_src) volume :=
    (Lp.memLp φ).ae_eq hvφ.symm
  have heq : S₀ n hn r v = heisenbergHeatSemigroupToZeroAtInftyOfMemLp hn hp_src hmem hr :=
    ZeroAtInftyContinuousMap.ext fun η ↦
      (heisenbergHeatSemigroupZeroAtInfty_apply n hn r v η).trans
        (heisenbergHeatSemigroupToZeroAtInftyOfMemLp_apply hn hp_src hmem hr η).symm
  rw [heq]
  have hdisp := hC_c0 hp_src hmem hr
  rwa [eLpNorm_congr_ae hvφ, ← Lp.norm_def] at hdisp

private lemma norm_katoNonlocalSrcGeneral_weighted_le {c₁ p₁ r β_r δ_r γ s : ℝ} {f : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hp₁ : 1 < p₁) (hp₁r : p₁ ≤ r) (hf₀ : f 0 = 0)
    (hγ : γ < 1) (hp₁β : p₁ * β_r < 1) (hδ_r : 0 ≤ δ_r) (hs : 0 < s)
    [Fact (1 ≤ ENNReal.ofReal (r / p₁))]
    {uLp : ℝ → LpH n r}
    (hu_b : ∀ τ ∈ Ioo 0 s, τ ^ β_r * ‖uLp τ‖ ≤ δ_r) :
    ‖katoNonlocalSrcGeneral hf hp₁ hp₁r hf₀ γ uLp s‖ ≤
      c₁ * ProbabilityTheory.beta (1 - γ) (1 - β_r * p₁) * δ_r ^ p₁ *
        s ^ (1 - γ - β_r * p₁) := by
  have hp₁₀ : 0 < p₁ := zero_lt_one.trans hp₁
  have hβp₁ : β_r * p₁ < 1 := by linarith
  have hc₁ : 0 ≤ c₁ := hf.1
  have hdom : IntegrableOn (fun τ : ℝ ↦ (s - τ) ^ (-γ) * (c₁ * δ_r ^ p₁ * τ ^ (-(β_r * p₁))))
      (Ioo 0 s) :=
    IntegrableOn.congr_fun
      ((integrableOn_Ioo_sub_rpow_mul_rpow hγ hβp₁ hs).const_mul (c₁ * δ_r ^ p₁))
      (fun _ _ ↦ by ring) measurableSet_Ioo
  have hpt : ∀ᵐ τ ∂(volume.restrict (Ioo 0 s)),
      ‖((s - τ) ^ (-γ)) • nemytskiiLpGeneral hf hp₁ hp₁r hf₀ (uLp τ)‖ ≤
        (s - τ) ^ (-γ) * (c₁ * δ_r ^ p₁ * τ ^ (-(β_r * p₁))) :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun τ hτ ↦ by
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (sub_pos.mpr hτ.2).le _)]
      have hpow := weighted_rpow_le hδ_r hp₁₀.le hτ.1 (hu_b τ hτ)
      calc (s - τ) ^ (-γ) * ‖nemytskiiLpGeneral hf hp₁ hp₁r hf₀ (uLp τ)‖
          ≤ (s - τ) ^ (-γ) * (c₁ * ‖uLp τ‖ ^ p₁) :=
            mul_le_mul_of_nonneg_left (norm_nemytskiiLpGeneral_le hf hp₁ hp₁r hf₀ _)
              (Real.rpow_nonneg (sub_pos.mpr hτ.2).le _)
        _ ≤ (s - τ) ^ (-γ) * (c₁ * δ_r ^ p₁ * τ ^ (-(β_r * p₁))) :=
            mul_le_mul_of_nonneg_left
              ((mul_le_mul_of_nonneg_left hpow hc₁).trans_eq (by ring))
              (Real.rpow_nonneg (sub_pos.mpr hτ.2).le _)
  rw [katoNonlocalSrcGeneral_eq]
  calc ‖∫ τ in Ioo 0 s, ((s - τ) ^ (-γ)) • nemytskiiLpGeneral hf hp₁ hp₁r hf₀ (uLp τ)‖
      ≤ ∫ τ in Ioo 0 s, (s - τ) ^ (-γ) * (c₁ * δ_r ^ p₁ * τ ^ (-(β_r * p₁))) :=
        norm_integral_le_of_norm_le hdom hpt
    _ = (c₁ * δ_r ^ p₁) * ∫ τ in Ioo 0 s, (s - τ) ^ (-γ) * τ ^ (-(β_r * p₁)) := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring
    _ = c₁ * ProbabilityTheory.beta (1 - γ) (1 - β_r * p₁) * δ_r ^ p₁ *
          s ^ (1 - γ - β_r * p₁) := by
        rw [integral_Ioo_sub_rpow_mul_rpow hγ hβp₁ hs]; ring

end AmplitudeHelpers

/-! ### 2. Global Balanced Small-Data Existence with Uniform $L^\infty$ Bound -/

section BalancedAmplitude

variable {n : ℕ}

private lemma norm_le_two_mul_on_Icc_eight (hn : 1 ≤ n) {c₁ c₂ γ p₁ p₂ : ℝ} {f g : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hp₁ : 1 < p₁) (hf₀ : f 0 = 0)
    (hg : IsPowerLipschitz c₂ p₂ g) (hp₂ : 1 < p₂) (hg₀ : g 0 = 0)
    (hγ₁ : γ < 1) :
    ∃ ε_8 > 0, ∀ {ε_b : ℝ}, 0 < ε_b → ε_b ≤ ε_8 →
      ∀ (u₀ : C₀H n), ‖u₀‖ ≤ ε_b →
      ∀ (u : ℝ → C₀H n), ContinuousOn u (Ici 0) →
        (∀ T > 0, IsGeneralMildSolutionOn hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ T u) →
        ∀ t ∈ Icc (0 : ℝ) 8, ‖u t‖ ≤ 2 * ε_b := by
  have hc₁ : 0 ≤ c₁ := hf.1
  have hc₂ : 0 ≤ c₂ := hg.1
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have h2γ : (0 : ℝ) < 2 - γ := by linarith only [hγ₁]
  let K_8 : ℝ := c₁ * (8 ^ (2 - γ) / ((1 - γ) * (2 - γ))) * 2 ^ p₁ + c₂ * 8 * 2 ^ p₂ + 1
  have hK8_pos : 0 < K_8 := by
    dsimp [K_8]
    have h8 : (0 : ℝ) < 8 ^ (2 - γ) := Real.rpow_pos_of_pos (by norm_num) _
    have h2p1 : (0 : ℝ) < 2 ^ p₁ := Real.rpow_pos_of_pos zero_lt_two _
    have h2p2 : (0 : ℝ) < 2 ^ p₂ := Real.rpow_pos_of_pos zero_lt_two _
    have ht1 : 0 ≤ c₁ * (8 ^ (2 - γ) / ((1 - γ) * (2 - γ))) * 2 ^ p₁ :=
      mul_nonneg (mul_nonneg hc₁ (div_nonneg h8.le (mul_pos h1γ h2γ).le)) h2p1.le
    have ht2 : 0 ≤ c₂ * 8 * 2 ^ p₂ := mul_nonneg (mul_nonneg hc₂ (by norm_num)) h2p2.le
    linarith only [ht1, ht2]
  let p_min_sub : ℝ := min (p₁ - 1) (p₂ - 1)
  have hp_min_sub : 0 < p_min_sub := lt_min (sub_pos.mpr hp₁) (sub_pos.mpr hp₂)
  let ε_8 : ℝ := min (1 / 4) ((1 / (2 * K_8)) ^ (p_min_sub⁻¹))
  have hε8_pos : 0 < ε_8 := lt_min (by norm_num)
    (Real.rpow_pos_of_pos (div_pos one_pos (mul_pos zero_lt_two hK8_pos)) _)
  refine ⟨ε_8, hε8_pos, fun {ε_b} hεb_pos hεb_le u₀ hu₀_c0 u hu_cont hglob t ht ↦ ?_⟩
  have hε8_le1 : ε_8 ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have h_small_8 : ∀ {s : ℝ}, 0 ≤ s → s ≤ 8 →
      IsGeneralMildSolutionOn hn hf hp₁ hf₀ hg hp₂ hg₀ γ u₀ s u →
      (∀ r ∈ Icc 0 s, ‖u r‖ ≤ 2 * ε_b) → ‖u s‖ ≤ (3 / 2 : ℝ) * ε_b := by
    intro s hs0 hs8 hu_sol hbdd
    have hduh := norm_duhamelOperator_le hn hf hp₁ hf₀ hg hp₂ hg₀ hγ₁
      hs0 le_rfl (mul_pos zero_lt_two hεb_pos).le u₀ hbdd
    rw [← hu_sol.2 s ⟨hs0, le_rfl⟩] at hduh
    have h2K8_pos : 0 < 1 / (2 * K_8) := div_pos one_pos (mul_pos zero_lt_two hK8_pos)
    have hε8_rpow : ε_8 ^ p_min_sub ≤ 1 / (2 * K_8) := by
      calc ε_8 ^ p_min_sub ≤ ((1 / (2 * K_8)) ^ (p_min_sub⁻¹)) ^ p_min_sub :=
            Real.rpow_le_rpow hε8_pos.le (min_le_right _ _) hp_min_sub.le
        _ = 1 / (2 * K_8) := Real.rpow_inv_rpow h2K8_pos.le hp_min_sub.ne'
    have hp1_rpow : ε_b ^ (p₁ - 1) ≤ 1 / (2 * K_8) :=
      (Real.rpow_le_rpow hεb_pos.le hεb_le (sub_nonneg.mpr hp₁.le)).trans
        ((Real.rpow_le_rpow_of_exponent_ge hε8_pos hε8_le1 (min_le_left _ _)).trans hε8_rpow)
    have hp2_rpow : ε_b ^ (p₂ - 1) ≤ 1 / (2 * K_8) :=
      (Real.rpow_le_rpow hεb_pos.le hεb_le (sub_nonneg.mpr hp₂.le)).trans
        ((Real.rpow_le_rpow_of_exponent_ge hε8_pos hε8_le1 (min_le_right _ _)).trans hε8_rpow)
    have hsplit1 : (2 * ε_b) ^ p₁ = ε_b * (2 ^ p₁ * ε_b ^ (p₁ - 1)) := by
      have hp1_eq : ε_b ^ p₁ = ε_b * ε_b ^ (p₁ - 1) := by
        calc ε_b ^ p₁ = ε_b ^ (1 + (p₁ - 1)) := by congr 1; ring
          _ = ε_b ^ (1 : ℝ) * ε_b ^ (p₁ - 1) := Real.rpow_add hεb_pos _ _
          _ = ε_b * ε_b ^ (p₁ - 1) := by rw [Real.rpow_one]
      rw [Real.mul_rpow zero_le_two hεb_pos.le, hp1_eq]; ring
    have hsplit2 : (2 * ε_b) ^ p₂ = ε_b * (2 ^ p₂ * ε_b ^ (p₂ - 1)) := by
      have hp2_eq : ε_b ^ p₂ = ε_b * ε_b ^ (p₂ - 1) := by
        calc ε_b ^ p₂ = ε_b ^ (1 + (p₂ - 1)) := by congr 1; ring
          _ = ε_b ^ (1 : ℝ) * ε_b ^ (p₂ - 1) := Real.rpow_add hεb_pos _ _
          _ = ε_b * ε_b ^ (p₂ - 1) := by rw [Real.rpow_one]
      rw [Real.mul_rpow zero_le_two hεb_pos.le, hp2_eq]; ring
    have ht_pow : s ^ (2 - γ) ≤ 8 ^ (2 - γ) := Real.rpow_le_rpow hs0 hs8 h2γ.le
    have hnl_8 : c₁ * (s ^ (2 - γ) / ((1 - γ) * (2 - γ))) * (2 * ε_b) ^ p₁ ≤
        c₁ * (8 ^ (2 - γ) / ((1 - γ) * (2 - γ))) * (2 ^ p₁ * ε_b * (1 / (2 * K_8))) := by
      rw [hsplit1]
      calc c₁ * (s ^ (2 - γ) / ((1 - γ) * (2 - γ))) * (ε_b * (2 ^ p₁ * ε_b ^ (p₁ - 1)))
          ≤ c₁ * (8 ^ (2 - γ) / ((1 - γ) * (2 - γ))) * (ε_b * (2 ^ p₁ * (1 / (2 * K_8)))) := by
            gcongr
        _ = _ := by ring
    have hloc_8 : c₂ * s * (2 * ε_b) ^ p₂ ≤ c₂ * 8 * (2 ^ p₂ * ε_b * (1 / (2 * K_8))) := by
      rw [hsplit2]
      calc c₂ * s * (ε_b * (2 ^ p₂ * ε_b ^ (p₂ - 1)))
          ≤ c₂ * 8 * (ε_b * (2 ^ p₂ * (1 / (2 * K_8)))) := by gcongr
        _ = _ := by ring
    have hsum8 : c₁ * (8 ^ (2 - γ) / ((1 - γ) * (2 - γ))) * (2 ^ p₁ * ε_b * (1 / (2 * K_8))) +
        c₂ * 8 * (2 ^ p₂ * ε_b * (1 / (2 * K_8))) ≤ (1 / 2) * ε_b := by
      have hK_le : c₁ * (8 ^ (2 - γ) / ((1 - γ) * (2 - γ))) * 2 ^ p₁ + c₂ * 8 * 2 ^ p₂ ≤ K_8 := by
        dsimp [K_8]; linarith only []
      calc _ = (c₁ * (8 ^ (2 - γ) / ((1 - γ) * (2 - γ))) * 2 ^ p₁ + c₂ * 8 * 2 ^ p₂) *
            (ε_b / (2 * K_8)) := by ring
        _ ≤ K_8 * (ε_b / (2 * K_8)) :=
            mul_le_mul_of_nonneg_right hK_le
              (div_nonneg hεb_pos.le (mul_pos zero_lt_two hK8_pos).le)
        _ = (1 / 2) * ε_b := by field_simp [hK8_pos.ne']
    linarith only [hduh, hu₀_c0, hnl_8, hloc_8, hsum8]
  have hu_0 : u 0 = u₀ := by
    simpa [duhamelOperator_def] using (hglob 1 zero_lt_one).2 0 ⟨le_rfl, zero_le_one⟩
  by_contra! hgt
  let S8 : Set ℝ := {s ∈ Icc (0 : ℝ) 8 | 2 * ε_b ≤ ‖u s‖}
  have hS8_ne : S8.Nonempty := ⟨t, ht, hgt.le⟩
  have hS8_closed : IsClosed S8 :=
    (hu_cont.mono Icc_subset_Ici_self).norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  let t₁ : ℝ := sInf S8
  have ht₁_mem : t₁ ∈ S8 := hS8_closed.csInf_mem hS8_ne ⟨0, fun _ hs ↦ hs.1.1⟩
  have ht₁_pos : 0 < t₁ := by
    rcases ht₁_mem.1.1.eq_or_lt with heq | hpos
    · have h0 : ‖u 0‖ ≤ ε_b := by rw [hu_0]; exact hu₀_c0
      linarith only [heq ▸ ht₁_mem.2, h0, hεb_pos]
    · exact hpos
  have h_bdd_ico : ∀ s ∈ Ico 0 t₁, ‖u s‖ ≤ 2 * ε_b := fun s hs ↦ by
    by_contra! hs_gt
    exact absurd (csInf_le (s := S8) ⟨0, fun _ hx ↦ hx.1.1⟩
      ⟨⟨hs.1, hs.2.le.trans ht₁_mem.1.2⟩, hs_gt.le⟩) (not_le.mpr hs.2)
  have ht₁_le_2ε : ‖u t₁‖ ≤ 2 * ε_b := by
    have hne : (𝓝[Ico 0 t₁] t₁).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico ht₁_pos.ne]
      exact ⟨ht₁_pos.le, le_rfl⟩
    have hc : Tendsto (fun s ↦ ‖u s‖) (𝓝[Ico 0 t₁] t₁) (𝓝 ‖u t₁‖) :=
      (hu_cont.norm.continuousWithinAt ht₁_mem.1.1).mono_left
        (nhdsWithin_mono t₁ fun _ h ↦ h.1)
    exact le_of_tendsto hc (eventually_nhdsWithin_of_forall h_bdd_ico)
  have h_bdd_t1 : ∀ s ∈ Icc 0 t₁, ‖u s‖ ≤ 2 * ε_b := fun s hs ↦ by
    rcases hs.2.eq_or_lt with rfl | hs_lt
    · exact ht₁_le_2ε
    · exact h_bdd_ico s ⟨hs.1, hs_lt⟩
  have h_le32 := h_small_8 ht₁_pos.le ht₁_mem.1.2 (hglob t₁ ht₁_pos) h_bdd_t1
  linarith only [ht₁_mem.2, h_le32, hεb_pos]

private lemma exists_balanced_amp_R (hn : 1 ≤ n) {γ p₁ : ℝ}
    (_hγ₀ : 0 < γ) (hγ₁ : γ < 1) (kp : KatoParams n γ p₁) :
    let p₂ := p2Tilde γ p₁
    ∃ R θ_R : ℝ, kp.q < R ∧ p₁ ≤ R ∧ p₂ ≤ R ∧ 1 ≤ R ∧ 1 ≤ R / p₁ ∧ 1 ≤ R / p₂ ∧
      ((homDimNat n : ℝ) / 2) * (1 / (R / p₁)) < 1 ∧
      ((homDimNat n : ℝ) / 2) * (1 / (R / p₂)) < 1 ∧
      θ_R = kp.q / R ∧ 0 < θ_R ∧ θ_R < 1 ∧
      p₁ * (kp.β * θ_R) < 1 ∧ 1 - γ < (kp.β * θ_R) * p₁ := by
  intro p₂
  have hQ_pos : 0 < (homDimNat n : ℝ) := by
    change 0 < ((2 * n + 2 : ℕ) : ℝ); positivity
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hp₁₀ : 0 < p₁ := zero_lt_one.trans kp.hp₁_one
  have hp₂₀ : 0 < p₂ := zero_lt_one.trans kp.hp₂_one
  have hp₂_lt_p₁ : p₂ < p₁ := p2Tilde_lt_self hγ₁ kp.hp₁_one
  have hq_pos : 0 < kp.q := (zero_lt_one.trans kp.hqsc_one).trans kp.hqsc_lt_q
  have hq_one : 1 ≤ kp.q := kp.hqsc_one.le.trans kp.hqsc_lt_q.le
  let lo_R : ℝ := max ((homDimNat n : ℝ) * p₁ / 2) kp.q
  let hi_R : ℝ := kp.q * (kp.β * p₁) / (1 - γ)
  have hlo_lt_hi : lo_R < hi_R := by
    dsimp [lo_R, hi_R]; rw [max_lt_iff]; refine ⟨?_, ?_⟩
    · have hgap : 0 < kp.β - (1 - γ) * (homDimNat n : ℝ) / (2 * kp.q) := by
        have hx : (homDimNat n : ℝ) / (2 * kp.q) < 1 / (p₁ - 1) := by
          rw [div_lt_div_iff₀ (mul_pos zero_lt_two hq_pos) (sub_pos.mpr kp.hp₁_one), one_mul]
          linarith only [(div_lt_iff₀ zero_lt_two).mp kp.hQp₁_lt_q]
        have hβ_eq : kp.β = (2 - γ) / (p₁ - 1) - (homDimNat n : ℝ) / (2 * kp.q) := by
          have h1 := kp.hbal₁
          field_simp [hq_pos.ne', (sub_pos.mpr kp.hp₁_one).ne'] at h1 ⊢
          linarith only [h1]
        have hdiff : kp.β - (1 - γ) * (homDimNat n : ℝ) / (2 * kp.q) =
            (2 - γ) * (1 / (p₁ - 1) - (homDimNat n : ℝ) / (2 * kp.q)) := by
          rw [hβ_eq]; ring
        rw [hdiff]; exact mul_pos (by linarith only [hγ₁]) (sub_pos.mpr hx)
      rw [lt_div_iff₀ h1γ]
      have heq1 : (homDimNat n : ℝ) * p₁ / 2 * (1 - γ) =
          (kp.q * p₁) * ((1 - γ) * (homDimNat n : ℝ) / (2 * kp.q)) := by
        field_simp [hq_pos.ne']
      have heq2 : kp.q * (kp.β * p₁) = (kp.q * p₁) * kp.β := by ring
      rw [heq1, heq2]
      exact mul_lt_mul_of_pos_left (by linarith only [hgap]) (mul_pos hq_pos hp₁₀)
    · have h1γ_lt : 1 - γ < kp.β * p₁ := by
        have hlt := kp.hinv_lt_γβp₁
        have hp1_inv : 0 < 1 / p₁ := div_pos one_pos hp₁₀
        linarith only [hlt, hp1_inv]
      exact (lt_div_iff₀ h1γ).mpr (mul_lt_mul_of_pos_left h1γ_lt hq_pos)
  let R : ℝ := (lo_R + hi_R) / 2
  have hlo_lt_R : lo_R < R := by dsimp [R]; linarith only [hlo_lt_hi]
  have hR_lt_hi : R < hi_R := by dsimp [R]; linarith only [hlo_lt_hi]
  have hQp₁_lt_R : (homDimNat n : ℝ) * p₁ / 2 < R := (le_max_left _ _).trans_lt hlo_lt_R
  have hq_lt_R : kp.q < R := (le_max_right _ _).trans_lt hlo_lt_R
  have hp₁_le_R : p₁ ≤ R := kp.hp₁_le_q.trans hq_lt_R.le
  have hp₂_le_R : p₂ ≤ R := kp.hp₂_lt_q.le.trans hq_lt_R.le
  have hR_pos : 0 < R := hq_pos.trans hq_lt_R
  have hRp₁_ge1 : 1 ≤ R / p₁ := (one_le_div hp₁₀).mpr hp₁_le_R
  have hRp₂_ge1 : 1 ≤ R / p₂ := (one_le_div hp₂₀).mpr hp₂_le_R
  have hR_ge1 : 1 ≤ R := hq_one.trans hq_lt_R.le
  have hdisp_Rp₁ : ((homDimNat n : ℝ) / 2) * (1 / (R / p₁)) < 1 := by
    rw [one_div_div, show ((homDimNat n : ℝ) / 2) * (p₁ / R) =
      ((homDimNat n : ℝ) * p₁ / 2) / R by ring, div_lt_one hR_pos]
    exact hQp₁_lt_R
  have hdisp_Rp₂ : ((homDimNat n : ℝ) / 2) * (1 / (R / p₂)) < 1 := by
    have hlt : 1 / (R / p₂) < 1 / (R / p₁) := by rw [one_div_div, one_div_div]; gcongr
    exact (mul_lt_mul_of_pos_left hlt (half_pos hQ_pos)).trans hdisp_Rp₁
  let θ_R : ℝ := kp.q / R
  have hθ_pos : 0 < θ_R := div_pos hq_pos hR_pos
  have hθ_lt1 : θ_R < 1 := (div_lt_one hR_pos).mpr hq_lt_R
  have hp₁βθ : p₁ * (kp.β * θ_R) < 1 := by
    have : kp.β * θ_R < kp.β := mul_lt_of_lt_one_right kp.hβ_pos hθ_lt1
    exact (mul_lt_mul_of_pos_left this hp₁₀).trans kp.hp₁β
  have h_gam_R_lt : 1 - γ < (kp.β * θ_R) * p₁ := by
    have hmul := (lt_div_iff₀ h1γ).mp hR_lt_hi
    dsimp [θ_R]
    rw [show kp.β * (kp.q / R) * p₁ = (kp.q * (kp.β * p₁)) / R by ring, lt_div_iff₀ hR_pos]
    linarith only [hmul]
  exact ⟨R, θ_R, hq_lt_R, hp₁_le_R, hp₂_le_R, hR_ge1, hRp₁_ge1, hRp₂_ge1, hdisp_Rp₁,
    hdisp_Rp₂, rfl, hθ_pos, hθ_lt1, hp₁βθ, h_gam_R_lt⟩

private lemma norm_duhamel_nonlocal_tail_le (hn : 1 ≤ n) {c₁ γ p₁ R θ_R C_c0 C_mid1 δ t₀ : ℝ}
    {f : ℝ → ℝ} (hf : IsPowerLipschitz c₁ p₁ f) (hf₀ : f 0 = 0)
    (hγ₁ : γ < 1) (kp : KatoParams n γ p₁)
    [Fact (1 ≤ ENNReal.ofReal kp.q)] [Fact (1 ≤ ENNReal.ofReal (kp.q / p₁))]
    [Fact (1 ≤ ENNReal.ofReal R)] [Fact (1 ≤ ENNReal.ofReal (R / p₁))]
    (hp₁_le_R : p₁ ≤ R) (hRp₁_ge1 : 1 ≤ R / p₁)
    (hdisp_Rp₁ : (homDimNat n : ℝ) / 2 * (1 / (R / p₁)) < 1)
    (hp₁βθ : p₁ * (kp.β * θ_R) < 1) (hgam_R : 1 - γ < kp.β * θ_R * p₁)
    (hC_c0_pos : 0 < C_c0)
    (hdisp_c0 : ∀ {p : ℝ} (hp : 1 ≤ p) {φ : HeisenbergGroupN n → ℝ}
      (hφ : MemLp φ (ENNReal.ofReal p) volume) {t : ℝ} (ht : 0 < t),
      ‖heisenbergHeatSemigroupToZeroAtInftyOfMemLp hn hp hφ ht‖ ≤
        C_c0 * t ^ (-((homDimNat n : ℝ) / 2) * (1 / p)) *
          (eLpNorm φ (ENNReal.ofReal p) volume).toReal)
    (ha₁_q_pos : 0 < (homDimNat n : ℝ) / 2 * (1 / (kp.q / p₁)))
    (hb₁_q_lt1 : γ + kp.β * p₁ - 1 < 1)
    (hab₁ : 1 < (homDimNat n : ℝ) / 2 * (1 / (kp.q / p₁)) + (γ + kp.β * p₁ - 1))
    (hmid1 : ∀ {t : ℝ}, 4 ≤ t →
      IntegrableOn (fun s : ℝ ↦
        (t - s) ^ (-((homDimNat n : ℝ) / 2 * (1 / (kp.q / p₁)))) * s ^ (-(γ + kp.β * p₁ - 1)))
        (Ioo (t / 2) (t - 1 / 2)) ∧
      ∫ s in Ioo (t / 2) (t - 1 / 2),
        (t - s) ^ (-((homDimNat n : ℝ) / 2 * (1 / (kp.q / p₁)))) * s ^ (-(γ + kp.β * p₁ - 1)) ≤
          C_mid1)
    (hδ_pos : 0 < δ) (ht₀_gt8 : 8 < t₀)
    {u : ℝ → C₀H n} (hu_cont : ContinuousOn u (Ici 0))
    {uQ : ℝ → LpH n kp.q} {M_q : ℝ} (hMq : 0 ≤ M_q)
    (huQ_m_t0 : AEStronglyMeasurable uQ (volume.restrict (Ioo 0 t₀)))
    (huQ_bdd : ∀ τ ∈ Ioo 0 t₀, ‖uQ τ‖ ≤ M_q)
    (huQ_ae : ∀ τ ∈ Ioo 0 t₀, (u τ : HeisenbergGroupN n → ℝ) =ᵐ[volume] uQ τ)
    (huQ_w : ∀ τ ∈ Ioo 0 t₀, τ ^ kp.β * ‖uQ τ‖ ≤ δ)
    {uContR : ℝ → LpH n R} {M_R : ℝ} (hMR : 0 ≤ M_R)
    (huR_m_t0 : AEStronglyMeasurable uContR (volume.restrict (Ioo 0 t₀)))
    (huContR_bdd : ∀ τ ∈ Ioo 0 t₀, ‖uContR τ‖ ≤ M_R)
    (huContR_ae : ∀ τ ∈ Ioo 0 t₀, (u τ : HeisenbergGroupN n → ℝ) =ᵐ[volume] uContR τ)
    (huContR_w : ∀ τ ∈ Ioo 0 t₀, τ ^ (kp.β * θ_R) * ‖uContR τ‖ ≤ δ ^ θ_R) :
    let b₁_q := γ + kp.β * p₁ - 1
    let C_nlq := c₁ * ProbabilityTheory.beta (1 - γ) (1 - kp.β * p₁)
    let C_nlR := c₁ * ProbabilityTheory.beta (1 - γ) (1 - (kp.β * θ_R) * p₁)
    ‖∫ s in (0 : ℝ)..t₀, S₀ n hn (t₀ - s) (memoryTerm hf kp.hp₁_one hf₀ γ u s)‖ ≤
      (C_c0 * C_nlq / (1 - b₁_q) + C_c0 * C_nlq * C_mid1) * δ ^ p₁ +
      C_c0 * C_nlR * ((1 / 2 : ℝ) ^ (1 - (homDimNat n : ℝ) / 2 * (1 / (R / p₁))) /
        (1 - (homDimNat n : ℝ) / 2 * (1 / (R / p₁)))) * δ ^ (p₁ * θ_R) := by
  intro b₁_q C_nlq C_nlR
  let a₁_q : ℝ := (homDimNat n : ℝ) / 2 * (1 / (kp.q / p₁))
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hC_nlq : 0 ≤ C_nlq := by
    have := ProbabilityTheory.beta_pos h1γ (by linarith only [kp.hp₁β] : 0 < 1 - kp.β * p₁)
    have := hf.1; positivity
  have hC_nlR : 0 ≤ C_nlR := by
    have := ProbabilityTheory.beta_pos h1γ (by linarith only [hp₁βθ] : 0 < 1 - (kp.β * θ_R) * p₁)
    have := hf.1; positivity
  have ht₀_ge4 : 4 ≤ t₀ := by linarith only [ht₀_gt8]
  have hδp₁_nn : 0 ≤ δ ^ p₁ := Real.rpow_nonneg hδ_pos.le _
  have hδpθ_nn : 0 ≤ δ ^ (p₁ * θ_R) := Real.rpow_nonneg hδ_pos.le _
  let H₁ : ℝ → C₀H n := fun s ↦ S₀ n hn (t₀ - s) (memoryTerm hf kp.hp₁_one hf₀ γ u s)
  have hH₁_cont : ContinuousOn H₁ (Icc 0 t₀) :=
    (continuous_uncurry_heisenbergHeatSemigroupZeroAtInfty n hn).comp_continuousOn
      ((continuous_const.sub continuous_id).continuousOn.prodMk
        (continuousOn_memoryTerm hf kp.hp₁_one hf₀ hγ₁ (hu_cont.mono Icc_subset_Ici_self)))
  have hH₁_q : ∀ s ∈ Ioo 0 t₀,
      ‖H₁ s‖ ≤ (C_c0 * C_nlq * δ ^ p₁) * ((t₀ - s) ^ (-a₁_q) * s ^ (-b₁_q)) := fun s hs ↦ by
    have hae := ae_eq_memoryTerm_katoNonlocalSrc hf kp.hp₁_one kp.hp₁_le_q kp.hq₁_div hf₀ hγ₁ hMq
      (hu_cont.mono Icc_subset_Ici_self) huQ_m_t0 huQ_bdd huQ_ae hs
    have hdisp := norm_heatSemigroupZeroAtInfty_le_lp hn hdisp_c0 kp.hq₁_div (sub_pos.mpr hs.2)
      _ _ hae
    have hsrc := norm_katoNonlocalSrcGeneral_weighted_le hf kp.hp₁_one kp.hp₁_le_q hf₀ hγ₁
      kp.hp₁β hδ_pos.le hs.1 (fun τ hτ ↦ huQ_w τ ⟨hτ.1, hτ.2.trans hs.2⟩)
    have hneg_b : 1 - γ - kp.β * p₁ = -b₁_q := by dsimp [b₁_q]; ring
    rw [hneg_b] at hsrc
    have hneg_a : -((homDimNat n : ℝ) / 2) * (1 / (kp.q / p₁)) = -a₁_q := by
      dsimp [a₁_q]; ring
    rw [hneg_a] at hdisp
    have hC1 : 0 ≤ C_c0 * (t₀ - s) ^ (-a₁_q) :=
      mul_nonneg hC_c0_pos.le (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
    exact (hdisp.trans (mul_le_mul_of_nonneg_left hsrc hC1)).trans_eq (by ring)
  have hH₁_tail : ∀ s ∈ Ioo (t₀ - 1 / 2) t₀,
      ‖H₁ s‖ ≤ (C_c0 * C_nlR * δ ^ (p₁ * θ_R)) *
        (t₀ - s) ^ (-((homDimNat n : ℝ) / 2 * (1 / (R / p₁)))) := fun s hs ↦ by
    have hs' : s ∈ Ioo 0 t₀ := ⟨by linarith only [hs.1, ht₀_gt8], hs.2⟩
    have hs_ge1 : 1 ≤ s := by linarith only [hs.1, ht₀_gt8]
    have hae := ae_eq_memoryTerm_katoNonlocalSrc hf kp.hp₁_one hp₁_le_R hRp₁_ge1 hf₀ hγ₁ hMR
      (hu_cont.mono Icc_subset_Ici_self) huR_m_t0 huContR_bdd huContR_ae hs'
    have hdisp := norm_heatSemigroupZeroAtInfty_le_lp hn hdisp_c0 hRp₁_ge1 (sub_pos.mpr hs.2)
      _ _ hae
    have hsrc := norm_katoNonlocalSrcGeneral_weighted_le hf kp.hp₁_one hp₁_le_R hf₀ hγ₁
      hp₁βθ (Real.rpow_nonneg hδ_pos.le _) hs'.1 (fun τ hτ ↦ huContR_w τ ⟨hτ.1, hτ.2.trans hs'.2⟩)
    have hs_le1 : s ^ (1 - γ - kp.β * θ_R * p₁) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hs_ge1 (by linarith only [hgam_R])
    have hδp : (δ ^ θ_R) ^ p₁ = δ ^ (p₁ * θ_R) := by
      rw [← Real.rpow_mul hδ_pos.le, mul_comm]
    have hsrc1 : ‖katoNonlocalSrcGeneral hf kp.hp₁_one hp₁_le_R hf₀ γ uContR s‖ ≤
        C_nlR * δ ^ (p₁ * θ_R) := by
      calc _ ≤ C_nlR * (δ ^ θ_R) ^ p₁ * s ^ (1 - γ - kp.β * θ_R * p₁) := hsrc
        _ ≤ C_nlR * δ ^ (p₁ * θ_R) * 1 := by
            rw [hδp]; exact mul_le_mul_of_nonneg_left hs_le1 (mul_nonneg hC_nlR hδpθ_nn)
        _ = C_nlR * δ ^ (p₁ * θ_R) := mul_one _
    have hneg_a : -((homDimNat n : ℝ) / 2) * (1 / (R / p₁)) =
        -((homDimNat n : ℝ) / 2 * (1 / (R / p₁))) := by ring
    rw [hneg_a] at hdisp
    have hC2 : 0 ≤ C_c0 * (t₀ - s) ^ (-((homDimNat n : ℝ) / 2 * (1 / (R / p₁)))) :=
      mul_nonneg hC_c0_pos.le (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
    exact (hdisp.trans (mul_le_mul_of_nonneg_left hsrc1 hC2)).trans_eq (by ring)
  obtain ⟨hi_h1, hbd_h1⟩ := integral_Ioo_head_rpow_le ha₁_q_pos.le hb₁_q_lt1
    (by linarith only [hab₁]) (by linarith only [ht₀_gt8] : 2 ≤ t₀)
  obtain ⟨hi_m1, hbd_m1⟩ := hmid1 ht₀_ge4
  obtain ⟨hi_t1, hbd_t1⟩ := integral_Ioo_tail_sub_rpow_le hdisp_Rp₁
    (by linarith only [ht₀_gt8] : 1 ≤ t₀)
  have hsp := norm_intervalIntegral_split3_le ht₀_ge4 hH₁_cont
    (hi_h1.const_mul (C_c0 * C_nlq * δ ^ p₁))
    (hi_m1.const_mul (C_c0 * C_nlq * δ ^ p₁))
    (hi_t1.const_mul (C_c0 * C_nlR * δ ^ (p₁ * θ_R)))
    (fun s hs ↦ hH₁_q s ⟨hs.1, hs.2.trans (by linarith only [ht₀_gt8])⟩)
    (fun s hs ↦ hH₁_q s ⟨by linarith only [hs.1, ht₀_gt8], by linarith only [hs.2]⟩)
    hH₁_tail
  rw [integral_const_mul, integral_const_mul, integral_const_mul, hbd_t1] at hsp
  have hc_q : 0 ≤ C_c0 * C_nlq * δ ^ p₁ := mul_nonneg (mul_nonneg hC_c0_pos.le hC_nlq) hδp₁_nn
  have h1 := mul_le_mul_of_nonneg_left hbd_h1 hc_q
  have h2 := mul_le_mul_of_nonneg_left hbd_m1 hc_q
  calc ‖∫ s in (0 : ℝ)..t₀, H₁ s‖
      ≤ (C_c0 * C_nlq * δ ^ p₁) * (1 / (1 - b₁_q)) +
          (C_c0 * C_nlq * δ ^ p₁) * C_mid1 +
          (C_c0 * C_nlR * δ ^ (p₁ * θ_R)) * ((1 / 2) ^ (1 - (homDimNat n : ℝ) / 2 *
            (1 / (R / p₁))) / (1 - (homDimNat n : ℝ) / 2 * (1 / (R / p₁)))) := by
        linarith only [hsp, h1, h2]
    _ = (C_c0 * C_nlq / (1 - b₁_q) + C_c0 * C_nlq * C_mid1) * δ ^ p₁ +
        C_c0 * C_nlR * ((1 / 2 : ℝ) ^ (1 - (homDimNat n : ℝ) / 2 * (1 / (R / p₁))) /
          (1 - (homDimNat n : ℝ) / 2 * (1 / (R / p₁)))) * δ ^ (p₁ * θ_R) := by ring

private lemma norm_duhamel_local_tail_le (hn : 1 ≤ n) {c₂ γ p₁ R θ_R C_c0 C_mid2 δ t₀ : ℝ}
    {g : ℝ → ℝ} (hg : IsPowerLipschitz c₂ (p2Tilde γ p₁) g) (hg₀ : g 0 = 0)
    (kp : KatoParams n γ p₁) [Fact (1 ≤ ENNReal.ofReal R)]
    (hp₂_le_R : p2Tilde γ p₁ ≤ R) (hRp₂_ge1 : 1 ≤ R / p2Tilde γ p₁)
    (hdisp_Rp₂ : (homDimNat n : ℝ) / 2 * (1 / (R / p2Tilde γ p₁)) < 1)
    (hθ_pos : 0 < θ_R)
    (hC_c0_pos : 0 < C_c0)
    (hdisp_c0 : ∀ {p : ℝ} (hp : 1 ≤ p) {φ : HeisenbergGroupN n → ℝ}
      (hφ : MemLp φ (ENNReal.ofReal p) volume) {t : ℝ} (ht : 0 < t),
      ‖heisenbergHeatSemigroupToZeroAtInftyOfMemLp hn hp hφ ht‖ ≤
        C_c0 * t ^ (-((homDimNat n : ℝ) / 2) * (1 / p)) *
          (eLpNorm φ (ENNReal.ofReal p) volume).toReal)
    (ha₂_q_pos : 0 < (homDimNat n : ℝ) / 2 * (1 / (kp.q / p2Tilde γ p₁)))
    (hb₂_q_lt1 : kp.β * p2Tilde γ p₁ < 1)
    (hab₂ : 1 < (homDimNat n : ℝ) / 2 * (1 / (kp.q / p2Tilde γ p₁)) + kp.β * p2Tilde γ p₁)
    (hmid2 : ∀ {t : ℝ}, 4 ≤ t →
      IntegrableOn (fun s : ℝ ↦
        (t - s) ^ (-((homDimNat n : ℝ) / 2 * (1 / (kp.q / p2Tilde γ p₁)))) *
          s ^ (-(kp.β * p2Tilde γ p₁)))
        (Ioo (t / 2) (t - 1 / 2)) ∧
      ∫ s in Ioo (t / 2) (t - 1 / 2),
        (t - s) ^ (-((homDimNat n : ℝ) / 2 * (1 / (kp.q / p2Tilde γ p₁)))) *
          s ^ (-(kp.β * p2Tilde γ p₁)) ≤ C_mid2)
    (hδ_pos : 0 < δ) (ht₀_gt8 : 8 < t₀)
    {u : ℝ → C₀H n} (hu_cont : ContinuousOn u (Ici 0))
    {uQ : ℝ → LpH n kp.q}
    (huQ_ae : ∀ τ ∈ Ioo 0 t₀, (u τ : HeisenbergGroupN n → ℝ) =ᵐ[volume] uQ τ)
    (huQ_w : ∀ τ ∈ Ioo 0 t₀, τ ^ kp.β * ‖uQ τ‖ ≤ δ)
    {uContR : ℝ → LpH n R}
    (huContR_ae : ∀ τ ∈ Ioo 0 t₀, (u τ : HeisenbergGroupN n → ℝ) =ᵐ[volume] uContR τ)
    (huContR_w : ∀ τ ∈ Ioo 0 t₀, τ ^ (kp.β * θ_R) * ‖uContR τ‖ ≤ δ ^ θ_R) :
    let p₂ := p2Tilde γ p₁
    let b₂_q := kp.β * p₂
    ‖∫ s in (0 : ℝ)..t₀, S₀ n hn (t₀ - s) (hg.compZeroAtInfty kp.hp₂_one hg₀ (u s))‖ ≤
      (C_c0 * c₂ / (1 - b₂_q) + C_c0 * c₂ * C_mid2) * δ ^ p₂ +
      C_c0 * c₂ * ((1 / 2 : ℝ) ^ (1 - (homDimNat n : ℝ) / 2 * (1 / (R / p₂))) /
        (1 - (homDimNat n : ℝ) / 2 * (1 / (R / p₂)))) * δ ^ (p₂ * θ_R) := by
  intro p₂ b₂_q
  let a₂_q : ℝ := (homDimNat n : ℝ) / 2 * (1 / (kp.q / p₂))
  have hp₂₀ : 0 < p₂ := zero_lt_one.trans kp.hp₂_one
  have hc₂ : 0 ≤ c₂ := hg.1
  have ht₀_ge4 : 4 ≤ t₀ := by linarith only [ht₀_gt8]
  have hδp₂_nn : 0 ≤ δ ^ p₂ := Real.rpow_nonneg hδ_pos.le _
  let H₂ : ℝ → C₀H n := fun s ↦ S₀ n hn (t₀ - s) (hg.compZeroAtInfty kp.hp₂_one hg₀ (u s))
  have hH₂_cont : ContinuousOn H₂ (Icc 0 t₀) :=
    (continuous_uncurry_heisenbergHeatSemigroupZeroAtInfty n hn).comp_continuousOn
      ((continuous_const.sub continuous_id).continuousOn.prodMk
        ((continuous_compZeroAtInfty' hg kp.hp₂_one hg₀).comp_continuousOn
          (hu_cont.mono Icc_subset_Ici_self)))
  have hH₂_q : ∀ s ∈ Ioo 0 t₀,
      ‖H₂ s‖ ≤ (C_c0 * c₂ * δ ^ p₂) * ((t₀ - s) ^ (-a₂_q) * s ^ (-b₂_q)) := fun s hs ↦ by
    have hae :
        ((hg.compZeroAtInfty kp.hp₂_one hg₀ (u s) : C₀H n) : HeisenbergGroupN n → ℝ) =ᵐ[volume]
        nemytskiiLpGeneral hg kp.hp₂_one kp.hp₂_lt_q.le hg₀ (uQ s) := by
      filter_upwards [coeFn_nemytskiiLpGeneral hg kp.hp₂_one kp.hp₂_lt_q.le hg₀ (uQ s),
        huQ_ae s hs] with ξ h1 h2
      change g (u s ξ) = _; rw [h1, h2]
    have hdisp := norm_heatSemigroupZeroAtInfty_le_lp hn hdisp_c0 kp.hq₂_div (sub_pos.mpr hs.2)
      _ _ hae
    have hpow := weighted_rpow_le hδ_pos.le hp₂₀.le hs.1 (huQ_w s hs)
    have hsrc : ‖nemytskiiLpGeneral hg kp.hp₂_one kp.hp₂_lt_q.le hg₀ (uQ s)‖ ≤
        c₂ * δ ^ p₂ * s ^ (-b₂_q) :=
      (norm_nemytskiiLpGeneral_le hg kp.hp₂_one kp.hp₂_lt_q.le hg₀ _).trans
        ((mul_le_mul_of_nonneg_left hpow hc₂).trans_eq (by dsimp [b₂_q]; ring))
    have hneg_a : -((homDimNat n : ℝ) / 2) * (1 / (kp.q / p₂)) = -a₂_q := by
      dsimp [a₂_q]; ring
    rw [hneg_a] at hdisp
    have hC1 : 0 ≤ C_c0 * (t₀ - s) ^ (-a₂_q) :=
      mul_nonneg hC_c0_pos.le (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
    exact (hdisp.trans (mul_le_mul_of_nonneg_left hsrc hC1)).trans_eq (by ring)
  have hH₂_tail : ∀ s ∈ Ioo (t₀ - 1 / 2) t₀,
      ‖H₂ s‖ ≤ (C_c0 * c₂ * δ ^ (p₂ * θ_R)) *
        (t₀ - s) ^ (-((homDimNat n : ℝ) / 2 * (1 / (R / p₂)))) := fun s hs ↦ by
    have hs' : s ∈ Ioo 0 t₀ := ⟨by linarith only [hs.1, ht₀_gt8], hs.2⟩
    have hs_ge1 : 1 ≤ s := by linarith only [hs.1, ht₀_gt8]
    have hae :
        ((hg.compZeroAtInfty kp.hp₂_one hg₀ (u s) : C₀H n) : HeisenbergGroupN n → ℝ) =ᵐ[volume]
        nemytskiiLpGeneral hg kp.hp₂_one hp₂_le_R hg₀ (uContR s) := by
      filter_upwards [coeFn_nemytskiiLpGeneral hg kp.hp₂_one hp₂_le_R hg₀ (uContR s),
        huContR_ae s hs'] with ξ h1 h2
      change g (u s ξ) = _; rw [h1, h2]
    have hdisp := norm_heatSemigroupZeroAtInfty_le_lp hn hdisp_c0 hRp₂_ge1 (sub_pos.mpr hs.2)
      _ _ hae
    have hs_rpow : 1 ≤ s ^ (kp.β * θ_R) :=
      Real.one_le_rpow hs_ge1 (mul_pos kp.hβ_pos hθ_pos).le
    have hnorm_R : ‖uContR s‖ ≤ δ ^ θ_R := by
      have hw := huContR_w s hs'
      calc ‖uContR s‖ = 1 * ‖uContR s‖ := (one_mul _).symm
        _ ≤ s ^ (kp.β * θ_R) * ‖uContR s‖ := mul_le_mul_of_nonneg_right hs_rpow (norm_nonneg _)
        _ ≤ δ ^ θ_R := hw
    have hδp : (δ ^ θ_R) ^ p₂ = δ ^ (p₂ * θ_R) := by
      rw [← Real.rpow_mul hδ_pos.le, mul_comm]
    have hsrc : ‖nemytskiiLpGeneral hg kp.hp₂_one hp₂_le_R hg₀ (uContR s)‖ ≤
        c₂ * δ ^ (p₂ * θ_R) :=
      (norm_nemytskiiLpGeneral_le hg kp.hp₂_one hp₂_le_R hg₀ _).trans
        ((mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) hnorm_R hp₂₀.le) hc₂).trans_eq (by rw [hδp]))
    have hneg_a : -((homDimNat n : ℝ) / 2) * (1 / (R / p₂)) =
        -((homDimNat n : ℝ) / 2 * (1 / (R / p₂))) := by ring
    rw [hneg_a] at hdisp
    have hC2 : 0 ≤ C_c0 * (t₀ - s) ^ (-((homDimNat n : ℝ) / 2 * (1 / (R / p₂)))) :=
      mul_nonneg hC_c0_pos.le (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
    exact (hdisp.trans (mul_le_mul_of_nonneg_left hsrc hC2)).trans_eq (by ring)
  obtain ⟨hi_h2, hbd_h2⟩ := integral_Ioo_head_rpow_le ha₂_q_pos.le hb₂_q_lt1
    (by linarith only [hab₂]) (by linarith only [ht₀_gt8] : 2 ≤ t₀)
  obtain ⟨hi_m2, hbd_m2⟩ := hmid2 ht₀_ge4
  obtain ⟨hi_t2, hbd_t2⟩ := integral_Ioo_tail_sub_rpow_le hdisp_Rp₂
    (by linarith only [ht₀_gt8] : 1 ≤ t₀)
  have hsp := norm_intervalIntegral_split3_le ht₀_ge4 hH₂_cont
    (hi_h2.const_mul (C_c0 * c₂ * δ ^ p₂))
    (hi_m2.const_mul (C_c0 * c₂ * δ ^ p₂))
    (hi_t2.const_mul (C_c0 * c₂ * δ ^ (p₂ * θ_R)))
    (fun s hs ↦ hH₂_q s ⟨hs.1, hs.2.trans (by linarith only [ht₀_gt8])⟩)
    (fun s hs ↦ hH₂_q s ⟨by linarith only [hs.1, ht₀_gt8], by linarith only [hs.2]⟩)
    hH₂_tail
  rw [integral_const_mul, integral_const_mul, integral_const_mul, hbd_t2] at hsp
  have hc_q : 0 ≤ C_c0 * c₂ * δ ^ p₂ := mul_nonneg (mul_nonneg hC_c0_pos.le hc₂) hδp₂_nn
  have h1 := mul_le_mul_of_nonneg_left hbd_h2 hc_q
  have h2 := mul_le_mul_of_nonneg_left hbd_m2 hc_q
  calc ‖∫ s in (0 : ℝ)..t₀, H₂ s‖
      ≤ (C_c0 * c₂ * δ ^ p₂) * (1 / (1 - b₂_q)) + (C_c0 * c₂ * δ ^ p₂) * C_mid2 +
          (C_c0 * c₂ * δ ^ (p₂ * θ_R)) * ((1 / 2) ^ (1 - (homDimNat n : ℝ) / 2 *
            (1 / (R / p₂))) / (1 - (homDimNat n : ℝ) / 2 * (1 / (R / p₂)))) := by
        linarith only [hsp, h1, h2]
    _ = (C_c0 * c₂ / (1 - b₂_q) + C_c0 * c₂ * C_mid2) * δ ^ p₂ +
        C_c0 * c₂ * ((1 / 2 : ℝ) ^ (1 - (homDimNat n : ℝ) / 2 * (1 / (R / p₂))) /
          (1 - (homDimNat n : ℝ) / 2 * (1 / (R / p₂)))) * δ ^ (p₂ * θ_R) := by ring

private lemma norm_le_one_of_balanced_kato_params (hn : 1 ≤ n) {c₁ c₂ γ p₁ : ℝ} {f g : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hf₀ : f 0 = 0)
    (hg : IsPowerLipschitz c₂ (p2Tilde γ p₁) g) (hg₀ : g 0 = 0)
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (kp : KatoParams n γ p₁) :
    let p₂ := p2Tilde γ p₁
    let qsc := qScaled n γ p₁ p₂
    ∃ δ_max > 0, ∀ {δ : ℝ}, 0 < δ → δ ≤ δ_max →
      ∃ ε_b > 0, ∀ (u₀ : C₀(HeisenbergGroupN n, ℝ))
        (hu₀_qsc : MemLp (u₀ : HeisenbergGroupN n → ℝ) (ENNReal.ofReal qsc) volume),
        ‖u₀‖ ≤ ε_b → ‖hu₀_qsc.toLp u₀‖ ≤ ε_b →
        let u := maximalGeneralMildSolution hn hf kp.hp₁_one hf₀ hg kp.hp₂_one hg₀ γ u₀
        maximalExistenceTime hn hf kp.hp₁_one hf₀ hg kp.hp₂_one hg₀ γ u₀ = ⊤ →
        IsGlobalGeneralMildSolution hn hf kp.hp₁_one hf₀ hg kp.hp₂_one hg₀ γ u₀ u →
        (∃ uQ : ℝ → Lp ℝ (ENNReal.ofReal kp.q) (volume : Measure (HeisenbergGroupN n)),
          (let _ : Fact (1 ≤ ENNReal.ofReal kp.q) :=
            ⟨by simpa using ENNReal.ofReal_le_ofReal (kp.hqsc_one.le.trans kp.hqsc_lt_q.le)⟩
           AEStronglyMeasurable uQ (volume.restrict (Ioi 0))) ∧
          (∀ t > 0, (u t : HeisenbergGroupN n → ℝ) =ᵐ[volume] uQ t) ∧
          (∀ t > 0, t ^ kp.β * ‖uQ t‖ ≤ δ)) →
        ∀ t ≥ 0, ‖u t‖ ≤ 1 := by
  intro p₂ qsc
  have hQ_pos : 0 < (homDimNat n : ℝ) := by
    change 0 < ((2 * n + 2 : ℕ) : ℝ); positivity
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hp₁₀ : 0 < p₁ := zero_lt_one.trans kp.hp₁_one
  have hp₂₀ : 0 < p₂ := zero_lt_one.trans kp.hp₂_one
  have hp₂_lt_p₁ : p₂ < p₁ := p2Tilde_lt_self hγ₁ kp.hp₁_one
  have hq_pos : 0 < kp.q := (zero_lt_one.trans kp.hqsc_one).trans kp.hqsc_lt_q
  have hq_one : 1 ≤ kp.q := kp.hqsc_one.le.trans kp.hqsc_lt_q.le
  obtain ⟨R, θ_R, hq_lt_R, hp₁_le_R, hp₂_le_R, hR_ge1, hRp₁_ge1, hRp₂_ge1, hdisp_Rp₁,
    hdisp_Rp₂, hθ_eq, hθ_pos, hθ_lt1, hp₁βθ, h_gam_R_lt⟩ :=
    exists_balanced_amp_R hn hγ₀ hγ₁ kp
  obtain ⟨C_c0, hC_c0_pos, hdisp_c0⟩ :=
    exists_norm_heisenbergHeatSemigroupToZeroAtInftyOfMemLp_le hn
  let a₁_q : ℝ := ((homDimNat n : ℝ) / 2) * (1 / (kp.q / p₁))
  let a₂_q : ℝ := ((homDimNat n : ℝ) / 2) * (1 / (kp.q / p₂))
  let b₁_q : ℝ := γ + kp.β * p₁ - 1
  let b₂_q : ℝ := kp.β * p₂
  have ha₁_q_pos : 0 < a₁_q := mul_pos (half_pos hQ_pos)
    (div_pos one_pos (div_pos hq_pos hp₁₀))
  have ha₂_q_pos : 0 < a₂_q := mul_pos (half_pos hQ_pos)
    (div_pos one_pos (div_pos hq_pos hp₂₀))
  have hb₁_q_pos : 0 < b₁_q := by
    have hinv_pos : 0 < 1 / p₁ := div_pos one_pos hp₁₀
    dsimp [b₁_q]; linarith only [kp.hinv_lt_γβp₁, hinv_pos]
  have hb₂_q_pos : 0 < b₂_q := mul_pos kp.hβ_pos hp₂₀
  have h1qsc_pos : 0 < ((homDimNat n : ℝ) / 2) * (1 / qsc) :=
    mul_pos (half_pos hQ_pos) (div_pos one_pos (zero_lt_one.trans kp.hqsc_one))
  have hab₁ : 1 < a₁_q + b₁_q := by
    have heq : a₁_q + b₁_q = ((homDimNat n : ℝ) / 2) * (p₁ / kp.q) + γ + kp.β * p₁ - 1 := by
      dsimp [a₁_q, b₁_q]; rw [one_div_div]; ring
    have hbal := kp.hbal_a₁; rw [kp.ha₁_eq] at hbal
    linarith only [heq, hbal, h1qsc_pos]
  have hab₂ : 1 < a₂_q + b₂_q := by
    have heq : a₂_q + b₂_q = ((homDimNat n : ℝ) / 2) * (p₂ / kp.q) + kp.β * p₂ := by
      dsimp [a₂_q, b₂_q]; rw [one_div_div]
    have hbal := kp.hbal_a₂; rw [kp.ha₂_eq] at hbal
    linarith only [heq, hbal, h1qsc_pos]
  obtain ⟨C_mid1, _, hmid1⟩ := integral_Ioo_mid_sub_rpow_mul_rpow ha₁_q_pos hb₁_q_pos hab₁
  obtain ⟨C_mid2, _, hmid2⟩ := integral_Ioo_mid_sub_rpow_mul_rpow ha₂_q_pos hb₂_q_pos hab₂
  let C_nlq : ℝ := c₁ * ProbabilityTheory.beta (1 - γ) (1 - kp.β * p₁)
  let C_nlR : ℝ := c₁ * ProbabilityTheory.beta (1 - γ) (1 - (kp.β * θ_R) * p₁)
  have hC_nlq : 0 ≤ C_nlq := mul_nonneg hf.1
    (ProbabilityTheory.beta_pos h1γ (by linarith only [kp.hp₁β] : 0 < 1 - kp.β * p₁)).le
  have hC_nlR : 0 ≤ C_nlR := mul_nonneg hf.1
    (ProbabilityTheory.beta_pos h1γ (by linarith only [hp₁βθ] : 0 < 1 - (kp.β * θ_R) * p₁)).le
  have hb₁_q_lt1 : b₁_q < 1 := by
    have hbal := kp.hbal_a₁; dsimp [b₁_q]; linarith only [hbal, kp.ha₁_pos]
  have hb₂_q_lt1 : b₂_q < 1 := by
    have hp₂β := kp.hp₂β; dsimp [b₂_q]; linarith only [hp₂β]
  let K₁_head : ℝ := C_c0 * C_nlq / (1 - b₁_q)
  let K₁_mid : ℝ := C_c0 * C_nlq * C_mid1
  let K₁_tail : ℝ := C_c0 * C_nlR * ((1 / 2) ^ (1 - ((homDimNat n : ℝ) / 2) * (1 / (R / p₁))) /
    (1 - ((homDimNat n : ℝ) / 2) * (1 / (R / p₁))))
  let K₂_head : ℝ := C_c0 * c₂ / (1 - b₂_q)
  let K₂_mid : ℝ := C_c0 * c₂ * C_mid2
  let K₂_tail : ℝ := C_c0 * c₂ * ((1 / 2) ^ (1 - ((homDimNat n : ℝ) / 2) * (1 / (R / p₂))) /
    (1 - ((homDimNat n : ℝ) / 2) * (1 / (R / p₂))))
  have hC_mid1_nn : 0 ≤ C_mid1 := by
    have := (hmid1 (le_refl 4)).1; exact (hmid1 (le_refl 4)).2.trans' (setIntegral_nonneg
      measurableSet_Ioo fun s hs ↦ mul_nonneg (Real.rpow_nonneg (by linarith only [hs.2]) _)
        (Real.rpow_nonneg (by linarith only [hs.1]) _))
  have hC_mid2_nn : 0 ≤ C_mid2 := by
    exact (hmid2 (le_refl 4)).2.trans' (setIntegral_nonneg
      measurableSet_Ioo fun s hs ↦ mul_nonneg (Real.rpow_nonneg (by linarith only [hs.2]) _)
        (Real.rpow_nonneg (by linarith only [hs.1]) _))
  have hK1h : 0 ≤ K₁_head := div_nonneg (mul_nonneg hC_c0_pos.le hC_nlq) (sub_pos.mpr hb₁_q_lt1).le
  have hK1m : 0 ≤ K₁_mid := mul_nonneg (mul_nonneg hC_c0_pos.le hC_nlq) hC_mid1_nn
  have hK1t : 0 ≤ K₁_tail := mul_nonneg (mul_nonneg hC_c0_pos.le hC_nlR)
    (div_nonneg (Real.rpow_nonneg (by norm_num) _) (sub_pos.mpr hdisp_Rp₁).le)
  have hK2h : 0 ≤ K₂_head := div_nonneg (mul_nonneg hC_c0_pos.le hg.1) (sub_pos.mpr hb₂_q_lt1).le
  have hK2m : 0 ≤ K₂_mid := mul_nonneg (mul_nonneg hC_c0_pos.le hg.1) hC_mid2_nn
  have hK2t : 0 ≤ K₂_tail := mul_nonneg (mul_nonneg hC_c0_pos.le hg.1)
    (div_nonneg (Real.rpow_nonneg (by norm_num) _) (sub_pos.mpr hdisp_Rp₂).le)
  let M_K : ℝ := K₁_head + K₁_mid + K₂_head + K₂_mid + K₁_tail + K₂_tail + 1
  have hMK : 0 < M_K := by dsimp [M_K]; linarith only [hK1h, hK1m, hK1t, hK2h, hK2m, hK2t]
  let exp_min : ℝ := min p₂ (p₂ * θ_R)
  have hexp_pos : 0 < exp_min := lt_min hp₂₀ (mul_pos hp₂₀ hθ_pos)
  let δ_max : ℝ := min 1 ((1 / (4 * M_K)) ^ (exp_min⁻¹))
  have hδ_max_pos : 0 < δ_max :=
    lt_min zero_lt_one (Real.rpow_pos_of_pos (div_pos one_pos (mul_pos (by norm_num) hMK)) _)
  obtain ⟨ε_8, hε8_pos, h_eight⟩ :=
    norm_le_two_mul_on_Icc_eight hn hf kp.hp₁_one hf₀ hg kp.hp₂_one hg₀ hγ₁
  refine ⟨δ_max, hδ_max_pos, fun {δ} hδ_pos hδ_le ↦ ?_⟩
  have hδ_le1 : δ ≤ 1 := hδ_le.trans (min_le_left _ _)
  have hδ_exp : δ ^ exp_min ≤ 1 / (4 * M_K) := by
    calc δ ^ exp_min ≤ ((1 / (4 * M_K)) ^ (exp_min⁻¹)) ^ exp_min :=
          Real.rpow_le_rpow hδ_pos.le (hδ_le.trans (min_le_right _ _)) hexp_pos.le
      _ = 1 / (4 * M_K) := Real.rpow_inv_rpow
          (div_nonneg zero_le_one (mul_pos (by norm_num) hMK).le) hexp_pos.ne'
  have hδ_rpow_le : ∀ {e : ℝ}, exp_min ≤ e → δ ^ e ≤ 1 / (4 * M_K) := fun he ↦
    (Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ_le1 he).trans hδ_exp
  have hδ_sum : (K₁_head + K₁_mid) * δ ^ p₁ + (K₂_head + K₂_mid) * δ ^ p₂ +
      K₁_tail * δ ^ (p₁ * θ_R) + K₂_tail * δ ^ (p₂ * θ_R) ≤ 1 / 4 := by
    have h1 : δ ^ p₁ ≤ 1 / (4 * M_K) := hδ_rpow_le ((min_le_left _ _).trans hp₂_lt_p₁.le)
    have h2 : δ ^ p₂ ≤ 1 / (4 * M_K) := hδ_rpow_le (min_le_left _ _)
    have h3 : δ ^ (p₁ * θ_R) ≤ 1 / (4 * M_K) :=
      hδ_rpow_le ((min_le_right _ _).trans (mul_le_mul_of_nonneg_right hp₂_lt_p₁.le hθ_pos.le))
    have h4 : δ ^ (p₂ * θ_R) ≤ 1 / (4 * M_K) := hδ_rpow_le (min_le_right _ _)
    have hb1 : 0 ≤ K₁_head + K₁_mid := add_nonneg hK1h hK1m
    have hb2 : 0 ≤ K₂_head + K₂_mid := add_nonneg hK2h hK2m
    calc (K₁_head + K₁_mid) * δ ^ p₁ + (K₂_head + K₂_mid) * δ ^ p₂ +
          K₁_tail * δ ^ (p₁ * θ_R) + K₂_tail * δ ^ (p₂ * θ_R)
        ≤ (K₁_head + K₁_mid) * (1 / (4 * M_K)) + (K₂_head + K₂_mid) * (1 / (4 * M_K)) +
            K₁_tail * (1 / (4 * M_K)) + K₂_tail * (1 / (4 * M_K)) := by gcongr
      _ = (K₁_head + K₁_mid + K₂_head + K₂_mid + K₁_tail + K₂_tail) / (4 * M_K) := by ring
      _ ≤ M_K / (4 * M_K) := div_le_div_of_nonneg_right (by dsimp [M_K]; linarith only [])
          (mul_pos (by norm_num) hMK).le
      _ = 1 / 4 := by field_simp [hMK.ne']
  let ε_0 : ℝ := 1 / (4 * C_c0 + 1)
  let ε_b : ℝ := min (min ε_8 (1 / 4)) ε_0
  have hε0_pos : 0 < ε_0 := div_pos one_pos (by linarith only [hC_c0_pos])
  have hεb_pos : 0 < ε_b := lt_min (lt_min hε8_pos (by norm_num)) hε0_pos
  refine ⟨ε_b, hεb_pos, fun u₀ hu₀_qsc hu₀_c0 hu₀_qsc_le hTmax hglob ⟨uQ, huQ_m, huQ_ae,
      huQ_w⟩ ↦ ?_⟩
  let u := maximalGeneralMildSolution hn hf kp.hp₁_one hf₀ hg kp.hp₂_one hg₀ γ u₀
  have hu_cont : ContinuousOn u (Ici 0) := hglob.1
  have hu_le_8 : ∀ t ∈ Icc (0 : ℝ) 8, ‖u t‖ ≤ 2 * ε_b :=
    h_eight hεb_pos ((min_le_left _ _).trans (min_le_left _ _)) u₀ hu₀_c0 u hu_cont hglob.2
  have h2ε_le_half : 2 * ε_b ≤ 1 / 2 := by
    have hεb_le14 : ε_b ≤ 1 / 4 := (min_le_left _ _).trans (min_le_right _ _)
    linarith only [hεb_le14]
  intro t ht
  by_contra! hgt
  let S_all : Set ℝ := {s ∈ Ici (0 : ℝ) | 1 ≤ ‖u s‖}
  have hS_ne : S_all.Nonempty := ⟨t, ht, hgt.le⟩
  have hS_closed : IsClosed S_all :=
    hu_cont.norm.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici
  let t₀ : ℝ := sInf S_all
  have ht₀_mem : t₀ ∈ S_all := hS_closed.csInf_mem hS_ne ⟨0, fun _ hx ↦ hx.1⟩
  have ht₀_gt8 : 8 < t₀ := by
    by_contra! hle8
    have hle2ε := hu_le_8 t₀ ⟨ht₀_mem.1, hle8⟩
    linarith only [ht₀_mem.2, hle2ε, h2ε_le_half]
  have ht₀_pos : 0 < t₀ := by linarith only [ht₀_gt8]
  have h_bdd_ico : ∀ s ∈ Ico 0 t₀, ‖u s‖ ≤ 1 := fun s hs ↦ by
    by_contra! hs_gt
    exact absurd (csInf_le (s := S_all) ⟨0, fun _ hx ↦ hx.1⟩ ⟨hs.1, hs_gt.le⟩) (not_le.mpr hs.2)
  have ht₀_le1 : ‖u t₀‖ ≤ 1 := by
    have hne : (𝓝[Ico 0 t₀] t₀).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico ht₀_pos.ne]
      exact ⟨ht₀_pos.le, le_rfl⟩
    have hc : Tendsto (fun s ↦ ‖u s‖) (𝓝[Ico 0 t₀] t₀) (𝓝 ‖u t₀‖) :=
      (hu_cont.norm.continuousWithinAt ht₀_mem.1).mono_left (nhdsWithin_mono t₀ fun _ h ↦ h.1)
    exact le_of_tendsto hc (eventually_nhdsWithin_of_forall h_bdd_ico)
  have hu_le1 : ∀ s ∈ Icc 0 t₀, ‖u s‖ ≤ 1 := fun s hs ↦ by
    rcases hs.2.eq_or_lt with rfl | hs_lt
    · exact ht₀_le1
    · exact h_bdd_ico s ⟨hs.1, hs_lt⟩
  have : Fact (1 ≤ ENNReal.ofReal kp.q) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq_one⟩
  have : Fact (1 ≤ ENNReal.ofReal (kp.q / p₁)) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal kp.hq₁_div⟩
  have : Fact (1 ≤ ENNReal.ofReal (kp.q / p₂)) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal kp.hq₂_div⟩
  have : Fact (1 ≤ ENNReal.ofReal R) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hR_ge1⟩
  have : Fact (1 ≤ ENNReal.ofReal (R / p₁)) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hRp₁_ge1⟩
  have : Fact (1 ≤ ENNReal.ofReal (R / p₂)) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hRp₂_ge1⟩
  have hu₀_q : MemLp (u₀ : HeisenbergGroupN n → ℝ) (ENNReal.ofReal kp.q) volume :=
    memLp_of_memLp_of_zeroAtInfty u₀ (zero_lt_one.trans kp.hqsc_one) kp.hqsc_lt_q.le hu₀_qsc
  have hu₀_R : MemLp (u₀ : HeisenbergGroupN n → ℝ) (ENNReal.ofReal R) volume :=
    memLp_of_memLp_of_zeroAtInfty u₀ (zero_lt_one.trans kp.hqsc_one)
      (kp.hqsc_lt_q.le.trans hq_lt_R.le) hu₀_qsc
  obtain ⟨-, uContQ, huContQ_cont, huContQ_ae⟩ :=
    memLp_and_continuousOn_lp_maximalGeneralMildSolution hn hf kp.hp₁_one hf₀ hg kp.hp₂_one
      hg₀ hγ₁ hq_one hu₀_q
  obtain ⟨-, uContR, huContR_cont, huContR_ae⟩ :=
    memLp_and_continuousOn_lp_maximalGeneralMildSolution hn hf kp.hp₁_one hf₀ hg kp.hp₂_one
      hg₀ hγ₁ hR_ge1 hu₀_R
  have hsub_t0 : Icc 0 t₀ ⊆ {s : ℝ | 0 ≤ s ∧ ENNReal.ofReal s <
      maximalExistenceTime hn hf kp.hp₁_one hf₀ hg kp.hp₂_one hg₀ γ u₀} := fun s hs ↦
    ⟨hs.1, by rw [hTmax]; exact ENNReal.ofReal_lt_top⟩
  obtain ⟨M_q₀, hMq₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (huContQ_cont.mono hsub_t0)
  let M_q : ℝ := max M_q₀ 0
  have hMq : 0 ≤ M_q := le_max_right _ _
  have huQ_eq_cont : ∀ τ ∈ Ioo 0 t₀, uQ τ = uContQ τ := fun τ hτ ↦ Lp.ext
    ((huQ_ae τ hτ.1).symm.trans (huContQ_ae τ hτ.1.le (hsub_t0 ⟨hτ.1.le, hτ.2.le⟩).2))
  have huQ_bdd : ∀ τ ∈ Ioo 0 t₀, ‖uQ τ‖ ≤ M_q := fun τ hτ ↦ by
    rw [huQ_eq_cont τ hτ]; exact (hMq₀ τ ⟨hτ.1.le, hτ.2.le⟩).trans (le_max_left _ _)
  obtain ⟨M_R₀, hMR₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (huContR_cont.mono hsub_t0)
  let M_R : ℝ := max M_R₀ 0
  have hMR : 0 ≤ M_R := le_max_right _ _
  have huContR_bdd : ∀ τ ∈ Ioo 0 t₀, ‖uContR τ‖ ≤ M_R := fun τ hτ ↦
    (hMR₀ τ ⟨hτ.1.le, hτ.2.le⟩).trans (le_max_left _ _)
  have huContR_ae_ioo : ∀ τ ∈ Ioo 0 t₀, (u τ : HeisenbergGroupN n → ℝ) =ᵐ[volume] uContR τ :=
    fun τ hτ ↦ huContR_ae τ hτ.1.le (hsub_t0 ⟨hτ.1.le, hτ.2.le⟩).2
  have huContR_w : ∀ τ ∈ Ioo 0 t₀, τ ^ (kp.β * θ_R) * ‖uContR τ‖ ≤ δ ^ θ_R := fun τ hτ ↦ by
    have huτ_memQ : MemLp (u τ : HeisenbergGroupN n → ℝ) (ENNReal.ofReal kp.q) volume :=
      (Lp.memLp (uQ τ)).ae_eq (huQ_ae τ hτ.1).symm
    have hinterp := eLpNorm_interpolation_of_zeroAtInfty (u τ) hq_pos hq_lt_R.le huτ_memQ
    have hnR : ‖uContR τ‖ =
        (eLpNorm (u τ : HeisenbergGroupN n → ℝ) (ENNReal.ofReal R) volume).toReal := by
      rw [Lp.norm_def,
        eLpNorm_congr_ae (huContR_ae τ hτ.1.le (hsub_t0 ⟨hτ.1.le, hτ.2.le⟩).2).symm]
    have hnQ : ‖uQ τ‖ =
        (eLpNorm (u τ : HeisenbergGroupN n → ℝ) (ENNReal.ofReal kp.q) volume).toReal := by
      rw [Lp.norm_def, eLpNorm_congr_ae (huQ_ae τ hτ.1).symm]
    rw [← hnR, ← hnQ] at hinterp
    rw [← hθ_eq] at hinterp
    have h1θ : 0 ≤ 1 - θ_R := sub_nonneg.mpr hθ_lt1.le
    have hu_pow : ‖u τ‖ ^ (1 - θ_R) ≤ 1 :=
      Real.rpow_le_one (norm_nonneg _) (hu_le1 τ ⟨hτ.1.le, hτ.2.le⟩) h1θ
    have hR_le_Q : ‖uContR τ‖ ≤ ‖uQ τ‖ ^ θ_R :=
      hinterp.trans (mul_le_of_le_one_right (Real.rpow_nonneg (norm_nonneg _) _) hu_pow)
    calc τ ^ (kp.β * θ_R) * ‖uContR τ‖
        ≤ (τ ^ kp.β) ^ θ_R * ‖uQ τ‖ ^ θ_R := by
          rw [← Real.rpow_mul hτ.1.le]
          exact mul_le_mul_of_nonneg_left hR_le_Q (Real.rpow_nonneg hτ.1.le _)
      _ = (τ ^ kp.β * ‖uQ τ‖) ^ θ_R :=
          (Real.mul_rpow (Real.rpow_nonneg hτ.1.le _) (norm_nonneg _)).symm
      _ ≤ δ ^ θ_R :=
          Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg hτ.1.le _) (norm_nonneg _))
            (huQ_w τ hτ.1) hθ_pos.le
  have h0_le : ‖S₀ n hn t₀ u₀‖ ≤ 1 / 4 := by
    have : Fact (1 ≤ ENNReal.ofReal qsc) := ⟨by simpa using ENNReal.ofReal_le_ofReal kp.hqsc_one.le⟩
    have hdisp := norm_heatSemigroupZeroAtInfty_le_lp hn hdisp_c0 kp.hqsc_one.le ht₀_pos
      u₀ (hu₀_qsc.toLp u₀) hu₀_qsc.coeFn_toLp.symm
    have hqsc_pos : 0 < qsc := zero_lt_one.trans kp.hqsc_one
    have hexp_nonpos : -((homDimNat n : ℝ) / 2) * (1 / qsc) ≤ 0 := by
      rw [neg_mul, neg_nonpos]; positivity
    have ht_pow : t₀ ^ (-((homDimNat n : ℝ) / 2) * (1 / qsc)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (le_trans (by norm_num) ht₀_gt8.le) hexp_nonpos
    have h4C : 0 < 4 * C_c0 + 1 := by linarith only [hC_c0_pos]
    have h0_1 : C_c0 * t₀ ^ (-((homDimNat n : ℝ) / 2) * (1 / qsc)) * ‖hu₀_qsc.toLp u₀‖ ≤
        C_c0 * 1 * ε_b :=
      mul_le_mul (mul_le_mul_of_nonneg_left ht_pow hC_c0_pos.le)
        hu₀_qsc_le (norm_nonneg _) (mul_nonneg hC_c0_pos.le zero_le_one)
    have h0_2 : C_c0 * 1 * ε_b ≤ C_c0 * (1 / (4 * C_c0 + 1)) := by
      rw [mul_one]; exact mul_le_mul_of_nonneg_left (min_le_right _ _) hC_c0_pos.le
    have h0_3 : C_c0 * (1 / (4 * C_c0 + 1)) ≤ 1 / 4 := by
      rw [mul_one_div, div_le_iff₀ h4C]; linarith only [hC_c0_pos]
    exact hdisp.trans ((h0_1.trans h0_2).trans h0_3)
  have huQ_m_t0 : AEStronglyMeasurable uQ (volume.restrict (Ioo 0 t₀)) :=
    huQ_m.mono_measure (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl)
  have huR_m_t0 : AEStronglyMeasurable uContR (volume.restrict (Ioo 0 t₀)) :=
    (huContR_cont.mono (Ioo_subset_Icc_self.trans hsub_t0)).aestronglyMeasurable measurableSet_Ioo
  have h_nl_le := norm_duhamel_nonlocal_tail_le hn hf hf₀ hγ₁ kp hp₁_le_R hRp₁_ge1 hdisp_Rp₁
    hp₁βθ h_gam_R_lt hC_c0_pos hdisp_c0 ha₁_q_pos hb₁_q_lt1 hab₁ hmid1 hδ_pos ht₀_gt8 hu_cont
    hMq huQ_m_t0 huQ_bdd (fun τ hτ ↦ huQ_ae τ hτ.1) (fun τ hτ ↦ huQ_w τ hτ.1) hMR huR_m_t0
    huContR_bdd huContR_ae_ioo huContR_w
  have h_loc_le := norm_duhamel_local_tail_le hn hg hg₀ kp hp₂_le_R hRp₂_ge1 hdisp_Rp₂
    hθ_pos hC_c0_pos hdisp_c0 ha₂_q_pos hb₂_q_lt1 hab₂ hmid2 hδ_pos ht₀_gt8 hu_cont
    (fun τ hτ ↦ huQ_ae τ hτ.1) (fun τ hτ ↦ huQ_w τ hτ.1) huContR_ae_ioo huContR_w
  have hu_t0_eq := (hglob.2 t₀ ht₀_pos).2 t₀ ⟨ht₀_pos.le, le_rfl⟩
  rw [duhamelOperator_def] at hu_t0_eq
  have hu_norm_lt : ‖u t₀‖ ≤ 1 / 2 := by
    have htri : ‖u t₀‖ ≤ ‖S₀ n hn t₀ u₀‖ +
        ‖∫ s in (0 : ℝ)..t₀, S₀ n hn (t₀ - s) (memoryTerm hf kp.hp₁_one hf₀ γ u s)‖ +
        ‖∫ s in (0 : ℝ)..t₀, S₀ n hn (t₀ - s) (hg.compZeroAtInfty kp.hp₂_one hg₀ (u s))‖ := by
      change ‖maximalGeneralMildSolution hn hf kp.hp₁_one hf₀ hg kp.hp₂_one hg₀ γ u₀ t₀‖ ≤
        ‖heisenbergHeatSemigroupZeroAtInfty n hn t₀ u₀‖ +
        ‖∫ s in (0 : ℝ)..t₀, heisenbergHeatSemigroupZeroAtInfty n hn (t₀ - s)
          (memoryTerm hf kp.hp₁_one hf₀ γ
            (maximalGeneralMildSolution hn hf kp.hp₁_one hf₀ hg kp.hp₂_one hg₀ γ u₀) s)‖ +
        ‖∫ s in (0 : ℝ)..t₀, heisenbergHeatSemigroupZeroAtInfty n hn (t₀ - s)
          (hg.compZeroAtInfty kp.hp₂_one hg₀
            (maximalGeneralMildSolution hn hf kp.hp₁_one hf₀ hg kp.hp₂_one hg₀ γ u₀ s))‖
      rw [hu_t0_eq]
      exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    dsimp only [K₁_head, K₁_mid, K₁_tail, K₂_head, K₂_mid, K₂_tail] at hδ_sum
    linarith only [htri, h0_le, h_nl_le, h_loc_le, hδ_sum]
  linarith only [hu_norm_lt, ht₀_mem.2]

/-- **Balanced-line global existence with uniform $C_0$-amplitude bound**: on $p_2 = \tilde{p}_2$,
if both $\|u_0\|_{C_0}$ and $\|u_0\|_{L^{q_{\mathrm{sc}}}}$ are sufficiently small, the global
solution stays in the unit $C_0$ ball ($\forall t \ge 0, \|u(t)\|_{C_0} \le 1$) and persists in
$C([0, \infty), L^{q_{\mathrm{sc}}}(\mathbf{H}_n))$ (`FK22072025.tex`, Section 3
`\eqref{vn1}`–`\eqref{vn2}` and Theorem 1.3 `\label{global1}`). -/
theorem global_existence_balanced_bounded_general (hn : 1 ≤ n) {c₁ c₂ γ p₁ : ℝ} {f g : ℝ → ℝ}
    (hf : IsPowerLipschitz c₁ p₁ f) (hf₀ : f 0 = 0)
    (hg : IsPowerLipschitz c₂ (p2Tilde γ p₁) g) (hg₀ : g 0 = 0)
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hp₁ : p1Star n γ < p₁) :
    let p₂ := p2Tilde γ p₁
    let qsc := qScaled n γ p₁ p₂
    ∃ ε₀ > 0, ∀ (u₀ : C₀(HeisenbergGroupN n, ℝ))
      (hu₀_qsc : MemLp (u₀ : HeisenbergGroupN n → ℝ) (ENNReal.ofReal qsc) volume),
      ‖u₀‖ ≤ ε₀ → ‖hu₀_qsc.toLp u₀‖ ≤ ε₀ →
      let hp₁_one := (one_lt_p1Star hn hγ₀ hγ₁).trans hp₁
      let hp₂_one := one_lt_p2Tilde (by linarith : γ < 2) hp₁_one
      let Tmax := maximalExistenceTime hn hf hp₁_one hf₀ hg hp₂_one hg₀ γ u₀
      let u := maximalGeneralMildSolution hn hf hp₁_one hf₀ hg hp₂_one hg₀ γ u₀
      Tmax = ⊤ ∧
      IsGlobalGeneralMildSolution hn hf hp₁_one hf₀ hg hp₂_one hg₀ γ u₀ u ∧
      (∀ v : ℝ → C₀(HeisenbergGroupN n, ℝ),
        IsGlobalGeneralMildSolution hn hf hp₁_one hf₀ hg hp₂_one hg₀ γ u₀ v →
        ∀ t ≥ 0, v t = u t) ∧
      (∀ t ≥ 0, ‖u t‖ ≤ 1) ∧
      ∃ uQsc : ℝ → Lp ℝ (ENNReal.ofReal qsc) (volume : Measure (HeisenbergGroupN n)),
        (let _ : Fact (1 ≤ ENNReal.ofReal qsc) := ⟨by
          simpa using ENNReal.ofReal_le_ofReal (one_lt_qScaled hn hγ₀ hγ₁ hp₁
            ((p1Star_lt_iff_p2StarStar_lt_p2Tilde hn hγ₀ hγ₁).mp hp₁)).le⟩
         ContinuousOn uQsc (Ici 0)) ∧
        (∀ t ≥ 0, (u t : HeisenbergGroupN n → ℝ) =ᵐ[volume] uQsc t) ∧
        (∀ t ≥ 0, MemLp (u t : HeisenbergGroupN n → ℝ) (ENNReal.ofReal qsc) volume) := by
  intro p₂ qsc
  obtain ⟨kp⟩ := exists_katoParams hn hγ₀ hγ₁ hp₁
  have : Fact (1 ≤ ENNReal.ofReal kp.q) := ⟨by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (kp.hqsc_one.le.trans kp.hqsc_lt_q.le)⟩
  obtain ⟨δ_max, hδ_max_pos, hamp⟩ :=
    norm_le_one_of_balanced_kato_params hn hf hf₀ hg hg₀ hγ₀ hγ₁ kp
  obtain ⟨δ, hδ_pos, hδ_le, ε₁, hε₁_pos, hboot⟩ :=
    global_existence_balanced_kato_general hn hf hf₀ hg hg₀ hγ₁ kp hδ_max_pos
  obtain ⟨ε_b, hεb_pos, hnorm⟩ := hamp hδ_pos hδ_le
  refine ⟨min ε₁ ε_b, lt_min hε₁_pos hεb_pos, fun u₀ hu₀_qsc hu₀_c0 hu₀_qsc_le ↦ ?_⟩
  obtain ⟨hTmax, hglob, huniq, hQ, hQsc⟩ :=
    hboot u₀ hu₀_qsc (hu₀_qsc_le.trans (min_le_left _ _))
  obtain ⟨uQ, huQ_m, huQ_ae, huQ_w, -⟩ := hQ
  obtain ⟨uQsc, hcont_qsc, hae_qsc, -, hmem_qsc⟩ := hQsc
  have hbdd1 := hnorm u₀ hu₀_qsc (hu₀_c0.trans (min_le_right _ _))
    (hu₀_qsc_le.trans (min_le_right _ _)) hTmax hglob ⟨uQ, huQ_m, huQ_ae, huQ_w⟩
  exact ⟨hTmax, hglob, huniq, hbdd1, uQsc, hcont_qsc, hae_qsc, hmem_qsc⟩

end BalancedAmplitude

end Papers.arxiv_2507_16411
