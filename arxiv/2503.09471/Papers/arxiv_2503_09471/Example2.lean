module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Atamas, Sergey Dashkovskiy, Vitalii
   Slynko, "Integral gains for non-autonomous Wazewski systems", arXiv:2503.09471,
   https://arxiv.org/abs/2503.09471. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_09471/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2503_09471.StabilityCriteria

import PaperLib.LinearAlgebra.Matrix.SmallGain
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Example 2: Unbounded Pulse Interconnection and Infinite-Dimensional Instantiation

Formalizes Section V (`\label{ex2}`, `\eqref{Example2}`, `main.tex` lines 610–701) and the
infinite-dimensional remark (`main.tex` line 704) of Atamas, Dashkovskiy, and Slynko
(`arXiv:2503.09471v1`): unbounded pulse coupling `pulsePsi`, Wazewski and decoupled exponential
bounds for `pulseBlockOp`, constant weights `phiWeight = gWeight = 1 / (2 νᵢ)`, strict upper
bound `integralGainMatrix < pulseGainUpperMatrix`, gap-constancy, Perron monotonicity, limit
matrix `pulseGainLimitMatrix`, asymptotic stability `pulse_asymptoticallyStable`, and the
infinite-dimensional `LorentzL2` instantiation (`ProperCone.secondOrderCone`).

## Main declarations

* `Papers.arxiv_2503_09471.pulsePsi`, `Papers.arxiv_2503_09471.pulseA11`,
  `Papers.arxiv_2503_09471.pulseA22`, `Papers.arxiv_2503_09471.pulseA12`,
  `Papers.arxiv_2503_09471.pulseA21`, `Papers.arxiv_2503_09471.pulseBlockOp`,
  `Papers.arxiv_2503_09471.pulseGainUpperMatrix`,
  `Papers.arxiv_2503_09471.pulseGainLimitMatrix`,
  `Papers.arxiv_2503_09471.perronRoot_fin_two_mono_of_nonneg`,
  `Papers.arxiv_2503_09471.pulse_asymptoticallyStable`,
  `Papers.arxiv_2503_09471.LorentzL2`, `Papers.arxiv_2503_09471.pulseLorentzBlockOp`,
  `Papers.arxiv_2503_09471.not_finiteDimensional_lorentzL2`,
  `Papers.arxiv_2503_09471.pulseLorentz_isWazewskiSystem`,
  `Papers.arxiv_2503_09471.pulseLorentz_mainTheorem_estimate`,
  `Papers.arxiv_2503_09471.pulseLorentz_isAsymptoticallyStable`.

## Source correspondence

* `main.tex` lines 614–699 (`\eqref{Example2}`): `pulsePsi`, `pulseBlockOp`,
  `pulseGainUpperMatrix`, `pulseGainLimitMatrix`,
  `integralGainMatrix_pulse_lt_pulseGainUpperMatrix`, `integralGainMatrix_pulse_eq_of_mem_gap`,
  `integralGainMatrix_pulse_eq_of_mem_Ico_zero_two`, `tendsto_pulseGainUpperMatrix`,
  `pulseGainLimitMatrix_det`, `perronRoot_pulseGainLimitMatrix_eq_trace`,
  `perronRoot_pulseGainLimitMatrix_lt_one_iff`, `pulse_asymptoticallyStable`.
* `main.tex` line 704: `LorentzL2`, `not_finiteDimensional_lorentzL2`, `pulseLorentzBlockOp`,
  `pulseLorentz_isWazewskiSystem`, `pulseLorentz_mainTheorem_estimate`,
  `pulseLorentz_isAsymptoticallyStable`.

## Formalization notes

* In `main.tex` line 648, the TikZ figure includes `\draw[thick,-] (1,1) -- (2,1);` over `[1, 2]`,
  a plot illustration discrepancy against Eq. (624–628) (where `\psi(t) = 0` on `[0, 2)`).
* In `main.tex` lines 661–670, the displayed formulas write `=` for the upper-bound matrix entries
  `\Pi_1^*(t_0)` (`pulseGainUpperMatrix`). In fact `integralGainMatrix < pulseGainUpperMatrix`
  holds strictly for all `ν₁, ν₂, a₁, a₂ > 0` and `t₀ ≥ 0`, because on each pulse `[n, n + 1/n)`
  the same-pulse contribution averages to at most `1 / 2`, yielding a strict factor
  `(1 + e^{-(\nu_1 + \nu_2)}) / 2 < 1`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace Matrix NNReal ENNReal Pointwise

namespace Papers.arxiv_2503_09471

/-! ### 1. Unbounded Pulse Function `\psi(t)` and Exponential Tail Integrals -/

section PulseFunction

/-- Unbounded pulse coupling function `\psi(t)` (`main.tex` lines 624–628): equals `n` on
`[n, n + 1/n)` for `n ≥ 2` and `0` elsewhere. (TikZ line 648 `(1,1)--(2,1)` is a plot
illustration discrepancy not affecting `main.tex` lines 624–628.) -/
@[expose] noncomputable def pulsePsi (t : ℝ) : ℝ :=
  if 2 ≤ ⌊t⌋₊ ∧ t < (⌊t⌋₊ : ℝ) + (⌊t⌋₊ : ℝ)⁻¹ then (⌊t⌋₊ : ℝ) else 0

theorem pulsePsi_def (t : ℝ) :
    pulsePsi t =
      if 2 ≤ ⌊t⌋₊ ∧ t < (⌊t⌋₊ : ℝ) + (⌊t⌋₊ : ℝ)⁻¹ then (⌊t⌋₊ : ℝ) else 0 := rfl

theorem pulsePsi_nonneg (t : ℝ) : 0 ≤ pulsePsi t := by
  rw [pulsePsi_def]; split_ifs <;> positivity

theorem pulsePsi_le_max_zero (t : ℝ) : pulsePsi t ≤ max t 0 := by
  rw [pulsePsi_def]; split_ifs with h
  · have ht0 : 0 ≤ t := by by_contra! hlt; rw [Nat.floor_of_nonpos hlt.le] at h; omega
    exact (Nat.floor_le ht0).trans (le_max_left t 0)
  · exact le_max_right t 0

theorem pulsePsi_eq_zero_of_lt_two {t : ℝ} (ht : t < 2) : pulsePsi t = 0 := by
  rw [pulsePsi_def]; split_ifs with h
  · exfalso; rcases le_or_gt 0 t with ht0 | ht0
    · exact absurd ((Nat.floor_lt ht0).mpr (by norm_num; exact ht)) (not_lt.mpr h.1)
    · rw [Nat.floor_of_nonpos ht0.le] at h; omega
  · rfl

theorem pulsePsi_eq_of_mem_Ico {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht₁ : (n : ℝ) ≤ t)
    (ht₂ : t < (n : ℝ) + (n : ℝ)⁻¹) : pulsePsi t = n := by
  have hinv : (n : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < n))
  have hfl : ⌊t⌋₊ = n :=
    (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg n) ht₁)).mpr ⟨ht₁, by linarith⟩
  simp only [pulsePsi_def, hfl, hn, ht₂, and_self, ↓reduceIte]

theorem pulsePsi_eq_zero_of_mem_gap {n : ℕ} (hn : 2 ≤ n) {t : ℝ}
    (ht₁ : (n : ℝ) + (n : ℝ)⁻¹ ≤ t) (ht₂ : t < (n : ℝ) + 1) : pulsePsi t = 0 := by
  have hfl : ⌊t⌋₊ = n := (Nat.floor_eq_iff (le_trans (by positivity) ht₁)).mpr
    ⟨by linarith [show (0 : ℝ) ≤ (n : ℝ)⁻¹ by positivity], ht₂⟩
  simp only [pulsePsi_def, hfl, not_lt.mpr ht₁, and_false, ↓reduceIte]

theorem measurable_pulsePsi : Measurable pulsePsi := by
  have hfl : Measurable (fun t : ℝ ↦ ⌊t⌋₊) := Monotone.measurable Nat.floor_mono
  have hflr : Measurable (fun t : ℝ ↦ (⌊t⌋₊ : ℝ)) := measurable_from_top.comp hfl
  rw [show pulsePsi = fun t ↦ if 2 ≤ ⌊t⌋₊ ∧ t < (⌊t⌋₊ : ℝ) + (⌊t⌋₊ : ℝ)⁻¹ then
      (⌊t⌋₊ : ℝ) else 0 from funext pulsePsi_def]
  exact Measurable.ite ((measurableSet_le measurable_const hfl).inter
    (measurableSet_lt measurable_id (hflr.add hflr.inv))) hflr measurable_const

theorem isLocBochnerIntegrableFrom_pulsePsi : IsLocBochnerIntegrableFrom 0 pulsePsi := by
  intro a b _ _
  have hm := measurable_pulsePsi.aestronglyMeasurable (μ := volume.restrict (Icc a b))
  refine ⟨hm, (integrableOn_const (C := max b 0) (hs := measure_Icc_lt_top.ne)).mono' hm.norm ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (pulsePsi_nonneg s)]
  exact (pulsePsi_le_max_zero s).trans (max_le_max hs.2 le_rfl)

private lemma hasDerivAt_neg_exp_div {c : ℝ} (hc : 0 < c) (s : ℝ) :
    HasDerivAt (fun r ↦ -Real.exp (-c * r) / c) (Real.exp (-c * s)) s :=
  ((((hasDerivAt_id s).const_mul (-c)).exp.neg).div_const c).congr_deriv
    (by simp only [id_eq]; field_simp [hc.ne'])

private lemma integrableOn_Ioi_exp_neg_mul {c : ℝ} (hc : 0 < c) (a : ℝ) :
    IntegrableOn (fun s ↦ Real.exp (-c * s)) (Ioi a) := by
  have hcont : Continuous (fun s : ℝ ↦ Real.exp (-c * s)) := by fun_prop
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (Real.exp (-c * a) / c) a
    (fun _ ↦ hcont.integrableOn_Ioc) tendsto_id (Eventually.of_forall fun b ↦ ?_)
  change ∫ x in a..b, ‖Real.exp (-c * x)‖ ≤ Real.exp (-c * a) / c
  simp_rw [Real.norm_of_nonneg (Real.exp_pos _).le, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_neg_exp_div hc s) (hcont.intervalIntegrable a b)]
  have hpos : 0 ≤ Real.exp (-c * b) / c := div_nonneg (Real.exp_pos _).le hc.le
  linarith [show -Real.exp (-c * b) / c - -Real.exp (-c * a) / c =
    Real.exp (-c * a) / c - Real.exp (-c * b) / c by ring]

private lemma integral_Ioi_exp_neg_mul {c : ℝ} (hc : 0 < c) (a : ℝ) :
    (∫ s in Ioi a, Real.exp (-c * s)) = Real.exp (-c * a) / c := by
  have hlim : Tendsto (fun s ↦ -Real.exp (-c * s) / c) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))).neg.div_const c)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun s _ ↦ hasDerivAt_neg_exp_div hc s)
    (integrableOn_Ioi_exp_neg_mul hc a) hlim]; ring

/-- For every `lam > 0` and `a : ℝ`, `s ↦ exp (-lam * s) * pulsePsi s` is integrable on `Ioi a`. -/
theorem integrableOn_exp_mul_pulsePsi {lam : ℝ} (hlam : 0 < lam) (a : ℝ) :
    IntegrableOn (fun s ↦ Real.exp (-lam * s) * pulsePsi s) (Ioi a) volume := by
  have hm : AEStronglyMeasurable (fun s ↦ Real.exp (-lam * s) * pulsePsi s)
      (volume.restrict (Ioi a)) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul
      measurable_pulsePsi).aestronglyMeasurable
  refine ((integrableOn_Ioi_exp_neg_mul (half_pos hlam) a).const_mul (2 / lam)).mono' hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (pulsePsi_nonneg s))]
  rcases lt_or_ge s 2 with hs | hs
  · rw [pulsePsi_eq_zero_of_lt_two hs, mul_zero]; positivity
  · have hps : pulsePsi s ≤ s :=
      (pulsePsi_le_max_zero s).trans_eq (max_eq_left (by linarith))
    have hs_le : s ≤ (2 / lam) * Real.exp ((lam / 2) * s) := by
      have h1 : (lam / 2) * s ≤ Real.exp ((lam / 2) * s) := by
        linarith [Real.add_one_le_exp ((lam / 2) * s)]
      calc s = (2 / lam) * ((lam / 2) * s) := by field_simp [hlam.ne']
        _ ≤ (2 / lam) * Real.exp ((lam / 2) * s) := mul_le_mul_of_nonneg_left h1 (by positivity)
    refine (mul_le_mul_of_nonneg_left (hps.trans hs_le) (Real.exp_pos _).le).trans_eq ?_
    rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

private lemma hasSum_setIntegral_Ioi_nat {f : ℝ → ℝ} (m : ℕ)
    (hf : IntegrableOn f (Ioi (m : ℝ)) volume) :
    HasSum (fun k : ℕ ↦ ∫ s in Ico ((m + k : ℕ) : ℝ) ((m + k : ℕ) + 1), f s)
      (∫ s in Ioi (m : ℝ), f s) := by
  let S : ℕ → Set ℝ := fun k ↦ Ico ((m + k : ℕ) : ℝ) ((m + k : ℕ) + 1)
  have hunion : (⋃ k : ℕ, S k) = Ici (m : ℝ) := by
    ext x; simp only [S, mem_iUnion, mem_Ico, mem_Ici]
    refine ⟨fun ⟨k, hx1, _⟩ ↦ le_trans (by exact_mod_cast Nat.le_add_right m k) hx1, fun hx ↦ ?_⟩
    refine ⟨⌊x⌋₊ - m, ?_, ?_⟩ <;> rw [Nat.add_sub_cancel' (Nat.le_floor hx)]
    exacts [Nat.floor_le (le_trans (Nat.cast_nonneg m) hx), Nat.lt_floor_add_one x]
  have hdisj : Pairwise (Function.onFun Disjoint S) := fun i j hij ↦
    Set.disjoint_left.mpr fun x hxi hxj ↦ by
      rcases Nat.lt_or_gt_of_ne hij with h | h
      · have : ((m + i : ℕ) : ℝ) + 1 ≤ ((m + j : ℕ) : ℝ) := by
          exact_mod_cast (by omega : m + i + 1 ≤ m + j)
        linarith [hxi.2, hxj.1]
      · have : ((m + j : ℕ) : ℝ) + 1 ≤ ((m + i : ℕ) : ℝ) := by
          exact_mod_cast (by omega : m + j + 1 ≤ m + i)
        linarith [hxj.2, hxi.1]
  have hs := hasSum_integral_iUnion (fun _ ↦ measurableSet_Ico) hdisj
    (hunion ▸ hf.congr_set_ae Ioi_ae_eq_Ici.symm)
  rwa [hunion, integral_Ici_eq_integral_Ioi] at hs

private lemma integral_Ico_mul_pulsePsi {g : ℝ → ℝ} {n : ℕ} (hn : 2 ≤ n)
    (hg : IntegrableOn (fun s ↦ g s * pulsePsi s) (Ioi ((n : ℝ) - 1)) volume) :
    ∫ s in Ico (n : ℝ) ((n : ℝ) + 1), g s * pulsePsi s =
      ∫ s in Ioo (n : ℝ) ((n : ℝ) + (n : ℝ)⁻¹), g s * n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hinv : (n : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < n))
  have hiv : IntervalIntegrable (fun s ↦ g s * pulsePsi s) volume (n : ℝ) ((n : ℝ) + 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr
      (hg.mono_set fun _ hs ↦ show (n : ℝ) - 1 < _ by linarith [hs.1])
  have hmem : (n : ℝ) + (n : ℝ)⁻¹ ∈ uIcc (n : ℝ) ((n : ℝ) + 1) := by
    rw [uIcc_of_le (by linarith)]; exact ⟨by linarith [inv_pos.mpr hn0], by linarith⟩
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hiv.mono_set (uIcc_subset_uIcc_left hmem)) (hiv.mono_set (uIcc_subset_uIcc_right hmem))]
  have hgap : ∫ s in ((n : ℝ) + (n : ℝ)⁻¹)..((n : ℝ) + 1), g s * pulsePsi s = 0 := by
    rw [intervalIntegral.integral_of_le (by linarith), ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    exact setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
      rw [pulsePsi_eq_zero_of_mem_gap hn hs.1.le hs.2, mul_zero]
  rw [hgap, add_zero, intervalIntegral.integral_of_le (by linarith [inv_pos.mpr hn0]),
    ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
    rw [pulsePsi_eq_of_mem_Ico hn hs.1.le hs.2]

private lemma integral_Ico_exp_mul_pulsePsi_le {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    ∫ s in Ico (n : ℝ) ((n : ℝ) + 1), Real.exp (-lam * s) * pulsePsi s ≤ Real.exp (-lam * n) := by
  rcases lt_or_ge n 2 with hn | hn
  · rw [setIntegral_eq_zero_of_forall_eq_zero fun _ hs ↦ by
      rw [pulsePsi_eq_zero_of_lt_two
        (lt_of_lt_of_le hs.2 (by exact_mod_cast (by omega : n + 1 ≤ 2))), mul_zero]]
    exact (Real.exp_pos _).le
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    rw [integral_Ico_mul_pulsePsi hn (integrableOn_exp_mul_pulsePsi hlam (n - 1))]
    have hint : IntegrableOn (fun s ↦ Real.exp (-lam * s) * n)
        (Ioo (n : ℝ) ((n : ℝ) + (n : ℝ)⁻¹)) volume :=
      ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-lam * s) *
        n).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    refine (setIntegral_mono_on hint
      (continuousOn_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self) measurableSet_Ioo
      (g := fun _ ↦ Real.exp (-lam * n) * n) fun _ hs ↦
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [hs.1])) hn0.le).trans_eq ?_
    rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith [inv_pos.mpr hn0]), smul_eq_mul]
    have hne : (n : ℝ) ≠ 0 := hn0.ne'; field_simp; ring

private lemma setIntegral_Ioi_nat_exp_mul_pulsePsi_le {lam : ℝ} (hlam : 0 < lam) (m : ℕ) :
    ∫ s in Ioi (m : ℝ), Real.exp (-lam * s) * pulsePsi s ≤
      Real.exp (-lam * m) / (1 - Real.exp (-lam)) := by
  have hs := hasSum_setIntegral_Ioi_nat m (integrableOn_exp_mul_pulsePsi hlam m)
  have hgeom : HasSum (fun k : ℕ ↦ Real.exp (-lam * m) * (Real.exp (-lam)) ^ k)
      (Real.exp (-lam * m) / (1 - Real.exp (-lam))) := by
    rw [div_eq_mul_inv]; exact (hasSum_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam))).mul_left _
  rw [← hs.tsum_eq, ← hgeom.tsum_eq]
  refine hs.summable.tsum_le_tsum (fun k ↦ (integral_Ico_exp_mul_pulsePsi_le hlam (m + k)).trans_eq
    (by push_cast; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring)) hgeom.summable

/-- Uniform exponential tail bound for `pulsePsi`: for `lam > 0` and `r ≥ 2`,
`exp (lam * r) * ∫ s in Ioi r, exp (-lam * s) * pulsePsi s ≤ exp lam / (1 - exp (-lam))`. -/
theorem exp_mul_integral_pulsePsi_le {lam r : ℝ} (hlam : 0 < lam) (hr : 2 ≤ r) :
    Real.exp (lam * r) * ∫ s in Ioi r, Real.exp (-lam * s) * pulsePsi s ≤
      Real.exp lam / (1 - Real.exp (-lam)) := by
  let m : ℕ := ⌊r⌋₊
  have hmono := setIntegral_mono_set (integrableOn_exp_mul_pulsePsi hlam m)
    (Eventually.of_forall fun s ↦ mul_nonneg (Real.exp_pos _).le (pulsePsi_nonneg s))
    (Ioi_subset_Ioi (Nat.floor_le (by linarith : 0 ≤ r))).eventuallySubset
  have hden : 0 < 1 - Real.exp (-lam) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  refine (mul_le_mul_of_nonneg_left (hmono.trans (setIntegral_Ioi_nat_exp_mul_pulsePsi_le hlam m))
    (Real.exp_pos _).le).trans ?_
  rw [mul_div_assoc', ← Real.exp_add, show lam * r + -lam * m = lam * (r - m) by ring]
  gcongr; nlinarith [Nat.lt_floor_add_one r]

end PulseFunction

/-! ### 2. System `\eqref{Example2}`, Wazewski Property, and Evolution Bounds -/

section PulseSystem

/-- First decoupled diagonal operator `A₁₁(t) = -ν₁ I` of `\eqref{Example2}`. -/
@[expose] noncomputable def pulseA11 (ν₁ : ℝ) (_ : ℝ) : ℝ →L[ℝ] ℝ :=
  (-ν₁) • ContinuousLinearMap.id ℝ ℝ

theorem pulseA11_def (ν₁ t : ℝ) : pulseA11 ν₁ t = (-ν₁) • ContinuousLinearMap.id ℝ ℝ := rfl

@[simp] theorem pulseA11_apply (ν₁ t x : ℝ) : pulseA11 ν₁ t x = -ν₁ * x := rfl

/-- Second decoupled diagonal operator `A₂₂(t) = -ν₂ I` of `\eqref{Example2}`. -/
@[expose] noncomputable def pulseA22 (ν₂ : ℝ) (_ : ℝ) : ℝ →L[ℝ] ℝ :=
  (-ν₂) • ContinuousLinearMap.id ℝ ℝ

theorem pulseA22_def (ν₂ t : ℝ) : pulseA22 ν₂ t = (-ν₂) • ContinuousLinearMap.id ℝ ℝ := rfl

@[simp] theorem pulseA22_apply (ν₂ t x : ℝ) : pulseA22 ν₂ t x = -ν₂ * x := rfl

/-- Upper off-diagonal coupling `A₁₂(t) = a₁ ψ(t) I` of `\eqref{Example2}`. -/
@[expose] noncomputable def pulseA12 (a₁ : ℝ) (t : ℝ) : ℝ →L[ℝ] ℝ :=
  (a₁ * pulsePsi t) • ContinuousLinearMap.id ℝ ℝ

theorem pulseA12_def (a₁ t : ℝ) : pulseA12 a₁ t = (a₁ * pulsePsi t) • ContinuousLinearMap.id ℝ ℝ :=
  rfl

@[simp] theorem pulseA12_apply (a₁ t x : ℝ) : pulseA12 a₁ t x = (a₁ * pulsePsi t) * x := rfl

/-- Lower off-diagonal coupling `A₂₁(t) = a₂ ψ(t) I` of `\eqref{Example2}`. -/
@[expose] noncomputable def pulseA21 (a₂ : ℝ) (t : ℝ) : ℝ →L[ℝ] ℝ :=
  (a₂ * pulsePsi t) • ContinuousLinearMap.id ℝ ℝ

theorem pulseA21_def (a₂ t : ℝ) : pulseA21 a₂ t = (a₂ * pulsePsi t) • ContinuousLinearMap.id ℝ ℝ :=
  rfl

@[simp] theorem pulseA21_apply (a₂ t x : ℝ) : pulseA21 a₂ t x = (a₂ * pulsePsi t) * x := rfl

/-- Full `2 × 2` block operator of `\eqref{Example2}` on `WithLp 2 (ℝ × ℝ)`. -/
@[expose] noncomputable def pulseBlockOp (ν₁ ν₂ a₁ a₂ : ℝ) (t : ℝ) :
    WithLp 2 (ℝ × ℝ) →L[ℝ] WithLp 2 (ℝ × ℝ) :=
  blockOp (pulseA11 ν₁ t) (pulseA12 a₁ t) (pulseA21 a₂ t) (pulseA22 ν₂ t)

theorem pulseBlockOp_def (ν₁ ν₂ a₁ a₂ t : ℝ) :
    pulseBlockOp ν₁ ν₂ a₁ a₂ t =
      blockOp (pulseA11 ν₁ t) (pulseA12 a₁ t) (pulseA21 a₂ t) (pulseA22 ν₂ t) := rfl

@[simp] theorem pulseBlockOp_apply (ν₁ ν₂ a₁ a₂ t : ℝ) (x : WithLp 2 (ℝ × ℝ)) :
    pulseBlockOp ν₁ ν₂ a₁ a₂ t x = WithLp.toLp 2
      (-ν₁ * x.fst + a₁ * pulsePsi t * x.snd, a₂ * pulsePsi t * x.fst + -ν₂ * x.snd) := rfl

section GenericScalarPulse

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma evolutionOp_constNegId [CompleteSpace H] (ν t s : ℝ) :
    evolutionOp (fun _ : ℝ ↦ (-ν) • ContinuousLinearMap.id ℝ H) t s =
      Real.exp (-ν * (t - s)) • ContinuousLinearMap.id ℝ H := by
  let A : ℝ → H →L[ℝ] H := fun _ ↦ (-ν) • ContinuousLinearMap.id ℝ H
  apply ContinuousLinearMap.ext; intro x
  let z : ℝ → H := fun r ↦ Real.exp (-ν * (r - s)) • x
  have hzd : ∀ r : ℝ, HasDerivAt z (A r (z r)) r := fun r ↦ by
    refine (((((hasDerivAt_id r).sub_const s).const_mul (-ν)).exp).smul_const x).congr_deriv ?_
    simp only [z, A, id_eq, mul_one, smul_apply, ContinuousLinearMap.id_apply, smul_smul]
    congr 1; ring
  have hz_cont : Continuous z := continuous_iff_continuousAt.mpr fun r ↦ (hzd r).continuousAt
  have hA_cont : Continuous A := continuous_const
  have hint : ∀ r ∈ uIcc s t, z r = z s + ∫ τ in s..r, A τ (z τ) := fun r _ ↦ by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ _ ↦ hzd τ) ((hA_cont.clm_apply hz_cont).intervalIntegrable s r), add_sub_cancel]
  have hprop := ODE.eq_l1LinearPropagator_apply hA_cont.aestronglyMeasurable
    hA_cont.norm.continuousOn.integrableOn_uIcc hz_cont.continuousOn hint
  rw [show z s = x by simp [z]] at hprop; simpa [z, evolutionOp_def, A] using hprop.symm

private lemma isWazewskiSystem_constNegId [CompleteSpace H] {K : ProperCone ℝ H}
    (hK : IsGeneratingProperCone K) (hKsa : K.IsSelfDual) (ν : ℝ) :
    IsWazewskiSystem 0 (fun _ : ℝ ↦ (-ν) • ContinuousLinearMap.id ℝ H) K :=
  ⟨ContinuousOn.isLocBochnerIntegrableFrom continuousOn_const, hK, hKsa,
    fun t s _ _ x hx ↦ by
      rw [evolutionOp_constNegId]; exact K.smul_mem hx (Real.exp_pos _).le⟩

private lemma isDecoupledEvolutionBound_constNegId [CompleteSpace H] [Nontrivial H] (ν : ℝ) :
    IsDecoupledEvolutionBound 0 (fun _ : ℝ ↦ (-ν) • ContinuousLinearMap.id ℝ H)
      (fun t ↦ Real.exp (-ν * t)) (fun t ↦ Real.exp (ν * t))
      (fun t ↦ Real.exp (ν * t)) (fun t ↦ Real.exp (-ν * t)) := by
  refine ⟨by fun_prop, by fun_prop, by fun_prop, by fun_prop,
    fun _ _ ↦ ⟨Real.exp_pos _, Real.exp_pos _, Real.exp_pos _, Real.exp_pos _⟩, ?_, ?_⟩
  · intro t s _ _
    rw [evolutionOp_constNegId, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
      ContinuousLinearMap.norm_id, mul_one, ← Real.exp_add]
    exact le_of_eq (by congr 1; ring)
  · intro t s _ _
    rw [evolutionOp_constNegId, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
      ContinuousLinearMap.norm_id, mul_one, ← Real.exp_neg, ← Real.exp_neg, ← Real.exp_add]
    exact le_of_eq (by congr 1; ring)

private lemma norm_pulseMulId [Nontrivial H] {a : ℝ} (ha : 0 ≤ a) (t : ℝ) :
    ‖(a * pulsePsi t) • ContinuousLinearMap.id ℝ H‖ = a * pulsePsi t := by
  rw [norm_smul, Real.norm_of_nonneg (mul_nonneg ha (pulsePsi_nonneg t)),
    ContinuousLinearMap.norm_id, mul_one]

private lemma isLocBochnerIntegrableFrom_pulseMulId (a : ℝ) :
    IsLocBochnerIntegrableFrom 0 (fun t : ℝ ↦ (a * pulsePsi t) • ContinuousLinearMap.id ℝ H) := by
  intro c d _ _
  have hm : AEStronglyMeasurable (fun t : ℝ ↦ (a * pulsePsi t) • ContinuousLinearMap.id ℝ H)
      (volume.restrict (Icc c d)) :=
    (continuous_id.smul continuous_const).comp_aestronglyMeasurable
      (measurable_const.mul measurable_pulsePsi).aestronglyMeasurable
  refine ⟨hm, (integrableOn_const (C := |a| * max d 0) (hs := measure_Icc_lt_top.ne)).mono'
    hm.norm ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [Real.norm_of_nonneg (norm_nonneg _), norm_smul, norm_mul, Real.norm_eq_abs,
    Real.norm_of_nonneg (pulsePsi_nonneg s)]
  refine (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le
    (mul_nonneg (abs_nonneg _) (pulsePsi_nonneg s))).trans ?_
  rw [mul_one]
  exact mul_le_mul_of_nonneg_left ((pulsePsi_le_max_zero s).trans (max_le_max hs.2 le_rfl))
    (abs_nonneg _)

private lemma isConePositiveOp_pulseMulId (K : ProperCone ℝ H)
    {a : ℝ} (ha : 0 ≤ a) (t : ℝ) :
    IsConePositiveOp K K ((a * pulsePsi t) • ContinuousLinearMap.id ℝ H) :=
  fun _ hx ↦ K.smul_mem hx (mul_nonneg ha (pulsePsi_nonneg t))

private lemma isWazewskiSystem_pulseBlockOp_generic [CompleteSpace H] {K : ProperCone ℝ H}
    (hK : IsGeneratingProperCone K) (hKsa : K.IsSelfDual) (ν₁ ν₂ : ℝ) {a₁ a₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) :
    IsWazewskiSystem 0
      (fun t ↦ blockOp ((-ν₁) • ContinuousLinearMap.id ℝ H)
        ((a₁ * pulsePsi t) • ContinuousLinearMap.id ℝ H)
        ((a₂ * pulsePsi t) • ContinuousLinearMap.id ℝ H)
        ((-ν₂) • ContinuousLinearMap.id ℝ H))
      (K.prodLp K) := by
  have hW₁ := isWazewskiSystem_constNegId hK hKsa ν₁
  have hW₂ := isWazewskiSystem_constNegId hK hKsa ν₂
  exact isWazewskiSystem_blockOp_of_decoupled_and_offDiag hK hKsa hK hKsa
    hW₁.locIntegrable (isLocBochnerIntegrableFrom_pulseMulId a₁)
    (isLocBochnerIntegrableFrom_pulseMulId a₂) hW₂.locIntegrable
    (fun t s hs hst ↦ hW₁.evolutionOp_pos hs hst) (fun t s hs hst ↦ hW₂.evolutionOp_pos hs hst)
    (Eventually.of_forall fun t ↦ isConePositiveOp_pulseMulId K ha₁ t)
    (Eventually.of_forall fun t ↦ isConePositiveOp_pulseMulId K ha₂ t)

end GenericScalarPulse

/-- System `\eqref{Example2}` is a Wazewski system on `[0, ∞)` with respect to
`(ProperCone.positive ℝ ℝ).prodLp (ProperCone.positive ℝ ℝ)` for all `ν₁, ν₂ : ℝ` and
`a₁, a₂ ≥ 0`. -/
theorem isWazewskiSystem_pulseBlockOp (ν₁ ν₂ : ℝ) {a₁ a₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) :
    IsWazewskiSystem 0 (pulseBlockOp ν₁ ν₂ a₁ a₂)
      ((ProperCone.positive ℝ ℝ).prodLp (ProperCone.positive ℝ ℝ)) :=
  isWazewskiSystem_pulseBlockOp_generic isGeneratingProperCone_positive_real
    isSelfDual_positive_real ν₁ ν₂ ha₁ ha₂

/-- Decoupled evolution bound Eq. (4) for `pulseA11 ν₁`. -/
theorem isDecoupledEvolutionBound_pulseA11 (ν₁ : ℝ) :
    IsDecoupledEvolutionBound 0 (pulseA11 ν₁)
      (fun t ↦ Real.exp (-ν₁ * t)) (fun t ↦ Real.exp (ν₁ * t))
      (fun t ↦ Real.exp (ν₁ * t)) (fun t ↦ Real.exp (-ν₁ * t)) :=
  isDecoupledEvolutionBound_constNegId ν₁

/-- Decoupled evolution bound Eq. (4) for `pulseA22 ν₂`. -/
theorem isDecoupledEvolutionBound_pulseA22 (ν₂ : ℝ) :
    IsDecoupledEvolutionBound 0 (pulseA22 ν₂)
      (fun t ↦ Real.exp (-ν₂ * t)) (fun t ↦ Real.exp (ν₂ * t))
      (fun t ↦ Real.exp (ν₂ * t)) (fun t ↦ Real.exp (-ν₂ * t)) :=
  isDecoupledEvolutionBound_constNegId ν₂

end PulseSystem

/-! ### 3. Weights `\phi_i, g_i`, Admissibility, and Double-Integral Gain Core -/

section WeightsAndGainCore

theorem phiWeight_exp_eq {ν : ℝ} (hν : 0 < ν) (t : ℝ) :
    phiWeight (fun _ ↦ 1) (fun r ↦ Real.exp (ν * r)) (fun r ↦ Real.exp (-ν * r)) t =
      1 / (2 * ν) := by
  rw [phiWeight_def]
  have hsq : (fun s : ℝ ↦ (1 : ℝ) * Real.exp (-ν * s) ^ 2) = fun s ↦ Real.exp (-(2 * ν) * s) := by
    ext s; rw [one_mul, ← Real.exp_nat_mul]; push_cast; congr 1; ring
  rw [hsq, integral_Ioi_exp_neg_mul (by positivity) t, ← Real.exp_nat_mul, ← mul_div_assoc,
    ← Real.exp_add, show ↑(2 : ℕ) * (ν * t) + -(2 * ν) * t = 0 by push_cast; ring, Real.exp_zero]

theorem gWeight_exp_eq {ν : ℝ} (hν : 0 < ν) (t : ℝ) :
    gWeight (fun _ ↦ 1) (fun r ↦ Real.exp (-ν * r)) (fun r ↦ Real.exp (ν * r)) t =
      1 / (2 * ν) := by
  simpa only [gWeight_def, phiWeight_def] using phiWeight_exp_eq hν t

private noncomputable def innerPulseTail (lam s : ℝ) : ℝ :=
  ∫ p in Ioi s, Real.exp (-lam * p) * pulsePsi p

private noncomputable def doubleGainCore (μ₁ μ₂ t : ℝ) : ℝ :=
  Real.exp (2 * μ₁ * t) *
    ∫ s in Ioi t, Real.exp ((μ₂ - μ₁) * s) * pulsePsi s * innerPulseTail (μ₁ + μ₂) s

private lemma innerPulseTail_nonneg (lam s : ℝ) : 0 ≤ innerPulseTail lam s :=
  setIntegral_nonneg measurableSet_Ioi fun p _ ↦ mul_nonneg (Real.exp_pos _).le (pulsePsi_nonneg p)

private lemma setIntegral_Ioo_pulsePsi_eq_zero {a b : ℝ} (hab : a ≤ b)
    (hzero : ∀ s ∈ Ioo a b, pulsePsi s = 0) (f : ℝ → ℝ) :
    ∫ s in a..b, f s * pulsePsi s = 0 := by
  rw [intervalIntegral.integral_of_le hab, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  exact setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by rw [hzero s hs, mul_zero]

private lemma integrableOn_doubleGain_outer {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (a : ℝ) :
    IntegrableOn (fun s ↦ Real.exp ((μ₂ - μ₁) * s) * pulsePsi s * innerPulseTail (μ₁ + μ₂) s)
      (Ioi a) volume := by
  let lam := μ₁ + μ₂
  have hlam : 0 < lam := add_pos hμ₁ hμ₂
  have hden : 0 < 1 - Real.exp (-lam) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam))
  let C : ℝ := Real.exp lam / (1 - Real.exp (-lam))
  have h_ge (r : ℝ) (hr : 2 ≤ r) : innerPulseTail lam r ≤ C * Real.exp (-lam * r) := by
    have h1 : innerPulseTail lam r =
        Real.exp (-lam * r) * (Real.exp (lam * r) * innerPulseTail lam r) := by
      rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
    rw [h1, mul_comm C]
    exact mul_le_mul_of_nonneg_left (exp_mul_integral_pulsePsi_le hlam hr) (Real.exp_pos _).le
  have htail_le (s : ℝ) : innerPulseTail lam s ≤ C * Real.exp (-lam * s) := by
    rcases le_or_gt 2 s with hs | hs
    · exact h_ge s hs
    · have hsub :=
        intervalIntegral.integral_Ioi_sub_Ioi (integrableOn_exp_mul_pulsePsi hlam s) hs.le
      have hz := setIntegral_Ioo_pulsePsi_eq_zero hs.le
        (fun _ hp ↦ pulsePsi_eq_zero_of_lt_two hp.2) (fun p ↦ Real.exp (-lam * p))
      change innerPulseTail lam s - innerPulseTail lam 2 = _ at hsub
      rw [show innerPulseTail lam s = innerPulseTail lam 2 by linarith]
      exact (h_ge 2 le_rfl).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity))
  have hm_tail : AEStronglyMeasurable (innerPulseTail lam) (volume.restrict (Ioi a)) :=
    ((continuousOn_setIntegral_Ioi (integrableOn_exp_mul_pulsePsi hlam a)).mono
      Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have hm_pre : AEStronglyMeasurable (fun s ↦ Real.exp ((μ₂ - μ₁) * s) * pulsePsi s)
      (volume.restrict (Ioi a)) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul
      measurable_pulsePsi).aestronglyMeasurable
  refine ((integrableOn_exp_mul_pulsePsi (by positivity : 0 < 2 * μ₁) a).const_mul C).mono'
    (hm_pre.mul hm_tail) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (pulsePsi_nonneg s))
    (innerPulseTail_nonneg lam s))]
  have hexp : Real.exp ((μ₂ - μ₁) * s) * Real.exp (-lam * s) = Real.exp (-(2 * μ₁) * s) := by
    rw [← Real.exp_add]; congr 1; dsimp [lam]; ring
  refine (mul_le_mul_of_nonneg_left (htail_le s)
    (mul_nonneg (Real.exp_pos _).le (pulsePsi_nonneg s))).trans_eq ?_
  rw [← hexp]; ring

private lemma doubleGainCore_le_of_eq_zero {μ₁ μ₂ a b : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hab : a ≤ b) (hzero : ∀ s ∈ Ioo a b, pulsePsi s = 0) :
    doubleGainCore μ₁ μ₂ a ≤ doubleGainCore μ₁ μ₂ b := by
  let f : ℝ → ℝ := fun s ↦ Real.exp ((μ₂ - μ₁) * s) * pulsePsi s * innerPulseTail (μ₁ + μ₂) s
  have hsub := intervalIntegral.integral_Ioi_sub_Ioi (integrableOn_doubleGain_outer hμ₁ hμ₂ a) hab
  have hgap : ∫ s in a..b, f s = 0 := by
    rw [intervalIntegral.integral_of_le hab, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    exact setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
      dsimp [f]; rw [hzero s hs, mul_zero, zero_mul]
  have hi_nn : 0 ≤ ∫ s in Ioi b, f s := setIntegral_nonneg measurableSet_Ioi fun s _ ↦
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (pulsePsi_nonneg s)) (innerPulseTail_nonneg _ s)
  rw [doubleGainCore, doubleGainCore, show ∫ s in Ioi a, f s = ∫ s in Ioi b, f s by linarith]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) hi_nn

private lemma innerPulseTail_le_of_mem_Ico {lam : ℝ} (hlam : 0 < lam) {n : ℕ} (hn : 2 ≤ n)
    {s : ℝ} (hs₁ : (n : ℝ) ≤ s) (hs₂ : s < (n : ℝ) + (n : ℝ)⁻¹) :
    innerPulseTail lam s ≤
      Real.exp (-lam * n) *
        ((1 - (n : ℝ) * (s - n)) + Real.exp (-lam) / (1 - Real.exp (-lam))) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hinv : (n : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < n))
  have hsplit₁ :=
    intervalIntegral.integral_Ioi_sub_Ioi (integrableOn_exp_mul_pulsePsi hlam s) hs₂.le
  have hsplit₂ := intervalIntegral.integral_Ioi_sub_Ioi
    (integrableOn_exp_mul_pulsePsi hlam ((n : ℝ) + (n : ℝ)⁻¹)) (by linarith : _ ≤ (n : ℝ) + 1)
  have hgap : ∫ p in ((n : ℝ) + (n : ℝ)⁻¹)..((n : ℝ) + 1), Real.exp (-lam * p) * pulsePsi p = 0 :=
    setIntegral_Ioo_pulsePsi_eq_zero (by linarith)
      (fun _ hp ↦ pulsePsi_eq_zero_of_mem_gap hn hp.1.le hp.2) _
  have htail : innerPulseTail lam ((n : ℝ) + 1) ≤
      Real.exp (-lam * n) * (Real.exp (-lam) / (1 - Real.exp (-lam))) := by
    have hnat := setIntegral_Ioi_nat_exp_mul_pulsePsi_le hlam (n + 1); push_cast at hnat
    refine hnat.trans_eq ?_; rw [← mul_div_assoc, ← Real.exp_add]; congr 2; ring
  have hsame : ∫ p in s..((n : ℝ) + (n : ℝ)⁻¹), Real.exp (-lam * p) * pulsePsi p ≤
      Real.exp (-lam * n) * (1 - (n : ℝ) * (s - n)) := by
    rw [intervalIntegral.integral_of_le hs₂.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine (setIntegral_mono_on
      ((integrableOn_exp_mul_pulsePsi hlam s).mono_set Ioo_subset_Ioi_self)
      (continuousOn_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self) measurableSet_Ioo
      (g := fun _ ↦ Real.exp (-lam * n) * n) fun p hp ↦ by
        rw [pulsePsi_eq_of_mem_Ico hn (hs₁.trans hp.1.le) hp.2]
        exact mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (by nlinarith [hs₁.trans hp.1.le])) hn0.le).trans_eq ?_
    rw [setIntegral_const, Real.volume_real_Ioo_of_le hs₂.le, smul_eq_mul]
    have hne : (n : ℝ) ≠ 0 := hn0.ne'; field_simp; ring
  change innerPulseTail lam s - innerPulseTail lam ((n : ℝ) + (n : ℝ)⁻¹) = _ at hsplit₁
  change innerPulseTail lam ((n : ℝ) + (n : ℝ)⁻¹) - innerPulseTail lam ((n : ℝ) + 1) = _ at hsplit₂
  rw [show innerPulseTail lam s =
      (∫ p in s..((n : ℝ) + (n : ℝ)⁻¹), Real.exp (-lam * p) * pulsePsi p) +
        innerPulseTail lam ((n : ℝ) + 1) by linarith, mul_add]
  exact add_le_add hsame htail

private lemma integral_Ico_doubleGain_le {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    {k : ℕ} (hk : 2 ≤ k) :
    ∫ s in Ico (k : ℝ) ((k : ℝ) + 1),
        Real.exp ((μ₂ - μ₁) * s) * pulsePsi s * innerPulseTail (μ₁ + μ₂) s ≤
      ((1 + Real.exp (-(μ₁ + μ₂))) / 2) * Real.exp (-2 * μ₁ * k) *
        Real.exp (|μ₂ - μ₁| / k) / (1 - Real.exp (-(μ₁ + μ₂))) := by
  let lam := μ₁ + μ₂; have hlam : 0 < lam := add_pos hμ₁ hμ₂
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hsplit : ∫ s in Ico (k : ℝ) ((k : ℝ) + 1),
      Real.exp ((μ₂ - μ₁) * s) * pulsePsi s * innerPulseTail lam s =
      ∫ s in Ioo (k : ℝ) ((k : ℝ) + (k : ℝ)⁻¹),
        (Real.exp ((μ₂ - μ₁) * s) * innerPulseTail lam s) * k := by
    rw [show (fun s ↦ Real.exp ((μ₂ - μ₁) * s) * pulsePsi s * innerPulseTail lam s) =
      fun s ↦ (Real.exp ((μ₂ - μ₁) * s) * innerPulseTail lam s) * pulsePsi s from
      funext fun _ ↦ by ring]
    exact integral_Ico_mul_pulsePsi hk
      ((integrableOn_doubleGain_outer hμ₁ hμ₂ (k - 1)).congr_fun (fun _ _ ↦ by ring)
        measurableSet_Ioi)
  let C : ℝ := Real.exp (-lam) / (1 - Real.exp (-lam))
  let M : ℝ := Real.exp (-2 * μ₁ * k) * Real.exp (|μ₂ - μ₁| / k)
  have h_integrand : IntegrableOn (fun s ↦ (Real.exp ((μ₂ - μ₁) * s) * innerPulseTail lam s) * k)
      (Ioo (k : ℝ) ((k : ℝ) + (k : ℝ)⁻¹)) volume :=
    ((integrableOn_doubleGain_outer hμ₁ hμ₂ (k - 1)).mono_set fun _ hs ↦
      show (k : ℝ) - 1 < _ by linarith [hs.1]).congr_fun_ae
      ((ae_restrict_iff' measurableSet_Ioo).mpr <| Eventually.of_forall fun s hs ↦ by
        dsimp only; rw [pulsePsi_eq_of_mem_Ico hk hs.1.le hs.2]; ring)
  have hlin_int : IntegrableOn (fun s ↦ M * ((k : ℝ) * (1 - (k : ℝ) * (s - k)) + (k : ℝ) * C))
      (Ioo (k : ℝ) ((k : ℝ) + (k : ℝ)⁻¹)) volume :=
    ((by fun_prop : Continuous fun s : ℝ ↦ M * ((k : ℝ) * (1 - (k : ℝ) * (s - k)) +
      (k : ℝ) * C)).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hmono := setIntegral_mono_on h_integrand hlin_int measurableSet_Ioo fun s hs ↦ by
    have hexp₁ : Real.exp ((μ₂ - μ₁) * s) ≤
        Real.exp ((μ₂ - μ₁) * k) * Real.exp (|μ₂ - μ₁| / k) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have h1 : (μ₂ - μ₁) * (s - k) ≤ |μ₂ - μ₁| * (k : ℝ)⁻¹ :=
        (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith [hs.1])).trans
          (mul_le_mul_of_nonneg_left (by linarith [hs.2]) (abs_nonneg _))
      linarith [show |μ₂ - μ₁| * (k : ℝ)⁻¹ = |μ₂ - μ₁| / k from (div_eq_mul_inv _ _).symm]
    have hexp_comb :
        Real.exp ((μ₂ - μ₁) * k) * Real.exp (-lam * k) = Real.exp (-2 * μ₁ * k) := by
      rw [← Real.exp_add]; congr 1; dsimp [lam]; ring
    rw [mul_right_comm]
    refine (mul_le_mul (mul_le_mul_of_nonneg_right hexp₁ hk0.le)
      (innerPulseTail_le_of_mem_Ico hlam hk hs.1.le hs.2)
      (innerPulseTail_nonneg lam s) (by positivity)).trans_eq ?_
    dsimp [M]; rw [← hexp_comb]; ring
  rw [hsplit]; refine hmono.trans_eq ?_
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [inv_pos.mpr hk0]),
    intervalIntegral.integral_const_mul]
  let F : ℝ → ℝ := fun s ↦ ((k : ℝ) * (1 + (k : ℝ) * k + C)) * s - (k : ℝ) ^ 2 * (s * s / 2)
  have hd : ∀ s ∈ uIcc (k : ℝ) ((k : ℝ) + (k : ℝ)⁻¹),
      HasDerivAt F ((k : ℝ) * (1 - (k : ℝ) * (s - k)) + (k : ℝ) * C) s := fun s _ ↦
    ((((hasDerivAt_id s).const_mul _).sub
      ((((hasDerivAt_id s).mul (hasDerivAt_id s)).div_const 2).const_mul _))).congr_deriv
      (by simp only [id_eq]; ring)
  have hc_int : IntervalIntegrable (fun s : ℝ ↦ (k : ℝ) * (1 - (k : ℝ) * (s - k)) + (k : ℝ) * C)
      volume (k : ℝ) ((k : ℝ) + (k : ℝ)⁻¹) :=
    (by fun_prop : Continuous fun s : ℝ ↦
      (k : ℝ) * (1 - (k : ℝ) * (s - k)) + (k : ℝ) * C).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc_int]
  have hden : 0 < 1 - Real.exp (-lam) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hne : (k : ℝ) ≠ 0 := hk0.ne'
  dsimp only [F, C, M]; rw [show Real.exp (-(μ₁ + μ₂)) = Real.exp (-lam) from rfl]
  field_simp [hne, hden.ne']; ring

private lemma doubleGainCore_le_upper {μ₁ μ₂ t₀ t : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t) :
    doubleGainCore μ₁ μ₂ t ≤
      ((1 + Real.exp (-(μ₁ + μ₂))) / 2) *
        Real.exp ((2 * μ₁ + |μ₂ - μ₁|) / ((max 2 ⌊t₀⌋₊ : ℕ) : ℝ)) /
        ((1 - Real.exp (-(μ₁ + μ₂))) * (1 - Real.exp (-2 * μ₁))) := by
  let lam := μ₁ + μ₂
  have hlam : 0 < lam := add_pos hμ₁ hμ₂
  let f : ℝ → ℝ := fun s ↦ Real.exp ((μ₂ - μ₁) * s) * pulsePsi s * innerPulseTail lam s
  let m : ℕ := max 2 ⌊t₀⌋₊
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hden1 : 0 < 1 - Real.exp (-lam) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hden2 : 0 < 1 - Real.exp (-2 * μ₁) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have h_nat {n : ℕ} (hmn : m ≤ n) :
      Real.exp (2 * μ₁ * n) * ∫ s in Ioi (n : ℝ), f s ≤
        ((1 + Real.exp (-lam)) / 2) * Real.exp (|μ₂ - μ₁| / m) /
          ((1 - Real.exp (-lam)) * (1 - Real.exp (-2 * μ₁))) := by
    have hs := hasSum_setIntegral_Ioi_nat n (integrableOn_doubleGain_outer hμ₁ hμ₂ n)
    let K : ℝ := ((1 + Real.exp (-lam)) / 2) * Real.exp (|μ₂ - μ₁| / m) / (1 - Real.exp (-lam))
    have hK_nn : 0 ≤ K := by positivity
    have hgeom : HasSum (fun j : ℕ ↦ (K * Real.exp (-2 * μ₁ * n)) * (Real.exp (-2 * μ₁)) ^ j)
        ((K * Real.exp (-2 * μ₁ * n)) / (1 - Real.exp (-2 * μ₁))) := by
      rw [div_eq_mul_inv]; exact (hasSum_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by linarith))).mul_left _
    have hle_sum : ∫ s in Ioi (n : ℝ), f s ≤
        (K * Real.exp (-2 * μ₁ * n)) / (1 - Real.exp (-2 * μ₁)) := by
      rw [← hs.tsum_eq, ← hgeom.tsum_eq]
      refine hs.summable.tsum_le_tsum (fun j ↦ ?_) hgeom.summable
      have hexp_pow : Real.exp (-2 * μ₁ * ((n + j : ℕ) : ℝ)) =
          Real.exp (-2 * μ₁ * n) * (Real.exp (-2 * μ₁)) ^ j := by
        push_cast; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
      refine (integral_Ico_doubleGain_le hμ₁ hμ₂ (by omega : 2 ≤ n + j)).trans ?_
      rw [hexp_pow]
      have hdiv_le : Real.exp (|μ₂ - μ₁| / ((n + j : ℕ) : ℝ)) ≤ Real.exp (|μ₂ - μ₁| / m) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_left (abs_nonneg _) hm_pos
          (by exact_mod_cast show m ≤ n + j by omega))
      refine (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdiv_le (by positivity)) hden1.le).trans_eq (by dsimp [K]; ring)
    have hexp_n :
        Real.exp (2 * μ₁ * n) * ((K * Real.exp (-2 * μ₁ * n)) / (1 - Real.exp (-2 * μ₁))) =
          K / (1 - Real.exp (-2 * μ₁)) := by
      rw [mul_div_assoc', mul_left_comm (Real.exp (2 * μ₁ * n)) K, ← Real.exp_add,
        show 2 * μ₁ * n + -2 * μ₁ * n = 0 by ring, Real.exp_zero, mul_one]
    refine ((mul_le_mul_of_nonneg_left hle_sum
      (Real.exp_pos (2 * μ₁ * n)).le).trans_eq hexp_n).trans_eq (by dsimp [K]; rw [div_div])
  have hf_nn (s : ℝ) : 0 ≤ f s :=
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (pulsePsi_nonneg s)) (innerPulseTail_nonneg lam s)
  have h_from_nat {r : ℝ} {n : ℕ} (hmn : m ≤ n) (hn_le : (n : ℝ) ≤ r)
      (hr_lt : r < (n : ℝ) + (n : ℝ)⁻¹) :
      doubleGainCore μ₁ μ₂ r ≤
        ((1 + Real.exp (-lam)) / 2) * Real.exp ((2 * μ₁ + |μ₂ - μ₁|) / m) /
          ((1 - Real.exp (-lam)) * (1 - Real.exp (-2 * μ₁))) := by
    have hint_mono := setIntegral_mono_set (integrableOn_doubleGain_outer hμ₁ hμ₂ n)
      (Eventually.of_forall hf_nn) (Ioi_subset_Ioi hn_le).eventuallySubset
    have hexp_r : Real.exp (2 * μ₁ * r) ≤ Real.exp (2 * μ₁ / m) * Real.exp (2 * μ₁ * n) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have : 2 * μ₁ * (n : ℝ)⁻¹ ≤ 2 * μ₁ / m := by
        rw [← div_eq_mul_inv]; exact div_le_div_of_nonneg_left (by positivity) hm_pos
          (by exact_mod_cast hmn)
      nlinarith
    have h1 : doubleGainCore μ₁ μ₂ r ≤
        Real.exp (2 * μ₁ / m) * (Real.exp (2 * μ₁ * n) * ∫ s in Ioi (n : ℝ), f s) :=
      (mul_le_mul hexp_r hint_mono (setIntegral_nonneg measurableSet_Ioi fun s _ ↦ hf_nn s)
        (by positivity)).trans_eq (by ring)
    refine (h1.trans (mul_le_mul_of_nonneg_left (h_nat hmn) (Real.exp_pos _).le)).trans_eq ?_
    rw [mul_div_assoc', mul_left_comm (Real.exp (2 * μ₁ / m)), ← Real.exp_add,
      show 2 * μ₁ / m + |μ₂ - μ₁| / m = (2 * μ₁ + |μ₂ - μ₁|) / m by ring]
  rcases lt_or_ge t 2 with ht2 | ht2
  · have hm_eq : m = 2 :=
      max_eq_left (Nat.le_of_lt_succ ((Nat.floor_lt ht₀).mpr (by norm_num; linarith)))
    exact (doubleGainCore_le_of_eq_zero hμ₁ hμ₂ ht2.le fun _ hs ↦
      pulsePsi_eq_zero_of_lt_two hs.2).trans
      (h_from_nat (r := 2) (n := 2) (hm_eq ▸ le_rfl) le_rfl (by norm_num))
  · let n : ℕ := ⌊t⌋₊
    have hn2 : 2 ≤ n := Nat.le_floor (by exact_mod_cast ht2)
    rcases lt_or_ge t ((n : ℝ) + (n : ℝ)⁻¹) with htp | htg
    · exact h_from_nat (max_le hn2 (Nat.floor_mono ht)) (Nat.floor_le (by linarith)) htp
    · have ht_le : t ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; exact (Nat.lt_floor_add_one t).le
      refine (doubleGainCore_le_of_eq_zero hμ₁ hμ₂ ht_le fun _ hs ↦
        pulsePsi_eq_zero_of_mem_gap hn2 (htg.trans hs.1.le)
          (by push_cast at hs; exact hs.2)).trans ?_
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹ := inv_pos.mpr (by positivity)
      exact h_from_nat (r := ((n + 1 : ℕ) : ℝ)) (n := n + 1)
        (by have := max_le hn2 (Nat.floor_mono ht); omega) le_rfl (by linarith)

private lemma bddAbove_doubleGainCore {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) : BddAbove (doubleGainCore μ₁ μ₂ '' Ici t₀) :=
  ⟨_, fun _ ⟨_, ht, h⟩ ↦ h ▸ doubleGainCore_le_upper hμ₁ hμ₂ ht₀ ht⟩

private lemma sSup_doubleGainCore_lt_upper {μ₁ μ₂ t₀ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (ht₀ : 0 ≤ t₀) :
    sSup (doubleGainCore μ₁ μ₂ '' Ici t₀) <
      Real.exp ((2 * μ₁ + |μ₂ - μ₁|) / ((max 2 ⌊t₀⌋₊ : ℕ) : ℝ)) /
        ((1 - Real.exp (-(μ₁ + μ₂))) * (1 - Real.exp (-2 * μ₁))) := by
  have hle : sSup (doubleGainCore μ₁ μ₂ '' Ici t₀) ≤
      ((1 + Real.exp (-(μ₁ + μ₂))) / 2) *
        Real.exp ((2 * μ₁ + |μ₂ - μ₁|) / ((max 2 ⌊t₀⌋₊ : ℕ) : ℝ)) /
        ((1 - Real.exp (-(μ₁ + μ₂))) * (1 - Real.exp (-2 * μ₁))) :=
    csSup_le (nonempty_Ici.image _) fun _ ⟨_, ht, h⟩ ↦
      h ▸ doubleGainCore_le_upper hμ₁ hμ₂ ht₀ ht
  have h1 : (1 + Real.exp (-(μ₁ + μ₂))) / 2 < 1 := by
    linarith [Real.exp_lt_one_iff.mpr (by linarith : -(μ₁ + μ₂) < 0)]
  have hden1 : 0 < 1 - Real.exp (-(μ₁ + μ₂)) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hden2 : 0 < 1 - Real.exp (-2 * μ₁) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hU : 0 < Real.exp ((2 * μ₁ + |μ₂ - μ₁|) / ((max 2 ⌊t₀⌋₊ : ℕ) : ℝ)) /
      ((1 - Real.exp (-(μ₁ + μ₂))) * (1 - Real.exp (-2 * μ₁))) := by positivity
  refine hle.trans_lt ?_
  rw [mul_div_assoc ((1 + Real.exp (-(μ₁ + μ₂))) / 2)]
  exact (mul_lt_mul_of_pos_right h1 hU).trans_eq (one_mul _)

private lemma sSup_doubleGainCore_eq_of_eq_zero {μ₁ μ₂ a b : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (ha : 0 ≤ a) (hab : a ≤ b) (hzero : ∀ s ∈ Ioo a b, pulsePsi s = 0) :
    sSup (doubleGainCore μ₁ μ₂ '' Ici a) = sSup (doubleGainCore μ₁ μ₂ '' Ici b) := by
  refine le_antisymm (csSup_le (nonempty_Ici.image _) ?_)
    (csSup_le_csSup (bddAbove_doubleGainCore hμ₁ hμ₂ ha) (nonempty_Ici.image _)
      (image_mono (Ici_subset_Ici.mpr hab)))
  rintro _ ⟨t, ht, rfl⟩
  rcases le_or_gt b t with hbt | htb
  · exact le_csSup (bddAbove_doubleGainCore hμ₁ hμ₂ (ha.trans hab)) (mem_image_of_mem _ hbt)
  · exact (doubleGainCore_le_of_eq_zero hμ₁ hμ₂ htb.le
      fun s hs ↦ hzero s ⟨ht.trans_lt hs.1, hs.2⟩).trans
      (le_csSup (bddAbove_doubleGainCore hμ₁ hμ₂ (ha.trans hab)) (mem_image_of_mem _ le_rfl))

private lemma bddAbove_const_mul_doubleGainCore {μ₁ μ₂ c t₀ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hc : 0 ≤ c) (ht₀ : 0 ≤ t₀) :
    BddAbove ((fun t ↦ c * doubleGainCore μ₁ μ₂ t) '' Ici t₀) := by
  obtain ⟨M, hM⟩ := bddAbove_doubleGainCore hμ₁ hμ₂ ht₀
  exact ⟨c * M, fun _ ⟨_, ht, h⟩ ↦ h ▸ mul_le_mul_of_nonneg_left (hM (mem_image_of_mem _ ht)) hc⟩

private lemma sSup_const_mul_doubleGainCore {μ₁ μ₂ c t₀ : ℝ} (hc : 0 ≤ c) :
    sSup ((fun t ↦ c * doubleGainCore μ₁ μ₂ t) '' Ici t₀) =
      c * sSup (doubleGainCore μ₁ μ₂ '' Ici t₀) := by
  have heq : (fun t ↦ c * doubleGainCore μ₁ μ₂ t) '' Ici t₀ =
      c • (doubleGainCore μ₁ μ₂ '' Ici t₀) := by ext y; simp [Set.mem_smul_set, smul_eq_mul]
  rw [heq, Real.sSup_smul_of_nonneg hc, smul_eq_mul]

private lemma inner_pulse_integrand_eq (μ₁ μ₂ c p : ℝ) :
    Real.exp (-μ₁ * p) * Real.exp (-μ₂ * p) * (c * pulsePsi p) / 1 =
      c * (Real.exp (-(μ₁ + μ₂) * p) * pulsePsi p) := by
  rw [div_one, ← Real.exp_add, show -μ₁ * p + -μ₂ * p = -(μ₁ + μ₂) * p by ring]; ring

private lemma outer_pulse_integrand_eq (μ₁ μ₂ c₁ c₂ s : ℝ) :
    Real.exp (-μ₁ * s) * (c₂ * pulsePsi s) * Real.exp (μ₂ * s) *
        (∫ p in Ioi s, Real.exp (-μ₁ * p) * Real.exp (-μ₂ * p) * (c₁ * pulsePsi p) / 1) =
      (c₁ * c₂) * (Real.exp ((μ₂ - μ₁) * s) * pulsePsi s * innerPulseTail (μ₁ + μ₂) s) := by
  simp_rw [inner_pulse_integrand_eq, integral_const_mul]; rw [← innerPulseTail]
  have hd : Real.exp (-μ₁ * s) * Real.exp (μ₂ * s) = Real.exp ((μ₂ - μ₁) * s) := by
    rw [← Real.exp_add]; congr 1; ring
  linear_combination c₁ * c₂ * pulsePsi s * innerPulseTail (μ₁ + μ₂) s * hd

private lemma outer_pulse_integral_eq (μ₁ μ₂ c₁ c₂ t : ℝ) :
    (1 : ℝ) * (Real.exp (μ₁ * t) ^ 2 * ∫ s in Ioi t,
      Real.exp (-μ₁ * s) * (c₂ * pulsePsi s) * Real.exp (μ₂ * s) *
        ∫ p in Ioi s, Real.exp (-μ₁ * p) * Real.exp (-μ₂ * p) * (c₁ * pulsePsi p) / 1) =
      (c₁ * c₂) * doubleGainCore μ₁ μ₂ t := by
  simp_rw [outer_pulse_integrand_eq, integral_const_mul]
  rw [one_mul, doubleGainCore, ← Real.exp_nat_mul]; push_cast; ring_nf

private lemma integrableOn_pulse_hDiag_tail {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] {ν₁ ν₂ a₁ a₂ : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (t₀ t : ℝ) :
    IntegrableOn (fun s ↦ Real.exp (-ν₁ * s) * Real.exp (-ν₂ * s) *
      (‖(a₁ * pulsePsi s) • ContinuousLinearMap.id ℝ H‖ *
        hDiag₁ (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
          (fun r ↦ Real.exp (-ν₁ * r)) (fun r ↦ Real.exp (ν₁ * r))
          (fun r ↦ Real.exp (-ν₂ * r)) (fun r ↦ Real.exp (ν₂ * r))
          (fun r ↦ (a₁ * pulsePsi r) • ContinuousLinearMap.id ℝ H)
          (fun r ↦ (a₂ * pulsePsi r) • ContinuousLinearMap.id ℝ H) t₀ s +
       ‖(a₂ * pulsePsi s) • ContinuousLinearMap.id ℝ H‖ *
        hDiag₂ (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
          (fun r ↦ Real.exp (-ν₁ * r)) (fun r ↦ Real.exp (ν₁ * r))
          (fun r ↦ Real.exp (-ν₂ * r)) (fun r ↦ Real.exp (ν₂ * r))
          (fun r ↦ (a₁ * pulsePsi r) • ContinuousLinearMap.id ℝ H)
          (fun r ↦ (a₂ * pulsePsi r) • ContinuousLinearMap.id ℝ H) t₀ s))
      (Ioi t) volume := by
  have hexp (s : ℝ) : Real.exp (-ν₁ * s) * Real.exp (-ν₂ * s) = Real.exp (-(ν₁ + ν₂) * s) := by
    rw [← Real.exp_add]; congr 1; ring
  have hrew (a C s : ℝ) : Real.exp (-(ν₁ + ν₂) * s) * (a * pulsePsi s * C) =
      (Real.exp (-(ν₁ + ν₂) * s) * pulsePsi s) * (a * C) := by ring
  have hbase := integrableOn_exp_mul_pulsePsi (add_pos hν₁ hν₂) t
  simp only [norm_pulseMulId ha₁, norm_pulseMulId ha₂, hDiag₁_def, hDiag₂_def, hexp, mul_add, hrew]
  exact (hbase.mul_const _).add (hbase.mul_const _)

private lemma isIntegralGainAdmissible_pulse_generic {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] {ν₁ ν₂ a₁ a₂ t₀ : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ht₀ : 0 ≤ t₀) :
    IsIntegralGainAdmissible (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
      (fun t ↦ Real.exp (-ν₁ * t)) (fun t ↦ Real.exp (ν₁ * t)) (fun t ↦ Real.exp (-ν₁ * t))
      (fun t ↦ Real.exp (-ν₂ * t)) (fun t ↦ Real.exp (ν₂ * t)) (fun t ↦ Real.exp (-ν₂ * t))
      (fun t : ℝ ↦ (a₁ * pulsePsi t) • ContinuousLinearMap.id ℝ H)
      (fun t : ℝ ↦ (a₂ * pulsePsi t) • ContinuousLinearMap.id ℝ H) t₀ := by
  have hint_exp (μ : ℝ) (hμ : 0 < μ) (t : ℝ) (_ : t₀ ≤ t) :
      IntegrableOn (fun s ↦ (1 : ℝ) * Real.exp (-μ * s) ^ 2) (Ioi t) volume := by
    simp_rw [show ∀ s : ℝ, (1 : ℝ) * Real.exp (-μ * s) ^ 2 = Real.exp (-(2 * μ) * s) from
      fun s ↦ by rw [one_mul, ← Real.exp_nat_mul]; push_cast; congr 1; ring]
    exact integrableOn_Ioi_exp_neg_mul (by positivity) t
  have hbdd_g (ν : ℝ) (hν : 0 < ν) :
      BddAbove ((fun t ↦ (1 : ℝ) * gWeight (fun _ ↦ 1) (fun r ↦ Real.exp (-ν * r))
        (fun r ↦ Real.exp (ν * r)) t) '' Ici t₀) := by
    simp_rw [one_mul, gWeight_exp_eq hν]; rw [nonempty_Ici.image_const]; exact bddAbove_singleton
  have hint_in (c : ℝ) (hc : 0 ≤ c) (s : ℝ) (_ : t₀ ≤ s) :
      IntegrableOn (fun p ↦ Real.exp (-ν₁ * p) * Real.exp (-ν₂ * p) *
        ‖(c * pulsePsi p) • ContinuousLinearMap.id ℝ H‖ / 1) (Ioi s) volume := by
    simp_rw [norm_pulseMulId hc, inner_pulse_integrand_eq]
    exact (integrableOn_exp_mul_pulsePsi (add_pos hν₁ hν₂) s).const_mul c
  have hint_out (μ₁ μ₂ c₁ c₂ : ℝ) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
      (t : ℝ) (_ : t₀ ≤ t) :
      IntegrableOn (fun s ↦ Real.exp (-μ₁ * s) *
        ‖(c₂ * pulsePsi s) • ContinuousLinearMap.id ℝ H‖ * Real.exp (μ₂ * s) * ∫ p in Ioi s,
          Real.exp (-μ₁ * p) * Real.exp (-μ₂ * p) *
            ‖(c₁ * pulsePsi p) • ContinuousLinearMap.id ℝ H‖ / 1) (Ioi t) volume := by
    simp_rw [norm_pulseMulId hc₁, norm_pulseMulId hc₂, outer_pulse_integrand_eq]
    exact (integrableOn_doubleGain_outer hμ₁ hμ₂ t).const_mul (c₁ * c₂)
  have hbdd_out (μ₁ μ₂ c₁ c₂ : ℝ) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
      BddAbove ((fun t ↦ (1 : ℝ) * (Real.exp (μ₁ * t) ^ 2 * ∫ s in Ioi t,
        Real.exp (-μ₁ * s) *
          ‖(c₂ * pulsePsi s) • ContinuousLinearMap.id ℝ H‖ * Real.exp (μ₂ * s) *
          ∫ p in Ioi s, Real.exp (-μ₁ * p) * Real.exp (-μ₂ * p) *
            ‖(c₁ * pulsePsi p) • ContinuousLinearMap.id ℝ H‖ / 1)) '' Ici t₀) := by
    simp_rw [norm_pulseMulId hc₁, norm_pulseMulId hc₂, outer_pulse_integral_eq]
    exact bddAbove_const_mul_doubleGainCore hμ₁ hμ₂ (mul_nonneg hc₁ hc₂) ht₀
  rw [isIntegralGainAdmissible_def]
  exact ⟨hint_exp ν₁ hν₁, hint_exp ν₂ hν₂, hint_exp ν₁ hν₁, hint_exp ν₂ hν₂,
    hbdd_g ν₁ hν₁, hbdd_g ν₂ hν₂, hint_in a₁ ha₁, hint_in a₂ ha₂,
    hint_out ν₁ ν₂ a₁ a₂ hν₁ hν₂ ha₁ ha₂, hint_out ν₁ ν₂ a₂ a₂ hν₁ hν₂ ha₂ ha₂,
    hint_out ν₂ ν₁ a₁ a₁ hν₂ hν₁ ha₁ ha₁, hint_out ν₂ ν₁ a₂ a₁ hν₂ hν₁ ha₂ ha₁,
    hbdd_out ν₁ ν₂ a₁ a₂ hν₁ hν₂ ha₁ ha₂, hbdd_out ν₁ ν₂ a₂ a₂ hν₁ hν₂ ha₂ ha₂,
    hbdd_out ν₂ ν₁ a₁ a₁ hν₂ hν₁ ha₁ ha₁, hbdd_out ν₂ ν₁ a₂ a₁ hν₂ hν₁ ha₂ ha₁,
    fun t _ ↦ integrableOn_pulse_hDiag_tail hν₁ hν₂ ha₁ ha₂ t₀ t⟩

/-- Admissibility of the integral-gain triple for `\eqref{Example2}` at every `t₀ ≥ 0`. -/
theorem isIntegralGainAdmissible_pulse {ν₁ ν₂ a₁ a₂ t₀ : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ht₀ : 0 ≤ t₀) :
    IsIntegralGainAdmissible (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
      (fun t ↦ Real.exp (-ν₁ * t)) (fun t ↦ Real.exp (ν₁ * t)) (fun t ↦ Real.exp (-ν₁ * t))
      (fun t ↦ Real.exp (-ν₂ * t)) (fun t ↦ Real.exp (ν₂ * t)) (fun t ↦ Real.exp (-ν₂ * t))
      (pulseA12 a₁) (pulseA21 a₂) t₀ :=
  isIntegralGainAdmissible_pulse_generic hν₁ hν₂ ha₁ ha₂ ht₀

end WeightsAndGainCore

/-! ### 4. Upper Matrix `\Pi_1^*(t_0)`, Gap Constancy, Perron Monotonicity, and Limit -/

section GainMatricesAndPerron

/-- Explicit upper-bound gain matrix `\Pi_1^*(t_0)` (`main.tex` lines 680–683), with
`[t₀] = max 2 ⌊t₀⌋₊` matching `main.tex` line 672. -/
@[expose] noncomputable def pulseGainUpperMatrix (ν₁ ν₂ a₁ a₂ t₀ : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  let k : ℝ := ((max 2 ⌊t₀⌋₊ : ℕ) : ℝ)
  let d : ℝ := 1 - Real.exp (-(ν₁ + ν₂))
  let c₁ : ℝ := Real.exp ((2 * ν₁ + |ν₂ - ν₁|) / k) / (d * (1 - Real.exp (-2 * ν₁)))
  let c₂ : ℝ := Real.exp ((2 * ν₂ + |ν₂ - ν₁|) / k) / (d * (1 - Real.exp (-2 * ν₂)))
  mat2x2 (2 * a₁ * a₂ * c₁) (2 * a₂ ^ 2 * c₁) (2 * a₁ ^ 2 * c₂) (2 * a₁ * a₂ * c₂)

theorem pulseGainUpperMatrix_def (ν₁ ν₂ a₁ a₂ t₀ : ℝ) :
    pulseGainUpperMatrix ν₁ ν₂ a₁ a₂ t₀ =
      let k : ℝ := ((max 2 ⌊t₀⌋₊ : ℕ) : ℝ)
      let d : ℝ := 1 - Real.exp (-(ν₁ + ν₂))
      let c₁ : ℝ := Real.exp ((2 * ν₁ + |ν₂ - ν₁|) / k) / (d * (1 - Real.exp (-2 * ν₁)))
      let c₂ : ℝ := Real.exp ((2 * ν₂ + |ν₂ - ν₁|) / k) / (d * (1 - Real.exp (-2 * ν₂)))
      mat2x2 (2 * a₁ * a₂ * c₁) (2 * a₂ ^ 2 * c₁) (2 * a₁ ^ 2 * c₂) (2 * a₁ * a₂ * c₂) := rfl

/-- Asymptotic limit gain matrix `\overline{\Pi}_1 = \lim_{t₀ → ∞} \Pi_1^*(t_0)`
(`main.tex` lines 689–694). -/
@[expose] noncomputable def pulseGainLimitMatrix (ν₁ ν₂ a₁ a₂ : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  let d : ℝ := 1 - Real.exp (-(ν₁ + ν₂))
  let c₁ : ℝ := 1 / (d * (1 - Real.exp (-2 * ν₁)))
  let c₂ : ℝ := 1 / (d * (1 - Real.exp (-2 * ν₂)))
  mat2x2 (2 * a₁ * a₂ * c₁) (2 * a₂ ^ 2 * c₁) (2 * a₁ ^ 2 * c₂) (2 * a₁ * a₂ * c₂)

theorem pulseGainLimitMatrix_def (ν₁ ν₂ a₁ a₂ : ℝ) :
    pulseGainLimitMatrix ν₁ ν₂ a₁ a₂ =
      let d : ℝ := 1 - Real.exp (-(ν₁ + ν₂))
      let c₁ : ℝ := 1 / (d * (1 - Real.exp (-2 * ν₁)))
      let c₂ : ℝ := 1 / (d * (1 - Real.exp (-2 * ν₂)))
      mat2x2 (2 * a₁ * a₂ * c₁) (2 * a₂ ^ 2 * c₁) (2 * a₁ ^ 2 * c₂) (2 * a₁ * a₂ * c₂) := rfl

private lemma integralGainMatrix_pulse_eq_doubleGainCore {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] (ν₁ ν₂ : ℝ) {a₁ a₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (t₀ : ℝ) :
    integralGainMatrix (fun _ ↦ 1) (fun _ ↦ 1)
      (fun r ↦ Real.exp (-ν₁ * r)) (fun r ↦ Real.exp (ν₁ * r))
      (fun r ↦ Real.exp (-ν₂ * r)) (fun r ↦ Real.exp (ν₂ * r))
      (fun r : ℝ ↦ (a₁ * pulsePsi r) • ContinuousLinearMap.id ℝ H)
      (fun r : ℝ ↦ (a₂ * pulsePsi r) • ContinuousLinearMap.id ℝ H) t₀ =
      mat2x2
        (2 * a₁ * a₂ * sSup (doubleGainCore ν₁ ν₂ '' Ici t₀))
        (2 * a₂ ^ 2 * sSup (doubleGainCore ν₁ ν₂ '' Ici t₀))
        (2 * a₁ ^ 2 * sSup (doubleGainCore ν₂ ν₁ '' Ici t₀))
        (2 * a₁ * a₂ * sSup (doubleGainCore ν₂ ν₁ '' Ici t₀)) := by
  have hentry (μ₁ μ₂ c₁ c₂ : ℝ) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
      2 * weightedSup (fun _ ↦ 1)
        (fun t ↦ Real.exp (μ₁ * t) ^ 2 * ∫ s in Ioi t,
          Real.exp (-μ₁ * s) * ‖(c₂ * pulsePsi s) • ContinuousLinearMap.id ℝ H‖ *
            Real.exp (μ₂ * s) * ∫ p in Ioi s,
              Real.exp (-μ₁ * p) * Real.exp (-μ₂ * p) *
                ‖(c₁ * pulsePsi p) • ContinuousLinearMap.id ℝ H‖ / 1) t₀ =
        2 * (c₁ * c₂) * sSup (doubleGainCore μ₁ μ₂ '' Ici t₀) := by
    rw [weightedSup_def]; simp_rw [norm_pulseMulId hc₁, norm_pulseMulId hc₂,
      outer_pulse_integral_eq, sSup_const_mul_doubleGainCore (mul_nonneg hc₁ hc₂)]; ring
  rw [integralGainMatrix_def, integralGainDiag_def, integralGainOff_def, integralGainOff_def,
    integralGainDiag_def, hentry ν₁ ν₂ a₁ a₂ ha₁ ha₂, hentry ν₁ ν₂ a₂ a₂ ha₂ ha₂,
    hentry ν₂ ν₁ a₁ a₁ ha₁ ha₁, hentry ν₂ ν₁ a₂ a₁ ha₂ ha₁]
  congr 1 <;> ring

private lemma forall_fin_two_mat2x2 {P : ℝ → ℝ → Prop} {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ}
    (h00 : P a₁ a₂) (h01 : P b₁ b₂) (h10 : P c₁ c₂) (h11 : P d₁ d₂) :
    ∀ i j, P (mat2x2 a₁ b₁ c₁ d₁ i j) (mat2x2 a₂ b₂ c₂ d₂ i j) := by
  intro i j; revert i j; rw [Fin.forall_fin_two, Fin.forall_fin_two, Fin.forall_fin_two]
  simpa only [mat2x2_apply_zero_zero, mat2x2_apply_zero_one, mat2x2_apply_one_zero,
    mat2x2_apply_one_one] using ⟨⟨h00, h01⟩, ⟨h10, h11⟩⟩

private lemma integralGainMatrix_pulse_le_generic {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] {ν₁ ν₂ a₁ a₂ t₀ : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ht₀ : 0 ≤ t₀) :
    ∀ i j, integralGainMatrix (fun _ ↦ 1) (fun _ ↦ 1)
      (fun r ↦ Real.exp (-ν₁ * r)) (fun r ↦ Real.exp (ν₁ * r))
      (fun r ↦ Real.exp (-ν₂ * r)) (fun r ↦ Real.exp (ν₂ * r))
      (fun r : ℝ ↦ (a₁ * pulsePsi r) • ContinuousLinearMap.id ℝ H)
      (fun r : ℝ ↦ (a₂ * pulsePsi r) • ContinuousLinearMap.id ℝ H) t₀ i j ≤
      pulseGainUpperMatrix ν₁ ν₂ a₁ a₂ t₀ i j := by
  rw [integralGainMatrix_pulse_eq_doubleGainCore ν₁ ν₂ ha₁ ha₂ t₀, pulseGainUpperMatrix_def]
  have h1 := (sSup_doubleGainCore_lt_upper hν₁ hν₂ ht₀).le
  have h2 := (sSup_doubleGainCore_lt_upper hν₂ hν₁ ht₀).le
  rw [add_comm ν₂ ν₁, abs_sub_comm ν₁ ν₂] at h2
  exact forall_fin_two_mat2x2 (by gcongr) (by gcongr) (by gcongr) (by gcongr)

/-- Entrywise upper bound `Π(t₀) ≤ Π_1^*(t_0)` for `\eqref{Example2}`. -/
theorem integralGainMatrix_pulse_le_pulseGainUpperMatrix {ν₁ ν₂ a₁ a₂ t₀ : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ht₀ : 0 ≤ t₀) :
    ∀ i j, integralGainMatrix (fun _ ↦ 1) (fun _ ↦ 1)
      (fun r ↦ Real.exp (-ν₁ * r)) (fun r ↦ Real.exp (ν₁ * r))
      (fun r ↦ Real.exp (-ν₂ * r)) (fun r ↦ Real.exp (ν₂ * r))
      (pulseA12 a₁) (pulseA21 a₂) t₀ i j ≤ pulseGainUpperMatrix ν₁ ν₂ a₁ a₂ t₀ i j :=
  integralGainMatrix_pulse_le_generic hν₁ hν₂ ha₁ ha₂ ht₀

/-- Strict entrywise inequality `Π(t₀) < Π_1^*(t_0)` for `ν₁, ν₂, a₁, a₂ > 0` and `t₀ ≥ 0`
(including `t₀ ≥ 2`), showing that `main.tex` lines 661–670 state a strict upper bound rather
than an equality. -/
theorem integralGainMatrix_pulse_lt_pulseGainUpperMatrix {ν₁ ν₂ a₁ a₂ t₀ : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ht₀ : 0 ≤ t₀) :
    ∀ i j, integralGainMatrix (fun _ ↦ 1) (fun _ ↦ 1)
      (fun r ↦ Real.exp (-ν₁ * r)) (fun r ↦ Real.exp (ν₁ * r))
      (fun r ↦ Real.exp (-ν₂ * r)) (fun r ↦ Real.exp (ν₂ * r))
      (pulseA12 a₁) (pulseA21 a₂) t₀ i j < pulseGainUpperMatrix ν₁ ν₂ a₁ a₂ t₀ i j := by
  rw [show pulseA12 a₁ = fun r : ℝ ↦ (a₁ * pulsePsi r) • ContinuousLinearMap.id ℝ ℝ from rfl,
    show pulseA21 a₂ = fun r : ℝ ↦ (a₂ * pulsePsi r) • ContinuousLinearMap.id ℝ ℝ from rfl,
    integralGainMatrix_pulse_eq_doubleGainCore ν₁ ν₂ ha₁.le ha₂.le t₀, pulseGainUpperMatrix_def]
  have h1 := sSup_doubleGainCore_lt_upper hν₁ hν₂ ht₀
  have h2 := sSup_doubleGainCore_lt_upper hν₂ hν₁ ht₀
  rw [add_comm ν₂ ν₁, abs_sub_comm ν₁ ν₂] at h2
  exact forall_fin_two_mat2x2 (by gcongr) (by gcongr) (by gcongr) (by gcongr)

private lemma integralGainMatrix_pulse_eq_of_eq_zero {ν₁ ν₂ a₁ a₂ a b : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha : 0 ≤ a) (hab : a ≤ b)
    (hz : ∀ s ∈ Ioo a b, pulsePsi s = 0) :
    integralGainMatrix (fun _ ↦ 1) (fun _ ↦ 1)
      (fun r ↦ Real.exp (-ν₁ * r)) (fun r ↦ Real.exp (ν₁ * r))
      (fun r ↦ Real.exp (-ν₂ * r)) (fun r ↦ Real.exp (ν₂ * r))
      (pulseA12 a₁) (pulseA21 a₂) a =
    integralGainMatrix (fun _ ↦ 1) (fun _ ↦ 1)
      (fun r ↦ Real.exp (-ν₁ * r)) (fun r ↦ Real.exp (ν₁ * r))
      (fun r ↦ Real.exp (-ν₂ * r)) (fun r ↦ Real.exp (ν₂ * r))
      (pulseA12 a₁) (pulseA21 a₂) b := by
  rw [show pulseA12 a₁ = fun r : ℝ ↦ (a₁ * pulsePsi r) • ContinuousLinearMap.id ℝ ℝ from rfl,
    show pulseA21 a₂ = fun r : ℝ ↦ (a₂ * pulsePsi r) • ContinuousLinearMap.id ℝ ℝ from rfl,
    integralGainMatrix_pulse_eq_doubleGainCore ν₁ ν₂ ha₁ ha₂ a,
    integralGainMatrix_pulse_eq_doubleGainCore ν₁ ν₂ ha₁ ha₂ b,
    sSup_doubleGainCore_eq_of_eq_zero hν₁ hν₂ ha hab hz,
    sSup_doubleGainCore_eq_of_eq_zero hν₂ hν₁ ha hab hz]

/-- Gap-constancy on `[p + 1/p, p + 1)` (`main.tex` line 671): `Π(t) = Π(p + 1)` for `p ≥ 2` and
`t ∈ [p + 1/p, p + 1)`. -/
theorem integralGainMatrix_pulse_eq_of_mem_gap {ν₁ ν₂ a₁ a₂ : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    {p : ℕ} (hp : 2 ≤ p) {t : ℝ} (ht : t ∈ Ico ((p : ℝ) + (p : ℝ)⁻¹) ((p : ℝ) + 1)) :
    integralGainMatrix (fun _ ↦ 1) (fun _ ↦ 1)
      (fun r ↦ Real.exp (-ν₁ * r)) (fun r ↦ Real.exp (ν₁ * r))
      (fun r ↦ Real.exp (-ν₂ * r)) (fun r ↦ Real.exp (ν₂ * r))
      (pulseA12 a₁) (pulseA21 a₂) t =
    integralGainMatrix (fun _ ↦ 1) (fun _ ↦ 1)
      (fun r ↦ Real.exp (-ν₁ * r)) (fun r ↦ Real.exp (ν₁ * r))
      (fun r ↦ Real.exp (-ν₂ * r)) (fun r ↦ Real.exp (ν₂ * r))
      (pulseA12 a₁) (pulseA21 a₂) ((p : ℝ) + 1) :=
  integralGainMatrix_pulse_eq_of_eq_zero hν₁ hν₂ ha₁ ha₂ (le_trans (by positivity) ht.1) ht.2.le
    fun _ hs ↦ pulsePsi_eq_zero_of_mem_gap hp (ht.1.trans hs.1.le) hs.2

/-- Initial gap-constancy on `[0, 2)` (`main.tex` line 672): `Π(t) = Π(2)` for `t ∈ [0, 2)`. -/
theorem integralGainMatrix_pulse_eq_of_mem_Ico_zero_two {ν₁ ν₂ a₁ a₂ : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) {t : ℝ} (ht : t ∈ Ico 0 2) :
    integralGainMatrix (fun _ ↦ 1) (fun _ ↦ 1)
      (fun r ↦ Real.exp (-ν₁ * r)) (fun r ↦ Real.exp (ν₁ * r))
      (fun r ↦ Real.exp (-ν₂ * r)) (fun r ↦ Real.exp (ν₂ * r))
      (pulseA12 a₁) (pulseA21 a₂) t =
    integralGainMatrix (fun _ ↦ 1) (fun _ ↦ 1)
      (fun r ↦ Real.exp (-ν₁ * r)) (fun r ↦ Real.exp (ν₁ * r))
      (fun r ↦ Real.exp (-ν₂ * r)) (fun r ↦ Real.exp (ν₂ * r))
      (pulseA12 a₁) (pulseA21 a₂) 2 :=
  integralGainMatrix_pulse_eq_of_eq_zero hν₁ hν₂ ha₁ ha₂ ht.1 ht.2.le
    fun _ hs ↦ pulsePsi_eq_zero_of_lt_two hs.2

/-- Entrywise monotonicity of `Matrix.perronRoot` for entrywise nonnegative `2 × 2` real
matrices: if `0 ≤ A i j ≤ B i j` for all `i, j`, then `Matrix.perronRoot A ≤ Matrix.perronRoot B`.
-/
theorem perronRoot_fin_two_mono_of_nonneg {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hAB : ∀ i j, A i j ≤ B i j) :
    Matrix.perronRoot A ≤ Matrix.perronRoot B :=
  Matrix.perronRoot_le_of_entrywise_le (Matrix.isEntrywiseNonneg_iff.mpr hA) hAB

/-- Convergence `\Pi_1^*(t_0) → \overline{\Pi}_1` as `t₀ → ∞` (`main.tex` line 689). -/
theorem tendsto_pulseGainUpperMatrix (ν₁ ν₂ a₁ a₂ : ℝ) :
    Tendsto (pulseGainUpperMatrix ν₁ ν₂ a₁ a₂) atTop (𝓝 (pulseGainLimitMatrix ν₁ ν₂ a₁ a₂)) := by
  have hfl : Tendsto (fun t₀ : ℝ ↦ ((max 2 ⌊t₀⌋₊ : ℕ) : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_id.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t₀ _
    exact (by linarith [Nat.lt_floor_add_one t₀] : t₀ + (-1) ≤ (⌊t₀⌋₊ : ℝ)).trans
      (by exact_mod_cast le_max_right 2 ⌊t₀⌋₊)
  have hterm (a c den : ℝ) :
      Tendsto (fun t₀ : ℝ ↦ a * (Real.exp (c / ((max 2 ⌊t₀⌋₊ : ℕ) : ℝ)) / den))
        atTop (𝓝 (a * (1 / den))) := by
    have hexp : Tendsto (fun t₀ : ℝ ↦ Real.exp (c / ((max 2 ⌊t₀⌋₊ : ℕ) : ℝ))) atTop (𝓝 1) := by
      simpa only [Function.comp_def, Real.exp_zero] using
        (Real.continuous_exp.tendsto 0).comp (tendsto_const_nhds.div_atTop hfl)
    simpa only [one_div] using ((hexp.div_const den).const_mul a)
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  revert i j; rw [Fin.forall_fin_two, Fin.forall_fin_two, Fin.forall_fin_two]
  simp only [pulseGainUpperMatrix_def, pulseGainLimitMatrix_def, mat2x2_apply_zero_zero,
    mat2x2_apply_zero_one, mat2x2_apply_one_zero, mat2x2_apply_one_one]
  exact ⟨⟨hterm _ _ _, hterm _ _ _⟩, ⟨hterm _ _ _, hterm _ _ _⟩⟩

/-- The asymptotic limit gain matrix `\overline{\Pi}_1` has zero determinant. -/
theorem pulseGainLimitMatrix_det (ν₁ ν₂ a₁ a₂ : ℝ) :
    (pulseGainLimitMatrix ν₁ ν₂ a₁ a₂).det = 0 := by rw [pulseGainLimitMatrix_def, mat2x2_det]; ring

/-- The Perron root of `\overline{\Pi}_1` equals its trace (`main.tex` line 696). -/
theorem perronRoot_pulseGainLimitMatrix_eq_trace {ν₁ ν₂ a₁ a₂ : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) :
    Matrix.perronRoot (pulseGainLimitMatrix ν₁ ν₂ a₁ a₂) =
      (pulseGainLimitMatrix ν₁ ν₂ a₁ a₂).trace := by
  refine perronRoot_fin_two_eq_trace_of_det_eq_zero ?_ (pulseGainLimitMatrix_det ν₁ ν₂ a₁ a₂)
  rw [pulseGainLimitMatrix_def, mat2x2_nonneg_iff]
  have hd : 0 < 1 - Real.exp (-(ν₁ + ν₂)) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hd₁ : 0 < 1 - Real.exp (-2 * ν₁) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hd₂ : 0 < 1 - Real.exp (-2 * ν₂) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  exact ⟨by positivity, by positivity, by positivity, by positivity⟩

/-- Exact small-gain threshold (`main.tex` line 699): `r_σ(\overline{\Pi}_1) < 1` iff
`a₁ a₂ < (1 - e^{-(ν₁ + ν₂)}) (1 - e^{-2ν₁}) (1 - e^{-2ν₂}) / (2 (2 - e^{-2ν₂} - e^{-2ν₁}))`. -/
theorem perronRoot_pulseGainLimitMatrix_lt_one_iff {ν₁ ν₂ a₁ a₂ : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) :
    Matrix.perronRoot (pulseGainLimitMatrix ν₁ ν₂ a₁ a₂) < 1 ↔
      a₁ * a₂ < (1 - Real.exp (-(ν₁ + ν₂))) * (1 - Real.exp (-2 * ν₁)) * (1 - Real.exp (-2 * ν₂)) /
        (2 * (2 - Real.exp (-2 * ν₂) - Real.exp (-2 * ν₁))) := by
  rw [perronRoot_pulseGainLimitMatrix_eq_trace hν₁ hν₂ ha₁ ha₂, pulseGainLimitMatrix_def,
    mat2x2_trace]
  have hd : 0 < 1 - Real.exp (-(ν₁ + ν₂)) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hd₁ : 0 < 1 - Real.exp (-2 * ν₁) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hd₂ : 0 < 1 - Real.exp (-2 * ν₂) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hsum : 0 < 2 - Real.exp (-2 * ν₂) - Real.exp (-2 * ν₁) := by linarith
  have halg (d d₁ d₂ : ℝ) (h0 : d ≠ 0) (h1 : d₁ ≠ 0) (h2 : d₂ ≠ 0) :
      2 * a₁ * a₂ * (1 / (d * d₁)) + 2 * a₁ * a₂ * (1 / (d * d₂)) =
        (a₁ * a₂) * (2 * (d₁ + d₂)) / (d * d₁ * d₂) := by field_simp; ring
  have heq := halg _ _ _ hd.ne' hd₁.ne' hd₂.ne'
  rw [show (1 - Real.exp (-2 * ν₁)) + (1 - Real.exp (-2 * ν₂)) =
    2 - Real.exp (-2 * ν₂) - Real.exp (-2 * ν₁) by ring] at heq
  rw [heq, div_lt_one (by positivity), lt_div_iff₀ (by positivity)]

end GainMatricesAndPerron

/-! ### 5. Asymptotic Stability of `\eqref{Example2}` and Infinite-Dimensional Check -/

section StabilityAndInfiniteDimensional

private lemma generic_pulse_exists_t0Star {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] {ν₁ ν₂ a₁ a₂ : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hgap : a₁ * a₂ < (1 - Real.exp (-(ν₁ + ν₂))) * (1 - Real.exp (-2 * ν₁)) *
      (1 - Real.exp (-2 * ν₂)) / (2 * (2 - Real.exp (-2 * ν₂) - Real.exp (-2 * ν₁)))) :
    ∃ t₀Star : ℝ, 2 ≤ t₀Star ∧ ∀ t₀ : ℝ, t₀Star ≤ t₀ →
      Matrix.perronRoot (integralGainMatrix (fun _ ↦ 1) (fun _ ↦ 1)
        (fun r ↦ Real.exp (-ν₁ * r)) (fun r ↦ Real.exp (ν₁ * r))
        (fun r ↦ Real.exp (-ν₂ * r)) (fun r ↦ Real.exp (ν₂ * r))
        (fun r : ℝ ↦ (a₁ * pulsePsi r) • ContinuousLinearMap.id ℝ H)
        (fun r : ℝ ↦ (a₂ * pulsePsi r) • ContinuousLinearMap.id ℝ H) t₀) < 1 := by
  obtain ⟨t₁, ht₁⟩ := eventually_perronRoot_fin_two_lt_one
    (tendsto_pulseGainUpperMatrix ν₁ ν₂ a₁ a₂)
    ((perronRoot_pulseGainLimitMatrix_lt_one_iff hν₁ hν₂ ha₁.le ha₂.le).mpr hgap)
  refine ⟨max 2 t₁, le_max_left _ _, fun t₀ ht₀ ↦ ?_⟩
  have hP_nn : ∀ i j, 0 ≤ integralGainMatrix (fun _ ↦ 1) (fun _ ↦ 1)
      (fun r ↦ Real.exp (-ν₁ * r)) (fun r ↦ Real.exp (ν₁ * r))
      (fun r ↦ Real.exp (-ν₂ * r)) (fun r ↦ Real.exp (ν₂ * r))
      (fun r : ℝ ↦ (a₁ * pulsePsi r) • ContinuousLinearMap.id ℝ H)
      (fun r : ℝ ↦ (a₂ * pulsePsi r) • ContinuousLinearMap.id ℝ H) t₀ i j :=
    integralGainMatrix_nonneg (fun _ _ ↦ zero_le_one) (fun _ _ ↦ zero_le_one)
      (fun _ _ ↦ (Real.exp_pos _).le) (fun _ _ ↦ (Real.exp_pos _).le)
      (fun _ _ ↦ (Real.exp_pos _).le) (fun _ _ ↦ (Real.exp_pos _).le)
  exact (perronRoot_fin_two_mono_of_nonneg hP_nn (integralGainMatrix_pulse_le_generic (H := H)
    hν₁ hν₂ ha₁.le ha₂.le (by linarith [le_max_left (2 : ℝ) t₁]))).trans_lt
    (ht₁ t₀ ((le_max_right 2 t₁).trans ht₀))

private lemma generic_pulse_asymptoticallyStable {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] {K : ProperCone ℝ H}
    (hK : IsGeneratingProperCone K) (hKsa : K.IsSelfDual) {ν₁ ν₂ a₁ a₂ : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hgap : a₁ * a₂ < (1 - Real.exp (-(ν₁ + ν₂))) * (1 - Real.exp (-2 * ν₁)) *
      (1 - Real.exp (-2 * ν₂)) / (2 * (2 - Real.exp (-2 * ν₂) - Real.exp (-2 * ν₁)))) :
    IsAsymptoticallyStableSystem 0
      (fun t ↦ blockOp ((-ν₁) • ContinuousLinearMap.id ℝ H)
        ((a₁ * pulsePsi t) • ContinuousLinearMap.id ℝ H)
        ((a₂ * pulsePsi t) • ContinuousLinearMap.id ℝ H)
        ((-ν₂) • ContinuousLinearMap.id ℝ H)) := by
  obtain ⟨t₀Star, ht₀Star2, hρ⟩ :=
    generic_pulse_exists_t0Star (H := H) hν₁ hν₂ ha₁ ha₂ hgap
  have ht₀Star0 : (0 : ℝ) ≤ t₀Star := by linarith
  have h1 : IsAdmissibleWeight 0 (fun _ : ℝ ↦ (1 : ℝ)) :=
    ⟨continuousOn_const, fun _ _ ↦ zero_lt_one⟩
  let cφ : ℝ := min (1 / (2 * ν₁)) (1 / (2 * ν₂))
  have hcφ : 0 < cφ := lt_min (by positivity) (by positivity)
  have hφ_ge : ∀ t : ℝ, t₀Star ≤ t → cφ ≤
      min (phiWeight (fun _ ↦ 1) (fun r ↦ Real.exp (ν₁ * r)) (fun r ↦ Real.exp (-ν₁ * r)) t)
        (phiWeight (fun _ ↦ 1) (fun r ↦ Real.exp (ν₂ * r)) (fun r ↦ Real.exp (-ν₂ * r)) t) :=
    fun t _ ↦ by rw [phiWeight_exp_eq hν₁ t, phiWeight_exp_eq hν₂ t]
  let w₀ : ℝ := 1 / ν₁ + 1 / ν₂
  have hw₀_pos : 0 < w₀ := by positivity
  have hw_eq (s : ℝ) : corollaryWeight (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
      (fun r ↦ Real.exp (-ν₁ * r)) (fun r ↦ Real.exp (ν₁ * r))
      (fun r ↦ Real.exp (-ν₂ * r)) (fun r ↦ Real.exp (ν₂ * r)) t₀Star s = w₀ := by
    rw [corollaryWeight_def]; simp_rw [weightedSup_def, gWeight_exp_eq hν₁, gWeight_exp_eq hν₂,
      one_mul, nonempty_Ici.image_const, csSup_singleton, div_one]; dsimp only [w₀]; ring
  let lam : ℝ := ν₁ + ν₂
  have hlam : 0 < lam := add_pos hν₁ hν₂
  have htail_eq : (fun s : ℝ ↦ Real.exp (-ν₁ * s) * Real.exp (-ν₂ * s) *
      corollaryWeight (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
        (fun r ↦ Real.exp (-ν₁ * r)) (fun r ↦ Real.exp (ν₁ * r))
        (fun r ↦ Real.exp (-ν₂ * r)) (fun r ↦ Real.exp (ν₂ * r)) t₀Star s *
        (‖(a₁ * pulsePsi s) • ContinuousLinearMap.id ℝ H‖ +
         ‖(a₂ * pulsePsi s) • ContinuousLinearMap.id ℝ H‖)) =
      fun s ↦ (w₀ * (a₁ + a₂)) * (Real.exp (-lam * s) * pulsePsi s) := by
    ext s
    rw [hw_eq s, norm_pulseMulId ha₁.le s, norm_pulseMulId ha₂.le s, ← Real.exp_add,
      show -ν₁ * s + -ν₂ * s = -lam * s by dsimp [lam]; ring]; ring
  let M : ℝ := w₀ * (1 + (a₁ + a₂) * (Real.exp lam / (1 - Real.exp (-lam))))
  have hden : 0 < 1 - Real.exp (-lam) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam))
  have hM_pos : 0 < M := by positivity
  let D : ℝ → ℝ := fun r ↦ w₀ + (w₀ * (a₁ + a₂)) *
    (Real.exp (lam * r) * ∫ s in Ioi r, Real.exp (-lam * s) * pulsePsi s)
  have hD_bounds (r : ℝ) (hr : t₀Star ≤ r) : w₀ ≤ D r ∧ D r ≤ M := by
    have hint_nn : 0 ≤ Real.exp (lam * r) * ∫ s in Ioi r, Real.exp (-lam * s) * pulsePsi s :=
      mul_nonneg (Real.exp_pos _).le (setIntegral_nonneg measurableSet_Ioi fun s _ ↦
        mul_nonneg (Real.exp_pos _).le (pulsePsi_nonneg s))
    have hint_ub := exp_mul_integral_pulsePsi_le hlam (ht₀Star2.trans hr)
    have hub := mul_le_mul_of_nonneg_left hint_ub (show 0 ≤ w₀ * (a₁ + a₂) by positivity)
    dsimp only [D, M]
    exact ⟨le_add_of_nonneg_right (mul_nonneg (by positivity) hint_nn),
      by linarith [show w₀ * (1 + (a₁ + a₂) * (Real.exp lam / (1 - Real.exp (-lam)))) =
        w₀ + w₀ * (a₁ + a₂) * (Real.exp lam / (1 - Real.exp (-lam))) by ring]⟩
  have hD_cont : ContinuousOn D (Ici t₀Star) :=
    continuousOn_const.add (continuousOn_const.mul
      ((by fun_prop : ContinuousOn (fun r ↦ Real.exp (lam * r)) (Ici t₀Star)).mul
        (continuousOn_setIntegral_Ioi (integrableOn_exp_mul_pulsePsi hlam t₀Star))))
  refine corollary_tail_asymptotic_stability
    (isWazewskiSystem_constNegId hK hKsa ν₁) (isWazewskiSystem_constNegId hK hKsa ν₂)
    (isLocBochnerIntegrableFrom_pulseMulId a₁) (isLocBochnerIntegrableFrom_pulseMulId a₂)
    (Eventually.of_forall fun t ↦ isConePositiveOp_pulseMulId K ha₁.le t)
    (Eventually.of_forall fun t ↦ isConePositiveOp_pulseMulId K ha₂.le t)
    (isDecoupledEvolutionBound_constNegId (H := H) ν₁)
    (isDecoupledEvolutionBound_constNegId (H := H) ν₂)
    h1 h1 h1 h1 ht₀Star0
    (isIntegralGainAdmissible_pulse_generic (H := H) hν₁ hν₂ ha₁.le ha₂.le ht₀Star0)
    (hρ t₀Star le_rfl) hcφ hφ_ge
    (fun t _ ↦ by rw [htail_eq]; exact (integrableOn_exp_mul_pulsePsi hlam t).const_mul _)
    (Or.inr ?_)
  have hexp_sum (r : ℝ) : Real.exp (ν₁ * r) * Real.exp (ν₂ * r) = Real.exp (lam * r) := by
    rw [← Real.exp_add]; congr 1; dsimp [lam]; ring
  have hmul (r : ℝ) : w₀ + Real.exp (lam * r) * (w₀ * (a₁ + a₂) *
      ∫ s in Ioi r, Real.exp (-lam * s) * pulsePsi s) = D r := by dsimp [D]; ring
  simp_rw [htail_eq, integral_const_mul, hw_eq, hexp_sum, hmul, min_self]
  have hlin_top : Tendsto (fun t : ℝ ↦ (t - t₀Star) / M) atTop atTop :=
    ((tendsto_id.atTop_add (tendsto_const_nhds (x := -t₀Star))).atTop_div_const hM_pos).congr
      fun t ↦ by simp only [id_eq]; ring
  refine tendsto_atTop_mono' atTop ?_ hlin_top
  filter_upwards [eventually_ge_atTop t₀Star] with t ht
  have hiv : IntervalIntegrable (fun r ↦ 1 / D r) volume t₀Star t :=
    ((continuousOn_const.div hD_cont fun r hr ↦ by linarith [(hD_bounds r hr).1]).mono
      Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
  rw [show (t - t₀Star) / M = ∫ _ in t₀Star..t, (1 / M : ℝ) by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring]
  exact intervalIntegral.integral_mono_on ht intervalIntegrable_const hiv fun r hr ↦
    div_le_div_of_nonneg_left zero_le_one (by linarith [(hD_bounds r hr.1).1])
      (hD_bounds r hr.1).2

/-- **Asymptotic stability of `\eqref{Example2}` (`main.tex` line 699)**: for `ν₁, ν₂, a₁, a₂ > 0`
and `a₁ a₂ < (1 - e^{-(ν₁ + ν₂)}) (1 - e^{-2ν₁}) (1 - e^{-2ν₂}) / (2 (2 - e^{-2ν₂} - e^{-2ν₁}))`,
`pulseBlockOp ν₁ ν₂ a₁ a₂` is asymptotically stable on `[0, ∞)`. -/
theorem pulse_asymptoticallyStable {ν₁ ν₂ a₁ a₂ : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hgap : a₁ * a₂ < (1 - Real.exp (-(ν₁ + ν₂))) * (1 - Real.exp (-2 * ν₁)) *
      (1 - Real.exp (-2 * ν₂)) / (2 * (2 - Real.exp (-2 * ν₂) - Real.exp (-2 * ν₁)))) :
    IsAsymptoticallyStableSystem 0 (pulseBlockOp ν₁ ν₂ a₁ a₂) :=
  generic_pulse_asymptoticallyStable isGeneratingProperCone_positive_real
    isSelfDual_positive_real hν₁ hν₂ ha₁ ha₂ hgap

/-- Infinite-dimensional real Hilbert space `ℝ × ℓ²(ℕ)` equipped with the `L²` product norm and
the Hilbert Lorentz cone (`main.tex` line 704). -/
abbrev LorentzL2 : Type := WithLp 2 (ℝ × lp (fun _ : ℕ ↦ ℝ) 2)

theorem LorentzL2_def : LorentzL2 = WithLp 2 (ℝ × lp (fun _ : ℕ ↦ ℝ) 2) := rfl

/-- Non-vacuity of the infinite-dimensional Hilbert space setting: `LorentzL2` is not
finite-dimensional over `ℝ`. -/
theorem not_finiteDimensional_lorentzL2 : ¬ FiniteDimensional ℝ LorentzL2 := by
  intro hfin
  let N : ℕ := Module.finrank ℝ LorentzL2 + 1
  let e : Fin N → LorentzL2 := fun i ↦ WithLp.toLp 2 (0, lp.single 2 i.1 (1 : ℝ))
  have hlin : LinearIndependent ℝ e := by
    rw [Fintype.linearIndependent_iff]; intro g hg j
    let coord : LorentzL2 →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ (WithLp.ofLp x).2 j.1, map_add' := fun _ _ ↦ by simp,
        map_smul' := fun _ _ ↦ by simp [smul_eq_mul] }
    have heval : (∑ i : Fin N, g i * (WithLp.snd (e i)) j.1) = 0 := by
      simpa [coord] using congrArg coord hg
    have hsing (i : Fin N) : (WithLp.snd (e i)) j.1 = if i = j then (1 : ℝ) else 0 := by
      change (lp.single (E := fun _ : ℕ ↦ ℝ) 2 i.1 (1 : ℝ)) j.1 = _
      rw [lp.single_apply, Pi.single_apply]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : j.1 ≠ i.1 := fun h ↦ hij (Fin.ext h.symm); simp [hij, hne]
    simpa [hsing] using heval
  exact absurd (Fintype.card_fin N ▸ hlin.fintype_card_le_finrank) (by omega)

/-- Infinite-dimensional lift of `\eqref{Example2}` on `WithLp 2 (LorentzL2 × LorentzL2)`
preserving `(ProperCone.secondOrderCone _).prodLp (ProperCone.secondOrderCone _)`. -/
@[expose] noncomputable def pulseLorentzBlockOp (ν₁ ν₂ a₁ a₂ : ℝ) (t : ℝ) :
    WithLp 2 (LorentzL2 × LorentzL2) →L[ℝ] WithLp 2 (LorentzL2 × LorentzL2) :=
  blockOp ((-ν₁) • ContinuousLinearMap.id ℝ LorentzL2)
    ((a₁ * pulsePsi t) • ContinuousLinearMap.id ℝ LorentzL2)
    ((a₂ * pulsePsi t) • ContinuousLinearMap.id ℝ LorentzL2)
    ((-ν₂) • ContinuousLinearMap.id ℝ LorentzL2)

theorem pulseLorentzBlockOp_def (ν₁ ν₂ a₁ a₂ t : ℝ) :
    pulseLorentzBlockOp ν₁ ν₂ a₁ a₂ t =
      blockOp ((-ν₁) • ContinuousLinearMap.id ℝ LorentzL2)
        ((a₁ * pulsePsi t) • ContinuousLinearMap.id ℝ LorentzL2)
        ((a₂ * pulsePsi t) • ContinuousLinearMap.id ℝ LorentzL2)
        ((-ν₂) • ContinuousLinearMap.id ℝ LorentzL2) := rfl

@[simp] theorem pulseLorentzBlockOp_apply (ν₁ ν₂ a₁ a₂ t : ℝ)
    (x : WithLp 2 (LorentzL2 × LorentzL2)) :
    pulseLorentzBlockOp ν₁ ν₂ a₁ a₂ t x =
      WithLp.toLp 2
        ((-ν₁) • x.fst + (a₁ * pulsePsi t) • x.snd,
         (a₂ * pulsePsi t) • x.fst + (-ν₂) • x.snd) := rfl

/-- Infinite-dimensional Wazewski verification: `pulseLorentzBlockOp` is a Wazewski system on
`[0, ∞)` with respect to `(ProperCone.secondOrderCone _).prodLp (ProperCone.secondOrderCone _)`.
-/
theorem pulseLorentz_isWazewskiSystem (ν₁ ν₂ : ℝ) {a₁ a₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) :
    IsWazewskiSystem 0 (pulseLorentzBlockOp ν₁ ν₂ a₁ a₂)
      ((ProperCone.secondOrderCone (lp (fun _ : ℕ ↦ ℝ) 2)).prodLp
        (ProperCone.secondOrderCone (lp (fun _ : ℕ ↦ ℝ) 2))) :=
  let hKsa : (ProperCone.secondOrderCone (lp (fun _ : ℕ ↦ ℝ) 2)).IsSelfDual :=
    ProperCone.isSelfDual_secondOrderCone
  isWazewskiSystem_pulseBlockOp_generic (isGeneratingProperCone_of_isSelfDual hKsa)
    hKsa ν₁ ν₂ ha₁ ha₂

/-- Infinite-dimensional Theorem 1 instantiation (`mainTheorem_estimate_selfadjoint`) for
`pulseLorentzBlockOp` under the threshold `main.tex` line 699. -/
theorem pulseLorentz_mainTheorem_estimate {ν₁ ν₂ a₁ a₂ : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hgap : a₁ * a₂ < (1 - Real.exp (-(ν₁ + ν₂))) * (1 - Real.exp (-2 * ν₁)) *
      (1 - Real.exp (-2 * ν₂)) / (2 * (2 - Real.exp (-2 * ν₂) - Real.exp (-2 * ν₁)))) :
    ∃ t₀Star : ℝ, 2 ≤ t₀Star ∧ ∀ t₀ : ℝ, t₀Star ≤ t₀ →
      ∀ (x₀ : WithLp 2 (LorentzL2 × LorentzL2)) {t : ℝ}, t₀ ≤ t →
        ‖trajFrom (pulseLorentzBlockOp ν₁ ν₂ a₁ a₂) t₀ x₀ t‖ ≤
          2 * Real.sqrt
              (hBound (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
                (fun r ↦ Real.exp (-ν₁ * r)) (fun r ↦ Real.exp (ν₁ * r))
                (fun r ↦ Real.exp (-ν₂ * r)) (fun r ↦ Real.exp (ν₂ * r))
                (fun r : ℝ ↦ (a₁ * pulsePsi r) • ContinuousLinearMap.id ℝ LorentzL2)
                (fun r : ℝ ↦ (a₂ * pulsePsi r) • ContinuousLinearMap.id ℝ LorentzL2) t₀ t₀ /
                min (1 / (2 * ν₁)) (1 / (2 * ν₂))) *
            Real.exp (-∫ s in t₀..t, 1 / (2 *
              hBound (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
                (fun r ↦ Real.exp (-ν₁ * r)) (fun r ↦ Real.exp (ν₁ * r))
                (fun r ↦ Real.exp (-ν₂ * r)) (fun r ↦ Real.exp (ν₂ * r))
                (fun r : ℝ ↦ (a₁ * pulsePsi r) • ContinuousLinearMap.id ℝ LorentzL2)
                (fun r : ℝ ↦ (a₂ * pulsePsi r) • ContinuousLinearMap.id ℝ LorentzL2) t₀ s)) *
            ‖x₀‖ := by
  obtain ⟨t₀Star, ht₀Star2, hρ⟩ :=
    generic_pulse_exists_t0Star (H := LorentzL2) hν₁ hν₂ ha₁ ha₂ hgap
  refine ⟨t₀Star, ht₀Star2, fun t₀ ht₀ x₀ t ht ↦ ?_⟩
  let K := ProperCone.secondOrderCone (lp (fun _ : ℕ ↦ ℝ) 2)
  have hKsa : K.IsSelfDual := ProperCone.isSelfDual_secondOrderCone
  have hKgen : IsGeneratingProperCone K := isGeneratingProperCone_of_isSelfDual hKsa
  have h1 : IsAdmissibleWeight 0 (fun _ : ℝ ↦ (1 : ℝ)) :=
    ⟨continuousOn_const, fun _ _ ↦ zero_lt_one⟩
  simpa only [← pulseLorentzBlockOp_def, phiWeight_exp_eq hν₁ t, phiWeight_exp_eq hν₂ t,
    min_self] using mainTheorem_estimate_selfadjoint
    (isWazewskiSystem_constNegId hKgen hKsa ν₁)
    (isWazewskiSystem_constNegId hKgen hKsa ν₂)
    (isLocBochnerIntegrableFrom_pulseMulId a₁) (isLocBochnerIntegrableFrom_pulseMulId a₂)
    (Eventually.of_forall fun r ↦ isConePositiveOp_pulseMulId K ha₁.le r)
    (Eventually.of_forall fun r ↦ isConePositiveOp_pulseMulId K ha₂.le r)
    (isDecoupledEvolutionBound_constNegId (H := LorentzL2) ν₁)
    (isDecoupledEvolutionBound_constNegId (H := LorentzL2) ν₂)
    h1 h1 h1 h1 (by linarith : 0 ≤ t₀)
    (isIntegralGainAdmissible_pulse_generic (H := LorentzL2) hν₁ hν₂ ha₁.le ha₂.le (by linarith))
    (hρ t₀ ht₀) x₀ ht

/-- Infinite-dimensional Corollary 1 asymptotic stability verification on `LorentzL2` under the
threshold `main.tex` line 699. -/
theorem pulseLorentz_isAsymptoticallyStable {ν₁ ν₂ a₁ a₂ : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hgap : a₁ * a₂ < (1 - Real.exp (-(ν₁ + ν₂))) * (1 - Real.exp (-2 * ν₁)) *
      (1 - Real.exp (-2 * ν₂)) / (2 * (2 - Real.exp (-2 * ν₂) - Real.exp (-2 * ν₁)))) :
    IsAsymptoticallyStableSystem 0 (pulseLorentzBlockOp ν₁ ν₂ a₁ a₂) :=
  let hKsa : (ProperCone.secondOrderCone (lp (fun _ : ℕ ↦ ℝ) 2)).IsSelfDual :=
    ProperCone.isSelfDual_secondOrderCone
  generic_pulse_asymptoticallyStable (isGeneratingProperCone_of_isSelfDual hKsa)
    hKsa hν₁ hν₂ ha₁ ha₂ hgap

end StabilityAndInfiniteDimensional

end Papers.arxiv_2503_09471
