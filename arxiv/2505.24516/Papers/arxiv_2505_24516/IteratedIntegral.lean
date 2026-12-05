/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paulo M. de Carvalho-Neto, Cícero L.
   Frota, Pedro G. P. Torelli, "A General Version of Carathéodory's Existence and Uniqueness
   Theorem", arXiv:2505.24516 (v1), https://arxiv.org/abs/2505.24516v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_24516.Defs

import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn

/-!
# Wendel's Gamma Inequality and Iterated Fractional Integral Contraction Estimate

Proves Wendel's two-sided inequality for the Euler Gamma function directly from the logarithmic
convexity of `Real.Gamma`, establishes continuity, nonnegativity, and comparison properties of the
iterated weighted Riemann–Liouville operator `iteratedWeightedRL`, derives the inductive
Beta–Gamma majorant bound via Hölder's inequality, and proves that a sufficiently high iterate is
uniformly strictly less than `1` on `[0, T]` under standard Lean axioms from `arXiv:2505.24516v1`.

## Main declarations

- `Papers.arxiv_2505_24516.wendel_gamma_ineq`,
  `Papers.arxiv_2505_24516.wendel_gamma_ratio_bounds`,
  `Papers.arxiv_2505_24516.gamma_div_gamma_add_le`: Wendel's inequalities for `Γ(x + a) / Γ(x)`.
- `Papers.arxiv_2505_24516.continuousOn_riemannLiouvilleIntegral_of_memLp_Ioc`: continuity of the
  Riemann–Liouville fractional integral on `[0, T]` for `L^q` integrands with `q > 1 / ρ`.
- `Papers.arxiv_2505_24516.iteratedWeightedRL_nonneg`,
  `Papers.arxiv_2505_24516.continuousOn_iteratedWeightedRL`,
  `Papers.arxiv_2505_24516.riemannLiouvilleIntegral_mul_le_iteratedWeightedRL`,
  `Papers.arxiv_2505_24516.le_mul_iteratedWeightedRL_of_succ_le`: regularity and comparison API
  for Volterra iterates.
- `Papers.arxiv_2505_24516.iteratedWeightedRL_le_beta_gamma`: inductive Beta–Gamma upper bound
  for `iteratedWeightedRL`.
- `Papers.arxiv_2505_24516.exists_iteratedWeightedRL_lt_one`,
  `Papers.arxiv_2505_24516.exists_ae_iteratedWeightedRL_lt_one`: eventual uniform and a.e. `< 1`
  contraction bound for `iteratedWeightedRL`.

## Source correspondence

- `Fract_Carath10.tex` (`arXiv:2505.24516v1`):
  - Section 3 Lemma `\ref{lemaint}` (L369–375): `exists_iteratedWeightedRL_lt_one`,
    `exists_ae_iteratedWeightedRL_lt_one`.
  - Section 3 Lemma `\ref{lemaint}` proof, inductive Beta–Gamma estimate (L377–430):
    `iteratedWeightedRL_le_beta_gamma`.
  - Section 3 Lemma `\ref{lemaint}` proof, Wendel's Gamma inequality and series convergence
    (L432–459): `wendel_gamma_ineq`, `wendel_gamma_ratio_bounds`, `gamma_div_gamma_add_le`.

## Formalization Notes

None in Lemma `\ref{lemaint}` (minor notation slips in the proof text write $\gamma$ for $\rho$ at
L382 and L424 and $\|f\|_{L^q(0, T)}$ for $\|g\|_{L^q(0, T)}$ at L435).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2505_24516

/-! ### Wendel's Gamma Inequality -/

section Wendel

private theorem gamma_add_le_rpow_mul_gamma {x a : ℝ} (hx : 0 < x) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    Real.Gamma (x + a) ≤ x ^ a * Real.Gamma x := by
  have hx1 : x + 1 ∈ Ioi (0 : ℝ) := mem_Ioi.mpr (by linarith)
  have hx0 : x ∈ Ioi (0 : ℝ) := mem_Ioi.mpr hx
  have hconv := Real.convexOn_log_Gamma.2 hx1 hx0 ha0 (sub_nonneg.mpr ha1) (add_sub_cancel a 1)
  simp only [Function.comp_apply, smul_eq_mul] at hconv
  have harg : a * (x + 1) + (1 - a) * x = x + a := by ring
  have hGpos : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx
  have hGa_pos : 0 < Real.Gamma (x + a) := Real.Gamma_pos_of_pos (by linarith)
  rw [harg, Real.Gamma_add_one hx.ne', Real.log_mul hx.ne' hGpos.ne'] at hconv
  have hrhs : a * (Real.log x + Real.log (Real.Gamma x)) + (1 - a) * Real.log (Real.Gamma x) =
      Real.log (x ^ a * Real.Gamma x) := by
    rw [Real.log_mul (Real.rpow_pos_of_pos hx a).ne' hGpos.ne', Real.log_rpow hx]; ring
  rw [hrhs] at hconv
  exact (Real.log_le_log_iff hGa_pos (mul_pos (Real.rpow_pos_of_pos hx a) hGpos)).mp hconv

/-- Wendel's two-sided inequality for the Gamma function: for `x > 0` and `0 < a ≤ 1`,
`(x / (x + a)) ^ (1 - a) ≤ Γ(x + a) / (x ^ a * Γ(x)) ≤ 1`. -/
theorem wendel_gamma_ineq {x a : ℝ} (hx : 0 < x) (ha0 : 0 < a) (ha1 : a ≤ 1) :
    (x / (x + a)) ^ (1 - a) ≤ Real.Gamma (x + a) / (x ^ a * Real.Gamma x) ∧
      Real.Gamma (x + a) / (x ^ a * Real.Gamma x) ≤ 1 := by
  have hxa : 0 < x + a := by linarith
  have hden : 0 < x ^ a * Real.Gamma x :=
    mul_pos (Real.rpow_pos_of_pos hx a) (Real.Gamma_pos_of_pos hx)
  refine ⟨?_, (div_le_one hden).mpr (gamma_add_le_rpow_mul_gamma hx ha0.le ha1)⟩
  have hupper2 := gamma_add_le_rpow_mul_gamma hxa (sub_nonneg.mpr ha1) (by linarith : 1 - a ≤ 1)
  have hsum : x + a + (1 - a) = x + 1 := by ring
  rw [hsum, Real.Gamma_add_one hx.ne'] at hupper2
  rw [Real.div_rpow hx.le hxa.le, div_le_div_iff₀ (Real.rpow_pos_of_pos hxa (1 - a)) hden]
  have hx_split : x ^ (1 - a) * (x ^ a * Real.Gamma x) = x * Real.Gamma x := by
    rw [← mul_assoc, ← Real.rpow_add hx, sub_add_cancel, Real.rpow_one]
  rw [hx_split]
  rwa [mul_comm ((x + a) ^ (1 - a))] at hupper2

/-- Reciprocal ratio form of Wendel's Gamma inequality: for `x > 0` and `0 < a ≤ 1`,
`1 / x ^ a ≤ Γ(x) / Γ(x + a) ≤ (x + a) ^ (1 - a) / x`. -/
theorem wendel_gamma_ratio_bounds {x a : ℝ} (hx : 0 < x) (ha0 : 0 < a) (ha1 : a ≤ 1) :
    1 / x ^ a ≤ Real.Gamma x / Real.Gamma (x + a) ∧
      Real.Gamma x / Real.Gamma (x + a) ≤ (x + a) ^ (1 - a) / x := by
  have hxa : 0 < x + a := by linarith
  have hGxa : 0 < Real.Gamma (x + a) := Real.Gamma_pos_of_pos hxa
  constructor
  · rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hx a) hGxa, one_mul, mul_comm]
    exact gamma_add_le_rpow_mul_gamma hx ha0.le ha1
  · have hupper2 := gamma_add_le_rpow_mul_gamma hxa (sub_nonneg.mpr ha1) (by linarith : 1 - a ≤ 1)
    have hsum : x + a + (1 - a) = x + 1 := by ring
    rw [hsum, Real.Gamma_add_one hx.ne'] at hupper2
    rw [div_le_div_iff₀ hGxa hx, mul_comm (Real.Gamma x) x]
    exact hupper2

/-- Upper bound for `Γ(x) / Γ(x + a)` from Wendel's inequality when `x > 0` and `0 < a ≤ 1`. -/
theorem gamma_div_gamma_add_le {x a : ℝ} (hx : 0 < x) (ha0 : 0 < a) (ha1 : a ≤ 1) :
    Real.Gamma x / Real.Gamma (x + a) ≤ (x + a) ^ (1 - a) / x :=
  (wendel_gamma_ratio_bounds hx ha0 ha1).2

end Wendel

/-! ### Fractional Integral Regularity on $L^q$ and Iterated Operator Comparison -/

section RegularityAndComparison

private theorem holderConjugate_div_sub_one {q : ℝ} (hq1 : 1 < q) :
    q.HolderConjugate (q / (q - 1)) :=
  (Real.holderConjugate_iff_eq_conjExponent hq1).mpr rfl

private theorem ennreal_holderConjugate_ofReal {p q : ℝ} (hpq : p.HolderConjugate q) :
    ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal q) :=
  ENNReal.holderConjugate_iff.mpr hpq.inv_add_inv_ennreal

private theorem beta_exponent_pos {ρ q : ℝ} (hρ : 0 < ρ) (hq1 : 1 < q) (hρq : 1 / ρ < q) :
    0 < (ρ * q - 1) / (q - 1) := by
  have h1 : 1 < ρ * q := by linarith [(div_lt_iff₀ hρ).mp hρq, mul_comm q ρ]
  exact div_pos (sub_pos.mpr h1) (sub_pos.mpr hq1)

private theorem kernel_rpow_identities {ρ q : ℝ} (hq1 : 1 < q) :
    let qStar := q / (q - 1)
    let β := (ρ * q - 1) / (q - 1)
    (ρ - 1) * qStar = β - 1 ∧ (ρ - 1 / q) * qStar = β ∧ β * (1 / qStar) = ρ - 1 / q := by
  have hq0 : q ≠ 0 := by linarith
  have hq1' : q - 1 ≠ 0 := by linarith
  dsimp only
  refine ⟨by field_simp; ring, by field_simp, by field_simp⟩

private theorem memLp_and_integral_kernel_rpow {ρ q t : ℝ}
    (hρ : 0 < ρ) (hq1 : 1 < q) (hρq : 1 / ρ < q) (ht : 0 < t) (k : ℕ) :
    let qStar := q / (q - 1)
    let β := (ρ * q - 1) / (q - 1)
    let f₂ := fun s : ℝ ↦ (t - s) ^ (ρ - 1) * s ^ ((k : ℝ) * (ρ - 1 / q))
    MemLp f₂ (ENNReal.ofReal qStar) (volume.restrict (Ioo 0 t)) ∧
      ∫ s in Ioo 0 t, ‖f₂ s‖ ^ qStar =
        Real.Gamma β * Real.Gamma ((k : ℝ) * β + 1) /
          Real.Gamma (((k + 1 : ℕ) : ℝ) * β + 1) * t ^ (((k + 1 : ℕ) : ℝ) * β) := by
  intro qStar β f₂
  have hβ : 0 < β := beta_exponent_pos hρ hq1 hρq
  have hkβ : 0 ≤ (k : ℝ) * β := mul_nonneg (Nat.cast_nonneg k) hβ.le
  have hGβ : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
  have hqStar_pos : 0 < qStar := div_pos (by linarith) (sub_pos.mpr hq1)
  obtain ⟨hid1, hid2, _⟩ := kernel_rpow_identities (ρ := ρ) hq1
  have hrl_int : RiemannLiouvilleIntegrable β 0 (fun s : ℝ ↦ (s - 0) ^ ((k : ℝ) * β)) t :=
    ((continuousOn_id.sub continuousOn_const).rpow_const fun _ _ ↦ Or.inr hkβ)
      |>.riemannLiouvilleIntegrable hβ
  rw [MeasureTheory.riemannLiouvilleIntegrable_iff] at hrl_int
  have hint_beta :
      IntegrableOn (fun s : ℝ ↦ (t - s) ^ (β - 1) * s ^ ((k : ℝ) * β)) (Ioo 0 t) := by
    have hmul : IntegrableOn
        (fun s ↦ Real.Gamma β * (((t - s) ^ (β - 1) / Real.Gamma β) • (s - 0) ^ ((k : ℝ) * β)))
        (Ioo 0 t) := hrl_int.const_mul (Real.Gamma β)
    exact hmul.congr_fun
      (fun _ _ ↦ by simp only [smul_eq_mul, sub_zero]; field_simp [hGβ.ne']) measurableSet_Ioo
  have hpt : ∀ s ∈ Ioo 0 t, ‖f₂ s‖ ^ qStar = (t - s) ^ (β - 1) * s ^ ((k : ℝ) * β) := by
    intro s hs
    have hts : 0 < t - s := sub_pos.mpr hs.2
    have hs0 : 0 < s := hs.1
    rw [Real.norm_of_nonneg (by dsimp only [f₂]; positivity)]
    dsimp only [f₂]
    rw [Real.mul_rpow (Real.rpow_nonneg hts.le _) (Real.rpow_nonneg hs0.le _),
      ← Real.rpow_mul hts.le, ← Real.rpow_mul hs0.le, hid1, mul_assoc, hid2]
  have hf₂_cont : ContinuousOn f₂ (Ioo 0 t) :=
    ContinuousOn.mul
      ((continuousOn_const.sub continuousOn_id).rpow_const fun _ hs ↦
        Or.inl (sub_pos.mpr hs.2).ne')
      (continuousOn_id.rpow_const fun _ hs ↦ Or.inl hs.1.ne')
  have hA : ENNReal.ofReal qStar ≠ 0 := (ENNReal.ofReal_pos.mpr hqStar_pos).ne'
  have hB : ENNReal.ofReal qStar ≠ ∞ := ENNReal.ofReal_ne_top
  have hmem : MemLp f₂ (ENNReal.ofReal qStar) (volume.restrict (Ioo 0 t)) := by
    rw [← memLp_norm_rpow_iff (hf₂_cont.aestronglyMeasurable measurableSet_Ioo) hA hB,
      ENNReal.toReal_ofReal hqStar_pos.le, ENNReal.div_self hA hB, memLp_one_iff_integrable]
    exact hint_beta.congr_fun (fun s hs ↦ (hpt s hs).symm) measurableSet_Ioo
  refine ⟨hmem, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioo hpt]
  have hval := MeasureTheory.riemannLiouvilleIntegral_sub_rpow
    (α := β) (β := (k : ℝ) * β) (a := 0) (x := t) hβ (by linarith) ht
  rw [MeasureTheory.riemannLiouvilleIntegral_def] at hval
  have hpull : (∫ s in Ioo 0 t, ((t - s) ^ (β - 1) / Real.Gamma β) • (s - 0) ^ ((k : ℝ) * β)) =
      (Real.Gamma β)⁻¹ * ∫ s in Ioo 0 t, (t - s) ^ (β - 1) * s ^ ((k : ℝ) * β) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
      simp only [smul_eq_mul, sub_zero]; ring
  rw [hpull, sub_zero, show β + (k : ℝ) * β + 1 = ((k + 1 : ℕ) : ℝ) * β + 1 by push_cast; ring,
    show β + (k : ℝ) * β = ((k + 1 : ℕ) : ℝ) * β by push_cast; ring] at hval
  calc ∫ s in Ioo 0 t, (t - s) ^ (β - 1) * s ^ ((k : ℝ) * β)
      = Real.Gamma β * ((Real.Gamma β)⁻¹ *
          ∫ s in Ioo 0 t, (t - s) ^ (β - 1) * s ^ ((k : ℝ) * β)) := by
        rw [← mul_assoc, mul_inv_cancel₀ hGβ.ne', one_mul]
    _ = Real.Gamma β * Real.Gamma ((k : ℝ) * β + 1) /
          Real.Gamma (((k + 1 : ℕ) : ℝ) * β + 1) * t ^ (((k + 1 : ℕ) : ℝ) * β) := by
        rw [hval]; ring

private theorem rpow_integral_norm_eq_toReal_eLpNorm {q : ℝ} {μ : Measure ℝ} (hq0 : 0 < q)
    {h : ℝ → ℝ} (hh : MemLp h (ENNReal.ofReal q) μ) :
    (∫ s, ‖h s‖ ^ q ∂μ) ^ (1 / q) = (eLpNorm h (ENNReal.ofReal q) μ).toReal := by
  have h1 := hh.eLpNorm_eq_integral_rpow_norm
    (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hq0.le] at h1
  have hint_nn : 0 ≤ ∫ s, ‖h s‖ ^ q ∂μ :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [h1, one_div, ENNReal.toReal_ofReal (Real.rpow_nonneg hint_nn _)]

private theorem riemannLiouvilleIntegrable_and_norm_le_of_memLp_ofReal
    {ρ q T : ℝ} (hρ : 0 < ρ) (hq1 : 1 < q) (hρq : 1 / ρ < q) (hT : 0 ≤ T)
    {h : ℝ → ℝ} (hh : MemLp h (ENNReal.ofReal q) (volume.restrict (Ioo 0 T)))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    let qStar := q / (q - 1)
    let β := (ρ * q - 1) / (q - 1)
    RiemannLiouvilleIntegrable ρ 0 h t ∧
      |MeasureTheory.riemannLiouvilleIntegral ρ 0 h t| ≤
        (T ^ (ρ - 1 / q) / (Real.Gamma ρ * β ^ (1 / qStar))) *
          (eLpNorm h (ENNReal.ofReal q) (volume.restrict (Ioo 0 T))).toReal := by
  intro qStar β
  have hβ : 0 < β := beta_exponent_pos hρ hq1 hρq
  have hq0 : 0 < q := by linarith
  have hqStar : 0 < qStar := div_pos hq0 (sub_pos.mpr hq1)
  have hGρ : 0 < Real.Gamma ρ := Real.Gamma_pos_of_pos hρ
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · refine ⟨MeasureTheory.riemannLiouvilleIntegrable_of_le le_rfl h, ?_⟩
    rw [MeasureTheory.riemannLiouvilleIntegral_of_le le_rfl, abs_zero]; positivity
  · have hsub : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2
    have hh_t : MemLp h (ENNReal.ofReal q) (volume.restrict (Ioo 0 t)) :=
      hh.mono_measure (Measure.restrict_mono hsub le_rfl)
    obtain ⟨hk_t, hker_int⟩ := memLp_and_integral_kernel_rpow hρ hq1 hρq ht0 0
    simp only [Nat.cast_zero, zero_mul, Real.rpow_zero, mul_one, zero_add, Real.Gamma_one,
      Nat.cast_one, one_mul] at hk_t hker_int
    have hker_int' : ∫ s in Ioo 0 t, ‖(t - s) ^ (ρ - 1)‖ ^ qStar = t ^ β / β := by
      rw [Real.Gamma_add_one hβ.ne'] at hker_int
      dsimp only [β, qStar] at hker_int ⊢
      rw [hker_int]
      have hβ' : (ρ * q - 1) / (q - 1) ≠ 0 := hβ.ne'
      have hGβ' : Real.Gamma ((ρ * q - 1) / (q - 1)) ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
      field_simp [hβ', hGβ']
    have hpq : qStar.HolderConjugate q := (holderConjugate_div_sub_one hq1).symm
    have hpq_enn : ENNReal.HolderConjugate (ENNReal.ofReal qStar) (ENNReal.ofReal q) :=
      ennreal_holderConjugate_ofReal hpq
    have hrl : RiemannLiouvilleIntegrable ρ 0 h t := by
      rw [MeasureTheory.riemannLiouvilleIntegrable_iff]
      have hdiv : IntegrableOn (fun s ↦ (Real.Gamma ρ)⁻¹ * ((t - s) ^ (ρ - 1) * h s))
          (Ioo 0 t) := (hk_t.integrable_mul hh_t).const_mul (Real.Gamma ρ)⁻¹
      exact hdiv.congr_fun (fun _ _ ↦ by simp only [smul_eq_mul]; ring) measurableSet_Ioo
    refine ⟨hrl, ?_⟩
    obtain ⟨_, _, hid3⟩ := kernel_rpow_identities (ρ := ρ) hq1
    have hρq_nn : 0 ≤ ρ - 1 / q := by rw [← hid3]; positivity
    have hker_rpow : (t ^ β / β) ^ (1 / qStar) ≤ T ^ (ρ - 1 / q) / β ^ (1 / qStar) := by
      rw [Real.div_rpow (Real.rpow_nonneg ht0.le _) hβ.le, ← Real.rpow_mul ht0.le, hid3]
      exact div_le_div_of_nonneg_right (Real.rpow_le_rpow ht0.le ht.2 hρq_nn) (by positivity)
    have hh_norm : (∫ s in Ioo 0 t, ‖h s‖ ^ q) ^ (1 / q) ≤
        (eLpNorm h (ENNReal.ofReal q) (volume.restrict (Ioo 0 T))).toReal := by
      rw [rpow_integral_norm_eq_toReal_eLpNorm hq0 hh_t]
      exact ENNReal.toReal_mono hh.eLpNorm_ne_top
        (eLpNorm_mono_measure h (Measure.restrict_mono hsub le_rfl))
    rw [MeasureTheory.riemannLiouvilleIntegral_def]
    calc |∫ s in Ioo 0 t, ((t - s) ^ (ρ - 1) / Real.Gamma ρ) • h s|
        ≤ ∫ s in Ioo 0 t, ‖((t - s) ^ (ρ - 1) / Real.Gamma ρ) • h s‖ :=
          Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
      _ = (Real.Gamma ρ)⁻¹ * ∫ s in Ioo 0 t, ‖(t - s) ^ (ρ - 1)‖ * ‖h s‖ := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hGρ,
            ← Real.norm_eq_abs ((t - s) ^ (ρ - 1))]; ring
      _ ≤ (Real.Gamma ρ)⁻¹ * ((∫ s in Ioo 0 t, ‖(t - s) ^ (ρ - 1)‖ ^ qStar) ^ (1 / qStar) *
            (∫ s in Ioo 0 t, ‖h s‖ ^ q) ^ (1 / q)) := by
          gcongr; exact MeasureTheory.integral_mul_norm_le_Lp_mul_Lq hpq hk_t hh_t
      _ ≤ (Real.Gamma ρ)⁻¹ * ((T ^ (ρ - 1 / q) / β ^ (1 / qStar)) *
            (eLpNorm h (ENNReal.ofReal q) (volume.restrict (Ioo 0 T))).toReal) := by
          rw [hker_int']; gcongr
      _ = (T ^ (ρ - 1 / q) / (Real.Gamma ρ * β ^ (1 / qStar))) *
            (eLpNorm h (ENNReal.ofReal q) (volume.restrict (Ioo 0 T))).toReal := by ring

private theorem continuousOn_riemannLiouvilleIntegral_of_memLp_ofReal {ρ q T : ℝ}
    (hρ : 0 < ρ) (hq1 : 1 < q) (hρq : 1 / ρ < q) (hT : 0 ≤ T)
    {h : ℝ → ℝ} (hh : MemLp h (ENNReal.ofReal q) (volume.restrict (Ioo 0 T))) :
    ContinuousOn (MeasureTheory.riemannLiouvilleIntegral ρ 0 h) (Icc 0 T) := by
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · simp [continuousOn_singleton]
  · let F : ℝ → ℝ := (Ioo 0 T).indicator h
    have hF_mem : MemLp F (ENNReal.ofReal q) volume :=
      (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr hh
    refine ContinuousOn.congr ?_ fun t ht ↦
      MeasureTheory.riemannLiouvilleIntegral_congr fun s hs ↦
        (indicator_of_mem (s := Ioo 0 T) ⟨hs.1, hs.2.trans_le ht.2⟩ h).symm
    rw [Metric.continuousOn_iff]
    intro t₀ ht₀ ε hε
    have hβ : 0 < (ρ * q - 1) / (q - 1) := beta_exponent_pos hρ hq1 hρq
    have hqStar : 0 < q / (q - 1) := div_pos (by linarith) (sub_pos.mpr hq1)
    have hGρ : 0 < Real.Gamma ρ := Real.Gamma_pos_of_pos hρ
    let K : ℝ := T ^ (ρ - 1 / q) / (Real.Gamma ρ * ((ρ * q - 1) / (q - 1)) ^ (1 / (q / (q - 1))))
    have hK : 0 < K := by dsimp only [K]; positivity
    have hη : 0 < ε / (4 * K) := by positivity
    obtain ⟨g, hg_sub, hg_mem⟩ := hF_mem.exists_boundedContinuous_eLpNorm_sub_le
      ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.mpr hη).ne'
    let If := MeasureTheory.riemannLiouvilleIntegral ρ 0 F
    let Ig := MeasureTheory.riemannLiouvilleIntegral ρ 0 (g : ℝ → ℝ)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp
      (MeasureTheory.continuousOn_riemannLiouvilleIntegral hρ hT g.continuous.continuousOn)
      t₀ ht₀ (ε / 2) (by linarith)
    refine ⟨δ, hδ_pos, fun t ht hdist ↦ ?_⟩
    have hF_res := hF_mem.restrict (Ioo 0 T)
    have hg_res := hg_mem.restrict (Ioo 0 T)
    have hbound : ∀ s ∈ Icc 0 T, |If s - Ig s| ≤ ε / 4 := fun s hs ↦ by
      have hF_int := (riemannLiouvilleIntegrable_and_norm_le_of_memLp_ofReal
        hρ hq1 hρq hT hF_res hs).1
      have hg_int := (riemannLiouvilleIntegrable_and_norm_le_of_memLp_ofReal
        hρ hq1 hρq hT hg_res hs).1
      dsimp only [If, Ig]; rw [← MeasureTheory.riemannLiouvilleIntegral_sub hF_int hg_int]
      have hle := (riemannLiouvilleIntegrable_and_norm_le_of_memLp_ofReal
        hρ hq1 hρq hT (hF_res.sub hg_res) hs).2
      have hnorm_le := ENNReal.toReal_le_of_le_ofReal hη.le
        ((eLpNorm_restrict_le _ _ _ (Ioo 0 T)).trans hg_sub)
      exact hle.trans ((mul_le_mul_of_nonneg_left hnorm_le hK.le).trans_eq
        (by field_simp [hK.ne']))
    have hg_diff : |Ig t - Ig t₀| < ε / 2 := by simpa [Real.dist_eq] using hδ t ht hdist
    have h1 := abs_sub (If t - Ig t + (Ig t - Ig t₀)) (If t₀ - Ig t₀)
    have h2 := abs_add_le (If t - Ig t) (Ig t - Ig t₀)
    rw [show If t - Ig t + (Ig t - Ig t₀) - (If t₀ - Ig t₀) = If t - If t₀ by ring] at h1
    rw [Real.dist_eq]; linarith [hbound t ht, hbound t₀ ht₀]

private theorem exists_finite_exponent_of_memLp {ρ T : ℝ} {q : ℝ≥0∞}
    (hρ : ρ ∈ Ioc 0 1) (hq : ENNReal.ofReal (1 / ρ) < q) {h : ℝ → ℝ}
    (hh : MemLp h q (volume.restrict (Ioo 0 T))) :
    ∃ q₀ : ℝ, 1 < q₀ ∧ 1 / ρ < q₀ ∧
      MemLp h (ENNReal.ofReal q₀) (volume.restrict (Ioo 0 T)) := by
  have h1ρ : 1 ≤ 1 / ρ := one_le_one_div hρ.1 hρ.2
  rcases eq_or_ne q ∞ with rfl | hq_ne_top
  · exact ⟨1 / ρ + 1, by linarith, by linarith, hh.mono_exponent le_top⟩
  · have hlt : 1 / ρ < q.toReal :=
      (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hq_ne_top).mp hq
    refine ⟨q.toReal, by linarith, hlt, ?_⟩
    rwa [ENNReal.ofReal_toReal hq_ne_top]

/-- If `h ∈ L^q(0, T)` with `ρ ∈ (0, 1]` and `q > 1 / ρ` (allowing `q = ∞`), then `h` is
Riemann–Liouville integrable of order `ρ` at every `t ∈ [0, T]`. -/
theorem riemannLiouvilleIntegrable_of_memLp_Ioc {ρ T : ℝ} {q : ℝ≥0∞}
    (hρ : ρ ∈ Ioc 0 1) (hq : ENNReal.ofReal (1 / ρ) < q) (hT : 0 ≤ T)
    {h : ℝ → ℝ} (hh : MemLp h q (volume.restrict (Ioo 0 T)))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    RiemannLiouvilleIntegrable ρ 0 h t := by
  obtain ⟨q₀, hq₀1, hρq₀, hh₀⟩ := exists_finite_exponent_of_memLp hρ hq hh
  exact (riemannLiouvilleIntegrable_and_norm_le_of_memLp_ofReal hρ.1 hq₀1 hρq₀ hT hh₀ ht).1

/-- Continuity of the Riemann–Liouville fractional integral on `[0, T]` for `h ∈ L^q(0, T)` with
`ρ ∈ (0, 1]` and `q > 1 / ρ` (allowing `q = ∞`). -/
theorem continuousOn_riemannLiouvilleIntegral_of_memLp_Ioc {ρ T : ℝ} {q : ℝ≥0∞}
    (hρ : ρ ∈ Ioc 0 1) (hq : ENNReal.ofReal (1 / ρ) < q) (hT : 0 ≤ T)
    {h : ℝ → ℝ} (hh : MemLp h q (volume.restrict (Ioo 0 T))) :
    ContinuousOn (MeasureTheory.riemannLiouvilleIntegral ρ 0 h) (Icc 0 T) := by
  obtain ⟨q₀, hq₀1, hρq₀, hh₀⟩ := exists_finite_exponent_of_memLp hρ hq hh
  exact continuousOn_riemannLiouvilleIntegral_of_memLp_ofReal hρ.1 hq₀1 hρq₀ hT hh₀

/-- Multiplying an `L^q(0, T)` function by a function continuous on `[0, T]` preserves
`L^q(0, T)` membership. -/
theorem memLp_mul_of_continuousOn {T : ℝ} {q : ℝ≥0∞} {g w : ℝ → ℝ}
    (hg : MemLp g q (volume.restrict (Ioo 0 T))) (hw : ContinuousOn w (Icc 0 T)) :
    MemLp (fun s ↦ g s * w s) q (volume.restrict (Ioo 0 T)) :=
  hg.mul (hw.memLp_top_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
    Ioo_subset_Icc_self)

private theorem riemannLiouvilleIntegral_nonneg_of_ae {ρ T : ℝ} (hρ : 0 < ρ) {f : ℝ → ℝ}
    (hf : ∀ᵐ s ∂volume.restrict (Ioo 0 T), 0 ≤ f s) {t : ℝ} (ht : t ∈ Icc 0 T) :
    0 ≤ MeasureTheory.riemannLiouvilleIntegral ρ 0 f t := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simp
  · rw [MeasureTheory.riemannLiouvilleIntegral_def]
    have hf_t : ∀ᵐ s ∂volume.restrict (Ioo 0 t), 0 ≤ f s :=
      ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl) hf
    have hGρ : 0 < Real.Gamma ρ := Real.Gamma_pos_of_pos hρ
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hf_t] with s hs hfs
    have hts : 0 < t - s := sub_pos.mpr hs.2
    rw [smul_eq_mul]; positivity

private theorem riemannLiouvilleIntegral_mono_of_ae {ρ T t : ℝ} (hρ : 0 < ρ) (ht : t ∈ Icc 0 T)
    {f₁ f₂ : ℝ → ℝ} (hf₁ : RiemannLiouvilleIntegrable ρ 0 f₁ t)
    (hf₂ : RiemannLiouvilleIntegrable ρ 0 f₂ t)
    (h12 : ∀ᵐ s ∂volume.restrict (Ioo 0 T), f₁ s ≤ f₂ s) :
    MeasureTheory.riemannLiouvilleIntegral ρ 0 f₁ t ≤
      MeasureTheory.riemannLiouvilleIntegral ρ 0 f₂ t := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simp
  · rw [MeasureTheory.riemannLiouvilleIntegrable_iff] at hf₁ hf₂
    rw [MeasureTheory.riemannLiouvilleIntegral_def, MeasureTheory.riemannLiouvilleIntegral_def]
    have h12_t : ∀ᵐ s ∂volume.restrict (Ioo 0 t), f₁ s ≤ f₂ s :=
      ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl) h12
    have hGρ : 0 < Real.Gamma ρ := Real.Gamma_pos_of_pos hρ
    refine integral_mono_ae hf₁ hf₂ ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, h12_t] with s hs hle
    simp only [smul_eq_mul]
    exact mul_le_mul_of_nonneg_left hle
      (div_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _) hGρ.le)

/-- Nonnegativity of `iteratedWeightedRL ρ g k` on `[0, T]` when `0 < ρ` and `g ≥ 0` a.e. on
`(0, T)`. -/
theorem iteratedWeightedRL_nonneg {ρ T : ℝ} (hρ : 0 < ρ) {g : ℝ → ℝ}
    (hg_nn : ∀ᵐ s ∂volume.restrict (Ioo 0 T), 0 ≤ g s) (k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    0 ≤ iteratedWeightedRL ρ g k t := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [iteratedWeightedRL_succ]
    refine riemannLiouvilleIntegral_nonneg_of_ae hρ ?_ ht
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hg_nn] with s hs hgs
    exact mul_nonneg hgs (ih (Ioo_subset_Icc_self hs))

private theorem continuousOn_iteratedWeightedRL_ofReal {ρ q T : ℝ}
    (hρ : 0 < ρ) (hq1 : 1 < q) (hρq : 1 / ρ < q) (hT : 0 ≤ T)
    {g : ℝ → ℝ} (hg : MemLp g (ENNReal.ofReal q) (volume.restrict (Ioo 0 T))) (k : ℕ) :
    ContinuousOn (iteratedWeightedRL ρ g k) (Icc 0 T) := by
  induction k with
  | zero =>
    rw [show iteratedWeightedRL ρ g 0 = fun _ ↦ (1 : ℝ) from funext (iteratedWeightedRL_zero ρ g)]
    exact continuousOn_const
  | succ k ih =>
    rw [show iteratedWeightedRL ρ g (k + 1) =
        MeasureTheory.riemannLiouvilleIntegral ρ 0 (fun s ↦ g s * iteratedWeightedRL ρ g k s) from
        funext (iteratedWeightedRL_succ ρ g k)]
    exact continuousOn_riemannLiouvilleIntegral_of_memLp_ofReal hρ hq1 hρq hT
      (memLp_mul_of_continuousOn hg ih)

/-- Continuity of `iteratedWeightedRL ρ g k` on `[0, T]` for `ρ ∈ (0, 1]` and `g ∈ L^q(0, T)` with
`q > 1 / ρ` (including `q = ∞`). -/
theorem continuousOn_iteratedWeightedRL {ρ T : ℝ} {q : ℝ≥0∞}
    (hρ : ρ ∈ Ioc 0 1) (hq : ENNReal.ofReal (1 / ρ) < q) (hT : 0 ≤ T)
    {g : ℝ → ℝ} (hg : MemLp g q (volume.restrict (Ioo 0 T))) (k : ℕ) :
    ContinuousOn (iteratedWeightedRL ρ g k) (Icc 0 T) := by
  obtain ⟨q₀, hq₀1, hρq₀, hg₀⟩ := exists_finite_exponent_of_memLp hρ hq hg
  exact continuousOn_iteratedWeightedRL_ofReal hρ.1 hq₀1 hρq₀ hT hg₀ k

/-- For `ρ ∈ (0, 1]` and `g ∈ L^q(0, T)` with `q > 1 / ρ`, `s ↦ g s * iteratedWeightedRL ρ g k s`
belongs to `L^q(0, T)`. -/
theorem memLp_mul_iteratedWeightedRL {ρ T : ℝ} {q : ℝ≥0∞}
    (hρ : ρ ∈ Ioc 0 1) (hq : ENNReal.ofReal (1 / ρ) < q) (hT : 0 ≤ T)
    {g : ℝ → ℝ} (hg : MemLp g q (volume.restrict (Ioo 0 T))) (k : ℕ) :
    MemLp (fun s ↦ g s * iteratedWeightedRL ρ g k s) q (volume.restrict (Ioo 0 T)) :=
  memLp_mul_of_continuousOn hg (continuousOn_iteratedWeightedRL hρ hq hT hg k)

/-- For `ρ ∈ (0, 1]` and `g ∈ L^q(0, T)` with `q > 1 / ρ`, `s ↦ g s * iteratedWeightedRL ρ g k s`
is Riemann–Liouville integrable of order `ρ` at every `t ∈ [0, T]`. -/
theorem riemannLiouvilleIntegrable_mul_iteratedWeightedRL {ρ T : ℝ} {q : ℝ≥0∞}
    (hρ : ρ ∈ Ioc 0 1) (hq : ENNReal.ofReal (1 / ρ) < q) (hT : 0 ≤ T)
    {g : ℝ → ℝ} (hg : MemLp g q (volume.restrict (Ioo 0 T))) (k : ℕ)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    RiemannLiouvilleIntegrable ρ 0 (fun s ↦ g s * iteratedWeightedRL ρ g k s) t :=
  riemannLiouvilleIntegrable_of_memLp_Ioc hρ hq hT (memLp_mul_iteratedWeightedRL hρ hq hT hg k) ht

/-- One-step comparison estimate for weighted Riemann–Liouville integrals against
`iteratedWeightedRL`: if `w` is continuous on `[0, T]` and `w t ≤ c * iteratedWeightedRL ρ g k t`
on `[0, T]`, then `I_{0^+}^ρ (g * w) t ≤ c * iteratedWeightedRL ρ g (k + 1) t` on `[0, T]`. -/
theorem riemannLiouvilleIntegral_mul_le_iteratedWeightedRL {ρ T c : ℝ} {q : ℝ≥0∞}
    (hρ : ρ ∈ Ioc 0 1) (hq : ENNReal.ofReal (1 / ρ) < q) (hT : 0 ≤ T)
    {g w : ℝ → ℝ} (hg : MemLp g q (volume.restrict (Ioo 0 T)))
    (hg_nn : ∀ᵐ s ∂volume.restrict (Ioo 0 T), 0 ≤ g s)
    (hw : ContinuousOn w (Icc 0 T)) {k : ℕ}
    (hw_le : ∀ t ∈ Icc 0 T, w t ≤ c * iteratedWeightedRL ρ g k t)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    MeasureTheory.riemannLiouvilleIntegral ρ 0 (fun s ↦ g s * w s) t ≤
      c * iteratedWeightedRL ρ g (k + 1) t := by
  have hgw_int : RiemannLiouvilleIntegrable ρ 0 (fun s ↦ g s * w s) t :=
    riemannLiouvilleIntegrable_of_memLp_Ioc hρ hq hT (memLp_mul_of_continuousOn hg hw) ht
  have hgk_int : RiemannLiouvilleIntegrable ρ 0 (fun s ↦ g s * iteratedWeightedRL ρ g k s) t :=
    riemannLiouvilleIntegrable_mul_iteratedWeightedRL hρ hq hT hg k ht
  have hle : MeasureTheory.riemannLiouvilleIntegral ρ 0 (fun s ↦ g s * w s) t ≤
      MeasureTheory.riemannLiouvilleIntegral ρ 0
        (c • fun s ↦ g s * iteratedWeightedRL ρ g k s) t := by
    refine riemannLiouvilleIntegral_mono_of_ae hρ.1 ht hgw_int (hgk_int.smul c) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hg_nn] with s hs hgs
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left (hw_le s (Ioo_subset_Icc_self hs)) hgs]
  refine hle.trans_eq ?_
  rw [MeasureTheory.riemannLiouvilleIntegral_const_smul, smul_eq_mul, iteratedWeightedRL_succ]

/-- Iterated comparison principle for sequences of continuous functions satisfying
`u 0 t ≤ c` and `u (k + 1) t ≤ I_{0^+}^ρ (g * u k) t` on `[0, T]`. -/
theorem le_mul_iteratedWeightedRL_of_succ_le {ρ T c : ℝ} {q : ℝ≥0∞}
    (hρ : ρ ∈ Ioc 0 1) (hq : ENNReal.ofReal (1 / ρ) < q) (hT : 0 ≤ T)
    {g : ℝ → ℝ} (hg : MemLp g q (volume.restrict (Ioo 0 T)))
    (hg_nn : ∀ᵐ s ∂volume.restrict (Ioo 0 T), 0 ≤ g s)
    {u : ℕ → ℝ → ℝ} (hu_cont : ∀ k, ContinuousOn (u k) (Icc 0 T))
    (hu_zero : ∀ t ∈ Icc 0 T, u 0 t ≤ c)
    (hu_succ : ∀ k, ∀ t ∈ Icc 0 T,
      u (k + 1) t ≤ MeasureTheory.riemannLiouvilleIntegral ρ 0 (fun s ↦ g s * u k s) t)
    (k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    u k t ≤ c * iteratedWeightedRL ρ g k t := by
  induction k generalizing t with
  | zero => simpa using hu_zero t ht
  | succ k ih =>
    exact (hu_succ k t ht).trans
      (riemannLiouvilleIntegral_mul_le_iteratedWeightedRL hρ hq hT hg hg_nn (hu_cont k)
        (fun s hs ↦ ih hs) ht)

end RegularityAndComparison

/-! ### Inductive Beta–Gamma Bound and Contraction Estimate -/

section BetaGammaAndContraction

private theorem iteratedWeightedRL_le_beta_gamma_succ_one {ρ q T : ℝ}
    (hρ : 0 < ρ) (hq1 : 1 < q) (hρq : 1 / ρ < q) (hT : 0 ≤ T)
    {g : ℝ → ℝ} (hg : MemLp g (ENNReal.ofReal q) (volume.restrict (Ioo 0 T)))
    (hg_nn : ∀ᵐ s ∂volume.restrict (Ioo 0 T), 0 ≤ g s)
    (k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    let qStar := q / (q - 1)
    let β := (ρ * q - 1) / (q - 1)
    let Nq := (∫ s in Ioo 0 T, |g s| ^ q) ^ (1 / q)
    iteratedWeightedRL ρ g k t ≤
      (Nq / Real.Gamma ρ) ^ k *
        (Real.Gamma β ^ k / Real.Gamma ((k : ℝ) * β + 1)) ^ (1 / qStar) *
          t ^ ((k : ℝ) * (ρ - 1 / q)) := by
  intro qStar β Nq
  have hβ : 0 < β := beta_exponent_pos hρ hq1 hρq
  have hq0 : 0 < q := by linarith
  have hqStar : 0 < qStar := div_pos hq0 (sub_pos.mpr hq1)
  have hGρ : 0 < Real.Gamma ρ := Real.Gamma_pos_of_pos hρ
  have hGβ : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
  have hNq_nn : 0 ≤ Nq :=
    Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _
  obtain ⟨_, _, hid3⟩ := kernel_rpow_identities (ρ := ρ) hq1
  have hρq_sub : 0 < ρ - 1 / q := by rw [← hid3]; positivity
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · rw [iteratedWeightedRL_of_le ρ g (Nat.succ_le_succ (Nat.zero_le k)) le_rfl,
        Real.zero_rpow (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos k)) hρq_sub).ne', mul_zero]
    · let Ak : ℝ := (Nq / Real.Gamma ρ) ^ k *
        (Real.Gamma β ^ k / Real.Gamma ((k : ℝ) * β + 1)) ^ (1 / qStar)
      have hGk1 : 0 < Real.Gamma ((k : ℝ) * β + 1) := Real.Gamma_pos_of_pos (by positivity)
      have hGk2 : 0 < Real.Gamma (((k + 1 : ℕ) : ℝ) * β + 1) :=
        Real.Gamma_pos_of_pos (by positivity)
      have hAk_nn : 0 ≤ Ak := by dsimp only [Ak]; positivity
      have hsub : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2
      have hg_t := hg.mono_measure (Measure.restrict_mono hsub le_rfl)
      let f₂ : ℝ → ℝ := fun s ↦ (t - s) ^ (ρ - 1) * s ^ ((k : ℝ) * (ρ - 1 / q))
      obtain ⟨hf₂_mem, hf₂_int_eq⟩ := memLp_and_integral_kernel_rpow hρ hq1 hρq ht0 k
      have hpq : q.HolderConjugate qStar := holderConjugate_div_sub_one hq1
      have hpq_enn := ennreal_holderConjugate_ofReal hpq
      have hgSk_rl := (riemannLiouvilleIntegrable_and_norm_le_of_memLp_ofReal hρ hq1 hρq hT
        (memLp_mul_of_continuousOn hg (continuousOn_iteratedWeightedRL_ofReal hρ hq1 hρq hT hg k))
        ht).1
      rw [MeasureTheory.riemannLiouvilleIntegrable_iff] at hgSk_rl
      have hmajor_int : IntegrableOn
          (fun s : ℝ ↦ (Ak / Real.Gamma ρ) * (‖g s‖ * ‖f₂ s‖)) (Ioo 0 t) :=
        (hg_t.norm.integrable_mul hf₂_mem.norm).const_mul (Ak / Real.Gamma ρ)
      have hstep1 : iteratedWeightedRL ρ g (k + 1) t ≤
          (Ak / Real.Gamma ρ) * ∫ s in Ioo 0 t, ‖g s‖ * ‖f₂ s‖ := by
        rw [iteratedWeightedRL_succ, MeasureTheory.riemannLiouvilleIntegral_def,
          ← integral_const_mul]
        refine setIntegral_mono_on hgSk_rl hmajor_int measurableSet_Ioo fun s hs ↦ ?_
        have hts : 0 < t - s := sub_pos.mpr hs.2
        have hs0 : 0 < s := hs.1
        have hs_Icc : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
        have hSk_nn := iteratedWeightedRL_nonneg hρ hg_nn k hs_Icc
        have hSk_le := ih hs_Icc
        rw [smul_eq_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by dsimp only [f₂]; positivity)]
        calc (t - s) ^ (ρ - 1) / Real.Gamma ρ * (g s * iteratedWeightedRL ρ g k s)
            ≤ (t - s) ^ (ρ - 1) / Real.Gamma ρ * (|g s| * iteratedWeightedRL ρ g k s) := by
              gcongr; exact le_abs_self (g s)
          _ ≤ (t - s) ^ (ρ - 1) / Real.Gamma ρ *
                (|g s| * (Ak * s ^ ((k : ℝ) * (ρ - 1 / q)))) := by gcongr
          _ = Ak / Real.Gamma ρ * (|g s| * f₂ s) := by dsimp only [f₂]; ring
      have hholder := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq hpq hg_t hf₂_mem
      have hg_norm_le : (∫ s in Ioo 0 t, ‖g s‖ ^ q) ^ (1 / q) ≤ Nq := by
        have hNq_eq : Nq = (eLpNorm g (ENNReal.ofReal q) (volume.restrict (Ioo 0 T))).toReal := by
          simpa only [Nq, Real.norm_eq_abs] using rpow_integral_norm_eq_toReal_eLpNorm hq0 hg
        rw [rpow_integral_norm_eq_toReal_eLpNorm hq0 hg_t, hNq_eq]
        exact ENNReal.toReal_mono hg.eLpNorm_ne_top
          (eLpNorm_mono_measure g (Measure.restrict_mono hsub le_rfl))
      obtain ⟨_, _, hid3⟩ := kernel_rpow_identities (ρ := ρ) hq1
      let J := Real.Gamma β * Real.Gamma ((k : ℝ) * β + 1) /
        Real.Gamma (((k + 1 : ℕ) : ℝ) * β + 1)
      have hcomb : (Ak / Real.Gamma ρ) * (Nq * (J * t ^ (((k + 1 : ℕ) : ℝ) * β)) ^ (1 / qStar)) =
          (Nq / Real.Gamma ρ) ^ (k + 1) *
            (Real.Gamma β ^ (k + 1) / Real.Gamma (((k + 1 : ℕ) : ℝ) * β + 1)) ^ (1 / qStar) *
              t ^ (((k + 1 : ℕ) : ℝ) * (ρ - 1 / q)) := by
        have hc1 : 0 ≤ Real.Gamma β ^ k / Real.Gamma ((k : ℝ) * β + 1) := by positivity
        have hc2 : 0 ≤ J := by dsimp only [J]; positivity
        rw [Real.mul_rpow hc2 (Real.rpow_nonneg ht0.le _), ← Real.rpow_mul ht0.le,
          mul_assoc _ β (1 / qStar), hid3]
        have hprod_gamma : (Real.Gamma β ^ k / Real.Gamma ((k : ℝ) * β + 1)) ^ (1 / qStar) *
            J ^ (1 / qStar) = (Real.Gamma β ^ (k + 1) /
              Real.Gamma (((k + 1 : ℕ) : ℝ) * β + 1)) ^ (1 / qStar) := by
          rw [← Real.mul_rpow hc1 hc2]; congr 1; dsimp only [J]; rw [pow_succ]
          field_simp [hGk1.ne', hGk2.ne']
        dsimp only [Ak]; rw [pow_succ, ← hprod_gamma]; ring
      calc iteratedWeightedRL ρ g (k + 1) t
          ≤ (Ak / Real.Gamma ρ) * ∫ s in Ioo 0 t, ‖g s‖ * ‖f₂ s‖ := hstep1
        _ ≤ (Ak / Real.Gamma ρ) * ((∫ s in Ioo 0 t, ‖g s‖ ^ q) ^ (1 / q) *
              (∫ s in Ioo 0 t, ‖f₂ s‖ ^ qStar) ^ (1 / qStar)) := by gcongr
        _ ≤ (Ak / Real.Gamma ρ) * (Nq * (∫ s in Ioo 0 t, ‖f₂ s‖ ^ qStar) ^ (1 / qStar)) := by
            gcongr
        _ = (Nq / Real.Gamma ρ) ^ (k + 1) *
              (Real.Gamma β ^ (k + 1) / Real.Gamma (((k + 1 : ℕ) : ℝ) * β + 1)) ^ (1 / qStar) *
              t ^ (((k + 1 : ℕ) : ℝ) * (ρ - 1 / q)) := by rw [hf₂_int_eq]; exact hcomb

/-- Inductive Beta–Gamma upper bound for `iteratedWeightedRL ρ g k t` for `k ≥ 1`, `ρ ∈ (0, 1)`,
`q > 1 / ρ`, `T > 0`, and `t ∈ [0, T]`. -/
theorem iteratedWeightedRL_le_beta_gamma {ρ q T : ℝ}
    (hρ : ρ ∈ Ioo 0 1) (hρq : 1 / ρ < q) (hT : 0 < T)
    {g : ℝ → ℝ} (hg : MemLp g (ENNReal.ofReal q) (volume.restrict (Ioo 0 T)))
    (hg_nn : ∀ᵐ s ∂volume.restrict (Ioo 0 T), 0 ≤ g s)
    {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : t ∈ Icc 0 T) :
    let qStar := q / (q - 1)
    let β := (ρ * q - 1) / (q - 1)
    iteratedWeightedRL ρ g k t ≤
      ((∫ s in Ioo 0 T, |g s| ^ q) ^ (1 / q) / Real.Gamma ρ) ^ k *
        (Real.Gamma β ^ k / ((k : ℝ) * β * Real.Gamma ((k : ℝ) * β))) ^ (1 / qStar) *
          t ^ ((k : ℝ) * (ρ - 1 / q)) := by
  intro qStar β
  have hq1 : 1 < q := (one_lt_one_div hρ.1 hρ.2).trans hρq
  have hβ : 0 < β := beta_exponent_pos hρ.1 hq1 hρq
  have hkβ : 0 < (k : ℝ) * β := mul_pos (Nat.cast_pos.mpr hk) hβ
  have haux := iteratedWeightedRL_le_beta_gamma_succ_one hρ.1 hq1 hρq hT.le hg hg_nn k ht
  dsimp only at haux
  rwa [Real.Gamma_add_one hkβ.ne'] at haux

private theorem summable_majorant_series {R β qStar : ℝ} (hR : 0 ≤ R) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hqStar : 0 < qStar) :
    Summable (fun n : ℕ ↦ R ^ (n + 1) *
      (1 / (((n + 1 : ℕ) : ℝ) * β * Real.Gamma (((n + 1 : ℕ) : ℝ) * β))) ^ (1 / qStar)) := by
  let C : ℕ → ℝ := fun n ↦ R ^ (n + 1) *
    (1 / (((n + 1 : ℕ) : ℝ) * β * Real.Gamma (((n + 1 : ℕ) : ℝ) * β))) ^ (1 / qStar)
  have hC_nn : ∀ n, 0 ≤ C n := fun n ↦ by
    dsimp only [C]
    have hmβ : 0 < ((n + 1 : ℕ) : ℝ) * β := mul_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) hβ0
    have hGm : 0 < Real.Gamma (((n + 1 : ℕ) : ℝ) * β) := Real.Gamma_pos_of_pos hmβ
    positivity
  have hratio_le : ∀ n : ℕ,
      C (n + 1) ≤ C n * (R * (((((n + 2 : ℕ) : ℝ) * β) ^ (-β)) ^ (1 / qStar))) := by
    intro n
    let m : ℝ := ((n + 1 : ℕ) : ℝ)
    have hm : 0 < m := by dsimp only [m]; positivity
    have hm1 : 0 < m + 1 := by linarith
    have hmβ : 0 < m * β := mul_pos hm hβ0
    have hm1β : 0 < (m + 1) * β := mul_pos hm1 hβ0
    have hGm : 0 < Real.Gamma (m * β) := Real.Gamma_pos_of_pos hmβ
    have hGm1 : 0 < Real.Gamma ((m + 1) * β) := Real.Gamma_pos_of_pos hm1β
    have hm2_eq : ((n + 2 : ℕ) : ℝ) = m + 1 := by dsimp only [m]; push_cast; ring
    have hBn_le : m * Real.Gamma (m * β) / ((m + 1) * Real.Gamma ((m + 1) * β)) ≤
        ((m + 1) * β) ^ (-β) := by
      have hw := gamma_div_gamma_add_le hmβ hβ0 hβ1
      rw [show m * β + β = (m + 1) * β by ring] at hw
      calc m * Real.Gamma (m * β) / ((m + 1) * Real.Gamma ((m + 1) * β))
          = (m / (m + 1)) * (Real.Gamma (m * β) / Real.Gamma ((m + 1) * β)) :=
            (div_mul_div_comm m (m + 1) _ _).symm
        _ ≤ (m / (m + 1)) * (((m + 1) * β) ^ (1 - β) / (m * β)) := by gcongr
        _ = ((m + 1) * β) ^ (1 - β) * ((m + 1) * β)⁻¹ := by field_simp [hm.ne', hm1.ne', hβ0.ne']
        _ = ((m + 1) * β) ^ (-β) := by
            rw [← Real.rpow_neg_one, ← Real.rpow_add hm1β]; congr 1; ring
    have hC_step : C (n + 1) = C n *
        (R * (m * Real.Gamma (m * β) / ((m + 1) * Real.Gamma ((m + 1) * β))) ^ (1 / qStar)) := by
      dsimp only [C]; rw [hm2_eq]
      have hmul_rpow : (1 / (m * β * Real.Gamma (m * β))) ^ (1 / qStar) *
          (m * Real.Gamma (m * β) / ((m + 1) * Real.Gamma ((m + 1) * β))) ^ (1 / qStar) =
          (1 / ((m + 1) * β * Real.Gamma ((m + 1) * β))) ^ (1 / qStar) := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        congr 1; field_simp [hm.ne', hm1.ne', hβ0.ne', hGm.ne', hGm1.ne']
      change R ^ (n + 2) * (1 / ((m + 1) * β * Real.Gamma ((m + 1) * β))) ^ (1 / qStar) = _
      rw [pow_succ, ← hmul_rpow]; ring
    rw [hC_step, hm2_eq]; gcongr
  have htend : Tendsto (fun n : ℕ ↦ R * (((((n + 2 : ℕ) : ℝ) * β) ^ (-β)) ^ (1 / qStar)))
      atTop (𝓝 0) := by
    have hnat : Tendsto (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ)) atTop atTop := by
      simpa only [Nat.cast_add, Nat.cast_ofNat] using
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have ht2 : Tendsto (fun n : ℕ ↦ (((n + 2 : ℕ) : ℝ) * β) ^ (-β)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hβ0).comp (hnat.atTop_mul_const hβ0)
    have hcont0 : ContinuousAt (fun x : ℝ ↦ x ^ (1 / qStar)) 0 :=
      Real.continuousAt_rpow_const 0 (1 / qStar) (Or.inr (by positivity))
    have ht3 : Tendsto (fun n : ℕ ↦ ((((n + 2 : ℕ) : ℝ) * β) ^ (-β)) ^ (1 / qStar))
        atTop (𝓝 0) := by
      have hcomp := hcont0.tendsto.comp ht2
      rwa [Real.zero_rpow (one_div_pos.mpr hqStar).ne'] at hcomp
    simpa only [mul_zero] using tendsto_const_nhds.mul ht3
  obtain ⟨N, hN⟩ := (tendsto_atTop_nhds.mp htend) (Iio (1 / 2)) (by norm_num) isOpen_Iio
  have hgeom : ∀ m : ℕ, C (m + N) ≤ C N * (1 / 2 : ℝ) ^ m := by
    intro m; induction m with
    | zero => simp
    | succ m ihm =>
      have hlt : R * (((((m + N + 2 : ℕ) : ℝ) * β) ^ (-β)) ^ (1 / qStar)) ≤ 1 / 2 :=
        (mem_Iio.mp (hN (m + N) (Nat.le_add_left N m))).le
      have h1 : C (m + 1 + N) ≤ C (m + N) * (1 / 2) := by
        rw [Nat.add_right_comm m 1 N]
        exact (hratio_le (m + N)).trans (mul_le_mul_of_nonneg_left hlt (hC_nn (m + N)))
      calc C (m + 1 + N) ≤ (C N * (1 / 2 : ℝ) ^ m) * (1 / 2) :=
            h1.trans (mul_le_mul_of_nonneg_right ihm (by norm_num))
        _ = C N * (1 / 2 : ℝ) ^ (m + 1) := by rw [pow_succ]; ring
  exact (summable_nat_add_iff N).mp (Summable.of_nonneg_of_le (fun m ↦ hC_nn (m + N)) hgeom
    (summable_geometric_two.mul_left (C N)))

/-- Eventual uniform `< 1` contraction bound for `iteratedWeightedRL` across all `ρ ∈ (0, 1]` and
`q ∈ (1 / ρ, ∞]`. -/
theorem exists_iteratedWeightedRL_lt_one_of_Ioc {ρ T : ℝ} {q : ℝ≥0∞}
    (hρ : ρ ∈ Ioc 0 1) (hq : ENNReal.ofReal (1 / ρ) < q) (hT : 0 < T)
    {g : ℝ → ℝ} (hg : MemLp g q (volume.restrict (Ioo 0 T)))
    (hg_nn : ∀ᵐ t ∂volume.restrict (Ioo 0 T), 0 ≤ g t) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧
      ∀ t ∈ Icc 0 T, iteratedWeightedRL ρ g n₀ t ≤ θ := by
  obtain ⟨q₀, hq₀1, hρq₀, hg₀⟩ := exists_finite_exponent_of_memLp hρ hq hg
  let qStar := q₀ / (q₀ - 1)
  let β := (ρ * q₀ - 1) / (q₀ - 1)
  have hβ0 : 0 < β := beta_exponent_pos hρ.1 hq₀1 hρq₀
  have hβ1 : β ≤ 1 := by dsimp only [β]; rw [div_le_one (sub_pos.mpr hq₀1)]; nlinarith [hρ.2]
  have hqStar : 0 < qStar := div_pos (by linarith) (sub_pos.mpr hq₀1)
  have hGρ : 0 < Real.Gamma ρ := Real.Gamma_pos_of_pos hρ.1
  have hGβ : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ0
  let Nq := (∫ s in Ioo 0 T, |g s| ^ q₀) ^ (1 / q₀)
  have hNq_nn : 0 ≤ Nq :=
    Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _
  obtain ⟨_, _, hid3⟩ := kernel_rpow_identities (ρ := ρ) hq₀1
  have hρq_nn : 0 ≤ ρ - 1 / q₀ := by rw [← hid3]; positivity
  let R : ℝ := (Nq / Real.Gamma ρ) * Real.Gamma β ^ (1 / qStar) * T ^ (ρ - 1 / q₀)
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  obtain ⟨N, hN⟩ := (tendsto_atTop_nhds.mp
    (summable_majorant_series hR hβ0 hβ1 hqStar).tendsto_atTop_zero) (Iio 1) (by simp) isOpen_Iio
  let D : ℝ := ((N + 1 : ℕ) : ℝ) * β * Real.Gamma (((N + 1 : ℕ) : ℝ) * β)
  have hmβ : 0 < ((N + 1 : ℕ) : ℝ) * β := mul_pos (Nat.cast_pos.mpr (Nat.succ_pos N)) hβ0
  have hD : 0 < D := mul_pos hmβ (Real.Gamma_pos_of_pos hmβ)
  refine ⟨N + 1, Nat.succ_le_succ (Nat.zero_le N),
    R ^ (N + 1) * (1 / D) ^ (1 / qStar), by positivity, hN N le_rfl, fun t ht ↦ ?_⟩
  have hbd := iteratedWeightedRL_le_beta_gamma_succ_one hρ.1 hq₀1 hρq₀ hT.le hg₀ hg_nn (N + 1) ht
  dsimp only at hbd; rw [Real.Gamma_add_one hmβ.ne'] at hbd
  have ht_le : t ^ (((N + 1 : ℕ) : ℝ) * (ρ - 1 / q₀)) ≤ T ^ (((N + 1 : ℕ) : ℝ) * (ρ - 1 / q₀)) :=
    Real.rpow_le_rpow ht.1 ht.2 (by positivity)
  have hGpow : (Real.Gamma β ^ (N + 1)) ^ (1 / qStar) =
      (Real.Gamma β ^ (1 / qStar)) ^ (N + 1) := by
    rw [← Real.rpow_natCast (Real.Gamma β), ← Real.rpow_mul hGβ.le,
      ← Real.rpow_natCast (Real.Gamma β ^ (1 / qStar)), ← Real.rpow_mul hGβ.le, mul_comm]
  have hTpow : T ^ (((N + 1 : ℕ) : ℝ) * (ρ - 1 / q₀)) = (T ^ (ρ - 1 / q₀)) ^ (N + 1) := by
    rw [← Real.rpow_natCast (T ^ (ρ - 1 / q₀)), ← Real.rpow_mul hT.le, mul_comm]
  have hsplit : (Real.Gamma β ^ (N + 1) / D) ^ (1 / qStar) =
      (Real.Gamma β ^ (1 / qStar)) ^ (N + 1) * (1 / D) ^ (1 / qStar) := by
    rw [div_eq_mul_one_div (Real.Gamma β ^ (N + 1)) D,
      Real.mul_rpow (by positivity) (by positivity), hGpow]
  calc iteratedWeightedRL ρ g (N + 1) t
      ≤ (Nq / Real.Gamma ρ) ^ (N + 1) * (Real.Gamma β ^ (N + 1) / D) ^ (1 / qStar) *
          T ^ (((N + 1 : ℕ) : ℝ) * (ρ - 1 / q₀)) := by refine hbd.trans ?_; gcongr
    _ = R ^ (N + 1) * (1 / D) ^ (1 / qStar) := by rw [hsplit, hTpow]; dsimp only [R]; ring

/-- Eventual uniform `< 1` contraction bound for the iterated weighted Riemann–Liouville operator:
for `ρ ∈ (0, 1)`, `q ∈ (1 / ρ, ∞]`, `T > 0`, and `0 ≤ g ∈ L^q(0, T)`, there exist `n₀ ≥ 1` and
`θ ∈ [0, 1)` such that `iteratedWeightedRL ρ g n₀ t ≤ θ` for all `t ∈ [0, T]`. -/
theorem exists_iteratedWeightedRL_lt_one {ρ T : ℝ} {q : ℝ≥0∞}
    (hρ : ρ ∈ Ioo 0 1) (hq : ENNReal.ofReal (1 / ρ) < q) (hT : 0 < T)
    {g : ℝ → ℝ} (hg : MemLp g q (volume.restrict (Ioo 0 T)))
    (hg_nn : ∀ᵐ t ∂volume.restrict (Ioo 0 T), 0 ≤ g t) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧
      ∀ t ∈ Icc 0 T, iteratedWeightedRL ρ g n₀ t ≤ θ :=
  exists_iteratedWeightedRL_lt_one_of_Ioc (Ioo_subset_Ioc_self hρ) hq hT hg hg_nn

/-- Almost-everywhere `< 1` bound for the iterated weighted Riemann–Liouville operator on `[0, T]`
for `ρ ∈ (0, 1)` and `q ∈ (1 / ρ, ∞]`. -/
theorem exists_ae_iteratedWeightedRL_lt_one {ρ T : ℝ} {q : ℝ≥0∞}
    (hρ : ρ ∈ Ioo 0 1) (hq : ENNReal.ofReal (1 / ρ) < q) (hT : 0 < T)
    {g : ℝ → ℝ} (hg : MemLp g q (volume.restrict (Ioo 0 T)))
    (hg_nn : ∀ᵐ t ∂volume.restrict (Ioo 0 T), 0 ≤ g t) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ᵐ t ∂volume.restrict (Icc 0 T), iteratedWeightedRL ρ g n₀ t < 1 := by
  obtain ⟨n₀, hn₀, θ, _, hθ1, hle⟩ := exists_iteratedWeightedRL_lt_one hρ hq hT hg hg_nn
  exact ⟨n₀, hn₀, (ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ (hle t ht).trans_lt hθ1⟩

end BetaGammaAndContraction

end Papers.arxiv_2505_24516
