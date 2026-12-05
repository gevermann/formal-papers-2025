module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ankitha E Bangera, "A stochastic noise
   model based excess noise factor expressions for staircase avalanche photodiodes",
   arXiv:2506.14722 (v1), https://arxiv.org/abs/2506.14722v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_14722.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.TwoValued
import Mathlib.Probability.Independence.Integration

/-!
# Analytical Properties of Staircase APDs and Equivalence with Bangera's Cascade Formulas

Formalization of the analytical and numerical properties of equal-probability multistep
staircase avalanche photodiodes (APDs) and the equivalence between the stochastic excess noise
factor of a staircase APD and Bangera's noise factor formulas for cascade networks, proved under
standard Lean axioms.

## Main declarations

- Boundary and interior properties of equal-step staircase APDs:
  `equalStepMeanGain_zero`, `equalStepTotalExcessNoiseFactor_zero`, `equalStepMeanGain_one`,
  `equalStepTotalExcessNoiseFactor_one`, `one_lt_staircaseStepExcessNoiseFactor`,
  `one_lt_equalStepTotalExcessNoiseFactor`, `strictMono_equalStepTotalExcessNoiseFactor_nat`.
- Exact unimodality and global maximum at $p = 1/3$ on $[0, 1]$:
  `staircaseStepExcessNoiseFactor_one_third`, `staircaseStepExcessNoiseFactor_le_nine_eighths`,
  `staircaseStepExcessNoiseFactor_eq_nine_eighths_iff`,
  `strictMonoOn_staircaseStepExcessNoiseFactor_left`,
  `strictAntiOn_staircaseStepExcessNoiseFactor_right`,
  `equalStepTotalExcessNoiseFactor_le_pow_nine_eighths`.
- Experimental-comparison benchmark at mean staircase gain $7.24$:
  `threeStep_excessNoiseFactor_at_gain_724`.
- Bangera's cascade network formulas (`\label{eqn_15}`–`\label{eqn_17}`,
  `\label{Appendix_C_eqn_1}`–`\label{Appendix_C_eqn_4}`):
  `bangeraTotalNoiseFactor_one`, `bangeraStageDenominator_eq_inputNoise_mul_gain`,
  `bangeraStageNoiseFactor_eq_one_add_int_add_ext`, `bangeraStageNoiseFactor_of_zero_ext`,
  `one_le_bangeraStageNoiseFactor_of_zero_ext`.
- Variance of independent product gains and full equivalence chain:
  `variance_totalLayerGain_eq`, `bangeraTotalNoiseFactor_eq_prod_one_add_variance_div_sq`,
  `prod_one_add_variance_div_sq_eq_one_add_total_variance_div_sq`,
  `one_add_total_variance_div_sq_eq_excessNoiseFactor`,
  `excessNoiseFactor_totalLayerGain_eq_staircaseTotalExcessNoiseFactor`,
  `bangeraTotalNoiseFactor_eq_staircaseExcessNoiseFactor`.
- Numerical illustrations at $p = 0.3$:
  `illustration_one_at_p_three_tenths`, `illustration_two_at_p_three_tenths`,
  `illustration_three_at_p_three_tenths`.

## Source correspondence

Formalizes Section 3 (`\label{sec3}`,
`\label{eqn_15}`–`\label{eqn_19}`) and Appendix C (`\label{secA3}`,
`\label{Appendix_C_eqn_1}`–`\label{Appendix_C_eqn_6}` and Illustrations 1–3) of
`arXiv:2506.14722v1` (`Manuscript_ArXiv_Ankitha_Staircase_APD.tex`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_14722

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

section EqualStepAnalytics

/-- At zero ionization probability $p = 0$, the mean staircase gain of an $n$-step staircase APD
is $\langle m_{\mathrm{S}} \rangle = 1$. -/
theorem equalStepMeanGain_zero (n : ℕ) : equalStepMeanGain n 0 = 1 := by
  rw [equalStepMeanGain_def]
  simp

/-- At zero ionization probability $p = 0$, the total excess noise factor of an $n$-step staircase
APD is $F(M_{\mathrm{S}}, 0) = 1$. -/
theorem equalStepTotalExcessNoiseFactor_zero (n : ℕ) :
    equalStepTotalExcessNoiseFactor n 0 = 1 := by
  rw [equalStepTotalExcessNoiseFactor_def, staircaseStepExcessNoiseFactor_def]
  simp

/-- At unit ionization probability $p = 1$, the mean staircase gain of an $n$-step staircase APD
achieves the deterministic value $\langle m_{\mathrm{S}} \rangle = 2^n$. -/
theorem equalStepMeanGain_one (n : ℕ) : equalStepMeanGain n 1 = 2 ^ n := by
  rw [equalStepMeanGain_def]
  norm_num

/-- At unit ionization probability $p = 1$, the total excess noise factor of an $n$-step staircase
APD is $F(M_{\mathrm{S}}, 1) = 1$. -/
theorem equalStepTotalExcessNoiseFactor_one (n : ℕ) :
    equalStepTotalExcessNoiseFactor n 1 = 1 := by
  rw [equalStepTotalExcessNoiseFactor_def, staircaseStepExcessNoiseFactor_def]
  norm_num

/-- For every interior ionization probability $0 < p < 1$, the single-step excess noise factor
strictly exceeds unity. -/
theorem one_lt_staircaseStepExcessNoiseFactor {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    1 < staircaseStepExcessNoiseFactor p := by
  rw [staircaseStepExcessNoiseFactor_def, one_lt_div (by positivity)]
  nlinarith

/-- For $n \ge 1$ steps and every interior ionization probability $0 < p < 1$, the total excess
noise factor strictly exceeds unity. -/
theorem one_lt_equalStepTotalExcessNoiseFactor {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) :
    1 < equalStepTotalExcessNoiseFactor n p := by
  rw [equalStepTotalExcessNoiseFactor_def]
  exact one_lt_pow₀ (one_lt_staircaseStepExcessNoiseFactor hp0 hp1) (Nat.ne_of_gt hn)

/-- For every interior ionization probability $0 < p < 1$, the total excess noise factor
$n \mapsto F(M_{\mathrm{S}}, p)$ is strictly increasing in the step count $n$. -/
theorem strictMono_equalStepTotalExcessNoiseFactor_nat {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    StrictMono (fun n ↦ equalStepTotalExcessNoiseFactor n p) := by
  intro a b hab
  dsimp only
  rw [equalStepTotalExcessNoiseFactor_def, equalStepTotalExcessNoiseFactor_def]
  exact pow_lt_pow_right₀ (one_lt_staircaseStepExcessNoiseFactor hp0 hp1) hab

/-- At $p = 1/3$, the single-step excess noise factor equals $9/8 = 1.125$. -/
theorem staircaseStepExcessNoiseFactor_one_third :
    staircaseStepExcessNoiseFactor (1 / 3) = 9 / 8 := by
  rw [staircaseStepExcessNoiseFactor_def]
  norm_num

/-- On $[0, 1]$, the single-step excess noise factor is bounded above by $9/8$. -/
theorem staircaseStepExcessNoiseFactor_le_nine_eighths {p : ℝ} (hp0 : 0 ≤ p) (_hp1 : p ≤ 1) :
    staircaseStepExcessNoiseFactor p ≤ 9 / 8 := by
  rw [staircaseStepExcessNoiseFactor_def, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [sq_nonneg (3 * p - 1)]

/-- On $[0, 1]$, the single-step excess noise factor attains its global maximum $9/8$ if and only
if $p = 1/3$. -/
theorem staircaseStepExcessNoiseFactor_eq_nine_eighths_iff {p : ℝ} (hp0 : 0 ≤ p) (_hp1 : p ≤ 1) :
    staircaseStepExcessNoiseFactor p = 9 / 8 ↔ p = 1 / 3 := by
  rw [staircaseStepExcessNoiseFactor_def, div_eq_div_iff (by positivity) (by norm_num)]
  constructor
  · intro h
    have hsq : (3 * p - 1) ^ 2 = 0 := by linarith
    linarith [sq_eq_zero_iff.mp hsq]
  · intro h
    subst h
    norm_num

private lemma staircaseStepExcessNoiseFactor_sub_eq {p q : ℝ} (hp : 1 + p ≠ 0) (hq : 1 + q ≠ 0) :
    staircaseStepExcessNoiseFactor q - staircaseStepExcessNoiseFactor p =
      (q - p) * (1 - p - q - 3 * p * q) / ((1 + p) ^ 2 * (1 + q) ^ 2) := by
  rw [staircaseStepExcessNoiseFactor_def, staircaseStepExcessNoiseFactor_def]
  field_simp
  ring

/-- On $[0, 1/3]$, the single-step excess noise factor is strictly increasing. -/
theorem strictMonoOn_staircaseStepExcessNoiseFactor_left :
    StrictMonoOn staircaseStepExcessNoiseFactor (Set.Icc 0 (1 / 3)) := by
  intro p hp q hq hpq
  have hp0 : 0 ≤ p := hp.1
  have hq0 : 0 ≤ q := hq.1
  have hq3 : q ≤ 1 / 3 := hq.2
  rw [← sub_pos, staircaseStepExcessNoiseFactor_sub_eq (by linarith) (by linarith)]
  have hqp : 0 < q - p := sub_pos.mpr hpq
  have hfac : 0 < 1 - p - q - 3 * p * q := by nlinarith
  have hden : 0 < (1 + p) ^ 2 * (1 + q) ^ 2 := by positivity
  exact div_pos (mul_pos hqp hfac) hden

/-- On $[1/3, 1]$, the single-step excess noise factor is strictly decreasing. -/
theorem strictAntiOn_staircaseStepExcessNoiseFactor_right :
    StrictAntiOn staircaseStepExcessNoiseFactor (Set.Icc (1 / 3) 1) := by
  intro p hp q hq hpq
  have hp3 : 1 / 3 ≤ p := hp.1
  have hq3 : 1 / 3 ≤ q := hq.1
  have hp0 : 0 ≤ p := by linarith
  have hq0 : 0 ≤ q := by linarith
  rw [← sub_neg, staircaseStepExcessNoiseFactor_sub_eq (by linarith) (by linarith)]
  have hqp : 0 < q - p := sub_pos.mpr hpq
  have hfac : 1 - p - q - 3 * p * q < 0 := by nlinarith
  have hden : 0 < (1 + p) ^ 2 * (1 + q) ^ 2 := by positivity
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hqp hfac) hden

/-- For every $p \in [0, 1]$, the $n$-step total excess noise factor satisfies
$F(M_{\mathrm{S}}, p) \le (9/8)^n$. -/
theorem equalStepTotalExcessNoiseFactor_le_pow_nine_eighths (n : ℕ) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    equalStepTotalExcessNoiseFactor n p ≤ (9 / 8) ^ n := by
  rw [equalStepTotalExcessNoiseFactor_def]
  have hnonneg : 0 ≤ staircaseStepExcessNoiseFactor p := by
    rw [staircaseStepExcessNoiseFactor_def]
    positivity
  exact pow_le_pow_left₀ hnonneg (staircaseStepExcessNoiseFactor_le_nine_eighths hp0 hp1) n

/-- For a 3-step staircase APD with average staircase gain $(1 + p)^3 = 7.24$, the total excess
noise factor satisfies $|F(M_{\mathrm{S}}, p) - 1.05| < 10^{-3}$. -/
theorem threeStep_excessNoiseFactor_at_gain_724 {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hgain : (1 + p) ^ 3 = (724 : ℝ) / 100) :
    |equalStepTotalExcessNoiseFactor 3 p - 105 / 100| < 1 / 1000 := by
  have hp_lo : (934 : ℝ) / 1000 < p := by
    by_contra hle
    push Not at hle
    have hpow : (1 + p) ^ 3 ≤ ((1934 : ℝ) / 1000) ^ 3 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 3
    norm_num at hpow
    linarith
  have hp_hi : p < (935 : ℝ) / 1000 := by
    by_contra hge
    push Not at hge
    have hpow : ((1935 : ℝ) / 1000) ^ 3 ≤ (1 + p) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 3
    norm_num at hpow
    linarith
  have hanti := strictAntiOn_staircaseStepExcessNoiseFactor_right
  have hstep_hi : staircaseStepExcessNoiseFactor p <
      staircaseStepExcessNoiseFactor ((934 : ℝ) / 1000) :=
    hanti ⟨by norm_num, by norm_num⟩ ⟨by linarith, hp1⟩ hp_lo
  have hstep_lo : staircaseStepExcessNoiseFactor ((935 : ℝ) / 1000) <
      staircaseStepExcessNoiseFactor p :=
    hanti ⟨by linarith, hp1⟩ ⟨by norm_num, by norm_num⟩ hp_hi
  have hnonneg : 0 ≤ staircaseStepExcessNoiseFactor ((935 : ℝ) / 1000) := by
    rw [staircaseStepExcessNoiseFactor_def]
    positivity
  have hpow_lo : staircaseStepExcessNoiseFactor ((935 : ℝ) / 1000) ^ 3 <
      equalStepTotalExcessNoiseFactor 3 p := by
    rw [equalStepTotalExcessNoiseFactor_def]
    exact pow_lt_pow_left₀ hstep_lo hnonneg (by decide)
  have hpow_hi : equalStepTotalExcessNoiseFactor 3 p <
      staircaseStepExcessNoiseFactor ((934 : ℝ) / 1000) ^ 3 := by
    rw [equalStepTotalExcessNoiseFactor_def]
    exact pow_lt_pow_left₀ hstep_hi (le_trans hnonneg (le_of_lt hstep_lo)) (by decide)
  rw [staircaseStepExcessNoiseFactor_def] at hpow_lo hpow_hi
  norm_num at hpow_lo hpow_hi
  rw [abs_lt]
  constructor <;> linarith

end EqualStepAnalytics

section BangeraCascade

/-- For a single-stage cascade network, Bangera's total noise factor reduces to the first stage's
noise factor. -/
theorem bangeraTotalNoiseFactor_one (Fstage : Fin 1 → ℝ) :
    bangeraTotalNoiseFactor 1 Fstage = Fstage 0 := by
  rw [bangeraTotalNoiseFactor_def]
  simp

/-- The cascade noise power denominator in Bangera's stage-wise noise factor formula factors as
$N_{i(x)} G_x$. -/
theorem bangeraStageDenominator_eq_inputNoise_mul_gain (Ni : ℝ) (G Nint Next : ℕ → ℝ) (x : ℕ) :
    Ni * (∏ j ∈ Finset.range (x + 1), G j) +
        ∑ k ∈ Finset.range x, (Nint k + Next k) * (∏ l ∈ Finset.Ico (k + 1) (x + 1), G l) =
      bangeraStageInputNoise Ni G Nint Next x * G x := by
  rw [bangeraStageInputNoise_def, Finset.prod_range_succ, add_mul, mul_assoc]
  congr 1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkx : k + 1 ≤ x := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
  rw [Finset.prod_Ico_succ_top hkx, mul_assoc]

/-- Decomposition of Bangera's stage-wise noise factor into unity, internal noise component
$\delta_{\mathrm{int}(x)}$, and external noise term $N_{\mathrm{ext}(x)} / (N_{i(x)} G_x)$. -/
theorem bangeraStageNoiseFactor_eq_one_add_int_add_ext {Ni : ℝ} {G Nint Next : ℕ → ℝ} {x : ℕ}
    (hdenom : bangeraStageInputNoise Ni G Nint Next x * G x ≠ 0) :
    bangeraStageNoiseFactor Ni G Nint Next x =
      1 + bangeraStageInternalComponent Ni G Nint Next x +
        Next x / (bangeraStageInputNoise Ni G Nint Next x * G x) := by
  rw [bangeraStageNoiseFactor_def, bangeraStageInternalComponent_def,
    bangeraStageDenominator_eq_inputNoise_mul_gain]
  have _ := hdenom
  rw [add_div, add_assoc]

/-- When externally added noise vanishes ($N_{\mathrm{ext}(x)} = 0$), Bangera's stage-wise noise
factor reduces to $1 + \delta_{\mathrm{int}(x)}$. -/
theorem bangeraStageNoiseFactor_of_zero_ext {Ni : ℝ} {G Nint Next : ℕ → ℝ} {x : ℕ}
    (hNext : Next x = 0) :
    bangeraStageNoiseFactor Ni G Nint Next x =
      1 + bangeraStageInternalComponent Ni G Nint Next x := by
  rw [bangeraStageNoiseFactor_def, bangeraStageInternalComponent_def,
    bangeraStageDenominator_eq_inputNoise_mul_gain, hNext, add_zero]

/-- When externally added noise vanishes ($N_{\mathrm{ext}(x)} = 0$) and
$\delta_{\mathrm{int}(x)} \ge 0$, Bangera's stage-wise noise factor satisfies
$F_x^{\mathrm{Bang}} \ge 1$. -/
theorem one_le_bangeraStageNoiseFactor_of_zero_ext {Ni : ℝ} {G Nint Next : ℕ → ℝ} {x : ℕ}
    (hNext : Next x = 0) (hint : 0 ≤ bangeraStageInternalComponent Ni G Nint Next x) :
    1 ≤ bangeraStageNoiseFactor Ni G Nint Next x := by
  rw [bangeraStageNoiseFactor_of_zero_ext hNext]
  linarith

end BangeraCascade

section EquivalenceChain

private lemma memLp_totalLayerGain_two {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {X : Fin n → Ω → ℕ}
    (hindep : iIndepFun X μ) (hmeas : ∀ x : Fin n, Measurable (X x))
    (hmem : ∀ x : Fin n, MemLp (layerGain X x) 2 μ) :
    MemLp (totalLayerGain X) 2 μ := by
  let g : ℕ → ℝ := fun k ↦ 1 + (k : ℝ)
  let g₂ : ℕ → ℝ := fun k ↦ (1 + (k : ℝ)) ^ 2
  have hg_meas : Measurable g := measurable_from_top
  have hg₂_meas : Measurable g₂ := measurable_from_top
  have htot_meas : Measurable (totalLayerGain X) := by
    have hprod : Measurable (fun ω ↦ ∏ x : Fin n, g (X x ω)) :=
      Finset.measurable_fun_prod Finset.univ fun x _ ↦ hg_meas.comp (hmeas x)
    convert hprod using 1
    ext ω
    simp [g, totalLayerGain_apply]
  rw [memLp_two_iff_integrable_sq htot_meas.aestronglyMeasurable]
  have hint_fac : ∀ x : Fin n, Integrable g₂ (μ.map (X x)) := by
    intro x
    rw [integrable_map_measure hg₂_meas.aestronglyMeasurable (hmeas x).aemeasurable]
    have hsq : Integrable (fun ω ↦ layerGain X x ω ^ 2) μ :=
      (memLp_two_iff_integrable_sq (hmem x).aestronglyMeasurable).mp (hmem x)
    convert hsq using 1
    ext ω
    simp [g₂, layerGain_apply]
  have hpi_int : Integrable (fun z : Fin n → ℕ ↦ ∏ x : Fin n, g₂ (z x))
      (Measure.pi (fun x ↦ μ.map (X x))) :=
    Integrable.fintype_prod hint_fac
  have hX_meas : AEMeasurable (fun ω (x : Fin n) ↦ X x ω) μ :=
    (measurable_pi_iff.mpr hmeas).aemeasurable
  rw [← hindep.map_fun_eq_pi_map (fun x ↦ (hmeas x).aemeasurable)] at hpi_int
  have hpi_meas : AEStronglyMeasurable (fun z : Fin n → ℕ ↦ ∏ x : Fin n, g₂ (z x))
      (μ.map (fun ω (x : Fin n) ↦ X x ω)) :=
    (Finset.measurable_fun_prod Finset.univ fun x _ ↦
      hg₂_meas.comp (measurable_pi_apply x)).aestronglyMeasurable
  have hcomp_int := (integrable_map_measure hpi_meas hX_meas).mp hpi_int
  convert hcomp_int using 1
  ext ω
  simp [g₂, totalLayerGain_apply, Finset.prod_pow]

/-- Variance of the total layer-gain $m_{\mathrm{L}} = \prod_{x=1}^n (1 + X_x)$ for independent
layer-wise impact-ionization random variables. -/
theorem variance_totalLayerGain_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {X : Fin n → Ω → ℕ}
    (hindep : iIndepFun X μ) (hmeas : ∀ x : Fin n, Measurable (X x))
    (hmem : ∀ x : Fin n, MemLp (layerGain X x) 2 μ) :
    ProbabilityTheory.variance (totalLayerGain X) μ =
      (∏ x : Fin n, ∫ ω, layerGain X x ω ^ 2 ∂μ) -
        (∏ x : Fin n, ∫ ω, layerGain X x ω ∂μ) ^ 2 := by
  let g : ℕ → ℝ := fun k ↦ 1 + (k : ℝ)
  let g₂ : ℕ → ℝ := fun k ↦ (1 + (k : ℝ)) ^ 2
  have hg_meas : Measurable g := measurable_from_top
  have hg₂_meas : Measurable g₂ := measurable_from_top
  have hmem_tot : MemLp (totalLayerGain X) 2 μ := memLp_totalLayerGain_two hindep hmeas hmem
  have hmean : ∫ ω, totalLayerGain X ω ∂μ = ∏ x : Fin n, ∫ ω, layerGain X x ω ∂μ := by
    have hcomp := hindep.integral_fun_prod_comp (fun x ↦ (hmeas x).aemeasurable)
      (fun _ ↦ hg_meas.aestronglyMeasurable)
    simpa [g, totalLayerGain_apply, layerGain_apply] using hcomp
  have hmean_sq : ∫ ω, totalLayerGain X ω ^ 2 ∂μ =
      ∏ x : Fin n, ∫ ω, layerGain X x ω ^ 2 ∂μ := by
    have hcomp := hindep.integral_fun_prod_comp (fun x ↦ (hmeas x).aemeasurable)
      (fun _ ↦ hg₂_meas.aestronglyMeasurable)
    have hprod_sq : (fun ω ↦ totalLayerGain X ω ^ 2) = fun ω ↦ ∏ x : Fin n, g₂ (X x ω) := by
      ext ω
      simp [g₂, totalLayerGain_apply, Finset.prod_pow]
    have hfac_sq : ∀ x : Fin n,
        (fun ω ↦ g₂ (X x ω)) = fun ω ↦ layerGain X x ω ^ 2 := by
      intro x
      ext ω
      simp [g₂, layerGain_apply]
    rw [hprod_sq]
    simp_rw [hfac_sq] at hcomp
    exact hcomp
  rw [ProbabilityTheory.variance_eq_sub hmem_tot]
  change (∫ ω, totalLayerGain X ω ^ 2 ∂μ) - (∫ ω, totalLayerGain X ω ∂μ) ^ 2 = _
  rw [hmean, hmean_sq]

private lemma bernoulliStep_memLp_layerGain {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {X : Fin n → Ω → ℕ} {p : Fin n → ℝ}
    (hX : ∀ x : Fin n, IsBernoulliStepLaw μ (p x) (X x)) (x : Fin n) :
    MemLp (layerGain X x) 2 μ := by
  rcases (isBernoulliStepLaw_iff μ (p x) (X x)).mp (hX x) with ⟨hmeas, hae, _, _⟩
  let g : ℕ → ℝ := fun k ↦ 1 + (k : ℝ)
  have hcomp : Measurable (g ∘ X x) := (measurable_from_top : Measurable g).comp hmeas
  have hgain : layerGain X x = g ∘ X x := by
    ext ω
    exact layerGain_apply X x ω
  refine MemLp.of_bound (hgain ▸ hcomp.aestronglyMeasurable) 2 ?_
  filter_upwards [hae] with ω hω
  rw [layerGain_apply, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hcast : (X x ω : ℝ) ≤ 1 := by exact_mod_cast hω
  linarith

private lemma bernoulliStep_integral_layerGain {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {X : Fin n → Ω → ℕ} {p : Fin n → ℝ}
    (hX : ∀ x : Fin n, IsBernoulliStepLaw μ (p x) (X x)) (x : Fin n) :
    ∫ ω, layerGain X x ω ∂μ = 1 + p x := by
  rcases (isBernoulliStepLaw_iff μ (p x) (X x)).mp (hX x) with ⟨hmeas, hae, hprob1, _⟩
  have hcast_meas : Measurable (fun ω ↦ (X x ω : ℝ)) :=
    (measurable_from_top : Measurable (fun k : ℕ ↦ (k : ℝ))).comp hmeas
  have h01 : ∀ᵐ ω ∂μ, (X x ω : ℝ) = 0 ∨ (X x ω : ℝ) = 1 := by
    filter_upwards [hae] with ω hω
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hω with h0 | h1
    · exact Or.inl (by simp [h0])
    · exact Or.inr (by simp [h1])
  have hset : {ω | (X x ω : ℝ) = 1} = {ω | X x ω = 1} := by
    ext ω
    simp
  have hintX : ∫ ω, (X x ω : ℝ) ∂μ = p x := by
    rw [MeasureTheory.integral_of_ae_eq_zero_or_one hcast_meas.aemeasurable h01, hset, hprob1]
  have hint_one : Integrable (fun _ : Ω ↦ (1 : ℝ)) μ := integrable_const 1
  have hint_cast : Integrable (fun ω ↦ (X x ω : ℝ)) μ := by
    refine Integrable.of_bound hcast_meas.aestronglyMeasurable 1 ?_
    filter_upwards [hae] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast hω
  have hfun : layerGain X x = fun ω ↦ (1 : ℝ) + (X x ω : ℝ) := by
    ext ω
    rw [layerGain_apply]
  rw [hfun, integral_add hint_one hint_cast, integral_const, probReal_univ, one_smul, hintX]

private lemma bernoulliStep_integral_layerGain_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {X : Fin n → Ω → ℕ} {p : Fin n → ℝ}
    (hX : ∀ x : Fin n, IsBernoulliStepLaw μ (p x) (X x)) (x : Fin n) :
    ∫ ω, layerGain X x ω ^ 2 ∂μ = 1 + 3 * p x := by
  rcases (isBernoulliStepLaw_iff μ (p x) (X x)).mp (hX x) with ⟨hmeas, hae, hprob1, _⟩
  have hcast_meas : Measurable (fun ω ↦ (X x ω : ℝ)) :=
    (measurable_from_top : Measurable (fun k : ℕ ↦ (k : ℝ))).comp hmeas
  have h01 : ∀ᵐ ω ∂μ, (X x ω : ℝ) = 0 ∨ (X x ω : ℝ) = 1 := by
    filter_upwards [hae] with ω hω
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hω with h0 | h1
    · exact Or.inl (by simp [h0])
    · exact Or.inr (by simp [h1])
  have hset : {ω | (X x ω : ℝ) = 1} = {ω | X x ω = 1} := by
    ext ω
    simp
  have hintX : ∫ ω, (X x ω : ℝ) ∂μ = p x := by
    rw [MeasureTheory.integral_of_ae_eq_zero_or_one hcast_meas.aemeasurable h01, hset, hprob1]
  have hint_one : Integrable (fun _ : Ω ↦ (1 : ℝ)) μ := integrable_const 1
  have hint_cast : Integrable (fun ω ↦ (X x ω : ℝ)) μ := by
    refine Integrable.of_bound hcast_meas.aestronglyMeasurable 1 ?_
    filter_upwards [hae] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast hω
  have hcongr : (fun ω ↦ layerGain X x ω ^ 2) =ᵐ[μ] fun ω ↦ (1 : ℝ) + 3 * (X x ω : ℝ) := by
    filter_upwards [hae] with ω hω
    rw [layerGain_apply]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hω with h0 | h1
    · simp [h0]
    · simp [h1]
      ring
  rw [integral_congr_ae hcongr, integral_add hint_one (hint_cast.const_mul 3), integral_const,
    probReal_univ, one_smul, integral_const_mul, hintX]

private lemma bernoulliStep_variance_layerGain {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {X : Fin n → Ω → ℕ} {p : Fin n → ℝ}
    (hX : ∀ x : Fin n, IsBernoulliStepLaw μ (p x) (X x)) (x : Fin n) :
    ProbabilityTheory.variance (layerGain X x) μ = p x * (1 - p x) := by
  rw [ProbabilityTheory.variance_eq_sub (bernoulliStep_memLp_layerGain hX x)]
  change (∫ ω, layerGain X x ω ^ 2 ∂μ) - (∫ ω, layerGain X x ω ∂μ) ^ 2 = _
  rw [bernoulliStep_integral_layerGain_sq hX x, bernoulliStep_integral_layerGain hX x]
  ring

/-- First identity in Bangera's equivalence chain: when external noises vanish and stage-wise
internal noise components match $\delta_{\mathrm{int}(x)} = p_x(1-p_x)/(1+p_x)^2$, Bangera's
total noise factor equals $\prod_{x=1}^n (1 + \mathrm{var}(m_x)/\langle m_x \rangle^2)$. -/
theorem bangeraTotalNoiseFactor_eq_prod_one_add_variance_div_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {X : Fin n → Ω → ℕ} {p : Fin n → ℝ}
    {Ni : ℝ} {G Nint Next : ℕ → ℝ}
    (hX : ∀ x : Fin n, IsBernoulliStepLaw μ (p x) (X x))
    (hNext : Next = fun _ ↦ 0)
    (hint : ∀ x : Fin n, bangeraStageInternalComponent Ni G Nint Next x.val =
      p x * (1 - p x) / (1 + p x) ^ 2) :
    bangeraTotalNoiseFactor n (fun x ↦ bangeraStageNoiseFactor Ni G Nint Next x.val) =
      ∏ x : Fin n,
        (1 + ProbabilityTheory.variance (layerGain X x) μ / (∫ ω, layerGain X x ω ∂μ) ^ 2) := by
  rw [bangeraTotalNoiseFactor_def]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  rw [bangeraStageNoiseFactor_of_zero_ext (congrFun hNext x.val), hint x,
    bernoulliStep_variance_layerGain hX x, bernoulliStep_integral_layerGain hX x]

/-- Second identity in Bangera's equivalence chain: for independent Bernoulli staircase steps,
$\prod_{x=1}^n (1 + \mathrm{var}(m_x)/\langle m_x \rangle^2) =
1 + \mathrm{var}(m_{\mathrm{S}})/\langle m_{\mathrm{S}} \rangle^2$. -/
theorem prod_one_add_variance_div_sq_eq_one_add_total_variance_div_sq {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    {X : Fin n → Ω → ℕ} {p : Fin n → ℝ}
    (hp : ∀ x : Fin n, 0 ≤ p x ∧ p x ≤ 1)
    (hindep : iIndepFun X μ) (hX : ∀ x : Fin n, IsBernoulliStepLaw μ (p x) (X x)) :
    (∏ x : Fin n,
        (1 + ProbabilityTheory.variance (layerGain X x) μ / (∫ ω, layerGain X x ω ∂μ) ^ 2)) =
      1 + ProbabilityTheory.variance (totalLayerGain X) μ / (∫ ω, totalLayerGain X ω ∂μ) ^ 2 := by
  have hmeas : ∀ x : Fin n, Measurable (X x) := fun x ↦
    ((isBernoulliStepLaw_iff μ (p x) (X x)).mp (hX x)).1
  have hmem : ∀ x : Fin n, MemLp (layerGain X x) 2 μ := bernoulliStep_memLp_layerGain hX
  have hpos : ∀ x : Fin n, 1 + p x ≠ 0 := fun x ↦ by linarith [(hp x).1]
  have hprod_ne : (∏ x : Fin n, (1 + p x)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Finset.prod_ne_zero_iff.mpr fun x _ ↦ hpos x)
  have hmean_tot : ∫ ω, totalLayerGain X ω ∂μ = ∏ x : Fin n, (1 + p x) := by
    let g : ℕ → ℝ := fun k ↦ 1 + (k : ℝ)
    have hcomp := hindep.integral_fun_prod_comp (fun x ↦ (hmeas x).aemeasurable)
      (fun _ ↦ (measurable_from_top : Measurable g).aestronglyMeasurable)
    have hprod : ∫ ω, totalLayerGain X ω ∂μ = ∏ x : Fin n, ∫ ω, layerGain X x ω ∂μ := by
      simpa [g, totalLayerGain_apply, layerGain_apply] using hcomp
    rw [hprod]
    exact Finset.prod_congr rfl fun x _ ↦ bernoulliStep_integral_layerGain hX x
  have hvar_tot : ProbabilityTheory.variance (totalLayerGain X) μ =
      (∏ x : Fin n, (1 + 3 * p x)) - (∏ x : Fin n, (1 + p x)) ^ 2 := by
    rw [variance_totalLayerGain_eq hindep hmeas hmem]
    congr 1
    · exact Finset.prod_congr rfl fun x _ ↦ bernoulliStep_integral_layerGain_sq hX x
    · congr 1
      exact Finset.prod_congr rfl fun x _ ↦ bernoulliStep_integral_layerGain hX x
  have hfac : ∀ x : Fin n,
      1 + ProbabilityTheory.variance (layerGain X x) μ / (∫ ω, layerGain X x ω ∂μ) ^ 2 =
        (1 + 3 * p x) / (1 + p x) ^ 2 := by
    intro x
    rw [bernoulliStep_variance_layerGain hX x, bernoulliStep_integral_layerGain hX x]
    have hx := hpos x
    field_simp
    ring
  rw [Finset.prod_congr rfl fun x _ ↦ hfac x, Finset.prod_div_distrib, Finset.prod_pow,
    hvar_tot, hmean_tot]
  have hdiv : ∀ A B : ℝ, B ≠ 0 → A / B = 1 + (A - B) / B := by
    intro A B hB
    field_simp
    ring
  exact hdiv _ _ hprod_ne

/-- Third identity in Bangera's equivalence chain:
$1 + \mathrm{var}(m_{\mathrm{S}})/\langle m_{\mathrm{S}} \rangle^2 = F(M_{\mathrm{S}})$. -/
theorem one_add_total_variance_div_sq_eq_excessNoiseFactor {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {X : Fin n → Ω → ℕ} {p : Fin n → ℝ}
    (hp : ∀ x : Fin n, 0 ≤ p x ∧ p x ≤ 1)
    (hindep : iIndepFun X μ) (hX : ∀ x : Fin n, IsBernoulliStepLaw μ (p x) (X x)) :
    1 + ProbabilityTheory.variance (totalLayerGain X) μ / (∫ ω, totalLayerGain X ω ∂μ) ^ 2 =
      excessNoiseFactor μ (totalLayerGain X) := by
  have hmeas : ∀ x : Fin n, Measurable (X x) := fun x ↦
    ((isBernoulliStepLaw_iff μ (p x) (X x)).mp (hX x)).1
  have hmem : ∀ x : Fin n, MemLp (layerGain X x) 2 μ := bernoulliStep_memLp_layerGain hX
  let g : ℕ → ℝ := fun k ↦ 1 + (k : ℝ)
  have hg_meas : Measurable g := measurable_from_top
  have hmem_tot : MemLp (totalLayerGain X) 2 μ := memLp_totalLayerGain_two hindep hmeas hmem
  have hmean_ne : ∫ ω, totalLayerGain X ω ∂μ ≠ 0 := by
    have hcomp := hindep.integral_fun_prod_comp (fun x ↦ (hmeas x).aemeasurable)
      (fun _ ↦ hg_meas.aestronglyMeasurable)
    have hprod : ∫ ω, totalLayerGain X ω ∂μ = ∏ x : Fin n, (1 + p x) := by
      have h1 : ∫ ω, totalLayerGain X ω ∂μ = ∏ x : Fin n, ∫ ω, layerGain X x ω ∂μ := by
        simpa [g, totalLayerGain_apply, layerGain_apply] using hcomp
      rw [h1]
      exact Finset.prod_congr rfl fun x _ ↦ bernoulliStep_integral_layerGain hX x
    rw [hprod]
    exact Finset.prod_ne_zero_iff.mpr fun x _ ↦ by linarith [(hp x).1]
  rw [ProbabilityTheory.variance_eq_sub hmem_tot, excessNoiseFactor_def]
  change 1 + ((∫ ω, totalLayerGain X ω ^ 2 ∂μ) - (∫ ω, totalLayerGain X ω ∂μ) ^ 2) /
      (∫ ω, totalLayerGain X ω ∂μ) ^ 2 = _
  field_simp
  ring

/-- Fourth identity in Bangera's equivalence chain: the stochastic excess noise factor of an
$n$-step Bernoulli staircase APD equals the closed-form product
$\prod_{x=1}^n (1 + 3p_x)/(1 + p_x)^2$. -/
theorem excessNoiseFactor_totalLayerGain_eq_staircaseTotalExcessNoiseFactor {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    {X : Fin n → Ω → ℕ} {p : Fin n → ℝ}
    (hp : ∀ x : Fin n, 0 ≤ p x ∧ p x ≤ 1)
    (hindep : iIndepFun X μ) (hX : ∀ x : Fin n, IsBernoulliStepLaw μ (p x) (X x)) :
    excessNoiseFactor μ (totalLayerGain X) = staircaseTotalExcessNoiseFactor p := by
  calc
    excessNoiseFactor μ (totalLayerGain X)
      = 1 + ProbabilityTheory.variance (totalLayerGain X) μ /
          (∫ ω, totalLayerGain X ω ∂μ) ^ 2 :=
        (one_add_total_variance_div_sq_eq_excessNoiseFactor hp hindep hX).symm
    _ = ∏ x : Fin n,
          (1 + ProbabilityTheory.variance (layerGain X x) μ / (∫ ω, layerGain X x ω ∂μ) ^ 2) :=
        (prod_one_add_variance_div_sq_eq_one_add_total_variance_div_sq hp hindep hX).symm
    _ = staircaseTotalExcessNoiseFactor p := by
        rw [staircaseTotalExcessNoiseFactor_def]
        refine Finset.prod_congr rfl fun x _ ↦ ?_
        rw [staircaseStepExcessNoiseFactor_def, bernoulliStep_variance_layerGain hX x,
          bernoulliStep_integral_layerGain hX x]
        have hx : 1 + p x ≠ 0 := by linarith [(hp x).1]
        field_simp
        ring

/-- Full equivalence chain proving that Bangera's total noise factor for an $n$-stage cascade
network with zero external noise and internal noise components
$\delta_{\mathrm{int}(x)} = p_x(1-p_x)/(1+p_x)^2$ coincides step-by-step with the excess noise
factor of an $n$-step staircase APD. -/
theorem bangeraTotalNoiseFactor_eq_staircaseExcessNoiseFactor {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {X : Fin n → Ω → ℕ} {p : Fin n → ℝ}
    {Ni : ℝ} {G Nint Next : ℕ → ℝ}
    (hp : ∀ x : Fin n, 0 ≤ p x ∧ p x ≤ 1)
    (hindep : iIndepFun X μ) (hX : ∀ x : Fin n, IsBernoulliStepLaw μ (p x) (X x))
    (hNext : Next = fun _ ↦ 0)
    (hint : ∀ x : Fin n, bangeraStageInternalComponent Ni G Nint Next x.val =
      p x * (1 - p x) / (1 + p x) ^ 2) :
    bangeraTotalNoiseFactor n (fun x ↦ bangeraStageNoiseFactor Ni G Nint Next x.val) =
      staircaseTotalExcessNoiseFactor p := by
  calc
    bangeraTotalNoiseFactor n (fun x ↦ bangeraStageNoiseFactor Ni G Nint Next x.val)
      = ∏ x : Fin n,
          (1 + ProbabilityTheory.variance (layerGain X x) μ / (∫ ω, layerGain X x ω ∂μ) ^ 2) :=
        bangeraTotalNoiseFactor_eq_prod_one_add_variance_div_sq hX hNext hint
    _ = 1 + ProbabilityTheory.variance (totalLayerGain X) μ /
          (∫ ω, totalLayerGain X ω ∂μ) ^ 2 :=
        prod_one_add_variance_div_sq_eq_one_add_total_variance_div_sq hp hindep hX
    _ = excessNoiseFactor μ (totalLayerGain X) :=
        one_add_total_variance_div_sq_eq_excessNoiseFactor hp hindep hX
    _ = staircaseTotalExcessNoiseFactor p :=
        excessNoiseFactor_totalLayerGain_eq_staircaseTotalExcessNoiseFactor hp hindep hX

end EquivalenceChain

section AppendixCIllustrations

/-- Illustration 1: for a 1-step staircase APD with
$p = 0.3$, $F_{\mathrm{T}_1} = 190 / 169 \approx 1.12426$. -/
theorem illustration_one_at_p_three_tenths :
    equalStepTotalExcessNoiseFactor 1 (3 / 10) = 190 / 169 ∧
      |equalStepTotalExcessNoiseFactor 1 (3 / 10) - 112426 / 100000| < 1 / 100000 := by
  rw [equalStepTotalExcessNoiseFactor_def, staircaseStepExcessNoiseFactor_def]
  norm_num

/-- Illustration 2: for a 2-step staircase APD with
$p = 0.3$, $F_{\mathrm{T}_2} = (190 / 169)^2 \approx 1.26396$. -/
theorem illustration_two_at_p_three_tenths :
    equalStepTotalExcessNoiseFactor 2 (3 / 10) = (190 / 169) ^ 2 ∧
      |equalStepTotalExcessNoiseFactor 2 (3 / 10) - 126396 / 100000| < 1 / 100000 := by
  rw [equalStepTotalExcessNoiseFactor_def, staircaseStepExcessNoiseFactor_def]
  norm_num

/-- Illustration 3: for a 3-step staircase APD with
$p = 0.3$, $F_{\mathrm{T}_3} = (190 / 169)^3 \approx 1.42102$. -/
theorem illustration_three_at_p_three_tenths :
    equalStepTotalExcessNoiseFactor 3 (3 / 10) = (190 / 169) ^ 3 ∧
      |equalStepTotalExcessNoiseFactor 3 (3 / 10) - 142102 / 100000| < 1 / 100000 := by
  rw [equalStepTotalExcessNoiseFactor_def, staircaseStepExcessNoiseFactor_def]
  norm_num

/-- Agreement between Bangera's cascade total noise factor and the equal-step staircase excess
noise factor at $p = 0.3$ for $n = 1, 2, 3$ stages. -/
theorem bangeraTotalNoiseFactor_equalStep_at_p_three_tenths (n : ℕ)
    {Ni : ℝ} {G Nint Next : ℕ → ℝ}
    (hNext : Next = fun _ ↦ 0)
    (hint : ∀ x : Fin n, bangeraStageInternalComponent Ni G Nint Next x.val =
      (3 / 10) * (1 - 3 / 10) / (1 + 3 / 10) ^ 2) :
    bangeraTotalNoiseFactor n (fun x ↦ bangeraStageNoiseFactor Ni G Nint Next x.val) =
      equalStepTotalExcessNoiseFactor n (3 / 10) := by
  rw [bangeraTotalNoiseFactor_def, equalStepTotalExcessNoiseFactor_def,
    staircaseStepExcessNoiseFactor_def]
  have hfac : ∀ x : Fin n, bangeraStageNoiseFactor Ni G Nint Next x.val =
      (1 + 3 * ((3 : ℝ) / 10)) / (1 + (3 : ℝ) / 10) ^ 2 := by
    intro x
    rw [bangeraStageNoiseFactor_of_zero_ext (congrFun hNext x.val), hint x]
    norm_num
  simp [hfac, ← div_pow]

end AppendixCIllustrations

end Papers.arxiv_2506_14722
