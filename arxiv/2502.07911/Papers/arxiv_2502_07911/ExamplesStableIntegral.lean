module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerardo Barrera, Michael A. Högele,
   Pauliina Ilmonen, Lauri Viitasaari, "Cut-off phenomenon and asymptotic mixing for
   multivariate general linear processes", arXiv:2502.07911, https://arxiv.org/abs/2502.07911v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.LevyProcess.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.HasLaw
public import TauCeti.Probability.Distributions.Stable.Basic

import PaperLib.Probability.SkorokhodSpace.HalfLine
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2502_07911.ExamplesConvolution
import TauCeti.Probability.Distributions.Stable.Exponent
import TauCeti.Probability.Distributions.Stable.Operations

/-!
# Symmetric $\alpha$-Stable Lévy Integrals and Integrated OU Representation (Subsection 4.7)

This module formalizes the pathwise stochastic integral and exact marginal laws for the integrated
$\alpha$-stable Ornstein–Uhlenbeck process in Subsection 4.7 (equations (4.10)–(4.11)) of
`arXiv:2502.07911v1` under standard Lean axioms.

## Main declarations

- **Symmetric $\alpha$-stable Lévy processes and pathwise stochastic integrals**:
  `IsSymmetricAlphaStableLevy`, `pathwiseLevyIntegral`, `measurable_pathwiseLevyIntegral`,
  `charFun_map_pathwiseLevyIntegral`, `hasLaw_pathwiseLevyIntegral`.
- **Integrated $\alpha$-stable OU process and Fubini representation**: `stableOUX`, `stableOUY`,
  `stableIntegratedStochasticConv`, `stableIntegratedCenteredY`, `stableIntegratedConvScale`,
  `stableOUY_eq_add_stableIntegratedStochasticConv`, `stableIntegratedCenteredY_eq`,
  `charFun_map_smul_stableIntegratedStochasticConv`, `hasLaw_stableIntegratedStochasticConv`,
  `hasLaw_stableOUY`, `hasLaw_stableIntegratedCenteredY`,
  `hasLaw_rescaled_stableIntegratedCenteredY`.

## Source correspondence

In `foup_arxiv.tex` (`arXiv:2502.07911v1`, Subsection 4.7,
lines 870–892):
- Symmetric $\alpha$-stable Lévy driver and stochastic integral law (lines 870–882, eq. (4.10)):
  `IsSymmetricAlphaStableLevy`, `stableOUY_eq_add_stableIntegratedStochasticConv`,
  `charFun_map_smul_stableIntegratedStochasticConv`.
- Rescaled centered process representation (lines 886–892, eq. (4.11)):
  `stableIntegratedCenteredY_eq`, `hasLaw_rescaled_stableIntegratedCenteredY`.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_07911

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Matrix NNReal Real RealInnerProductSpace

/-! ### 1. Symmetric $\alpha$-Stable Lévy Processes and Pathwise Stochastic Integrals -/

section LevyStochasticIntegral

/-- A càdlàg real Lévy process `L` under `P` is a **symmetric $\alpha$-stable Lévy process**
with index $\alpha \in (1, 2)$ and scale constant $C_\alpha > 0$ if every marginal $L_t$ ($t \ge 0$)
has characteristic function $z \mapsto \exp(-|z|^\alpha C_\alpha t)$
(`foup_arxiv.tex`, lines 870–882). -/
def IsSymmetricAlphaStableLevy {Ω : Type*} [MeasurableSpace Ω] (α Cα : ℝ)
    (P : Measure Ω) (L : ℝ → Ω → ℝ) : Prop :=
  1 < α ∧ α < 2 ∧ 0 < Cα ∧ IsLevyProcess P L ∧
  ∀ t ≥ 0, ∀ z : ℝ,
    charFun (P.map (L t)) z = Complex.exp (-((|z| ^ α * Cα * t : ℝ) : ℂ))

theorem isSymmetricAlphaStableLevy_def {Ω : Type*} [MeasurableSpace Ω] (α Cα : ℝ)
    (P : Measure Ω) (L : ℝ → Ω → ℝ) :
    IsSymmetricAlphaStableLevy α Cα P L =
      (1 < α ∧ α < 2 ∧ 0 < Cα ∧ IsLevyProcess P L ∧
        ∀ t ≥ 0, ∀ z : ℝ,
          charFun (P.map (L t)) z = Complex.exp (-((|z| ^ α * Cα * t : ℝ) : ℂ))) := by rfl

@[simp]
theorem isSymmetricAlphaStableLevy_iff {Ω : Type*} [MeasurableSpace Ω] {α Cα : ℝ}
    {P : Measure Ω} {L : ℝ → Ω → ℝ} :
    IsSymmetricAlphaStableLevy α Cα P L ↔
      1 < α ∧ α < 2 ∧ 0 < Cα ∧ IsLevyProcess P L ∧
      ∀ t ≥ 0, ∀ z : ℝ,
        charFun (P.map (L t)) z = Complex.exp (-((|z| ^ α * Cα * t : ℝ) : ℂ)) := by rfl

theorem IsSymmetricAlphaStableLevy.isLevyProcess {Ω : Type*} [MeasurableSpace Ω]
    {α Cα : ℝ} {P : Measure Ω} {L : ℝ → Ω → ℝ}
    (h : IsSymmetricAlphaStableLevy α Cα P L) : IsLevyProcess P L := h.2.2.2.1

theorem IsSymmetricAlphaStableLevy.charFun_map {Ω : Type*} [MeasurableSpace Ω]
    {α Cα : ℝ} {P : Measure Ω} {L : ℝ → Ω → ℝ}
    (h : IsSymmetricAlphaStableLevy α Cα P L) {t : ℝ} (ht : 0 ≤ t) (z : ℝ) :
    charFun (P.map (L t)) z = Complex.exp (-((|z| ^ α * Cα * t : ℝ) : ℂ)) :=
  h.2.2.2.2 t ht z

private lemma charFun_stableMeasure_zero_skew_zero_loc {α : ℝ} (hα : α ∈ Ioc 0 2)
    (s : ℝ≥0) (z : ℝ) :
    charFun (TauCeti.Probability.stableMeasure α 0 s 0) z =
      Complex.exp (-(((s : ℝ) ^ α * |z| ^ α : ℝ) : ℂ)) := by
  have hψ : TauCeti.Probability.stableCharacteristicExponent α 0 (s * z) =
      ((-|(s : ℝ) * z| ^ α : ℝ) : ℂ) :=
    Complex.ext (by simp [hα.1.ne'])
      (by rw [TauCeti.Probability.stableCharacteristicExponent_im_eq_mul]; simp)
  rw [TauCeti.Probability.charFun_stableMeasure hα (by simp), hψ]
  simp only [zero_mul, Complex.ofReal_zero, zero_add, Complex.ofReal_neg]
  congr 2
  rw [abs_mul, abs_of_nonneg (NNReal.coe_nonneg s),
    Real.mul_rpow (NNReal.coe_nonneg s) (abs_nonneg z)]

/-- Exact symmetric $\alpha$-stable marginal law of $L_t$ for $t \ge 0$. -/
theorem IsSymmetricAlphaStableLevy.hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {α Cα : ℝ} {P : Measure Ω} {L : ℝ → Ω → ℝ}
    (h : IsSymmetricAlphaStableLevy α Cα P L) {t : ℝ} (ht : 0 ≤ t) :
    HasLaw (L t) (TauCeti.Probability.stableMeasure α 0
      ((Real.toNNReal (Cα * t)) ^ α⁻¹) 0) P := by
  have hα0 : 0 < α := lt_trans zero_lt_one h.1
  have hLevy := h.isLevyProcess
  have : IsProbabilityMeasure P := hLevy.isProbabilityMeasure
  refine ⟨(hLevy.measurable_eval ht).aemeasurable, Measure.ext_of_charFun (funext fun z ↦ ?_)⟩
  rw [h.charFun_map ht z, charFun_stableMeasure_zero_skew_zero_loc ⟨hα0, h.2.1.le⟩]
  have hsα : (((Real.toNNReal (Cα * t)) ^ α⁻¹ : ℝ≥0) : ℝ) ^ α = Cα * t := by
    rw [NNReal.coe_rpow, Real.coe_toNNReal _ (mul_nonneg h.2.2.1.le ht),
      ← Real.rpow_mul (mul_nonneg h.2.2.1.le ht), inv_mul_cancel₀ hα0.ne', Real.rpow_one]
  rw [hsα]; congr 3; ring

/-- Pathwise stochastic integral $\int_0^t h(r)\,\mathrm{d}L_r$ defined by integration by parts
for a $C^1$ integrand $h$ and càdlàg process $L$ with $L_0 = 0$:
$h(t) L_t - \int_0^t h'(s) L_s\,\mathrm{d}s$. -/
def pathwiseLevyIntegral {Ω : Type*} (h : ℝ → ℝ) (L : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  h t * L t ω - ∫ s in (0 : ℝ)..t, deriv h s * L s ω

theorem pathwiseLevyIntegral_def {Ω : Type*} (h : ℝ → ℝ) (L : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) :
    pathwiseLevyIntegral h L t ω = h t * L t ω - ∫ s in (0 : ℝ)..t, deriv h s * L s ω := by rfl

theorem pathwiseLevyIntegral_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℝ → Ω → ℝ} (hL : IsLevyProcess P L) (h : ℝ → ℝ) (ω : Ω) :
    pathwiseLevyIntegral h L 0 ω = 0 := by
  simp [pathwiseLevyIntegral, hL.zero_apply ω]

private lemma levy_path_bound_on_Iic {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℝ → Ω → ℝ} (hL : IsLevyProcess P L) (ω : Ω) (t : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc (0 : ℝ) t, |L s ω| ≤ C := by
  obtain ⟨C, hC⟩ := (isBounded_image_Iic_of_isCadlag (hL.isCadlag ω) t.toNNReal).exists_norm_le
  refine ⟨max C 0, le_max_right C 0, fun s hs ↦ ?_⟩
  have hbd := hC _ ⟨s.toNNReal, Real.toNNReal_le_toNNReal hs.2, rfl⟩
  dsimp only at hbd
  rw [Real.coe_toNNReal s hs.1, Real.norm_eq_abs] at hbd
  exact hbd.trans (le_max_left C 0)

private lemma aestronglyMeasurable_levy_path {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℝ → Ω → ℝ} (hL : IsLevyProcess P L) (ω : Ω) :
    Measurable (fun s : ℝ ↦ L (max s 0) ω) :=
  hL.measurable_uncurry.comp (measurable_const.prodMk measurable_id)

/-- Interval integrability of `s ↦ deriv h s * L s ω` on `0..t` for $C^1$ `h` and càdlàg
Lévy paths `L`. -/
theorem intervalIntegrable_deriv_mul_levy {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℝ → Ω → ℝ} (hL : IsLevyProcess P L) {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h)
    {t : ℝ} (ht : 0 ≤ t) (ω : Ω) :
    IntervalIntegrable (fun s ↦ deriv h s * L s ω) volume 0 t := by
  have hcont : Continuous (deriv h) := hh.continuous_deriv le_rfl
  obtain ⟨C, _, hC⟩ := levy_path_bound_on_Iic hL ω t
  obtain ⟨D, hD⟩ :=
    (isCompact_Icc : IsCompact (Icc (0 : ℝ) t)).exists_bound_of_continuousOn hcont.continuousOn
  have hmeas : AEStronglyMeasurable (fun s ↦ deriv h s * L s ω) (volume.restrict (Ioc 0 t)) :=
    (hcont.measurable.mul (aestronglyMeasurable_levy_path hL ω)).stronglyMeasurable
      |>.aestronglyMeasurable.congr
        (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ by simp [max_eq_left hs.1.le])
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  refine IntegrableOn.of_bound (by simp) hmeas (max D 0 * C)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul ((hD s ⟨hs.1.le, hs.2⟩).trans (le_max_left D 0))
    (hC s ⟨hs.1.le, hs.2⟩) (abs_nonneg _) (by positivity)

private def levyStepApprox (h : ℝ → ℝ) {Ω : Type*} (L : ℝ → Ω → ℝ) (t : ℝ) (N : ℕ)
    (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range N, h ((k : ℝ) * t / (N : ℝ)) *
    (L (((k : ℝ) + 1) * t / (N : ℝ)) ω - L ((k : ℝ) * t / (N : ℝ)) ω)

private lemma measurable_levyStepApprox {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℝ → Ω → ℝ} (hL : IsLevyProcess P L) (h : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) (N : ℕ) :
    Measurable (levyStepApprox h L t N) :=
  Finset.measurable_sum _ fun k _ ↦ Measurable.const_mul
    ((hL.measurable_eval (by positivity)).sub (hL.measurable_eval (by positivity))) _

private def levyStepIntegrand (h : ℝ → ℝ) {Ω : Type*} (L : ℝ → Ω → ℝ) (t : ℝ) (N : ℕ)
    (ω : Ω) (s : ℝ) : ℝ :=
  ∑ k ∈ Finset.range N,
    (Ioc ((k : ℝ) * t / (N : ℝ)) (((k : ℝ) + 1) * t / (N : ℝ))).indicator
      (fun u ↦ deriv h u * L (((k : ℝ) + 1) * t / (N : ℝ)) ω) s

private lemma levyStepIntegrand_eq_of_mem {h : ℝ → ℝ} {Ω : Type*} {L : ℝ → Ω → ℝ}
    {t : ℝ} (ht : 0 ≤ t) {N k : ℕ} (hk : k < N) (ω : Ω) {s : ℝ}
    (hs : s ∈ Ioc ((k : ℝ) * t / (N : ℝ)) (((k : ℝ) + 1) * t / (N : ℝ))) :
    levyStepIntegrand h L t N ω s = deriv h s * L (((k : ℝ) + 1) * t / (N : ℝ)) ω := by
  let a : ℕ → ℝ := fun j ↦ (j : ℝ) * t / (N : ℝ)
  have ha_mono : Monotone a := fun i j hij ↦ by dsimp only [a]; gcongr
  rw [levyStepIntegrand, Finset.sum_eq_single k]
  · exact indicator_of_mem hs _
  · intro j _ hjk
    have hdisj : Disjoint (Ioc (a j) (a (j + 1))) (Ioc (a k) (a (k + 1))) := by
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · exact Set.disjoint_left.mpr fun u hu1 hu2 ↦
          not_le.mpr hu2.1 (hu1.2.trans (ha_mono (Nat.succ_le_of_lt hlt)))
      · exact Set.disjoint_left.mpr fun u hu1 hu2 ↦
          not_le.mpr hu1.1 (hu2.2.trans (ha_mono (Nat.succ_le_of_lt hgt)))
    have hsj : s ∉ Ioc ((j : ℝ) * t / (N : ℝ)) (((j : ℝ) + 1) * t / (N : ℝ)) := by
      simpa [a] using fun hmem ↦ Set.disjoint_left.mp hdisj hmem (by simpa [a] using hs)
    exact indicator_of_notMem hsj _
  · intro hk_nmem; exact absurd (Finset.mem_range.mpr hk) hk_nmem

private lemma levyStepIntegrand_ceil_bounds {t s : ℝ} (ht : 0 < t) (hs : s ∈ Ioc 0 t) (N : ℕ) :
    let m : ℕ := N + 1
    let k0 : ℕ := ⌈s * (m : ℝ) / t⌉₊ - 1
    k0 < m ∧ k0 + 1 = ⌈s * (m : ℝ) / t⌉₊ ∧
      s ∈ Ioc ((k0 : ℝ) * t / (m : ℝ)) (((k0 : ℝ) + 1) * t / (m : ℝ)) := by
  intro m k0
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
  have hceil_pos : 1 ≤ ⌈s * (m : ℝ) / t⌉₊ :=
    Nat.ceil_pos.mpr (div_pos (mul_pos hs.1 hm_pos) ht)
  have hceil_le : ⌈s * (m : ℝ) / t⌉₊ ≤ m :=
    Nat.ceil_le.mpr (by rw [div_le_iff₀ ht]; nlinarith [hs.2])
  refine ⟨by omega, by omega, ?_, ?_⟩
  · have hlt : (k0 : ℝ) < s * (m : ℝ) / t := Nat.lt_ceil.mp (by omega)
    rw [div_lt_iff₀ hm_pos]; exact (lt_div_iff₀ ht).mp hlt
  · have hk0_eq : (k0 : ℝ) + 1 = (⌈s * (m : ℝ) / t⌉₊ : ℝ) := by
      exact_mod_cast (by omega : k0 + 1 = ⌈s * (m : ℝ) / t⌉₊)
    have hge : s * (m : ℝ) / t ≤ (k0 : ℝ) + 1 := hk0_eq ▸ Nat.le_ceil (s * (m : ℝ) / t)
    rw [le_div_iff₀ hm_pos]; exact (div_le_iff₀ ht).mp hge

private lemma levyStepApprox_eq_sub_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℝ → Ω → ℝ} (hL : IsLevyProcess P L) {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h)
    {t : ℝ} (ht : 0 < t) {N : ℕ} (hN : 1 ≤ N) (ω : Ω) :
    levyStepApprox h L t N ω =
      h t * L t ω - ∫ s in (0 : ℝ)..t, levyStepIntegrand h L t N ω s := by
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  let a : ℕ → ℝ := fun k ↦ (k : ℝ) * t / (N : ℝ)
  have ha_mono : Monotone a := fun i j hij ↦ by dsimp only [a]; gcongr
  have hsum_split : levyStepApprox h L t N ω =
      (∑ k ∈ Finset.range N, (h (a (k + 1)) * L (a (k + 1)) ω - h (a k) * L (a k) ω)) -
        ∑ k ∈ Finset.range N, (h (a (k + 1)) - h (a k)) * L (a (k + 1)) ω := by
    rw [levyStepApprox, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [a]; push_cast; ring
  have htele : ∑ k ∈ Finset.range N,
      (h (a (k + 1)) * L (a (k + 1)) ω - h (a k) * L (a k) ω) = h t * L t ω := by
    rw [Finset.sum_range_sub (fun k ↦ h (a k) * L (a k) ω) N,
      show a N = t by dsimp only [a]; field_simp [hN_pos.ne'],
      show a 0 = 0 by simp [a], hL.zero_apply ω, mul_zero, sub_zero]
  have hcont_deriv : Continuous (deriv h) := hh.continuous_deriv le_rfl
  have hdiff_h : Differentiable ℝ h := hh.differentiable one_ne_zero
  have hint_piece : ∀ k ∈ Finset.range N,
      (h (a (k + 1)) - h (a k)) * L (a (k + 1)) ω =
        ∫ s in a k..a (k + 1), levyStepIntegrand h L t N ω s := fun k hk ↦ by
    have hftc : ∫ s in a k..a (k + 1), deriv h s = h (a (k + 1)) - h (a k) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ (hdiff_h s).hasDerivAt) (hcont_deriv.intervalIntegrable _ _)
    rw [← hftc, ← intervalIntegral.integral_mul_const,
      intervalIntegral.integral_of_le (ha_mono (Nat.le_succ k)),
      intervalIntegral.integral_of_le (ha_mono (Nat.le_succ k))]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      dsimp only [a] at hs ⊢; push_cast at hs ⊢
      exact (levyStepIntegrand_eq_of_mem ht.le (Finset.mem_range.mp hk) ω hs).symm
  have hint_total : ∑ k ∈ Finset.range N,
      ∫ s in a k..a (k + 1), levyStepIntegrand h L t N ω s =
        ∫ s in (0 : ℝ)..t, levyStepIntegrand h L t N ω s := by
    have ha0 : a 0 = 0 := by simp [a]
    have haN : a N = t := by dsimp only [a]; field_simp [hN_pos.ne']
    have hadj := intervalIntegral.sum_integral_adjacent_intervals
      (f := levyStepIntegrand h L t N ω) (μ := volume) (a := a) (n := N) fun k hk ↦ by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (ha_mono (Nat.le_succ k))]
        have hc : Continuous fun s : ℝ ↦ deriv h s * L (((k : ℝ) + 1) * t / (N : ℝ)) ω :=
          hcont_deriv.mul continuous_const
        refine (hc.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun
          (fun s hs ↦ ?_) measurableSet_Ioc
        dsimp only [a] at hs; push_cast at hs
        exact (levyStepIntegrand_eq_of_mem ht.le hk ω hs).symm
    rwa [ha0, haN] at hadj
  rw [hsum_split, htele, Finset.sum_congr rfl hint_piece, hint_total]

private lemma tendsto_levyStepApprox_pathwiseLevyIntegral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {L : ℝ → Ω → ℝ} (hL : IsLevyProcess P L) {h : ℝ → ℝ}
    (hh : ContDiff ℝ 1 h) {t : ℝ} (ht : 0 ≤ t) (ω : Ω) :
    Tendsto (fun N : ℕ ↦ levyStepApprox h L t (N + 1) ω) atTop
      (𝓝 (pathwiseLevyIntegral h L t ω)) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [levyStepApprox, hL.zero_apply ω, pathwiseLevyIntegral_zero hL]
  have hcont_deriv : Continuous (deriv h) := hh.continuous_deriv le_rfl
  obtain ⟨C, _, hC⟩ := levy_path_bound_on_Iic hL ω t
  obtain ⟨D, hD⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) t)).exists_bound_of_continuousOn
    hcont_deriv.continuousOn
  let M : ℝ := max D 0 * C
  have hF_meas (N : ℕ) : AEStronglyMeasurable (levyStepIntegrand h L t (N + 1) ω)
      (volume.restrict (Ioc 0 t)) :=
    (Finset.measurable_sum _ fun k _ ↦ Measurable.indicator
      (hcont_deriv.measurable.mul measurable_const) measurableSet_Ioc).aestronglyMeasurable.restrict
  have hF_bound (N : ℕ) : ∀ᵐ s ∂(volume.restrict (Ioc 0 t)),
      ‖levyStepIntegrand h L t (N + 1) ω s‖ ≤ M := by
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ?_
    obtain ⟨hk0_lt, hk0_succ, hmem⟩ := levyStepIntegrand_ceil_bounds ht_pos hs N
    rw [levyStepIntegrand_eq_of_mem ht hk0_lt ω hmem, Real.norm_eq_abs, abs_mul]
    have hmem_Icc : (((⌈s * ((N + 1 : ℕ) : ℝ) / t⌉₊ - 1 : ℕ) : ℝ) + 1) * t /
        ((N + 1 : ℕ) : ℝ) ∈ Icc (0 : ℝ) t := by
      have hk_le : ((((⌈s * ((N + 1 : ℕ) : ℝ) / t⌉₊ - 1 : ℕ) + 1 : ℕ) : ℝ)) ≤
          ((N + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos N))]
      push_cast at hk_le ⊢; nlinarith [ht_pos]
    exact mul_le_mul ((hD s ⟨hs.1.le, hs.2⟩).trans (le_max_left D 0))
      (hC _ hmem_Icc) (abs_nonneg _) (by positivity)
  have hF_ae : ∀ᵐ s ∂(volume.restrict (Ioc 0 t)),
      Tendsto (fun N : ℕ ↦ levyStepIntegrand h L t (N + 1) ω s) atTop
        (𝓝 (deriv h s * L s ω)) := by
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ?_
    let s' : ℝ≥0 := Real.toNNReal s
    have hs'_coe : (s' : ℝ) = s := Real.coe_toNNReal s hs.1.le
    let r : ℕ → ℝ := fun N ↦ (⌈s * ((N + 1 : ℕ) : ℝ) / t⌉₊ : ℝ) * t / ((N + 1 : ℕ) : ℝ)
    have hrc : ContinuousWithinAt (fun u : ℝ≥0 ↦ L (u : ℝ) ω) (Ici s') s' :=
      continuousWithinAt_Ioi_iff_Ici.mp ((hL.isCadlag ω).isRightContinuous s')
    have hr_ge (N : ℕ) : s ≤ r N := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos N))]
      exact (div_le_iff₀ ht_pos).mp (Nat.le_ceil _)
    have hr_le (N : ℕ) : r N ≤ s + t / ((N + 1 : ℕ) : ℝ) := by
      have hm_pos : 0 < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
      have hceil_lt := Nat.ceil_lt_add_one (a := s * ((N + 1 : ℕ) : ℝ) / t)
        (div_nonneg (mul_nonneg hs.1.le (Nat.cast_nonneg _)) ht_pos.le)
      calc r N ≤ (s * ((N + 1 : ℕ) : ℝ) / t + 1) * t / ((N + 1 : ℕ) : ℝ) := by dsimp [r]; gcongr
        _ = s + t / ((N + 1 : ℕ) : ℝ) := by field_simp [hm_pos.ne', ht_pos.ne']
    have hr_lim : Tendsto r atTop (𝓝 s) := by
      have hinv : Tendsto (fun N : ℕ ↦ s + t / ((N + 1 : ℕ) : ℝ)) atTop (𝓝 (s + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
      rw [add_zero] at hinv
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv hr_ge hr_le
    have hr_nn_lim : Tendsto (fun N ↦ Real.toNNReal (r N)) atTop (𝓝[Ici s'] s') :=
      tendsto_nhdsWithin_iff.mpr
        ⟨by simpa only [Function.comp_def, s'] using
            continuous_real_toNNReal.continuousAt.tendsto.comp hr_lim,
         Eventually.of_forall fun N ↦ Real.toNNReal_le_toNNReal (hr_ge N)⟩
    have hL_lim : Tendsto (fun N ↦ L (r N) ω) atTop (𝓝 (L s ω)) := by
      rw [← hs'_coe]
      exact (hrc.tendsto.comp hr_nn_lim).congr fun N ↦ by
        simp only [Function.comp_apply, Real.coe_toNNReal (r N) (hs.1.le.trans (hr_ge N))]
    refine (tendsto_const_nhds.mul hL_lim).congr fun N ↦ ?_
    obtain ⟨hk0_lt, hk0_succ, hmem⟩ := levyStepIntegrand_ceil_bounds ht_pos hs N
    have heq_r : ((⌈s * ((N + 1 : ℕ) : ℝ) / t⌉₊ - 1 : ℕ) + 1 : ℝ) * t /
        ((N + 1 : ℕ) : ℝ) = r N := by dsimp only [r]; rw [← hk0_succ]; push_cast; rfl
    rw [← heq_r, levyStepIntegrand_eq_of_mem ht hk0_lt ω hmem]
  have hint_lim : Tendsto
      (fun N : ℕ ↦ ∫ s in (0 : ℝ)..t, levyStepIntegrand h L t (N + 1) ω s)
      atTop (𝓝 (∫ s in (0 : ℝ)..t, deriv h s * L s ω)) := by
    simp_rw [intervalIntegral.integral_of_le ht]
    exact tendsto_integral_of_dominated_convergence (fun _ ↦ M) hF_meas
      (integrableOn_const (by simp)) hF_bound hF_ae
  have heq : (fun N : ℕ ↦ levyStepApprox h L t (N + 1) ω) =
      fun N : ℕ ↦ h t * L t ω - ∫ s in (0 : ℝ)..t, levyStepIntegrand h L t (N + 1) ω s :=
    funext fun N ↦ levyStepApprox_eq_sub_integral hL hh ht_pos (Nat.succ_pos N) ω
  rw [heq, pathwiseLevyIntegral_def]
  exact tendsto_const_nhds.sub hint_lim

/-- Measurability of the pathwise stochastic integral `ω ↦ pathwiseLevyIntegral h L t ω` for
$t \ge 0$ and $h \in C^1$. -/
theorem measurable_pathwiseLevyIntegral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℝ → Ω → ℝ} (hL : IsLevyProcess P L) {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h)
    {t : ℝ} (ht : 0 ≤ t) :
    Measurable (pathwiseLevyIntegral h L t) :=
  measurable_of_tendsto_metrizable
    (fun N ↦ measurable_levyStepApprox hL h ht (N + 1))
    (tendsto_pi_nhds.mpr fun ω ↦ tendsto_levyStepApprox_pathwiseLevyIntegral hL hh ht ω)

private lemma charFun_map_mul_real (μ : Measure ℝ) (c z : ℝ) :
    charFun (μ.map (fun x : ℝ ↦ c * x)) z = charFun μ (c * z) := by
  rw [charFun_apply_real, integral_map (measurable_const_mul c).aemeasurable (by fun_prop),
    charFun_apply_real]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only [Function.comp_apply]; congr 2; push_cast; ring

/-- Characteristic function of the pathwise stochastic integral $\int_0^t h(r)\,\mathrm{d}L_r$ for
a symmetric $\alpha$-stable Lévy process `L` and $h \in C^1$. -/
theorem charFun_map_pathwiseLevyIntegral {Ω : Type*} [MeasurableSpace Ω] {α Cα : ℝ}
    {P : Measure Ω} {L : ℝ → Ω → ℝ} (hL : IsSymmetricAlphaStableLevy α Cα P L)
    {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h) {t : ℝ} (ht : 0 ≤ t) (z : ℝ) :
    charFun (P.map (pathwiseLevyIntegral h L t)) z =
      Complex.exp (-((|z| ^ α * Cα * ∫ s in (0 : ℝ)..t, |h s| ^ α : ℝ) : ℂ)) := by
  have hLevy := hL.isLevyProcess
  have : IsProbabilityMeasure P := hLevy.isProbabilityMeasure
  have hα0 : 0 < α := lt_trans zero_lt_one hL.1
  have hmeas_approx (N : ℕ) : Measurable (levyStepApprox h L t (N + 1)) :=
    measurable_levyStepApprox hLevy h ht (N + 1)
  have hmeas_int : Measurable (pathwiseLevyIntegral h L t) :=
    measurable_pathwiseLevyIntegral hLevy hh ht
  have hchar_conv : Tendsto (fun N : ℕ ↦ charFun (P.map (levyStepApprox h L t (N + 1))) z)
      atTop (𝓝 (charFun (P.map (pathwiseLevyIntegral h L t)) z)) := by
    have hlim := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun N ↦ ((by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp ((z : ℂ) * (x : ℂ) * Complex.I)).measurable.comp
          (hmeas_approx N)).aestronglyMeasurable)
      (integrable_const (1 : ℝ) : Integrable _ P)
      (fun _ ↦ Eventually.of_forall fun ω ↦ by
        dsimp only [Function.comp_apply]
        rw [← Complex.ofReal_mul]
        exact (Complex.norm_exp_ofReal_mul_I _).le)
      (Eventually.of_forall fun ω ↦ ((by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp ((z : ℂ) * (x : ℂ) * Complex.I)).continuousAt.tendsto.comp
        (tendsto_levyStepApprox_pathwiseLevyIntegral hLevy hh ht ω)))
    rw [charFun_apply_real, integral_map hmeas_int.aemeasurable (by fun_prop)]
    refine hlim.congr' (Eventually.of_forall fun N ↦ ?_)
    dsimp only; rw [charFun_apply_real, integral_map (hmeas_approx N).aemeasurable (by fun_prop)]
    rfl
  have hchar_eval (N : ℕ) (hN : 1 ≤ N) :
      charFun (P.map (levyStepApprox h L t N)) z =
        Complex.exp (-((|z| ^ α * Cα *
          ∑ k ∈ Finset.range N, (t / (N : ℝ)) * |h ((k : ℝ) * t / (N : ℝ))| ^ α : ℝ) : ℂ)) := by
    let a : ℕ → ℝ := fun k ↦ (k : ℝ) * t / (N : ℝ)
    let τ : Fin (N + 1) → ℝ≥0 := fun k ↦ Real.toNNReal (a k)
    have hτ_mono : Monotone τ := fun i j hij ↦
      Real.toNNReal_le_toNNReal (by dsimp only [a]; gcongr; exact Nat.cast_le.mpr hij)
    have hcoe (k : ℕ) : (Real.toNNReal (a k) : ℝ) = a k :=
      Real.coe_toNNReal _ (div_nonneg (mul_nonneg (Nat.cast_nonneg k) ht) (Nat.cast_nonneg N))
    have hind_scaled : iIndepFun (fun (i : Fin N) ω ↦
        h (a i) * (L (a ((i : ℕ) + 1)) ω - L (a i) ω)) P := by
      have hc := (hLevy.hasIndepIncrements N τ hτ_mono).comp
        (fun i x ↦ h (a i) * x) (fun _ ↦ measurable_const_mul _)
      refine hc.congr fun i ↦ ae_of_all _ fun ω ↦ ?_
      simp only [Function.comp_apply, τ, Fin.val_castSucc, Fin.val_succ, hcoe]
    have hm_scaled (i : Fin N) : AEMeasurable (fun ω ↦
        h (a i) * (L (a ((i : ℕ) + 1)) ω - L (a i) ω)) P :=
      ((measurable_const_mul _).comp ((hLevy.measurable_eval (by dsimp [a]; positivity)).sub
        (hLevy.measurable_eval (by dsimp [a]; positivity)))).aemeasurable
    have hcf_sum := congrFun (hind_scaled.charFun_map_fun_sum_eq_prod hm_scaled) z
    have hsum_eq : (fun ω ↦ ∑ i : Fin N, h (a i) * (L (a ((i : ℕ) + 1)) ω - L (a i) ω)) =
        levyStepApprox h L t N := funext fun ω ↦ by
      let g : ℕ → ℝ := fun k ↦ h (a k) * (L (a (k + 1)) ω - L (a k) ω)
      simpa only [g, a, levyStepApprox, Nat.cast_add, Nat.cast_one] using
        Fin.sum_univ_eq_sum_range g N
    rw [hsum_eq, Finset.prod_apply] at hcf_sum
    have hfac (i : Fin N) :
        charFun (P.map (fun ω ↦ h (a i) * (L (a ((i : ℕ) + 1)) ω - L (a i) ω))) z =
          Complex.exp (-((|z| ^ α * Cα * ((t / (N : ℝ)) * |h (a i)| ^ α) : ℝ) : ℂ)) := by
      have ha_i : 0 ≤ a i := by dsimp only [a]; positivity
      have ha_le : a i ≤ a ((i : ℕ) + 1) := by dsimp only [a]; gcongr; linarith
      have hm_diff : Measurable (fun ω ↦ L (a ((i : ℕ) + 1)) ω - L (a i) ω) :=
        (hLevy.measurable_eval (by dsimp [a]; positivity)).sub (hLevy.measurable_eval ha_i)
      have hmap_eq : P.map (fun ω ↦ h (a i) * (L (a ((i : ℕ) + 1)) ω - L (a i) ω)) =
          (P.map (fun ω ↦ L (a ((i : ℕ) + 1)) ω - L (a i) ω)).map (fun x ↦ h (a i) * x) :=
        (Measure.map_map (measurable_const_mul _) hm_diff).symm
      rw [hmap_eq, charFun_map_mul_real, hLevy.map_sub_eq ha_i ha_le,
        hL.charFun_map (sub_nonneg.mpr ha_le) (h (a i) * z),
        show a ((i : ℕ) + 1) - a i = t / (N : ℝ) by dsimp only [a]; push_cast; ring,
        abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
      congr 3; ring
    rw [hcf_sum]
    simp_rw [hfac, ← Complex.exp_sum, Finset.sum_neg_distrib, ← Complex.ofReal_sum,
      ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k ↦ |h (a k)| ^ α) N, Finset.mul_sum]
    dsimp only [a]
  have hg_cont : Continuous fun s : ℝ ↦ |h s| ^ α :=
    (hh.continuous.abs).rpow_const fun _ ↦ Or.inr hα0.le
  have hriem_succ : Tendsto (fun N : ℕ ↦
      ∑ k ∈ Finset.range (N + 1), (t / ((N + 1 : ℕ) : ℝ)) *
        |h ((k : ℝ) * t / ((N + 1 : ℕ) : ℝ))| ^ α) atTop (𝓝 (∫ s in (0 : ℝ)..t, |h s| ^ α)) :=
    ((tendsto_riemannSum_intervalIntegral hg_cont ht).comp (tendsto_add_atTop_nat 1)).congr
      fun N ↦ by simp only [Function.comp_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one]
  have hcexp_lim : Tendsto (fun N : ℕ ↦ charFun (P.map (levyStepApprox h L t (N + 1))) z)
      atTop (𝓝 (Complex.exp (-((|z| ^ α * Cα * ∫ s in (0 : ℝ)..t, |h s| ^ α : ℝ) : ℂ)))) :=
    ((Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).neg)).tendsto _
      |>.comp hriem_succ).congr fun N ↦ (hchar_eval (N + 1) (Nat.succ_pos N)).symm
  exact tendsto_nhds_unique hchar_conv hcexp_lim

/-- Exact symmetric $\alpha$-stable law of $\int_0^t h(r)\,\mathrm{d}L_r$ for $h \in C^1$ and
$t \ge 0$. -/
theorem hasLaw_pathwiseLevyIntegral {Ω : Type*} [MeasurableSpace Ω] {α Cα : ℝ}
    {P : Measure Ω} {L : ℝ → Ω → ℝ} (hL : IsSymmetricAlphaStableLevy α Cα P L)
    {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h) {t : ℝ} (ht : 0 ≤ t) :
    HasLaw (pathwiseLevyIntegral h L t)
      (TauCeti.Probability.stableMeasure α 0
        ((Real.toNNReal (Cα * ∫ s in (0 : ℝ)..t, |h s| ^ α)) ^ α⁻¹) 0) P := by
  have hα0 : 0 < α := lt_trans zero_lt_one hL.1
  have hLevy := hL.isLevyProcess
  have : IsProbabilityMeasure P := hLevy.isProbabilityMeasure
  refine ⟨(measurable_pathwiseLevyIntegral hLevy hh ht).aemeasurable,
    Measure.ext_of_charFun (funext fun z ↦ ?_)⟩
  rw [charFun_map_pathwiseLevyIntegral hL hh ht z,
    charFun_stableMeasure_zero_skew_zero_loc ⟨hα0, hL.2.1.le⟩]
  have hint_nn : 0 ≤ Cα * ∫ s in (0 : ℝ)..t, |h s| ^ α :=
    mul_nonneg hL.2.2.1.le (intervalIntegral.integral_nonneg ht fun _ _ ↦
      Real.rpow_nonneg (abs_nonneg _) _)
  have hsα : (((Real.toNNReal (Cα * ∫ s in (0 : ℝ)..t, |h s| ^ α)) ^ α⁻¹ : ℝ≥0) : ℝ) ^ α =
      Cα * ∫ s in (0 : ℝ)..t, |h s| ^ α := by
    rw [NNReal.coe_rpow, Real.coe_toNNReal _ hint_nn, ← Real.rpow_mul hint_nn,
      inv_mul_cancel₀ hα0.ne', Real.rpow_one]
  rw [hsα]; congr 3; ring

end LevyStochasticIntegral

/-! ### 2. Integrated $\alpha$-Stable Ornstein–Uhlenbeck Process and Fubini Representation -/

section IntegratedStableOU

/-- The $\alpha$-stable Ornstein–Uhlenbeck process $X^\varepsilon_s(x)
= e^{-\lambda s} x + \varepsilon e^{-\lambda s} \int_0^s e^{\lambda r}\,\mathrm{d}L_r$
(`foup_arxiv.tex`, line 870). -/
def stableOUX {Ω : Type*} (L : ℝ → Ω → ℝ) (lam ε x s : ℝ) (ω : Ω) : ℝ :=
  Real.exp (-lam * s) * x +
    ε * (Real.exp (-lam * s) * pathwiseLevyIntegral (fun r ↦ Real.exp (lam * r)) L s ω)

theorem stableOUX_def {Ω : Type*} (L : ℝ → Ω → ℝ) (lam ε x s : ℝ) (ω : Ω) :
    stableOUX L lam ε x s ω =
      Real.exp (-lam * s) * x +
        ε * (Real.exp (-lam * s) *
          pathwiseLevyIntegral (fun r ↦ Real.exp (lam * r)) L s ω) := by rfl

theorem stableOUX_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {L : ℝ → Ω → ℝ}
    (hL : IsLevyProcess P L) (lam ε x : ℝ) (ω : Ω) : stableOUX L lam ε x 0 ω = x := by
  simp [stableOUX, pathwiseLevyIntegral_zero hL]

/-- The integrated $\alpha$-stable Ornstein–Uhlenbeck process $Y^\varepsilon_t(x, y)
= y + \int_0^t X^\varepsilon_s(x)\,\mathrm{d}s$ (`foup_arxiv.tex`, lines 870–875). -/
def stableOUY {Ω : Type*} (L : ℝ → Ω → ℝ) (lam ε x y t : ℝ) (ω : Ω) : ℝ :=
  y + ∫ s in (0 : ℝ)..t, stableOUX L lam ε x s ω

theorem stableOUY_def {Ω : Type*} (L : ℝ → Ω → ℝ) (lam ε x y t : ℝ) (ω : Ω) :
    stableOUY L lam ε x y t ω = y + ∫ s in (0 : ℝ)..t, stableOUX L lam ε x s ω := by rfl

@[simp, grind =]
theorem stableOUY_zero {Ω : Type*} (L : ℝ → Ω → ℝ) (lam ε x y : ℝ) (ω : Ω) :
    stableOUY L lam ε x y 0 ω = y := by simp [stableOUY]

/-- Stochastic convolution term $S_t = \lambda^{-1} \int_0^t (1 - e^{-\lambda(t - r)})\,
\mathrm{d}L_r$ of the integrated $\alpha$-stable Ornstein–Uhlenbeck process
(`foup_arxiv.tex`, lines 874–876). -/
def stableIntegratedStochasticConv {Ω : Type*} (L : ℝ → Ω → ℝ) (lam t : ℝ) (ω : Ω) : ℝ :=
  lam⁻¹ * pathwiseLevyIntegral (fun r ↦ 1 - Real.exp (-lam * (t - r))) L t ω

theorem stableIntegratedStochasticConv_def {Ω : Type*} (L : ℝ → Ω → ℝ) (lam t : ℝ) (ω : Ω) :
    stableIntegratedStochasticConv L lam t ω =
      lam⁻¹ * pathwiseLevyIntegral (fun r ↦ 1 - Real.exp (-lam * (t - r))) L t ω := by rfl

theorem stableIntegratedStochasticConv_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℝ → Ω → ℝ} (hL : IsLevyProcess P L) (lam : ℝ) (ω : Ω) :
    stableIntegratedStochasticConv L lam 0 ω = 0 := by
  simp [stableIntegratedStochasticConv, pathwiseLevyIntegral_zero hL]

/-- Centered integrated $\alpha$-stable Ornstein–Uhlenbeck process
$Y^\varepsilon_t(x, y) - (y + x / \lambda)$ (`foup_arxiv.tex`, lines 886–900). -/
def stableIntegratedCenteredY {Ω : Type*} (L : ℝ → Ω → ℝ) (lam ε x y t : ℝ) (ω : Ω) : ℝ :=
  stableOUY L lam ε x y t ω - (y + x / lam)

theorem stableIntegratedCenteredY_def {Ω : Type*} (L : ℝ → Ω → ℝ) (lam ε x y t : ℝ) (ω : Ω) :
    stableIntegratedCenteredY L lam ε x y t ω =
      stableOUY L lam ε x y t ω - (y + x / lam) := by rfl

private lemma deriv_exp_mul (lam r : ℝ) :
    deriv (fun u : ℝ ↦ Real.exp (lam * u)) r = lam * Real.exp (lam * r) := by
  have hd : HasDerivAt (fun u : ℝ ↦ Real.exp (lam * u)) (Real.exp (lam * r) * lam) r :=
    (Real.hasDerivAt_exp (lam * r)).comp r (by simpa using (hasDerivAt_id r).const_mul lam)
  simpa [mul_comm] using hd.deriv

private lemma deriv_one_sub_exp_neg (lam t r : ℝ) :
    deriv (fun u : ℝ ↦ 1 - Real.exp (-lam * (t - u))) r = -lam * Real.exp (-lam * (t - r)) := by
  have h1 : HasDerivAt (fun u ↦ -lam * (t - u)) lam r := by
    simpa using ((hasDerivAt_const r t).sub (hasDerivAt_id r)).const_mul (-lam)
  have h2 : HasDerivAt (fun u ↦ Real.exp (-lam * (t - u)))
      (Real.exp (-lam * (t - r)) * lam) r := h1.exp
  have h3 : HasDerivAt (fun u ↦ 1 - Real.exp (-lam * (t - u)))
      (-lam * Real.exp (-lam * (t - r))) r :=
    ((hasDerivAt_const r 1).sub h2).congr_deriv (by ring)
  exact h3.deriv

private lemma contDiff_one_sub_exp_neg (lam t : ℝ) :
    ContDiff ℝ 1 (fun r : ℝ ↦ 1 - Real.exp (-lam * (t - r))) :=
  contDiff_const.sub ((contDiff_const.mul (contDiff_const.sub contDiff_id)).exp)

/-- Pathwise integral representation $S_t(\omega) = \int_0^t e^{-\lambda(t - r)} L_r(\omega)\,
\mathrm{d}r$ for $\lambda \ne 0$. -/
theorem stableIntegratedStochasticConv_eq_integral {Ω : Type*} {L : ℝ → Ω → ℝ}
    {lam : ℝ} (hlam : lam ≠ 0) (t : ℝ) (ω : Ω) :
    stableIntegratedStochasticConv L lam t ω =
      ∫ r in (0 : ℝ)..t, Real.exp (-lam * (t - r)) * L r ω := by
  rw [stableIntegratedStochasticConv_def, pathwiseLevyIntegral_def]
  simp only [sub_self, mul_zero, Real.exp_zero, zero_mul, zero_sub]
  simp_rw [deriv_one_sub_exp_neg lam t, neg_mul, ← intervalIntegral.integral_neg, neg_neg,
    mul_assoc]
  rw [intervalIntegral.integral_const_mul, ← mul_assoc, inv_mul_cancel₀ hlam, one_mul]

/-- Pathwise representation $X^\varepsilon_s(x)(\omega) = e^{-\lambda s} x
+ \varepsilon \left(L_s(\omega) - \lambda \int_0^s e^{-\lambda(s - r)} L_r(\omega)\,
\mathrm{d}r\right)$. -/
theorem stableOUX_eq_sub_integral {Ω : Type*} (L : ℝ → Ω → ℝ) (lam ε x s : ℝ) (ω : Ω) :
    stableOUX L lam ε x s ω = Real.exp (-lam * s) * x +
      ε * (L s ω - lam * ∫ r in (0 : ℝ)..s, Real.exp (-lam * (s - r)) * L r ω) := by
  rw [stableOUX_def, pathwiseLevyIntegral_def]
  have h1 : Real.exp (-lam * s) * (Real.exp (lam * s) * L s ω) = L s ω := by
    rw [← mul_assoc, ← Real.exp_add, show -lam * s + lam * s = 0 by ring, Real.exp_zero, one_mul]
  have h2 : Real.exp (-lam * s) *
      ∫ r in (0 : ℝ)..s, deriv (fun u ↦ Real.exp (lam * u)) r * L r ω =
      lam * ∫ r in (0 : ℝ)..s, Real.exp (-lam * (s - r)) * L r ω := by
    simp_rw [deriv_exp_mul lam, mul_assoc, intervalIntegral.integral_const_mul]
    rw [mul_left_comm, ← intervalIntegral.integral_const_mul]
    congr 1; refine intervalIntegral.integral_congr fun r _ ↦ ?_
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [mul_sub, h1, h2]

/-- Pathwise Fubini identity relating the integrated $\alpha$-stable OU process $Y^\varepsilon_t$
to the stochastic convolution $S_t$ (`foup_arxiv.tex`, lines 872–875):
$Y^\varepsilon_t(x, y) = y + \lambda^{-1}(1 - e^{-\lambda t}) x + \varepsilon S_t$. -/
theorem stableOUY_eq_add_stableIntegratedStochasticConv {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {L : ℝ → Ω → ℝ} (hL : IsLevyProcess P L) {lam : ℝ} (hlam : lam ≠ 0)
    (ε x y : ℝ) {t : ℝ} (ht : 0 ≤ t) (ω : Ω) :
    stableOUY L lam ε x y t ω =
      y + lam⁻¹ * (1 - Real.exp (-lam * t)) * x +
        ε * stableIntegratedStochasticConv L lam t ω := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 t)
  have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  obtain ⟨C, hC0, hC⟩ := levy_path_bound_on_Iic hL ω t
  let F : ℝ → ℝ → ℝ := fun s r ↦
    if r ≤ s then lam * Real.exp (-lam * (s - r)) * L r ω else 0
  have hF_meas : AEStronglyMeasurable (Function.uncurry F) (μ.prod μ) := by
    have hcont : Continuous fun p : ℝ × ℝ ↦ lam * Real.exp (-lam * (p.1 - p.2)) :=
      continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_fst.sub continuous_snd)))
    have hF0 : Measurable fun p : ℝ × ℝ ↦
        if p.2 ≤ p.1 then lam * Real.exp (-lam * (p.1 - p.2)) * L (max p.2 0) ω else 0 :=
      Measurable.ite (isClosed_le continuous_snd continuous_fst).measurableSet
        (hcont.measurable.mul ((aestronglyMeasurable_levy_path hL ω).comp measurable_snd))
        measurable_const
    rw [Measure.prod_restrict]
    exact hF0.stronglyMeasurable.aestronglyMeasurable.congr
      (ae_restrict_of_forall_mem (measurableSet_Ioc.prod measurableSet_Ioc) fun p hp ↦ by
        simp only [F, Function.uncurry, max_eq_left hp.2.1.le])
  have hF_int : Integrable (Function.uncurry F) (μ.prod μ) := by
    let B : ℝ := |lam| * Real.exp (|lam| * t)
    refine Integrable.of_bound hF_meas (B * C) ?_
    rw [Measure.prod_restrict]
    refine ae_restrict_of_forall_mem (measurableSet_Ioc.prod measurableSet_Ioc) fun p hp ↦ ?_
    dsimp only [Function.uncurry, F]; rw [Real.norm_eq_abs]
    split_ifs with hle
    · rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hsr : -lam * (p.1 - p.2) ≤ |lam| * t := (le_abs_self _).trans <| by
        rw [abs_mul, abs_neg]
        exact mul_le_mul_of_nonneg_left
          (abs_sub_le_iff.mpr ⟨by linarith [hp.1.2, hp.2.1], by linarith [hp.1.1, hp.2.2]⟩)
          (abs_nonneg _)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsr) (abs_nonneg _))
        (hC p.2 ⟨hp.2.1.le, hp.2.2⟩) (abs_nonneg _) (by positivity)
    · rw [abs_zero]; exact mul_nonneg (by positivity) hC0
  have hinner_s : ∀ s ∈ Ioc (0 : ℝ) t,
      ∫ r, F s r ∂μ = lam * ∫ r in (0 : ℝ)..s, Real.exp (-lam * (s - r)) * L r ω := fun s hs ↦ by
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hs.1.le]
    have heq : ∫ r, F s r ∂μ = ∫ r in Ioc 0 s, F s r ∂μ := by
      dsimp only [μ]
      rw [← integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr (Ioc_subset_Ioc_right hs.2), ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
      by_cases hmem : r ∈ Ioc 0 s
      · rw [indicator_of_mem (Ioc_subset_Ioc_right hs.2 hmem), indicator_of_mem hmem]
      · rw [indicator_of_notMem hmem]
        by_cases hmem0 : r ∈ Ioc 0 t
        · rw [indicator_of_mem hmem0]
          exact ite_eq_right_iff.mpr fun hle ↦ absurd ⟨hmem0.1, hle⟩ hmem
        · rw [indicator_of_notMem hmem0]
    rw [heq, (Measure.restrict_restrict measurableSet_Ioc).trans
      (by rw [inter_eq_left.mpr (Ioc_subset_Ioc_right hs.2)])]
    exact setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by
      dsimp only [F]; simp only [hr.2, ↓reduceIte, mul_assoc]
  have hinner_r : ∀ r ∈ Ioc (0 : ℝ) t,
      ∫ s, F s r ∂μ = (1 - Real.exp (-lam * (t - r))) * L r ω := fun r hr ↦ by
    have hftc : ∫ s in r..t, lam * Real.exp (-lam * (s - r)) = 1 - Real.exp (-lam * (t - r)) := by
      have hd : ∀ s ∈ uIcc r t, HasDerivAt (fun u ↦ -Real.exp (-lam * (u - r)))
          (lam * Real.exp (-lam * (s - r))) s := fun s _ ↦ by
        have hsub : HasDerivAt (fun u ↦ -lam * (u - r)) (-lam) s := by
          simpa using ((hasDerivAt_id s).sub (hasDerivAt_const s r)).const_mul (-lam)
        have hexp : HasDerivAt (Real.exp ∘ fun u ↦ -lam * (u - r))
            (Real.exp (-lam * (s - r)) * (-lam)) s :=
          (Real.hasDerivAt_exp (-lam * (s - r))).comp s hsub
        exact hexp.neg.congr_deriv (by ring)
      have hcont : Continuous (fun u : ℝ ↦ lam * Real.exp (-lam * (u - r))) :=
        continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul (continuous_id.sub continuous_const)))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable r t)]
      simp only [sub_self, mul_zero, Real.exp_zero]; ring
    have heq : ∫ s, F s r ∂μ = ∫ s in Ioc r t, F s r ∂μ := by
      dsimp only [μ]
      rw [← integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr (Ioc_subset_Ioc_left hr.1.le), ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae ?_
      filter_upwards [ae_iff.mpr (by simp : volume {s : ℝ | ¬(s ≠ r)} = 0)] with s hsr
      by_cases hmem : s ∈ Ioc r t
      · rw [indicator_of_mem (Ioc_subset_Ioc_left hr.1.le hmem), indicator_of_mem hmem]
      · rw [indicator_of_notMem hmem]
        by_cases hmem0 : s ∈ Ioc 0 t
        · rw [indicator_of_mem hmem0]
          exact ite_eq_right_iff.mpr fun hle ↦ absurd ⟨lt_of_le_of_ne hle hsr.symm, hmem0.2⟩ hmem
        · rw [indicator_of_notMem hmem0]
    have hcongr : ∫ s in Ioc r t, F s r =
        ∫ s in Ioc r t, (lam * Real.exp (-lam * (s - r))) * L r ω :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        dsimp only [F]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hs.1.le h]
    rw [heq, (Measure.restrict_restrict measurableSet_Ioc).trans
      (by rw [inter_eq_left.mpr (Ioc_subset_Ioc_left hr.1.le)]), hcongr,
      ← intervalIntegral.integral_of_le hr.2, intervalIntegral.integral_mul_const, hftc]
  have hint_inner_meas : IntervalIntegrable
      (fun s ↦ lam * ∫ r in (0 : ℝ)..s, Real.exp (-lam * (s - r)) * L r ω) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    exact hF_int.integral_prod_left.congr (ae_restrict_of_forall_mem measurableSet_Ioc hinner_s)
  have hswap : ∫ s in (0 : ℝ)..t,
      lam * ∫ r in (0 : ℝ)..s, Real.exp (-lam * (s - r)) * L r ω =
      ∫ r in (0 : ℝ)..t, (1 - Real.exp (-lam * (t - r))) * L r ω := by
    have hl : ∫ s in (0 : ℝ)..t,
        lam * ∫ r in (0 : ℝ)..s, Real.exp (-lam * (s - r)) * L r ω = ∫ s, ∫ r, F s r ∂μ ∂μ := by
      rw [intervalIntegral.integral_of_le ht]
      exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ (hinner_s s hs).symm
    have hr' : ∫ r, ∫ s, F s r ∂μ ∂μ =
        ∫ r in (0 : ℝ)..t, (1 - Real.exp (-lam * (t - r))) * L r ω := by
      rw [intervalIntegral.integral_of_le ht]
      exact setIntegral_congr_fun measurableSet_Ioc hinner_r
    rw [hl, integral_integral_swap hF_int, hr']
  have hint_L : IntervalIntegrable (fun s ↦ L s ω) volume 0 t := by
    simpa [deriv_id] using intervalIntegrable_deriv_mul_levy hL contDiff_id ht ω
  have hint_drift : IntervalIntegrable (fun s ↦ Real.exp (-lam * s) * x) volume 0 t :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      continuous_const).intervalIntegrable 0 t
  have hdrift_eq : ∫ s in (0 : ℝ)..t, Real.exp (-lam * s) * x =
      lam⁻¹ * (1 - Real.exp (-lam * t)) * x := by
    have hd : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt (fun u ↦ -lam⁻¹ * Real.exp (-lam * u))
        (Real.exp (-lam * s)) s := fun s _ ↦ by
      have h1 : HasDerivAt (fun u ↦ -lam * u) (-lam) s := by
        simpa using (hasDerivAt_id s).const_mul (-lam)
      have h2 : HasDerivAt (Real.exp ∘ fun u ↦ -lam * u) (Real.exp (-lam * s) * (-lam)) s :=
        (Real.hasDerivAt_exp (-lam * s)).comp s h1
      exact (h2.const_mul (-lam⁻¹)).congr_deriv (by field_simp [hlam])
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 t)]
    simp only [mul_zero, Real.exp_zero]; ring
  have hnoise_eq : ∫ s in (0 : ℝ)..t,
      (L s ω - lam * ∫ r in (0 : ℝ)..s, Real.exp (-lam * (s - r)) * L r ω) =
      stableIntegratedStochasticConv L lam t ω := by
    have hint_exp : IntervalIntegrable (fun r ↦ Real.exp (-lam * (t - r)) * L r ω) volume 0 t := by
      let g : ℝ → ℝ := fun r ↦ lam⁻¹ * Real.exp (-lam * (t - r))
      have hg : ContDiff ℝ 1 g :=
        contDiff_const.mul ((contDiff_const.mul (contDiff_const.sub contDiff_id)).exp)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
      refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp
        (intervalIntegrable_deriv_mul_levy hL hg ht ω)).congr_fun (fun r _ ↦ ?_)
        measurableSet_Ioc
      have h1 : HasDerivAt (fun u ↦ -lam * (t - u)) lam r := by
        simpa using ((hasDerivAt_const r t).sub (hasDerivAt_id r)).const_mul (-lam)
      have h2 : HasDerivAt (fun u ↦ Real.exp (-lam * (t - u)))
          (Real.exp (-lam * (t - r)) * lam) r := h1.exp
      have hdg : deriv g r = Real.exp (-lam * (t - r)) :=
        ((h2.const_mul lam⁻¹).congr_deriv (by field_simp [hlam])).deriv
      dsimp only
      rw [hdg]
    rw [intervalIntegral.integral_sub hint_L hint_inner_meas, hswap,
      ← intervalIntegral.integral_sub hint_L
        (by simpa [sub_mul, one_mul] using hint_L.sub hint_exp),
      stableIntegratedStochasticConv_eq_integral hlam t ω]
    exact intervalIntegral.integral_congr fun r _ ↦ by ring
  have hOU_congr : ∫ s in (0 : ℝ)..t, stableOUX L lam ε x s ω =
      ∫ s in (0 : ℝ)..t, (Real.exp (-lam * s) * x +
        ε * (L s ω - lam * ∫ r in (0 : ℝ)..s, Real.exp (-lam * (s - r)) * L r ω)) :=
    intervalIntegral.integral_congr fun s _ ↦ stableOUX_eq_sub_integral L lam ε x s ω
  rw [stableOUY_def, hOU_congr, intervalIntegral.integral_add hint_drift
    ((hint_L.sub hint_inner_meas).const_mul ε), intervalIntegral.integral_const_mul,
    hdrift_eq, hnoise_eq, add_assoc]

/-- Centered representation $Y^\varepsilon_t(x, y) - (y + x / \lambda)
= -\lambda^{-1} e^{-\lambda t} x + \varepsilon S_t$ (`foup_arxiv.tex`, line 889). -/
theorem stableIntegratedCenteredY_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℝ → Ω → ℝ} (hL : IsLevyProcess P L) {lam : ℝ} (hlam : lam ≠ 0)
    (ε x y : ℝ) {t : ℝ} (ht : 0 ≤ t) (ω : Ω) :
    stableIntegratedCenteredY L lam ε x y t ω =
      -(lam⁻¹ * Real.exp (-lam * t) * x) + ε * stableIntegratedStochasticConv L lam t ω := by
  rw [stableIntegratedCenteredY_def,
    stableOUY_eq_add_stableIntegratedStochasticConv hL hlam ε x y ht ω]
  ring

/-- Measurability of $S_t$ for $t \ge 0$. -/
theorem measurable_stableIntegratedStochasticConv {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {L : ℝ → Ω → ℝ} (hL : IsLevyProcess P L) (lam : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Measurable (stableIntegratedStochasticConv L lam t) :=
  (measurable_pathwiseLevyIntegral hL (contDiff_one_sub_exp_neg lam t) ht).const_mul lam⁻¹

/-- Measurability of $Y^\varepsilon_t(x, y)$ for $t \ge 0$ and $\lambda \ne 0$. -/
theorem measurable_stableOUY {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℝ → Ω → ℝ} (hL : IsLevyProcess P L) {lam : ℝ} (hlam : lam ≠ 0) (ε x y : ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    Measurable (stableOUY L lam ε x y t) := by
  rw [show stableOUY L lam ε x y t = fun ω ↦ y + lam⁻¹ * (1 - Real.exp (-lam * t)) * x +
      ε * stableIntegratedStochasticConv L lam t ω from
    funext fun ω ↦ stableOUY_eq_add_stableIntegratedStochasticConv hL hlam ε x y ht ω]
  exact measurable_const.add ((measurable_stableIntegratedStochasticConv hL lam ht).const_mul ε)

/-- Measurability of the centered process $Y^\varepsilon_t(x, y) - (y + x / \lambda)$ for
$t \ge 0$ and $\lambda \ne 0$. -/
theorem measurable_stableIntegratedCenteredY {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℝ → Ω → ℝ} (hL : IsLevyProcess P L) {lam : ℝ} (hlam : lam ≠ 0) (ε x y : ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    Measurable (stableIntegratedCenteredY L lam ε x y t) :=
  (measurable_stableOUY hL hlam ε x y ht).sub_const _

/-- Equation (4.10) (`foup_arxiv.tex`, lines 878–880): characteristic function of
$\varepsilon S_t = (\varepsilon / \lambda) \int_0^t (1 - e^{-\lambda(t - r)})\,\mathrm{d}L_r$:
$\psi(z) = \exp\bigl(-|z|^\alpha C_\alpha \frac{\varepsilon^\alpha}{\lambda^\alpha}
\int_0^t (1 - e^{-\lambda r})^\alpha\,\mathrm{d}r\bigr)$. -/
theorem charFun_map_smul_stableIntegratedStochasticConv {Ω : Type*} [MeasurableSpace Ω]
    {α Cα : ℝ} {P : Measure Ω} {L : ℝ → Ω → ℝ} (hL : IsSymmetricAlphaStableLevy α Cα P L)
    {lam ε t : ℝ} (hlam : 0 < lam) (hε : 0 ≤ ε) (ht : 0 ≤ t) (z : ℝ) :
    charFun (P.map (fun ω ↦ ε * stableIntegratedStochasticConv L lam t ω)) z =
      Complex.exp (-((|z| ^ α * Cα * (ε ^ α / lam ^ α) *
        ∫ r in (0 : ℝ)..t, (1 - Real.exp (-lam * r)) ^ α : ℝ) : ℂ)) := by
  have hLevy := hL.isLevyProcess
  have hcont_diff := contDiff_one_sub_exp_neg lam t
  have hmap : P.map (fun ω ↦ ε * stableIntegratedStochasticConv L lam t ω) =
      (P.map (pathwiseLevyIntegral (fun r ↦ 1 - Real.exp (-lam * (t - r))) L t)).map
        (fun x ↦ (ε * lam⁻¹) * x) := by
    rw [Measure.map_map (measurable_const_mul _)
      (measurable_pathwiseLevyIntegral hLevy hcont_diff ht)]
    congr 1; ext ω; simp [stableIntegratedStochasticConv_def, mul_assoc]
  rw [hmap, charFun_map_mul_real, charFun_map_pathwiseLevyIntegral hL hcont_diff ht]
  have hint_eq : ∫ r in (0 : ℝ)..t, |1 - Real.exp (-lam * (t - r))| ^ α =
      ∫ r in (0 : ℝ)..t, (1 - Real.exp (-lam * r)) ^ α := by
    rw [intervalIntegral.integral_comp_sub_left (fun r ↦ |1 - Real.exp (-lam * r)| ^ α) t,
      sub_zero, sub_self]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le ht] at hr
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hr.1])))]
  rw [hint_eq, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
    abs_of_nonneg (mul_nonneg hε (inv_nonneg.mpr hlam.le)),
    Real.mul_rpow hε (inv_nonneg.mpr hlam.le), Real.inv_rpow hlam.le, ← div_eq_mul_inv]
  congr 3; ring

/-- Scale parameter of the symmetric $\alpha$-stable stochastic convolution $S_t$. -/
def stableIntegratedConvScale (α Cα lam t : ℝ) : ℝ≥0 :=
  (Real.toNNReal (Cα * lam⁻¹ ^ α * ∫ r in (0 : ℝ)..t, (1 - Real.exp (-lam * r)) ^ α)) ^ α⁻¹

theorem stableIntegratedConvScale_def (α Cα lam t : ℝ) :
    stableIntegratedConvScale α Cα lam t =
      (Real.toNNReal (Cα * lam⁻¹ ^ α *
        ∫ r in (0 : ℝ)..t, (1 - Real.exp (-lam * r)) ^ α)) ^ α⁻¹ := by rfl

private lemma stableIntegratedConvScale_coe_rpow {α Cα lam t : ℝ} (hα : 0 < α) (hCα : 0 ≤ Cα)
    (hlam : 0 < lam) (ht : 0 ≤ t) :
    ((stableIntegratedConvScale α Cα lam t : ℝ≥0) : ℝ) ^ α =
      Cα * lam⁻¹ ^ α * ∫ r in (0 : ℝ)..t, (1 - Real.exp (-lam * r)) ^ α := by
  have hint_nn : 0 ≤ Cα * lam⁻¹ ^ α * ∫ r in (0 : ℝ)..t, (1 - Real.exp (-lam * r)) ^ α :=
    mul_nonneg (mul_nonneg hCα (Real.rpow_nonneg (inv_nonneg.mpr hlam.le) _))
      (intervalIntegral.integral_nonneg ht fun r hr ↦
        Real.rpow_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hr.1]))) _)
  rw [stableIntegratedConvScale_def, NNReal.coe_rpow, Real.coe_toNNReal _ hint_nn,
    ← Real.rpow_mul hint_nn, inv_mul_cancel₀ hα.ne', Real.rpow_one]

/-- Exact symmetric $\alpha$-stable law of $S_t$. -/
theorem hasLaw_stableIntegratedStochasticConv {Ω : Type*} [MeasurableSpace Ω] {α Cα : ℝ}
    {P : Measure Ω} {L : ℝ → Ω → ℝ} (hL : IsSymmetricAlphaStableLevy α Cα P L)
    {lam t : ℝ} (hlam : 0 < lam) (ht : 0 ≤ t) :
    HasLaw (stableIntegratedStochasticConv L lam t)
      (TauCeti.Probability.stableMeasure α 0 (stableIntegratedConvScale α Cα lam t) 0) P := by
  have hα0 : 0 < α := lt_trans zero_lt_one hL.1
  have hLevy := hL.isLevyProcess
  have : IsProbabilityMeasure P := hLevy.isProbabilityMeasure
  refine ⟨(measurable_stableIntegratedStochasticConv hLevy lam ht).aemeasurable,
    Measure.ext_of_charFun (funext fun z ↦ ?_)⟩
  have h1 := charFun_map_smul_stableIntegratedStochasticConv hL hlam zero_le_one ht z
  simp only [one_mul, Real.one_rpow, one_div] at h1
  rw [h1, charFun_stableMeasure_zero_skew_zero_loc ⟨hα0, hL.2.1.le⟩,
    stableIntegratedConvScale_coe_rpow hα0 hL.2.2.1.le hlam ht, Real.inv_rpow hlam.le]
  congr 3; ring

private lemma stable_param_mem {α : ℝ} (h1 : 1 < α) (h2 : α < 2) :
    (0 < α ∧ α ≤ 2) ∧ |(0 : ℝ)| ≤ 1 :=
  ⟨⟨lt_trans zero_lt_one h1, h2.le⟩, by norm_num⟩

/-- Exact symmetric $\alpha$-stable law of $Y^\varepsilon_t(x, y)$ (`foup_arxiv.tex`,
lines 872–875). -/
theorem hasLaw_stableOUY {Ω : Type*} [MeasurableSpace Ω] {α Cα : ℝ}
    {P : Measure Ω} {L : ℝ → Ω → ℝ} (hL : IsSymmetricAlphaStableLevy α Cα P L)
    {lam : ℝ} (hlam : 0 < lam) (ε x y : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasLaw (stableOUY L lam ε x y t)
      (TauCeti.Probability.stableMeasure α 0
        (‖ε‖₊ * stableIntegratedConvScale α Cα lam t)
        (y + lam⁻¹ * (1 - Real.exp (-lam * t)) * x)) P := by
  have haff := TauCeti.Probability.hasLaw_affine_stableMeasure
    (y + lam⁻¹ * (1 - Real.exp (-lam * t)) * x) ε (Or.inr (stable_param_mem hL.1 hL.2.1))
    (hasLaw_stableIntegratedStochasticConv hL hlam ht)
  simp only [mul_zero, add_zero] at haff
  exact haff.congr (ae_of_all _ fun ω ↦
    stableOUY_eq_add_stableIntegratedStochasticConv hL.isLevyProcess hlam.ne' ε x y ht ω)

/-- Exact symmetric $\alpha$-stable law of $Y^\varepsilon_t(x, y) - (y + x / \lambda)$. -/
theorem hasLaw_stableIntegratedCenteredY {Ω : Type*} [MeasurableSpace Ω] {α Cα : ℝ}
    {P : Measure Ω} {L : ℝ → Ω → ℝ} (hL : IsSymmetricAlphaStableLevy α Cα P L)
    {lam : ℝ} (hlam : 0 < lam) (ε x y : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasLaw (stableIntegratedCenteredY L lam ε x y t)
      (TauCeti.Probability.stableMeasure α 0
        (‖ε‖₊ * stableIntegratedConvScale α Cα lam t)
        (-(lam⁻¹ * Real.exp (-lam * t) * x))) P := by
  have haff := TauCeti.Probability.hasLaw_affine_stableMeasure
    (-(lam⁻¹ * Real.exp (-lam * t) * x)) ε (Or.inr (stable_param_mem hL.1 hL.2.1))
    (hasLaw_stableIntegratedStochasticConv hL hlam ht)
  simp only [mul_zero, add_zero] at haff
  exact haff.congr (ae_of_all _ fun ω ↦
    stableIntegratedCenteredY_eq hL.isLevyProcess hlam.ne' ε x y ht ω)

/-- Equation (4.11) (`foup_arxiv.tex`, lines 886–892): exact law of the rescaled centered process
$Z^\varepsilon_t = t^{-1/\alpha} (Y^\varepsilon_t(x, y) - (y + x / \lambda))$. -/
theorem hasLaw_rescaled_stableIntegratedCenteredY {Ω : Type*} [MeasurableSpace Ω] {α Cα : ℝ}
    {P : Measure Ω} {L : ℝ → Ω → ℝ} (hL : IsSymmetricAlphaStableLevy α Cα P L)
    {lam : ℝ} (hlam : 0 < lam) (ε x y : ℝ) {t : ℝ} (ht : 0 < t) :
    HasLaw (fun ω ↦ (t ^ α⁻¹)⁻¹ * stableIntegratedCenteredY L lam ε x y t ω)
      (TauCeti.Probability.stableMeasure α 0
        (‖(t ^ α⁻¹)⁻¹‖₊ * (‖ε‖₊ * stableIntegratedConvScale α Cα lam t))
        ((t ^ α⁻¹)⁻¹ * (-(lam⁻¹ * Real.exp (-lam * t) * x)))) P := by
  simpa only [zero_add, mul_zero] using TauCeti.Probability.hasLaw_affine_stableMeasure 0
    (t ^ α⁻¹)⁻¹ (Or.inr (stable_param_mem hL.1 hL.2.1))
    (hasLaw_stableIntegratedCenteredY hL hlam ε x y ht.le)

end IntegratedStableOU

end Papers.arxiv_2502_07911

end
