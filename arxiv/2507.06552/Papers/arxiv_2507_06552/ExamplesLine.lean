module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyi Dong, Zixuan Liu, Yongyi Mao, "On the
   Hardness of Unsupervised Domain Adaptation: Optimal Learners and Information-Theoretic
   Perspective", arXiv:2507.06552 (v1), https://arxiv.org/abs/2507.06552. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2507_06552.Discrepancies

/-!
# Measure-Theoretic Case Study on the Real Line (Example 3)

This module formalizes the uniform interval probability infrastructure and Example 3 from
Section 3.4 (`sec/4exp.tex:188-198`, `Fig:eg4`) and Appendix F (`sec/Apdx.tex:275-307`, Table 2)
of Dong, Liu, and Mao (`arXiv:2507.06552v1`) directly on genuine `Measure ℝ` distributions with
`Fin 2` labels under standard Lean axioms, wiring them to `aggregateClassifierMeas`,
`measureOptimalSampleWiseRisk`, `ptluMeas`, `InformationTheory.fDiv`, `TauCeti.wassersteinEDist`,
`measureHDeltaHDiv`, `measureYDiscrepancy`, and `MeasureHasMarginalTransferExponent`. Example 4
lives in `Papers.arxiv_2507_06552.ExamplesPlane`.

## Main declarations

- `Papers.arxiv_2507_06552.uniformLineIccMeasure`: uniform probability measure on a compact
  interval $[a, b] \subseteq \mathbb{R}$, with `IsProbabilityMeasure`, `Measure.real`,
  interval-integral, and Lebesgue-integral lemmas.
- Example 3 (`ex3Source1Meas`, `ex3Source2Meas`, `ex3TargetMeas`, `realThresholdSepFin`,
  `ex3HypClass`, `ex3Post1`, `ex3Post2Zero`, `ex3Post2`): posterior aggregations, optimal
  sample-wise risks (`1 / 4` and `1 / 8`), PTLU (`1 / (2 * Real.log 2)` and `1 / (4 * Real.log 2)`
  bits), optimal overall risks (`1 / 4` and `1 / 16`), infinite $f$-divergences, exact
  $1$-Wasserstein ordering (`3 / 4 < 1`), $\mathcal{H}\Delta\mathcal{H}$ divergences (`1` vs
  `2 / 3`), $\mathcal{Y}$-discrepancies (`1 / 2` vs `1 / 3`), and nonexistence of finite marginal
  transfer exponents.

## Source correspondence

- Section 3.4 (`sec/4exp.tex:188-198`), Appendix F (`sec/Apdx.tex:275-307`), and Table 2.

## Formalization Notes

- For Example 3, `sec/4exp.tex:194` approximates $e^{2*}$ as `0.05` whereas exact computation
  yields `1 / 8 = 0.125`, and `sec/4exp.tex:197` states the expected target risks of posterior
  classifiers as `1 / 2` and `1 / 4` whereas exact integration yields `1 / 4` and `1 / 8`.
- In Appendix F (`sec/Apdx.tex:291-300`), the labels `y = 0` and `y = 1` (and the parameter `a`
  vs `x`) in the display of $(\rho^1)^{\mathrm{A}}$ and $(\rho^2)^{\mathrm{A}}$ are transposed
  relative to the definition $f^c(x) = \mathbbm{1}\{x \ge c\}$ in `sec/4exp.tex:191`.
- In Table 2 (`sec/Apdx.tex:356-361`), the Example 3 row repeats Example 2's numerical entries
  rather than the exact Example 3 values computed here.
-/

public section

noncomputable section

open MeasureTheory Set intervalIntegral
open scoped ENNReal NNReal

namespace Papers.arxiv_2507_06552

/-! ### Section 1: Uniform Interval Probability Measures and Helpers -/

/-- Uniform probability measure on the compact real interval $[a, b]$. -/
def uniformLineIccMeasure (a b : ℝ) : Measure ℝ :=
  ((ENNReal.ofReal (b - a))⁻¹) • volume.restrict (Set.Icc a b)

/-- Definitional unfolding of `uniformLineIccMeasure`. -/
theorem uniformLineIccMeasure_def (a b : ℝ) :
    uniformLineIccMeasure a b = ((ENNReal.ofReal (b - a))⁻¹) • volume.restrict (Set.Icc a b) := by
  rfl

/-- Measure of an arbitrary set `s` under `uniformLineIccMeasure a b`. -/
theorem uniformLineIccMeasure_apply {a b : ℝ} (s : Set ℝ) :
    uniformLineIccMeasure a b s = (ENNReal.ofReal (b - a))⁻¹ * volume (s ∩ Set.Icc a b) := by
  rw [uniformLineIccMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply' measurableSet_Icc]

/-- Whenever `a < b`, `uniformLineIccMeasure a b` is a probability measure. -/
theorem isProbabilityMeasure_uniformLineIccMeasure {a b : ℝ} (hab : a < b) :
    IsProbabilityMeasure (uniformLineIccMeasure a b) :=
  ⟨by
    rw [uniformLineIccMeasure_apply, Set.univ_inter, Real.volume_Icc]
    have hpos : 0 < ENNReal.ofReal (b - a) := ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
    exact ENNReal.inv_mul_cancel hpos.ne' ENNReal.ofReal_ne_top⟩

/-- Real-valued measure of `s` under `uniformLineIccMeasure a b` when `a < b`. -/
theorem uniformLineIccMeasure_real_apply {a b : ℝ} (hab : a < b) (s : Set ℝ) :
    (uniformLineIccMeasure a b).real s = (b - a)⁻¹ * volume.real (s ∩ Set.Icc a b) := by
  rw [Measure.real, uniformLineIccMeasure_apply, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (sub_pos.mpr hab).le, Measure.real]

/-- If `s` is disjoint from `Icc a b`, then `uniformLineIccMeasure a b s = 0`. -/
theorem uniformLineIccMeasure_eq_zero_of_disjoint {a b : ℝ} {s : Set ℝ}
    (hdisj : Disjoint s (Set.Icc a b)) :
    uniformLineIccMeasure a b s = 0 := by
  rw [uniformLineIccMeasure_apply, hdisj.inter_eq, measure_empty, mul_zero]

private theorem uniformLineIccMeasure_real_eq_zero_of_disjoint_Ioo {a b : ℝ} {s : Set ℝ}
    (hdisj : Disjoint s (Set.Ioo a b)) :
    (uniformLineIccMeasure a b).real s = 0 := by
  rw [Measure.real, uniformLineIccMeasure_apply]
  have hsub : s ∩ Set.Icc a b ⊆ ({a, b} : Set ℝ) := by
    intro x ⟨hxs, hxa, hxb⟩
    rcases eq_or_lt_of_le hxa with rfl | hax
    · exact Or.inl rfl
    · rcases eq_or_lt_of_le hxb with rfl | hxb'
      · exact Or.inr rfl
      · exact False.elim ((Set.disjoint_left.mp hdisj hxs) ⟨hax, hxb'⟩)
  rw [measure_mono_null hsub (Set.Finite.measure_zero (by simp) volume), mul_zero,
    ENNReal.toReal_zero]

/-- Real-valued `uniformLineIccMeasure a b` of a set squeezed between `Ioo c d` and `Icc c d`. -/
theorem uniformLineIccMeasure_real_eq_of_Ioo_subset_Icc {a b c d : ℝ} {s : Set ℝ}
    (hab : a < b) (hcd : c ≤ d) (hlo : Set.Ioo c d ⊆ s ∩ Set.Icc a b)
    (hhi : s ∩ Set.Icc a b ⊆ Set.Icc c d) :
    (uniformLineIccMeasure a b).real s = (d - c) / (b - a) := by
  have hvol : volume (s ∩ Set.Icc a b) = ENNReal.ofReal (d - c) :=
    le_antisymm ((measure_mono hhi).trans_eq Real.volume_Icc)
      (Real.volume_Ioo.symm.trans_le (measure_mono hlo))
  rw [uniformLineIccMeasure_real_apply hab, Measure.real, hvol,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hcd), inv_mul_eq_div]

/-- Bochner integral against `uniformLineIccMeasure a b` equals `(b - a)⁻¹ * ∫ x in a..b, f x`. -/
theorem integral_uniformLineIccMeasure {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) :
    ∫ x, f x ∂(uniformLineIccMeasure a b) = (b - a)⁻¹ * ∫ x in a..b, f x := by
  rw [uniformLineIccMeasure_def, MeasureTheory.integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (sub_pos.mpr hab).le,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le]

/-- Lebesgue integral against `uniformLineIccMeasure a b`. -/
theorem lintegral_uniformLineIccMeasure (a b : ℝ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x, f x ∂(uniformLineIccMeasure a b) =
      (ENNReal.ofReal (b - a))⁻¹ * ∫⁻ x in Set.Icc a b, f x := by
  rw [uniformLineIccMeasure_def, lintegral_smul_measure, smul_eq_mul]

private theorem uniformLineIccMeasure_neg_one_one_split :
    uniformLineIccMeasure (-1) 1 =
      (1 / 2 : ℝ≥0∞) • uniformLineIccMeasure (-1) 0 +
        (1 / 2 : ℝ≥0∞) • uniformLineIccMeasure 0 1 := by
  rw [uniformLineIccMeasure_def, uniformLineIccMeasure_def, uniformLineIccMeasure_def,
    show (ENNReal.ofReal ((1 : ℝ) - (-1)))⁻¹ = (1 / 2 : ℝ≥0∞) by
      rw [show (1 : ℝ) - (-1) = 2 by norm_num, ENNReal.ofReal_ofNat, one_div],
    show (ENNReal.ofReal ((0 : ℝ) - (-1)))⁻¹ = 1 by simp,
    show (ENNReal.ofReal ((1 : ℝ) - 0))⁻¹ = 1 by simp, one_smul, one_smul]
  have hunion : Set.Icc (-1 : ℝ) 1 = Set.Icc (-1) 0 ∪ Set.Icc 0 1 :=
    (Set.Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
  have hdisj : AEDisjoint volume (Set.Icc (-1 : ℝ) 0) (Set.Icc 0 1) := by
    rw [AEDisjoint, show Set.Icc (-1 : ℝ) 0 ∩ Set.Icc 0 1 = {0} by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_singleton_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1.2 h2.1, fun h ↦ by subst h; norm_num⟩]
    exact Real.volume_singleton
  rw [hunion, Measure.restrict_union₀ hdisj measurableSet_Icc.nullMeasurableSet, smul_add]

private theorem uniformLineIccMeasure_map_affine {a b α β : ℝ}
    (hα : 0 < α) {T : ℝ → ℝ} (hTm : Measurable T)
    (hT : ∀ x ∈ Set.Icc a b, T x = α * x + β) :
    (uniformLineIccMeasure a b).map T =
      uniformLineIccMeasure (α * a + β) (α * b + β) := by
  ext s hs
  rw [Measure.map_apply hTm hs, uniformLineIccMeasure_apply, uniformLineIccMeasure_apply]
  have hpre : T ⁻¹' s ∩ Set.Icc a b =
      (fun x : ℝ ↦ α * x) ⁻¹'
        ((fun y : ℝ ↦ y + β) ⁻¹' (s ∩ Set.Icc (α * a + β) (α * b + β))) := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc]
    refine ⟨fun ⟨h1, hxa, hxb⟩ ↦ ?_, fun ⟨h1, hxa, hxb⟩ ↦ ?_⟩
    · rw [hT x ⟨hxa, hxb⟩] at h1; exact ⟨h1, by nlinarith, by nlinarith⟩
    · have ha : a ≤ x := by nlinarith
      have hb : x ≤ b := by nlinarith
      exact ⟨by rwa [hT x ⟨ha, hb⟩], ha, hb⟩
  have hadd : volume ((fun y : ℝ ↦ y + β) ⁻¹' (s ∩ Set.Icc (α * a + β) (α * b + β))) =
      volume (s ∩ Set.Icc (α * a + β) (α * b + β)) :=
    (measurePreserving_add_right volume β).measure_preimage
      (hs.inter measurableSet_Icc).nullMeasurableSet
  rw [hpre, Real.volume_preimage_mul_left hα.ne', hadd,
    show (α * b + β) - (α * a + β) = α * (b - a) by ring,
    ENNReal.ofReal_mul hα.le, ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top)
      (Or.inl ENNReal.ofReal_ne_top),
    abs_of_pos (inv_pos.mpr hα), ENNReal.ofReal_inv_of_pos hα]
  ring

private theorem lintegral_edist_uniformLineIccMeasure_eq {a b : ℝ} (hab : a < b)
    {g h : ℝ → ℝ} (hh : Continuous h)
    (hgh : ∀ x ∈ Set.Icc a b, |x - g x| = h x) (hh_nn : ∀ x ∈ Set.Icc a b, 0 ≤ h x) :
    ∫⁻ x, edist x (g x) ∂(uniformLineIccMeasure a b) =
      ENNReal.ofReal ((b - a)⁻¹ * ∫ x in a..b, h x) := by
  rw [lintegral_uniformLineIccMeasure]
  have hcongr : (∫⁻ x in Set.Icc a b, edist x (g x)) =
      ∫⁻ x in Set.Icc a b, ENNReal.ofReal (h x) :=
    setLIntegral_congr_fun measurableSet_Icc fun x hx ↦ by
      rw [edist_dist, Real.dist_eq, hgh x hx]
  have hof : ENNReal.ofReal (∫ x in Set.Icc a b, h x) =
      ∫⁻ x in Set.Icc a b, ENNReal.ofReal (h x) :=
    ofReal_integral_eq_lintegral_ofReal hh.integrableOn_Icc
      (ae_restrict_of_forall_mem measurableSet_Icc hh_nn)
  rw [hcongr, ← hof, ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr hab),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (sub_pos.mpr hab).le),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le]

private theorem lintegral_edist_half_add_half {a₁ b₁ a₂ b₂ : ℝ} (h1 : a₁ < b₁) (h2 : a₂ < b₂)
    {T g₁ g₂ : ℝ → ℝ} (hTm : Measurable T)
    (hg₁ : Continuous g₁) (hT₁ : ∀ x ∈ Set.Icc a₁ b₁, |x - T x| = g₁ x)
    (hg₁_nn : ∀ x ∈ Set.Icc a₁ b₁, 0 ≤ g₁ x)
    (hg₂ : Continuous g₂) (hT₂ : ∀ x ∈ Set.Icc a₂ b₂, |x - T x| = g₂ x)
    (hg₂_nn : ∀ x ∈ Set.Icc a₂ b₂, 0 ≤ g₂ x)
    {r : ℝ} (hr₁ : (b₁ - a₁)⁻¹ * ∫ x in a₁..b₁, g₁ x = r)
    (hr₂ : (b₂ - a₂)⁻¹ * ∫ x in a₂..b₂, g₂ x = r) :
    eLpNorm (fun x : ℝ ↦ edist x (T x)) 1
      ((1 / 2 : ℝ≥0∞) • uniformLineIccMeasure a₁ b₁ +
        (1 / 2 : ℝ≥0∞) • uniformLineIccMeasure a₂ b₂) = ENNReal.ofReal r := by
  have hm : AEStronglyMeasurable (fun x : ℝ ↦ edist x (T x))
      ((1 / 2 : ℝ≥0∞) • uniformLineIccMeasure a₁ b₁ +
        (1 / 2 : ℝ≥0∞) • uniformLineIccMeasure a₂ b₂) :=
    (measurable_edist.comp (measurable_id.prodMk hTm)).aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_eNorm hm]
  simp_rw [eNorm_eq_self]
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_edist_uniformLineIccMeasure_eq h1 hg₁ hT₁ hg₁_nn,
    lintegral_edist_uniformLineIccMeasure_eq h2 hg₂ hT₂ hg₂_nn, hr₁, hr₂]
  simp only [smul_eq_mul]
  rw [← two_mul, ← mul_assoc,
    show (2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) = 1 by
      rw [one_div, ENNReal.mul_inv_cancel (by simp) (by simp)],
    one_mul]

private theorem intervalIntegrable_of_eq_Ioo {a b : ℝ} {f f' : ℝ → ℝ} (hab : a ≤ b)
    (hf' : IntervalIntegrable f' volume a b) (h : ∀ x ∈ Set.Ioo a b, f x = f' x) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab, integrableOn_Ioc_iff_integrableOn_Ioo]
    at hf' ⊢
  exact hf'.congr_fun (fun x hx ↦ (h x hx).symm) measurableSet_Ioo

private theorem measureTargetRisk_half_add_half {X Y : Type*} [MeasurableSpace X]
    (μ₁ μ₂ : Measure X) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] (f g : X → Y) :
    measureTargetRisk ((1 / 2 : ℝ≥0∞) • μ₁ + (1 / 2 : ℝ≥0∞) • μ₂) f g =
      (1 / 2 : ℝ) * measureTargetRisk μ₁ f g + (1 / 2 : ℝ) * measureTargetRisk μ₂ f g := by
  rw [measureTargetRisk_def, measureTargetRisk_def, measureTargetRisk_def,
    measureReal_add_apply (ENNReal.mul_ne_top (by simp) (measure_ne_top μ₁ _))
      (ENNReal.mul_ne_top (by simp) (measure_ne_top μ₂ _)),
    measureReal_ennreal_smul_apply, measureReal_ennreal_smul_apply]
  have hhalf : (1 / 2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) := by norm_num
  rw [hhalf]

/-- Maximum over `Fin 2` equals `max` of the two values. -/
theorem sup'_fin2_eq_max (g : Fin 2 → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty g = max (g 0) (g 1) :=
  le_antisymm
    (Finset.sup'_le _ _ fun y _ ↦ by
      fin_cases y <;> [exact le_max_left _ _; exact le_max_right _ _])
    (max_le (Finset.le_sup' g (Finset.mem_univ 0)) (Finset.le_sup' g (Finset.mem_univ 1)))

private theorem shannonEntropyBits_fin2_eq_binEntropyBits {p : PMF (Fin 2)} {u : ℝ}
    (h0 : (p 0).toReal = u) (h1 : (p 1).toReal = 1 - u) :
    shannonEntropyBits p = binEntropyBits u := by
  rw [shannonEntropyBits_def, InformationTheory.pmfShannonEntropyReal_def, Fin.sum_univ_two,
    h0, h1, ← Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, binEntropyBits_def]

/-- Binary Shannon entropy in bits vanishes for deterministic `PMF (Fin 2)` distributions. -/
theorem shannonEntropyBits_fin2_eq_zero_of_det {p : PMF (Fin 2)}
    (h : ((p 0).toReal = 1 ∧ (p 1).toReal = 0) ∨ ((p 0).toReal = 0 ∧ (p 1).toReal = 1)) :
    shannonEntropyBits p = 0 := by
  rw [shannonEntropyBits_def, InformationTheory.pmfShannonEntropyReal_def, Fin.sum_univ_two]
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp [h0, h1]

private theorem integral_abs_div_two_symm {a : ℝ} (ha : 0 ≤ a) :
    (∫ c in (-a)..a, |c| / 2) = a ^ 2 / 2 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((continuous_abs.div_const 2).intervalIntegrable (-a) 0)
    ((continuous_abs.div_const 2).intervalIntegrable 0 a)]
  have h1 : (∫ c in (-a)..0, |c| / 2) = ∫ c in (-a)..0, (-1 / 2 : ℝ) * c := by
    refine intervalIntegral.integral_congr fun c hc ↦ ?_
    rw [uIcc_of_le (by linarith)] at hc; rw [abs_of_nonpos hc.2]; ring
  have h2 : (∫ c in (0 : ℝ)..a, |c| / 2) = ∫ c in (0 : ℝ)..a, (1 / 2 : ℝ) * c := by
    refine intervalIntegral.integral_congr fun c hc ↦ ?_
    rw [uIcc_of_le ha] at hc; rw [abs_of_nonneg hc.1]; ring
  rw [h1, h2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_id, integral_id]
  ring

/-- A hypothesis in `H` with zero source risk and strictly positive target risk rules out any
finite marginal transfer exponent `γ`. -/
theorem not_measureHasMarginalTransferExponent_of_zero_source_pos_target
    {X Y : Type*} [MeasurableSpace X] (μ ν : Measure X) (H : Set (X → Y)) (f h : X → Y)
    (hh : h ∈ H) (hp : measureTargetRisk μ h f = 0)
    (hq : 0 < measureTargetRisk ν h f) (γ : ℝ) :
    ¬ MeasureHasMarginalTransferExponent μ ν H f γ := by
  intro hM
  rw [measureHasMarginalTransferExponent_iff, ← hasMarginalTransferExponent_iff] at hM
  exact not_hasMarginalTransferExponent_of_zero_source_pos_target
    (measureTargetRisk μ) (measureTargetRisk ν) H f h hh hp hq γ hM

/-! ### Section 2: Example 3 — Distributions, Posteriors, Risks, and PTLU on `ℝ` -/

/-- First source distribution $p^1 = \mathrm{Unif}([-2, -1] \cup [1, 2])$ in Example 3. -/
def ex3Source1Meas : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • uniformLineIccMeasure (-2) (-1) + (1 / 2 : ℝ≥0∞) • uniformLineIccMeasure 1 2

theorem ex3Source1Meas_def :
    ex3Source1Meas = (1 / 2 : ℝ≥0∞) • uniformLineIccMeasure (-2) (-1) +
      (1 / 2 : ℝ≥0∞) • uniformLineIccMeasure 1 2 := by rfl

/-- Second source distribution $p^2 = \mathrm{Unif}([-2, -1/2] \cup [1/2, 2])$ in Example 3. -/
def ex3Source2Meas : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • uniformLineIccMeasure (-2) (-1 / 2) +
    (1 / 2 : ℝ≥0∞) • uniformLineIccMeasure (1 / 2) 2

theorem ex3Source2Meas_def :
    ex3Source2Meas = (1 / 2 : ℝ≥0∞) • uniformLineIccMeasure (-2) (-1 / 2) +
      (1 / 2 : ℝ≥0∞) • uniformLineIccMeasure (1 / 2) 2 := by rfl

/-- Target distribution $q = \mathrm{Unif}([-1, 1])$ in Example 3. -/
def ex3TargetMeas : Measure ℝ := uniformLineIccMeasure (-1) 1

theorem ex3TargetMeas_def : ex3TargetMeas = uniformLineIccMeasure (-1) 1 := by rfl

/-- `ex3Source1Meas` is a probability measure. -/
theorem isProbabilityMeasure_ex3Source1Meas : IsProbabilityMeasure ex3Source1Meas :=
  ⟨by
    let _ := isProbabilityMeasure_uniformLineIccMeasure (by norm_num : (-2 : ℝ) < -1)
    let _ := isProbabilityMeasure_uniformLineIccMeasure (by norm_num : (1 : ℝ) < 2)
    rw [ex3Source1Meas_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      measure_univ, measure_univ, mul_one, ENNReal.add_halves]⟩

instance instIsProbabilityMeasureEx3Source1Meas : IsProbabilityMeasure ex3Source1Meas :=
  isProbabilityMeasure_ex3Source1Meas

/-- `ex3Source2Meas` is a probability measure. -/
theorem isProbabilityMeasure_ex3Source2Meas : IsProbabilityMeasure ex3Source2Meas :=
  ⟨by
    let _ := isProbabilityMeasure_uniformLineIccMeasure (by norm_num : (-2 : ℝ) < -1 / 2)
    let _ := isProbabilityMeasure_uniformLineIccMeasure (by norm_num : (1 / 2 : ℝ) < 2)
    rw [ex3Source2Meas_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      measure_univ, measure_univ, mul_one, ENNReal.add_halves]⟩

instance instIsProbabilityMeasureEx3Source2Meas : IsProbabilityMeasure ex3Source2Meas :=
  isProbabilityMeasure_ex3Source2Meas

/-- `ex3TargetMeas` is a probability measure. -/
theorem isProbabilityMeasure_ex3TargetMeas : IsProbabilityMeasure ex3TargetMeas :=
  isProbabilityMeasure_uniformLineIccMeasure (by norm_num : (-1 : ℝ) < 1)

instance instIsProbabilityMeasureEx3TargetMeas : IsProbabilityMeasure ex3TargetMeas :=
  isProbabilityMeasure_ex3TargetMeas

/-- Binary threshold classifier $f^c(x) = \mathbbm{1}\{x \ge c\}$ on $\mathbb{R}$ in `Fin 2`. -/
def realThresholdSepFin (c x : ℝ) : Fin 2 := if c ≤ x then 1 else 0

@[simp, grind =]
theorem realThresholdSepFin_apply (c x : ℝ) :
    realThresholdSepFin c x = if c ≤ x then 1 else 0 := by rfl

theorem realThresholdSepFin_eq_one_iff (c x : ℝ) : realThresholdSepFin c x = 1 ↔ c ≤ x := by
  rw [realThresholdSepFin_apply]; split_ifs with h <;> simp [h]

theorem realThresholdSepFin_eq_zero_iff (c x : ℝ) : realThresholdSepFin c x = 0 ↔ x < c := by
  rw [realThresholdSepFin_apply]; split_ifs with h <;> simp [h, not_le.mp]

/-- Measurability of label fibers `{c | realThresholdSepFin c x = y}`. -/
theorem measurableSet_realThresholdSepFin (x : ℝ) (y : Fin 2) :
    MeasurableSet {c : ℝ | realThresholdSepFin c x = y} := by
  rcases Fin.exists_fin_two.mp ⟨y, rfl⟩ with rfl | rfl
  · rw [show {c : ℝ | realThresholdSepFin c x = 0} = Set.Ioi x by
      ext c; exact realThresholdSepFin_eq_zero_iff c x]
    exact measurableSet_Ioi
  · rw [show {c : ℝ | realThresholdSepFin c x = 1} = Set.Iic x by
      ext c; exact realThresholdSepFin_eq_one_iff c x]
    exact measurableSet_Iic

/-- Hypothesis class $\mathcal{H} = \{f^c : c \in [-1, 1]\}$ on $\mathbb{R}$ in Example 3. -/
def ex3HypClass : Set (ℝ → Fin 2) :=
  {h : ℝ → Fin 2 | ∃ c ∈ Set.Icc (-1 : ℝ) 1, h = realThresholdSepFin c}

theorem ex3HypClass_def :
    ex3HypClass = {h : ℝ → Fin 2 | ∃ c ∈ Set.Icc (-1 : ℝ) 1, h = realThresholdSepFin c} := by rfl

/-- Posterior distribution $\rho^1(\cdot \mid p^1, q, f^c_{p^1})$ on $[-1, 1]$ in Example 3. -/
def ex3Post1 : Measure ℝ := uniformLineIccMeasure (-1) 1

theorem ex3Post1_def : ex3Post1 = uniformLineIccMeasure (-1) 1 := by rfl

/-- `ex3Post1` is a probability measure. -/
theorem isProbabilityMeasure_ex3Post1 : IsProbabilityMeasure ex3Post1 :=
  isProbabilityMeasure_uniformLineIccMeasure (by norm_num : (-1 : ℝ) < 1)

instance instIsProbabilityMeasureEx3Post1 : IsProbabilityMeasure ex3Post1 :=
  isProbabilityMeasure_ex3Post1

/-- Posterior distribution $\rho^2(\cdot \mid p^2, q, f^0_{p^2})$ on $[-1/2, 1/2]$ in Example 3.
-/
def ex3Post2Zero : Measure ℝ := uniformLineIccMeasure (-1 / 2) (1 / 2)

theorem ex3Post2Zero_def : ex3Post2Zero = uniformLineIccMeasure (-1 / 2) (1 / 2) := by rfl

/-- `ex3Post2Zero` is a probability measure. -/
theorem isProbabilityMeasure_ex3Post2Zero : IsProbabilityMeasure ex3Post2Zero :=
  isProbabilityMeasure_uniformLineIccMeasure (by norm_num : (-1 / 2 : ℝ) < 1 / 2)

instance instIsProbabilityMeasureEx3Post2Zero : IsProbabilityMeasure ex3Post2Zero :=
  isProbabilityMeasure_ex3Post2Zero

/-- General posterior $\rho^2(\cdot \mid p^2, q, f^c_{p^2})$ indexed by $c \in [-1, 1]$. -/
def ex3Post2 (c : ℝ) : Measure ℝ :=
  if c ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) then ex3Post2Zero else Measure.dirac c

theorem ex3Post2_def (c : ℝ) :
    ex3Post2 c =
      if c ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) then ex3Post2Zero else Measure.dirac c := by rfl

/-- `ex3Post2 c` is a probability measure for every `c : ℝ`. -/
theorem isProbabilityMeasure_ex3Post2 (c : ℝ) : IsProbabilityMeasure (ex3Post2 c) := by
  rw [ex3Post2_def]; split_ifs
  · exact isProbabilityMeasure_ex3Post2Zero
  · infer_instance

instance instIsProbabilityMeasureEx3Post2 (c : ℝ) : IsProbabilityMeasure (ex3Post2 c) :=
  isProbabilityMeasure_ex3Post2 c

private theorem realThresholdSepFin_ne_iff {c c' x : ℝ} (hle : c ≤ c') :
    realThresholdSepFin c' x ≠ realThresholdSepFin c x ↔ c ≤ x ∧ x < c' := by
  rw [realThresholdSepFin_apply, realThresholdSepFin_apply]
  by_cases h1 : c' ≤ x <;> by_cases h2 : c ≤ x
  · simp [h1, h2, not_lt.mpr h1]
  · exact absurd (hle.trans h1) h2
  · simp [h1, h2, lt_of_not_ge h1]
  · simp [h1, h2]

/-- Disagreement probability between two ordered thresholds `c ≤ c'` under
`uniformLineIccMeasure a b`. -/
theorem uniformLineIccMeasure_real_threshold_diff {a b c c' : ℝ}
    (hab : a < b) (hle : c ≤ c') :
    (uniformLineIccMeasure a b).real
        {x : ℝ | realThresholdSepFin c' x ≠ realThresholdSepFin c x} =
      max 0 (min b c' - max a c) / (b - a) := by
  rcases le_or_gt (min b c') (max a c) with hle_m | hlt_m
  · rw [max_eq_left (sub_nonpos.mpr hle_m), zero_div]
    apply uniformLineIccMeasure_real_eq_zero_of_disjoint_Ioo
    rw [Set.disjoint_left]
    intro x hx hxI
    rw [Set.mem_ofPred_eq, realThresholdSepFin_ne_iff hle] at hx
    have hlo : max a c ≤ x := max_le hxI.1.le hx.1
    have hhi : x < min b c' := lt_min hxI.2 hx.2
    linarith
  · rw [max_eq_right (sub_nonneg.mpr hlt_m.le)]
    apply uniformLineIccMeasure_real_eq_of_Ioo_subset_Icc hab hlt_m.le
    · intro x ⟨hx1, hx2⟩
      exact ⟨(realThresholdSepFin_ne_iff hle).mpr
        ⟨((le_max_right a c).trans_lt hx1).le, hx2.trans_le (min_le_right b c')⟩,
        ((le_max_left a c).trans_lt hx1).le, (hx2.trans_le (min_le_left b c')).le⟩
    · rintro x ⟨hx, hxa, hxb⟩
      rw [Set.mem_ofPred_eq, realThresholdSepFin_ne_iff hle] at hx
      exact ⟨max_le hxa hx.1, le_min hxb hx.2.le⟩

/-- Exact target disagreement risk $|c - c'| / 2$ under `ex3TargetMeas`. -/
theorem ex3_target_risk_eq {c c' : ℝ}
    (hc : c ∈ Set.Icc (-1 : ℝ) 1) (hc' : c' ∈ Set.Icc (-1 : ℝ) 1) :
    measureTargetRisk ex3TargetMeas (realThresholdSepFin c) (realThresholdSepFin c') =
      |c - c'| / 2 := by
  wlog hle : c ≤ c' generalizing c c'
  · push Not at hle; rw [measureTargetRisk_comm, this hc' hc hle.le, abs_sub_comm]
  rw [measureTargetRisk_def, ex3TargetMeas_def,
    uniformLineIccMeasure_real_threshold_diff (by norm_num) hle,
    max_eq_right hc.1, min_eq_right hc'.2, max_eq_right (sub_nonneg.mpr hle),
    abs_of_nonpos (sub_nonpos.mpr hle)]
  ring

/-- Under `ex3Source1Meas`, every pair of thresholds in `[-1, 1]` has zero disagreement risk. -/
theorem ex3_source1_targetRisk_eq_zero {c c' : ℝ}
    (hc : c ∈ Set.Icc (-1 : ℝ) 1) (hc' : c' ∈ Set.Icc (-1 : ℝ) 1) :
    measureTargetRisk ex3Source1Meas (realThresholdSepFin c) (realThresholdSepFin c') = 0 := by
  wlog hle : c ≤ c' generalizing c c'
  · push Not at hle; rw [measureTargetRisk_comm, this hc' hc hle.le]
  let _ := isProbabilityMeasure_uniformLineIccMeasure (by norm_num : (-2 : ℝ) < -1)
  let _ := isProbabilityMeasure_uniformLineIccMeasure (by norm_num : (1 : ℝ) < 2)
  rw [ex3Source1Meas_def, measureTargetRisk_half_add_half, measureTargetRisk_def,
    measureTargetRisk_def, uniformLineIccMeasure_real_threshold_diff (by norm_num) hle,
    uniformLineIccMeasure_real_threshold_diff (by norm_num) hle,
    max_eq_left (by linarith [min_le_left (-1 : ℝ) c', le_max_right (-2 : ℝ) c, hc.1]),
    max_eq_left (by linarith [min_le_right (2 : ℝ) c', le_max_left (1 : ℝ) c, hc'.2])]
  ring

/-- Under `ex3Source2Meas`, every pair of thresholds in `[-1/2, 1/2]` has zero disagreement risk.
-/
theorem ex3_source2_targetRisk_eq_zero {c c' : ℝ}
    (hc : c ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) (hc' : c' ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    measureTargetRisk ex3Source2Meas (realThresholdSepFin c) (realThresholdSepFin c') = 0 := by
  wlog hle : c ≤ c' generalizing c c'
  · push Not at hle; rw [measureTargetRisk_comm, this hc' hc hle.le]
  let _ := isProbabilityMeasure_uniformLineIccMeasure (by norm_num : (-2 : ℝ) < -1 / 2)
  let _ := isProbabilityMeasure_uniformLineIccMeasure (by norm_num : (1 / 2 : ℝ) < 2)
  rw [ex3Source2Meas_def, measureTargetRisk_half_add_half, measureTargetRisk_def,
    measureTargetRisk_def, uniformLineIccMeasure_real_threshold_diff (by norm_num) hle,
    uniformLineIccMeasure_real_threshold_diff (by norm_num) hle,
    max_eq_left (by linarith [min_le_left (-1 / 2 : ℝ) c', le_max_right (-2 : ℝ) c, hc.1]),
    max_eq_left (by linarith [min_le_right (2 : ℝ) c', le_max_left (1 / 2 : ℝ) c, hc'.2])]
  ring

/-- Under `ex3Source2Meas`, any threshold $c \in [-1, 1] \setminus [-1/2, 1/2]$ has strictly
positive disagreement risk against any $c_0 \in [-1/2, 1/2]$. -/
theorem ex3_source2_targetRisk_pos_of_notMem {c₀ c : ℝ}
    (hc₀ : c₀ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2))
    (hc : c ∈ Set.Icc (-1 : ℝ) 1) (hnot : c ∉ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    0 < measureTargetRisk ex3Source2Meas (realThresholdSepFin c₀) (realThresholdSepFin c) := by
  let _ := isProbabilityMeasure_uniformLineIccMeasure (by norm_num : (-2 : ℝ) < -1 / 2)
  let _ := isProbabilityMeasure_uniformLineIccMeasure (by norm_num : (1 / 2 : ℝ) < 2)
  rw [ex3Source2Meas_def, measureTargetRisk_half_add_half]
  simp only [Set.mem_Icc, not_and_or, not_le] at hnot
  rcases hnot with hlo | hhi
  · have hpos : (0 : ℝ) < measureTargetRisk (uniformLineIccMeasure (-2) (-1 / 2))
        (realThresholdSepFin c₀) (realThresholdSepFin c) := by
      rw [measureTargetRisk_comm, measureTargetRisk_def,
        uniformLineIccMeasure_real_threshold_diff (by norm_num) (by linarith [hc₀.1]),
        max_eq_right (by linarith [hc.1] : (-2 : ℝ) ≤ c), min_eq_left hc₀.1,
        max_eq_right (by linarith : (0 : ℝ) ≤ -1 / 2 - c)]
      exact div_pos (by linarith) (by norm_num)
    linarith [measureTargetRisk_nonneg (uniformLineIccMeasure (1 / 2) 2)
      (realThresholdSepFin c₀) (realThresholdSepFin c)]
  · have hpos : (0 : ℝ) < measureTargetRisk (uniformLineIccMeasure (1 / 2) 2)
        (realThresholdSepFin c₀) (realThresholdSepFin c) := by
      rw [measureTargetRisk_def,
        uniformLineIccMeasure_real_threshold_diff (by norm_num) (by linarith [hc₀.2]),
        max_eq_left hc₀.2, min_eq_right (by linarith [hc.2] : c ≤ 2),
        max_eq_right (by linarith : (0 : ℝ) ≤ c - 1 / 2)]
      exact div_pos (by linarith) (by norm_num)
    linarith [measureTargetRisk_nonneg (uniformLineIccMeasure (-2) (-1 / 2))
      (realThresholdSepFin c₀) (realThresholdSepFin c)]

private theorem uniformLineIccMeasure_real_threshold {a b x : ℝ} (hab : a < b)
    (hx : x ∈ Set.Icc a b) :
    (uniformLineIccMeasure a b).real {c : ℝ | realThresholdSepFin c x = 0} =
        (b - x) / (b - a) ∧
      (uniformLineIccMeasure a b).real {c : ℝ | realThresholdSepFin c x = 1} =
        (x - a) / (b - a) := by
  refine ⟨uniformLineIccMeasure_real_eq_of_Ioo_subset_Icc hab hx.2
    (fun c ⟨hcx, hcb⟩ ↦ ⟨(realThresholdSepFin_eq_zero_iff c x).mpr hcx,
      hx.1.trans hcx.le, hcb.le⟩)
    (fun c ⟨hc, _, hcb⟩ ↦ ⟨((realThresholdSepFin_eq_zero_iff c x).mp hc).le, hcb⟩),
    uniformLineIccMeasure_real_eq_of_Ioo_subset_Icc hab hx.1
      (fun c ⟨hac, hcx⟩ ↦ ⟨(realThresholdSepFin_eq_one_iff c x).mpr hcx.le,
        hac.le, hcx.le.trans hx.2⟩)
      (fun c ⟨hc, hac, _⟩ ↦ ⟨hac, (realThresholdSepFin_eq_one_iff c x).mp hc⟩)⟩

/-- Aggregated classifier $(\rho^1)^{\mathrm{A}}(\cdot \mid x)$ in Example 3 gives
$(1 - x)/2$ on `0` and $(1 + x)/2$ on `1` for $x \in (-1, 1)$. -/
theorem ex3_aggregate_pi1 {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    (aggregateClassifierMeas ex3Post1 realThresholdSepFin
        measurableSet_realThresholdSepFin x 0).toReal = (1 - x) / 2 ∧
      (aggregateClassifierMeas ex3Post1 realThresholdSepFin
        measurableSet_realThresholdSepFin x 1).toReal = (1 + x) / 2 := by
  have h := uniformLineIccMeasure_real_threshold (by norm_num : (-1 : ℝ) < 1) ⟨hx.1.le, hx.2.le⟩
  rw [aggregateClassifierMeas_toReal, aggregateClassifierMeas_toReal, ex3Post1_def]
  exact ⟨by rw [h.1]; ring, by rw [h.2]; ring⟩

/-- Aggregated classifier $(\rho^2)^{\mathrm{A}}(\cdot \mid x; p^2, q, f^0_{p^2})$ in Example 3 on
$(-1/2, 1/2)$ gives $1/2 - x$ on `0` and $1/2 + x$ on `1`. -/
theorem ex3_aggregate_pi2_mid {x : ℝ} (hx : x ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :
    (aggregateClassifierMeas ex3Post2Zero realThresholdSepFin
        measurableSet_realThresholdSepFin x 0).toReal = 1 / 2 - x ∧
      (aggregateClassifierMeas ex3Post2Zero realThresholdSepFin
        measurableSet_realThresholdSepFin x 1).toReal = 1 / 2 + x := by
  have h := uniformLineIccMeasure_real_threshold (by norm_num : (-1 / 2 : ℝ) < 1 / 2)
    ⟨hx.1.le, hx.2.le⟩
  rw [aggregateClassifierMeas_toReal, aggregateClassifierMeas_toReal, ex3Post2Zero_def]
  exact ⟨by rw [h.1]; ring, by rw [h.2]; ring⟩

/-- Aggregated classifier $(\rho^2)^{\mathrm{A}}(\cdot \mid x; p^2, q, f^0_{p^2})$ in Example 3 is
deterministic on label `0` for $x \in (-1, -1/2)$. -/
theorem ex3_aggregate_pi2_left {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) (-1 / 2)) :
    (aggregateClassifierMeas ex3Post2Zero realThresholdSepFin
        measurableSet_realThresholdSepFin x 0).toReal = 1 ∧
      (aggregateClassifierMeas ex3Post2Zero realThresholdSepFin
        measurableSet_realThresholdSepFin x 1).toReal = 0 := by
  have h1 : (aggregateClassifierMeas ex3Post2Zero realThresholdSepFin
      measurableSet_realThresholdSepFin x 1).toReal = 0 := by
    rw [aggregateClassifierMeas_toReal, ex3Post2Zero_def, Measure.real,
      uniformLineIccMeasure_eq_zero_of_disjoint (Set.disjoint_left.mpr fun c hc hcI ↦ by
        rw [Set.mem_ofPred_eq, realThresholdSepFin_eq_one_iff] at hc; linarith [hcI.1, hx.2]),
      ENNReal.toReal_zero]
  have hsum := sum_pmf_toReal (aggregateClassifierMeas ex3Post2Zero realThresholdSepFin
    measurableSet_realThresholdSepFin x)
  rw [Fin.sum_univ_two, h1, add_zero] at hsum
  exact ⟨hsum, h1⟩

/-- Aggregated classifier $(\rho^2)^{\mathrm{A}}(\cdot \mid x; p^2, q, f^0_{p^2})$ in Example 3 is
deterministic on label `1` for $x \in (1/2, 1)$. -/
theorem ex3_aggregate_pi2_right {x : ℝ} (hx : x ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    (aggregateClassifierMeas ex3Post2Zero realThresholdSepFin
        measurableSet_realThresholdSepFin x 0).toReal = 0 ∧
      (aggregateClassifierMeas ex3Post2Zero realThresholdSepFin
        measurableSet_realThresholdSepFin x 1).toReal = 1 := by
  have h0 : (aggregateClassifierMeas ex3Post2Zero realThresholdSepFin
      measurableSet_realThresholdSepFin x 0).toReal = 0 := by
    rw [aggregateClassifierMeas_toReal, ex3Post2Zero_def, Measure.real,
      uniformLineIccMeasure_eq_zero_of_disjoint (Set.disjoint_left.mpr fun c hc hcI ↦ by
        rw [Set.mem_ofPred_eq, realThresholdSepFin_eq_zero_iff] at hc; linarith [hcI.2, hx.1]),
      ENNReal.toReal_zero]
  have hsum := sum_pmf_toReal (aggregateClassifierMeas ex3Post2Zero realThresholdSepFin
    measurableSet_realThresholdSepFin x)
  rw [Fin.sum_univ_two, h0, zero_add] at hsum
  exact ⟨h0, hsum⟩

private theorem integral_neg_one_one_comp_half (f : ℝ → ℝ) :
    (1 / 2 : ℝ) * (∫ x in (-1 : ℝ)..1, f ((1 - x) / 2)) = ∫ u in (0 : ℝ)..1, f u := by
  have heq : (fun x : ℝ ↦ f ((1 - x) / 2)) = fun x : ℝ ↦ f (1 / 2 - x / 2) := by
    ext x; congr 1; ring
  rw [heq, one_div, intervalIntegral.inv_mul_integral_comp_sub_div]; congr 1 <;> norm_num

private theorem ex3_target_three_piece_integral {g h : ℝ → ℝ} {c₁ c₃ : ℝ} (hh : Continuous h)
    (h1 : ∀ x ∈ Set.Ioo (-1 : ℝ) (-1 / 2), g x = c₁)
    (h2 : ∀ x ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2), g x = h (1 / 2 - x))
    (h3 : ∀ x ∈ Set.Ioo (1 / 2 : ℝ) 1, g x = c₃) :
    ∫ x, g x ∂ex3TargetMeas = (c₁ + c₃) / 4 + (1 / 2) * ∫ u in (0 : ℝ)..1, h u := by
  rw [ex3TargetMeas_def, integral_uniformLineIccMeasure (by norm_num : (-1 : ℝ) < 1)]
  have hi1 := intervalIntegrable_of_eq_const_Ioo (by norm_num : (-1 : ℝ) ≤ -1 / 2) h1
  have hi2 := intervalIntegrable_of_eq_Ioo (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)
    ((hh.comp (by fun_prop)).intervalIntegrable (-1 / 2) (1 / 2)) h2
  have hi3 := intervalIntegrable_of_eq_const_Ioo (by norm_num : (1 / 2 : ℝ) ≤ 1) h3
  have hm : (∫ x in (-1 / 2 : ℝ)..(1 / 2), h (1 / 2 - x)) = ∫ u in (0 : ℝ)..1, h u := by
    have ht := intervalIntegral.mul_integral_comp_sub_mul (f := h)
      (a := -1 / 2) (b := 1 / 2) (1 : ℝ) (1 / 2)
    simp only [one_mul] at ht; rw [ht]; congr 1 <;> norm_num
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3,
    ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
    integral_congr_Ioo (by norm_num) h1, intervalIntegral.integral_const,
    integral_congr_Ioo (by norm_num) h2, hm,
    integral_congr_Ioo (by norm_num) h3, intervalIntegral.integral_const]
  ring

/-- Optimal sample-wise risk $e^{1*}(p^1, q, f^0_{p^1}) = 1/4$ (`0.25`) in Example 3. -/
theorem ex3_optimalSampleWiseRisk_pi1 :
    measureOptimalSampleWiseRisk ex3Post1 realThresholdSepFin
      measurableSet_realThresholdSepFin ex3TargetMeas = 1 / 4 := by
  rw [measureOptimalSampleWiseRisk_def, ex3TargetMeas_def,
    integral_uniformLineIccMeasure (by norm_num : (-1 : ℝ) < 1)]
  have hcongr : (∫ x in (-1 : ℝ)..1, Finset.univ.sup' Finset.univ_nonempty
      (fun y ↦ (aggregateClassifierMeas ex3Post1 realThresholdSepFin
        measurableSet_realThresholdSepFin x y).toReal)) =
      ∫ x in (-1 : ℝ)..1, maxBinaryProb ((1 - x) / 2) :=
    integral_congr_Ioo (by norm_num) fun x hx ↦ by
      have hagg := ex3_aggregate_pi1 hx
      rw [sup'_fin2_eq_max, hagg.1, hagg.2, maxBinaryProb_apply]; congr 1; ring
  rw [hcongr, show ((1 : ℝ) - (-1))⁻¹ = 1 / 2 by norm_num,
    integral_neg_one_one_comp_half maxBinaryProb, integral_maxBinaryProb_unit]
  norm_num

/-- Optimal sample-wise risk $e^{2*}(p^2, q, f^0_{p^2}) = 1/8$ (`0.125`) in Example 3. -/
theorem ex3_optimalSampleWiseRisk_pi2 :
    measureOptimalSampleWiseRisk ex3Post2Zero realThresholdSepFin
      measurableSet_realThresholdSepFin ex3TargetMeas = 1 / 8 := by
  rw [measureOptimalSampleWiseRisk_def, ex3_target_three_piece_integral continuous_maxBinaryProb
    (fun x hx ↦ by
      have hagg := ex3_aggregate_pi2_left hx
      rw [sup'_fin2_eq_max, hagg.1, hagg.2])
    (fun x hx ↦ by
      have hagg := ex3_aggregate_pi2_mid hx
      rw [sup'_fin2_eq_max, hagg.1, hagg.2, maxBinaryProb_apply]; congr 1; ring)
    (fun x hx ↦ by
      have hagg := ex3_aggregate_pi2_right hx
      rw [sup'_fin2_eq_max, hagg.1, hagg.2]),
    integral_maxBinaryProb_unit]
  norm_num

/-- PTLU $U^1(p^1, q, f^0_{p^1}) = \frac{1}{2 \ln 2}$ (bits) in Example 3. -/
theorem ex3_ptlu_pi1_bits :
    ptluMeas ex3Post1 realThresholdSepFin measurableSet_realThresholdSepFin ex3TargetMeas =
      1 / (2 * Real.log 2) := by
  rw [ptluMeas_def, ex3TargetMeas_def,
    integral_uniformLineIccMeasure (by norm_num : (-1 : ℝ) < 1)]
  have hcongr : (∫ x in (-1 : ℝ)..1, shannonEntropyBits
      (aggregateClassifierMeas ex3Post1 realThresholdSepFin
        measurableSet_realThresholdSepFin x)) =
      ∫ x in (-1 : ℝ)..1, binEntropyBits ((1 - x) / 2) :=
    integral_congr_Ioo (by norm_num) fun x hx ↦ by
      have hagg := ex3_aggregate_pi1 hx
      exact shannonEntropyBits_fin2_eq_binEntropyBits hagg.1 (by rw [hagg.2]; ring)
  rw [hcongr, show ((1 : ℝ) - (-1))⁻¹ = 1 / 2 by norm_num,
    integral_neg_one_one_comp_half binEntropyBits, integral_binEntropyBits_unit]

/-- PTLU $U^1(p^1, q, f^0_{p^1}) = 1/2$ (in nats) in Example 3. -/
theorem ex3_ptlu_pi1_nats :
    ptluMeas ex3Post1 realThresholdSepFin measurableSet_realThresholdSepFin ex3TargetMeas *
      Real.log 2 = 1 / 2 := by
  rw [ex3_ptlu_pi1_bits]; have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'; field_simp

/-- PTLU $U^2(p^2, q, f^0_{p^2}) = \frac{1}{4 \ln 2}$ (bits) in Example 3. -/
theorem ex3_ptlu_pi2_bits :
    ptluMeas ex3Post2Zero realThresholdSepFin measurableSet_realThresholdSepFin ex3TargetMeas =
      1 / (4 * Real.log 2) := by
  rw [ptluMeas_def, ex3_target_three_piece_integral continuous_binEntropyBits
    (fun x hx ↦ shannonEntropyBits_fin2_eq_zero_of_det (Or.inl (ex3_aggregate_pi2_left hx)))
    (fun x hx ↦ by
      have hagg := ex3_aggregate_pi2_mid hx
      exact shannonEntropyBits_fin2_eq_binEntropyBits hagg.1 (by rw [hagg.2]; ring))
    (fun x hx ↦ shannonEntropyBits_fin2_eq_zero_of_det (Or.inr (ex3_aggregate_pi2_right hx))),
    integral_binEntropyBits_unit]
  ring

/-- PTLU $U^2(p^2, q, f^0_{p^2}) = 1/4$ (in nats) in Example 3. -/
theorem ex3_ptlu_pi2_nats :
    ptluMeas ex3Post2Zero realThresholdSepFin measurableSet_realThresholdSepFin ex3TargetMeas *
      Real.log 2 = 1 / 4 := by
  rw [ex3_ptlu_pi2_bits]; have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'; field_simp

/-- Strict PTLU ordering $U^2 < U^1$ in Example 3. -/
theorem ex3_ptlu_pi2_lt_pi1 :
    ptluMeas ex3Post2Zero realThresholdSepFin measurableSet_realThresholdSepFin ex3TargetMeas <
      ptluMeas ex3Post1 realThresholdSepFin measurableSet_realThresholdSepFin ex3TargetMeas := by
  rw [ex3_ptlu_pi2_bits, ex3_ptlu_pi1_bits]
  have hpos : 0 < (Real.log 2)⁻¹ := inv_pos.mpr (Real.log_pos one_lt_two)
  have h1 : 1 / (4 * Real.log 2) = (1 / 4) * (Real.log 2)⁻¹ := by ring
  have h2 : 1 / (2 * Real.log 2) = (1 / 2) * (Real.log 2)⁻¹ := by ring
  linarith

/-- Optimal overall target domain risk $R^{1*}_\infty = 1/4$ in Example 3. -/
theorem ex3_optimalOverallRisk_pi1 :
    (∫ _c, measureOptimalSampleWiseRisk ex3Post1 realThresholdSepFin
      measurableSet_realThresholdSepFin ex3TargetMeas ∂ex3Post1) = 1 / 4 := by
  rw [ex3_optimalSampleWiseRisk_pi1, MeasureTheory.integral_const, smul_eq_mul, probReal_univ,
    one_mul]

/-- Optimal overall target domain risk $R^{2*}_\infty = 1/16$ (`0.0625`) in Example 3. -/
theorem ex3_optimalOverallRisk_pi2 :
    (∫ c, measureOptimalSampleWiseRisk (ex3Post2 c) realThresholdSepFin
      measurableSet_realThresholdSepFin ex3TargetMeas ∂ex3Post1) = 1 / 16 := by
  rw [ex3Post1_def, integral_uniformLineIccMeasure (by norm_num : (-1 : ℝ) < 1)]
  let r : ℝ → ℝ := fun c ↦ measureOptimalSampleWiseRisk (ex3Post2 c) realThresholdSepFin
    measurableSet_realThresholdSepFin ex3TargetMeas
  have hr_mid : ∀ c ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2), r c = 1 / 8 := fun c hc ↦ by
    have hcI : c ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := ⟨hc.1.le, hc.2.le⟩
    dsimp [r]; rw [measureOptimalSampleWiseRisk_def]
    have hagg : ∀ x y, (aggregateClassifierMeas (ex3Post2 c) realThresholdSepFin
        measurableSet_realThresholdSepFin x y).toReal =
        (aggregateClassifierMeas ex3Post2Zero realThresholdSepFin
          measurableSet_realThresholdSepFin x y).toReal := fun x y ↦ by
      rw [aggregateClassifierMeas_toReal, aggregateClassifierMeas_toReal, Measure.real,
        Measure.real, ex3Post2_def, ite_eq_left hcI]
    simp_rw [hagg]; rw [← measureOptimalSampleWiseRisk_def]; exact ex3_optimalSampleWiseRisk_pi2
  have hr_det : ∀ c, c ∉ Set.Icc (-1 / 2 : ℝ) (1 / 2) → r c = 0 := fun c hc ↦ by
    dsimp [r]; rw [measureOptimalSampleWiseRisk_def]
    have hagg : ∀ x : ℝ, Finset.univ.sup' Finset.univ_nonempty
        (fun y ↦ (aggregateClassifierMeas (ex3Post2 c) realThresholdSepFin
          measurableSet_realThresholdSepFin x y).toReal) = 1 := fun x ↦ by
      rw [sup'_fin2_eq_max, aggregateClassifierMeas_toReal, aggregateClassifierMeas_toReal,
        Measure.real, Measure.real, ex3Post2_def, ite_eq_right hc,
        Measure.dirac_apply' _ (measurableSet_realThresholdSepFin x 0),
        Measure.dirac_apply' _ (measurableSet_realThresholdSepFin x 1)]
      rcases lt_or_ge x c with hlt | hle
      · rw [Set.indicator_of_mem ((realThresholdSepFin_eq_zero_iff c x).mpr hlt),
          Set.indicator_of_notMem (by
            rw [Set.mem_ofPred_eq, realThresholdSepFin_eq_one_iff]; exact not_le.mpr hlt)]; simp
      · rw [Set.indicator_of_notMem (by
            rw [Set.mem_ofPred_eq, realThresholdSepFin_eq_zero_iff]; exact not_lt.mpr hle),
          Set.indicator_of_mem ((realThresholdSepFin_eq_one_iff c x).mpr hle)]; simp
    simp_rw [hagg]
    rw [MeasureTheory.integral_const, smul_eq_mul, probReal_univ, mul_one, sub_self]
  have hr1 : ∀ c ∈ Set.Ioo (-1 : ℝ) (-1 / 2), r c = 0 :=
    fun c hc ↦ hr_det c fun h ↦ by linarith [h.1, hc.2]
  have hr3 : ∀ c ∈ Set.Ioo (1 / 2 : ℝ) 1, r c = 0 :=
    fun c hc ↦ hr_det c fun h ↦ by linarith [h.2, hc.1]
  have hi1 := intervalIntegrable_of_eq_const_Ioo (by norm_num : (-1 : ℝ) ≤ -1 / 2) hr1
  have hi2 := intervalIntegrable_of_eq_const_Ioo (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2) hr_mid
  have hi3 := intervalIntegrable_of_eq_const_Ioo (by norm_num : (1 / 2 : ℝ) ≤ 1) hr3
  change ((1 : ℝ) - (-1))⁻¹ * (∫ c in (-1 : ℝ)..1, r c) = 1 / 16
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3,
    ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
    integral_eq_zero_of_Ioo (by norm_num) hr1, integral_congr_Ioo (by norm_num) hr_mid,
    intervalIntegral.integral_const, integral_eq_zero_of_Ioo (by norm_num) hr3]
  norm_num

/-- Expected target domain risk $\frac{1}{2}\int_{-1}^1 (|c|/2)\,dc = 1/4$ under $\rho^1$. -/
theorem ex3_expected_posterior_risk_pi1 :
    (∫ c, measureTargetRisk ex3TargetMeas (realThresholdSepFin 0) (realThresholdSepFin c)
      ∂ex3Post1) = 1 / 4 := by
  rw [ex3Post1_def, integral_uniformLineIccMeasure (by norm_num : (-1 : ℝ) < 1),
    integral_congr_Ioo (by norm_num) fun c hc ↦ by
      rw [ex3_target_risk_eq ⟨by norm_num, by norm_num⟩ ⟨hc.1.le, hc.2.le⟩, zero_sub, abs_neg],
    integral_abs_div_two_symm (by norm_num)]
  norm_num

/-- Expected target domain risk $\int_{-1/2}^{1/2} (|c|/2)\,dc = 1/8$ under $\rho^2$. -/
theorem ex3_expected_posterior_risk_pi2 :
    (∫ c, measureTargetRisk ex3TargetMeas (realThresholdSepFin 0) (realThresholdSepFin c)
      ∂ex3Post2Zero) = 1 / 8 := by
  rw [ex3Post2Zero_def, integral_uniformLineIccMeasure (by norm_num : (-1 / 2 : ℝ) < 1 / 2),
    integral_congr_Ioo (by norm_num) fun c hc ↦ by
      rw [ex3_target_risk_eq ⟨by norm_num, by norm_num⟩ ⟨by linarith [hc.1], by linarith [hc.2]⟩,
        zero_sub, abs_neg],
    show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, integral_abs_div_two_symm (by norm_num)]
  norm_num

/-! ### Section 3: Example 3 — $f$-Divergences, Wasserstein-1, Discrepancies, and Transfer
Exponent -/

/-- Infinite Csiszár $f$-divergence between `ex3Source1Meas` and `ex3TargetMeas`. -/
theorem ex3_fDiv_pi1 (φ : ℝ → ℝ) :
    InformationTheory.fDiv φ ex3Source1Meas ex3TargetMeas = ⊤ := by
  refine fDiv_eq_top_of_pos_measure_zero φ (s := Set.Ioo (1 : ℝ) 2) ?_ ?_
  · rw [ex3Source1Meas_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      uniformLineIccMeasure_eq_zero_of_disjoint
        (Set.disjoint_left.mpr fun x hx1 hx2 ↦ by linarith [hx1.1, hx2.2]),
      uniformLineIccMeasure_apply, Set.inter_eq_left.mpr Set.Ioo_subset_Icc_self, Real.volume_Ioo]
    norm_num
  · rw [ex3TargetMeas_def]
    exact uniformLineIccMeasure_eq_zero_of_disjoint
      (Set.disjoint_left.mpr fun x hx1 hx2 ↦ by linarith [hx1.1, hx2.2])

/-- Infinite Csiszár $f$-divergence between `ex3Source2Meas` and `ex3TargetMeas`. -/
theorem ex3_fDiv_pi2 (φ : ℝ → ℝ) :
    InformationTheory.fDiv φ ex3Source2Meas ex3TargetMeas = ⊤ := by
  refine fDiv_eq_top_of_pos_measure_zero φ (s := Set.Ioo (1 : ℝ) 2) ?_ ?_
  · have hsub : Set.Ioo (1 : ℝ) 2 ⊆ Set.Icc (1 / 2 : ℝ) 2 :=
      fun x hx ↦ ⟨by linarith [hx.1], hx.2.le⟩
    rw [ex3Source2Meas_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      uniformLineIccMeasure_eq_zero_of_disjoint
        (Set.disjoint_left.mpr fun x hx1 hx2 ↦ by linarith [hx1.1, hx2.2]),
      uniformLineIccMeasure_apply, Set.inter_eq_left.mpr hsub, Real.volume_Ioo]
    norm_num
  · rw [ex3TargetMeas_def]
    exact uniformLineIccMeasure_eq_zero_of_disjoint
      (Set.disjoint_left.mpr fun x hx1 hx2 ↦ by linarith [hx1.1, hx2.2])

/-- Exact $1$-Wasserstein distance $W_1(p^1, q) = 1$ in Example 3. -/
theorem ex3_wasserstein1_pi1 :
    TauCeti.wassersteinEDist 1 ex3Source1Meas ex3TargetMeas = ENNReal.ofReal 1 := by
  apply le_antisymm
  · let T₁ : ℝ → ℝ := fun x ↦ if x ≤ 0 then x + 1 else x - 1
    have hT₁m : Measurable T₁ :=
      Measurable.ite measurableSet_Iic (measurable_id.add_const 1) (measurable_id.sub_const 1)
    have hmap1 : (uniformLineIccMeasure (-2) (-1)).map T₁ = uniformLineIccMeasure (-1) 0 := by
      have h := uniformLineIccMeasure_map_affine (a := -2) (b := -1) (α := 1) (β := 1)
        zero_lt_one hT₁m fun x hx ↦ by
          dsimp [T₁]; rw [ite_eq_left (by linarith [hx.2])]; ring
      rwa [show (1 : ℝ) * (-2) + 1 = -1 by norm_num,
        show (1 : ℝ) * (-1) + 1 = 0 by norm_num] at h
    have hmap2 : (uniformLineIccMeasure 1 2).map T₁ = uniformLineIccMeasure 0 1 := by
      have h := uniformLineIccMeasure_map_affine (a := 1) (b := 2) (α := 1) (β := -1)
        zero_lt_one hT₁m fun x hx ↦ by
          dsimp [T₁]; rw [ite_eq_right (by linarith [hx.1])]; ring
      rwa [show (1 : ℝ) * 1 + (-1) = 0 by norm_num,
        show (1 : ℝ) * 2 + (-1) = 1 by norm_num] at h
    have hpush : ex3Source1Meas.map T₁ = ex3TargetMeas := by
      rw [ex3Source1Meas_def, Measure.map_add _ _ hT₁m,
        Measure.map_smul _ hT₁m.aemeasurable, Measure.map_smul _ hT₁m.aemeasurable,
        hmap1, hmap2, ← uniformLineIccMeasure_neg_one_one_split, ex3TargetMeas_def]
    have hconst : (fun x : ℝ ↦ edist x (T₁ x)) = fun _ ↦ (1 : ℝ≥0∞) := by
      ext x; rw [edist_dist, Real.dist_eq]; dsimp [T₁]; split_ifs
      · rw [show x - (x + 1) = -1 by ring, abs_neg, abs_one, ENNReal.ofReal_one]
      · rw [show x - (x - 1) = 1 by ring, abs_one, ENNReal.ofReal_one]
    rw [← hpush]
    refine (TauCeti.wassersteinEDist_map_le measurable_edist hT₁m.aemeasurable 1).trans_eq ?_
    rw [hconst, eLpNorm_const _ one_ne_zero (IsProbabilityMeasure.ne_zero _)]; simp
  · have htri := TauCeti.wassersteinEDist_triangle_dirac measurable_edist le_rfl
      ex3Source1Meas ex3TargetMeas (0 : ℝ)
    have hs : TauCeti.wassersteinEDist 1 ex3Source1Meas (Measure.dirac 0) =
        ENNReal.ofReal (3 / 2) := by
      rw [TauCeti.wassersteinEDist_dirac_right measurable_edist 1 ex3Source1Meas 0,
        ex3Source1Meas_def]
      exact lintegral_edist_half_add_half (by norm_num) (by norm_num) measurable_const
        (by fun_prop : Continuous fun x : ℝ ↦ -x)
        (fun x hx ↦ by rw [sub_zero, abs_of_nonpos (by linarith [hx.2])])
        (fun x hx ↦ by linarith [hx.2])
        (by fun_prop : Continuous fun x : ℝ ↦ x)
        (fun x hx ↦ by rw [sub_zero, abs_of_nonneg (by linarith [hx.1])])
        (fun x hx ↦ by linarith [hx.1])
        (by rw [intervalIntegral.integral_neg, integral_id]; norm_num)
        (by rw [integral_id]; norm_num)
    have ht : TauCeti.wassersteinEDist 1 ex3TargetMeas (Measure.dirac 0) =
        ENNReal.ofReal (1 / 2) := by
      have hm : AEStronglyMeasurable (fun x : ℝ ↦ edist x 0) ex3TargetMeas :=
        (measurable_edist.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      rw [TauCeti.wassersteinEDist_dirac_right measurable_edist 1 ex3TargetMeas 0,
        eLpNorm_one_eq_lintegral_eNorm hm]
      simp_rw [eNorm_eq_self]
      rw [ex3TargetMeas_def, lintegral_edist_uniformLineIccMeasure_eq (by norm_num) continuous_abs
        (fun x _ ↦ by rw [sub_zero]) (fun x _ ↦ abs_nonneg x),
        show (∫ x in (-1 : ℝ)..1, |x|) = 2 * ∫ x in (-1 : ℝ)..1, |x| / 2 by
          rw [← intervalIntegral.integral_const_mul]; congr 1; ext x; ring,
        integral_abs_div_two_symm (by norm_num)]
      norm_num
    rw [hs, ht, show ENNReal.ofReal (3 / 2) = ENNReal.ofReal 1 + ENNReal.ofReal (1 / 2) by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num] at htri
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp htri

/-- Upper bound $W_1(p^2, q) \le 3/4$ in Example 3 via piecewise linear transport. -/
theorem ex3_wasserstein1_pi2_le :
    TauCeti.wassersteinEDist 1 ex3Source2Meas ex3TargetMeas ≤ ENNReal.ofReal (3 / 4) := by
  let T₂ : ℝ → ℝ := fun x ↦ if x ≤ 0 then (2 / 3) * (x + 1 / 2) else (2 / 3) * (x - 1 / 2)
  have hT₂m : Measurable T₂ := Measurable.ite measurableSet_Iic
    (measurable_const.mul (measurable_id.add_const _))
    (measurable_const.mul (measurable_id.sub_const _))
  have hmap1 : (uniformLineIccMeasure (-2) (-1 / 2)).map T₂ = uniformLineIccMeasure (-1) 0 := by
    have h := uniformLineIccMeasure_map_affine (a := -2) (b := -1 / 2) (α := 2 / 3) (β := 1 / 3)
      (by norm_num) hT₂m fun x hx ↦ by
        dsimp [T₂]; rw [ite_eq_left (by linarith [hx.2])]; ring
    rwa [show (2 / 3 : ℝ) * (-2) + 1 / 3 = -1 by norm_num,
      show (2 / 3 : ℝ) * (-1 / 2) + 1 / 3 = 0 by norm_num] at h
  have hmap2 : (uniformLineIccMeasure (1 / 2) 2).map T₂ = uniformLineIccMeasure 0 1 := by
    have h := uniformLineIccMeasure_map_affine (a := 1 / 2) (b := 2) (α := 2 / 3) (β := -1 / 3)
      (by norm_num) hT₂m fun x hx ↦ by
        dsimp [T₂]; rw [ite_eq_right (by linarith [hx.1])]; ring
    rwa [show (2 / 3 : ℝ) * (1 / 2) + (-1 / 3) = 0 by norm_num,
      show (2 / 3 : ℝ) * 2 + (-1 / 3) = 1 by norm_num] at h
  have hpush : ex3Source2Meas.map T₂ = ex3TargetMeas := by
    rw [ex3Source2Meas_def, Measure.map_add _ _ hT₂m,
      Measure.map_smul _ hT₂m.aemeasurable, Measure.map_smul _ hT₂m.aemeasurable,
      hmap1, hmap2, ← uniformLineIccMeasure_neg_one_one_split, ex3TargetMeas_def]
  rw [← hpush]
  refine (TauCeti.wassersteinEDist_map_le measurable_edist hT₂m.aemeasurable 1).trans_eq ?_
  rw [ex3Source2Meas_def]
  exact lintegral_edist_half_add_half (by norm_num) (by norm_num) hT₂m
    (by fun_prop : Continuous fun x : ℝ ↦ (1 - x) / 3)
    (fun x hx ↦ by
      dsimp [T₂]; rw [ite_eq_left (by linarith [hx.2]),
        show x - (2 / 3) * (x + 1 / 2) = -((1 - x) / 3) by ring, abs_neg,
        abs_of_nonneg (by linarith [hx.2])])
    (fun x hx ↦ by linarith [hx.2])
    (by fun_prop : Continuous fun x : ℝ ↦ (x + 1) / 3)
    (fun x hx ↦ by
      dsimp [T₂]; rw [ite_eq_right (by linarith [hx.1]),
        show x - (2 / 3) * (x - 1 / 2) = (x + 1) / 3 by ring,
        abs_of_nonneg (by linarith [hx.1])])
    (fun x hx ↦ by linarith [hx.1])
    (by
      rw [show (fun x : ℝ ↦ (1 - x) / 3) = fun x ↦ (1 / 3 : ℝ) - (1 / 3 : ℝ) * x by
        ext x; ring, intervalIntegral.integral_sub intervalIntegrable_const
        (intervalIntegrable_id.const_mul _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, integral_id]
      norm_num)
    (by
      rw [show (fun x : ℝ ↦ (x + 1) / 3) = fun x ↦ (1 / 3 : ℝ) * x + (1 / 3 : ℝ) by
        ext x; ring, intervalIntegral.integral_add (intervalIntegrable_id.const_mul _)
        intervalIntegrable_const, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, integral_id]
      norm_num)

/-- Strict $1$-Wasserstein ordering $W_1(p^2, q) < W_1(p^1, q)$ in Example 3. -/
theorem ex3_wasserstein1_pi2_lt_pi1 :
    TauCeti.wassersteinEDist 1 ex3Source2Meas ex3TargetMeas <
      TauCeti.wassersteinEDist 1 ex3Source1Meas ex3TargetMeas := by
  rw [ex3_wasserstein1_pi1]
  exact ex3_wasserstein1_pi2_le.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr
    (by norm_num))

/-- In Example 3 ($\pi^1$), $d_{\mathcal{H}\Delta\mathcal{H}}(p^1 \Vert q) = 1$. -/
theorem ex3_hDeltaHDiv_pi1 :
    measureHDeltaHDiv ex3Source1Meas ex3TargetMeas ex3HypClass = 1 := by
  rw [measureHDeltaHDiv_def, hDeltaHDiv_def]
  have hm1 : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have hp1 : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  apply sSup_eq_of_mem_of_le
  · refine ⟨realThresholdSepFin (-1), ⟨-1, hm1, rfl⟩, realThresholdSepFin 1, ⟨1, hp1, rfl⟩, ?_⟩
    rw [ex3_source1_targetRisk_eq_zero hm1 hp1, ex3_target_risk_eq hm1 hp1]; norm_num
  · rintro v ⟨h, ⟨c, hc, rfl⟩, h', ⟨c', hc', rfl⟩, rfl⟩
    rw [ex3_source1_targetRisk_eq_zero hc hc', ex3_target_risk_eq hc hc', zero_sub, abs_neg,
      abs_div, abs_abs, show |(2 : ℝ)| = 2 by norm_num, div_le_one two_pos]
    exact abs_sub_le_iff.mpr ⟨by linarith [hc.2, hc'.1], by linarith [hc'.2, hc.1]⟩

/-- In Example 3 ($\pi^1$), $d_{\mathcal{Y}}(p^1 \Vert q) = 1/2$ for ground truth $f^0$. -/
theorem ex3_yDiscrepancy_pi1 :
    measureYDiscrepancy ex3Source1Meas ex3TargetMeas ex3HypClass (realThresholdSepFin 0) =
      1 / 2 := by
  rw [measureYDiscrepancy_def, yDiscrepancy_def]
  have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hp1 : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  apply sSup_eq_of_mem_of_le
  · refine ⟨realThresholdSepFin 1, ⟨1, hp1, rfl⟩, ?_⟩
    rw [ex3_source1_targetRisk_eq_zero hp1 h0, ex3_target_risk_eq hp1 h0]; norm_num
  · rintro v ⟨h, ⟨c, hc, rfl⟩, rfl⟩
    rw [ex3_source1_targetRisk_eq_zero hc h0, ex3_target_risk_eq hc h0, zero_sub, abs_neg,
      abs_div, abs_abs, show |(2 : ℝ)| = 2 by norm_num]
    have habs : |c - 0| ≤ 1 := abs_le.mpr ⟨by linarith [hc.1], by linarith [hc.2]⟩
    linarith

private theorem ex3_source2_target_diff_eq {c c' : ℝ}
    (hc : c ∈ Set.Icc (-1 : ℝ) 1) (hc' : c' ∈ Set.Icc (-1 : ℝ) 1) (hle : c ≤ c') :
    let ℓ₁ := max 0 (min (-1 / 2 : ℝ) c' - c)
    let ℓ₂ := max 0 (min (1 / 2 : ℝ) c' - max (-1 / 2 : ℝ) c)
    let ℓ₃ := max 0 (c' - max (1 / 2 : ℝ) c)
    |measureTargetRisk ex3Source2Meas (realThresholdSepFin c) (realThresholdSepFin c') -
        measureTargetRisk ex3TargetMeas (realThresholdSepFin c) (realThresholdSepFin c')| =
      (ℓ₁ + ℓ₃) / 6 + ℓ₂ / 2 ∧
    0 ≤ ℓ₁ ∧ ℓ₁ ≤ 1 / 2 ∧ 0 ≤ ℓ₂ ∧ ℓ₂ ≤ 1 ∧ 0 ≤ ℓ₃ ∧ ℓ₃ ≤ 1 / 2 := by
  intro ℓ₁ ℓ₂ ℓ₃
  let _ := isProbabilityMeasure_uniformLineIccMeasure (by norm_num : (-2 : ℝ) < -1 / 2)
  let _ := isProbabilityMeasure_uniformLineIccMeasure (by norm_num : (1 / 2 : ℝ) < 2)
  have hs : measureTargetRisk ex3Source2Meas (realThresholdSepFin c) (realThresholdSepFin c') =
      (ℓ₁ + ℓ₃) / 3 := by
    rw [ex3Source2Meas_def, measureTargetRisk_half_add_half, measureTargetRisk_def,
      measureTargetRisk_def, uniformLineIccMeasure_real_threshold_diff (by norm_num) hle,
      uniformLineIccMeasure_real_threshold_diff (by norm_num) hle,
      max_eq_right (by linarith [hc.1] : (-2 : ℝ) ≤ c),
      min_eq_right (by linarith [hc'.2] : c' ≤ 2)]
    dsimp [ℓ₁, ℓ₃]; ring
  have ht : measureTargetRisk ex3TargetMeas (realThresholdSepFin c) (realThresholdSepFin c') =
      (c' - c) / 2 := by
    rw [ex3_target_risk_eq hc hc', abs_of_nonpos (sub_nonpos.mpr hle)]; ring
  have h12 : ℓ₁ + ℓ₂ = max 0 (min (1 / 2 : ℝ) c' - c) := by
    dsimp [ℓ₁, ℓ₂]
    rcases le_total c (-1 / 2 : ℝ) with hc1 | hc1
    · rw [max_eq_left hc1]
      rcases le_total c' (-1 / 2 : ℝ) with hc'1 | hc'1
      · rw [min_eq_right hc'1, min_eq_right (by linarith : c' ≤ 1 / 2),
          max_eq_right (sub_nonneg.mpr hle), max_eq_left (by linarith), add_zero]
      · rw [min_eq_left hc'1, max_eq_right (sub_nonneg.mpr hc1),
          max_eq_right (sub_nonneg.mpr (le_min (by norm_num) hc'1)),
          max_eq_right (sub_nonneg.mpr (le_trans hc1 (le_min (by norm_num) hc'1)))]
        ring
    · rw [max_eq_right hc1, max_eq_left (by linarith [min_le_left (-1 / 2 : ℝ) c']), zero_add]
  have hsum : ℓ₁ + ℓ₂ + ℓ₃ = c' - c := by
    rw [h12]
    dsimp [ℓ₃]
    rcases le_total c (1 / 2 : ℝ) with hc2 | hc2
    · rw [max_eq_left hc2]
      rcases le_total c' (1 / 2 : ℝ) with hc'2 | hc'2
      · rw [min_eq_right hc'2, max_eq_right (sub_nonneg.mpr hle),
          max_eq_left (sub_nonpos.mpr hc'2), add_zero]
      · rw [min_eq_left hc'2, max_eq_right (sub_nonneg.mpr hc2),
          max_eq_right (sub_nonneg.mpr hc'2)]
        ring
    · rw [max_eq_right hc2, max_eq_left (by linarith [min_le_left (1 / 2 : ℝ) c']),
        zero_add, max_eq_right (sub_nonneg.mpr hle)]
  have hℓ₁_nn : 0 ≤ ℓ₁ := le_max_left _ _
  have hℓ₁_le : ℓ₁ ≤ 1 / 2 :=
    max_le (by norm_num) (by linarith [min_le_left (-1 / 2 : ℝ) c', hc.1])
  have hℓ₂_nn : 0 ≤ ℓ₂ := le_max_left _ _
  have hℓ₂_le : ℓ₂ ≤ 1 :=
    max_le (by norm_num) (by linarith [min_le_left (1 / 2 : ℝ) c', le_max_left (-1 / 2 : ℝ) c])
  have hℓ₃_nn : 0 ≤ ℓ₃ := le_max_left _ _
  have hℓ₃_le : ℓ₃ ≤ 1 / 2 :=
    max_le (by norm_num) (by linarith [le_max_left (1 / 2 : ℝ) c, hc'.2])
  refine ⟨?_, hℓ₁_nn, hℓ₁_le, hℓ₂_nn, hℓ₂_le, hℓ₃_nn, hℓ₃_le⟩
  rw [hs, ht, ← hsum,
    show (ℓ₁ + ℓ₃) / 3 - (ℓ₁ + ℓ₂ + ℓ₃) / 2 = -((ℓ₁ + ℓ₃) / 6 + ℓ₂ / 2) by ring,
    abs_neg, abs_of_nonneg (by linarith)]

/-- In Example 3 ($\pi^2$), $d_{\mathcal{H}\Delta\mathcal{H}}(p^2 \Vert q) = 2/3$. -/
theorem ex3_hDeltaHDiv_pi2 :
    measureHDeltaHDiv ex3Source2Meas ex3TargetMeas ex3HypClass = 2 / 3 := by
  rw [measureHDeltaHDiv_def, hDeltaHDiv_def]
  have hm1 : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have hp1 : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  apply sSup_eq_of_mem_of_le
  · refine ⟨realThresholdSepFin (-1), ⟨-1, hm1, rfl⟩, realThresholdSepFin 1, ⟨1, hp1, rfl⟩, ?_⟩
    rw [(ex3_source2_target_diff_eq hm1 hp1 (by norm_num)).1]; norm_num
  · have hbound : ∀ a ∈ Set.Icc (-1 : ℝ) 1, ∀ b ∈ Set.Icc (-1 : ℝ) 1, a ≤ b →
        |measureTargetRisk ex3Source2Meas (realThresholdSepFin a) (realThresholdSepFin b) -
          measureTargetRisk ex3TargetMeas (realThresholdSepFin a) (realThresholdSepFin b)| ≤
          2 / 3 :=
      fun a ha b hb hab ↦ by
        obtain ⟨heq, _, h1, _, h2, _, h3⟩ := ex3_source2_target_diff_eq ha hb hab
        rw [heq]; linarith
    rintro v ⟨h, ⟨c, hc, rfl⟩, h', ⟨c', hc', rfl⟩, rfl⟩
    rcases le_total c c' with hle | hle
    · exact hbound c hc c' hc' hle
    · rw [measureTargetRisk_comm ex3Source2Meas, measureTargetRisk_comm ex3TargetMeas]
      exact hbound c' hc' c hc hle

/-- In Example 3 ($\pi^2$), $d_{\mathcal{Y}}(p^2 \Vert q) = 1/3$ for ground truth $f^0$. -/
theorem ex3_yDiscrepancy_pi2 :
    measureYDiscrepancy ex3Source2Meas ex3TargetMeas ex3HypClass (realThresholdSepFin 0) =
      1 / 3 := by
  rw [measureYDiscrepancy_def, yDiscrepancy_def]
  have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hp1 : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  apply sSup_eq_of_mem_of_le
  · refine ⟨realThresholdSepFin 1, ⟨1, hp1, rfl⟩, ?_⟩
    rw [measureTargetRisk_comm ex3Source2Meas, measureTargetRisk_comm ex3TargetMeas,
      (ex3_source2_target_diff_eq h0 hp1 (by norm_num)).1]; norm_num
  · rintro v ⟨h, ⟨c, hc, rfl⟩, rfl⟩
    rcases le_total c 0 with hc0 | hc0
    · obtain ⟨heq, _, h1, _, _, _, _⟩ := ex3_source2_target_diff_eq hc h0 hc0
      have h3 : max 0 ((0 : ℝ) - max (1 / 2) c) = 0 :=
        max_eq_left (by linarith [le_max_left (1 / 2 : ℝ) c])
      have h2 : max 0 (min (1 / 2 : ℝ) 0 - max (-1 / 2) c) ≤ 1 / 2 := max_le (by norm_num)
        (by linarith [min_le_right (1 / 2 : ℝ) 0, le_max_left (-1 / 2 : ℝ) c])
      rw [heq, h3]; linarith
    · rw [measureTargetRisk_comm ex3Source2Meas, measureTargetRisk_comm ex3TargetMeas]
      obtain ⟨heq, _, _, _, _, _, h3⟩ := ex3_source2_target_diff_eq h0 hc hc0
      have h1 : max 0 (min (-1 / 2 : ℝ) c - 0) = 0 :=
        max_eq_left (by linarith [min_le_left (-1 / 2 : ℝ) c])
      have h2 : max 0 (min (1 / 2 : ℝ) c - max (-1 / 2) 0) ≤ 1 / 2 := max_le (by norm_num)
        (by linarith [min_le_left (1 / 2 : ℝ) c, le_max_right (-1 / 2 : ℝ) 0])
      rw [heq, h1]; linarith

/-- In Example 3, `(ex3Source1Meas, ex3TargetMeas, realThresholdSepFin 0)` admits no finite
marginal transfer exponent $\gamma > 0$. -/
theorem ex3_not_hasMarginalTransferExponent_pi1 (γ : ℝ) :
    ¬ MeasureHasMarginalTransferExponent ex3Source1Meas ex3TargetMeas ex3HypClass
      (realThresholdSepFin 0) γ := by
  have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  exact not_measureHasMarginalTransferExponent_of_zero_source_pos_target _ _ ex3HypClass _ _
    ⟨1 / 2, hhalf, rfl⟩ (ex3_source1_targetRisk_eq_zero hhalf h0)
    (by rw [ex3_target_risk_eq hhalf h0]; norm_num) γ

/-- In Example 3, `(ex3Source2Meas, ex3TargetMeas, realThresholdSepFin 0)` also admits no finite
marginal transfer exponent $\gamma > 0$. -/
theorem ex3_not_hasMarginalTransferExponent_pi2 (γ : ℝ) :
    ¬ MeasureHasMarginalTransferExponent ex3Source2Meas ex3TargetMeas ex3HypClass
      (realThresholdSepFin 0) γ := by
  have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hhalf' : (1 / 2 : ℝ) ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by norm_num, le_rfl⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h0' : (0 : ℝ) ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  exact not_measureHasMarginalTransferExponent_of_zero_source_pos_target _ _ ex3HypClass _ _
    ⟨1 / 2, hhalf, rfl⟩ (ex3_source2_targetRisk_eq_zero hhalf' h0')
    (by rw [ex3_target_risk_eq hhalf h0]; norm_num) γ

end Papers.arxiv_2507_06552

end
