module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ignacio Ceresa Dussel, Julián Fernández
   Bonder, Ariel Salort, "$\Gamma-$convergence of energy functionals in fractional Orlicz spaces
   beyond the $\Delta_2$ condition", arXiv:2502.07568 (v2), https://arxiv.org/abs/2502.07568.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_07568.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Calculus.Gradient

/-!
# Orlicz Hearts `E^A` and Global Equivalence `A ≍ A₀` (`arXiv:2502.07568v2`, Sections 2.2, 2.4)

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
Orlicz hearts `E^A`, the global `Δ₂` equivalence `L^A = E^A`, the strict exponential separation
witness `L^A ≠ E^A`, modular/norm convergence in `E^A`, local integrability `L^A ⊂ L^1_loc`, ball
cutoff approximation in `E^A`, and the global equivalence `A ≍ A₀` between an $N$-function `A`
and its directional limit profile `limitYoungFunc A μ e` (`arXiv:2502.07568v2`, Sections 2.2,
2.4).

## Main declarations

* **Orlicz heart `E^A`, $\Delta_2$ equivalence, and separation**:
  `MemOrliczHeart`, `memOrliczHeart_iff`,
  `orliczHeartSubmodule`, `MemOrliczHeart.orliczModular_lt_top`,
  `MemOrliczHeart.memOrlicz`,
  `memOrlicz_iff_memOrliczHeart_of_satisfiesDelta2`,
  `expNFunc`, `isNFunction_expNFunc`,
  `memOrlicz_expNFunc_expSeparationProfile`,
  `not_memOrliczHeart_expNFunc_expSeparationProfile`,
  `exists_memOrlicz_not_memOrliczHeart`.
* **Test functions, convergence, local integrability, and ball cutoffs**:
  `memOrliczHeart_of_bdd_support`, `memOrliczHeart_testFunction`,
  `memOrliczHeart_restrict_testFunction`,
  `memOrliczHeart_gradient_testFunction`,
  `memOrliczHeart_restrict_gradient_testFunction`,
  `memOrliczHeart_of_tendsto_eLuxemburgNorm`,
  `tendsto_lintegral_sub_of_tendsto_eLuxemburgNorm`,
  `MemOrliczHeart.tendsto_lintegral_of_tendsto_eLuxemburgNorm`,
  `memOrlicz_indicator_const_of_measure_ne_top`,
  `MemOrlicz.integrableOn_of_measure_ne_top`,
  `MemOrlicz.locallyIntegrable`,
  `MemOrliczHeart.tendsto_eLuxemburgNorm_indicator_ball`.
* **Global equivalence `A ≍ A₀`**:
  `limitYoungFunc_le_mul`, `limitYoungFunc_le_finrank_mul_ball`,
  `limitYoungFunc_lowerConst_pos`, `log_two_mul_sphere_le_limitYoungFunc`,
  `exists_pos_mul_le_limitYoungFunc`, `limitYoungFunc_convexOn_norm`,
  `memOrlicz_limitYoungFunc_iff`, `memOrliczHeart_limitYoungFunc_iff`.

## Source correspondence

Corresponds to `CFBS_arxiv.tex` (`arXiv:2502.07568v2`):
* Section 2.2.1 (lines 285–316): `MemOrliczHeart`, `orliczHeartSubmodule`,
  `memOrlicz_iff_memOrliczHeart_of_satisfiesDelta2`, `exists_memOrlicz_not_memOrliczHeart`,
  `MemOrlicz.locallyIntegrable`, `MemOrliczHeart.tendsto_eLuxemburgNorm_indicator_ball`.
* Section 2.4 (`Lemma \ref{lema.A0}`, lines 431–441): `limitYoungFunc_le_mul`,
  `limitYoungFunc_le_finrank_mul_ball`, `limitYoungFunc_lowerConst_pos`,
  `log_two_mul_sphere_le_limitYoungFunc`, `exists_pos_mul_le_limitYoungFunc`,
  `limitYoungFunc_convexOn_norm`, `memOrlicz_limitYoungFunc_iff`,
  `memOrliczHeart_limitYoungFunc_iff`.
-/

public noncomputable section

open Filter Set Topology TopologicalSpace MeasureTheory
open scoped ENNReal NNReal Distributions InnerProductSpace Gradient

namespace Papers.arxiv_2502_07568

/-! ### Orlicz heart `E^A` -/

section OrliczHeart

section Core
variable {α 𝕜 F : Type*} [MeasurableSpace α] [SeminormedAddCommGroup F]

/-- Membership in the **Orlicz heart** `E^A(μ)`: `u` is `μ`-a.e. strongly measurable and
`∫⁻ x, ENNReal.ofReal (A (‖u x‖ / k)) ∂μ < ∞` for every `k > 0`. -/
def MemOrliczHeart (A : ℝ → ℝ) (u : α → F) (μ : Measure α) : Prop :=
  AEStronglyMeasurable u μ ∧ ∀ k : ℝ, 0 < k → ∫⁻ x, ENNReal.ofReal (A (‖u x‖ / k)) ∂μ < ∞

@[simp, grind =]
theorem memOrliczHeart_iff {A : ℝ → ℝ} {u : α → F} {μ : Measure α} :
    MemOrliczHeart A u μ ↔
      AEStronglyMeasurable u μ ∧ ∀ k : ℝ, 0 < k → ∫⁻ x, ENNReal.ofReal (A (‖u x‖ / k)) ∂μ < ∞ :=
  Iff.rfl

theorem MemOrliczHeart.aestronglyMeasurable {A : ℝ → ℝ} {u : α → F} {μ : Measure α}
    (hu : MemOrliczHeart A u μ) : AEStronglyMeasurable u μ := hu.1

theorem MemOrliczHeart.lintegral_div_lt_top {A : ℝ → ℝ} {u : α → F} {μ : Measure α}
    (hu : MemOrliczHeart A u μ) {k : ℝ} (hk : 0 < k) :
    ∫⁻ x, ENNReal.ofReal (A (‖u x‖ / k)) ∂μ < ∞ := hu.2 k hk

theorem MemOrliczHeart.congr_ae {A : ℝ → ℝ} {u v : α → F} {μ : Measure α}
    (hu : MemOrliczHeart A u μ) (huv : u =ᵐ[μ] v) : MemOrliczHeart A v μ :=
  ⟨hu.1.congr huv, fun k hk ↦ lt_of_eq_of_lt
    (lintegral_congr_ae (huv.symm.mono fun x hx ↦ by dsimp only; rw [hx])) (hu.2 k hk)⟩

theorem MemOrliczHeart.zero {A : ℝ → ℝ} (hA : IsNFunction A) (μ : Measure α) :
    MemOrliczHeart A (0 : α → F) μ :=
  ⟨aestronglyMeasurable_zero, fun _ _ ↦ by simp [hA.map_zero]⟩

private lemma ofReal_nFunction_add_div_le {A : ℝ → ℝ} (hA : IsNFunction A) {a b k : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 0 < k) {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ a + b) :
    ENNReal.ofReal (A (c / k)) ≤
      ENNReal.ofReal (A (a / (k / 2))) + ENNReal.ofReal (A (b / (k / 2))) := by
  have hk2 : 0 < k / 2 := half_pos hk
  have htri : c / k ≤ (1 / 2 : ℝ) * (a / (k / 2)) + (1 / 2 : ℝ) * (b / (k / 2)) :=
    (div_le_div_of_nonneg_right hc hk.le).trans_eq (by field_simp [hk.ne'])
  have hmono := hA.strictMonoOn_Ici.monotoneOn (div_nonneg hc0 hk.le) (add_nonneg
    (mul_nonneg (by norm_num) (div_nonneg ha hk2.le))
    (mul_nonneg (by norm_num) (div_nonneg hb hk2.le))) htri
  have hconv := hA.convexOn.2 (mem_univ (a / (k / 2))) (mem_univ (b / (k / 2)))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  rw [← ENNReal.ofReal_add (hA.nonneg _) (hA.nonneg _)]
  exact ENNReal.ofReal_le_ofReal (by linarith [hA.nonneg (a / (k / 2)), hA.nonneg (b / (k / 2))])

theorem MemOrliczHeart.add {A : ℝ → ℝ} (hA : IsNFunction A) {u v : α → F} {μ : Measure α}
    (hu : MemOrliczHeart A u μ) (hv : MemOrliczHeart A v μ) : MemOrliczHeart A (u + v) μ := by
  refine ⟨hu.1.add hv.1, fun k hk ↦ ?_⟩
  have hm : AEMeasurable (fun x ↦ ENNReal.ofReal (A (‖u x‖ / (k / 2)))) μ :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      ((hA.continuous.comp (continuous_id.div_const _)).measurable.comp_aemeasurable
        hu.1.norm.aemeasurable)
  refine (lintegral_mono fun x ↦ ofReal_nFunction_add_div_le hA (norm_nonneg _) (norm_nonneg _)
    hk (norm_nonneg _) (norm_add_le (u x) (v x))).trans_lt ?_
  rw [lintegral_add_left' hm]
  exact ENNReal.add_lt_top.2 ⟨hu.2 (k / 2) (half_pos hk), hv.2 (k / 2) (half_pos hk)⟩

theorem MemOrliczHeart.neg {A : ℝ → ℝ} {u : α → F} {μ : Measure α}
    (hu : MemOrliczHeart A u μ) : MemOrliczHeart A (-u) μ :=
  ⟨hu.1.neg, fun k hk ↦ by simpa using hu.2 k hk⟩

theorem MemOrliczHeart.sub {A : ℝ → ℝ} (hA : IsNFunction A) {u v : α → F} {μ : Measure α}
    (hu : MemOrliczHeart A u μ) (hv : MemOrliczHeart A v μ) : MemOrliczHeart A (u - v) μ := by
  simpa [sub_eq_add_neg] using hu.add hA hv.neg

theorem MemOrliczHeart.const_smul [NormedField 𝕜] [NormedSpace 𝕜 F] {A : ℝ → ℝ}
    (hA : IsNFunction A) (c : 𝕜) {u : α → F} {μ : Measure α} (hu : MemOrliczHeart A u μ) :
    MemOrliczHeart A (c • u) μ := by
  rcases eq_or_ne c 0 with rfl | hc
  · simpa using MemOrliczHeart.zero (F := F) hA μ
  · refine ⟨hu.1.const_smul c, fun k hk ↦ ?_⟩
    have hc_pos : 0 < ‖c‖ := norm_pos_iff.2 hc
    have heq : (fun x ↦ ENNReal.ofReal (A (‖(c • u) x‖ / k))) =
        fun x ↦ ENNReal.ofReal (A (‖u x‖ / (k / ‖c‖))) := by
      ext x; rw [Pi.smul_apply, norm_smul c (u x),
        show ‖c‖ * ‖u x‖ / k = ‖u x‖ / (k / ‖c‖) by field_simp [hc_pos.ne', hk.ne']]
    rw [heq]; exact hu.2 (k / ‖c‖) (div_pos hk hc_pos)

variable (𝕜 F) in
/-- **The Orlicz heart `E^A(μ)` as a `𝕜`-linear subspace of `α → F`.** -/
def orliczHeartSubmodule [NormedField 𝕜] [NormedSpace 𝕜 F] {A : ℝ → ℝ} (hA : IsNFunction A)
    (μ : Measure α) : Submodule 𝕜 (α → F) where
  carrier := {u | MemOrliczHeart A u μ}
  zero_mem' := MemOrliczHeart.zero hA μ
  add_mem' hu hv := hu.add hA hv
  smul_mem' c _ hu := hu.const_smul hA c

@[grind =]
theorem mem_orliczHeartSubmodule_iff [NormedField 𝕜] [NormedSpace 𝕜 F] {A : ℝ → ℝ}
    (hA : IsNFunction A) {μ : Measure α} {u : α → F} :
    u ∈ orliczHeartSubmodule 𝕜 F hA μ ↔ MemOrliczHeart A u μ := Iff.rfl

theorem MemOrliczHeart.orliczModular_lt_top {A : ℝ → ℝ} {u : α → F} {μ : Measure α}
    (hu : MemOrliczHeart A u μ) : orliczModular (toYoungFunction A) u μ < ∞ := by
  rw [orliczModular_def]; simpa [toYoungFunction_apply, coe_nnNorm] using hu.2 1 zero_lt_one

theorem MemOrliczHeart.memOrlicz {A : ℝ → ℝ} (hA : IsNFunction A) {u : α → F} {μ : Measure α}
    (hu : MemOrliczHeart A u μ) : MemOrlicz (toYoungFunction A) u μ :=
  memOrlicz_iff.2
    ⟨hu.1, eLuxemburgNorm_lt_top_of_orliczModular_lt_top hA.isYoungFunction hu.orliczModular_lt_top⟩

/-- **Global `Δ₂` equivalence between Orlicz space and Orlicz heart**. -/
theorem memOrlicz_iff_memOrliczHeart_of_satisfiesDelta2 {A : ℝ → ℝ} (hA : IsNFunction A)
    (hΔ2 : SatisfiesDelta2 (toYoungFunction A)) {u : α → F} {μ : Measure α} :
    MemOrlicz (toYoungFunction A) u μ ↔ MemOrliczHeart A u μ := by
  refine ⟨fun hu ↦ ⟨hu.aestronglyMeasurable, fun k hk ↦ ?_⟩, MemOrliczHeart.memOrlicz hA⟩
  let knn : ℝ≥0 := ⟨k, hk.le⟩
  have hlt := (eLuxemburgNorm_lt_top_iff_forall_lintegral_div_lt_top hA.isYoungFunction hΔ2
    hu.aestronglyMeasurable).1 hu.eLuxemburgNorm_lt_top knn hk
  refine lt_of_le_of_lt (lintegral_mono fun x ↦ le_of_eq ?_) hlt
  rw [toYoungFunction_apply, NNReal.coe_div, coe_nnNorm]; rfl

end Core

section ExponentialSeparation

/-- Smooth $N$-function `expNFunc t = exp |t| - |t| - 1` witnessing `L^A ≠ E^A`. -/
def expNFunc (t : ℝ) : ℝ := youngOfRightDeriv (fun τ ↦ Real.exp τ - 1) t

theorem expNFunc_def (t : ℝ) :
    expNFunc t = youngOfRightDeriv (fun τ ↦ Real.exp τ - 1) t := (rfl)

theorem isNFunction_expNFunc : IsNFunction expNFunc := by
  rw [show expNFunc = youngOfRightDeriv (fun τ ↦ Real.exp τ - 1) from rfl]
  refine isNFunction_youngOfRightDeriv (fun _ _ _ _ h ↦ sub_le_sub_right (Real.exp_le_exp.2 h) 1)
    (by simp) (fun _ ht ↦ sub_pos.2 (Real.one_lt_exp_iff.2 ht)) ?_
    (Real.tendsto_exp_atTop.atTop_add tendsto_const_nhds)
  simpa only [Real.exp_zero, sub_self] using ((Real.continuous_exp.tendsto 0).sub
    (tendsto_const_nhds (x := (1 : ℝ)))).mono_left nhdsWithin_le_nhds

private lemma expNFunc_eq_exp_sub (t : ℝ) : expNFunc t = Real.exp |t| - |t| - 1 := by
  rw [expNFunc_def, youngOfRightDeriv_def, intervalIntegral.integral_sub
    (Real.continuous_exp.intervalIntegrable _ _) intervalIntegrable_const,
    integral_exp, intervalIntegral.integral_const, smul_eq_mul, sub_zero, Real.exp_zero, mul_one]
  ring

theorem memOrlicz_expNFunc_expSeparationProfile :
    MemOrlicz (toYoungFunction expNFunc) expSeparationProfile (volume.restrict (Ioo 0 1)) := by
  refine memOrlicz_iff.2 ⟨aestronglyMeasurable_expSeparationProfile,
    eLuxemburgNorm_lt_top_of_orliczModular_lt_top isNFunction_expNFunc.isYoungFunction ?_⟩
  have hlt := orliczModular_expYoung_expSeparationProfile_lt_top
  rw [orliczModular_def] at hlt ⊢
  refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) hlt
  rw [toYoungFunction_apply, expYoung_apply, coe_nnNorm, expNFunc_eq_exp_sub,
    abs_of_nonneg (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (by linarith [norm_nonneg (expSeparationProfile x)])

theorem not_memOrliczHeart_expNFunc_expSeparationProfile :
    ¬ MemOrliczHeart expNFunc expSeparationProfile (volume.restrict (Ioo 0 1)) := by
  intro hmem
  have hhalf := hmem.2 (1 / 2) (by norm_num)
  have hlin : ∫⁻ x, ENNReal.ofReal (2 * ‖expSeparationProfile x‖)
      ∂(volume.restrict (Ioo 0 1)) < ∞ := by
    have hlt := orliczModular_expYoung_expSeparationProfile_lt_top
    have hle : ∫⁻ x, ENNReal.ofReal (2 * ‖expSeparationProfile x‖) ∂(volume.restrict (Ioo 0 1)) ≤
        2 * orliczModular expYoung expSeparationProfile (volume.restrict (Ioo 0 1)) := by
      rw [orliczModular_def, ← lintegral_const_mul' (2 : ℝ≥0∞) _ ENNReal.ofNat_ne_top]
      refine lintegral_mono fun x ↦ ?_
      rw [expYoung_apply, coe_nnNorm, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
      exact ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp ‖expSeparationProfile x‖])
    exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hlt)
  have hm1 : AEMeasurable
      (fun x ↦ ENNReal.ofReal (expNFunc (‖expSeparationProfile x‖ / (1 / 2))))
      (volume.restrict (Ioo 0 1)) :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      ((isNFunction_expNFunc.continuous.comp
        (continuous_id.div_const (1 / 2 : ℝ))).measurable.comp_aemeasurable
        aestronglyMeasurable_expSeparationProfile.norm.aemeasurable)
  have htop : orliczModular expYoung ((2 : ℝ) • expSeparationProfile)
      (volume.restrict (Ioo 0 1)) ≤
      (∫⁻ x, ENNReal.ofReal (expNFunc (‖expSeparationProfile x‖ / (1 / 2)))
        ∂(volume.restrict (Ioo 0 1))) +
        ∫⁻ x, ENNReal.ofReal (2 * ‖expSeparationProfile x‖) ∂(volume.restrict (Ioo 0 1)) := by
    rw [orliczModular_def, ← lintegral_add_left' hm1]
    refine lintegral_mono fun x ↦ ?_
    rw [expYoung_apply, coe_nnNorm, Pi.smul_apply, smul_eq_mul, norm_mul,
      Real.norm_of_nonneg zero_le_two, expNFunc_eq_exp_sub,
      show ‖expSeparationProfile x‖ / (1 / 2) = 2 * ‖expSeparationProfile x‖ by ring,
      abs_of_nonneg (by positivity), ← ENNReal.ofReal_add
      (by linarith [Real.add_one_le_exp (2 * ‖expSeparationProfile x‖)]) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  rw [orliczModular_expYoung_two_smul_expSeparationProfile_eq_top] at htop
  exact not_lt_of_ge htop (ENNReal.add_lt_top.2 ⟨hhalf, hlin⟩)

/-- **Strict separation witness**: `L^A(0, 1) \ E^A(0, 1) ≠ ∅` for `A = expNFunc`. -/
theorem exists_memOrlicz_not_memOrliczHeart :
    ∃ (A : ℝ → ℝ) (u : ℝ → ℝ), IsNFunction A ∧
      MemOrlicz (toYoungFunction A) u (volume.restrict (Ioo 0 1)) ∧
      ¬ MemOrliczHeart A u (volume.restrict (Ioo 0 1)) :=
  ⟨expNFunc, expSeparationProfile, isNFunction_expNFunc, memOrlicz_expNFunc_expSeparationProfile,
    not_memOrliczHeart_expNFunc_expSeparationProfile⟩

end ExponentialSeparation

section BoundedSupportAndTestFunctions
variable {α E F : Type*} [MeasurableSpace α] [SeminormedAddCommGroup F]

theorem memOrliczHeart_of_bdd_support {A : ℝ → ℝ} (hA : IsNFunction A) {u : α → F}
    {μ : Measure α} (hu : AEStronglyMeasurable u μ) {S : Set α} (hS : MeasurableSet S)
    (hμS : μ S ≠ ∞) {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ x, ‖u x‖ ≤ M)
    (hsupp : ∀ x, x ∉ S → u x = 0) : MemOrliczHeart A u μ := by
  refine ⟨hu, fun k hk ↦ ?_⟩
  have hle : ∫⁻ x, ENNReal.ofReal (A (‖u x‖ / k)) ∂μ ≤
      ∫⁻ x, S.indicator (fun _ ↦ ENNReal.ofReal (A (M / k))) x ∂μ := lintegral_mono fun x ↦ by
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      exact ENNReal.ofReal_le_ofReal (hA.strictMonoOn_Ici.monotoneOn
        (div_nonneg (norm_nonneg _) hk.le) (div_nonneg hM hk.le)
        (div_le_div_of_nonneg_right (hbd x) hk.le))
    · simp [hx, hsupp x hx, hA.map_zero]
  refine hle.trans_lt ?_
  rw [lintegral_indicator hS, setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμS.lt_top

theorem memOrliczHeart_testFunction [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ] {A : ℝ → ℝ}
    (hA : IsNFunction A) {Ω : Opens E} (φ : 𝓓(Ω, ℝ)) : MemOrliczHeart A (φ : E → ℝ) μ := by
  obtain ⟨M, hbd⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  exact memOrliczHeart_of_bdd_support hA φ.continuous.aestronglyMeasurable
    φ.hasCompactSupport.isCompact.measurableSet φ.hasCompactSupport.isCompact.measure_lt_top.ne
    (le_trans (norm_nonneg _) (hbd 0)) hbd (fun _ hx ↦ image_eq_zero_of_notMem_tsupport hx)

theorem memOrliczHeart_restrict_testFunction [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    {A : ℝ → ℝ} (hA : IsNFunction A) {Ω : Opens E} (φ : 𝓓(Ω, ℝ)) :
    MemOrliczHeart A (φ : E → ℝ) (μ.restrict Ω) := memOrliczHeart_testFunction hA φ

theorem memOrliczHeart_gradient_testFunction [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E}
    [IsFiniteMeasureOnCompacts μ] {A : ℝ → ℝ} (hA : IsNFunction A) {Ω : Opens E}
    (φ : 𝓓(Ω, ℝ)) : MemOrliczHeart A (fun x ↦ ∇ (φ : E → ℝ) x) μ := by
  have hcont : Continuous (fun x ↦ ∇ (φ : E → ℝ) x) :=
    (φ.contDiff.of_le (by simp)).continuous_gradient one_ne_zero
  obtain ⟨M, hbd⟩ := hcont.bounded_above_of_compact_support φ.hasCompactSupport.gradient
  exact memOrliczHeart_of_bdd_support hA hcont.aestronglyMeasurable
    φ.hasCompactSupport.isCompact.measurableSet φ.hasCompactSupport.isCompact.measure_lt_top.ne
    (le_trans (norm_nonneg _) (hbd 0)) hbd (fun _ hx ↦ TauCeti.gradient_of_notMem_tsupport hx)

theorem memOrliczHeart_restrict_gradient_testFunction [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} [IsFiniteMeasureOnCompacts μ] {A : ℝ → ℝ} (hA : IsNFunction A)
    {Ω : Opens E} (φ : 𝓓(Ω, ℝ)) :
    MemOrliczHeart A (fun x ↦ ∇ (φ : E → ℝ) x) (μ.restrict Ω) :=
  memOrliczHeart_gradient_testFunction hA φ

end BoundedSupportAndTestFunctions

section ConvergenceAndLocalIntegrability
variable {α E F : Type*} [MeasurableSpace α] [SeminormedAddCommGroup F]

/-- **Closedness of `MemOrliczHeart` under Luxemburg norm convergence**. -/
theorem memOrliczHeart_of_tendsto_eLuxemburgNorm {A : ℝ → ℝ} (hA : IsNFunction A)
    {u_seq : ℕ → α → F} {u : α → F} {μ : Measure α} (hu_seq : ∀ k, MemOrliczHeart A (u_seq k) μ)
    (hu : AEStronglyMeasurable u μ)
    (h_tend : Tendsto (fun k ↦ eLuxemburgNorm (toYoungFunction A) (u_seq k - u) μ) atTop (𝓝 0)) :
    MemOrliczHeart A u μ := by
  refine ⟨hu, fun k hk ↦ ?_⟩
  have hk2 : 0 < k / 2 := half_pos hk
  let c : ℝ≥0 := ⟨k / 2, hk2.le⟩; have hc : 0 < c := hk2
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h_tend.eventually (Iio_mem_nhds (ENNReal.coe_pos.2 hc)))
  have hle_diff : ∫⁻ x, ENNReal.ofReal (A (‖(u_seq N - u) x‖ / (k / 2))) ∂μ ≤ 1 := by
    have h1 := (eLuxemburgNorm_le_coe_iff hA.isYoungFunction ((hu_seq N).1.sub hu) hc).1
      (hN N le_rfl).le
    refine (lintegral_mono fun x ↦ le_of_eq ?_).trans h1
    rw [toYoungFunction_apply, NNReal.coe_div, coe_nnNorm]; rfl
  have hm1 : AEMeasurable (fun x ↦ ENNReal.ofReal (A (‖(u_seq N - u) x‖ / (k / 2)))) μ :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      ((hA.continuous.comp (continuous_id.div_const _)).measurable.comp_aemeasurable
        ((hu_seq N).1.sub hu).norm.aemeasurable)
  refine (lintegral_mono fun x ↦ ofReal_nFunction_add_div_le hA
    (norm_nonneg ((u_seq N - u) x)) (norm_nonneg (u_seq N x)) hk (norm_nonneg (u x)) (by
      rw [Pi.sub_apply, norm_sub_rev, add_comm]
      simpa [sub_add_cancel] using norm_add_le (u_seq N x) (u x - u_seq N x))).trans_lt ?_
  rw [lintegral_add_left' hm1]
  exact ENNReal.add_lt_top.2 ⟨hle_diff.trans_lt ENNReal.one_lt_top, (hu_seq N).2 (k / 2) hk2⟩

private lemma tendsto_lintegral_mul_sub_of_tendsto_eLuxemburgNorm {A : ℝ → ℝ} (hA : IsNFunction A)
    {u_seq : ℕ → α → F} {u : α → F} {μ : Measure α} (hu_seq : ∀ k, AEStronglyMeasurable (u_seq k) μ)
    (hu : AEStronglyMeasurable u μ) {c : ℝ} (hc : 0 < c)
    (h_tend : Tendsto (fun k ↦ eLuxemburgNorm (toYoungFunction A) (u_seq k - u) μ) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫⁻ x, ENNReal.ofReal (A (c * ‖u_seq k x - u x‖)) ∂μ) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]; intro ε hε
  rcases eq_or_ne ε ∞ with rfl | hε_top
  · exact Eventually.of_forall fun _ ↦ le_top
  let δ : ℝ≥0 := min ε.toNNReal 1
  have hδ_pos : 0 < δ := lt_min (ENNReal.toNNReal_pos hε.ne' hε_top) zero_lt_one
  let cnn : ℝ≥0 := ⟨c, hc.le⟩; have hdc_pos : 0 < δ / cnn := div_pos hδ_pos hc
  filter_upwards [h_tend.eventually (Iio_mem_nhds (ENNReal.coe_pos.2 hdc_pos))] with k hk
  have hle1 := (eLuxemburgNorm_le_coe_iff hA.isYoungFunction ((hu_seq k).sub hu) hdc_pos).1 hk.le
  have hpt : ∀ x, ENNReal.ofReal (A (c * ‖u_seq k x - u x‖)) ≤
      (δ : ℝ≥0∞) * toYoungFunction A (‖(u_seq k - u) x‖₊ / (δ / cnn)) := fun x ↦ by
    have hmul := isNFunction_mul_le_of_le_one hA δ.coe_nonneg (min_le_right _ _)
      (div_nonneg (norm_nonneg ((u_seq k - u) x)) (NNReal.coe_pos.2 hdc_pos).le)
    rw [show (δ : ℝ) * (‖(u_seq k - u) x‖ / ↑(δ / cnn)) = c * ‖u_seq k x - u x‖ by
      change (δ : ℝ) * (‖u_seq k x - u x‖ / ((δ : ℝ) / c)) = c * ‖u_seq k x - u x‖
      field_simp [(NNReal.coe_pos.2 hδ_pos).ne', hc.ne']] at hmul
    rw [toYoungFunction_apply, NNReal.coe_div, coe_nnNorm, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul δ.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal hmul
  calc
    ∫⁻ x, ENNReal.ofReal (A (c * ‖u_seq k x - u x‖)) ∂μ
        ≤ (δ : ℝ≥0∞) * ∫⁻ x, toYoungFunction A (‖(u_seq k - u) x‖₊ / (δ / cnn)) ∂μ := by
          rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]; exact lintegral_mono hpt
    _ ≤ (δ : ℝ≥0∞) * 1 := mul_le_mul_of_nonneg_left hle1 zero_le
    _ ≤ ε := (mul_one _).trans_le ((ENNReal.coe_le_coe.2 (min_le_left _ _)).trans
        (ENNReal.coe_toNNReal hε_top).le)

/-- **Norm convergence implies difference modular convergence**. -/
theorem tendsto_lintegral_sub_of_tendsto_eLuxemburgNorm {A : ℝ → ℝ} (hA : IsNFunction A)
    {u_seq : ℕ → α → F} {u : α → F} {μ : Measure α} (hu_seq : ∀ k, AEStronglyMeasurable (u_seq k) μ)
    (hu : AEStronglyMeasurable u μ)
    (h_tend : Tendsto (fun k ↦ eLuxemburgNorm (toYoungFunction A) (u_seq k - u) μ) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫⁻ x, ENNReal.ofReal (A ‖u_seq k x - u x‖) ∂μ) atTop (𝓝 0) := by
  simpa only [one_mul] using
    tendsto_lintegral_mul_sub_of_tendsto_eLuxemburgNorm hA hu_seq hu zero_lt_one h_tend

private lemma tendsto_lintegral_scale_mul {A : ℝ → ℝ} (hA : IsNFunction A) {u : α → F}
    {μ : Measure α} (hu : MemOrliczHeart A u μ) {r : ℕ → ℝ} {C : ℝ} (hC : 0 < C)
    (hr0 : ∀ n, 0 ≤ r n) (hrC : ∀ n, r n ≤ C) (hr1 : Tendsto r atTop (𝓝 1)) :
    Tendsto (fun n ↦ ∫⁻ x, ENNReal.ofReal (A (r n * ‖u x‖)) ∂μ) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (A ‖u x‖) ∂μ)) := by
  let w := hu.1.mk u; have hw_ae : u =ᵐ[μ] w := hu.1.ae_eq_mk
  have hcongr_n : ∀ n, (∫⁻ x, ENNReal.ofReal (A (r n * ‖u x‖)) ∂μ) =
      ∫⁻ x, ENNReal.ofReal (A (r n * ‖w x‖)) ∂μ := fun n ↦
    lintegral_congr_ae (hw_ae.mono fun x hx ↦ by dsimp only; rw [hx])
  have hcongr_lim : (∫⁻ x, ENNReal.ofReal (A ‖u x‖) ∂μ) =
      ∫⁻ x, ENNReal.ofReal (A ‖w x‖) ∂μ :=
    lintegral_congr_ae (hw_ae.mono fun x hx ↦ by dsimp only; rw [hx])
  simp_rw [hcongr_n, hcongr_lim]
  refine tendsto_lintegral_of_dominated_convergence (fun x ↦ ENNReal.ofReal (A (C * ‖w x‖)))
    (fun n ↦ ENNReal.continuous_ofReal.measurable.comp
      ((hA.continuous.comp (continuous_const.mul continuous_id)).measurable.comp
        hu.1.stronglyMeasurable_mk.norm.measurable))
    (fun n ↦ Eventually.of_forall fun x ↦ ENNReal.ofReal_le_ofReal
      (hA.strictMonoOn_Ici.monotoneOn (mul_nonneg (hr0 n) (norm_nonneg _))
        (mul_nonneg hC.le (norm_nonneg _)) (mul_le_mul_of_nonneg_right (hrC n) (norm_nonneg _))))
    ?_ (Eventually.of_forall fun x ↦ ?_)
  · have hdom : ∫⁻ x, ENNReal.ofReal (A (C * ‖w x‖)) ∂μ =
        ∫⁻ x, ENNReal.ofReal (A (‖u x‖ / C⁻¹)) ∂μ :=
      lintegral_congr_ae (hw_ae.symm.mono fun x hx ↦ by
        dsimp only; rw [hx, div_inv_eq_mul, mul_comm])
    rw [hdom]; exact (hu.2 C⁻¹ (inv_pos.2 hC)).ne
  · have hcont : ContinuousAt (fun t : ℝ ↦ ENNReal.ofReal (A (t * ‖w x‖))) 1 :=
      ENNReal.continuous_ofReal.continuousAt.comp
        (hA.continuous.continuousAt.comp (continuousAt_id.mul continuousAt_const))
    simpa only [Function.comp_def, one_mul] using hcont.tendsto.comp hr1

private lemma lintegral_convex_split_le {A : ℝ → ℝ} (hA : IsNFunction A) {μ : Measure α}
    {f g h : α → F} (hg : AEStronglyMeasurable g μ) {a b c θ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hpt : ∀ x, a * ‖f x‖ ≤ (1 - θ) * (b * ‖g x‖) + θ * (c * ‖h x‖)) :
    ∫⁻ x, ENNReal.ofReal (A (a * ‖f x‖)) ∂μ ≤
      ∫⁻ x, ENNReal.ofReal (A (b * ‖g x‖)) ∂μ +
        ENNReal.ofReal θ * ∫⁻ x, ENNReal.ofReal (A (c * ‖h x‖)) ∂μ := by
  have hm : AEMeasurable (fun x ↦ ENNReal.ofReal (A (b * ‖g x‖))) μ :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      ((hA.continuous.comp (continuous_const.mul continuous_id)).measurable.comp_aemeasurable
        hg.norm.aemeasurable)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left' hm]
  refine lintegral_mono fun x ↦ ?_
  have hrhs := add_nonneg (mul_nonneg (sub_nonneg.2 hθ1) (mul_nonneg hb (norm_nonneg (g x))))
    (mul_nonneg hθ0 (mul_nonneg hc (norm_nonneg (h x))))
  have hmono := hA.strictMonoOn_Ici.monotoneOn (mul_nonneg ha (norm_nonneg (f x))) hrhs (hpt x)
  have hconv := hA.convexOn.2 (mem_univ (b * ‖g x‖)) (mem_univ (c * ‖h x‖))
    (sub_nonneg.2 hθ1) hθ0 (sub_add_cancel 1 θ)
  simp only [smul_eq_mul] at hconv
  have hmul1 : (1 - θ) * A (b * ‖g x‖) ≤ 1 * A (b * ‖g x‖) :=
    mul_le_mul_of_nonneg_right (sub_le_self 1 hθ0) (hA.nonneg _)
  rw [← ENNReal.ofReal_mul hθ0,
    ← ENNReal.ofReal_add (hA.nonneg _) (mul_nonneg hθ0 (hA.nonneg _))]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **Norm-to-modular convergence in `E^A`**: if `u ∈ E^A(μ)` and
`eLuxemburgNorm (toYoungFunction A) (u_seq k - u) μ → 0`, then
`∫⁻ x, ENNReal.ofReal (A ‖u_seq k x‖) ∂μ → ∫⁻ x, ENNReal.ofReal (A ‖u x‖) ∂μ`. -/
theorem MemOrliczHeart.tendsto_lintegral_of_tendsto_eLuxemburgNorm {A : ℝ → ℝ} (hA : IsNFunction A)
    {u_seq : ℕ → α → F} {u : α → F} {μ : Measure α} (hu : MemOrliczHeart A u μ)
    (hu_seq : ∀ k, AEStronglyMeasurable (u_seq k) μ)
    (h_tend : Tendsto (fun k ↦ eLuxemburgNorm (toYoungFunction A) (u_seq k - u) μ) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫⁻ x, ENNReal.ofReal (A ‖u_seq k x‖) ∂μ) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (A ‖u x‖) ∂μ)) := by
  let I_u : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (A ‖u x‖) ∂μ
  have hIu_fin : I_u < ∞ := by simpa [I_u] using hu.2 1 zero_lt_one
  let r : ℝ≥0 := I_u.toNNReal; have hr_eq : (r : ℝ≥0∞) = I_u := ENNReal.coe_toNNReal hIu_fin.ne
  have h1_sub : Tendsto (fun n : ℕ ↦ (1 : ℝ) - ((n : ℝ) + 2)⁻¹) atTop (𝓝 1) := by
    simpa only [sub_zero, Function.comp_def] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have h1_sub_ge : ∀ n : ℕ, (1 / 2 : ℝ) ≤ 1 - ((n : ℝ) + 2)⁻¹ := fun n ↦ by
    linarith [inv_anti₀ (by norm_num : (0 : ℝ) < 2)
      (by linarith [Nat.cast_nonneg (α := ℝ) n] : (2 : ℝ) ≤ (n : ℝ) + 2)]
  have h1_sub_le : ∀ n : ℕ, 1 - ((n : ℝ) + 2)⁻¹ ≤ 1 := fun n ↦ by
    linarith [inv_nonneg.2 (by linarith [Nat.cast_nonneg (α := ℝ) n] : (0 : ℝ) ≤ (n : ℝ) + 2)]
  have h_rem : ∀ (θ γ : ℝ) (hγ : 0 < γ) (δ : ℝ≥0) (hδ : 0 < δ), ∀ᶠ k in atTop,
      ENNReal.ofReal θ * ∫⁻ x, ENNReal.ofReal (A (γ * ‖u_seq k x - u x‖)) ∂μ < δ := by
    intro θ γ hγ δ hδ
    have hmul : Tendsto (fun k ↦ ENNReal.ofReal θ *
        ∫⁻ x, ENNReal.ofReal (A (γ * ‖u_seq k x - u x‖)) ∂μ) atTop (𝓝 0) := by
      simpa [mul_zero] using ENNReal.Tendsto.const_mul
        (tendsto_lintegral_mul_sub_of_tendsto_eLuxemburgNorm hA hu_seq hu.1 hγ h_tend)
        (Or.inr ENNReal.ofReal_ne_top)
    exact hmul.eventually (Iio_mem_nhds (ENNReal.coe_pos.2 hδ))
  rw [tendsto_order]; refine ⟨fun b hb ↦ ?_, fun c hc ↦ ?_⟩
  · lift b to ℝ≥0 using (hb.trans hIu_fin).ne
    have hrb : (b : ℝ) < r := NNReal.coe_lt_coe.1 (ENNReal.coe_lt_coe.1 (hb.trans_eq hr_eq.symm))
    let δ : ℝ≥0 := ⟨((r : ℝ) - b) / 2, (half_pos (sub_pos.2 hrb)).le⟩
    have hδ_val : (δ : ℝ) = ((r : ℝ) - b) / 2 := rfl
    have hδ_pos : 0 < δ := half_pos (sub_pos.2 hrb)
    have hlt_add : (b : ℝ≥0∞) + δ < I_u := by
      rw [← hr_eq, ← ENNReal.coe_add, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, NNReal.coe_add,
        hδ_val]; linarith
    obtain ⟨N, hN⟩ := ((tendsto_lintegral_scale_mul hA hu (C := 1) zero_lt_one
      (fun n ↦ by linarith [h1_sub_ge n]) h1_sub_le h1_sub).eventually
      (Ioi_mem_nhds hlt_add)).exists
    let θ : ℝ := ((N : ℝ) + 2)⁻¹; have hθ0 : 0 < θ := by positivity
    have hθ1 : θ < 1 := inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) N])
    filter_upwards [h_rem θ ((1 - θ) / θ) (div_pos (sub_pos.2 hθ1) hθ0) δ hδ_pos] with k hk
    have hsplit := lintegral_convex_split_le hA (hu_seq k) (sub_pos.2 hθ1).le zero_le_one
      (div_pos (sub_pos.2 hθ1) hθ0).le hθ0.le hθ1.le (f := u) (g := u_seq k)
      (h := fun x ↦ u_seq k x - u x) (fun x ↦ by
        have h1 : ‖u x‖ ≤ ‖u_seq k x‖ + ‖u_seq k x - u x‖ := by
          rw [norm_sub_rev]; simpa [sub_add_cancel] using norm_add_le (u_seq k x) (u x - u_seq k x)
        exact (mul_le_mul_of_nonneg_left h1 (sub_pos.2 hθ1).le).trans_eq
          (by field_simp [hθ0.ne']))
    simp only [one_mul] at hsplit
    exact (ENNReal.add_lt_add_iff_right ENNReal.coe_ne_top).1
      (hN.trans_le (hsplit.trans (add_le_add_right hk.le _)))
  · obtain ⟨δ, hδ_pos, hδ_lt⟩ : ∃ δ : ℝ≥0, 0 < δ ∧ I_u + δ + δ < c := by
      rcases eq_or_ne c ∞ with rfl | hc_top
      · exact ⟨1, zero_lt_one, ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2
          ⟨hIu_fin, ENNReal.coe_lt_top⟩, ENNReal.coe_lt_top⟩⟩
      · lift c to ℝ≥0 using hc_top with c₀
        have hrc : (r : ℝ) < c₀ :=
          NNReal.coe_lt_coe.1 (ENNReal.coe_lt_coe.1 (hr_eq.symm ▸ hc))
        let δ : ℝ≥0 := ⟨((c₀ : ℝ) - r) / 3, (div_pos (sub_pos.2 hrc) (by norm_num)).le⟩
        have hδ_val : (δ : ℝ) = ((c₀ : ℝ) - r) / 3 := rfl
        refine ⟨δ, div_pos (sub_pos.2 hrc) (by norm_num), ?_⟩
        rw [← hr_eq, ← ENNReal.coe_add, ← ENNReal.coe_add, ENNReal.coe_lt_coe,
          ← NNReal.coe_lt_coe, NNReal.coe_add, NNReal.coe_add, hδ_val]; linarith
    have ht_hi := tendsto_lintegral_scale_mul hA hu (C := 2) zero_lt_two
      (fun n ↦ inv_nonneg.2 (by linarith [h1_sub_ge n] : 0 ≤ 1 - ((n : ℝ) + 2)⁻¹))
      (fun n ↦ (inv_le_comm₀ (by linarith [h1_sub_ge n] : 0 < 1 - ((n : ℝ) + 2)⁻¹)
        zero_lt_two).2 (by simpa only [one_div] using h1_sub_ge n))
      (by simpa only [inv_one] using h1_sub.inv₀ one_ne_zero)
    obtain ⟨N, hN⟩ := (ht_hi.eventually (Iio_mem_nhds (ENNReal.lt_add_right hIu_fin.ne
      (ENNReal.coe_pos.2 hδ_pos).ne'))).exists
    let θ : ℝ := ((N : ℝ) + 2)⁻¹; have hθ0 : 0 < θ := by positivity
    have hθ1 : θ < 1 := inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) N])
    filter_upwards [h_rem θ θ⁻¹ (inv_pos.2 hθ0) δ hδ_pos] with k hk
    have hsplit := lintegral_convex_split_le hA hu.1 zero_le_one (inv_pos.2 (sub_pos.2 hθ1)).le
      (inv_pos.2 hθ0).le hθ0.le hθ1.le (f := u_seq k) (g := u) (h := fun x ↦ u_seq k x - u x)
      (fun x ↦ by
        have h1 : ‖u_seq k x‖ ≤ ‖u x‖ + ‖u_seq k x - u x‖ := by
          simpa [add_sub_cancel] using norm_add_le (u x) (u_seq k x - u x)
        exact (by simpa using h1 : 1 * ‖u_seq k x‖ ≤ ‖u x‖ + ‖u_seq k x - u x‖).trans_eq
          (by field_simp [(sub_pos.2 hθ1).ne', hθ0.ne']))
    simp only [one_mul] at hsplit
    exact (hsplit.trans_lt (ENNReal.add_lt_add hN hk)).trans hδ_lt

theorem memOrlicz_indicator_const_of_measure_ne_top {A : ℝ → ℝ} (hA : IsNFunction A)
    {s : Set α} (hs : MeasurableSet s) {μ : Measure α} (hμs : μ s ≠ ∞) (c : F) :
    MemOrlicz (toYoungFunction A) (s.indicator fun _ ↦ c) μ :=
  (memOrliczHeart_of_bdd_support hA (aestronglyMeasurable_const.indicator hs) hs hμs
    (norm_nonneg c) (fun x ↦ by by_cases hx : x ∈ s <;> simp [hx])
    (fun _ hx ↦ indicator_of_notMem hx _)).memOrlicz hA

theorem MemOrlicz.integrableOn_of_measure_ne_top {G : Type*} [NormedAddCommGroup G]
    {A : ℝ → ℝ} (hA : IsNFunction A) {u : α → G} {μ : Measure α}
    (hu : MemOrlicz (toYoungFunction A) u μ) {s : Set α} (hs : MeasurableSet s)
    (hμs : μ s ≠ ∞) : IntegrableOn u s μ := by
  refine ⟨hu.aestronglyMeasurable.restrict, ?_⟩
  let ind : α → ℝ := s.indicator fun _ ↦ 1
  have hind := memOrlicz_indicator_const_of_measure_ne_top hA.nComplement hs hμs (1 : ℝ)
  have hle := lintegral_enorm_mul_le_two_mul_eLuxemburgNorm hA.isYoungFunction
    hu.aestronglyMeasurable hind.aestronglyMeasurable
  rw [← toYoungFunction_nComplement hA] at hle
  have hset : ∫⁻ x in s, ‖u x‖ₑ ∂μ ≤ ∫⁻ x, ‖u x‖ₑ * ‖ind x‖ₑ ∂μ := by
    rw [← lintegral_indicator hs]
    exact lintegral_mono fun x ↦ by by_cases hx : x ∈ s <;> simp [ind, hx]
  exact hset.trans_lt (hle.trans_lt (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hu.eLuxemburgNorm_lt_top)
    hind.eLuxemburgNorm_lt_top))

/-- **Local integrability of `L^A`**. -/
theorem MemOrlicz.locallyIntegrable {G : Type*} [NormedAddCommGroup G] [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} [IsLocallyFiniteMeasure μ]
    {A : ℝ → ℝ} (hA : IsNFunction A) {u : E → G} (hu : MemOrlicz (toYoungFunction A) u μ) :
    LocallyIntegrable u μ := fun x ↦ by
  obtain ⟨U, hxU, hU_open, hμU⟩ := μ.exists_isOpen_measure_lt_top x
  exact ⟨U, hU_open.mem_nhds hxU,
    MemOrlicz.integrableOn_of_measure_ne_top hA hu hU_open.measurableSet hμU.ne⟩

/-- **Ball cutoff approximation in `E^A`**. -/
theorem MemOrliczHeart.tendsto_eLuxemburgNorm_indicator_ball [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {A : ℝ → ℝ} (hA : IsNFunction A) {u : E → F}
    {μ : Measure E} (hu : MemOrliczHeart A u μ) :
    Tendsto (fun R : ℝ ↦
      eLuxemburgNorm (toYoungFunction A) ((Metric.ball (0 : E) R).indicator u - u) μ)
      atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]; intro ε hε
  rcases eq_or_ne ε ∞ with rfl | hε_top
  · exact Eventually.of_forall fun _ ↦ le_top
  let εnn : ℝ≥0 := ε.toNNReal; have hεnn_pos : 0 < εnn := ENNReal.toNNReal_pos hε.ne' hε_top
  let w := hu.1.mk u; have hw_ae : u =ᵐ[μ] w := hu.1.ae_eq_mk
  have hw_meas : StronglyMeasurable w := hu.1.stronglyMeasurable_mk
  have hdom : (∫⁻ x, toYoungFunction A (‖w x‖₊ / εnn) ∂μ) ≠ ∞ :=
    (lt_of_eq_of_lt (lintegral_congr_ae (hw_ae.symm.mono fun x hx ↦ by
      rw [toYoungFunction_apply, NNReal.coe_div, coe_nnNorm, hx]))
      (hu.2 εnn (NNReal.coe_pos.2 hεnn_pos))).ne
  have hseq : Tendsto (fun n : ℕ ↦
      ∫⁻ x, toYoungFunction A (‖((Metric.ball (0 : E) n).indicator w - w) x‖₊ / εnn) ∂μ)
      atTop (𝓝 0) := by
    rw [show (0 : ℝ≥0∞) = ∫⁻ _ : E, (0 : ℝ≥0∞) ∂μ by simp]
    refine tendsto_lintegral_of_dominated_convergence (fun x ↦ toYoungFunction A (‖w x‖₊ / εnn))
      (fun n ↦ hA.isYoungFunction.measurable.comp
        (((hw_meas.indicator measurableSet_ball).sub hw_meas).nnNorm.measurable.div_const _))
      (fun n ↦ Eventually.of_forall fun x ↦ hA.isYoungFunction.monotone (div_le_div_of_nonneg_right
        (by by_cases hx : x ∈ Metric.ball (0 : E) n <;> simp [hx]) zero_le))
      hdom (Eventually.of_forall fun x ↦ ?_)
    obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
    have hx_mem : x ∈ Metric.ball (0 : E) n := by
      simp only [Metric.mem_ball, dist_zero_right]; exact hN.trans_le (Nat.cast_le.2 hn)
    simp [hx_mem, hA.map_zero]
  obtain ⟨N, hN⟩ := (hseq.eventually (Iio_mem_nhds zero_lt_one)).exists
  refine eventually_atTop.2 ⟨(N : ℝ), fun R hR ↦ ?_⟩
  have hcongr_w : (Metric.ball (0 : E) R).indicator u - u =ᵐ[μ]
      (Metric.ball (0 : E) R).indicator w - w := hw_ae.mono fun x hx ↦ by
    dsimp only [Pi.sub_apply]; by_cases hxr : x ∈ Metric.ball (0 : E) R <;> simp [hxr, hx]
  have hmono : eLuxemburgNorm (toYoungFunction A) ((Metric.ball (0 : E) R).indicator w - w) μ ≤
      eLuxemburgNorm (toYoungFunction A) ((Metric.ball (0 : E) N).indicator w - w) μ :=
    eLuxemburgNorm_mono_ae hA.isYoungFunction.monotone (Eventually.of_forall fun x ↦ by
      by_cases hxN : x ∈ Metric.ball (0 : E) N
      · simp [hxN, Metric.ball_subset_ball hR hxN]
      · by_cases hxR : x ∈ Metric.ball (0 : E) R <;> simp [hxN, hxR])
  rw [eLuxemburgNorm_congr_ae hcongr_w]
  exact hmono.trans ((eLuxemburgNorm_le_coe_iff hA.isYoungFunction
    ((hw_meas.indicator measurableSet_ball).sub hw_meas).aestronglyMeasurable hεnn_pos).2
    hN.le |>.trans_eq (ENNReal.coe_toNNReal hε_top))

end ConvergenceAndLocalIntegrability

end OrliczHeart

/-! ### Global equivalence `A ≍ A₀` -/

section GlobalEquivalence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma sphere_integral_div_le {A : ℝ → ℝ} (hA : IsNFunction A) {μ : Measure E}
    [μ.IsAddHaarMeasure] {e : E} (he : ‖e‖ ≤ 1) {r t : ℝ} (hr : 0 < r) (hrt : r ≤ t) :
    Integrable (fun ω : Metric.sphere (0 : E) 1 ↦ A (r * |inner ℝ (ω : E) e|)) μ.toSphere ∧
      (∫ ω : Metric.sphere (0 : E) 1, A (r * |inner ℝ (ω : E) e|) ∂μ.toSphere) / r ≤
        μ.toSphere.real Set.univ * (A t / t) := by
  have ht : 0 < t := hr.trans_le hrt
  have hin : ∀ ω : Metric.sphere (0 : E) 1, |inner ℝ (ω : E) e| ≤ 1 := fun ω ↦
    (abs_real_inner_le_norm _ _).trans (by simpa [norm_eq_of_mem_sphere ω] using he)
  have hint : Integrable (fun ω : Metric.sphere (0 : E) 1 ↦ A (r * |inner ℝ (ω : E) e|))
      μ.toSphere := Integrable.mono' (integrable_const (A t))
    (hA.continuous.comp (continuous_const.mul (continuous_abs.comp
      (continuous_subtype_val.inner continuous_const)))).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (hA.nonneg _)]
      exact hA.strictMonoOn_Ici.monotoneOn (mul_nonneg hr.le (abs_nonneg _)) ht.le
        ((mul_le_of_le_one_right hr.le (hin ω)).trans hrt))
  refine ⟨hint, ?_⟩; rw [← integral_div]
  refine (integral_mono (hint.div_const r) (integrable_const _) fun ω ↦ ?_).trans_eq
    (by rw [integral_const, smul_eq_mul])
  have h1 := hA.strictMonoOn_Ici.monotoneOn (mul_nonneg hr.le (abs_nonneg _)) hr.le
    (mul_le_of_le_one_right hr.le (hin ω))
  have h2 := isNFunction_mul_le_of_le_one hA (div_nonneg hr.le ht.le) ((div_le_one ht).2 hrt) ht.le
  rw [div_mul_cancel₀ _ ht.ne'] at h2
  exact (div_le_div_of_nonneg_right (h1.trans h2) hr.le).trans_eq (by field_simp [hr.ne', ht.ne'])

private lemma integrableOn_sphere_limitYoungFunc_Ioo {A : ℝ → ℝ} (hA : IsNFunction A)
    {μ : Measure E} [μ.IsAddHaarMeasure] {e : E} (he : ‖e‖ ≤ 1) {t : ℝ} (ht : 0 < t) :
    IntegrableOn
      (fun r ↦ (∫ ω : Metric.sphere (0 : E) 1, A (r * |inner ℝ (ω : E) e|) ∂μ.toSphere) / r)
      (Set.Ioo (0 : ℝ) t) volume := by
  let g : ℝ → ℝ := fun r ↦ ∫ ω : Metric.sphere (0 : E) 1, A (r * |inner ℝ (ω : E) e|) ∂μ.toSphere
  have hg_cont : ContinuousOn g (Set.Icc 0 t) := continuousOn_of_dominated (bound := fun _ ↦ A t)
    (fun r _ ↦ (hA.continuous.comp (continuous_const.mul (continuous_abs.comp
      (continuous_subtype_val.inner continuous_const)))).aestronglyMeasurable)
    (fun r hr ↦ ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (hA.nonneg _)]
      have hin := (abs_real_inner_le_norm (ω : E) e).trans
        (by simpa [norm_eq_of_mem_sphere ω] using he)
      exact hA.strictMonoOn_Ici.monotoneOn (mul_nonneg hr.1 (abs_nonneg _)) ht.le
        ((mul_le_of_le_one_right hr.1 hin).trans hr.2))
    (integrable_const (A t)) (ae_of_all _ fun ω ↦
      (hA.continuous.comp (continuous_id.mul continuous_const)).continuousOn)
  have hcont_Ioc : ContinuousOn (fun r ↦ g r / r) (Set.Ioc 0 t) :=
    (hg_cont.mono Ioc_subset_Icc_self).div continuousOn_id fun _ hr ↦ hr.1.ne'
  refine IntegrableOn.mono_set ((integrableOn_const (C := μ.toSphere.real Set.univ * (A t / t))
    (by simp [Real.volume_Ioc])).mono' (hcont_Ioc.aestronglyMeasurable measurableSet_Ioc) ?_)
    Set.Ioo_subset_Ioc_self
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  rw [Real.norm_of_nonneg (div_nonneg (integral_nonneg fun _ ↦ hA.nonneg _) hr.1.le)]
  exact (sphere_integral_div_le hA he hr.1 hr.2).2

/-- **Upper global equivalence `A₀(t) ≤ μ.toSphere(S) * A(t)`**. -/
theorem limitYoungFunc_le_mul {A : ℝ → ℝ} (hA : IsNFunction A) {μ : Measure E}
    [μ.IsAddHaarMeasure] {e : E} (he : ‖e‖ = 1) (t : ℝ) :
    limitYoungFunc A μ e t ≤ μ.toSphere.real Set.univ * A t := by
  rw [← limitYoungFunc_abs, ← hA.abs t]
  rcases eq_or_lt_of_le (abs_nonneg t) with ht0 | ht
  · rw [← ht0, limitYoungFunc_zero, hA.map_zero, mul_zero]
  have hint := integrableOn_sphere_limitYoungFunc_Ioo hA (μ := μ) he.le ht
  rw [limitYoungFunc_def, abs_abs]
  calc
    ∫ r in Set.Ioo (0 : ℝ) |t|,
        (∫ ω : Metric.sphere (0 : E) 1, A (r * |inner ℝ (ω : E) e|) ∂μ.toSphere) / r
        ≤ ∫ _ in Set.Ioo (0 : ℝ) |t|, μ.toSphere.real Set.univ * (A |t| / |t|) :=
          setIntegral_mono_on hint (integrableOn_const (by simp [Real.volume_Ioo]))
            measurableSet_Ioo fun r hr ↦ (sphere_integral_div_le hA he.le hr.1 hr.2.le).2
    _ = μ.toSphere.real Set.univ * A |t| := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le ht.le, sub_zero]
          field_simp [ht.ne']

/-- **Upper global equivalence with dimensional constant `n * ω_n`** (`CFBS_arxiv.tex`,
`Lemma \ref{lema.A0}`, lines 431–437):
`limitYoungFunc A μ e t ≤ Module.finrank ℝ E * μ.real (Metric.ball 0 1) * A t`. -/
theorem limitYoungFunc_le_finrank_mul_ball {A : ℝ → ℝ} (hA : IsNFunction A) {μ : Measure E}
    [μ.IsAddHaarMeasure] {e : E} (he : ‖e‖ = 1) (t : ℝ) :
    limitYoungFunc A μ e t ≤
      (Module.finrank ℝ E : ℝ) * μ.real (Metric.ball (0 : E) 1) * A t := by
  have he0 : e ≠ 0 := fun h ↦ by simp [h] at he
  have : Nontrivial E := ⟨⟨e, 0, he0⟩⟩
  rw [← toSphere_real_univ_eq_finrank_mul_ball (μ := μ)]
  exact limitYoungFunc_le_mul hA he t

/-- **Lower global equivalence**: `∃ c > 0, ∀ t, c * A (t / 4) ≤ limitYoungFunc A μ e t`. -/
theorem exists_pos_mul_le_limitYoungFunc {A : ℝ → ℝ} (hA : IsNFunction A)
    {μ : Measure E} [μ.IsAddHaarMeasure] {e : E} (he : ‖e‖ = 1) :
    ∃ c > (0 : ℝ), ∀ t : ℝ, c * A (t / 4) ≤ limitYoungFunc A μ e t := by
  let U : Set (Metric.sphere (0 : E) 1) := {ω | 1 / 2 < |inner ℝ (ω : E) e|}
  have hU_open : IsOpen U :=
    isOpen_lt continuous_const (continuous_abs.comp (continuous_subtype_val.inner continuous_const))
  have he'_mem : (⟨e, by simp [he]⟩ : Metric.sphere (0 : E) 1) ∈ U := by
    change (1 / 2 : ℝ) < |inner ℝ e e|; rw [real_inner_self_eq_norm_sq, he]; norm_num
  have hU_pos : 0 < μ.toSphere.real U := ENNReal.toReal_pos
    (hU_open.measure_pos μ.toSphere ⟨_, he'_mem⟩).ne' (measure_lt_top μ.toSphere U).ne
  refine ⟨μ.toSphere.real U / 2, half_pos hU_pos, fun t ↦ ?_⟩
  rw [← limitYoungFunc_abs, ← hA.abs (t / 4),
    show |t / 4| = |t| / 4 by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]]
  rcases eq_or_lt_of_le (abs_nonneg t) with ht0 | ht
  · rw [← ht0, zero_div, limitYoungFunc_zero, hA.map_zero, mul_zero]
  have hint := integrableOn_sphere_limitYoungFunc_Ioo hA (μ := μ) he.le ht
  have hsub : Set.Ioo (|t| / 2) |t| ⊆ Set.Ioo (0 : ℝ) |t| :=
    Set.Ioo_subset_Ioo_left (half_pos ht).le
  have hlow_r : ∀ r ∈ Set.Ioo (|t| / 2) |t|, μ.toSphere.real U * A (|t| / 4) / |t| ≤
      (∫ ω : Metric.sphere (0 : E) 1, A (r * |inner ℝ (ω : E) e|) ∂μ.toSphere) / r := fun r hr ↦ by
    have hr_pos : 0 < r := (half_pos ht).trans hr.1
    have hint_sph := (sphere_integral_div_le hA (μ := μ) he.le hr_pos hr.2.le).1
    have hset : μ.toSphere.real U * A (|t| / 4) ≤
        ∫ ω : Metric.sphere (0 : E) 1, A (r * |inner ℝ (ω : E) e|) ∂μ.toSphere :=
      ((by rw [setIntegral_const, smul_eq_mul] :
          μ.toSphere.real U * A (|t| / 4) = ∫ _ in U, A (|t| / 4) ∂μ.toSphere).trans_le
        (setIntegral_mono_on (integrableOn_const (measure_lt_top _ _).ne)
          hint_sph.integrableOn hU_open.measurableSet fun ω (hω : 1 / 2 < |inner ℝ (ω : E) e|) ↦
          hA.strictMonoOn_Ici.monotoneOn (div_nonneg ht.le (by norm_num))
            (mul_nonneg hr_pos.le (abs_nonneg _)) (by nlinarith [hr.1]))).trans
        (setIntegral_le_integral hint_sph (ae_of_all _ fun _ ↦ hA.nonneg _))
    exact (div_le_div_of_nonneg_left (mul_nonneg hU_pos.le (hA.nonneg _)) hr_pos hr.2.le).trans
      (div_le_div_of_nonneg_right hset hr_pos.le)
  rw [limitYoungFunc_def, abs_abs]
  calc
    (μ.toSphere.real U / 2) * A (|t| / 4)
        = ∫ _ in Set.Ioo (|t| / 2) |t|, μ.toSphere.real U * A (|t| / 4) / |t| := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith),
            show |t| - |t| / 2 = |t| / 2 by ring]; field_simp [ht.ne']
    _ ≤ ∫ r in Set.Ioo (|t| / 2) |t|,
          (∫ ω : Metric.sphere (0 : E) 1, A (r * |inner ℝ (ω : E) e|) ∂μ.toSphere) / r :=
          setIntegral_mono_on (integrableOn_const (by simp [Real.volume_Ioo]))
            (hint.mono_set hsub) measurableSet_Ioo hlow_r
    _ ≤ ∫ r in Set.Ioo (0 : ℝ) |t|,
          (∫ ω : Metric.sphere (0 : E) 1, A (r * |inner ℝ (ω : E) e|) ∂μ.toSphere) / r := by
          refine setIntegral_mono_set hint ?_ hsub.eventuallySubset
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
          exact div_nonneg (integral_nonneg fun _ ↦ hA.nonneg _) hr.1.le

/-- **Positivity of the lower equivalence constant `c_n`** (`CFBS_arxiv.tex`, `Lemma \ref{lema.A0}`,
lines 431–437):
`0 < Real.log 2 * μ.toSphere.real {ω : Metric.sphere 0 1 | 1 / 2 ≤ |inner ℝ (ω : E) e|}`. -/
theorem limitYoungFunc_lowerConst_pos {μ : Measure E} [μ.IsAddHaarMeasure]
    {e : E} (he : ‖e‖ = 1) :
    0 < Real.log 2 *
      μ.toSphere.real {ω : Metric.sphere (0 : E) 1 | (1 / 2 : ℝ) ≤ |inner ℝ (ω : E) e|} := by
  let U_open : Set (Metric.sphere (0 : E) 1) := {ω | 1 / 2 < |inner ℝ (ω : E) e|}
  let U_closed : Set (Metric.sphere (0 : E) 1) := {ω | (1 / 2 : ℝ) ≤ |inner ℝ (ω : E) e|}
  have hU_open : IsOpen U_open :=
    isOpen_lt continuous_const (continuous_abs.comp (continuous_subtype_val.inner continuous_const))
  have he'_mem : (⟨e, by simp [he]⟩ : Metric.sphere (0 : E) 1) ∈ U_open := by
    change (1 / 2 : ℝ) < |inner ℝ e e|
    rw [real_inner_self_eq_norm_sq, he]
    norm_num
  have hpos_meas : 0 < μ.toSphere U_closed :=
    (hU_open.measure_pos μ.toSphere ⟨_, he'_mem⟩).trans_le
      (measure_mono fun _ (h : (1 / 2 : ℝ) < |inner ℝ (_ : E) e|) ↦ h.le)
  have hpos_real : 0 < μ.toSphere.real U_closed :=
    ENNReal.toReal_pos hpos_meas.ne' (measure_lt_top μ.toSphere U_closed).ne
  exact mul_pos (Real.log_pos one_lt_two) hpos_real

private lemma integrableOn_sphere_limitYoungFunc_rescaled_Ioo {A : ℝ → ℝ} (hA : IsNFunction A)
    {μ : Measure E} [μ.IsAddHaarMeasure] {e : E} (he : ‖e‖ ≤ 1) {t : ℝ} (ht : 0 < t) :
    IntegrableOn
      (fun r ↦ (∫ ω : Metric.sphere (0 : E) 1, A (t * r * |inner ℝ (ω : E) e|) ∂μ.toSphere) / r)
      (Set.Ioo (0 : ℝ) 1) volume := by
  let g : ℝ → ℝ := fun r ↦
    ∫ ω : Metric.sphere (0 : E) 1, A (t * r * |inner ℝ (ω : E) e|) ∂μ.toSphere
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := continuousOn_of_dominated (bound := fun _ ↦ A t)
    (fun r _ ↦ (hA.continuous.comp (continuous_const.mul (continuous_abs.comp
      (continuous_subtype_val.inner continuous_const)))).aestronglyMeasurable)
    (fun r hr ↦ ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (hA.nonneg _)]
      have hin := (abs_real_inner_le_norm (ω : E) e).trans
        (by simpa [norm_eq_of_mem_sphere ω] using he)
      exact hA.strictMonoOn_Ici.monotoneOn (mul_nonneg (mul_nonneg ht.le hr.1) (abs_nonneg _))
        ht.le ((mul_le_of_le_one_right (mul_nonneg ht.le hr.1) hin).trans
          (mul_le_of_le_one_right ht.le hr.2)))
    (integrable_const (A t)) (ae_of_all _ fun ω ↦
      (hA.continuous.comp ((continuous_const.mul continuous_id).mul continuous_const)).continuousOn)
  have hcont_Ioc : ContinuousOn (fun r ↦ g r / r) (Set.Ioc 0 1) :=
    (hg_cont.mono Ioc_subset_Icc_self).div continuousOn_id fun _ hr ↦ hr.1.ne'
  refine IntegrableOn.mono_set ((integrableOn_const (C := μ.toSphere.real Set.univ * A t)
    (by simp [Real.volume_Ioc])).mono' (hcont_Ioc.aestronglyMeasurable measurableSet_Ioc) ?_)
    Set.Ioo_subset_Ioc_self
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  rw [Real.norm_of_nonneg (div_nonneg (integral_nonneg fun _ ↦ hA.nonneg _) hr.1.le)]
  have hdiv := (sphere_integral_div_le hA (μ := μ) he (mul_pos ht hr.1)
    (mul_le_of_le_one_right ht.le hr.2)).2
  exact (div_le_div_of_nonneg_right ((div_le_iff₀ (mul_pos ht hr.1)).1 hdiv) hr.1.le).trans_eq
    (by field_simp [ht.ne', hr.1.ne'])

/-- **Sharp lower global equivalence with explicit constant `c_n`** (`CFBS_arxiv.tex`,
`Lemma \ref{lema.A0}`, lines 431–437):
`Real.log 2 * μ.toSphere.real {ω | 1 / 2 ≤ |⟪ω, e⟫|} * A (t / 4) ≤ limitYoungFunc A μ e t`. -/
theorem log_two_mul_sphere_le_limitYoungFunc {A : ℝ → ℝ} (hA : IsNFunction A)
    {μ : Measure E} [μ.IsAddHaarMeasure] {e : E} (he : ‖e‖ = 1) (t : ℝ) :
    Real.log 2 *
        μ.toSphere.real {ω : Metric.sphere (0 : E) 1 | (1 / 2 : ℝ) ≤ |inner ℝ (ω : E) e|} *
        A (t / 4) ≤
      limitYoungFunc A μ e t := by
  by_cases ht0 : t = 0
  · simp [ht0, limitYoungFunc_zero, hA.map_zero]
  have ht_pos : 0 < |t| := abs_pos.2 ht0
  let U : Set (Metric.sphere (0 : E) 1) := {ω | (1 / 2 : ℝ) ≤ |inner ℝ (ω : E) e|}
  have hU_meas : MeasurableSet U :=
    (isClosed_le continuous_const
      (continuous_abs.comp (continuous_subtype_val.inner continuous_const))).measurableSet
  let F : ℝ → ℝ := fun r ↦
    (∫ ω : Metric.sphere (0 : E) 1, A (|t| * r * |inner ℝ (ω : E) e|) ∂μ.toSphere) / r
  have hF_int : IntegrableOn F (Set.Ioo (0 : ℝ) 1) volume :=
    integrableOn_sphere_limitYoungFunc_rescaled_Ioo hA he.le ht_pos
  have hsub : Set.Ioo (1 / 2 : ℝ) 1 ⊆ Set.Ioo (0 : ℝ) 1 :=
    Set.Ioo_subset_Ioo_left (by norm_num)
  have hlow_r : ∀ r ∈ Set.Ioo (1 / 2 : ℝ) 1,
      (μ.toSphere.real U * A (|t| / 4)) * r⁻¹ ≤ F r := fun r hr ↦ by
    have hr_pos : 0 < r := (by norm_num : (0 : ℝ) < 1 / 2).trans hr.1
    have hint_sph := (sphere_integral_div_le hA (μ := μ) he.le (mul_pos ht_pos hr_pos)
      (mul_le_of_le_one_right ht_pos.le hr.2.le)).1
    have hset : μ.toSphere.real U * A (|t| / 4) ≤
        ∫ ω : Metric.sphere (0 : E) 1, A (|t| * r * |inner ℝ (ω : E) e|) ∂μ.toSphere := by
      calc
        μ.toSphere.real U * A (|t| / 4) = ∫ _ in U, A (|t| / 4) ∂μ.toSphere := by
          rw [setIntegral_const, smul_eq_mul]
        _ ≤ ∫ ω in U, A (|t| * r * |inner ℝ (ω : E) e|) ∂μ.toSphere := by
          refine setIntegral_mono_on (integrableOn_const (measure_lt_top _ _).ne)
            hint_sph.integrableOn hU_meas fun ω (hω : (1 / 2 : ℝ) ≤ |inner ℝ (ω : E) e|) ↦ ?_
          refine hA.strictMonoOn_Ici.monotoneOn (div_nonneg ht_pos.le (by norm_num))
            (mul_nonneg (mul_pos ht_pos hr_pos).le (abs_nonneg _)) ?_
          calc
            |t| / 4 = |t| * ((1 / 2 : ℝ) * (1 / 2)) := by ring
            _ ≤ |t| * (r * |inner ℝ (ω : E) e|) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hr.1.le hω (by norm_num) hr_pos.le) ht_pos.le
            _ = |t| * r * |inner ℝ (ω : E) e| := by ring
        _ ≤ ∫ ω : Metric.sphere (0 : E) 1, A (|t| * r * |inner ℝ (ω : E) e|) ∂μ.toSphere :=
          setIntegral_le_integral hint_sph (ae_of_all _ fun _ ↦ hA.nonneg _)
    exact (div_le_div_of_nonneg_right hset hr_pos.le).trans_eq (div_eq_mul_inv _ _)
  have hint_inv : IntegrableOn (fun r : ℝ ↦ r⁻¹) (Set.Ioo (1 / 2 : ℝ) 1) volume :=
    (continuousOn_inv₀.mono fun r (hr : r ∈ Set.Icc (1 / 2 : ℝ) 1) ↦
      (by linarith [hr.1] : r ≠ 0)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hlog2 : ∫ r in Set.Ioo (1 / 2 : ℝ) 1, r⁻¹ = Real.log 2 := by
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1),
      integral_inv_of_pos (by norm_num) zero_lt_one,
      show (1 : ℝ) / (1 / 2) = 2 by norm_num]
  rw [← hA.abs (t / 4),
    show |t / 4| = |t| / 4 by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)],
    limitYoungFunc_eq_integral_Ioo_one hA μ e t]
  calc
    Real.log 2 * μ.toSphere.real U * A (|t| / 4)
        = (μ.toSphere.real U * A (|t| / 4)) * ∫ r in Set.Ioo (1 / 2 : ℝ) 1, r⁻¹ := by
          rw [hlog2]; ring
    _ = ∫ r in Set.Ioo (1 / 2 : ℝ) 1, (μ.toSphere.real U * A (|t| / 4)) * r⁻¹ :=
          (integral_const_mul _ _).symm
    _ ≤ ∫ r in Set.Ioo (1 / 2 : ℝ) 1, F r :=
          setIntegral_mono_on (hint_inv.const_mul _) (hF_int.mono_set hsub)
            measurableSet_Ioo hlow_r
    _ ≤ ∫ r in Set.Ioo (0 : ℝ) 1, F r := by
          refine setIntegral_mono_set hF_int ?_ hsub.eventuallySubset
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
          exact div_nonneg (integral_nonneg fun _ ↦ hA.nonneg _) hr.1.le

/-- **Convexity of `ξ ↦ A₀(‖ξ‖)` on `E`** (`CFBS_arxiv.tex`, `Lemma \ref{lema.A0}`,
lines 431–437). -/
theorem limitYoungFunc_convexOn_norm {A : ℝ → ℝ} (hA : IsNFunction A)
    {μ : Measure E} [μ.IsAddHaarMeasure] {e : E} (he : ‖e‖ = 1) :
    ConvexOn ℝ Set.univ (fun ξ : E ↦ limitYoungFunc A μ e ‖ξ‖) := by
  have heq : (fun ξ : E ↦ limitYoungFunc A μ e ‖ξ‖) = limitYoungFuncVec A μ :=
    funext fun ξ ↦ (limitYoungFuncVec_eq_limitYoungFunc hA he ξ).symm
  rw [heq]
  exact limitYoungFuncVec_convexOn hA

section EquivalenceMem
variable {α F : Type*} [MeasurableSpace α] [SeminormedAddCommGroup F]

private lemma eLuxemburgNorm_le_mul_of_div_le {A B : ℝ → ℝ} {C : ℝ≥0} (hC : 0 < C)
    (hBA : ∀ t : ℝ, B (t / C) ≤ A t) (u : α → F) (ν : Measure α) :
    eLuxemburgNorm (toYoungFunction B) u ν ≤
      (C : ℝ≥0∞) * eLuxemburgNorm (toYoungFunction A) u ν := by
  have hC0 : (C : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hC.ne'
  rw [← ENNReal.inv_mul_le_iff hC0 ENNReal.coe_ne_top, eLuxemburgNorm_def (toYoungFunction A)]
  refine le_iInf₂ fun k hk ↦ le_iInf fun hint ↦ ?_
  have hint' : ∫⁻ x, toYoungFunction B (‖u x‖₊ / (C * k)) ∂ν ≤ 1 := by
    refine (lintegral_mono fun x ↦ ?_).trans hint
    rw [toYoungFunction_apply, toYoungFunction_apply, NNReal.coe_div, NNReal.coe_div,
      NNReal.coe_mul, ← div_div, div_right_comm]
    exact ENNReal.ofReal_le_ofReal (hBA _)
  have hle : eLuxemburgNorm (toYoungFunction B) u ν ≤ ((C * k : ℝ≥0) : ℝ≥0∞) := by
    rw [eLuxemburgNorm_def]
    exact iInf₂_le_of_le (C * k) (mul_pos hC hk) (iInf_le_of_le hint' le_rfl)
  exact (mul_le_mul_of_nonneg_left hle zero_le).trans_eq
    (by rw [ENNReal.coe_mul, ← mul_assoc, ENNReal.inv_mul_cancel hC0 ENNReal.coe_ne_top, one_mul])

/-- **Global `L^A` equivalence under `A ≍ A₀`**. -/
theorem memOrlicz_limitYoungFunc_iff {A : ℝ → ℝ} (hA : IsNFunction A)
    {μ : Measure E} [μ.IsAddHaarMeasure] {e : E} (he : ‖e‖ = 1) {u : α → F} {ν : Measure α} :
    MemOrlicz (toYoungFunction (limitYoungFunc A μ e)) u ν ↔ MemOrlicz (toYoungFunction A) u ν := by
  have h_hi := limitYoungFunc_le_mul (μ := μ) hA he
  obtain ⟨c, hc, h_lo⟩ := exists_pos_mul_le_limitYoungFunc (μ := μ) hA he
  let M : ℝ≥0 := ⟨max (μ.toSphere.real Set.univ) 1, le_trans zero_le_one (le_max_right _ _)⟩
  have hM1 : (1 : ℝ) ≤ M := le_max_right _ _; have hM0 : 0 < M := zero_lt_one.trans_le hM1
  let m : ℝ≥0 := ⟨max c⁻¹ 1, le_trans zero_le_one (le_max_right _ _)⟩
  have hm1 : (1 : ℝ) ≤ m := le_max_right _ _; have hm0 : 0 < m := zero_lt_one.trans_le hm1
  have hle_A₀ : ∀ t : ℝ, limitYoungFunc A μ e (t / M) ≤ A t := fun t ↦ by
    rw [← limitYoungFunc_abs, ← hA.abs t, abs_div, abs_of_pos (show (0 : ℝ) < M from hM0)]
    calc
      limitYoungFunc A μ e (|t| / M) ≤ μ.toSphere.real Set.univ * A (|t| / M) := h_hi _
      _ ≤ (M : ℝ) * A ((M : ℝ)⁻¹ * |t|) := by
          rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (hA.nonneg _)
      _ ≤ (M : ℝ) * ((M : ℝ)⁻¹ * A |t|) := mul_le_mul_of_nonneg_left
          (isNFunction_mul_le_of_le_one hA (inv_nonneg.2 (NNReal.coe_pos.2 hM0).le)
            (inv_le_one_of_one_le₀ hM1) (abs_nonneg t)) (NNReal.coe_pos.2 hM0).le
      _ = A |t| := by field_simp [(NNReal.coe_pos.2 hM0).ne']
  have hle_A : ∀ t : ℝ, A (t / ((4 : ℝ≥0) * m)) ≤ limitYoungFunc A μ e t := fun t ↦ by
    rw [← hA.abs, ← limitYoungFunc_abs, abs_div]; push_cast
    rw [abs_of_pos (mul_pos (by norm_num) (NNReal.coe_pos.2 hm0))]
    have hmc : (m : ℝ)⁻¹ ≤ c :=
      (inv_le_comm₀ (NNReal.coe_pos.2 hm0) hc).2 (show c⁻¹ ≤ (m : ℝ) from le_max_left c⁻¹ 1)
    calc
      A (|t| / (4 * m)) = A ((m : ℝ)⁻¹ * (|t| / 4)) := by
          congr 1; field_simp [(NNReal.coe_pos.2 hm0).ne']
      _ ≤ (m : ℝ)⁻¹ * A (|t| / 4) := isNFunction_mul_le_of_le_one hA
          (inv_nonneg.2 (NNReal.coe_pos.2 hm0).le)
          (inv_le_one_of_one_le₀ hm1) (div_nonneg (abs_nonneg t) (by norm_num))
      _ ≤ c * A (|t| / 4) := mul_le_mul_of_nonneg_right hmc (hA.nonneg _)
      _ ≤ limitYoungFunc A μ e |t| := h_lo |t|
  exact ⟨fun hu ↦ memOrlicz_iff.2 ⟨hu.aestronglyMeasurable,
      (eLuxemburgNorm_le_mul_of_div_le (mul_pos (by norm_num : (0 : ℝ≥0) < 4) hm0)
        hle_A u ν).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hu.eLuxemburgNorm_lt_top)⟩,
    fun hu ↦ memOrlicz_iff.2 ⟨hu.aestronglyMeasurable,
      (eLuxemburgNorm_le_mul_of_div_le hM0 hle_A₀ u ν).trans_lt
        (ENNReal.mul_lt_top ENNReal.coe_lt_top hu.eLuxemburgNorm_lt_top)⟩⟩

/-- **Global `E^A` equivalence under `A ≍ A₀`**. -/
theorem memOrliczHeart_limitYoungFunc_iff {A : ℝ → ℝ} (hA : IsNFunction A)
    {μ : Measure E} [μ.IsAddHaarMeasure] {e : E} (he : ‖e‖ = 1) {u : α → F} {ν : Measure α} :
    MemOrliczHeart (limitYoungFunc A μ e) u ν ↔ MemOrliczHeart A u ν := by
  have h_hi := limitYoungFunc_le_mul (μ := μ) hA he
  obtain ⟨c, hc, h_lo⟩ := exists_pos_mul_le_limitYoungFunc (μ := μ) hA he
  refine ⟨fun hu ↦ ⟨hu.1, fun k hk ↦ ?_⟩, fun hu ↦ ⟨hu.1, fun k hk ↦ ?_⟩⟩
  · have hle : ∫⁻ x, ENNReal.ofReal (A (‖u x‖ / k)) ∂ν ≤ ENNReal.ofReal c⁻¹ *
        ∫⁻ x, ENNReal.ofReal (limitYoungFunc A μ e (‖u x‖ / (k / 4))) ∂ν := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun x ↦ ?_
      rw [← ENNReal.ofReal_mul (inv_nonneg.2 hc.le)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hlo := h_lo (‖u x‖ / (k / 4))
      rw [show (‖u x‖ / (k / 4)) / 4 = ‖u x‖ / k by field_simp [hk.ne']] at hlo
      have hm := mul_le_mul_of_nonneg_left hlo (inv_nonneg.2 hc.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at hm
    exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hu.2 (k / 4) (by positivity)))
  · have hle : ∫⁻ x, ENNReal.ofReal (limitYoungFunc A μ e (‖u x‖ / k)) ∂ν ≤
        ENNReal.ofReal (μ.toSphere.real Set.univ) * ∫⁻ x, ENNReal.ofReal (A (‖u x‖ / k)) ∂ν := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun x ↦ ?_
      rw [Measure.real_def, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_le_ofReal (h_hi (‖u x‖ / k))
    exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hu.2 k hk))

end EquivalenceMem

end GlobalEquivalence

end Papers.arxiv_2502_07568
