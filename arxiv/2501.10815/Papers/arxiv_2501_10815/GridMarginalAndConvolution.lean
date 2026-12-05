module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renato Assunção, Flávio Figueiredo,
   Francisco N. Tinoco Júnior, Léo M. de Sá-Freire, Fábio Silva, "An Interpretable Measure for
   Quantifying Predictive Dependence between Continuous Random Variables -- Extended Version",
   arXiv:2501.10815 (v1), https://arxiv.org/abs/2501.10815. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_10815.Defs

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Grid Marginal Discretization Limit and Difference Convolution Density

This module formalizes the marginal grid discretization limit and the independent-difference
convolution representation for the marginal prediction rate $S_Y$ from Assunção et al.
(`arXiv:2501.10815v1`):

1. **Regular half-open grid bins** (`gridBin`): Borel measurability, floor-index characterization,
   pairwise disjointness, countable partition of $\mathbb{R}$, and Lebesgue volume formulas.
2. **Grid marginal prediction rate** (`gridMarginalRate`, $A(\Delta_y)$): nonnegativity,
   Cauchy–Schwarz upper bound `gridMarginalRate_le_integral_sq`, and zero-mesh convergence
   `tendsto_gridMarginalRate` and `tendsto_gridMarginalRate_marginalDensityY` as $\Delta_y \to 0^+$.
3. **Independent-difference convolution density** (`diffConvDensity`): nonnegativity, Borel
   measurability, pushforward law `hasLaw_sub_withDensity_diffConvDensity` and `HasPDF` for
   $W = Y_1 - Y_2$, zero-evaluation identities $f_W(0) = S_Y = \mathbb{E}[f_Y(Y)]$, and asymptotic
   unbiasedness `tendsto_expectation_empiricalMarginalRate_nhdsGT_zero` of the bootstrap KDE
   marginal rate estimator as bandwidth $h \to 0^+$.

All results are proved under standard Lean axioms.

## Source correspondence

- `main.tex` (`arXiv:2501.10815v1`):
  - Section 3 (lines 204–233, `\eqref{eq:SY}`): `gridBin`, `gridMarginalRate`,
    `gridMarginalRate_le_integral_sq`, `tendsto_gridMarginalRate`, and
    `tendsto_gridMarginalRate_marginalDensityY`.
  - Section 5 (lines 300–306): `diffConvDensity`, `hasLaw_sub_withDensity_diffConvDensity`,
    `diffConvDensity_zero_eq_marginalPredRateY`, `diffConvDensity_zero_eq_integral_comp`, and
    `tendsto_expectation_empiricalMarginalRate_nhdsGT_zero`.
-/

public section

namespace Papers.arxiv_2501_10815

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology Pointwise

section GridBins

/-- Half-open regular grid bin $[k \Delta, (k + 1) \Delta)$ on $\mathbb{R}$. -/
def gridBin (k : ℤ) (Δ : ℝ) : Set ℝ := Set.Ico ((k : ℝ) * Δ) (((k : ℝ) + 1) * Δ)

/-- Function-level unfolding of `gridBin`. -/
lemma gridBin_def (k : ℤ) :
    gridBin k = fun Δ ↦ Set.Ico ((k : ℝ) * Δ) (((k : ℝ) + 1) * Δ) := by rfl

/-- Pointwise evaluation of `gridBin`. -/
@[simp, grind =]
lemma gridBin_apply (k : ℤ) (Δ : ℝ) :
    gridBin k Δ = Set.Ico ((k : ℝ) * Δ) (((k : ℝ) + 1) * Δ) := by rfl

/-- Every `gridBin k Δ` is Borel measurable. -/
lemma measurableSet_gridBin (k : ℤ) (Δ : ℝ) : MeasurableSet (gridBin k Δ) := by
  rw [gridBin_apply]; exact measurableSet_Ico

/-- For `Δ > 0`, `x ∈ gridBin k Δ` if and only if `⌊x / Δ⌋ = k`. -/
lemma mem_gridBin_iff_floor {Δ : ℝ} (hΔ : 0 < Δ) (k : ℤ) (x : ℝ) :
    x ∈ gridBin k Δ ↔ ⌊x / Δ⌋ = k := by
  rw [gridBin_apply, mem_Ico, Int.floor_eq_iff, le_div_iff₀ hΔ, div_lt_iff₀ hΔ]

/-- Every `x : ℝ` belongs to the bin indexed by `⌊x / Δ⌋` when `Δ > 0`. -/
lemma mem_gridBin_floor {Δ : ℝ} (hΔ : 0 < Δ) (x : ℝ) : x ∈ gridBin ⌊x / Δ⌋ Δ :=
  (mem_gridBin_iff_floor hΔ ⌊x / Δ⌋ x).mpr rfl

/-- The bins `(gridBin k Δ)` (`k : ℤ`) are pairwise disjoint when `Δ > 0`. -/
lemma pairwiseDisjoint_gridBin {Δ : ℝ} (hΔ : 0 < Δ) :
    Pairwise (fun j k : ℤ ↦ Disjoint (gridBin j Δ) (gridBin k Δ)) := by
  intro j k hjk
  rw [Set.disjoint_left]
  intro x hxj hxk
  exact hjk (((mem_gridBin_iff_floor hΔ j x).mp hxj).symm.trans
    ((mem_gridBin_iff_floor hΔ k x).mp hxk))

/-- The union of `(gridBin k Δ)` over `k : ℤ` covers `ℝ` when `Δ > 0`. -/
lemma iUnion_gridBin_eq_univ {Δ : ℝ} (hΔ : 0 < Δ) : (⋃ k : ℤ, gridBin k Δ) = Set.univ := by
  ext x
  simp only [mem_iUnion, mem_univ, iff_true]
  exact ⟨⌊x / Δ⌋, mem_gridBin_floor hΔ x⟩

/-- Lebesgue measure of `gridBin k Δ` equals `ENNReal.ofReal Δ`. -/
lemma volume_gridBin (Δ : ℝ) (k : ℤ) :
    volume (gridBin k Δ) = ENNReal.ofReal Δ := by
  rw [gridBin_apply, Real.volume_Ico]
  have hlen : ((k : ℝ) + 1) * Δ - (k : ℝ) * Δ = Δ := by ring
  rw [hlen]

/-- Real Lebesgue measure of `gridBin k Δ` equals `Δ` when `Δ ≥ 0`. -/
lemma volume_real_gridBin {Δ : ℝ} (hΔ : 0 ≤ Δ) (k : ℤ) : volume.real (gridBin k Δ) = Δ := by
  rw [measureReal_def, volume_gridBin, ENNReal.toReal_ofReal hΔ]

/-- Constant functions are integrable over any regular grid bin `gridBin k Δ`. -/
lemma integrableOn_const_gridBin {Δ : ℝ} (k : ℤ) (c : ℝ) :
    IntegrableOn (fun _ : ℝ ↦ c) (gridBin k Δ) volume :=
  integrableOn_const (by rw [volume_gridBin]; exact ENNReal.ofReal_ne_top)

/-- Every compactly supported real-valued function on a normed group has topological support
contained in a closed ball of positive radius around the origin. -/
lemma exists_radius_tsupport_subset {α : Type*} [NormedAddCommGroup α] {φ : α → ℝ}
    (hsupp : HasCompactSupport φ) : ∃ R : ℝ, 0 < R ∧ tsupport φ ⊆ Metric.closedBall 0 R := by
  obtain ⟨r, hr⟩ := hsupp.isBounded.subset_closedBall 0
  refine ⟨max r 1, lt_of_lt_of_le zero_lt_one (le_max_right r 1), ?_⟩
  exact hr.trans (Metric.closedBall_subset_closedBall (le_max_left r 1))

/-- Borel measurability of `marginalDensityX f` for jointly measurable `f`. -/
lemma measurable_marginalDensityX {f : ℝ → ℝ → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (marginalDensityX f) := by
  rw [marginalDensityX_def]
  exact hf.stronglyMeasurable.integral_prod_right'.measurable

/-- Borel measurability of `marginalDensityY f` for jointly measurable `f`. -/
lemma measurable_marginalDensityY {f : ℝ → ℝ → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (marginalDensityY f) := by
  rw [marginalDensityY_def]
  exact hf.stronglyMeasurable.integral_prod_left'.measurable

end GridBins

section GridMarginalRate

/-- Grid-discretized marginal prediction rate
$A(\Delta_y) = \Delta_y^{-1} \sum_{k \in \mathbb{Z}} (\int_{\mathrm{bin}_k(\Delta_y)} g(y)\,dy)^2$.
-/
noncomputable def gridMarginalRate (g : ℝ → ℝ) (Δ : ℝ) : ℝ :=
  Δ⁻¹ * ∑' k : ℤ, (∫ y in gridBin k Δ, g y) ^ 2

/-- Function-level unfolding of `gridMarginalRate`. -/
lemma gridMarginalRate_def (g : ℝ → ℝ) :
    gridMarginalRate g = fun Δ ↦ Δ⁻¹ * ∑' k : ℤ, (∫ y in gridBin k Δ, g y) ^ 2 := by rfl

/-- Pointwise evaluation of `gridMarginalRate`. -/
@[simp, grind =]
lemma gridMarginalRate_apply (g : ℝ → ℝ) (Δ : ℝ) :
    gridMarginalRate g Δ = Δ⁻¹ * ∑' k : ℤ, (∫ y in gridBin k Δ, g y) ^ 2 := by rfl

/-- `gridMarginalRate g Δ` is nonnegative whenever `0 ≤ Δ`. -/
theorem gridMarginalRate_nonneg (g : ℝ → ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    0 ≤ gridMarginalRate g Δ := by
  rw [gridMarginalRate_apply]
  exact mul_nonneg (inv_nonneg.mpr hΔ) (tsum_nonneg fun _ ↦ sq_nonneg _)

private lemma setIntegral_sub_binAvg_sq {g : ℝ → ℝ} {Δ : ℝ} (hΔ : 0 < Δ) (k : ℤ)
    (hg_on : IntegrableOn g (gridBin k Δ) volume)
    (hg2_on : IntegrableOn (fun y ↦ g y ^ 2) (gridBin k Δ) volume) :
    ∫ y in gridBin k Δ, (g y - Δ⁻¹ * ∫ z in gridBin k Δ, g z) ^ 2 =
      (∫ y in gridBin k Δ, g y ^ 2) - Δ⁻¹ * (∫ y in gridBin k Δ, g y) ^ 2 := by
  let c : ℝ := Δ⁻¹ * ∫ z in gridBin k Δ, g z
  have hlin : (fun y ↦ (g y - c) ^ 2) = fun y ↦ (g y ^ 2 - 2 * c * g y) + c ^ 2 := by
    funext y; ring
  have hc_on : IntegrableOn (fun _ : ℝ ↦ c ^ 2) (gridBin k Δ) volume :=
    integrableOn_const_gridBin k (c ^ 2)
  have h2cg_on : IntegrableOn (fun y ↦ 2 * c * g y) (gridBin k Δ) volume := hg_on.const_mul (2 * c)
  have hsub_on : IntegrableOn (fun y ↦ g y ^ 2 - 2 * c * g y) (gridBin k Δ) volume :=
    hg2_on.sub h2cg_on
  have hsub_eq : ∫ y in gridBin k Δ, (g y ^ 2 - 2 * c * g y) =
      (∫ y in gridBin k Δ, g y ^ 2) - 2 * c * ∫ y in gridBin k Δ, g y := by
    rw [integral_sub hg2_on h2cg_on, integral_const_mul]
  rw [hlin, integral_add hsub_on hc_on, hsub_eq,
    setIntegral_const, smul_eq_mul, volume_real_gridBin hΔ.le k]
  dsimp only [c]; field_simp [hΔ.ne']; ring

private lemma inv_mul_sq_setIntegral_gridBin_le {g : ℝ → ℝ} {Δ : ℝ} (hΔ : 0 < Δ) (k : ℤ)
    (hg2_on : IntegrableOn (fun y ↦ g y ^ 2) (gridBin k Δ) volume) :
    Δ⁻¹ * (∫ y in gridBin k Δ, g y) ^ 2 ≤ ∫ y in gridBin k Δ, g y ^ 2 := by
  by_cases hg_on : IntegrableOn g (gridBin k Δ) volume
  · have hnn : 0 ≤ ∫ y in gridBin k Δ, (g y - Δ⁻¹ * ∫ z in gridBin k Δ, g z) ^ 2 :=
      setIntegral_nonneg (measurableSet_gridBin k Δ) fun y _ ↦ sq_nonneg _
    linarith [setIntegral_sub_binAvg_sq hΔ k hg_on hg2_on]
  · rw [integral_undef hg_on, sq, mul_zero, mul_zero]
    exact setIntegral_nonneg (measurableSet_gridBin k Δ) fun y _ ↦ sq_nonneg _

/-- Upper bound $A(\Delta_y) \le \int_{\mathbb{R}} g(y)^2\,dy$ for `Δ > 0` and
$g \in L^2(\mathbb{R})$, proved by Cauchy–Schwarz on each bin and countable additivity. -/
theorem gridMarginalRate_le_integral_sq {g : ℝ → ℝ} (hg2 : Integrable (fun y ↦ g y ^ 2) volume)
    {Δ : ℝ} (hΔ : 0 < Δ) : gridMarginalRate g Δ ≤ ∫ y, g y ^ 2 := by
  have hsum_sq : HasSum (fun k : ℤ ↦ ∫ y in gridBin k Δ, g y ^ 2) (∫ y, g y ^ 2) := by
    have h := hasSum_integral_iUnion (fun k ↦ measurableSet_gridBin k Δ)
      (pairwiseDisjoint_gridBin hΔ) hg2.integrableOn
    rwa [iUnion_gridBin_eq_univ hΔ, setIntegral_univ] at h
  have hle_bin : ∀ k : ℤ, Δ⁻¹ * (∫ y in gridBin k Δ, g y) ^ 2 ≤ ∫ y in gridBin k Δ, g y ^ 2 :=
    fun k ↦ inv_mul_sq_setIntegral_gridBin_le hΔ k hg2.integrableOn
  have hsum_bin : Summable (fun k : ℤ ↦ Δ⁻¹ * (∫ y in gridBin k Δ, g y) ^ 2) :=
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (inv_nonneg.mpr hΔ.le) (sq_nonneg _))
      hle_bin hsum_sq.summable
  rw [gridMarginalRate_apply, ← tsum_mul_left]
  exact (hsum_bin.tsum_le_tsum hle_bin hsum_sq.summable).trans_eq hsum_sq.tsum_eq

/-- Marginal specialization: `gridMarginalRate (marginalDensityY f) Δ ≤ marginalPredRateY f`. -/
theorem gridMarginalRate_marginalDensityY_le_marginalPredRateY {f : ℝ → ℝ → ℝ}
    (hsq : Integrable (fun y ↦ marginalDensityY f y ^ 2) volume) {Δ : ℝ} (hΔ : 0 < Δ) :
    gridMarginalRate (marginalDensityY f) Δ ≤ marginalPredRateY f := by
  rw [marginalPredRateY_def]
  exact gridMarginalRate_le_integral_sq hsq hΔ

/-- Zero-mesh limit $A(\Delta_y) \to \int_{\mathbb{R}} g(y)^2\,dy$ as $\Delta_y \to 0^+$ for
continuous compactly supported $g$. -/
theorem tendsto_gridMarginalRate {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_supp : HasCompactSupport g) :
    Tendsto (gridMarginalRate g) (𝓝[>] 0) (𝓝 (∫ y, g y ^ 2)) := by
  have hg2_cont : Continuous (fun y ↦ g y ^ 2) := hg_cont.pow 2
  have hg2_supp : HasCompactSupport (fun y ↦ g y ^ 2) :=
    HasCompactSupport.of_support_subset_isCompact hg_supp.isCompact fun y hy ↦
      subset_tsupport g (by
        rw [Function.mem_support] at hy ⊢
        intro h0
        exact hy (by rw [h0, zero_pow two_ne_zero]))
  have hg_int : Integrable g volume := hg_cont.integrable_of_hasCompactSupport hg_supp
  have hg2_int : Integrable (fun y ↦ g y ^ 2) volume :=
    hg2_cont.integrable_of_hasCompactSupport hg2_supp
  obtain ⟨R, _, hR_sub⟩ := exists_radius_tsupport_subset hg_supp
  have hR_Icc : tsupport g ⊆ Icc (-R) R := by
    intro y hy
    have hball : dist y 0 ≤ R := hR_sub hy
    rw [Real.dist_eq, sub_zero, abs_le] at hball
    exact hball
  have hg_zero_out : ∀ y, y ∉ Icc (-R) R → g y = 0 := fun y hy ↦
    image_eq_zero_of_notMem_tsupport (fun hmem ↦ hy (hR_Icc hmem))
  have h_uc : UniformContinuousOn g (Icc (-R - 1) (R + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg_cont.continuousOn
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · let ε : ℝ := (∫ y, g y ^ 2) - a
    have hε : 0 < ε := sub_pos.mpr ha
    obtain ⟨δ, hδ_pos, hδ_sq⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ^ 2 * (2 * (R + 1)) < ε := by
      refine ⟨Real.sqrt (ε / (4 * (R + 1))), Real.sqrt_pos.mpr (by positivity), ?_⟩
      rw [Real.sq_sqrt (by positivity)]
      have : ε / (4 * (R + 1)) * (2 * (R + 1)) = ε / 2 := by field_simp; ring
      linarith
    obtain ⟨η, hη_pos, hη_uc⟩ := Metric.uniformContinuousOn_iff.mp h_uc δ hδ_pos
    have hmem : Ioo (0 : ℝ) (min η 1) ∈ 𝓝[>] (0 : ℝ) :=
      Ioo_mem_nhdsGT (lt_min hη_pos zero_lt_one)
    filter_upwards [hmem] with Δ ⟨hΔ_pos, hΔ_lt⟩
    have hΔ_lt_η : Δ < η := lt_of_lt_of_le hΔ_lt (min_le_left _ _)
    have hΔ_lt_one : Δ < 1 := lt_of_lt_of_le hΔ_lt (min_le_right _ _)
    let bound : ℝ → ℝ := (Icc (-R - 1) (R + 1)).indicator (fun _ ↦ δ ^ 2)
    have hbound_int : Integrable bound volume :=
      (integrableOn_const (by
        rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).integrable_indicator measurableSet_Icc
    have hbound_val : ∫ y, bound y = δ ^ 2 * (2 * (R + 1)) := by
      rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
        Real.volume_real_Icc_of_le (by linarith)]
      ring
    have h_diff_bin : ∀ k : ℤ,
        (∫ y in gridBin k Δ, g y ^ 2) - Δ⁻¹ * (∫ y in gridBin k Δ, g y) ^ 2 ≤
          ∫ y in gridBin k Δ, bound y := by
      intro k
      by_cases hne : (gridBin k Δ ∩ Icc (-R) R).Nonempty
      · obtain ⟨y₀, hy₀_bin, hy₀_Icc⟩ := hne
        have hsub : gridBin k Δ ⊆ Icc (-R - 1) (R + 1) := by
          intro y hy
          rw [gridBin_apply, mem_Ico] at hy hy₀_bin
          rw [mem_Icc] at hy₀_Icc ⊢
          exact ⟨by linarith, by linarith⟩
        have hosc : ∀ y z, y ∈ gridBin k Δ → z ∈ gridBin k Δ → |g y - g z| ≤ δ := by
          intro y z hy hz
          have hdist : dist y z < η := by
            rw [gridBin_apply, mem_Ico] at hy hz
            rw [Real.dist_eq, abs_lt]
            exact ⟨by linarith, by linarith⟩
          exact (hη_uc y (hsub hy) z (hsub hz) hdist).le
        have hbin_err : ∀ y ∈ gridBin k Δ,
            (g y - Δ⁻¹ * ∫ z in gridBin k Δ, g z) ^ 2 ≤ δ ^ 2 := by
          intro y hy
          have h_id : g y - Δ⁻¹ * ∫ z in gridBin k Δ, g z =
              Δ⁻¹ * ∫ z in gridBin k Δ, (g y - g z) := by
            rw [integral_sub (integrableOn_const_gridBin k (g y)) hg_int.integrableOn,
              setIntegral_const, smul_eq_mul, volume_real_gridBin hΔ_pos.le k]
            field_simp [hΔ_pos.ne']
          have h_abs : |g y - Δ⁻¹ * ∫ z in gridBin k Δ, g z| ≤ δ := by
            rw [h_id, abs_mul, abs_of_nonneg (inv_nonneg.mpr hΔ_pos.le)]
            have h1 : |∫ z in gridBin k Δ, (g y - g z)| ≤ ∫ z in gridBin k Δ, |g y - g z| := by
              simpa only [Real.norm_eq_abs] using
                norm_integral_le_integral_norm (fun z ↦ g y - g z)
            have h2 : ∫ z in gridBin k Δ, |g y - g z| ≤ ∫ _ in gridBin k Δ, δ :=
              setIntegral_mono_on
                ((integrableOn_const_gridBin k (g y)).sub hg_int.integrableOn).abs
                (integrableOn_const_gridBin k δ) (measurableSet_gridBin k Δ)
                fun z hz ↦ hosc y z hy hz
            have h3 : ∫ _ in gridBin k Δ, δ = Δ * δ := by
              rw [setIntegral_const, smul_eq_mul, volume_real_gridBin hΔ_pos.le k]
            calc Δ⁻¹ * |∫ z in gridBin k Δ, (g y - g z)|
                ≤ Δ⁻¹ * (Δ * δ) := mul_le_mul_of_nonneg_left (h1.trans (h2.trans_eq h3))
                    (inv_nonneg.mpr hΔ_pos.le)
              _ = δ := by field_simp [hΔ_pos.ne']
          calc (g y - Δ⁻¹ * ∫ z in gridBin k Δ, g z) ^ 2
              = |g y - Δ⁻¹ * ∫ z in gridBin k Δ, g z| ^ 2 := (sq_abs _).symm
            _ ≤ δ ^ 2 := sq_le_sq'
                (by linarith [abs_nonneg (g y - Δ⁻¹ * ∫ z in gridBin k Δ, g z)]) h_abs
        rw [← setIntegral_sub_binAvg_sq hΔ_pos k hg_int.integrableOn hg2_int.integrableOn]
        have herr_on : IntegrableOn
            (fun y ↦ (g y - Δ⁻¹ * ∫ z in gridBin k Δ, g z) ^ 2) (gridBin k Δ) volume :=
          ((hg_cont.sub continuous_const).pow 2).integrableOn_Icc.mono_set
            (by rw [gridBin_apply]; exact Ico_subset_Icc_self)
        refine setIntegral_mono_on herr_on hbound_int.integrableOn (measurableSet_gridBin k Δ) ?_
        intro y hy
        dsimp only [bound]
        rw [indicator_of_mem (hsub hy)]
        exact hbin_err y hy
      · have hzero : ∀ y ∈ gridBin k Δ, g y = 0 := fun y hy ↦
          hg_zero_out y fun hy_Icc ↦ hne ⟨y, hy, hy_Icc⟩
        have h1 : ∫ y in gridBin k Δ, g y = 0 := setIntegral_eq_zero_of_forall_eq_zero hzero
        have h2 : ∫ y in gridBin k Δ, g y ^ 2 = 0 :=
          setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by
            rw [hzero y hy, zero_pow two_ne_zero]
        rw [h1, h2, zero_pow two_ne_zero, mul_zero, sub_zero]
        exact setIntegral_nonneg (measurableSet_gridBin k Δ) fun y _ ↦
          indicator_nonneg (fun _ _ ↦ sq_nonneg _) y
    have hsum_g2 : HasSum (fun k : ℤ ↦ ∫ y in gridBin k Δ, g y ^ 2) (∫ y, g y ^ 2) := by
      have h := hasSum_integral_iUnion (fun k ↦ measurableSet_gridBin k Δ)
        (pairwiseDisjoint_gridBin hΔ_pos) hg2_int.integrableOn
      rwa [iUnion_gridBin_eq_univ hΔ_pos, setIntegral_univ] at h
    have hsum_bin : Summable (fun k : ℤ ↦ Δ⁻¹ * (∫ y in gridBin k Δ, g y) ^ 2) :=
      Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (inv_nonneg.mpr hΔ_pos.le) (sq_nonneg _))
        (fun k ↦ inv_mul_sq_setIntegral_gridBin_le hΔ_pos k hg2_int.integrableOn) hsum_g2.summable
    have hsum_diff : HasSum
        (fun k : ℤ ↦ (∫ y in gridBin k Δ, g y ^ 2) - Δ⁻¹ * (∫ y in gridBin k Δ, g y) ^ 2)
        ((∫ y, g y ^ 2) - gridMarginalRate g Δ) := by
      rw [gridMarginalRate_apply, ← tsum_mul_left]
      exact hsum_g2.sub hsum_bin.hasSum
    have hsum_bnd : HasSum (fun k : ℤ ↦ ∫ y in gridBin k Δ, bound y) (∫ y, bound y) := by
      have h := hasSum_integral_iUnion (fun k ↦ measurableSet_gridBin k Δ)
        (pairwiseDisjoint_gridBin hΔ_pos) hbound_int.integrableOn
      rwa [iUnion_gridBin_eq_univ hΔ_pos, setIntegral_univ] at h
    have hdiff_le : (∫ y, g y ^ 2) - gridMarginalRate g Δ ≤ δ ^ 2 * (2 * (R + 1)) := by
      rw [← hsum_diff.tsum_eq, ← hbound_val, ← hsum_bnd.tsum_eq]
      exact hsum_diff.summable.tsum_le_tsum h_diff_bin hsum_bnd.summable
    linarith
  · filter_upwards [self_mem_nhdsWithin] with Δ hΔ
    exact lt_of_le_of_lt (gridMarginalRate_le_integral_sq hg2_int hΔ) hb

/-- Zero-mesh convergence of the marginal grid rate `gridMarginalRate (marginalDensityY f)` to the
marginal prediction rate `marginalPredRateY f` as $\Delta_y \to 0^+$ when `marginalDensityY f` is
continuous and compactly supported. -/
theorem tendsto_gridMarginalRate_marginalDensityY {f : ℝ → ℝ → ℝ}
    (hfY_cont : Continuous (marginalDensityY f))
    (hfY_supp : HasCompactSupport (marginalDensityY f)) :
    Tendsto (gridMarginalRate (marginalDensityY f)) (𝓝[>] 0) (𝓝 (marginalPredRateY f)) := by
  rw [marginalPredRateY_def]
  exact tendsto_gridMarginalRate hfY_cont hfY_supp

end GridMarginalRate

section DiffConvolution

/-- Difference convolution density $f_W(w) = \int_{\mathbb{R}} f_Y(y - w) f_Y(y)\,dy$ for an
independent difference $W = Y_1 - Y_2$. -/
noncomputable def diffConvDensity (fY : ℝ → ℝ) (w : ℝ) : ℝ :=
  ∫ y, fY (y - w) * fY y

/-- Function-level unfolding of `diffConvDensity`. -/
lemma diffConvDensity_def (fY : ℝ → ℝ) :
    diffConvDensity fY = fun w ↦ ∫ y, fY (y - w) * fY y := by rfl

/-- Pointwise evaluation of `diffConvDensity`. -/
@[simp, grind =]
lemma diffConvDensity_apply (fY : ℝ → ℝ) (w : ℝ) :
    diffConvDensity fY w = ∫ y, fY (y - w) * fY y := by rfl

/-- `diffConvDensity fY w` is nonnegative whenever `fY ≥ 0`. -/
theorem diffConvDensity_nonneg {fY : ℝ → ℝ} (hfY : ∀ y, 0 ≤ fY y) (w : ℝ) :
    0 ≤ diffConvDensity fY w := by
  rw [diffConvDensity_apply]
  exact integral_nonneg fun y ↦ mul_nonneg (hfY (y - w)) (hfY y)

/-- At `w = 0`, `diffConvDensity fY 0 = ∫ y, fY y ^ 2`. -/
theorem diffConvDensity_zero (fY : ℝ → ℝ) : diffConvDensity fY 0 = ∫ y, fY y ^ 2 := by
  rw [diffConvDensity_apply]
  simp_rw [sub_zero, ← sq]

/-- At `w = 0`, `diffConvDensity (marginalDensityY f) 0 = marginalPredRateY f`. -/
theorem diffConvDensity_zero_eq_marginalPredRateY (f : ℝ → ℝ → ℝ) :
    diffConvDensity (marginalDensityY f) 0 = marginalPredRateY f := by
  rw [diffConvDensity_zero, marginalPredRateY_def]

/-- Borel measurability of `diffConvDensity fY` when `fY` is measurable. -/
theorem measurable_diffConvDensity {fY : ℝ → ℝ} (hfY : Measurable fY) :
    Measurable (diffConvDensity fY) := by
  rw [diffConvDensity_def]
  have hm : Measurable (fun p : ℝ × ℝ ↦ fY (p.2 - p.1) * fY p.2) :=
    (hfY.comp (measurable_snd.sub measurable_fst)).mul (hfY.comp measurable_snd)
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

/-- For independent random variables $Y_1, Y_2$ with common Lebesgue density $f_Y$, the difference
$W = Y_1 - Y_2$ has law `volume.withDensity (fun w ↦ ENNReal.ofReal (diffConvDensity fY w))`. -/
theorem hasLaw_sub_withDensity_diffConvDensity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y₁ Y₂ : Ω → ℝ} (hind : IndepFun Y₁ Y₂ P)
    (hY₁ : Measurable Y₁) (hY₂ : Measurable Y₂) {fY : ℝ → ℝ} (hfY_meas : Measurable fY)
    (hfY_nn : ∀ y, 0 ≤ fY y)
    (hlaw₁ : P.map Y₁ = volume.withDensity (fun y ↦ ENNReal.ofReal (fY y)))
    (hlaw₂ : P.map Y₂ = volume.withDensity (fun y ↦ ENNReal.ofReal (fY y))) :
    P.map (fun ω ↦ Y₁ ω - Y₂ ω) =
      volume.withDensity (fun w ↦ ENNReal.ofReal (diffConvDensity fY w)) := by
  have hone : ∫⁻ y, ENNReal.ofReal (fY y) = 1 := by
    have h1 : (P.map Y₁) univ = 1 := by
      rw [Measure.map_apply hY₁ MeasurableSet.univ, preimage_univ, measure_univ]
    rwa [hlaw₁, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
  have hprod_law : P.map (fun ω ↦ (Y₁ ω, Y₂ ω)) = (P.map Y₁).prod (P.map Y₂) :=
    (indepFun_iff_map_prod_eq_prod_map_map hY₁.aemeasurable hY₂.aemeasurable).mp hind
  have hm_prod_fY : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (fY (p.2 - p.1) * fY p.2)) :=
    ((hfY_meas.comp (measurable_snd.sub measurable_fst)).mul
      (hfY_meas.comp measurable_snd)).ennreal_ofReal
  have hm_conv_enn : Measurable (fun w : ℝ ↦ ∫⁻ y, ENNReal.ofReal (fY (y - w) * fY y)) :=
    Measurable.lintegral_prod_right' hm_prod_fY
  have htonelli : ∫⁻ w, (∫⁻ y, ENNReal.ofReal (fY (y - w) * fY y)) = 1 := by
    rw [← lintegral_prod _ hm_prod_fY.aemeasurable, ← Measure.volume_eq_prod]
    rw [Measure.volume_eq_prod, lintegral_prod_symm _ hm_prod_fY.aemeasurable]
    have h_inner : ∀ y : ℝ, (∫⁻ w, ENNReal.ofReal (fY (y - w) * fY y)) =
        ENNReal.ofReal (fY y) := fun y ↦ by
      have h1 : ∀ w, ENNReal.ofReal (fY (y - w) * fY y) =
          ENNReal.ofReal (fY (y - w)) * ENNReal.ofReal (fY y) := fun w ↦
        ENNReal.ofReal_mul (hfY_nn (y - w))
      simp_rw [h1]
      have hm_sub_y : Measurable fun w : ℝ ↦ ENNReal.ofReal (fY (y - w)) :=
        (hfY_meas.comp (measurable_const.sub measurable_id)).ennreal_ofReal
      rw [lintegral_mul_const _ hm_sub_y,
        lintegral_sub_left_eq_self (fun u ↦ ENNReal.ofReal (fY u)) y, hone, one_mul]
    simp_rw [h_inner, hone]
  have hae_lt_top : ∀ᵐ w ∂volume, ∫⁻ y, ENNReal.ofReal (fY (y - w) * fY y) < ⊤ :=
    ae_lt_top hm_conv_enn (htonelli ▸ ENNReal.one_ne_top)
  have hae_conv : ∀ᵐ w ∂volume,
      (∫⁻ y, ENNReal.ofReal (fY (y - w) * fY y)) = ENNReal.ofReal (diffConvDensity fY w) := by
    filter_upwards [hae_lt_top] with w hw
    have hint_w : Integrable (fun y ↦ fY (y - w) * fY y) volume := by
      refine ⟨((hfY_meas.comp (measurable_id.sub measurable_const)).mul
        hfY_meas).aestronglyMeasurable, ?_⟩
      rwa [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun y ↦
        mul_nonneg (hfY_nn (y - w)) (hfY_nn y))]
    rw [diffConvDensity_apply]
    exact (ofReal_integral_eq_lintegral_ofReal hint_w
      (Eventually.of_forall fun y ↦ mul_nonneg (hfY_nn (y - w)) (hfY_nn y))).symm
  refine Measure.ext fun B hB ↦ ?_
  have hcomp : (fun ω ↦ Y₁ ω - Y₂ ω) = (fun p : ℝ × ℝ ↦ p.1 - p.2) ∘ (fun ω ↦ (Y₁ ω, Y₂ ω)) :=
    rfl
  have hm_sub : Measurable (fun p : ℝ × ℝ ↦ p.1 - p.2) := measurable_fst.sub measurable_snd
  rw [hcomp, ← Measure.map_map hm_sub (hY₁.prodMk hY₂), hprod_law,
    Measure.map_apply hm_sub hB, withDensity_apply _ hB]
  have hS : MeasurableSet ((fun p : ℝ × ℝ ↦ p.1 - p.2) ⁻¹' B) := hm_sub hB
  have : SFinite (P.map Y₁) := inferInstance
  have : SFinite (P.map Y₂) := inferInstance
  rw [Measure.prod_apply_symm hS]
  have h_out : ∀ y₂, (P.map Y₁) {y₁ | y₁ - y₂ ∈ B} =
      ∫⁻ w in B, ENNReal.ofReal (fY (w + y₂)) := fun y₂ ↦ by
    have hpre_meas : MeasurableSet ((fun y₁ : ℝ ↦ y₁ - y₂) ⁻¹' B) :=
      (measurable_id.sub measurable_const) hB
    have hpre_eq : {y₁ : ℝ | y₁ - y₂ ∈ B} = (fun y₁ : ℝ ↦ y₁ - y₂) ⁻¹' B := rfl
    rw [hpre_eq, hlaw₁, withDensity_apply _ hpre_meas, ← lintegral_indicator hpre_meas]
    have hind_eq : ((fun y₁ : ℝ ↦ y₁ - y₂) ⁻¹' B).indicator (fun y₁ ↦ ENNReal.ofReal (fY y₁)) =
        fun y₁ ↦ B.indicator (fun w ↦ ENNReal.ofReal (fY (w + y₂))) (y₁ - y₂) := by
      ext y₁
      by_cases hy : y₁ - y₂ ∈ B
      · rw [indicator_of_mem (show y₁ ∈ (fun y₁ ↦ y₁ - y₂) ⁻¹' B from hy), indicator_of_mem hy,
          sub_add_cancel]
      · rw [indicator_of_notMem (show y₁ ∉ (fun y₁ ↦ y₁ - y₂) ⁻¹' B from hy),
          indicator_of_notMem hy]
    rw [hind_eq,
      lintegral_sub_right_eq_self (fun w ↦ B.indicator (fun w ↦ ENNReal.ofReal (fY (w + y₂))) w) y₂,
      lintegral_indicator hB]
  have h_out_congr :
      (∫⁻ y₂, (P.map Y₁) ((fun x ↦ (x, y₂)) ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 - p.2) ⁻¹' B)) ∂P.map Y₂) =
        ∫⁻ y₂, (∫⁻ w in B, ENNReal.ofReal (fY (w + y₂))) ∂P.map Y₂ :=
    lintegral_congr fun y₂ ↦ h_out y₂
  rw [h_out_congr, hlaw₂,
    lintegral_withDensity_eq_lintegral_mul₀ hfY_meas.ennreal_ofReal.aemeasurable]
  swap
  · have hm_B : Measurable (fun p : ℝ × ℝ ↦
        B.indicator (fun w ↦ ENNReal.ofReal (fY (w + p.1))) p.2) := by
      have : (fun p : ℝ × ℝ ↦ B.indicator (fun w ↦ ENNReal.ofReal (fY (w + p.1))) p.2) =
          (univ ×ˢ B).indicator (fun p : ℝ × ℝ ↦ ENNReal.ofReal (fY (p.2 + p.1))) := by
        ext ⟨y₂, w⟩
        by_cases hw : w ∈ B
        · rw [indicator_of_mem hw,
            indicator_of_mem (show (y₂, w) ∈ (univ : Set ℝ) ×ˢ B from ⟨trivial, hw⟩)]
        · rw [indicator_of_notMem hw,
            indicator_of_notMem (show (y₂, w) ∉ (univ : Set ℝ) ×ˢ B from fun hm ↦ hw hm.2)]
      rw [this]
      exact (hfY_meas.comp (measurable_snd.add measurable_fst)).ennreal_ofReal.indicator
        (MeasurableSet.univ.prod hB)
    simpa only [lintegral_indicator hB] using hm_B.lintegral_prod_right'.aemeasurable
  have h_swap : (∫⁻ y₂, ENNReal.ofReal (fY y₂) * ∫⁻ w in B, ENNReal.ofReal (fY (w + y₂))) =
      ∫⁻ y₂, ∫⁻ w in B, ENNReal.ofReal (fY (w + y₂)) * ENNReal.ofReal (fY y₂) := by
    refine lintegral_congr fun y₂ ↦ ?_
    have hm_w : Measurable fun w : ℝ ↦ ENNReal.ofReal (fY (w + y₂)) :=
      (hfY_meas.comp (measurable_id.add measurable_const)).ennreal_ofReal
    rw [mul_comm, ← lintegral_mul_const _ hm_w]
  dsimp only [Pi.mul_apply]
  rw [h_swap, lintegral_lintegral_swap]
  · refine setLIntegral_congr_fun_ae hB ?_
    filter_upwards [hae_conv] with w hw _
    rw [← hw, ← lintegral_add_left_eq_self (fun y ↦ ENNReal.ofReal (fY (y - w) * fY y)) w]
    refine lintegral_congr fun y₂ ↦ ?_
    rw [add_sub_cancel_left, ENNReal.ofReal_mul (hfY_nn y₂), mul_comm]
  · have hm_int : Measurable (fun p : ℝ × ℝ ↦
        ENNReal.ofReal (fY (p.2 + p.1)) * ENNReal.ofReal (fY p.1)) :=
      ((hfY_meas.comp (measurable_snd.add measurable_fst)).ennreal_ofReal).mul
        (hfY_meas.comp measurable_fst).ennreal_ofReal
    exact hm_int.aemeasurable

/-- Independent difference $W = Y_1 - Y_2$ admits a Lebesgue probability density (`HasPDF`). -/
theorem hasPDF_sub_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y₁ Y₂ : Ω → ℝ} (hind : IndepFun Y₁ Y₂ P)
    (hY₁ : Measurable Y₁) (hY₂ : Measurable Y₂) {fY : ℝ → ℝ} (hfY_meas : Measurable fY)
    (hfY_nn : ∀ y, 0 ≤ fY y)
    (hlaw₁ : P.map Y₁ = volume.withDensity (fun y ↦ ENNReal.ofReal (fY y)))
    (hlaw₂ : P.map Y₂ = volume.withDensity (fun y ↦ ENNReal.ofReal (fY y))) :
    HasPDF (fun ω ↦ Y₁ ω - Y₂ ω) P volume :=
  hasPDF_of_map_eq_withDensity (hY₁.sub hY₂).aemeasurable _
    (measurable_diffConvDensity hfY_meas).ennreal_ofReal.aemeasurable
    (hasLaw_sub_withDensity_diffConvDensity hind hY₁ hY₂ hfY_meas hfY_nn hlaw₁ hlaw₂)

/-- Convolution at zero equals expected marginal density: $f_W(0) = S_Y = \mathbb{E}[f_Y(Y)]$. -/
theorem diffConvDensity_zero_eq_integral_comp {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → ℝ}
    {P : Measure Ω} {f : ℝ → ℝ → ℝ} [IsProbabilityMeasure P] (h : HasBivariatePDF X Y P f) :
    diffConvDensity (marginalDensityY f) 0 = ∫ ω, marginalDensityY f (Y ω) ∂P := by
  have hm_fY : Measurable (marginalDensityY f) := measurable_marginalDensityY h.measurable_uncurry
  rw [diffConvDensity_zero, ← integral_map h.measurable_right.aemeasurable
    hm_fY.stronglyMeasurable.aestronglyMeasurable, h.map_snd_eq_withDensity]
  simp_rw [← marginalDensityY_apply]
  rw [TauCeti.Probability.integral_withDensity_ofReal hm_fY.aemeasurable
    (Eventually.of_forall (marginalDensityY_nonneg h.nonneg))]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [smul_eq_mul, sq]

/-- Asymptotic unbiasedness of the paired-difference KDE marginal prediction rate estimator: for a
nonempty finite family of independent pairs $(Y_{1,i}, Y_{2,i})$ with common marginal density
`marginalDensityY f`, if `diffConvDensity (marginalDensityY f)` is bounded above and continuous at
$0$ and $K$ is a probability density kernel, then
$\mathbb{E}[\hat{S}_Y(h)] \to S_Y$ as bandwidth $h \to 0^+$. -/
theorem tendsto_expectation_empiricalMarginalRate_nhdsGT_zero
    {Ω κ : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype κ] [Nonempty κ] {Y₁ Y₂ : κ → Ω → ℝ}
    (hY₁ : ∀ i, Measurable (Y₁ i)) (hY₂ : ∀ i, Measurable (Y₂ i))
    (hind : ∀ i, IndepFun (Y₁ i) (Y₂ i) P)
    {f : ℝ → ℝ → ℝ} (hfY_meas : Measurable (marginalDensityY f))
    (hfY_nn : ∀ y, 0 ≤ marginalDensityY f y)
    (hlaw₁ : ∀ i,
      P.map (Y₁ i) = volume.withDensity (fun y ↦ ENNReal.ofReal (marginalDensityY f y)))
    (hlaw₂ : ∀ i,
      P.map (Y₂ i) = volume.withDensity (fun y ↦ ENNReal.ofReal (marginalDensityY f y)))
    {M : ℝ} (hconv_le : ∀ w, diffConvDensity (marginalDensityY f) w ≤ M)
    (hconv_cont : ContinuousAt (diffConvDensity (marginalDensityY f)) 0)
    {K : ℝ → ℝ} (hK : IsDensityKernel K) :
    Tendsto (fun h : ℝ ↦ ∫ ω, empiricalMarginalRate K h (fun i ↦ Y₁ i ω) (fun i ↦ Y₂ i ω) ∂P)
      (𝓝[>] 0) (𝓝 (marginalPredRateY f)) := by
  let W : κ → Ω → ℝ := fun i ω ↦ Y₁ i ω - Y₂ i ω
  have hW_meas : ∀ i, Measurable (W i) := fun i ↦ (hY₁ i).sub (hY₂ i)
  have hW_law : ∀ i, P.map (W i) =
      volume.withDensity (fun w ↦ ENNReal.ofReal (diffConvDensity (marginalDensityY f) w)) :=
    fun i ↦ hasLaw_sub_withDensity_diffConvDensity (hind i) (hY₁ i) (hY₂ i) hfY_meas hfY_nn
      (hlaw₁ i) (hlaw₂ i)
  let K' : ℝ → ℝ := hK.integrable.aestronglyMeasurable.mk K
  have hmK' : Measurable K' := hK.integrable.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have haeK' : K =ᵐ[volume] K' := hK.integrable.aestronglyMeasurable.ae_eq_mk
  have hintK' : Integrable K' volume := hK.integrable.congr haeK'
  have honeK' : ∫ u, K' u = 1 := (integral_congr_ae haeK'.symm).trans hK.integral_eq_one
  obtain ⟨N, hN_sub, hN_meas, hN_vol⟩ := exists_measurable_superset_of_null haeK'
  rw [← diffConvDensity_zero_eq_marginalPredRateY]
  refine (tendsto_integral_parzenRosenblattKDE_nhdsGT_zero hW_meas
    (measurable_diffConvDensity hfY_meas) (diffConvDensity_nonneg hfY_nn) hconv_le hW_law
    hmK' hintK' honeK' hconv_cont).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  refine integral_congr_ae ?_
  let B : Set ℝ := (fun w : ℝ ↦ (0 - w) / h) ⁻¹' N
  have hB_meas : MeasurableSet B :=
    ((measurable_const.sub measurable_id).div_const h) hN_meas
  have hB_vol : volume B = 0 := by
    have hB_eq : B = (-h : ℝ) • N := by
      ext w
      simp only [B, mem_preimage, zero_sub, Set.mem_smul_set, smul_eq_mul]
      refine ⟨fun hw ↦ ⟨-w / h, hw, by field_simp [hh.ne']⟩, ?_⟩
      rintro ⟨u, hu, rfl⟩
      have : -(-h * u) / h = u := by field_simp [hh.ne']
      rwa [this]
    rw [hB_eq, Measure.addHaar_smul volume (-h) N, hN_vol, mul_zero]
  have hae_i : ∀ i : κ, ∀ᵐ ω ∂P, scaledKernel K h (0 - W i ω) = scaledKernel K' h (0 - W i ω) :=
    fun i ↦ by
      rw [ae_iff]
      refine measure_mono_null (t := W i ⁻¹' B) (fun ω hne ↦ ?_) ?_
      · simp only [scaledKernel_apply] at hne
        exact hN_sub fun heq ↦ hne (by rw [heq])
      · rw [← Measure.map_apply (hW_meas i) hB_meas, hW_law i]
        exact withDensity_absolutelyContinuous volume _ hB_vol
  filter_upwards [ae_all_iff.mpr hae_i] with ω hω
  rw [empiricalMarginalRate_apply, parzenRosenblattKDE_apply, parzenRosenblattKDE_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pairwiseDiff_apply]
  exact (hω i).symm

end DiffConvolution

end Papers.arxiv_2501_10815

end
