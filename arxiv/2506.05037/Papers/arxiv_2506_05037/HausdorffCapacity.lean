module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angha Agarwal, Antti V. Vähäkangas,
   "Limits at infinity for Hajłasz-Sobolev functions in metric spaces", arXiv:2506.05037v1,
   https://arxiv.org/abs/2506.05037v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_05037.HausdorffContent

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Covering.Vitali
import Papers.arxiv_2506_05037.Quasicontinuous

/-!
# Hausdorff Content Estimates for Hajłasz Capacities and Thin Sets

This module formalizes the capacitary Hausdorff content bounds and Hausdorff-content thinness at
infinity from Section 8 of Agarwal–Vähäkangas: the global $M^{s,p}$-capacity bound
$\mathcal{H}_\infty^{\mu, sp - \alpha}(E) \le C\,\mathrm{Cap}_{M^{s,p}}(E)$, the localized
relative-capacity bound
$\mathcal{H}_\infty^{\mu, sp - \alpha}(E) / \kappa^{j\alpha} \le C\,\mathrm{cap}_{s,p}(E,
\Lambda A_{\kappa^j}(O))$, Hausdorff-content thinness of $(s, p)$-thin sets at infinity, and the
Hausdorff-content version of the main limit-at-infinity theorem for $\dot{M}^{s,p}(X)$, under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2506.05037».codimGapConst`,
  `Papers.«arxiv-2506.05037».codimHausdorffContent_le_of_ball_median_gap`:
  explicit-constant Hausdorff content bound from dyadic ball-median oscillation gaps and Vitali
  $5r$-covering.
* `Papers.«arxiv-2506.05037».codimHausdorffContent_le_hajlaszCapacity`:
  global domination $\mathcal{H}_\infty^{\mu, sp-\alpha}(E) \le C\,\mathrm{Cap}_{M^{s,p}}(E)$
  (`lem:full norm cap and haus est`).
* `Papers.«arxiv-2506.05037».codimHausdorffContent_div_le_relCap`:
  scale-covariant domination on $\kappa$-annuli
  $\mathcal{H}_\infty^{\mu, sp-\alpha}(E)/\kappa^{j\alpha} \le
  C\,\mathrm{cap}_{s,p}(E, \Lambda A_{\kappa^j}(O))$ (`lem:homogeneous Cap and Hauss est`).
* `Papers.«arxiv-2506.05037».tendsto_sum_codimHausdorffContent_of_isSPThinAtInfinity`:
  $(s, p)$-thinness at infinity implies tail summability of restricted codimension-$(sp-\alpha)$
  Hausdorff content for all $0 < \alpha < sp$ (`thm:e.hthin`).
* `Papers.«arxiv-2506.05037».exists_codimHausdorffContent_thin_hasLimitAtInfinityOutside`:
  pointwise limits at infinity for quasicontinuous functions in $\dot{M}^{s,p}(X)$ ($sp < \sigma$)
  outside sets thin in codimension-$(sp-\alpha)$ Hausdorff content (`thm:msp haus est`).
* `Papers.«arxiv-2506.05037».exists_nonvacuous_codimHausdorffContent_witness_euclidean`:
  non-vacuity witness on completed Lebesgue measure on $\mathbb{R}^2$.

## Source correspondence

* `AV_Limit_at_infinity.tex`, Section 8 (`s.h`):
  `lem:full norm cap and haus est`, `lem:homogeneous Cap and Hauss est`, `thm:e.hthin`, and
  `thm:msp haus est`.
-/

@[expose] public section

namespace Papers.arxiv_2506_05037

open Filter Metric MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

noncomputable section

/-! ### 1. Ball-Median Oscillation Gap Estimate via Vitali 5r-Covering -/

section GapEstimate

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Explicit constant in the ball-median gap Hausdorff content estimate, depending only on
`s, p, α, c_μ, θ`. -/
def codimGapConst (s p α c_μ θ : ℝ) : ℝ≥0∞ :=
  let mθ : ℕ := ⌊Real.logb 2 θ⌋₊ + 1
  let K₁ : ℝ := 4 * 2 ^ p * 2 ^ (s * p) * (c_μ ^ mθ + 1)
  let cGeom : ℝ := (1 / 2 : ℝ) * (1 - θ ^ (-α / p))
  ENNReal.ofReal ((c_μ ^ 3 / 5 ^ (s * p - α)) * (K₁ / cGeom ^ p))

lemma codimGapConst_def (s p α c_μ θ : ℝ) :
    codimGapConst s p α c_μ θ =
      ENNReal.ofReal ((c_μ ^ 3 / 5 ^ (s * p - α)) *
        ((4 * 2 ^ p * 2 ^ (s * p) * (c_μ ^ (⌊Real.logb 2 θ⌋₊ + 1) + 1)) /
          ((1 / 2 : ℝ) * (1 - θ ^ (-α / p))) ^ p)) :=
  rfl

theorem codimGapConst_pos {s p α c_μ θ : ℝ} (hp : 0 < p) (hα : 0 < α) (hcμ : 0 < c_μ)
    (hθ : 1 < θ) : 0 < codimGapConst s p α c_μ θ := by
  have hθ_neg : θ ^ (-α / p) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hθ (div_neg_of_neg_of_pos (neg_lt_zero.mpr hα) hp)
  have hgeom : 0 < (1 / 2 : ℝ) * (1 - θ ^ (-α / p)) := mul_pos (by norm_num) (sub_pos.mpr hθ_neg)
  have hK₁ : 0 < 4 * 2 ^ p * 2 ^ (s * p) * (c_μ ^ (⌊Real.logb 2 θ⌋₊ + 1) + 1) := by
    positivity
  rw [codimGapConst_def]
  exact ENNReal.ofReal_pos.mpr (by positivity)

theorem codimGapConst_lt_top (s p α c_μ θ : ℝ) : codimGapConst s p α c_μ θ < ⊤ :=
  ENNReal.ofReal_lt_top

theorem codimGapConst_ne_top (s p α c_μ θ : ℝ) : codimGapConst s p α c_μ θ ≠ ⊤ :=
  ENNReal.ofReal_ne_top

private lemma lintegral_ball_gap_step {c_μ c_R κ : ℝ} {μ : Measure X}
    (hstand : IsStandingMetricMeasure c_μ c_R κ μ) {s p : ℝ} (hs0 : 0 < s) (hp : 0 < p)
    {u : X → EReal} {g : X → ℝ≥0∞} (hg : IsSGradient s μ u g) {θ : ℝ} (hθ : 1 < θ)
    (x : X) {r : ℝ} (hr : 0 < r) (hrg : ∫⁻ z in Metric.ball x r, g z ^ p ∂μ < ⊤) :
    |median μ u (Metric.ball x (r * θ⁻¹)) - median μ u (Metric.ball x r)| ≤
      (4 * 2 ^ p * 2 ^ (s * p) * (c_μ ^ (⌊Real.logb 2 θ⌋₊ + 1) + 1)) ^ (1 / p) *
        r ^ s * (⨍⁻ z in Metric.ball x r, g z ^ p ∂μ).toReal ^ (1 / p) := by
  let r' : ℝ := r * θ⁻¹
  have hθ_pos : 0 < θ := zero_lt_one.trans hθ
  have hr'_pos : 0 < r' := mul_pos hr (inv_pos.mpr hθ_pos)
  have hr'_le : r' ≤ r := mul_le_of_le_one_right hr.le (inv_le_one_of_one_le₀ hθ.le)
  let B : Set X := Metric.ball x r
  let B' : Set X := Metric.ball x r'
  have hB'_sub : B' ⊆ B := Metric.ball_subset_ball hr'_le
  have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hB'_meas : MeasurableSet B' := Metric.isOpen_ball.measurableSet
  have hB_pos : 0 < μ B := hstand.measure_ball_pos x hr
  have hB_top : μ B < ⊤ := hstand.measure_ball_lt_top x hr
  have hB'_pos : 0 < μ B' := hstand.measure_ball_pos x hr'_pos
  have hB'_top : μ B' < ⊤ := hstand.measure_ball_lt_top x hr'_pos
  have hB'_ne : B'.Nonempty := Metric.nonempty_ball.mpr hr'_pos
  have hB_ne : B.Nonempty := Metric.nonempty_ball.mpr hr
  have hbdd : Bornology.IsBounded (B' ∪ B) := by
    rw [Set.union_eq_right.mpr hB'_sub]
    exact Metric.isBounded_ball
  have hrg' : ∫⁻ z in B', g z ^ p ∂μ < ⊤ := (lintegral_mono_set hB'_sub).trans_lt hrg
  have hmed := rpow_abs_median_sub_median_le_real hs0 hp hg hB'_meas hB_meas hB'_pos hB'_top
    hB_pos hB_top hB'_ne hB_ne hbdd hrg' hrg
  have hD_le : setPairSupDist B' B ≤ 2 * r :=
    (setPairSupDist_le_add_of_subset_ball hr.le hr.le hB'_sub Subset.rfl).trans_eq (two_mul r).symm
  let mθ : ℕ := ⌊Real.logb 2 θ⌋₊ + 1
  have hmθ_ge : θ ≤ (2 : ℝ) ^ mθ := by
    have hlog_nn : 0 ≤ Real.logb 2 θ := Real.logb_nonneg one_lt_two hθ.le
    have hlt : Real.logb 2 θ < (mθ : ℝ) := by
      simpa only [mθ, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (Real.logb 2 θ)
    have hrpow : θ < (2 : ℝ) ^ (mθ : ℝ) :=
      (Real.logb_lt_iff_lt_rpow one_lt_two hθ_pos).mp hlt
    simpa only [Real.rpow_natCast] using hrpow.le
  have hB_sub_2m : B ⊆ Metric.ball x ((2 : ℝ) ^ mθ * r') := by
    refine Metric.ball_subset_ball ?_
    have hrr' : r = θ * r' := by
      dsimp only [r']; field_simp [hθ_pos.ne']
    rw [hrr']
    exact mul_le_mul_of_nonneg_right hmθ_ge hr'_pos.le
  have hμB_le : μ B ≤ ENNReal.ofReal (c_μ ^ mθ) * μ B' :=
    (measure_mono hB_sub_2m).trans (hstand.measure_ball_two_pow_mul_le mθ x hr'_pos)
  have hcμm_pos : 0 < c_μ ^ mθ := pow_pos hstand.c_μ_pos mθ
  have havg'_enn : ⨍⁻ z in B', g z ^ p ∂μ ≤ ENNReal.ofReal (c_μ ^ mθ) * ⨍⁻ z in B, g z ^ p ∂μ := by
    have hinv_le : (μ B')⁻¹ ≤ ENNReal.ofReal (c_μ ^ mθ) * (μ B)⁻¹ := by
      have h1 : μ B * (μ B')⁻¹ ≤ ENNReal.ofReal (c_μ ^ mθ) := calc
        μ B * (μ B')⁻¹ ≤ (ENNReal.ofReal (c_μ ^ mθ) * μ B') * (μ B')⁻¹ :=
          mul_le_mul_left hμB_le _
        _ = ENNReal.ofReal (c_μ ^ mθ) * (μ B' * (μ B')⁻¹) := mul_assoc _ _ _
        _ = ENNReal.ofReal (c_μ ^ mθ) := by
            rw [ENNReal.mul_inv_cancel hB'_pos.ne' hB'_top.ne, mul_one]
      calc (μ B')⁻¹ = (μ B)⁻¹ * (μ B * (μ B')⁻¹) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hB_pos.ne' hB_top.ne, one_mul]
        _ ≤ (μ B)⁻¹ * ENNReal.ofReal (c_μ ^ mθ) := mul_le_mul_right h1 _
        _ = ENNReal.ofReal (c_μ ^ mθ) * (μ B)⁻¹ := mul_comm _ _
    rw [setLAverage_eq, setLAverage_eq, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
    calc (μ B')⁻¹ * ∫⁻ z in B', g z ^ p ∂μ
        ≤ (ENNReal.ofReal (c_μ ^ mθ) * (μ B)⁻¹) * ∫⁻ z in B, g z ^ p ∂μ :=
          mul_le_mul' hinv_le (lintegral_mono_set hB'_sub)
      _ = ENNReal.ofReal (c_μ ^ mθ) * ((μ B)⁻¹ * ∫⁻ z in B, g z ^ p ∂μ) := mul_assoc _ _ _
  have havgB_top : ⨍⁻ z in B, g z ^ p ∂μ ≠ ⊤ := by
    rw [setLAverage_eq]
    exact ENNReal.div_ne_top hrg.ne hB_pos.ne'
  have havgB'_top : ⨍⁻ z in B', g z ^ p ∂μ ≠ ⊤ := by
    rw [setLAverage_eq]
    exact ENNReal.div_ne_top hrg'.ne hB'_pos.ne'
  have havg'_real : (⨍⁻ z in B', g z ^ p ∂μ).toReal ≤
      c_μ ^ mθ * (⨍⁻ z in B, g z ^ p ∂μ).toReal := by
    have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top havgB_top) havg'_enn
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hcμm_pos.le] at h1
  have hD_pow : setPairSupDist B' B ^ (s * p) ≤ 2 ^ (s * p) * r ^ (s * p) := by
    have h1 := Real.rpow_le_rpow (setPairSupDist_nonneg B' B) hD_le (mul_pos hs0 hp).le
    rwa [Real.mul_rpow zero_le_two hr.le] at h1
  have hrpow_med : |median μ u B' - median μ u B| ^ p ≤
      4 * 2 ^ p * 2 ^ (s * p) * (c_μ ^ mθ + 1) * r ^ (s * p) *
        (⨍⁻ z in B, g z ^ p ∂μ).toReal := by
    have hsum_real : (⨍⁻ z in B', g z ^ p ∂μ).toReal + (⨍⁻ z in B, g z ^ p ∂μ).toReal ≤
        (c_μ ^ mθ + 1) * (⨍⁻ z in B, g z ^ p ∂μ).toReal := by
      linarith
    calc |median μ u B' - median μ u B| ^ p
        ≤ 4 * 2 ^ p * setPairSupDist B' B ^ (s * p) *
            ((⨍⁻ z in B', g z ^ p ∂μ).toReal + (⨍⁻ z in B, g z ^ p ∂μ).toReal) := hmed
      _ ≤ 4 * 2 ^ p * (2 ^ (s * p) * r ^ (s * p)) *
            ((c_μ ^ mθ + 1) * (⨍⁻ z in B, g z ^ p ∂μ).toReal) := by gcongr
      _ = 4 * 2 ^ p * 2 ^ (s * p) * (c_μ ^ mθ + 1) * r ^ (s * p) *
            (⨍⁻ z in B, g z ^ p ∂μ).toReal := by ring
  have h_root := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) p) hrpow_med
    (one_div_nonneg.mpr hp.le)
  have hA_nn : 0 ≤ 4 * 2 ^ p * 2 ^ (s * p) * (c_μ ^ mθ + 1) := by positivity
  rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one,
    Real.mul_rpow (mul_nonneg hA_nn (Real.rpow_nonneg hr.le _)) ENNReal.toReal_nonneg,
    Real.mul_rpow hA_nn (Real.rpow_nonneg hr.le _),
    ← Real.rpow_mul hr.le, mul_assoc s p (1 / p), mul_one_div_cancel hp.ne', mul_one] at h_root
  exact h_root

/-- Explicit-constant Hausdorff content bound for sets with dyadic ball-median oscillation gaps. -/
theorem codimHausdorffContent_le_of_ball_median_gap {c_μ c_R κ : ℝ} {μ : Measure X}
    (hstand : IsStandingMetricMeasure c_μ c_R κ μ) {s p α : ℝ} (hs0 : 0 < s) (hp : 0 < p)
    (hα0 : 0 < α) (hαsp : α < s * p) {θ R₀ : ℝ} (hθ : 1 < θ) (hR₀ : 0 < R₀)
    {u : X → EReal} {g : X → ℝ≥0∞} (hg : IsSGradient s μ u g) {S Ω : Set X}
    (hS_sub : ∀ x ∈ S, Metric.ball x R₀ ⊆ Ω)
    (hgap : ∀ x ∈ S, ∃ n : ℕ,
      (1 / 2 : ℝ) ≤ |median μ u (Metric.ball x (R₀ * θ⁻¹ ^ n)) - median μ u (Metric.ball x R₀)|) :
    codimHausdorffContent ⊤ (s * p - α) μ S ≤
      codimGapConst s p α c_μ θ * ENNReal.ofReal (R₀ ^ α) * ∫⁻ y in Ω, g y ^ p ∂μ := by
  classical
  have : SeparableSpace X := hstand.separableSpace
  have hC_pos : 0 < codimGapConst s p α c_μ θ :=
    codimGapConst_pos hp hα0 hstand.c_μ_pos hθ
  have hRα_pos : 0 < ENNReal.ofReal (R₀ ^ α) :=
    ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hR₀ α)
  by_cases hI : ∫⁻ y in Ω, g y ^ p ∂μ = ⊤
  · rw [hI, ENNReal.mul_top (mul_ne_zero hC_pos.ne' hRα_pos.ne')]
    exact le_top
  have hI_lt : ∫⁻ y in Ω, g y ^ p ∂μ < ⊤ := lt_top_iff_ne_top.mpr hI
  have hθ_pos : 0 < θ := zero_lt_one.trans hθ
  let mθ : ℕ := ⌊Real.logb 2 θ⌋₊ + 1
  let K₁ : ℝ := 4 * 2 ^ p * 2 ^ (s * p) * (c_μ ^ mθ + 1)
  have hK₁_pos : 0 < K₁ := by have := hstand.c_μ_pos; positivity
  let q : ℝ := θ ^ (-α / p)
  have hq_pos : 0 < q := Real.rpow_pos_of_pos hθ_pos _
  have hq_lt1 : q < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hθ (div_neg_of_neg_of_pos (neg_lt_zero.mpr hα0) hp)
  let cGeom : ℝ := (1 / 2 : ℝ) * (1 - q)
  have hcGeom_pos : 0 < cGeom := mul_pos (by norm_num) (sub_pos.mpr hq_lt1)
  have hpoint_ball : ∀ x ∈ S, ∃ k : ℕ,
      let r_k : ℝ := R₀ * θ⁻¹ ^ k
      0 < r_k ∧ r_k ≤ R₀ ∧
        μ (Metric.ball x r_k) / ENNReal.ofReal (r_k ^ (s * p - α)) ≤
          ENNReal.ofReal (K₁ / cGeom ^ p) * ENNReal.ofReal (R₀ ^ α) *
            ∫⁻ y in Metric.ball x r_k, g y ^ p ∂μ := by
    intro x hx
    obtain ⟨n, hn⟩ := hgap x hx
    let r : ℕ → ℝ := fun k ↦ R₀ * θ⁻¹ ^ k
    have hr_pos : ∀ k : ℕ, 0 < r k := fun k ↦ mul_pos hR₀ (pow_pos (inv_pos.mpr hθ_pos) k)
    have hr_le : ∀ k : ℕ, r k ≤ R₀ := fun k ↦
      mul_le_of_le_one_right hR₀.le (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hθ.le))
    have htri_all : ∀ m : ℕ,
        |median μ u (Metric.ball x (r m)) - median μ u (Metric.ball x (r 0))| ≤
          ∑ k ∈ Finset.range m,
            |median μ u (Metric.ball x (r (k + 1))) - median μ u (Metric.ball x (r k))| := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ]
        have h1 : |median μ u (Metric.ball x (r (m + 1))) - median μ u (Metric.ball x (r 0))| ≤
            |median μ u (Metric.ball x (r (m + 1))) - median μ u (Metric.ball x (r m))| +
              |median μ u (Metric.ball x (r m)) - median μ u (Metric.ball x (r 0))| :=
          abs_sub_le _ _ _
        linarith
    have htri : |median μ u (Metric.ball x (r n)) - median μ u (Metric.ball x (r 0))| ≤
        ∑ k ∈ Finset.range n,
          |median μ u (Metric.ball x (r (k + 1))) - median μ u (Metric.ball x (r k))| :=
      htri_all n
    have h0_eq : r 0 = R₀ := by simp [r]
    rw [h0_eq] at htri
    have hsum_half : (1 / 2 : ℝ) ≤ ∑ k ∈ Finset.range n,
        |median μ u (Metric.ball x (r (k + 1))) - median μ u (Metric.ball x (r k))| :=
      hn.trans htri
    have hgeom_lt : ∑ k ∈ Finset.range n, cGeom * q ^ k < 1 / 2 := by
      rw [← Finset.mul_sum, geom_sum_eq hq_lt1.ne n]
      have hsub_ne : (q - 1) ≠ 0 := sub_ne_zero.mpr hq_lt1.ne
      have heq_geom : cGeom * ((q ^ n - 1) / (q - 1)) = (1 / 2 : ℝ) * (1 - q ^ n) := by
        dsimp only [cGeom]
        field_simp [hsub_ne]
        ring
      rw [heq_geom]
      linarith [pow_pos hq_pos n]
    have hex_k : ∃ k ∈ Finset.range n, cGeom * q ^ k ≤
        |median μ u (Metric.ball x (r (k + 1))) - median μ u (Metric.ball x (r k))| := by
      by_contra! hlt
      have hsum_lt := Finset.sum_lt_sum (fun k hk ↦ (hlt k hk).le) ?_
      · linarith
      · cases n with
        | zero => simp at hsum_half; norm_num at hsum_half
        | succ m => exact ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ m), hlt 0 (by simp)⟩
    obtain ⟨k, _, hk_le⟩ := hex_k
    refine ⟨k, hr_pos k, hr_le k, ?_⟩
    have hstep := lintegral_ball_gap_step hstand hs0 hp hg hθ x (hr_pos k)
      ((lintegral_mono_set ((Metric.ball_subset_ball (hr_le k)).trans (hS_sub x hx))).trans_lt
        hI_lt)
    have hrk1 : r (k + 1) = r k * θ⁻¹ := by
      dsimp only [r]; rw [pow_succ]; ring
    rw [← hrk1] at hstep
    have hq_pow : (cGeom * q ^ k) ^ p ≤
        (K₁ ^ (1 / p) * r k ^ s *
          (⨍⁻ z in Metric.ball x (r k), g z ^ p ∂μ).toReal ^ (1 / p)) ^ p :=
      Real.rpow_le_rpow (mul_nonneg hcGeom_pos.le (pow_nonneg hq_pos.le k))
        (hk_le.trans hstep) hp.le
    have hqp_eq : (q ^ k) ^ p = r k ^ α / R₀ ^ α := by
      have h1 : (q ^ k) ^ p = θ⁻¹ ^ ((k : ℝ) * α) := by
        dsimp only [q]
        rw [← Real.rpow_natCast (θ ^ (-α / p)) k, ← Real.rpow_mul hθ_pos.le,
          ← Real.rpow_mul hθ_pos.le,
          show (-α / p) * (k : ℝ) * p = -((k : ℝ) * α) by field_simp [hp.ne'],
          Real.rpow_neg hθ_pos.le, Real.inv_rpow hθ_pos.le]
      have h2 : r k ^ α / R₀ ^ α = θ⁻¹ ^ ((k : ℝ) * α) := by
        dsimp only [r]
        rw [Real.mul_rpow hR₀.le (pow_nonneg (inv_nonneg.mpr hθ_pos.le) k),
          mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hR₀ α).ne',
          ← Real.rpow_natCast θ⁻¹ k, ← Real.rpow_mul (inv_nonneg.mpr hθ_pos.le)]
      exact h1.trans h2.symm
    have hpow_lhs : (cGeom * q ^ k) ^ p = cGeom ^ p * (r k ^ α / R₀ ^ α) := by
      rw [Real.mul_rpow hcGeom_pos.le (pow_nonneg hq_pos.le k), hqp_eq]
    have hpow_rhs : (K₁ ^ (1 / p) * r k ^ s *
        (⨍⁻ z in Metric.ball x (r k), g z ^ p ∂μ).toReal ^ (1 / p)) ^ p =
        K₁ * r k ^ (s * p) * (⨍⁻ z in Metric.ball x (r k), g z ^ p ∂μ).toReal := by
      rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hK₁_pos.le _)
          (Real.rpow_nonneg (hr_pos k).le s)) (Real.rpow_nonneg ENNReal.toReal_nonneg _),
        Real.mul_rpow (Real.rpow_nonneg hK₁_pos.le _) (Real.rpow_nonneg (hr_pos k).le s),
        ← Real.rpow_mul hK₁_pos.le, one_div_mul_cancel hp.ne', Real.rpow_one,
        ← Real.rpow_mul (hr_pos k).le,
        ← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hp.ne', Real.rpow_one]
    rw [hpow_lhs, hpow_rhs] at hq_pow
    have hB_pos : 0 < μ (Metric.ball x (r k)) := hstand.measure_ball_pos x (hr_pos k)
    have hB_top : μ (Metric.ball x (r k)) < ⊤ := hstand.measure_ball_lt_top x (hr_pos k)
    have hBg_lt : ∫⁻ z in Metric.ball x (r k), g z ^ p ∂μ < ⊤ :=
      (lintegral_mono_set ((Metric.ball_subset_ball (hr_le k)).trans (hS_sub x hx))).trans_lt
        hI_lt
    have havg_toReal : (⨍⁻ z in Metric.ball x (r k), g z ^ p ∂μ).toReal =
        (∫⁻ z in Metric.ball x (r k), g z ^ p ∂μ).toReal /
          (μ (Metric.ball x (r k))).toReal := by
      rw [setLAverage_eq, ENNReal.toReal_div]
    have hμB_real_pos : 0 < (μ (Metric.ball x (r k))).toReal :=
      ENNReal.toReal_pos hB_pos.ne' hB_top.ne
    have hrk_sp_α : r k ^ (s * p) / r k ^ α = r k ^ (s * p - α) :=
      (Real.rpow_sub (hr_pos k) (s * p) α).symm
    have hreal_bound : (μ (Metric.ball x (r k))).toReal / r k ^ (s * p - α) ≤
        (K₁ / cGeom ^ p) * R₀ ^ α * (∫⁻ z in Metric.ball x (r k), g z ^ p ∂μ).toReal := by
      rw [havg_toReal] at hq_pow
      have h1 : cGeom ^ p * (μ (Metric.ball x (r k))).toReal * r k ^ α ≤
          K₁ * R₀ ^ α * r k ^ (s * p) * (∫⁻ z in Metric.ball x (r k), g z ^ p ∂μ).toReal := by
        have hmul := mul_le_mul_of_nonneg_right hq_pow
          (mul_nonneg (Real.rpow_nonneg hR₀.le α) hμB_real_pos.le)
        have h_lhs_eq : cGeom ^ p * (r k ^ α / R₀ ^ α) *
            (R₀ ^ α * (μ (Metric.ball x (r k))).toReal) =
            cGeom ^ p * (μ (Metric.ball x (r k))).toReal * r k ^ α := by
          field_simp [(Real.rpow_pos_of_pos hR₀ α).ne']
        have h_rhs_eq : K₁ * r k ^ (s * p) *
            ((∫⁻ z in Metric.ball x (r k), g z ^ p ∂μ).toReal / (μ (Metric.ball x (r k))).toReal) *
            (R₀ ^ α * (μ (Metric.ball x (r k))).toReal) =
            K₁ * R₀ ^ α * r k ^ (s * p) * (∫⁻ z in Metric.ball x (r k), g z ^ p ∂μ).toReal := by
          field_simp [hμB_real_pos.ne']
        linarith [h_lhs_eq, h_rhs_eq]
      have hden_pos : 0 < cGeom ^ p * r k ^ (s * p - α) :=
        mul_pos (Real.rpow_pos_of_pos hcGeom_pos p) (Real.rpow_pos_of_pos (hr_pos k) _)
      rw [div_le_iff₀ (Real.rpow_pos_of_pos (hr_pos k) _)]
      have hsp_split : r k ^ (s * p) = r k ^ α * r k ^ (s * p - α) := by
        rw [← Real.rpow_add (hr_pos k), add_sub_cancel]
      have h2 : cGeom ^ p * (μ (Metric.ball x (r k))).toReal ≤
          cGeom ^ p * ((K₁ / cGeom ^ p) * R₀ ^ α *
            (∫⁻ z in Metric.ball x (r k), g z ^ p ∂μ).toReal * r k ^ (s * p - α)) := by
        have hc_ne : cGeom ^ p ≠ 0 := (Real.rpow_pos_of_pos hcGeom_pos p).ne'
        have hrα_ne : r k ^ α ≠ 0 := (Real.rpow_pos_of_pos (hr_pos k) α).ne'
        have hrhs_eq : cGeom ^ p * ((K₁ / cGeom ^ p) * R₀ ^ α *
            (∫⁻ z in Metric.ball x (r k), g z ^ p ∂μ).toReal * r k ^ (s * p - α)) * r k ^ α =
            K₁ * R₀ ^ α * r k ^ (s * p) * (∫⁻ z in Metric.ball x (r k), g z ^ p ∂μ).toReal := by
          rw [hsp_split]
          field_simp [hc_ne]
        have h3 := le_of_mul_le_mul_right (h1.trans_eq hrhs_eq.symm)
          (Real.rpow_pos_of_pos (hr_pos k) α)
        simpa only [mul_assoc] using h3
      exact le_of_mul_le_mul_left h2 (Real.rpow_pos_of_pos hcGeom_pos p)
    have h_enn := ENNReal.ofReal_le_ofReal hreal_bound
    rw [ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos (hr_pos k) _),
      ENNReal.ofReal_toReal hB_top.ne,
      ENNReal.ofReal_mul (mul_nonneg (div_nonneg hK₁_pos.le (Real.rpow_nonneg hcGeom_pos.le p))
        (Real.rpow_nonneg hR₀.le α)),
      ENNReal.ofReal_mul (div_nonneg hK₁_pos.le (Real.rpow_nonneg hcGeom_pos.le p)),
      ENNReal.ofReal_toReal hBg_lt.ne] at h_enn
    exact h_enn
  choose k_pt hk_pt using hpoint_ball
  let r_pt : X → ℝ := fun x ↦ if hx : x ∈ S then R₀ * θ⁻¹ ^ k_pt x hx else 1
  have hr_pt_pos : ∀ x ∈ S, 0 < r_pt x := fun x hx ↦ by
    dsimp only [r_pt]; split_ifs
    exact (hk_pt x hx).1
  have hr_pt_le : ∀ x ∈ S, r_pt x ≤ R₀ := fun x hx ↦ by
    dsimp only [r_pt]; split_ifs
    exact (hk_pt x hx).2.1
  obtain ⟨v, hvS, hdisj, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_ball
    S (fun x ↦ x) r_pt R₀ hr_pt_le 5 (by norm_num)
  have hv_cnt : v.Countable := hdisj.countable_of_isOpen (fun _ _ ↦ Metric.isOpen_ball)
    (fun x hx ↦ Metric.nonempty_ball.mpr (hr_pt_pos x (hvS hx)))
  have : Countable v := hv_cnt.to_subtype
  have hS_cov : S ⊆ ⋃ x : v, Metric.ball (x : X) (5 * r_pt x) := by
    intro y hy
    obtain ⟨b, hbv, hyb⟩ := hcov y hy
    exact mem_iUnion.mpr ⟨⟨b, hbv⟩, hyb (Metric.mem_ball_self (hr_pt_pos y hy))⟩
  have h5r_pos : ∀ x : v, 0 < 5 * r_pt x := fun x ↦ mul_pos (by norm_num) (hr_pt_pos x.1 (hvS x.2))
  have hcov_est := codimHausdorffContent_le_of_cover (ρ := ⊤) (d := s * p - α) (μ := μ)
    (fun x : v ↦ (x : X)) (fun x : v ↦ 5 * r_pt x)
    (fun x ↦ ⟨h5r_pos x, le_top⟩) hS_cov
  have hterm_est : ∀ x : v,
      μ (Metric.ball (x : X) (5 * r_pt x)) / ENNReal.ofReal ((5 * r_pt x) ^ (s * p - α)) ≤
        codimGapConst s p α c_μ θ * ENNReal.ofReal (R₀ ^ α) *
          ∫⁻ y in Metric.ball (x : X) (r_pt x), g y ^ p ∂μ := by
    intro x
    have hxS : (x : X) ∈ S := hvS x.2
    have hrx_pos : 0 < r_pt x := hr_pt_pos x.1 hxS
    have h5_sub : Metric.ball (x : X) (5 * r_pt x) ⊆
        Metric.ball (x : X) ((2 : ℝ) ^ 3 * r_pt x) :=
      Metric.ball_subset_ball (by linarith)
    have hdoub : μ (Metric.ball (x : X) (5 * r_pt x)) ≤
        ENNReal.ofReal (c_μ ^ 3) * μ (Metric.ball (x : X) (r_pt x)) :=
      (measure_mono h5_sub).trans (hstand.measure_ball_two_pow_mul_le 3 (x : X) hrx_pos)
    have hspα_pos : 0 < s * p - α := sub_pos.mpr hαsp
    have hpow5 : (5 * r_pt x) ^ (s * p - α) = 5 ^ (s * p - α) * (r_pt x) ^ (s * p - α) :=
      Real.mul_rpow (by norm_num) hrx_pos.le
    have h5_ne0 : ENNReal.ofReal (5 ^ (s * p - α)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _)).ne'
    have hgap_x : μ (Metric.ball (x : X) (r_pt x)) / ENNReal.ofReal ((r_pt x) ^ (s * p - α)) ≤
        ENNReal.ofReal (K₁ / cGeom ^ p) * ENNReal.ofReal (R₀ ^ α) *
          ∫⁻ y in Metric.ball (x : X) (r_pt x), g y ^ p ∂μ := by
      dsimp only [r_pt]; split_ifs
      exact (hk_pt x.1 hxS).2.2
    have hconst_eq : ENNReal.ofReal (c_μ ^ 3) / ENNReal.ofReal (5 ^ (s * p - α)) *
        ENNReal.ofReal (K₁ / cGeom ^ p) = codimGapConst s p α c_μ θ := by
      rw [← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos (by norm_num) _),
        ← ENNReal.ofReal_mul (div_nonneg (pow_nonneg hstand.c_μ_pos.le 3)
          (Real.rpow_nonneg (by norm_num) _))]
      rfl
    calc μ (Metric.ball (x : X) (5 * r_pt x)) / ENNReal.ofReal ((5 * r_pt x) ^ (s * p - α))
        ≤ (ENNReal.ofReal (c_μ ^ 3) * μ (Metric.ball (x : X) (r_pt x))) /
            (ENNReal.ofReal (5 ^ (s * p - α)) * ENNReal.ofReal ((r_pt x) ^ (s * p - α))) := by
          rw [hpow5, ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
          exact ENNReal.div_le_div_right hdoub _
      _ = (ENNReal.ofReal (c_μ ^ 3) / ENNReal.ofReal (5 ^ (s * p - α))) *
            (μ (Metric.ball (x : X) (r_pt x)) / ENNReal.ofReal ((r_pt x) ^ (s * p - α))) := by
          rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
            ENNReal.mul_inv (Or.inl h5_ne0) (Or.inl ENNReal.ofReal_ne_top)]
          ring
      _ ≤ (ENNReal.ofReal (c_μ ^ 3) / ENNReal.ofReal (5 ^ (s * p - α))) *
            (ENNReal.ofReal (K₁ / cGeom ^ p) * ENNReal.ofReal (R₀ ^ α) *
              ∫⁻ y in Metric.ball (x : X) (r_pt x), g y ^ p ∂μ) := by gcongr
      _ = codimGapConst s p α c_μ θ * ENNReal.ofReal (R₀ ^ α) *
            ∫⁻ y in Metric.ball (x : X) (r_pt x), g y ^ p ∂μ := by
          rw [← hconst_eq]; ring
  have hsum_balls : (∑' x : v, ∫⁻ y in Metric.ball (x : X) (r_pt x), g y ^ p ∂μ) ≤
      ∫⁻ y in Ω, g y ^ p ∂μ := by
    rw [← lintegral_biUnion hv_cnt (fun _ _ ↦ Metric.isOpen_ball.measurableSet) hdisj]
    refine lintegral_mono_set (iUnion₂_subset fun x hx ↦ ?_)
    exact (Metric.ball_subset_ball (hr_pt_le x (hvS hx))).trans (hS_sub x (hvS hx))
  calc codimHausdorffContent ⊤ (s * p - α) μ S
      ≤ ∑' x : v, μ (Metric.ball (x : X) (5 * r_pt x)) /
          ENNReal.ofReal ((5 * r_pt x) ^ (s * p - α)) := hcov_est
    _ ≤ ∑' x : v, codimGapConst s p α c_μ θ * ENNReal.ofReal (R₀ ^ α) *
          ∫⁻ y in Metric.ball (x : X) (r_pt x), g y ^ p ∂μ := tsum_le_tsum hterm_est
    _ = codimGapConst s p α c_μ θ * ENNReal.ofReal (R₀ ^ α) *
          ∑' x : v, ∫⁻ y in Metric.ball (x : X) (r_pt x), g y ^ p ∂μ := by
        rw [ENNReal.tsum_mul_left]
    _ ≤ codimGapConst s p α c_μ θ * ENNReal.ofReal (R₀ ^ α) * ∫⁻ y in Ω, g y ^ p ∂μ := by
        gcongr

end GapEstimate

/-! ### 2. Capacity-vs-Hausdorff Content Comparisons -/

section CapComparison

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Domination of unrestricted codimension-`(s * p - α)` Hausdorff content by `M^{s,p}`-capacity
for `0 < s`, `0 < p < ∞`, and `0 < α < s * p`, with constant depending only on `s, p, α, c_μ`
(`lem:full norm cap and haus est`). -/
theorem codimHausdorffContent_le_hajlaszCapacity {c_μ c_R κ : ℝ} {μ : Measure X}
    (hstand : IsStandingMetricMeasure c_μ c_R κ μ) {s p α : ℝ} (hs0 : 0 < s)
    (hp : 0 < p) (hα0 : 0 < α) (hαsp : α < s * p) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C < ⊤ ∧
      ∀ E : Set X, codimHausdorffContent ⊤ (s * p - α) μ E ≤ C * hajlaszCapacity s p μ E := by
  classical
  have : SeparableSpace X := hstand.separableSpace
  let C₁ : ℝ≥0∞ := codimGapConst s p α c_μ 2
  let C₂ : ℝ≥0∞ := ENNReal.ofReal (c_μ ^ 3 * 2 ^ (p + 1) / 5 ^ (s * p - α))
  let C : ℝ≥0∞ := C₁ + C₂
  have hC₁_pos : 0 < C₁ := codimGapConst_pos hp hα0 hstand.c_μ_pos one_lt_two
  have hC₁_top : C₁ ≠ ⊤ := codimGapConst_ne_top s p α c_μ 2
  have hcμ_pos : 0 < c_μ := hstand.c_μ_pos
  have hC₂_pos : 0 < C₂ := ENNReal.ofReal_pos.mpr (by positivity)
  have hC₂_top : C₂ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hC_pos : 0 < C := lt_of_lt_of_le hC₁_pos le_self_add
  have hC_top : C ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hC₁_top, hC₂_top⟩
  refine ⟨C, hC_pos, hC_top.lt_top, fun E ↦ ?_⟩
  suffices hinv : codimHausdorffContent ⊤ (s * p - α) μ E / C ≤ hajlaszCapacity s p μ E by
    calc codimHausdorffContent ⊤ (s * p - α) μ E
        = C * (codimHausdorffContent ⊤ (s * p - α) μ E / C) := by
          rw [ENNReal.div_eq_inv_mul, ← mul_assoc, ENNReal.mul_inv_cancel hC_pos.ne' hC_top,
            one_mul]
      _ ≤ C * hajlaszCapacity s p μ E := mul_le_mul_right hinv C
  rw [hajlaszCapacity_def]
  refine le_sInf ?_
  rintro _ ⟨u, hu, ⟨U, hU, hEU, h1U⟩, rfl⟩
  suffices htest : codimHausdorffContent ⊤ (s * p - α) μ E ≤ C * hajlaszNorm s p μ u ^ p by
    calc codimHausdorffContent ⊤ (s * p - α) μ E / C
        ≤ (C * hajlaszNorm s p μ u ^ p) / C := ENNReal.div_le_div_right htest C
      _ = hajlaszNorm s p μ u ^ p := by
          rw [mul_comm, ENNReal.mul_div_cancel_right hC_pos.ne' hC_top]
  let E₁ : Set X := {x ∈ E | ∃ n : ℕ, (1 / 2 : ℝ) ≤
    |median μ u (Metric.ball x (1 * (2⁻¹ : ℝ) ^ n)) - median μ u (Metric.ball x 1)|}
  let E₂ : Set X := E \ E₁
  have hE_sub : E ⊆ E₁ ∪ E₂ := fun x hx ↦ by
    by_cases hx1 : x ∈ E₁
    · exact Or.inl hx1
    · exact Or.inr ⟨hx, hx1⟩
  have hE₁_le : codimHausdorffContent ⊤ (s * p - α) μ E₁ ≤ C₁ * hajlaszNorm s p μ u ^ p := by
    have hdot_le : codimHausdorffContent ⊤ (s * p - α) μ E₁ ≤
        C₁ * hajlaszDotSeminorm s p μ u ^ p := by
      suffices hpow : (codimHausdorffContent ⊤ (s * p - α) μ E₁ / C₁) ^ (1 / p) ≤
          hajlaszDotSeminorm s p μ u by
        have hp_le := ENNReal.rpow_le_rpow hpow hp.le
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one] at hp_le
        calc codimHausdorffContent ⊤ (s * p - α) μ E₁
            = C₁ * (codimHausdorffContent ⊤ (s * p - α) μ E₁ / C₁) := by
              rw [ENNReal.div_eq_inv_mul, ← mul_assoc,
                ENNReal.mul_inv_cancel hC₁_pos.ne' hC₁_top, one_mul]
          _ ≤ C₁ * hajlaszDotSeminorm s p μ u ^ p := mul_le_mul_right hp_le C₁
      rw [hajlaszDotSeminorm_def]
      refine le_sInf ?_
      rintro _ ⟨g, hg, rfl⟩
      have hgap := codimHausdorffContent_le_of_ball_median_gap hstand hs0 hp hα0 hαsp one_lt_two
        zero_lt_one hg (S := E₁) (Ω := Set.univ) (fun _ _ ↦ subset_univ _) (fun x hx ↦ hx.2)
      rw [Real.one_rpow, ENNReal.ofReal_one, mul_one, Measure.restrict_univ,
        ← lpQuasiNorm_rpow hp] at hgap
      have hdiv : codimHausdorffContent ⊤ (s * p - α) μ E₁ / C₁ ≤ lpQuasiNorm p μ g ^ p := by
        calc codimHausdorffContent ⊤ (s * p - α) μ E₁ / C₁
            ≤ (C₁ * lpQuasiNorm p μ g ^ p) / C₁ := ENNReal.div_le_div_right hgap C₁
          _ = lpQuasiNorm p μ g ^ p := by
              rw [mul_comm, ENNReal.mul_div_cancel_right hC₁_pos.ne' hC₁_top]
      have hroot := ENNReal.rpow_le_rpow hdiv (one_div_nonneg.mpr hp.le)
      rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one] at hroot
    refine hdot_le.trans (mul_le_mul_right (ENNReal.rpow_le_rpow ?_ hp.le) C₁)
    rw [hajlaszNorm_def]
    exact le_add_self
  have hE₂_le : codimHausdorffContent ⊤ (s * p - α) μ E₂ ≤ C₂ * hajlaszNorm s p μ u ^ p := by
    have hmed_half : ∀ x ∈ E₂, (1 / 2 : ℝ) ≤ |median μ u (Metric.ball x 1)| := by
      intro x hx
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp hU x (hEU hx.1)
      have htend : Tendsto (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
      obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hδ)).exists
      have hrn : 0 < (2⁻¹ : ℝ) ^ n := by positivity
      have hball_U : Metric.ball x ((2⁻¹ : ℝ) ^ n) ⊆ U :=
        (Metric.ball_subset_ball hn.le).trans hδ_sub
      have h1_med : (1 : ℝ) ≤ median μ u (Metric.ball x ((2⁻¹ : ℝ) ^ n)) :=
        le_median_of_forall_le hu.inL0 Metric.isOpen_ball.measurableSet
          (hstand.measure_ball_pos x hrn) (hstand.measure_ball_lt_top x hrn)
          fun z hz ↦ h1U z (hball_U hz)
      have hnot : |median μ u (Metric.ball x (1 * (2⁻¹ : ℝ) ^ n)) -
          median μ u (Metric.ball x 1)| < 1 / 2 := by
        by_contra! hge
        exact hx.2 ⟨hx.1, n, hge⟩
      rw [one_mul] at hnot
      have htri := abs_sub_le (median μ u (Metric.ball x ((2⁻¹ : ℝ) ^ n)))
        (median μ u (Metric.ball x 1)) 0
      rw [sub_zero, sub_zero, abs_of_nonneg (by linarith)] at htri
      linarith
    have hball_int : ∀ x ∈ E₂, μ (Metric.ball x 1) ≤
        ENNReal.ofReal (2 ^ (p + 1)) * ∫⁻ y in Metric.ball x 1, (u y).abs ^ p ∂μ := by
      intro x hx
      have hmed := abs_median_le_laverage_rpow hu.inL0 Metric.isOpen_ball.measurableSet
        (hstand.measure_ball_pos x zero_lt_one) (hstand.measure_ball_lt_top x zero_lt_one) hp
      have hhalf_enn : ENNReal.ofReal (1 / 2 : ℝ) ≤
          (2 * ⨍⁻ y in Metric.ball x 1, (u y).abs ^ p ∂μ) ^ (1 / p) :=
        (ENNReal.ofReal_le_ofReal (hmed_half x hx)).trans hmed
      have hrpow := ENNReal.rpow_le_rpow hhalf_enn hp.le
      rw [ENNReal.ofReal_rpow_of_nonneg (by norm_num) hp.le, ← ENNReal.rpow_mul,
        one_div_mul_cancel hp.ne', ENNReal.rpow_one, setLAverage_eq] at hrpow
      have hB1_pos := hstand.measure_ball_pos x zero_lt_one
      have hB1_top := hstand.measure_ball_lt_top x zero_lt_one
      have hmul : μ (Metric.ball x 1) * ENNReal.ofReal ((1 / 2 : ℝ) ^ p) ≤
          2 * ∫⁻ y in Metric.ball x 1, (u y).abs ^ p ∂μ := by
        calc μ (Metric.ball x 1) * ENNReal.ofReal ((1 / 2 : ℝ) ^ p)
            ≤ μ (Metric.ball x 1) *
                (2 * ((∫⁻ y in Metric.ball x 1, (u y).abs ^ p ∂μ) / μ (Metric.ball x 1))) :=
              mul_le_mul_right hrpow _
          _ = 2 * ((∫⁻ y in Metric.ball x 1, (u y).abs ^ p ∂μ) / μ (Metric.ball x 1) *
                μ (Metric.ball x 1)) := by ring
          _ = 2 * ∫⁻ y in Metric.ball x 1, (u y).abs ^ p ∂μ := by
              rw [ENNReal.div_mul_cancel hB1_pos.ne' hB1_top.ne]
      have hhalf_ne0 : ENNReal.ofReal ((1 / 2 : ℝ) ^ p) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      have hdiv := ENNReal.div_le_div_right hmul (ENNReal.ofReal ((1 / 2 : ℝ) ^ p))
      rw [ENNReal.mul_div_cancel_right hhalf_ne0 ENNReal.ofReal_ne_top] at hdiv
      refine hdiv.trans_eq ?_
      have h2_eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
      have h2p_eq : (2 : ℝ) * ((1 / 2 : ℝ) ^ p)⁻¹ = 2 ^ (p + 1) := by
        rw [one_div, Real.inv_rpow (by norm_num), inv_inv, Real.rpow_add zero_lt_two,
          Real.rpow_one, mul_comm]
      rw [ENNReal.div_eq_inv_mul, mul_left_comm, ← mul_assoc,
        ← ENNReal.ofReal_inv_of_pos (by positivity), h2_eq,
        ← ENNReal.ofReal_mul (by norm_num), h2p_eq]
    obtain ⟨v, hvE₂, hdisj, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_ball
      E₂ (fun x ↦ x) (fun _ ↦ 1) 1 (fun _ _ ↦ le_rfl) 5 (by norm_num)
    have hv_cnt : v.Countable := hdisj.countable_of_isOpen (fun _ _ ↦ Metric.isOpen_ball)
      (fun x _ ↦ Metric.nonempty_ball.mpr zero_lt_one)
    have : Countable v := hv_cnt.to_subtype
    have hE₂_cov : E₂ ⊆ ⋃ x : v, Metric.ball (x : X) (5 * 1) := fun y hy ↦ by
      obtain ⟨b, hbv, hyb⟩ := hcov y hy
      exact mem_iUnion.mpr ⟨⟨b, hbv⟩, hyb (Metric.mem_ball_self zero_lt_one)⟩
    have hcov_est := codimHausdorffContent_le_of_cover (ρ := ⊤) (d := s * p - α) (μ := μ)
      (fun x : v ↦ (x : X)) (fun _ : v ↦ (5 * 1 : ℝ))
      (fun _ ↦ ⟨by norm_num, le_top⟩) hE₂_cov
    have hspα_pos : 0 < s * p - α := sub_pos.mpr hαsp
    have hterm_est : ∀ x : v,
        μ (Metric.ball (x : X) (5 * 1)) / ENNReal.ofReal ((5 * 1 : ℝ) ^ (s * p - α)) ≤
          C₂ * ∫⁻ y in Metric.ball (x : X) 1, (u y).abs ^ p ∂μ := fun x ↦ by
      have h5_sub : Metric.ball (x : X) (5 * 1) ⊆ Metric.ball (x : X) ((2 : ℝ) ^ 3 * 1) :=
        Metric.ball_subset_ball (by norm_num)
      have hdoub : μ (Metric.ball (x : X) (5 * 1)) ≤
          ENNReal.ofReal (c_μ ^ 3) * μ (Metric.ball (x : X) 1) :=
        (measure_mono h5_sub).trans (hstand.measure_ball_two_pow_mul_le 3 (x : X) zero_lt_one)
      have hC₂_eq : ENNReal.ofReal (c_μ ^ 3) / ENNReal.ofReal ((5 * 1 : ℝ) ^ (s * p - α)) *
          ENNReal.ofReal (2 ^ (p + 1)) = C₂ := by
        rw [mul_one, ← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos (by norm_num) _),
          ← ENNReal.ofReal_mul (div_nonneg (pow_nonneg hcμ_pos.le 3)
            (Real.rpow_nonneg (by norm_num) _))]
        congr 1
        ring
      calc μ (Metric.ball (x : X) (5 * 1)) / ENNReal.ofReal ((5 * 1 : ℝ) ^ (s * p - α))
          ≤ (ENNReal.ofReal (c_μ ^ 3) * μ (Metric.ball (x : X) 1)) /
              ENNReal.ofReal ((5 * 1 : ℝ) ^ (s * p - α)) := ENNReal.div_le_div_right hdoub _
        _ = (ENNReal.ofReal (c_μ ^ 3) / ENNReal.ofReal ((5 * 1 : ℝ) ^ (s * p - α))) *
              μ (Metric.ball (x : X) 1) := by
            rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]; ring
        _ ≤ (ENNReal.ofReal (c_μ ^ 3) / ENNReal.ofReal ((5 * 1 : ℝ) ^ (s * p - α))) *
              (ENNReal.ofReal (2 ^ (p + 1)) * ∫⁻ y in Metric.ball (x : X) 1, (u y).abs ^ p ∂μ) :=
            mul_le_mul_right (hball_int x.1 (hvE₂ x.2)) _
        _ = C₂ * ∫⁻ y in Metric.ball (x : X) 1, (u y).abs ^ p ∂μ := by
            rw [← mul_assoc, hC₂_eq]
    have hsum_balls : (∑' x : v, ∫⁻ y in Metric.ball (x : X) 1, (u y).abs ^ p ∂μ) ≤
        ∫⁻ y, (u y).abs ^ p ∂μ := by
      rw [← lintegral_biUnion hv_cnt (fun _ _ ↦ Metric.isOpen_ball.measurableSet) hdisj]
      exact setLIntegral_le_lintegral _ _
    have hE₂_lp : codimHausdorffContent ⊤ (s * p - α) μ E₂ ≤
        C₂ * lpQuasiNorm p μ (fun y ↦ (u y).abs) ^ p := by
      calc codimHausdorffContent ⊤ (s * p - α) μ E₂
          ≤ ∑' x : v, μ (Metric.ball (x : X) (5 * 1)) /
              ENNReal.ofReal ((5 * 1 : ℝ) ^ (s * p - α)) := hcov_est
        _ ≤ ∑' x : v, C₂ * ∫⁻ y in Metric.ball (x : X) 1, (u y).abs ^ p ∂μ :=
            tsum_le_tsum hterm_est
        _ = C₂ * ∑' x : v, ∫⁻ y in Metric.ball (x : X) 1, (u y).abs ^ p ∂μ :=
            ENNReal.tsum_mul_left
        _ ≤ C₂ * ∫⁻ y, (u y).abs ^ p ∂μ := mul_le_mul_right hsum_balls C₂
        _ = C₂ * lpQuasiNorm p μ (fun y ↦ (u y).abs) ^ p := by rw [lpQuasiNorm_rpow hp]
    refine hE₂_lp.trans (mul_le_mul_right (ENNReal.rpow_le_rpow ?_ hp.le) C₂)
    rw [hajlaszNorm_def]
    exact le_self_add
  calc codimHausdorffContent ⊤ (s * p - α) μ E
      ≤ codimHausdorffContent ⊤ (s * p - α) μ (E₁ ∪ E₂) :=
        codimHausdorffContent_mono ⊤ (s * p - α) μ hE_sub
    _ ≤ codimHausdorffContent ⊤ (s * p - α) μ E₁ +
          codimHausdorffContent ⊤ (s * p - α) μ E₂ :=
        codimHausdorffContent_union_le ⊤ (s * p - α) μ E₁ E₂
    _ ≤ C₁ * hajlaszNorm s p μ u ^ p + C₂ * hajlaszNorm s p μ u ^ p := add_le_add hE₁_le hE₂_le
    _ = C * hajlaszNorm s p μ u ^ p := by dsimp only [C]; ring

/-- Relative-capacity domination of unrestricted codimension-`(s * p - α)` Hausdorff content on
subsets of `annulus κ O (κ ^ j)` (`lem:homogeneous Cap and Hauss est`). -/
theorem codimHausdorffContent_div_le_relCap {c_μ c_R κ : ℝ} {μ : Measure X}
    (hstand : IsStandingMetricMeasure c_μ c_R κ μ) {s p Λ α : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hp : 0 < p) (hΛ : 1 < Λ) (hα0 : 0 < α) (hαsp : α < s * p) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C < ⊤ ∧
      ∀ (O : X) (j : ℕ) {E : Set X}, E ⊆ annulus κ O (κ ^ j) →
        codimHausdorffContent ⊤ (s * p - α) μ E / ENNReal.ofReal (κ ^ ((j : ℝ) * α)) ≤
          C * relCap s p μ E (scaledAnnulus κ Λ O (κ ^ j)) := by
  classical
  have : μ.IsComplete := hstand.isComplete
  have hκ_pos : 0 < κ := hstand.κ_pos
  have hκ_gt1 : 1 < κ := hstand.one_lt_κ
  have hcμ_pos : 0 < c_μ := hstand.c_μ_pos
  have hΛ_pos : 0 < Λ := zero_lt_one.trans hΛ
  have h1Λ_pos : 0 < 1 - Λ⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hΛ)
  let k₀ : ℕ := ⌊Real.logb 2 (2 * κ / (1 - Λ⁻¹))⌋₊ + 1
  have hk₀_ge : 2 * κ / (1 - Λ⁻¹) ≤ (2 : ℝ) ^ k₀ := by
    have hpos : 0 < 2 * κ / (1 - Λ⁻¹) := by positivity
    have hlt : Real.logb 2 (2 * κ / (1 - Λ⁻¹)) < (k₀ : ℝ) := by
      simpa only [k₀, Nat.cast_add, Nat.cast_one] using
        Nat.lt_floor_add_one (Real.logb 2 (2 * κ / (1 - Λ⁻¹)))
    have hrpow : 2 * κ / (1 - Λ⁻¹) < (2 : ℝ) ^ (k₀ : ℝ) :=
      (Real.logb_lt_iff_lt_rpow one_lt_two hpos).mp hlt
    simpa only [Real.rpow_natCast] using hrpow.le
  let C₁ : ℝ≥0∞ := ENNReal.ofReal
    (c_μ ^ k₀ * 2 ^ (p + 1) * (2 * Λ * κ) ^ (s * p) / κ ^ (s * p - α))
  let C₂ : ℝ≥0∞ := codimGapConst s p α c_μ κ * ENNReal.ofReal ((1 - Λ⁻¹) ^ α)
  let C : ℝ≥0∞ := max C₁ C₂
  have hC₁_pos : 0 < C₁ := ENNReal.ofReal_pos.mpr (by positivity)
  have hC₁_top : C₁ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hC₂_pos : 0 < C₂ := ENNReal.mul_pos (codimGapConst_pos hp hα0 hcμ_pos hκ_gt1).ne'
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos h1Λ_pos α)).ne'
  have hC₂_top : C₂ ≠ ⊤ :=
    ENNReal.mul_ne_top (codimGapConst_ne_top s p α c_μ κ) ENNReal.ofReal_ne_top
  have hC_pos : 0 < C := lt_of_lt_of_le hC₁_pos (le_max_left _ _)
  have hC_top : C ≠ ⊤ := (max_lt hC₁_top.lt_top hC₂_top.lt_top).ne
  refine ⟨C, hC_pos, hC_top.lt_top, fun O j {E} hE_sub ↦ ?_⟩
  suffices hinv : codimHausdorffContent ⊤ (s * p - α) μ E /
      ENNReal.ofReal (κ ^ ((j : ℝ) * α)) / C ≤ relCap s p μ E (scaledAnnulus κ Λ O (κ ^ j)) by
    calc codimHausdorffContent ⊤ (s * p - α) μ E / ENNReal.ofReal (κ ^ ((j : ℝ) * α))
        = (codimHausdorffContent ⊤ (s * p - α) μ E /
            ENNReal.ofReal (κ ^ ((j : ℝ) * α)) / C) * C :=
          (ENNReal.div_mul_cancel hC_pos.ne' hC_top).symm
      _ = C * (codimHausdorffContent ⊤ (s * p - α) μ E /
            ENNReal.ofReal (κ ^ ((j : ℝ) * α)) / C) := mul_comm _ _
      _ ≤ C * relCap s p μ E (scaledAnnulus κ Λ O (κ ^ j)) := mul_le_mul_right hinv C
  rw [relCap_def]
  refine le_sInf ?_
  rintro _ ⟨v, hv, rfl⟩
  let ΛA : Set X := scaledAnnulus κ Λ O (κ ^ j)
  suffices htest : codimHausdorffContent ⊤ (s * p - α) μ E / ENNReal.ofReal (κ ^ ((j : ℝ) * α)) ≤
      C * ((∫⁻ x in ΛA, (v x).abs ^ p ∂μ) / ENNReal.ofReal (Metric.diam ΛA ^ (s * p)) +
        sInf { gnorm | ∃ g, IsSGradient s μ v g ∧ gnorm = ∫⁻ x in ΛA, g x ^ p ∂μ }) by
    calc codimHausdorffContent ⊤ (s * p - α) μ E / ENNReal.ofReal (κ ^ ((j : ℝ) * α)) / C
        ≤ (C * ((∫⁻ x in ΛA, (v x).abs ^ p ∂μ) / ENNReal.ofReal (Metric.diam ΛA ^ (s * p)) +
            sInf { gnorm | ∃ g, IsSGradient s μ v g ∧ gnorm = ∫⁻ x in ΛA, g x ^ p ∂μ })) / C :=
          ENNReal.div_le_div_right htest C
      _ = (∫⁻ x in ΛA, (v x).abs ^ p ∂μ) / ENNReal.ofReal (Metric.diam ΛA ^ (s * p)) +
            sInf { gnorm | ∃ g, IsSGradient s μ v g ∧ gnorm = ∫⁻ x in ΛA, g x ^ p ∂μ } := by
          rw [mul_comm, ENNReal.mul_div_cancel_right hC_pos.ne' hC_top]
  have hκj_pos : 0 < κ ^ j := pow_pos hκ_pos j
  let r₀ : ℝ := (1 - Λ⁻¹) * κ ^ j
  have hr₀_pos : 0 < r₀ := mul_pos h1Λ_pos hκj_pos
  have hball_sub_ΛA : ∀ x ∈ E, Metric.ball x r₀ ⊆ ΛA := by
    intro x hx z hz
    have hxA := hE_sub hx
    rw [mem_annulus_iff] at hxA
    rw [Metric.mem_ball] at hz
    rw [mem_scaledAnnulus_iff]
    constructor
    · have htri : dist z O ≤ dist z x + dist x O := dist_triangle z x O
      have h1_lt : 1 - Λ⁻¹ ≤ (Λ - 1) * κ := by
        have hΛ1 : 1 - Λ⁻¹ ≤ Λ - 1 := by
          have : Λ⁻¹ ≤ 1 := (inv_le_one_of_one_le₀ hΛ.le)
          have hmul : 1 ≤ Λ * 1 := by linarith
          have hsub : Λ⁻¹ + Λ ≥ 2 := by
            have h0 : 0 ≤ (Λ - 1) ^ 2 / Λ := div_nonneg (sq_nonneg _) hΛ_pos.le
            have h1 : (Λ - 1) ^ 2 / Λ = Λ + Λ⁻¹ - 2 := by
              field_simp [hΛ_pos.ne']; ring
            linarith
          linarith
        have h2 : Λ - 1 ≤ (Λ - 1) * κ := le_mul_of_one_le_right (sub_nonneg.mpr hΛ.le) hκ_gt1.le
        linarith
      nlinarith
    · have htri : dist x O ≤ dist x z + dist z O := dist_triangle x z O
      rw [dist_comm x z] at htri
      have hdiv : κ ^ j / Λ = Λ⁻¹ * κ ^ j := by rw [div_eq_inv_mul]
      linarith
  have hκα_pos : 0 < κ ^ ((j : ℝ) * α) := Real.rpow_pos_of_pos hκ_pos _
  by_cases hcase1 : ∃ x ∈ E, (1 / 2 : ℝ) ≤ |median μ v (Metric.ball x r₀)|
  · obtain ⟨x, hxE, hmed⟩ := hcase1
    have hmed_est := abs_median_le_laverage_rpow hv.1.inL0 Metric.isOpen_ball.measurableSet
      (hstand.measure_ball_pos x hr₀_pos) (hstand.measure_ball_lt_top x hr₀_pos) hp
    have hhalf_enn : ENNReal.ofReal (1 / 2 : ℝ) ≤
        (2 * ⨍⁻ y in Metric.ball x r₀, (v y).abs ^ p ∂μ) ^ (1 / p) :=
      (ENNReal.ofReal_le_ofReal hmed).trans hmed_est
    have hrpow := ENNReal.rpow_le_rpow hhalf_enn hp.le
    rw [ENNReal.ofReal_rpow_of_nonneg (by norm_num) hp.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp.ne', ENNReal.rpow_one, setLAverage_eq] at hrpow
    have hBr₀_pos := hstand.measure_ball_pos x hr₀_pos
    have hBr₀_top := hstand.measure_ball_lt_top x hr₀_pos
    have hμBr₀_le : μ (Metric.ball x r₀) ≤
        ENNReal.ofReal (2 ^ (p + 1)) * ∫⁻ y in ΛA, (v y).abs ^ p ∂μ := by
      have hmul : μ (Metric.ball x r₀) * ENNReal.ofReal ((1 / 2 : ℝ) ^ p) ≤
          2 * ∫⁻ y in Metric.ball x r₀, (v y).abs ^ p ∂μ := by
        calc μ (Metric.ball x r₀) * ENNReal.ofReal ((1 / 2 : ℝ) ^ p)
            ≤ μ (Metric.ball x r₀) *
                (2 * ((∫⁻ y in Metric.ball x r₀, (v y).abs ^ p ∂μ) / μ (Metric.ball x r₀))) :=
              mul_le_mul_right hrpow _
          _ = 2 * ((∫⁻ y in Metric.ball x r₀, (v y).abs ^ p ∂μ) / μ (Metric.ball x r₀) *
                μ (Metric.ball x r₀)) := by ring
          _ = 2 * ∫⁻ y in Metric.ball x r₀, (v y).abs ^ p ∂μ := by
              rw [ENNReal.div_mul_cancel hBr₀_pos.ne' hBr₀_top.ne]
      have hhalf_ne0 : ENNReal.ofReal ((1 / 2 : ℝ) ^ p) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      have hdiv := ENNReal.div_le_div_right hmul (ENNReal.ofReal ((1 / 2 : ℝ) ^ p))
      rw [ENNReal.mul_div_cancel_right hhalf_ne0 ENNReal.ofReal_ne_top] at hdiv
      refine hdiv.trans ?_
      have h2_eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
      have h2p_eq : (2 : ℝ) * ((1 / 2 : ℝ) ^ p)⁻¹ = 2 ^ (p + 1) := by
        rw [one_div, Real.inv_rpow (by norm_num), inv_inv, Real.rpow_add zero_lt_two,
          Real.rpow_one, mul_comm]
      rw [ENNReal.div_eq_inv_mul, mul_left_comm, ← mul_assoc,
        ← ENNReal.ofReal_inv_of_pos (by positivity), h2_eq,
        ← ENNReal.ofReal_mul (by norm_num), h2p_eq]
      exact mul_le_mul_right (lintegral_mono_set (hball_sub_ΛA x hxE)) _
    have hO_sub : Metric.ball O (κ ^ (j + 1)) ⊆ Metric.ball x ((2 : ℝ) ^ k₀ * r₀) := by
      intro z hz
      have hxA := hE_sub hxE
      rw [mem_annulus_iff, ← pow_succ'] at hxA
      rw [Metric.mem_ball] at hz ⊢
      have htri : dist z x ≤ dist z O + dist O x := dist_triangle z O x
      rw [dist_comm O x] at htri
      have h2κ : 2 * κ * κ ^ j ≤ (2 : ℝ) ^ k₀ * r₀ := by
        have hmul := mul_le_mul_of_nonneg_right hk₀_ge hr₀_pos.le
        have hlhs : 2 * κ / (1 - Λ⁻¹) * r₀ = 2 * κ * κ ^ j := by
          dsimp only [r₀]; field_simp [h1Λ_pos.ne']
        rwa [hlhs] at hmul
      have hpow : κ ^ (j + 1) = κ * κ ^ j := pow_succ' κ j
      linarith [hxA.1, hpow]
    have hμO_le : μ (Metric.ball O (κ ^ (j + 1))) ≤
        ENNReal.ofReal (c_μ ^ k₀ * 2 ^ (p + 1)) * ∫⁻ y in ΛA, (v y).abs ^ p ∂μ := by
      calc μ (Metric.ball O (κ ^ (j + 1)))
          ≤ μ (Metric.ball x ((2 : ℝ) ^ k₀ * r₀)) := measure_mono hO_sub
        _ ≤ ENNReal.ofReal (c_μ ^ k₀) * μ (Metric.ball x r₀) :=
            hstand.measure_ball_two_pow_mul_le k₀ x hr₀_pos
        _ ≤ ENNReal.ofReal (c_μ ^ k₀) *
              (ENNReal.ofReal (2 ^ (p + 1)) * ∫⁻ y in ΛA, (v y).abs ^ p ∂μ) :=
            mul_le_mul_right hμBr₀_le _
        _ = ENNReal.ofReal (c_μ ^ k₀ * 2 ^ (p + 1)) * ∫⁻ y in ΛA, (v y).abs ^ p ∂μ := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hcμ_pos.le k₀)]
    have hE_ball : E ⊆ Metric.ball O (κ ^ (j + 1)) :=
      hE_sub.trans (by simpa only [pow_succ'] using annulus_subset_ball κ O (κ ^ j))
    have hH_le := codimHausdorffContent_le_ball (ρ := ⊤) (d := s * p - α) (μ := μ)
      (pow_pos hκ_pos (j + 1)) le_top hE_ball
    have hden_eq : (κ ^ (j + 1)) ^ (s * p - α) * κ ^ ((j : ℝ) * α) =
        κ ^ (s * p - α) * (κ ^ j) ^ (s * p) := by
      have h1 : (κ ^ (j + 1)) ^ (s * p - α) = κ ^ (s * p - α) * (κ ^ j) ^ (s * p - α) := by
        rw [pow_succ', Real.mul_rpow hκ_pos.le hκj_pos.le]
      have h2 : (κ ^ j) ^ (s * p - α) * κ ^ ((j : ℝ) * α) = (κ ^ j) ^ (s * p) := by
        rw [← Real.rpow_natCast _ j, ← Real.rpow_mul hκ_pos.le, ← Real.rpow_add hκ_pos,
          ← mul_add, sub_add_cancel, Real.rpow_mul hκ_pos.le, Real.rpow_natCast]
      rw [h1, mul_assoc, h2]
    have hdiam_le : Metric.diam ΛA ^ (s * p) ≤ (2 * Λ * κ) ^ (s * p) * (κ ^ j) ^ (s * p) := by
      have h1 := diam_scaledAnnulus_le hκ_pos.le hΛ_pos.le hκj_pos.le O
      have h2 := Real.rpow_le_rpow Metric.diam_nonneg h1 (mul_pos hs0 hp).le
      rwa [Real.mul_rpow (by positivity) hκj_pos.le] at h2
    have hinv_le : ENNReal.ofReal (Metric.diam ΛA ^ (s * p)) *
        (ENNReal.ofReal (κ ^ (s * p - α) * (κ ^ j) ^ (s * p)))⁻¹ ≤
        ENNReal.ofReal ((2 * Λ * κ) ^ (s * p) / κ ^ (s * p - α)) := by
      rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_inv_le_iff₀ (by positivity)]
      calc Metric.diam ΛA ^ (s * p)
          ≤ (2 * Λ * κ) ^ (s * p) * (κ ^ j) ^ (s * p) := hdiam_le
        _ = (2 * Λ * κ) ^ (s * p) / κ ^ (s * p - α) *
              (κ ^ (s * p - α) * (κ ^ j) ^ (s * p)) := by
            field_simp [(Real.rpow_pos_of_pos hκ_pos (s * p - α)).ne']
    have hC₁_prod : ENNReal.ofReal (c_μ ^ k₀ * 2 ^ (p + 1)) *
        ENNReal.ofReal ((2 * Λ * κ) ^ (s * p) / κ ^ (s * p - α)) = C₁ := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    have hdiam_pos : 0 < Metric.diam ΛA := hstand.diam_scaledAnnulus_pos O hκj_pos hΛ.le
    have hdiam_ne0 : ENNReal.ofReal (Metric.diam ΛA ^ (s * p)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hdiam_pos (s * p))).ne'
    have hdiv_step : μ (Metric.ball O (κ ^ (j + 1))) /
          ENNReal.ofReal (κ ^ (s * p - α) * (κ ^ j) ^ (s * p)) ≤
        C₁ * ((∫⁻ y in ΛA, (v y).abs ^ p ∂μ) / ENNReal.ofReal (Metric.diam ΛA ^ (s * p))) := by
      calc μ (Metric.ball O (κ ^ (j + 1))) / ENNReal.ofReal (κ ^ (s * p - α) * (κ ^ j) ^ (s * p))
          ≤ (ENNReal.ofReal (c_μ ^ k₀ * 2 ^ (p + 1)) * ∫⁻ y in ΛA, (v y).abs ^ p ∂μ) *
              (ENNReal.ofReal (κ ^ (s * p - α) * (κ ^ j) ^ (s * p)))⁻¹ := by
            rw [ENNReal.div_eq_inv_mul]
            exact (mul_le_mul_right hμO_le _).trans_eq (mul_comm _ _)
        _ = ENNReal.ofReal (c_μ ^ k₀ * 2 ^ (p + 1)) *
              (ENNReal.ofReal (Metric.diam ΛA ^ (s * p)) *
                (ENNReal.ofReal (κ ^ (s * p - α) * (κ ^ j) ^ (s * p)))⁻¹) *
              ((∫⁻ y in ΛA, (v y).abs ^ p ∂μ) / ENNReal.ofReal (Metric.diam ΛA ^ (s * p))) := by
            rw [ENNReal.div_eq_inv_mul]
            have hmul_c : ENNReal.ofReal (Metric.diam ΛA ^ (s * p)) *
                (ENNReal.ofReal (Metric.diam ΛA ^ (s * p)))⁻¹ = 1 :=
              ENNReal.mul_inv_cancel hdiam_ne0 ENNReal.ofReal_ne_top
            calc ENNReal.ofReal (c_μ ^ k₀ * 2 ^ (p + 1)) * (∫⁻ y in ΛA, (v y).abs ^ p ∂μ) *
                  (ENNReal.ofReal (κ ^ (s * p - α) * (κ ^ j) ^ (s * p)))⁻¹
                = ENNReal.ofReal (c_μ ^ k₀ * 2 ^ (p + 1)) *
                    (ENNReal.ofReal (Metric.diam ΛA ^ (s * p)) *
                      (ENNReal.ofReal (Metric.diam ΛA ^ (s * p)))⁻¹) *
                    (∫⁻ y in ΛA, (v y).abs ^ p ∂μ) *
                    (ENNReal.ofReal (κ ^ (s * p - α) * (κ ^ j) ^ (s * p)))⁻¹ := by
                  rw [hmul_c, mul_one]
              _ = _ := by ring
        _ ≤ C₁ * ((∫⁻ y in ΛA, (v y).abs ^ p ∂μ) / ENNReal.ofReal (Metric.diam ΛA ^ (s * p))) := by
            rw [← hC₁_prod]
            gcongr
    have hstep1 : codimHausdorffContent ⊤ (s * p - α) μ E / ENNReal.ofReal (κ ^ ((j : ℝ) * α)) ≤
        C₁ * ((∫⁻ y in ΛA, (v y).abs ^ p ∂μ) / ENNReal.ofReal (Metric.diam ΛA ^ (s * p))) := by
      calc codimHausdorffContent ⊤ (s * p - α) μ E / ENNReal.ofReal (κ ^ ((j : ℝ) * α))
          ≤ (μ (Metric.ball O (κ ^ (j + 1))) /
                ENNReal.ofReal ((κ ^ (j + 1)) ^ (s * p - α))) /
              ENNReal.ofReal (κ ^ ((j : ℝ) * α)) := ENNReal.div_le_div_right hH_le _
        _ = μ (Metric.ball O (κ ^ (j + 1))) /
              ENNReal.ofReal (κ ^ (s * p - α) * (κ ^ j) ^ (s * p)) := by
            rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ← mul_assoc,
              mul_comm (ENNReal.ofReal (κ ^ ((j : ℝ) * α)))⁻¹,
              ← ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr
                (Real.rpow_pos_of_pos (pow_pos hκ_pos (j + 1)) _)).ne')
                (Or.inl ENNReal.ofReal_ne_top),
              ← ENNReal.ofReal_mul (Real.rpow_nonneg (pow_nonneg hκ_pos.le (j + 1)) _),
              hden_eq, ENNReal.div_eq_inv_mul]
        _ ≤ C₁ * ((∫⁻ y in ΛA, (v y).abs ^ p ∂μ) /
              ENNReal.ofReal (Metric.diam ΛA ^ (s * p))) := hdiv_step
    exact hstep1.trans (mul_le_mul' (le_max_left _ _) le_self_add)
  · push Not at hcase1
    obtain ⟨F₁, hF₁_cap, hF₁_lim, -, -⟩ :=
      exists_quasicontinuous_medianLimsup hstand hs0 hs1 hp hv.1
    let F₂ : Set X := {x | v x ≠ medianLimsup μ v x}
    have hF₂_cap : hajlaszCapacity s p μ F₂ = 0 :=
      hajlaszCapacity_eq_zero_ne_medianLimsup hstand hs0 hs1 hp hv.1 hv.2.1 .rfl
    obtain ⟨C_h, -, hCh_top, hcap_haus⟩ :=
      codimHausdorffContent_le_hajlaszCapacity hstand hs0 hp hα0 hαsp
    have hF₁_haus : codimHausdorffContent ⊤ (s * p - α) μ F₁ = 0 :=
      le_antisymm ((hcap_haus F₁).trans (by simp [hF₁_cap])) bot_le
    have hF₂_haus : codimHausdorffContent ⊤ (s * p - α) μ F₂ = 0 :=
      le_antisymm ((hcap_haus F₂).trans (by simp [hF₂_cap])) bot_le
    let E' : Set X := E \ (F₁ ∪ F₂)
    have hE_le_E' : codimHausdorffContent ⊤ (s * p - α) μ E ≤
        codimHausdorffContent ⊤ (s * p - α) μ E' := by
      have hsub : E ⊆ E' ∪ (F₁ ∪ F₂) := fun x hx ↦ by
        by_cases hxF : x ∈ F₁ ∪ F₂
        · exact Or.inr hxF
        · exact Or.inl ⟨hx, hxF⟩
      calc codimHausdorffContent ⊤ (s * p - α) μ E
          ≤ codimHausdorffContent ⊤ (s * p - α) μ (E' ∪ (F₁ ∪ F₂)) :=
            codimHausdorffContent_mono ⊤ (s * p - α) μ hsub
        _ ≤ codimHausdorffContent ⊤ (s * p - α) μ E' +
              codimHausdorffContent ⊤ (s * p - α) μ (F₁ ∪ F₂) :=
            codimHausdorffContent_union_le ⊤ (s * p - α) μ E' (F₁ ∪ F₂)
        _ ≤ codimHausdorffContent ⊤ (s * p - α) μ E' +
              (codimHausdorffContent ⊤ (s * p - α) μ F₁ +
                codimHausdorffContent ⊤ (s * p - α) μ F₂) :=
            add_le_add le_rfl (codimHausdorffContent_union_le ⊤ (s * p - α) μ F₁ F₂)
        _ = codimHausdorffContent ⊤ (s * p - α) μ E' := by
            rw [hF₁_haus, hF₂_haus, add_zero, add_zero]
    have hgap_E' : ∀ x ∈ E', ∃ n : ℕ, (1 / 2 : ℝ) ≤
        |median μ v (Metric.ball x (r₀ * κ⁻¹ ^ n)) - median μ v (Metric.ball x r₀)| := by
      intro x hx
      have hxE : x ∈ E := hx.1
      have hx1 : x ∉ F₁ := fun h ↦ hx.2 (Or.inl h)
      have hx2 : x ∉ F₂ := fun h ↦ hx.2 (Or.inr h)
      have hv_eq : v x = medianLimsup μ v x := not_not.mp hx2
      obtain ⟨hnb, hnt, hlim_r, -⟩ := hF₁_lim x hx1
      have h1_ml : (1 : EReal) ≤ medianLimsup μ v x := hv_eq ▸ hv.2.2 x hxE
      have h1_real : (1 : ℝ) ≤ (medianLimsup μ v x).toReal := by
        simpa only [EReal.toReal_one] using
          EReal.toReal_le_toReal h1_ml (EReal.coe_ne_bot 1) hnt
      have hmed_lt : |median μ v (Metric.ball x r₀)| < 1 / 2 := hcase1 x hxE
      have hdiff_gt : (1 / 2 : ℝ) <
          |(medianLimsup μ v x).toReal - median μ v (Metric.ball x r₀)| := by
        have hle := (abs_lt.mp hmed_lt).2
        have hsub : (1 / 2 : ℝ) < (medianLimsup μ v x).toReal - median μ v (Metric.ball x r₀) := by
          linarith
        exact hsub.trans_le (le_abs_self _)
      have hr_tend : Tendsto (fun n : ℕ ↦ r₀ * κ⁻¹ ^ n) atTop (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall fun n ↦ ?_⟩
        · have hκinv_lt1 : κ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hκ_gt1
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hκ_pos.le)
            hκinv_lt1).const_mul r₀
        · exact mul_pos hr₀_pos (pow_pos (inv_pos.mpr hκ_pos) n)
      have hlim_seq : Tendsto (fun n : ℕ ↦
          |median μ v (Metric.ball x (r₀ * κ⁻¹ ^ n)) - median μ v (Metric.ball x r₀)|)
          atTop (𝓝 |(medianLimsup μ v x).toReal - median μ v (Metric.ball x r₀)|) :=
        ((hlim_r.comp hr_tend).sub tendsto_const_nhds).abs
      obtain ⟨n, hn⟩ := (hlim_seq.eventually (lt_mem_nhds hdiff_gt)).exists
      exact ⟨n, hn.le⟩
    have hC₂_sInf : codimHausdorffContent ⊤ (s * p - α) μ E / ENNReal.ofReal (κ ^ ((j : ℝ) * α)) ≤
        C₂ * sInf { gnorm | ∃ g, IsSGradient s μ v g ∧ gnorm = ∫⁻ x in ΛA, g x ^ p ∂μ } := by
      suffices hdiv : codimHausdorffContent ⊤ (s * p - α) μ E /
          ENNReal.ofReal (κ ^ ((j : ℝ) * α)) / C₂ ≤
          sInf { gnorm | ∃ g, IsSGradient s μ v g ∧ gnorm = ∫⁻ x in ΛA, g x ^ p ∂μ } by
        calc codimHausdorffContent ⊤ (s * p - α) μ E / ENNReal.ofReal (κ ^ ((j : ℝ) * α))
            = (codimHausdorffContent ⊤ (s * p - α) μ E /
                ENNReal.ofReal (κ ^ ((j : ℝ) * α)) / C₂) * C₂ :=
              (ENNReal.div_mul_cancel hC₂_pos.ne' hC₂_top).symm
          _ = C₂ * (codimHausdorffContent ⊤ (s * p - α) μ E /
                ENNReal.ofReal (κ ^ ((j : ℝ) * α)) / C₂) := mul_comm _ _
          _ ≤ C₂ * sInf { gnorm | ∃ g, IsSGradient s μ v g ∧
                gnorm = ∫⁻ x in ΛA, g x ^ p ∂μ } := mul_le_mul_right hdiv C₂
      refine le_sInf ?_
      rintro _ ⟨g, hg, rfl⟩
      have hgap := (hE_le_E'.trans (codimHausdorffContent_le_of_ball_median_gap hstand hs0 hp hα0
        hαsp hκ_gt1 hr₀_pos hg (S := E') (Ω := ΛA) (fun x hx ↦ hball_sub_ΛA x hx.1) hgap_E'))
      have hr₀_split : ENNReal.ofReal (r₀ ^ α) / ENNReal.ofReal (κ ^ ((j : ℝ) * α)) =
          ENNReal.ofReal ((1 - Λ⁻¹) ^ α) := by
        rw [← ENNReal.ofReal_div_of_pos hκα_pos]
        congr 1
        dsimp only [r₀]
        rw [Real.mul_rpow h1Λ_pos.le hκj_pos.le, ← Real.rpow_natCast _ j,
          ← Real.rpow_mul hκ_pos.le, mul_div_cancel_right₀ _ hκα_pos.ne']
      have hE_div : codimHausdorffContent ⊤ (s * p - α) μ E / ENNReal.ofReal (κ ^ ((j : ℝ) * α)) ≤
          C₂ * ∫⁻ x in ΛA, g x ^ p ∂μ := by
        calc codimHausdorffContent ⊤ (s * p - α) μ E / ENNReal.ofReal (κ ^ ((j : ℝ) * α))
            ≤ (codimGapConst s p α c_μ κ * ENNReal.ofReal (r₀ ^ α) *
                ∫⁻ x in ΛA, g x ^ p ∂μ) / ENNReal.ofReal (κ ^ ((j : ℝ) * α)) :=
              ENNReal.div_le_div_right hgap _
          _ = codimGapConst s p α c_μ κ *
                (ENNReal.ofReal (r₀ ^ α) / ENNReal.ofReal (κ ^ ((j : ℝ) * α))) *
                ∫⁻ x in ΛA, g x ^ p ∂μ := by
              rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]; ring
          _ = C₂ * ∫⁻ x in ΛA, g x ^ p ∂μ := by rw [hr₀_split]
      calc codimHausdorffContent ⊤ (s * p - α) μ E / ENNReal.ofReal (κ ^ ((j : ℝ) * α)) / C₂
          ≤ (C₂ * ∫⁻ x in ΛA, g x ^ p ∂μ) / C₂ := ENNReal.div_le_div_right hE_div C₂
        _ = ∫⁻ x in ΛA, g x ^ p ∂μ := by
            rw [mul_comm, ENNReal.mul_div_cancel_right hC₂_pos.ne' hC₂_top]
    exact hC₂_sInf.trans (mul_le_mul' (le_max_right _ _) le_add_self)

end CapComparison

/-! ### 3. Hausdorff-Content Thinness and Limit at Infinity Theorems -/

section HausdorffThinness

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- If `E` is `(s, p)`-thin at infinity with `0 < s ≤ 1`, `0 < p < ∞`, and `s * p ≤ σ` (for an
iterated reverse doubling exponent `σ`), then the restricted codimension-`(s * p - α)` Hausdorff
content tail series converges to `0` for every `0 < α < s * p` (`thm:e.hthin`). -/
theorem tendsto_sum_codimHausdorffContent_of_isSPThinAtInfinity {c_μ c_R κ c_σ σ : ℝ}
    {μ : Measure X} (hstand : IsStandingMetricMeasure c_μ c_R κ μ)
    (hσ : IteratedReverseDoublingWith c_σ σ μ) {s p : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hp : 0 < p) (hsp : s * p ≤ σ) {O : X} {E : Set X}
    (hthin : IsSPThinAtInfinity s p κ μ O E) {α : ℝ} (hα0 : 0 < α) (hαsp : α < s * p) :
    Tendsto
      (fun m : ℕ ↦ ∑' j : ℕ,
        if m ≤ j then
          codimHausdorffContent (ENNReal.ofReal (κ ^ (j + 1))) (s * p - α) μ
            (E ∩ annulus κ O (κ ^ j)) / ENNReal.ofReal (κ ^ ((j : ℝ) * α))
        else 0)
      atTop (𝓝 0) := by
  have hd0 : 0 ≤ s * p - α := (sub_pos.mpr hαsp).le
  have hdσ : s * p - α ≤ σ := by linarith
  obtain ⟨C₁, -, hC₁_top, hrest⟩ :=
    codimHausdorffContent_restricted_le_unrestricted hstand hσ hd0 hdσ
  obtain ⟨C₂, -, hC₂_top, hcap⟩ :=
    codimHausdorffContent_div_le_relCap hstand hs0 hs1 hp (by norm_num : (1 : ℝ) < 2) hα0 hαsp
  have htsum_ne : (∑' j : ℕ,
      codimHausdorffContent (ENNReal.ofReal (κ ^ (j + 1))) (s * p - α) μ
        (E ∩ annulus κ O (κ ^ j)) / ENNReal.ofReal (κ ^ ((j : ℝ) * α))) ≠ ⊤ := by
    have hterm : ∀ j : ℕ,
        codimHausdorffContent (ENNReal.ofReal (κ ^ (j + 1))) (s * p - α) μ
          (E ∩ annulus κ O (κ ^ j)) / ENNReal.ofReal (κ ^ ((j : ℝ) * α)) ≤
        (C₁ * C₂) * relCap s p μ (E ∩ annulus κ O (κ ^ j)) (scaledAnnulus κ 2 O (κ ^ j)) := by
      intro j
      have hEO : E ∩ annulus κ O (κ ^ j) ⊆ Metric.ball O (κ ^ (j + 1)) :=
        Set.inter_subset_right.trans
          (by simpa only [pow_succ'] using annulus_subset_ball κ O (κ ^ j))
      have h1 := hrest O (pow_pos hstand.κ_pos (j + 1)) hEO
      have h2 := hcap O j (Set.inter_subset_right (s := E) (t := annulus κ O (κ ^ j)))
      calc codimHausdorffContent (ENNReal.ofReal (κ ^ (j + 1))) (s * p - α) μ
              (E ∩ annulus κ O (κ ^ j)) / ENNReal.ofReal (κ ^ ((j : ℝ) * α))
          ≤ (C₁ * codimHausdorffContent ⊤ (s * p - α) μ (E ∩ annulus κ O (κ ^ j))) /
              ENNReal.ofReal (κ ^ ((j : ℝ) * α)) := ENNReal.div_le_div_right h1 _
        _ = C₁ * (codimHausdorffContent ⊤ (s * p - α) μ (E ∩ annulus κ O (κ ^ j)) /
              ENNReal.ofReal (κ ^ ((j : ℝ) * α))) := by
            rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]; ring
        _ ≤ C₁ * (C₂ * relCap s p μ (E ∩ annulus κ O (κ ^ j)) (scaledAnnulus κ 2 O (κ ^ j))) :=
            mul_le_mul_right h2 C₁
        _ = (C₁ * C₂) * relCap s p μ (E ∩ annulus κ O (κ ^ j)) (scaledAnnulus κ 2 O (κ ^ j)) :=
            (mul_assoc _ _ _).symm
    have hrel_ne := hthin.tsum_ne_top hstand hp (by norm_num : (1 : ℝ) < 2)
    have hbound : (∑' j : ℕ, (C₁ * C₂) *
        relCap s p μ (E ∩ annulus κ O (κ ^ j)) (scaledAnnulus κ 2 O (κ ^ j))) ≠ ⊤ := by
      rw [ENNReal.tsum_mul_left]
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hC₁_top.ne hC₂_top.ne) hrel_ne
    exact ne_top_of_le_ne_top hbound (tsum_le_tsum hterm)
  exact (tendsto_tsum_ite_le_zero_iff_tsum_ne_top fun j ↦
    ne_top_of_tsum_ne_top htsum_ne j).mpr htsum_ne

/-- Canonical-exponent variant of `tendsto_sum_codimHausdorffContent_of_isSPThinAtInfinity`
with `σ = -Real.logb κ c_R`. -/
theorem tendsto_sum_codimHausdorffContent_of_isSPThinAtInfinity_of_le_neg_logb {c_μ c_R κ : ℝ}
    {μ : Measure X} (hstand : IsStandingMetricMeasure c_μ c_R κ μ) {s p : ℝ} (hs0 : 0 < s)
    (hs1 : s ≤ 1) (hp : 0 < p) (hsp : s * p ≤ -Real.logb κ c_R) {O : X} {E : Set X}
    (hthin : IsSPThinAtInfinity s p κ μ O E) {α : ℝ} (hα0 : 0 < α) (hαsp : α < s * p) :
    Tendsto
      (fun m : ℕ ↦ ∑' j : ℕ,
        if m ≤ j then
          codimHausdorffContent (ENNReal.ofReal (κ ^ (j + 1))) (s * p - α) μ
            (E ∩ annulus κ O (κ ^ j)) / ENNReal.ofReal (κ ^ ((j : ℝ) * α))
        else 0)
      atTop (𝓝 0) :=
  tendsto_sum_codimHausdorffContent_of_isSPThinAtInfinity hstand
    hstand.iteratedReverseDoublingWith hs0 hs1 hp hsp hthin hα0 hαsp

/-- Combined `(s, p)`-thinness and Hausdorff-content thinness limit-at-infinity theorem for
quasicontinuous functions in `\dot{M}^{s,p}(X)` (`s * p < σ`). -/
theorem exists_isSPThinAtInfinity_codimHausdorffContent_hasLimitAtInfinityOutside
    {c_μ c_R κ c_σ σ : ℝ} {μ : Measure X} (hstand : IsStandingMetricMeasure c_μ c_R κ μ)
    (hσ : IteratedReverseDoublingWith c_σ σ μ) {s p : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hp : 0 < p) (hsp : s * p < σ) {u : X → EReal} (hu : MemDotHajlasz s p μ u)
    (hu_qc : IsMSpQuasicontinuous s p μ u) :
    ∃ c : ℝ,
      (∀ O : X, Tendsto (fun j : ℕ ↦ median μ u (annulus κ O (κ ^ j))) atTop (𝓝 c)) ∧
      ∀ O : X, ∃ E : Set X,
        IsSPThinAtInfinity s p κ μ O E ∧
        (∀ {α : ℝ}, 0 < α → α < s * p →
          Tendsto
            (fun m : ℕ ↦ ∑' j : ℕ,
              if m ≤ j then
                codimHausdorffContent (ENNReal.ofReal (κ ^ (j + 1))) (s * p - α) μ
                  (E ∩ annulus κ O (κ ^ j)) / ENNReal.ofReal (κ ^ ((j : ℝ) * α))
              else 0)
            atTop (𝓝 0)) ∧
        HasLimitAtInfinityOutside u O E c := by
  obtain ⟨c, hmed, hlim⟩ :=
    exists_isSPThinAtInfinity_hasLimitAtInfinityOutside_of_memDotHajlasz hstand hσ hs0 hp hsp hu
      hu_qc
  refine ⟨c, hmed, fun O ↦ ?_⟩
  obtain ⟨E, hE_thin, hE_lim⟩ := hlim O
  exact ⟨E, hE_thin,
    fun hα0 hαsp ↦ tendsto_sum_codimHausdorffContent_of_isSPThinAtInfinity hstand hσ hs0 hs1 hp
      hsp.le hE_thin hα0 hαsp,
    hE_lim⟩

/-- Main Hausdorff-content limit-at-infinity theorem for quasicontinuous functions in
`\dot{M}^{s,p}(X)` (`0 < s ≤ 1`, `0 < p < ∞`, `s * p < σ`; `thm:msp haus est`): for every
basepoint `O`, there is an exceptional set `E` thin in codimension-`(s * p - α)` Hausdorff content
for all `0 < α < s * p` outside which `u(x) → c` as `dist x O → ∞`, where `c` is the
`O`-independent annulus-median limit from Lemma `l4`. -/
theorem exists_codimHausdorffContent_thin_hasLimitAtInfinityOutside {c_μ c_R κ c_σ σ : ℝ}
    {μ : Measure X} (hstand : IsStandingMetricMeasure c_μ c_R κ μ)
    (hσ : IteratedReverseDoublingWith c_σ σ μ) {s p : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hp : 0 < p) (hsp : s * p < σ) {u : X → EReal} (hu : MemDotHajlasz s p μ u)
    (hu_qc : IsMSpQuasicontinuous s p μ u) :
    ∃ c : ℝ,
      (∀ O : X, Tendsto (fun j : ℕ ↦ median μ u (annulus κ O (κ ^ j))) atTop (𝓝 c)) ∧
      ∀ O : X, ∃ E : Set X,
        (∀ {α : ℝ}, 0 < α → α < s * p →
          Tendsto
            (fun m : ℕ ↦ ∑' j : ℕ,
              if m ≤ j then
                codimHausdorffContent (ENNReal.ofReal (κ ^ (j + 1))) (s * p - α) μ
                  (E ∩ annulus κ O (κ ^ j)) / ENNReal.ofReal (κ ^ ((j : ℝ) * α))
              else 0)
            atTop (𝓝 0)) ∧
        HasLimitAtInfinityOutside u O E c := by
  obtain ⟨c, hmed, hO⟩ :=
    exists_isSPThinAtInfinity_codimHausdorffContent_hasLimitAtInfinityOutside hstand hσ hs0 hs1 hp
      hsp hu hu_qc
  exact ⟨c, hmed, fun O ↦ let ⟨E, _, hE_h, hE_lim⟩ := hO O; ⟨E, hE_h, hE_lim⟩⟩

/-- Canonical-exponent variant of
`exists_codimHausdorffContent_thin_hasLimitAtInfinityOutside` using `σ = -Real.logb κ c_R`. -/
theorem exists_codimHausdorffContent_thin_hasLimitAtInfinityOutside_of_lt_neg_logb
    {c_μ c_R κ : ℝ} {μ : Measure X} (hstand : IsStandingMetricMeasure c_μ c_R κ μ)
    {s p : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (hp : 0 < p) (hsp : s * p < -Real.logb κ c_R)
    {u : X → EReal} (hu : MemDotHajlasz s p μ u) (hu_qc : IsMSpQuasicontinuous s p μ u) :
    ∃ c : ℝ,
      (∀ O : X, Tendsto (fun j : ℕ ↦ median μ u (annulus κ O (κ ^ j))) atTop (𝓝 c)) ∧
      ∀ O : X, ∃ E : Set X,
        (∀ {α : ℝ}, 0 < α → α < s * p →
          Tendsto
            (fun m : ℕ ↦ ∑' j : ℕ,
              if m ≤ j then
                codimHausdorffContent (ENNReal.ofReal (κ ^ (j + 1))) (s * p - α) μ
                  (E ∩ annulus κ O (κ ^ j)) / ENNReal.ofReal (κ ^ ((j : ℝ) * α))
              else 0)
            atTop (𝓝 0)) ∧
        HasLimitAtInfinityOutside u O E c :=
  exists_codimHausdorffContent_thin_hasLimitAtInfinityOutside hstand
    hstand.iteratedReverseDoublingWith hs0 hs1 hp hsp hu hu_qc

end HausdorffThinness

/-! ### 4. Non-Vacuity Witness on Completed ℝ² -/

section NonVacuity

open scoped Papers.arxiv_2506_05037

/-- Non-vacuity witness on completed Lebesgue measure on `EuclideanSpace ℝ (Fin 2)` with
`s = 1 / 2`, `p = 2`, `σ = 2` (`s * p = 1 < 2 = σ`), and `α = 1 / 2`: the tent cutoff
`u x = max 0 (1 - dist x 0)` lies in `\dot{M}^{1/2, 2}(ℝ^2)`, is quasicontinuous, and admits an
exceptional set `E` with unbounded complement along which the restricted codimension-`(1 / 2)`
Hausdorff content series tends to `0` and `u x → 0`. -/
theorem exists_nonvacuous_codimHausdorffContent_witness_euclidean :
    ∃ (u : NullMeasurableSpace (EuclideanSpace ℝ (Fin 2)) volume → EReal)
      (E : Set (NullMeasurableSpace (EuclideanSpace ℝ (Fin 2)) volume)),
      MemDotHajlasz (1 / 2) 2
        (volume.completion : Measure (NullMeasurableSpace (EuclideanSpace ℝ (Fin 2)) volume)) u ∧
      IsMSpQuasicontinuous (1 / 2) 2
        (volume.completion : Measure (NullMeasurableSpace (EuclideanSpace ℝ (Fin 2)) volume)) u ∧
      Tendsto
        (fun m : ℕ ↦ ∑' j : ℕ,
          if m ≤ j then
            codimHausdorffContent (ENNReal.ofReal ((2 : ℝ) ^ (j + 1))) ((1 / 2) * 2 - 1 / 2)
              (volume.completion : Measure (NullMeasurableSpace (EuclideanSpace ℝ (Fin 2)) volume))
              (E ∩ annulus 2 ((0 : EuclideanSpace ℝ (Fin 2)) :
                NullMeasurableSpace (EuclideanSpace ℝ (Fin 2)) volume) ((2 : ℝ) ^ j)) /
              ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * (1 / 2)))
          else 0)
        atTop (𝓝 0) ∧
      HasLimitAtInfinityOutside u
        ((0 : EuclideanSpace ℝ (Fin 2)) : NullMeasurableSpace (EuclideanSpace ℝ (Fin 2)) volume)
        E 0 ∧
      ∀ N : ℕ, ∃ x : NullMeasurableSpace (EuclideanSpace ℝ (Fin 2)) volume,
        x ∉ E ∧
        (N : ℝ) < dist x ((0 : EuclideanSpace ℝ (Fin 2)) :
          NullMeasurableSpace (EuclideanSpace ℝ (Fin 2)) volume) := by
  let μ : Measure (NullMeasurableSpace (EuclideanSpace ℝ (Fin 2)) volume) := volume.completion
  let O : NullMeasurableSpace (EuclideanSpace ℝ (Fin 2)) volume :=
    (0 : EuclideanSpace ℝ (Fin 2))
  have hstand := isStandingMetricMeasure_euclidean_completion 2
  have hlog : -Real.logb 2 ((2 : ℝ)⁻¹ ^ 2) = 2 := by
    rw [Real.logb_pow, Real.logb_inv, Real.logb_self_eq_one one_lt_two]
    norm_num
  have hσ : IteratedReverseDoublingWith (((2 : ℝ)⁻¹ ^ 2)⁻¹) 2 μ := by
    simpa only [hlog] using hstand.iteratedReverseDoublingWith
  let u : NullMeasurableSpace (EuclideanSpace ℝ (Fin 2)) volume → EReal :=
    fun x ↦ ((max (0 : ℝ) (1 - dist x O) : ℝ) : EReal)
  have hu_mem : MemHajlasz (1 / 2) 2 μ u := by
    simpa only [div_one] using memHajlasz_cutoff (s := 1 / 2) (p := 2) (by norm_num)
      (by norm_num) (by norm_num) O zero_lt_one (hstand.measure_ball_lt_top O zero_lt_one)
  have hu_qc : IsMSpQuasicontinuous (1 / 2) 2 μ u :=
    IsMSpQuasicontinuous.of_continuous (by norm_num) μ
      (continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const)))
  obtain ⟨c, hmed, hO⟩ :=
    exists_isSPThinAtInfinity_codimHausdorffContent_hasLimitAtInfinityOutside hstand hσ
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (1 / 2 : ℝ) * 2 < 2) hu_mem.memDotHajlasz hu_qc
  have hc0 : c = 0 := tendsto_nhds_unique (hmed O)
    (tendsto_median_annulus_zero_of_inLp hstand (by norm_num) hu_mem.inLp O)
  obtain ⟨E, hE_thin, hE_haus, hE_lim⟩ := hO O
  rw [hc0] at hE_lim
  refine ⟨u, E, hu_mem.memDotHajlasz, hu_qc, hE_haus (by norm_num) (by norm_num), hE_lim, ?_⟩
  exact exists_not_mem_dist_gt_of_isSPThinAtInfinity hstand hσ (by norm_num) (by norm_num)
    (by norm_num) hE_thin

end NonVacuity

end

end Papers.arxiv_2506_05037
