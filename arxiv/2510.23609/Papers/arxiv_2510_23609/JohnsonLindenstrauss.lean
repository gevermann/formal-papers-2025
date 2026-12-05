module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rami Luisto, "A short survey on almost orthogonal vectors in a few specific large dimensions",
arXiv:2510.23609 (v1), https://arxiv.org/abs/2510.23609v1. Original paper copyright (c) 2025
Rami Luisto, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2510_23609.Basic
public import TauCeti.Probability.Distributions.ChiSquared.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Moments.Basic
import Papers.arxiv_2510_23609.SphericalCaps
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Johnson–Lindenstrauss Lemma with Constant 8 and Almost Orthogonal Vector Bounds

This module formalizes the constant-8 Johnson–Lindenstrauss lemma and the resulting almost
orthogonal vector bounds from Section 4.2 of Rami Luisto,
*A short survey on almost orthogonal vectors in a few specific large dimensions*
(`arXiv:2510.23609v1`), proved under standard Lean axioms:

1. **Exact constant-8 Johnson–Lindenstrauss lemma**: for `0 < ε < 1`, finite `S ⊂ ℝ^N` of size
   `k`, and `n > 8 * log k / ε ^ 2`, there exists `L : ℝ^N →ₗ[ℝ] ℝ^n` preserving pairwise squared
   distances in `S` within `1 ± ε`, via balanced scaling `c_ε ^ 2 = 2 * ε / log ((1+ε)/(1-ε))`.
2. **Cosine-similarity distortion of orthonormal vectors**: if `L` satisfies `(1 ± ε)` on
   `{0, v, w}` for orthonormal `v, w`, then `|cosineSimilarity (L v) (L w)| ≤ 2 * ε / (1 - ε)`.
   Counterexamples for every `n ≥ 1` (and `n = 768` with `8 * log 3 / ε ^ 2 < 768`) refute the
   weaker denominator `1 + ε`.
3. **Exponential almost-orthogonal existence**: applying the lemma to the standard basis of `ℝ^N`
   plus `0` with `ε = t / (2 + t)` (`t > 0`) gives `N` pairwise `t`-almost orthogonal vectors in
   `ℝ^n` whenever `N < exp (n / 8 * (t / (2 + t)) ^ 2) - 1`, yielding `13` `(2 / 5)`-almost
   orthogonal and `6` `(1 / 3)`-almost orthogonal vectors in `ℝ^{768}`, eventual existence of
   `n + 1` pairwise `t`-almost orthogonal vectors in `ℝ^n`, and a spherical-cap counterexample to
   the unrepaired `2 * t / (1 - t)` exponent.

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2510_23609`:

* `chiSquaredMeasure_balanced_two_sided_le_exp`,
  `exists_linearMap_johnsonLindenstrauss_const_eight`,
  `exists_linearMap_johnsonLindenstrauss_finset`
* `cosineSimilarity_image_orthonormal_bounds`,
  `exists_counterexample_jl_lower_bound_one_add_eps`,
  `exists_counterexample_jl_lower_bound_fin768`
* `exists_pairwiseAlmostOrthogonal_of_jl`, `exists_thirteen_almostOrthogonal_fin768`,
  `exists_six_almostOrthogonal_fin768`, `eventually_exists_gt_dim_pairwiseAlmostOrthogonal`,
  `exists_counterexample_jl_dimension_bound_unrepaired`

## Source correspondence

* `main.tex` (`arXiv:2510.23609v1`):
  - Lemma 4.1 (`\label{lemma:Johnson-Lindenstrauss}`, lines 692–701):
    `exists_linearMap_johnsonLindenstrauss_const_eight`,
    `exists_linearMap_johnsonLindenstrauss_finset`.
  - Section 4.2 (`\label{eq:t_eps_relationship}`, lines 723–742):
    `cosineSimilarity_image_orthonormal_bounds`,
    `exists_counterexample_jl_lower_bound_one_add_eps`,
    `exists_counterexample_jl_lower_bound_fin768`.
  - Section 4.2 (`\label{eq:JL-dimension_bound}` and `n = 768` calculation, lines 743–762):
    `exists_pairwiseAlmostOrthogonal_of_jl`, `exists_thirteen_almostOrthogonal_fin768`,
    `exists_six_almostOrthogonal_fin768`, `eventually_exists_gt_dim_pairwiseAlmostOrthogonal`,
    `exists_counterexample_jl_dimension_bound_unrepaired`.

## Formalization notes

* Equation `\label{eq:t_eps_relationship}` (lines 738–740) writes `-2 * ε / (1 + ε)` instead of
  `-2 * ε / (1 - ε)` on the left-hand side; refuted for all `n ≥ 1` (and at `n = 768` with
  `8 * log 3 / ε ^ 2 < 768`) by `exists_counterexample_jl_lower_bound_one_add_eps` and
  `exists_counterexample_jl_lower_bound_fin768` (see `Papers/arxiv_2510_23609/README.md`).
* Equation `\label{eq:JL-dimension_bound}` (lines 758–760) substitutes `2 * t / (1 - t)` instead
  of `ε = t / (2 + t)`; refuted at `n = 768`, `t = 9 / 10` by
  `exists_counterexample_jl_dimension_bound_unrepaired` (see `Papers/arxiv_2510_23609/README.md`).
* Lines 746–755 plug `ε = 1 / 6` (`N ≤ 13`), giving threshold `2 * ε / (1 - ε) = 2 / 5`
  (`exists_thirteen_almostOrthogonal_fin768`), whereas exact threshold `t = 1 / 3` uses
  `ε = 1 / 7` (`exists_six_almostOrthogonal_fin768`).
-/

public section

namespace Papers.arxiv_2510_23609

open MeasureTheory ProbabilityTheory Metric Set Real InnerProductGeometry
open scoped ENNReal NNReal Topology RealInnerProductSpace

noncomputable section

section ConstantEightJL

/-- For every `x ∈ (0, 1)`, letting `L = log ((1 + x) / (1 - x))` and
`a = (1 + x) * L / (2 * x)`, we have `x ^ 2 / 2 ≤ a - 1 - log a`. -/
private lemma half_sq_le_balanced_rate {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    x ^ 2 / 2 ≤
      (1 + x) * Real.log ((1 + x) / (1 - x)) / (2 * x) - 1 -
        Real.log ((1 + x) * Real.log ((1 + x) / (1 - x)) / (2 * x)) := by
  let L : ℝ → ℝ := fun t ↦ Real.log ((1 + t) / (1 - t))
  have hL_deriv : ∀ s ∈ Ico (0 : ℝ) 1, HasDerivAt L (2 / (1 - s ^ 2)) s := fun s hs ↦ by
    have h1s : 0 < 1 + s := by linarith [hs.1]
    have h1ms : 0 < 1 - s := by linarith [hs.2]
    have h1ms2 : 1 - s ^ 2 ≠ 0 := by nlinarith [hs.1, hs.2]
    have hq : HasDerivAt (fun u : ℝ ↦ (1 + u) / (1 - u)) (2 / (1 - s) ^ 2) s :=
      (((hasDerivAt_id' s).const_add 1).div ((hasDerivAt_id' s).const_sub 1)
        h1ms.ne').congr_deriv (by ring)
    refine (hq.log (div_pos h1s h1ms).ne').congr_deriv ?_
    field_simp [h1s.ne', h1ms.ne', h1ms2]; ring
  have hL_bounds : ∀ t : ℝ, 0 < t → t < 1 →
      2 * t < L t ∧ L t < 2 * t / (1 - t ^ 2) := fun t ht0 ht1 ↦ by
    constructor
    · let g₁ : ℝ → ℝ := fun u ↦ L u - 2 * u
      have hg₁_deriv : ∀ s ∈ Ico (0 : ℝ) 1,
          HasDerivAt g₁ (2 * s ^ 2 / (1 - s ^ 2)) s := fun s hs ↦ by
        have h1ms2 : 1 - s ^ 2 ≠ 0 := by nlinarith [hs.1, hs.2]
        refine ((hL_deriv s hs).sub ((hasDerivAt_id' s).const_mul 2)).congr_deriv ?_
        field_simp [h1ms2]; ring
      have hstrict : StrictMonoOn g₁ (Ico 0 1) :=
        strictMonoOn_of_deriv_pos (convex_Ico 0 1)
          (fun s hs ↦ (hg₁_deriv s hs).continuousAt.continuousWithinAt)
          (fun s hs ↦ by
            rw [interior_Ico] at hs; rw [(hg₁_deriv s ⟨hs.1.le, hs.2⟩).deriv]
            have hs0 : 0 < s := hs.1
            have h1ms2 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
            positivity)
      have hlt := hstrict ⟨le_rfl, zero_lt_one⟩ ⟨ht0.le, ht1⟩ ht0
      simp only [g₁, L, add_zero, sub_zero, div_one, Real.log_one, mul_zero, sub_self] at hlt
      linarith
    · let g₂ : ℝ → ℝ := fun u ↦ 2 * u / (1 - u ^ 2) - L u
      have hg₂_deriv : ∀ s ∈ Ico (0 : ℝ) 1,
          HasDerivAt g₂ (4 * s ^ 2 / (1 - s ^ 2) ^ 2) s := fun s hs ↦ by
        have h1ms2 : 1 - s ^ 2 ≠ 0 := by nlinarith [hs.1, hs.2]
        have hnum : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 s := by
          simpa using (hasDerivAt_id' s).const_mul 2
        have hden : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2) (-2 * s) s :=
          (((hasDerivAt_id' s).pow 2).const_sub 1).congr_deriv (by ring)
        have hq := (hnum.div hden h1ms2).congr_deriv
          (by ring : (2 * (1 - s ^ 2) - 2 * s * (-2 * s)) / (1 - s ^ 2) ^ 2 =
            (2 * (1 + s ^ 2)) / (1 - s ^ 2) ^ 2)
        refine (hq.sub (hL_deriv s hs)).congr_deriv ?_
        field_simp [h1ms2]; ring
      have hstrict : StrictMonoOn g₂ (Ico 0 1) :=
        strictMonoOn_of_deriv_pos (convex_Ico 0 1)
          (fun s hs ↦ (hg₂_deriv s hs).continuousAt.continuousWithinAt)
          (fun s hs ↦ by
            rw [interior_Ico] at hs; rw [(hg₂_deriv s ⟨hs.1.le, hs.2⟩).deriv]
            have hs0 : 0 < s := hs.1
            have h1ms2 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
            positivity)
      have hlt := hstrict ⟨le_rfl, zero_lt_one⟩ ⟨ht0.le, ht1⟩ ht0
      simp only [g₂, L, mul_zero, zero_pow two_ne_zero, sub_zero, add_zero, div_one,
        Real.log_one, sub_self] at hlt
      linarith
  let a : ℝ → ℝ := fun t ↦ (1 + t) * L t / (2 * t)
  let f : ℝ → ℝ := fun t ↦ a t - 1 - Real.log (a t) - t ^ 2 / 2
  have ha_gt_one : ∀ t ∈ Ioo (0 : ℝ) 1, 1 < a t := fun t ⟨ht0, ht1⟩ ↦ by
    dsimp only [a]; rw [one_lt_div (by positivity)]; nlinarith [(hL_bounds t ht0 ht1).1]
  have hf_deriv : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt f
        (((2 * t / (1 - t) - L t) / (2 * t ^ 2)) * (1 - (a t)⁻¹) - t) t := by
    rintro t ⟨ht0, ht1⟩
    have h1t : 0 < 1 + t := by linarith
    have h1mt : 0 < 1 - t := by linarith
    have h1mt2 : 1 - t ^ 2 ≠ 0 := by nlinarith
    have ha_d : HasDerivAt a ((2 * t / (1 - t) - L t) / (2 * t ^ 2)) t := by
      have hnum : HasDerivAt (fun u : ℝ ↦ (1 + u) * L u)
          (1 * L t + (1 + t) * (2 / (1 - t ^ 2))) t :=
        ((hasDerivAt_id' t).const_add 1).mul (hL_deriv t ⟨ht0.le, ht1⟩)
      have hden : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 t := by
        simpa using (hasDerivAt_id' t).const_mul 2
      refine (hnum.div hden (by positivity : (2 * t) ≠ 0)).congr_deriv ?_
      field_simp [ht0.ne', h1t.ne', h1mt.ne', h1mt2]; ring
    have ha_pos : 0 < a t := lt_trans zero_lt_one (ha_gt_one t ⟨ht0, ht1⟩)
    have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) t t :=
      (((hasDerivAt_id' t).pow 2).div_const 2).congr_deriv (by ring)
    exact (((ha_d.sub_const 1).sub (ha_d.log ha_pos.ne')).sub hsq).congr_deriv (by ring)
  have hf_deriv_nonneg : ∀ t ∈ Ioo (0 : ℝ) 1,
      0 ≤ ((2 * t / (1 - t) - L t) / (2 * t ^ 2)) * (1 - (a t)⁻¹) - t := by
    rintro t ⟨ht0, ht1⟩
    have h1t : 0 < 1 + t := by linarith
    have h1mt : 0 < 1 - t := by linarith
    have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith
    have hLb := hL_bounds t ht0 ht1
    set y : ℝ := L t / (2 * t)
    have hy1 : 1 < y := (one_lt_div (by positivity)).mpr hLb.1
    have hy2 : y < (1 - t ^ 2)⁻¹ := by
      dsimp only [y]; rw [div_lt_iff₀ (by positivity)]
      have h2 : L t < 2 * t / (1 - t ^ 2) := hLb.2
      rwa [div_eq_mul_inv, mul_comm (2 * t)] at h2
    have hP_pos : 0 < -(1 - t ^ 2) * y ^ 2 + (2 - t ^ 2 + t ^ 4) * y - 1 := by
      have hid : -(1 - t ^ 2) * y ^ 2 + (2 - t ^ 2 + t ^ 4) * y - 1 =
          (1 - t ^ 2) * (y - 1) * ((1 - t ^ 2)⁻¹ - y) + t ^ 4 * y := by
        field_simp [h1mt2.ne']; ring
      have h1 := mul_pos (mul_pos h1mt2 (sub_pos.mpr hy1)) (sub_pos.mpr hy2)
      have h2 : 0 < t ^ 4 * y := by positivity
      linarith
    have hy_pos : 0 < y := lt_trans zero_lt_one hy1
    have hL_eq : L t = 2 * t * y := by dsimp only [y]; field_simp [ht0.ne']
    have ha_eq : a t = (1 + t) * y := by dsimp only [a]; rw [hL_eq]; field_simp [ht0.ne']
    have hrewrite :
        ((2 * t / (1 - t) - L t) / (2 * t ^ 2)) * (1 - (a t)⁻¹) - t =
          (-(1 - t ^ 2) * y ^ 2 + (2 - t ^ 2 + t ^ 4) * y - 1) / (t * (1 - t ^ 2) * y) := by
      rw [hL_eq, ha_eq]; field_simp [ht0.ne', h1t.ne', h1mt.ne', h1mt2.ne', hy_pos.ne']; ring
    rw [hrewrite]; exact (div_pos hP_pos (by positivity)).le
  have hf_mono : MonotoneOn f (Ioo 0 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo 0 1)
      (fun t ht ↦ (hf_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hf_deriv t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ hf_deriv_nonneg t (interior_subset ht))
  have hfx_nonneg : 0 ≤ f x := by
    by_contra hneg; push Not at hneg
    set t : ℝ := min (x / 2) (Real.sqrt (-f x))
    have ht0 : 0 < t := lt_min (by linarith) (Real.sqrt_pos.mpr (by linarith))
    have htx : t < x := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have ht1 : t < 1 := lt_trans htx hx1
    have hft_le_fx : f t ≤ f x := hf_mono ⟨ht0, ht1⟩ ⟨hx0, hx1⟩ htx.le
    have hlog_le := Real.log_le_sub_one_of_pos (lt_trans zero_lt_one (ha_gt_one t ⟨ht0, ht1⟩))
    have hft_ge : -(t ^ 2 / 2) ≤ f t := by dsimp only [f]; linarith
    have ht_sq : t ^ 2 ≤ -f x := by
      have h1 : t ≤ Real.sqrt (-f x) := min_le_right _ _
      have h2 : t ^ 2 ≤ Real.sqrt (-f x) ^ 2 := by nlinarith
      rwa [Real.sq_sqrt (by linarith)] at h2
    linarith
  dsimp only [f, a, L] at hfx_nonneg; linarith

/-- Balanced two-sided chi-squared tail bound with exact constant `1 / 4`: for `k ≥ 0` and
`0 < ε < 1`, setting `c₂ = 2 * ε / log ((1 + ε) / (1 - ε))`, we have
`(chiSquaredMeasure k).real {x | c₂ * x ≤ (1 - ε) * k ∨ (1 + ε) * k ≤ c₂ * x} ≤`
`2 * exp (-k * ε ^ 2 / 4)`. -/
theorem chiSquaredMeasure_balanced_two_sided_le_exp {k ε : ℝ} (hk : 0 ≤ k)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    let c₂ : ℝ := 2 * ε / Real.log ((1 + ε) / (1 - ε))
    (TauCeti.Probability.chiSquaredMeasure k).real
        {x : ℝ | c₂ * x ≤ (1 - ε) * k ∨ (1 + ε) * k ≤ c₂ * x} ≤
      2 * Real.exp (-k * ε ^ 2 / 4) := by
  intro c₂
  let _ := TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hk
  have h1p : 0 < 1 + ε := by linarith
  have h1m : 0 < 1 - ε := by linarith
  have hq_gt_one : 1 < (1 + ε) / (1 - ε) := (one_lt_div h1m).mpr (by linarith)
  have hL_pos : 0 < Real.log ((1 + ε) / (1 - ε)) := Real.log_pos hq_gt_one
  have hc2_pos : 0 < c₂ := div_pos (by positivity) hL_pos
  set αp : ℝ := (1 + ε) / c₂
  set αm : ℝ := (1 - ε) / c₂
  have hαp_eq : αp = (1 + ε) * Real.log ((1 + ε) / (1 - ε)) / (2 * ε) := by
    dsimp only [αp, c₂]; field_simp [hε0.ne', hL_pos.ne']
  have hαp_pos : 0 < αp := div_pos h1p hc2_pos
  have hαm_pos : 0 < αm := div_pos h1m hc2_pos
  have hrate_eq : αp - 1 - Real.log αp = αm - 1 - Real.log αm := by
    have hdiff_lin : αp - αm = Real.log ((1 + ε) / (1 - ε)) := by
      dsimp only [αp, αm, c₂]; field_simp [hε0.ne', hL_pos.ne']; ring
    have hdiff_log : Real.log αp - Real.log αm = Real.log ((1 + ε) / (1 - ε)) := by
      rw [← Real.log_div hαp_pos.ne' hαm_pos.ne']
      exact congrArg Real.log (by dsimp only [αp, αm]; field_simp [hc2_pos.ne'])
    linarith
  have hrate_ge : ε ^ 2 / 2 ≤ αp - 1 - Real.log αp := hαp_eq ▸ half_sq_le_balanced_rate hε0 hε1
  have hrate_m_ge : ε ^ 2 / 2 ≤ αm - 1 - Real.log αm := hrate_eq ▸ hrate_ge
  have hint : ∀ t : ℝ, t < 2⁻¹ →
      Integrable (fun x : ℝ ↦ Real.exp (t * x)) (TauCeti.Probability.chiSquaredMeasure k) := by
    intro t ht; rcases hk.eq_or_lt' with rfl | hk_pos
    · have hmem : t ∈ integrableExpSet id (TauCeti.Probability.chiSquaredMeasure 0) := by
        rw [TauCeti.Probability.integrableExpSet_id_chiSquaredMeasure_zero]; trivial
      simpa [integrableExpSet] using hmem
    · have hmem : t ∈ integrableExpSet id (TauCeti.Probability.chiSquaredMeasure k) := by
        rw [TauCeti.Probability.integrableExpSet_id_chiSquaredMeasure hk_pos, mem_Iio]
        rwa [one_div]
      simpa [integrableExpSet] using hmem
  have hαp_gt_one : 1 < αp := by
    have hne : (1 - ε) / (1 + ε) ≠ 1 := fun heq ↦ by
      have := (div_eq_one_iff_eq h1p.ne').mp heq; linarith
    have hlt := Real.log_lt_sub_one_of_pos (div_pos h1m h1p) hne
    rw [Real.log_div h1m.ne' h1p.ne'] at hlt
    have h1 : 1 - (1 - ε) / (1 + ε) < Real.log ((1 + ε) / (1 - ε)) := by
      rw [Real.log_div h1p.ne' h1m.ne']; linarith
    have heq : 1 - (1 - ε) / (1 + ε) = 2 * ε / (1 + ε) := by field_simp [h1p.ne']; ring
    rw [hαp_eq, one_lt_div (by positivity)]; linarith [(div_lt_iff₀ h1p).mp (heq ▸ h1)]
  have hαm_lt_one : αm < 1 := by
    have hlt := Real.log_lt_sub_one_of_pos (div_pos h1p h1m) hq_gt_one.ne'
    have heq : (1 + ε) / (1 - ε) - 1 = 2 * ε / (1 - ε) := by field_simp [h1m.ne']; ring
    have hαm_eq : αm = (1 - ε) * Real.log ((1 + ε) / (1 - ε)) / (2 * ε) := by
      dsimp only [αm, c₂]; field_simp [hε0.ne', hL_pos.ne']
    rw [hαm_eq, div_lt_one (by positivity)]; linarith [(lt_div_iff₀ h1m).mp (heq ▸ hlt)]
  have hupper : (TauCeti.Probability.chiSquaredMeasure k).real {x : ℝ | (1 + ε) * k ≤ c₂ * x} ≤
      Real.exp (-k * ε ^ 2 / 4) := by
    rw [show {x : ℝ | (1 + ε) * k ≤ c₂ * x} = {x : ℝ | αp * k ≤ x} by
      ext x; simp only [Set.mem_ofPred_eq, αp]
      rw [show (1 + ε) / c₂ * k = (1 + ε) * k / c₂ by ring, div_le_iff₀ hc2_pos, mul_comm c₂ x]]
    set t : ℝ := (1 - αp⁻¹) / 2
    have ht0 : 0 ≤ t := by dsimp only [t]; linarith [inv_le_one_of_one_le₀ hαp_gt_one.le]
    have ht_half : t < 2⁻¹ := by dsimp only [t]; linarith [inv_pos.mpr hαp_pos]
    refine (measure_ge_le_exp_mul_mgf (μ := TauCeti.Probability.chiSquaredMeasure k)
      (X := id) (αp * k) ht0 (hint t ht_half)).trans ?_
    rw [TauCeti.Probability.mgf_id_chiSquaredMeasure hk ht_half,
      show 1 - 2 * t = αp⁻¹ by dsimp only [t]; ring, Real.inv_rpow hαp_pos.le,
      Real.rpow_neg hαp_pos.le, inv_inv, Real.rpow_def_of_pos hαp_pos, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    rw [show -t * (αp * k) + Real.log αp * (k / 2) = -(k / 2) * (αp - 1 - Real.log αp) by
      dsimp only [t]; field_simp [hαp_pos.ne']; ring]
    linarith [mul_le_mul_of_nonneg_left hrate_ge (by positivity : 0 ≤ k / 2)]
  have hlower : (TauCeti.Probability.chiSquaredMeasure k).real {x : ℝ | c₂ * x ≤ (1 - ε) * k} ≤
      Real.exp (-k * ε ^ 2 / 4) := by
    rw [show {x : ℝ | c₂ * x ≤ (1 - ε) * k} = {x : ℝ | x ≤ αm * k} by
      ext x; simp only [Set.mem_ofPred_eq, αm]
      rw [show (1 - ε) / c₂ * k = (1 - ε) * k / c₂ by ring, le_div_iff₀ hc2_pos, mul_comm c₂ x]]
    set t : ℝ := (1 - αm⁻¹) / 2
    have ht0 : t ≤ 0 := by dsimp only [t]; linarith [(one_le_inv₀ hαm_pos).mpr hαm_lt_one.le]
    have ht_half : t < 2⁻¹ := lt_of_le_of_lt ht0 (by norm_num)
    refine (measure_le_le_exp_mul_mgf (μ := TauCeti.Probability.chiSquaredMeasure k)
      (X := id) (αm * k) ht0 (hint t ht_half)).trans ?_
    rw [TauCeti.Probability.mgf_id_chiSquaredMeasure hk ht_half,
      show 1 - 2 * t = αm⁻¹ by dsimp only [t]; ring, Real.inv_rpow hαm_pos.le,
      Real.rpow_neg hαm_pos.le, inv_inv, Real.rpow_def_of_pos hαm_pos, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    rw [show -t * (αm * k) + Real.log αm * (k / 2) = -(k / 2) * (αm - 1 - Real.log αm) by
      dsimp only [t]; field_simp [hαm_pos.ne']; ring]
    linarith [mul_le_mul_of_nonneg_left hrate_m_ge (by positivity : 0 ≤ k / 2)]
  change (TauCeti.Probability.chiSquaredMeasure k).real
      ({x : ℝ | c₂ * x ≤ (1 - ε) * k} ∪ {x : ℝ | (1 + ε) * k ≤ c₂ * x}) ≤ _
  exact (measureReal_union_le _ _).trans ((add_le_add hlower hupper).trans_eq (by ring))

private lemma iIndepFun_hasLaw_sum_gaussianReal {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {X : ι → Ω → ℝ} {m : ι → ℝ} {v : ι → ℝ≥0} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal (m i) (v i)) P) :
    HasLaw (fun ω ↦ ∑ i, X i ω) (gaussianReal (∑ i, m i) (∑ i, v i)) P := by
  classical
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hsum (s : Finset ι) :
      HasLaw (∑ i ∈ s, X i) (gaussianReal (∑ i ∈ s, m i) (∑ i ∈ s, v i)) P := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, gaussianReal_zero_var]
      exact hasLaw_dirac_of_ae_eq (.of_forall fun _ ↦ rfl)
    | @insert i s hi ih =>
      have hadd :=
        (hindep.indepFun_finsetSum_of_notMem₀ (fun j ↦ (hlaw j).aemeasurable) hi).symm.hasLaw_add
          (hlaw i) ih
      rw [gaussianReal_conv_gaussianReal] at hadd
      simpa only [Finset.sum_insert hi] using hadd
  have hX : (fun ω ↦ ∑ i, X i ω) = ∑ i, X i := by
    funext ω
    exact (Fintype.sum_apply ω X).symm
  rw [hX]
  exact hsum Finset.univ

private lemma hasLaw_dotProduct_pi_gaussianReal {ι : Type*} [Fintype ι]
    (v : EuclideanSpace ℝ ι) :
    HasLaw (fun g : ι → ℝ ↦ ∑ j, g j * v j) (gaussianReal 0 (‖v‖₊ ^ 2))
      (Measure.pi fun _ : ι ↦ gaussianReal (0 : ℝ) 1) := by
  let μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal (0 : ℝ) 1
  have hindep : iIndepFun (fun (j : ι) (g : ι → ℝ) ↦ g j * v j) μ := by
    have hpi : iIndepFun (fun (j : ι) (g : ι → ℝ) ↦ g j) μ :=
      iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
    simpa [Function.comp_def] using hpi.comp (fun j (x : ℝ) ↦ x * v j) (fun _ ↦ by fun_prop)
  have hlaw : ∀ j : ι,
      HasLaw (fun g : ι → ℝ ↦ g j * v j) (gaussianReal 0 (‖v j‖₊ ^ 2)) μ := fun j ↦ by
    have hcoord : HasLaw (fun g : ι → ℝ ↦ g j) (gaussianReal 0 1) μ :=
      ⟨(measurable_pi_apply j).aemeasurable, (measurePreserving_eval _ j).map_eq⟩
    have hm := gaussianReal_mul_const hcoord (v j)
    have hvj : NNReal.mk ((v j) ^ 2) (sq_nonneg _) * 1 = ‖v j‖₊ ^ 2 := by
      apply NNReal.coe_injective
      simp [Real.norm_eq_abs, sq_abs]
    simpa only [mul_zero, hvj] using hm
  have hsum := iIndepFun_hasLaw_sum_gaussianReal hindep hlaw
  have hvar : (∑ j : ι, ‖v j‖₊ ^ 2) = ‖v‖₊ ^ 2 := by
    apply NNReal.coe_injective
    push_cast
    simp only [EuclideanSpace.norm_sq_eq]
  have hzero : (∑ _j : ι, (0 : ℝ)) = 0 := Finset.sum_const_zero
  rwa [hzero, hvar] at hsum

private def jlGaussianMatrixMeasure (k n : ℕ) : Measure (Fin k → Fin n → ℝ) :=
  Measure.pi fun _ : Fin k ↦ Measure.pi fun _ : Fin n ↦ gaussianReal (0 : ℝ) 1

private instance isProbabilityMeasure_jlGaussianMatrixMeasure (k n : ℕ) :
    IsProbabilityMeasure (jlGaussianMatrixMeasure k n) := by
  dsimp only [jlGaussianMatrixMeasure]
  infer_instance

private def gaussianProjectionLinearMap {k n : ℕ} (G : Fin k → Fin n → ℝ) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) where
  toFun v := WithLp.toLp 2 fun i : Fin k ↦ (1 / √(k : ℝ)) * ∑ j : Fin n, G i j * v j
  map_add' u v := by
    ext i
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    ext i
    change (1 / √(k : ℝ)) * ∑ j : Fin n, G i j * (c * v j) =
      c * ((1 / √(k : ℝ)) * ∑ j : Fin n, G i j * v j)
    have hsum : (∑ j : Fin n, G i j * (c * v j)) = c * ∑ j : Fin n, G i j * v j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum]
    ring

private lemma norm_sq_gaussianProjectionLinearMap {k n : ℕ} (G : Fin k → Fin n → ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖gaussianProjectionLinearMap G v‖ ^ 2 =
      (∑ i : Fin k, (∑ j : Fin n, G i j * v j) ^ 2) / (k : ℝ) := by
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hterm : ∀ i : Fin k, ‖gaussianProjectionLinearMap G v i‖ ^ 2 =
      (k : ℝ)⁻¹ * (∑ j : Fin n, G i j * v j) ^ 2 := fun i ↦ by
    change ‖(1 / √(k : ℝ)) * ∑ j : Fin n, G i j * v j‖ ^ 2 = _
    rw [Real.norm_eq_abs, sq_abs, mul_pow, div_pow, one_pow,
      Real.sq_sqrt hk_nonneg, one_div]
  rw [EuclideanSpace.norm_sq_eq, Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.mul_sum,
    div_eq_inv_mul]

private lemma hasLaw_sum_sq_gaussianMatrixMeasure {k n : ℕ} {v : EuclideanSpace ℝ (Fin n)}
    (hv : ‖v‖ = 1) :
    HasLaw (fun G : Fin k → Fin n → ℝ ↦ ∑ i : Fin k, (∑ j : Fin n, G i j * v j) ^ 2)
      (TauCeti.Probability.chiSquaredMeasure k) (jlGaussianMatrixMeasure k n) := by
  let rowLaw : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal (0 : ℝ) 1
  let f : (Fin n → ℝ) → ℝ := fun g ↦ ∑ j : Fin n, g j * v j
  have hf_meas : Measurable f :=
    Finset.measurable_sum Finset.univ fun j _ ↦ (measurable_pi_apply j).mul measurable_const
  have hf_law : HasLaw f (gaussianReal 0 1) rowLaw := by
    have hdot := hasLaw_dotProduct_pi_gaussianReal v
    have h1 : ‖v‖₊ ^ 2 = (1 : ℝ≥0) := by
      apply NNReal.coe_injective
      simp [hv]
    rwa [h1] at hdot
  have hindep_rows : iIndepFun (fun (i : Fin k) (G : Fin k → Fin n → ℝ) ↦ G i)
      (jlGaussianMatrixMeasure k n) :=
    iIndepFun_pi (X := fun _ ↦ (id : (Fin n → ℝ) → Fin n → ℝ)) fun _ ↦ aemeasurable_id
  have hindep : iIndepFun (fun (i : Fin k) (G : Fin k → Fin n → ℝ) ↦ f (G i))
      (jlGaussianMatrixMeasure k n) := by
    simpa [Function.comp_def] using hindep_rows.comp (fun _ ↦ f) (fun _ ↦ hf_meas)
  have hlaw_i : ∀ i : Fin k,
      HasLaw (fun G : Fin k → Fin n → ℝ ↦ f (G i)) (gaussianReal 0 1)
        (jlGaussianMatrixMeasure k n) := fun i ↦ by
    have hrow : HasLaw (fun G : Fin k → Fin n → ℝ ↦ G i) rowLaw (jlGaussianMatrixMeasure k n) :=
      ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
    simpa [Function.comp_def] using hf_law.comp hrow
  simpa [f, Fintype.card_fin] using
    TauCeti.Probability.iIndepFun.hasLaw_sum_sq_gaussian hindep hlaw_i

/-- Johnson–Lindenstrauss lemma with exact constant `8`: for every `0 < ε < 1`, indexed family
`x : Fin k → EuclideanSpace ℝ (Fin N)`, and target dimension `n` satisfying
`8 * Real.log k / ε ^ 2 < n`, there exists a linear map
`L : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)` such that for all `i, j : Fin k`,
`(1 - ε) * ‖x i - x j‖ ^ 2 ≤ ‖L (x i) - L (x j)‖ ^ 2 ≤ (1 + ε) * ‖x i - x j‖ ^ 2`. -/
theorem exists_linearMap_johnsonLindenstrauss_const_eight {k N n : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hn : 8 * Real.log (k : ℝ) / ε ^ 2 < (n : ℝ))
    (x : Fin k → EuclideanSpace ℝ (Fin N)) :
    ∃ L : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin n),
      ∀ i j : Fin k,
        (1 - ε) * ‖x i - x j‖ ^ 2 ≤ ‖L (x i) - L (x j)‖ ^ 2 ∧
          ‖L (x i) - L (x j)‖ ^ 2 ≤ (1 + ε) * ‖x i - x j‖ ^ 2 := by
  rcases lt_or_ge k 2 with hk_small | hk2
  · refine ⟨0, fun i j ↦ ?_⟩
    obtain rfl : i = j := Fin.ext (by omega)
    simp
  have hk_gt_one : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos hk_gt_one
  have hn_pos_real : (0 : ℝ) < (n : ℝ) :=
    lt_trans (div_pos (by positivity) (sq_pos_of_pos hε0)) hn
  have hL_pos : 0 < Real.log ((1 + ε) / (1 - ε)) :=
    Real.log_pos ((one_lt_div (by linarith)).mpr (by linarith))
  set c₂ : ℝ := 2 * ε / Real.log ((1 + ε) / (1 - ε))
  have hc2_pos : 0 < c₂ := div_pos (by positivity) hL_pos
  set c : ℝ := Real.sqrt c₂
  have hc_sq : c ^ 2 = c₂ := Real.sq_sqrt hc2_pos.le
  let proj : (Fin n → Fin N → ℝ) → (EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :=
    fun G ↦ c • gaussianProjectionLinearMap G
  have hsingle : ∀ v : EuclideanSpace ℝ (Fin N),
      (jlGaussianMatrixMeasure n N).real
          {G | ‖proj G v‖ ^ 2 < (1 - ε) * ‖v‖ ^ 2 ∨ (1 + ε) * ‖v‖ ^ 2 < ‖proj G v‖ ^ 2} ≤
        2 * Real.exp (-(n : ℝ) * ε ^ 2 / 4) := fun v ↦ by
    by_cases hv : v = 0
    · subst hv
      rw [show {G : Fin n → Fin N → ℝ |
          ‖proj G 0‖ ^ 2 < (1 - ε) * ‖(0 : EuclideanSpace ℝ (Fin N))‖ ^ 2 ∨
            (1 + ε) * ‖(0 : EuclideanSpace ℝ (Fin N))‖ ^ 2 < ‖proj G 0‖ ^ 2} = ∅ by ext G; simp,
        measureReal_empty]
      positivity
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      set u : EuclideanSpace ℝ (Fin N) := ‖v‖⁻¹ • v
      have hu : ‖u‖ = 1 := by
        simp only [u, norm_smul, norm_inv, norm_norm]; exact inv_mul_cancel₀ hv_pos.ne'
      have hv_eq : v = ‖v‖ • u := by
        simp only [u, smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul]
      let Y : (Fin n → Fin N → ℝ) → ℝ := fun G ↦ ∑ i : Fin n, (∑ j : Fin N, G i j * u j) ^ 2
      have hY : HasLaw Y (TauCeti.Probability.chiSquaredMeasure n) (jlGaussianMatrixMeasure n N) :=
        hasLaw_sum_sq_gaussianMatrixMeasure hu
      have hnorm_scale : ∀ G : Fin n → Fin N → ℝ,
          ‖proj G v‖ ^ 2 = ‖v‖ ^ 2 * (c₂ * Y G / (n : ℝ)) := fun G ↦ by
        dsimp only [proj, LinearMap.smul_apply]
        rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, hc_sq]
        conv_lhs => rw [hv_eq]
        rw [map_smul, norm_smul, Real.norm_of_nonneg hv_pos.le, mul_pow,
          norm_sq_gaussianProjectionLinearMap G u]
        dsimp only [Y]; ring
      have hsub : {G : Fin n → Fin N → ℝ |
          ‖proj G v‖ ^ 2 < (1 - ε) * ‖v‖ ^ 2 ∨ (1 + ε) * ‖v‖ ^ 2 < ‖proj G v‖ ^ 2} ⊆
          Y ⁻¹' {y : ℝ | c₂ * y ≤ (1 - ε) * (n : ℝ) ∨ (1 + ε) * (n : ℝ) ≤ c₂ * y} := by
        intro G hG; simp only [Set.mem_ofPred_eq, mem_preimage, hnorm_scale G] at hG ⊢
        have hv2_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos hv_pos
        rcases hG with h | h
        · exact Or.inl (((div_lt_iff₀ hn_pos_real).mp (by nlinarith)).le)
        · exact Or.inr (((lt_div_iff₀ hn_pos_real).mp (by nlinarith)).le)
      have hmeas_rhs : MeasurableSet
          {y : ℝ | c₂ * y ≤ (1 - ε) * (n : ℝ) ∨ (1 + ε) * (n : ℝ) ≤ c₂ * y} :=
        (isClosed_le (continuous_const.mul continuous_id) continuous_const).measurableSet.union
          (isClosed_le continuous_const (continuous_const.mul continuous_id)).measurableSet
      refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
      rw [measureReal_def, ← Measure.map_apply_of_aemeasurable hY.aemeasurable hmeas_rhs,
        hY.map_eq, ← measureReal_def]
      exact chiSquaredMeasure_balanced_two_sided_le_exp hn_pos_real.le hε0 hε1
  let S : Finset (Fin k × Fin k) := Finset.univ.filter fun p ↦ p.1 < p.2
  let bad : Fin k × Fin k → Set (Fin n → Fin N → ℝ) := fun p ↦
    {G | ‖proj G (x p.1 - x p.2)‖ ^ 2 < (1 - ε) * ‖x p.1 - x p.2‖ ^ 2 ∨
      (1 + ε) * ‖x p.1 - x p.2‖ ^ 2 < ‖proj G (x p.1 - x p.2)‖ ^ 2}
  let badAll : Set (Fin n → Fin N → ℝ) :=
    {G | ∃ i j : Fin k,
      ‖proj G (x i) - proj G (x j)‖ ^ 2 < (1 - ε) * ‖x i - x j‖ ^ 2 ∨
        (1 + ε) * ‖x i - x j‖ ^ 2 < ‖proj G (x i) - proj G (x j)‖ ^ 2}
  have hsub_all : badAll ⊆ ⋃ p ∈ S, bad p := by
    rintro G ⟨i, j, hG⟩; rw [mem_iUnion₂]
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact ⟨(i, j), by simp [S, hij], by simpa only [bad, Set.mem_ofPred_eq, map_sub] using hG⟩
    · simp at hG
    · refine ⟨(j, i), by simp [S, hji], ?_⟩
      simpa only [bad, Set.mem_ofPred_eq, map_sub, norm_sub_rev (x j) (x i),
        norm_sub_rev (proj G (x j)) (proj G (x i))] using hG
  have hcard : (S.card : ℝ) * 2 = (k : ℝ) * ((k : ℝ) - 1) := by
    let Sgt : Finset (Fin k × Fin k) := S.image Prod.swap
    let Sdiag : Finset (Fin k × Fin k) := Finset.univ.image fun i : Fin k ↦ (i, i)
    have hmem_gt : ∀ p : Fin k × Fin k, p ∈ Sgt ↔ p.2 < p.1 := fun ⟨i, j⟩ ↦ by
      simp [Sgt, S, Prod.exists]
    have hmem_diag : ∀ p : Fin k × Fin k, p ∈ Sdiag ↔ p.1 = p.2 := fun ⟨i, j⟩ ↦ by
      simp only [Sdiag, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
      exact ⟨by rintro ⟨_, rfl, rfl⟩; rfl, fun h ↦ ⟨i, rfl, h⟩⟩
    have hd1 : Disjoint S Sgt := Finset.disjoint_left.mpr fun p h1 h2 ↦
      lt_asymm (Finset.mem_filter.mp h1).2 ((hmem_gt p).mp h2)
    have hd2 : Disjoint (S ∪ Sgt) Sdiag := Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_left.mpr fun p h1 h2 ↦ ne_of_lt (Finset.mem_filter.mp h1).2
          ((hmem_diag p).mp h2),
        Finset.disjoint_left.mpr fun p h1 h2 ↦ ne_of_gt ((hmem_gt p).mp h1) ((hmem_diag p).mp h2)⟩
    have hunion : S ∪ Sgt ∪ Sdiag = Finset.univ := by
      ext p; simp only [Finset.mem_union, S, Finset.mem_filter, Finset.mem_univ, true_and,
        hmem_gt, hmem_diag, iff_true]
      rcases lt_trichotomy p.1 p.2 with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
      · exact Or.inl (Or.inr h)
    have htot : (S ∪ Sgt ∪ Sdiag).card = k * k := by
      rw [hunion, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      Finset.card_image_of_injective S Prod.swap_injective,
      Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
      Finset.card_univ, Fintype.card_fin, ← two_mul] at htot
    linarith [show (2 * S.card + k : ℝ) = (k * k : ℝ) by exact_mod_cast htot]
  have hexp_le : Real.exp (-(n : ℝ) * ε ^ 2 / 4) ≤ ((k : ℝ) ^ 2)⁻¹ := by
    have hne := ((div_lt_iff₀ (sq_pos_of_pos hε0)).mp hn).le
    refine (Real.exp_le_exp.mpr (by linarith : -(n : ℝ) * ε ^ 2 / 4 ≤ -(2 * Real.log (k : ℝ)))
      ).trans_eq ?_
    rw [Real.exp_neg,
      show (2 : ℝ) * Real.log (k : ℝ) = ((2 : ℕ) : ℝ) * Real.log (k : ℝ) by norm_num,
      Real.exp_nat_mul, Real.exp_log hk_pos]
  have hlt_one : (jlGaussianMatrixMeasure n N).real badAll < 1 := by
    calc (jlGaussianMatrixMeasure n N).real badAll
        ≤ ∑ p ∈ S, (jlGaussianMatrixMeasure n N).real (bad p) :=
          (measureReal_mono hsub_all (measure_ne_top _ _)).trans
            (measureReal_biUnion_finset_le S bad)
      _ ≤ ∑ _p ∈ S, (2 * Real.exp (-(n : ℝ) * ε ^ 2 / 4)) :=
          Finset.sum_le_sum fun p _ ↦ hsingle (x p.1 - x p.2)
      _ = (k : ℝ) * ((k : ℝ) - 1) * Real.exp (-(n : ℝ) * ε ^ 2 / 4) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, hcard]
      _ ≤ (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left hexp_le (by nlinarith)
      _ = 1 - (k : ℝ)⁻¹ := by field_simp
      _ < 1 := by linarith [inv_pos.mpr hk_pos]
  obtain ⟨G, hG⟩ : ∃ G : Fin n → Fin N → ℝ, G ∉ badAll := by
    by_contra h; push Not at h
    rw [Set.eq_univ_of_forall h, probReal_univ] at hlt_one; exact lt_irrefl 1 hlt_one
  refine ⟨proj G, fun i j ↦ ?_⟩
  simp only [badAll, Set.mem_ofPred_eq, not_exists, not_or, not_lt] at hG; exact hG i j

/-- Finite-subset form of the constant-`8` Johnson–Lindenstrauss lemma: for every `0 < ε < 1`,
finite subset `S : Finset (EuclideanSpace ℝ (Fin N))`, and target dimension `n` satisfying
`8 * Real.log S.card / ε ^ 2 < n`, there exists a linear map
`L : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)` preserving all pairwise squared
distances in `S` within a multiplicative factor `1 ± ε`. -/
theorem exists_linearMap_johnsonLindenstrauss_finset {N n : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (S : Finset (EuclideanSpace ℝ (Fin N)))
    (hn : 8 * Real.log (S.card : ℝ) / ε ^ 2 < (n : ℝ)) :
    ∃ L : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin n),
      ∀ x ∈ S, ∀ y ∈ S,
        (1 - ε) * ‖x - y‖ ^ 2 ≤ ‖L x - L y‖ ^ 2 ∧
          ‖L x - L y‖ ^ 2 ≤ (1 + ε) * ‖x - y‖ ^ 2 := by
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  obtain ⟨L, hL⟩ := exists_linearMap_johnsonLindenstrauss_const_eight hε0 hε1 hn
    (fun i ↦ (e i : EuclideanSpace ℝ (Fin N)))
  exact ⟨L, fun x hx y hy ↦ by simpa using hL (e.symm ⟨x, hx⟩) (e.symm ⟨y, hy⟩)⟩

end ConstantEightJL

section JLAlmostOrthogonal

/-- Sharp cosine-similarity distortion for orthonormal pairs under a `(1 ± ε)`-distorting linear
map: if `0 < ε < 1`, `v, w` are orthonormal (`‖v‖ = 1`, `‖w‖ = 1`, `⟪v, w⟫ = 0`), and `L`
satisfies the `(1 ± ε)` squared-norm preservation on `v`, `w`, and `v - w`, then `L v ≠ 0`,
`L w ≠ 0`, and `|cosineSimilarity (L v) (L w)| ≤ 2 * ε / (1 - ε)`. -/
theorem cosineSimilarity_image_orthonormal_bounds
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (L : E →ₗ[ℝ] F) {v w : E}
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : ⟪v, w⟫ = 0)
    (hLv : (1 - ε) * ‖v‖ ^ 2 ≤ ‖L v‖ ^ 2 ∧ ‖L v‖ ^ 2 ≤ (1 + ε) * ‖v‖ ^ 2)
    (hLw : (1 - ε) * ‖w‖ ^ 2 ≤ ‖L w‖ ^ 2 ∧ ‖L w‖ ^ 2 ≤ (1 + ε) * ‖w‖ ^ 2)
    (hLvw : (1 - ε) * ‖v - w‖ ^ 2 ≤ ‖L v - L w‖ ^ 2 ∧
      ‖L v - L w‖ ^ 2 ≤ (1 + ε) * ‖v - w‖ ^ 2) :
    L v ≠ 0 ∧ L w ≠ 0 ∧ |cosineSimilarity (L v) (L w)| ≤ 2 * ε / (1 - ε) := by
  have h1m : 0 < 1 - ε := by linarith
  have hvw_sq : ‖v - w‖ ^ 2 = 2 := by rw [norm_sub_sq_real, hv, hw, hvw]; ring
  rw [hv, one_pow, mul_one] at hLv; rw [hw, one_pow, mul_one] at hLw; rw [hvw_sq] at hLvw
  have hLv_pos : 0 < ‖L v‖ := by nlinarith [lt_of_lt_of_le h1m hLv.1, norm_nonneg (L v)]
  have hLw_pos : 0 < ‖L w‖ := by nlinarith [lt_of_lt_of_le h1m hLw.1, norm_nonneg (L w)]
  have hprod_ge : 1 - ε ≤ ‖L v‖ * ‖L w‖ := by
    have hsq : (1 - ε) ^ 2 ≤ (‖L v‖ * ‖L w‖) ^ 2 := by rw [mul_pow]; nlinarith
    nlinarith [mul_nonneg hLv_pos.le hLw_pos.le]
  have hpol := norm_sub_sq_real (L v) (L w)
  have habs_inner : |⟪L v, L w⟫| ≤ 2 * ε := abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨norm_pos_iff.mp hLv_pos, norm_pos_iff.mp hLw_pos, ?_⟩
  rw [cosineSimilarity_def, abs_div, abs_of_pos (mul_pos hLv_pos hLw_pos)]
  exact (div_le_div_of_nonneg_right habs_inner (mul_pos hLv_pos hLw_pos).le).trans
    (div_le_div_of_nonneg_left (by positivity) h1m hprod_ge)

/-- For every target dimension `n ≥ 1` and `ε = 1 / 2`, there exists a linear map
`L : ℝ² →ₗ[ℝ] ℝⁿ` satisfying the exact `(1 ± ε)` squared-distance condition on `{0, e₀, e₁}`
whose cosine similarity on `(L e₀, L e₁)` is strictly less than `-2 * ε / (1 + ε) = -2 / 3`
(in fact equal to `-1`). -/
theorem exists_counterexample_jl_lower_bound_one_add_eps {n : ℕ} (hn : 1 ≤ n) :
    let ε : ℝ := 1 / 2
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    ∃ L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin n),
      (∀ x ∈ ({0, e₀, e₁} : Finset (EuclideanSpace ℝ (Fin 2))),
        ∀ y ∈ ({0, e₀, e₁} : Finset (EuclideanSpace ℝ (Fin 2))),
          (1 - ε) * ‖x - y‖ ^ 2 ≤ ‖L x - L y‖ ^ 2 ∧
            ‖L x - L y‖ ^ 2 ≤ (1 + ε) * ‖x - y‖ ^ 2) ∧
      cosineSimilarity (L e₀) (L e₁) < -(2 * ε / (1 + ε)) := by
  intro ε e₀ e₁
  let u : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have hu_norm : ‖u‖ = 1 := by simp [u]
  let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun v ↦ ((1 / Real.sqrt 2) * (v 0 - v 1)) • u
      map_add' := fun x y ↦ by simp only [PiLp.add_apply, ← add_smul]; congr 1; ring
      map_smul' := fun c x ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, ← mul_smul]; congr 1; ring }
  have hc_pos : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
  have hLe0 : L e₀ = (1 / Real.sqrt 2) • u := by simp [L, e₀]
  have hLe1 : L e₁ = (-(1 / Real.sqrt 2)) • u := by simp [L, e₁]
  have hnorm0 : ‖L e₀‖ = 1 / Real.sqrt 2 := by
    rw [hLe0, norm_smul, hu_norm, mul_one, Real.norm_of_nonneg hc_pos.le]
  have hnorm1 : ‖L e₁‖ = 1 / Real.sqrt 2 := by
    rw [hLe1, norm_smul, hu_norm, mul_one, Real.norm_eq_abs, abs_neg, abs_of_nonneg hc_pos.le]
  have hLe0_sq : ‖L e₀‖ ^ 2 = 1 / 2 := by
    rw [hnorm0, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hLe1_sq : ‖L e₁‖ ^ 2 = 1 / 2 := by
    rw [hnorm1, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hLdiff_sq : ‖L e₀ - L e₁‖ ^ 2 = 2 := by
    rw [hLe0, hLe1, ← sub_smul, sub_neg_eq_add, ← two_mul, norm_smul, hu_norm, mul_one,
      Real.norm_of_nonneg (by positivity), mul_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have he0_sq : ‖e₀‖ ^ 2 = 1 := by simp [e₀]
  have he1_sq : ‖e₁‖ ^ 2 = 1 := by simp [e₁]
  have hdiff_sq : ‖e₀ - e₁‖ ^ 2 = 2 := by
    rw [norm_sub_sq_real, show ‖e₀‖ = 1 by simp [e₀], show ‖e₁‖ = 1 by simp [e₁],
      show ⟪e₀, e₁⟫ = 0 by simp [e₀, e₁, EuclideanSpace.inner_single_right]]; ring
  refine ⟨L, fun x hx y hy ↦ ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      try simp only [sub_self, zero_sub, sub_zero, map_zero, norm_neg, norm_zero,
        zero_pow two_ne_zero, mul_zero, le_refl, and_self, he0_sq, he1_sq, hLe0_sq, hLe1_sq]
    · dsimp only [ε]; norm_num
    · dsimp only [ε]; norm_num
    · dsimp only [ε]; norm_num
    · rw [hdiff_sq, hLdiff_sq]; dsimp only [ε]; norm_num
    · dsimp only [ε]; norm_num
    · rw [norm_sub_rev e₁ e₀, norm_sub_rev (L e₁) (L e₀), hdiff_sq, hLdiff_sq]
      dsimp only [ε]; norm_num
  · have hinner : ⟪L e₀, L e₁⟫ = -(1 / 2 : ℝ) := by
      rw [hLe0, hLe1, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
        hu_norm, one_pow, mul_one, mul_neg, ← sq, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    rw [cosineSimilarity_def, hinner, hnorm0, hnorm1, ← sq, div_pow, one_pow,
      Real.sq_sqrt (by norm_num)]
    dsimp only [ε]; norm_num

/-- In target dimension `n = 768` with `ε = 1 / 2` and `k = 3` points `{0, e₀, e₁}`, both the
Johnson–Lindenstrauss target-dimension inequality `8 * log 3 / ε ^ 2 < 768` and the `(1 ± ε)`
squared-distance condition hold for a linear map `L : ℝ² →ₗ[ℝ] ℝ^{768}` with
`cosineSimilarity (L e₀) (L e₁) < -2 * ε / (1 + ε)`. -/
theorem exists_counterexample_jl_lower_bound_fin768 :
    let ε : ℝ := 1 / 2
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    8 * Real.log 3 / ε ^ 2 < (768 : ℝ) ∧
    ∃ L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 768),
      (∀ x ∈ ({0, e₀, e₁} : Finset (EuclideanSpace ℝ (Fin 2))),
        ∀ y ∈ ({0, e₀, e₁} : Finset (EuclideanSpace ℝ (Fin 2))),
          (1 - ε) * ‖x - y‖ ^ 2 ≤ ‖L x - L y‖ ^ 2 ∧
            ‖L x - L y‖ ^ 2 ≤ (1 + ε) * ‖x - y‖ ^ 2) ∧
      cosineSimilarity (L e₀) (L e₁) < -(2 * ε / (1 + ε)) := by
  intro ε e₀ e₁
  refine ⟨?_, exists_counterexample_jl_lower_bound_one_add_eps (by omega)⟩
  rw [show 8 * Real.log 3 / ε ^ 2 = 32 * Real.log 3 by dsimp only [ε]; ring]
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]

/-- Exponential existence bound for almost orthogonal vectors via Johnson–Lindenstrauss: for any
target cosine-similarity threshold `t > 0`, ambient dimension `n`, and vector count `N` satisfying
`(N : ℝ) < Real.exp ((n : ℝ) / 8 * (t / (2 + t)) ^ 2) - 1`, there exists a family
`v : Fin N → EuclideanSpace ℝ (Fin n)` of pairwise `t`-almost orthogonal vectors. -/
theorem exists_pairwiseAlmostOrthogonal_of_jl {N n : ℕ} {t : ℝ} (ht : 0 < t)
    (hN : (N : ℝ) < Real.exp ((n : ℝ) / 8 * (t / (2 + t)) ^ 2) - 1) :
    ∃ v : Fin N → EuclideanSpace ℝ (Fin n), PairwiseAlmostOrthogonal t v := by
  set ε : ℝ := t / (2 + t)
  have h2t : 0 < 2 + t := by linarith
  have hε0 : 0 < ε := div_pos ht h2t
  have hε1 : ε < 1 := (div_lt_one h2t).mpr (by linarith)
  have h2eps : 2 * ε / (1 - ε) = t := by dsimp only [ε]; field_simp [h2t.ne']; ring
  have hN1_lt : ((N + 1 : ℕ) : ℝ) < Real.exp ((n : ℝ) / 8 * ε ^ 2) := by push_cast; linarith
  have hlog_lt : Real.log ((N + 1 : ℕ) : ℝ) < (n : ℝ) / 8 * ε ^ 2 := by
    have := Real.log_lt_log (by positivity) hN1_lt; rwa [Real.log_exp] at this
  have hn_cond : 8 * Real.log ((N + 1 : ℕ) : ℝ) / ε ^ 2 < (n : ℝ) := by
    rw [div_lt_iff₀ (sq_pos_of_pos hε0)]; linarith
  let pts : Fin (N + 1) → EuclideanSpace ℝ (Fin N) := fun i ↦
    if h : i.val < N then EuclideanSpace.single ⟨i.val, h⟩ (1 : ℝ) else 0
  obtain ⟨L, hL⟩ := exists_linearMap_johnsonLindenstrauss_const_eight hε0 hε1 hn_cond pts
  refine ⟨fun i : Fin N ↦ L (EuclideanSpace.single i (1 : ℝ)), ?_⟩
  rw [pairwiseAlmostOrthogonal_def]
  have hhp : ∀ k : Fin N, pts ⟨k.val, by omega⟩ = EuclideanSpace.single k (1 : ℝ) := fun k ↦ by
    simp [pts, k.isLt]
  have hpN : pts ⟨N, by omega⟩ = 0 := by simp [pts]
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · have h0 := hL ⟨i.val, by omega⟩ ⟨N, by omega⟩
    rw [hhp i, hpN, sub_zero, map_zero, sub_zero,
      show ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin N))‖ = 1 by simp,
      one_pow, mul_one] at h0
    intro hzero; rw [hzero, norm_zero, zero_pow two_ne_zero] at h0; linarith [h0.1]
  · dsimp only
    have hi_norm : ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin N))‖ = 1 := by simp
    have hj_norm : ‖(EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin N))‖ = 1 := by simp
    have hij_inner : ⟪(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin N)),
        EuclideanSpace.single j (1 : ℝ)⟫ = 0 := by
      simp [EuclideanSpace.inner_single_right, hij]
    have hLi := hL ⟨i.val, by omega⟩ ⟨N, by omega⟩
    have hLj := hL ⟨j.val, by omega⟩ ⟨N, by omega⟩
    have hLij := hL ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
    simp only [hhp, hpN, sub_zero, map_zero] at hLi hLj hLij
    rw [isAlmostOrthogonal_def, ← h2eps]
    exact cosineSimilarity_image_orthonormal_bounds hε0 hε1 L hi_norm hj_norm hij_inner
      hLi hLj hLij

/-- Choosing `ε = 1 / 6` in Johnson–Lindenstrauss (which yields `2 * ε / (1 - ε) = 2 / 5`)
guarantees `13` pairwise `(2 / 5)`-almost orthogonal vectors in `ℝ^{768}`, since
`14 < exp (8 / 3)`. -/
theorem exists_thirteen_almostOrthogonal_fin768 :
    ∃ v : Fin 13 → EuclideanSpace ℝ (Fin 768), PairwiseAlmostOrthogonal (2 / 5) v := by
  refine exists_pairwiseAlmostOrthogonal_of_jl (by norm_num : (0 : ℝ) < 2 / 5) ?_
  rw [show ((768 : ℕ) : ℝ) / 8 * ((2 / 5 : ℝ) / (2 + 2 / 5)) ^ 2 = 8 / 3 by norm_num]
  have he1 : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow3 : (14 : ℝ) ^ 3 < (Real.exp (8 / 3)) ^ 3 := by
    rw [← Real.exp_nat_mul, show ((3 : ℕ) : ℝ) * (8 / 3 : ℝ) = ((8 : ℕ) : ℝ) * 1 by norm_num,
      Real.exp_nat_mul]
    linarith [pow_lt_pow_left₀ he1 (by norm_num) (by norm_num : 8 ≠ 0),
      show (14 : ℝ) ^ 3 < (2.718 : ℝ) ^ 8 by norm_num]
  have h14 : (14 : ℝ) < Real.exp (8 / 3) := by
    by_contra hle; push Not at hle; linarith [pow_le_pow_left₀ (Real.exp_pos _).le hle 3]
  norm_num; linarith

/-- Choosing `t = 1 / 3` (so `ε = t / (2 + t) = 1 / 7`) in Johnson–Lindenstrauss guarantees `6`
pairwise `(1 / 3)`-almost orthogonal vectors in `ℝ^{768}`, since `7 < exp (96 / 49)`. -/
theorem exists_six_almostOrthogonal_fin768 :
    ∃ v : Fin 6 → EuclideanSpace ℝ (Fin 768), PairwiseAlmostOrthogonal (1 / 3) v := by
  refine exists_pairwiseAlmostOrthogonal_of_jl (by norm_num : (0 : ℝ) < 1 / 3) ?_
  rw [show ((768 : ℕ) : ℝ) / 8 * ((1 / 3 : ℝ) / (2 + 1 / 3)) ^ 2 = 96 / 49 by norm_num]
  have he1 : (19 / 7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow : (7 : ℝ) ^ 49 < (Real.exp (96 / 49)) ^ 49 := by
    rw [← Real.exp_nat_mul,
      show ((49 : ℕ) : ℝ) * (96 / 49 : ℝ) = ((96 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact lt_trans (by norm_num : (7 : ℝ) ^ 49 < (19 / 7 : ℝ) ^ 96)
      (pow_lt_pow_left₀ he1 (by norm_num) (by norm_num))
  have h7 : (7 : ℝ) < Real.exp (96 / 49) := by
    by_contra hle; push Not at hle; linarith [pow_le_pow_left₀ (Real.exp_pos _).le hle 49]
  norm_num; linarith

/-- For every cosine-similarity threshold `t > 0`, for all sufficiently large dimensions `n` there
exist `n + 1` pairwise `t`-almost orthogonal vectors in `ℝⁿ` (strictly exceeding the orthogonal
basis bound `n`). -/
theorem eventually_exists_gt_dim_pairwiseAlmostOrthogonal {t : ℝ} (ht : 0 < t) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∃ v : Fin (n + 1) → EuclideanSpace ℝ (Fin n), PairwiseAlmostOrthogonal t v := by
  set c : ℝ := (t / (2 + t)) ^ 2 / 8
  have hc : 0 < c := by positivity
  rw [Filter.eventually_atTop]
  refine ⟨Nat.ceil (8 / c ^ 2) + 2, fun n hn ↦ exists_pairwiseAlmostOrthogonal_of_jl ht ?_⟩
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
  have hn_gt : 8 / c ^ 2 < (n : ℝ) :=
    lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast (by omega : Nat.ceil (8 / c ^ 2) < n))
  have hcn : 8 < (n : ℝ) * c ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hc)).mp hn_gt
  have hcn2 : 8 * (n : ℝ) < c ^ 2 * (n : ℝ) ^ 2 := by
    have := mul_lt_mul_of_pos_right hcn (by linarith : (0 : ℝ) < (n : ℝ))
    linarith [show (n : ℝ) * c ^ 2 * (n : ℝ) = c ^ 2 * (n : ℝ) ^ 2 by ring]
  have hexp_half : 1 + c * (n : ℝ) / 2 ≤ Real.exp (c * (n : ℝ) / 2) := by
    linarith [Real.add_one_le_exp (c * (n : ℝ) / 2)]
  have hexp_sq : (1 + c * (n : ℝ) / 2) ^ 2 ≤ Real.exp ((n : ℝ) / 8 * (t / (2 + t)) ^ 2) := by
    calc (1 + c * (n : ℝ) / 2) ^ 2
        ≤ (Real.exp (c * (n : ℝ) / 2)) ^ 2 := pow_le_pow_left₀ (by positivity) hexp_half 2
      _ = Real.exp (c * (n : ℝ) / 2 + c * (n : ℝ) / 2) := by rw [sq, ← Real.exp_add]
      _ = Real.exp ((n : ℝ) / 8 * (t / (2 + t)) ^ 2) := by congr 1; dsimp only [c]; ring
  have hquad : 1 + c * (n : ℝ) + c ^ 2 * (n : ℝ) ^ 2 / 4 = (1 + c * (n : ℝ) / 2) ^ 2 := by ring
  have hcn_pos : 0 < c * (n : ℝ) := by positivity
  push_cast; linarith

/-- In dimension `n = 768` with cosine-similarity threshold `t = 9 / 10`, the formula
`N < exp ((n / 8) * (2 * t / (1 - t)) ^ 2) - 1` admits `N = 2 ^ 2000`, whereas no family of
`2 ^ 2000` pairwise `(9 / 10)`-almost orthogonal vectors exists in `ℝ^{768}`. -/
theorem exists_counterexample_jl_dimension_bound_unrepaired :
    let n : ℕ := 768
    let t : ℝ := 9 / 10
    ∃ N : ℕ,
      (N : ℝ) < Real.exp ((n : ℝ) / 8 * (2 * t / (1 - t)) ^ 2) - 1 ∧
      ¬ ∃ v : Fin N → EuclideanSpace ℝ (Fin n), PairwiseAlmostOrthogonal t v := by
  intro n t
  refine ⟨2 ^ 2000, ?_, ?_⟩
  · rw [show (n : ℝ) / 8 * (2 * t / (1 - t)) ^ 2 = 31104 by dsimp only [n, t]; norm_num]
    have h2_lt_e : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have hpow_lt : ((2 ^ 2000 : ℕ) : ℝ) < Real.exp 2000 := by
      rw [Nat.cast_pow, Nat.cast_ofNat]
      refine (pow_lt_pow_left₀ h2_lt_e (by norm_num) (by norm_num)).trans_eq ?_
      rw [← Real.exp_nat_mul]; norm_num
    have h1_lt_e2000 : (1 : ℝ) < Real.exp 2000 := Real.one_lt_exp_iff.mpr (by norm_num)
    have hsum_lt : Real.exp 2000 + 1 < Real.exp 31104 :=
      (by linarith : Real.exp 2000 + 1 < 2 * Real.exp 2000).trans
        ((mul_lt_mul_of_pos_right h2_lt_e (Real.exp_pos 2000)).trans
          ((Real.exp_add 1 2000).symm ▸ Real.exp_lt_exp.mpr (by norm_num)))
    linarith
  · rintro ⟨v, hv⟩
    have hcard := card_le_inv_regularizedIncompleteBeta_of_pairwiseAlmostOrthogonal_general
      (n := n) (by dsimp only [n]; omega) (ε := t) (by dsimp only [t]; norm_num)
      (by dsimp only [t]; norm_num) hv
    have ha_pos : (0 : ℝ) < 767 / 2 := by norm_num
    have hb_pos : (0 : ℝ) < 1 / 2 := by norm_num
    have hx_mem : (1 / 20 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
      show (((n : ℝ) - 1) / 2) = 767 / 2 by dsimp only [n]; norm_num,
      show (1 - t) / 2 = 1 / 20 by dsimp only [t]; norm_num,
      TauCeti.regularizedIncompleteBeta_def_of_mem_Icc ha_pos hb_pos hx_mem] at hcard
    have hnum_mono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1 / 20)
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < 767 / 2 - 1))
      (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha_pos hb_pos
        ⟨le_rfl, zero_le_one⟩ hx_mem) fun u hu ↦ le_mul_of_one_le_right (Real.rpow_nonneg hu.1 _)
        (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith [hu.2]) (by linarith [hu.1])
          (by norm_num))
    have hnum_eval : ∫ u in (0 : ℝ)..(1 / 20), u ^ ((767 / 2 : ℝ) - 1) =
        (1 / 20 : ℝ) ^ (767 / 2 : ℝ) / (767 / 2) := by
      rw [integral_rpow (Or.inl (by norm_num)),
        show (767 / 2 : ℝ) - 1 + 1 = 767 / 2 by ring, Real.zero_rpow (by norm_num), sub_zero]
    have hrpow_le : (1 / 20 : ℝ) ^ (384 : ℕ) ≤ (1 / 20 : ℝ) ^ (767 / 2 : ℝ) :=
      Real.rpow_natCast (1 / 20) 384 ▸
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
    have hnum_low := ((div_le_div_of_nonneg_left (by positivity) (by norm_num)
      (by norm_num : (767 / 2 : ℝ) ≤ 384)).trans
      (div_le_div_of_nonneg_right hrpow_le (by norm_num))).trans (hnum_eval ▸ hnum_mono)
    have hden_le : ProbabilityTheory.beta (767 / 2) (1 / 2) ≤ 2 := by
      have h2_eq : ∫ u in (0 : ℝ)..1, u ^ ((1 : ℝ) - 1) * (1 - u) ^ ((1 / 2 : ℝ) - 1) = 2 := by
        rw [TauCeti.integral_rpow_mul_one_sub_rpow (by norm_num) hb_pos,
          ProbabilityTheory.beta_one_left hb_pos]; norm_num
      have hmono_int := intervalIntegral.integral_mono_on zero_le_one
        (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha_pos hb_pos
          ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩)
        (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow (by norm_num : (0 : ℝ) < 1) hb_pos
          ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩) fun u hu ↦
        mul_le_mul_of_nonneg_right (by
          rw [sub_self, Real.rpow_zero]; exact Real.rpow_le_one hu.1 hu.2 (by norm_num))
          (Real.rpow_nonneg (by linarith [hu.2]) _)
      exact ((TauCeti.integral_rpow_mul_one_sub_rpow ha_pos hb_pos).symm.trans_le
        hmono_int).trans_eq h2_eq
    have hbeta_pos : 0 < ProbabilityTheory.beta (767 / 2) (1 / 2) :=
      ProbabilityTheory.beta_pos ha_pos hb_pos
    have hreg_low := (div_le_div_of_nonneg_left (by positivity) hbeta_pos hden_le).trans
      (div_le_div_of_nonneg_right hnum_low hbeta_pos.le)
    have hinv_le :
        ((∫ u in (0 : ℝ)..(1 / 20), u ^ ((767 / 2 : ℝ) - 1) * (1 - u) ^ ((1 / 2 : ℝ) - 1)) /
            ProbabilityTheory.beta (767 / 2) (1 / 2))⁻¹ ≤ 2 * 384 * (20 : ℝ) ^ 384 := by
      refine (inv_anti₀ (by positivity) hreg_low).trans_eq ?_; rw [one_div, inv_pow]; field_simp
    have h20 : (20 : ℝ) ^ 384 < (2 : ℝ) ^ 1920 :=
      (pow_lt_pow_left₀ (by norm_num) (by norm_num) (by norm_num)).trans_eq
        ((pow_mul (2 : ℝ) 5 384).symm)
    have hbound_lt : 2 * 384 * (20 : ℝ) ^ 384 < (2 : ℝ) ^ 2000 :=
      (((mul_lt_mul_of_pos_left h20 (by positivity)).trans
        (mul_lt_mul_of_pos_right (by norm_num : (2 * 384 : ℝ) < 2 ^ 10) (by positivity))).trans_eq
        (by rw [← pow_add])).trans (pow_lt_pow_right₀ (by norm_num) (by omega))
    exact absurd (lt_of_le_of_lt (hcard.trans hinv_le) hbound_lt) (lt_irrefl _)

end JLAlmostOrthogonal

end

end Papers.arxiv_2510_23609
