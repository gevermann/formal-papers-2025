module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julián López-Gómez, Eduardo
   Muñoz-Hernández, Fabio Zanolin, "Global multiplicity results in a Moore–Nehari type problem
   with a spectral parameter", arXiv:2505.00431, https://arxiv.org/abs/2505.00431, DOI:
   https://doi.org/10.1016/j.jde.2025.113628. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Beta
public import Papers.arxiv_2505_00431.RescaledTimeRegularity

import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Large-Radius Asymptotics of `rescaledTimeMap` (`LGMHZ_25`, Section 5)

Formalizes equations `(5.10)` and `(5.12)` and Lemma `\ref{le5.2}` in Section 5 of
`LGMHZ_25.tex`: uniform convergence of `R ^ ((p - 1) / 2) * rescaledTimeMap p lam R θ` and
`R ^ ((p - 1) / 2) * deriv (rescaledTimeMap p lam R) θ` on compact subintervals
`[a, b] ⊂ (0, π / 2)`, positivity of `∂_θ φ(R, θ)` on `[a, b]` for large `R`, existence of the
global maximizer in `(b, π / 2)`, and minimum on `[0, a]`.

## Main declarations

* `integral_one_sub_rpow_inv_sqrt`: exact evaluation
  `∫ s in 0..1, (1 - s ^ (p + 1)) ^ (-1 / 2 : ℝ) = beta (p + 1)⁻¹ (1 / 2) / (p + 1)`.
* `rescaledTimeLimit`: the sharp leading coefficient in `(5.10)`.
* `rescaledTimeDerivLimit`: the sharp leading coefficient in `(5.12)`.
* `tendstoUniformlyOn_rpow_mul_rescaledTimeMap`: uniform convergence `(5.10)` on
  compact `[a, b] ⊂ (0, π / 2)`.
* `tendstoUniformlyOn_rpow_mul_deriv_rescaledTimeMap`: uniform convergence `(5.12)`
  on compact `[a, b] ⊂ (0, π / 2)`.
* `exists_threshold_rescaledTimeMap`: `LGMHZ_25` Lemma `\ref{le5.2}`.
* `rescaledTimeLimit_ne_source`, `rescaledTimeDerivLimit_ne_source`,
  `not_antitoneOn_deriv_rescaledTimeMap_radius`: refutations of source discrepancies in
  eqs. `(5.10)`, `(5.12)`, and line 1660.

## Source correspondence

- `LGMHZ_25.tex`:
  - Eq. `\label{5.10}`: `rescaledTimeLimit`,
    `tendstoUniformlyOn_rpow_mul_rescaledTimeMap`.
  - Eq. `\label{5.12}`: `rescaledTimeDerivLimit`,
    `tendstoUniformlyOn_rpow_mul_deriv_rescaledTimeMap`.
  - Lemma `\label{le5.2}`: `exists_threshold_rescaledTimeMap`.

## Formalization Notes

* Eq. `(5.10)` omits the Jacobian factor `1 / (p + 1)` on `beta (p + 1)⁻¹ (1 / 2)`.
* Eq. `(5.12)` omits both `1 / 2` and `1 / (p + 1)` in the asymptotic limit of
  `R ^ ((p - 1) / 2) * ∂_θ φ(R, θ)`.
* Line 1660 claims `R ↦ ∂_θ φ(R, θ)` is decreasing on `(0, ∞)`, whereas it is strictly negative
  for small `R > 0` and strictly positive for large `R` (`θ ∈ (0, π / 2)`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Interval Real

namespace Papers.arxiv_2505_00431

/-! ### 1. Exact Beta Constant and Asymptotic Leading Profiles -/

/-- Exact Beta evaluation `∫ s in 0..1, (1 - s ^ (p + 1)) ^ (-1 / 2 : ℝ) =
beta (p + 1)⁻¹ (1 / 2) / (p + 1)` for `-1 < p`. -/
theorem integral_one_sub_rpow_inv_sqrt {p : ℝ} (hp : -1 < p) :
    ∫ s in (0 : ℝ)..1, (1 - s ^ (p + 1)) ^ (-1 / 2 : ℝ) =
      beta (p + 1)⁻¹ (1 / 2) / (p + 1) := by
  have h_eq : (fun s : ℝ ↦ (1 - s ^ (p + 1)) ^ (-1 / 2 : ℝ)) =
      fun s : ℝ ↦ (1 - s ^ (p + 1)) ^ ((1 / 2 : ℝ) - 1) := by
    ext s; congr 1; norm_num
  rw [h_eq, TauCeti.integral_one_sub_rpow_rpow (by linarith) (by norm_num)]

/-- Exact Beta integral positivity for `-1 < p`. -/
theorem beta_inv_add_one_half_pos {p : ℝ} (hp : -1 < p) :
    0 < beta (p + 1)⁻¹ (1 / 2) / (p + 1) :=
  div_pos (beta_pos (inv_pos.mpr (by linarith)) (by norm_num)) (by linarith)

/-- Sharp leading asymptotic coefficient of `R ^ ((p - 1) / 2) * rescaledTimeMap p lam R θ` as
`R → ∞` on `[0, π / 2)`. -/
noncomputable def rescaledTimeLimit (p lam θ : ℝ) : ℝ :=
  Real.sqrt (2 * lam * (p + 1)) * Real.cos θ ^ (-(p - 1) / 2) *
    (beta (p + 1)⁻¹ (1 / 2) / (p + 1))

theorem rescaledTimeLimit_def (p lam θ : ℝ) :
    rescaledTimeLimit p lam θ =
      Real.sqrt (2 * lam * (p + 1)) * Real.cos θ ^ (-(p - 1) / 2) *
        (beta (p + 1)⁻¹ (1 / 2) / (p + 1)) :=
  rfl

/-- Sharp leading asymptotic coefficient of
`R ^ ((p - 1) / 2) * deriv (rescaledTimeMap p lam R) θ` as `R → ∞` on `(0, π / 2)`. -/
noncomputable def rescaledTimeDerivLimit (p lam θ : ℝ) : ℝ :=
  (p - 1) * Real.sin θ * Real.sqrt (lam * (p + 1) / 2) * Real.cos θ ^ (-(p + 1) / 2) *
    (beta (p + 1)⁻¹ (1 / 2) / (p + 1))

theorem rescaledTimeDerivLimit_def (p lam θ : ℝ) :
    rescaledTimeDerivLimit p lam θ =
      (p - 1) * Real.sin θ * Real.sqrt (lam * (p + 1) / 2) * Real.cos θ ^ (-(p + 1) / 2) *
        (beta (p + 1)⁻¹ (1 / 2) / (p + 1)) :=
  rfl

theorem rescaledTimeDerivLimit_pos {p lam θ : ℝ} (hp : 1 < p) (hlam : 0 < lam)
    (hθ : θ ∈ Ioo 0 (Real.pi / 2)) :
    0 < rescaledTimeDerivLimit p lam θ := by
  rw [rescaledTimeDerivLimit_def]
  have hs : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (hθ.2.trans (by linarith [Real.pi_pos]))
  have hc : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
  have h1 : 0 < p - 1 := by linarith
  have h2 : 0 < Real.sqrt (lam * (p + 1) / 2) := Real.sqrt_pos.mpr (by positivity)
  have h3 : 0 < Real.cos θ ^ (-(p + 1) / 2) := Real.rpow_pos_of_pos hc _
  have h4 : 0 < beta (p + 1)⁻¹ (1 / 2) / (p + 1) := beta_inv_add_one_half_pos (by linarith)
  positivity

/-- Exact derivative identity `∂_θ (rescaledTimeLimit p lam θ) = rescaledTimeDerivLimit p lam θ`
for `1 < p`, `0 < lam`, and `θ ∈ (0, π / 2)`. -/
theorem hasDerivAt_rescaledTimeLimit {p lam θ : ℝ} (hp : 1 < p) (hlam : 0 < lam)
    (hθ : θ ∈ Ioo 0 (Real.pi / 2)) :
    HasDerivAt (rescaledTimeLimit p lam) (rescaledTimeDerivLimit p lam θ) θ := by
  have hc : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
  have hcos_pow : HasDerivAt (fun t ↦ Real.cos t ^ (-(p - 1) / 2))
      ((-(p - 1) / 2) * Real.cos θ ^ (-(p - 1) / 2 - 1) * (-Real.sin θ)) θ :=
    (Real.hasDerivAt_rpow_const (Or.inl hc.ne')).comp θ (Real.hasDerivAt_cos θ)
  have hfull := (hcos_pow.const_mul (Real.sqrt (2 * lam * (p + 1)))).mul_const
    (beta (p + 1)⁻¹ (1 / 2) / (p + 1))
  refine (hfull.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · rw [rescaledTimeLimit_def]
  · rw [rescaledTimeDerivLimit_def]
    have hpow : Real.cos θ ^ (-(p - 1) / 2 - 1) = Real.cos θ ^ (-(p + 1) / 2) := by
      congr 1; ring
    have hsqrt : Real.sqrt (2 * lam * (p + 1)) * (1 / 2) = Real.sqrt (lam * (p + 1) / 2) := by
      have h2 : (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num
      rw [h2, ← Real.sqrt_mul (by positivity)]
      congr 1; ring
    rw [hpow]
    calc Real.sqrt (2 * lam * (p + 1)) *
          ((-(p - 1) / 2) * Real.cos θ ^ (-(p + 1) / 2) * -Real.sin θ) *
          (beta (p + 1)⁻¹ (1 / 2) / (p + 1))
        = (p - 1) * Real.sin θ * (Real.sqrt (2 * lam * (p + 1)) * (1 / 2)) *
            Real.cos θ ^ (-(p + 1) / 2) * (beta (p + 1)⁻¹ (1 / 2) / (p + 1)) := by ring
      _ = (p - 1) * Real.sin θ * Real.sqrt (lam * (p + 1) / 2) *
            Real.cos θ ^ (-(p + 1) / 2) * (beta (p + 1)⁻¹ (1 / 2) / (p + 1)) := by rw [hsqrt]

/-! ### 2. Monotone / Dominated Remainder Lemmas on `[0, 1]` -/

/-- For `0 < A₁ ≤ A₂` and `0 ≤ ε`, `A ↦ 1 / √A - 1 / √(A + ε)` is nonincreasing. -/
theorem inv_sqrt_sub_inv_sqrt_add_antitone {A₁ A₂ ε : ℝ} (hA₁ : 0 < A₁) (hA : A₁ ≤ A₂)
    (hε : 0 ≤ ε) :
    1 / Real.sqrt A₂ - 1 / Real.sqrt (A₂ + ε) ≤ 1 / Real.sqrt A₁ - 1 / Real.sqrt (A₁ + ε) := by
  have hdiff1 : 0 ≤ Real.sqrt (A₁ + ε) - Real.sqrt A₁ :=
    sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
  have hdiff2 : Real.sqrt (A₂ + ε) - Real.sqrt A₂ ≤ Real.sqrt (A₁ + ε) - Real.sqrt A₁ := by
    have hmul : (Real.sqrt (A₂ + ε) - Real.sqrt A₂) * (Real.sqrt (A₂ + ε) + Real.sqrt A₂) = ε := by
      nlinarith [Real.sq_sqrt (by linarith : 0 ≤ A₂ + ε), Real.sq_sqrt (by linarith : 0 ≤ A₂)]
    have hmul1 : (Real.sqrt (A₁ + ε) - Real.sqrt A₁) * (Real.sqrt (A₁ + ε) + Real.sqrt A₁) = ε := by
      nlinarith [Real.sq_sqrt (by linarith : 0 ≤ A₁ + ε), Real.sq_sqrt hA₁.le]
    have hs1 : 0 < Real.sqrt (A₁ + ε) + Real.sqrt A₁ := by positivity
    have hs2 : Real.sqrt (A₁ + ε) + Real.sqrt A₁ ≤ Real.sqrt (A₂ + ε) + Real.sqrt A₂ :=
      add_le_add (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_le_sqrt hA)
    have h1 : Real.sqrt (A₂ + ε) - Real.sqrt A₂ = ε / (Real.sqrt (A₂ + ε) + Real.sqrt A₂) :=
      eq_div_of_mul_eq (hs1.trans_le hs2).ne' hmul
    have h2 : Real.sqrt (A₁ + ε) - Real.sqrt A₁ = ε / (Real.sqrt (A₁ + ε) + Real.sqrt A₁) :=
      eq_div_of_mul_eq hs1.ne' hmul1
    rw [h1, h2]
    exact div_le_div_of_nonneg_left hε hs1 hs2
  have hden : Real.sqrt A₁ * Real.sqrt (A₁ + ε) ≤ Real.sqrt A₂ * Real.sqrt (A₂ + ε) :=
    mul_le_mul (Real.sqrt_le_sqrt hA) (Real.sqrt_le_sqrt (by linarith))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hden1 : 0 < Real.sqrt A₁ * Real.sqrt (A₁ + ε) := by positivity
  rw [div_sub_div _ _ (Real.sqrt_pos.mpr (by linarith)).ne' (Real.sqrt_pos.mpr (by linarith)).ne',
    div_sub_div _ _ (Real.sqrt_pos.mpr hA₁).ne' (Real.sqrt_pos.mpr (by linarith)).ne']
  simp only [one_mul, mul_one]
  have hstep1 : (Real.sqrt (A₂ + ε) - Real.sqrt A₂) / (Real.sqrt A₂ * Real.sqrt (A₂ + ε)) ≤
      (Real.sqrt (A₁ + ε) - Real.sqrt A₁) / (Real.sqrt A₂ * Real.sqrt (A₂ + ε)) :=
    div_le_div_of_nonneg_right hdiff2 (by positivity)
  have hstep2 : (Real.sqrt (A₁ + ε) - Real.sqrt A₁) / (Real.sqrt A₂ * Real.sqrt (A₂ + ε)) ≤
      (Real.sqrt (A₁ + ε) - Real.sqrt A₁) / (Real.sqrt A₁ * Real.sqrt (A₁ + ε)) :=
    div_le_div_of_nonneg_left hdiff1 hden1 hden
  exact hstep1.trans hstep2

/-- For `0 < A` and `0 ≤ ε₁ ≤ ε₂`, `1 / √A - 1 / √(A + ε₁) ≤ 1 / √A - 1 / √(A + ε₂)`. -/
theorem inv_sqrt_sub_inv_sqrt_add_mono_eps {A ε₁ ε₂ : ℝ} (hA : 0 < A) (hε₁ : 0 ≤ ε₁)
    (hε : ε₁ ≤ ε₂) :
    1 / Real.sqrt A - 1 / Real.sqrt (A + ε₁) ≤ 1 / Real.sqrt A - 1 / Real.sqrt (A + ε₂) := by
  have hs : Real.sqrt (A + ε₁) ≤ Real.sqrt (A + ε₂) := Real.sqrt_le_sqrt (by linarith)
  have hinv : 1 / Real.sqrt (A + ε₂) ≤ 1 / Real.sqrt (A + ε₁) :=
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by linarith [hA, hε₁])) hs
  linarith

theorem intervalIntegrable_one_sub_rpow_inv_sqrt {p : ℝ} (hp : -1 < p) :
    IntervalIntegrable (fun s : ℝ ↦ (1 - s ^ (p + 1)) ^ (-1 / 2 : ℝ)) volume 0 1 := by
  have h := TauCeti.intervalIntegrable_one_sub_rpow_rpow
    (p := p + 1) (b := (1 / 2 : ℝ)) (by linarith) (by norm_num)
  refine h.congr (fun s _ ↦ ?_)
  congr 1; norm_num

private lemma rpow_neg_half_mul_inv_sqrt {K x : ℝ} (hK : 0 < K) (hx : 0 ≤ x) :
    1 / Real.sqrt (K * x) = 1 / Real.sqrt K * x ^ (-1 / 2 : ℝ) := by
  rw [Real.sqrt_mul hK.le, Real.sqrt_eq_rpow x,
    show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hx]
  ring

private lemma intervalIntegrable_inv_sqrt_const_mul {K p : ℝ} (hK : 0 < K) (hp : -1 < p) :
    IntervalIntegrable (fun s : ℝ ↦ 1 / Real.sqrt (K * (1 - s ^ (p + 1)))) volume 0 1 := by
  refine ((intervalIntegrable_one_sub_rpow_inv_sqrt hp).const_mul (1 / Real.sqrt K)).congr
    fun s hs ↦ ?_
  rw [uIoc_of_le zero_le_one] at hs
  have hsp : 0 ≤ 1 - s ^ (p + 1) := by
    have : s ^ (p + 1) ≤ 1 := Real.rpow_le_one hs.1.le hs.2 (by linarith)
    linarith
  exact (rpow_neg_half_mul_inv_sqrt hK hsp).symm

theorem tendsto_integral_inv_sqrt_tail {K₀ p : ℝ} (hK₀ : 0 < K₀) (hp : 1 < p) :
    Tendsto (fun δ : ℝ ↦ ∫ s in (0 : ℝ)..1,
      (1 / Real.sqrt (K₀ * (1 - s ^ (p + 1))) - 1 / Real.sqrt (K₀ * (1 - s ^ (p + 1)) + δ)))
      (𝓝[>] 0) (𝓝 0) := by
  let g : ℝ → ℝ := fun s ↦ 1 / Real.sqrt K₀ * (1 - s ^ (p + 1)) ^ (-1 / 2 : ℝ)
  have hg_int : IntervalIntegrable g volume 0 1 :=
    (intervalIntegrable_one_sub_rpow_inv_sqrt (by linarith : -1 < p)).const_mul _
  suffices Tendsto (fun δ : ℝ ↦ ∫ s in (0 : ℝ)..1,
      (1 / Real.sqrt (K₀ * (1 - s ^ (p + 1))) - 1 / Real.sqrt (K₀ * (1 - s ^ (p + 1)) + δ)))
      (𝓝[>] 0) (𝓝 (∫ _ in (0 : ℝ)..1, (0 : ℝ))) by
    simpa using this
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (bound := g) (l := 𝓝[>] (0 : ℝ))
    (F := fun δ s ↦
      1 / Real.sqrt (K₀ * (1 - s ^ (p + 1))) - 1 / Real.sqrt (K₀ * (1 - s ^ (p + 1)) + δ))
    (f := fun _ ↦ (0 : ℝ)) ?_ ?_ hg_int ?_
  · refine eventually_nhdsWithin_of_forall fun δ hδ ↦ ?_
    have hδ_pos : 0 < δ := hδ
    have h1 : ContinuousOn (fun s ↦ 1 / Real.sqrt (K₀ * (1 - s ^ (p + 1)))) (Ioo 0 1) := by
      refine ContinuousOn.div continuousOn_const ?_ fun s hs ↦ ?_
      · exact (continuousOn_const.mul (continuousOn_const.sub
          (continuous_id.continuousOn.rpow_const fun _ _ ↦ Or.inr (by linarith)))).sqrt
      · have hs_lt : s ^ (p + 1) < 1 := by
          have h := Real.rpow_lt_rpow hs.1.le hs.2 (by linarith : 0 < p + 1)
          rwa [Real.one_rpow] at h
        exact (Real.sqrt_pos.mpr (mul_pos hK₀ (sub_pos.mpr hs_lt))).ne'
    have h2 : ContinuousOn (fun s ↦ 1 / Real.sqrt (K₀ * (1 - s ^ (p + 1)) + δ)) (Ioo 0 1) := by
      refine ContinuousOn.div continuousOn_const ?_ fun s hs ↦ ?_
      · exact ((continuousOn_const.mul (continuousOn_const.sub
          (continuous_id.continuousOn.rpow_const fun _ _ ↦ Or.inr (by linarith)))).add
          continuousOn_const).sqrt
      · have hs_le : s ^ (p + 1) ≤ 1 := Real.rpow_le_one hs.1.le hs.2.le (by linarith)
        exact (Real.sqrt_pos.mpr (by nlinarith)).ne'
    rw [uIoc_of_le zero_le_one, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact (h1.sub h2).aestronglyMeasurable measurableSet_Ioo
  · refine eventually_nhdsWithin_of_forall fun δ hδ ↦ ?_
    have hδ_pos : 0 < δ := hδ
    rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le zero_le_one,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm, ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun s hs ↦ ?_
    have hs_pos : 0 < 1 - s ^ (p + 1) := by
      have : s ^ (p + 1) < 1 := by
        have h := Real.rpow_lt_rpow hs.1.le hs.2 (by linarith : 0 < p + 1)
        rwa [Real.one_rpow] at h
      linarith
    have hA_pos : 0 < K₀ * (1 - s ^ (p + 1)) := mul_pos hK₀ hs_pos
    have hnonneg : 0 ≤ 1 / Real.sqrt (K₀ * (1 - s ^ (p + 1))) -
        1 / Real.sqrt (K₀ * (1 - s ^ (p + 1)) + δ) :=
      sub_nonneg.mpr (one_div_le_one_div_of_le (Real.sqrt_pos.mpr hA_pos)
        (Real.sqrt_le_sqrt (by linarith)))
    have hle : 1 / Real.sqrt (K₀ * (1 - s ^ (p + 1))) -
        1 / Real.sqrt (K₀ * (1 - s ^ (p + 1)) + δ) ≤
        1 / Real.sqrt (K₀ * (1 - s ^ (p + 1))) := by
      linarith [show (0 : ℝ) ≤ 1 / Real.sqrt (K₀ * (1 - s ^ (p + 1)) + δ) by positivity]
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    exact hle.trans_eq (rpow_neg_half_mul_inv_sqrt hK₀ hs_pos.le)
  · rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le zero_le_one,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm, ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun s hs ↦ ?_
    have hs_pos : 0 < 1 - s ^ (p + 1) := by
      have : s ^ (p + 1) < 1 := by
        have h := Real.rpow_lt_rpow hs.1.le hs.2 (by linarith : 0 < p + 1)
        rwa [Real.one_rpow] at h
      linarith
    have hA_pos : 0 < K₀ * (1 - s ^ (p + 1)) := mul_pos hK₀ hs_pos
    have hcont : ContinuousAt (fun δ : ℝ ↦
        1 / Real.sqrt (K₀ * (1 - s ^ (p + 1))) - 1 / Real.sqrt (K₀ * (1 - s ^ (p + 1)) + δ)) 0 := by
      refine ContinuousAt.sub continuousAt_const (ContinuousAt.div continuousAt_const ?_
        (Real.sqrt_pos.mpr (by linarith)).ne')
      exact (continuousAt_const.add continuousAt_id).sqrt
    have h0 : (1 / Real.sqrt (K₀ * (1 - s ^ (p + 1))) -
        1 / Real.sqrt (K₀ * (1 - s ^ (p + 1)) + 0)) = 0 := by simp
    simpa [h0] using hcont.tendsto.mono_left nhdsWithin_le_nhds

theorem integral_delta_div_linear_denom_le {δ s₀ c : ℝ} (hδ : 0 < δ) (hs₀ : 0 < s₀)
    (hc : 0 < c) :
    ∫ s in (0 : ℝ)..1, δ / (δ * s₀ + c * (1 - s)) ^ (3 / 2 : ℝ) ≤
      2 * Real.sqrt δ / (c * Real.sqrt s₀) := by
  let F : ℝ → ℝ := fun s ↦ 2 * δ / (c * Real.sqrt (δ * s₀ + c * (1 - s)))
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt F (δ / (δ * s₀ + c * (1 - s)) ^ (3 / 2 : ℝ)) s := by
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    have hpos : 0 < δ * s₀ + c * (1 - s) := by nlinarith [hs.1, hs.2]
    have hg : HasDerivAt (fun x ↦ δ * s₀ + c * (1 - x)) (-c) s := by
      have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) s := by
        simpa using (hasDerivAt_id s).const_sub 1
      simpa using (h1.const_mul c).const_add (δ * s₀)
    have hsq : HasDerivAt (fun x ↦ Real.sqrt (δ * s₀ + c * (1 - x)))
        ((-c) / (2 * Real.sqrt (δ * s₀ + c * (1 - s)))) s :=
      (Real.hasDerivAt_sqrt hpos.ne').comp s hg |>.congr_deriv (by ring)
    have hmul := hsq.const_mul c
    have hinv := (hmul.inv (by positivity : c * Real.sqrt (δ * s₀ + c * (1 - s)) ≠ 0)).const_mul
      (2 * δ)
    refine (hinv.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
    · dsimp [F]; ring
    · have h32 : (δ * s₀ + c * (1 - s)) ^ (3 / 2 : ℝ) =
          (δ * s₀ + c * (1 - s)) * Real.sqrt (δ * s₀ + c * (1 - s)) := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hpos, Real.rpow_one,
          ← Real.sqrt_eq_rpow]
      have hsq_sq : Real.sqrt (δ * s₀ + c * (1 - s)) ^ 2 = δ * s₀ + c * (1 - s) :=
        Real.sq_sqrt hpos.le
      rw [h32]
      field_simp [hpos.ne', hc.ne']
      nlinarith
  have hcont : ContinuousOn (fun s ↦ δ / (δ * s₀ + c * (1 - s)) ^ (3 / 2 : ℝ)) (Icc 0 1) := by
    refine ContinuousOn.div continuousOn_const ?_ fun s hs ↦ ?_
    · exact (continuousOn_const.add (continuousOn_const.mul
        (continuousOn_const.sub continuousOn_id))).rpow_const fun s hs ↦
        Or.inl (by nlinarith [hs.1, hs.2] : δ * s₀ + c * (1 - s) ≠ 0)
    · exact (Real.rpow_pos_of_pos (by nlinarith [hs.1, hs.2]) _).ne'
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable_of_Icc zero_le_one)
  rw [hftc]
  dsimp [F]
  have hF0_nn : 0 ≤ 2 * δ / (c * Real.sqrt (δ * s₀ + c * (1 - 0))) := by positivity
  have hF1 : 2 * δ / (c * Real.sqrt (δ * s₀ + c * (1 - 1))) =
      2 * Real.sqrt δ / (c * Real.sqrt s₀) := by
    rw [sub_self, mul_zero, add_zero, Real.sqrt_mul hδ.le]
    have hdsq : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ.le
    field_simp [hc.ne', (Real.sqrt_pos.mpr hs₀).ne', (Real.sqrt_pos.mpr hδ).ne']
    nlinarith
  linarith

/-! ### 3. Uniform Asymptotics (5.10) and (5.12) on `[a, b] ⊂ (0, π/2)` -/

/-- Exact rescaled representation of `R ^ ((p - 1) / 2) * rescaledTimeMap p lam R θ` in the
`s`-variable on `[0, π / 2)`. -/
theorem rpow_mul_rescaledTimeMap_eq {p lam R θ : ℝ}
    (hR : 0 < R) (hθ : θ ∈ Ico 0 (Real.pi / 2)) :
    R ^ ((p - 1) / 2) * rescaledTimeMap p lam R θ =
      2 * ∫ s in (0 : ℝ)..1,
        1 / Real.sqrt ((1 - s ^ 2 * Real.cos θ ^ 2) / (R ^ (p - 1) * Real.cos θ ^ 2) +
          2 * Real.cos θ ^ (p - 1) / (lam * (p + 1)) * (1 - s ^ (p + 1))) := by
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
  rw [rescaledTimeMap_eq_integral_s_scaled hR hc]
  have hpow : R ^ ((p - 1) / 2) * R ^ (-(p - 1) / 2) = 1 := by
    rw [← Real.rpow_add hR]; ring_nf; exact Real.rpow_zero R
  calc R ^ ((p - 1) / 2) * (2 * R ^ (-(p - 1) / 2) * ∫ s in (0 : ℝ)..1, 1 / Real.sqrt
          ((1 - s ^ 2 * Real.cos θ ^ 2) / (R ^ (p - 1) * Real.cos θ ^ 2) +
            2 * Real.cos θ ^ (p - 1) / (lam * (p + 1)) * (1 - s ^ (p + 1))))
      = 2 * (R ^ ((p - 1) / 2) * R ^ (-(p - 1) / 2)) * ∫ s in (0 : ℝ)..1, 1 / Real.sqrt
          ((1 - s ^ 2 * Real.cos θ ^ 2) / (R ^ (p - 1) * Real.cos θ ^ 2) +
            2 * Real.cos θ ^ (p - 1) / (lam * (p + 1)) * (1 - s ^ (p + 1))) := by ring
    _ = 2 * ∫ s in (0 : ℝ)..1, 1 / Real.sqrt
          ((1 - s ^ 2 * Real.cos θ ^ 2) / (R ^ (p - 1) * Real.cos θ ^ 2) +
            2 * Real.cos θ ^ (p - 1) / (lam * (p + 1)) * (1 - s ^ (p + 1))) := by rw [hpow, mul_one]

/-- Exact rescaled representation of `rescaledTimeLimit p lam θ` in the `s`-variable on
`[0, π / 2)`. -/
theorem rescaledTimeLimit_eq_integral {p lam θ : ℝ} (hp : 1 < p) (hlam : 0 < lam)
    (hθ : θ ∈ Ico 0 (Real.pi / 2)) :
    rescaledTimeLimit p lam θ =
      2 * ∫ s in (0 : ℝ)..1,
        1 / Real.sqrt (2 * Real.cos θ ^ (p - 1) / (lam * (p + 1)) * (1 - s ^ (p + 1))) := by
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
  have hK_pos : 0 < 2 * Real.cos θ ^ (p - 1) / (lam * (p + 1)) := by positivity
  have hcongr : (∫ s in (0 : ℝ)..1,
      1 / Real.sqrt (2 * Real.cos θ ^ (p - 1) / (lam * (p + 1)) * (1 - s ^ (p + 1)))) =
      1 / Real.sqrt (2 * Real.cos θ ^ (p - 1) / (lam * (p + 1))) *
        ∫ s in (0 : ℝ)..1, (1 - s ^ (p + 1)) ^ (-1 / 2 : ℝ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
    rw [uIoc_of_le zero_le_one] at hs
    have hsp : 0 ≤ 1 - s ^ (p + 1) := by
      have : s ^ (p + 1) ≤ 1 := Real.rpow_le_one hs.1.le hs.2 (by linarith)
      linarith
    exact rpow_neg_half_mul_inv_sqrt hK_pos hsp
  rw [hcongr, integral_one_sub_rpow_inv_sqrt (by linarith : -1 < p), rescaledTimeLimit_def]
  have h_coeff : 2 * (1 / Real.sqrt (2 * Real.cos θ ^ (p - 1) / (lam * (p + 1)))) =
      Real.sqrt (2 * lam * (p + 1)) * Real.cos θ ^ (-(p - 1) / 2) := by
    have hsqrt_div : Real.sqrt (2 * Real.cos θ ^ (p - 1) / (lam * (p + 1))) =
        Real.sqrt (2 * Real.cos θ ^ (p - 1)) / Real.sqrt (lam * (p + 1)) :=
      Real.sqrt_div (by positivity) _
    have hsqrt_num : Real.sqrt (2 * Real.cos θ ^ (p - 1)) =
        Real.sqrt 2 * Real.cos θ ^ ((p - 1) / 2) := by
      rw [Real.sqrt_mul two_pos.le, Real.sqrt_eq_rpow (Real.cos θ ^ (p - 1)),
        ← Real.rpow_mul hc.le]
      congr 2; ring
    have hsqrt_2 : Real.sqrt (2 * lam * (p + 1)) =
        Real.sqrt 2 * Real.sqrt (lam * (p + 1)) := by
      rw [mul_assoc, Real.sqrt_mul two_pos.le]
    have h2sq : (2 : ℝ) = Real.sqrt 2 * Real.sqrt 2 := (Real.mul_self_sqrt two_pos.le).symm
    have hcos_neg : (Real.cos θ ^ ((p - 1) / 2))⁻¹ = Real.cos θ ^ (-(p - 1) / 2) := by
      rw [← Real.rpow_neg hc.le]; congr 1; ring
    rw [hsqrt_div, hsqrt_num, hsqrt_2, one_div_div]
    calc 2 * (Real.sqrt (lam * (p + 1)) / (Real.sqrt 2 * Real.cos θ ^ ((p - 1) / 2)))
        = (Real.sqrt 2 * Real.sqrt 2) * Real.sqrt (lam * (p + 1)) /
            (Real.sqrt 2 * Real.cos θ ^ ((p - 1) / 2)) := by rw [← h2sq]; ring
      _ = Real.sqrt 2 * Real.sqrt (lam * (p + 1)) * (Real.cos θ ^ ((p - 1) / 2))⁻¹ := by
            field_simp [(Real.sqrt_pos.mpr two_pos).ne', (Real.rpow_pos_of_pos hc _).ne']
      _ = Real.sqrt 2 * Real.sqrt (lam * (p + 1)) * Real.cos θ ^ (-(p - 1) / 2) := by
            rw [hcos_neg]
  rw [← mul_assoc, h_coeff]

/-- Sharp pointwise upper bound `R ^ ((p - 1) / 2) * rescaledTimeMap p lam R θ ≤
rescaledTimeLimit p lam θ` for all `0 < R` and `θ ∈ [0, π / 2)`. -/
theorem rpow_mul_rescaledTimeMap_le_limit {p lam R θ : ℝ} (hp : 1 < p) (hlam : 0 < lam)
    (hR : 0 < R) (hθ : θ ∈ Ico 0 (Real.pi / 2)) :
    R ^ ((p - 1) / 2) * rescaledTimeMap p lam R θ ≤ rescaledTimeLimit p lam θ := by
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
  have hK_pos : 0 < 2 * Real.cos θ ^ (p - 1) / (lam * (p + 1)) := by positivity
  rw [rpow_mul_rescaledTimeMap_eq hR hθ, rescaledTimeLimit_eq_integral hp hlam hθ]
  gcongr
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  refine setIntegral_mono_on ?_ ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
    (intervalIntegrable_inv_sqrt_const_mul hK_pos (by linarith : -1 < p)))
    measurableSet_Ioo fun s hs ↦ ?_
  · have h_dom := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (intervalIntegrable_inv_sqrt_const_mul hK_pos (by linarith : -1 < p))
    have hcont_ioo : ContinuousOn (fun s ↦ 1 / Real.sqrt
        ((1 - s ^ 2 * Real.cos θ ^ 2) / (R ^ (p - 1) * Real.cos θ ^ 2) +
          2 * Real.cos θ ^ (p - 1) / (lam * (p + 1)) * (1 - s ^ (p + 1)))) (Ioo 0 1) := by
      refine ContinuousOn.div continuousOn_const ?_ fun s hs' ↦ ?_
      · exact (((continuousOn_const.sub ((continuous_id.continuousOn.pow 2).mul
          continuousOn_const)).div_const _).add (continuousOn_const.mul
          (continuousOn_const.sub (continuous_id.continuousOn.rpow_const
            fun _ _ ↦ Or.inr (by linarith))))).sqrt
      · have hsp : 0 < 1 - s ^ (p + 1) := by
          have : s ^ (p + 1) < 1 := by
            have h := Real.rpow_lt_rpow hs'.1.le hs'.2 (by linarith : 0 < p + 1)
            rwa [Real.one_rpow] at h
          linarith
        have h1s : 0 ≤ 1 - s ^ 2 * Real.cos θ ^ 2 := by
          have hsq : s ^ 2 ≤ 1 := by nlinarith [hs'.1, hs'.2]
          nlinarith [Real.cos_sq_le_one θ, sq_nonneg (Real.cos θ)]
        have h1 : 0 ≤ (1 - s ^ 2 * Real.cos θ ^ 2) / (R ^ (p - 1) * Real.cos θ ^ 2) := by
          positivity
        exact (Real.sqrt_pos.mpr (by linarith [mul_pos hK_pos hsp])).ne'
    refine h_dom.mono' (hcont_ioo.aestronglyMeasurable measurableSet_Ioo) ?_
    rw [ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun s hs' ↦ ?_
    have hsp : 0 < 1 - s ^ (p + 1) := by
      have : s ^ (p + 1) < 1 := by
        have h := Real.rpow_lt_rpow hs'.1.le hs'.2 (by linarith : 0 < p + 1)
        rwa [Real.one_rpow] at h
      linarith
    have h1s : 0 ≤ 1 - s ^ 2 * Real.cos θ ^ 2 := by
      have hsq : s ^ 2 ≤ 1 := by nlinarith [hs'.1, hs'.2]
      nlinarith [Real.cos_sq_le_one θ, sq_nonneg (Real.cos θ)]
    have h1 : 0 ≤ (1 - s ^ 2 * Real.cos θ ^ 2) / (R ^ (p - 1) * Real.cos θ ^ 2) := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (mul_pos hK_pos hsp))
      (Real.sqrt_le_sqrt (by linarith))
  · have hsp : 0 < 1 - s ^ (p + 1) := by
      have : s ^ (p + 1) < 1 := by
        have h := Real.rpow_lt_rpow hs.1.le hs.2 (by linarith : 0 < p + 1)
        rwa [Real.one_rpow] at h
      linarith
    have h1s : 0 ≤ 1 - s ^ 2 * Real.cos θ ^ 2 := by
      have hsq : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
      nlinarith [Real.cos_sq_le_one θ, sq_nonneg (Real.cos θ)]
    have h1 : 0 ≤ (1 - s ^ 2 * Real.cos θ ^ 2) / (R ^ (p - 1) * Real.cos θ ^ 2) := by positivity
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (mul_pos hK_pos hsp))
      (Real.sqrt_le_sqrt (by linarith))

/-- Uniform convergence of `R ^ ((p - 1) / 2) * rescaledTimeMap p lam R θ` to
`rescaledTimeLimit p lam θ` as `R → ∞` on any compact subinterval `[a, b] ⊂ (0, π / 2)`. -/
theorem tendstoUniformlyOn_rpow_mul_rescaledTimeMap {p lam a b : ℝ} (hp : 1 < p) (hlam : 0 < lam)
    (ha : 0 < a) (hb : b < Real.pi / 2) :
    TendstoUniformlyOn (fun R θ ↦ R ^ ((p - 1) / 2) * rescaledTimeMap p lam R θ)
      (rescaledTimeLimit p lam) atTop (Icc a b) := by
  by_cases hab : a ≤ b
  · have hcb : 0 < Real.cos b :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, ha, hab], hb⟩
    let K₀ : ℝ := 2 * Real.cos b ^ (p - 1) / (lam * (p + 1))
    have hK₀ : 0 < K₀ := by positivity
    let tail : ℝ → ℝ := fun R ↦ 2 * ∫ s in (0 : ℝ)..1,
      (1 / Real.sqrt (K₀ * (1 - s ^ (p + 1))) -
        1 / Real.sqrt (K₀ * (1 - s ^ (p + 1)) + R ^ (-(p - 1)) / Real.cos b ^ 2))
    have htail_lim : Tendsto tail atTop (𝓝 0) := by
      have hRneg : Tendsto (fun R : ℝ ↦ R ^ (-(p - 1)) / Real.cos b ^ 2) atTop (𝓝[>] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨by
          have hlim := (tendsto_rpow_neg_atTop (by linarith : 0 < p - 1)).div_const
            (Real.cos b ^ 2)
          simpa using hlim,
          eventually_atTop.mpr ⟨1, fun R hR ↦
            div_pos (Real.rpow_pos_of_pos (by linarith) _) (sq_pos_of_pos hcb)⟩⟩
      simpa [tail] using ((tendsto_integral_inv_sqrt_tail hK₀ hp).comp hRneg).const_mul 2
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [htail_lim.eventually (Metric.ball_mem_nhds 0 hε), eventually_gt_atTop 0]
      with R hR_tail hR θ hθ
    have hθ_ioo : θ ∈ Ioo 0 (Real.pi / 2) := ⟨ha.trans_le hθ.1, hθ.2.trans_lt hb⟩
    have hθ_ico : θ ∈ Ico 0 (Real.pi / 2) := Ioo_subset_Ico_self hθ_ioo
    have hcθ : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ_ioo.1], hθ_ioo.2⟩
    have hc_le : Real.cos b ≤ Real.cos θ :=
      Real.strictAntiOn_cos.antitoneOn ⟨by linarith [ha, hθ.1], by linarith [Real.pi_pos, hb, hθ.2]⟩
        ⟨by linarith [ha, hab], by linarith [Real.pi_pos, hb]⟩ hθ.2
    have hK_le : K₀ ≤ 2 * Real.cos θ ^ (p - 1) / (lam * (p + 1)) := by
      dsimp [K₀]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hcb.le hc_le (by linarith)) two_pos.le) (by positivity)
    have h_le := rpow_mul_rescaledTimeMap_le_limit hp hlam hR hθ_ico
    rw [dist_eq_norm, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h_le),
      rpow_mul_rescaledTimeMap_eq hR hθ_ico,
      rescaledTimeLimit_eq_integral hp hlam hθ_ico, ← mul_sub]
    have hKθ_pos : 0 < 2 * Real.cos θ ^ (p - 1) / (lam * (p + 1)) := by positivity
    have h_int1 := intervalIntegrable_inv_sqrt_const_mul hKθ_pos (by linarith : -1 < p)
    have h_int2 : IntervalIntegrable (fun s ↦ 1 / Real.sqrt
        ((1 - s ^ 2 * Real.cos θ ^ 2) / (R ^ (p - 1) * Real.cos θ ^ 2) +
          2 * Real.cos θ ^ (p - 1) / (lam * (p + 1)) * (1 - s ^ (p + 1)))) volume 0 1 := by
      have hsθ : 0 < Real.sin θ :=
        Real.sin_pos_of_pos_of_lt_pi hθ_ioo.1 (hθ_ioo.2.trans (by linarith [Real.pi_pos]))
      have hcont : ContinuousOn (fun s ↦ 1 / Real.sqrt
          ((1 - s ^ 2 * Real.cos θ ^ 2) / (R ^ (p - 1) * Real.cos θ ^ 2) +
            2 * Real.cos θ ^ (p - 1) / (lam * (p + 1)) * (1 - s ^ (p + 1)))) (Icc 0 1) := by
        refine ContinuousOn.div continuousOn_const ?_ fun s hs ↦ ?_
        · exact (((continuousOn_const.sub ((continuous_id.continuousOn.pow 2).mul
            continuousOn_const)).div_const _).add (continuousOn_const.mul
            (continuousOn_const.sub (continuous_id.continuousOn.rpow_const
              fun _ _ ↦ Or.inr (by linarith))))).sqrt
        · have h1 : Real.sin θ ^ 2 ≤ 1 - s ^ 2 * Real.cos θ ^ 2 := by
            have hsq : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
            nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.cos θ)]
          have h2 : 0 ≤ 2 * Real.cos θ ^ (p - 1) / (lam * (p + 1)) * (1 - s ^ (p + 1)) := by
            have : s ^ (p + 1) ≤ 1 := Real.rpow_le_one hs.1 hs.2 (by linarith)
            positivity
          have h1pos : 0 < (1 - s ^ 2 * Real.cos θ ^ 2) / (R ^ (p - 1) * Real.cos θ ^ 2) :=
            div_pos (lt_of_lt_of_le (sq_pos_of_pos hsθ) h1)
              (mul_pos (Real.rpow_pos_of_pos hR _) (sq_pos_of_pos hcθ))
          exact (Real.sqrt_pos.mpr (by linarith)).ne'
      exact hcont.intervalIntegrable_of_Icc zero_le_one
    have h_int_tail : IntervalIntegrable (fun s ↦
        1 / Real.sqrt (K₀ * (1 - s ^ (p + 1))) -
          1 / Real.sqrt (K₀ * (1 - s ^ (p + 1)) + R ^ (-(p - 1)) / Real.cos b ^ 2)) volume 0 1 := by
      refine (intervalIntegrable_inv_sqrt_const_mul hK₀ (by linarith : -1 < p)).sub ?_
      have hcont : ContinuousOn (fun s ↦
          1 / Real.sqrt (K₀ * (1 - s ^ (p + 1)) + R ^ (-(p - 1)) / Real.cos b ^ 2)) (Icc 0 1) := by
        refine ContinuousOn.div continuousOn_const ?_ fun s hs ↦ ?_
        · exact ((continuousOn_const.mul (continuousOn_const.sub
            (continuous_id.continuousOn.rpow_const fun _ _ ↦ Or.inr (by linarith)))).add
            continuousOn_const).sqrt
        · have : s ^ (p + 1) ≤ 1 := Real.rpow_le_one hs.1 hs.2 (by linarith)
          have hd : 0 < R ^ (-(p - 1)) / Real.cos b ^ 2 := by positivity
          exact (Real.sqrt_pos.mpr (by nlinarith)).ne'
      exact hcont.intervalIntegrable_of_Icc zero_le_one
    have h_diff_le : (∫ s in (0 : ℝ)..1,
        1 / Real.sqrt (2 * Real.cos θ ^ (p - 1) / (lam * (p + 1)) * (1 - s ^ (p + 1)))) -
        (∫ s in (0 : ℝ)..1,
          1 / Real.sqrt ((1 - s ^ 2 * Real.cos θ ^ 2) / (R ^ (p - 1) * Real.cos θ ^ 2) +
            2 * Real.cos θ ^ (p - 1) / (lam * (p + 1)) * (1 - s ^ (p + 1)))) ≤
        ∫ s in (0 : ℝ)..1,
          (1 / Real.sqrt (K₀ * (1 - s ^ (p + 1))) -
            1 / Real.sqrt (K₀ * (1 - s ^ (p + 1)) + R ^ (-(p - 1)) / Real.cos b ^ 2)) := by
      rw [← intervalIntegral.integral_sub h_int1 h_int2,
        intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
        ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      refine setIntegral_mono_on
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp (h_int1.sub h_int2))
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp h_int_tail)
        measurableSet_Ioo fun s hs ↦ ?_
      have hsp : 0 < 1 - s ^ (p + 1) := by
        have : s ^ (p + 1) < 1 := by
          have h := Real.rpow_lt_rpow hs.1.le hs.2 (by linarith : 0 < p + 1)
          rwa [Real.one_rpow] at h
        linarith
      have h1s : 0 ≤ 1 - s ^ 2 * Real.cos θ ^ 2 := by
        have hsq : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
        nlinarith [Real.cos_sq_le_one θ, sq_nonneg (Real.cos θ)]
      have h1s_le : 1 - s ^ 2 * Real.cos θ ^ 2 ≤ 1 := by
        nlinarith [sq_nonneg (s * Real.cos θ)]
      have hRneg : R ^ (-(p - 1)) = (R ^ (p - 1))⁻¹ := Real.rpow_neg hR.le _
      have heps_nn : 0 ≤ (1 - s ^ 2 * Real.cos θ ^ 2) / (R ^ (p - 1) * Real.cos θ ^ 2) := by
        positivity
      have heps_le : (1 - s ^ 2 * Real.cos θ ^ 2) / (R ^ (p - 1) * Real.cos θ ^ 2) ≤
          R ^ (-(p - 1)) / Real.cos b ^ 2 := by
        rw [hRneg, div_eq_mul_inv, div_eq_mul_inv, mul_inv, ← mul_assoc]
        have h1 : (1 - s ^ 2 * Real.cos θ ^ 2) * (R ^ (p - 1))⁻¹ ≤ (R ^ (p - 1))⁻¹ :=
          mul_le_of_le_one_left (inv_nonneg.mpr (Real.rpow_nonneg hR.le _)) h1s_le
        have h2 : (Real.cos θ ^ 2)⁻¹ ≤ (Real.cos b ^ 2)⁻¹ :=
          inv_anti₀ (sq_pos_of_pos hcb) (pow_le_pow_left₀ hcb.le hc_le 2)
        exact mul_le_mul h1 h2 (by positivity) (by positivity)
      have hstep1 := inv_sqrt_sub_inv_sqrt_add_mono_eps (mul_pos hKθ_pos hsp) heps_nn heps_le
      have hstep2 := inv_sqrt_sub_inv_sqrt_add_antitone
        (ε := R ^ (-(p - 1)) / Real.cos b ^ 2) (mul_pos hK₀ hsp)
        (mul_le_mul_of_nonneg_right hK_le hsp.le)
        (div_nonneg (Real.rpow_nonneg hR.le _) (sq_nonneg _))
      calc 1 / Real.sqrt (2 * Real.cos θ ^ (p - 1) / (lam * (p + 1)) * (1 - s ^ (p + 1))) -
            1 / Real.sqrt ((1 - s ^ 2 * Real.cos θ ^ 2) / (R ^ (p - 1) * Real.cos θ ^ 2) +
              2 * Real.cos θ ^ (p - 1) / (lam * (p + 1)) * (1 - s ^ (p + 1)))
          = 1 / Real.sqrt (2 * Real.cos θ ^ (p - 1) / (lam * (p + 1)) * (1 - s ^ (p + 1))) -
              1 / Real.sqrt (2 * Real.cos θ ^ (p - 1) / (lam * (p + 1)) * (1 - s ^ (p + 1)) +
                (1 - s ^ 2 * Real.cos θ ^ 2) / (R ^ (p - 1) * Real.cos θ ^ 2)) := by
            rw [add_comm ((1 - s ^ 2 * Real.cos θ ^ 2) / (R ^ (p - 1) * Real.cos θ ^ 2))]
        _ ≤ 1 / Real.sqrt (K₀ * (1 - s ^ (p + 1))) -
              1 / Real.sqrt (K₀ * (1 - s ^ (p + 1)) + R ^ (-(p - 1)) / Real.cos b ^ 2) :=
            hstep1.trans hstep2
    have htail_bd : tail R < ε := by
      rw [dist_zero_right, Real.norm_eq_abs] at hR_tail
      exact (le_abs_self _).trans_lt hR_tail
    linarith [show 2 * ((∫ s in (0 : ℝ)..1,
        1 / Real.sqrt (2 * Real.cos θ ^ (p - 1) / (lam * (p + 1)) * (1 - s ^ (p + 1)))) -
      (∫ s in (0 : ℝ)..1, 1 / Real.sqrt
        ((1 - s ^ 2 * Real.cos θ ^ 2) / (R ^ (p - 1) * Real.cos θ ^ 2) +
          2 * Real.cos θ ^ (p - 1) / (lam * (p + 1)) * (1 - s ^ (p + 1))))) ≤ tail R by
      dsimp [tail]; linarith]
  · rw [Icc_eq_empty hab]
    exact tendstoUniformlyOn_empty

/-- Exact rescaled representation of `R ^ ((p - 1) / 2) * deriv (rescaledTimeMap p lam R) θ`
in the `s`-variable on `(0, π / 2)`. -/
theorem rpow_mul_deriv_rescaledTimeMap_eq {p lam R θ : ℝ} (hp : 1 < p) (hlam : 0 < lam)
    (hR : 0 < R) (hθ : θ ∈ Ioo 0 (Real.pi / 2)) :
    R ^ ((p - 1) / 2) * deriv (rescaledTimeMap p lam R) θ =
      2 * Real.sin θ * ∫ s in (0 : ℝ)..1,
        ((p - 1) * Real.cos θ ^ (p + 1) / (lam * (p + 1)) * (1 - s ^ (p + 1)) -
          R ^ (-(p - 1))) /
        (R ^ (-(p - 1)) * (1 - Real.cos θ ^ 2 * s ^ 2) +
          2 * Real.cos θ ^ (p + 1) / (lam * (p + 1)) * (1 - s ^ (p + 1))) ^ (3 / 2 : ℝ) := by
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
  have hs_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (hθ.2.trans (by linarith [Real.pi_pos]))
  rw [(hasDerivAt_rescaledTimeMap_theta hp hlam hR.le hθ).deriv, rescaledTimeMapDerivTheta_def,
    ← mul_assoc, mul_comm (R ^ ((p - 1) / 2)) (2 * Real.sin θ), mul_assoc,
    ← intervalIntegral.integral_const_mul]
  congr 1
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
  rw [uIoc_of_le zero_le_one] at hs
  have hs0 : 0 ≤ s := hs.1.le
  have hs1 : s ≤ 1 := hs.2
  have h1s_ge : Real.sin θ ^ 2 ≤ 1 - Real.cos θ ^ 2 * s ^ 2 := by
    have hsq : s ^ 2 ≤ 1 := by nlinarith
    nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.cos θ)]
  have h1sp : 0 ≤ 1 - s ^ (p + 1) := by
    have : s ^ (p + 1) ≤ 1 := Real.rpow_le_one hs0 hs1 (by linarith)
    linarith
  have hRp : 0 < R ^ (p - 1) := Real.rpow_pos_of_pos hR _
  have hR_neg : R ^ (-(p - 1)) = (R ^ (p - 1))⁻¹ := Real.rpow_neg hR.le _
  have hD_pos : 0 < R ^ (-(p - 1)) * (1 - Real.cos θ ^ 2 * s ^ 2) +
      2 * Real.cos θ ^ (p + 1) / (lam * (p + 1)) * (1 - s ^ (p + 1)) := by
    have h2 : 0 ≤ 2 * Real.cos θ ^ (p + 1) / (lam * (p + 1)) * (1 - s ^ (p + 1)) := by positivity
    rw [hR_neg]
    linarith [mul_pos (inv_pos.mpr hRp) (lt_of_lt_of_le (sq_pos_of_pos hs_pos) h1s_ge)]
  have hfac : R ^ (p - 1) * (R ^ (-(p - 1)) * (1 - Real.cos θ ^ 2 * s ^ 2) +
        2 * Real.cos θ ^ (p + 1) / (lam * (p + 1)) * (1 - s ^ (p + 1))) =
      1 - Real.cos θ ^ 2 * s ^ 2 +
        2 * R ^ (p - 1) * Real.cos θ ^ (p + 1) / (lam * (p + 1)) * (1 - s ^ (p + 1)) := by
    rw [hR_neg, mul_add, ← mul_assoc, mul_inv_cancel₀ hRp.ne', one_mul]
    ring
  have hpow32 : (R ^ (p - 1)) ^ (3 / 2 : ℝ) = R ^ ((p - 1) / 2) * R ^ (p - 1) := by
    rw [← Real.rpow_mul hR.le, ← Real.rpow_add hR]; congr 1; ring
  have hnum_fac : R ^ (p - 1) *
        ((p - 1) * Real.cos θ ^ (p + 1) / (lam * (p + 1)) * (1 - s ^ (p + 1)) -
          R ^ (-(p - 1))) =
      (p - 1) * R ^ (p - 1) * Real.cos θ ^ (p + 1) / (lam * (p + 1)) * (1 - s ^ (p + 1)) - 1 := by
    rw [hR_neg, mul_sub, mul_inv_cancel₀ hRp.ne']; ring
  rw [← hfac, Real.mul_rpow hRp.le hD_pos.le, hpow32]
  calc R ^ ((p - 1) / 2) *
        (((p - 1) * R ^ (p - 1) * Real.cos θ ^ (p + 1) / (lam * (p + 1)) * (1 - s ^ (p + 1)) - 1) /
          (R ^ ((p - 1) / 2) * R ^ (p - 1) *
            (R ^ (-(p - 1)) * (1 - Real.cos θ ^ 2 * s ^ 2) +
              2 * Real.cos θ ^ (p + 1) / (lam * (p + 1)) * (1 - s ^ (p + 1))) ^ (3 / 2 : ℝ)))
      = (R ^ (p - 1) * ((p - 1) * Real.cos θ ^ (p + 1) / (lam * (p + 1)) * (1 - s ^ (p + 1)) -
            R ^ (-(p - 1)))) /
          (R ^ (p - 1) *
            (R ^ (-(p - 1)) * (1 - Real.cos θ ^ 2 * s ^ 2) +
              2 * Real.cos θ ^ (p + 1) / (lam * (p + 1)) * (1 - s ^ (p + 1))) ^ (3 / 2 : ℝ)) := by
          rw [hnum_fac]
          field_simp [(Real.rpow_pos_of_pos hR ((p - 1) / 2)).ne']
    _ = ((p - 1) * Real.cos θ ^ (p + 1) / (lam * (p + 1)) * (1 - s ^ (p + 1)) -
            R ^ (-(p - 1))) /
          (R ^ (-(p - 1)) * (1 - Real.cos θ ^ 2 * s ^ 2) +
            2 * Real.cos θ ^ (p + 1) / (lam * (p + 1)) * (1 - s ^ (p + 1))) ^ (3 / 2 : ℝ) := by
          field_simp [hRp.ne']

private noncomputable def rescaledDerivDenom (p K δ θ s : ℝ) : ℝ :=
  δ * (1 - Real.cos θ ^ 2 * s ^ 2) + K * (1 - s ^ (p + 1))

private lemma rescaledDerivDenom_pos {p K δ θ s : ℝ} (hp : 1 < p) (hK : 0 ≤ K) (hδ : 0 < δ)
    (hsθ : 0 < Real.sin θ) (hs : s ∈ Icc (0 : ℝ) 1) :
    0 < rescaledDerivDenom p K δ θ s := by
  have hsq : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
  have hcs : Real.cos θ ^ 2 * s ^ 2 ≤ Real.cos θ ^ 2 := mul_le_of_le_one_right (sq_nonneg _) hsq
  have h1 : Real.sin θ ^ 2 ≤ 1 - Real.cos θ ^ 2 * s ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq θ]
  have h2 : 0 ≤ 1 - s ^ (p + 1) := by
    have : s ^ (p + 1) ≤ 1 := Real.rpow_le_one hs.1 hs.2 (by linarith)
    linarith
  unfold rescaledDerivDenom
  nlinarith [sq_pos_of_pos hsθ]

private lemma continuousOn_rescaledDerivDenom {p K δ θ : ℝ} (hp : 1 < p) :
    ContinuousOn (rescaledDerivDenom p K δ θ) (Icc 0 1) := by
  have h_eq : rescaledDerivDenom p K δ θ = fun s ↦
      δ * (1 - Real.cos θ ^ 2 * s ^ 2) + K * (1 - s ^ (p + 1)) := rfl
  rw [h_eq]
  exact (continuousOn_const.mul (continuousOn_const.sub (continuousOn_const.mul
    (continuous_id.continuousOn.pow 2)))).add (continuousOn_const.mul
    (continuousOn_const.sub (continuous_id.continuousOn.rpow_const
      fun _ _ ↦ Or.inr (by linarith))))

private lemma intervalIntegrable_err_rescaledDerivDenom {p K δ θ : ℝ} (hp : 1 < p)
    (hK : 0 ≤ K) (hδ : 0 < δ) (hsθ : 0 < Real.sin θ) :
    IntervalIntegrable (fun s ↦ δ / rescaledDerivDenom p K δ θ s ^ (3 / 2 : ℝ)) volume 0 1 := by
  have hD_pos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < rescaledDerivDenom p K δ θ s :=
    fun s hs ↦ rescaledDerivDenom_pos hp hK hδ hsθ hs
  exact (ContinuousOn.div continuousOn_const
    ((continuousOn_rescaledDerivDenom hp).rpow_const fun s hs ↦ Or.inl (hD_pos s hs).ne')
    fun s hs ↦ (Real.rpow_pos_of_pos (hD_pos s hs) _).ne').intervalIntegrable_of_Icc zero_le_one

private lemma deriv_main_term_diff_bounds {p K₀ K δ θ : ℝ} (hp : 1 < p) (hK₀ : 0 < K₀)
    (hK_le : K₀ ≤ K) (hδ : 0 < δ) (hsθ : 0 < Real.sin θ) :
    0 ≤ (1 / Real.sqrt K * ∫ s in (0 : ℝ)..1, (1 - s ^ (p + 1)) ^ (-1 / 2 : ℝ)) -
        K * (∫ s in (0 : ℝ)..1, (1 - s ^ (p + 1)) / rescaledDerivDenom p K δ θ s ^ (3 / 2 : ℝ)) ∧
      (1 / Real.sqrt K * ∫ s in (0 : ℝ)..1, (1 - s ^ (p + 1)) ^ (-1 / 2 : ℝ)) -
          K * (∫ s in (0 : ℝ)..1,
            (1 - s ^ (p + 1)) / rescaledDerivDenom p K δ θ s ^ (3 / 2 : ℝ)) ≤
        (∫ s in (0 : ℝ)..1,
          (1 / Real.sqrt (K₀ * (1 - s ^ (p + 1))) - 1 / Real.sqrt (K₀ * (1 - s ^ (p + 1)) + δ))) +
          ∫ s in (0 : ℝ)..1, δ / rescaledDerivDenom p K δ θ s ^ (3 / 2 : ℝ) := by
  have hK_pos : 0 < K := lt_of_lt_of_le hK₀ hK_le
  have hD_pos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < rescaledDerivDenom p K δ θ s :=
    fun s hs ↦ rescaledDerivDenom_pos hp hK_pos.le hδ hsθ hs
  have hD_cont : ContinuousOn (rescaledDerivDenom p K δ θ) (Icc 0 1) :=
    continuousOn_rescaledDerivDenom hp
  have h_int_main : IntervalIntegrable
      (fun s ↦ (1 - s ^ (p + 1)) / rescaledDerivDenom p K δ θ s ^ (3 / 2 : ℝ)) volume 0 1 :=
    (ContinuousOn.div (continuousOn_const.sub (continuous_id.continuousOn.rpow_const
      fun _ _ ↦ Or.inr (by linarith)))
      (hD_cont.rpow_const fun s hs ↦ Or.inl (hD_pos s hs).ne')
      fun s hs ↦ (Real.rpow_pos_of_pos (hD_pos s hs) _).ne').intervalIntegrable_of_Icc zero_le_one
  have h_int_err := intervalIntegrable_err_rescaledDerivDenom hp hK_pos.le hδ hsθ
  have h_eps_int : IntervalIntegrable (fun s ↦
      (δ * (1 - Real.cos θ ^ 2 * s ^ 2)) / rescaledDerivDenom p K δ θ s ^ (3 / 2 : ℝ))
      volume 0 1 :=
    (ContinuousOn.div (continuousOn_const.mul (continuousOn_const.sub
      (continuousOn_const.mul (continuous_id.continuousOn.pow 2))))
      (hD_cont.rpow_const fun s hs ↦ Or.inl (hD_pos s hs).ne')
      fun s hs ↦ (Real.rpow_pos_of_pos (hD_pos s hs) _).ne').intervalIntegrable_of_Icc zero_le_one
  have h_int_A := intervalIntegrable_inv_sqrt_const_mul hK_pos (by linarith : -1 < p)
  have h_int_A_add : IntervalIntegrable
      (fun s ↦ 1 / Real.sqrt (rescaledDerivDenom p K δ θ s)) volume 0 1 :=
    (ContinuousOn.div continuousOn_const hD_cont.sqrt
      fun s hs ↦ (Real.sqrt_pos.mpr (hD_pos s hs)).ne').intervalIntegrable_of_Icc zero_le_one
  have hA_eq : (1 / Real.sqrt K * ∫ s in (0 : ℝ)..1, (1 - s ^ (p + 1)) ^ (-1 / 2 : ℝ)) =
      ∫ s in (0 : ℝ)..1, 1 / Real.sqrt (K * (1 - s ^ (p + 1))) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
    rw [uIoc_of_le zero_le_one] at hs
    have hsp : 0 ≤ 1 - s ^ (p + 1) := by
      have : s ^ (p + 1) ≤ 1 := Real.rpow_le_one hs.1.le hs.2 (by linarith)
      linarith
    exact (rpow_neg_half_mul_inv_sqrt hK_pos hsp).symm
  have h_D_split : (∫ s in (0 : ℝ)..1, 1 / Real.sqrt (rescaledDerivDenom p K δ θ s)) =
      K * (∫ s in (0 : ℝ)..1, (1 - s ^ (p + 1)) / rescaledDerivDenom p K δ θ s ^ (3 / 2 : ℝ)) +
        ∫ s in (0 : ℝ)..1,
          (δ * (1 - Real.cos θ ^ 2 * s ^ 2)) / rescaledDerivDenom p K δ θ s ^ (3 / 2 : ℝ) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      (h_int_main.const_mul _) h_eps_int]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
    rw [uIoc_of_le zero_le_one] at hs
    have hDs : 0 < rescaledDerivDenom p K δ θ s := hD_pos s ⟨hs.1.le, hs.2⟩
    have h32 : rescaledDerivDenom p K δ θ s ^ (3 / 2 : ℝ) =
        rescaledDerivDenom p K δ θ s * Real.sqrt (rescaledDerivDenom p K δ θ s) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hDs, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    rw [h32]
    have hsum : K * (1 - s ^ (p + 1)) + δ * (1 - Real.cos θ ^ 2 * s ^ 2) =
        rescaledDerivDenom p K δ θ s := by
      rw [rescaledDerivDenom]; ring
    calc 1 / Real.sqrt (rescaledDerivDenom p K δ θ s)
        = rescaledDerivDenom p K δ θ s /
            (rescaledDerivDenom p K δ θ s * Real.sqrt (rescaledDerivDenom p K δ θ s)) := by
          field_simp [hDs.ne', (Real.sqrt_pos.mpr hDs).ne']
      _ = (K * (1 - s ^ (p + 1)) + δ * (1 - Real.cos θ ^ 2 * s ^ 2)) /
            (rescaledDerivDenom p K δ θ s * Real.sqrt (rescaledDerivDenom p K δ θ s)) := by
          rw [hsum]
      _ = K * ((1 - s ^ (p + 1)) /
            (rescaledDerivDenom p K δ θ s * Real.sqrt (rescaledDerivDenom p K δ θ s))) +
            δ * (1 - Real.cos θ ^ 2 * s ^ 2) /
              (rescaledDerivDenom p K δ θ s * Real.sqrt (rescaledDerivDenom p K δ θ s)) := by
          ring
  have hsub := intervalIntegral.integral_sub h_int_A h_int_A_add
  have h_eq : (1 / Real.sqrt K * ∫ s in (0 : ℝ)..1, (1 - s ^ (p + 1)) ^ (-1 / 2 : ℝ)) -
        K * (∫ s in (0 : ℝ)..1, (1 - s ^ (p + 1)) / rescaledDerivDenom p K δ θ s ^ (3 / 2 : ℝ)) =
      (∫ s in (0 : ℝ)..1,
        (1 / Real.sqrt (K * (1 - s ^ (p + 1))) - 1 / Real.sqrt (rescaledDerivDenom p K δ θ s))) +
        ∫ s in (0 : ℝ)..1,
          (δ * (1 - Real.cos θ ^ 2 * s ^ 2)) / rescaledDerivDenom p K δ θ s ^ (3 / 2 : ℝ) := by
    linarith [hA_eq, h_D_split, hsub]
  rw [h_eq]
  refine ⟨?_, ?_⟩
  · refine add_nonneg ?_ ?_
    · rw [intervalIntegral.integral_of_le zero_le_one, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      refine setIntegral_nonneg measurableSet_Ioo fun s hs ↦ ?_
      have hsp : 0 < 1 - s ^ (p + 1) := by
        have h := Real.rpow_lt_rpow hs.1.le hs.2 (by linarith : 0 < p + 1)
        rw [Real.one_rpow] at h; linarith
      have h1s : 0 ≤ 1 - Real.cos θ ^ 2 * s ^ 2 := by
        have hsq : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
        have hcs : Real.cos θ ^ 2 * s ^ 2 ≤ Real.cos θ ^ 2 :=
          mul_le_of_le_one_right (sq_nonneg _) hsq
        linarith [Real.cos_sq_le_one θ]
      have hD_ge : K * (1 - s ^ (p + 1)) ≤ rescaledDerivDenom p K δ θ s := by
        rw [rescaledDerivDenom]; linarith [mul_nonneg hδ.le h1s]
      exact sub_nonneg.mpr (one_div_le_one_div_of_le (Real.sqrt_pos.mpr (mul_pos hK_pos hsp))
        (Real.sqrt_le_sqrt hD_ge))
    · refine intervalIntegral.integral_nonneg zero_le_one fun s hs ↦ ?_
      have h1s : 0 ≤ 1 - Real.cos θ ^ 2 * s ^ 2 := by
        have hsq : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
        have hcs : Real.cos θ ^ 2 * s ^ 2 ≤ Real.cos θ ^ 2 :=
          mul_le_of_le_one_right (sq_nonneg _) hsq
        linarith [Real.cos_sq_le_one θ]
      exact div_nonneg (mul_nonneg hδ.le h1s) (Real.rpow_nonneg (hD_pos s hs).le _)
  · refine add_le_add ?_ ?_
    · have h_int_tail1 : IntervalIntegrable (fun s ↦
          1 / Real.sqrt (K₀ * (1 - s ^ (p + 1))) -
            1 / Real.sqrt (K₀ * (1 - s ^ (p + 1)) + δ)) volume 0 1 := by
        refine (intervalIntegrable_inv_sqrt_const_mul hK₀ (by linarith : -1 < p)).sub ?_
        refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
        refine ContinuousOn.div continuousOn_const ?_ fun s hs ↦ ?_
        · exact ((continuousOn_const.mul (continuousOn_const.sub
            (continuous_id.continuousOn.rpow_const fun _ _ ↦ Or.inr (by linarith)))).add
            continuousOn_const).sqrt
        · have : s ^ (p + 1) ≤ 1 := Real.rpow_le_one hs.1 hs.2 (by linarith)
          exact (Real.sqrt_pos.mpr (by nlinarith)).ne'
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
        ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      refine setIntegral_mono_on
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp (h_int_A.sub h_int_A_add))
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp h_int_tail1)
        measurableSet_Ioo fun s hs ↦ ?_
      have hsp : 0 < 1 - s ^ (p + 1) := by
        have h := Real.rpow_lt_rpow hs.1.le hs.2 (by linarith : 0 < p + 1)
        rw [Real.one_rpow] at h; linarith
      have h1s : 0 ≤ 1 - Real.cos θ ^ 2 * s ^ 2 := by
        have hsq : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
        have hcs : Real.cos θ ^ 2 * s ^ 2 ≤ Real.cos θ ^ 2 :=
          mul_le_of_le_one_right (sq_nonneg _) hsq
        linarith [Real.cos_sq_le_one θ]
      have h1s_le : 1 - Real.cos θ ^ 2 * s ^ 2 ≤ 1 := by nlinarith [sq_nonneg (Real.cos θ * s)]
      have hD_eq : rescaledDerivDenom p K δ θ s =
          K * (1 - s ^ (p + 1)) + δ * (1 - Real.cos θ ^ 2 * s ^ 2) := by
        rw [rescaledDerivDenom]; ring
      rw [hD_eq]
      exact (inv_sqrt_sub_inv_sqrt_add_mono_eps (mul_pos hK_pos hsp) (mul_nonneg hδ.le h1s)
        (mul_le_of_le_one_right hδ.le h1s_le)).trans
        (inv_sqrt_sub_inv_sqrt_add_antitone (ε := δ) (mul_pos hK₀ hsp)
          (mul_le_mul_of_nonneg_right hK_le hsp.le) hδ.le)
    · refine intervalIntegral.integral_mono_on zero_le_one h_eps_int h_int_err fun s hs ↦ ?_
      have h1s_le : 1 - Real.cos θ ^ 2 * s ^ 2 ≤ 1 := by nlinarith [sq_nonneg (Real.cos θ * s)]
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hδ.le h1s_le)
        (Real.rpow_nonneg (hD_pos s hs).le _)

private lemma rescaledTimeDerivLimit_eq_div_sqrt {p lam θ : ℝ} (hp : 1 < p) (hlam : 0 < lam)
    (hcθ : 0 < Real.cos θ) :
    let K : ℝ := 2 * Real.cos θ ^ (p + 1) / (lam * (p + 1))
    rescaledTimeDerivLimit p lam θ =
      (p - 1) * Real.sin θ / Real.sqrt K *
        ∫ s in (0 : ℝ)..1, (1 - s ^ (p + 1)) ^ (-1 / 2 : ℝ) := by
  intro K
  rw [rescaledTimeDerivLimit_def, integral_one_sub_rpow_inv_sqrt (by linarith : -1 < p)]
  have hsqrt_K : Real.sqrt K =
      Real.sqrt 2 * Real.cos θ ^ ((p + 1) / 2) / Real.sqrt (lam * (p + 1)) := by
    dsimp [K]
    have hcpow : Real.sqrt (Real.cos θ ^ (p + 1)) = Real.cos θ ^ ((p + 1) / 2) := by
      rw [Real.sqrt_eq_rpow (Real.cos θ ^ (p + 1)), ← Real.rpow_mul hcθ.le]
      congr 1; ring
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul two_pos.le, hcpow]
  have hsqrt_half : Real.sqrt (lam * (p + 1) / 2) =
      Real.sqrt (lam * (p + 1)) / Real.sqrt 2 :=
    Real.sqrt_div (by positivity) 2
  have hcos_neg : Real.cos θ ^ (-(p + 1) / 2) = (Real.cos θ ^ ((p + 1) / 2))⁻¹ := by
    rw [← Real.rpow_neg hcθ.le]; congr 1; ring
  rw [hsqrt_K, hsqrt_half, hcos_neg]
  field_simp [(Real.sqrt_pos.mpr two_pos).ne',
    (Real.sqrt_pos.mpr (by positivity : 0 < lam * (p + 1))).ne',
    (Real.rpow_pos_of_pos hcθ _).ne']

private lemma deriv_err_integral_bounds {p a K₀ K δ θ : ℝ} (hp : 1 < p) (hK₀ : 0 < K₀)
    (hK_le : K₀ ≤ K) (hδ : 0 < δ) (hsa : 0 < Real.sin a) (hsθ : 0 < Real.sin θ)
    (hs_le : Real.sin a ≤ Real.sin θ) :
    0 ≤ (∫ s in (0 : ℝ)..1, δ / rescaledDerivDenom p K δ θ s ^ (3 / 2 : ℝ)) ∧
      (∫ s in (0 : ℝ)..1, δ / rescaledDerivDenom p K δ θ s ^ (3 / 2 : ℝ)) ≤
        2 * Real.sqrt δ / (K₀ * Real.sin a) := by
  have hK_pos : 0 < K := lt_of_lt_of_le hK₀ hK_le
  have hD_pos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < rescaledDerivDenom p K δ θ s :=
    fun s hs ↦ rescaledDerivDenom_pos hp hK_pos.le hδ hsθ hs
  have h_int_err := intervalIntegrable_err_rescaledDerivDenom hp hK_pos.le hδ hsθ
  refine ⟨intervalIntegral.integral_nonneg zero_le_one fun s hs ↦
    div_nonneg hδ.le (Real.rpow_nonneg (hD_pos s hs).le _), ?_⟩
  have h_lin_int : IntervalIntegrable
      (fun s ↦ δ / (δ * Real.sin a ^ 2 + K₀ * (1 - s)) ^ (3 / 2 : ℝ)) volume 0 1 := by
    have hcont : ContinuousOn
        (fun s ↦ δ / (δ * Real.sin a ^ 2 + K₀ * (1 - s)) ^ (3 / 2 : ℝ)) (Icc 0 1) := by
      refine ContinuousOn.div continuousOn_const ?_ fun s hs ↦ ?_
      · exact (continuousOn_const.add (continuousOn_const.mul
          (continuousOn_const.sub continuousOn_id))).rpow_const fun s hs ↦
          Or.inl (by nlinarith [hs.1, hs.2, sq_pos_of_pos hsa] :
            δ * Real.sin a ^ 2 + K₀ * (1 - s) ≠ 0)
      · exact (Real.rpow_pos_of_pos (by nlinarith [hs.1, hs.2, sq_pos_of_pos hsa]) _).ne'
    exact hcont.intervalIntegrable_of_Icc zero_le_one
  have h_mono : (∫ s in (0 : ℝ)..1, δ / rescaledDerivDenom p K δ θ s ^ (3 / 2 : ℝ)) ≤
      ∫ s in (0 : ℝ)..1, δ / (δ * Real.sin a ^ 2 + K₀ * (1 - s)) ^ (3 / 2 : ℝ) := by
    refine intervalIntegral.integral_mono_on zero_le_one h_int_err h_lin_int fun s hs ↦ ?_
    have h1 : Real.sin a ^ 2 ≤ 1 - Real.cos θ ^ 2 * s ^ 2 := by
      have hsq : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
      have hsin_sq : Real.sin a ^ 2 ≤ Real.sin θ ^ 2 := pow_le_pow_left₀ hsa.le hs_le 2
      have hcs : Real.cos θ ^ 2 * s ^ 2 ≤ Real.cos θ ^ 2 :=
        mul_le_of_le_one_right (sq_nonneg _) hsq
      linarith [Real.sin_sq_add_cos_sq θ]
    have h2 : 1 - s ≤ 1 - s ^ (p + 1) := by
      have : s ^ (p + 1) ≤ s := by
        by_cases hs0 : s = 0
        · subst hs0; simp [Real.zero_rpow (by linarith : p + 1 ≠ 0)]
        · have hr := Real.rpow_le_rpow_of_exponent_ge
            (lt_of_le_of_ne hs.1 (Ne.symm hs0)) hs.2 (by linarith : 1 ≤ p + 1)
          rwa [Real.rpow_one] at hr
      linarith
    have hden_ge : δ * Real.sin a ^ 2 + K₀ * (1 - s) ≤ rescaledDerivDenom p K δ θ s := by
      rw [rescaledDerivDenom]
      nlinarith [mul_le_mul_of_nonneg_left h1 hδ.le,
        mul_le_mul hK_le h2 (sub_nonneg.mpr hs.2) hK_pos.le]
    exact div_le_div_of_nonneg_left hδ.le
      (Real.rpow_pos_of_pos (by nlinarith [hs.1, hs.2, sq_pos_of_pos hsa]) _)
      (Real.rpow_le_rpow (by nlinarith [hs.1, hs.2, sq_pos_of_pos hsa]) hden_ge (by norm_num))
  refine h_mono.trans ?_
  have h_lin_bd := integral_delta_div_linear_denom_le hδ (sq_pos_of_pos hsa) hK₀
  rwa [Real.sqrt_sq hsa.le] at h_lin_bd

private lemma deriv_rescaledTimeMap_split {p lam R θ : ℝ} (hp : 1 < p) (hlam : 0 < lam)
    (hR : 0 < R) (hθ : θ ∈ Ioo 0 (Real.pi / 2)) :
    let K : ℝ := 2 * Real.cos θ ^ (p + 1) / (lam * (p + 1))
    let δ : ℝ := R ^ (-(p - 1))
    R ^ ((p - 1) / 2) * deriv (rescaledTimeMap p lam R) θ =
      (p - 1) * Real.sin θ * K * (∫ s in (0 : ℝ)..1,
        (1 - s ^ (p + 1)) / rescaledDerivDenom p K δ θ s ^ (3 / 2 : ℝ)) -
        2 * Real.sin θ * (∫ s in (0 : ℝ)..1, δ / rescaledDerivDenom p K δ θ s ^ (3 / 2 : ℝ)) := by
  intro K δ
  have hsθ : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (hθ.2.trans (by linarith [Real.pi_pos]))
  have hcθ : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
  have hK_pos : 0 < K := by positivity
  have hδ : 0 < δ := Real.rpow_pos_of_pos hR _
  have hD_pos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < rescaledDerivDenom p K δ θ s :=
    fun s hs ↦ rescaledDerivDenom_pos hp hK_pos.le hδ hsθ hs
  have hD_cont : ContinuousOn (rescaledDerivDenom p K δ θ) (Icc 0 1) :=
    continuousOn_rescaledDerivDenom hp
  have h_int_main : IntervalIntegrable
      (fun s ↦ (1 - s ^ (p + 1)) / rescaledDerivDenom p K δ θ s ^ (3 / 2 : ℝ)) volume 0 1 :=
    (ContinuousOn.div (continuousOn_const.sub (continuous_id.continuousOn.rpow_const
      fun _ _ ↦ Or.inr (by linarith)))
      (hD_cont.rpow_const fun s hs ↦ Or.inl (hD_pos s hs).ne')
      fun s hs ↦ (Real.rpow_pos_of_pos (hD_pos s hs) _).ne').intervalIntegrable_of_Icc zero_le_one
  have h_int_err := intervalIntegrable_err_rescaledDerivDenom hp hK_pos.le hδ hsθ
  have h_split : (∫ s in (0 : ℝ)..1,
      ((p - 1) * Real.cos θ ^ (p + 1) / (lam * (p + 1)) * (1 - s ^ (p + 1)) - δ) /
        rescaledDerivDenom p K δ θ s ^ (3 / 2 : ℝ)) =
      ((p - 1) * K / 2) * (∫ s in (0 : ℝ)..1,
        (1 - s ^ (p + 1)) / rescaledDerivDenom p K δ θ s ^ (3 / 2 : ℝ)) -
        (∫ s in (0 : ℝ)..1, δ / rescaledDerivDenom p K δ θ s ^ (3 / 2 : ℝ)) := by
    have hcongr : (∫ s in (0 : ℝ)..1,
        ((p - 1) * Real.cos θ ^ (p + 1) / (lam * (p + 1)) * (1 - s ^ (p + 1)) - δ) /
          rescaledDerivDenom p K δ θ s ^ (3 / 2 : ℝ)) =
        ∫ s in (0 : ℝ)..1,
          (((p - 1) * K / 2) *
              ((1 - s ^ (p + 1)) / rescaledDerivDenom p K δ θ s ^ (3 / 2 : ℝ)) -
            δ / rescaledDerivDenom p K δ θ s ^ (3 / 2 : ℝ)) := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s _ ↦ ?_)
      dsimp [K]; ring
    rw [hcongr, intervalIntegral.integral_sub (h_int_main.const_mul _) h_int_err,
      intervalIntegral.integral_const_mul]
  rw [rpow_mul_deriv_rescaledTimeMap_eq hp hlam hR hθ]
  have h_congr_D : (∫ s in (0 : ℝ)..1,
      ((p - 1) * Real.cos θ ^ (p + 1) / (lam * (p + 1)) * (1 - s ^ (p + 1)) - R ^ (-(p - 1))) /
        (R ^ (-(p - 1)) * (1 - Real.cos θ ^ 2 * s ^ 2) +
          2 * Real.cos θ ^ (p + 1) / (lam * (p + 1)) * (1 - s ^ (p + 1))) ^ (3 / 2 : ℝ)) =
      ∫ s in (0 : ℝ)..1,
        ((p - 1) * Real.cos θ ^ (p + 1) / (lam * (p + 1)) * (1 - s ^ (p + 1)) - δ) /
          rescaledDerivDenom p K δ θ s ^ (3 / 2 : ℝ) := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s _ ↦ ?_)
    rw [rescaledDerivDenom]
  rw [h_congr_D, h_split]
  ring

private lemma deriv_rescaledTimeMap_sub_limit_abs_le {p lam K₀ R θ a : ℝ} (hp : 1 < p)
    (hlam : 0 < lam) (hR : 0 < R) (hK₀ : 0 < K₀) (hθ : θ ∈ Ioo 0 (Real.pi / 2))
    (hsa : 0 < Real.sin a) (hs_le : Real.sin a ≤ Real.sin θ)
    (hK_le : K₀ ≤ 2 * Real.cos θ ^ (p + 1) / (lam * (p + 1))) :
    |rescaledTimeDerivLimit p lam θ - R ^ ((p - 1) / 2) * deriv (rescaledTimeMap p lam R) θ| ≤
      ((p - 1) + 2) * ((∫ s in (0 : ℝ)..1,
        (1 / Real.sqrt (K₀ * (1 - s ^ (p + 1))) -
          1 / Real.sqrt (K₀ * (1 - s ^ (p + 1)) + R ^ (-(p - 1))))) +
        2 * Real.sqrt (R ^ (-(p - 1))) / (K₀ * Real.sin a)) := by
  have hcθ : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
  have hsθ : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (hθ.2.trans (by linarith [Real.pi_pos]))
  set K : ℝ := 2 * Real.cos θ ^ (p + 1) / (lam * (p + 1))
  set δ : ℝ := R ^ (-(p - 1))
  set tail1 : ℝ := ∫ s in (0 : ℝ)..1,
    (1 / Real.sqrt (K₀ * (1 - s ^ (p + 1))) -
      1 / Real.sqrt (K₀ * (1 - s ^ (p + 1)) + δ))
  set tail2 : ℝ := 2 * Real.sqrt δ / (K₀ * Real.sin a)
  have hδ : 0 < δ := Real.rpow_pos_of_pos hR _
  have h_lim_eq := rescaledTimeDerivLimit_eq_div_sqrt hp hlam hcθ
  have h_deriv_eq := deriv_rescaledTimeMap_split hp hlam hR hθ
  obtain ⟨h_err_nn, h_err_le⟩ := deriv_err_integral_bounds hp hK₀ hK_le hδ hsa hsθ hs_le
  obtain ⟨h_diff_nonneg, h_diff_le_tail⟩ := deriv_main_term_diff_bounds hp hK₀ hK_le hδ hsθ
  have h_diff_le_tails :
      (1 / Real.sqrt K * ∫ s in (0 : ℝ)..1, (1 - s ^ (p + 1)) ^ (-1 / 2 : ℝ)) -
        K * (∫ s in (0 : ℝ)..1,
          (1 - s ^ (p + 1)) / rescaledDerivDenom p K δ θ s ^ (3 / 2 : ℝ)) ≤
      tail1 + tail2 :=
    h_diff_le_tail.trans (add_le_add le_rfl h_err_le)
  have htail1_nn : 0 ≤ tail1 := by
    dsimp [tail1]
    rw [intervalIntegral.integral_of_le zero_le_one, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_nonneg measurableSet_Ioo fun s hs ↦ ?_
    have hsp : 0 < 1 - s ^ (p + 1) := by
      have h := Real.rpow_lt_rpow hs.1.le hs.2 (by linarith : 0 < p + 1)
      rw [Real.one_rpow] at h; linarith
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (Real.sqrt_pos.mpr (mul_pos hK₀ hsp))
      (Real.sqrt_le_sqrt (by linarith)))
  rw [h_lim_eq, h_deriv_eq]
  have h_alg : (p - 1) * Real.sin θ / Real.sqrt K *
        (∫ s in (0 : ℝ)..1, (1 - s ^ (p + 1)) ^ (-1 / 2 : ℝ)) -
      ((p - 1) * Real.sin θ * K * (∫ s in (0 : ℝ)..1,
          (1 - s ^ (p + 1)) / rescaledDerivDenom p K δ θ s ^ (3 / 2 : ℝ)) -
        2 * Real.sin θ * (∫ s in (0 : ℝ)..1,
          δ / rescaledDerivDenom p K δ θ s ^ (3 / 2 : ℝ))) =
      (p - 1) * Real.sin θ *
        ((1 / Real.sqrt K * ∫ s in (0 : ℝ)..1, (1 - s ^ (p + 1)) ^ (-1 / 2 : ℝ)) -
          K * (∫ s in (0 : ℝ)..1,
            (1 - s ^ (p + 1)) / rescaledDerivDenom p K δ θ s ^ (3 / 2 : ℝ))) +
      2 * Real.sin θ * (∫ s in (0 : ℝ)..1,
        δ / rescaledDerivDenom p K δ θ s ^ (3 / 2 : ℝ)) := by
    ring
  rw [h_alg]
  set T1 := (1 / Real.sqrt K * ∫ s in (0 : ℝ)..1, (1 - s ^ (p + 1)) ^ (-1 / 2 : ℝ)) -
    K * (∫ s in (0 : ℝ)..1, (1 - s ^ (p + 1)) / rescaledDerivDenom p K δ θ s ^ (3 / 2 : ℝ))
  set T2 := ∫ s in (0 : ℝ)..1, δ / rescaledDerivDenom p K δ θ s ^ (3 / 2 : ℝ)
  have hs1 : Real.sin θ ≤ 1 := Real.sin_le_one θ
  have h1_abs : |(p - 1) * Real.sin θ * T1| ≤ (p - 1) * (tail1 + tail2) := by
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by linarith) hsθ.le) h_diff_nonneg)]
    have hmul : (p - 1) * Real.sin θ ≤ p - 1 := by
      have : (p - 1) * Real.sin θ ≤ (p - 1) * 1 :=
        mul_le_mul_of_nonneg_left hs1 (by linarith)
      linarith
    calc (p - 1) * Real.sin θ * T1 ≤ (p - 1) * T1 :=
          mul_le_mul_of_nonneg_right hmul h_diff_nonneg
      _ ≤ (p - 1) * (tail1 + tail2) := mul_le_mul_of_nonneg_left h_diff_le_tails (by linarith)
  have h2_abs : |2 * Real.sin θ * T2| ≤ 2 * (tail1 + tail2) := by
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg two_pos.le hsθ.le) h_err_nn)]
    have hmul : 2 * Real.sin θ * T2 ≤ 2 * T2 := by
      have : 2 * Real.sin θ ≤ 2 := by linarith
      exact mul_le_mul_of_nonneg_right this h_err_nn
    linarith [mul_le_mul_of_nonneg_left (show T2 ≤ tail1 + tail2 by linarith) two_pos.le]
  exact (abs_add_le _ _).trans ((add_le_add h1_abs h2_abs).trans_eq (by ring))

/-- Uniform convergence of `R ^ ((p - 1) / 2) * deriv (rescaledTimeMap p lam R) θ` to
`rescaledTimeDerivLimit p lam θ` as `R → ∞` on any compact subinterval `[a, b] ⊂ (0, π / 2)`. -/
theorem tendstoUniformlyOn_rpow_mul_deriv_rescaledTimeMap {p lam a b : ℝ} (hp : 1 < p)
    (hlam : 0 < lam) (ha : 0 < a) (hb : b < Real.pi / 2) :
    TendstoUniformlyOn (fun R θ ↦ R ^ ((p - 1) / 2) * deriv (rescaledTimeMap p lam R) θ)
      (rescaledTimeDerivLimit p lam) atTop (Icc a b) := by
  by_cases hab : a ≤ b
  · have hcb : 0 < Real.cos b :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, ha, hab], hb⟩
    have hsa : 0 < Real.sin a :=
      Real.sin_pos_of_pos_of_lt_pi ha (by linarith [hab, hb, Real.pi_pos])
    let K₀ : ℝ := 2 * Real.cos b ^ (p + 1) / (lam * (p + 1))
    have hK₀ : 0 < K₀ := by positivity
    let tail1 : ℝ → ℝ := fun R ↦ ∫ s in (0 : ℝ)..1,
      (1 / Real.sqrt (K₀ * (1 - s ^ (p + 1))) -
        1 / Real.sqrt (K₀ * (1 - s ^ (p + 1)) + R ^ (-(p - 1))))
    let tail2 : ℝ → ℝ := fun R ↦ 2 * Real.sqrt (R ^ (-(p - 1))) / (K₀ * Real.sin a)
    let boundR : ℝ → ℝ := fun R ↦ ((p - 1) + 2) * (tail1 R + tail2 R)
    have htail1_lim : Tendsto tail1 atTop (𝓝 0) := by
      have hRneg : Tendsto (fun R : ℝ ↦ R ^ (-(p - 1))) atTop (𝓝[>] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨tendsto_rpow_neg_atTop (by linarith : 0 < p - 1),
          eventually_atTop.mpr ⟨1, fun R hR ↦ Real.rpow_pos_of_pos (by linarith) _⟩⟩
      exact (tendsto_integral_inv_sqrt_tail hK₀ hp).comp hRneg
    have htail2_lim : Tendsto tail2 atTop (𝓝 0) := by
      have hsqrt_lim : Tendsto (fun R : ℝ ↦ Real.sqrt (R ^ (-(p - 1)))) atTop (𝓝 0) := by
        simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < p - 1)).sqrt
      simpa [tail2] using (hsqrt_lim.const_mul 2).div_const (K₀ * Real.sin a)
    have hbound_lim : Tendsto boundR atTop (𝓝 0) := by
      simpa [boundR] using (htail1_lim.add htail2_lim).const_mul ((p - 1) + 2)
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hbound_lim.eventually (Metric.ball_mem_nhds 0 hε), eventually_gt_atTop 0]
      with R hR_bd hR θ hθ
    have hθ_ioo : θ ∈ Ioo 0 (Real.pi / 2) := ⟨ha.trans_le hθ.1, hθ.2.trans_lt hb⟩
    have hc_le : Real.cos b ≤ Real.cos θ :=
      Real.strictAntiOn_cos.antitoneOn ⟨by linarith [ha, hθ.1], by linarith [Real.pi_pos, hb, hθ.2]⟩
        ⟨by linarith [ha, hab], by linarith [Real.pi_pos, hb]⟩ hθ.2
    have hs_le : Real.sin a ≤ Real.sin θ :=
      Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith [hab, hb]⟩
        ⟨by linarith [Real.pi_pos, ha, hθ.1], (hθ.2.trans_lt hb).le⟩ hθ.1
    have hK_le : K₀ ≤ 2 * Real.cos θ ^ (p + 1) / (lam * (p + 1)) := by
      dsimp [K₀]; gcongr
    have h_abs_diff :=
      deriv_rescaledTimeMap_sub_limit_abs_le hp hlam hR hK₀ hθ_ioo hsa hs_le hK_le
    have hbd_lt : boundR R < ε := by
      rw [dist_zero_right, Real.norm_eq_abs] at hR_bd
      exact (le_abs_self _).trans_lt hR_bd
    rw [dist_eq_norm, Real.norm_eq_abs]
    exact h_abs_diff.trans_lt hbd_lt
  · rw [Icc_eq_empty hab]
    exact tendstoUniformlyOn_empty

/-! ### 4. Threshold Monotonicity, Maximizer, Minimizer, and Errata Refutations -/

/-- For any `1 < p`, `0 < lam`, and `0 < a < b < π / 2`, there exists a threshold `R* > 0`
such that for all `R > R*`:
(a) `θ ↦ rescaledTimeMap p lam R θ` is strictly increasing on `[a, b]`;
(b) `θ ↦ rescaledTimeMap p lam R θ` attains a global maximum on `[0, π / 2]` at some
`θStar ∈ (b, π / 2)`;
(c) `θ ↦ rescaledTimeMap p lam R θ` attains its minimum on `[0, a]` at some `θStarMin ∈ [0, a]`
with `0 < rescaledTimeMap p lam R θStarMin` and `rescaledTimeMap p lam R (π / 2) = 0`. -/
theorem exists_threshold_rescaledTimeMap {p lam a b : ℝ} (hp : 1 < p) (hlam : 0 < lam)
    (ha : 0 < a) (hab : a < b) (hb : b < Real.pi / 2) :
    ∃ RStar > 0, ∀ R > RStar,
      StrictMonoOn (rescaledTimeMap p lam R) (Icc a b) ∧
      (∃ θStar ∈ Ioo b (Real.pi / 2),
        IsMaxOn (rescaledTimeMap p lam R) (Icc 0 (Real.pi / 2)) θStar) ∧
      (∃ θStarMin ∈ Icc 0 a,
        IsMinOn (rescaledTimeMap p lam R) (Icc 0 a) θStarMin ∧
        0 < rescaledTimeMap p lam R θStarMin) ∧
      rescaledTimeMap p lam R (Real.pi / 2) = 0 := by
  let c : ℝ := (b + Real.pi / 2) / 2
  have hbc : b < c := by dsimp [c]; linarith
  have hc_pi : c < Real.pi / 2 := by dsimp [c]; linarith
  have hac : a < c := hab.trans hbc
  have h_unif_deriv := tendstoUniformlyOn_rpow_mul_deriv_rescaledTimeMap hp hlam ha hc_pi
  have hL_cont : ContinuousOn (rescaledTimeDerivLimit p lam) (Icc a c) := by
    rw [show rescaledTimeDerivLimit p lam = fun θ ↦
        (p - 1) * Real.sin θ * Real.sqrt (lam * (p + 1) / 2) * Real.cos θ ^ (-(p + 1) / 2) *
          (beta (p + 1)⁻¹ (1 / 2) / (p + 1)) from funext (rescaledTimeDerivLimit_def p lam)]
    refine (((continuousOn_const.mul Real.continuous_sin.continuousOn).mul
      continuousOn_const).mul ?_).mul continuousOn_const
    refine ContinuousOn.rpow_const Real.continuous_cos.continuousOn fun θ hθ ↦ Or.inl ?_
    exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, ha, hθ.1], hθ.2.trans_lt hc_pi⟩).ne'
  obtain ⟨θ₀, hθ₀_mem, hθ₀_min⟩ := isCompact_Icc.exists_isMinOn ⟨a, le_rfl, hac.le⟩ hL_cont
  let m₀ : ℝ := rescaledTimeDerivLimit p lam θ₀
  have hm₀_pos : 0 < m₀ :=
    rescaledTimeDerivLimit_pos hp hlam ⟨ha.trans_le hθ₀_mem.1, hθ₀_mem.2.trans_lt hc_pi⟩
  rw [Metric.tendstoUniformlyOn_iff] at h_unif_deriv
  have h_ev_deriv := h_unif_deriv (m₀ / 2) (by positivity)
  have hb_ioo : b ∈ Ioo 0 (Real.pi / 2) := ⟨ha.trans hab, hb⟩
  have hc_ioo : c ∈ Ioo 0 (Real.pi / 2) := ⟨ha.trans hac, hc_pi⟩
  have hLb_lt_Lc : rescaledTimeLimit p lam b < rescaledTimeLimit p lam c := by
    rw [rescaledTimeLimit_def, rescaledTimeLimit_def]
    have hcb : 0 < Real.cos b := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hb_ioo.1], hb⟩
    have hcc : 0 < Real.cos c :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hc_ioo.1], hc_pi⟩
    have hcos_lt : Real.cos c < Real.cos b :=
      Real.strictAntiOn_cos ⟨hb_ioo.1.le, by linarith [Real.pi_pos, hb]⟩
        ⟨hc_ioo.1.le, by linarith [Real.pi_pos, hc_pi]⟩ hbc
    have hpow_lt : Real.cos b ^ (-(p - 1) / 2) < Real.cos c ^ (-(p - 1) / 2) := by
      rw [show (-(p - 1) / 2 : ℝ) = -((p - 1) / 2) by ring, Real.rpow_neg hcb.le,
        Real.rpow_neg hcc.le]
      exact inv_lt_inv₀ (Real.rpow_pos_of_pos hcb _) (Real.rpow_pos_of_pos hcc _) |>.mpr
        (Real.rpow_lt_rpow hcc.le hcos_lt (by linarith))
    have hc1 : 0 < Real.sqrt (2 * lam * (p + 1)) := Real.sqrt_pos.mpr (by positivity)
    have hc2 : 0 < beta (p + 1)⁻¹ (1 / 2) / (p + 1) := beta_inv_add_one_half_pos (by linarith)
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hpow_lt hc1) hc2
  let δ_gap : ℝ := rescaledTimeLimit p lam c - rescaledTimeLimit p lam b
  have hδ_gap : 0 < δ_gap := sub_pos.mpr hLb_lt_Lc
  have h_unif_val := tendstoUniformlyOn_rpow_mul_rescaledTimeMap hp hlam ha hc_pi
  rw [Metric.tendstoUniformlyOn_iff] at h_unif_val
  have h_ev_val := h_unif_val δ_gap hδ_gap
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (h_ev_deriv.and (h_ev_val.and (eventually_gt_atTop 0)))
  refine ⟨max R₁ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun R hR ↦ ?_⟩
  have hR_pos : 0 < R := lt_trans (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hR
  have hR1 : R₁ ≤ R := (le_max_left R₁ 1).trans hR.le
  obtain ⟨h_deriv_close, h_val_close, _⟩ := hR₁ R hR1
  have hderiv_pos_ac : ∀ θ ∈ Icc a c, 0 < deriv (rescaledTimeMap p lam R) θ := by
    intro θ hθ
    have h1 := h_deriv_close θ hθ
    rw [dist_eq_norm, Real.norm_eq_abs] at h1
    have hm_le : m₀ ≤ rescaledTimeDerivLimit p lam θ := hθ₀_min hθ
    have hprod_pos : 0 < R ^ ((p - 1) / 2) * deriv (rescaledTimeMap p lam R) θ := by
      linarith [abs_lt.mp h1]
    exact (mul_pos_iff_of_pos_left (Real.rpow_pos_of_pos hR_pos _)).mp hprod_pos
  have h_mono_ac : StrictMonoOn (rescaledTimeMap p lam R) (Icc a c) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc a c) ?_ fun θ hθ ↦ ?_
    · exact (continuousOn_rescaledTimeMap_theta hp hlam hR_pos).mono
        fun θ hθ ↦ ⟨ha.le.trans hθ.1, hθ.2.trans hc_pi.le⟩
    · rw [interior_Icc] at hθ
      exact hderiv_pos_ac θ ⟨hθ.1.le, hθ.2.le⟩
  refine ⟨h_mono_ac.mono (Icc_subset_Icc_right hbc.le), ?_, ?_,
    rescaledTimeMap_pi_div_two p lam R⟩
  · have h_cont_0pi : ContinuousOn (rescaledTimeMap p lam R) (Icc 0 (Real.pi / 2)) :=
      continuousOn_rescaledTimeMap_theta hp hlam hR_pos
    have h_cont_cpi : ContinuousOn (rescaledTimeMap p lam R) (Icc c (Real.pi / 2)) :=
      h_cont_0pi.mono (Icc_subset_Icc_left (ha.le.trans hac.le))
    obtain ⟨θStar, hθStar_mem, hθStar_max⟩ :=
      isCompact_Icc.exists_isMaxOn ⟨c, le_rfl, hc_pi.le⟩ h_cont_cpi
    have hc_pos_val : 0 < rescaledTimeMap p lam R c :=
      rescaledTimeMap_pos hp hlam hR_pos.le ⟨ha.le.trans hac.le, hc_pi⟩
    have hθStar_ne_pi : θStar ≠ Real.pi / 2 := by
      intro hpi; subst hpi
      have hle := hθStar_max ⟨le_rfl, hc_pi.le⟩
      dsimp at hle
      rw [rescaledTimeMap_pi_div_two] at hle
      linarith
    have hθStar_ioo : θStar ∈ Ioo b (Real.pi / 2) :=
      ⟨hbc.trans_le hθStar_mem.1, lt_of_le_of_ne hθStar_mem.2 hθStar_ne_pi⟩
    refine ⟨θStar, hθStar_ioo, fun θ hθ ↦ ?_⟩
    by_cases hθc : c ≤ θ
    · exact hθStar_max ⟨hθc, hθ.2⟩
    · have hθ_lt_c : θ < c := not_le.mp hθc
      have h_le_c : rescaledTimeMap p lam R θ ≤ rescaledTimeMap p lam R c := by
        by_cases hθb : b < θ
        · exact (h_mono_ac ⟨hab.le.trans hθb.le, hθ_lt_c.le⟩ ⟨hac.le, le_rfl⟩ hθ_lt_c).le
        · have hθ_le_b : θ ≤ b := not_lt.mp hθb
          have hc_close := h_val_close c ⟨hac.le, le_rfl⟩
          rw [dist_eq_norm, Real.norm_eq_abs] at hc_close
          have h_c_gt : rescaledTimeLimit p lam b <
              R ^ ((p - 1) / 2) * rescaledTimeMap p lam R c := by
            dsimp [δ_gap] at hc_close
            linarith [abs_lt.mp hc_close]
          have h_th_lim_le : rescaledTimeLimit p lam θ ≤ rescaledTimeLimit p lam b := by
            rw [rescaledTimeLimit_def, rescaledTimeLimit_def]
            have hcb : 0 < Real.cos b :=
              Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hb_ioo.1], hb⟩
            have hcθ : 0 < Real.cos θ :=
              Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ_le_b.trans_lt hb⟩
            have hcos_ge : Real.cos b ≤ Real.cos θ :=
              Real.strictAntiOn_cos.antitoneOn
                ⟨hθ.1, by linarith [Real.pi_pos, hb, hθ_le_b]⟩
                ⟨hb_ioo.1.le, by linarith [Real.pi_pos, hb]⟩ hθ_le_b
            have hpow_le : Real.cos θ ^ (-(p - 1) / 2) ≤ Real.cos b ^ (-(p - 1) / 2) := by
              rw [show (-(p - 1) / 2 : ℝ) = -((p - 1) / 2) by ring, Real.rpow_neg hcθ.le,
                Real.rpow_neg hcb.le]
              exact inv_anti₀ (Real.rpow_pos_of_pos hcb _)
                (Real.rpow_le_rpow hcb.le hcos_ge (by linarith))
            have hc1 : 0 ≤ Real.sqrt (2 * lam * (p + 1)) := Real.sqrt_nonneg _
            have hc2 : 0 ≤ beta (p + 1)⁻¹ (1 / 2) / (p + 1) :=
              (beta_inv_add_one_half_pos (by linarith)).le
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hc1) hc2
          have h_th_le := (rpow_mul_rescaledTimeMap_le_limit hp hlam hR_pos
            ⟨hθ.1, hθ_le_b.trans_lt hb⟩).trans h_th_lim_le
          have h_prod_lt : R ^ ((p - 1) / 2) * rescaledTimeMap p lam R θ <
              R ^ ((p - 1) / 2) * rescaledTimeMap p lam R c := h_th_le.trans_lt h_c_gt
          exact ((mul_lt_mul_iff_right₀ (Real.rpow_pos_of_pos hR_pos _)).mp h_prod_lt).le
      exact h_le_c.trans (hθStar_max ⟨le_rfl, hc_pi.le⟩)
  · have h_cont_0a : ContinuousOn (rescaledTimeMap p lam R) (Icc 0 a) :=
      (continuousOn_rescaledTimeMap_theta hp hlam hR_pos).mono
        (Icc_subset_Icc_right (by linarith [ha, hac, hc_pi]))
    obtain ⟨θStarMin, hθMin_mem, hθMin⟩ :=
      isCompact_Icc.exists_isMinOn ⟨0, le_rfl, ha.le⟩ h_cont_0a
    refine ⟨θStarMin, hθMin_mem, hθMin, ?_⟩
    exact rescaledTimeMap_pos hp hlam hR_pos.le
      ⟨hθMin_mem.1, by linarith [hθMin_mem.2, ha, hac, hc_pi]⟩

/-- Omitting the Jacobian factor `1 / (p + 1)` on `beta (p + 1)⁻¹ (1 / 2)` yields a strictly
different value from `rescaledTimeLimit p lam θ` for all `p > 1`, `lam > 0`, and
`θ ∈ [0, π / 2)`. -/
theorem rescaledTimeLimit_ne_source {p lam θ : ℝ} (hp : 1 < p) (hlam : 0 < lam)
    (hθ : θ ∈ Ico 0 (Real.pi / 2)) :
    rescaledTimeLimit p lam θ ≠
      Real.sqrt (2 * lam * (p + 1)) * Real.cos θ ^ (-(p - 1) / 2) *
        beta (p + 1)⁻¹ (1 / 2) := by
  rw [rescaledTimeLimit_def]
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
  have h1 : 0 < Real.sqrt (2 * lam * (p + 1)) * Real.cos θ ^ (-(p - 1) / 2) :=
    mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.rpow_pos_of_pos hc _)
  have hbeta : 0 < beta (p + 1)⁻¹ (1 / 2) := beta_pos (inv_pos.mpr (by linarith)) (by norm_num)
  have hdiv : beta (p + 1)⁻¹ (1 / 2) / (p + 1) < beta (p + 1)⁻¹ (1 / 2) :=
    div_lt_self hbeta (by linarith)
  exact (mul_lt_mul_of_pos_left hdiv h1).ne

/-- Omitting the factors `1 / 2` and `1 / (p + 1)` gives a strictly larger value than
`rescaledTimeDerivLimit p lam θ` for all `p > 1`, `lam > 0`, and `θ ∈ (0, π / 2)`. -/
theorem rescaledTimeDerivLimit_ne_source {p lam θ : ℝ} (hp : 1 < p) (hlam : 0 < lam)
    (hθ : θ ∈ Ioo 0 (Real.pi / 2)) :
    rescaledTimeDerivLimit p lam θ ≠
      (p - 1) * Real.sin θ * Real.sqrt (2 * lam * (p + 1)) * Real.cos θ ^ (-(p + 1) / 2) *
        beta (p + 1)⁻¹ (1 / 2) := by
  rw [rescaledTimeDerivLimit_def]
  have hs : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (hθ.2.trans (by linarith [Real.pi_pos]))
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
  have hbeta : 0 < beta (p + 1)⁻¹ (1 / 2) := beta_pos (inv_pos.mpr (by linarith)) (by norm_num)
  have hsqrt_lt : Real.sqrt (lam * (p + 1) / 2) < Real.sqrt (2 * lam * (p + 1)) :=
    Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  have h1 : 0 < (p - 1) * Real.sin θ := mul_pos (by linarith) hs
  have h2 : 0 < Real.cos θ ^ (-(p + 1) / 2) := Real.rpow_pos_of_pos hc _
  have hdiv_lt : beta (p + 1)⁻¹ (1 / 2) / (p + 1) < beta (p + 1)⁻¹ (1 / 2) :=
    div_lt_self hbeta (by linarith)
  have hlt1 : (p - 1) * Real.sin θ * Real.sqrt (lam * (p + 1) / 2) * Real.cos θ ^ (-(p + 1) / 2) *
        (beta (p + 1)⁻¹ (1 / 2) / (p + 1)) <
      (p - 1) * Real.sin θ * Real.sqrt (2 * lam * (p + 1)) * Real.cos θ ^ (-(p + 1) / 2) *
        (beta (p + 1)⁻¹ (1 / 2) / (p + 1)) :=
    mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hsqrt_lt h1) h2)
      (beta_inv_add_one_half_pos (by linarith))
  have hlt2 : (p - 1) * Real.sin θ * Real.sqrt (2 * lam * (p + 1)) * Real.cos θ ^ (-(p + 1) / 2) *
        (beta (p + 1)⁻¹ (1 / 2) / (p + 1)) <
      (p - 1) * Real.sin θ * Real.sqrt (2 * lam * (p + 1)) * Real.cos θ ^ (-(p + 1) / 2) *
        beta (p + 1)⁻¹ (1 / 2) :=
    mul_lt_mul_of_pos_left hdiv_lt (by positivity)
  exact (hlt1.trans hlt2).ne

/-- For `1 < p`, `0 < lam`, and `θ ∈ (0, π / 2)`, the radial map
`R ↦ deriv (rescaledTimeMap p lam R) θ` is not antitone on `(0, ∞)`: it is strictly negative for
sufficiently small `R > 0` and strictly positive for sufficiently large `R`. -/
theorem not_antitoneOn_deriv_rescaledTimeMap_radius {p lam θ : ℝ} (hp : 1 < p) (hlam : 0 < lam)
    (hθ : θ ∈ Ioo 0 (Real.pi / 2)) :
    ¬ AntitoneOn (fun R ↦ deriv (rescaledTimeMap p lam R) θ) (Ioi 0) := by
  intro hanti
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
  have hs : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (hθ.2.trans (by linarith [Real.pi_pos]))
  have h_pt := tendstoUniformlyOn_rpow_mul_deriv_rescaledTimeMap hp hlam (a := θ / 2)
    (b := (θ + Real.pi / 2) / 2) (by linarith [hθ.1]) (by linarith [hθ.2])
  rw [Metric.tendstoUniformlyOn_iff] at h_pt
  have hL_pos := rescaledTimeDerivLimit_pos hp hlam hθ
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp ((h_pt (rescaledTimeDerivLimit p lam θ / 2)
    (by positivity)).and (eventually_gt_atTop 0))
  let c₀ : ℝ := lam * (p + 1) / (2 * (p - 1))
  have hc₀ : 0 < c₀ := by positivity
  let R₁ : ℝ := min 1 (c₀ ^ (1 / (p - 1))) / 2
  have hR₁_pos : 0 < R₁ := by positivity
  have hR₁_lt_c₀ : R₁ ^ (p - 1) < c₀ := by
    have hle : R₁ < c₀ ^ (1 / (p - 1)) :=
      (half_lt_self (by positivity)).trans_le (min_le_right _ _)
    calc R₁ ^ (p - 1) < (c₀ ^ (1 / (p - 1))) ^ (p - 1) :=
          Real.rpow_lt_rpow hR₁_pos.le hle (by linarith)
      _ = c₀ := by
          rw [← Real.rpow_mul hc₀.le, one_div_mul_cancel (by linarith : p - 1 ≠ 0), Real.rpow_one]
  have hderiv_R₁_neg : deriv (rescaledTimeMap p lam R₁) θ < 0 := by
    rw [(hasDerivAt_rescaledTimeMap_theta hp hlam hR₁_pos.le hθ).deriv,
      rescaledTimeMapDerivTheta_def]
    refine mul_neg_of_pos_of_neg (mul_pos two_pos hs) ?_
    let c₂ : ℝ := 2 * R₁ ^ (p - 1) * Real.cos θ ^ (p + 1) / (lam * (p + 1))
    let den : ℝ → ℝ := fun s ↦ 1 - Real.cos θ ^ 2 * s ^ 2 + c₂ * (1 - s ^ (p + 1))
    have hden_pos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < den s := by
      intro s hs_icc
      have hsq : s ^ 2 ≤ 1 := by nlinarith [hs_icc.1, hs_icc.2]
      have h1s : Real.sin θ ^ 2 ≤ 1 - Real.cos θ ^ 2 * s ^ 2 := by
        nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.cos θ)]
      have h1sp : 0 ≤ 1 - s ^ (p + 1) := by
        have : s ^ (p + 1) ≤ 1 := Real.rpow_le_one hs_icc.1 hs_icc.2 (by linarith)
        linarith
      have h2 : 0 ≤ c₂ * (1 - s ^ (p + 1)) := by positivity
      dsimp [den]; linarith [sq_pos_of_pos hs]
    have hneg_pt : ∀ s ∈ Icc (0 : ℝ) 1,
        ((p - 1) * R₁ ^ (p - 1) * Real.cos θ ^ (p + 1) / (lam * (p + 1)) * (1 - s ^ (p + 1)) - 1) /
          den s ^ (3 / 2 : ℝ) ≤
        -(1 / 2) / (1 + 2 * R₁ ^ (p - 1) / (lam * (p + 1))) ^ (3 / 2 : ℝ) := by
      intro s hs_icc
      have h1sp_nn : 0 ≤ 1 - s ^ (p + 1) := by
        have : s ^ (p + 1) ≤ 1 := Real.rpow_le_one hs_icc.1 hs_icc.2 (by linarith)
        linarith
      have h1sp_le : 1 - s ^ (p + 1) ≤ 1 := by linarith [Real.rpow_nonneg hs_icc.1 (p + 1)]
      have hcp_le : Real.cos θ ^ (p + 1) ≤ 1 :=
        Real.rpow_le_one hc.le (Real.cos_le_one θ) (by linarith)
      have hmul1 : Real.cos θ ^ (p + 1) * (1 - s ^ (p + 1)) ≤ 1 :=
        (mul_le_mul hcp_le h1sp_le h1sp_nn zero_le_one).trans_eq (mul_one 1)
      have hnum_le : (p - 1) * R₁ ^ (p - 1) * Real.cos θ ^ (p + 1) / (lam * (p + 1)) *
            (1 - s ^ (p + 1)) - 1 ≤ -(1 / 2) := by
        have h1 : (p - 1) * R₁ ^ (p - 1) / (lam * (p + 1)) ≤ 1 / 2 := by
          dsimp [c₀] at hR₁_lt_c₀
          rw [div_le_iff₀ (by positivity)]
          have hmul : (p - 1) * R₁ ^ (p - 1) ≤ (p - 1) * c₀ :=
            mul_le_mul_of_nonneg_left hR₁_lt_c₀.le (by linarith)
          have hc0_eq : (p - 1) * c₀ = 1 / 2 * (lam * (p + 1)) := by
            dsimp [c₀]; field_simp [(by linarith : p - 1 ≠ 0)]
          linarith
        have h2 : (p - 1) * R₁ ^ (p - 1) * Real.cos θ ^ (p + 1) / (lam * (p + 1)) *
              (1 - s ^ (p + 1)) ≤ (p - 1) * R₁ ^ (p - 1) / (lam * (p + 1)) :=
          calc _ = (p - 1) * R₁ ^ (p - 1) / (lam * (p + 1)) *
                  (Real.cos θ ^ (p + 1) * (1 - s ^ (p + 1))) := by ring
            _ ≤ (p - 1) * R₁ ^ (p - 1) / (lam * (p + 1)) * 1 :=
                  mul_le_mul_of_nonneg_left hmul1 (by positivity)
            _ = _ := mul_one _
        linarith
      have hden_le : den s ≤ 1 + 2 * R₁ ^ (p - 1) / (lam * (p + 1)) := by
        have h1s_le : 1 - Real.cos θ ^ 2 * s ^ 2 ≤ 1 := by nlinarith [sq_nonneg (Real.cos θ * s)]
        have h2_le : c₂ * (1 - s ^ (p + 1)) ≤ 2 * R₁ ^ (p - 1) / (lam * (p + 1)) :=
          calc _ = 2 * R₁ ^ (p - 1) / (lam * (p + 1)) *
                  (Real.cos θ ^ (p + 1) * (1 - s ^ (p + 1))) := by dsimp [c₂]; ring
            _ ≤ 2 * R₁ ^ (p - 1) / (lam * (p + 1)) * 1 :=
                  mul_le_mul_of_nonneg_left hmul1 (by positivity)
            _ = _ := mul_one _
        dsimp [den]; linarith
      have hD1_pos : 0 < den s ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (hden_pos s hs_icc) _
      have hpow_le :=
        Real.rpow_le_rpow (hden_pos s hs_icc).le hden_le (by norm_num : (0 : ℝ) ≤ 3 / 2)
      calc _ ≤ -(1 / 2) / den s ^ (3 / 2 : ℝ) := div_le_div_of_nonneg_right hnum_le hD1_pos.le
        _ ≤ -(1 / 2) / (1 + 2 * R₁ ^ (p - 1) / (lam * (p + 1))) ^ (3 / 2 : ℝ) := by
            rw [neg_div, neg_div, neg_le_neg_iff]
            exact div_le_div_of_nonneg_left (by norm_num) hD1_pos hpow_le
    have hcont : ContinuousOn (fun s ↦
        ((p - 1) * R₁ ^ (p - 1) * Real.cos θ ^ (p + 1) / (lam * (p + 1)) * (1 - s ^ (p + 1)) - 1) /
          den s ^ (3 / 2 : ℝ)) (Icc 0 1) := by
      refine ContinuousOn.div ?_ (ContinuousOn.rpow_const ?_ fun s hs_icc ↦
          Or.inl (hden_pos s hs_icc).ne') fun s hs_icc ↦
          (Real.rpow_pos_of_pos (hden_pos s hs_icc) _).ne'
      · exact (continuousOn_const.mul (continuousOn_const.sub
          (continuous_id.continuousOn.rpow_const fun _ _ ↦ Or.inr (by linarith)))).sub
          continuousOn_const
      · exact (continuousOn_const.sub
          (continuousOn_const.mul (continuous_id.continuousOn.pow 2))).add
          (continuousOn_const.mul (continuousOn_const.sub
            (continuous_id.continuousOn.rpow_const fun _ _ ↦ Or.inr (by linarith))))
    have h_mono := intervalIntegral.integral_mono_on zero_le_one
      (hcont.intervalIntegrable_of_Icc zero_le_one)
      (intervalIntegrable_const : IntervalIntegrable _ volume 0 1) hneg_pt
    have h_const : ∫ _ in (0 : ℝ)..1,
        -(1 / 2 : ℝ) / (1 + 2 * R₁ ^ (p - 1) / (lam * (p + 1))) ^ (3 / 2 : ℝ) < 0 := by
      rw [intervalIntegral.integral_const, sub_zero, one_smul]
      have hden1 : 0 < (1 + 2 * R₁ ^ (p - 1) / (lam * (p + 1))) ^ (3 / 2 : ℝ) := by positivity
      linarith [div_pos (by norm_num : (0 : ℝ) < 1 / 2) hden1,
        show -(1 / 2 : ℝ) / (1 + 2 * R₁ ^ (p - 1) / (lam * (p + 1))) ^ (3 / 2 : ℝ) =
          -((1 / 2 : ℝ) / (1 + 2 * R₁ ^ (p - 1) / (lam * (p + 1))) ^ (3 / 2 : ℝ)) by ring]
    exact h_mono.trans_lt h_const
  let R₂ : ℝ := max R₀ R₁ + 1
  have hR₁_lt_R₂ : R₁ < R₂ := lt_of_le_of_lt (le_max_right R₀ R₁) (lt_add_one _)
  obtain ⟨h_close, hR₂_pos⟩ :=
    hR₀ R₂ (le_trans (le_max_left R₀ R₁) (le_add_of_nonneg_right zero_le_one))
  have hθ_sub : θ ∈ Icc (θ / 2) ((θ + Real.pi / 2) / 2) := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have h_close_θ := h_close θ hθ_sub
  rw [dist_eq_norm, Real.norm_eq_abs] at h_close_θ
  have hderiv_R₂_pos : 0 < deriv (rescaledTimeMap p lam R₂) θ := by
    have hprod : 0 < R₂ ^ ((p - 1) / 2) * deriv (rescaledTimeMap p lam R₂) θ := by
      linarith [abs_lt.mp h_close_θ]
    exact (mul_pos_iff_of_pos_left (Real.rpow_pos_of_pos hR₂_pos _)).mp hprod
  have h_anti := hanti hR₁_pos hR₂_pos hR₁_lt_R₂.le
  linarith

end Papers.arxiv_2505_00431
