module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haiyan Wang, Ying Wang, "Detecting transitions from steady states to chaos with gamma distribution",
arXiv:2506.10724, https://arxiv.org/abs/2506.10724. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Probability.Distributions.GammaConvolution
public import PaperLib.Probability.Moments.Central

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Shape–Scale Gamma Distribution Moments, Laplace-Power Identities, and Central Moment Bounds

This module establishes the foundational distributional, moment, Laplace-power, and central-moment
properties of the shape–scale Gamma law `ProbabilityTheory.gammaScaleMeasure k θ` (`0 < k`,
`0 < θ`) and transfers them to arbitrary real-valued random variables whose pushforward law is
`gammaScaleMeasure k θ`.

## Main declarations

* `Papers.arxiv_2506_10724.gammaScaleMeasure_pdf_eq_of_pos`: closed-form shape–scale Gamma
  density on `(0, ∞)`.
* `Papers.arxiv_2506_10724.integrable_pow_gammaScaleMeasure`,
  `Papers.arxiv_2506_10724.memLp_id_gammaScaleMeasure`: integrability of all natural powers and
  `Lⁿ` membership of `id` under `gammaScaleMeasure k θ`.
* `Papers.arxiv_2506_10724.integral_pow_gammaScaleMeasure`,
  `Papers.arxiv_2506_10724.variance_id_gammaScaleMeasure`,
  `Papers.arxiv_2506_10724.integral_sq_gammaScaleMeasure`,
  `Papers.arxiv_2506_10724.integral_pow_three_gammaScaleMeasure`,
  `Papers.arxiv_2506_10724.integral_pow_four_gammaScaleMeasure`: raw moments and variance of
  `gammaScaleMeasure k θ`.
* `Papers.arxiv_2506_10724.aemeasurable_of_map_eq_gammaScaleMeasure`,
  `Papers.arxiv_2506_10724.isProbabilityMeasure_of_map_eq_gammaScaleMeasure`,
  `Papers.arxiv_2506_10724.memLp_of_map_eq_gammaScaleMeasure`,
  `Papers.arxiv_2506_10724.integral_of_map_eq_gammaScaleMeasure`,
  `Papers.arxiv_2506_10724.variance_of_map_eq_gammaScaleMeasure`,
  `Papers.arxiv_2506_10724.integral_pow_of_map_eq_gammaScaleMeasure`: pushforward transfer lemmas
  for `Measure.map X μ = gammaScaleMeasure k θ`.
* `Papers.arxiv_2506_10724.gamma_integral_rpow_mul_exp`,
  `Papers.arxiv_2506_10724.integrable_pow_mul_exp_gammaScaleMeasure`,
  `Papers.arxiv_2506_10724.integral_pow_mul_exp_gammaScaleMeasure`,
  `Papers.arxiv_2506_10724.integral_id_mul_exp_gammaScaleMeasure`,
  `Papers.arxiv_2506_10724.integral_sq_mul_exp_gammaScaleMeasure`,
  `Papers.arxiv_2506_10724.integrable_mul_exp_of_map_eq_gammaScaleMeasure`, and pushforward
  variants: Euler's half-line integral and Gamma Laplace-power expectations
  `∫ x, x ^ n * exp (-(s * x))`.
* `Papers.arxiv_2506_10724.centralMoment_three_gammaScaleMeasure`,
  `Papers.arxiv_2506_10724.centralMoment_four_gammaScaleMeasure`,
  `Papers.arxiv_2506_10724.centralMoment_three_gammaScaleMeasure_eq_mul_variance_rpow`,
  `Papers.arxiv_2506_10724.centralMoment_four_gammaScaleMeasure_eq_mul_variance_sq`,
  `Papers.arxiv_2506_10724.centralMoment_three_gammaScaleMeasure_nonneg`,
  `Papers.arxiv_2506_10724.centralMoment_four_gammaScaleMeasure_nonneg`,
  `Papers.arxiv_2506_10724.norm_centralMoment_three_gammaScaleMeasure_le`,
  `Papers.arxiv_2506_10724.centralMoment_three_gammaScaleMeasure_le`,
  `Papers.arxiv_2506_10724.norm_centralMoment_four_gammaScaleMeasure_le`,
  `Papers.arxiv_2506_10724.centralMoment_four_gammaScaleMeasure_le`,
  `Papers.arxiv_2506_10724.isBigO_centralMoment_three_gammaScaleMeasure`,
  `Papers.arxiv_2506_10724.isBigO_centralMoment_four_gammaScaleMeasure`, and pushforward
  variants: exact third and fourth central moments, uniform shape-bounded inequalities, and
  `𝓝[>] 0` `IsBigO` estimates in powers of the variance.

## Source correspondence

`chaos4-15.tex` (`arXiv:2506.10724v1`):

* Section 2.1 (equations (6)–(9)) and Appendix Section 5.1 (equations (28)–(30)):
  `gammaScaleMeasure_pdf_eq_of_pos`, `memLp_id_gammaScaleMeasure`,
  `integral_pow_gammaScaleMeasure`, `variance_id_gammaScaleMeasure`,
  `integral_sq_gammaScaleMeasure`, `integral_pow_three_gammaScaleMeasure`,
  `integral_pow_four_gammaScaleMeasure`, and pushforward transfer lemmas.
* Appendix Section 5.2.1 (equations (56)–(61)):
  `gamma_integral_rpow_mul_exp`, `integrable_pow_mul_exp_gammaScaleMeasure`,
  `integral_pow_mul_exp_gammaScaleMeasure`, `integral_id_mul_exp_gammaScaleMeasure`,
  `integral_sq_mul_exp_gammaScaleMeasure`, `integrable_mul_exp_of_map_eq_gammaScaleMeasure`,
  and pushforward specializations.
* Appendix Sections 5.2.2–5.2.3 (equations (62)–(63)):
  `centralMoment_three_gammaScaleMeasure`, `centralMoment_four_gammaScaleMeasure`,
  `centralMoment_three_gammaScaleMeasure_eq_mul_variance_rpow`,
  `centralMoment_four_gammaScaleMeasure_eq_mul_variance_sq`,
  `norm_centralMoment_three_gammaScaleMeasure_le`,
  `centralMoment_three_gammaScaleMeasure_le`,
  `norm_centralMoment_four_gammaScaleMeasure_le`,
  `centralMoment_four_gammaScaleMeasure_le`,
  `isBigO_centralMoment_three_gammaScaleMeasure`,
  `isBigO_centralMoment_four_gammaScaleMeasure`, and pushforward specializations.
-/

public section

namespace Papers.arxiv_2506_10724

open MeasureTheory ProbabilityTheory Real Set Filter Asymptotics
open scoped Topology

/-! ### Private Gamma Recurrence Helpers -/

private lemma gamma_add_one_div_gamma {k : ℝ} (hk : 0 < k) :
    Real.Gamma (k + 1) / Real.Gamma k = k := by
  rw [Real.Gamma_add_one hk.ne', mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos hk).ne']

private lemma gamma_add_two_div_gamma {k : ℝ} (hk : 0 < k) :
    Real.Gamma (k + 2) / Real.Gamma k = k * (k + 1) := by
  have hk1 : k + 1 ≠ 0 := by positivity
  rw [show k + 2 = k + 1 + 1 by ring, Real.Gamma_add_one hk1, Real.Gamma_add_one hk.ne']
  have hGk : Real.Gamma k ≠ 0 := (Real.Gamma_pos_of_pos hk).ne'
  field_simp

private lemma gamma_add_three_div_gamma {k : ℝ} (hk : 0 < k) :
    Real.Gamma (k + 3) / Real.Gamma k = k * (k + 1) * (k + 2) := by
  have hk2 : k + 2 ≠ 0 := by positivity
  have hk1 : k + 1 ≠ 0 := by positivity
  rw [show k + 3 = k + 2 + 1 by ring, Real.Gamma_add_one hk2,
    show k + 2 = k + 1 + 1 by ring, Real.Gamma_add_one hk1, Real.Gamma_add_one hk.ne']
  have hGk : Real.Gamma k ≠ 0 := (Real.Gamma_pos_of_pos hk).ne'
  field_simp

private lemma gamma_add_four_div_gamma {k : ℝ} (hk : 0 < k) :
    Real.Gamma (k + 4) / Real.Gamma k = k * (k + 1) * (k + 2) * (k + 3) := by
  have hk3 : k + 3 ≠ 0 := by positivity
  have hk2 : k + 2 ≠ 0 := by positivity
  have hk1 : k + 1 ≠ 0 := by positivity
  rw [show k + 4 = k + 3 + 1 by ring, Real.Gamma_add_one hk3,
    show k + 3 = k + 2 + 1 by ring, Real.Gamma_add_one hk2,
    show k + 2 = k + 1 + 1 by ring, Real.Gamma_add_one hk1, Real.Gamma_add_one hk.ne']
  have hGk : Real.Gamma k ≠ 0 := (Real.Gamma_pos_of_pos hk).ne'
  field_simp

/-! ### Section 1: Gamma PDF and Basic Shape–Scale Moments -/

section BasicMoments

/-- On `(0, ∞)`, the shape–scale Gamma probability density function with shape `k > 0` and scale
`θ > 0` equals `x ^ (k - 1) * Real.exp (-x / θ) / (Real.Gamma k * θ ^ k)`. -/
theorem gammaScaleMeasure_pdf_eq_of_pos {k θ x : ℝ} (hk : 0 < k) (hθ : 0 < θ) (hx : 0 < x) :
    gammaPDFReal k θ⁻¹ x = x ^ (k - 1) * Real.exp (-x / θ) / (Real.Gamma k * θ ^ k) := by
  have hGk : Real.Gamma k ≠ 0 := (Real.Gamma_pos_of_pos hk).ne'
  have hθk : θ ^ k ≠ 0 := (Real.rpow_pos_of_pos hθ k).ne'
  rw [TauCeti.Probability.gammaPDFReal_of_nonneg hx.le, Real.inv_rpow hθ.le,
    show -(θ⁻¹ * x) = -x / θ by ring]
  field_simp

/-- Every natural power `x ↦ x ^ n` is integrable under `gammaScaleMeasure k θ` (`0 < k`,
`0 < θ`). -/
theorem integrable_pow_gammaScaleMeasure {k θ : ℝ} (hk : 0 < k) (hθ : 0 < θ) (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n) (gammaScaleMeasure k θ) := by
  rw [gammaScaleMeasure_def]
  exact TauCeti.Probability.integrable_pow_gammaMeasure hk (inv_pos.mpr hθ) n

/-- The identity random variable belongs to `Lⁿ(gammaScaleMeasure k θ)` for every `n : ℕ` when
`0 < k` and `0 < θ`. -/
theorem memLp_id_gammaScaleMeasure {k θ : ℝ} (hk : 0 < k) (hθ : 0 < θ) (n : ℕ) :
    MemLp (id : ℝ → ℝ) n (gammaScaleMeasure k θ) := by
  by_cases hn : n = 0
  · subst hn
    simpa using memLp_zero_iff_aestronglyMeasurable.mpr aestronglyMeasurable_id
  · have hint : Integrable (fun x : ℝ ↦ ‖(id : ℝ → ℝ) x‖ ^ (n : ℝ))
        (gammaScaleMeasure k θ) := by
      simpa only [id_eq, Real.rpow_natCast, norm_pow] using
        (integrable_pow_gammaScaleMeasure hk hθ n).norm
    refine (integrable_norm_rpow_iff aestronglyMeasurable_id (Nat.cast_ne_zero.mpr hn)
      (ENNReal.natCast_ne_top n)).mp ?_
    simpa only [ENNReal.toReal_natCast] using hint

/-- The `n`-th raw moment of `gammaScaleMeasure k θ` (`0 < k`, `0 < θ`) is
`θ ^ n * (Real.Gamma (k + n) / Real.Gamma k)`. -/
theorem integral_pow_gammaScaleMeasure {k θ : ℝ} (hk : 0 < k) (hθ : 0 < θ) (n : ℕ) :
    ∫ x, x ^ n ∂gammaScaleMeasure k θ = θ ^ n * (Real.Gamma (k + n) / Real.Gamma k) := by
  rw [gammaScaleMeasure_def, TauCeti.Probability.integral_pow_gammaMeasure hk (inv_pos.mpr hθ) n,
    inv_pow]
  have hGk : Real.Gamma k ≠ 0 := (Real.Gamma_pos_of_pos hk).ne'
  have hθn : θ ^ n ≠ 0 := (pow_pos hθ n).ne'
  field_simp

/-- The variance of `gammaScaleMeasure k θ` (`0 < k`, `0 < θ`) is `k * θ ^ 2`. -/
theorem variance_id_gammaScaleMeasure {k θ : ℝ} (hk : 0 < k) (hθ : 0 < θ) :
    Var[id; gammaScaleMeasure k θ] = k * θ ^ 2 := by
  rw [gammaScaleMeasure_def, TauCeti.Probability.variance_id_gammaMeasure hk (inv_pos.mpr hθ),
    inv_pow, div_inv_eq_mul]

/-- The second raw moment of `gammaScaleMeasure k θ` (`0 < k`, `0 < θ`) is
`k * (k + 1) * θ ^ 2`. -/
theorem integral_sq_gammaScaleMeasure {k θ : ℝ} (hk : 0 < k) (hθ : 0 < θ) :
    ∫ x, x ^ 2 ∂gammaScaleMeasure k θ = k * (k + 1) * θ ^ 2 := by
  rw [integral_pow_gammaScaleMeasure hk hθ 2]
  norm_num only [Nat.cast_ofNat]
  rw [gamma_add_two_div_gamma hk]
  ring

/-- The third raw moment of `gammaScaleMeasure k θ` (`0 < k`, `0 < θ`) is
`k * (k + 1) * (k + 2) * θ ^ 3`. -/
theorem integral_pow_three_gammaScaleMeasure {k θ : ℝ} (hk : 0 < k) (hθ : 0 < θ) :
    ∫ x, x ^ 3 ∂gammaScaleMeasure k θ = k * (k + 1) * (k + 2) * θ ^ 3 := by
  rw [integral_pow_gammaScaleMeasure hk hθ 3]
  norm_num only [Nat.cast_ofNat]
  rw [gamma_add_three_div_gamma hk]
  ring

/-- The fourth raw moment of `gammaScaleMeasure k θ` (`0 < k`, `0 < θ`) is
`k * (k + 1) * (k + 2) * (k + 3) * θ ^ 4`. -/
theorem integral_pow_four_gammaScaleMeasure {k θ : ℝ} (hk : 0 < k) (hθ : 0 < θ) :
    ∫ x, x ^ 4 ∂gammaScaleMeasure k θ = k * (k + 1) * (k + 2) * (k + 3) * θ ^ 4 := by
  rw [integral_pow_gammaScaleMeasure hk hθ 4]
  norm_num only [Nat.cast_ofNat]
  rw [gamma_add_four_div_gamma hk]
  ring

end BasicMoments

/-! ### Pushforward Transfer Lemmas -/

section Pushforward

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ} {k θ : ℝ}

/-- Any map `X : Ω → ℝ` pushing `μ` forward to `gammaScaleMeasure k θ` (`0 < k`, `0 < θ`) is
almost everywhere measurable with respect to `μ`. -/
theorem aemeasurable_of_map_eq_gammaScaleMeasure (hk : 0 < k) (hθ : 0 < θ)
    (hX : Measure.map X μ = gammaScaleMeasure k θ) : AEMeasurable X μ := by
  have hprob : IsProbabilityMeasure (gammaScaleMeasure k θ) :=
    isProbabilityMeasure_gammaScaleMeasure hk hθ
  have hμ : μ ≠ 0 := by
    intro h0
    rw [h0, Measure.map_zero] at hX
    exact hprob.ne_zero (gammaScaleMeasure k θ) hX.symm
  by_contra hnot
  have hdirac := Measure.map_of_not_aemeasurable_of_ne_zero hnot hμ
  rw [hX] at hdirac
  obtain ⟨c, hc⟩ : ∃ c : ℝ, gammaScaleMeasure k θ = Measure.dirac c := ⟨_, hdirac⟩
  have hsing := congrArg (fun ν : Measure ℝ ↦ ν {c}) hc
  rw [measure_singleton, Measure.dirac_apply_of_mem (Set.mem_singleton c)] at hsing
  exact zero_ne_one hsing

/-- A measure `μ` admitting a map `X : Ω → ℝ` with `Measure.map X μ = gammaScaleMeasure k θ`
(`0 < k`, `0 < θ`) is a probability measure. -/
theorem isProbabilityMeasure_of_map_eq_gammaScaleMeasure (hk : 0 < k) (hθ : 0 < θ)
    (hX : Measure.map X μ = gammaScaleMeasure k θ) : IsProbabilityMeasure μ := by
  have hprob : IsProbabilityMeasure (gammaScaleMeasure k θ) :=
    isProbabilityMeasure_gammaScaleMeasure hk hθ
  have hXm := aemeasurable_of_map_eq_gammaScaleMeasure hk hθ hX
  have huniv : μ Set.univ = 1 := by
    rw [← Set.preimage_univ (f := X),
      ← Measure.map_apply_of_aemeasurable hXm MeasurableSet.univ, hX, measure_univ]
  exact ⟨huniv⟩

/-- A real random variable with law `gammaScaleMeasure k θ` (`0 < k`, `0 < θ`) belongs to `Lⁿ(μ)`
for every `n : ℕ`. -/
theorem memLp_of_map_eq_gammaScaleMeasure (hk : 0 < k) (hθ : 0 < θ)
    (hX : Measure.map X μ = gammaScaleMeasure k θ) (n : ℕ) : MemLp X n μ := by
  have hXm := aemeasurable_of_map_eq_gammaScaleMeasure hk hθ hX
  have hid := memLp_id_gammaScaleMeasure hk hθ n
  rw [← hX] at hid
  exact (memLp_map_measure_iff aestronglyMeasurable_id hXm).mp hid

/-- A real random variable with law `gammaScaleMeasure k θ` (`0 < k`, `0 < θ`) is integrable. -/
theorem integrable_of_map_eq_gammaScaleMeasure (hk : 0 < k) (hθ : 0 < θ)
    (hX : Measure.map X μ = gammaScaleMeasure k θ) : Integrable X μ :=
  memLp_one_iff_integrable.mp (by simpa only [Nat.cast_one] using
    memLp_of_map_eq_gammaScaleMeasure hk hθ hX 1)

/-- Every natural power `ω ↦ X ω ^ n` of a random variable with law `gammaScaleMeasure k θ`
(`0 < k`, `0 < θ`) is integrable. -/
theorem integrable_pow_of_map_eq_gammaScaleMeasure (hk : 0 < k) (hθ : 0 < θ)
    (hX : Measure.map X μ = gammaScaleMeasure k θ) (n : ℕ) :
    Integrable (fun ω ↦ X ω ^ n) μ := by
  have hXm := aemeasurable_of_map_eq_gammaScaleMeasure hk hθ hX
  have hint := integrable_pow_gammaScaleMeasure hk hθ n
  rw [← hX] at hint
  exact hint.comp_aemeasurable hXm

/-- The expectation of a real random variable with law `gammaScaleMeasure k θ` (`0 < k`, `0 < θ`)
is `k * θ`. -/
theorem integral_of_map_eq_gammaScaleMeasure (hk : 0 < k) (hθ : 0 < θ)
    (hX : Measure.map X μ = gammaScaleMeasure k θ) : ∫ ω, X ω ∂μ = k * θ := by
  have hXm := aemeasurable_of_map_eq_gammaScaleMeasure hk hθ hX
  have hid := integral_id_gammaScaleMeasure hk hθ
  rw [← hX, integral_map (f := fun x : ℝ ↦ x) hXm aestronglyMeasurable_id] at hid
  exact hid

/-- The variance of a real random variable with law `gammaScaleMeasure k θ` (`0 < k`, `0 < θ`)
is `k * θ ^ 2`. -/
theorem variance_of_map_eq_gammaScaleMeasure (hk : 0 < k) (hθ : 0 < θ)
    (hX : Measure.map X μ = gammaScaleMeasure k θ) : Var[X; μ] = k * θ ^ 2 := by
  have hXm := aemeasurable_of_map_eq_gammaScaleMeasure hk hθ hX
  rw [← variance_id_map hXm, hX, variance_id_gammaScaleMeasure hk hθ]

/-- The `n`-th raw moment of a real random variable with law `gammaScaleMeasure k θ`
(`0 < k`, `0 < θ`) is `θ ^ n * (Real.Gamma (k + n) / Real.Gamma k)`. -/
theorem integral_pow_of_map_eq_gammaScaleMeasure (hk : 0 < k) (hθ : 0 < θ)
    (hX : Measure.map X μ = gammaScaleMeasure k θ) (n : ℕ) :
    ∫ ω, X ω ^ n ∂μ = θ ^ n * (Real.Gamma (k + n) / Real.Gamma k) := by
  have hXm := aemeasurable_of_map_eq_gammaScaleMeasure hk hθ hX
  have hid := integral_pow_gammaScaleMeasure hk hθ n
  rw [← hX, integral_map hXm (by fun_prop)] at hid
  exact hid

/-- The second raw moment of a real random variable with law `gammaScaleMeasure k θ`
(`0 < k`, `0 < θ`) is `k * (k + 1) * θ ^ 2`. -/
theorem integral_sq_of_map_eq_gammaScaleMeasure (hk : 0 < k) (hθ : 0 < θ)
    (hX : Measure.map X μ = gammaScaleMeasure k θ) :
    ∫ ω, X ω ^ 2 ∂μ = k * (k + 1) * θ ^ 2 := by
  have hXm := aemeasurable_of_map_eq_gammaScaleMeasure hk hθ hX
  have hid := integral_sq_gammaScaleMeasure hk hθ
  rw [← hX, integral_map hXm (by fun_prop)] at hid
  exact hid

/-- The third raw moment of a real random variable with law `gammaScaleMeasure k θ`
(`0 < k`, `0 < θ`) is `k * (k + 1) * (k + 2) * θ ^ 3`. -/
theorem integral_pow_three_of_map_eq_gammaScaleMeasure (hk : 0 < k) (hθ : 0 < θ)
    (hX : Measure.map X μ = gammaScaleMeasure k θ) :
    ∫ ω, X ω ^ 3 ∂μ = k * (k + 1) * (k + 2) * θ ^ 3 := by
  have hXm := aemeasurable_of_map_eq_gammaScaleMeasure hk hθ hX
  have hid := integral_pow_three_gammaScaleMeasure hk hθ
  rw [← hX, integral_map hXm (by fun_prop)] at hid
  exact hid

/-- The fourth raw moment of a real random variable with law `gammaScaleMeasure k θ`
(`0 < k`, `0 < θ`) is `k * (k + 1) * (k + 2) * (k + 3) * θ ^ 4`. -/
theorem integral_pow_four_of_map_eq_gammaScaleMeasure (hk : 0 < k) (hθ : 0 < θ)
    (hX : Measure.map X μ = gammaScaleMeasure k θ) :
    ∫ ω, X ω ^ 4 ∂μ = k * (k + 1) * (k + 2) * (k + 3) * θ ^ 4 := by
  have hXm := aemeasurable_of_map_eq_gammaScaleMeasure hk hθ hX
  have hid := integral_pow_four_gammaScaleMeasure hk hθ
  rw [← hX, integral_map hXm (by fun_prop)] at hid
  exact hid

end Pushforward

/-! ### Section 2: Gamma Laplace-Power Identity -/

section LaplacePower

/-- Euler's Gamma integral over `(0, ∞)` in quotient form: for `0 < lam` and `0 < α`,
`∫ x in Ioi 0, x ^ (α - 1) * Real.exp (-(lam * x)) = Real.Gamma α / lam ^ α`. -/
theorem gamma_integral_rpow_mul_exp {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ (α - 1) * Real.exp (-(lam * x)) = Real.Gamma α / lam ^ α := by
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hα hlam, one_div, Real.inv_rpow hlam.le,
    div_eq_mul_inv, mul_comm]

private lemma gamma_weight_mul_pow_mul_exp {k θ s x : ℝ} (hx : 0 < x) (n : ℕ) :
    ((θ⁻¹ ^ k / Real.Gamma k * x ^ (k - 1) * Real.exp (-(θ⁻¹ * x))) •
        (x ^ n * Real.exp (-(s * x)))) =
      (θ⁻¹ ^ k / Real.Gamma k) *
        (x ^ (k + (n : ℝ) - 1) * Real.exp (-((s + θ⁻¹) * x))) := by
  have hpow : x ^ (k - 1) * x ^ n = x ^ (k + (n : ℝ) - 1) := by
    rw [← Real.rpow_natCast x n, ← Real.rpow_add hx]
    congr 1
    ring
  have hexp : Real.exp (-(θ⁻¹ * x)) * Real.exp (-(s * x)) = Real.exp (-((s + θ⁻¹) * x)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [smul_eq_mul]
  calc
    θ⁻¹ ^ k / Real.Gamma k * x ^ (k - 1) * Real.exp (-(θ⁻¹ * x)) * (x ^ n * Real.exp (-(s * x)))
        = θ⁻¹ ^ k / Real.Gamma k * ((x ^ (k - 1) * x ^ n) *
            (Real.exp (-(θ⁻¹ * x)) * Real.exp (-(s * x)))) := by ring
    _ = θ⁻¹ ^ k / Real.Gamma k * (x ^ (k + (n : ℝ) - 1) * Real.exp (-((s + θ⁻¹) * x))) := by
          rw [hpow, hexp]

/-- For `0 < k`, `0 < θ`, `-(θ⁻¹) < s`, and `n : ℕ`, the function `x ↦ x ^ n * exp (-(s * x))`
is integrable against `gammaScaleMeasure k θ`. -/
theorem integrable_pow_mul_exp_gammaScaleMeasure {k θ s : ℝ} (hk : 0 < k) (hθ : 0 < θ)
    (hs : -θ⁻¹ < s) (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n * Real.exp (-(s * x))) (gammaScaleMeasure k θ) := by
  rw [gammaScaleMeasure_def,
    TauCeti.Probability.integrable_gammaMeasure_iff_integrableOn_Ioi hk (inv_pos.mpr hθ)]
  refine IntegrableOn.congr_fun ?_
    (fun x (hx : 0 < x) ↦ (gamma_weight_mul_pow_mul_exp hx n).symm) measurableSet_Ioi
  have hkn : (-1 : ℝ) < k + (n : ℝ) - 1 := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hlam : 0 < s + θ⁻¹ := by linarith
  have hkernel : IntegrableOn
      (fun x : ℝ ↦ x ^ (k + (n : ℝ) - 1) * Real.exp (-((s + θ⁻¹) * x))) (Ioi 0) := by
    simpa only [Real.rpow_one, neg_mul] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (s := k + (n : ℝ) - 1)
        (b := s + θ⁻¹) hkn one_pos hlam
  exact hkernel.const_mul _

/-- For `0 < k`, `0 < θ`, `-(θ⁻¹) < s`, and `n : ℕ`, the Laplace-power expectation under
`gammaScaleMeasure k θ` is
`(Real.Gamma (k + n) / Real.Gamma k) * θ ^ n / (1 + s * θ) ^ (k + n)`. -/
theorem integral_pow_mul_exp_gammaScaleMeasure {k θ s : ℝ} (hk : 0 < k) (hθ : 0 < θ)
    (hs : -θ⁻¹ < s) (n : ℕ) :
    ∫ x, x ^ n * Real.exp (-(s * x)) ∂gammaScaleMeasure k θ =
      (Real.Gamma (k + n) / Real.Gamma k) * θ ^ n / (1 + s * θ) ^ (k + n) := by
  have hlam : 0 < s + θ⁻¹ := by linarith
  have hkn : 0 < k + (n : ℝ) := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have h1s : 0 < 1 + s * θ := by
    have hmul := mul_lt_mul_of_pos_right hs hθ
    rw [neg_mul, inv_mul_cancel₀ hθ.ne'] at hmul
    linarith
  rw [gammaScaleMeasure_def,
    TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi hk (inv_pos.mpr hθ),
    setIntegral_congr_fun measurableSet_Ioi (fun x (hx : 0 < x) ↦
      gamma_weight_mul_pow_mul_exp hx n),
    integral_const_mul, gamma_integral_rpow_mul_exp hlam hkn]
  have hsum : s + θ⁻¹ = (1 + s * θ) / θ := by field_simp; ring
  rw [hsum, Real.div_rpow h1s.le hθ.le, Real.rpow_add hθ, Real.rpow_natCast,
    Real.inv_rpow hθ.le]
  have hGk : Real.Gamma k ≠ 0 := (Real.Gamma_pos_of_pos hk).ne'
  have hθk : θ ^ k ≠ 0 := (Real.rpow_pos_of_pos hθ k).ne'
  have hθn : θ ^ n ≠ 0 := (pow_pos hθ n).ne'
  have h1s_pow : (1 + s * θ) ^ (k + (n : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos h1s _).ne'
  field_simp

/-- The `n = 1` specialization of `integral_pow_mul_exp_gammaScaleMeasure`:
`∫ x, x * Real.exp (-(s * x)) ∂gammaScaleMeasure k θ = k * θ / (1 + s * θ) ^ (k + 1)`. -/
theorem integral_id_mul_exp_gammaScaleMeasure {k θ s : ℝ} (hk : 0 < k) (hθ : 0 < θ)
    (hs : -θ⁻¹ < s) :
    ∫ x, x * Real.exp (-(s * x)) ∂gammaScaleMeasure k θ = k * θ / (1 + s * θ) ^ (k + 1) := by
  have h := integral_pow_mul_exp_gammaScaleMeasure hk hθ hs 1
  simp only [pow_one, Nat.cast_one] at h
  rw [h, gamma_add_one_div_gamma hk]

/-- The `n = 2` specialization of `integral_pow_mul_exp_gammaScaleMeasure`:
`∫ x, x ^ 2 * Real.exp (-(s * x)) ∂gammaScaleMeasure k θ =`
`k * (k + 1) * θ ^ 2 / (1 + s * θ) ^ (k + 2)`. -/
theorem integral_sq_mul_exp_gammaScaleMeasure {k θ s : ℝ} (hk : 0 < k) (hθ : 0 < θ)
    (hs : -θ⁻¹ < s) :
    ∫ x, x ^ 2 * Real.exp (-(s * x)) ∂gammaScaleMeasure k θ =
      k * (k + 1) * θ ^ 2 / (1 + s * θ) ^ (k + 2) := by
  have h := integral_pow_mul_exp_gammaScaleMeasure hk hθ hs 2
  norm_num only [Nat.cast_ofNat] at h
  rw [h, gamma_add_two_div_gamma hk]

section LaplacePushforward

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ} {k θ s : ℝ}

/-- Pushforward integrability of `ω ↦ X ω ^ n * Real.exp (-(s * X ω))` when
`Measure.map X μ = gammaScaleMeasure k θ` (`0 < k`, `0 < θ`, `-θ⁻¹ < s`). -/
theorem integrable_pow_mul_exp_of_map_eq_gammaScaleMeasure (hk : 0 < k) (hθ : 0 < θ)
    (hs : -θ⁻¹ < s) (hX : Measure.map X μ = gammaScaleMeasure k θ) (n : ℕ) :
    Integrable (fun ω ↦ X ω ^ n * Real.exp (-(s * X ω))) μ := by
  have hXm := aemeasurable_of_map_eq_gammaScaleMeasure hk hθ hX
  have hint := integrable_pow_mul_exp_gammaScaleMeasure hk hθ hs n
  rw [← hX] at hint
  exact hint.comp_aemeasurable hXm

/-- Pushforward integrability of `ω ↦ X ω * Real.exp (-(s * X ω))` when
`Measure.map X μ = gammaScaleMeasure k θ` (`0 < k`, `0 < θ`, `-θ⁻¹ < s`). -/
theorem integrable_mul_exp_of_map_eq_gammaScaleMeasure (hk : 0 < k) (hθ : 0 < θ)
    (hs : -θ⁻¹ < s) (hX : Measure.map X μ = gammaScaleMeasure k θ) :
    Integrable (fun ω ↦ X ω * Real.exp (-(s * X ω))) μ := by
  simpa only [pow_one] using integrable_pow_mul_exp_of_map_eq_gammaScaleMeasure hk hθ hs hX 1

/-- Pushforward integrability of `ω ↦ X ω ^ 2 * Real.exp (-(s * X ω))` when
`Measure.map X μ = gammaScaleMeasure k θ` (`0 < k`, `0 < θ`, `-θ⁻¹ < s`). -/
theorem integrable_sq_mul_exp_of_map_eq_gammaScaleMeasure (hk : 0 < k) (hθ : 0 < θ)
    (hs : -θ⁻¹ < s) (hX : Measure.map X μ = gammaScaleMeasure k θ) :
    Integrable (fun ω ↦ X ω ^ 2 * Real.exp (-(s * X ω))) μ :=
  integrable_pow_mul_exp_of_map_eq_gammaScaleMeasure hk hθ hs hX 2

/-- Pushforward Laplace-power identity for a real random variable with law
`gammaScaleMeasure k θ` (`0 < k`, `0 < θ`, `-θ⁻¹ < s`). -/
theorem integral_pow_mul_exp_of_map_eq_gammaScaleMeasure (hk : 0 < k) (hθ : 0 < θ)
    (hs : -θ⁻¹ < s) (hX : Measure.map X μ = gammaScaleMeasure k θ) (n : ℕ) :
    ∫ ω, X ω ^ n * Real.exp (-(s * X ω)) ∂μ =
      (Real.Gamma (k + n) / Real.Gamma k) * θ ^ n / (1 + s * θ) ^ (k + n) := by
  have hXm := aemeasurable_of_map_eq_gammaScaleMeasure hk hθ hX
  have hid := integral_pow_mul_exp_gammaScaleMeasure hk hθ hs n
  rw [← hX, integral_map hXm (by fun_prop)] at hid
  exact hid

/-- Pushforward `n = 1` Laplace-power identity for a real random variable with law
`gammaScaleMeasure k θ`:
`∫ ω, X ω * Real.exp (-(s * X ω)) ∂μ = k * θ / (1 + s * θ) ^ (k + 1)`. -/
theorem integral_mul_exp_of_map_eq_gammaScaleMeasure (hk : 0 < k) (hθ : 0 < θ)
    (hs : -θ⁻¹ < s) (hX : Measure.map X μ = gammaScaleMeasure k θ) :
    ∫ ω, X ω * Real.exp (-(s * X ω)) ∂μ = k * θ / (1 + s * θ) ^ (k + 1) := by
  have hXm := aemeasurable_of_map_eq_gammaScaleMeasure hk hθ hX
  have hid := integral_id_mul_exp_gammaScaleMeasure hk hθ hs
  rw [← hX, integral_map hXm (by fun_prop)] at hid
  exact hid

/-- Pushforward `n = 2` Laplace-power identity for a real random variable with law
`gammaScaleMeasure k θ`:
`∫ ω, X ω ^ 2 * Real.exp (-(s * X ω)) ∂μ = k * (k + 1) * θ ^ 2 / (1 + s * θ) ^ (k + 2)`. -/
theorem integral_sq_mul_exp_of_map_eq_gammaScaleMeasure (hk : 0 < k) (hθ : 0 < θ)
    (hs : -θ⁻¹ < s) (hX : Measure.map X μ = gammaScaleMeasure k θ) :
    ∫ ω, X ω ^ 2 * Real.exp (-(s * X ω)) ∂μ =
      k * (k + 1) * θ ^ 2 / (1 + s * θ) ^ (k + 2) := by
  have hXm := aemeasurable_of_map_eq_gammaScaleMeasure hk hθ hX
  have hid := integral_sq_mul_exp_gammaScaleMeasure hk hθ hs
  rw [← hX, integral_map hXm (by fun_prop)] at hid
  exact hid

end LaplacePushforward

end LaplacePower

/-! ### Section 3: Third and Fourth Central Moments and Variance-Power Asymptotics -/

section CentralMoments

/-- The third central moment of `gammaScaleMeasure k θ` (`0 < k`, `0 < θ`) is `2 * k * θ ^ 3`. -/
theorem centralMoment_three_gammaScaleMeasure {k θ : ℝ} (hk : 0 < k) (hθ : 0 < θ) :
    centralMoment id 3 (gammaScaleMeasure k θ) = 2 * k * θ ^ 3 := by
  have hprob : IsProbabilityMeasure (gammaScaleMeasure k θ) :=
    isProbabilityMeasure_gammaScaleMeasure hk hθ
  rw [centralMoment_three_eq (memLp_id_gammaScaleMeasure hk hθ 3)]
  simp only [moment_def, Pi.pow_apply, id_eq, pow_one]
  rw [integral_pow_three_gammaScaleMeasure hk hθ, integral_sq_gammaScaleMeasure hk hθ,
    integral_id_gammaScaleMeasure hk hθ]
  ring

/-- The fourth central moment of `gammaScaleMeasure k θ` (`0 < k`, `0 < θ`) is
`(3 + 6 / k) * k ^ 2 * θ ^ 4`. -/
theorem centralMoment_four_gammaScaleMeasure {k θ : ℝ} (hk : 0 < k) (hθ : 0 < θ) :
    centralMoment id 4 (gammaScaleMeasure k θ) = (3 + 6 / k) * k ^ 2 * θ ^ 4 := by
  have hprob : IsProbabilityMeasure (gammaScaleMeasure k θ) :=
    isProbabilityMeasure_gammaScaleMeasure hk hθ
  rw [centralMoment_four_eq (memLp_id_gammaScaleMeasure hk hθ 4)]
  simp only [moment_def, Pi.pow_apply, id_eq, pow_one]
  rw [integral_pow_four_gammaScaleMeasure hk hθ, integral_pow_three_gammaScaleMeasure hk hθ,
    integral_sq_gammaScaleMeasure hk hθ, integral_id_gammaScaleMeasure hk hθ]
  have hk0 : k ≠ 0 := hk.ne'
  field_simp
  ring

/-- Exact variance-power representation of the third central moment of `gammaScaleMeasure k θ`
(`0 < k`, `0 < θ`):
`centralMoment id 3 (gammaScaleMeasure k θ) =`
`(2 / Real.sqrt k) * Var[id; gammaScaleMeasure k θ] ^ (3 / 2 : ℝ)`. -/
theorem centralMoment_three_gammaScaleMeasure_eq_mul_variance_rpow {k θ : ℝ} (hk : 0 < k)
    (hθ : 0 < θ) :
    centralMoment id 3 (gammaScaleMeasure k θ) =
      (2 / Real.sqrt k) * (Var[id; gammaScaleMeasure k θ]) ^ (3 / 2 : ℝ) := by
  rw [centralMoment_three_gammaScaleMeasure hk hθ, variance_id_gammaScaleMeasure hk hθ,
    Real.mul_rpow hk.le (sq_nonneg θ),
    show k ^ (3 / 2 : ℝ) = k * Real.sqrt k by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hk, Real.rpow_one,
        Real.sqrt_eq_rpow],
    show (θ ^ 2) ^ (3 / 2 : ℝ) = θ ^ 3 by
      rw [← Real.rpow_natCast θ 2, ← Real.rpow_mul hθ.le]
      norm_num]
  have hsk : Real.sqrt k ≠ 0 := (Real.sqrt_pos.mpr hk).ne'
  field_simp

/-- Exact variance-power representation of the fourth central moment of `gammaScaleMeasure k θ`
(`0 < k`, `0 < θ`):
`centralMoment id 4 (gammaScaleMeasure k θ) = (3 + 6 / k) * Var[id; gammaScaleMeasure k θ] ^ 2`. -/
theorem centralMoment_four_gammaScaleMeasure_eq_mul_variance_sq {k θ : ℝ} (hk : 0 < k)
    (hθ : 0 < θ) :
    centralMoment id 4 (gammaScaleMeasure k θ) =
      (3 + 6 / k) * (Var[id; gammaScaleMeasure k θ]) ^ 2 := by
  rw [centralMoment_four_gammaScaleMeasure hk hθ, variance_id_gammaScaleMeasure hk hθ]
  ring

/-- Nonnegativity of the third central moment of `gammaScaleMeasure k θ` (`0 < k`, `0 < θ`). -/
theorem centralMoment_three_gammaScaleMeasure_nonneg {k θ : ℝ} (hk : 0 < k) (hθ : 0 < θ) :
    0 ≤ centralMoment id 3 (gammaScaleMeasure k θ) := by
  rw [centralMoment_three_gammaScaleMeasure hk hθ]
  positivity

/-- Nonnegativity of the fourth central moment of `gammaScaleMeasure k θ` (`0 < k`, `0 < θ`). -/
theorem centralMoment_four_gammaScaleMeasure_nonneg {k θ : ℝ} (hk : 0 < k) (hθ : 0 < θ) :
    0 ≤ centralMoment id 4 (gammaScaleMeasure k θ) := by
  rw [centralMoment_four_gammaScaleMeasure hk hθ]
  positivity

/-- Uniform bound on the third central moment of `gammaScaleMeasure k θ` for all `k ≥ k₀ > 0`
and all `θ > 0`, in terms of `(Var[id; gammaScaleMeasure k θ]) ^ (3 / 2 : ℝ)`. -/
theorem norm_centralMoment_three_gammaScaleMeasure_le {k₀ k θ : ℝ} (hk₀ : 0 < k₀) (hk : k₀ ≤ k)
    (hθ : 0 < θ) :
    ‖centralMoment id 3 (gammaScaleMeasure k θ)‖ ≤
      (2 / Real.sqrt k₀) * ‖(Var[id; gammaScaleMeasure k θ]) ^ (3 / 2 : ℝ)‖ := by
  have hkpos : 0 < k := lt_of_lt_of_le hk₀ hk
  have hvar_nn : 0 ≤ (Var[id; gammaScaleMeasure k θ]) ^ (3 / 2 : ℝ) :=
    Real.rpow_nonneg (variance_nonneg _ _) _
  rw [Real.norm_of_nonneg (centralMoment_three_gammaScaleMeasure_nonneg hkpos hθ),
    Real.norm_of_nonneg hvar_nn,
    centralMoment_three_gammaScaleMeasure_eq_mul_variance_rpow hkpos hθ]
  refine mul_le_mul_of_nonneg_right ?_ hvar_nn
  exact div_le_div_of_nonneg_left zero_le_two (Real.sqrt_pos.mpr hk₀) (Real.sqrt_le_sqrt hk)

/-- Uniform upper bound (without norms) on the third central moment of `gammaScaleMeasure k θ`
for all `k ≥ k₀ > 0` and all `θ > 0`. -/
theorem centralMoment_three_gammaScaleMeasure_le {k₀ k θ : ℝ} (hk₀ : 0 < k₀) (hk : k₀ ≤ k)
    (hθ : 0 < θ) :
    centralMoment id 3 (gammaScaleMeasure k θ) ≤
      (2 / Real.sqrt k₀) * (Var[id; gammaScaleMeasure k θ]) ^ (3 / 2 : ℝ) := by
  have hkpos : 0 < k := lt_of_lt_of_le hk₀ hk
  have hvar_nn : 0 ≤ (Var[id; gammaScaleMeasure k θ]) ^ (3 / 2 : ℝ) :=
    Real.rpow_nonneg (variance_nonneg _ _) _
  have h := norm_centralMoment_three_gammaScaleMeasure_le hk₀ hk hθ
  rwa [Real.norm_of_nonneg (centralMoment_three_gammaScaleMeasure_nonneg hkpos hθ),
    Real.norm_of_nonneg hvar_nn] at h

/-- Uniform bound on the fourth central moment of `gammaScaleMeasure k θ` for all `k ≥ k₀ > 0`
and all `θ > 0`, in terms of `(Var[id; gammaScaleMeasure k θ]) ^ 2`. -/
theorem norm_centralMoment_four_gammaScaleMeasure_le {k₀ k θ : ℝ} (hk₀ : 0 < k₀) (hk : k₀ ≤ k)
    (hθ : 0 < θ) :
    ‖centralMoment id 4 (gammaScaleMeasure k θ)‖ ≤
      (3 + 6 / k₀) * ‖(Var[id; gammaScaleMeasure k θ]) ^ 2‖ := by
  have hkpos : 0 < k := lt_of_lt_of_le hk₀ hk
  have hvar_nn : 0 ≤ (Var[id; gammaScaleMeasure k θ]) ^ 2 := sq_nonneg _
  rw [Real.norm_of_nonneg (centralMoment_four_gammaScaleMeasure_nonneg hkpos hθ),
    Real.norm_of_nonneg hvar_nn,
    centralMoment_four_gammaScaleMeasure_eq_mul_variance_sq hkpos hθ]
  refine mul_le_mul_of_nonneg_right ?_ hvar_nn
  gcongr

/-- Uniform upper bound (without norms) on the fourth central moment of `gammaScaleMeasure k θ`
for all `k ≥ k₀ > 0` and all `θ > 0`. -/
theorem centralMoment_four_gammaScaleMeasure_le {k₀ k θ : ℝ} (hk₀ : 0 < k₀) (hk : k₀ ≤ k)
    (hθ : 0 < θ) :
    centralMoment id 4 (gammaScaleMeasure k θ) ≤
      (3 + 6 / k₀) * (Var[id; gammaScaleMeasure k θ]) ^ 2 := by
  have hkpos : 0 < k := lt_of_lt_of_le hk₀ hk
  have h := norm_centralMoment_four_gammaScaleMeasure_le hk₀ hk hθ
  rwa [Real.norm_of_nonneg (centralMoment_four_gammaScaleMeasure_nonneg hkpos hθ),
    Real.norm_of_nonneg (sq_nonneg _)] at h

/-- For any fixed `k > 0`, the third central moment of `gammaScaleMeasure k θ` is
`O(Var[id; gammaScaleMeasure k θ] ^ (3 / 2 : ℝ))` as `θ → 0⁺`. -/
theorem isBigO_centralMoment_three_gammaScaleMeasure {k : ℝ} (hk : 0 < k) :
    (fun θ ↦ centralMoment id 3 (gammaScaleMeasure k θ)) =O[𝓝[>] 0]
      fun θ ↦ (Var[id; gammaScaleMeasure k θ]) ^ (3 / 2 : ℝ) := by
  refine Asymptotics.IsBigO.of_bound (2 / Real.sqrt k) ?_
  filter_upwards [self_mem_nhdsWithin] with θ (hθ : 0 < θ)
  exact norm_centralMoment_three_gammaScaleMeasure_le hk le_rfl hθ

/-- For any fixed `k > 0`, the fourth central moment of `gammaScaleMeasure k θ` is
`O(Var[id; gammaScaleMeasure k θ] ^ 2)` as `θ → 0⁺`. -/
theorem isBigO_centralMoment_four_gammaScaleMeasure {k : ℝ} (hk : 0 < k) :
    (fun θ ↦ centralMoment id 4 (gammaScaleMeasure k θ)) =O[𝓝[>] 0]
      fun θ ↦ (Var[id; gammaScaleMeasure k θ]) ^ 2 := by
  refine Asymptotics.IsBigO.of_bound (3 + 6 / k) ?_
  filter_upwards [self_mem_nhdsWithin] with θ (hθ : 0 < θ)
  exact norm_centralMoment_four_gammaScaleMeasure_le hk le_rfl hθ

section CentralMomentPushforward

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ} {k θ : ℝ}

/-- Central moments of any order `p : ℕ` transfer along `Measure.map X μ = gammaScaleMeasure k θ`
(`0 < k`, `0 < θ`). -/
theorem centralMoment_of_map_eq_gammaScaleMeasure (hk : 0 < k) (hθ : 0 < θ)
    (hX : Measure.map X μ = gammaScaleMeasure k θ) (p : ℕ) :
    centralMoment X p μ = centralMoment id p (gammaScaleMeasure k θ) := by
  have hXm := aemeasurable_of_map_eq_gammaScaleMeasure hk hθ hX
  have hmean : ∫ ω, X ω ∂μ = ∫ x, x ∂gammaScaleMeasure k θ := by
    rw [← hX, ← integral_map (f := fun x : ℝ ↦ x) hXm aestronglyMeasurable_id]
  simp only [centralMoment, Pi.pow_apply, Pi.sub_apply, id_eq, hmean]
  rw [← hX]
  exact (integral_map (f := fun x : ℝ ↦ (x - ∫ y, y ∂Measure.map X μ) ^ p) hXm
    (by fun_prop)).symm

/-- The third central moment of a real random variable with law `gammaScaleMeasure k θ`
(`0 < k`, `0 < θ`) is `2 * k * θ ^ 3`. -/
theorem centralMoment_three_of_map_eq_gammaScaleMeasure (hk : 0 < k) (hθ : 0 < θ)
    (hX : Measure.map X μ = gammaScaleMeasure k θ) :
    centralMoment X 3 μ = 2 * k * θ ^ 3 := by
  rw [centralMoment_of_map_eq_gammaScaleMeasure hk hθ hX 3,
    centralMoment_three_gammaScaleMeasure hk hθ]

/-- The fourth central moment of a real random variable with law `gammaScaleMeasure k θ`
(`0 < k`, `0 < θ`) is `(3 + 6 / k) * k ^ 2 * θ ^ 4`. -/
theorem centralMoment_four_of_map_eq_gammaScaleMeasure (hk : 0 < k) (hθ : 0 < θ)
    (hX : Measure.map X μ = gammaScaleMeasure k θ) :
    centralMoment X 4 μ = (3 + 6 / k) * k ^ 2 * θ ^ 4 := by
  rw [centralMoment_of_map_eq_gammaScaleMeasure hk hθ hX 4,
    centralMoment_four_gammaScaleMeasure hk hθ]

/-- Exact variance-power representation of the third central moment for a real random variable with
law `gammaScaleMeasure k θ` (`0 < k`, `0 < θ`). -/
theorem centralMoment_three_of_map_eq_gammaScaleMeasure_eq_mul_variance_rpow (hk : 0 < k)
    (hθ : 0 < θ) (hX : Measure.map X μ = gammaScaleMeasure k θ) :
    centralMoment X 3 μ = (2 / Real.sqrt k) * (Var[X; μ]) ^ (3 / 2 : ℝ) := by
  have hXm := aemeasurable_of_map_eq_gammaScaleMeasure hk hθ hX
  rw [centralMoment_of_map_eq_gammaScaleMeasure hk hθ hX 3, ← variance_id_map hXm, hX,
    centralMoment_three_gammaScaleMeasure_eq_mul_variance_rpow hk hθ]

/-- Exact variance-power representation of the fourth central moment for a real random variable with
law `gammaScaleMeasure k θ` (`0 < k`, `0 < θ`). -/
theorem centralMoment_four_of_map_eq_gammaScaleMeasure_eq_mul_variance_sq (hk : 0 < k)
    (hθ : 0 < θ) (hX : Measure.map X μ = gammaScaleMeasure k θ) :
    centralMoment X 4 μ = (3 + 6 / k) * (Var[X; μ]) ^ 2 := by
  have hXm := aemeasurable_of_map_eq_gammaScaleMeasure hk hθ hX
  rw [centralMoment_of_map_eq_gammaScaleMeasure hk hθ hX 4, ← variance_id_map hXm, hX,
    centralMoment_four_gammaScaleMeasure_eq_mul_variance_sq hk hθ]

/-- Uniform bound on the third central moment for any real random variable with law
`gammaScaleMeasure k θ`, for `0 < k₀ ≤ k` and `0 < θ`. -/
theorem norm_centralMoment_three_le_of_map_eq_gammaScaleMeasure {k₀ : ℝ} (hk₀ : 0 < k₀)
    (hk : k₀ ≤ k) (hθ : 0 < θ) (hX : Measure.map X μ = gammaScaleMeasure k θ) :
    ‖centralMoment X 3 μ‖ ≤ (2 / Real.sqrt k₀) * ‖(Var[X; μ]) ^ (3 / 2 : ℝ)‖ := by
  have hkpos : 0 < k := lt_of_lt_of_le hk₀ hk
  have hXm := aemeasurable_of_map_eq_gammaScaleMeasure hkpos hθ hX
  rw [centralMoment_of_map_eq_gammaScaleMeasure hkpos hθ hX 3, ← variance_id_map hXm, hX]
  exact norm_centralMoment_three_gammaScaleMeasure_le hk₀ hk hθ

/-- Uniform bound on the fourth central moment for any real random variable with law
`gammaScaleMeasure k θ`, for `0 < k₀ ≤ k` and `0 < θ`. -/
theorem norm_centralMoment_four_le_of_map_eq_gammaScaleMeasure {k₀ : ℝ} (hk₀ : 0 < k₀)
    (hk : k₀ ≤ k) (hθ : 0 < θ) (hX : Measure.map X μ = gammaScaleMeasure k θ) :
    ‖centralMoment X 4 μ‖ ≤ (3 + 6 / k₀) * ‖(Var[X; μ]) ^ 2‖ := by
  have hkpos : 0 < k := lt_of_lt_of_le hk₀ hk
  have hXm := aemeasurable_of_map_eq_gammaScaleMeasure hkpos hθ hX
  rw [centralMoment_of_map_eq_gammaScaleMeasure hkpos hθ hX 4, ← variance_id_map hXm, hX]
  exact norm_centralMoment_four_gammaScaleMeasure_le hk₀ hk hθ

end CentralMomentPushforward

end CentralMoments

end Papers.arxiv_2506_10724
