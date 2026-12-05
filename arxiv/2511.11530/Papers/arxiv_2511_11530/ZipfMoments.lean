module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marta Pérez-Casany, Ariel Duarte-López, and
   Jordi Valero, "Exploring the Zipf Distribution Through the Lens of Mixtures", arXiv:2511.11530
   (v1), https://arxiv.org/abs/2511.11530v1. Original paper copyright (c) 2025 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2511_11530/README.md.
-/

public import TauCeti.Probability.Distributions.Zipf.Moments

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.NumberTheory.LSeries.Dirichlet
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# Section 2.1–2.2: PMF, Parameter Space, Concentration, Moments, Mean, and Variance of Zipf

Formalization of Sections 2.1 and 2.2 of Marta Pérez-Casany, Ariel
Duarte-López, and Jordi Valero, *Exploring the Zipf Distribution Through the Lens of Mixtures*
(`arXiv:2511.11530v1`), using `TauCeti.Probability.zipfMeasure` as the canonical carrier on `ℕ`.

## Main declarations

- **PMF, parameter space, log-log affine identity, and concentration (Section 2.1)**:
  - `Papers.arxiv_2511_11530.eq_zipfMeasure_iff`,
    `Papers.arxiv_2511_11530.map_eq_zipfMeasure_iff`,
    `Papers.arxiv_2511_11530.zipf_pmf_eq`, `Papers.arxiv_2511_11530.zipf_pmf_pos`,
    `Papers.arxiv_2511_11530.zipf_pmf_pos_iff`, `Papers.arxiv_2511_11530.zipf_pmf_zero`,
    `Papers.arxiv_2511_11530.isProbabilityMeasure_zipf`,
    `Papers.arxiv_2511_11530.isProbabilityMeasure_zipf_iff`:
    measure and random-variable pushforward characterizations, PMF formula
    `(zipfMeasure α).real {x} = (x : ℝ) ^ (-α) / (riemannZeta α).re` (for all `x`, positive iff
    `1 ≤ x`, and `0` at `x = 0`), and probability normalization iff `1 < α`.
  - `Papers.arxiv_2511_11530.summable_zipf_kernel_iff`,
    `Papers.arxiv_2511_11530.hasSum_zipf_kernel`:
    exact parameter domain `(1, ∞)` where the kernel `x ↦ (x + 1) ^ (-α)` sums to
    `(riemannZeta α).re`.
  - `Papers.arxiv_2511_11530.zipf_log_pmf_eq`,
    `Papers.arxiv_2511_11530.one_lt_riemannZeta_re_of_one_lt`,
    `Papers.arxiv_2511_11530.zipf_log_pmf_one_ne_log_riemannZeta`,
    `Papers.arxiv_2511_11530.zipf_two_log_intercept_counterexample`,
    `Papers.arxiv_2511_11530.riemannZeta_re_strictAntiOn`,
    `Papers.arxiv_2511_11530.zipf_pmf_one_strictMonoOn`,
    `Papers.arxiv_2511_11530.zipf_Iic_strictMonoOn`,
    `Papers.arxiv_2511_11530.zipf_Ioi_strictAntiOn`: log-log affine law, sign of the intercept at
    `x = 1` with concrete witness at `α = 2`, strict antitonicity of `(riemannZeta ·).re`,
    low-value concentration at `x = 1` and on every initial segment `Set.Iic k` (`1 ≤ k`), and
    tail concentration on `Set.Ioi k`.
- **Moments, mean, and variance (Section 2.2)**:
  - `Papers.arxiv_2511_11530.zipf_moment_integrable_iff`,
    `Papers.arxiv_2511_11530.zipf_moment_natCast_integrable_iff`,
    `Papers.arxiv_2511_11530.zipf_moment_eq`,
    `Papers.arxiv_2511_11530.zipf_moment_natCast_eq`,
    `Papers.arxiv_2511_11530.zipf_moment_hasSum`:
    `k`-th moment threshold `(k : ℝ) + 1 < α`, series representation, and closed form
    `(riemannZeta (α - k)).re / (riemannZeta α).re`.
  - `Papers.arxiv_2511_11530.zipf_mean_integrable_iff`,
    `Papers.arxiv_2511_11530.zipf_mean_natCast_integrable_iff`,
    `Papers.arxiv_2511_11530.zipf_mean_eq`,
    `Papers.arxiv_2511_11530.zipf_mean_natCast_eq`:
    first-moment threshold `2 < α` and mean formula.
  - `Papers.arxiv_2511_11530.zipf_var_finite_iff`,
    `Papers.arxiv_2511_11530.zipf_var_natCast_finite_iff`,
    `Papers.arxiv_2511_11530.zipf_var_eq_second_moment_sub_mean_sq`,
    `Papers.arxiv_2511_11530.zipf_var_eq`,
    `Papers.arxiv_2511_11530.zipf_var_natCast_eq`:
    finite-variance threshold `3 < α`, second-moment minus mean-squared decomposition, and
    single-fraction variance formula.

## Source correspondence

- `template.tex` (`arXiv:2511.11530v1`, Section 2
  `\label{section_zipf}`, lines 143–178):
  - Eq. (1) `\label{eqn_zipf_pmf}` & parameter space (lines 147–150): `eq_zipfMeasure_iff`,
    `map_eq_zipfMeasure_iff`, `zipf_pmf_eq`, `zipf_pmf_pos`, `zipf_pmf_pos_iff`, `zipf_pmf_zero`,
    `isProbabilityMeasure_zipf`, `isProbabilityMeasure_zipf_iff`, `summable_zipf_kernel_iff`,
    `hasSum_zipf_kernel`.
  - Log-log identity & concentration (line 155): `zipf_log_pmf_eq`, `riemannZeta_re_strictAntiOn`,
    `zipf_pmf_one_strictMonoOn`, `zipf_Iic_strictMonoOn`, `zipf_Ioi_strictAntiOn`.
  - Eq. (2) `\label{eq:zipfmoment}` (lines 166–169): `zipf_moment_integrable_iff`,
    `zipf_moment_natCast_integrable_iff`, `zipf_moment_eq`, `zipf_moment_natCast_eq`,
    `zipf_moment_hasSum`.
  - Eq. (3) `\label{eq:zipfE}` (lines 171–173): `zipf_mean_integrable_iff`,
    `zipf_mean_natCast_integrable_iff`, `zipf_mean_eq`, `zipf_mean_natCast_eq`.
  - Eq. (4) `\label{eq:zipfVar}` (lines 176–178): `zipf_var_finite_iff`,
    `zipf_var_natCast_finite_iff`, `zipf_var_eq_second_moment_sub_mean_sq`, `zipf_var_eq`,
    `zipf_var_natCast_eq`.

## Formalization notes

- **Log-log intercept sign (`arXiv:2511.11530v1`, line 155)**: The prose states that taking
  logarithms of `\label{eqn_zipf_pmf}` produces a straight line in log-log scale with slope `-α`
  and intercept `log(ζ(α))`. Because `P(X = x) = x ^ (-α) / ζ(α)`, the logarithm is
  `log P(X = x) = -α * log x - log(ζ(α))`, so the intercept at `log x = 0` (`x = 1`) is
  `-log(ζ(α)) < 0`, rather than `+log(ζ(α)) > 0`. See `zipf_log_pmf_eq`,
  `zipf_log_pmf_one_ne_log_riemannZeta`, and `zipf_two_log_intercept_counterexample`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Real Set TauCeti.Probability
open scoped ENNReal Topology

namespace Papers.arxiv_2511_11530

/-! ### Eq. (1): PMF, Parameter Space, Log-Log Form, and Concentration -/

/-- Characterization of `zipfMeasure α` (Section 2, Eq. `(1)`): for `1 < α`, a measure `μ` on
`ℕ` equals `zipfMeasure α` if and only if `μ {0} = 0` and its real singleton masses at `1 ≤ x`
equal `(x : ℝ) ^ (-α) / (riemannZeta α).re`. -/
theorem eq_zipfMeasure_iff {α : ℝ} (hα : 1 < α) (μ : Measure ℕ) :
    μ = zipfMeasure α ↔
      μ {0} = 0 ∧ ∀ x : ℕ, 1 ≤ x → μ.real {x} = (x : ℝ) ^ (-α) / (riemannZeta α).re := by
  have hprob := isProbabilityMeasure_zipfMeasure hα
  constructor
  · rintro rfl
    refine ⟨?_, fun x _ ↦ by rw [zipfMeasure_real_singleton hα, zipfWeightReal_def]⟩
    have h0_real : (zipfMeasure α).real {0} = 0 := by simp [Measure.real]
    rwa [Measure.real, ENNReal.toReal_eq_zero_iff, or_iff_left (measure_ne_top _ _)] at h0_real
  · rintro ⟨h0, hpmf⟩
    refine Measure.ext_of_singleton fun k ↦ ?_
    rcases eq_or_ne k 0 with rfl | hk
    · have hz0 : (zipfMeasure α) {0} = 0 := by
        have h0_real : (zipfMeasure α).real {0} = 0 := by simp [Measure.real]
        rwa [Measure.real, ENNReal.toReal_eq_zero_iff, or_iff_left (measure_ne_top _ _)] at h0_real
      rw [h0, hz0]
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
      have hreal : μ.real {k} = (zipfMeasure α).real {k} := by
        rw [hpmf k hk1, zipfMeasure_real_singleton hα, zipfWeightReal_def]
      have hpos : 0 < μ.real {k} := by
        rw [hreal, zipfMeasure_real_singleton hα, zipfWeightReal_pos_iff hα]
        exact Nat.pos_iff_ne_zero.mp hk1
      have hne_top : μ {k} ≠ ⊤ := by
        intro htop
        rw [Measure.real, htop, ENNReal.toReal_top] at hpos
        exact lt_irrefl 0 hpos
      exact (ENNReal.toReal_eq_toReal_iff' hne_top (measure_ne_top _ _)).mp hreal

/-- Characterization of a Zipf-distributed `ℕ`-valued random variable `X` on `(Ω, ℙ)` (Section
2.1, Eq. `(1)`): for `1 < α`, `ℙ.map X = zipfMeasure α` if and only if `X ≠ 0` almost surely and
`ℙ.real {ω | X ω = x} = (x : ℝ) ^ (-α) / (riemannZeta α).re` for all `1 ≤ x`. -/
theorem map_eq_zipfMeasure_iff {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {α : ℝ} (hα : 1 < α) {X : Ω → ℕ} (hX : Measurable X) :
    ℙ.map X = zipfMeasure α ↔
      (∀ᵐ ω ∂ℙ, X ω ≠ 0) ∧
        ∀ x : ℕ, 1 ≤ x → ℙ.real {ω | X ω = x} = (x : ℝ) ^ (-α) / (riemannZeta α).re := by
  rw [eq_zipfMeasure_iff hα (ℙ.map X), Measure.map_apply hX (measurableSet_singleton 0)]
  have hpre : (X ⁻¹' ({0} : Set ℕ) : Set Ω) = {ω | ¬ (X ω ≠ 0)} := by
    ext ω
    simp
  refine and_congr ?_ (forall₂_congr fun x _ ↦ ?_)
  · rw [ae_iff, hpre]
  · rw [map_measureReal_apply hX (measurableSet_singleton x)]
    rfl

/-- For `1 < α`, the real singleton mass of `zipfMeasure α` at `x : ℕ` is
`(x : ℝ) ^ (-α) / (riemannZeta α).re` (equal to `0` at `x = 0`). -/
theorem zipf_pmf_eq {α : ℝ} (hα : 1 < α) (x : ℕ) :
    (zipfMeasure α).real {x} = (x : ℝ) ^ (-α) / (riemannZeta α).re := by
  rw [zipfMeasure_real_singleton hα, zipfWeightReal_def]

/-- For `1 < α` and `1 ≤ x`, the Zipf probability mass at `x` is strictly positive. -/
theorem zipf_pmf_pos {α : ℝ} (hα : 1 < α) {x : ℕ} (hx : 1 ≤ x) :
    0 < (zipfMeasure α).real {x} := by
  rw [zipfMeasure_real_singleton hα, zipfWeightReal_pos_iff hα]
  exact Nat.pos_iff_ne_zero.mp hx

/-- For `1 < α`, `zipfMeasure α` gives positive mass to `{x}` if and only if `1 ≤ x`. -/
theorem zipf_pmf_pos_iff {α : ℝ} (hα : 1 < α) (x : ℕ) :
    0 < (zipfMeasure α).real {x} ↔ 1 ≤ x := by
  rw [zipfMeasure_real_singleton hα, zipfWeightReal_pos_iff hα, Nat.one_le_iff_ne_zero]

/-- Every Zipf measure assigns zero real mass to `{0}`. -/
theorem zipf_pmf_zero (α : ℝ) : (zipfMeasure α).real {0} = 0 := by
  simp [Measure.real]

/-- For `1 < α`, `zipfMeasure α` is a probability measure on `ℕ`. -/
theorem isProbabilityMeasure_zipf {α : ℝ} (hα : 1 < α) : IsProbabilityMeasure (zipfMeasure α) :=
  isProbabilityMeasure_zipfMeasure hα

/-- Parameter-space characterization of `zipfMeasure α`: `zipfMeasure α` is a probability
measure on `ℕ` if and only if `1 < α`. -/
theorem isProbabilityMeasure_zipf_iff (α : ℝ) :
    IsProbabilityMeasure (zipfMeasure α) ↔ 1 < α := by
  refine ⟨fun h ↦ ?_, isProbabilityMeasure_zipf⟩
  by_contra hle
  have hzero := zipfMeasure_of_le_one (not_lt.mp hle)
  have huniv := h.measure_univ
  rw [hzero, FunLike.coe_zero, Pi.zero_apply] at huniv
  exact zero_ne_one huniv

/-- Parameter-space characterization: the unnormalized Zipf kernel `x ↦ (x + 1) ^ (-α)` is
summable if and only if `1 < α`. -/
theorem summable_zipf_kernel_iff (α : ℝ) :
    (Summable fun x : ℕ ↦ ((x + 1 : ℕ) : ℝ) ^ (-α)) ↔ 1 < α := by
  have h1 : (Summable fun x : ℕ ↦ ((x + 1 : ℕ) : ℝ) ^ (-α)) ↔
      Summable fun x : ℕ ↦ (x : ℝ) ^ (-α) := by
    simpa [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff (f := fun x : ℕ ↦ (x : ℝ) ^ (-α)) 1)
  rw [h1, Real.summable_nat_rpow]
  constructor <;> intro h <;> linarith

/-- For `1 < α`, the unnormalized Zipf kernel `x ↦ (x + 1) ^ (-α)` sums to
`(riemannZeta α).re`. -/
theorem hasSum_zipf_kernel {α : ℝ} (hα : 1 < α) :
    HasSum (fun x : ℕ ↦ ((x + 1 : ℕ) : ℝ) ^ (-α)) (riemannZeta α).re := by
  simpa [Nat.cast_add, Nat.cast_one] using TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re hα

/-- Log-log affine identity for `zipfMeasure α`: for `1 < α` and `1 ≤ x`,
`Real.log ((zipfMeasure α).real {x}) = -α * Real.log (x : ℝ) - Real.log (riemannZeta α).re`. -/
theorem zipf_log_pmf_eq {α : ℝ} (hα : 1 < α) {x : ℕ} (hx : 1 ≤ x) :
    Real.log ((zipfMeasure α).real {x}) = -α * Real.log (x : ℝ) - Real.log (riemannZeta α).re := by
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have hζ_pos : 0 < (riemannZeta α).re := riemannZeta_re_pos_of_one_lt hα
  rw [zipf_pmf_eq hα x, Real.log_div (Real.rpow_pos_of_pos hx_pos (-α)).ne' hζ_pos.ne',
    Real.log_rpow hx_pos]

/-- For `1 < α`, `(riemannZeta α).re` is strictly greater than `1`. -/
theorem one_lt_riemannZeta_re_of_one_lt {α : ℝ} (hα : 1 < α) : 1 < (riemannZeta α).re := by
  have hsum : HasSum (fun x : ℕ ↦ ((x + 1 : ℕ) : ℝ) ^ (-α)) (riemannZeta α).re :=
    hasSum_zipf_kernel hα
  have hsplit := hsum.tsum_eq.symm
  rw [hsum.summable.tsum_eq_zero_add] at hsplit
  have hpos : 0 < ∑' x : ℕ, ((x + 1 + 1 : ℕ) : ℝ) ^ (-α) := by
    refine ((summable_nat_add_iff 1).2 hsum.summable).tsum_pos
      (fun x ↦ Real.rpow_nonneg (by positivity) _) 0 ?_
    exact Real.rpow_pos_of_pos (by positivity) _
  have h0 : (((0 + 1 : ℕ) : ℝ) ^ (-α)) = 1 := by norm_num
  linarith

/-- Log-log intercept sign property: at `x = 1`, `Real.log ((zipfMeasure α).real {1})` equals
`-Real.log (riemannZeta α).re < 0`, which differs from `Real.log (riemannZeta α).re > 0` for
every `1 < α`. -/
theorem zipf_log_pmf_one_ne_log_riemannZeta {α : ℝ} (hα : 1 < α) :
    Real.log ((zipfMeasure α).real {1}) ≠ Real.log (riemannZeta α).re := by
  rw [zipf_log_pmf_eq hα le_rfl]
  have hlog_pos : 0 < Real.log (riemannZeta α).re :=
    Real.log_pos (one_lt_riemannZeta_re_of_one_lt hα)
  simp only [Nat.cast_one, Real.log_one, mul_zero, zero_sub]
  linarith

/-- Concrete log-log intercept counterexample at `α = 2`: the actual log-log intercept at `x = 1`
is `-Real.log (riemannZeta 2).re < 0`, not `Real.log (riemannZeta 2).re > 0`. -/
theorem zipf_two_log_intercept_counterexample :
    Real.log ((zipfMeasure 2).real {1}) = -Real.log (riemannZeta 2).re ∧
      Real.log ((zipfMeasure 2).real {1}) ≠ Real.log (riemannZeta 2).re := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  refine ⟨?_, zipf_log_pmf_one_ne_log_riemannZeta h2⟩
  simpa using zipf_log_pmf_eq h2 (x := 1) le_rfl

/-- On `(1, ∞)`, `α ↦ (riemannZeta α).re` is strictly decreasing. -/
theorem riemannZeta_re_strictAntiOn :
    StrictAntiOn (fun α : ℝ ↦ (riemannZeta α).re) (Set.Ioi 1) := by
  intro α₁ hα₁ α₂ hα₂ hlt
  have hs₁ := hasSum_zipf_kernel hα₁
  have hs₂ := hasSum_zipf_kernel hα₂
  dsimp only
  rw [← hs₁.tsum_eq, ← hs₂.tsum_eq]
  refine hs₂.summable.tsum_lt_tsum (fun n ↦ ?_) (i := 1) ?_ hs₁.summable
  · have hn : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  · have h2 : (1 : ℝ) < ((1 + 1 : ℕ) : ℝ) := by norm_num
    exact Real.rpow_lt_rpow_of_exponent_lt h2 (by linarith)

/-- Low-value concentration: as `α` increases on `(1, ∞)`, the probability mass
`(zipfMeasure α).real {1}` at `1` strictly increases. -/
theorem zipf_pmf_one_strictMonoOn :
    StrictMonoOn (fun α : ℝ ↦ (zipfMeasure α).real {1}) (Set.Ioi 1) := by
  intro α₁ hα₁ α₂ hα₂ hlt
  dsimp only
  simp only [zipf_pmf_eq hα₁ 1, zipf_pmf_eq hα₂ 1, Nat.cast_one, Real.one_rpow,
    one_div]
  exact inv_strictAnti₀ (riemannZeta_re_pos_of_one_lt hα₂)
    (riemannZeta_re_strictAntiOn hα₁ hα₂ hlt)

private lemma rpow_neg_cross_lt {x y α₁ α₂ : ℝ} (hx : 0 < x) (hxy : x < y) (hα : α₁ < α₂) :
    x ^ (-α₁) * y ^ (-α₂) < x ^ (-α₂) * y ^ (-α₁) := by
  have hy : 0 < y := hx.trans hxy
  have h1 : 1 < y / x := (one_lt_div hx).mpr hxy
  have h2 : 1 < (y / x) ^ (α₂ - α₁) := Real.one_lt_rpow h1 (sub_pos.mpr hα)
  rw [Real.div_rpow hy.le hx.le, one_lt_div (Real.rpow_pos_of_pos hx _)] at h2
  have h3 : x ^ (α₂ - α₁) * (x ^ (-α₂) * y ^ (-α₂)) <
      y ^ (α₂ - α₁) * (x ^ (-α₂) * y ^ (-α₂)) :=
    mul_lt_mul_of_pos_right h2
      (mul_pos (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos hy _))
  have hL : x ^ (α₂ - α₁) * (x ^ (-α₂) * y ^ (-α₂)) = x ^ (-α₁) * y ^ (-α₂) := by
    calc x ^ (α₂ - α₁) * (x ^ (-α₂) * y ^ (-α₂))
        = (x ^ (α₂ - α₁) * x ^ (-α₂)) * y ^ (-α₂) := by ring
      _ = x ^ ((α₂ - α₁) + (-α₂)) * y ^ (-α₂) := by rw [← Real.rpow_add hx]
      _ = x ^ (-α₁) * y ^ (-α₂) := by ring_nf
  have hR : y ^ (α₂ - α₁) * (x ^ (-α₂) * y ^ (-α₂)) = x ^ (-α₂) * y ^ (-α₁) := by
    calc y ^ (α₂ - α₁) * (x ^ (-α₂) * y ^ (-α₂))
        = x ^ (-α₂) * (y ^ (α₂ - α₁) * y ^ (-α₂)) := by ring
      _ = x ^ (-α₂) * y ^ ((α₂ - α₁) + (-α₂)) := by rw [← Real.rpow_add hy]
      _ = x ^ (-α₂) * y ^ (-α₁) := by ring_nf
  rwa [hL, hR] at h3

private lemma zipf_Iic_eq_div {α : ℝ} (hα : 1 < α) (k : ℕ) :
    (zipfMeasure α).real (Set.Iic k) =
      (∑ x ∈ Finset.Icc 1 k, (x : ℝ) ^ (-α)) /
        ((∑ x ∈ Finset.Icc 1 k, (x : ℝ) ^ (-α)) +
          ∑' m : ℕ, ((m + k + 1 : ℕ) : ℝ) ^ (-α)) := by
  have hprob := isProbabilityMeasure_zipf hα
  have hIic : Finset.Iic k = insert 0 (Finset.Icc 1 k) := by
    ext n
    simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0_notMem : (0 : ℕ) ∉ Finset.Icc 1 k := by simp
  have hnum : (zipfMeasure α).real (Set.Iic k) =
      (∑ x ∈ Finset.Icc 1 k, (x : ℝ) ^ (-α)) / (riemannZeta α).re := by
    rw [← Finset.coe_Iic, ← sum_measureReal_singleton (Finset.Iic k), hIic,
      Finset.sum_insert h0_notMem, zipf_pmf_zero, zero_add]
    simp_rw [zipf_pmf_eq hα, Finset.sum_div]
  have hs := hasSum_zipf_kernel hα
  have hsplit := hs.summable.sum_add_tsum_compl (s := Finset.range k)
  rw [hs.tsum_eq] at hsplit
  have hhead : ∑ x ∈ Finset.range k, ((x + 1 : ℕ) : ℝ) ^ (-α) =
      ∑ x ∈ Finset.Icc 1 k, (x : ℝ) ^ (-α) := by
    have himg : Finset.Icc 1 k = (Finset.range k).image (· + 1) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨n - 1, by omega, by omega⟩
      · rintro ⟨m, hm, rfl⟩
        omega
    rw [himg, Finset.sum_image (fun a _ b _ h ↦ by omega)]
  let e : ℕ ≃ ↥(Finset.range k : Set ℕ)ᶜ :=
    { toFun := fun m ↦ ⟨m + k, by simp⟩
      invFun := fun i ↦ (i : ℕ) - k
      left_inv := fun m ↦ by simp
      right_inv := fun i ↦ by
        ext
        have hi : ¬ (i : ℕ) < k := by simpa using i.2
        dsimp
        omega }
  have htail : ∑' i : ↥(Finset.range k : Set ℕ)ᶜ, (((i : ℕ) + 1 : ℕ) : ℝ) ^ (-α) =
      ∑' m : ℕ, ((m + k + 1 : ℕ) : ℝ) ^ (-α) :=
    (e.tsum_eq fun i : ↥(Finset.range k : Set ℕ)ᶜ ↦ (((i : ℕ) + 1 : ℕ) : ℝ) ^ (-α)).symm
  rw [hnum, ← hsplit, hhead, htail]

/-- Low-value concentration on every initial segment `{1, ..., k}` (`1 ≤ k`): as `α` increases on
`(1, ∞)`, `(zipfMeasure α).real (Set.Iic k)` strictly increases. -/
theorem zipf_Iic_strictMonoOn {k : ℕ} (hk : 1 ≤ k) :
    StrictMonoOn (fun α : ℝ ↦ (zipfMeasure α).real (Set.Iic k)) (Set.Ioi 1) := by
  intro α₁ hα₁ α₂ hα₂ hlt
  dsimp only
  rw [zipf_Iic_eq_div hα₁ k, zipf_Iic_eq_div hα₂ k]
  let A : ℝ → ℝ := fun α ↦ ∑ x ∈ Finset.Icc 1 k, (x : ℝ) ^ (-α)
  let B : ℝ → ℝ := fun α ↦ ∑' m : ℕ, ((m + k + 1 : ℕ) : ℝ) ^ (-α)
  have hB_sum : ∀ {α : ℝ}, 1 < α → Summable fun m : ℕ ↦ ((m + k + 1 : ℕ) : ℝ) ^ (-α) := by
    intro α hα
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      (summable_nat_add_iff k).2 (hasSum_zipf_kernel hα).summable
  have hne_Icc : (Finset.Icc 1 k).Nonempty := ⟨1, Finset.left_mem_Icc.mpr hk⟩
  have hA_pos : ∀ α : ℝ, 0 < A α := fun α ↦ Finset.sum_pos (fun x hx ↦
    Real.rpow_pos_of_pos (by exact_mod_cast (Finset.mem_Icc.mp hx).1) _) hne_Icc
  have hB_pos : ∀ {α : ℝ}, 1 < α → 0 < B α := fun hα ↦ (hB_sum hα).tsum_pos
    (fun m ↦ Real.rpow_nonneg (by positivity) _) 0 (Real.rpow_pos_of_pos (by positivity) _)
  have hcross : A α₁ * B α₂ < A α₂ * B α₁ := by
    simp only [A, Finset.sum_mul]
    refine Finset.sum_lt_sum_of_nonempty hne_Icc fun x hx ↦ ?_
    obtain ⟨hx1, hxk⟩ := Finset.mem_Icc.mp hx
    have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx1
    rw [← tsum_mul_left, ← tsum_mul_left]
    refine ((hB_sum hα₂).mul_left _).tsum_lt_tsum (fun m ↦ ?_) (i := 0) ?_
      ((hB_sum hα₁).mul_left _)
    · exact (rpow_neg_cross_lt hx_pos (by exact_mod_cast (by omega : x < m + k + 1)) hlt).le
    · exact rpow_neg_cross_lt hx_pos (by exact_mod_cast (by omega : x < 0 + k + 1)) hlt
  rw [div_lt_div_iff₀ (add_pos (hA_pos α₁) (hB_pos hα₁)) (add_pos (hA_pos α₂) (hB_pos hα₂))]
  linarith

/-- Tail concentration: for every `k : ℕ` with `1 ≤ k`, as `α` increases on `(1, ∞)`,
the tail probability `(zipfMeasure α).real (Set.Ioi k)` strictly decreases. -/
theorem zipf_Ioi_strictAntiOn {k : ℕ} (hk : 1 ≤ k) :
    StrictAntiOn (fun α : ℝ ↦ (zipfMeasure α).real (Set.Ioi k)) (Set.Ioi 1) := by
  intro α₁ hα₁ α₂ hα₂ hlt
  have hprob₁ := isProbabilityMeasure_zipf hα₁
  have hprob₂ := isProbabilityMeasure_zipf hα₂
  have h1 : (zipfMeasure α₁).real Set.univ = 1 := by simp [Measure.real_def]
  have h2 : (zipfMeasure α₂).real Set.univ = 1 := by simp [Measure.real_def]
  have hcompl : (Set.Ioi k : Set ℕ) = (Set.Iic k)ᶜ := Set.compl_Iic.symm
  dsimp only
  rw [hcompl, measureReal_compl measurableSet_Iic, measureReal_compl measurableSet_Iic, h1, h2]
  exact sub_lt_sub_left (zipf_Iic_strictMonoOn hk hα₁ hα₂ hlt) 1

/-! ### Eqs. (2), (3), (4): Moments, Mean, and Variance -/

/-- The `k`-th moment of `(zipfMeasure α).map Nat.cast` exists iff `(k : ℝ) + 1 < α`. -/
theorem zipf_moment_integrable_iff {α : ℝ} (hα : 1 < α) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) ((zipfMeasure α).map (Nat.cast : ℕ → ℝ)) ↔
      (k : ℝ) + 1 < α := by
  rw [integrable_pow_map_cast_zipfMeasure_iff hα k]
  constructor <;> intro h <;> linarith

/-- The `k`-th moment of `zipfMeasure α` on `ℕ` exists iff `(k : ℝ) + 1 < α`. -/
theorem zipf_moment_natCast_integrable_iff {α : ℝ} (hα : 1 < α) (k : ℕ) :
    Integrable (fun n : ℕ ↦ (n : ℝ) ^ k) (zipfMeasure α) ↔ (k : ℝ) + 1 < α := by
  have hmap : Integrable (fun x : ℝ ↦ x ^ k) ((zipfMeasure α).map (Nat.cast : ℕ → ℝ)) ↔
      Integrable (fun n : ℕ ↦ (n : ℝ) ^ k) (zipfMeasure α) :=
    integrable_map_measure (by fun_prop) (Measurable.aemeasurable (by fun_prop))
  rw [← hmap]
  exact zipf_moment_integrable_iff hα k

/-- For `(k : ℝ) + 1 < α`, the `k`-th moment of `(zipfMeasure α).map Nat.cast` equals
`(riemannZeta (α - k)).re / (riemannZeta α).re`. -/
theorem zipf_moment_eq {α : ℝ} {k : ℕ} (hk : (k : ℝ) + 1 < α) :
    ∫ x : ℝ, x ^ k ∂((zipfMeasure α).map (Nat.cast : ℕ → ℝ)) =
      (riemannZeta (α - k)).re / (riemannZeta α).re := by
  simpa using integral_pow_map_cast_zipfMeasure (s := α) (m := k) (by linarith)

/-- For `(k : ℝ) + 1 < α`, the `k`-th moment of `zipfMeasure α` on `ℕ` satisfies
`∫ n : ℕ, (n : ℝ) ^ k ∂zipfMeasure α = (riemannZeta (α - k)).re / (riemannZeta α).re`. -/
theorem zipf_moment_natCast_eq {α : ℝ} {k : ℕ} (hk : (k : ℝ) + 1 < α) :
    ∫ n : ℕ, (n : ℝ) ^ k ∂zipfMeasure α = (riemannZeta (α - k)).re / (riemannZeta α).re := by
  have hmap : ∫ x : ℝ, x ^ k ∂((zipfMeasure α).map (Nat.cast : ℕ → ℝ)) =
      ∫ n : ℕ, (n : ℝ) ^ k ∂zipfMeasure α :=
    integral_map (Measurable.aemeasurable (by fun_prop)) (by fun_prop)
  rw [← hmap]
  exact zipf_moment_eq hk

/-- Series representation of the `k`-th moment of `zipfMeasure α` (Section 2.2, Eq.
`\label{eq:zipfmoment}`): for `(k : ℝ) + 1 < α`, the series
`∑' x : ℕ, ((x + 1 : ℕ) : ℝ) ^ k * ((x + 1 : ℕ) : ℝ) ^ (-α) / (riemannZeta α).re` converges to
`(riemannZeta (α - k)).re / (riemannZeta α).re`. -/
theorem zipf_moment_hasSum {α : ℝ} {k : ℕ} (hk : (k : ℝ) + 1 < α) :
    HasSum (fun x : ℕ ↦ ((x + 1 : ℕ) : ℝ) ^ k * ((x + 1 : ℕ) : ℝ) ^ (-α) / (riemannZeta α).re)
      ((riemannZeta (α - k)).re / (riemannZeta α).re) := by
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hα : 1 < α := by linarith
  have hint : Integrable (fun n : ℕ ↦ (n : ℝ) ^ k) (zipfMeasure α) :=
    (zipf_moment_natCast_integrable_iff hα k).mpr hk
  have hsum : Summable fun n : ℕ ↦ (zipfMeasure α).real {n} * (n : ℝ) ^ k := by
    refine (summable_measureReal_mul_norm_of_integrable hint).congr fun n ↦ ?_
    rw [Real.norm_of_nonneg (by positivity)]
  have hhas : HasSum (fun n : ℕ ↦ (zipfMeasure α).real {n} * (n : ℝ) ^ k)
      ((riemannZeta (α - k)).re / (riemannZeta α).re) := by
    have heq : (∑' n : ℕ, (zipfMeasure α).real {n} * (n : ℝ) ^ k) =
        (riemannZeta (α - k)).re / (riemannZeta α).re := by
      rw [← zipf_moment_natCast_eq hk, integral_countable hint]
      simp only [smul_eq_mul]
    exact heq ▸ hsum.hasSum
  have hshift : HasSum (fun x : ℕ ↦ (zipfMeasure α).real {x + 1} * ((x + 1 : ℕ) : ℝ) ^ k)
      ((riemannZeta (α - k)).re / (riemannZeta α).re) := by
    refine (hasSum_nat_add_iff (f := fun n : ℕ ↦ (zipfMeasure α).real {n} * (n : ℝ) ^ k) 1).mpr ?_
    simp only [Finset.sum_range_one, zipf_pmf_zero, zero_mul, add_zero]
    exact hhas
  refine hshift.congr_fun fun x ↦ ?_
  rw [zipf_pmf_eq hα (x + 1)]
  ring

/-- For `1 < α`, `(zipfMeasure α).map Nat.cast` has finite mean iff `2 < α`. -/
theorem zipf_mean_integrable_iff {α : ℝ} (hα : 1 < α) :
    Integrable id ((zipfMeasure α).map (Nat.cast : ℕ → ℝ)) ↔ 2 < α :=
  integrable_id_map_cast_zipfMeasure_iff hα

/-- For `1 < α`, `zipfMeasure α` has finite mean on `ℕ` iff `2 < α`. -/
theorem zipf_mean_natCast_integrable_iff {α : ℝ} (hα : 1 < α) :
    Integrable (fun n : ℕ ↦ (n : ℝ)) (zipfMeasure α) ↔ 2 < α := by
  simpa only [pow_one, Nat.cast_one, show (1 : ℝ) + 1 = 2 by norm_num] using
    zipf_moment_natCast_integrable_iff hα 1

/-- For `2 < α`, the mean of `(zipfMeasure α).map Nat.cast` equals
`(riemannZeta (α - 1)).re / (riemannZeta α).re`. -/
theorem zipf_mean_eq {α : ℝ} (hα : 2 < α) :
    ∫ x : ℝ, x ∂((zipfMeasure α).map (Nat.cast : ℕ → ℝ)) =
      (riemannZeta (α - 1)).re / (riemannZeta α).re := by
  simpa [Complex.ofReal_sub, Complex.ofReal_one] using integral_id_map_cast_zipfMeasure hα

/-- For `2 < α`, the expectation of `zipfMeasure α` on `ℕ` satisfies
`∫ n : ℕ, (n : ℝ) ∂zipfMeasure α = (riemannZeta (α - 1)).re / (riemannZeta α).re`. -/
theorem zipf_mean_natCast_eq {α : ℝ} (hα : 2 < α) :
    ∫ n : ℕ, (n : ℝ) ∂zipfMeasure α = (riemannZeta (α - 1)).re / (riemannZeta α).re := by
  simpa using zipf_moment_natCast_eq (α := α) (k := 1) (by norm_num; linarith)

/-- For `1 < α`, `(zipfMeasure α).map Nat.cast` has finite variance (`MemLp id 2`) iff `3 < α`. -/
theorem zipf_var_finite_iff {α : ℝ} (hα : 1 < α) :
    MemLp id 2 ((zipfMeasure α).map (Nat.cast : ℕ → ℝ)) ↔ 3 < α :=
  memLp_two_id_map_cast_zipfMeasure_iff hα

/-- For `1 < α`, `zipfMeasure α` has finite `L²` norm for `n ↦ (n : ℝ)` iff `3 < α`. -/
theorem zipf_var_natCast_finite_iff {α : ℝ} (hα : 1 < α) :
    MemLp (fun n : ℕ ↦ (n : ℝ)) 2 (zipfMeasure α) ↔ 3 < α := by
  rw [← zipf_var_finite_iff hα,
    memLp_map_measure_iff aestronglyMeasurable_id (Measurable.aemeasurable (by fun_prop))]
  rfl

open ProbabilityTheory in
/-- Variance decomposition `Var(X) = E[X²] - (E[X])²` for `zipfMeasure α` (Section 2.2, Eq.
`\label{eq:zipfVar}`): for `3 < α`,
`variance (fun n : ℕ ↦ (n : ℝ)) (zipfMeasure α) =
  (∫ n : ℕ, (n : ℝ) ^ 2 ∂zipfMeasure α) - (∫ n : ℕ, (n : ℝ) ∂zipfMeasure α) ^ 2`. -/
theorem zipf_var_eq_second_moment_sub_mean_sq {α : ℝ} (hα : 3 < α) :
    variance (fun n : ℕ ↦ (n : ℝ)) (zipfMeasure α) =
      (∫ n : ℕ, (n : ℝ) ^ 2 ∂zipfMeasure α) - (∫ n : ℕ, (n : ℝ) ∂zipfMeasure α) ^ 2 := by
  have hprob : IsProbabilityMeasure (zipfMeasure α) := isProbabilityMeasure_zipf (by linarith)
  have hmem : MemLp (fun n : ℕ ↦ (n : ℝ)) 2 (zipfMeasure α) :=
    (zipf_var_natCast_finite_iff (by linarith)).mpr hα
  simpa only [Pi.pow_apply] using variance_eq_sub hmem

open ProbabilityTheory in
/-- For `3 < α`, the variance of `(zipfMeasure α).map Nat.cast` equals
`((riemannZeta (α - 2)).re * (riemannZeta α).re - ((riemannZeta (α - 1)).re) ^ 2) /
  ((riemannZeta α).re) ^ 2`. -/
theorem zipf_var_eq {α : ℝ} (hα : 3 < α) :
    variance id ((zipfMeasure α).map (Nat.cast : ℕ → ℝ)) =
      ((riemannZeta (α - 2)).re * (riemannZeta α).re - ((riemannZeta (α - 1)).re) ^ 2) /
        ((riemannZeta α).re) ^ 2 := by
  have hpos : (riemannZeta α).re ≠ 0 :=
    (riemannZeta_re_pos_of_one_lt (by linarith)).ne'
  rw [variance_id_map_cast_zipfMeasure hα]
  push_cast
  field_simp [hpos]

open ProbabilityTheory in
/-- For `3 < α`, `variance (fun n : ℕ ↦ (n : ℝ)) (zipfMeasure α)` equals
`((riemannZeta (α - 2)).re * (riemannZeta α).re - ((riemannZeta (α - 1)).re) ^ 2) /
  ((riemannZeta α).re) ^ 2`. -/
theorem zipf_var_natCast_eq {α : ℝ} (hα : 3 < α) :
    variance (fun n : ℕ ↦ (n : ℝ)) (zipfMeasure α) =
      ((riemannZeta (α - 2)).re * (riemannZeta α).re - ((riemannZeta (α - 1)).re) ^ 2) /
        ((riemannZeta α).re) ^ 2 := by
  have hvar : variance id ((zipfMeasure α).map (Nat.cast : ℕ → ℝ)) =
      variance (fun n : ℕ ↦ (n : ℝ)) (zipfMeasure α) := by
    simpa [Function.comp_def] using
      variance_map aemeasurable_id
        (Measurable.aemeasurable (by fun_prop : Measurable (Nat.cast : ℕ → ℝ)))
  rw [← hvar, zipf_var_eq hα]

end Papers.arxiv_2511_11530

end
