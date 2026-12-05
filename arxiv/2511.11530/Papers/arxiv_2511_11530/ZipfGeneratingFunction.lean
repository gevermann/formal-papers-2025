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

public import PaperLib.Analysis.SpecialFunctions.PolylogIntegral
public import Papers.arxiv_2511_11530.ZipfMoments
public import TauCeti.Probability.GeneratingFunction

import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.LSeries.Dirichlet
import Papers.arxiv_2511_11530.ZipfMLE
import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# Section 2.5: PGF, Polylogarithm, Bose–Einstein Integral, and Benchmarks of Zipf

Formalization of the probability generating function, polylogarithm quotient, reciprocal-exponential
Bose–Einstein integral representation, slit-plane analytic continuation, and concrete Section 2
moment / PGF benchmarks of Marta Pérez-Casany, Ariel Duarte-López, and Jordi Valero, *Exploring
the Zipf Distribution Through the Lens of Mixtures* (`arXiv:2511.11530v1`), using
`TauCeti.Probability.zipfMeasure` and `TauCeti.Probability.pgf` as canonical carriers.

## Main declarations

- **PGF, polylogarithm, and Bose–Einstein integral**:
  - `Papers.arxiv_2511_11530.zipf_pgf_eq_polylog_div`,
    `Papers.arxiv_2511_11530.zipf_pgf_eq_polylog_re_div_riemannZeta`,
    `Papers.arxiv_2511_11530.zipf_pgf_eq_boseEinsteinIntegral_div`,
    `Papers.arxiv_2511_11530.zipf_pgf_eq_real_boseEinsteinIntegral_div`,
    `Papers.arxiv_2511_11530.polylog_eq_boseEinsteinIntegral_paper`,
    `Papers.arxiv_2511_11530.polylog_eq_boseEinsteinIntegral_div_paper`,
    `Papers.arxiv_2511_11530.boseEinsteinIntegral_eq_div_exp_div_paper`,
    `Papers.arxiv_2511_11530.zipf_pgf_boseEinstein_analytic_continuation`: PGF formulas in terms
    of `Complex.polylog` and `Complex.boseEinsteinIntegral` / `Real.boseEinsteinIntegral`,
    reciprocal-exponential slit-plane integral representation, analytic continuation to
    `(Complex.ofReal '' Set.Ici (1 : ℝ))ᶜ`, and divergence to `-∞` along the negative real axis.
- **Concrete Section 2 moment and PGF benchmarks**:
  - `Papers.arxiv_2511_11530.zipf_two_log_moment_and_infinite_mean`,
    `Papers.arxiv_2511_11530.zipf_three_finite_mean_and_infinite_variance`,
    `Papers.arxiv_2511_11530.zipf_four_finite_variance`.

## Source correspondence

- `template.tex` (`arXiv:2511.11530v1`, Section 2
  `\label{section_zipf}`, lines 190–209):
  - Eqs. (5)–(7) `\label{eq:pgfzipf}`, `\label{eq:polylogexpression}`
    (lines 190–204): `zipf_pgf_eq_polylog_div`, `zipf_pgf_eq_polylog_re_div_riemannZeta`,
    `zipf_pgf_eq_boseEinsteinIntegral_div`, `zipf_pgf_eq_real_boseEinsteinIntegral_div`,
    `polylog_eq_boseEinsteinIntegral_paper`, `polylog_eq_boseEinsteinIntegral_div_paper`,
    `boseEinsteinIntegral_eq_div_exp_div_paper`,
    `zipf_pgf_boseEinstein_analytic_continuation`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal Topology

namespace Papers.arxiv_2511_11530

/-! ### Eqs. (5), (6), (7): PGF, Polylogarithm, and Bose–Einstein Integral -/

private lemma summable_polylog_term_of_one_lt_re {α z : ℂ} (hα : 1 < α.re) (hz : ‖z‖ ≤ 1) :
    Summable fun n : ℕ ↦ z ^ (n + 1) / ((n + 1 : ℂ) ^ α) := by
  have hbase : Summable fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℝ) ^ α.re) := by
    have hb : Summable fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) ^ α.re) := by
      simpa [one_div] using Real.summable_nat_rpow_inv.2 hα
    simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2 hb
  refine Summable.of_norm_bounded hbase fun n ↦ ?_
  have hn : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  rw [norm_div, norm_pow, show ((n + 1 : ℂ)) = ((n + 1 : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_cpow_eq_rpow_re_of_pos hn]
  exact div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg z) hz) (by positivity)

private lemma polylog_ofReal_eq {α z : ℝ} (hα : 1 < α) (hz : |z| ≤ 1) :
    Complex.polylog (α : ℂ) (z : ℂ) =
      ((∑' n : ℕ, z ^ (n + 1) * ((n + 1 : ℕ) : ℝ) ^ (-α) : ℝ) : ℂ) := by
  have hz_norm : ‖(z : ℂ)‖ ≤ 1 := by simpa [Complex.norm_real] using hz
  have hsum_c := summable_polylog_term_of_one_lt_re (α := (α : ℂ)) (z := (z : ℂ))
    (by simpa using hα) hz_norm
  have hterm : ∀ n : ℕ, (z : ℂ) ^ (n + 1) / ((n + 1 : ℂ) ^ (α : ℂ)) =
      ((z ^ (n + 1) * ((n + 1 : ℕ) : ℝ) ^ (-α) : ℝ) : ℂ) := fun n ↦ by
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [show ((n + 1 : ℂ)) = (((n + 1 : ℕ) : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow hn_pos.le, ← Complex.ofReal_pow, ← Complex.ofReal_div,
      div_eq_mul_inv, ← Real.rpow_neg hn_pos.le]
  have hsum_r : Summable fun n : ℕ ↦ z ^ (n + 1) * ((n + 1 : ℕ) : ℝ) ^ (-α) :=
    Complex.summable_ofReal.mp (hsum_c.congr hterm)
  rw [Complex.polylog_def, Complex.ofReal_tsum]
  exact tsum_congr hterm

/-- For `1 < α` and `|z| ≤ 1` (in particular for `|z| < 1`), the PGF of `zipfMeasure α` equals
`(Complex.polylog (α : ℂ) (z : ℂ) / Complex.polylog (α : ℂ) 1).re`. -/
theorem zipf_pgf_eq_polylog_div {α z : ℝ} (hα : 1 < α) (hz : |z| ≤ 1) :
    TauCeti.Probability.pgf id (zipfMeasure α) z =
      (Complex.polylog (α : ℂ) (z : ℂ) / Complex.polylog (α : ℂ) 1).re := by
  have hprob := isProbabilityMeasure_zipf hα
  have hζ_im : (riemannZeta (α : ℂ)).im = 0 := riemannZeta_im_eq_zero_of_one_lt hα
  have hζ_eq : riemannZeta (α : ℂ) = ((riemannZeta α).re : ℂ) := Complex.ext rfl hζ_im
  rw [Complex.polylog_one_eq_riemannZeta hα, hζ_eq, polylog_ofReal_eq hα hz,
    ← Complex.ofReal_div, Complex.ofReal_re]
  rw [pgf_eq_tsum (zipfMeasure α) hz,
    Summable.tsum_eq_zero_add (hasSum_pgf (zipfMeasure α) hz).summable]
  simp only [pow_zero, zipf_pmf_zero, mul_one, zero_add]
  rw [← tsum_div_const]
  refine tsum_congr fun n ↦ ?_
  rw [zipf_pmf_eq hα (n + 1)]
  ring

/-- Polylogarithm quotient form of the Zipf PGF: for `1 < α` and `|z| ≤ 1`,
`TauCeti.Probability.pgf id (zipfMeasure α) z` equals
`(Complex.polylog (α : ℂ) (z : ℂ)).re / (riemannZeta α).re`. -/
theorem zipf_pgf_eq_polylog_re_div_riemannZeta {α z : ℝ} (hα : 1 < α) (hz : |z| ≤ 1) :
    TauCeti.Probability.pgf id (zipfMeasure α) z =
      (Complex.polylog (α : ℂ) (z : ℂ)).re / (riemannZeta α).re := by
  have hζ_im : (riemannZeta (α : ℂ)).im = 0 := riemannZeta_im_eq_zero_of_one_lt hα
  have hζ_eq : riemannZeta (α : ℂ) = ((riemannZeta α).re : ℂ) := Complex.ext rfl hζ_im
  rw [zipf_pgf_eq_polylog_div hα hz, Complex.polylog_one_eq_riemannZeta hα, hζ_eq,
    Complex.div_ofReal_re, Complex.ofReal_re]

/-- Complex Bose–Einstein quotient form of the Zipf PGF: for `1 < α` and `|z| < 1`,
`TauCeti.Probability.pgf id (zipfMeasure α) z` equals
`(Complex.boseEinsteinIntegral (α : ℂ) (z : ℂ) / Complex.polylog (α : ℂ) 1).re`. -/
theorem zipf_pgf_eq_boseEinsteinIntegral_div {α z : ℝ} (hα : 1 < α) (hz : |z| < 1) :
    TauCeti.Probability.pgf id (zipfMeasure α) z =
      (Complex.boseEinsteinIntegral (α : ℂ) (z : ℂ) / Complex.polylog (α : ℂ) 1).re := by
  rw [zipf_pgf_eq_polylog_div hα hz.le,
    Complex.polylog_eq_boseEinsteinIntegral (by simpa using zero_lt_one.trans hα)
      (by simpa [Complex.norm_real] using hz)]

/-- Real Bose–Einstein quotient form of the Zipf PGF for `1 < α` and `|z| < 1`. -/
theorem zipf_pgf_eq_real_boseEinsteinIntegral_div {α z : ℝ} (hα : 1 < α) (hz : |z| < 1) :
    TauCeti.Probability.pgf id (zipfMeasure α) z =
      Real.boseEinsteinIntegral α z / (riemannZeta α).re := by
  have hz_lt : z < 1 := (abs_lt.mp hz).2
  rw [zipf_pgf_eq_polylog_re_div_riemannZeta hα hz.le,
    Complex.polylog_eq_boseEinsteinIntegral (by simpa using zero_lt_one.trans hα)
      (by simpa [Complex.norm_real] using hz),
    Complex.boseEinsteinIntegral_ofReal (zero_lt_one.trans hα) hz_lt, Complex.ofReal_re]

/-- On `0 < α.re` and `‖z‖ < 1`, `Complex.polylog α z` equals
`Complex.boseEinsteinIntegral α z`. -/
theorem polylog_eq_boseEinsteinIntegral_paper {α z : ℂ} (hα : 0 < α.re) (hz : ‖z‖ < 1) :
    Complex.polylog α z = Complex.boseEinsteinIntegral α z :=
  Complex.polylog_eq_boseEinsteinIntegral hα hz

/-- Reciprocal-exponential Bose–Einstein integral representation of `Complex.polylog` for
`0 < α.re`, `‖z‖ < 1`, and `z ≠ 0`:
`Complex.polylog α z = (Complex.Gamma α)⁻¹ * ∫ t in Ioi 0, t ^ (α - 1) / (exp t / z - 1)`. -/
theorem polylog_eq_boseEinsteinIntegral_div_paper {α z : ℂ} (hα : 0 < α.re) (hz : ‖z‖ < 1)
    (hz0 : z ≠ 0) :
    Complex.polylog α z =
      (Complex.Gamma α)⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (α - 1) / (Complex.exp (t : ℂ) / z - 1) :=
  Complex.polylog_eq_boseEinsteinIntegral_div hα hz hz0

/-- Reciprocal-exponential Bose–Einstein integral representation on the full slit plane: for
`0 < α.re`, `z ≠ 0`, and `z ∉ Complex.ofReal '' Set.Ici (1 : ℝ)`,
`Complex.boseEinsteinIntegral α z =
  (Complex.Gamma α)⁻¹ * ∫ t in Ioi 0, t ^ (α - 1) / (exp t / z - 1)`. -/
theorem boseEinsteinIntegral_eq_div_exp_div_paper {α z : ℂ} (hα : 0 < α.re) (hz0 : z ≠ 0)
    (hz : z ∉ Complex.ofReal '' Set.Ici (1 : ℝ)) :
    Complex.boseEinsteinIntegral α z =
      (Complex.Gamma α)⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (α - 1) / (Complex.exp (t : ℂ) / z - 1) :=
  Complex.boseEinsteinIntegral_eq_div_exp_div hα hz0 hz

/-- Analytic continuation of the Zipf PGF via the Bose–Einstein integral: for `1 < α`,
`z ↦ Complex.boseEinsteinIntegral (α : ℂ) z / riemannZeta (α : ℂ)` is complex analytic on
`(Complex.ofReal '' Set.Ici (1 : ℝ))ᶜ` (hence on `{z : ℂ | z.re < 1}`), agrees with
`(TauCeti.Probability.pgf id (zipfMeasure α) t : ℂ)` on `(-1, 1)`, and its real part tends to `-∞`
as `x → -∞` along `ℝ`. -/
theorem zipf_pgf_boseEinstein_analytic_continuation {α : ℝ} (hα : 1 < α) :
    AnalyticOnNhd ℂ
        (fun z : ℂ ↦ Complex.boseEinsteinIntegral (α : ℂ) z / riemannZeta (α : ℂ))
        (Complex.ofReal '' Set.Ici (1 : ℝ))ᶜ ∧
      AnalyticOnNhd ℂ
        (fun z : ℂ ↦ Complex.boseEinsteinIntegral (α : ℂ) z / riemannZeta (α : ℂ))
        {z : ℂ | z.re < 1} ∧
      (∀ t ∈ Set.Ioo (-1 : ℝ) 1,
        Complex.boseEinsteinIntegral (α : ℂ) (t : ℂ) / riemannZeta (α : ℂ) =
          (TauCeti.Probability.pgf id (zipfMeasure α) t : ℂ)) ∧
      Tendsto
        (fun x : ℝ ↦ (Complex.boseEinsteinIntegral (α : ℂ) (x : ℂ) / riemannZeta (α : ℂ)).re)
        atBot atBot := by
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hζ_im : (riemannZeta (α : ℂ)).im = 0 := riemannZeta_im_eq_zero_of_one_lt hα
  have hζ_eq : riemannZeta (α : ℂ) = ((riemannZeta α).re : ℂ) := Complex.ext rfl hζ_im
  have hAn_slit : AnalyticOnNhd ℂ
      (fun z : ℂ ↦ Complex.boseEinsteinIntegral (α : ℂ) z / riemannZeta (α : ℂ))
      (Complex.ofReal '' Set.Ici (1 : ℝ))ᶜ := by
    simp_rw [div_eq_mul_inv]
    exact (Complex.analyticOnNhd_boseEinsteinIntegral (by simpa using hα_pos)).mul
      analyticOnNhd_const
  have hsub : {z : ℂ | z.re < 1} ⊆ (Complex.ofReal '' Set.Ici (1 : ℝ))ᶜ := by
    rintro z hz ⟨r, hr, rfl⟩
    rw [Set.mem_Ici] at hr
    rw [Set.mem_ofPred_eq, Complex.ofReal_re] at hz
    linarith
  have hAn_left : AnalyticOnNhd ℂ
      (fun z : ℂ ↦ Complex.boseEinsteinIntegral (α : ℂ) z / riemannZeta (α : ℂ))
      {z : ℂ | z.re < 1} :=
    hAn_slit.mono hsub
  have hPgf : ∀ t ∈ Set.Ioo (-1 : ℝ) 1,
      Complex.boseEinsteinIntegral (α : ℂ) (t : ℂ) / riemannZeta (α : ℂ) =
        (TauCeti.Probability.pgf id (zipfMeasure α) t : ℂ) := by
    intro t ht
    rw [Complex.boseEinsteinIntegral_ofReal hα_pos ht.2, hζ_eq, ← Complex.ofReal_div,
      zipf_pgf_eq_real_boseEinsteinIntegral_div hα (abs_lt.mpr ht)]
  have hBot : Tendsto
      (fun x : ℝ ↦ (Complex.boseEinsteinIntegral (α : ℂ) (x : ℂ) / riemannZeta (α : ℂ)).re)
      atBot atBot := by
    have hcongr : (fun x : ℝ ↦
        (Complex.boseEinsteinIntegral (α : ℂ) (x : ℂ) / riemannZeta (α : ℂ)).re) =ᶠ[atBot]
        fun x : ℝ ↦ Real.boseEinsteinIntegral α x * ((riemannZeta α).re)⁻¹ := by
      filter_upwards [eventually_lt_atBot (1 : ℝ)] with x hx
      rw [Complex.boseEinsteinIntegral_ofReal hα_pos hx, hζ_eq, ← Complex.ofReal_div,
        Complex.ofReal_re, div_eq_mul_inv, Complex.ofReal_re]
    exact ((Real.tendsto_boseEinsteinIntegral_atBot hα_pos).atBot_mul_const
      (inv_pos.mpr (riemannZeta_re_pos_of_one_lt hα))).congr' hcongr.symm
  exact ⟨hAn_slit, hAn_left, hPgf, hBot⟩

/-! ### Concrete Moment and PGF Benchmarks -/

/-- Benchmark at `α = 2`: `zipfMeasure 2` is a probability measure with finite log-moment and PGF
matching the polylogarithm quotient, while its mean is infinite. -/
theorem zipf_two_log_moment_and_infinite_mean :
    IsProbabilityMeasure (zipfMeasure 2) ∧
      Integrable (fun k : ℕ ↦ Real.log (k : ℝ)) (zipfMeasure 2) ∧
      TauCeti.Probability.pgf id (zipfMeasure 2) (1 / 2) =
        (Complex.polylog 2 (1 / 2) / Complex.polylog 2 1).re ∧
      ¬ Integrable id ((zipfMeasure 2).map (Nat.cast : ℕ → ℝ)) := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  refine ⟨isProbabilityMeasure_zipf h2, integrable_log_zipfMeasure h2, ?_, ?_⟩
  · simpa using zipf_pgf_eq_polylog_div h2 (z := 1 / 2) (by norm_num)
  · rw [zipf_mean_integrable_iff h2]
    norm_num

/-- Benchmark at `α = 3`: `zipfMeasure 3` has a finite mean
`(riemannZeta 2).re / (riemannZeta 3).re` and an infinite variance. -/
theorem zipf_three_finite_mean_and_infinite_variance :
    Integrable id ((zipfMeasure 3).map (Nat.cast : ℕ → ℝ)) ∧
      ∫ x : ℝ, x ∂((zipfMeasure 3).map (Nat.cast : ℕ → ℝ)) =
        (riemannZeta 2).re / (riemannZeta 3).re ∧
      ¬ MemLp id 2 ((zipfMeasure 3).map (Nat.cast : ℕ → ℝ)) := by
  have h3_1 : (1 : ℝ) < 3 := by norm_num
  have h3_2 : (2 : ℝ) < 3 := by norm_num
  refine ⟨(zipf_mean_integrable_iff h3_1).mpr h3_2, ?_, ?_⟩
  · simpa [show ((3 : ℂ) - 1) = 2 by norm_num] using zipf_mean_eq h3_2
  · rw [zipf_var_finite_iff h3_1]
    norm_num

/-- Benchmark at `α = 4`: `zipfMeasure 4` has finite variance equal to its single-fraction
zeta formula. -/
theorem zipf_four_finite_variance :
    MemLp id 2 ((zipfMeasure 4).map (Nat.cast : ℕ → ℝ)) ∧
      variance id ((zipfMeasure 4).map (Nat.cast : ℕ → ℝ)) =
        ((riemannZeta 2).re * (riemannZeta 4).re - ((riemannZeta 3).re) ^ 2) /
          ((riemannZeta 4).re) ^ 2 := by
  have h4_1 : (1 : ℝ) < 4 := by norm_num
  have h4_3 : (3 : ℝ) < 4 := by norm_num
  refine ⟨(zipf_var_finite_iff h4_1).mpr h4_3, ?_⟩
  simpa [show ((4 : ℂ) - 2) = 2 by norm_num, show ((4 : ℂ) - 1) = 3 by norm_num] using
    zipf_var_eq h4_3

end Papers.arxiv_2511_11530

end
