module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mrabet Becher, Maher Boudabra, Fathi
   Haggui, "A Numerical scheme to approximate the solution of the planar Skorokhod embedding
   problem", arXiv:2504.21531, https://arxiv.org/abs/2504.21531. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Papers.arxiv_2504_21531.GrossDomain
public import Papers.arxiv_2504_21531.QuantileConvergence

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# `α_p`-Convergence, Convergence in Measure, and Endpoint Criteria for Quantiles

This module formalizes the mode of `α_p`-convergence and the tail-integral convergence criteria
from Section 1 of Becher, Boudabra, and Haggui (`arXiv:2504.21531`):

* **Definition 6** (`AlphaConvergesTo`): `f_n → g` in `α_p` (`0 < p`) if there exist measurable
  sets `B_n` with `μ(B_nᶜ) → 0` such that `∫⁻_{B_n} |f_n - g|^p dμ → 0` (using the extended
  Lebesgue integral so non-integrable integrands evaluate to `∞` rather than `0`, with an explicit
  bridge `alphaConvergesTo_iff_setIntegral` to Bochner set integrals).
* `L^p`-convergence implies `α_p`-convergence (`AlphaConvergesTo.of_tendsto_lintegral_rpow`,
  `AlphaConvergesTo.of_tendsto_integral_rpow`), and on finite measure spaces `α_p`-convergence
  implies `α_q`-convergence for `0 < q < p` (`AlphaConvergesTo.mono_exponent`).
* **Proposition 7** (`tendsto_lintegral_rpow_iff_alphaConvergesTo` and Bochner form
  `tendsto_integral_rpow_iff_alphaConvergesTo`, `\label{L^p and alpha p}`): `L^p`-convergence is
  equivalent to `α_p`-convergence together with vanishing `L^p` integrals on every sequence of
  measurable sets `E_n` with `μ(E_n) → 0`.
* **Theorem 8** (`tendstoInMeasure_of_alphaConvergesTo` and `alphaConvergesTo_iff_tendstoInMeasure`,
  `\label{alpha p and measure}`): `α_p`-convergence implies convergence in measure on arbitrary
  measure spaces, and on finite measure spaces `α_p`-convergence and convergence in measure are
  equivalent (without any global `L^p` integrability assumption).
* **Proposition 9** (`tendsto_integral_abs_quantile_sub_of_endpoint`,
  `tendsto_integral_abs_quantile_sub_of_max_endpoint`, `\label{weak}`): if `μ_n ⇒ μ` and for some
  `δ ∈ (0, 1/2)` the endpoint tail integrals `max (∫_{(0, δ)} |q_n - q|, ∫_{(1 - δ, 1)} |q_n - q|)`
  tend to `0`, then `q_n → q` in `L¹(0, 1)`.
* **Theorem 10** (`tendstoUniformlyOn_grossMap_of_endpoint`, `\label{thm:Assume-the-sequence}`):
  under Proposition 9's hypotheses, `G_n → G` uniformly on compact subsets of the open unit disc.

## Main declarations

* `Papers.«arxiv-2504.21531».AlphaConvergesTo`
* `Papers.«arxiv-2504.21531».alphaConvergesTo_iff_setIntegral`
* `Papers.«arxiv-2504.21531».AlphaConvergesTo.of_tendsto_lintegral_rpow`
* `Papers.«arxiv-2504.21531».AlphaConvergesTo.mono_exponent`
* `Papers.«arxiv-2504.21531».tendsto_lintegral_rpow_iff_alphaConvergesTo`
* `Papers.«arxiv-2504.21531».tendsto_integral_rpow_iff_alphaConvergesTo`
* `Papers.«arxiv-2504.21531».tendstoInMeasure_of_alphaConvergesTo`
* `Papers.«arxiv-2504.21531».alphaConvergesTo_of_tendstoInMeasure`
* `Papers.«arxiv-2504.21531».alphaConvergesTo_iff_tendstoInMeasure`
* `Papers.«arxiv-2504.21531».tendsto_integral_abs_quantile_sub_of_endpoint`
* `Papers.«arxiv-2504.21531».tendsto_integral_abs_quantile_sub_of_max_endpoint`
* `Papers.«arxiv-2504.21531».tendstoUniformlyOn_grossMap_of_endpoint`

## Source correspondence

Corresponds to `NumericalApproach.tex` (`arXiv:2504.21531`,
Section 1):
* Definition 6 (`AlphaConvergesTo`, `AlphaConvergesTo.of_tendsto_lintegral_rpow`,
  `AlphaConvergesTo.mono_exponent`)
* Proposition 7 (`\label{L^p and alpha p}`: `tendsto_lintegral_rpow_iff_alphaConvergesTo`,
  `tendsto_integral_rpow_iff_alphaConvergesTo`)
* Theorem 8 (`\label{alpha p and measure}`: `tendstoInMeasure_of_alphaConvergesTo`,
  `alphaConvergesTo_of_tendstoInMeasure`, `alphaConvergesTo_iff_tendstoInMeasure`)
* Proposition 9 (`\label{weak}`: `tendsto_integral_abs_quantile_sub_of_endpoint`,
  `tendsto_integral_abs_quantile_sub_of_max_endpoint`)
* Theorem 10 (`\label{thm:Assume-the-sequence}`: `tendstoUniformlyOn_grossMap_of_endpoint`)

## Formalization notes

In Proposition 7 (`NumericalApproach.tex`, eq. `\label{extra condition}`), the displayed tail
integral omits the exponent `p` (`\int_{E_n} |f_n - f| d\lambda` instead of
`\int_{E_n} |f_n - f|^p d\lambda`). A counterexample for every `p > 1` is proved in
`Papers.«arxiv-2504.21531».WorkedExamples`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2504_21531

/-! ### Definition 6: `α_p`-convergence -/

/-- A sequence of real-valued functions `(f_n)` converges in `α_p` (`p > 0`) to `g` with respect
to `μ` if there exist measurable sets `B_n` with `μ(B_nᶜ) → 0` and
`∫⁻ x in B_n, ENNReal.ofReal (|f_n x - g x|^p) ∂μ → 0` (Definition 6 of `arXiv:2504.21531`). -/
def AlphaConvergesTo {α : Type*} [MeasurableSpace α] (μ : Measure α) (p : ℝ)
    (f : ℕ → α → ℝ) (g : α → ℝ) : Prop :=
  ∃ B : ℕ → Set α,
    (∀ n, MeasurableSet (B n)) ∧
    Tendsto (fun n ↦ μ (B n)ᶜ) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ ∫⁻ x in B n, ENNReal.ofReal (|f n x - g x| ^ p) ∂μ) atTop (𝓝 0)

/-- Unfolding lemma for `AlphaConvergesTo`. -/
lemma alphaConvergesTo_def {α : Type*} [MeasurableSpace α] (μ : Measure α) (p : ℝ)
    (f : ℕ → α → ℝ) (g : α → ℝ) :
    AlphaConvergesTo μ p f g ↔
      ∃ B : ℕ → Set α,
        (∀ n, MeasurableSet (B n)) ∧
        Tendsto (fun n ↦ μ (B n)ᶜ) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ ∫⁻ x in B n, ENNReal.ofReal (|f n x - g x| ^ p) ∂μ) atTop (𝓝 0) :=
  Iff.rfl

/-- Bridge between the extended Lebesgue-integral formulation of `AlphaConvergesTo` and Bochner
integrals with eventual local integrability on `B_n`. -/
theorem alphaConvergesTo_iff_setIntegral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} {f : ℕ → α → ℝ} {g : α → ℝ}
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g) :
    AlphaConvergesTo μ p f g ↔
      ∃ B : ℕ → Set α,
        (∀ n, MeasurableSet (B n)) ∧
        Tendsto (fun n ↦ μ (B n)ᶜ) atTop (𝓝 0) ∧
        (∀ᶠ n in atTop, IntegrableOn (fun x ↦ |f n x - g x| ^ p) (B n) μ) ∧
        Tendsto (fun n ↦ ∫ x in B n, |f n x - g x| ^ p ∂μ) atTop (𝓝 0) := by
  constructor
  · rintro ⟨B, hBm, hBc, hBl⟩
    have hlt_top : ∀ᶠ n in atTop,
        ∫⁻ x in B n, ENNReal.ofReal (|f n x - g x| ^ p) ∂μ < ∞ :=
      (tendsto_order.1 hBl).2 ∞ ENNReal.zero_lt_top
    have hint : ∀ᶠ n in atTop, IntegrableOn (fun x ↦ |f n x - g x| ^ p) (B n) μ := by
      filter_upwards [hlt_top] with n hn
      have hm : Measurable (fun x ↦ |f n x - g x| ^ p) := by fun_prop
      refine ⟨hm.aestronglyMeasurable, ?_⟩
      simpa only [HasFiniteIntegral, Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) _)]
        using hn
    refine ⟨B, hBm, hBc, hint, ?_⟩
    have htoReal : Tendsto
        (fun n ↦ (∫⁻ x in B n, ENNReal.ofReal (|f n x - g x| ^ p) ∂μ).toReal) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).comp hBl
    refine htoReal.congr' ?_
    filter_upwards [hint] with n hn
    rw [← ofReal_integral_eq_lintegral_ofReal hn
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      ENNReal.toReal_ofReal (setIntegral_nonneg (hBm n)
        fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
  · rintro ⟨B, hBm, hBc, hint, hBi⟩
    refine ⟨B, hBm, hBc, ?_⟩
    have hofReal : Tendsto
        (fun n ↦ ENNReal.ofReal (∫ x in B n, |f n x - g x| ^ p ∂μ)) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal hBi
    refine hofReal.congr' ?_
    filter_upwards [hint] with n hn
    exact ofReal_integral_eq_lintegral_ofReal hn
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)

/-- `L^p`-convergence (Lebesgue integral form) implies `α_p`-convergence (taking `B_n = univ`). -/
theorem AlphaConvergesTo.of_tendsto_lintegral_rpow {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : ℝ} {f : ℕ → α → ℝ} {g : α → ℝ}
    (hLp : Tendsto (fun n ↦ ∫⁻ x, ENNReal.ofReal (|f n x - g x| ^ p) ∂μ) atTop (𝓝 0)) :
    AlphaConvergesTo μ p f g := by
  refine ⟨fun _ ↦ univ, fun _ ↦ MeasurableSet.univ, ?_, ?_⟩
  · simp
  · simpa only [Measure.restrict_univ] using hLp

/-- `L^p`-convergence (Bochner integral form) implies `α_p`-convergence (taking `B_n = univ`). -/
theorem AlphaConvergesTo.of_tendsto_integral_rpow {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : ℝ} {f : ℕ → α → ℝ} {g : α → ℝ}
    (hint : ∀ n, Integrable (fun x ↦ |f n x - g x| ^ p) μ)
    (hLp : Tendsto (fun n ↦ ∫ x, |f n x - g x| ^ p ∂μ) atTop (𝓝 0)) :
    AlphaConvergesTo μ p f g := by
  refine AlphaConvergesTo.of_tendsto_lintegral_rpow ?_
  have hofReal : Tendsto (fun n ↦ ENNReal.ofReal (∫ x, |f n x - g x| ^ p ∂μ)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hLp
  refine hofReal.congr fun n ↦ ?_
  exact ofReal_integral_eq_lintegral_ofReal (hint n)
    (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)

private lemma rpow_le_eps_add_rpow {r ε q p : ℝ} (hr : 0 ≤ r) (hε : 0 < ε)
    (hq : 0 < q) (hqp : q ≤ p) :
    r ^ q ≤ ε ^ q + ε ^ (q - p) * r ^ p := by
  rcases le_or_gt r ε with hrε | hεr
  · have h1 : r ^ q ≤ ε ^ q := Real.rpow_le_rpow hr hrε hq.le
    have h2 : 0 ≤ ε ^ (q - p) * r ^ p :=
      mul_nonneg (Real.rpow_nonneg hε.le _) (Real.rpow_nonneg hr _)
    linarith
  · have h1 : 1 ≤ r / ε := (one_le_div hε).mpr hεr.le
    have hpow : (r / ε) ^ q ≤ (r / ε) ^ p := Real.rpow_le_rpow_of_exponent_le h1 hqp
    rw [Real.div_rpow hr hε.le, Real.div_rpow hr hε.le] at hpow
    have hmul : r ^ q ≤ ε ^ q * (r ^ p / ε ^ p) := by
      have hεq : 0 < ε ^ q := Real.rpow_pos_of_pos hε q
      exact (div_le_iff₀ hεq).mp hpow |>.trans_eq (by ring)
    have hrew : ε ^ q * (r ^ p / ε ^ p) = ε ^ (q - p) * r ^ p := by
      rw [Real.rpow_sub hε, div_eq_mul_inv]
      ring
    linarith [Real.rpow_nonneg hε.le q]

/-- On a finite measure space, `α_p`-convergence implies `α_q`-convergence for `0 < q < p`
(with no global `L^p` integrability assumption). -/
theorem AlphaConvergesTo.mono_exponent {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {q p : ℝ} (hq : 0 < q) (hqp : q < p)
    {f : ℕ → α → ℝ} {g : α → ℝ} (hα : AlphaConvergesTo μ p f g) :
    AlphaConvergesTo μ q f g := by
  obtain ⟨B, hBm, hBc, hBp⟩ := hα
  refine ⟨B, hBm, hBc, ?_⟩
  refine ENNReal.tendsto_nhds_zero.mpr fun b hb ↦ ?_
  have hex_r : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ b := by
    rcases eq_top_or_lt_top b with rfl | hbtop
    · exact ⟨1, zero_lt_one, le_top⟩
    · exact ⟨b.toReal, ENNReal.toReal_pos hb.ne' hbtop.ne, by rw [ENNReal.ofReal_toReal hbtop.ne]⟩
  obtain ⟨r, hr0, hrb⟩ := hex_r
  set M : ℝ := μ.real univ
  have hM0 : 0 ≤ M := measureReal_nonneg
  have hex : ∃ ε : ℝ, 0 < ε ∧ ε ^ q * M < r / 2 := by
    rcases eq_or_lt_of_le hM0 with hM | hM
    · refine ⟨1, zero_lt_one, ?_⟩
      rw [← hM, mul_zero]
      linarith
    · set ε : ℝ := min 1 ((r / (4 * M)) ^ (1 / q))
      have hpos : 0 < r / (4 * M) := by positivity
      have hε : 0 < ε := lt_min zero_lt_one (Real.rpow_pos_of_pos hpos _)
      refine ⟨ε, hε, ?_⟩
      have h1 : ε ^ q ≤ ((r / (4 * M)) ^ (1 / q)) ^ q :=
        Real.rpow_le_rpow hε.le (min_le_right _ _) hq.le
      rw [← Real.rpow_mul hpos.le, one_div_mul_cancel hq.ne', Real.rpow_one] at h1
      calc
        ε ^ q * M ≤ (r / (4 * M)) * M := mul_le_mul_of_nonneg_right h1 hM0
        _ = r / 4 := by field_simp [hM.ne']
        _ < r / 2 := by linarith
  obtain ⟨ε, hε, hεM⟩ := hex
  have hεqp : 0 < ε ^ (q - p) := Real.rpow_pos_of_pos hε _
  have hbound_pos : 0 < ENNReal.ofReal ((r / 2) / ε ^ (q - p)) :=
    ENNReal.ofReal_pos.mpr (div_pos (half_pos hr0) hεqp)
  filter_upwards [(tendsto_order.1 hBp).2 _ hbound_pos] with n hn
  have hpt : ∀ x,
      ENNReal.ofReal (|f n x - g x| ^ q) ≤
        ENNReal.ofReal (ε ^ q) +
          ENNReal.ofReal (ε ^ (q - p)) * ENNReal.ofReal (|f n x - g x| ^ p) := by
    intro x
    calc
      ENNReal.ofReal (|f n x - g x| ^ q)
          ≤ ENNReal.ofReal (ε ^ q + ε ^ (q - p) * |f n x - g x| ^ p) :=
            ENNReal.ofReal_le_ofReal (rpow_le_eps_add_rpow (abs_nonneg _) hε hq hqp.le)
      _ = ENNReal.ofReal (ε ^ q) +
            ENNReal.ofReal (ε ^ (q - p)) * ENNReal.ofReal (|f n x - g x| ^ p) := by
            rw [ENNReal.ofReal_add (Real.rpow_nonneg hε.le _)
              (mul_nonneg hεqp.le (Real.rpow_nonneg (abs_nonneg _) _)),
              ENNReal.ofReal_mul hεqp.le]
  calc
    ∫⁻ x in B n, ENNReal.ofReal (|f n x - g x| ^ q) ∂μ
        ≤ ∫⁻ x in B n, (ENNReal.ofReal (ε ^ q) +
            ENNReal.ofReal (ε ^ (q - p)) * ENNReal.ofReal (|f n x - g x| ^ p)) ∂μ :=
          lintegral_mono hpt
    _ = ENNReal.ofReal (ε ^ q) * μ (B n) +
          ENNReal.ofReal (ε ^ (q - p)) *
            ∫⁻ x in B n, ENNReal.ofReal (|f n x - g x| ^ p) ∂μ := by
          rw [lintegral_add_left measurable_const, setLIntegral_const,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (ε ^ q) * μ univ +
          ENNReal.ofReal (ε ^ (q - p)) * ENNReal.ofReal ((r / 2) / ε ^ (q - p)) := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul_of_nonneg_left (measure_mono (subset_univ _)) bot_le
          · exact mul_le_mul_of_nonneg_left hn.le bot_le
    _ = ENNReal.ofReal (ε ^ q * M) + ENNReal.ofReal (r / 2) := by
          have hM_eq : ENNReal.ofReal M = μ univ := by
            simp only [M, Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ univ)]
          rw [← hM_eq, ← ENNReal.ofReal_mul (Real.rpow_nonneg hε.le _),
            ← ENNReal.ofReal_mul hεqp.le, mul_div_cancel₀ _ hεqp.ne']
    _ ≤ ENNReal.ofReal (r / 2) + ENNReal.ofReal (r / 2) := by
          gcongr
    _ = ENNReal.ofReal r := by
          rw [← ENNReal.ofReal_add (half_pos hr0).le (half_pos hr0).le, add_halves]
    _ ≤ b := hrb

/-! ### Proposition 7: Equivalence of `L^p` and `α_p` convergence -/

/-- **Proposition 7 (Lebesgue integral form)** (`\label{L^p and alpha p}` of `arXiv:2504.21531`):
`L^p`-convergence `∫⁻ |f_n - g|^p dμ → 0` is equivalent to `α_p`-convergence together with
vanishing `L^p` integrals on every sequence of measurable sets `E_n` with `μ(E_n) → 0`. -/
theorem tendsto_lintegral_rpow_iff_alphaConvergesTo {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : ℝ} {f : ℕ → α → ℝ} {g : α → ℝ} :
    Tendsto (fun n ↦ ∫⁻ x, ENNReal.ofReal (|f n x - g x| ^ p) ∂μ) atTop (𝓝 0) ↔
      AlphaConvergesTo μ p f g ∧
        ∀ E : ℕ → Set α, (∀ n, MeasurableSet (E n)) →
          Tendsto (fun n ↦ μ (E n)) atTop (𝓝 0) →
          Tendsto (fun n ↦ ∫⁻ x in E n, ENNReal.ofReal (|f n x - g x| ^ p) ∂μ) atTop (𝓝 0) := by
  constructor
  · intro hLp
    refine ⟨AlphaConvergesTo.of_tendsto_lintegral_rpow hLp, fun E _ _ ↦ ?_⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLp
      (fun _ ↦ bot_le) (fun n ↦ setLIntegral_le_lintegral (E n) _)
  · rintro ⟨⟨B, hBm, hBc, hBp⟩, htail⟩
    have hcompl := htail (fun n ↦ (B n)ᶜ) (fun n ↦ (hBm n).compl) hBc
    have heq : (fun n ↦ ∫⁻ x, ENNReal.ofReal (|f n x - g x| ^ p) ∂μ) =
        fun n ↦ (∫⁻ x in B n, ENNReal.ofReal (|f n x - g x| ^ p) ∂μ) +
          (∫⁻ x in (B n)ᶜ, ENNReal.ofReal (|f n x - g x| ^ p) ∂μ) := by
      ext n
      exact (lintegral_add_compl _ (hBm n)).symm
    rw [heq]
    simpa using hBp.add hcompl

/-- **Proposition 7 (Bochner integral form)** (`\label{L^p and alpha p}` of `arXiv:2504.21531`):
for integrable `|f_n - g|^p`, Bochner `L^p`-convergence `∫ |f_n - g|^p dμ → 0` is equivalent to
`α_p`-convergence together with vanishing Bochner `L^p` integrals on shrinking measurable sets. -/
theorem tendsto_integral_rpow_iff_alphaConvergesTo {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : ℝ} {f : ℕ → α → ℝ} {g : α → ℝ}
    (hint : ∀ n, Integrable (fun x ↦ |f n x - g x| ^ p) μ) :
    Tendsto (fun n ↦ ∫ x, |f n x - g x| ^ p ∂μ) atTop (𝓝 0) ↔
      AlphaConvergesTo μ p f g ∧
        ∀ E : ℕ → Set α, (∀ n, MeasurableSet (E n)) →
          Tendsto (fun n ↦ μ (E n)) atTop (𝓝 0) →
          Tendsto (fun n ↦ ∫ x in E n, |f n x - g x| ^ p ∂μ) atTop (𝓝 0) := by
  have hEq : ∀ n (s : Set α),
      ∫⁻ x in s, ENNReal.ofReal (|f n x - g x| ^ p) ∂μ =
        ENNReal.ofReal (∫ x in s, |f n x - g x| ^ p ∂μ) := fun n s ↦
    (ofReal_integral_eq_lintegral_ofReal (hint n).integrableOn
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)).symm
  have hEq_univ : ∀ n,
      ∫⁻ x, ENNReal.ofReal (|f n x - g x| ^ p) ∂μ =
        ENNReal.ofReal (∫ x, |f n x - g x| ^ p ∂μ) := fun n ↦
    (ofReal_integral_eq_lintegral_ofReal (hint n)
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)).symm
  have hiff_tendsto : ∀ (u : ℕ → ℝ), (∀ n, 0 ≤ u n) →
      (Tendsto u atTop (𝓝 0) ↔ Tendsto (fun n ↦ ENNReal.ofReal (u n)) atTop (𝓝 0)) := by
    intro u hu
    constructor
    · intro h; simpa using ENNReal.tendsto_ofReal h
    · intro h
      have h1 := (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).comp h
      simpa [Function.comp_def, ENNReal.toReal_ofReal (hu _)] using h1
  have hfull : Tendsto (fun n ↦ ∫ x, |f n x - g x| ^ p ∂μ) atTop (𝓝 0) ↔
      Tendsto (fun n ↦ ∫⁻ x, ENNReal.ofReal (|f n x - g x| ^ p) ∂μ) atTop (𝓝 0) := by
    rw [hiff_tendsto _ (fun n ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
    simp_rw [hEq_univ]
  rw [hfull, tendsto_lintegral_rpow_iff_alphaConvergesTo]
  refine and_congr_right fun _ ↦ forall₃_congr fun E hEm _ ↦ ?_
  rw [hiff_tendsto _ (fun n ↦ setIntegral_nonneg (hEm n)
    fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
  simp_rw [hEq]

/-! ### Theorem 8: `α_p`-convergence and convergence in measure -/

/-- **Theorem 8 (forward direction)** (`\label{alpha p and measure}` of `arXiv:2504.21531`):
on any measure space (without requiring finite total measure or global `L^p` integrability),
`α_p`-convergence (`p > 0`) of measurable functions implies convergence in measure. -/
theorem tendstoInMeasure_of_alphaConvergesTo {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : ℝ} (hp : 0 < p) {f : ℕ → α → ℝ} {g : α → ℝ}
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    (hα : AlphaConvergesTo μ p f g) :
    TendstoInMeasure μ f atTop g := by
  obtain ⟨B, hBm, hBc, hBp⟩ := hα
  rw [TendstoInMeasure]
  intro ε hε
  have hex_δ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ ε := by
    rcases eq_top_or_lt_top ε with rfl | hεtop
    · exact ⟨1, zero_lt_one, le_top⟩
    · have hpos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεtop.ne
      exact ⟨ε.toReal, hpos, by rw [ENNReal.ofReal_toReal hεtop.ne]⟩
  obtain ⟨δ, hδ0, hδε⟩ := hex_δ
  have hδp : 0 < δ ^ p := Real.rpow_pos_of_pos hδ0 p
  have hbound : ∀ n, μ {x | ε ≤ edist (f n x) (g x)} ≤
      μ (B n)ᶜ +
        (ENNReal.ofReal (δ ^ p))⁻¹ *
          ∫⁻ x in B n, ENNReal.ofReal (|f n x - g x| ^ p) ∂μ := by
    intro n
    have hsub : {x | ε ≤ edist (f n x) (g x)} ⊆
        (B n)ᶜ ∪ (B n ∩ {x | δ ^ p ≤ |f n x - g x| ^ p}) := by
      intro x hx
      by_cases hxB : x ∈ B n
      · refine Or.inr ⟨hxB, ?_⟩
        rw [Set.mem_ofPred_eq] at hx ⊢
        have hxδ : ENNReal.ofReal δ ≤ edist (f n x) (g x) := hδε.trans hx
        rw [edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg, Real.dist_eq] at hxδ
        exact Real.rpow_le_rpow hδ0.le hxδ hp.le
      · exact Or.inl hxB
    have hmarkov : μ (B n ∩ {x | δ ^ p ≤ |f n x - g x| ^ p}) ≤
        (ENNReal.ofReal (δ ^ p))⁻¹ *
          ∫⁻ x in B n, ENNReal.ofReal (|f n x - g x| ^ p) ∂μ := by
      have hm : AEMeasurable (fun x ↦ ENNReal.ofReal (|f n x - g x| ^ p)) (μ.restrict (B n)) := by
        have hm' : Measurable (fun x ↦ ENNReal.ofReal (|f n x - g x| ^ p)) := by fun_prop
        exact hm'.aemeasurable
      have hlin := mul_meas_ge_le_lintegral₀ hm (ENNReal.ofReal (δ ^ p))
      have hset_eq :
          {x | ENNReal.ofReal (δ ^ p) ≤ ENNReal.ofReal (|f n x - g x| ^ p)} =
            {x | δ ^ p ≤ |f n x - g x| ^ p} := by
        ext x
        exact ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg (abs_nonneg _) _)
      rw [hset_eq, Measure.restrict_apply' (hBm n), Set.inter_comm] at hlin
      calc
        μ (B n ∩ {x | δ ^ p ≤ |f n x - g x| ^ p})
            = (ENNReal.ofReal (δ ^ p))⁻¹ *
                (ENNReal.ofReal (δ ^ p) * μ (B n ∩ {x | δ ^ p ≤ |f n x - g x| ^ p})) := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hδp).ne'
                ENNReal.ofReal_ne_top, one_mul]
        _ ≤ (ENNReal.ofReal (δ ^ p))⁻¹ *
              ∫⁻ x in B n, ENNReal.ofReal (|f n x - g x| ^ p) ∂μ :=
            mul_le_mul_of_nonneg_left hlin bot_le
    exact (measure_mono hsub).trans (measure_union_le _ _) |>.trans (add_le_add_right hmarkov _)
  have hlim : Tendsto
      (fun n ↦ μ (B n)ᶜ +
        (ENNReal.ofReal (δ ^ p))⁻¹ * ∫⁻ x in B n, ENNReal.ofReal (|f n x - g x| ^ p) ∂μ)
      atTop (𝓝 0) := by
    have hinv_ne_top : (ENNReal.ofReal (δ ^ p))⁻¹ ≠ ∞ :=
      ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hδp).ne'
    have h1 : Tendsto
        (fun n ↦ (ENNReal.ofReal (δ ^ p))⁻¹ *
          ∫⁻ x in B n, ENNReal.ofReal (|f n x - g x| ^ p) ∂μ)
        atTop (𝓝 0) := by
      simpa using (ENNReal.Tendsto.const_mul hBp (Or.inr hinv_ne_top))
    simpa using hBc.add h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ bot_le) hbound

/-- **Theorem 8 (converse on finite measure spaces)** (`\label{alpha p and measure}` of
`arXiv:2504.21531`): on a finite measure space, convergence in measure of measurable functions
implies `α_p`-convergence for every `p > 0`. -/
theorem alphaConvergesTo_of_tendstoInMeasure {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {p : ℝ} (hp : 0 < p)
    {f : ℕ → α → ℝ} {g : α → ℝ} (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    (hm : TendstoInMeasure μ f atTop g) :
    AlphaConvergesTo μ p f g := by
  have hex_seq : ∃ N : ℕ → ℕ, StrictMono N ∧
      ∀ m : ℕ, ∀ n ≥ N m,
        μ {x | ENNReal.ofReal (((m + 1 : ℝ))⁻¹) ≤ edist (f n x) (g x)} ≤
          ENNReal.ofReal ((m + 1 : ℝ)⁻¹) := by
    have step : ∀ m : ℕ, ∃ K : ℕ, ∀ n ≥ K,
        μ {x | ENNReal.ofReal (((m + 1 : ℝ))⁻¹) ≤ edist (f n x) (g x)} ≤
          ENNReal.ofReal ((m + 1 : ℝ)⁻¹) := by
      intro m
      have hpos : (0 : ℝ) < ((m + 1 : ℝ))⁻¹ := by positivity
      have hev := (tendsto_order.1 (hm (ENNReal.ofReal ((m + 1 : ℝ)⁻¹))
        (ENNReal.ofReal_pos.mpr hpos))).2
        (ENNReal.ofReal ((m + 1 : ℝ)⁻¹)) (ENNReal.ofReal_pos.mpr hpos)
      rw [eventually_atTop] at hev
      obtain ⟨K, hK⟩ := hev
      exact ⟨K, fun n hn ↦ (hK n hn).le⟩
    choose K hK using step
    refine ⟨Nat.rec (K 0) (fun m prev ↦ max (prev + 1) (K (m + 1))), ?_, ?_⟩
    · refine strictMono_nat_of_lt_succ fun m ↦ ?_
      exact (Nat.lt_succ_self _).trans_le (le_max_left _ _)
    · intro m
      induction m with
      | zero => exact hK 0
      | succ m _ =>
        intro n hn
        exact hK (m + 1) n ((le_max_right _ _).trans hn)
  obtain ⟨N, hNmono, hNbound⟩ := hex_seq
  let mOf : ℕ → ℕ := fun n ↦
    ((Finset.range (n + 1)).filter (fun m ↦ N m ≤ n)).sup id
  have hmOf_le : ∀ {m n : ℕ}, N m ≤ n → m ≤ mOf n := by
    intro m n hmn
    have hm_le_n : m ≤ n := (hNmono.id_le m).trans hmn
    have hmem : m ∈ (Finset.range (n + 1)).filter (fun k ↦ N k ≤ n) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hm_le_n), hmn⟩
    exact Finset.le_sup (f := id) hmem
  have hNmOf : ∀ {n : ℕ}, N 0 ≤ n → N (mOf n) ≤ n := by
    intro n hn0
    have hne : ((Finset.range (n + 1)).filter (fun k ↦ N k ≤ n)).Nonempty :=
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), hn0⟩⟩
    obtain ⟨m, hm, hsup⟩ := Finset.exists_mem_eq_sup _ hne id
    rw [show mOf n = m from hsup]
    exact (Finset.mem_filter.mp hm).2
  have hmOf_tendsto : Tendsto mOf atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    refine ⟨N M, fun n hn ↦ hmOf_le hn⟩
  let B : ℕ → Set α := fun n ↦ {x | dist (f n x) (g x) < ((mOf n + 1 : ℝ))⁻¹}
  refine ⟨B, fun n ↦ measurableSet_lt ((hf n).dist hg) measurable_const, ?_, ?_⟩
  · have hcompl : ∀ n, (B n)ᶜ =
        {x | ENNReal.ofReal (((mOf n + 1 : ℝ))⁻¹) ≤ edist (f n x) (g x)} := by
      intro n
      ext x
      simp only [B, mem_compl_iff, Set.mem_ofPred_eq, not_lt, edist_dist]
      exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).symm
    have hlim_rhs : Tendsto (fun n ↦ ENNReal.ofReal ((mOf n + 1 : ℝ)⁻¹)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ ↦ ((m + 1 : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using ENNReal.tendsto_ofReal (h1.comp hmOf_tendsto)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
      (Eventually.of_forall fun _ ↦ bot_le) ?_
    filter_upwards [eventually_ge_atTop (N 0)] with n hn0
    rw [hcompl]
    exact hNbound (mOf n) n (hNmOf hn0)
  · have hle : ∀ n, ∫⁻ x in B n, ENNReal.ofReal (|f n x - g x| ^ p) ∂μ ≤
        ENNReal.ofReal (((mOf n + 1 : ℝ)⁻¹) ^ p) * μ univ := by
      intro n
      calc
        ∫⁻ x in B n, ENNReal.ofReal (|f n x - g x| ^ p) ∂μ
            ≤ ∫⁻ _ in B n, ENNReal.ofReal (((mOf n + 1 : ℝ)⁻¹) ^ p) ∂μ := by
              refine setLIntegral_mono' (measurableSet_lt ((hf n).dist hg) measurable_const)
                fun x hx ↦ ?_
              rw [Set.mem_ofPred_eq, Real.dist_eq] at hx
              exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) hx.le hp.le)
        _ = ENNReal.ofReal (((mOf n + 1 : ℝ)⁻¹) ^ p) * μ (B n) := setLIntegral_const _ _
        _ ≤ ENNReal.ofReal (((mOf n + 1 : ℝ)⁻¹) ^ p) * μ univ := by
              gcongr
              exact subset_univ _
    have hlim_rhs :
        Tendsto (fun n ↦ ENNReal.ofReal (((mOf n + 1 : ℝ)⁻¹) ^ p) * μ univ) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ ↦ ((m + 1 : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h2 : Tendsto (fun m : ℕ ↦ (((m + 1 : ℝ))⁻¹) ^ p) atTop (𝓝 0) := by
        have hc := ((Real.continuous_rpow_const hp.le).tendsto 0).comp h1
        simpa [Function.comp_def, Real.zero_rpow hp.ne'] using hc
      have h3 : Tendsto (fun n ↦ ENNReal.ofReal (((mOf n + 1 : ℝ)⁻¹) ^ p)) atTop (𝓝 0) := by
        simpa using ENNReal.tendsto_ofReal (h2.comp hmOf_tendsto)
      simpa using ENNReal.Tendsto.mul_const h3 (Or.inr (measure_ne_top μ univ))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_rhs
      (fun _ ↦ bot_le) hle

/-- **Theorem 8 (equivalence)** (`\label{alpha p and measure}` of `arXiv:2504.21531`): on a
finite measure space, `α_p`-convergence (`p > 0`) and convergence in measure are equivalent for
all measurable functions (with no global `L^p` integrability assumption). -/
theorem alphaConvergesTo_iff_tendstoInMeasure {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {p : ℝ} (hp : 0 < p)
    {f : ℕ → α → ℝ} {g : α → ℝ} (hf : ∀ n, Measurable (f n)) (hg : Measurable g) :
    AlphaConvergesTo μ p f g ↔ TendstoInMeasure μ f atTop g :=
  ⟨tendstoInMeasure_of_alphaConvergesTo hp hf hg, alphaConvergesTo_of_tendstoInMeasure hp hf hg⟩

/-! ### Proposition 9 & Theorem 10: Endpoint tail criterion for `L¹(0, 1)` convergence -/

/-- **Proposition 9** (`\label{weak}` of `arXiv:2504.21531`): if `μ_n ⇒ μ` and there exists
`δ ∈ (0, 1/2)` such that the endpoint tail integrals `∫_{(0, δ)} |q_n - q|` and
`∫_{(1 - δ, 1)} |q_n - q|` vanish as `n → ∞`, then `q_n → q` in `L¹(0, 1)`. -/
theorem tendsto_integral_abs_quantile_sub_of_endpoint
    (μs : ℕ → Measure ℝ) (μ : Measure ℝ) (hw : WeaklyConvergesTo μs μ)
    (hqs : ∀ n, IntegrableOn (μs n).quantile (Ioo (0 : ℝ) 1))
    (hq : IntegrableOn μ.quantile (Ioo (0 : ℝ) 1))
    {δ : ℝ} (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2)
    (hleft : Tendsto (fun n ↦ ∫ u in Ioo (0 : ℝ) δ, |(μs n).quantile u - μ.quantile u|)
      atTop (𝓝 0))
    (hright : Tendsto (fun n ↦ ∫ u in Ioo (1 - δ) 1, |(μs n).quantile u - μ.quantile u|)
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ u in Ioo (0 : ℝ) 1, |(μs n).quantile u - μ.quantile u|)
      atTop (𝓝 0) := by
  have hδ1 : δ < 1 - δ := by linarith
  have h1δ1 : 1 - δ < 1 := by linarith
  have hae := tendsto_quantile_ae_of_weaklyConvergesTo μs μ hw
  have hex_pt : ∀ {a b : ℝ}, 0 ≤ a → a < b → b ≤ 1 →
      ∃ u ∈ Ioo a b, Tendsto (fun n ↦ (μs n).quantile u) atTop (𝓝 (μ.quantile u)) := by
    intro a b ha0 hab hb1
    by_contra! hall
    have hsub : Ioo a b ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo ha0 hb1
    have hnull : (volume.restrict (Ioo (0 : ℝ) 1)) {u | ¬ Tendsto (fun n ↦ (μs n).quantile u)
        atTop (𝓝 (μ.quantile u))} = 0 := ae_iff.mp hae
    have hle : (volume.restrict (Ioo (0 : ℝ) 1)) (Ioo a b) ≤ 0 :=
      hnull ▸ measure_mono fun u hu ↦ hall u hu
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hsub, Real.volume_Ioo] at hle
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).not_ge hle
  obtain ⟨u₁, hu₁, hconv₁⟩ := hex_pt le_rfl hδ0 (by linarith)
  obtain ⟨u₂, hu₂, hconv₂⟩ := hex_pt (by linarith) h1δ1 le_rfl
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    ((tendsto_order.1 hconv₁).1 (μ.quantile u₁ - 1) (by linarith))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    ((tendsto_order.1 hconv₂).2 (μ.quantile u₂ + 1) (by linarith))
  let N₀ : ℕ := max N₁ N₂
  let M : ℝ := max |μ.quantile u₁ - 1| |μ.quantile u₂ + 1|
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (le_max_left _ _)
  -- Middle integral on `(δ, 1 - δ)` converges to `0` by dominated convergence.
  have hmid : Tendsto (fun n ↦ ∫ u in Ioo δ (1 - δ), |(μs n).quantile u - μ.quantile u|)
      atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat N₀]
    let νmid : Measure ℝ := volume.restrict (Ioo δ (1 - δ))
    have hνmid : IsFiniteMeasure νmid := ⟨by simp [νmid]⟩
    have hdom : ∀ k : ℕ, ∀ᵐ u ∂νmid,
        ‖|(μs (k + N₀)).quantile u - μ.quantile u|‖ ≤ M + |μ.quantile u| := by
      intro k
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hn1 : N₁ ≤ k + N₀ := (le_max_left N₁ N₂).trans (Nat.le_add_left N₀ k)
      have hn2 : N₂ ≤ k + N₀ := (le_max_right N₁ N₂).trans (Nat.le_add_left N₀ k)
      have hu1_mem : u₁ ∈ Ioo (0 : ℝ) 1 := ⟨hu₁.1, hu₁.2.trans (by linarith)⟩
      have hu_mem : u ∈ Ioo (0 : ℝ) 1 := ⟨hδ0.trans hu.1, hu.2.trans h1δ1⟩
      have hu2_mem : u₂ ∈ Ioo (0 : ℝ) 1 := ⟨(by linarith : 0 < 1 - δ).trans hu₂.1, hu₂.2⟩
      have hlo : μ.quantile u₁ - 1 ≤ (μs (k + N₀)).quantile u :=
        (hN₁ _ hn1).le.trans
          ((μs (k + N₀)).monotoneOn_quantile hu1_mem hu_mem (hu₁.2.trans hu.1).le)
      have hhi : (μs (k + N₀)).quantile u ≤ μ.quantile u₂ + 1 :=
        ((μs (k + N₀)).monotoneOn_quantile hu_mem hu2_mem (hu.2.trans hu₂.1).le).trans
          (hN₂ _ hn2).le
      have habs_qn : |(μs (k + N₀)).quantile u| ≤ M := by
        rw [abs_le]
        refine ⟨?_, ?_⟩
        · have := neg_abs_le (μ.quantile u₁ - 1)
          have := le_max_left |μ.quantile u₁ - 1| |μ.quantile u₂ + 1|
          linarith
        · have := le_abs_self (μ.quantile u₂ + 1)
          have := le_max_right |μ.quantile u₁ - 1| |μ.quantile u₂ + 1|
          linarith
      rw [Real.norm_eq_abs, abs_abs]
      exact (abs_sub _ _).trans (add_le_add_left habs_qn _)
    have hbound_int : Integrable (fun u ↦ M + |μ.quantile u|) νmid := by
      have hq_mid : IntegrableOn μ.quantile (Ioo δ (1 - δ)) :=
        hq.mono_set (Ioo_subset_Ioo hδ0.le h1δ1.le)
      exact (integrable_const M).add hq_mid.abs
    have hmeas : ∀ k : ℕ,
        AEStronglyMeasurable (fun u ↦ |(μs (k + N₀)).quantile u - μ.quantile u|) νmid :=
      fun k ↦ ((Measure.measurable_quantile (μs (k + N₀))).sub
        (Measure.measurable_quantile μ)).norm.aestronglyMeasurable
    have hae_mid : ∀ᵐ u ∂νmid,
        Tendsto (fun k ↦ |(μs (k + N₀)).quantile u - μ.quantile u|) atTop (𝓝 0) := by
      have hae' : ∀ᵐ u ∂νmid,
          Tendsto (fun n ↦ (μs n).quantile u) atTop (𝓝 (μ.quantile u)) := by
        refine ae_mono (Measure.restrict_mono (Ioo_subset_Ioo hδ0.le h1δ1.le) le_rfl) hae
      filter_upwards [hae'] with u hu
      have hsub : Tendsto (fun k ↦ (μs (k + N₀)).quantile u - μ.quantile u)
          atTop (𝓝 (μ.quantile u - μ.quantile u)) :=
        (hu.comp (tendsto_add_atTop_nat N₀)).sub tendsto_const_nhds
      rw [sub_self] at hsub
      simpa [abs_zero] using hsub.abs
    simpa using tendsto_integral_of_dominated_convergence (fun u ↦ M + |μ.quantile u|)
      hmeas hbound_int hdom hae_mid
  -- Split `Ioo 0 1` into `Ioo 0 δ`, `Ioo δ (1 - δ)`, and `Ioo (1 - δ) 1` (up to null endpoints).
  have hsplit : ∀ n : ℕ,
      ∫ u in Ioo (0 : ℝ) 1, |(μs n).quantile u - μ.quantile u| =
        (∫ u in Ioo (0 : ℝ) δ, |(μs n).quantile u - μ.quantile u|) +
        (∫ u in Ioo δ (1 - δ), |(μs n).quantile u - μ.quantile u|) +
        (∫ u in Ioo (1 - δ) 1, |(μs n).quantile u - μ.quantile u|) := by
    intro n
    set g : ℝ → ℝ := fun u ↦ |(μs n).quantile u - μ.quantile u|
    have hg : IntegrableOn g (Ioo (0 : ℝ) 1) := ((hqs n).sub hq).abs
    have h1 : Ioo (0 : ℝ) (1 - δ) =ᵐ[volume] (Ioo (0 : ℝ) δ ∪ Ioo δ (1 - δ) : Set ℝ) := by
      rw [ae_eq_set]
      refine ⟨measure_mono_null (fun x hx ↦ ?_) (measure_singleton δ),
        measure_mono_null (fun x hx ↦ ?_) (measure_singleton δ)⟩
      · simp only [Set.mem_sdiff, mem_union, mem_Ioo, mem_singleton_iff, not_or, not_and_or,
          not_lt] at hx ⊢
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rcases hx.2.1 with h0 | hδ <;> linarith [hx.1.1, hx.1.2]
        · rcases hx.2.2 with hδ | h1' <;> linarith [hx.1.1, hx.1.2]
      · simp only [Set.mem_sdiff, mem_union, mem_Ioo, mem_singleton_iff] at hx ⊢
        rcases hx.1 with ⟨hx0, hxδ⟩ | ⟨hδx, hx1⟩
        · exact absurd ⟨hx0, hxδ.trans hδ1⟩ hx.2
        · exact absurd ⟨hδ0.trans hδx, hx1⟩ hx.2
    have h2 : Ioo (0 : ℝ) 1 =ᵐ[volume] (Ioo (0 : ℝ) (1 - δ) ∪ Ioo (1 - δ) 1 : Set ℝ) := by
      rw [ae_eq_set]
      refine ⟨measure_mono_null (fun x hx ↦ ?_) (measure_singleton (1 - δ)),
        measure_mono_null (fun x hx ↦ ?_) (measure_singleton (1 - δ))⟩
      · simp only [Set.mem_sdiff, mem_union, mem_Ioo, mem_singleton_iff, not_or, not_and_or,
          not_lt] at hx ⊢
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rcases hx.2.1 with h0 | h1δ <;> linarith [hx.1.1, hx.1.2]
        · rcases hx.2.2 with h1δ | h1' <;> linarith [hx.1.1, hx.1.2]
      · simp only [Set.mem_sdiff, mem_union, mem_Ioo, mem_singleton_iff] at hx ⊢
        rcases hx.1 with ⟨hx0, hx1δ⟩ | ⟨h1δx, hx1⟩
        · exact absurd ⟨hx0, hx1δ.trans h1δ1⟩ hx.2
        · exact absurd ⟨(by linarith : 0 < 1 - δ).trans h1δx, hx1⟩ hx.2
    have hdisj1 : Disjoint (Ioo (0 : ℝ) δ) (Ioo δ (1 - δ)) := by
      rw [Set.disjoint_left]; intro x h1' h2'; linarith [h1'.2, h2'.1]
    have hdisj2 : Disjoint (Ioo (0 : ℝ) (1 - δ)) (Ioo (1 - δ) 1) := by
      rw [Set.disjoint_left]; intro x h1' h2'; linarith [h1'.2, h2'.1]
    rw [setIntegral_congr_set h2,
      setIntegral_union hdisj2 measurableSet_Ioo
        (hg.mono_set (Ioo_subset_Ioo_right h1δ1.le))
        (hg.mono_set (Ioo_subset_Ioo_left (by linarith))),
      setIntegral_congr_set h1,
      setIntegral_union hdisj1 measurableSet_Ioo
        (hg.mono_set (Ioo_subset_Ioo_right (by linarith)))
        (hg.mono_set (Ioo_subset_Ioo hδ0.le h1δ1.le))]
  have heq_fn :
      (fun n ↦ ∫ u in Ioo (0 : ℝ) 1, |(μs n).quantile u - μ.quantile u|) =
        fun n ↦ (∫ u in Ioo (0 : ℝ) δ, |(μs n).quantile u - μ.quantile u|) +
          (∫ u in Ioo δ (1 - δ), |(μs n).quantile u - μ.quantile u|) +
          (∫ u in Ioo (1 - δ) 1, |(μs n).quantile u - μ.quantile u|) :=
    funext hsplit
  rw [heq_fn]
  simpa using (hleft.add hmid).add hright

/-- **Proposition 9 (`max` form)** (`\label{weak}`, eq. `\label{delta integral}` of
`arXiv:2504.21531`): if `μ_n ⇒ μ` and `max (∫_{(0, δ)} |q_n - q|, ∫_{(1 - δ, 1)} |q_n - q|) → 0`
for some `δ ∈ (0, 1/2)`, then `q_n → q` in `L¹(0, 1)`. -/
theorem tendsto_integral_abs_quantile_sub_of_max_endpoint
    (μs : ℕ → Measure ℝ) (μ : Measure ℝ) (hw : WeaklyConvergesTo μs μ)
    (hqs : ∀ n, IntegrableOn (μs n).quantile (Ioo (0 : ℝ) 1))
    (hq : IntegrableOn μ.quantile (Ioo (0 : ℝ) 1))
    {δ : ℝ} (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2)
    (hmax : Tendsto
      (fun n ↦ max (∫ u in Ioo (0 : ℝ) δ, |(μs n).quantile u - μ.quantile u|)
        (∫ u in Ioo (1 - δ) 1, |(μs n).quantile u - μ.quantile u|))
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ u in Ioo (0 : ℝ) 1, |(μs n).quantile u - μ.quantile u|)
      atTop (𝓝 0) :=
  tendsto_integral_abs_quantile_sub_of_endpoint μs μ hw hqs hq hδ0 hδhalf
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmax
      (fun _ ↦ setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ abs_nonneg _)
      (fun _ ↦ le_max_left _ _))
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmax
      (fun _ ↦ setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ abs_nonneg _)
      (fun _ ↦ le_max_right _ _))

/-- **Theorem 10** (`\label{thm:Assume-the-sequence}` of `arXiv:2504.21531`): under the hypotheses
of Proposition 9, Gross's conformal maps `G_n` converge to `G` uniformly on every compact subset
`K ⊆ Metric.ball (0 : ℂ) 1`. -/
theorem tendstoUniformlyOn_grossMap_of_endpoint
    (μs : ℕ → Measure ℝ) (μ : Measure ℝ) (hw : WeaklyConvergesTo μs μ)
    (hqs : ∀ n, IntegrableOn (μs n).quantile (Ioo (0 : ℝ) 1))
    (hq : IntegrableOn μ.quantile (Ioo (0 : ℝ) 1))
    {δ : ℝ} (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2)
    (hleft : Tendsto (fun n ↦ ∫ u in Ioo (0 : ℝ) δ, |(μs n).quantile u - μ.quantile u|)
      atTop (𝓝 0))
    (hright : Tendsto (fun n ↦ ∫ u in Ioo (1 - δ) 1, |(μs n).quantile u - μ.quantile u|)
      atTop (𝓝 0))
    {K : Set ℂ} (hK : IsCompact K) (hKsub : K ⊆ Metric.ball (0 : ℂ) 1) :
    TendstoUniformlyOn (fun n ↦ grossMap (μs n).quantile) (grossMap μ.quantile) atTop K :=
  tendstoUniformlyOn_grossMap hqs hq
    (tendsto_integral_abs_quantile_sub_of_endpoint μs μ hw hqs hq hδ0 hδhalf hleft hright)
    hK hKsub

end Papers.arxiv_2504_21531
