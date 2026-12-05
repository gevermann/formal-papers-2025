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

public import Papers.arxiv_2501_10815.PropertiesP1
public import PaperLib.InformationTheory.Renyi.Differential

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Properties P2 and P3 for PREDEP

Formalization of Property P2 ($\alpha_{Y \mid X} = 0 \iff X \perp Y$, including the quotient
integral representation of $S_{Y \mid X} - S_Y$) and Property P3 (connection with quadratic Rényi
differential entropy $H_2$ and the negative-entropy Pareto example $f(x) = 3 x^{-4}$ on
$[1, \infty)$), proved under standard Lean axioms.

## Main declarations

* `HasBivariatePDF.indepFun_iff_ae_eq_marginal_mul`,
  `HasBivariatePDF.condPDF_ae_eq_marginalDensityY_of_indepFun`: density-factorization
  characterizations of stochastic independence $X \perp Y$.
* `HasBivariatePDF.condPredRate_sub_marginalPredRateY_eq_integral_div`: quotient-integral identity
  $S_{Y \mid X} - S_Y = \int (\int (f(x, y) - f_Y(y) f_X(x))^2 / f_X(x)\,dy)\,dx$.
* `HasBivariatePDF.predep_eq_zero_of_indepFun`, `HasBivariatePDF.indepFun_of_predep_eq_zero`,
  `HasBivariatePDF.predep_eq_zero_iff_indepFun`,
  `HasBivariatePDF.predepENN_eq_zero_iff_indepFun`: Property P2 in both finite-$L^2$ reals and
  extended reals.
* `renyiDiffEntropy_two_eq`, `marginalPredRateY_eq_exp_neg_renyiDiffEntropy`,
  `marginalPredRateX_eq_exp_neg_renyiDiffEntropy`, `predep_eq_one_sub_exp_neg_renyiDiffEntropy`:
  quadratic Rényi differential entropy identities $S_Y = e^{-H_2(f_Y)}$ and $S_X = e^{-H_2(f_X)}$.
* `invQuarticPDF`, `isProbabilityDensity_invQuarticPDF`, `integral_invQuarticPDF_sq`,
  `renyiDiffEntropy_two_invQuarticPDF`, `renyiDiffEntropy_two_invQuarticPDF_neg`,
  `renyiDiffEntropy_two_invQuarticPDF_bounds`: continuous density $3 x^{-4}$ on $[1, \infty)$ with
  $H_2(f) = -\log(9 / 7) \in (-0.252, -0.251) < 0$.

## Source correspondence

- `main.tex` (`arXiv:2501.10815v1`):
  - Section 4 (`\label{sec:properties}`, lines 278–280) and Appendix Section C (lines 640–673):
    Property P2 ($\alpha_{Y \mid X} = 0 \iff X \perp Y$ and quotient-integral proof).
  - Section 4 (line 280) and Appendix Section C (lines 674–682): Property P3 (quadratic Rényi
    entropy relation and $3 x^{-4}$ negative-entropy example).
-/

public section

namespace Papers.arxiv_2501_10815

open MeasureTheory ProbabilityTheory Real Set InformationTheory
open scoped ENNReal

section PropertyP2

/-- Under `HasBivariatePDF`, $X$ and $Y$ are independent if and only if
$f(x, y) = f_X(x) f_Y(y)$ almost everywhere on $\mathbb{R} \times \mathbb{R}$. -/
theorem HasBivariatePDF.indepFun_iff_ae_eq_marginal_mul {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} {f : ℝ → ℝ → ℝ} [IsProbabilityMeasure P]
    (h : HasBivariatePDF X Y P f) :
    X ⟂ᵢ[P] Y ↔
      ∀ᵐ p : ℝ × ℝ ∂volume, f p.1 p.2 = marginalDensityX f p.1 * marginalDensityY f p.2 := by
  have _ : HasPDF (fun ω ↦ (X ω, Y ω)) P (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact h.hasPDF_prod
  have _ : HasPDF X P volume := h.hasPDF_fst
  have _ : HasPDF Y P volume := h.hasPDF_snd
  have hjoint : pdf (fun ω ↦ (X ω, Y ω)) P (volume.prod volume) =ᵐ[volume.prod volume]
      fun p : ℝ × ℝ ↦ ENNReal.ofReal (f p.1 p.2) := by
    rw [← Measure.volume_eq_prod]
    exact (pdf.eq_of_map_eq_withDensity (fun p : ℝ × ℝ ↦ ENNReal.ofReal (f p.1 p.2))
      h.measurable_ofReal_uncurry.aemeasurable).mp h.map_eq_withDensity
  have hfst : pdf X P volume =ᵐ[volume] fun x ↦ ENNReal.ofReal (marginalDensityX f x) := by
    refine (pdf.eq_of_map_eq_withDensity (fun x ↦ ENNReal.ofReal (marginalDensityX f x))
      (HasBivariatePDF.measurable_marginalDensityX h).ennreal_ofReal.aemeasurable).mp ?_
    rw [h.map_fst_eq_withDensity]
    simp_rw [marginalDensityX_apply]
  have hsnd : pdf Y P volume =ᵐ[volume] fun y ↦ ENNReal.ofReal (marginalDensityY f y) := by
    refine (pdf.eq_of_map_eq_withDensity (fun y ↦ ENNReal.ofReal (marginalDensityY f y))
      (HasBivariatePDF.measurable_marginalDensityY h).ennreal_ofReal.aemeasurable).mp ?_
    rw [h.map_snd_eq_withDensity]
    simp_rw [marginalDensityY_apply]
  have hfst_prod : (fun p : ℝ × ℝ ↦ pdf X P volume p.1) =ᵐ[volume.prod volume]
      fun p : ℝ × ℝ ↦ ENNReal.ofReal (marginalDensityX f p.1) :=
    Measure.quasiMeasurePreserving_fst.ae_eq_comp hfst
  have hsnd_prod : (fun p : ℝ × ℝ ↦ pdf Y P volume p.2) =ᵐ[volume.prod volume]
      fun p : ℝ × ℝ ↦ ENNReal.ofReal (marginalDensityY f p.2) :=
    Measure.quasiMeasurePreserving_snd.ae_eq_comp hsnd
  rw [pdf.indepFun_iff_pdf_prod_eq_pdf_mul_pdf (μ := volume) (ν := volume)]
  rw [← Measure.volume_eq_prod] at hjoint hfst_prod hsnd_prod ⊢
  constructor
  · intro hind
    filter_upwards [hjoint, hfst_prod, hsnd_prod, hind] with p hp h1 h2 hprod
    have hof : ENNReal.ofReal (f p.1 p.2) =
        ENNReal.ofReal (marginalDensityX f p.1 * marginalDensityY f p.2) := by
      rw [← hp, hprod, h1, h2, ENNReal.ofReal_mul (marginalDensityX_nonneg h.nonneg p.1)]
    exact (ENNReal.ofReal_eq_ofReal_iff (h.nonneg p.1 p.2)
      (mul_nonneg (marginalDensityX_nonneg h.nonneg p.1)
        (marginalDensityY_nonneg h.nonneg p.2))).mp hof
  · intro hae
    filter_upwards [hjoint, hfst_prod, hsnd_prod, hae] with p hp h1 h2 heq
    rw [hp, h1, h2, heq, ENNReal.ofReal_mul (marginalDensityX_nonneg h.nonneg p.1)]

private lemma measurableSet_eq_marginal_mul {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} {f : ℝ → ℝ → ℝ} (h : HasBivariatePDF X Y P f) :
    MeasurableSet {p : ℝ × ℝ | f p.1 p.2 = marginalDensityX f p.1 * marginalDensityY f p.2} :=
  measurableSet_eq_fun h.measurable_uncurry
    (((HasBivariatePDF.measurable_marginalDensityX h).comp measurable_fst).mul
      ((HasBivariatePDF.measurable_marginalDensityY h).comp measurable_snd))

private lemma ae_ae_eq_marginal_mul_iff_indepFun {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} {f : ℝ → ℝ → ℝ} [IsProbabilityMeasure P]
    (h : HasBivariatePDF X Y P f) :
    (∀ᵐ x ∂volume, ∀ᵐ y ∂volume, f x y = marginalDensityX f x * marginalDensityY f y) ↔
      X ⟂ᵢ[P] Y := by
  rw [HasBivariatePDF.indepFun_iff_ae_eq_marginal_mul h, Measure.volume_eq_prod,
    Measure.ae_prod_iff_ae_ae (measurableSet_eq_marginal_mul h)]

private lemma condPDF_ae_eq_of_ae_eq_marginal_mul {f : ℝ → ℝ → ℝ} {x : ℝ}
    (hx : Integrable (f x) volume) (hpos : 0 < ∫ t, f x t)
    (hxy : ∀ᵐ y ∂volume, f x y = marginalDensityX f x * marginalDensityY f y) :
    condPDF f x =ᵐ[volume] marginalDensityY f := by
  filter_upwards [hxy] with y hy
  rw [condPDF_of_integrable_of_integral_ne_zero hx hpos.ne', hy, marginalDensityX_apply,
    mul_div_cancel_left₀ _ hpos.ne']

/-- Under independence, the joint density factorizes a.e. and `condPDF f x` agrees Lebesgue-a.e.
with `marginalDensityY f` for $P_X$-almost every $x$. -/
theorem HasBivariatePDF.condPDF_ae_eq_marginalDensityY_of_indepFun {Ω : Type*}
    [MeasurableSpace Ω] {X Y : Ω → ℝ} {P : Measure Ω} {f : ℝ → ℝ → ℝ} [IsProbabilityMeasure P]
    (h : HasBivariatePDF X Y P f) (hind : X ⟂ᵢ[P] Y) :
    ∀ᵐ x ∂(Measure.map X P), condPDF f x =ᵐ[volume] marginalDensityY f := by
  have hae_map := h.hasPDF_fst.absolutelyContinuous.ae_le
    ((ae_ae_eq_marginal_mul_iff_indepFun h).mpr hind)
  filter_upwards [h.ae_map_integrable_and_integral_pos, hae_map] with x ⟨hint, hpos⟩ hxy
  exact condPDF_ae_eq_of_ae_eq_marginal_mul hint hpos hxy

/-- Under independence, $S_{Y \mid X}^{\mathrm{ext}} = S_Y^{\mathrm{ext}}$ without $L^2$
integrability assumptions. -/
theorem HasBivariatePDF.condPredRateENN_eq_marginalPredRateYENN_of_indepFun {Ω : Type*}
    [MeasurableSpace Ω] {X Y : Ω → ℝ} {P : Measure Ω} {f : ℝ → ℝ → ℝ} [IsProbabilityMeasure P]
    (h : HasBivariatePDF X Y P f) (hind : X ⟂ᵢ[P] Y) :
    condPredRateENN f = marginalPredRateYENN f := by
  have hae_vol := (ae_ae_eq_marginal_mul_iff_indepFun h).mpr hind
  have hae_x : (fun x ↦
        (∫⁻ y, ENNReal.ofReal (condPDF f x y) ^ 2) *
          ENNReal.ofReal (marginalDensityX f x)) =ᵐ[volume]
      fun x ↦ marginalPredRateYENN f * ENNReal.ofReal (marginalDensityX f x) := by
    filter_upwards [h.ae_integrable_right, hae_vol] with x hx hxy
    by_cases hpos : 0 < marginalDensityX f x
    · have hpos_int : 0 < ∫ t, f x t := by rwa [← marginalDensityX_apply]
      have hc_eq := condPDF_ae_eq_of_ae_eq_marginal_mul hx hpos_int hxy
      have hlint_eq : (∫⁻ y, ENNReal.ofReal (condPDF f x y) ^ 2) = marginalPredRateYENN f := by
        rw [marginalPredRateYENN_def]
        refine lintegral_congr_ae ?_
        filter_upwards [hc_eq] with y hy
        rw [hy]
      rw [hlint_eq]
    · have h0 : marginalDensityX f x = 0 :=
        le_antisymm (not_lt.mp hpos) (marginalDensityX_nonneg h.nonneg x)
      rw [h0, ENNReal.ofReal_zero, mul_zero, mul_zero]
  rw [condPredRateENN_def, lintegral_congr_ae hae_x,
    lintegral_const_mul _ (HasBivariatePDF.measurable_marginalDensityX h).ennreal_ofReal,
    ← ofReal_integral_eq_lintegral_ofReal (HasBivariatePDF.integrable_marginalDensityX h)
      (Filter.Eventually.of_forall (marginalDensityX_nonneg h.nonneg)),
    HasBivariatePDF.integral_marginalDensityX_eq_one h, ENNReal.ofReal_one, mul_one]

/-- Quotient-integral representation of $S_{Y \mid X} - S_Y$ under a.e. fiber $L^2$ integrability
and outer $L^1$ integrability:
$$S_{Y \mid X} - S_Y =
\int_{\mathbb{R}} \left(\int_{\mathbb{R}}
\frac{(f(x, y) - f_Y(y) f_X(x))^2}{f_X(x)}\,dy\right) dx.$$ -/
theorem HasBivariatePDF.condPredRate_sub_marginalPredRateY_eq_integral_div_of_ae {Ω : Type*}
    [MeasurableSpace Ω] {X Y : Ω → ℝ} {P : Measure Ω} {f : ℝ → ℝ → ℝ} [IsProbabilityMeasure P]
    (h : HasBivariatePDF X Y P f)
    (hint_y : ∀ᵐ x ∂volume, Integrable (fun y ↦ condPDF f x y ^ 2) volume)
    (hint_x : Integrable (fun x ↦ (∫ y, condPDF f x y ^ 2) * marginalDensityX f x) volume) :
    condPredRate f - marginalPredRateY f =
      ∫ x, ∫ y, (f x y - marginalDensityY f y * marginalDensityX f x) ^ 2 /
        marginalDensityX f x := by
  rw [HasBivariatePDF.condPredRate_sub_marginalPredRateY_eq_of_ae h hint_y hint_x]
  refine integral_congr_ae ?_
  filter_upwards [h.ae_integrable_right] with x hx_int
  by_cases hpos : 0 < marginalDensityX f x
  · have hpos_int : 0 < ∫ t, f x t := by rwa [← marginalDensityX_apply]
    rw [← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [condPDF_of_integrable_of_integral_ne_zero hx_int hpos_int.ne', ← marginalDensityX_apply]
    field_simp [hpos.ne']
  · have h0 : marginalDensityX f x = 0 :=
      le_antisymm (not_lt.mp hpos) (marginalDensityX_nonneg h.nonneg x)
    simp_rw [h0, div_zero, mul_zero, integral_zero]

/-- Quotient-integral representation of $S_{Y \mid X} - S_Y$ under fiberwise $L^2$ integrability
and outer $L^1$ integrability:
$$S_{Y \mid X} - S_Y =
\int_{\mathbb{R}} \left(\int_{\mathbb{R}}
\frac{(f(x, y) - f_Y(y) f_X(x))^2}{f_X(x)}\,dy\right) dx.$$ -/
theorem HasBivariatePDF.condPredRate_sub_marginalPredRateY_eq_integral_div {Ω : Type*}
    [MeasurableSpace Ω] {X Y : Ω → ℝ} {P : Measure Ω} {f : ℝ → ℝ → ℝ} [IsProbabilityMeasure P]
    (h : HasBivariatePDF X Y P f)
    (hint_y : ∀ x, Integrable (fun y ↦ condPDF f x y ^ 2) volume)
    (hint_x : Integrable (fun x ↦ (∫ y, condPDF f x y ^ 2) * marginalDensityX f x) volume) :
    condPredRate f - marginalPredRateY f =
      ∫ x, ∫ y, (f x y - marginalDensityY f y * marginalDensityX f x) ^ 2 /
        marginalDensityX f x :=
  HasBivariatePDF.condPredRate_sub_marginalPredRateY_eq_integral_div_of_ae h
    (Filter.Eventually.of_forall hint_y) hint_x

/-- Independence of $X$ and $Y$ implies `predep f = 0`. -/
theorem HasBivariatePDF.predep_eq_zero_of_indepFun {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} {f : ℝ → ℝ → ℝ} [IsProbabilityMeasure P]
    (h : HasBivariatePDF X Y P f) (hind : X ⟂ᵢ[P] Y) : predep f = 0 := by
  have hae_vol := (ae_ae_eq_marginal_mul_iff_indepFun h).mpr hind
  have hae_x : (fun x ↦ (∫ y, condPDF f x y ^ 2) * marginalDensityX f x) =ᵐ[volume]
      fun x ↦ marginalPredRateY f * marginalDensityX f x := by
    filter_upwards [h.ae_integrable_right, hae_vol] with x hx hxy
    by_cases hpos : 0 < marginalDensityX f x
    · have hpos_int : 0 < ∫ t, f x t := by rwa [← marginalDensityX_apply]
      have hc_eq : (fun y ↦ condPDF f x y ^ 2) =ᵐ[volume] fun y ↦ marginalDensityY f y ^ 2 := by
        filter_upwards [condPDF_ae_eq_of_ae_eq_marginal_mul hx hpos_int hxy] with y hy
        rw [hy]
      rw [integral_congr_ae hc_eq, ← marginalPredRateY_def]
    · have h0 : marginalDensityX f x = 0 :=
        le_antisymm (not_lt.mp hpos) (marginalDensityX_nonneg h.nonneg x)
      rw [h0, mul_zero, mul_zero]
  have hcond_eq : condPredRate f = marginalPredRateY f := by
    rw [condPredRate_def, integral_congr_ae hae_x, integral_const_mul,
      HasBivariatePDF.integral_marginalDensityX_eq_one h, mul_one]
  rw [predep_def, hcond_eq, sub_self, zero_div]

/-- Assuming a.e. fiber $L^2$ integrability and outer $L^1$ integrability, `predep f = 0` implies
stochastic independence $X \perp Y$. -/
theorem HasBivariatePDF.indepFun_of_predep_eq_zero_of_ae {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} {f : ℝ → ℝ → ℝ} [IsProbabilityMeasure P]
    (h : HasBivariatePDF X Y P f)
    (hint_y : ∀ᵐ x ∂volume, Integrable (fun y ↦ condPDF f x y ^ 2) volume)
    (hint_x : Integrable (fun x ↦ (∫ y, condPDF f x y ^ 2) * marginalDensityX f x) volume)
    (h0 : predep f = 0) : X ⟂ᵢ[P] Y := by
  have hcond_lt : condPredRateENN f ≠ ⊤ := by
    rw [HasBivariatePDF.condPredRateENN_eq_ofReal_of_ae h hint_y hint_x]
    exact ENNReal.ofReal_ne_top
  have hint_ym : Integrable (fun y ↦ marginalDensityY f y ^ 2) volume :=
    HasBivariatePDF.integrable_marginalDensityY_sq_of_condPredRateENN_ne_top h hcond_lt
  obtain ⟨hint_sq_x, hsub⟩ :=
    HasBivariatePDF.integrable_and_condPredRate_sub_marginalPredRateY_eq_of_ae h hint_y hint_x
  have hmpos := HasBivariatePDF.marginalPredRateY_pos h hint_ym
  have hle : marginalPredRateY f ≤ condPredRate f := by
    have hnn : 0 ≤ condPredRate f - marginalPredRateY f := by
      rw [hsub]
      exact integral_nonneg fun x ↦
        mul_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (marginalDensityX_nonneg h.nonneg x)
    linarith
  have hcpos : 0 < condPredRate f := lt_of_lt_of_le hmpos hle
  have hdiff0 : condPredRate f - marginalPredRateY f = 0 := by
    rw [predep_def, div_eq_zero_iff] at h0
    exact h0.resolve_right hcpos.ne'
  have hae_x0 : (fun x ↦ (∫ y, (condPDF f x y - marginalDensityY f y) ^ 2) *
        marginalDensityX f x) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x ↦ mul_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
      (marginalDensityX_nonneg h.nonneg x)) hint_sq_x).mp (hsub.symm.trans hdiff0)
  refine (ae_ae_eq_marginal_mul_iff_indepFun h).mp ?_
  filter_upwards [h.ae_integrable_right, hint_y, hae_x0] with x hx_int hy_l2 hx0
  simp only [Pi.zero_apply] at hx0
  by_cases hpos : 0 < marginalDensityX f x
  · have hpos_int : 0 < ∫ t, f x t := by rwa [← marginalDensityX_apply]
    have hint_eq0 : (∫ y, (condPDF f x y - marginalDensityY f y) ^ 2) = 0 :=
      (mul_eq_zero.mp hx0).resolve_right hpos.ne'
    have hsub_int := HasBivariatePDF.integrable_condPDF_sub_marginalDensityY_sq h hy_l2 hint_ym
    have hy0 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hsub_int).mp hint_eq0
    filter_upwards [hy0] with y hy
    simp only [Pi.zero_apply] at hy
    have hc_eq : condPDF f x y = marginalDensityY f y := sub_eq_zero.mp (sq_eq_zero_iff.mp hy)
    rw [condPDF_of_integrable_of_integral_ne_zero hx_int hpos_int.ne',
      ← marginalDensityX_apply] at hc_eq
    rw [← hc_eq, mul_div_cancel₀ _ hpos.ne']
  · have hfx0 : marginalDensityX f x = 0 :=
      le_antisymm (not_lt.mp hpos) (marginalDensityX_nonneg h.nonneg x)
    have hf_ae0 : f x =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (h.nonneg x) hx_int).mp
        (by rw [← marginalDensityX_apply, hfx0])
    filter_upwards [hf_ae0] with y hy
    simp only [Pi.zero_apply] at hy
    rw [hy, hfx0, zero_mul]

/-- Under fiberwise $L^2$ integrability and outer $L^1$ integrability, `predep f = 0` implies
stochastic independence $X \perp Y$. -/
theorem HasBivariatePDF.indepFun_of_predep_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} {f : ℝ → ℝ → ℝ} [IsProbabilityMeasure P]
    (h : HasBivariatePDF X Y P f)
    (hint_y : ∀ x, Integrable (fun y ↦ condPDF f x y ^ 2) volume)
    (hint_x : Integrable (fun x ↦ (∫ y, condPDF f x y ^ 2) * marginalDensityX f x) volume)
    (h0 : predep f = 0) : X ⟂ᵢ[P] Y :=
  HasBivariatePDF.indepFun_of_predep_eq_zero_of_ae h
    (Filter.Eventually.of_forall hint_y) hint_x h0

/-- Under finite $L^2$ integrability, $\alpha_{Y \mid X} = 0$ if and only if $X$ and $Y$ are
independent. -/
theorem HasBivariatePDF.predep_eq_zero_iff_indepFun {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} {f : ℝ → ℝ → ℝ} [IsProbabilityMeasure P]
    (h : HasBivariatePDF X Y P f)
    (hint_y : ∀ x, Integrable (fun y ↦ condPDF f x y ^ 2) volume)
    (hint_x : Integrable (fun x ↦ (∫ y, condPDF f x y ^ 2) * marginalDensityX f x) volume) :
    predep f = 0 ↔ X ⟂ᵢ[P] Y :=
  ⟨HasBivariatePDF.indepFun_of_predep_eq_zero h hint_y hint_x,
    HasBivariatePDF.predep_eq_zero_of_indepFun h⟩

/-- Whenever $S_Y^{\mathrm{ext}} < \infty$, the extended-real predictive dependence satisfies
$\alpha_{Y \mid X}^{\mathrm{ext}} = 0 \iff X \perp Y$. -/
theorem HasBivariatePDF.predepENN_eq_zero_iff_indepFun {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} {f : ℝ → ℝ → ℝ} [IsProbabilityMeasure P]
    (h : HasBivariatePDF X Y P f) (hne : marginalPredRateYENN f ≠ ⊤) :
    predepENN f = 0 ↔ X ⟂ᵢ[P] Y := by
  have hcpos := HasBivariatePDF.condPredRateENN_pos h
  constructor
  · intro h0
    have hne_top : condPredRateENN f ≠ ⊤ := by
      intro htop
      rw [predepENN_eq_one_of_top htop] at h0
      exact one_ne_zero h0
    rw [predepENN_eq_one_sub hcpos.ne', tsub_eq_zero_iff_le] at h0
    have hle : condPredRateENN f ≤ marginalPredRateYENN f := by
      simpa only [one_mul] using
        (ENNReal.le_div_iff_mul_le (Or.inl hcpos.ne') (Or.inl hne_top)).mp h0
    have heq : condPredRateENN f = marginalPredRateYENN f :=
      le_antisymm hle (HasBivariatePDF.marginalPredRateYENN_le_condPredRateENN h)
    have hcond_lt : condPredRateENN f ≠ ⊤ := heq ▸ hne
    obtain ⟨hint_y, hint_x, hcond_ofReal⟩ :=
      HasBivariatePDF.condPredRateENN_ne_top_elim h hcond_lt
    have hint_ym : Integrable (fun y ↦ marginalDensityY f y ^ 2) volume :=
      HasBivariatePDF.integrable_marginalDensityY_sq_of_condPredRateENN_ne_top h hcond_lt
    have hm_ofReal := marginalPredRateYENN_eq_ofReal h.nonneg hint_ym
    have hreal_eq : condPredRate f = marginalPredRateY f :=
      (ENNReal.ofReal_eq_ofReal_iff (condPredRate_nonneg h.nonneg)
        (marginalPredRateY_nonneg f)).mp (hcond_ofReal.symm.trans (heq.trans hm_ofReal))
    have hreal0 : predep f = 0 := by
      rw [predep_def, hreal_eq, sub_self, zero_div]
    exact HasBivariatePDF.indepFun_of_predep_eq_zero_of_ae h hint_y hint_x hreal0
  · intro hind
    have heq := HasBivariatePDF.condPredRateENN_eq_marginalPredRateYENN_of_indepFun h hind
    have hmpos : marginalPredRateYENN f ≠ 0 := heq ▸ hcpos.ne'
    rw [predepENN_eq_one_sub hcpos.ne', heq, ENNReal.div_self hmpos hne, tsub_self]

end PropertyP2

section PropertyP3

/-- Quadratic Rényi differential entropy on $\mathbb{R}$:
$H_2(g) = -\log\left(\int_{\mathbb{R}} g(y)^2\,dy\right)$. -/
theorem renyiDiffEntropy_two_eq (g : ℝ → ℝ) :
    renyiDiffEntropy 2 g = -Real.log (∫ y, g y ^ 2) := by
  rw [renyiDiffEntropy_of_ne_one (by norm_num : (2 : ℝ) ≠ 1)]
  simp_rw [Real.rpow_two]
  norm_num

/-- Whenever $S_Y > 0$, the second marginal prediction rate satisfies
$S_Y = \exp(-H_2(f_Y))$. -/
theorem marginalPredRateY_eq_exp_neg_renyiDiffEntropy {f : ℝ → ℝ → ℝ}
    (hpos : 0 < marginalPredRateY f) :
    marginalPredRateY f = Real.exp (-renyiDiffEntropy 2 (marginalDensityY f)) := by
  rw [renyiDiffEntropy_two_eq, neg_neg, ← marginalPredRateY_def, Real.exp_log hpos]

/-- Whenever $S_X > 0$, the first marginal prediction rate satisfies
$S_X = \exp(-H_2(f_X))$. -/
theorem marginalPredRateX_eq_exp_neg_renyiDiffEntropy {f : ℝ → ℝ → ℝ}
    (hpos : 0 < marginalPredRateX f) :
    marginalPredRateX f = Real.exp (-renyiDiffEntropy 2 (marginalDensityX f)) := by
  rw [renyiDiffEntropy_two_eq, neg_neg, ← marginalPredRateX_def, Real.exp_log hpos]

/-- Expression of PREDEP in terms of quadratic Rényi differential entropy:
$\alpha_{Y \mid X} = 1 - \exp(-H_2(f_Y)) / S_{Y \mid X}$. -/
theorem predep_eq_one_sub_exp_neg_renyiDiffEntropy {f : ℝ → ℝ → ℝ}
    (hpos : 0 < marginalPredRateY f) (hcne : condPredRate f ≠ 0) :
    predep f = 1 - Real.exp (-renyiDiffEntropy 2 (marginalDensityY f)) / condPredRate f := by
  rw [predep_eq_one_sub hcne, marginalPredRateY_eq_exp_neg_renyiDiffEntropy hpos]

/-- Concrete Pareto-type probability density $f(x) = 3 x^{-4}$ supported on $[1, \infty)$. -/
noncomputable def invQuarticPDF (x : ℝ) : ℝ :=
  if 1 ≤ x then 3 * x ^ (-4 : ℝ) else 0

/-- Function-level unfolding of `invQuarticPDF`. -/
lemma invQuarticPDF_def :
    invQuarticPDF = fun x : ℝ ↦ if 1 ≤ x then 3 * x ^ (-4 : ℝ) else 0 := by rfl

/-- Pointwise evaluation of `invQuarticPDF`. -/
@[simp, grind =]
lemma invQuarticPDF_apply (x : ℝ) :
    invQuarticPDF x = if 1 ≤ x then 3 * x ^ (-4 : ℝ) else 0 := by rfl

/-- `invQuarticPDF` is a valid Lebesgue probability density on $\mathbb{R}$. -/
theorem isProbabilityDensity_invQuarticPDF : IsProbabilityDensity invQuarticPDF := by
  have hind : invQuarticPDF = (Ici (1 : ℝ)).indicator fun x : ℝ ↦ 3 * x ^ (-4 : ℝ) := by
    ext x
    by_cases hx : 1 ≤ x
    · rw [invQuarticPDF_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hx h),
        indicator_of_mem (mem_Ici.mpr hx)]
    · rw [invQuarticPDF_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hx),
        indicator_of_notMem (mem_Ici.not.mpr hx)]
  have hint_oi : IntegrableOn (fun x : ℝ ↦ 3 * x ^ (-4 : ℝ)) (Ioi 1) volume :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-4 : ℝ) < -1) zero_lt_one).const_mul 3
  have hint_ci : IntegrableOn (fun x : ℝ ↦ 3 * x ^ (-4 : ℝ)) (Ici 1) volume :=
    Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hint_oi
  refine ⟨fun x ↦ ?_, ?_, ?_⟩
  · rw [invQuarticPDF_apply]
    split_ifs with hx
    · exact mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _)
    · exact le_rfl
  · rw [hind]
    exact hint_ci.integrable_indicator measurableSet_Ici
  · rw [hind, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
      integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-4 : ℝ) < -1) zero_lt_one]
    norm_num

/-- Exact $L^2$ integral of `invQuarticPDF`: $\int_{\mathbb{R}} f(x)^2\,dx = 9 / 7$. -/
theorem integral_invQuarticPDF_sq : ∫ x : ℝ, invQuarticPDF x ^ 2 = 9 / 7 := by
  have hind : (fun x : ℝ ↦ invQuarticPDF x ^ 2) =
      (Ici (1 : ℝ)).indicator fun x : ℝ ↦ 9 * x ^ (-8 : ℝ) := by
    ext x
    by_cases hx : 1 ≤ x
    · have hx0 : 0 ≤ x := by linarith
      rw [invQuarticPDF_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hx h),
        indicator_of_mem (mem_Ici.mpr hx), mul_pow, ← Real.rpow_natCast (x ^ (-4 : ℝ)) 2,
        ← Real.rpow_mul hx0]
      norm_num
    · rw [invQuarticPDF_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hx),
        indicator_of_notMem (mem_Ici.not.mpr hx), zero_pow two_ne_zero]
  rw [hind, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
     integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-8 : ℝ) < -1) zero_lt_one]
  norm_num

/-- Quadratic Rényi differential entropy of `invQuarticPDF`:
$H_2(f) = -\log(9 / 7)$. -/
theorem renyiDiffEntropy_two_invQuarticPDF :
    renyiDiffEntropy 2 invQuarticPDF = -Real.log (9 / 7) := by
  rw [renyiDiffEntropy_two_eq, integral_invQuarticPDF_sq]

/-- Strict negativity of continuous quadratic Rényi differential entropy for `invQuarticPDF`:
$H_2(f) < 0$. -/
theorem renyiDiffEntropy_two_invQuarticPDF_neg :
    renyiDiffEntropy 2 invQuarticPDF < 0 := by
  rw [renyiDiffEntropy_two_invQuarticPDF, neg_lt_zero]
  exact Real.log_pos (by norm_num)

/-- Tight numerical enclosure $-0.252 < H_2(f) < -0.251$ for `invQuarticPDF`. -/
theorem renyiDiffEntropy_two_invQuarticPDF_bounds :
    -0.252 < renyiDiffEntropy 2 invQuarticPDF ∧ renyiDiffEntropy 2 invQuarticPDF < -0.251 := by
  rw [renyiDiffEntropy_two_invQuarticPDF]
  have hlow : Real.exp (0.251 : ℝ) < 9 / 7 := by
    have hbd := Real.exp_bound' (x := (0.251 : ℝ)) (by norm_num) (by norm_num) (n := 4)
      (by norm_num)
    have hnum : (∑ m ∈ Finset.range 4, (0.251 : ℝ) ^ m / m.factorial) +
        (0.251 : ℝ) ^ 4 * ((4 : ℕ) + 1 : ℝ) / (((4 : ℕ).factorial : ℝ) * (4 : ℕ)) <
        9 / 7 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact lt_of_le_of_lt hbd hnum
  have hup : (9 / 7 : ℝ) < Real.exp (0.252 : ℝ) := by
    have hbd := Real.sum_le_exp_of_nonneg (x := (0.252 : ℝ)) (by norm_num) 4
    have hnum : (9 / 7 : ℝ) < ∑ i ∈ Finset.range 4, (0.252 : ℝ) ^ i / i.factorial := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact lt_of_lt_of_le hnum hbd
  have h1 : (0.251 : ℝ) < Real.log (9 / 7) := by
    rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
    exact hlow
  have h2 : Real.log (9 / 7) < (0.252 : ℝ) := by
    rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
    exact hup
  exact ⟨by linarith, by linarith⟩

end PropertyP3

end Papers.arxiv_2501_10815

end
