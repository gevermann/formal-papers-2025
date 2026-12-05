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

import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Expectation Identities and Property P1 for PREDEP

Measurability of marginal and conditional densities, expectation representations of $S_Y$ and
$S_{Y \mid X}$, and Property P1 ($\alpha_{Y \mid X} \in [0, 1]$ and $0 < S_Y \le S_{Y \mid X}$),
proved under standard Lean axioms.

## Main declarations

* `HasBivariatePDF.measurable_marginalDensityX`, `HasBivariatePDF.measurable_marginalDensityY`,
  `HasBivariatePDF.measurable_uncurry_condPDF`: Borel measurability of $f_X$, $f_Y$, $f_{Y \mid X}$.
* `HasBivariatePDF.marginalPredRateY_eq_integral_comp`, `HasBivariatePDF.condExp_condPDF_ae_eq`,
  `HasBivariatePDF.condPredRate_eq_integral_comp`: expectation identities $S_Y = \mathbb{E}[f_Y(Y)]$
  and $S_{Y \mid X} = \mathbb{E}[f_{Y \mid X}(Y \mid X)]$.
* `HasBivariatePDF.marginalPredRateYENN_pos`, `HasBivariatePDF.condPredRateENN_pos`,
  `HasBivariatePDF.marginalPredRateYENN_le_condPredRateENN`, `predepENN_mem_Icc`: extended-real P1.
* `HasBivariatePDF.condPredRate_sub_marginalPredRateY_eq`, `HasBivariatePDF.predep_lt_one`,
  `HasBivariatePDF.predep_mem_Icc`: squared-difference decomposition and $[0, 1)$ bounds.

## Source correspondence

- `main.tex` (`arXiv:2501.10815v1`): Section 3 (`\eqref{eq:SY}`,
  `\eqref{eq:SYX}`), Section 4 (`\label{sec:properties}`, line 276), and Appendix C (lines 603–639).
-/

public section

namespace Papers.arxiv_2501_10815

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

section MeasurabilityAndFactorization

private lemma measurable_integral_of_nonneg {g : ℝ → ℝ → ℝ}
    (hg_meas : Measurable (Function.uncurry g)) (hg_nn : ∀ x y, 0 ≤ g x y) :
    Measurable fun x ↦ ∫ y, g x y := by
  have hval : (fun x ↦ ∫ y, g x y) = fun x ↦ (∫⁻ y, ENNReal.ofReal (g x y)).toReal := by
    ext x
    by_cases hint : Integrable (g x) volume
    · rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall (hg_nn x)),
        ENNReal.toReal_ofReal (integral_nonneg (hg_nn x))]
    · have hm : Measurable (g x) := hg_meas.comp measurable_prodMk_left
      have htop : ∫⁻ y, ENNReal.ofReal (g x y) = ⊤ := by
        by_contra hne
        exact hint ⟨hm.aestronglyMeasurable,
          (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (hg_nn x))).mpr
            (lt_top_iff_ne_top.mpr hne)⟩
      rw [integral_undef hint, htop, ENNReal.toReal_top]
  rw [hval]; exact (Measurable.lintegral_prod_right' hg_meas.ennreal_ofReal).ennreal_toReal

/-- Under `HasBivariatePDF`, the first marginal density `marginalDensityX f` is Borel
measurable. -/
theorem HasBivariatePDF.measurable_marginalDensityX {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} {f : ℝ → ℝ → ℝ} (h : HasBivariatePDF X Y P f) :
    Measurable (marginalDensityX f) := by
  rw [marginalDensityX_def]; exact measurable_integral_of_nonneg h.measurable_uncurry h.nonneg

/-- Under `HasBivariatePDF`, the second marginal density `marginalDensityY f` is Borel
measurable. -/
theorem HasBivariatePDF.measurable_marginalDensityY {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} {f : ℝ → ℝ → ℝ} (h : HasBivariatePDF X Y P f) :
    Measurable (marginalDensityY f) := by
  rw [marginalDensityY_def]
  exact measurable_integral_of_nonneg (h.measurable_uncurry.comp measurable_swap)
    fun y x ↦ h.nonneg x y

/-- Under `HasBivariatePDF`, the uncurried conditional density `(x, y) ↦ condPDF f x y` is Borel
measurable on $\mathbb{R} \times \mathbb{R}$. -/
theorem HasBivariatePDF.measurable_uncurry_condPDF {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} {f : ℝ → ℝ → ℝ} (h : HasBivariatePDF X Y P f) :
    Measurable (Function.uncurry (condPDF f)) := by
  classical
  have hlint : Measurable fun x : ℝ ↦ ∫⁻ t, ENNReal.ofReal (f x t) :=
    Measurable.lintegral_prod_right' h.measurable_ofReal_uncurry
  let S : Set ℝ := {x : ℝ | 0 < ∫⁻ t, ENNReal.ofReal (f x t) ∧
    ∫⁻ t, ENNReal.ofReal (f x t) < ⊤}
  have hSP : MeasurableSet (S ×ˢ (univ : Set ℝ)) :=
    ((measurableSet_lt measurable_const hlint).inter
      (measurableSet_lt hlint measurable_const)).prod MeasurableSet.univ
  have hnum : Measurable fun p : ℝ × ℝ ↦
      f p.1 p.2 / (∫⁻ t, ENNReal.ofReal (f p.1 t)).toReal :=
    h.measurable_uncurry.div ((hlint.comp measurable_fst).ennreal_toReal)
  have heq : Function.uncurry (condPDF f) = fun p : ℝ × ℝ ↦
      if p ∈ S ×ˢ (univ : Set ℝ) then f p.1 p.2 / (∫⁻ t, ENNReal.ofReal (f p.1 t)).toReal
      else 0 := by
    ext ⟨x, y⟩; rw [Function.uncurry_apply_pair]
    have hm : Measurable (f x) := h.measurable_uncurry.comp measurable_prodMk_left
    have hiff : (Integrable (f x) volume ∧ 0 < ∫ t, f x t) ↔ x ∈ S := by
      have hint_iff : Integrable (f x) volume ↔ ∫⁻ t, ENNReal.ofReal (f x t) < ⊤ := by
        rw [Integrable, and_iff_right hm.aestronglyMeasurable,
          hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (h.nonneg x))]
      refine ⟨fun ⟨hint, hpos⟩ ↦ ?_, fun hx ↦ ?_⟩
      · have hof := ofReal_integral_eq_lintegral_ofReal hint
          (Filter.Eventually.of_forall (h.nonneg x))
        exact ⟨hof ▸ ENNReal.ofReal_pos.mpr hpos, hint_iff.mp hint⟩
      · have hint := hint_iff.mpr hx.2
        have hof := ofReal_integral_eq_lintegral_ofReal hint
          (Filter.Eventually.of_forall (h.nonneg x))
        exact ⟨hint, ENNReal.ofReal_pos.mp (hof.symm ▸ hx.1)⟩
    by_cases hx : x ∈ S
    · obtain ⟨hint, hpos⟩ := hiff.mpr hx
      have hof := ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall (h.nonneg x))
      rw [condPDF_of_integrable_of_integral_ne_zero hint hpos.ne',
        ite_eq_left_iff.mpr (fun hnot ↦ absurd ⟨hx, trivial⟩ hnot),
        ← hof, ENNReal.toReal_ofReal hpos.le]
    · have hnot : ¬ (Integrable (f x) volume ∧ ∫ t, f x t ≠ 0) := fun ⟨hint, hne⟩ ↦
        hx (hiff.mp ⟨hint, lt_of_le_of_ne (integral_nonneg (h.nonneg x)) hne.symm⟩)
      rw [condPDF_def, ite_eq_right_iff.mpr (fun hc ↦ absurd hc hnot),
        ite_eq_right_iff.mpr (fun hm' ↦ absurd hm'.1 hx)]
  rw [heq]; exact Measurable.ite hSP hnum measurable_const

private lemma condPDF_mul_f_eq {f : ℝ → ℝ → ℝ} (x y : ℝ) :
    condPDF f x y * f x y = condPDF f x y ^ 2 * marginalDensityX f x := by
  classical
  by_cases hc : Integrable (f x) volume ∧ ∫ t, f x t ≠ 0
  · rw [condPDF_of_integrable_of_integral_ne_zero hc.1 hc.2, marginalDensityX_apply]
    field_simp [hc.2]
  · rw [condPDF_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hc)]; ring

private lemma measurableSet_eq_condPDF_mul {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} {f : ℝ → ℝ → ℝ} (h : HasBivariatePDF X Y P f) :
    MeasurableSet {p : ℝ × ℝ | f p.1 p.2 = condPDF f p.1 p.2 * marginalDensityX f p.1} :=
  measurableSet_eq_fun h.measurable_uncurry
    ((HasBivariatePDF.measurable_uncurry_condPDF h).mul
      ((HasBivariatePDF.measurable_marginalDensityX h).comp measurable_fst))

private lemma ae_f_eq_condPDF_mul_marginalDensityX {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} {f : ℝ → ℝ → ℝ} [IsFiniteMeasure P]
    (h : HasBivariatePDF X Y P f) :
    ∀ᵐ p : ℝ × ℝ ∂volume, f p.1 p.2 = condPDF f p.1 p.2 * marginalDensityX f p.1 := by
  rw [Measure.volume_eq_prod, Measure.ae_prod_iff_ae_ae (measurableSet_eq_condPDF_mul h)]
  filter_upwards [h.ae_integrable_right] with x hx
  by_cases hne : ∫ t, f x t ≠ 0
  · exact Filter.Eventually.of_forall fun y ↦ by
      rw [condPDF_of_integrable_of_integral_ne_zero hx hne, marginalDensityX_apply,
        div_mul_cancel₀ _ hne]
  · push Not at hne
    filter_upwards [(integral_eq_zero_iff_of_nonneg (h.nonneg x) hx).mp hne] with y hy
    simp only [Pi.zero_apply] at hy
    rw [hy, condPDF_of_integral_eq_zero hne, marginalDensityX_apply, hne, zero_mul]

private lemma ae_marginalDensityY_eq_lintegral_condPDF {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} {f : ℝ → ℝ → ℝ} [IsFiniteMeasure P]
    (h : HasBivariatePDF X Y P f) :
    ∀ᵐ y ∂volume, ENNReal.ofReal (marginalDensityY f y) =
      ∫⁻ x, ENNReal.ofReal (condPDF f x y) * ENNReal.ofReal (marginalDensityX f x) := by
  have hae_swap : ∀ᵐ y ∂volume, ∀ᵐ x ∂volume,
      f x y = condPDF f x y * marginalDensityX f x := by
    have hprod := ae_f_eq_condPDF_mul_marginalDensityX h
    have hqmp : QuasiMeasurePreserving Prod.swap
        ((volume : Measure ℝ).prod volume) ((volume : Measure ℝ).prod volume) :=
      ⟨measurable_swap.aemeasurable,
        by rw [Measure.prod_swap (μ := (volume : Measure ℝ)) (ν := volume)]⟩
    rw [Measure.volume_eq_prod] at hprod
    exact (Measure.ae_prod_iff_ae_ae
      ((measurableSet_eq_condPDF_mul h).preimage measurable_swap)).mp (hqmp.ae hprod)
  filter_upwards [h.swap.ae_integrable_right, hae_swap] with y hy hy_ae
  rw [marginalDensityY_apply,
    ofReal_integral_eq_lintegral_ofReal hy (Filter.Eventually.of_forall fun x ↦ h.nonneg x y)]
  refine lintegral_congr_ae ?_
  filter_upwards [hy_ae] with x hx
  rw [hx, ENNReal.ofReal_mul (condPDF_nonneg (h.nonneg x) y)]

private lemma integrable_of_nonneg_lintegral_ne_top {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {g : α → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ x, 0 ≤ g x)
    (hne : ∫⁻ x, ENNReal.ofReal (g x) ∂μ ≠ ⊤) : Integrable g μ :=
  ⟨hg_meas.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hg_nn)).mpr
      (lt_top_iff_ne_top.mpr hne)⟩

/-- Under a.e. fiber $L^2$ integrability and outer $L^1$ integrability, `condPredRateENN f`
coincides with `ENNReal.ofReal (condPredRate f)`. -/
theorem HasBivariatePDF.condPredRateENN_eq_ofReal_of_ae {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} {f : ℝ → ℝ → ℝ} (h : HasBivariatePDF X Y P f)
    (hint_y : ∀ᵐ x ∂volume, Integrable (fun y ↦ condPDF f x y ^ 2) volume)
    (hint_x : Integrable (fun x ↦ (∫ y, condPDF f x y ^ 2) * marginalDensityX f x) volume) :
    condPredRateENN f = ENNReal.ofReal (condPredRate f) := by
  have hpow : ∀ x y, ENNReal.ofReal (condPDF f x y) ^ 2 = ENNReal.ofReal (condPDF f x y ^ 2) :=
    fun x y ↦ (ENNReal.ofReal_pow (condPDF_nonneg (h.nonneg x) y) 2).symm
  have hae_eq : (fun x ↦
        (∫⁻ y, ENNReal.ofReal (condPDF f x y) ^ 2) *
          ENNReal.ofReal (marginalDensityX f x)) =ᵐ[volume]
      fun x ↦ ENNReal.ofReal ((∫ y, condPDF f x y ^ 2) * marginalDensityX f x) := by
    filter_upwards [hint_y] with x hx
    simp_rw [hpow]
    rw [← ofReal_integral_eq_lintegral_ofReal hx
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _),
      ← ENNReal.ofReal_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
  rw [condPredRateENN_def, lintegral_congr_ae hae_eq, condPredRate_def,
    ← ofReal_integral_eq_lintegral_ofReal hint_x (Filter.Eventually.of_forall fun x ↦
      mul_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (marginalDensityX_nonneg h.nonneg x))]

/-- When `condPredRateENN f ≠ ⊤`, `condPDF f x` is square-integrable for Lebesgue-almost every
`x`, the outer integrand is integrable, and `condPredRateENN f = ENNReal.ofReal (condPredRate f)`.
-/
theorem HasBivariatePDF.condPredRateENN_ne_top_elim {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} {f : ℝ → ℝ → ℝ} [IsFiniteMeasure P]
    (h : HasBivariatePDF X Y P f) (hne : condPredRateENN f ≠ ⊤) :
    (∀ᵐ x ∂volume, Integrable (fun y ↦ condPDF f x y ^ 2) volume) ∧
      Integrable (fun x ↦ (∫ y, condPDF f x y ^ 2) * marginalDensityX f x) volume ∧
      condPredRateENN f = ENNReal.ofReal (condPredRate f) := by
  let g : ℝ → ℝ≥0∞ := fun x ↦
    (∫⁻ y, ENNReal.ofReal (condPDF f x y) ^ 2) * ENNReal.ofReal (marginalDensityX f x)
  have hg_meas : Measurable g :=
    (Measurable.lintegral_prod_right'
      ((HasBivariatePDF.measurable_uncurry_condPDF h).ennreal_ofReal.pow_const 2)).mul
      (HasBivariatePDF.measurable_marginalDensityX h).ennreal_ofReal
  have hg_lt : ∀ᵐ x ∂volume, g x < ⊤ :=
    ae_lt_top hg_meas (by simpa only [g, ← condPredRateENN_def] using hne)
  have hae_y : ∀ᵐ x ∂volume, Integrable (fun y ↦ condPDF f x y ^ 2) volume := by
    filter_upwards [h.ae_integrable_right, hg_lt] with x _ hlt
    by_cases hpos : 0 < marginalDensityX f x
    · have hfin : ∫⁻ y, ENNReal.ofReal (condPDF f x y ^ 2) < ⊤ := by
        have hpos_enn : ENNReal.ofReal (marginalDensityX f x) ≠ 0 :=
          (ENNReal.ofReal_pos.mpr hpos).ne'
        have hlt1 : ∫⁻ y, ENNReal.ofReal (condPDF f x y) ^ 2 < ⊤ := by
          rcases ENNReal.mul_lt_top_iff.mp hlt with ⟨h1, _⟩ | h0 | h0
          · exact h1
          · rw [h0]; exact ENNReal.zero_lt_top
          · exact absurd h0 hpos_enn
        simpa only [ENNReal.ofReal_pow (condPDF_nonneg (h.nonneg x) _)] using hlt1
      exact integrable_of_nonneg_lintegral_ne_top
        (((HasBivariatePDF.measurable_uncurry_condPDF h).comp
          measurable_prodMk_left).pow_const 2)
        (fun y ↦ sq_nonneg _) hfin.ne
    · rw [marginalDensityX_apply] at hpos
      have h0 : ∫ t, f x t = 0 := le_antisymm (not_lt.mp hpos) (integral_nonneg (h.nonneg x))
      rw [show (fun y ↦ condPDF f x y ^ 2) = fun _ ↦ (0 : ℝ) from
        funext fun y ↦ by rw [condPDF_of_integral_eq_zero h0, sq_eq_zero_iff]]
      exact integrable_zero _ _ _
  have hae_eq : (fun x ↦
        ENNReal.ofReal ((∫ y, condPDF f x y ^ 2) * marginalDensityX f x)) =ᵐ[volume] g := by
    filter_upwards [hae_y] with x hx
    have hpow : ∀ y, ENNReal.ofReal (condPDF f x y) ^ 2 = ENNReal.ofReal (condPDF f x y ^ 2) :=
      fun y ↦ (ENNReal.ofReal_pow (condPDF_nonneg (h.nonneg x) y) 2).symm
    rw [ENNReal.ofReal_mul (integral_nonneg fun y ↦ sq_nonneg _),
      ofReal_integral_eq_lintegral_ofReal hx (Filter.Eventually.of_forall fun y ↦ sq_nonneg _)]
    simp_rw [g, hpow]
  have houter_meas : Measurable fun x ↦ (∫ y, condPDF f x y ^ 2) * marginalDensityX f x :=
    (measurable_integral_of_nonneg ((HasBivariatePDF.measurable_uncurry_condPDF h).pow_const 2)
      (fun _ _ ↦ sq_nonneg _)).mul (HasBivariatePDF.measurable_marginalDensityX h)
  have hlint_eq : ∫⁻ x, ENNReal.ofReal ((∫ y, condPDF f x y ^ 2) * marginalDensityX f x) =
      condPredRateENN f := by rw [lintegral_congr_ae hae_eq, condPredRateENN_def]
  have hint_x : Integrable (fun x ↦ (∫ y, condPDF f x y ^ 2) * marginalDensityX f x) volume :=
    integrable_of_nonneg_lintegral_ne_top houter_meas
      (fun x ↦ mul_nonneg (integral_nonneg fun y ↦ sq_nonneg _)
        (marginalDensityX_nonneg h.nonneg x)) (hlint_eq.symm ▸ hne)
  exact ⟨hae_y, hint_x, HasBivariatePDF.condPredRateENN_eq_ofReal_of_ae h hae_y hint_x⟩

end MeasurabilityAndFactorization

section ExpectationIdentities

/-- Extended-real marginal prediction rate as an expectation:
$S_Y^{\mathrm{ext}} = \mathbb{E}[\mathrm{ofReal}(f_Y(Y))]$. -/
theorem HasBivariatePDF.marginalPredRateYENN_eq_lintegral_comp {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} {f : ℝ → ℝ → ℝ} [IsFiniteMeasure P]
    (h : HasBivariatePDF X Y P f) :
    marginalPredRateYENN f = ∫⁻ ω, ENNReal.ofReal (marginalDensityY f (Y ω)) ∂P := by
  have hm : Measurable fun y ↦ ENNReal.ofReal (marginalDensityY f y) :=
    (HasBivariatePDF.measurable_marginalDensityY h).ennreal_ofReal
  rw [← lintegral_map hm h.measurable_right, h.map_snd_eq_withDensity]
  simp_rw [← marginalDensityY_apply]
  rw [lintegral_withDensity_eq_lintegral_mul _ hm hm, marginalPredRateYENN_def]
  exact lintegral_congr fun y ↦ by rw [Pi.mul_apply, sq]

/-- Extended-real conditional prediction rate as an expectation:
$S_{Y \mid X}^{\mathrm{ext}} = \mathbb{E}[\mathrm{ofReal}(f_{Y \mid X}(Y \mid X))]$. -/
theorem HasBivariatePDF.condPredRateENN_eq_lintegral_comp {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} {f : ℝ → ℝ → ℝ} [IsFiniteMeasure P]
    (h : HasBivariatePDF X Y P f) :
    condPredRateENN f = ∫⁻ ω, ENNReal.ofReal (condPDF f (X ω) (Y ω)) ∂P := by
  have hm : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (condPDF f p.1 p.2) :=
    (HasBivariatePDF.measurable_uncurry_condPDF h).ennreal_ofReal
  rw [← lintegral_map hm (h.measurable_left.prodMk h.measurable_right), h.map_eq_withDensity,
    lintegral_withDensity_eq_lintegral_mul _ h.measurable_ofReal_uncurry hm,
    Measure.volume_eq_prod, lintegral_prod _ (h.measurable_ofReal_uncurry.mul hm).aemeasurable,
    condPredRateENN_def]
  refine lintegral_congr_ae ?_
  filter_upwards [h.ae_integrable_right] with x _
  have hm_x : Measurable fun y ↦ ENNReal.ofReal (condPDF f x y) ^ 2 :=
    (((HasBivariatePDF.measurable_uncurry_condPDF h).comp
      measurable_prodMk_left).ennreal_ofReal.pow_const 2)
  have hcongr : (∫⁻ y, ((fun p : ℝ × ℝ ↦ ENNReal.ofReal (f p.1 p.2)) *
        fun p : ℝ × ℝ ↦ ENNReal.ofReal (condPDF f p.1 p.2)) (x, y)) =
      ∫⁻ y, ENNReal.ofReal (condPDF f x y) ^ 2 * ENNReal.ofReal (marginalDensityX f x) :=
    lintegral_congr fun y ↦ by
      rw [Pi.mul_apply, mul_comm (ENNReal.ofReal (f x y)),
        ← ENNReal.ofReal_mul (condPDF_nonneg (h.nonneg x) y), condPDF_mul_f_eq,
        ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (condPDF_nonneg (h.nonneg x) y) 2]
  rw [hcongr]; exact (lintegral_mul_const _ hm_x).symm

/-- $f_Y(Y)$ is $P$-integrable if and only if $y \mapsto f_Y(y)^2$ is Lebesgue integrable. -/
theorem HasBivariatePDF.integrable_marginalDensityY_comp_iff {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} {f : ℝ → ℝ → ℝ} [IsFiniteMeasure P]
    (h : HasBivariatePDF X Y P f) :
    Integrable (fun ω ↦ marginalDensityY f (Y ω)) P ↔
      Integrable (fun y ↦ marginalDensityY f y ^ 2) volume := by
  have hm_prod : Measurable fun y ↦ marginalDensityY f y ^ 2 :=
    (HasBivariatePDF.measurable_marginalDensityY h).pow_const 2
  have hm_comp : Measurable fun ω ↦ marginalDensityY f (Y ω) :=
    (HasBivariatePDF.measurable_marginalDensityY h).comp h.measurable_right
  have hlt_iff : Integrable (fun ω ↦ marginalDensityY f (Y ω)) P ↔
      (∫⁻ ω, ENNReal.ofReal (marginalDensityY f (Y ω)) ∂P) < ⊤ := by
    rw [Integrable, and_iff_right hm_comp.aestronglyMeasurable,
      hasFiniteIntegral_iff_ofReal
        (Filter.Eventually.of_forall fun ω ↦ marginalDensityY_nonneg h.nonneg (Y ω))]
  have hlt_y : Integrable (fun y ↦ marginalDensityY f y ^ 2) volume ↔
      marginalPredRateYENN f < ⊤ := by
    rw [Integrable, and_iff_right hm_prod.aestronglyMeasurable,
      hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _),
      marginalPredRateYENN_def]
    simp_rw [ENNReal.ofReal_pow (marginalDensityY_nonneg h.nonneg _) 2]
  rw [hlt_iff, hlt_y, HasBivariatePDF.marginalPredRateYENN_eq_lintegral_comp h]

/-- Expectation representation of the marginal prediction rate:
$S_Y = \mathbb{E}[f_Y(Y)]$. -/
theorem HasBivariatePDF.marginalPredRateY_eq_integral_comp {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} {f : ℝ → ℝ → ℝ} [IsProbabilityMeasure P]
    (h : HasBivariatePDF X Y P f)
    (hint : Integrable (fun y ↦ marginalDensityY f y ^ 2) volume) :
    marginalPredRateY f = ∫ ω, marginalDensityY f (Y ω) ∂P := by
  have hint_comp : Integrable (fun ω ↦ marginalDensityY f (Y ω)) P :=
    (HasBivariatePDF.integrable_marginalDensityY_comp_iff h).mpr hint
  have hm : Measurable (Function.uncurry fun _ y : ℝ ↦ marginalDensityY f y) :=
    (HasBivariatePDF.measurable_marginalDensityY h).comp measurable_snd
  have hprod : Integrable (fun p : ℝ × ℝ ↦ marginalDensityY f p.2 * f p.1 p.2)
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (h.integrable_mul_iff hm).mp hint_comp
  rw [h.integral_comp_eq (φ := fun _ y ↦ marginalDensityY f y) hm hint_comp,
    integral_integral_swap hprod, marginalPredRateY_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [integral_const_mul, ← marginalDensityY_apply, sq]

/-- Inner conditional expectation identity: for $P_X$-almost every $x$,
$\int_{\mathbb{R}} f_{Y \mid X}(y \mid x)\,d\nu_{Y \mid X}(x)(y) =
\int_{\mathbb{R}} f_{Y \mid X}(y \mid x)^2\,dy$. -/
theorem HasBivariatePDF.integral_condDistrib_condPDF_ae_eq {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} {f : ℝ → ℝ → ℝ} [IsFiniteMeasure P]
    (h : HasBivariatePDF X Y P f) :
    ∀ᵐ x ∂(Measure.map X P),
      ∫ y, condPDF f x y ∂(condDistrib Y X P x) = ∫ y, condPDF f x y ^ 2 := by
  filter_upwards [h.integral_condDistrib_ae_eq] with x hx
  simpa only [sq] using hx (condPDF f x)

/-- Conditional expectation identity:
$\mathbb{E}[f_{Y \mid X}(Y \mid X) \mid X] =^{\mathrm{ae}}
\int_{\mathbb{R}} f_{Y \mid X}(y \mid X)^2\,dy$. -/
theorem HasBivariatePDF.condExp_condPDF_ae_eq {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} {f : ℝ → ℝ → ℝ} [IsProbabilityMeasure P]
    (h : HasBivariatePDF X Y P f) (hint_comp : Integrable (fun ω ↦ condPDF f (X ω) (Y ω)) P) :
    P[fun ω ↦ condPDF f (X ω) (Y ω) | MeasurableSpace.comap X inferInstance] =ᵐ[P]
      fun ω ↦ ∫ y, condPDF f (X ω) y ^ 2 := by
  have hce := condExp_prod_ae_eq_integral_condDistrib h.measurable_left
    h.measurable_right.aemeasurable
    (HasBivariatePDF.measurable_uncurry_condPDF h).stronglyMeasurable hint_comp
  have hae := ae_of_ae_map h.measurable_left.aemeasurable
    (HasBivariatePDF.integral_condDistrib_condPDF_ae_eq h)
  filter_upwards [hce, hae] with ω h1 h2
  exact h1.trans h2

/-- Expectation representation of the conditional prediction rate:
$S_{Y \mid X} = \mathbb{E}[f_{Y \mid X}(Y \mid X)]$. -/
theorem HasBivariatePDF.condPredRate_eq_integral_comp {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} {f : ℝ → ℝ → ℝ} [IsProbabilityMeasure P]
    (h : HasBivariatePDF X Y P f) (hint_comp : Integrable (fun ω ↦ condPDF f (X ω) (Y ω)) P) :
    condPredRate f = ∫ ω, condPDF f (X ω) (Y ω) ∂P := by
  have hce := HasBivariatePDF.condExp_condPDF_ae_eq h hint_comp
  have hexp : ∫ ω, condPDF f (X ω) (Y ω) ∂P = ∫ ω, (∫ y : ℝ, condPDF f (X ω) y ^ 2) ∂P := by
    rw [← integral_condExp h.measurable_left.comap_le]
    exact integral_congr_ae hce
  have hm : Measurable fun x ↦ ∫ y, condPDF f x y ^ 2 :=
    measurable_integral_of_nonneg ((HasBivariatePDF.measurable_uncurry_condPDF h).pow_const 2)
      (fun _ _ ↦ sq_nonneg _)
  rw [hexp, ← integral_map h.measurable_left.aemeasurable hm.aestronglyMeasurable,
    h.map_fst_eq_withDensity]
  simp_rw [← marginalDensityX_apply]
  rw [TauCeti.Probability.integral_withDensity_ofReal
      (HasBivariatePDF.measurable_marginalDensityX h).aemeasurable
      (Filter.Eventually.of_forall (marginalDensityX_nonneg h.nonneg)),
    condPredRate_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
    dsimp only; rw [smul_eq_mul, mul_comm])

end ExpectationIdentities

section PropertyP1

/-- Under `HasBivariatePDF` on a probability space, the extended-real marginal prediction rate
$S_Y^{\mathrm{ext}}$ is strictly positive without $L^2$ integrability assumptions. -/
theorem HasBivariatePDF.marginalPredRateYENN_pos {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} {f : ℝ → ℝ → ℝ} [IsProbabilityMeasure P]
    (h : HasBivariatePDF X Y P f) : 0 < marginalPredRateYENN f := by
  refine pos_iff_ne_zero.mpr fun h0 ↦ ?_
  rw [marginalPredRateYENN_def] at h0
  have hae : (fun y ↦ ENNReal.ofReal (marginalDensityY f y) ^ 2) =ᵐ[volume] 0 :=
    (lintegral_eq_zero_iff
      ((HasBivariatePDF.measurable_marginalDensityY h).ennreal_ofReal.pow_const 2)).mp h0
  have hae_y : marginalDensityY f =ᵐ[volume] 0 := by
    filter_upwards [hae] with y hy
    simp only [Pi.zero_apply] at hy
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp (sq_eq_zero_iff.mp hy))
      (marginalDensityY_nonneg h.nonneg y)
  have hint0 : ∫ y, marginalDensityY f y = 0 := by
    rw [integral_congr_ae hae_y]; exact integral_zero ℝ ℝ
  linarith [HasBivariatePDF.integral_marginalDensityY_eq_one h]

/-- Unconditional extended-real monotonicity $S_Y^{\mathrm{ext}} \le S_{Y \mid X}^{\mathrm{ext}}$,
proved without $L^2$ integrability hypotheses via Cauchy–Schwarz on $P_X$ and Tonelli. -/
theorem HasBivariatePDF.marginalPredRateYENN_le_condPredRateENN {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} {f : ℝ → ℝ → ℝ} [IsProbabilityMeasure P]
    (h : HasBivariatePDF X Y P f) :
    marginalPredRateYENN f ≤ condPredRateENN f := by
  let μX : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (marginalDensityX f x)
  have hμX_eq : μX = Measure.map X P := by
    rw [h.map_fst_eq_withDensity]; simp only [μX, marginalDensityX_apply]
  have hμX_prob : IsProbabilityMeasure μX :=
    ⟨by rw [hμX_eq, Measure.map_apply h.measurable_left MeasurableSet.univ, preimage_univ,
      measure_univ]⟩
  have hcs : ∀ y : ℝ,
      (∫⁻ x, ENNReal.ofReal (condPDF f x y) * ENNReal.ofReal (marginalDensityX f x)) ^ 2 ≤
        ∫⁻ x, ENNReal.ofReal (condPDF f x y) ^ 2 * ENNReal.ofReal (marginalDensityX f x) := by
    intro y
    have hm_y : Measurable fun x ↦ ENNReal.ofReal (condPDF f x y) :=
      ((HasBivariatePDF.measurable_uncurry_condPDF h).comp
        measurable_prodMk_right).ennreal_ofReal
    have hm_fx : Measurable fun x ↦ ENNReal.ofReal (marginalDensityX f x) :=
      (HasBivariatePDF.measurable_marginalDensityX h).ennreal_ofReal
    have h1 : (∫⁻ x, ENNReal.ofReal (condPDF f x y) * ENNReal.ofReal (marginalDensityX f x)) =
        ∫⁻ x, ENNReal.ofReal (condPDF f x y) * 1 ∂μX := by
      dsimp only [μX]
      rw [lintegral_congr fun x ↦ mul_one _, lintegral_withDensity_eq_lintegral_mul _ hm_fx hm_y]
      exact lintegral_congr fun x ↦ by rw [Pi.mul_apply, mul_comm]
    have h2 : (∫⁻ x, ENNReal.ofReal (condPDF f x y) ^ 2 *
          ENNReal.ofReal (marginalDensityX f x)) =
        ∫⁻ x, ENNReal.ofReal (condPDF f x y) ^ 2 ∂μX := by
      dsimp only [μX]
      rw [lintegral_withDensity_eq_lintegral_mul _ hm_fx (hm_y.pow_const 2)]
      exact lintegral_congr fun x ↦ by rw [Pi.mul_apply, mul_comm]
    rw [h1, h2]
    have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq μX (p := 2) (q := 2)
      ⟨by norm_num, by norm_num, by norm_num⟩ hm_y.aemeasurable
      (aemeasurable_const (b := (1 : ℝ≥0∞)))
    have hones : (∫⁻ _ : ℝ, (1 : ℝ≥0∞) ^ (2 : ℝ) ∂μX) = 1 := by simp [measure_univ]
    have hpow := ENNReal.rpow_le_rpow hholder (show (0 : ℝ) ≤ 2 by norm_num)
    rw [hones, ENNReal.one_rpow, mul_one, ← ENNReal.rpow_mul,
      show (1 : ℝ) / 2 * 2 = 1 by norm_num, ENNReal.rpow_one] at hpow
    simpa only [ENNReal.rpow_two, Pi.mul_apply] using hpow
  have hstep1 : marginalPredRateYENN f =
      ∫⁻ y, (∫⁻ x, ENNReal.ofReal (condPDF f x y) *
        ENNReal.ofReal (marginalDensityX f x)) ^ 2 := by
    rw [marginalPredRateYENN_def]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_marginalDensityY_eq_lintegral_condPDF h] with y hy; rw [hy]
  have hmeas_prod : Measurable fun p : ℝ × ℝ ↦
      ENNReal.ofReal (condPDF f p.2 p.1) ^ 2 * ENNReal.ofReal (marginalDensityX f p.2) :=
    (((HasBivariatePDF.measurable_uncurry_condPDF h).comp
      measurable_swap).ennreal_ofReal.pow_const 2).mul
      ((HasBivariatePDF.measurable_marginalDensityX h).comp measurable_snd).ennreal_ofReal
  have hstep3 :
      (∫⁻ y, ∫⁻ x, ENNReal.ofReal (condPDF f x y) ^ 2 *
        ENNReal.ofReal (marginalDensityX f x)) = condPredRateENN f := by
    rw [lintegral_lintegral_swap (f := fun y x ↦
      ENNReal.ofReal (condPDF f x y) ^ 2 * ENNReal.ofReal (marginalDensityX f x))
      hmeas_prod.aemeasurable, condPredRateENN_def]
    refine lintegral_congr fun x ↦ ?_
    have hm_x : Measurable fun y ↦ ENNReal.ofReal (condPDF f x y) ^ 2 :=
      (((HasBivariatePDF.measurable_uncurry_condPDF h).comp
        measurable_prodMk_left).ennreal_ofReal.pow_const 2)
    exact lintegral_mul_const _ hm_x
  exact hstep1 ▸ ((lintegral_mono hcs).trans_eq hstep3)

/-- Under `HasBivariatePDF` on a probability space, the extended-real conditional prediction rate
$S_{Y \mid X}^{\mathrm{ext}}$ is strictly positive. -/
theorem HasBivariatePDF.condPredRateENN_pos {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} {f : ℝ → ℝ → ℝ} [IsProbabilityMeasure P]
    (h : HasBivariatePDF X Y P f) : 0 < condPredRateENN f :=
  lt_of_lt_of_le (HasBivariatePDF.marginalPredRateYENN_pos h)
    (HasBivariatePDF.marginalPredRateYENN_le_condPredRateENN h)

/-- Extended-real predictive dependence `predepENN f` always lies in $[0, 1]$. -/
theorem predepENN_mem_Icc (f : ℝ → ℝ → ℝ) : predepENN f ∈ Set.Icc 0 1 :=
  ⟨zero_le, predepENN_le_one f⟩

/-- Under `HasBivariatePDF` on a probability space, `predepENN f` equals the genuine ratio
`1 - marginalPredRateYENN f / condPredRateENN f` without triggering the zero-denominator guard. -/
theorem HasBivariatePDF.predepENN_eq_one_sub_div {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} {f : ℝ → ℝ → ℝ} [IsProbabilityMeasure P]
    (h : HasBivariatePDF X Y P f) :
    predepENN f = 1 - marginalPredRateYENN f / condPredRateENN f :=
  predepENN_eq_one_sub (HasBivariatePDF.condPredRateENN_pos h).ne'

/-- Finiteness of `condPredRateENN f` implies $L^2$ integrability of `marginalDensityY f`. -/
theorem HasBivariatePDF.integrable_marginalDensityY_sq_of_condPredRateENN_ne_top
    {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → ℝ} {P : Measure Ω} {f : ℝ → ℝ → ℝ}
    [IsProbabilityMeasure P] (h : HasBivariatePDF X Y P f) (hne : condPredRateENN f ≠ ⊤) :
    Integrable (fun y ↦ marginalDensityY f y ^ 2) volume := by
  have hm_lt : marginalPredRateYENN f ≠ ⊤ :=
    (lt_of_le_of_lt (HasBivariatePDF.marginalPredRateYENN_le_condPredRateENN h)
      (lt_top_iff_ne_top.mpr hne)).ne
  have hm_sq : Measurable fun y ↦ marginalDensityY f y ^ 2 :=
    (HasBivariatePDF.measurable_marginalDensityY h).pow_const 2
  refine integrable_of_nonneg_lintegral_ne_top hm_sq (fun _ ↦ sq_nonneg _) ?_
  simpa only [marginalPredRateYENN_def, ENNReal.ofReal_pow (marginalDensityY_nonneg h.nonneg _) 2]
    using hm_lt

/-- Under fiberwise and outer $L^2$ integrability of `condPDF`, `marginalDensityY f ^ 2` is
integrable. -/
theorem HasBivariatePDF.integrable_marginalDensityY_sq {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} {f : ℝ → ℝ → ℝ} [IsProbabilityMeasure P]
    (h : HasBivariatePDF X Y P f)
    (hint_y : ∀ x, Integrable (fun y ↦ condPDF f x y ^ 2) volume)
    (hint_x : Integrable (fun x ↦ (∫ y, condPDF f x y ^ 2) * marginalDensityX f x) volume) :
    Integrable (fun y ↦ marginalDensityY f y ^ 2) volume :=
  HasBivariatePDF.integrable_marginalDensityY_sq_of_condPredRateENN_ne_top h
    (by rw [condPredRateENN_eq_ofReal h.nonneg hint_y hint_x]; exact ENNReal.ofReal_ne_top)

/-- Strict positivity $S_Y > 0$ when $f_Y \in L^2(\mathbb{R})$. -/
theorem HasBivariatePDF.marginalPredRateY_pos {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} {f : ℝ → ℝ → ℝ} [IsProbabilityMeasure P]
    (h : HasBivariatePDF X Y P f)
    (hint_ym : Integrable (fun y ↦ marginalDensityY f y ^ 2) volume) :
    0 < marginalPredRateY f := by
  have hof := marginalPredRateYENN_eq_ofReal h.nonneg hint_ym
  exact ENNReal.ofReal_pos.mp (hof ▸ HasBivariatePDF.marginalPredRateYENN_pos h)

/-- Fiberwise $L^1$ integrability of `(condPDF f x y - marginalDensityY f y) ^ 2` whenever both
squared densities are integrable. -/
theorem HasBivariatePDF.integrable_condPDF_sub_marginalDensityY_sq {Ω : Type*}
    [MeasurableSpace Ω] {X Y : Ω → ℝ} {P : Measure Ω} {f : ℝ → ℝ → ℝ}
    (h : HasBivariatePDF X Y P f) {x : ℝ}
    (hx : Integrable (fun y ↦ condPDF f x y ^ 2) volume)
    (hint_ym : Integrable (fun y ↦ marginalDensityY f y ^ 2) volume) :
    Integrable (fun y ↦ (condPDF f x y - marginalDensityY f y) ^ 2) volume := by
  have hm_sub : Measurable fun y ↦ (condPDF f x y - marginalDensityY f y) ^ 2 :=
    (((HasBivariatePDF.measurable_uncurry_condPDF h).comp measurable_prodMk_left).sub
      (HasBivariatePDF.measurable_marginalDensityY h)).pow_const 2
  have hdom : Integrable (fun y ↦ 2 * (condPDF f x y ^ 2 + marginalDensityY f y ^ 2)) volume :=
    (hx.add hint_ym).const_mul 2
  refine hdom.mono' hm_sub.aestronglyMeasurable (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [sq_nonneg (condPDF f x y + marginalDensityY f y)]

private lemma cross_term_integrable_and_integral {Ω : Type*}
    [MeasurableSpace Ω] {X Y : Ω → ℝ} {P : Measure Ω} {f : ℝ → ℝ → ℝ} [IsProbabilityMeasure P]
    (h : HasBivariatePDF X Y P f) (hcond_lt : condPredRateENN f ≠ ⊤)
    (hint_ym : Integrable (fun y ↦ marginalDensityY f y ^ 2) volume) :
    Integrable
        (fun x ↦ (∫ y, condPDF f x y * marginalDensityY f y) * marginalDensityX f x) volume ∧
      (∫ x, (∫ y, condPDF f x y * marginalDensityY f y) * marginalDensityX f x) =
        marginalPredRateY f := by
  have hprod_cond : Integrable
      (fun p : ℝ × ℝ ↦ condPDF f p.1 p.2 ^ 2 * marginalDensityX f p.1) (volume.prod volume) := by
    have hm_p : Measurable fun p : ℝ × ℝ ↦ condPDF f p.1 p.2 ^ 2 * marginalDensityX f p.1 :=
      ((HasBivariatePDF.measurable_uncurry_condPDF h).pow_const 2).mul
        ((HasBivariatePDF.measurable_marginalDensityX h).comp measurable_fst)
    refine integrable_of_nonneg_lintegral_ne_top hm_p
      (fun p ↦ mul_nonneg (sq_nonneg _) (marginalDensityX_nonneg h.nonneg p.1)) ?_
    rw [lintegral_prod _ hm_p.ennreal_ofReal.aemeasurable]
    have hrew : (fun x ↦ ∫⁻ y, ENNReal.ofReal (condPDF f x y ^ 2 * marginalDensityX f x)) =
        fun x ↦ (∫⁻ y, ENNReal.ofReal (condPDF f x y) ^ 2) *
          ENNReal.ofReal (marginalDensityX f x) := by
      ext x
      have hmul : ∀ y, ENNReal.ofReal (condPDF f x y ^ 2 * marginalDensityX f x) =
          ENNReal.ofReal (condPDF f x y) ^ 2 *
            ENNReal.ofReal (marginalDensityX f x) := fun y ↦ by
        rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (condPDF_nonneg (h.nonneg x) y) 2]
      have hm_x : Measurable fun y ↦ ENNReal.ofReal (condPDF f x y) ^ 2 :=
        (((HasBivariatePDF.measurable_uncurry_condPDF h).comp
          measurable_prodMk_left).ennreal_ofReal.pow_const 2)
      simp_rw [hmul]
      exact lintegral_mul_const _ hm_x
    rw [hrew, ← condPredRateENN_def]
    exact hcond_lt
  have hprod_marg : Integrable
      (fun p : ℝ × ℝ ↦ marginalDensityX f p.1 * marginalDensityY f p.2 ^ 2)
      (volume.prod volume) :=
    (HasBivariatePDF.integrable_marginalDensityX h).mul_prod hint_ym
  have hprod_cross : Integrable
      (fun p : ℝ × ℝ ↦ (condPDF f p.1 p.2 * marginalDensityX f p.1) * marginalDensityY f p.2)
      (volume.prod volume) := by
    have hm_c : Measurable fun p : ℝ × ℝ ↦
        (condPDF f p.1 p.2 * marginalDensityX f p.1) * marginalDensityY f p.2 :=
      (((HasBivariatePDF.measurable_uncurry_condPDF h).mul
        ((HasBivariatePDF.measurable_marginalDensityX h).comp measurable_fst)).mul
        ((HasBivariatePDF.measurable_marginalDensityY h).comp measurable_snd))
    refine (hprod_cond.add hprod_marg).mono' hm_c.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ ?_)
    have hc_nn : 0 ≤ condPDF f p.1 p.2 := condPDF_nonneg (h.nonneg p.1) p.2
    have hfx_nn : 0 ≤ marginalDensityX f p.1 := marginalDensityX_nonneg h.nonneg p.1
    have hfy_nn : 0 ≤ marginalDensityY f p.2 := marginalDensityY_nonneg h.nonneg p.2
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hc_nn hfx_nn) hfy_nn), Pi.add_apply]
    have h1 : condPDF f p.1 p.2 * marginalDensityY f p.2 ≤
        condPDF f p.1 p.2 ^ 2 + marginalDensityY f p.2 ^ 2 := by
      nlinarith [sq_nonneg (condPDF f p.1 p.2 - marginalDensityY f p.2), mul_nonneg hc_nn hfy_nn]
    linarith [mul_le_mul_of_nonneg_right h1 hfx_nn]
  have heq : (fun x ↦ ∫ y, (condPDF f x y * marginalDensityX f x) * marginalDensityY f y) =
      fun x ↦ (∫ y, condPDF f x y * marginalDensityY f y) * marginalDensityX f x := by
    ext x
    simp_rw [mul_right_comm (condPDF f x _) (marginalDensityX f x) (marginalDensityY f _),
      integral_mul_const]
  refine ⟨heq ▸ hprod_cross.integral_prod_left, ?_⟩
  rw [← heq, integral_integral_swap hprod_cross]
  have hae_y : ∀ᵐ y ∂volume,
      (∫ x, (condPDF f x y * marginalDensityX f x) * marginalDensityY f y) =
        marginalDensityY f y ^ 2 := by
    filter_upwards [ae_marginalDensityY_eq_lintegral_condPDF h] with y hy_lint
    have hm_x : Measurable fun x ↦ condPDF f x y * marginalDensityX f x :=
      ((HasBivariatePDF.measurable_uncurry_condPDF h).comp
        measurable_prodMk_right).mul (HasBivariatePDF.measurable_marginalDensityX h)
    have hrew : ∀ x, ENNReal.ofReal (condPDF f x y * marginalDensityX f x) =
        ENNReal.ofReal (condPDF f x y) * ENNReal.ofReal (marginalDensityX f x) :=
      fun x ↦ ENNReal.ofReal_mul (condPDF_nonneg (h.nonneg x) y)
    have hint_xy : Integrable (fun x ↦ condPDF f x y * marginalDensityX f x) volume :=
      integrable_of_nonneg_lintegral_ne_top hm_x
        (fun x ↦ mul_nonneg (condPDF_nonneg (h.nonneg x) y) (marginalDensityX_nonneg h.nonneg x))
        (by simp_rw [hrew]; rw [← hy_lint]; exact ENNReal.ofReal_ne_top)
    have hof_eq : ENNReal.ofReal (∫ x, condPDF f x y * marginalDensityX f x) =
        ENNReal.ofReal (marginalDensityY f y) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_xy (Filter.Eventually.of_forall fun x ↦
        mul_nonneg (condPDF_nonneg (h.nonneg x) y) (marginalDensityX_nonneg h.nonneg x))]
      simp_rw [hrew]; exact hy_lint.symm
    have hint_eq : (∫ x, condPDF f x y * marginalDensityX f x) = marginalDensityY f y :=
      (ENNReal.ofReal_eq_ofReal_iff
        (integral_nonneg fun x ↦ mul_nonneg (condPDF_nonneg (h.nonneg x) y)
          (marginalDensityX_nonneg h.nonneg x))
        (marginalDensityY_nonneg h.nonneg y)).mp hof_eq
    rw [integral_mul_const, hint_eq, sq]
  rw [integral_congr_ae hae_y, ← marginalPredRateY_def]

/-- Outer $L^1$ integrability and squared-difference decomposition of $S_{Y \mid X} - S_Y$
assuming a.e. fiber $L^2$ integrability and outer $L^1$ integrability. -/
theorem HasBivariatePDF.integrable_and_condPredRate_sub_marginalPredRateY_eq_of_ae {Ω : Type*}
    [MeasurableSpace Ω] {X Y : Ω → ℝ} {P : Measure Ω} {f : ℝ → ℝ → ℝ} [IsProbabilityMeasure P]
    (h : HasBivariatePDF X Y P f)
    (hint_y : ∀ᵐ x ∂volume, Integrable (fun y ↦ condPDF f x y ^ 2) volume)
    (hint_x : Integrable (fun x ↦ (∫ y, condPDF f x y ^ 2) * marginalDensityX f x) volume) :
    Integrable
        (fun x ↦ (∫ y, (condPDF f x y - marginalDensityY f y) ^ 2) * marginalDensityX f x)
        volume ∧
      condPredRate f - marginalPredRateY f =
        ∫ x, (∫ y, (condPDF f x y - marginalDensityY f y) ^ 2) * marginalDensityX f x := by
  have hcond_lt : condPredRateENN f ≠ ⊤ := by
    rw [HasBivariatePDF.condPredRateENN_eq_ofReal_of_ae h hint_y hint_x]
    exact ENNReal.ofReal_ne_top
  have hint_ym :=
    HasBivariatePDF.integrable_marginalDensityY_sq_of_condPredRateENN_ne_top h hcond_lt
  obtain ⟨hcross_int_x, hcross_val⟩ := cross_term_integrable_and_integral h hcond_lt hint_ym
  have hae_expand : (fun x ↦ (∫ y, (condPDF f x y - marginalDensityY f y) ^ 2) *
        marginalDensityX f x) =ᵐ[volume]
      fun x ↦ ((∫ y, condPDF f x y ^ 2) * marginalDensityX f x -
        2 * ((∫ y, condPDF f x y * marginalDensityY f y) * marginalDensityX f x)) +
        marginalPredRateY f * marginalDensityX f x := by
    filter_upwards [hint_y] with x hx
    have hxy_int : Integrable (fun y ↦ condPDF f x y * marginalDensityY f y) volume := by
      have hm_xy : Measurable fun y ↦ condPDF f x y * marginalDensityY f y :=
        ((HasBivariatePDF.measurable_uncurry_condPDF h).comp measurable_prodMk_left).mul
          (HasBivariatePDF.measurable_marginalDensityY h)
      refine (hx.add hint_ym).mono' hm_xy.aestronglyMeasurable
        (Filter.Eventually.of_forall fun y ↦ ?_)
      have hc_nn := condPDF_nonneg (h.nonneg x) y
      have hfy_nn := marginalDensityY_nonneg h.nonneg y
      rw [Real.norm_of_nonneg (mul_nonneg hc_nn hfy_nn), Pi.add_apply]
      nlinarith [sq_nonneg (condPDF f x y - marginalDensityY f y), mul_nonneg hc_nn hfy_nn]
    have h2xy_int : Integrable (fun y ↦ 2 * (condPDF f x y * marginalDensityY f y)) volume :=
      hxy_int.const_mul 2
    have hdiff_int : Integrable
        (fun y ↦ condPDF f x y ^ 2 - 2 * (condPDF f x y * marginalDensityY f y)) volume :=
      hx.sub h2xy_int
    have hsq_eq : (fun y ↦ (condPDF f x y - marginalDensityY f y) ^ 2) =
        fun y ↦ (condPDF f x y ^ 2 - 2 * (condPDF f x y * marginalDensityY f y)) +
          marginalDensityY f y ^ 2 := by ext y; ring
    rw [hsq_eq, integral_add hdiff_int hint_ym, integral_sub hx h2xy_int, integral_const_mul,
      ← marginalPredRateY_def]
    ring
  have h2cross_int : Integrable
      (fun x ↦ 2 * ((∫ y, condPDF f x y * marginalDensityY f y) * marginalDensityX f x)) volume :=
    hcross_int_x.const_mul 2
  have hint_rhs1 : Integrable (fun x ↦ (∫ y, condPDF f x y ^ 2) * marginalDensityX f x -
      2 * ((∫ y, condPDF f x y * marginalDensityY f y) * marginalDensityX f x)) volume :=
    hint_x.sub h2cross_int
  have hint_rhs2 : Integrable (fun x ↦ marginalPredRateY f * marginalDensityX f x) volume :=
    (HasBivariatePDF.integrable_marginalDensityX h).const_mul (marginalPredRateY f)
  refine ⟨(hint_rhs1.add hint_rhs2).congr hae_expand.symm, ?_⟩
  rw [integral_congr_ae hae_expand, integral_add hint_rhs1 hint_rhs2,
    integral_sub hint_x h2cross_int, integral_const_mul, integral_const_mul, ← condPredRate_def,
    hcross_val, HasBivariatePDF.integral_marginalDensityX_eq_one h, mul_one]
  ring

/-- Exact squared-difference decomposition of $S_{Y \mid X} - S_Y$ assuming a.e. fiber $L^2$
integrability and outer $L^1$ integrability. -/
theorem HasBivariatePDF.condPredRate_sub_marginalPredRateY_eq_of_ae {Ω : Type*}
    [MeasurableSpace Ω] {X Y : Ω → ℝ} {P : Measure Ω} {f : ℝ → ℝ → ℝ} [IsProbabilityMeasure P]
    (h : HasBivariatePDF X Y P f)
    (hint_y : ∀ᵐ x ∂volume, Integrable (fun y ↦ condPDF f x y ^ 2) volume)
    (hint_x : Integrable (fun x ↦ (∫ y, condPDF f x y ^ 2) * marginalDensityX f x) volume) :
    condPredRate f - marginalPredRateY f =
      ∫ x, (∫ y, (condPDF f x y - marginalDensityY f y) ^ 2) * marginalDensityX f x :=
  (HasBivariatePDF.integrable_and_condPredRate_sub_marginalPredRateY_eq_of_ae h hint_y hint_x).2

/-- Exact squared-difference decomposition of $S_{Y \mid X} - S_Y$ assuming fiberwise $L^2$
integrability and outer $L^1$ integrability. -/
theorem HasBivariatePDF.condPredRate_sub_marginalPredRateY_eq {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} {f : ℝ → ℝ → ℝ} [IsProbabilityMeasure P]
    (h : HasBivariatePDF X Y P f)
    (hint_y : ∀ x, Integrable (fun y ↦ condPDF f x y ^ 2) volume)
    (hint_x : Integrable (fun x ↦ (∫ y, condPDF f x y ^ 2) * marginalDensityX f x) volume) :
    condPredRate f - marginalPredRateY f =
      ∫ x, (∫ y, (condPDF f x y - marginalDensityY f y) ^ 2) * marginalDensityX f x :=
  HasBivariatePDF.condPredRate_sub_marginalPredRateY_eq_of_ae h
    (Filter.Eventually.of_forall hint_y) hint_x

/-- Real-valued $L^2$ monotonicity $S_Y \le S_{Y \mid X}$. -/
theorem HasBivariatePDF.marginalPredRateY_le_condPredRate {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} {f : ℝ → ℝ → ℝ} [IsProbabilityMeasure P]
    (h : HasBivariatePDF X Y P f)
    (hint_y : ∀ x, Integrable (fun y ↦ condPDF f x y ^ 2) volume)
    (hint_x : Integrable (fun x ↦ (∫ y, condPDF f x y ^ 2) * marginalDensityX f x) volume) :
    marginalPredRateY f ≤ condPredRate f := by
  have hsub := HasBivariatePDF.condPredRate_sub_marginalPredRateY_eq h hint_y hint_x
  have hnn : 0 ≤ condPredRate f - marginalPredRateY f := by
    rw [hsub]
    exact integral_nonneg fun x ↦
      mul_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (marginalDensityX_nonneg h.nonneg x)
  linarith

/-- Strict positivity $S_{Y \mid X} > 0$ under $L^2$ integrability. -/
theorem HasBivariatePDF.condPredRate_pos {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} {f : ℝ → ℝ → ℝ} [IsProbabilityMeasure P]
    (h : HasBivariatePDF X Y P f)
    (hint_y : ∀ x, Integrable (fun y ↦ condPDF f x y ^ 2) volume)
    (hint_x : Integrable (fun x ↦ (∫ y, condPDF f x y ^ 2) * marginalDensityX f x) volume) :
    0 < condPredRate f :=
  lt_of_lt_of_le
    (HasBivariatePDF.marginalPredRateY_pos h
      (HasBivariatePDF.integrable_marginalDensityY_sq h hint_y hint_x))
    (HasBivariatePDF.marginalPredRateY_le_condPredRate h hint_y hint_x)

/-- Under finite $L^2$ integrability, $\alpha_{Y \mid X} < 1$ strictly because both $S_Y > 0$ and
$S_{Y \mid X} > 0$ are finite positive real numbers. -/
theorem HasBivariatePDF.predep_lt_one {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} {f : ℝ → ℝ → ℝ} [IsProbabilityMeasure P]
    (h : HasBivariatePDF X Y P f)
    (hint_y : ∀ x, Integrable (fun y ↦ condPDF f x y ^ 2) volume)
    (hint_x : Integrable (fun x ↦ (∫ y, condPDF f x y ^ 2) * marginalDensityX f x) volume) :
    predep f < 1 := by
  have hmpos := HasBivariatePDF.marginalPredRateY_pos h
    (HasBivariatePDF.integrable_marginalDensityY_sq h hint_y hint_x)
  have hcpos := HasBivariatePDF.condPredRate_pos h hint_y hint_x
  rw [predep_eq_one_sub hcpos.ne']
  exact sub_lt_self 1 (div_pos hmpos hcpos)

/-- Under finite $L^2$ integrability, $\alpha_{Y \mid X} \in [0, 1]$. -/
theorem HasBivariatePDF.predep_mem_Icc {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} {f : ℝ → ℝ → ℝ} [IsProbabilityMeasure P]
    (h : HasBivariatePDF X Y P f)
    (hint_y : ∀ x, Integrable (fun y ↦ condPDF f x y ^ 2) volume)
    (hint_x : Integrable (fun x ↦ (∫ y, condPDF f x y ^ 2) * marginalDensityX f x) volume) :
    predep f ∈ Set.Icc 0 1 := by
  have hcpos := HasBivariatePDF.condPredRate_pos h hint_y hint_x
  have hle := HasBivariatePDF.marginalPredRateY_le_condPredRate h hint_y hint_x
  refine ⟨?_, (HasBivariatePDF.predep_lt_one h hint_y hint_x).le⟩
  rw [predep_def]; exact div_nonneg (sub_nonneg.mpr hle) hcpos.le

end PropertyP1

end Papers.arxiv_2501_10815

end
