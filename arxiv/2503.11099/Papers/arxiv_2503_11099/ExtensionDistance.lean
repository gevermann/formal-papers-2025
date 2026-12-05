module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnab Bhattacharyya, Weiming Feng, Piyush
   Srivastava, "Approximating the Total Variation Distance between Gaussians", arXiv:2503.11099
   (v1), https://arxiv.org/abs/2503.11099v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_11099.RatioDiscretization

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Extension Distance, Discretization Bound, and Product Discretization Lemma

Definition and pseudometric / contraction properties of the extension distance on valid ratios,
the single-coordinate `(γ, δ)`-discretization bound in extension distance, and the `n`-fold
product discretization bound from `arXiv:2503.11099v1` (*Approximating the Total Variation
Distance between Gaussians* by Arnab Bhattacharyya, Weiming Feng, and Piyush Srivastava).

## Main declarations

* `ExtTestIndex`, `extDist`: index type of Borel probability test ratios on `ℝ` and the extension
  distance `ext_Q(R₁, R₂) = sup_S |TV(S ∘_ind R₁) - TV(S ∘_ind R₂)|`.
* `extDist_nonneg`, `extDist_self`, `extDist_comm`, `extDist_le`, `extDist_le_one`,
  `extDist_triangle`: pseudometric properties and `[0, 1]` bound for `extDist`.
* `abs_tvFunctional_indepProd_sub_le_extDist`, `abs_tvFunctional_indepProd_right_sub_le_extDist`,
  `abs_tvFunctional_sub_le_extDist`, `extDist_indepProd_left`, `extDist_indepProd_right`:
  universe-polymorphic supremum bounds and contraction under independent products.
* `extDist_gdDiscretize_le`: single-coordinate discretization bound
  `ext_Q(R, gdDiscretize γ δ Q R) ≤ γ + δ * TV(R)`.
* `abs_tvFunctional_nFoldIndepProd_gdDiscretize_le`: `n`-fold product discretization bound
  `|TV(∏_i R_i) - TV(∏_i R̃_i)| ≤ n * δ * κ + n * γ`.

## Source correspondence

* `arXiv:2503.11099v1` (`ms.tex`), Section 3 (`sec:tv-dist-estim`, lines 638–665, 747–754) and
  Section 7 (`sec:proofs-omitted-from`, lines 1972–2088, 2160–2177):
  * `def-ext-distance` (lines 638–653): `ExtTestIndex`, `extDist`, `extDist_nonneg`,
    `extDist_self`, `extDist_comm`, `extDist_triangle`,
    `abs_tvFunctional_indepProd_sub_le_extDist`, `abs_tvFunctional_sub_le_extDist`,
    `extDist_indepProd_left`, `extDist_indepProd_right`.
  * `thm-ext-estimate` (lines 661–665; proof lines 1973–2088): `extDist_gdDiscretize_le`.
  * `lem-prod-discrete` (lines 747–754; proof lines 2160–2177):
    `abs_tvFunctional_nFoldIndepProd_gdDiscretize_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ENNReal NNReal MeasureTheory
open MeasureTheory ProbabilityTheory Real Set Filter

namespace Papers.arxiv_2503_11099

/-! ### 1. Extension Distance Pseudometric and Contraction Properties -/

/-- Index type of test valid ratios `S` on Borel probability spaces `(ℝ, μ)` used in the supremum
defining `extDist`. -/
abbrev ExtTestIndex : Type :=
  Σ (μ : {μ : Measure ℝ // IsProbabilityMeasure μ}), ValidRatio ℝ μ.1

/-- Nonemptiness of `ExtTestIndex`, witnessed by the constant-`1` ratio on `Measure.dirac 1`. -/
instance instNonemptyExtTestIndex : Nonempty ExtTestIndex :=
  ⟨⟨⟨Measure.dirac (1 : ℝ), inferInstance⟩, ⟨fun _ ↦ 1, isValidRatio_const_one _⟩⟩⟩

section ExtensionDistance

variable {Ω : Type*} [m₀ : MeasurableSpace Ω]

/-- Extension distance `ext_Q(R₁, R₂) = sup_S |TV(S ∘_ind R₁) - TV(S ∘_ind R₂)|` between random
variables `R₁, R₂` on `(Ω, Q)`, taking the supremum over all valid ratios `S` on Borel probability
spaces `(ℝ, μ)`. -/
def extDist (Q : Measure Ω) (R₁ R₂ : Ω → ℝ) : ℝ :=
  ⨆ p : ExtTestIndex,
    |tvFunctional (p.1.1.prod Q) (indepProd p.2 R₁) -
      tvFunctional (p.1.1.prod Q) (indepProd p.2 R₂)|

lemma extDist_def (Q : Measure Ω) (R₁ R₂ : Ω → ℝ) :
    extDist Q R₁ R₂ =
      ⨆ p : ExtTestIndex,
        |tvFunctional (p.1.1.prod Q) (indepProd p.2 R₁) -
          tvFunctional (p.1.1.prod Q) (indepProd p.2 R₂)| := by
  rfl

private lemma bddAbove_extDist_range {Q : Measure Ω} [IsProbabilityMeasure Q]
    {R₁ R₂ : Ω → ℝ} (h₁ : IsValidRatio Q R₁) (h₂ : IsValidRatio Q R₂) :
    BddAbove (Set.range fun p : ExtTestIndex ↦
      |tvFunctional (p.1.1.prod Q) (indepProd p.2 R₁) -
        tvFunctional (p.1.1.prod Q) (indepProd p.2 R₂)|) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨p, rfl⟩
  have : IsProbabilityMeasure p.1.1 := p.1.2
  have hv₁ : IsValidRatio (p.1.1.prod Q) (indepProd p.2 R₁) := p.2.isValidRatio.indepProd h₁
  have hv₂ : IsValidRatio (p.1.1.prod Q) (indepProd p.2 R₂) := p.2.isValidRatio.indepProd h₂
  have hnn₁ : 0 ≤ tvFunctional (p.1.1.prod Q) (indepProd p.2 R₁) := tvFunctional_nonneg _ _
  have hle₁ : tvFunctional (p.1.1.prod Q) (indepProd p.2 R₁) ≤ 1 := hv₁.tvFunctional_le_one
  have hnn₂ : 0 ≤ tvFunctional (p.1.1.prod Q) (indepProd p.2 R₂) := tvFunctional_nonneg _ _
  have hle₂ : tvFunctional (p.1.1.prod Q) (indepProd p.2 R₂) ≤ 1 := hv₂.tvFunctional_le_one
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Nonnegativity of the extension distance. -/
@[simp]
theorem extDist_nonneg (Q : Measure Ω) (R₁ R₂ : Ω → ℝ) : 0 ≤ extDist Q R₁ R₂ :=
  Real.iSup_nonneg fun _ ↦ abs_nonneg _

/-- Vanishing of the extension distance on identical random variables. -/
@[simp]
theorem extDist_self (Q : Measure Ω) (R : Ω → ℝ) : extDist Q R R = 0 := by
  simp [extDist_def]

/-- Symmetry of the extension distance. -/
theorem extDist_comm (Q : Measure Ω) (R₁ R₂ : Ω → ℝ) :
    extDist Q R₁ R₂ = extDist Q R₂ R₁ := by
  simp_rw [extDist_def, abs_sub_comm]

/-- Upper bound criterion for `extDist Q R₁ R₂`. -/
theorem extDist_le {Q : Measure Ω} {R₁ R₂ : Ω → ℝ} {B : ℝ}
    (h : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (S : ℝ → ℝ),
      IsValidRatio μ S →
      |tvFunctional (μ.prod Q) (indepProd S R₁) -
        tvFunctional (μ.prod Q) (indepProd S R₂)| ≤ B) :
    extDist Q R₁ R₂ ≤ B := by
  rw [extDist_def]
  refine ciSup_le fun p ↦ ?_
  have : IsProbabilityMeasure p.1.1 := p.1.2
  exact h p.1.1 p.2 p.2.isValidRatio

/-- Extension distance is bounded above by `1` for valid ratios on a probability space. -/
theorem extDist_le_one {Q : Measure Ω} [IsProbabilityMeasure Q]
    {R₁ R₂ : Ω → ℝ} (h₁ : IsValidRatio Q R₁) (h₂ : IsValidRatio Q R₂) :
    extDist Q R₁ R₂ ≤ 1 := by
  refine extDist_le fun μ _ S hS ↦ ?_
  have hv₁ := (hS.indepProd h₁).tvFunctional_le_one
  have hv₂ := (hS.indepProd h₂).tvFunctional_le_one
  have hnn₁ := tvFunctional_nonneg (μ.prod Q) (indepProd S R₁)
  have hnn₂ := tvFunctional_nonneg (μ.prod Q) (indepProd S R₂)
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Triangle inequality for the extension distance on valid ratios. -/
theorem extDist_triangle {Q : Measure Ω} [IsProbabilityMeasure Q]
    {R₁ R₂ R₃ : Ω → ℝ}
    (h₁ : IsValidRatio Q R₁) (h₂ : IsValidRatio Q R₂) (h₃ : IsValidRatio Q R₃) :
    extDist Q R₁ R₃ ≤ extDist Q R₁ R₂ + extDist Q R₂ R₃ := by
  rw [extDist_def]
  refine ciSup_le fun p ↦ ?_
  calc
    |tvFunctional (p.1.1.prod Q) (indepProd p.2 R₁) -
        tvFunctional (p.1.1.prod Q) (indepProd p.2 R₃)|
        ≤ |tvFunctional (p.1.1.prod Q) (indepProd p.2 R₁) -
            tvFunctional (p.1.1.prod Q) (indepProd p.2 R₂)| +
          |tvFunctional (p.1.1.prod Q) (indepProd p.2 R₂) -
            tvFunctional (p.1.1.prod Q) (indepProd p.2 R₃)| :=
      abs_sub_le _ _ _
    _ ≤ extDist Q R₁ R₂ + extDist Q R₂ R₃ :=
      add_le_add (le_ciSup (bddAbove_extDist_range h₁ h₂) p)
        (le_ciSup (bddAbove_extDist_range h₂ h₃) p)

/-- Universal supremum bound (left product): for any probability space `(Ω', Q')` in any universe
and any valid ratio `S` on `Q'`, `|TV(S ∘_ind R₁) - TV(S ∘_ind R₂)| ≤ extDist Q R₁ R₂`. -/
theorem abs_tvFunctional_indepProd_sub_le_extDist
    {Q : Measure Ω} [IsProbabilityMeasure Q] {R₁ R₂ : Ω → ℝ}
    (hR₁ : IsValidRatio Q R₁) (hR₂ : IsValidRatio Q R₂)
    {Ω' : Type*} [MeasurableSpace Ω'] (Q' : Measure Ω') [IsProbabilityMeasure Q']
    {S : Ω' → ℝ} (hS : IsValidRatio Q' S) :
    |tvFunctional (Q'.prod Q) (indepProd S R₁) -
      tvFunctional (Q'.prod Q) (indepProd S R₂)| ≤ extDist Q R₁ R₂ := by
  let μ : Measure ℝ := Q'.map S
  have hμ_prob : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.map_apply hS.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hid_valid : IsValidRatio μ (id : ℝ → ℝ) := by
    rw [isValidRatio_iff]
    refine ⟨measurable_id, ?_, ?_, ?_⟩
    · exact (ae_map_iff hS.measurable.aemeasurable measurableSet_Ici).mpr hS.ae_nonneg
    · exact (integrable_map_measure measurable_id.aestronglyMeasurable
        hS.measurable.aemeasurable).mpr hS.integrable
    · rw [integral_map hS.measurable.aemeasurable measurable_id.aestronglyMeasurable]
      exact hS.integral_le_one
  have hlaw_eq : ∀ {R : Ω → ℝ} (hR : Measurable R),
      tvFunctional (Q'.prod Q) (indepProd S R) =
        tvFunctional (μ.prod Q) (indepProd id R) := by
    intro R hR
    refine tvFunctional_eq_of_map_eq (measurable_indepProd hS.measurable hR)
      (measurable_indepProd measurable_id hR) ?_
    have hprod_map : μ.prod Q = (Q'.prod Q).map (Prod.map S id) := by
      have h := Measure.map_prod_map Q' Q hS.measurable measurable_id
      simpa only [Measure.map_id] using h
    rw [hprod_map, Measure.map_map (measurable_indepProd measurable_id hR)
      (hS.measurable.prodMap measurable_id)]
    congr 1
    ext ⟨s, x⟩
    simp [indepProd_apply]
  rw [hlaw_eq hR₁.measurable, hlaw_eq hR₂.measurable, extDist_def]
  exact le_ciSup (bddAbove_extDist_range hR₁ hR₂) ⟨⟨μ, hμ_prob⟩, ⟨id, hid_valid⟩⟩

/-- Universal supremum bound (right product): for any probability space `(Ω', Q')` and valid ratio
`S` on `Q'`, `|TV(R₁ ∘_ind S) - TV(R₂ ∘_ind S)| ≤ extDist Q R₁ R₂`. -/
theorem abs_tvFunctional_indepProd_right_sub_le_extDist
    {Q : Measure Ω} [IsProbabilityMeasure Q] {R₁ R₂ : Ω → ℝ}
    (hR₁ : IsValidRatio Q R₁) (hR₂ : IsValidRatio Q R₂)
    {Ω' : Type*} [MeasurableSpace Ω'] (Q' : Measure Ω') [IsProbabilityMeasure Q']
    {S : Ω' → ℝ} (hS : IsValidRatio Q' S) :
    |tvFunctional (Q.prod Q') (indepProd R₁ S) -
      tvFunctional (Q.prod Q') (indepProd R₂ S)| ≤ extDist Q R₁ R₂ := by
  rw [tvFunctional_indepProd_comm hR₁.measurable hS.measurable,
    tvFunctional_indepProd_comm hR₂.measurable hS.measurable]
  exact abs_tvFunctional_indepProd_sub_le_extDist hR₁ hR₂ Q' hS

/-- Comparing `tvFunctional Q R₁` and `tvFunctional Q R₂` directly via `extDist Q R₁ R₂` (taking
`S ≡ 1`). -/
theorem abs_tvFunctional_sub_le_extDist
    {Q : Measure Ω} [IsProbabilityMeasure Q] {R₁ R₂ : Ω → ℝ}
    (hR₁ : IsValidRatio Q R₁) (hR₂ : IsValidRatio Q R₂) :
    |tvFunctional Q R₁ - tvFunctional Q R₂| ≤ extDist Q R₁ R₂ := by
  let μ₀ : Measure ℝ := Measure.dirac (1 : ℝ)
  let S₀ : ℝ → ℝ := fun _ ↦ 1
  have h1 : ∀ {R : Ω → ℝ} (hR : Measurable R),
      tvFunctional (μ₀.prod Q) (indepProd S₀ R) = tvFunctional Q R := by
    intro R hR
    refine tvFunctional_eq_of_map_eq (measurable_indepProd measurable_const hR) hR ?_
    have hsnd : (μ₀.prod Q).map Prod.snd = Q := by simp [Measure.map_snd_prod]
    conv_rhs => rw [← hsnd, Measure.map_map hR measurable_snd]
    congr 1
    ext ⟨_, x⟩
    simp [S₀, indepProd_apply]
  rw [← h1 hR₁.measurable, ← h1 hR₂.measurable]
  exact abs_tvFunctional_indepProd_sub_le_extDist hR₁ hR₂ μ₀ (isValidRatio_const_one μ₀)

/-- Contraction of `extDist` under left `indepProd` with a valid ratio `S`. -/
theorem extDist_indepProd_left {Ω' : Type*} [MeasurableSpace Ω']
    {Q' : Measure Ω'} {Q : Measure Ω} [IsProbabilityMeasure Q'] [IsProbabilityMeasure Q]
    {S : Ω' → ℝ} (hS : IsValidRatio Q' S)
    {R₁ R₂ : Ω → ℝ} (hR₁ : IsValidRatio Q R₁) (hR₂ : IsValidRatio Q R₂) :
    extDist (Q'.prod Q) (indepProd S R₁) (indepProd S R₂) ≤ extDist Q R₁ R₂ := by
  refine extDist_le fun μ _ T hT ↦ ?_
  rw [← tvFunctional_indepProd_assoc hT.measurable hS.measurable hR₁.measurable,
    ← tvFunctional_indepProd_assoc hT.measurable hS.measurable hR₂.measurable]
  exact abs_tvFunctional_indepProd_sub_le_extDist hR₁ hR₂ (μ.prod Q') (hT.indepProd hS)

/-- Contraction of `extDist` under right `indepProd` with a valid ratio `S`. -/
theorem extDist_indepProd_right {Ω' : Type*} [MeasurableSpace Ω']
    {Q : Measure Ω} {Q' : Measure Ω'} [IsProbabilityMeasure Q] [IsProbabilityMeasure Q']
    {R₁ R₂ : Ω → ℝ} (hR₁ : IsValidRatio Q R₁) (hR₂ : IsValidRatio Q R₂)
    {S : Ω' → ℝ} (hS : IsValidRatio Q' S) :
    extDist (Q.prod Q') (indepProd R₁ S) (indepProd R₂ S) ≤ extDist Q R₁ R₂ := by
  refine extDist_le fun μ _ T hT ↦ ?_
  have hswap : ∀ {R : Ω → ℝ} (hR : Measurable R),
      tvFunctional (μ.prod (Q.prod Q')) (indepProd T (indepProd R S)) =
        tvFunctional ((Q'.prod μ).prod Q) (indepProd (indepProd S T) R) := by
    intro R hR
    calc
      tvFunctional (μ.prod (Q.prod Q')) (indepProd T (indepProd R S))
          = tvFunctional ((Q.prod Q').prod μ) (indepProd (indepProd R S) T) :=
        tvFunctional_indepProd_comm hT.measurable (measurable_indepProd hR hS.measurable)
      _ = tvFunctional (Q.prod (Q'.prod μ)) (indepProd R (indepProd S T)) :=
        tvFunctional_indepProd_assoc hR hS.measurable hT.measurable
      _ = tvFunctional ((Q'.prod μ).prod Q) (indepProd (indepProd S T) R) :=
        tvFunctional_indepProd_comm hR (measurable_indepProd hS.measurable hT.measurable)
  rw [hswap hR₁.measurable, hswap hR₂.measurable]
  exact abs_tvFunctional_indepProd_sub_le_extDist hR₁ hR₂ (Q'.prod μ) (hS.indepProd hT)

/-! ### 2. Extension Distance Discretization Bound and Product Lemma -/

private lemma setIntegral_abs_inv_gdDiscretize_mul_eq {γ δ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hδ₀ : 0 < δ)
    {Q : Measure Ω} [IsProbabilityMeasure Q] {R : Ω → ℝ} (hR : IsValidRatio Q R) (s : ℝ) :
    ∫ x in {x | 1 ≤ R x}, |(gdDiscretize γ δ Q R x)⁻¹ - s| * R x ∂Q =
      ∫ x in {x | 1 ≤ R x}, |(gdDiscretize γ δ Q R x)⁻¹ - s| * gdDiscretize γ δ Q R x ∂Q := by
  have hm : gdSigmaAlgebra γ δ R ≤ m₀ := gdSigmaAlgebra_le hγ₀ hγ₁ hδ₀ hR.measurable
  let discR := gdDiscretize γ δ Q R
  let H : Set Ω := {x | 1 ≤ R x}
  have hH_m : MeasurableSet[gdSigmaAlgebra γ δ R] H := by
    have hlt_m : MeasurableSet[gdSigmaAlgebra γ δ R] {x | R x < 1} :=
      measurableSet_lt_one_gdSigmaAlgebra hγ₀ hγ₁ hδ₀ R
    have heq : H = {x | R x < 1}ᶜ := by
      ext x
      simp [H]
    rw [heq]
    exact hlt_m.compl
  have hH : MeasurableSet H := hm H hH_m
  let f : Ω → ℝ := H.indicator (fun x ↦ |(discR x)⁻¹ - s|)
  have hdiscR_m : @Measurable Ω ℝ (gdSigmaAlgebra γ δ R) _ discR := by
    dsimp only [discR]
    rw [gdDiscretize_def]
    exact stronglyMeasurable_condExp.measurable
  have hf_sm : StronglyMeasurable[gdSigmaAlgebra γ δ R] f := by
    have hg_m : @Measurable Ω ℝ (gdSigmaAlgebra γ δ R) _ (fun x ↦ |(discR x)⁻¹ - s|) :=
      continuous_abs.measurable.comp
        ((measurable_inv.comp hdiscR_m).sub
          (@measurable_const ℝ Ω _ (gdSigmaAlgebra γ δ R) s))
    exact (hg_m.indicator hH_m).stronglyMeasurable
  have hf_meas : Measurable f := (hf_sm.mono hm).measurable
  have hbound : ∀ᵐ x ∂Q, |f x| ≤ 1 + |s| := by
    filter_upwards [ae_eq_lt_one_gdDiscretize hγ₀ hγ₁ hδ₀ hR] with x hx_lt
    by_cases hxH : x ∈ H
    · have hdiscR_ge1 : 1 ≤ discR x := by
        have hnotlt : ¬R x < 1 := not_lt.mpr hxH
        have hnotlt' : ¬discR x < 1 := fun h ↦ hnotlt (hx_lt.mpr h)
        exact not_lt.mp hnotlt'
      have hinv_le : (discR x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hdiscR_ge1
      have hinv_nn : 0 ≤ (discR x)⁻¹ := inv_nonneg.mpr (zero_le_one.trans hdiscR_ge1)
      have habs : |(discR x)⁻¹ - s| ≤ 1 + |s| := by
        calc
          |(discR x)⁻¹ - s| ≤ |(discR x)⁻¹| + |s| := abs_sub _ _
          _ = (discR x)⁻¹ + |s| := by rw [abs_of_nonneg hinv_nn]
          _ ≤ 1 + |s| := by linarith
      simpa [f, hxH] using habs
    · have hnn : 0 ≤ 1 + |s| := by positivity
      simpa [f, hxH] using hnn
  have hfR_int : Integrable (f * R) Q := by
    refine (hR.integrable.const_mul (1 + |s|)).mono'
      (hf_meas.mul hR.measurable).aestronglyMeasurable ?_
    filter_upwards [hbound, hR.ae_nonneg] with x hfx hxR
    rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg hxR]
    exact mul_le_mul_of_nonneg_right hfx hxR
  have hpull : Q[f * R | gdSigmaAlgebra γ δ R] =ᵐ[Q] f * Q[R | gdSigmaAlgebra γ δ R] :=
    condExp_mul_of_stronglyMeasurable_left hf_sm hfR_int hR.integrable
  have hint_eq : ∫ x, (f * R) x ∂Q = ∫ x, (f * discR) x ∂Q := by
    calc
      ∫ x, (f * R) x ∂Q = ∫ x, Q[f * R | gdSigmaAlgebra γ δ R] x ∂Q := (integral_condExp hm).symm
      _ = ∫ x, (f * Q[R | gdSigmaAlgebra γ δ R]) x ∂Q := integral_congr_ae hpull
      _ = ∫ x, (f * discR) x ∂Q := by dsimp only [discR]; rw [gdDiscretize_def]
  have hlhs : ∫ x, (f * R) x ∂Q = ∫ x in H, |(discR x)⁻¹ - s| * R x ∂Q := by
    rw [← integral_indicator hH]
    congr 1
    ext x
    by_cases hxH : x ∈ H <;> simp [f, hxH]
  have hrhs : ∫ x, (f * discR) x ∂Q = ∫ x in H, |(discR x)⁻¹ - s| * discR x ∂Q := by
    rw [← integral_indicator hH]
    congr 1
    ext x
    by_cases hxH : x ∈ H <;> simp [f, hxH]
  rw [← hlhs, ← hrhs, hint_eq]

/-- Extension distance discretization bound: for `γ ∈ (0, 1)`, `δ > 0`, and any valid ratio `R` on
a probability space `(Ω, Q)`, `extDist Q R (gdDiscretize γ δ Q R) ≤ γ + δ * tvFunctional Q R`. -/
theorem extDist_gdDiscretize_le {γ δ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hδ₀ : 0 < δ)
    {Q : Measure Ω} [IsProbabilityMeasure Q] {R : Ω → ℝ} (hR : IsValidRatio Q R) :
    extDist Q R (gdDiscretize γ δ Q R) ≤ γ + δ * tvFunctional Q R := by
  let discR := gdDiscretize γ δ Q R
  have hdiscR : IsValidRatio Q discR := isValidRatio_gdDiscretize hγ₀ hγ₁ hδ₀ hR
  have hm : gdSigmaAlgebra γ δ R ≤ m₀ := gdSigmaAlgebra_le hγ₀ hγ₁ hδ₀ hR.measurable
  have hmean_eq : ∫ x, discR x ∂Q = ∫ x, R x ∂Q := by
    dsimp only [discR]; rw [gdDiscretize_def]; exact integral_condExp hm
  refine extDist_le fun μ _ S hS ↦ ?_
  have hSR : IsValidRatio (μ.prod Q) (indepProd S R) := hS.indepProd hR
  have hS_discR : IsValidRatio (μ.prod Q) (indepProd S discR) := hS.indepProd hdiscR
  have hdiff_eq : tvFunctional (μ.prod Q) (indepProd S R) -
      tvFunctional (μ.prod Q) (indepProd S discR) =
      (1 / 2 : ℝ) *
        ∫ z, (|1 - indepProd S R z| - |1 - indepProd S discR z|) ∂(μ.prod Q) := by
    rw [tvFunctional_eq_half_abs_add (μ.prod Q) hSR.integrable,
      tvFunctional_eq_half_abs_add (μ.prod Q) hS_discR.integrable]
    have hint_SR : ∫ z, indepProd S R z ∂(μ.prod Q) = ∫ z, indepProd S discR z ∂(μ.prod Q) := by
      rw [indepProd_def, indepProd_def, integral_prod_mul, integral_prod_mul, hmean_eq]
    have h1 : Integrable (fun _ : ℝ × Ω ↦ (1 : ℝ)) (μ.prod Q) := integrable_const 1
    have habs₁ : Integrable (fun z ↦ |1 - indepProd S R z|) (μ.prod Q) :=
      (h1.sub hSR.integrable).abs
    have habs₂ : Integrable (fun z ↦ |1 - indepProd S discR z|) (μ.prod Q) :=
      (h1.sub hS_discR.integrable).abs
    rw [hint_SR, integral_sub habs₁ habs₂]
    ring
  let L : Set Ω := {x | R x < 1}
  let H : Set Ω := {x | 1 ≤ R x}
  have hL : MeasurableSet L := hR.measurable measurableSet_Iio
  have hH_eq : H = Lᶜ := by
    ext x
    simp [L, H]
  let UL : Set (ℝ × Ω) := Set.univ ×ˢ L
  let UH : Set (ℝ × Ω) := Set.univ ×ˢ H
  have hUL : MeasurableSet UL := MeasurableSet.univ.prod hL
  have hUH_eq : UH = ULᶜ := by
    ext ⟨s, x⟩
    simp [UL, UH, hH_eq]
  let D : ℝ × Ω → ℝ := fun z ↦ |1 - indepProd S R z| - |1 - indepProd S discR z|
  have hD_int : Integrable D (μ.prod Q) :=
    ((integrable_const (1 : ℝ)).sub hSR.integrable).abs.sub
      ((integrable_const (1 : ℝ)).sub hS_discR.integrable).abs
  have hsplit : ∫ z, D z ∂(μ.prod Q) =
      (∫ z in UL, D z ∂(μ.prod Q)) + ∫ z in UH, D z ∂(μ.prod Q) := by
    rw [hUH_eq, integral_add_compl hUL hD_int]
  have hlow_bound : |∫ z in UL, D z ∂(μ.prod Q)| ≤ γ + δ * tvFunctional Q R := by
    have hdom_int : Integrable (fun z : ℝ × Ω ↦ S z.1 * |R z.2 - discR z.2|) (μ.prod Q) :=
      hS.integrable.mul_prod (hR.integrable.sub hdiscR.integrable).abs
    have hae_le : ∀ᵐ z ∂(μ.prod Q).restrict UL, |D z| ≤ S z.1 * |R z.2 - discR z.2| := by
      have haeS : ∀ᵐ z ∂μ.prod Q, 0 ≤ S z.1 :=
        QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hS.ae_nonneg
      filter_upwards [ae_restrict_of_ae haeS] with z hzS
      calc
        |D z| = |(|1 - S z.1 * R z.2| - |1 - S z.1 * discR z.2|)| := by
          simp only [D, indepProd_apply]
        _ ≤ |(1 - S z.1 * R z.2) - (1 - S z.1 * discR z.2)| := abs_abs_sub_abs_le_abs_sub _ _
        _ = |S z.1 * (discR z.2 - R z.2)| := by ring_nf
        _ = S z.1 * |R z.2 - discR z.2| := by
          rw [abs_mul, abs_of_nonneg hzS, abs_sub_comm]
    have hprod_eq : ∫ z in UL, S z.1 * |R z.2 - discR z.2| ∂(μ.prod Q) =
        (∫ s, S s ∂μ) * ∫ x in L, |R x - discR x| ∂Q := by
      rw [setIntegral_prod _ hdom_int.integrableOn]
      simp only [Measure.restrict_univ, integral_const_mul, integral_mul_const]
    have hstep₁ : |∫ z in UL, D z ∂(μ.prod Q)| ≤ ∫ z in UL, |D z| ∂(μ.prod Q) :=
      abs_integral_le_integral_abs
    have hstep₂ : ∫ z in UL, |D z| ∂(μ.prod Q) ≤
        ∫ z in UL, S z.1 * |R z.2 - discR z.2| ∂(μ.prod Q) :=
      integral_mono_ae hD_int.abs.integrableOn hdom_int.integrableOn hae_le
    have hlow := setIntegral_abs_sub_gdDiscretize_lt_one_le hγ₀ hγ₁ hδ₀ hR
    have hlow_nn : 0 ≤ ∫ x in L, |R x - discR x| ∂Q :=
      setIntegral_nonneg hL fun _ _ ↦ abs_nonneg _
    have hS_le : ∫ s, S s ∂μ ≤ 1 := hS.integral_le_one
    calc
      |∫ z in UL, D z ∂(μ.prod Q)|
          ≤ (∫ s, S s ∂μ) * ∫ x in L, |R x - discR x| ∂Q := by
        linarith [hstep₁, hstep₂, hprod_eq]
      _ ≤ 1 * ∫ x in L, |R x - discR x| ∂Q := mul_le_mul_of_nonneg_right hS_le hlow_nn
      _ ≤ γ + δ * tvFunctional Q R := by linarith
  have hhigh_bound : |∫ z in UH, D z ∂(μ.prod Q)| ≤ γ + δ * tvFunctional Q R := by
    let F₁ : ℝ × Ω → ℝ := fun z ↦ |(R z.2)⁻¹ - S z.1| * R z.2
    let F₂ : ℝ × Ω → ℝ := fun z ↦ |(discR z.2)⁻¹ - S z.1| * discR z.2
    let F₃ : ℝ × Ω → ℝ := fun z ↦ |(discR z.2)⁻¹ - S z.1| * R z.2
    have hF₁_ae : ∀ᵐ z ∂(μ.prod Q).restrict UH, |1 - indepProd S R z| = F₁ z := by
      rw [ae_restrict_iff' (MeasurableSet.univ.prod (by rw [hH_eq]; exact hL.compl))]
      refine ae_of_all _ fun ⟨s, x⟩ hx ↦ ?_
      have hx1 : 1 ≤ R x := hx.2
      have hxpos : 0 < R x := lt_of_lt_of_le zero_lt_one hx1
      have hxne : R x ≠ 0 := hxpos.ne'
      simp only [F₁, indepProd_apply]
      conv_rhs => rw [← abs_of_pos hxpos, ← abs_mul]
      congr 1
      field_simp [hxne]
      rw [abs_of_pos hxpos]
      ring
    have hF₂_ae : ∀ᵐ z ∂(μ.prod Q).restrict UH, |1 - indepProd S discR z| = F₂ z := by
      have hae_lt : ∀ᵐ z ∂μ.prod Q, (R z.2 < 1) ↔ (discR z.2 < 1) :=
        QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
          (ae_eq_lt_one_gdDiscretize hγ₀ hγ₁ hδ₀ hR)
      rw [ae_restrict_iff' (MeasurableSet.univ.prod (by rw [hH_eq]; exact hL.compl))]
      filter_upwards [hae_lt] with ⟨s, x⟩ hlt hx
      have hx1 : 1 ≤ R x := hx.2
      have hx_discR_1 : 1 ≤ discR x := by
        have hiff : (R x < 1) ↔ (discR x < 1) := hlt
        exact not_lt.mp (fun h ↦ (not_lt.mpr hx1) (hiff.mpr h))
      have hx_discR_pos : 0 < discR x := lt_of_lt_of_le zero_lt_one hx_discR_1
      have hx_discR_ne : discR x ≠ 0 := hx_discR_pos.ne'
      simp only [F₂, indepProd_apply]
      conv_rhs => rw [← abs_of_pos hx_discR_pos, ← abs_mul]
      congr 1
      field_simp [hx_discR_ne]
      rw [abs_of_pos hx_discR_pos]
      ring
    have hF₁_int : IntegrableOn F₁ UH (μ.prod Q) :=
      ((integrable_const (1 : ℝ)).sub hSR.integrable).abs.integrableOn.congr_fun_ae hF₁_ae
    have hF₂_int : IntegrableOn F₂ UH (μ.prod Q) :=
      ((integrable_const (1 : ℝ)).sub hS_discR.integrable).abs.integrableOn.congr_fun_ae hF₂_ae
    have hF₃_int : IntegrableOn F₃ UH (μ.prod Q) := by
      have hdom : Integrable (fun z : ℝ × Ω ↦ (1 + S z.1) * R z.2) (μ.prod Q) :=
        ((integrable_const (1 : ℝ)).add hS.integrable).mul_prod hR.integrable
      have hmeasF₃ : Measurable F₃ :=
        (continuous_abs.measurable.comp
          ((hdiscR.measurable.comp measurable_snd).inv.sub
            (hS.measurable.comp measurable_fst))).mul (hR.measurable.comp measurable_snd)
      refine hdom.integrableOn.mono' hmeasF₃.aestronglyMeasurable ?_
      have haeS : ∀ᵐ z ∂μ.prod Q, 0 ≤ S z.1 :=
        QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hS.ae_nonneg
      have hae_lt : ∀ᵐ z ∂μ.prod Q, (R z.2 < 1) ↔ (discR z.2 < 1) :=
        QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
          (ae_eq_lt_one_gdDiscretize hγ₀ hγ₁ hδ₀ hR)
      rw [ae_restrict_iff' (MeasurableSet.univ.prod (by rw [hH_eq]; exact hL.compl))]
      filter_upwards [haeS, hae_lt] with ⟨s, x⟩ hs hlt hx
      have hx1 : 1 ≤ R x := hx.2
      have hx_discR_1 : 1 ≤ discR x := by
        have hiff : (R x < 1) ↔ (discR x < 1) := hlt
        exact not_lt.mp (fun h ↦ (not_lt.mpr hx1) (hiff.mpr h))
      have hinv_le : (discR x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx_discR_1
      have hinv_nn : 0 ≤ (discR x)⁻¹ := inv_nonneg.mpr (zero_le_one.trans hx_discR_1)
      have habs_bd : |(discR x)⁻¹ - S s| ≤ 1 + S s := by
        calc
          |(discR x)⁻¹ - S s| ≤ |(discR x)⁻¹| + |S s| := abs_sub _ _
          _ = (discR x)⁻¹ + S s := by rw [abs_of_nonneg hinv_nn, abs_of_nonneg hs]
          _ ≤ 1 + S s := by linarith
      dsimp only [F₃]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (zero_le_one.trans hx1))]
      exact mul_le_mul_of_nonneg_right habs_bd (zero_le_one.trans hx1)
    have hF₂_eq_F₃ : ∫ z in UH, F₂ z ∂(μ.prod Q) = ∫ z in UH, F₃ z ∂(μ.prod Q) := by
      rw [setIntegral_prod _ hF₂_int, setIntegral_prod _ hF₃_int]
      simp only [Measure.restrict_univ]
      refine integral_congr_ae (ae_of_all μ fun s ↦ ?_)
      exact (setIntegral_abs_inv_gdDiscretize_mul_eq hγ₀ hγ₁ hδ₀ hR (S s)).symm
    have hD_UH_eq : ∫ z in UH, D z ∂(μ.prod Q) = ∫ z in UH, (F₁ z - F₃ z) ∂(μ.prod Q) := by
      have hD_ae : ∀ᵐ z ∂(μ.prod Q).restrict UH, D z = F₁ z - F₂ z := by
        filter_upwards [hF₁_ae, hF₂_ae] with z hz₁ hz₂
        dsimp only [D]
        rw [hz₁, hz₂]
      rw [integral_congr_ae hD_ae, integral_sub hF₁_int hF₂_int, hF₂_eq_F₃,
        ← integral_sub hF₁_int hF₃_int]
    have hdiff_bound : ∀ᵐ z ∂(μ.prod Q).restrict UH,
        |F₁ z - F₃ z| ≤ |(R z.2)⁻¹ - (discR z.2)⁻¹| * R z.2 := by
      rw [ae_restrict_iff' (MeasurableSet.univ.prod (by rw [hH_eq]; exact hL.compl))]
      refine ae_of_all _ fun ⟨s, x⟩ hx ↦ ?_
      have hx_nn : 0 ≤ R x := zero_le_one.trans hx.2
      dsimp only [F₁, F₃]
      rw [← sub_mul, abs_mul, abs_of_nonneg hx_nn]
      refine mul_le_mul_of_nonneg_right ?_ hx_nn
      calc
        |(|(R x)⁻¹ - S s| - |(discR x)⁻¹ - S s|)|
            ≤ |((R x)⁻¹ - S s) - ((discR x)⁻¹ - S s)| := abs_abs_sub_abs_le_abs_sub _ _
        _ = |(R x)⁻¹ - (discR x)⁻¹| := by ring_nf
    have hrhs_int : IntegrableOn (fun z : ℝ × Ω ↦ |(R z.2)⁻¹ - (discR z.2)⁻¹| * R z.2)
        UH (μ.prod Q) := by
      have hdom : Integrable (fun z : ℝ × Ω ↦ 2 * R z.2) (μ.prod Q) :=
        (hR.integrable.const_mul 2).comp_snd μ
      have hfun_m : Measurable (fun z : ℝ × Ω ↦ |(R z.2)⁻¹ - (discR z.2)⁻¹| * R z.2) :=
        ((continuous_abs.measurable.comp
          (hR.measurable.inv.sub hdiscR.measurable.inv)).mul hR.measurable).comp measurable_snd
      refine hdom.integrableOn.mono' hfun_m.aestronglyMeasurable ?_
      have hae_lt : ∀ᵐ z ∂μ.prod Q, (R z.2 < 1) ↔ (discR z.2 < 1) :=
        QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
          (ae_eq_lt_one_gdDiscretize hγ₀ hγ₁ hδ₀ hR)
      rw [ae_restrict_iff' (MeasurableSet.univ.prod (by rw [hH_eq]; exact hL.compl))]
      filter_upwards [hae_lt] with ⟨s, x⟩ hlt hx
      have hx1 : 1 ≤ R x := hx.2
      have hx_discR_1 : 1 ≤ discR x := by
        have hiff : (R x < 1) ↔ (discR x < 1) := hlt
        exact not_lt.mp (fun h ↦ (not_lt.mpr hx1) (hiff.mpr h))
      have hinv₁ : (R x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx1
      have hinv₂ : (discR x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx_discR_1
      have hinv₁_nn : 0 ≤ (R x)⁻¹ := inv_nonneg.mpr (zero_le_one.trans hx1)
      have hinv₂_nn : 0 ≤ (discR x)⁻¹ := inv_nonneg.mpr (zero_le_one.trans hx_discR_1)
      have habs_le2 : |(R x)⁻¹ - (discR x)⁻¹| ≤ 2 := by
        rw [abs_le]
        exact ⟨by linarith, by linarith⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (zero_le_one.trans hx1))]
      nlinarith
    have hrhs_eval : ∫ z in UH, |(R z.2)⁻¹ - (discR z.2)⁻¹| * R z.2 ∂(μ.prod Q) =
        ∫ x in H, |(R x)⁻¹ - (discR x)⁻¹| * R x ∂Q := by
      rw [setIntegral_prod _ hrhs_int]
      simp [Measure.restrict_univ]
    calc
      |∫ z in UH, D z ∂(μ.prod Q)|
          = |∫ z in UH, (F₁ z - F₃ z) ∂(μ.prod Q)| := by rw [hD_UH_eq]
      _ ≤ ∫ z in UH, |F₁ z - F₃ z| ∂(μ.prod Q) := abs_integral_le_integral_abs
      _ ≤ ∫ z in UH, |(R z.2)⁻¹ - (discR z.2)⁻¹| * R z.2 ∂(μ.prod Q) :=
        integral_mono_ae (hF₁_int.sub hF₃_int).abs hrhs_int hdiff_bound
      _ = ∫ x in H, |(R x)⁻¹ - (discR x)⁻¹| * R x ∂Q := hrhs_eval
      _ ≤ γ + δ * tvFunctional Q R :=
        setIntegral_abs_inv_sub_gdDiscretize_ge_one_le hγ₀ hγ₁ hδ₀ hR
  rw [hdiff_eq, hsplit, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have htri := abs_add_le (∫ z in UL, D z ∂(μ.prod Q)) (∫ z in UH, D z ∂(μ.prod Q))
  linarith

end ExtensionDistance

/-- Telescoping product-discretization bound: for `n` valid ratios `R i` on probability spaces
`(Ωf i, Q i)` and their `(γ, δ)`-discretizations `gdDiscretize γ δ (Q i) (R i)`,
`|TV(∏_i R_i) - TV(∏_i R̃_i)| ≤ n * δ * κ + n * γ`, where `κ = ⨆ i, TV(R_i)` (with `0` for
`n = 0`). -/
theorem abs_tvFunctional_nFoldIndepProd_gdDiscretize_le {γ δ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hδ₀ : 0 < δ)
    {n : ℕ} {Ωf : Fin n → Type*} [∀ i, MeasurableSpace (Ωf i)]
    {Q : ∀ i, Measure (Ωf i)} [∀ i, IsProbabilityMeasure (Q i)]
    {R : ∀ i, Ωf i → ℝ} (hR : ∀ i, IsValidRatio (Q i) (R i)) :
    |tvFunctional (Measure.pi Q) (nFoldIndepProd R) -
      tvFunctional (Measure.pi Q) (nFoldIndepProd (fun i ↦ gdDiscretize γ δ (Q i) (R i)))| ≤
      (n : ℝ) * δ * (⨆ i : Fin n, tvFunctional (Q i) (R i)) + (n : ℝ) * γ := by
  let discR : ∀ i, Ωf i → ℝ := fun i ↦ gdDiscretize γ δ (Q i) (R i)
  have hdiscR : ∀ i, IsValidRatio (Q i) (discR i) := fun i ↦
    isValidRatio_gdDiscretize hγ₀ hγ₁ hδ₀ (hR i)
  let hyb : ℕ → ∀ i : Fin n, Ωf i → ℝ := fun k i ↦ if i.1 < k then discR i else R i
  have hhyb_valid : ∀ k i, IsValidRatio (Q i) (hyb k i) := fun k i ↦ by
    dsimp only [hyb]
    split_ifs
    · exact hdiscR i
    · exact hR i
  have hhyb_zero : hyb 0 = R := by
    ext i x
    simp [hyb]
  have hhyb_n : hyb n = discR := by
    ext i x
    simp [hyb, i.2]
  have hstep : ∀ k : Fin n,
      |tvFunctional (Measure.pi Q) (nFoldIndepProd (hyb k.1)) -
        tvFunctional (Measure.pi Q) (nFoldIndepProd (hyb (k.1 + 1)))| ≤
        extDist (Q k) (R k) (discR k) := by
    intro k
    cases n with
    | zero => exact Fin.elim0 k
    | succ m =>
        let e := MeasurableEquiv.piFinSuccAbove Ωf k
        let Q_rest : ∀ j : Fin m, Measure (Ωf (k.succAbove j)) := fun j ↦ Q (k.succAbove j)
        let S_rest : (∀ j : Fin m, Ωf (k.succAbove j)) → ℝ :=
          nFoldIndepProd (fun j ↦ hyb k.1 (k.succAbove j))
        have hS_valid : IsValidRatio (Measure.pi Q_rest) S_rest :=
          IsValidRatio.nFoldIndepProd (fun j ↦ hhyb_valid k.1 (k.succAbove j))
        have hmp : (Measure.pi Q).map e = (Q k).prod (Measure.pi Q_rest) :=
          (measurePreserving_piFinSuccAbove Q k).map_eq
        have hpull : ∀ (f : ∀ i : Fin (m + 1), Ωf i → ℝ),
            (∀ i, Measurable (f i)) →
            (∀ j : Fin m, f (k.succAbove j) = hyb k.1 (k.succAbove j)) →
            tvFunctional (Measure.pi Q) (nFoldIndepProd f) =
              tvFunctional ((Q k).prod (Measure.pi Q_rest)) (indepProd (f k) S_rest) := by
          intro f hf hrest
          refine tvFunctional_eq_of_map_eq (measurable_nFoldIndepProd hf)
            (measurable_indepProd (hf k) hS_valid.measurable) ?_
          rw [← hmp, Measure.map_map (measurable_indepProd (hf k) hS_valid.measurable) e.measurable]
          congr 1
          ext x
          simp only [Function.comp_apply, indepProd_apply, S_rest, nFoldIndepProd_apply]
          rw [Fin.prod_univ_succAbove _ k]
          congr 1
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [hrest j]
          rfl
        have hrest₁ : ∀ j : Fin m, hyb k.1 (k.succAbove j) = hyb k.1 (k.succAbove j) :=
          fun _ ↦ rfl
        have hrest₂ : ∀ j : Fin m, hyb (k.1 + 1) (k.succAbove j) = hyb k.1 (k.succAbove j) := by
          intro j
          have hne : (k.succAbove j).1 ≠ k.1 := fun h ↦ Fin.succAbove_ne k j (Fin.ext h)
          dsimp only [hyb]
          have hiff : (k.succAbove j).1 < k.1 + 1 ↔ (k.succAbove j).1 < k.1 := by omega
          simp only [hiff]
        have hhyb_k : hyb k.1 k = R k := by simp [hyb]
        have hhyb_k1 : hyb (k.1 + 1) k = discR k := by simp [hyb]
        rw [hpull (hyb k.1) (fun i ↦ (hhyb_valid k.1 i).measurable) hrest₁,
          hpull (hyb (k.1 + 1)) (fun i ↦ (hhyb_valid (k.1 + 1) i).measurable) hrest₂,
          hhyb_k, hhyb_k1]
        exact abs_tvFunctional_indepProd_right_sub_le_extDist (hR k) (hdiscR k)
          (Measure.pi Q_rest) hS_valid
  have htele : tvFunctional (Measure.pi Q) (nFoldIndepProd R) -
      tvFunctional (Measure.pi Q) (nFoldIndepProd discR) =
      ∑ k : Fin n,
        (tvFunctional (Measure.pi Q) (nFoldIndepProd (hyb k.1)) -
          tvFunctional (Measure.pi Q) (nFoldIndepProd (hyb (k.1 + 1)))) := by
    have hsum : ∀ m : ℕ,
        ∑ k ∈ Finset.range m,
          (tvFunctional (Measure.pi Q) (nFoldIndepProd (hyb k)) -
            tvFunctional (Measure.pi Q) (nFoldIndepProd (hyb (k + 1)))) =
          tvFunctional (Measure.pi Q) (nFoldIndepProd (hyb 0)) -
            tvFunctional (Measure.pi Q) (nFoldIndepProd (hyb m)) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
          rw [Finset.sum_range_succ, ih]
          ring
    rw [← hhyb_zero, ← hhyb_n, ← hsum n]
    exact (Fin.sum_univ_eq_sum_range (fun k ↦
      tvFunctional (Measure.pi Q) (nFoldIndepProd (hyb k)) -
        tvFunctional (Measure.pi Q) (nFoldIndepProd (hyb (k + 1)))) n).symm
  have hbdd : BddAbove (Set.range fun i : Fin n ↦ tvFunctional (Q i) (R i)) :=
    (Set.finite_range _).bddAbove
  calc
    |tvFunctional (Measure.pi Q) (nFoldIndepProd R) -
        tvFunctional (Measure.pi Q) (nFoldIndepProd discR)|
        = |∑ k : Fin n,
            (tvFunctional (Measure.pi Q) (nFoldIndepProd (hyb k.1)) -
              tvFunctional (Measure.pi Q) (nFoldIndepProd (hyb (k.1 + 1))))| := by
      rw [htele]
    _ ≤ ∑ k : Fin n,
          |tvFunctional (Measure.pi Q) (nFoldIndepProd (hyb k.1)) -
            tvFunctional (Measure.pi Q) (nFoldIndepProd (hyb (k.1 + 1)))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin n, extDist (Q k) (R k) (discR k) :=
      Finset.sum_le_sum fun k _ ↦ hstep k
    _ ≤ ∑ k : Fin n, (γ + δ * tvFunctional (Q k) (R k)) :=
      Finset.sum_le_sum fun k _ ↦ extDist_gdDiscretize_le hγ₀ hγ₁ hδ₀ (hR k)
    _ ≤ ∑ _k : Fin n, (γ + δ * (⨆ i : Fin n, tvFunctional (Q i) (R i))) :=
      Finset.sum_le_sum fun k _ ↦ by
        have hle : tvFunctional (Q k) (R k) ≤ ⨆ i : Fin n, tvFunctional (Q i) (R i) :=
          le_ciSup hbdd k
        nlinarith
    _ = (n : ℝ) * δ * (⨆ i : Fin n, tvFunctional (Q i) (R i)) + (n : ℝ) * γ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

end Papers.arxiv_2503_11099
