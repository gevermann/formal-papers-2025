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

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2503_11099.Preliminaries

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Radon–Nikodym Ratios and the Total Variation Functional

General Radon–Nikodym ratio calculus, valid ratios, binary and finite independent products, the
total variation functional, and its monotonicity properties under `[0, 1]`-scaling, conditional
expectation, and independent products from `arXiv:2503.11099v1` (*Approximating the Total
Variation Distance between Gaussians* by Arnab Bhattacharyya, Weiming Feng, and Piyush Srivastava).

## Main declarations

* `indepProd`, `nFoldIndepProd`: binary and finite-product independent ratios.
* `ratio`, `IsValidRatio`, `ValidRatio`: real-valued Radon–Nikodym ratio `(P.rnDeriv Q x).toReal`,
  valid ratios on probability spaces, and bundled valid ratios.
* `rnDeriv_prod_ae`, `ratio_prod_ae`, `ratio_pi_ae`: product Radon–Nikodym identities for binary
  and finite product probability measures.
* `tvFunctional`, `tvFunctional_eq_posPart_sub_add`, `tvFunctional_eq_half_abs_add`,
  `probTVDist_eq_tvFunctional_ratio`, `tvFunctional_eq_of_map_eq`: the TV functional `E[(1 - R)_+]`,
  its equivalent algebraic representations, connection to `probTVDist`, and pushforward-law
  invariance.
* `tvFunctional_le_const_mul`, `IsValidRatio.condExp`, `tvFunctional_condExp_le`,
  `ae_eq_lt_one_condExp`, `tvFunctional_condExp_eq`, `tvFunctional_le_indepProd`,
  `tvFunctional_le_indepProd_left`: monotonicity properties of the TV functional under
  `[0, 1]`-scaling, conditional expectation, and independent products.

## Source correspondence

* `arXiv:2503.11099v1` (`ms.tex`), Section 3 (`sec:tv-dist-estim`, lines 489–583) and Section 7
  (`sec:proofs-omitted-from`, lines 1820–1860):
  * `def:radon-niko` & `rem:ratio-remark` (lines 489–515): `ratio`,
    `measureReal_eq_singularPart_add_setIntegral_ratio`, `integral_ratio_le_one`,
    `integral_ratio_eq_one_iff`.
  * `def:indep` (lines 517–527): `IsValidRatio`, `ValidRatio`, `indepProd`, `nFoldIndepProd`,
    `IsValidRatio.indepProd`, `indepProd_assoc`, `map_indepProd_prodComm`.
  * `fct-product` (lines 531–544): `rnDeriv_prod_ae`, `ratio_prod_ae`, `ratio_pi_ae`.
  * `def-tv-functional` (lines 549–565): `tvFunctional`, `tvFunctional_eq_posPart_sub_add`,
    `tvFunctional_eq_half_abs_add`, `probTVDist_eq_tvFunctional_ratio`, `tvFunctional_eq_of_map_eq`.
  * `lem:tv-mon` (lines 567–583; proof lines 1822–1860): `tvFunctional_le_const_mul`,
    `IsValidRatio.condExp`, `tvFunctional_condExp_le`, `ae_eq_lt_one_condExp`,
    `tvFunctional_condExp_eq`, `tvFunctional_le_indepProd`, `tvFunctional_le_indepProd_left`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ENNReal NNReal MeasureTheory
open MeasureTheory ProbabilityTheory Real Set Filter

namespace Papers.arxiv_2503_11099

/-! ### 1. Radon–Nikodym Ratio, Valid Ratios, and Independent Products -/

section PureProducts

variable {Ω₁ Ω₂ Ω₃ : Type*}

/-- Independent product `(R₁ ∘_ind R₂)(ω₁, ω₂) = R₁(ω₁) * R₂(ω₂)` of two real random variables. -/
def indepProd (R₁ : Ω₁ → ℝ) (R₂ : Ω₂ → ℝ) (p : Ω₁ × Ω₂) : ℝ :=
  R₁ p.1 * R₂ p.2

lemma indepProd_def (R₁ : Ω₁ → ℝ) (R₂ : Ω₂ → ℝ) :
    indepProd R₁ R₂ = fun p ↦ R₁ p.1 * R₂ p.2 := by
  rfl

@[simp]
lemma indepProd_apply (R₁ : Ω₁ → ℝ) (R₂ : Ω₂ → ℝ) (p : Ω₁ × Ω₂) :
    indepProd R₁ R₂ p = R₁ p.1 * R₂ p.2 := by
  rfl

/-- Associativity of `indepProd`. -/
theorem indepProd_assoc (R₁ : Ω₁ → ℝ) (R₂ : Ω₂ → ℝ) (R₃ : Ω₃ → ℝ)
    (a : Ω₁) (b : Ω₂) (c : Ω₃) :
    indepProd (indepProd R₁ R₂) R₃ ((a, b), c) =
      indepProd R₁ (indepProd R₂ R₃) (a, (b, c)) :=
  mul_assoc (R₁ a) (R₂ b) (R₃ c)

/-- Finite independent product `(∏ i, R i (x i))` of ratios on a finite product space. -/
def nFoldIndepProd {ι : Type*} [Fintype ι] {Ωf : ι → Type*}
    (R : ∀ i, Ωf i → ℝ) (x : ∀ i, Ωf i) : ℝ :=
  ∏ i, R i (x i)

lemma nFoldIndepProd_def {ι : Type*} [Fintype ι] {Ωf : ι → Type*}
    (R : ∀ i, Ωf i → ℝ) :
    nFoldIndepProd R = fun x ↦ ∏ i, R i (x i) := by
  rfl

@[simp]
lemma nFoldIndepProd_apply {ι : Type*} [Fintype ι] {Ωf : ι → Type*}
    (R : ∀ i, Ωf i → ℝ) (x : ∀ i, Ωf i) :
    nFoldIndepProd R x = ∏ i, R i (x i) := by
  rfl

end PureProducts

section RatioAndValidRatio

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Real-valued Radon–Nikodym ratio `x ↦ (P.rnDeriv Q x).toReal` of the `Q`-absolutely continuous
part of `P` with respect to `Q`. -/
def ratio (P Q : Measure Ω) (x : Ω) : ℝ :=
  (P.rnDeriv Q x).toReal

lemma ratio_def (P Q : Measure Ω) :
    ratio P Q = fun x ↦ (P.rnDeriv Q x).toReal := by
  rfl

lemma ratio_apply (P Q : Measure Ω) (x : Ω) :
    ratio P Q x = (P.rnDeriv Q x).toReal := by
  rfl

@[simp]
lemma ratio_nonneg (P Q : Measure Ω) (x : Ω) : 0 ≤ ratio P Q x :=
  ENNReal.toReal_nonneg

/-- The Radon–Nikodym ratio `ratio P Q` is measurable. -/
theorem measurable_ratio (P Q : Measure Ω) : Measurable (ratio P Q) :=
  (Measure.measurable_rnDeriv P Q).ennreal_toReal

/-- For any finite measure `P`, `ratio P Q` is `Q`-integrable. -/
theorem integrable_ratio (P Q : Measure Ω) [IsFiniteMeasure P] :
    Integrable (ratio P Q) Q :=
  integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv P Q).aemeasurable
    (Measure.lintegral_rnDeriv_lt_top P Q).ne

/-- Lebesgue decomposition of real event probabilities into singular mass and `Q`-integral of
`ratio P Q`. -/
theorem measureReal_eq_singularPart_add_setIntegral_ratio (P Q : Measure Ω)
    [IsFiniteMeasure P] [SigmaFinite Q] {A : Set Ω} (hA : MeasurableSet A) :
    P.real A = (P.singularPart Q).real A + ∫ x in A, ratio P Q x ∂Q := by
  have hdecomp : Q.withDensity (P.rnDeriv Q) + P.singularPart Q = P :=
    Measure.rnDeriv_add_singularPart P Q
  have hmeas : P A = Q.withDensity (P.rnDeriv Q) A + P.singularPart Q A := by
    simpa only [FunLike.coe_add, Pi.add_apply] using
      congrArg (fun m : Measure Ω ↦ m A) hdecomp.symm
  have hfin_wd : Q.withDensity (P.rnDeriv Q) A ≠ ∞ := by
    have hle : Q.withDensity (P.rnDeriv Q) A ≤ P A := by
      rw [hmeas]
      exact le_self_add
    exact ne_top_of_le_ne_top (measure_ne_top P A) hle
  have hfin_sp : P.singularPart Q A ≠ ∞ :=
    ne_top_of_le_ne_top (measure_ne_top P A) (Measure.singularPart_le P Q A)
  have hwd : (Q.withDensity (P.rnDeriv Q)).real A = ∫ x in A, ratio P Q x ∂Q := by
    simpa only [ratio_def] using (Measure.setIntegral_toReal_rnDeriv_eq_withDensity' hA).symm
  rw [Measure.real, hmeas, ENNReal.toReal_add hfin_wd hfin_sp, ← Measure.real, ← Measure.real, hwd,
    add_comm]

/-- For probability measures `P` and `Q`, the `Q`-expectation of `ratio P Q` is at most `1`. -/
theorem integral_ratio_le_one (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    ∫ x, ratio P Q x ∂Q ≤ 1 := by
  have h := Measure.integral_toReal_rnDeriv' (μ := P) (ν := Q)
  simp only [probReal_univ] at h
  have hsp : 0 ≤ (P.singularPart Q).real Set.univ := measureReal_nonneg
  change ∫ x, (P.rnDeriv Q x).toReal ∂Q ≤ 1
  linarith

/-- For probability measures `P` and `Q`, `∫ x, ratio P Q x ∂Q = 1` holds if and only if `P ≪ Q`. -/
theorem integral_ratio_eq_one_iff (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    ∫ x, ratio P Q x ∂Q = 1 ↔ P ≪ Q := by
  have h := Measure.integral_toReal_rnDeriv' (μ := P) (ν := Q)
  simp only [probReal_univ] at h
  change ∫ x, (P.rnDeriv Q x).toReal ∂Q = 1 ↔ P ≪ Q
  rw [h]
  have hfin : P.singularPart Q Set.univ ≠ ∞ :=
    ne_top_of_le_ne_top (measure_ne_top P Set.univ) (Measure.singularPart_le P Q Set.univ)
  constructor
  · intro heq
    have hsp_real : (P.singularPart Q).real Set.univ = 0 := by linarith
    have hsp_univ : P.singularPart Q Set.univ = 0 :=
      (ENNReal.toReal_eq_zero_iff _).mp hsp_real |>.resolve_right hfin
    have hsp_zero : P.singularPart Q = 0 := Measure.measure_univ_eq_zero.mp hsp_univ
    exact (Measure.singularPart_eq_zero P Q).mp hsp_zero
  · intro hac
    have hsp_zero : P.singularPart Q = 0 := Measure.singularPart_eq_zero_of_ac hac
    simp [hsp_zero]

/-- A measurable, `Q`-almost everywhere nonnegative, `Q`-integrable random variable with
expectation at most `1` under `Q`. -/
def IsValidRatio (Q : Measure Ω) (R : Ω → ℝ) : Prop :=
  Measurable R ∧ (∀ᵐ x ∂Q, 0 ≤ R x) ∧ Integrable R Q ∧ ∫ x, R x ∂Q ≤ 1

lemma isValidRatio_def (Q : Measure Ω) (R : Ω → ℝ) :
    IsValidRatio Q R =
      (Measurable R ∧ (∀ᵐ x ∂Q, 0 ≤ R x) ∧ Integrable R Q ∧ ∫ x, R x ∂Q ≤ 1) := by
  rfl

@[simp]
lemma isValidRatio_iff {Q : Measure Ω} {R : Ω → ℝ} :
    IsValidRatio Q R ↔ Measurable R ∧ (∀ᵐ x ∂Q, 0 ≤ R x) ∧ Integrable R Q ∧ ∫ x, R x ∂Q ≤ 1 :=
  Iff.rfl

protected lemma IsValidRatio.measurable {Q : Measure Ω} {R : Ω → ℝ}
    (hR : IsValidRatio Q R) : Measurable R := hR.1

protected lemma IsValidRatio.ae_nonneg {Q : Measure Ω} {R : Ω → ℝ}
    (hR : IsValidRatio Q R) : ∀ᵐ x ∂Q, 0 ≤ R x := hR.2.1

protected lemma IsValidRatio.integrable {Q : Measure Ω} {R : Ω → ℝ}
    (hR : IsValidRatio Q R) : Integrable R Q := hR.2.2.1

protected lemma IsValidRatio.integral_le_one {Q : Measure Ω} {R : Ω → ℝ}
    (hR : IsValidRatio Q R) : ∫ x, R x ∂Q ≤ 1 := hR.2.2.2

protected lemma IsValidRatio.integral_nonneg {Q : Measure Ω} {R : Ω → ℝ}
    (hR : IsValidRatio Q R) : 0 ≤ ∫ x, R x ∂Q :=
  MeasureTheory.integral_nonneg_of_ae hR.ae_nonneg

/-- Constructs `IsValidRatio Q R` from pointwise nonnegativity `∀ x, 0 ≤ R x`. -/
theorem IsValidRatio.of_nonneg {Q : Measure Ω} {R : Ω → ℝ}
    (hmeas : Measurable R) (hnn : ∀ x, 0 ≤ R x) (hint : Integrable R Q)
    (hle : ∫ x, R x ∂Q ≤ 1) : IsValidRatio Q R :=
  ⟨hmeas, ae_of_all Q hnn, hint, hle⟩

/-- The constant-`1` function is a valid ratio on any probability space. -/
theorem isValidRatio_const_one (Q : Measure Ω) [IsProbabilityMeasure Q] :
    IsValidRatio Q (fun _ ↦ (1 : ℝ)) :=
  IsValidRatio.of_nonneg measurable_const (fun _ ↦ zero_le_one) (integrable_const 1)
    (by simp)

/-- For probability measures `P` and `Q`, `ratio P Q` is a valid ratio on `Q`. -/
theorem isValidRatio_ratio (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    IsValidRatio Q (ratio P Q) :=
  IsValidRatio.of_nonneg (measurable_ratio P Q) (ratio_nonneg P Q)
    (integrable_ratio P Q) (integral_ratio_le_one P Q)

end RatioAndValidRatio

/-- Bundled valid ratio on a measurable space `(Ω, Q)`. -/
@[ext]
structure ValidRatio (Ω : Type*) [MeasurableSpace Ω] (Q : Measure Ω) where
  /-- Underlying measurable real-valued function of the valid ratio. -/
  toFun : Ω → ℝ
  /-- Proof that `toFun` satisfies the valid-ratio conditions under `Q`. -/
  isValidRatio : IsValidRatio Q toFun

section RatioAndValidRatio

variable {Ω Ω₁ Ω₂ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]

/-- Function coercion evaluating a bundled `ValidRatio` on points of `Ω`. -/
instance instCoeFunValidRatio {Q : Measure Ω} : CoeFun (ValidRatio Ω Q) (fun _ ↦ Ω → ℝ) where
  coe := ValidRatio.toFun

/-- Canonical bundled `ValidRatio` attached to a pair of probability measures `P, Q`. -/
def ValidRatio.ofRatio (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] : ValidRatio Ω Q :=
  ⟨ratio P Q, isValidRatio_ratio P Q⟩

@[simp]
lemma ValidRatio.coe_ofRatio (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    (ValidRatio.ofRatio P Q : Ω → ℝ) = ratio P Q := by
  rfl

/-- Measurability of `indepProd R₁ R₂` from measurability of its factors. -/
theorem measurable_indepProd {R₁ : Ω₁ → ℝ} {R₂ : Ω₂ → ℝ}
    (h₁ : Measurable R₁) (h₂ : Measurable R₂) :
    Measurable (indepProd R₁ R₂) :=
  (h₁.comp measurable_fst).mul (h₂.comp measurable_snd)

/-- The independent product of two valid ratios on probability spaces is a valid ratio on the
product space. -/
theorem IsValidRatio.indepProd {Q₁ : Measure Ω₁} {Q₂ : Measure Ω₂}
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂]
    {R₁ : Ω₁ → ℝ} {R₂ : Ω₂ → ℝ}
    (h₁ : IsValidRatio Q₁ R₁) (h₂ : IsValidRatio Q₂ R₂) :
    IsValidRatio (Q₁.prod Q₂) (Papers.arxiv_2503_11099.indepProd R₁ R₂) := by
  refine ⟨measurable_indepProd h₁.measurable h₂.measurable, ?_,
    h₁.integrable.mul_prod h₂.integrable, ?_⟩
  · have hae₁ : ∀ᵐ p ∂Q₁.prod Q₂, 0 ≤ R₁ p.1 :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst h₁.ae_nonneg
    have hae₂ : ∀ᵐ p ∂Q₁.prod Q₂, 0 ≤ R₂ p.2 :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd h₂.ae_nonneg
    filter_upwards [hae₁, hae₂] with p hp₁ hp₂ using mul_nonneg hp₁ hp₂
  · rw [indepProd_def, integral_prod_mul]
    nlinarith [h₁.integral_nonneg, h₁.integral_le_one, h₂.integral_nonneg, h₂.integral_le_one]

/-- Commutativity in law of `indepProd`: `(Q₁.prod Q₂).map (indepProd R₁ R₂)` equals
`(Q₂.prod Q₁).map (indepProd R₂ R₁)` via `MeasurableEquiv.prodComm`. -/
theorem map_indepProd_prodComm {Q₁ : Measure Ω₁} {Q₂ : Measure Ω₂}
    [SFinite Q₁] [SFinite Q₂] {R₁ : Ω₁ → ℝ} {R₂ : Ω₂ → ℝ}
    (h₁ : Measurable R₁) (h₂ : Measurable R₂) :
    ((Q₁.prod Q₂).map (MeasurableEquiv.prodComm : Ω₁ × Ω₂ ≃ᵐ Ω₂ × Ω₁)).map (indepProd R₂ R₁) =
      (Q₁.prod Q₂).map (indepProd R₁ R₂) ∧
    (Q₁.prod Q₂).map (indepProd R₁ R₂) = (Q₂.prod Q₁).map (indepProd R₂ R₁) := by
  have hcomm_eq : (Q₁.prod Q₂).map (MeasurableEquiv.prodComm : Ω₁ × Ω₂ ≃ᵐ Ω₂ × Ω₁) =
      Q₂.prod Q₁ := by
    change (Q₁.prod Q₂).map Prod.swap = Q₂.prod Q₁
    exact Measure.prod_swap
  have hcomp : (indepProd R₂ R₁) ∘ (MeasurableEquiv.prodComm : Ω₁ × Ω₂ ≃ᵐ Ω₂ × Ω₁) =
      indepProd R₁ R₂ := by
    ext ⟨a, b⟩
    exact mul_comm (R₂ b) (R₁ a)
  have hmap₁ :
      ((Q₁.prod Q₂).map (MeasurableEquiv.prodComm : Ω₁ × Ω₂ ≃ᵐ Ω₂ × Ω₁)).map (indepProd R₂ R₁) =
        (Q₁.prod Q₂).map (indepProd R₁ R₂) := by
    rw [Measure.map_map (measurable_indepProd h₂ h₁) MeasurableEquiv.prodComm.measurable, hcomp]
  exact ⟨hmap₁, by rw [← hmap₁, hcomm_eq]⟩

/-- Measurability of `nFoldIndepProd R` when each factor `R i` is measurable. -/
theorem measurable_nFoldIndepProd {ι : Type*} [Fintype ι] {Ωf : ι → Type*}
    [∀ i, MeasurableSpace (Ωf i)] {R : ∀ i, Ωf i → ℝ} (hR : ∀ i, Measurable (R i)) :
    Measurable (nFoldIndepProd R) :=
  Finset.measurable_prod Finset.univ fun i _ ↦ (hR i).comp (measurable_pi_apply i)

/-- The `n`-fold independent product of valid ratios is a valid ratio on `Measure.pi Q`. -/
theorem IsValidRatio.nFoldIndepProd {ι : Type*} [Fintype ι] {Ωf : ι → Type*}
    [∀ i, MeasurableSpace (Ωf i)] {Q : ∀ i, Measure (Ωf i)}
    [∀ i, IsProbabilityMeasure (Q i)] {R : ∀ i, Ωf i → ℝ}
    (hR : ∀ i, IsValidRatio (Q i) (R i)) :
    IsValidRatio (Measure.pi Q) (Papers.arxiv_2503_11099.nFoldIndepProd R) := by
  refine ⟨measurable_nFoldIndepProd (fun i ↦ (hR i).measurable), ?_,
    Integrable.fintype_prod_dep (fun i ↦ (hR i).integrable), ?_⟩
  · have hae : ∀ i, ∀ᵐ x ∂Measure.pi Q, 0 ≤ R i (x i) := fun i ↦
      QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_eval (μ := Q) i)
        (hR i).ae_nonneg
    rw [← ae_all_iff] at hae
    filter_upwards [hae] with x hx using Finset.prod_nonneg fun i _ ↦ hx i
  · classical
    rw [nFoldIndepProd_def, integral_fintype_prod_eq_prod]
    have hprod_le : ∀ s : Finset ι,
        (∏ i ∈ s, ∫ x, R i x ∂Q i) ∈ Set.Icc (0 : ℝ) 1 := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
          rw [Finset.prod_insert ha]
          exact ⟨mul_nonneg (hR a).integral_nonneg ih.1,
            by nlinarith [(hR a).integral_nonneg, (hR a).integral_le_one, ih.1, ih.2]⟩
    exact (hprod_le Finset.univ).2

end RatioAndValidRatio

/-! ### 2. Product Radon–Nikodym Identity -/

section ProductRadonNikodym

private lemma mutuallySingular_prod_left {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {μ₁ ν₁ : Measure Ω₁} (h : μ₁ ⟂ₘ ν₁)
    (μ₂ ν₂ : Measure Ω₂) [SFinite μ₂] [SFinite ν₂] :
    μ₁.prod μ₂ ⟂ₘ ν₁.prod ν₂ := by
  refine ⟨h.nullSet ×ˢ Set.univ, h.measurableSet_nullSet.prod MeasurableSet.univ, ?_, ?_⟩
  · rw [Measure.prod_prod, h.measure_nullSet, zero_mul]
  · have hcompl : (h.nullSet ×ˢ (Set.univ : Set Ω₂))ᶜ = h.nullSetᶜ ×ˢ Set.univ := by
      ext ⟨a, b⟩
      simp
    rw [hcompl, Measure.prod_prod, h.measure_compl_nullSet, zero_mul]

private lemma mutuallySingular_prod_right {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] (μ₁ ν₁ : Measure Ω₁) {μ₂ ν₂ : Measure Ω₂}
    [SFinite μ₂] [SFinite ν₂] (h : μ₂ ⟂ₘ ν₂) :
    μ₁.prod μ₂ ⟂ₘ ν₁.prod ν₂ := by
  refine ⟨Set.univ ×ˢ h.nullSet, MeasurableSet.univ.prod h.measurableSet_nullSet, ?_, ?_⟩
  · rw [Measure.prod_prod, h.measure_nullSet, mul_zero]
  · have hcompl : ((Set.univ : Set Ω₁) ×ˢ h.nullSet)ᶜ = Set.univ ×ˢ h.nullSetᶜ := by
      ext ⟨a, b⟩
      simp
    rw [hcompl, Measure.prod_prod, h.measure_compl_nullSet, mul_zero]

/-- Product Radon–Nikodym identity for `ℝ≥0∞`-valued `rnDeriv` on finite measures. -/
theorem rnDeriv_prod_ae {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (π₁ π₂ : Measure Ω₁) (Q P : Measure Ω₂)
    [IsFiniteMeasure π₁] [IsFiniteMeasure π₂] [IsFiniteMeasure Q] [IsFiniteMeasure P] :
    (π₂.prod P).rnDeriv (π₁.prod Q) =ᵐ[π₁.prod Q]
      fun z ↦ π₂.rnDeriv π₁ z.1 * P.rnDeriv Q z.2 := by
  set a₁ := π₁.withDensity (π₂.rnDeriv π₁)
  set s₁ := π₂.singularPart π₁
  set a₂ := Q.withDensity (P.rnDeriv Q)
  set s₂ := P.singularPart Q
  have hπ₂ : a₁ + s₁ = π₂ := Measure.rnDeriv_add_singularPart π₂ π₁
  have hP : a₂ + s₂ = P := Measure.rnDeriv_add_singularPart P Q
  have ha₁_fin : IsFiniteMeasure a₁ :=
    ⟨lt_of_le_of_lt (by rw [← hπ₂]; exact le_self_add) (measure_lt_top π₂ Set.univ)⟩
  have hs₁_fin : IsFiniteMeasure s₁ :=
    ⟨lt_of_le_of_lt (Measure.singularPart_le π₂ π₁ Set.univ) (measure_lt_top π₂ Set.univ)⟩
  have ha₂_fin : IsFiniteMeasure a₂ :=
    ⟨lt_of_le_of_lt (by rw [← hP]; exact le_self_add) (measure_lt_top P Set.univ)⟩
  have hs₂_fin : IsFiniteMeasure s₂ :=
    ⟨lt_of_le_of_lt (Measure.singularPart_le P Q Set.univ) (measure_lt_top P Set.univ)⟩
  have hexpand : π₂.prod P = a₁.prod a₂ + (a₁.prod s₂ + (s₁.prod a₂ + s₁.prod s₂)) := by
    rw [← hπ₂, ← hP, Measure.add_prod, Measure.prod_add, Measure.prod_add]
    abel
  set μ_sing := a₁.prod s₂ + (s₁.prod a₂ + s₁.prod s₂)
  have hsing : μ_sing ⟂ₘ π₁.prod Q := by
    have h₁ : a₁.prod s₂ ⟂ₘ π₁.prod Q :=
      mutuallySingular_prod_right a₁ π₁ (Measure.mutuallySingular_singularPart P Q)
    have h₂ : s₁.prod a₂ ⟂ₘ π₁.prod Q :=
      mutuallySingular_prod_left (Measure.mutuallySingular_singularPart π₂ π₁) a₂ Q
    have h₃ : s₁.prod s₂ ⟂ₘ π₁.prod Q :=
      mutuallySingular_prod_left (Measure.mutuallySingular_singularPart π₂ π₁) s₂ Q
    exact h₁.add_left (h₂.add_left h₃)
  have hac_eq : a₁.prod a₂ =
      (π₁.prod Q).withDensity (fun z ↦ π₂.rnDeriv π₁ z.1 * P.rnDeriv Q z.2) :=
    prod_withDensity (Measure.measurable_rnDeriv π₂ π₁) (Measure.measurable_rnDeriv P Q)
  have hrn_add : (a₁.prod a₂ + μ_sing).rnDeriv (π₁.prod Q) =ᵐ[π₁.prod Q]
      (a₁.prod a₂).rnDeriv (π₁.prod Q) + μ_sing.rnDeriv (π₁.prod Q) :=
    Measure.rnDeriv_add (a₁.prod a₂) μ_sing (π₁.prod Q)
  have hrn_sing : μ_sing.rnDeriv (π₁.prod Q) =ᵐ[π₁.prod Q] 0 :=
    Measure.rnDeriv_eq_zero_of_mutuallySingular hsing Measure.AbsolutelyContinuous.rfl
  have hrn_ac : (a₁.prod a₂).rnDeriv (π₁.prod Q) =ᵐ[π₁.prod Q]
      fun z ↦ π₂.rnDeriv π₁ z.1 * P.rnDeriv Q z.2 := by
    rw [hac_eq]
    exact Measure.rnDeriv_withDensity (π₁.prod Q)
      (((Measure.measurable_rnDeriv π₂ π₁).comp measurable_fst).mul
        ((Measure.measurable_rnDeriv P Q).comp measurable_snd))
  rw [hexpand]
  filter_upwards [hrn_add, hrn_ac, hrn_sing] with z hz_add hz_ac hz_sing
  simp [hz_add, hz_ac, hz_sing]

/-- Product Radon–Nikodym ratio identity: the ratio of product probability measures `π₂.prod P`
with respect to `π₁.prod Q` agrees almost everywhere with `indepProd (ratio π₂ π₁) (ratio P Q)`. -/
theorem ratio_prod_ae {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (π₁ π₂ : Measure Ω₁) (Q P : Measure Ω₂)
    [IsProbabilityMeasure π₁] [IsProbabilityMeasure π₂]
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P] :
    ratio (π₂.prod P) (π₁.prod Q) =ᵐ[π₁.prod Q]
      indepProd (ratio π₂ π₁) (ratio P Q) := by
  filter_upwards [rnDeriv_prod_ae π₁ π₂ Q P] with z hz
  simp [ratio_apply, indepProd_apply, hz, ENNReal.toReal_mul]

/-- Finite-product Radon–Nikodym ratio identity on `Measure.pi` over `Fin n`. -/
theorem ratio_pi_ae {n : ℕ} {Ω : Fin n → Type*} [∀ i, MeasurableSpace (Ω i)]
    (P Q : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (P i)]
    [∀ i, IsProbabilityMeasure (Q i)] :
    ratio (Measure.pi P) (Measure.pi Q) =ᵐ[Measure.pi Q]
      nFoldIndepProd (fun i ↦ ratio (P i) (Q i)) := by
  induction n with
  | zero =>
      have hPQ : Measure.pi P = Measure.pi Q := by
        ext s _
        by_cases hs : (default : ∀ i : Fin 0, Ω i) ∈ s
        · have hsu : s = Set.univ :=
            Set.eq_univ_of_forall fun x ↦ Subsingleton.elim default x ▸ hs
          simp [hsu]
        · have hse : s = ∅ := Set.eq_empty_of_forall_notMem fun x hx ↦
            hs (Subsingleton.elim x default ▸ hx)
          simp [hse]
      rw [hPQ]
      have hrn : (Measure.pi Q).rnDeriv (Measure.pi Q) =ᵐ[Measure.pi Q] 1 :=
        Measure.rnDeriv_self (Measure.pi Q)
      filter_upwards [hrn] with x hx
      simp [ratio_apply, nFoldIndepProd_apply, hx]
  | succ n ih =>
      let e := MeasurableEquiv.piFinSuccAbove Ω 0
      let P' : ∀ j : Fin n, Measure (Ω ((0 : Fin (n + 1)).succAbove j)) :=
        fun j ↦ P ((0 : Fin (n + 1)).succAbove j)
      let Q' : ∀ j : Fin n, Measure (Ω ((0 : Fin (n + 1)).succAbove j)) :=
        fun j ↦ Q ((0 : Fin (n + 1)).succAbove j)
      have hP_map : (Measure.pi P).map e = (P 0).prod (Measure.pi P') :=
        (measurePreserving_piFinSuccAbove P 0).map_eq
      have hQ_map : (Measure.pi Q).map e = (Q 0).prod (Measure.pi Q') :=
        (measurePreserving_piFinSuccAbove Q 0).map_eq
      have hemb := MeasurableEmbedding.rnDeriv_map e.measurableEmbedding
        (Measure.pi P) (Measure.pi Q)
      have hprod : ((P 0).prod (Measure.pi P')).rnDeriv ((Q 0).prod (Measure.pi Q'))
          =ᵐ[(Q 0).prod (Measure.pi Q')]
          fun z ↦ (P 0).rnDeriv (Q 0) z.1 * (Measure.pi P').rnDeriv (Measure.pi Q') z.2 :=
        rnDeriv_prod_ae (Q 0) (P 0) (Measure.pi Q') (Measure.pi P')
      have hqp : QuasiMeasurePreserving e (Measure.pi Q) ((Q 0).prod (Measure.pi Q')) :=
        (measurePreserving_piFinSuccAbove Q 0).quasiMeasurePreserving
      have hprod_pull := QuasiMeasurePreserving.ae_eq_comp hqp hprod
      have hqp₂ : QuasiMeasurePreserving (Prod.snd ∘ e) (Measure.pi Q) (Measure.pi Q') :=
        Measure.quasiMeasurePreserving_snd.comp hqp
      have hih_pull := QuasiMeasurePreserving.ae_eq_comp hqp₂ (ih P' Q')
      rw [hP_map, hQ_map] at hemb
      filter_upwards [hemb, hprod_pull, hih_pull] with x hx_emb hx_prod hx_ih
      dsimp only [Function.comp_apply] at hx_prod hx_ih
      have hrn_x : (Measure.pi P).rnDeriv (Measure.pi Q) x =
          (P 0).rnDeriv (Q 0) (e x).1 * (Measure.pi P').rnDeriv (Measure.pi Q') (e x).2 := by
        rw [← hx_emb, hx_prod]
      have hval : ratio (Measure.pi P) (Measure.pi Q) x =
          ratio (P 0) (Q 0) (e x).1 * ratio (Measure.pi P') (Measure.pi Q') (e x).2 := by
        rw [ratio_apply, hrn_x, ENNReal.toReal_mul, ← ratio_apply, ← ratio_apply]
      rw [hval, hx_ih, nFoldIndepProd_apply, nFoldIndepProd_apply, Fin.prod_univ_succ]
      rfl

end ProductRadonNikodym

/-! ### 3. The Total Variation Functional -/

section TVFunctional

variable {Ω Ω₁ Ω₂ Ω₃ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₁]
  [MeasurableSpace Ω₂] [MeasurableSpace Ω₃]

/-- Total variation functional `TV_Q(R) = ∫ max(1 - R(x), 0) dQ(x)` of a random variable `R` on a
measurable space `(Ω, Q)`. -/
def tvFunctional (Q : Measure Ω) (R : Ω → ℝ) : ℝ :=
  ∫ x, max (1 - R x) 0 ∂Q

lemma tvFunctional_def (Q : Measure Ω) (R : Ω → ℝ) :
    tvFunctional Q R = ∫ x, max (1 - R x) 0 ∂Q := by
  rfl

/-- Almost-everywhere congruence of `tvFunctional`. -/
theorem tvFunctional_congr_ae {Q : Measure Ω} {R₁ R₂ : Ω → ℝ} (h : R₁ =ᵐ[Q] R₂) :
    tvFunctional Q R₁ = tvFunctional Q R₂ := by
  rw [tvFunctional_def, tvFunctional_def]
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  rw [hx]

@[simp]
lemma tvFunctional_nonneg (Q : Measure Ω) (R : Ω → ℝ) : 0 ≤ tvFunctional Q R :=
  integral_nonneg fun _ ↦ le_max_right _ _

/-- For any valid ratio `R` on a probability space `(Ω, Q)`, `tvFunctional Q R ≤ 1`. -/
theorem IsValidRatio.tvFunctional_le_one {Q : Measure Ω} [IsProbabilityMeasure Q]
    {R : Ω → ℝ} (hR : IsValidRatio Q R) :
    tvFunctional Q R ≤ 1 := by
  rw [tvFunctional_def]
  have hint : Integrable (fun x ↦ max (1 - R x) 0) Q :=
    ((integrable_const (1 : ℝ)).sub hR.integrable).pos_part
  have hle : (fun x ↦ max (1 - R x) 0) ≤ᵐ[Q] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hR.ae_nonneg] with x hx
    exact max_le (by linarith) zero_le_one
  calc
    ∫ x, max (1 - R x) 0 ∂Q ≤ ∫ _, (1 : ℝ) ∂Q :=
      integral_mono_ae hint (integrable_const 1) hle
    _ = 1 := by simp

/-- Excess-part representation `TV(R) = ∫ max(R - 1, 0) dQ + 1 - ∫ R dQ` for integrable `R` on a
probability space. -/
theorem tvFunctional_eq_posPart_sub_add (Q : Measure Ω) [IsProbabilityMeasure Q]
    {R : Ω → ℝ} (hR : Integrable R Q) :
    tvFunctional Q R = (∫ x, max (R x - 1) 0 ∂Q) + 1 - ∫ x, R x ∂Q := by
  have h1 : Integrable (fun _ : Ω ↦ (1 : ℝ)) Q := integrable_const 1
  have hpos : Integrable (fun x ↦ max (R x - 1) 0) Q := (hR.sub h1).pos_part
  have hsub : Integrable (fun x ↦ 1 - R x) Q := h1.sub hR
  have hpt : ∀ x, max (1 - R x) 0 = max (R x - 1) 0 + (1 - R x) := by
    intro x
    rcases le_total (R x) 1 with hx | hx
    · rw [max_eq_left (sub_nonneg.mpr hx), max_eq_right (sub_nonpos.mpr hx)]
      ring
    · rw [max_eq_right (sub_nonpos.mpr hx), max_eq_left (sub_nonneg.mpr hx)]
      ring
  rw [tvFunctional_def]
  simp_rw [hpt]
  rw [integral_add hpos hsub, integral_sub h1 hR, integral_const, probReal_univ (μ := Q),
    smul_eq_mul, mul_one]
  ring

/-- Symmetric `L¹` representation `TV(R) = (1 / 2) * (∫ |1 - R| dQ + 1 - ∫ R dQ)` for integrable
`R` on a probability space. -/
theorem tvFunctional_eq_half_abs_add (Q : Measure Ω) [IsProbabilityMeasure Q]
    {R : Ω → ℝ} (hR : Integrable R Q) :
    tvFunctional Q R = (1 / 2 : ℝ) * ((∫ x, |1 - R x| ∂Q) + 1 - ∫ x, R x ∂Q) := by
  have h1 : Integrable (fun _ : Ω ↦ (1 : ℝ)) Q := integrable_const 1
  have hsub : Integrable (fun x ↦ 1 - R x) Q := h1.sub hR
  have habs : Integrable (fun x ↦ |1 - R x|) Q := hsub.abs
  have hpt : ∀ x, max (1 - R x) 0 = (1 / 2 : ℝ) * (|1 - R x| + (1 - R x)) := by
    intro x
    rcases le_total (R x) 1 with hx | hx
    · rw [max_eq_left (sub_nonneg.mpr hx), abs_of_nonneg (sub_nonneg.mpr hx)]
      ring
    · rw [max_eq_right (sub_nonpos.mpr hx), abs_of_nonpos (sub_nonpos.mpr hx)]
      ring
  rw [tvFunctional_def]
  simp_rw [hpt, integral_const_mul]
  congr 1
  rw [integral_add habs hsub, integral_sub h1 hR, integral_const, probReal_univ (μ := Q),
    smul_eq_mul, mul_one]
  ring

/-- For any valid ratio `R` on a probability space, `∫ max(R - 1, 0) dQ ≤ tvFunctional Q R`. -/
theorem IsValidRatio.integral_posPart_sub_le_tvFunctional {Q : Measure Ω}
    [IsProbabilityMeasure Q] {R : Ω → ℝ} (hR : IsValidRatio Q R) :
    ∫ x, max (R x - 1) 0 ∂Q ≤ tvFunctional Q R := by
  rw [tvFunctional_eq_posPart_sub_add Q hR.integrable]
  have hle := hR.integral_le_one
  linarith

/-- For probability measures `P` and `Q`, `probTVDist P Q = tvFunctional Q (ratio P Q)`. -/
theorem probTVDist_eq_tvFunctional_ratio (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    probTVDist P Q = tvFunctional Q (ratio P Q) := by
  rw [probTVDist_eq_integral_posPart_one_sub_rnDeriv P Q, tvFunctional_def]
  rfl

/-- Law invariance of `tvFunctional`: if `R₁` on `Q₁` and `R₂` on `Q₂` are measurable and induce
the same pushforward measure on `ℝ`, then `tvFunctional Q₁ R₁ = tvFunctional Q₂ R₂`. -/
theorem tvFunctional_eq_of_map_eq {Q₁ : Measure Ω₁} {Q₂ : Measure Ω₂}
    {R₁ : Ω₁ → ℝ} {R₂ : Ω₂ → ℝ} (h₁ : Measurable R₁) (h₂ : Measurable R₂)
    (hmap : Q₁.map R₁ = Q₂.map R₂) :
    tvFunctional Q₁ R₁ = tvFunctional Q₂ R₂ := by
  have hcont : AEStronglyMeasurable (fun t : ℝ ↦ max (1 - t) 0) (Q₁.map R₁) :=
    ((continuous_const.sub continuous_id).max continuous_const).measurable.aestronglyMeasurable
  have hcont₂ : AEStronglyMeasurable (fun t : ℝ ↦ max (1 - t) 0) (Q₂.map R₂) := by
    rwa [← hmap]
  rw [tvFunctional_def, tvFunctional_def,
    ← integral_map h₁.aemeasurable hcont, ← integral_map h₂.aemeasurable hcont₂, hmap]

/-- Commutativity of `tvFunctional` under `indepProd`. -/
theorem tvFunctional_indepProd_comm {Q₁ : Measure Ω₁} {Q₂ : Measure Ω₂}
    [SFinite Q₁] [SFinite Q₂] {R₁ : Ω₁ → ℝ} {R₂ : Ω₂ → ℝ}
    (h₁ : Measurable R₁) (h₂ : Measurable R₂) :
    tvFunctional (Q₁.prod Q₂) (indepProd R₁ R₂) =
      tvFunctional (Q₂.prod Q₁) (indepProd R₂ R₁) :=
  tvFunctional_eq_of_map_eq (measurable_indepProd h₁ h₂) (measurable_indepProd h₂ h₁)
    (map_indepProd_prodComm h₁ h₂).2

/-- Associativity of `tvFunctional` under `indepProd`. -/
theorem tvFunctional_indepProd_assoc {Q₁ : Measure Ω₁} {Q₂ : Measure Ω₂} {Q₃ : Measure Ω₃}
    [SFinite Q₁] [SFinite Q₂] [SFinite Q₃]
    {R₁ : Ω₁ → ℝ} {R₂ : Ω₂ → ℝ} {R₃ : Ω₃ → ℝ}
    (h₁ : Measurable R₁) (h₂ : Measurable R₂) (h₃ : Measurable R₃) :
    tvFunctional ((Q₁.prod Q₂).prod Q₃) (indepProd (indepProd R₁ R₂) R₃) =
      tvFunctional (Q₁.prod (Q₂.prod Q₃)) (indepProd R₁ (indepProd R₂ R₃)) := by
  refine tvFunctional_eq_of_map_eq
    (measurable_indepProd (measurable_indepProd h₁ h₂) h₃)
    (measurable_indepProd h₁ (measurable_indepProd h₂ h₃)) ?_
  have hassoc : ((Q₁.prod Q₂).prod Q₃).map
      (MeasurableEquiv.prodAssoc : (Ω₁ × Ω₂) × Ω₃ ≃ᵐ Ω₁ × Ω₂ × Ω₃) = Q₁.prod (Q₂.prod Q₃) :=
    Measure.prodAssoc_prod
  rw [← hassoc, Measure.map_map (measurable_indepProd h₁ (measurable_indepProd h₂ h₃))
    MeasurableEquiv.prodAssoc.measurable]
  congr 1
  ext ⟨⟨a, b⟩, c⟩
  exact indepProd_assoc R₁ R₂ R₃ a b c

/-- Total variation distance between binary product probability measures expressed via
`tvFunctional` and `indepProd`. -/
theorem probTVDist_prod_eq_tvFunctional_indepProd
    (π₂ π₁ : Measure Ω₁) (P Q : Measure Ω₂)
    [IsProbabilityMeasure π₁] [IsProbabilityMeasure π₂]
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P] :
    probTVDist (π₂.prod P) (π₁.prod Q) =
      tvFunctional (π₁.prod Q) (indepProd (ratio π₂ π₁) (ratio P Q)) := by
  rw [probTVDist_eq_tvFunctional_ratio]
  exact tvFunctional_congr_ae (ratio_prod_ae π₁ π₂ Q P)

/-- Total variation distance between `n`-fold product probability measures expressed via
`tvFunctional` and `nFoldIndepProd`. -/
theorem probTVDist_pi_eq_tvFunctional_nFoldIndepProd {n : ℕ} {Ωf : Fin n → Type*}
    [∀ i, MeasurableSpace (Ωf i)] (P Q : ∀ i, Measure (Ωf i))
    [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)] :
    probTVDist (Measure.pi P) (Measure.pi Q) =
      tvFunctional (Measure.pi Q) (nFoldIndepProd (fun i ↦ ratio (P i) (Q i))) := by
  rw [probTVDist_eq_tvFunctional_ratio]
  exact tvFunctional_congr_ae (ratio_pi_ae P Q)

end TVFunctional

/-! ### 4. Monotonicity Properties of the TV Functional -/

section TVMonotonicity

variable {Ω : Type*} {m m₀ : MeasurableSpace Ω}

/-- Scaling a valid ratio by `c ∈ [0, 1]` yields a valid ratio. -/
theorem IsValidRatio.const_mul {Q : Measure[m₀] Ω} {R : Ω → ℝ}
    (hR : IsValidRatio Q R) {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    IsValidRatio Q (fun x ↦ c * R x) := by
  refine ⟨measurable_const.mul hR.measurable, ?_, hR.integrable.const_mul c, ?_⟩
  · filter_upwards [hR.ae_nonneg] with x hx using mul_nonneg hc.1 hx
  · rw [integral_const_mul]
    nlinarith [hc.1, hc.2, hR.integral_nonneg, hR.integral_le_one]

/-- Monotonicity of `tvFunctional` under `[0, 1]`-scaling: for `c ∈ [0, 1]` and any valid ratio
`R` on a probability space `(Ω, Q)`, `tvFunctional Q R ≤ tvFunctional Q (fun x ↦ c * R x)`. -/
theorem tvFunctional_le_const_mul {Q : Measure[m₀] Ω} [IsProbabilityMeasure Q]
    {R : Ω → ℝ} (hR : IsValidRatio Q R) {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    tvFunctional Q R ≤ tvFunctional Q (fun x ↦ c * R x) := by
  rw [tvFunctional_def, tvFunctional_def]
  have h1 : Integrable (fun _ : Ω ↦ (1 : ℝ)) Q := integrable_const 1
  have hint₁ : Integrable (fun x ↦ max (1 - R x) 0) Q := (h1.sub hR.integrable).pos_part
  have hint₂ : Integrable (fun x ↦ max (1 - c * R x) 0) Q :=
    (h1.sub (hR.integrable.const_mul c)).pos_part
  refine integral_mono_ae hint₁ hint₂ ?_
  filter_upwards [hR.ae_nonneg] with x hx
  have hcr : c * R x ≤ R x := by nlinarith [hc.2]
  exact max_le_max_right 0 (by linarith)

/-- Conditional expectation of a valid ratio with respect to a sub-`σ`-algebra `hm : m ≤ m₀` is a
valid ratio. -/
theorem IsValidRatio.condExp {Q : Measure[m₀] Ω} [IsProbabilityMeasure Q]
    {R : Ω → ℝ} (hR : IsValidRatio Q R) (hm : m ≤ m₀) :
    IsValidRatio Q (Q[R | m]) := by
  refine ⟨Measurable.mono stronglyMeasurable_condExp.measurable hm le_rfl,
    condExp_nonneg hR.ae_nonneg, integrable_condExp, ?_⟩
  rw [integral_condExp hm]
  exact hR.integral_le_one

/-- Set-integral representation `TV(R) = ∫_{R < 1} (1 - R) dQ` for measurable `R`. -/
theorem tvFunctional_eq_setIntegral_lt_one (Q : Measure[m₀] Ω)
    {R : Ω → ℝ} (hR_meas : Measurable[m₀] R) :
    tvFunctional Q R = ∫ x in {x | R x < 1}, (1 - R x) ∂Q := by
  have hset : MeasurableSet[m₀] {x : Ω | R x < 1} := hR_meas measurableSet_Iio
  rw [tvFunctional_def, ← integral_indicator hset]
  congr 1
  ext x
  by_cases hx : R x < 1
  · simp [hx, le_of_lt (sub_pos.mpr hx)]
  · have hx' : 1 ≤ R x := not_lt.mp hx
    simp [hx, sub_nonpos.mpr hx']

/-- Conditional-expectation monotonicity of `tvFunctional`: for any sub-`σ`-algebra `hm : m ≤ m₀`
and valid ratio `R` on `(Ω, Q)`, `tvFunctional Q (Q[R | m]) ≤ tvFunctional Q R`. -/
theorem tvFunctional_condExp_le {Q : Measure[m₀] Ω} [IsProbabilityMeasure Q]
    {R : Ω → ℝ} (hR : IsValidRatio Q R) (hm : m ≤ m₀) :
    tvFunctional Q (Q[R | m]) ≤ tvFunctional Q R := by
  have hRm : IsValidRatio Q (Q[R | m]) := hR.condExp hm
  let S : Set Ω := {x | Q[R | m] x < 1}
  have hS_m : MeasurableSet[m] S :=
    stronglyMeasurable_condExp.measurable (t := Set.Iio (1 : ℝ)) measurableSet_Iio
  have h1 : Integrable (fun _ : Ω ↦ (1 : ℝ)) Q := integrable_const 1
  rw [tvFunctional_eq_setIntegral_lt_one Q hRm.measurable]
  change ∫ x in S, (1 - Q[R | m] x) ∂Q ≤ tvFunctional Q R
  rw [integral_sub h1.integrableOn hRm.integrable.integrableOn,
    setIntegral_condExp hm hR.integrable hS_m,
    ← integral_sub h1.integrableOn hR.integrable.integrableOn, tvFunctional_def]
  have hint_pos : Integrable (fun x ↦ max (1 - R x) 0) Q := (h1.sub hR.integrable).pos_part
  calc
    ∫ x in S, (1 - R x) ∂Q ≤ ∫ x in S, max (1 - R x) 0 ∂Q :=
      setIntegral_mono (h1.sub hR.integrable).integrableOn hint_pos.integrableOn
        fun x ↦ le_max_left _ _
    _ ≤ ∫ x, max (1 - R x) 0 ∂Q :=
      setIntegral_le_integral hint_pos (ae_of_all Q fun _ ↦ le_max_right _ _)

private lemma measure_eq_zero_of_setIntegral_eq_zero_pos {Q : Measure[m₀] Ω}
    {E : Set Ω} (hE : MeasurableSet[m₀] E) {f : Ω → ℝ} (hf_int : IntegrableOn f E Q)
    (hf_pos : ∀ x ∈ E, 0 < f x) (hint_zero : ∫ x in E, f x ∂Q = 0) :
    Q E = 0 := by
  have hnn : 0 ≤ᵐ[Q.restrict E] f :=
    (ae_restrict_iff' hE).mpr (ae_of_all Q fun x hx ↦ (hf_pos x hx).le)
  have hae_zero : f =ᵐ[Q.restrict E] 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae hnn hf_int).mp hint_zero
  have hae_zero' : ∀ᵐ x ∂Q, x ∈ E → f x = 0 := (ae_restrict_iff' hE).mp hae_zero
  have hae_not_mem : ∀ᵐ x ∂Q, x ∉ E := by
    filter_upwards [hae_zero'] with x hx hxE
    exact (hf_pos x hxE).ne' (hx hxE)
  rw [ae_iff] at hae_not_mem
  simpa using hae_not_mem

/-- If `{x | R x < 1}` is `m`-measurable for a sub-`σ`-algebra `hm : m ≤ m₀`, then the events
`{x | R x < 1}` and `{x | Q[R | m] x < 1}` agree `Q`-almost everywhere. -/
theorem ae_eq_lt_one_condExp {Q : Measure[m₀] Ω} [IsProbabilityMeasure Q]
    {R : Ω → ℝ} (hR : IsValidRatio Q R) (hm : m ≤ m₀)
    (hmeas : MeasurableSet[m] {x | R x < 1}) :
    ({x | R x < 1} : Set Ω) =ᵐ[Q] {x | Q[R | m] x < 1} := by
  let A : Set Ω := {x | R x < 1}
  let B : Set Ω := {x | Q[R | m] x < 1}
  have hB_m : MeasurableSet[m] B :=
    stronglyMeasurable_condExp.measurable (t := Set.Iio (1 : ℝ)) measurableSet_Iio
  have hE₁_m : MeasurableSet[m] (A \ B) := hmeas.diff hB_m
  have hE₂_m : MeasurableSet[m] (B \ A) := hB_m.diff hmeas
  have hE₁ : MeasurableSet[m₀] (A \ B) := hm _ hE₁_m
  have hE₂ : MeasurableSet[m₀] (B \ A) := hm _ hE₂_m
  have hRm_int : Integrable (Q[R | m]) Q := integrable_condExp
  have hQ₁ : Q (A \ B) = 0 := by
    refine measure_eq_zero_of_setIntegral_eq_zero_pos hE₁
      (f := fun x ↦ Q[R | m] x - R x) (hRm_int.sub hR.integrable).integrableOn ?_ ?_
    · intro x hx
      have hxA : R x < 1 := hx.1
      have hxB : 1 ≤ Q[R | m] x := not_lt.mp hx.2
      linarith
    · rw [integral_sub hRm_int.integrableOn hR.integrable.integrableOn,
        setIntegral_condExp hm hR.integrable hE₁_m, sub_self]
  have hQ₂ : Q (B \ A) = 0 := by
    refine measure_eq_zero_of_setIntegral_eq_zero_pos hE₂
      (f := fun x ↦ R x - Q[R | m] x) (hR.integrable.sub hRm_int).integrableOn ?_ ?_
    · intro x hx
      have hxB : Q[R | m] x < 1 := hx.1
      have hxA : 1 ≤ R x := not_lt.mp hx.2
      linarith
    · rw [integral_sub hR.integrable.integrableOn hRm_int.integrableOn,
        setIntegral_condExp hm hR.integrable hE₂_m, sub_self]
  rw [MeasureTheory.ae_eq_set]
  exact ⟨hQ₁, hQ₂⟩

/-- If `{x | R x < 1}` is `m`-measurable for `hm : m ≤ m₀`, then conditional expectation preserves
the TV functional: `tvFunctional Q (Q[R | m]) = tvFunctional Q R`. -/
theorem tvFunctional_condExp_eq {Q : Measure[m₀] Ω} [IsProbabilityMeasure Q]
    {R : Ω → ℝ} (hR : IsValidRatio Q R) (hm : m ≤ m₀)
    (hmeas : MeasurableSet[m] {x | R x < 1}) :
    tvFunctional Q (Q[R | m]) = tvFunctional Q R := by
  have hRm : IsValidRatio Q (Q[R | m]) := hR.condExp hm
  have hae : ({x | R x < 1} : Set Ω) =ᵐ[Q] {x | Q[R | m] x < 1} :=
    ae_eq_lt_one_condExp hR hm hmeas
  let B : Set Ω := {x | Q[R | m] x < 1}
  have hB_m : MeasurableSet[m] B :=
    stronglyMeasurable_condExp.measurable (t := Set.Iio (1 : ℝ)) measurableSet_Iio
  have h1 : Integrable (fun _ : Ω ↦ (1 : ℝ)) Q := integrable_const 1
  rw [tvFunctional_eq_setIntegral_lt_one Q hRm.measurable,
    tvFunctional_eq_setIntegral_lt_one Q hR.measurable]
  have hcongr : ∫ x in {x | R x < 1}, (1 - R x) ∂Q = ∫ x in B, (1 - R x) ∂Q :=
    setIntegral_congr_set hae
  rw [hcongr]
  change ∫ x in B, (1 - Q[R | m] x) ∂Q = ∫ x in B, (1 - R x) ∂Q
  rw [integral_sub h1.integrableOn hRm.integrable.integrableOn,
    setIntegral_condExp hm hR.integrable hB_m,
    ← integral_sub h1.integrableOn hR.integrable.integrableOn]

end TVMonotonicity

section TVMonotonicityProd

variable {Ω Ω' : Type*} [m₀ : MeasurableSpace Ω] [MeasurableSpace Ω']

/-- Monotonicity of `tvFunctional` under independent product on the right:
`tvFunctional Q R ≤ tvFunctional (Q.prod Q') (indepProd R S)`. -/
theorem tvFunctional_le_indepProd {Q : Measure Ω} {Q' : Measure Ω'}
    [IsProbabilityMeasure Q] [IsProbabilityMeasure Q']
    {R : Ω → ℝ} {S : Ω' → ℝ} (hR : IsValidRatio Q R) (hS : IsValidRatio Q' S) :
    tvFunctional Q R ≤ tvFunctional (Q.prod Q') (indepProd R S) := by
  let c : ℝ := ∫ y, S y ∂Q'
  have hc : c ∈ Set.Icc (0 : ℝ) 1 := ⟨hS.integral_nonneg, hS.integral_le_one⟩
  let g : Ω × Ω' → ℝ := fun p ↦ c * R p.1
  have hg_meas : Measurable g := measurable_const.mul (hR.measurable.comp measurable_fst)
  have hg_int : Integrable g (Q.prod Q') := (hR.integrable.const_mul c).comp_fst Q'
  have hmap_eq : (Q.prod Q').map g = Q.map (fun x ↦ c * R x) := by
    have hfst : (Q.prod Q').map Prod.fst = Q := by simp [Measure.map_fst_prod]
    conv_rhs => rw [← hfst, Measure.map_map (hR.measurable.const_mul c) measurable_fst]
    rfl
  have hm₁ : MeasurableSpace.comap Prod.fst m₀ ≤ Prod.instMeasurableSpace :=
    (measurable_fst (α := Ω) (β := Ω')).comap_le
  have hg_sm₁ : StronglyMeasurable[MeasurableSpace.comap Prod.fst m₀] g := by
    have hfst_m₁ : @Measurable (Ω × Ω') Ω (MeasurableSpace.comap Prod.fst m₀) m₀ Prod.fst :=
      Measurable.of_comap_le le_rfl
    have hR_m₁ : @Measurable (Ω × Ω') ℝ (MeasurableSpace.comap Prod.fst m₀) _ (fun p ↦ R p.1) :=
      hR.measurable.comp hfst_m₁
    exact ((@measurable_const ℝ (Ω × Ω') _ (MeasurableSpace.comap Prod.fst m₀) c).mul
      hR_m₁).stronglyMeasurable
  have hcond :
      (Q.prod Q')[indepProd R S | MeasurableSpace.comap Prod.fst m₀] =ᵐ[Q.prod Q'] g := by
    symm
    refine ae_eq_condExp_of_forall_setIntegral_eq hm₁ (hR.integrable.mul_prod hS.integrable)
      (fun _ _ _ ↦ hg_int.integrableOn) ?_ hg_sm₁.aestronglyMeasurable
    intro E hE _
    obtain ⟨A, hA, rfl⟩ := hE
    have hpre : (Prod.fst ⁻¹' A : Set (Ω × Ω')) = A ×ˢ (Set.univ : Set Ω') := by
      ext ⟨x, y⟩
      simp
    rw [hpre, setIntegral_prod _ hg_int.integrableOn]
    rw [indepProd_def, setIntegral_prod _ (hR.integrable.mul_prod hS.integrable).integrableOn]
    simp only [g, Measure.restrict_univ, integral_const, probReal_univ (μ := Q'), smul_eq_mul,
      one_mul]
    simp_rw [integral_const_mul]
    rw [mul_comm, ← integral_mul_const]
  calc
    tvFunctional Q R ≤ tvFunctional Q (fun x ↦ c * R x) :=
      tvFunctional_le_const_mul hR hc
    _ = tvFunctional (Q.prod Q') g :=
      tvFunctional_eq_of_map_eq (measurable_const.mul hR.measurable) hg_meas hmap_eq.symm
    _ = tvFunctional (Q.prod Q') ((Q.prod Q')[indepProd R S | MeasurableSpace.comap Prod.fst m₀]) :=
      tvFunctional_congr_ae hcond.symm
    _ ≤ tvFunctional (Q.prod Q') (indepProd R S) :=
      tvFunctional_condExp_le (hR.indepProd hS) hm₁

/-- Monotonicity of `tvFunctional` under independent product on the left:
`tvFunctional Q R ≤ tvFunctional (Q'.prod Q) (indepProd S R)`. -/
theorem tvFunctional_le_indepProd_left {Q : Measure Ω} {Q' : Measure Ω'}
    [IsProbabilityMeasure Q] [IsProbabilityMeasure Q']
    {R : Ω → ℝ} {S : Ω' → ℝ} (hR : IsValidRatio Q R) (hS : IsValidRatio Q' S) :
    tvFunctional Q R ≤ tvFunctional (Q'.prod Q) (indepProd S R) := by
  rw [tvFunctional_indepProd_comm hS.measurable hR.measurable]
  exact tvFunctional_le_indepProd hR hS

end TVMonotonicityProd

end Papers.arxiv_2503_11099
