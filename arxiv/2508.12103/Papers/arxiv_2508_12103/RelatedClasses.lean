module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lasse Leskelä, Ian Välimaa, "Sub-Poisson
   distributions: Concentration inequalities, optimal variance proxies, and closure properties",
   arXiv:2508.12103 (Revision 1), https://arxiv.org/abs/2508.12103, DOI:
   https://doi.org/10.1007/s13171-026-00444-x. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_12103.Defs
public import Papers.arxiv_2508_12103.VarianceProxy
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Related Classes: Sub-Gaussian Comparison and Bounded Random Variables

This module formalizes Sections 6.2 and 6.1 of the source paper, developing upper/lower/two-sided
sub-Gaussian MGF properties and optimal sub-Gaussian variance proxies, quantitative and qualitative
comparisons showing that sub-Gaussian random variables are sub-Poisson with smaller or equal
optimal variance proxies, and sub-Poisson variance proxy bounds for bounded random variables and
bounded independent multipliers.

## Main declarations

- `Papers.arxiv_2508_12103.HasUpperSubGaussianMGF`,
  `Papers.arxiv_2508_12103.HasLowerSubGaussianMGF`,
  `Papers.arxiv_2508_12103.HasTwoSidedSubGaussianMGF`,
  `Papers.arxiv_2508_12103.hasTwoSidedSubGaussianMGF_iff_hasSubgaussianMGF`,
  `Papers.arxiv_2508_12103.IsUpperSubGaussian`,
  `Papers.arxiv_2508_12103.IsLowerSubGaussian`,
  `Papers.arxiv_2508_12103.IsTwoSidedSubGaussian`: centered upper, lower, and two-sided
  sub-Gaussian definitions and bridge to Mathlib's `ProbabilityTheory.HasSubgaussianMGF`.
- `Papers.arxiv_2508_12103.eRatioSubGaussian`,
  `Papers.arxiv_2508_12103.optUpperSubGaussianVarProxy`,
  `Papers.arxiv_2508_12103.optLowerSubGaussianVarProxy`,
  `Papers.arxiv_2508_12103.optSubGaussianVarProxy`: optimal sub-Gaussian variance proxies in
  `[0, ∞]` with variational characterizations and scaling/translation/distributional invariances.
- `Papers.arxiv_2508_12103.HasUpperSubGaussianMGF.hasUpperSubPoissonMGF`,
  `Papers.arxiv_2508_12103.HasLowerSubGaussianMGF.hasLowerSubPoissonMGF`,
  `Papers.arxiv_2508_12103.HasTwoSidedSubGaussianMGF.hasSubPoissonMGF`,
  `Papers.arxiv_2508_12103.optUpperSubPoissonVarProxy_le_optUpperSubGaussianVarProxy`,
  `Papers.arxiv_2508_12103.optLowerSubPoissonVarProxy_le_optLowerSubGaussianVarProxy`,
  `Papers.arxiv_2508_12103.optSubPoissonVarProxy_le_optSubGaussianVarProxy`,
  `Papers.arxiv_2508_12103.IsUpperSubGaussian.isUpperSubPoisson`,
  `Papers.arxiv_2508_12103.IsLowerSubGaussian.isLowerSubPoisson`,
  `Papers.arxiv_2508_12103.IsTwoSidedSubGaussian.isSubPoisson`: quantitative and qualitative
  comparisons between sub-Gaussian and sub-Poisson classes.
- `Papers.arxiv_2508_12103.optSubPoissonVarProxy_le_of_ae_mem_Icc`,
  `Papers.arxiv_2508_12103.optSubPoissonVarProxy_le_integral_of_ae_mem_Icc_zero_one`,
  `Papers.arxiv_2508_12103.optUpperSubPoissonVarProxy_le_lintegral_sq_of_ae_le_one`,
  `Papers.arxiv_2508_12103.optUpperSubPoissonVarProxy_le_integral_sq_of_ae_le_one`,
  `Papers.arxiv_2508_12103.optSubPoissonVarProxy_le_integral_sq_of_ae_abs_le_one`,
  `Papers.arxiv_2508_12103.optUpperSubPoissonVarProxy_eq_integral_sq_of_ae_le_one`,
  `Papers.arxiv_2508_12103.optSubPoissonVarProxy_eq_integral_sq_of_ae_abs_le_one`,
  `Papers.arxiv_2508_12103.HasSubPoissonMGF.mul_of_indepFun_of_ae_abs_le_one`,
  `Papers.arxiv_2508_12103.optSubPoissonVarProxy_mul_le_of_indepFun_of_ae_abs_le_one`:
  sub-Poisson variance proxy bounds and centered equalities for bounded random variables and
  independent bounded multipliers.

## Source correspondence

- `Manuscript-Revision1-arxiv-journal-reference.tex`:
  - Section 6.2:
    `HasUpperSubGaussianMGF`, `HasLowerSubGaussianMGF`, `HasTwoSidedSubGaussianMGF`,
    `IsUpperSubGaussian`, `IsLowerSubGaussian`, `IsTwoSidedSubGaussian`, `eRatioSubGaussian`,
    `optUpperSubGaussianVarProxy`, `optLowerSubGaussianVarProxy`, `optSubGaussianVarProxy`.
  - `\label{the:SubGaussianComparisonQuantitative}`:
    `HasUpperSubGaussianMGF.hasUpperSubPoissonMGF`,
    `HasLowerSubGaussianMGF.hasLowerSubPoissonMGF`,
    `HasTwoSidedSubGaussianMGF.hasSubPoissonMGF`, `hasSubPoissonMGF_of_hasSubgaussianMGF`,
    `optUpperSubPoissonVarProxy_le_optUpperSubGaussianVarProxy`,
    `optLowerSubPoissonVarProxy_le_optLowerSubGaussianVarProxy`,
    `optSubPoissonVarProxy_le_optSubGaussianVarProxy`.
  - `\label{the:SubGaussianComparisonQualitative}`:
    `IsUpperSubGaussian.isUpperSubPoisson`, `IsLowerSubGaussian.isLowerSubPoisson`,
    `IsTwoSidedSubGaussian.isSubPoisson`.
  - Section 6.1:
    - (i): `hasSubPoissonMGF_of_ae_mem_Icc`, `isSubPoisson_of_ae_mem_Icc`,
      `optSubPoissonVarProxy_le_of_ae_mem_Icc`.
    - (ii): `hasSubPoissonMGF_of_ae_mem_Icc_zero_one`, `isSubPoisson_of_ae_mem_Icc_zero_one`,
      `optSubPoissonVarProxy_le_integral_of_ae_mem_Icc_zero_one`.
    - (iii): `optUpperSubPoissonVarProxy_le_lintegral_sq_of_ae_le_one`,
      `hasUpperSubPoissonMGF_of_ae_le_one`, `isUpperSubPoisson_of_ae_le_one`,
      `optUpperSubPoissonVarProxy_le_integral_sq_of_ae_le_one`.
    - (iv): `hasSubPoissonMGF_of_ae_abs_le_one`, `isSubPoisson_of_ae_abs_le_one`,
      `optSubPoissonVarProxy_le_integral_sq_of_ae_abs_le_one`.
    - (v): `HasSubPoissonMGF.mul_of_indepFun_of_ae_abs_le_one`,
      `IsSubPoisson.mul_of_indepFun_of_ae_abs_le_one`,
      `optSubPoissonVarProxy_mul_le_of_indepFun_of_ae_abs_le_one`.
  - `\label{rem:BoundedCentered}`:
    `optUpperSubPoissonVarProxy_eq_lintegral_sq_of_ae_le_one`,
    `optUpperSubPoissonVarProxy_eq_integral_sq_of_ae_le_one`,
    `optUpperSubPoissonVarProxy_eq_integral_sq_of_ae_abs_le_one`,
    `optLowerSubPoissonVarProxy_eq_integral_sq_of_ae_abs_le_one`,
    `optSubPoissonVarProxy_eq_integral_sq_of_ae_abs_le_one`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace Papers.arxiv_2508_12103

/-! ### Sub-Gaussian moment-generating function definitions and classes -/

section SubGaussianDefs

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- A random variable `X` on `(Ω, P)` has upper sub-Gaussian moment-generating function with
variance proxy `v : ℝ≥0` if `X` is integrable and `E[exp (λ (X - E[X]))] ≤ exp (v * λ ^ 2 / 2)`
for all `λ ≥ 0`. -/
structure HasUpperSubGaussianMGF (X : Ω → ℝ) (v : ℝ≥0) (P : Measure Ω) : Prop where
  /-- Integrability of `X` with respect to `P`. -/
  integrable : Integrable X P
  /-- Exponential integrability of `λ (X - E[X])` for all `λ ≥ 0`. -/
  integrable_exp_mul : ∀ lam : ℝ, 0 ≤ lam →
    Integrable (fun ω ↦ Real.exp (lam * (X ω - P[X]))) P
  /-- Upper sub-Gaussian MGF domination by `exp (v * λ ^ 2 / 2)` for all `λ ≥ 0`. -/
  mgf_le : ∀ lam : ℝ, 0 ≤ lam →
    mgf (fun ω ↦ X ω - P[X]) P lam ≤ Real.exp ((v : ℝ) * lam ^ 2 / 2)

/-- Characterization of `HasUpperSubGaussianMGF` by its three defining conditions. -/
theorem hasUpperSubGaussianMGF_iff {X : Ω → ℝ} {v : ℝ≥0} {P : Measure Ω} :
    HasUpperSubGaussianMGF X v P ↔
      Integrable X P ∧
        (∀ lam : ℝ, 0 ≤ lam → Integrable (fun ω ↦ Real.exp (lam * (X ω - P[X]))) P) ∧
        (∀ lam : ℝ, 0 ≤ lam →
          mgf (fun ω ↦ X ω - P[X]) P lam ≤ Real.exp ((v : ℝ) * lam ^ 2 / 2)) :=
  ⟨fun h ↦ ⟨h.integrable, h.integrable_exp_mul, h.mgf_le⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- A random variable `X` has lower sub-Gaussian MGF with variance proxy `v` if `-X` has upper
sub-Gaussian MGF with variance proxy `v`. -/
def HasLowerSubGaussianMGF (X : Ω → ℝ) (v : ℝ≥0) (P : Measure Ω) : Prop :=
  HasUpperSubGaussianMGF (-X) v P

/-- Definitional unfolding of `HasLowerSubGaussianMGF`. -/
theorem hasLowerSubGaussianMGF_def (X : Ω → ℝ) (v : ℝ≥0) (P : Measure Ω) :
    HasLowerSubGaussianMGF X v P = HasUpperSubGaussianMGF (-X) v P := rfl

@[simp, grind =]
theorem hasLowerSubGaussianMGF_iff (X : Ω → ℝ) (v : ℝ≥0) (P : Measure Ω) :
    HasLowerSubGaussianMGF X v P ↔ HasUpperSubGaussianMGF (-X) v P := Iff.rfl

theorem HasLowerSubGaussianMGF.integrable {X : Ω → ℝ} {v : ℝ≥0} {P : Measure Ω}
    (h : HasLowerSubGaussianMGF X v P) : Integrable X P := by
  simpa using (HasUpperSubGaussianMGF.integrable h).neg

theorem HasLowerSubGaussianMGF.integrable_exp_mul {X : Ω → ℝ} {v : ℝ≥0} {P : Measure Ω}
    (h : HasLowerSubGaussianMGF X v P) {lam : ℝ} (hlam : lam ≤ 0) :
    Integrable (fun ω ↦ Real.exp (lam * (X ω - P[X]))) P := by
  have hint := HasUpperSubGaussianMGF.integrable_exp_mul h (-lam) (neg_nonneg.mpr hlam)
  refine hint.congr (ae_of_all _ fun ω ↦ ?_)
  simp only [Pi.neg_apply, integral_neg, sub_neg_eq_add]
  congr 1
  ring

theorem HasLowerSubGaussianMGF.mgf_le {X : Ω → ℝ} {v : ℝ≥0} {P : Measure Ω}
    (h : HasLowerSubGaussianMGF X v P) {lam : ℝ} (hlam : lam ≤ 0) :
    mgf (fun ω ↦ X ω - P[X]) P lam ≤ Real.exp ((v : ℝ) * lam ^ 2 / 2) := by
  have hle := HasUpperSubGaussianMGF.mgf_le h (-lam) (neg_nonneg.mpr hlam)
  refine Eq.trans_le ?_ (hle.trans_eq ?_)
  · simp only [mgf, Pi.neg_apply, integral_neg]
    congr 1 with ω
    congr 1
    ring
  · ring_nf

theorem hasLowerSubGaussianMGF_of_nonpos {X : Ω → ℝ} {v : ℝ≥0} {P : Measure Ω}
    (hX : Integrable X P)
    (hint : ∀ lam : ℝ, lam ≤ 0 → Integrable (fun ω ↦ Real.exp (lam * (X ω - P[X]))) P)
    (hmgf : ∀ lam : ℝ, lam ≤ 0 →
      mgf (fun ω ↦ X ω - P[X]) P lam ≤ Real.exp ((v : ℝ) * lam ^ 2 / 2)) :
    HasLowerSubGaussianMGF X v P where
  integrable := hX.neg
  integrable_exp_mul lam hlam := by
    have h1 := hint (-lam) (neg_nonpos.mpr hlam)
    refine h1.congr (ae_of_all _ fun ω ↦ ?_)
    simp only [Pi.neg_apply, integral_neg]
    congr 1
    ring
  mgf_le lam hlam := by
    have h1 := hmgf (-lam) (neg_nonpos.mpr hlam)
    refine Eq.trans_le ?_ (h1.trans_eq ?_)
    · simp only [mgf, Pi.neg_apply, integral_neg]
      congr 1 with ω
      congr 1
      ring
    · ring_nf

/-- A random variable `X` has two-sided sub-Gaussian MGF with variance proxy `v` if it has both
upper and lower sub-Gaussian MGF with variance proxy `v`. -/
structure HasTwoSidedSubGaussianMGF (X : Ω → ℝ) (v : ℝ≥0) (P : Measure Ω) : Prop where
  /-- Upper sub-Gaussian MGF with variance proxy `v`. -/
  upper : HasUpperSubGaussianMGF X v P
  /-- Lower sub-Gaussian MGF with variance proxy `v`. -/
  lower : HasLowerSubGaussianMGF X v P

theorem HasTwoSidedSubGaussianMGF.integrable {X : Ω → ℝ} {v : ℝ≥0} {P : Measure Ω}
    (h : HasTwoSidedSubGaussianMGF X v P) : Integrable X P :=
  h.upper.integrable

theorem HasTwoSidedSubGaussianMGF.integrable_exp_mul {X : Ω → ℝ} {v : ℝ≥0} {P : Measure Ω}
    (h : HasTwoSidedSubGaussianMGF X v P) (lam : ℝ) :
    Integrable (fun ω ↦ Real.exp (lam * (X ω - P[X]))) P := by
  rcases le_total 0 lam with hlam | hlam
  · exact h.upper.integrable_exp_mul lam hlam
  · exact HasLowerSubGaussianMGF.integrable_exp_mul h.lower hlam

theorem HasTwoSidedSubGaussianMGF.mgf_le {X : Ω → ℝ} {v : ℝ≥0} {P : Measure Ω}
    (h : HasTwoSidedSubGaussianMGF X v P) (lam : ℝ) :
    mgf (fun ω ↦ X ω - P[X]) P lam ≤ Real.exp ((v : ℝ) * lam ^ 2 / 2) := by
  rcases le_total 0 lam with hlam | hlam
  · exact h.upper.mgf_le lam hlam
  · exact HasLowerSubGaussianMGF.mgf_le h.lower hlam

@[simp, grind =]
theorem hasTwoSidedSubGaussianMGF_iff {X : Ω → ℝ} {v : ℝ≥0} {P : Measure Ω} :
    HasTwoSidedSubGaussianMGF X v P ↔
      HasUpperSubGaussianMGF X v P ∧ HasLowerSubGaussianMGF X v P :=
  ⟨fun h ↦ ⟨h.upper, h.lower⟩, fun ⟨hu, hl⟩ ↦ ⟨hu, hl⟩⟩

/-- Equivalence between `HasTwoSidedSubGaussianMGF` and the two-sided bound across all `λ : ℝ`. -/
theorem hasTwoSidedSubGaussianMGF_iff_forall {X : Ω → ℝ} {v : ℝ≥0} {P : Measure Ω} :
    HasTwoSidedSubGaussianMGF X v P ↔
      Integrable X P ∧
        (∀ lam : ℝ, Integrable (fun ω ↦ Real.exp (lam * (X ω - P[X]))) P) ∧
        (∀ lam : ℝ, mgf (fun ω ↦ X ω - P[X]) P lam ≤ Real.exp ((v : ℝ) * lam ^ 2 / 2)) := by
  refine ⟨fun h ↦ ⟨h.integrable, h.integrable_exp_mul, h.mgf_le⟩, fun ⟨hX, hint, hmgf⟩ ↦ ?_⟩
  exact ⟨⟨hX, fun lam _ ↦ hint lam, fun lam _ ↦ hmgf lam⟩,
    hasLowerSubGaussianMGF_of_nonpos hX (fun lam _ ↦ hint lam) fun lam _ ↦ hmgf lam⟩

/-- Bridge between `HasTwoSidedSubGaussianMGF X v P` and Mathlib's `HasSubgaussianMGF` applied to
the centered random variable `X - E[X]`. -/
theorem hasTwoSidedSubGaussianMGF_iff_hasSubgaussianMGF {X : Ω → ℝ} {v : ℝ≥0} {P : Measure Ω}
    [IsProbabilityMeasure P] :
    HasTwoSidedSubGaussianMGF X v P ↔
      ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ X ω - P[X]) v P := by
  rw [hasTwoSidedSubGaussianMGF_iff_forall]
  constructor
  · rintro ⟨_, hint, hmgf⟩
    exact ⟨hint, hmgf⟩
  · intro h
    have hsub : Integrable (fun ω ↦ X ω - P[X]) P := h.integrable
    have hX : Integrable X P :=
      (hsub.add (integrable_const (P[X]))).congr (ae_of_all _ fun ω ↦ by simp)
    exact ⟨hX, h.integrable_exp_mul, h.mgf_le⟩

theorem HasTwoSidedSubGaussianMGF.neg {X : Ω → ℝ} {v : ℝ≥0} {P : Measure Ω}
    (h : HasTwoSidedSubGaussianMGF X v P) : HasTwoSidedSubGaussianMGF (-X) v P where
  upper := h.lower
  lower := by simpa [hasLowerSubGaussianMGF_iff] using h.upper

theorem HasUpperSubGaussianMGF.mono {X : Ω → ℝ} {v w : ℝ≥0} {P : Measure Ω}
    (h : HasUpperSubGaussianMGF X v P) (hvw : v ≤ w) : HasUpperSubGaussianMGF X w P where
  integrable := h.integrable
  integrable_exp_mul := h.integrable_exp_mul
  mgf_le lam hlam := (h.mgf_le lam hlam).trans <| Real.exp_le_exp.mpr <| by
    gcongr

theorem HasLowerSubGaussianMGF.mono {X : Ω → ℝ} {v w : ℝ≥0} {P : Measure Ω}
    (h : HasLowerSubGaussianMGF X v P) (hvw : v ≤ w) : HasLowerSubGaussianMGF X w P :=
  HasUpperSubGaussianMGF.mono h hvw

theorem HasTwoSidedSubGaussianMGF.mono {X : Ω → ℝ} {v w : ℝ≥0} {P : Measure Ω}
    (h : HasTwoSidedSubGaussianMGF X v P) (hvw : v ≤ w) : HasTwoSidedSubGaussianMGF X w P :=
  ⟨h.upper.mono hvw, HasLowerSubGaussianMGF.mono h.lower hvw⟩

theorem hasUpperSubGaussianMGF_iff_eMgf_le {X : Ω → ℝ} {v : ℝ≥0} {P : Measure Ω}
    (hX : Integrable X P) :
    HasUpperSubGaussianMGF X v P ↔
      ∀ lam : ℝ, 0 ≤ lam →
        eMgf (fun ω ↦ X ω - P[X]) P lam ≤
          ENNReal.ofReal (Real.exp ((v : ℝ) * lam ^ 2 / 2)) := by
  have hm : AEMeasurable (fun ω ↦ X ω - P[X]) P := hX.aemeasurable.sub_const _
  refine ⟨fun h lam hlam ↦ ?_, fun h ↦ ⟨hX, fun lam hlam ↦ ?_, fun lam hlam ↦ ?_⟩⟩
  · exact (eMgf_le_ofReal_iff hm (Real.exp_pos _).le).mpr
      ⟨h.integrable_exp_mul lam hlam, h.mgf_le lam hlam⟩
  · exact ((eMgf_le_ofReal_iff hm (Real.exp_pos _).le).mp (h lam hlam)).1
  · exact ((eMgf_le_ofReal_iff hm (Real.exp_pos _).le).mp (h lam hlam)).2

theorem HasUpperSubGaussianMGF.congr_ae {X Y : Ω → ℝ} {v : ℝ≥0} {P : Measure Ω}
    (hX : HasUpperSubGaussianMGF X v P) (hXY : X =ᵐ[P] Y) :
    HasUpperSubGaussianMGF Y v P := by
  have hintY : Integrable Y P := hX.integrable.congr hXY
  have hmean : P[X] = P[Y] := integral_congr_ae hXY
  refine ⟨hintY, fun lam hlam ↦ ?_, fun lam hlam ↦ ?_⟩
  · refine (hX.integrable_exp_mul lam hlam).congr ?_
    filter_upwards [hXY] with ω hω
    simp [hω, hmean]
  · have hcongr : (fun ω ↦ X ω - P[X]) =ᵐ[P] fun ω ↦ Y ω - P[Y] := by
      filter_upwards [hXY] with ω hω
      simp [hω, hmean]
    rw [← mgf_congr hcongr]
    exact hX.mgf_le lam hlam

theorem HasLowerSubGaussianMGF.congr_ae {X Y : Ω → ℝ} {v : ℝ≥0} {P : Measure Ω}
    (hX : HasLowerSubGaussianMGF X v P) (hXY : X =ᵐ[P] Y) :
    HasLowerSubGaussianMGF Y v P :=
  HasUpperSubGaussianMGF.congr_ae hX hXY.neg

theorem HasTwoSidedSubGaussianMGF.congr_ae {X Y : Ω → ℝ} {v : ℝ≥0} {P : Measure Ω}
    (hX : HasTwoSidedSubGaussianMGF X v P) (hXY : X =ᵐ[P] Y) :
    HasTwoSidedSubGaussianMGF Y v P :=
  ⟨hX.upper.congr_ae hXY, HasLowerSubGaussianMGF.congr_ae hX.lower hXY⟩

theorem HasUpperSubGaussianMGF.congr_identDistrib {X : Ω → ℝ} {Y : Ω' → ℝ} {v : ℝ≥0}
    {P : Measure Ω} {Q : Measure Ω'} (hX : HasUpperSubGaussianMGF X v P)
    (hXY : IdentDistrib X Y P Q) : HasUpperSubGaussianMGF Y v Q := by
  have hintY : Integrable Y Q := hXY.integrable_iff.mp hX.integrable
  have hmean : P[X] = Q[Y] := hXY.integral_eq
  have hXY_sub : IdentDistrib (fun ω ↦ X ω - P[X]) (fun ω' ↦ Y ω' - Q[Y]) P Q := by
    rw [← hmean]
    exact hXY.sub_const _
  refine ⟨hintY, fun lam hlam ↦ ?_, fun lam hlam ↦ ?_⟩
  · have hid := hXY_sub.comp (measurable_exp.comp (measurable_id.const_mul lam))
    exact hid.integrable_iff.mp (hX.integrable_exp_mul lam hlam)
  · rw [← mgf_congr_identDistrib hXY_sub]
    exact hX.mgf_le lam hlam

theorem HasLowerSubGaussianMGF.congr_identDistrib {X : Ω → ℝ} {Y : Ω' → ℝ} {v : ℝ≥0}
    {P : Measure Ω} {Q : Measure Ω'} (hX : HasLowerSubGaussianMGF X v P)
    (hXY : IdentDistrib X Y P Q) : HasLowerSubGaussianMGF Y v Q :=
  HasUpperSubGaussianMGF.congr_identDistrib hX hXY.neg

theorem HasTwoSidedSubGaussianMGF.congr_identDistrib {X : Ω → ℝ} {Y : Ω' → ℝ} {v : ℝ≥0}
    {P : Measure Ω} {Q : Measure Ω'} (hX : HasTwoSidedSubGaussianMGF X v P)
    (hXY : IdentDistrib X Y P Q) : HasTwoSidedSubGaussianMGF Y v Q :=
  ⟨hX.upper.congr_identDistrib hXY, HasLowerSubGaussianMGF.congr_identDistrib hX.lower hXY⟩

theorem hasUpperSubGaussianMGF_add_const_iff {X : Ω → ℝ} {v : ℝ≥0} {P : Measure Ω}
    [IsProbabilityMeasure P] (c : ℝ) :
    HasUpperSubGaussianMGF (fun ω ↦ X ω + c) v P ↔ HasUpperSubGaussianMGF X v P := by
  have hiff : Integrable (fun ω ↦ X ω + c) P ↔ Integrable X P :=
    ⟨fun h ↦ (h.sub (integrable_const c)).congr (ae_of_all _ fun ω ↦ by dsimp; ring),
      fun h ↦ h.add (integrable_const c)⟩
  constructor
  · intro h
    have hX : Integrable X P := hiff.mp h.integrable
    have hsub : ∀ ω : Ω, (X ω + c) - P[fun ω' ↦ X ω' + c] = X ω - P[X] := by
      intro ω
      rw [integral_add hX (integrable_const c), integral_const, probReal_univ, one_smul]
      ring
    refine ⟨hX, fun lam hlam ↦ ?_, fun lam hlam ↦ ?_⟩
    · simpa only [hsub] using h.integrable_exp_mul lam hlam
    · simpa only [hsub] using h.mgf_le lam hlam
  · intro h
    have hsub : ∀ ω : Ω, (X ω + c) - P[fun ω' ↦ X ω' + c] = X ω - P[X] := by
      intro ω
      rw [integral_add h.integrable (integrable_const c), integral_const, probReal_univ, one_smul]
      ring
    refine ⟨hiff.mpr h.integrable, fun lam hlam ↦ ?_, fun lam hlam ↦ ?_⟩
    · simpa only [hsub] using h.integrable_exp_mul lam hlam
    · simpa only [hsub] using h.mgf_le lam hlam

theorem hasLowerSubGaussianMGF_add_const_iff {X : Ω → ℝ} {v : ℝ≥0} {P : Measure Ω}
    [IsProbabilityMeasure P] (c : ℝ) :
    HasLowerSubGaussianMGF (fun ω ↦ X ω + c) v P ↔ HasLowerSubGaussianMGF X v P := by
  have hneg : (-(fun ω ↦ X ω + c)) = fun ω ↦ (-X) ω + (-c) := by
    ext ω
    dsimp
    ring
  rw [hasLowerSubGaussianMGF_iff, hasLowerSubGaussianMGF_iff, hneg]
  exact hasUpperSubGaussianMGF_add_const_iff (-c)

theorem hasTwoSidedSubGaussianMGF_add_const_iff {X : Ω → ℝ} {v : ℝ≥0} {P : Measure Ω}
    [IsProbabilityMeasure P] (c : ℝ) :
    HasTwoSidedSubGaussianMGF (fun ω ↦ X ω + c) v P ↔ HasTwoSidedSubGaussianMGF X v P := by
  simp only [hasTwoSidedSubGaussianMGF_iff, hasUpperSubGaussianMGF_add_const_iff,
    hasLowerSubGaussianMGF_add_const_iff]

/-- Upper sub-Gaussian property: existence of a finite upper sub-Gaussian variance proxy. -/
def IsUpperSubGaussian (X : Ω → ℝ) (P : Measure Ω) : Prop :=
  ∃ v : ℝ≥0, HasUpperSubGaussianMGF X v P

/-- Lower sub-Gaussian property: `-X` is upper sub-Gaussian. -/
def IsLowerSubGaussian (X : Ω → ℝ) (P : Measure Ω) : Prop :=
  IsUpperSubGaussian (-X) P

/-- Two-sided sub-Gaussian property: existence of a finite two-sided sub-Gaussian variance
proxy. -/
def IsTwoSidedSubGaussian (X : Ω → ℝ) (P : Measure Ω) : Prop :=
  ∃ v : ℝ≥0, HasTwoSidedSubGaussianMGF X v P

theorem isUpperSubGaussian_def (X : Ω → ℝ) (P : Measure Ω) :
    IsUpperSubGaussian X P = ∃ v : ℝ≥0, HasUpperSubGaussianMGF X v P := rfl

theorem isLowerSubGaussian_def (X : Ω → ℝ) (P : Measure Ω) :
    IsLowerSubGaussian X P = IsUpperSubGaussian (-X) P := rfl

theorem isTwoSidedSubGaussian_def (X : Ω → ℝ) (P : Measure Ω) :
    IsTwoSidedSubGaussian X P = ∃ v : ℝ≥0, HasTwoSidedSubGaussianMGF X v P := rfl

theorem isUpperSubGaussian_iff {X : Ω → ℝ} {P : Measure Ω} :
    IsUpperSubGaussian X P ↔ ∃ v : ℝ≥0, HasUpperSubGaussianMGF X v P := Iff.rfl

@[simp, grind =]
theorem isLowerSubGaussian_iff {X : Ω → ℝ} {P : Measure Ω} :
    IsLowerSubGaussian X P ↔ IsUpperSubGaussian (-X) P := Iff.rfl

theorem isTwoSidedSubGaussian_iff {X : Ω → ℝ} {P : Measure Ω} :
    IsTwoSidedSubGaussian X P ↔ ∃ v : ℝ≥0, HasTwoSidedSubGaussianMGF X v P := Iff.rfl

theorem isTwoSidedSubGaussian_iff_isUpperSubGaussian_and_isLowerSubGaussian
    {X : Ω → ℝ} {P : Measure Ω} :
    IsTwoSidedSubGaussian X P ↔ IsUpperSubGaussian X P ∧ IsLowerSubGaussian X P := by
  constructor
  · rintro ⟨v, hu, hl⟩
    exact ⟨⟨v, hu⟩, ⟨v, hl⟩⟩
  · rintro ⟨⟨v, hu⟩, ⟨w, hl⟩⟩
    exact ⟨max v w, hu.mono (le_max_left v w), HasLowerSubGaussianMGF.mono hl (le_max_right v w)⟩

theorem IsTwoSidedSubGaussian.isUpperSubGaussian {X : Ω → ℝ} {P : Measure Ω}
    (h : IsTwoSidedSubGaussian X P) : IsUpperSubGaussian X P :=
  (isTwoSidedSubGaussian_iff_isUpperSubGaussian_and_isLowerSubGaussian.mp h).1

theorem IsTwoSidedSubGaussian.isLowerSubGaussian {X : Ω → ℝ} {P : Measure Ω}
    (h : IsTwoSidedSubGaussian X P) : IsLowerSubGaussian X P :=
  (isTwoSidedSubGaussian_iff_isUpperSubGaussian_and_isLowerSubGaussian.mp h).2

theorem IsUpperSubGaussian.integrable {X : Ω → ℝ} {P : Measure Ω} (h : IsUpperSubGaussian X P) :
    Integrable X P :=
  let ⟨_, hv⟩ := h
  hv.integrable

theorem IsLowerSubGaussian.integrable {X : Ω → ℝ} {P : Measure Ω} (h : IsLowerSubGaussian X P) :
    Integrable X P := by
  simpa using (isLowerSubGaussian_iff.mp h).integrable.neg

theorem IsTwoSidedSubGaussian.integrable {X : Ω → ℝ} {P : Measure Ω}
    (h : IsTwoSidedSubGaussian X P) : Integrable X P :=
  h.isUpperSubGaussian.integrable

theorem IsUpperSubGaussian.congr_identDistrib {X : Ω → ℝ} {Y : Ω' → ℝ} {P : Measure Ω}
    {Q : Measure Ω'} (hX : IsUpperSubGaussian X P) (hXY : IdentDistrib X Y P Q) :
    IsUpperSubGaussian Y Q :=
  let ⟨v, hv⟩ := hX
  ⟨v, hv.congr_identDistrib hXY⟩

theorem IsLowerSubGaussian.congr_identDistrib {X : Ω → ℝ} {Y : Ω' → ℝ} {P : Measure Ω}
    {Q : Measure Ω'} (hX : IsLowerSubGaussian X P) (hXY : IdentDistrib X Y P Q) :
    IsLowerSubGaussian Y Q :=
  IsUpperSubGaussian.congr_identDistrib hX hXY.neg

theorem IsTwoSidedSubGaussian.congr_identDistrib {X : Ω → ℝ} {Y : Ω' → ℝ} {P : Measure Ω}
    {Q : Measure Ω'} (hX : IsTwoSidedSubGaussian X P) (hXY : IdentDistrib X Y P Q) :
    IsTwoSidedSubGaussian Y Q :=
  let ⟨v, hv⟩ := hX
  ⟨v, hv.congr_identDistrib hXY⟩

theorem IsUpperSubGaussian.congr_ae {X Y : Ω → ℝ} {P : Measure Ω} (hX : IsUpperSubGaussian X P)
    (hXY : X =ᵐ[P] Y) : IsUpperSubGaussian Y P :=
  let ⟨v, hv⟩ := hX
  ⟨v, hv.congr_ae hXY⟩

theorem IsLowerSubGaussian.congr_ae {X Y : Ω → ℝ} {P : Measure Ω} (hX : IsLowerSubGaussian X P)
    (hXY : X =ᵐ[P] Y) : IsLowerSubGaussian Y P :=
  IsUpperSubGaussian.congr_ae hX hXY.neg

theorem IsTwoSidedSubGaussian.congr_ae {X Y : Ω → ℝ} {P : Measure Ω}
    (hX : IsTwoSidedSubGaussian X P) (hXY : X =ᵐ[P] Y) : IsTwoSidedSubGaussian Y P :=
  let ⟨v, hv⟩ := hX
  ⟨v, hv.congr_ae hXY⟩

/-- Equivalence between `IsTwoSidedSubGaussian X P` and existence of a Mathlib
`HasSubgaussianMGF` variance proxy for `X - E[X]`. -/
theorem isTwoSidedSubGaussian_iff_exists_hasSubgaussianMGF {X : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] :
    IsTwoSidedSubGaussian X P ↔
      ∃ v : ℝ≥0, ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ X ω - P[X]) v P :=
  exists_congr fun _ ↦ hasTwoSidedSubGaussianMGF_iff_hasSubgaussianMGF

end SubGaussianDefs

/-! ### Optimal sub-Gaussian variance proxies -/

section OptimalSubGaussianVarProxy

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- Pointwise extended sub-Gaussian ratio `log E[exp (λ (X - E[X]))] / (λ ^ 2 / 2)` in
`[0, ∞]`, mapping divergent exponential moments to `⊤`. -/
noncomputable def eRatioSubGaussian (X : Ω → ℝ) (P : Measure Ω) (lam : ℝ) : ℝ≥0∞ := by
  classical
  exact if eMgf (fun ω ↦ X ω - P[X]) P lam = ⊤ then ⊤
  else ENNReal.ofReal
    (Real.log (eMgf (fun ω ↦ X ω - P[X]) P lam).toReal / (lam ^ 2 / 2))

/-- Definitional unfolding of `eRatioSubGaussian`. -/
theorem eRatioSubGaussian_def (X : Ω → ℝ) (P : Measure Ω) (lam : ℝ) :
    eRatioSubGaussian X P lam =
      if eMgf (fun ω ↦ X ω - P[X]) P lam = ⊤ then ⊤
      else ENNReal.ofReal
        (Real.log (eMgf (fun ω ↦ X ω - P[X]) P lam).toReal / (lam ^ 2 / 2)) := by
  classical
  rfl

theorem eRatioSubGaussian_neg_lam (X : Ω → ℝ) (P : Measure Ω) (lam : ℝ) :
    eRatioSubGaussian X P (-lam) = eRatioSubGaussian (-X) P lam := by
  have he : eMgf (fun ω ↦ X ω - P[X]) P (-lam) =
      eMgf (fun ω ↦ (-X) ω - P[-X]) P lam := by
    simp only [eMgf_def, Pi.neg_apply, integral_neg]
    congr 1 with ω
    congr 2
    ring
  simp only [eRatioSubGaussian_def, he, neg_sq]

theorem eRatioSubGaussian_congr_ae {X Y : Ω → ℝ} {P : Measure Ω} (hXY : X =ᵐ[P] Y) (lam : ℝ) :
    eRatioSubGaussian X P lam = eRatioSubGaussian Y P lam := by
  have hm : P[X] = P[Y] := integral_congr_ae hXY
  have he : eMgf (fun ω ↦ X ω - P[X]) P lam = eMgf (fun ω ↦ Y ω - P[Y]) P lam :=
    eMgf_congr_ae (hXY.mono fun ω hω ↦ by simp [hω, hm]) lam
  simp only [eRatioSubGaussian_def, he]

theorem eRatioSubGaussian_congr_identDistrib {X : Ω → ℝ} {Y : Ω' → ℝ} {P : Measure Ω}
    {Q : Measure Ω'} (hXY : IdentDistrib X Y P Q) (lam : ℝ) :
    eRatioSubGaussian X P lam = eRatioSubGaussian Y Q lam := by
  have hm : P[X] = Q[Y] := hXY.integral_eq
  have hid : IdentDistrib (fun ω ↦ X ω - P[X]) (fun ω' ↦ Y ω' - Q[Y]) P Q := by
    rw [← hm]
    exact hXY.sub_const _
  simp only [eRatioSubGaussian_def, eMgf_congr_identDistrib hid lam]

theorem eRatioSubGaussian_le_coe_iff {X : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : Integrable X P) {lam : ℝ} (hlam : lam ≠ 0) (v : ℝ≥0) :
    eRatioSubGaussian X P lam ≤ (v : ℝ≥0∞) ↔
      Integrable (fun ω ↦ Real.exp (lam * (X ω - P[X]))) P ∧
        mgf (fun ω ↦ X ω - P[X]) P lam ≤ Real.exp ((v : ℝ) * lam ^ 2 / 2) := by
  have hm : AEMeasurable (fun ω ↦ X ω - P[X]) P := hX.aemeasurable.sub_const _
  have hden_pos : 0 < lam ^ 2 / 2 := by positivity
  by_cases htop : eMgf (fun ω ↦ X ω - P[X]) P lam = ⊤
  · have hnot : ¬ Integrable (fun ω ↦ Real.exp (lam * (X ω - P[X]))) P :=
      (eMgf_eq_top_iff_not_integrable hm lam).mp htop
    simp [eRatioSubGaussian_def, htop, hnot]
  · have hint : Integrable (fun ω ↦ Real.exp (lam * (X ω - P[X]))) P :=
      (eMgf_lt_top_iff_integrable hm lam).mp (lt_top_iff_ne_top.mpr htop)
    have htoReal : (eMgf (fun ω ↦ X ω - P[X]) P lam).toReal =
        mgf (fun ω ↦ X ω - P[X]) P lam := by
      rw [eMgf_eq_ofReal_mgf hint, ENNReal.toReal_ofReal mgf_nonneg]
    have hzero : P[fun ω ↦ X ω - P[X]] = 0 := by
      rw [integral_sub hX (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
    have hge1 : 1 ≤ mgf (fun ω ↦ X ω - P[X]) P lam :=
      one_le_mgf_of_integral_eq_zero (hX.sub (integrable_const _)) hzero hint
    have hmgf_pos : 0 < mgf (fun ω ↦ X ω - P[X]) P lam := zero_lt_one.trans_le hge1
    simp only [eRatioSubGaussian_def, htop, ite_false, htoReal, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_le_ofReal_iff v.coe_nonneg, div_le_iff₀ hden_pos, hint, true_and]
    have heq : (v : ℝ) * (lam ^ 2 / 2) = (v : ℝ) * lam ^ 2 / 2 := by ring
    rw [heq]
    exact Real.log_le_iff_le_exp hmgf_pos

/-- Optimal upper sub-Gaussian variance proxy `σ_{\mathrm{SG}+}^2(X)` in `[0, ∞]`. -/
noncomputable def optUpperSubGaussianVarProxy (X : Ω → ℝ) (P : Measure Ω) : ℝ≥0∞ :=
  ⨆ lam : {lam : ℝ // 0 < lam}, eRatioSubGaussian X P lam.1

/-- Optimal lower sub-Gaussian variance proxy `σ_{\mathrm{SG}-}^2(X) = σ_{\mathrm{SG}+}^2(-X)`
in `[0, ∞]`. -/
noncomputable def optLowerSubGaussianVarProxy (X : Ω → ℝ) (P : Measure Ω) : ℝ≥0∞ :=
  optUpperSubGaussianVarProxy (-X) P

/-- Optimal two-sided sub-Gaussian variance proxy `σ_{\mathrm{SG}}^2(X)` in `[0, ∞]`. -/
noncomputable def optSubGaussianVarProxy (X : Ω → ℝ) (P : Measure Ω) : ℝ≥0∞ :=
  ⨆ lam : {lam : ℝ // lam ≠ 0}, eRatioSubGaussian X P lam.1

theorem optUpperSubGaussianVarProxy_def (X : Ω → ℝ) (P : Measure Ω) :
    optUpperSubGaussianVarProxy X P =
      ⨆ lam : {lam : ℝ // 0 < lam}, eRatioSubGaussian X P lam.1 := rfl

theorem optLowerSubGaussianVarProxy_def (X : Ω → ℝ) (P : Measure Ω) :
    optLowerSubGaussianVarProxy X P = optUpperSubGaussianVarProxy (-X) P := rfl

theorem optSubGaussianVarProxy_def (X : Ω → ℝ) (P : Measure Ω) :
    optSubGaussianVarProxy X P =
      ⨆ lam : {lam : ℝ // lam ≠ 0}, eRatioSubGaussian X P lam.1 := rfl

@[simp, grind =]
theorem optLowerSubGaussianVarProxy_neg (X : Ω → ℝ) (P : Measure Ω) :
    optLowerSubGaussianVarProxy (-X) P = optUpperSubGaussianVarProxy X P := by
  simp [optLowerSubGaussianVarProxy_def]

@[simp, grind =]
theorem optUpperSubGaussianVarProxy_neg (X : Ω → ℝ) (P : Measure Ω) :
    optUpperSubGaussianVarProxy (-X) P = optLowerSubGaussianVarProxy X P := rfl

/-- Two-sided optimal sub-Gaussian variance proxy as the supremum of upper and lower proxies. -/
theorem optSubGaussianVarProxy_eq_sup (X : Ω → ℝ) (P : Measure Ω) :
    optSubGaussianVarProxy X P =
      optUpperSubGaussianVarProxy X P ⊔ optLowerSubGaussianVarProxy X P := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun ⟨lam, hlam⟩ ↦ ?_
    rcases lt_or_gt_of_ne hlam with hneg | hpos
    · refine le_sup_of_le_right ?_
      rw [optLowerSubGaussianVarProxy_def, optUpperSubGaussianVarProxy_def]
      have h_eq : eRatioSubGaussian X P lam = eRatioSubGaussian (-X) P (-lam) := by
        simpa using eRatioSubGaussian_neg_lam X P (-lam)
      rw [h_eq]
      exact le_iSup (fun (μ : {μ : ℝ // 0 < μ}) ↦ eRatioSubGaussian (-X) P μ.1)
        ⟨-lam, neg_pos.mpr hneg⟩
    · refine le_sup_of_le_left ?_
      exact le_iSup (fun (μ : {μ : ℝ // 0 < μ}) ↦ eRatioSubGaussian X P μ.1) ⟨lam, hpos⟩
  · refine sup_le ?_ ?_
    · refine iSup_le fun ⟨lam, hlam⟩ ↦ ?_
      exact le_iSup (fun (μ : {μ : ℝ // μ ≠ 0}) ↦ eRatioSubGaussian X P μ.1) ⟨lam, hlam.ne'⟩
    · refine iSup_le fun ⟨lam, hlam⟩ ↦ ?_
      rw [← eRatioSubGaussian_neg_lam]
      exact le_iSup (fun (μ : {μ : ℝ // μ ≠ 0}) ↦ eRatioSubGaussian X P μ.1)
        ⟨-lam, neg_ne_zero.mpr hlam.ne'⟩

@[simp, grind =]
theorem optSubGaussianVarProxy_neg (X : Ω → ℝ) (P : Measure Ω) :
    optSubGaussianVarProxy (-X) P = optSubGaussianVarProxy X P := by
  rw [optSubGaussianVarProxy_eq_sup, optSubGaussianVarProxy_eq_sup,
    optUpperSubGaussianVarProxy_neg, optLowerSubGaussianVarProxy_neg, sup_comm]

theorem optUpperSubGaussianVarProxy_congr_ae {X Y : Ω → ℝ} {P : Measure Ω} (hXY : X =ᵐ[P] Y) :
    optUpperSubGaussianVarProxy X P = optUpperSubGaussianVarProxy Y P := by
  simp only [optUpperSubGaussianVarProxy_def]
  congr 1 with ⟨lam, _⟩
  exact eRatioSubGaussian_congr_ae hXY lam

theorem optLowerSubGaussianVarProxy_congr_ae {X Y : Ω → ℝ} {P : Measure Ω} (hXY : X =ᵐ[P] Y) :
    optLowerSubGaussianVarProxy X P = optLowerSubGaussianVarProxy Y P :=
  optUpperSubGaussianVarProxy_congr_ae hXY.neg

theorem optSubGaussianVarProxy_congr_ae {X Y : Ω → ℝ} {P : Measure Ω} (hXY : X =ᵐ[P] Y) :
    optSubGaussianVarProxy X P = optSubGaussianVarProxy Y P := by
  rw [optSubGaussianVarProxy_eq_sup, optSubGaussianVarProxy_eq_sup,
    optUpperSubGaussianVarProxy_congr_ae hXY, optLowerSubGaussianVarProxy_congr_ae hXY]

theorem optUpperSubGaussianVarProxy_congr_identDistrib {X : Ω → ℝ} {Y : Ω' → ℝ}
    {P : Measure Ω} {Q : Measure Ω'} (hXY : IdentDistrib X Y P Q) :
    optUpperSubGaussianVarProxy X P = optUpperSubGaussianVarProxy Y Q := by
  simp only [optUpperSubGaussianVarProxy_def]
  congr 1 with ⟨lam, _⟩
  exact eRatioSubGaussian_congr_identDistrib hXY lam

theorem optLowerSubGaussianVarProxy_congr_identDistrib {X : Ω → ℝ} {Y : Ω' → ℝ}
    {P : Measure Ω} {Q : Measure Ω'} (hXY : IdentDistrib X Y P Q) :
    optLowerSubGaussianVarProxy X P = optLowerSubGaussianVarProxy Y Q :=
  optUpperSubGaussianVarProxy_congr_identDistrib hXY.neg

theorem optSubGaussianVarProxy_congr_identDistrib {X : Ω → ℝ} {Y : Ω' → ℝ}
    {P : Measure Ω} {Q : Measure Ω'} (hXY : IdentDistrib X Y P Q) :
    optSubGaussianVarProxy X P = optSubGaussianVarProxy Y Q := by
  rw [optSubGaussianVarProxy_eq_sup, optSubGaussianVarProxy_eq_sup,
    optUpperSubGaussianVarProxy_congr_identDistrib hXY,
    optLowerSubGaussianVarProxy_congr_identDistrib hXY]

/-- Translation invariance of the optimal upper sub-Gaussian variance proxy. -/
theorem optUpperSubGaussianVarProxy_add_const {X : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : Integrable X P) (c : ℝ) :
    optUpperSubGaussianVarProxy (fun ω ↦ X ω + c) P = optUpperSubGaussianVarProxy X P := by
  have hsub : (fun ω ↦ (X ω + c) - P[fun ω ↦ X ω + c]) = fun ω ↦ X ω - P[X] := by
    ext ω
    rw [integral_add hX (integrable_const c), integral_const, probReal_univ, one_smul]
    ring
  simp only [optUpperSubGaussianVarProxy_def, eRatioSubGaussian_def, hsub]

/-- Translation invariance of the optimal lower sub-Gaussian variance proxy. -/
theorem optLowerSubGaussianVarProxy_add_const {X : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : Integrable X P) (c : ℝ) :
    optLowerSubGaussianVarProxy (fun ω ↦ X ω + c) P = optLowerSubGaussianVarProxy X P := by
  rw [optLowerSubGaussianVarProxy_def, optLowerSubGaussianVarProxy_def]
  have hneg : (-(fun ω ↦ X ω + c)) = fun ω ↦ (-X) ω + (-c) := by
    ext ω
    dsimp
    ring
  rw [hneg]
  exact optUpperSubGaussianVarProxy_add_const hX.neg (-c)

/-- Translation invariance of the optimal two-sided sub-Gaussian variance proxy. -/
theorem optSubGaussianVarProxy_add_const {X : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : Integrable X P) (c : ℝ) :
    optSubGaussianVarProxy (fun ω ↦ X ω + c) P = optSubGaussianVarProxy X P := by
  rw [optSubGaussianVarProxy_eq_sup, optSubGaussianVarProxy_eq_sup,
    optUpperSubGaussianVarProxy_add_const hX c, optLowerSubGaussianVarProxy_add_const hX c]

private lemma eRatioSubGaussian_const_mul {a : ℝ} (ha : a ≠ 0) (X : Ω → ℝ) (P : Measure Ω)
    (lam : ℝ) :
    eRatioSubGaussian (fun ω ↦ a * X ω) P lam =
      ENNReal.ofReal (a ^ 2) * eRatioSubGaussian X P (a * lam) := by
  have hsub : (fun ω ↦ a * X ω - P[fun ω' ↦ a * X ω']) = fun ω ↦ a * (X ω - P[X]) := by
    ext ω
    rw [integral_const_mul]
    ring
  have he : eMgf (fun ω ↦ a * X ω - P[fun ω' ↦ a * X ω']) P lam =
      eMgf (fun ω ↦ X ω - P[X]) P (a * lam) := by
    rw [hsub, eMgf_const_mul]
  have ha2_ne : ENNReal.ofReal (a ^ 2) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact sq_pos_of_ne_zero ha
  by_cases htop : eMgf (fun ω ↦ X ω - P[X]) P (a * lam) = ⊤
  · simp only [eRatioSubGaussian_def, he, htop, ite_true]
    exact (ENNReal.mul_top ha2_ne).symm
  · simp only [eRatioSubGaussian_def, he, htop, ite_false]
    rw [← ENNReal.ofReal_mul (sq_nonneg a)]
    congr 1
    have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
    field_simp [ha2]

private lemma optUpperSubGaussianVarProxy_zero_fun (P : Measure Ω) [IsProbabilityMeasure P] :
    optUpperSubGaussianVarProxy (fun _ : Ω ↦ (0 : ℝ)) P = 0 := by
  simp [optUpperSubGaussianVarProxy_def, eRatioSubGaussian_def, eMgf_def]

/-- Positive homogeneity of degree `2` for the optimal upper sub-Gaussian variance proxy. -/
theorem optUpperSubGaussianVarProxy_const_mul_of_nonneg {a : ℝ} (ha : 0 ≤ a) (X : Ω → ℝ)
    (P : Measure Ω) [IsProbabilityMeasure P] :
    optUpperSubGaussianVarProxy (fun ω ↦ a * X ω) P =
      ENNReal.ofReal (a ^ 2) * optUpperSubGaussianVarProxy X P := by
  rcases ha.eq_or_lt with rfl | hpos
  · simpa using optUpperSubGaussianVarProxy_zero_fun P
  · simp only [optUpperSubGaussianVarProxy_def, ENNReal.mul_iSup]
    refine le_antisymm (iSup_le fun ⟨lam, hlam⟩ ↦ ?_) (iSup_le fun ⟨lam, hlam⟩ ↦ ?_)
    · rw [eRatioSubGaussian_const_mul hpos.ne']
      exact le_iSup (fun (μ : {μ : ℝ // 0 < μ}) ↦
        ENNReal.ofReal (a ^ 2) * eRatioSubGaussian X P μ.1) ⟨a * lam, mul_pos hpos hlam⟩
    · have hinv : a * (lam / a) = lam := mul_div_cancel₀ lam hpos.ne'
      have he := le_iSup (fun (μ : {μ : ℝ // 0 < μ}) ↦ eRatioSubGaussian (fun ω ↦ a * X ω) P μ.1)
        ⟨lam / a, div_pos hlam hpos⟩
      rwa [eRatioSubGaussian_const_mul hpos.ne', hinv] at he

/-- Positive homogeneity of degree `2` for the optimal lower sub-Gaussian variance proxy. -/
theorem optLowerSubGaussianVarProxy_const_mul_of_nonneg {a : ℝ} (ha : 0 ≤ a) (X : Ω → ℝ)
    (P : Measure Ω) [IsProbabilityMeasure P] :
    optLowerSubGaussianVarProxy (fun ω ↦ a * X ω) P =
      ENNReal.ofReal (a ^ 2) * optLowerSubGaussianVarProxy X P := by
  have hneg : (-(fun ω ↦ a * X ω)) = fun ω ↦ a * (-X) ω := by
    ext ω
    dsimp
    ring
  rw [optLowerSubGaussianVarProxy_def, optLowerSubGaussianVarProxy_def, hneg]
  exact optUpperSubGaussianVarProxy_const_mul_of_nonneg ha (-X) P

/-- Homogeneity of degree `2` for the optimal two-sided sub-Gaussian variance proxy. -/
theorem optSubGaussianVarProxy_const_mul (a : ℝ) (X : Ω → ℝ) (P : Measure Ω)
    [IsProbabilityMeasure P] :
    optSubGaussianVarProxy (fun ω ↦ a * X ω) P =
      ENNReal.ofReal (a ^ 2) * optSubGaussianVarProxy X P := by
  rcases eq_or_ne a 0 with rfl | ha
  · have h0 : (fun ω ↦ (0 : ℝ) * X ω) = fun _ ↦ (0 : ℝ) := by
      ext
      simp
    have hneg : (-(fun _ : Ω ↦ (0 : ℝ))) = fun _ ↦ (0 : ℝ) := by
      ext
      simp
    rw [optSubGaussianVarProxy_eq_sup, h0, optLowerSubGaussianVarProxy_def, hneg,
      optUpperSubGaussianVarProxy_zero_fun]
    simp
  · simp only [optSubGaussianVarProxy_def, ENNReal.mul_iSup]
    refine le_antisymm (iSup_le fun ⟨lam, hlam⟩ ↦ ?_) (iSup_le fun ⟨lam, hlam⟩ ↦ ?_)
    · rw [eRatioSubGaussian_const_mul ha]
      exact le_iSup (fun (μ : {μ : ℝ // μ ≠ 0}) ↦
        ENNReal.ofReal (a ^ 2) * eRatioSubGaussian X P μ.1) ⟨a * lam, mul_ne_zero ha hlam⟩
    · have hinv : a * (lam / a) = lam := mul_div_cancel₀ lam ha
      have he := le_iSup (fun (μ : {μ : ℝ // μ ≠ 0}) ↦ eRatioSubGaussian (fun ω ↦ a * X ω) P μ.1)
        ⟨lam / a, div_ne_zero hlam ha⟩
      rwa [eRatioSubGaussian_const_mul ha, hinv] at he

/-- An integrable random variable satisfies `σ_{\mathrm{SG}+}^2(X) ≤ v` if and only if it has
upper sub-Gaussian MGF with variance proxy `v`. -/
theorem optUpperSubGaussianVarProxy_le_coe_iff {X : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : Integrable X P) (v : ℝ≥0) :
    optUpperSubGaussianVarProxy X P ≤ (v : ℝ≥0∞) ↔ HasUpperSubGaussianMGF X v P := by
  rw [optUpperSubGaussianVarProxy_def, iSup_le_iff, Subtype.forall, hasUpperSubGaussianMGF_iff]
  constructor
  · intro h
    refine ⟨hX, fun lam hlam ↦ ?_, fun lam hlam ↦ ?_⟩
    · rcases hlam.eq_or_lt with rfl | hpos
      · simp
      · exact ((eRatioSubGaussian_le_coe_iff hX hpos.ne' v).mp (h lam hpos)).1
    · rcases hlam.eq_or_lt with rfl | hpos
      · simp
      · exact ((eRatioSubGaussian_le_coe_iff hX hpos.ne' v).mp (h lam hpos)).2
  · rintro ⟨_, hint, hmgf⟩ lam hlam
    exact (eRatioSubGaussian_le_coe_iff hX hlam.ne' v).mpr ⟨hint lam hlam.le, hmgf lam hlam.le⟩

/-- An integrable random variable satisfies `σ_{\mathrm{SG}-}^2(X) ≤ v` if and only if it has
lower sub-Gaussian MGF with variance proxy `v`. -/
theorem optLowerSubGaussianVarProxy_le_coe_iff {X : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : Integrable X P) (v : ℝ≥0) :
    optLowerSubGaussianVarProxy X P ≤ (v : ℝ≥0∞) ↔ HasLowerSubGaussianMGF X v P := by
  rw [optLowerSubGaussianVarProxy_def, hasLowerSubGaussianMGF_iff]
  exact optUpperSubGaussianVarProxy_le_coe_iff hX.neg v

/-- An integrable random variable satisfies `σ_{\mathrm{SG}}^2(X) ≤ v` if and only if it has
two-sided sub-Gaussian MGF with variance proxy `v`. -/
theorem optSubGaussianVarProxy_le_coe_iff {X : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : Integrable X P) (v : ℝ≥0) :
    optSubGaussianVarProxy X P ≤ (v : ℝ≥0∞) ↔ HasTwoSidedSubGaussianMGF X v P := by
  rw [optSubGaussianVarProxy_eq_sup, sup_le_iff, hasTwoSidedSubGaussianMGF_iff,
    optUpperSubGaussianVarProxy_le_coe_iff hX v, optLowerSubGaussianVarProxy_le_coe_iff hX v]

/-- An integrable random variable is upper sub-Gaussian if and only if its optimal upper
sub-Gaussian variance proxy is finite. -/
theorem isUpperSubGaussian_iff_optUpperSubGaussianVarProxy_lt_top {X : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : Integrable X P) :
    IsUpperSubGaussian X P ↔ optUpperSubGaussianVarProxy X P < ⊤ := by
  rw [isUpperSubGaussian_iff]
  constructor
  · rintro ⟨v, hv⟩
    exact ((optUpperSubGaussianVarProxy_le_coe_iff hX v).mpr hv).trans_lt ENNReal.coe_lt_top
  · intro hlt
    refine ⟨(optUpperSubGaussianVarProxy X P).toNNReal,
      (optUpperSubGaussianVarProxy_le_coe_iff hX _).mp ?_⟩
    rw [ENNReal.coe_toNNReal hlt.ne]

/-- An integrable random variable is lower sub-Gaussian if and only if its optimal lower
sub-Gaussian variance proxy is finite. -/
theorem isLowerSubGaussian_iff_optLowerSubGaussianVarProxy_lt_top {X : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : Integrable X P) :
    IsLowerSubGaussian X P ↔ optLowerSubGaussianVarProxy X P < ⊤ := by
  rw [isLowerSubGaussian_iff, optLowerSubGaussianVarProxy_def]
  exact isUpperSubGaussian_iff_optUpperSubGaussianVarProxy_lt_top hX.neg

/-- An integrable random variable is two-sided sub-Gaussian if and only if its optimal
sub-Gaussian variance proxy is finite. -/
theorem isTwoSidedSubGaussian_iff_optSubGaussianVarProxy_lt_top {X : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : Integrable X P) :
    IsTwoSidedSubGaussian X P ↔ optSubGaussianVarProxy X P < ⊤ := by
  rw [isTwoSidedSubGaussian_iff_isUpperSubGaussian_and_isLowerSubGaussian,
    optSubGaussianVarProxy_eq_sup, sup_lt_iff,
    isUpperSubGaussian_iff_optUpperSubGaussianVarProxy_lt_top hX,
    isLowerSubGaussian_iff_optLowerSubGaussianVarProxy_lt_top hX]

/-- The optimal upper sub-Gaussian variance proxy is bounded above by the two-sided proxy. -/
theorem optUpperSubGaussianVarProxy_le_optSubGaussianVarProxy (X : Ω → ℝ) (P : Measure Ω) :
    optUpperSubGaussianVarProxy X P ≤ optSubGaussianVarProxy X P := by
  rw [optSubGaussianVarProxy_eq_sup]
  exact le_sup_left

/-- The optimal lower sub-Gaussian variance proxy is bounded above by the two-sided proxy. -/
theorem optLowerSubGaussianVarProxy_le_optSubGaussianVarProxy (X : Ω → ℝ) (P : Measure Ω) :
    optLowerSubGaussianVarProxy X P ≤ optSubGaussianVarProxy X P := by
  rw [optSubGaussianVarProxy_eq_sup]
  exact le_sup_right

/-- An upper sub-Gaussian random variable attains its optimal upper sub-Gaussian variance proxy. -/
theorem hasUpperSubGaussianMGF_optUpperSubGaussianVarProxy {X : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (h : IsUpperSubGaussian X P) :
    HasUpperSubGaussianMGF X (optUpperSubGaussianVarProxy X P).toNNReal P := by
  have hlt := (isUpperSubGaussian_iff_optUpperSubGaussianVarProxy_lt_top h.integrable).mp h
  refine (optUpperSubGaussianVarProxy_le_coe_iff h.integrable _).mp ?_
  rw [ENNReal.coe_toNNReal hlt.ne]

/-- A lower sub-Gaussian random variable attains its optimal lower sub-Gaussian variance proxy. -/
theorem hasLowerSubGaussianMGF_optLowerSubGaussianVarProxy {X : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (h : IsLowerSubGaussian X P) :
    HasLowerSubGaussianMGF X (optLowerSubGaussianVarProxy X P).toNNReal P := by
  rw [optLowerSubGaussianVarProxy_def, hasLowerSubGaussianMGF_iff]
  exact hasUpperSubGaussianMGF_optUpperSubGaussianVarProxy (isLowerSubGaussian_iff.mp h)

/-- A two-sided sub-Gaussian random variable attains its optimal sub-Gaussian variance proxy. -/
theorem hasTwoSidedSubGaussianMGF_optSubGaussianVarProxy {X : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (h : IsTwoSidedSubGaussian X P) :
    HasTwoSidedSubGaussianMGF X (optSubGaussianVarProxy X P).toNNReal P := by
  have hlt := (isTwoSidedSubGaussian_iff_optSubGaussianVarProxy_lt_top h.integrable).mp h
  refine (optSubGaussianVarProxy_le_coe_iff h.integrable _).mp ?_
  rw [ENNReal.coe_toNNReal hlt.ne]

end OptimalSubGaussianVarProxy

/-! ### Comparison between sub-Gaussian and sub-Poisson classes -/

section SubGaussianComparison

variable {Ω : Type*} [MeasurableSpace Ω]

/-- An upper sub-Gaussian MGF implies an upper sub-Poisson MGF with the same variance proxy. -/
theorem HasUpperSubGaussianMGF.hasUpperSubPoissonMGF {X : Ω → ℝ} {v : ℝ≥0} {P : Measure Ω}
    (h : HasUpperSubGaussianMGF X v P) : HasUpperSubPoissonMGF X v P where
  integrable := h.integrable
  integrable_exp_mul := h.integrable_exp_mul
  mgf_le lam hlam := (h.mgf_le lam hlam).trans <| Real.exp_le_exp.mpr <| by
    have hmul : (v : ℝ) * lam ^ 2 / 2 = (v : ℝ) * (lam ^ 2 / 2) := by ring
    rw [hmul]
    exact mul_le_mul_of_nonneg_left (sq_div_two_le_bennettPhi hlam) v.coe_nonneg

/-- A lower sub-Gaussian MGF implies a lower sub-Poisson MGF with the same variance proxy. -/
theorem HasLowerSubGaussianMGF.hasLowerSubPoissonMGF {X : Ω → ℝ} {v : ℝ≥0} {P : Measure Ω}
    (h : HasLowerSubGaussianMGF X v P) : HasLowerSubPoissonMGF X v P :=
  HasUpperSubGaussianMGF.hasUpperSubPoissonMGF h

/-- A two-sided sub-Gaussian MGF implies a two-sided sub-Poisson MGF with the same variance
proxy. -/
theorem HasTwoSidedSubGaussianMGF.hasSubPoissonMGF {X : Ω → ℝ} {v : ℝ≥0} {P : Measure Ω}
    (h : HasTwoSidedSubGaussianMGF X v P) : HasSubPoissonMGF X v P :=
  ⟨h.upper.hasUpperSubPoissonMGF, HasLowerSubGaussianMGF.hasLowerSubPoissonMGF h.lower⟩

/-- If `X - E[X]` has a Mathlib `HasSubgaussianMGF` with parameter `v`, then `X` has a two-sided
sub-Poisson MGF with variance proxy `v`. -/
theorem hasSubPoissonMGF_of_hasSubgaussianMGF {X : Ω → ℝ} {v : ℝ≥0} {P : Measure Ω}
    [IsProbabilityMeasure P]
    (h : ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ X ω - P[X]) v P) :
    HasSubPoissonMGF X v P :=
  (hasTwoSidedSubGaussianMGF_iff_hasSubgaussianMGF.mpr h).hasSubPoissonMGF

private lemma eRatioSubPoisson_le_eRatioSubGaussian (X : Ω → ℝ) (P : Measure Ω) {lam : ℝ}
    (hlam : lam ≠ 0) :
    eRatioSubPoisson X P lam ≤ eRatioSubGaussian X P lam := by
  by_cases htop : eMgf (fun ω ↦ X ω - P[X]) P lam = ⊤
  · simp [eRatioSubPoisson_def, eRatioSubGaussian_def, htop]
  · simp only [eRatioSubPoisson_def, eRatioSubGaussian_def, htop, ite_false]
    set r : ℝ := Real.log (eMgf (fun ω ↦ X ω - P[X]) P lam).toReal
    have hden_sg : 0 < lam ^ 2 / 2 := by positivity
    have hden_sp : 0 < ProbabilityTheory.bennettPhi |lam| :=
      ProbabilityTheory.bennettPhi_pos (abs_ne_zero.mpr hlam)
    have hden_le : lam ^ 2 / 2 ≤ ProbabilityTheory.bennettPhi |lam| := by
      have h := sq_div_two_le_bennettPhi (abs_nonneg lam)
      rwa [sq_abs] at h
    rcases le_total r 0 with hr | hr
    · have h1 : r / ProbabilityTheory.bennettPhi |lam| ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hr hden_sp.le
      rw [ENNReal.ofReal_eq_zero.mpr h1]
      exact zero_le
    · exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left hr hden_sg hden_le)

/-- Quantitative comparison for upper variance proxies:
`σ_{\mathrm{SP}+}^2(X) ≤ σ_{\mathrm{SG}+}^2(X)`. -/
theorem optUpperSubPoissonVarProxy_le_optUpperSubGaussianVarProxy (X : Ω → ℝ) (P : Measure Ω) :
    optUpperSubPoissonVarProxy X P ≤ optUpperSubGaussianVarProxy X P := by
  rw [optUpperSubPoissonVarProxy_def, optUpperSubGaussianVarProxy_def]
  refine iSup_le fun ⟨lam, hlam⟩ ↦ ?_
  exact (eRatioSubPoisson_le_eRatioSubGaussian X P hlam.ne').trans
    (le_iSup (fun (μ : {μ : ℝ // 0 < μ}) ↦ eRatioSubGaussian X P μ.1) ⟨lam, hlam⟩)

/-- Quantitative comparison for lower variance proxies:
`σ_{\mathrm{SP}-}^2(X) ≤ σ_{\mathrm{SG}-}^2(X)`. -/
theorem optLowerSubPoissonVarProxy_le_optLowerSubGaussianVarProxy (X : Ω → ℝ) (P : Measure Ω) :
    optLowerSubPoissonVarProxy X P ≤ optLowerSubGaussianVarProxy X P :=
  optUpperSubPoissonVarProxy_le_optUpperSubGaussianVarProxy (-X) P

/-- Quantitative comparison for two-sided variance proxies:
`σ_{\mathrm{SP}}^2(X) ≤ σ_{\mathrm{SG}}^2(X)`. -/
theorem optSubPoissonVarProxy_le_optSubGaussianVarProxy (X : Ω → ℝ) (P : Measure Ω) :
    optSubPoissonVarProxy X P ≤ optSubGaussianVarProxy X P := by
  rw [optSubPoissonVarProxy_eq_sup, optSubGaussianVarProxy_eq_sup]
  exact sup_le_sup (optUpperSubPoissonVarProxy_le_optUpperSubGaussianVarProxy X P)
    (optLowerSubPoissonVarProxy_le_optLowerSubGaussianVarProxy X P)

/-- Every upper sub-Gaussian random variable is upper sub-Poisson. -/
theorem IsUpperSubGaussian.isUpperSubPoisson {X : Ω → ℝ} {P : Measure Ω}
    (h : IsUpperSubGaussian X P) : IsUpperSubPoisson X P :=
  let ⟨v, hv⟩ := h
  ⟨v, hv.hasUpperSubPoissonMGF⟩

/-- Every lower sub-Gaussian random variable is lower sub-Poisson. -/
theorem IsLowerSubGaussian.isLowerSubPoisson {X : Ω → ℝ} {P : Measure Ω}
    (h : IsLowerSubGaussian X P) : IsLowerSubPoisson X P :=
  IsUpperSubGaussian.isUpperSubPoisson h

/-- Every two-sided sub-Gaussian random variable is sub-Poisson. -/
theorem IsTwoSidedSubGaussian.isSubPoisson {X : Ω → ℝ} {P : Measure Ω}
    (h : IsTwoSidedSubGaussian X P) : IsSubPoisson X P :=
  let ⟨v, hv⟩ := h
  ⟨v, hv.hasSubPoissonMGF⟩

end SubGaussianComparison

/-! ### Bounded random variables and independent bounded multipliers -/

section BoundedRandomVariables

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Hoeffding-type two-sided sub-Gaussian MGF bound for a.s. interval-bounded random variables. -/
theorem hasTwoSidedSubGaussianMGF_of_ae_mem_Icc {X : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {a b : ℝ} (hX : AEMeasurable X P)
    (hb : ∀ᵐ ω ∂P, X ω ∈ Set.Icc a b) :
    HasTwoSidedSubGaussianMGF X ⟨(b - a) ^ 2 / 4, by positivity⟩ P := by
  have hsg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc hX hb
  have hv : ((‖b - a‖₊ / 2) ^ 2 : ℝ≥0) = ⟨(b - a) ^ 2 / 4, by positivity⟩ := by
    ext
    simp only [NNReal.coe_pow, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_ofNat]
    rw [div_pow, sq_abs]
    norm_num
    rfl
  rw [hv] at hsg
  exact hasTwoSidedSubGaussianMGF_iff_hasSubgaussianMGF.mpr hsg

/-- Hoeffding-type sub-Gaussian optimal variance proxy bound for a.s. interval-bounded random
variables. -/
theorem optSubGaussianVarProxy_le_of_ae_mem_Icc {X : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {a b : ℝ} (hX : AEMeasurable X P)
    (hb : ∀ᵐ ω ∂P, X ω ∈ Set.Icc a b) :
    optSubGaussianVarProxy X P ≤ ENNReal.ofReal ((b - a) ^ 2 / 4) := by
  have hsg := hasTwoSidedSubGaussianMGF_of_ae_mem_Icc hX hb
  have hle := (optSubGaussianVarProxy_le_coe_iff hsg.integrable _).mpr hsg
  exact hle.trans_eq ENNReal.ofReal_coe_nnreal.symm

/-- If `a ≤ X ≤ b` almost surely on a probability space, then `X` has sub-Poisson MGF with
variance proxy `(b - a) ^ 2 / 4`. -/
theorem hasSubPoissonMGF_of_ae_mem_Icc {X : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {a b : ℝ} (hX : AEMeasurable X P) (hb : ∀ᵐ ω ∂P, X ω ∈ Set.Icc a b) :
    HasSubPoissonMGF X ⟨(b - a) ^ 2 / 4, by positivity⟩ P :=
  (hasTwoSidedSubGaussianMGF_of_ae_mem_Icc hX hb).hasSubPoissonMGF

/-- If `a ≤ X ≤ b` almost surely on a probability space, then `X` is sub-Poisson. -/
theorem isSubPoisson_of_ae_mem_Icc {X : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {a b : ℝ} (hX : AEMeasurable X P) (hb : ∀ᵐ ω ∂P, X ω ∈ Set.Icc a b) :
    IsSubPoisson X P :=
  ⟨_, hasSubPoissonMGF_of_ae_mem_Icc hX hb⟩

/-- If `a ≤ X ≤ b` almost surely on a probability space, then
`σ_{\mathrm{SP}}^2(X) ≤ (b - a) ^ 2 / 4`. -/
theorem optSubPoissonVarProxy_le_of_ae_mem_Icc {X : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {a b : ℝ} (hX : AEMeasurable X P) (hb : ∀ᵐ ω ∂P, X ω ∈ Set.Icc a b) :
    optSubPoissonVarProxy X P ≤ ENNReal.ofReal ((b - a) ^ 2 / 4) :=
  (optSubPoissonVarProxy_le_optSubGaussianVarProxy X P).trans
    (optSubGaussianVarProxy_le_of_ae_mem_Icc hX hb)

/-- If `0 ≤ X ≤ 1` almost surely on a probability space, then `X` has sub-Poisson MGF with
variance proxy `E[X]`. -/
theorem hasSubPoissonMGF_of_ae_mem_Icc_zero_one {X : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hb : ∀ᵐ ω ∂P, X ω ∈ Set.Icc (0 : ℝ) 1) :
    HasSubPoissonMGF X ⟨P[X], integral_nonneg_of_ae (hb.mono fun _ h ↦ h.1)⟩ P := by
  have hX_int : Integrable X P := Integrable.of_mem_Icc 0 1 hX hb
  have hmean_nonneg : 0 ≤ P[X] := integral_nonneg_of_ae (hb.mono fun _ h ↦ h.1)
  refine hasSubPoissonMGF_iff_abs.mpr ⟨hX_int, fun lam ↦ ?_, fun lam ↦ ?_⟩
  · have hb_sub : ∀ᵐ ω ∂P, X ω - P[X] ∈ Set.Icc (-P[X]) (1 - P[X]) :=
      hb.mono fun ω ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith⟩
    exact integrable_exp_mul_of_mem_Icc (hX.sub_const _) hb_sub
  · have h_pt : ∀ᵐ ω ∂P, Real.exp (lam * X ω) ≤ 1 + X ω * (Real.exp lam - 1) := by
      filter_upwards [hb] with ω ⟨h0, h1⟩
      have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ lam)
        (sub_nonneg.mpr h1) h0 (by ring)
      simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
      rw [mul_comm (X ω) lam] at hconv
      linarith
    have hint_exp : Integrable (fun ω ↦ Real.exp (lam * X ω)) P :=
      integrable_exp_mul_of_mem_Icc hX hb
    have hint_lin : Integrable (fun ω ↦ 1 + X ω * (Real.exp lam - 1)) P :=
      (integrable_const 1).add (hX_int.mul_const (Real.exp lam - 1))
    have hmgf_X : mgf X P lam ≤ 1 + P[X] * (Real.exp lam - 1) := by
      calc
        mgf X P lam ≤ ∫ ω, (1 + X ω * (Real.exp lam - 1)) ∂P :=
          integral_mono_ae hint_exp hint_lin h_pt
        _ = 1 + P[X] * (Real.exp lam - 1) := by
          rw [integral_add (integrable_const 1) (hX_int.mul_const _), integral_const,
            probReal_univ, one_smul, integral_mul_const]
    have hexp_1 : 1 + P[X] * (Real.exp lam - 1) ≤ Real.exp (P[X] * (Real.exp lam - 1)) := by
      linarith [Real.add_one_le_exp (P[X] * (Real.exp lam - 1))]
    have hmgf_sub : mgf (fun ω ↦ X ω - P[X]) P lam = Real.exp (-lam * P[X]) * mgf X P lam := by
      rw [mgf, mgf, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      dsimp only
      rw [← Real.exp_add]
      exact congrArg Real.exp (by ring)
    calc
      mgf (fun ω ↦ X ω - P[X]) P lam = Real.exp (-lam * P[X]) * mgf X P lam := hmgf_sub
      _ ≤ Real.exp (-lam * P[X]) * Real.exp (P[X] * (Real.exp lam - 1)) :=
          mul_le_mul_of_nonneg_left (hmgf_X.trans hexp_1) (Real.exp_pos _).le
      _ = Real.exp (P[X] * ProbabilityTheory.bennettPhi lam) := by
          rw [← Real.exp_add, ProbabilityTheory.bennettPhi_def]
          congr 1
          ring
      _ ≤ Real.exp (P[X] * ProbabilityTheory.bennettPhi |lam|) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (bennettPhi_le_bennettPhi_abs lam)
            hmean_nonneg)

/-- If `0 ≤ X ≤ 1` almost surely on a probability space, then `X` is sub-Poisson. -/
theorem isSubPoisson_of_ae_mem_Icc_zero_one {X : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hb : ∀ᵐ ω ∂P, X ω ∈ Set.Icc (0 : ℝ) 1) : IsSubPoisson X P :=
  ⟨_, hasSubPoissonMGF_of_ae_mem_Icc_zero_one hX hb⟩

/-- If `0 ≤ X ≤ 1` almost surely on a probability space, then `σ_{\mathrm{SP}}^2(X) ≤ E[X]`. -/
theorem optSubPoissonVarProxy_le_integral_of_ae_mem_Icc_zero_one {X : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hb : ∀ᵐ ω ∂P, X ω ∈ Set.Icc (0 : ℝ) 1) :
    optSubPoissonVarProxy X P ≤ ENNReal.ofReal P[X] := by
  have hsp := hasSubPoissonMGF_of_ae_mem_Icc_zero_one hX hb
  have hle := (optSubPoissonVarProxy_le_coe_iff hsp.integrable _).mpr hsp
  exact hle.trans_eq ENNReal.ofReal_coe_nnreal.symm

/-- If `X ∈ L²(P)` satisfies `X ≤ 1` almost surely on a probability space, then `X` has upper
sub-Poisson MGF with variance proxy `E[X ^ 2]`. -/
theorem hasUpperSubPoissonMGF_of_ae_le_one {X : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : MemLp X 2 P) (hb : ∀ᵐ ω ∂P, X ω ≤ 1) :
    HasUpperSubPoissonMGF X ⟨∫ ω, X ω ^ 2 ∂P, integral_nonneg fun _ ↦ sq_nonneg _⟩ P := by
  have hXi : Integrable X P := hX.integrable one_le_two
  have hX2 : Integrable (fun ω ↦ X ω ^ 2) P := hX.integrable_sq
  refine ⟨hXi, fun lam hlam ↦ ?_, fun lam hlam ↦ ?_⟩
  · refine integrable_exp_mul_of_le lam (1 - P[X]) hlam (hXi.aemeasurable.sub_const _) ?_
    filter_upwards [hb] with ω hω
    linarith
  · have h_pt : ∀ᵐ ω ∂P,
        Real.exp (lam * X ω) ≤ 1 + lam * X ω + ProbabilityTheory.bennettPhi lam * X ω ^ 2 := by
      filter_upwards [hb] with ω hω
      simpa using ProbabilityTheory.exp_mul_le_one_add_mul_add_bennettPhi zero_lt_one hlam hω
    have hint1 : Integrable (fun ω ↦ 1 + lam * X ω) P :=
      (integrable_const 1).add (hXi.const_mul lam)
    have hint_rhs : Integrable (fun ω ↦ 1 + lam * X ω +
        ProbabilityTheory.bennettPhi lam * X ω ^ 2) P :=
      hint1.add (hX2.const_mul _)
    have hint_exp : Integrable (fun ω ↦ Real.exp (lam * X ω)) P :=
      integrable_exp_mul_of_le lam 1 hlam hXi.aemeasurable hb
    have hmgf_X : mgf X P lam ≤
        1 + lam * P[X] + ProbabilityTheory.bennettPhi lam * ∫ ω, X ω ^ 2 ∂P := by
      calc
        mgf X P lam ≤ ∫ ω, (1 + lam * X ω + ProbabilityTheory.bennettPhi lam * X ω ^ 2) ∂P :=
          integral_mono_ae hint_exp hint_rhs h_pt
        _ = 1 + lam * P[X] + ProbabilityTheory.bennettPhi lam * ∫ ω, X ω ^ 2 ∂P := by
          rw [integral_add hint1 (hX2.const_mul _),
            integral_add (integrable_const 1) (hXi.const_mul lam),
            integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul]
    have hexp_1 : 1 + lam * P[X] + ProbabilityTheory.bennettPhi lam * ∫ ω, X ω ^ 2 ∂P ≤
        Real.exp (lam * P[X] + ProbabilityTheory.bennettPhi lam * ∫ ω, X ω ^ 2 ∂P) := by
      linarith [Real.add_one_le_exp
        (lam * P[X] + ProbabilityTheory.bennettPhi lam * ∫ ω, X ω ^ 2 ∂P)]
    have hmgf_sub : mgf (fun ω ↦ X ω - P[X]) P lam = Real.exp (-lam * P[X]) * mgf X P lam := by
      rw [mgf, mgf, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      dsimp only
      rw [← Real.exp_add]
      exact congrArg Real.exp (by ring)
    calc
      mgf (fun ω ↦ X ω - P[X]) P lam = Real.exp (-lam * P[X]) * mgf X P lam := hmgf_sub
      _ ≤ Real.exp (-lam * P[X]) *
            Real.exp (lam * P[X] + ProbabilityTheory.bennettPhi lam * ∫ ω, X ω ^ 2 ∂P) :=
          mul_le_mul_of_nonneg_left (hmgf_X.trans hexp_1) (Real.exp_pos _).le
      _ = Real.exp ((∫ ω, X ω ^ 2 ∂P) * ProbabilityTheory.bennettPhi lam) := by
          rw [← Real.exp_add]
          congr 1
          ring

/-- If `X ∈ L²(P)` satisfies `X ≤ 1` almost surely on a probability space, then `X` is upper
sub-Poisson. -/
theorem isUpperSubPoisson_of_ae_le_one {X : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : MemLp X 2 P) (hb : ∀ᵐ ω ∂P, X ω ≤ 1) : IsUpperSubPoisson X P :=
  ⟨_, hasUpperSubPoissonMGF_of_ae_le_one hX hb⟩

/-- If `X ∈ L²(P)` satisfies `X ≤ 1` almost surely on a probability space, then
`σ_{\mathrm{SP}+}^2(X) ≤ E[X ^ 2]`. -/
theorem optUpperSubPoissonVarProxy_le_integral_sq_of_ae_le_one {X : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : MemLp X 2 P) (hb : ∀ᵐ ω ∂P, X ω ≤ 1) :
    optUpperSubPoissonVarProxy X P ≤ ENNReal.ofReal (∫ ω, X ω ^ 2 ∂P) := by
  have hsp := hasUpperSubPoissonMGF_of_ae_le_one hX hb
  have hle := (optUpperSubPoissonVarProxy_le_coe_iff (hX.integrable one_le_two) _).mpr hsp
  exact hle.trans_eq ENNReal.ofReal_coe_nnreal.symm

/-- Extended-real bound without an `L²(P)` assumption: if `X` is integrable and `X ≤ 1` almost
surely on a probability space, then `σ_{\mathrm{SP}+}^2(X) ≤ ∫⁻ ω, ofReal (X ω ^ 2) ∂P`. -/
theorem optUpperSubPoissonVarProxy_le_lintegral_sq_of_ae_le_one {X : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : Integrable X P) (hb : ∀ᵐ ω ∂P, X ω ≤ 1) :
    optUpperSubPoissonVarProxy X P ≤ ∫⁻ ω, ENNReal.ofReal (X ω ^ 2) ∂P := by
  by_cases htop : (∫⁻ ω, ENNReal.ofReal (X ω ^ 2) ∂P) = ⊤
  · rw [htop]
    exact le_top
  · have hlt : (∫⁻ ω, ENNReal.ofReal (X ω ^ 2) ∂P) < ⊤ := lt_top_iff_ne_top.mpr htop
    have hX2_int : Integrable (fun ω ↦ X ω ^ 2) P :=
      ⟨hX.aestronglyMeasurable.pow 2,
        (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ sq_nonneg _)).mpr hlt⟩
    have hmem : MemLp X 2 P := (memLp_two_iff_integrable_sq hX.aestronglyMeasurable).mpr hX2_int
    calc
      optUpperSubPoissonVarProxy X P ≤ ENNReal.ofReal (∫ ω, X ω ^ 2 ∂P) :=
        optUpperSubPoissonVarProxy_le_integral_sq_of_ae_le_one hmem hb
      _ = ∫⁻ ω, ENNReal.ofReal (X ω ^ 2) ∂P :=
        ofReal_integral_eq_lintegral_ofReal hX2_int (ae_of_all _ fun _ ↦ sq_nonneg _)

/-- If `|X| ≤ 1` almost surely on a probability space, then `X` has sub-Poisson MGF with variance
proxy `E[X ^ 2]`. -/
theorem hasSubPoissonMGF_of_ae_abs_le_one {X : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hb : ∀ᵐ ω ∂P, |X ω| ≤ 1) :
    HasSubPoissonMGF X ⟨∫ ω, X ω ^ 2 ∂P, integral_nonneg fun _ ↦ sq_nonneg _⟩ P := by
  have hmem : MemLp X 2 P :=
    MemLp.of_bound hX.aestronglyMeasurable 1 (by simpa [Real.norm_eq_abs] using hb)
  have hb_pos : ∀ᵐ ω ∂P, X ω ≤ 1 := hb.mono fun _ h ↦ (abs_le.mp h).2
  have hb_neg : ∀ᵐ ω ∂P, (-X) ω ≤ 1 := hb.mono fun _ h ↦ by
    have h1 := (abs_le.mp h).1
    dsimp
    linarith
  have hu := hasUpperSubPoissonMGF_of_ae_le_one hmem hb_pos
  have hl := hasUpperSubPoissonMGF_of_ae_le_one hmem.neg hb_neg
  have hsq : (⟨∫ ω, (-X) ω ^ 2 ∂P, integral_nonneg fun _ ↦ sq_nonneg _⟩ : ℝ≥0) =
      ⟨∫ ω, X ω ^ 2 ∂P, integral_nonneg fun _ ↦ sq_nonneg _⟩ := by
    ext
    simp only [Pi.neg_apply, neg_sq]
  rw [hsq] at hl
  exact ⟨hu, hl⟩

/-- If `|X| ≤ 1` almost surely on a probability space, then `X` is sub-Poisson. -/
theorem isSubPoisson_of_ae_abs_le_one {X : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hb : ∀ᵐ ω ∂P, |X ω| ≤ 1) : IsSubPoisson X P :=
  ⟨_, hasSubPoissonMGF_of_ae_abs_le_one hX hb⟩

/-- If `|X| ≤ 1` almost surely on a probability space, then `σ_{\mathrm{SP}}^2(X) ≤ E[X ^ 2]`. -/
theorem optSubPoissonVarProxy_le_integral_sq_of_ae_abs_le_one {X : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hb : ∀ᵐ ω ∂P, |X ω| ≤ 1) :
    optSubPoissonVarProxy X P ≤ ENNReal.ofReal (∫ ω, X ω ^ 2 ∂P) := by
  have hsp := hasSubPoissonMGF_of_ae_abs_le_one hX hb
  have hle := (optSubPoissonVarProxy_le_coe_iff hsp.integrable _).mpr hsp
  exact hle.trans_eq ENNReal.ofReal_coe_nnreal.symm

/-- Centered equality in `[0, ∞]`: if `X` is integrable with `E[X] = 0` and `X ≤ 1` a.s., then
`σ_{\mathrm{SP}+}^2(X) = ∫⁻ ω, ofReal (X ω ^ 2) ∂P`. -/
theorem optUpperSubPoissonVarProxy_eq_lintegral_sq_of_ae_le_one {X : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : Integrable X P) (hmean : P[X] = 0)
    (hb : ∀ᵐ ω ∂P, X ω ≤ 1) :
    optUpperSubPoissonVarProxy X P = ∫⁻ ω, ENNReal.ofReal (X ω ^ 2) ∂P := by
  refine le_antisymm (optUpperSubPoissonVarProxy_le_lintegral_sq_of_ae_le_one hX hb) ?_
  have hevar := evariance_le_optUpperSubPoissonVarProxy hX
  rw [ProbabilityTheory.evariance_eq_lintegral_ofReal] at hevar
  simpa [hmean] using hevar

/-- Centered equality in `L²(P)`: if `X ∈ L²(P)` has `E[X] = 0` and `X ≤ 1` a.s., then
`σ_{\mathrm{SP}+}^2(X) = ofReal (E[X ^ 2])`. -/
theorem optUpperSubPoissonVarProxy_eq_integral_sq_of_ae_le_one {X : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : MemLp X 2 P) (hmean : P[X] = 0) (hb : ∀ᵐ ω ∂P, X ω ≤ 1) :
    optUpperSubPoissonVarProxy X P = ENNReal.ofReal (∫ ω, X ω ^ 2 ∂P) := by
  refine le_antisymm (optUpperSubPoissonVarProxy_le_integral_sq_of_ae_le_one hX hb) ?_
  have hvar := ofReal_variance_le_optUpperSubPoissonVarProxy (hX.integrable one_le_two)
  rwa [ProbabilityTheory.variance_of_integral_eq_zero hX.aemeasurable hmean] at hvar

/-- Centered equality under `|X| ≤ 1` a.s.: `σ_{\mathrm{SP}+}^2(X) = ofReal (E[X ^ 2])`. -/
theorem optUpperSubPoissonVarProxy_eq_integral_sq_of_ae_abs_le_one {X : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hmean : P[X] = 0)
    (hb : ∀ᵐ ω ∂P, |X ω| ≤ 1) :
    optUpperSubPoissonVarProxy X P = ENNReal.ofReal (∫ ω, X ω ^ 2 ∂P) :=
  optUpperSubPoissonVarProxy_eq_integral_sq_of_ae_le_one
    (MemLp.of_bound hX.aestronglyMeasurable 1 (by simpa [Real.norm_eq_abs] using hb))
    hmean (hb.mono fun _ h ↦ (abs_le.mp h).2)

/-- Centered equality under `|X| ≤ 1` a.s.: `σ_{\mathrm{SP}-}^2(X) = ofReal (E[X ^ 2])`. -/
theorem optLowerSubPoissonVarProxy_eq_integral_sq_of_ae_abs_le_one {X : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hmean : P[X] = 0)
    (hb : ∀ᵐ ω ∂P, |X ω| ≤ 1) :
    optLowerSubPoissonVarProxy X P = ENNReal.ofReal (∫ ω, X ω ^ 2 ∂P) := by
  rw [optLowerSubPoissonVarProxy_def]
  have heq := optUpperSubPoissonVarProxy_eq_integral_sq_of_ae_abs_le_one hX.neg
    (by simp [integral_neg, hmean]) (hb.mono fun ω h ↦ by simpa using h)
  simpa [neg_sq] using heq

/-- Centered equality under `|X| ≤ 1` a.s.: `σ_{\mathrm{SP}}^2(X) = ofReal (E[X ^ 2])`. -/
theorem optSubPoissonVarProxy_eq_integral_sq_of_ae_abs_le_one {X : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hmean : P[X] = 0)
    (hb : ∀ᵐ ω ∂P, |X ω| ≤ 1) :
    optSubPoissonVarProxy X P = ENNReal.ofReal (∫ ω, X ω ^ 2 ∂P) := by
  rw [optSubPoissonVarProxy_eq_sup,
    optUpperSubPoissonVarProxy_eq_integral_sq_of_ae_abs_le_one hX hmean hb,
    optLowerSubPoissonVarProxy_eq_integral_sq_of_ae_abs_le_one hX hmean hb, sup_idem]

private lemma monotoneOn_bennettPhi_nonneg :
    MonotoneOn ProbabilityTheory.bennettPhi (Set.Ici 0) := by
  intro u hu w hw huw
  rw [ProbabilityTheory.bennettPhi_eq_sq_mul_intervalIntegral u,
    ProbabilityTheory.bennettPhi_eq_sq_mul_intervalIntegral w]
  have hker_nonneg : 0 ≤ ∫ s in (0 : ℝ)..1, (1 - s) * Real.exp (s * u) := by
    refine intervalIntegral.integral_nonneg zero_le_one fun s hs ↦ ?_
    exact mul_nonneg (sub_nonneg.mpr hs.2) (Real.exp_pos _).le
  have hker_le : ∫ s in (0 : ℝ)..1, (1 - s) * Real.exp (s * u) ≤
      ∫ s in (0 : ℝ)..1, (1 - s) * Real.exp (s * w) :=
    ProbabilityTheory.monotone_intervalIntegral_bennettKernel huw
  have hu_le : u ^ 2 ≤ w ^ 2 := by
    have hu0 : 0 ≤ u := hu
    nlinarith
  exact mul_le_mul hu_le hker_le hker_nonneg (sq_nonneg w)

private lemma eMgf_mul_le_of_indepFun_of_ae_abs_le_one {X ξ : Ω → ℝ} {v : ℝ≥0} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : HasSubPoissonMGF X v P) (h_indep : IndepFun X ξ P)
    (hxi : AEMeasurable ξ P) (hmean : P[X] = 0) (hxi_bd : ∀ᵐ ω ∂P, |ξ ω| ≤ 1) (lam : ℝ) :
    eMgf (fun ω ↦ ξ ω * X ω) P lam ≤
      ENNReal.ofReal (Real.exp ((v : ℝ) * ProbabilityTheory.bennettPhi |lam|)) := by
  have hX_meas : AEMeasurable X P := hX.integrable.aemeasurable
  have hpair_meas : AEMeasurable (fun ω ↦ (X ω, ξ ω)) P := hX_meas.prodMk hxi
  have hmap_prod : P.map (fun ω ↦ (X ω, ξ ω)) = (P.map X).prod (P.map ξ) :=
    (indepFun_iff_map_prod_eq_prod_map_map hX_meas hxi).mp h_indep
  let F : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (Real.exp (lam * (p.2 * p.1)))
  have hF_meas : Measurable F := by fun_prop
  have hprob_X : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX_meas).mpr inferInstance
  have hprob_xi : IsProbabilityMeasure (P.map ξ) :=
    (Measure.isProbabilityMeasure_map_iff hxi).mpr inferInstance
  have he_eq : eMgf (fun ω ↦ ξ ω * X ω) P lam =
      ∫⁻ y, (∫⁻ x, F (x, y) ∂(P.map X)) ∂(P.map ξ) := by
    rw [eMgf_def]
    calc
      ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * (ξ ω * X ω))) ∂P
          = ∫⁻ p, F p ∂(P.map (fun ω ↦ (X ω, ξ ω))) :=
            (lintegral_map' hF_meas.aemeasurable hpair_meas).symm
      _ = ∫⁻ p, F p ∂((P.map X).prod (P.map ξ)) := by rw [hmap_prod]
      _ = ∫⁻ y, (∫⁻ x, F (x, y) ∂(P.map X)) ∂(P.map ξ) :=
            lintegral_prod_symm' F hF_meas
  have hinner : ∀ y : ℝ, ∫⁻ x, F (x, y) ∂(P.map X) ≤
      ENNReal.ofReal (Real.exp ((v : ℝ) * ProbabilityTheory.bennettPhi |lam * y|)) := by
    intro y
    have hFy_meas : Measurable fun x : ℝ ↦ ENNReal.ofReal (Real.exp ((lam * y) * x)) := by
      fun_prop
    have h_inner_eq : ∫⁻ x, F (x, y) ∂(P.map X) = eMgf X P (lam * y) := by
      rw [eMgf_def, ← lintegral_map' hFy_meas.aemeasurable hX_meas]
      congr 1 with x
      dsimp only [F]
      congr 2
      ring
    have he_sub : eMgf X P (lam * y) = eMgf (fun ω ↦ X ω - P[X]) P (lam * y) := by
      simp [hmean]
    rw [h_inner_eq, he_sub,
      eMgf_eq_ofReal_mgf (hX.integrable_exp_mul (lam * y))]
    exact ENNReal.ofReal_le_ofReal (hX.mgf_le (lam * y))
  have hmap_bd : ∀ᵐ y ∂(P.map ξ), |y| ≤ 1 := by
    have hs : MeasurableSet {y : ℝ | |y| ≤ 1} :=
      measurableSet_le continuous_abs.measurable measurable_const
    exact (ae_map_iff hxi hs).mpr hxi_bd
  have houter_ae : ∀ᵐ y ∂(P.map ξ), ∫⁻ x, F (x, y) ∂(P.map X) ≤
      ENNReal.ofReal (Real.exp ((v : ℝ) * ProbabilityTheory.bennettPhi |lam|)) := by
    filter_upwards [hmap_bd] with y hy
    refine (hinner y).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
    refine mul_le_mul_of_nonneg_left ?_ v.coe_nonneg
    refine monotoneOn_bennettPhi_nonneg (abs_nonneg _) (abs_nonneg _) ?_
    calc
      |lam * y| = |lam| * |y| := abs_mul lam y
      _ ≤ |lam| * 1 := mul_le_mul_of_nonneg_left hy (abs_nonneg lam)
      _ = |lam| := mul_one _
  calc
    eMgf (fun ω ↦ ξ ω * X ω) P lam
        = ∫⁻ y, (∫⁻ x, F (x, y) ∂(P.map X)) ∂(P.map ξ) := he_eq
    _ ≤ ∫⁻ _ : ℝ,
          ENNReal.ofReal (Real.exp ((v : ℝ) * ProbabilityTheory.bennettPhi |lam|)) ∂(P.map ξ) :=
        lintegral_mono_ae houter_ae
    _ = ENNReal.ofReal (Real.exp ((v : ℝ) * ProbabilityTheory.bennettPhi |lam|)) := by
        simp [measure_univ]

/-- If `X` and `ξ` are independent on a probability space with `X` centered sub-Poisson of
variance proxy `v` and `|ξ| ≤ 1` a.s., then `ξ * X` has sub-Poisson MGF with variance proxy
`v`. -/
theorem HasSubPoissonMGF.mul_of_indepFun_of_ae_abs_le_one {X ξ : Ω → ℝ} {v : ℝ≥0}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : HasSubPoissonMGF X v P)
    (h_indep : IndepFun X ξ P) (hxi : AEMeasurable ξ P) (hmean : P[X] = 0)
    (hxi_bd : ∀ᵐ ω ∂P, |ξ ω| ≤ 1) :
    HasSubPoissonMGF (fun ω ↦ ξ ω * X ω) v P := by
  have hX_int : Integrable X P := hX.integrable
  have hX_meas : AEMeasurable X P := hX_int.aemeasurable
  have hprod_meas : AEStronglyMeasurable (fun ω ↦ ξ ω * X ω) P :=
    (hxi.mul hX_meas).aestronglyMeasurable
  have hprod_int : Integrable (fun ω ↦ ξ ω * X ω) P := by
    refine Integrable.mono hX_int hprod_meas ?_
    filter_upwards [hxi_bd] with ω hω
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    calc
      |ξ ω| * |X ω| ≤ 1 * |X ω| := mul_le_mul_of_nonneg_right hω (abs_nonneg _)
      _ = |X ω| := one_mul _
  have hpair_meas : AEMeasurable (fun ω ↦ (X ω, ξ ω)) P := hX_meas.prodMk hxi
  have hmap_prod : P.map (fun ω ↦ (X ω, ξ ω)) = (P.map X).prod (P.map ξ) :=
    (indepFun_iff_map_prod_eq_prod_map_map hX_meas hxi).mp h_indep
  have hprod_mean : P[fun ω ↦ ξ ω * X ω] = 0 := by
    have hcomm : (fun ω ↦ ξ ω * X ω) = fun ω ↦ X ω * ξ ω := by
      ext ω
      exact mul_comm _ _
    have hg : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ p.1 * p.2)
        (P.map (fun ω ↦ (X ω, ξ ω))) := by fun_prop
    have h1 : ∫ ω, X ω * ξ ω ∂P =
        ∫ p : ℝ × ℝ, p.1 * p.2 ∂(P.map (fun ω ↦ (X ω, ξ ω))) :=
      (integral_map hpair_meas hg).symm
    have h2 : ∫ p : ℝ × ℝ, p.1 * p.2 ∂((P.map X).prod (P.map ξ)) =
        (∫ x : ℝ, x ∂(P.map X)) * ∫ y : ℝ, y ∂(P.map ξ) :=
      integral_prod_mul (fun x : ℝ ↦ x) (fun y : ℝ ↦ y)
    have h3 : (∫ x : ℝ, x ∂(P.map X)) = P[X] :=
      integral_map hX_meas aestronglyMeasurable_id
    rw [hcomm, h1, hmap_prod, h2, h3, hmean, zero_mul]
  have h_upper : HasUpperSubPoissonMGF (fun ω ↦ ξ ω * X ω) v P := by
    refine (hasUpperSubPoissonMGF_iff_eMgf_le hprod_int).mpr fun lam hlam ↦ ?_
    simp only [hprod_mean, sub_zero]
    have he := eMgf_mul_le_of_indepFun_of_ae_abs_le_one hX h_indep hxi hmean hxi_bd lam
    rwa [abs_of_nonneg hlam] at he
  have h_lower : HasLowerSubPoissonMGF (fun ω ↦ ξ ω * X ω) v P := by
    rw [hasLowerSubPoissonMGF_iff]
    refine (hasUpperSubPoissonMGF_iff_eMgf_le hprod_int.neg).mpr fun lam hlam ↦ ?_
    have hneg_mean : P[-(fun ω ↦ ξ ω * X ω)] = 0 := by
      change ∫ ω, -(ξ ω * X ω) ∂P = 0
      rw [integral_neg, hprod_mean, neg_zero]
    simp only [hneg_mean, sub_zero, eMgf_neg]
    have he := eMgf_mul_le_of_indepFun_of_ae_abs_le_one hX h_indep hxi hmean hxi_bd (-lam)
    rwa [abs_neg, abs_of_nonneg hlam] at he
  exact ⟨h_upper, h_lower⟩

/-- If `X` and `ξ` are independent on a probability space with `X` centered sub-Poisson and
`|ξ| ≤ 1` a.s., then `ξ * X` is sub-Poisson. -/
theorem IsSubPoisson.mul_of_indepFun_of_ae_abs_le_one {X ξ : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : IsSubPoisson X P) (h_indep : IndepFun X ξ P)
    (hxi : AEMeasurable ξ P) (hmean : P[X] = 0) (hxi_bd : ∀ᵐ ω ∂P, |ξ ω| ≤ 1) :
    IsSubPoisson (fun ω ↦ ξ ω * X ω) P :=
  let ⟨v, hv⟩ := hX
  ⟨v, hv.mul_of_indepFun_of_ae_abs_le_one h_indep hxi hmean hxi_bd⟩

/-- If `X` and `ξ` are independent on a probability space with `X` integrable and centered and
`|ξ| ≤ 1` a.s., then `σ_{\mathrm{SP}}^2(ξ * X) ≤ σ_{\mathrm{SP}}^2(X)`. -/
theorem optSubPoissonVarProxy_mul_le_of_indepFun_of_ae_abs_le_one {X ξ : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (h_indep : IndepFun X ξ P) (hxi : AEMeasurable ξ P)
    (hX_int : Integrable X P) (hmean : P[X] = 0) (hxi_bd : ∀ᵐ ω ∂P, |ξ ω| ≤ 1) :
    optSubPoissonVarProxy (fun ω ↦ ξ ω * X ω) P ≤ optSubPoissonVarProxy X P := by
  by_cases htop : optSubPoissonVarProxy X P = ⊤
  · rw [htop]
    exact le_top
  · have hlt : optSubPoissonVarProxy X P < ⊤ := lt_top_iff_ne_top.mpr htop
    have hsp : IsSubPoisson X P := (isSubPoisson_iff_optSubPoissonVarProxy_lt_top hX_int).mpr hlt
    have hv : HasSubPoissonMGF X (optSubPoissonVarProxy X P).toNNReal P :=
      hasSubPoissonMGF_optSubPoissonVarProxy hsp
    have hmul : HasSubPoissonMGF (fun ω ↦ ξ ω * X ω) (optSubPoissonVarProxy X P).toNNReal P :=
      hv.mul_of_indepFun_of_ae_abs_le_one h_indep hxi hmean hxi_bd
    have hle := (optSubPoissonVarProxy_le_coe_iff hmul.integrable _).mpr hmul
    rwa [ENNReal.coe_toNNReal htop] at hle

end BoundedRandomVariables

end Papers.arxiv_2508_12103
