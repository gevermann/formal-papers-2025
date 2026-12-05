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

public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Preliminaries for Total Variation Distance Between Gaussians

Foundational definitions, probability-measure identities, multivariate Gaussian structural facts,
and the Real-RAM / randomized Bernoulli computation model for arXiv:2503.11099v1 (*Approximating
the Total Variation Distance between Gaussians* by Arnab Bhattacharyya, Weiming Feng, and Piyush
Srivastava).

## Main declarations

* `probTVDist`: normalized `[0, 1]` total variation distance `(1 / 2) * MeasureTheory.tvDist P Q`
  between measures, together with metric properties (`probTVDist_nonneg`, `probTVDist_self`,
  `probTVDist_comm`, `probTVDist_triangle`, `probTVDist_le_one`, `probTVDist_eq_zero_iff`) and
  its supremum characterization `probTVDist_eq_iSup_abs`.
* `probTVDist_map_le`, `probTVDist_map_measurableEquiv`: data-processing inequality and invariance
  under measurable equivalences (`Proposition 2.1`).
* `probTVDist_eq_integral_posPart_sub_add_singularPart`,
  `probTVDist_eq_integral_posPart_one_sub_rnDeriv`,
  `probTVDist_eq_integral_abs_rnDeriv_add_singularPart`: Lebesgue-decomposition and
  Radon–Nikodym representations of `probTVDist` (`Fact 7.1`).
* `multivariateGaussian_rank_factorization`, `multivariateGaussian_mem_affineRange_ae`,
  `multivariateGaussian_affine_map`: covariance factorization `C * Cᵀ = S`, affine-range support,
  and affine pushforward law (`Fact 2.2`), plus `gaussianReal_Icc_eq_erf` linking 1D Gaussian
  interval probabilities to `TauCeti.Real.erf`.
* `UnaryOp`, `BinaryOp`, `RealRAMProg`: explicit Real-RAM computation model with elementary
  arithmetic/transcendental operations, symmetric matrix diagonalization, and `Bernoulli(p)`
  random bit draws, together with deterministic evaluation `RealRAMProg.runDet`, exact
  probability semantics `RealRAMProg.prob`, expectation semantics `RealRAMProg.expect`, and
  operation/diagonalization/randomness cost counters.

## Source correspondence

* `arXiv:2503.11099v1` (`ms.tex`), Section 1 (`Computational model`, lines 194–205):
  `UnaryOp`, `BinaryOp`, `RealRAMProg`.
* Section 2 (`Preliminaries`, lines 308–388): `probTVDist`, `probTVDist_eq_iSup_abs`,
  `probTVDist_map_le`, `probTVDist_map_measurableEquiv`, `multivariateGaussian_rank_factorization`,
  `multivariateGaussian_mem_affineRange_ae`, `multivariateGaussian_affine_map`,
  `gaussianReal_Icc_eq_erf`.
* Section 7 (`Proofs omitted from Section 3`, lines 1776–1818):
  `probTVDist_eq_integral_posPart_one_sub_rnDeriv`,
  `probTVDist_eq_integral_posPart_sub_add_singularPart`,
  `probTVDist_eq_integral_abs_rnDeriv_add_singularPart`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ENNReal NNReal Real Matrix MatrixOrder RealInnerProductSpace
open MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2503_11099

/-! ### 1. Normalized Total Variation Distance and Data Processing -/

section TotalVariation

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- Normalized total variation distance `d_TV(P, Q) = (1 / 2) * MeasureTheory.tvDist P Q`,
taking values in `[0, 1]` on probability measures and matching `sup_A |P(A) - Q(A)|`. -/
@[expose] def probTVDist (P Q : Measure Ω) : ℝ :=
  (1 / 2 : ℝ) * MeasureTheory.tvDist P Q

/-- Definitional formula for `probTVDist`. -/
lemma probTVDist_def (P Q : Measure Ω) :
    probTVDist P Q = (1 / 2 : ℝ) * MeasureTheory.tvDist P Q := rfl

@[simp]
lemma probTVDist_nonneg (P Q : Measure Ω) : 0 ≤ probTVDist P Q :=
  mul_nonneg (by norm_num) tvDist_nonneg

@[simp]
lemma probTVDist_self (P : Measure Ω) : probTVDist P P = 0 := by
  simp [probTVDist]

lemma probTVDist_comm (P Q : Measure Ω) : probTVDist P Q = probTVDist Q P := by
  simp only [probTVDist, tvDist_comm]

lemma probTVDist_triangle (P Q R : Measure Ω) [IsFiniteMeasure Q] :
    probTVDist P R ≤ probTVDist P Q + probTVDist Q R := by
  have h := tvDist_triangle P Q R
  simp only [probTVDist]
  linarith

lemma probTVDist_le_one (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    probTVDist P Q ≤ 1 := by
  have h := tvDist_le_add (μ := P) (ν := Q)
  simp only [probReal_univ] at h
  simp only [probTVDist]
  linarith

@[simp]
lemma probTVDist_eq_zero_iff (P Q : Measure Ω) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    probTVDist P Q = 0 ↔ P = Q := by
  simp [probTVDist, tvDist_eq_zero_iff]

/-- Supremum characterization of `probTVDist` over measurable events for probability measures. -/
theorem probTVDist_eq_iSup_abs (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    probTVDist P Q = ⨆ A : {A : Set Ω // MeasurableSet A}, |P.real A.1 - Q.real A.1| := by
  classical
  obtain ⟨negSet, hHahn⟩ := exists_isHahnDecomposition P Q
  have hnegMeas : MeasurableSet negSet := hHahn.measurableSet
  have hle_on : P.restrict negSet ≤ Q.restrict negSet := hHahn.le_on
  have hge_on : Q.restrict negSetᶜ ≤ P.restrict negSetᶜ := hHahn.ge_on_compl
  have htv_eq : MeasureTheory.tvDist P Q =
      (Q.real negSet - P.real negSet) + (P.real negSetᶜ - Q.real negSetᶜ) :=
    hHahn.tvDist_eq
  have hbal : Q.real negSet - P.real negSet = P.real negSetᶜ - Q.real negSetᶜ := by
    have hP : P.real negSet + P.real negSetᶜ = 1 := by
      have h := measureReal_add_measureReal_compl (μ := P) hnegMeas
      simpa [probReal_univ] using h
    have hQ : Q.real negSet + Q.real negSetᶜ = 1 := by
      have h := measureReal_add_measureReal_compl (μ := Q) hnegMeas
      simpa [probReal_univ] using h
    linarith
  have htv_posSet : probTVDist P Q = P.real negSetᶜ - Q.real negSetᶜ := by
    rw [probTVDist, htv_eq, hbal]
    ring
  have hle_sup : ∀ A : {A : Set Ω // MeasurableSet A},
      |P.real A.1 - Q.real A.1| ≤ probTVDist P Q := by
    rintro ⟨A, hA⟩
    have hP_split : P.real A = P.real (A ∩ negSet) + P.real (A ∩ negSetᶜ) := by
      rw [← measureReal_inter_add_sdiff (s := A) hnegMeas, Set.sdiff_eq_compl_inter,
        Set.inter_comm negSetᶜ A]
    have hQ_split : Q.real A = Q.real (A ∩ negSet) + Q.real (A ∩ negSetᶜ) := by
      rw [← measureReal_inter_add_sdiff (s := A) hnegMeas, Set.sdiff_eq_compl_inter,
        Set.inter_comm negSetᶜ A]
    have h1 : Q.real (A ∩ negSetᶜ) ≤ P.real (A ∩ negSetᶜ) := by
      have h := hge_on (A ∩ negSetᶜ)
      rw [Measure.restrict_apply (hA.inter hnegMeas.compl),
        Measure.restrict_apply (hA.inter hnegMeas.compl), Set.inter_assoc, Set.inter_self] at h
      exact ENNReal.toReal_mono (measure_ne_top P _) h
    have h2 : P.real (A ∩ negSetᶜ) - Q.real (A ∩ negSetᶜ) ≤
        P.real negSetᶜ - Q.real negSetᶜ := by
      have hdiff : P.real negSetᶜ - Q.real negSetᶜ -
          (P.real (A ∩ negSetᶜ) - Q.real (A ∩ negSetᶜ)) =
          P.real (negSetᶜ \ (A ∩ negSetᶜ)) - Q.real (negSetᶜ \ (A ∩ negSetᶜ)) := by
        rw [measureReal_sdiff Set.inter_subset_right (hA.inter hnegMeas.compl),
          measureReal_sdiff Set.inter_subset_right (hA.inter hnegMeas.compl)]
        ring
      have hsub_nonneg : Q.real (negSetᶜ \ (A ∩ negSetᶜ)) ≤
          P.real (negSetᶜ \ (A ∩ negSetᶜ)) := by
        have hm : MeasurableSet (negSetᶜ \ (A ∩ negSetᶜ)) :=
          hnegMeas.compl.diff (hA.inter hnegMeas.compl)
        have hsub : negSetᶜ \ (A ∩ negSetᶜ) ⊆ negSetᶜ := Set.sdiff_subset
        have h := hge_on (negSetᶜ \ (A ∩ negSetᶜ))
        rw [Measure.restrict_apply hm, Measure.restrict_apply hm,
          Set.inter_eq_left.mpr hsub] at h
        exact ENNReal.toReal_mono (measure_ne_top P _) h
      linarith
    have h3 : P.real (A ∩ negSet) ≤ Q.real (A ∩ negSet) := by
      have h := hle_on (A ∩ negSet)
      rw [Measure.restrict_apply (hA.inter hnegMeas),
        Measure.restrict_apply (hA.inter hnegMeas), Set.inter_assoc, Set.inter_self] at h
      exact ENNReal.toReal_mono (measure_ne_top Q _) h
    have h4 : Q.real (A ∩ negSet) - P.real (A ∩ negSet) ≤
        Q.real negSet - P.real negSet := by
      have hdiff : Q.real negSet - P.real negSet -
          (Q.real (A ∩ negSet) - P.real (A ∩ negSet)) =
          Q.real (negSet \ (A ∩ negSet)) - P.real (negSet \ (A ∩ negSet)) := by
        rw [measureReal_sdiff Set.inter_subset_right (hA.inter hnegMeas),
          measureReal_sdiff Set.inter_subset_right (hA.inter hnegMeas)]
        ring
      have hsub_nonneg : P.real (negSet \ (A ∩ negSet)) ≤
          Q.real (negSet \ (A ∩ negSet)) := by
        have hm : MeasurableSet (negSet \ (A ∩ negSet)) :=
          hnegMeas.diff (hA.inter hnegMeas)
        have hsub : negSet \ (A ∩ negSet) ⊆ negSet := Set.sdiff_subset
        have h := hle_on (negSet \ (A ∩ negSet))
        rw [Measure.restrict_apply hm, Measure.restrict_apply hm,
          Set.inter_eq_left.mpr hsub] at h
        exact ENNReal.toReal_mono (measure_ne_top Q _) h
      linarith
    rw [abs_le]
    constructor <;> linarith
  have hbdd : BddAbove (Set.range fun A : {A : Set Ω // MeasurableSet A} =>
      |P.real A.1 - Q.real A.1|) :=
    ⟨probTVDist P Q, fun _ ⟨A, hA⟩ => hA ▸ hle_sup A⟩
  apply le_antisymm
  · calc
      probTVDist P Q = |P.real negSetᶜ - Q.real negSetᶜ| := by
        rw [htv_posSet, abs_of_nonneg (htv_posSet ▸ probTVDist_nonneg P Q)]
      _ ≤ ⨆ A : {A : Set Ω // MeasurableSet A}, |P.real A.1 - Q.real A.1| :=
        le_ciSup hbdd ⟨negSetᶜ, hnegMeas.compl⟩
  · exact ciSup_le hle_sup

/-- **Proposition 2.1 (`prop-bijection`, data-processing inequality)**:
For any measurable function `f`, `d_TV(f(P), f(Q)) ≤ d_TV(P, Q)`. -/
theorem probTVDist_map_le (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {f : Ω → Ω'} (hf : Measurable f) :
    probTVDist (P.map f) (Q.map f) ≤ probTVDist P Q := by
  have hPm : IsProbabilityMeasure (P.map f) :=
    ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hQm : IsProbabilityMeasure (Q.map f) :=
    ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  rw [probTVDist_eq_iSup_abs (P.map f) (Q.map f), probTVDist_eq_iSup_abs P Q]
  refine ciSup_le fun ⟨B, hB⟩ => ?_
  have hpre : MeasurableSet (f ⁻¹' B) := hf hB
  have hP : (P.map f).real B = P.real (f ⁻¹' B) := by
    simp [Measure.real, Measure.map_apply hf hB]
  have hQ : (Q.map f).real B = Q.real (f ⁻¹' B) := by
    simp [Measure.real, Measure.map_apply hf hB]
  rw [hP, hQ]
  have hbdd : BddAbove (Set.range fun A : {A : Set Ω // MeasurableSet A} =>
      |P.real A.1 - Q.real A.1|) :=
    ⟨2, fun _ ⟨A, hA⟩ => hA ▸ by
      have hp1 : 0 ≤ P.real A.1 := measureReal_nonneg
      have hp2 : P.real A.1 ≤ 1 := by
        simpa only [probReal_univ] using measureReal_mono (μ := P) (Set.subset_univ A.1)
      have hq1 : 0 ≤ Q.real A.1 := measureReal_nonneg
      have hq2 : Q.real A.1 ≤ 1 := by
        simpa only [probReal_univ] using measureReal_mono (μ := Q) (Set.subset_univ A.1)
      rw [abs_le]
      constructor <;> linarith⟩
  exact le_ciSup hbdd ⟨f ⁻¹' B, hpre⟩

/-- **Proposition 2.1 (`prop-bijection`, bijection invariance)**:
For any measurable equivalence `e : Ω ≃ᵐ Ω'`, `d_TV(e(P), e(Q)) = d_TV(P, Q)`. -/
theorem probTVDist_map_measurableEquiv (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (e : Ω ≃ᵐ Ω') :
    probTVDist (P.map e) (Q.map e) = probTVDist P Q := by
  have hPm : IsProbabilityMeasure (P.map e) :=
    ⟨by rw [Measure.map_apply e.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hQm : IsProbabilityMeasure (Q.map e) :=
    ⟨by rw [Measure.map_apply e.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  apply le_antisymm
  · exact probTVDist_map_le P Q e.measurable
  · have hback := probTVDist_map_le (P.map e) (Q.map e) e.symm.measurable
    simpa [Measure.map_map e.symm.measurable e.measurable] using hback

end TotalVariation

/-! ### 2. Radon-Nikodym and Lebesgue Decomposition TV Identities (Fact 7.1) -/

section RadonNikodymTV

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma integrable_rnDeriv_toReal (P Q : Measure Ω) [IsFiniteMeasure P] :
    Integrable (fun x => (P.rnDeriv Q x).toReal) Q :=
  integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv P Q).aemeasurable
    (Measure.lintegral_rnDeriv_lt_top P Q).ne

private lemma withDensity_rnDeriv_real_univ (P Q : Measure Ω) [IsFiniteMeasure P] :
    (Q.withDensity (P.rnDeriv Q)).real Set.univ = ∫ x, (P.rnDeriv Q x).toReal ∂Q := by
  have hrn : Integrable (fun x => (P.rnDeriv Q x).toReal) Q := integrable_rnDeriv_toReal P Q
  rw [Measure.real, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all Q fun _ => ENNReal.toReal_nonneg)
      hrn.aestronglyMeasurable]
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_lt_top P Q] with x hx
  exact (ENNReal.ofReal_toReal hx.ne).symm

/-- **Fact 7.1 (`eq:tv-both`)**: Total variation distance via Radon-Nikodym derivative and
singular part, `d_TV(P, Q) = (1 / 2) * (∫ |1 - (dP_Q/dQ)| dQ + P_Q^⊥(Ω))`. -/
theorem probTVDist_eq_integral_abs_rnDeriv_add_singularPart (P Q : Measure Ω)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    probTVDist P Q =
      (1 / 2 : ℝ) * (∫ x, |1 - (P.rnDeriv Q x).toReal| ∂Q + (P.singularPart Q).real Set.univ) := by
  rw [probTVDist_def, tvDist_eq_integral_abs_rnDeriv_add_singularPart]

/-- **Fact 7.1 (`eq:tv-large`)**: Total variation distance via excess part `(R - 1)_+`,
`d_TV(P, Q) = ∫ max(R - 1, 0) dQ + P_Q^⊥(Ω)`. -/
theorem probTVDist_eq_integral_posPart_sub_add_singularPart (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    probTVDist P Q =
      (∫ x, max ((P.rnDeriv Q x).toReal - 1) 0 ∂Q) + (P.singularPart Q).real Set.univ := by
  have hrn : Integrable (fun x => (P.rnDeriv Q x).toReal) Q := integrable_rnDeriv_toReal P Q
  have h1 : Integrable (fun _ : Ω => (1 : ℝ)) Q := integrable_const 1
  have hsub : Integrable (fun x => (P.rnDeriv Q x).toReal - 1) Q := hrn.sub h1
  have habs_sub : Integrable (fun x => |(P.rnDeriv Q x).toReal - 1|) Q := hsub.abs
  have hdecomp : P = Q.withDensity (P.rnDeriv Q) + P.singularPart Q :=
    (Measure.rnDeriv_add_singularPart P Q).symm
  have hmass : (∫ x, (P.rnDeriv Q x).toReal ∂Q) + (P.singularPart Q).real Set.univ = 1 := by
    have hmeas : (Q.withDensity (P.rnDeriv Q)) Set.univ + (P.singularPart Q) Set.univ = 1 := by
      simpa [measure_univ] using congrArg (fun m : Measure Ω => m Set.univ) hdecomp.symm
    have hwd : (Q.withDensity (P.rnDeriv Q)).real Set.univ = ∫ x, (P.rnDeriv Q x).toReal ∂Q :=
      withDensity_rnDeriv_real_univ P Q
    have hfin_wd : (Q.withDensity (P.rnDeriv Q)) Set.univ ≠ ∞ := by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      exact (Measure.lintegral_rnDeriv_lt_top P Q).ne
    rw [← hwd, Measure.real, Measure.real, ← ENNReal.toReal_add hfin_wd (measure_ne_top _ _),
      hmeas, ENNReal.toReal_one]
  have h_pt : ∀ x : Ω,
      max ((P.rnDeriv Q x).toReal - 1) 0 =
        (1 / 2 : ℝ) * (|1 - (P.rnDeriv Q x).toReal| + ((P.rnDeriv Q x).toReal - 1)) := by
    intro x
    rcases le_total ((P.rnDeriv Q x).toReal) 1 with hx | hx
    · rw [max_eq_right (sub_nonpos.mpr hx), abs_of_nonneg (sub_nonneg.mpr hx)]
      ring
    · rw [max_eq_left (sub_nonneg.mpr hx), abs_of_nonpos (sub_nonpos.mpr hx)]
      ring
  have hint_eq : ∫ x, max ((P.rnDeriv Q x).toReal - 1) 0 ∂Q =
      (1 / 2 : ℝ) * ((∫ x, |1 - (P.rnDeriv Q x).toReal| ∂Q) +
        ((∫ x, (P.rnDeriv Q x).toReal ∂Q) - 1)) := by
    have habs_sub' : Integrable (fun x => |1 - (P.rnDeriv Q x).toReal|) Q := by
      simpa only [abs_sub_comm] using habs_sub
    have h_pt' : ∀ x : Ω,
        max ((P.rnDeriv Q x).toReal - 1) 0 =
          (1 / 2 : ℝ) * (|1 - (P.rnDeriv Q x).toReal| + ((P.rnDeriv Q x).toReal - 1)) := h_pt
    simp_rw [h_pt', integral_const_mul]
    congr 1
    rw [integral_add habs_sub' hsub,
      integral_sub hrn h1, integral_const, probReal_univ (μ := Q), smul_eq_mul, mul_one]
  rw [probTVDist_eq_integral_abs_rnDeriv_add_singularPart, hint_eq]
  linarith

/-- **Fact 7.1 (`eq:tv-small`)**: For probability measures `P` and `Q`,
`d_TV(P, Q) = ∫ max(1 - (dP_Q/dQ), 0) dQ`. -/
theorem probTVDist_eq_integral_posPart_one_sub_rnDeriv (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    probTVDist P Q = ∫ x, max (1 - (P.rnDeriv Q x).toReal) 0 ∂Q := by
  have hrn : Integrable (fun x => (P.rnDeriv Q x).toReal) Q := integrable_rnDeriv_toReal P Q
  have h1 : Integrable (fun _ : Ω => (1 : ℝ)) Q := integrable_const 1
  have hdecomp : P = Q.withDensity (P.rnDeriv Q) + P.singularPart Q :=
    (Measure.rnDeriv_add_singularPart P Q).symm
  have hmass : (∫ x, (P.rnDeriv Q x).toReal ∂Q) + (P.singularPart Q).real Set.univ = 1 := by
    have hmeas : (Q.withDensity (P.rnDeriv Q)) Set.univ + (P.singularPart Q) Set.univ = 1 := by
      simpa [measure_univ] using congrArg (fun m : Measure Ω => m Set.univ) hdecomp.symm
    have hwd : (Q.withDensity (P.rnDeriv Q)).real Set.univ = ∫ x, (P.rnDeriv Q x).toReal ∂Q :=
      withDensity_rnDeriv_real_univ P Q
    have hfin_wd : (Q.withDensity (P.rnDeriv Q)) Set.univ ≠ ∞ := by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      exact (Measure.lintegral_rnDeriv_lt_top P Q).ne
    rw [← hwd, Measure.real, Measure.real, ← ENNReal.toReal_add hfin_wd (measure_ne_top _ _),
      hmeas, ENNReal.toReal_one]
  have h_pt : ∀ x : Ω,
      max (1 - (P.rnDeriv Q x).toReal) 0 =
        max ((P.rnDeriv Q x).toReal - 1) 0 + (1 - (P.rnDeriv Q x).toReal) := by
    intro x
    rcases le_total ((P.rnDeriv Q x).toReal) 1 with hx | hx
    · rw [max_eq_left (sub_nonneg.mpr hx), max_eq_right (sub_nonpos.mpr hx)]
      ring
    · rw [max_eq_right (sub_nonpos.mpr hx), max_eq_left (sub_nonneg.mpr hx)]
      ring
  have hint_pos : Integrable (fun x => max ((P.rnDeriv Q x).toReal - 1) 0) Q :=
    (hrn.sub h1).pos_part
  have hint_sub : Integrable (fun x => 1 - (P.rnDeriv Q x).toReal) Q := h1.sub hrn
  rw [probTVDist_eq_integral_posPart_sub_add_singularPart]
  simp_rw [h_pt]
  rw [integral_add hint_pos hint_sub, integral_sub h1 hrn, integral_const,
    probReal_univ (μ := Q), smul_eq_mul, mul_one]
  linarith

end RadonNikodymTV

/-! ### 3. Gaussian Structural Facts and Error Function CDF (Fact 2.2) -/

section GaussianFacts

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- **Fact 2.2 (`fact-normal`, affine pushforward)**:
If `X ~ N(μ, S)` with `S` positive semidefinite, then `A X + b ~ N(A μ + b, A S Aᵀ)`. -/
theorem multivariateGaussian_affine_map (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (A : Matrix κ ι ℝ) (b : EuclideanSpace ℝ κ) :
    (multivariateGaussian μ S).map (fun x => A.toEuclideanLin x + b) =
      multivariateGaussian (A.toEuclideanLin μ + b) (A * S * Aᵀ) :=
  TauCeti.Probability.map_affine_multivariateGaussian μ hS A b

/-- **Fact 2.2 (`fact-normal`, affine-range support)**:
If `X ~ N(μ, S)` with `S` positive semidefinite, then `X` lies almost surely in the affine
range `μ + Range(S)`. -/
theorem multivariateGaussian_mem_affineRange_ae (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) :
    ∀ᵐ x ∂multivariateGaussian μ S,
      x ∈ (AffineSubspace.mk' μ (LinearMap.range (Matrix.toEuclideanLin S)) :
        Set (EuclideanSpace ℝ ι)) :=
  TauCeti.Probability.ae_mem_affineRange_multivariateGaussian hS μ

/-- **Fact 2.2 (`fact-normal`, rank factorization)**:
Every positive-semidefinite matrix `S : Matrix ι ι ℝ` of rank `r = S.rank` factors as `S = C * Cᵀ`
with `C : Matrix ι (Fin S.rank) ℝ` of rank `S.rank`, and `multivariateGaussian μ S` is the
pushforward of `stdGaussian (EuclideanSpace ℝ (Fin S.rank))` under `z ↦ μ + C.toEuclideanLin z`. -/
theorem multivariateGaussian_rank_factorization (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) :
    ∃ C : Matrix ι (Fin S.rank) ℝ,
      C * Cᵀ = S ∧ C.rank = S.rank ∧
      multivariateGaussian μ S =
        (stdGaussian (EuclideanSpace ℝ (Fin S.rank))).map (fun z => μ + C.toEuclideanLin z) := by
  let B : Matrix ι ι ℝ := CFC.sqrt S
  let V : Submodule ℝ (EuclideanSpace ℝ ι) := LinearMap.range Bᵀ.toEuclideanLin
  have hdim : Module.finrank ℝ V = S.rank := by
    rw [← Matrix.rank_eq_finrank_range_toEuclideanLin, Matrix.rank_transpose, hS.rank_sqrt]
  let e : Fin S.rank ≃ Fin (Module.finrank ℝ V) := finCongr hdim.symm
  let b := stdOrthonormalBasis ℝ V
  let U : Matrix ι (Fin S.rank) ℝ := Matrix.of fun i j => (b (e j)).1.ofLp i
  have hUUtBt : U * Uᵀ * Bᵀ = Bᵀ := by
    apply Matrix.toEuclideanLin.injective
    ext x i
    let v : V := ⟨Bᵀ.toEuclideanLin x, LinearMap.mem_range_self _ x⟩
    have hcoeff (k : Fin S.rank) : (Uᵀ.toEuclideanLin v.1).ofLp k = ⟪b (e k), v⟫ := by
      rw [Matrix.toLpLin_apply]
      change ∑ j : ι, U j k * v.1.ofLp j = ⟪(b (e k)).1, v.1⟫
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      change (b (e k)).1.ofLp j * v.1.ofLp j = v.1.ofLp j * (b (e k)).1.ofLp j
      exact mul_comm _ _
    have hproj : (U.toEuclideanLin (Uᵀ.toEuclideanLin v.1)).ofLp i = v.1.ofLp i := by
      have hsum : (∑ k : Fin S.rank, ⟪b (e k), v⟫ • (b (e k)).1) = v.1 := by
        have h1 := congrArg Subtype.val (b.sum_repr' v)
        rw [Submodule.coe_sum] at h1
        rw [e.sum_comp fun j => ⟪b j, v⟫ • (b j).1]
        exact h1
      rw [Matrix.toLpLin_apply]
      change ∑ k : Fin S.rank, U i k * (Uᵀ.toEuclideanLin v.1).ofLp k = v.1.ofLp i
      calc ∑ k : Fin S.rank, U i k * (Uᵀ.toEuclideanLin v.1).ofLp k
          = ∑ k : Fin S.rank, (b (e k)).1.ofLp i * ⟪b (e k), v⟫ :=
              Finset.sum_congr rfl fun k _ => by rw [hcoeff k]; rfl
        _ = ∑ k : Fin S.rank, (⟪b (e k), v⟫ • (b (e k)).1).ofLp i :=
              Finset.sum_congr rfl fun k _ => mul_comm _ _
        _ = (∑ k : Fin S.rank, ⟪b (e k), v⟫ • (b (e k)).1).ofLp i := by
              rw [WithLp.ofLp_sum, Finset.sum_apply]
        _ = v.1.ofLp i := congrArg (fun y : EuclideanSpace ℝ ι => y.ofLp i) hsum
    change ((U * Uᵀ * Bᵀ).toEuclideanLin x).ofLp i = v.1.ofLp i
    rw [Matrix.toLpLin_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    simpa only [v, Matrix.toLpLin_apply] using hproj
  let C : Matrix ι (Fin S.rank) ℝ := B * U
  have hCCt : C * Cᵀ = S := by
    calc C * Cᵀ = B * (U * Uᵀ * Bᵀ) := by
            simp only [C, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = B * Bᵀ := by rw [hUUtBt]
      _ = S := hS.sqrt_mul_transpose_sqrt
  have hCrank_le : C.rank ≤ S.rank := by
    rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
    exact (LinearMap.finrank_range_le _).trans_eq (by simp)
  have hCrank_ge : S.rank ≤ C.rank :=
    (le_of_eq (congrArg Matrix.rank hCCt).symm).trans (Matrix.rank_mul_le_left C Cᵀ)
  have hCrank : C.rank = S.rank := le_antisymm hCrank_le hCrank_ge
  have hmap := multivariateGaussian_affine_map
    (0 : EuclideanSpace ℝ (Fin S.rank)) Matrix.PosSemidef.one C μ
  rw [multivariateGaussian_zero_one, map_zero, zero_add, Matrix.mul_one, hCCt] at hmap
  refine ⟨C, hCCt, hCrank, ?_⟩
  simpa only [add_comm] using hmap.symm

/-- **Gaussian interval probability via `TauCeti.Real.erf`**:
For `v > 0` and finite endpoints `a ≤ b`, the `gaussianReal μ v` mass of `Icc a b` equals
`∫ t in a..b, gaussianPDFReal μ v t = (erf ((b - μ) / √(2 * v)) - erf ((a - μ) / √(2 * v))) / 2`. -/
theorem gaussianReal_Icc_eq_erf (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {a b : ℝ} (hab : a ≤ b) :
    (gaussianReal μ v).real (Set.Icc a b) =
      (TauCeti.Real.erf ((b - μ) / √(2 * (v : ℝ))) -
        TauCeti.Real.erf ((a - μ) / √(2 * (v : ℝ)))) / 2 := by
  rw [Measure.real, gaussianReal_apply_eq_integral μ hv (Set.Icc a b),
    ENNReal.toReal_ofReal (integral_nonneg fun t => gaussianPDFReal_nonneg μ v t),
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    TauCeti.Probability.intervalIntegral_gaussianPDFReal μ a b]

end GaussianFacts

/-! ### 4. Real-RAM and Randomized Bernoulli Computation Model -/

section ComputationModel

/-- Primitive unary arithmetic and transcendental operations in the Real-RAM model. -/
inductive UnaryOp : Type
  | neg
  | inv
  | abs
  | sqrt
  | log
  | exp
  | floor
  | ceil
  deriving DecidableEq, Repr

/-- Evaluates a unary Real-RAM primitive on `ℝ`. -/
@[expose] def evalUnaryOp : UnaryOp → ℝ → ℝ
  | .neg, x => -x
  | .inv, x => x⁻¹
  | .abs, x => |x|
  | .sqrt, x => Real.sqrt x
  | .log, x => Real.log x
  | .exp, x => Real.exp x
  | .floor, x => (Int.floor x : ℝ)
  | .ceil, x => (Int.ceil x : ℝ)

/-- Primitive binary arithmetic and comparison operations in the Real-RAM model. -/
inductive BinaryOp : Type
  | add
  | sub
  | mul
  | div
  | lt
  | le
  | max
  | min
  deriving DecidableEq, Repr

/-- Evaluates a binary Real-RAM primitive on `ℝ` (with `1`/`0` indicator for comparisons). -/
@[expose] def evalBinaryOp : BinaryOp → ℝ → ℝ → ℝ
  | .add, x, y => x + y
  | .sub, x, y => x - y
  | .mul, x, y => x * y
  | .div, x, y => x / y
  | .lt, x, y => if x < y then 1 else 0
  | .le, x, y => if x ≤ y then 1 else 0
  | .max, x, y => max x y
  | .min, x, y => min x y

/-- Canonical spectral diagonalization data `(eigenvalues, eigenvectors)` for a real Hermitian
matrix `A : Matrix (Fin n) (Fin n) ℝ`, producing eigenvalues `d : Fin n → ℝ` and an orthogonal
matrix `Q : Matrix (Fin n) (Fin n) ℝ` with `Q * Qᵀ = 1`, `Qᵀ * Q = 1`, and
`A = Q * diagonal d * Qᵀ`. -/
@[expose] def exactEigenData {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) :
    (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ :=
  (hA.eigenvalues, (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ))

/-- `exactEigenData` produces an orthogonal eigenvector matrix and exact spectral factorization. -/
theorem exactEigenData_spec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) :
    let d := (exactEigenData A hA).1
    let Q := (exactEigenData A hA).2
    Q * Qᵀ = 1 ∧ Qᵀ * Q = 1 ∧ A = Q * Matrix.diagonal d * Qᵀ := by
  dsimp only [exactEigenData]
  have hQ1 : (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
      (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff).1 hA.eigenvectorUnitary.prop
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hQ2 : (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ *
      (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff').1 hA.eigenvectorUnitary.prop
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hspec : A = (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
      Matrix.diagonal hA.eigenvalues *
      (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
    have h := hA.spectral_theorem
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using h
  exact ⟨hQ1, hQ2, hspec⟩

/-- Structured Real-RAM program returning a value of type `α`, equipped with elementary arithmetic
operations, symmetric matrix diagonalizations, and independent `Bernoulli(p)` bit draws. -/
inductive RealRAMProg (α : Type*) : Type _
  | pure (a : α) : RealRAMProg α
  | op1 (op : UnaryOp) (x : ℝ) (k : ℝ → RealRAMProg α) : RealRAMProg α
  | op2 (op : BinaryOp) (x y : ℝ) (k : ℝ → RealRAMProg α) : RealRAMProg α
  | diag {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
      (k : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ → RealRAMProg α) : RealRAMProg α
  | bernoulli (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) (k : Bool → RealRAMProg α) : RealRAMProg α

namespace RealRAMProg

/-- Sequential composition (monadic bind) for Real-RAM programs. -/
@[expose] def bind {α β : Type*} : RealRAMProg α → (α → RealRAMProg β) → RealRAMProg β
  | .pure a, f => f a
  | .op1 op x k, f => .op1 op x fun r => bind (k r) f
  | .op2 op x y k, f => .op2 op x y fun r => bind (k r) f
  | .diag A hA k, f => .diag A hA fun r => bind (k r) f
  | .bernoulli p hp k, f => .bernoulli p hp fun b => bind (k b) f

/-- Functorial map for Real-RAM programs. -/
@[expose] def map {α β : Type*} (f : α → β) (p : RealRAMProg α) : RealRAMProg β :=
  p.bind fun a => .pure (f a)

/-- Worst-case number of unary and binary arithmetic operations executed by a Real-RAM program. -/
@[expose] def arithCost {α : Type*} : RealRAMProg α → ℕ
  | .pure _ => 0
  | .op1 op x k => 1 + arithCost (k (evalUnaryOp op x))
  | .op2 op x y k => 1 + arithCost (k (evalBinaryOp op x y))
  | .diag A hA k => arithCost (k (exactEigenData A hA))
  | .bernoulli _ _ k => max (arithCost (k true)) (arithCost (k false))

/-- List of dimensions of symmetric matrices diagonalized by a Real-RAM program. -/
@[expose] def diagSizes {α : Type*} : RealRAMProg α → List ℕ
  | .pure _ => []
  | .op1 op x k => diagSizes (k (evalUnaryOp op x))
  | .op2 op x y k => diagSizes (k (evalBinaryOp op x y))
  | .diag (n := n) A hA k => n :: diagSizes (k (exactEigenData A hA))
  | .bernoulli _ _ k =>
      if (diagSizes (k true)).length ≥ (diagSizes (k false)).length
      then diagSizes (k true) else diagSizes (k false)

/-- Worst-case number of `Bernoulli(p)` random bit draws made by a Real-RAM program. -/
@[expose] def randomCost {α : Type*} : RealRAMProg α → ℕ
  | .pure _ => 0
  | .op1 op x k => randomCost (k (evalUnaryOp op x))
  | .op2 op x y k => randomCost (k (evalBinaryOp op x y))
  | .diag A hA k => randomCost (k (exactEigenData A hA))
  | .bernoulli _ _ k => 1 + max (randomCost (k true)) (randomCost (k false))

/-- Predicate asserting that a Real-RAM program uses zero random bit draws. -/
@[expose] def IsDeterministic {α : Type*} : RealRAMProg α → Prop
  | .pure _ => True
  | .op1 op x k => IsDeterministic (k (evalUnaryOp op x))
  | .op2 op x y k => IsDeterministic (k (evalBinaryOp op x y))
  | .diag A hA k => IsDeterministic (k (exactEigenData A hA))
  | .bernoulli _ _ _ => False

/-- Deterministic output value of a Real-RAM program (taking `true` on any unreachable random
branch). -/
@[expose] def runDet {α : Type*} : RealRAMProg α → α
  | .pure a => a
  | .op1 op x k => runDet (k (evalUnaryOp op x))
  | .op2 op x y k => runDet (k (evalBinaryOp op x y))
  | .diag A hA k => runDet (k (exactEigenData A hA))
  | .bernoulli _ _ k => runDet (k true)

/-- Exact probability that the output of a randomized Real-RAM program satisfies predicate `P`. -/
@[expose] def prob {α : Type*} : RealRAMProg α → (α → Prop) → ℝ
  | .pure a, P => by classical exact if P a then 1 else 0
  | .op1 op x k, P => prob (k (evalUnaryOp op x)) P
  | .op2 op x y k, P => prob (k (evalBinaryOp op x y)) P
  | .diag A hA k, P => prob (k (exactEigenData A hA)) P
  | .bernoulli p _ k, P => p * prob (k true) P + (1 - p) * prob (k false) P

/-- Exact expected value of a real-valued randomized Real-RAM program. -/
@[expose] def expect : RealRAMProg ℝ → ℝ
  | .pure x => x
  | .op1 op x k => expect (k (evalUnaryOp op x))
  | .op2 op x y k => expect (k (evalBinaryOp op x y))
  | .diag A hA k => expect (k (exactEigenData A hA))
  | .bernoulli p _ k => p * expect (k true) + (1 - p) * expect (k false)

@[simp]
lemma arithCost_pure {α : Type*} (a : α) : (pure a).arithCost = 0 := rfl

@[simp]
lemma diagSizes_pure {α : Type*} (a : α) : (pure a).diagSizes = [] := rfl

@[simp]
lemma randomCost_pure {α : Type*} (a : α) : (pure a).randomCost = 0 := rfl

@[simp]
lemma isDeterministic_pure {α : Type*} (a : α) : (pure a).IsDeterministic := trivial

@[simp]
lemma runDet_pure {α : Type*} (a : α) : (pure a).runDet = a := rfl

lemma arithCost_bind_const {α β : Type*} (p : RealRAMProg α) (f : α → RealRAMProg β) (C : ℕ)
    (hC : ∀ a, (f a).arithCost ≤ C) :
    (p.bind f).arithCost ≤ p.arithCost + C := by
  induction p with
  | pure a => simpa [bind, arithCost] using hC a
  | op1 op x k ih =>
      simp only [bind, arithCost]
      have h := ih (evalUnaryOp op x)
      omega
  | op2 op x y k ih =>
      simp only [bind, arithCost]
      have h := ih (evalBinaryOp op x y)
      omega
  | diag A hA k ih => exact ih (exactEigenData A hA)
  | bernoulli q hq k ih =>
      simp only [bind, arithCost, max_le_iff]
      exact ⟨(ih true).trans (Nat.add_le_add_right (le_max_left _ _) _),
        (ih false).trans (Nat.add_le_add_right (le_max_right _ _) _)⟩

lemma randomCost_bind_const {α β : Type*} (p : RealRAMProg α) (f : α → RealRAMProg β) (C : ℕ)
    (hC : ∀ a, (f a).randomCost ≤ C) :
    (p.bind f).randomCost ≤ p.randomCost + C := by
  induction p with
  | pure a => simpa [bind, randomCost] using hC a
  | op1 op x k ih => exact ih (evalUnaryOp op x)
  | op2 op x y k ih => exact ih (evalBinaryOp op x y)
  | diag A hA k ih => exact ih (exactEigenData A hA)
  | bernoulli q hq k ih =>
      simp only [bind, randomCost]
      have ht := ih true
      have hf := ih false
      omega

lemma isDeterministic_bind {α β : Type*} {p : RealRAMProg α} (hp : p.IsDeterministic)
    {f : α → RealRAMProg β} (hf : ∀ a, (f a).IsDeterministic) :
    (p.bind f).IsDeterministic := by
  induction p with
  | pure a => exact hf a
  | op1 op x k ih => exact ih (evalUnaryOp op x) hp
  | op2 op x y k ih => exact ih (evalBinaryOp op x y) hp
  | diag A hA k ih => exact ih (exactEigenData A hA) hp
  | bernoulli _ _ _ => exact False.elim hp

lemma runDet_bind {α β : Type*} {p : RealRAMProg α} (hp : p.IsDeterministic)
    (f : α → RealRAMProg β) :
    (p.bind f).runDet = (f p.runDet).runDet := by
  induction p with
  | pure a => rfl
  | op1 op x k ih => exact ih (evalUnaryOp op x) hp
  | op2 op x y k ih => exact ih (evalBinaryOp op x y) hp
  | diag A hA k ih => exact ih (exactEigenData A hA) hp
  | bernoulli _ _ _ => exact False.elim hp

lemma prob_nonneg {α : Type*} (p : RealRAMProg α) (P : α → Prop) : 0 ≤ p.prob P := by
  induction p with
  | pure a => dsimp only [prob]; split_ifs <;> norm_num
  | op1 op x k ih => exact ih (evalUnaryOp op x)
  | op2 op x y k ih => exact ih (evalBinaryOp op x y)
  | diag A hA k ih => exact ih (exactEigenData A hA)
  | bernoulli q hq k ih =>
      dsimp only [prob]
      exact add_nonneg (mul_nonneg hq.1 (ih true)) (mul_nonneg (sub_nonneg.mpr hq.2) (ih false))

lemma prob_le_one {α : Type*} (p : RealRAMProg α) (P : α → Prop) : p.prob P ≤ 1 := by
  induction p with
  | pure a => dsimp only [prob]; split_ifs <;> norm_num
  | op1 op x k ih => exact ih (evalUnaryOp op x)
  | op2 op x y k ih => exact ih (evalBinaryOp op x y)
  | diag A hA k ih => exact ih (exactEigenData A hA)
  | bernoulli q hq k ih =>
      dsimp only [prob]
      have h1 : q * (k true).prob P ≤ q * 1 := mul_le_mul_of_nonneg_left (ih true) hq.1
      have h2 : (1 - q) * (k false).prob P ≤ (1 - q) * 1 :=
        mul_le_mul_of_nonneg_left (ih false) (sub_nonneg.mpr hq.2)
      linarith

lemma prob_mono {α : Type*} (p : RealRAMProg α) {P Q : α → Prop}
    (hPQ : ∀ a, P a → Q a) : p.prob P ≤ p.prob Q := by
  induction p with
  | pure a =>
      dsimp only [prob]
      split_ifs with h1 h2
      · rfl
      · exact False.elim (h2 (hPQ a h1))
      · norm_num
      · rfl
  | op1 op x k ih => exact ih (evalUnaryOp op x)
  | op2 op x y k ih => exact ih (evalBinaryOp op x y)
  | diag A hA k ih => exact ih (exactEigenData A hA)
  | bernoulli q hq k ih =>
      dsimp only [prob]
      exact add_le_add (mul_le_mul_of_nonneg_left (ih true) hq.1)
        (mul_le_mul_of_nonneg_left (ih false) (sub_nonneg.mpr hq.2))

private lemma expect_map_prob_eq_bind_prob {α β : Type*} (p : RealRAMProg α)
    (f : α → RealRAMProg β) (Q : β → Prop) :
    (p.map fun a => (f a).prob Q).expect = (p.bind f).prob Q := by
  induction p with
  | pure a => rfl
  | op1 op x k ih => exact ih (evalUnaryOp op x)
  | op2 op x y k ih => exact ih (evalBinaryOp op x y)
  | diag A hA k ih => exact ih (exactEigenData A hA)
  | bernoulli q hq k ih =>
      dsimp only [map, bind, expect, prob]
      have ht : ((k true).bind fun a => pure ((f a).prob Q)).expect = ((k true).bind f).prob Q :=
        ih true
      have hf : ((k false).bind fun a => pure ((f a).prob Q)).expect =
          ((k false).bind f).prob Q := ih false
      rw [ht, hf]

lemma prob_bind_ge {α β : Type*} (p : RealRAMProg α) (f : α → RealRAMProg β)
    (P : α → Prop) (Q : β → Prop) (r₁ r₂ : ℝ)
    (hp : r₁ ≤ p.prob P) (hr₁ : 0 ≤ r₁)
    (hf : ∀ a, P a → r₂ ≤ (f a).prob Q) (hr₂ : 0 ≤ r₂) :
    r₁ * r₂ ≤ (p.bind f).prob Q := by
  rw [← expect_map_prob_eq_bind_prob]
  induction p generalizing r₁ with
  | pure a =>
      dsimp only [prob] at hp
      dsimp only [map, bind, expect]
      split_ifs at hp with ha
      · calc
          r₁ * r₂ ≤ 1 * r₂ := mul_le_mul_of_nonneg_right hp hr₂
          _ = r₂ := one_mul r₂
          _ ≤ (f a).prob Q := hf a ha
      · have hr10 : r₁ = 0 := le_antisymm hp hr₁
        rw [hr10, zero_mul]
        exact prob_nonneg (f a) Q
  | op1 op x k ih => exact ih (evalUnaryOp op x) r₁ hp hr₁
  | op2 op x y k ih => exact ih (evalBinaryOp op x y) r₁ hp hr₁
  | diag A hA k ih => exact ih (exactEigenData A hA) r₁ hp hr₁
  | bernoulli q hq k ih =>
      dsimp only [prob] at hp
      dsimp only [map, bind, expect]
      have hlt := ih true ((k true).prob P) le_rfl (prob_nonneg _ _)
      have hlf := ih false ((k false).prob P) le_rfl (prob_nonneg _ _)
      calc
        r₁ * r₂ ≤ (q * (k true).prob P + (1 - q) * (k false).prob P) * r₂ :=
          mul_le_mul_of_nonneg_right hp hr₂
        _ = q * ((k true).prob P * r₂) + (1 - q) * ((k false).prob P * r₂) := by ring
        _ ≤ q * ((k true).bind fun a => pure ((f a).prob Q)).expect +
            (1 - q) * ((k false).bind fun a => pure ((f a).prob Q)).expect :=
          add_le_add (mul_le_mul_of_nonneg_left hlt hq.1)
            (mul_le_mul_of_nonneg_left hlf (sub_nonneg.mpr hq.2))

lemma expect_map_le_map {α : Type*} (p : RealRAMProg α) (f g : α → ℝ)
    (hfg : ∀ a, f a ≤ g a) : (p.map f).expect ≤ (p.map g).expect := by
  induction p with
  | pure a => exact hfg a
  | op1 op x k ih => exact ih (evalUnaryOp op x)
  | op2 op x y k ih => exact ih (evalBinaryOp op x y)
  | diag A hA k ih => exact ih (exactEigenData A hA)
  | bernoulli q hq k ih =>
      dsimp only [map, bind, expect]
      exact add_le_add (mul_le_mul_of_nonneg_left (ih true) hq.1)
        (mul_le_mul_of_nonneg_left (ih false) (sub_nonneg.mpr hq.2))

lemma prob_eq_expect_indicator {α : Type*} (p : RealRAMProg α) (P : α → Prop) :
    p.prob P = (p.map fun a => by classical exact if P a then (1 : ℝ) else 0).expect := by
  classical
  induction p with
  | pure a => rfl
  | op1 op x k ih => exact ih (evalUnaryOp op x)
  | op2 op x y k ih => exact ih (evalBinaryOp op x y)
  | diag A hA k ih => exact ih (exactEigenData A hA)
  | bernoulli q hq k ih =>
      dsimp only [prob, map, bind, expect]
      have ht : (k true).prob P =
          ((k true).bind fun a => pure (if P a then (1 : ℝ) else 0)).expect := ih true
      have hf : (k false).prob P =
          ((k false).bind fun a => pure (if P a then (1 : ℝ) else 0)).expect := ih false
      rw [ht, hf]

private lemma const_mul_expect_map (q : RealRAMProg ℝ) (c : ℝ) (f : ℝ → ℝ) :
    c * (q.map f).expect = (q.map fun x => c * f x).expect := by
  induction q with
  | pure x => rfl
  | op1 op z k ih => exact ih (evalUnaryOp op z)
  | op2 op z w k ih => exact ih (evalBinaryOp op z w)
  | diag A hA k ih => exact ih (exactEigenData A hA)
  | bernoulli r _ k ih =>
      dsimp only [map, bind, expect]
      have ht : c * ((k true).bind fun x => pure (f x)).expect =
          ((k true).bind fun x => pure (c * f x)).expect := ih true
      have hf : c * ((k false).bind fun x => pure (f x)).expect =
          ((k false).bind fun x => pure (c * f x)).expect := ih false
      rw [mul_add, ← mul_assoc, mul_comm c r, mul_assoc, ht,
        ← mul_assoc, mul_comm c (1 - r), mul_assoc, hf]

/-- Markov's inequality for randomized Real-RAM programs. -/
lemma prob_ge_le_expect_div (p : RealRAMProg ℝ) {a : ℝ} (ha : 0 < a) :
    p.prob (fun x => a ≤ x) ≤ (p.map fun x => max x 0).expect / a := by
  rw [le_div_iff₀ ha, prob_eq_expect_indicator, mul_comm, const_mul_expect_map]
  refine expect_map_le_map p _ _ fun x => ?_
  split_ifs with hx
  · rw [mul_one]
    exact hx.trans (le_max_left x 0)
  · rw [mul_zero]
    exact le_max_right x 0

end RealRAMProg

end ComputationModel

end Papers.arxiv_2503_11099
