module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michele Caprio, Shireen K. Manchingal,
   Fabio Cuzzolin, "Credal and Interval Deep Evidential Classifications", arXiv:2512.05526 (v1),
   https://arxiv.org/abs/2512.05526. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.SourceCoding
public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2512_05526.CredalSets

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Base-2 Credal Shannon Entropies, Uncertainty Decomposition, and FGCS Bounds

This module formalizes Section 3.2, Appendix C, and Appendix G of Caprio, Manchingal, and
Cuzzolin, *Credal and Interval Deep Evidential Classifications* (`arXiv:2512.05526v1`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_05526.measureToPMF`, `Papers.arxiv_2512_05526.simplexToPMF`,
  `Papers.arxiv_2512_05526.shannonEntropyBase2`: base-2 Shannon entropy on finite probability
  measures and categorical distributions, bridged to `InformationTheory.pmfEntropyBase 2`.
* `Papers.arxiv_2512_05526.upperEntropy`, `Papers.arxiv_2512_05526.lowerEntropy`,
  `Papers.arxiv_2512_05526.totalUncertainty`, `Papers.arxiv_2512_05526.aleatoricUncertainty`,
  `Papers.arxiv_2512_05526.epistemicUncertainty`: Abellán–Mantas–Hüllermeier–Waegeman credal
  uncertainty decomposition `TU(𝓟) = AU(𝓟) + EU(𝓟)`.
* `Papers.arxiv_2512_05526.mixMeasure`, `Papers.arxiv_2512_05526.supConvexEntropy`,
  `Papers.arxiv_2512_05526.weighted_shannonEntropyBase2_le_mixMeasure`,
  `Papers.arxiv_2512_05526.shannonEntropyBase2_mixMeasure_le_add_entropy`,
  `Papers.arxiv_2512_05526.shannonEntropyBase2_mixMeasure_le_add_logb`: mixture entropy bounds
  via KL divergence and Shannon grouping calculus (without any independence assumption).
* `Papers.arxiv_2512_05526.lowerEntropy_eq_inf'_extreme`,
  `Papers.arxiv_2512_05526.supConvexEntropy_le_upperEntropy`,
  `Papers.arxiv_2512_05526.upperEntropy_le_sup_add_entropy`,
  `Papers.arxiv_2512_05526.upperEntropy_le_supConvexEntropy_add_logb`,
  `Papers.arxiv_2512_05526.sup'_extreme_le_upperEntropy`,
  `Papers.arxiv_2512_05526.totalUncertainty_mem_Icc`,
  `Papers.arxiv_2512_05526.aleatoricUncertainty_eq_inf'_extreme`,
  `Papers.arxiv_2512_05526.epistemicUncertainty_mem_Icc`,
  `Papers.arxiv_2512_05526.predictiveCredalSet_tu_le`,
  `Papers.arxiv_2512_05526.predictiveCredalSet_au_eq`: operative FGCS and normalizing-flow
  predictive bounds.

## Source correspondence

* `aoas-sample.tex` (`arXiv:2512.05526v1`), Section 3.2: `shannonEntropyBase2_categoricalMeasure`,
  `totalUncertainty_eq_aleatoric_add_epistemic`, `predictiveCredalSet_tu_le`,
  `predictiveCredalSet_au_eq`.
* `aoas-sample.tex` (`arXiv:2512.05526v1`), Appendix C: `tuLowerBound`, `tuUpperBound`,
  `totalUncertainty_mem_Icc`,
  `aleatoricUncertainty_eq_inf'_extreme`, `epistemicUncertainty_mem_Icc`.
* `aoas-sample.tex` (`arXiv:2512.05526v1`), Appendix G: `lowerEntropy_eq_inf'_extreme`,
  `supConvexEntropy_le_upperEntropy`, `upperEntropy_le_sup_add_entropy`,
  `upperEntropy_le_supConvexEntropy_add_logb`, `sup'_extreme_le_upperEntropy`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Convexity InformationTheory MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2512_05526

section Base2ShannonEntropy

variable {Y : Type*}

/-- Canonical `PMF Y` associated with a probability measure `P` on a finite measurable singleton
space `Y`. -/
def measureToPMF [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (P : Measure Y) [IsProbabilityMeasure P] : PMF Y :=
  P.toPMF

/-- Definitional unfolding of `measureToPMF`. -/
lemma measureToPMF_def [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (P : Measure Y) [IsProbabilityMeasure P] : measureToPMF P = P.toPMF := by rfl

/-- Pointwise mass of `measureToPMF P` at `y`. -/
@[simp, grind =] lemma measureToPMF_apply [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (P : Measure Y) [IsProbabilityMeasure P] (y : Y) :
    measureToPMF P y = P {y} :=
  Measure.toPMF_apply P y

/-- Real pointwise mass of `measureToPMF P` at `y`. -/
lemma measureToPMF_toReal [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (P : Measure Y) [IsProbabilityMeasure P] (y : Y) :
    (measureToPMF P y).toReal = P.real {y} := by
  rw [measureToPMF_apply, measureReal_def]

/-- Converting `measureToPMF P` back to a measure recovers `P`. -/
lemma measureToPMF_toMeasure [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (P : Measure Y) [IsProbabilityMeasure P] : (measureToPMF P).toMeasure = P :=
  P.toPMF_toMeasure

/-- Canonical `PMF Y` associated with a finite simplex probability vector `p : StdSimplex ℝ≥0 Y`. -/
def simplexToPMF [Fintype Y] (p : StdSimplex ℝ≥0 Y) : PMF Y :=
  PMF.ofFintype (fun j ↦ (p.weights j : ℝ≥0∞)) (by
    rw [← ENNReal.coe_one, ← p.total_of_fintype]
    push_cast
    rfl)

/-- Definitional unfolding of `simplexToPMF`. -/
lemma simplexToPMF_def [Fintype Y] (p : StdSimplex ℝ≥0 Y) :
    simplexToPMF p = PMF.ofFintype (fun j ↦ (p.weights j : ℝ≥0∞)) (by
      rw [← ENNReal.coe_one, ← p.total_of_fintype]
      push_cast
      rfl) := by rfl

/-- Pointwise mass of `simplexToPMF p` at `j`. -/
@[simp, grind =] lemma simplexToPMF_apply [Fintype Y] (p : StdSimplex ℝ≥0 Y) (j : Y) :
    simplexToPMF p j = (p.weights j : ℝ≥0∞) := by rfl

/-- Real pointwise mass of `simplexToPMF p` at `j`. -/
lemma simplexToPMF_toReal [Fintype Y] (p : StdSimplex ℝ≥0 Y) (j : Y) :
    (simplexToPMF p j).toReal = (p.weights j : ℝ) := by
  simp [simplexToPMF_apply]

/-- `measureToPMF` of `categoricalMeasure p` coincides with `simplexToPMF p`. -/
lemma measureToPMF_categoricalMeasure [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (p : StdSimplex ℝ≥0 Y) : measureToPMF (categoricalMeasure p) = simplexToPMF p :=
  PMF.ext fun j ↦ by simp [categoricalMeasure_singleton]

/-- Converting `simplexToPMF p` to a measure coincides with `categoricalMeasure p`. -/
lemma simplexToPMF_toMeasure [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (p : StdSimplex ℝ≥0 Y) : (simplexToPMF p).toMeasure = categoricalMeasure p := by
  rw [← measureToPMF_categoricalMeasure, measureToPMF_toMeasure]

/-- Base-2 discrete Shannon entropy $H(P) = -\sum_{y \in Y} P(\{y\}) \log_2 P(\{y\})$ of a
measure `P` on a finite measurable space `Y`. -/
def shannonEntropyBase2 [Fintype Y] [MeasurableSpace Y] (P : Measure Y) : ℝ :=
  shannonEntropyReal P / Real.log 2

/-- Definitional unfolding of `shannonEntropyBase2`. -/
lemma shannonEntropyBase2_def [Fintype Y] [MeasurableSpace Y] (P : Measure Y) :
    shannonEntropyBase2 P = shannonEntropyReal P / Real.log 2 := by rfl

/-- Sum-of-`negMulLog` unfolding of `shannonEntropyBase2`. -/
lemma shannonEntropyBase2_apply [Fintype Y] [MeasurableSpace Y] (P : Measure Y) :
    shannonEntropyBase2 P = (∑ y : Y, Real.negMulLog (P.real {y})) / Real.log 2 := by rfl

/-- Identification of `shannonEntropyBase2 P` with `InformationTheory.pmfEntropyBase 2
(measureToPMF P)`. -/
lemma shannonEntropyBase2_eq_pmfEntropyBase [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (P : Measure Y) [IsProbabilityMeasure P] :
    shannonEntropyBase2 P = pmfEntropyBase 2 (measureToPMF P) := by
  rw [shannonEntropyBase2_apply, pmfEntropyBase_def]
  simp_rw [measureToPMF_toReal]
  norm_num

/-- Base-2 Shannon entropy formula $H(P) = -\sum_{y \in Y} P(\{y\}) \log_2 P(\{y\})$. -/
theorem shannonEntropyBase2_eq_neg_sum_mul_logb [Fintype Y] [MeasurableSpace Y] (P : Measure Y) :
    shannonEntropyBase2 P = -∑ y : Y, P.real {y} * Real.logb 2 (P.real {y}) := by
  rw [shannonEntropyBase2_apply, Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Real.negMulLog_def, Real.logb]
  dsimp only
  ring

/-- Base-2 Shannon entropy of a Categorical distribution $\mathrm{Cat}(p)$. -/
theorem shannonEntropyBase2_categoricalMeasure [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (p : StdSimplex ℝ≥0 Y) :
    shannonEntropyBase2 (categoricalMeasure p) =
      -∑ j : Y, (p.weights j : ℝ) * Real.logb 2 (p.weights j : ℝ) := by
  rw [shannonEntropyBase2_eq_neg_sum_mul_logb]
  simp_rw [categoricalMeasure_real_singleton]

/-- Base-2 Shannon entropy of any probability measure on a finite space is nonnegative. -/
theorem shannonEntropyBase2_nonneg [Fintype Y] [MeasurableSpace Y] (P : Measure Y)
    [IsProbabilityMeasure P] : 0 ≤ shannonEntropyBase2 P :=
  div_nonneg (shannonEntropyReal_nonneg P) (Real.log_pos (by norm_num)).le

/-- Base-2 Shannon entropy of any probability measure on a finite space `Y` is at most
$\log_2 |Y|$. -/
theorem shannonEntropyBase2_le_logb_card [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (P : Measure Y) [IsProbabilityMeasure P] :
    shannonEntropyBase2 P ≤ Real.logb 2 (Fintype.card Y) := by
  rw [shannonEntropyBase2_def, Real.logb]
  exact div_le_div_of_nonneg_right (shannonEntropyReal_le_log_card P)
    (Real.log_pos (by norm_num)).le

end Base2ShannonEntropy

section CredalUncertainties

variable {Y : Type*} [Fintype Y] [MeasurableSpace Y]

/-- Upper Shannon entropy $\overline{H}(\mathcal{P}) = \sup_{P \in \mathcal{P}} H(P)$. -/
def upperEntropy (𝓟 : Set (Measure Y)) : ℝ :=
  sSup (shannonEntropyBase2 '' 𝓟)

/-- Definitional unfolding of `upperEntropy`. -/
lemma upperEntropy_def (𝓟 : Set (Measure Y)) :
    upperEntropy 𝓟 = sSup (shannonEntropyBase2 '' 𝓟) := by rfl

/-- Lower Shannon entropy $\underline{H}(\mathcal{P}) = \inf_{P \in \mathcal{P}} H(P)$. -/
def lowerEntropy (𝓟 : Set (Measure Y)) : ℝ :=
  sInf (shannonEntropyBase2 '' 𝓟)

/-- Definitional unfolding of `lowerEntropy`. -/
lemma lowerEntropy_def (𝓟 : Set (Measure Y)) :
    lowerEntropy 𝓟 = sInf (shannonEntropyBase2 '' 𝓟) := by rfl

/-- Credal total uncertainty $\mathrm{TU}(\mathcal{P}) := \overline{H}(\mathcal{P})$. -/
def totalUncertainty (𝓟 : Set (Measure Y)) : ℝ :=
  upperEntropy 𝓟

/-- Definitional unfolding of `totalUncertainty`. -/
lemma totalUncertainty_def (𝓟 : Set (Measure Y)) :
    totalUncertainty 𝓟 = upperEntropy 𝓟 := by rfl

/-- Credal aleatoric uncertainty $\mathrm{AU}(\mathcal{P}) := \underline{H}(\mathcal{P})$. -/
def aleatoricUncertainty (𝓟 : Set (Measure Y)) : ℝ :=
  lowerEntropy 𝓟

/-- Definitional unfolding of `aleatoricUncertainty`. -/
lemma aleatoricUncertainty_def (𝓟 : Set (Measure Y)) :
    aleatoricUncertainty 𝓟 = lowerEntropy 𝓟 := by rfl

/-- Credal epistemic uncertainty $\mathrm{EU}(\mathcal{P}) := \overline{H}(\mathcal{P}) -
\underline{H}(\mathcal{P})$. -/
def epistemicUncertainty (𝓟 : Set (Measure Y)) : ℝ :=
  upperEntropy 𝓟 - lowerEntropy 𝓟

/-- Definitional unfolding of `epistemicUncertainty`. -/
lemma epistemicUncertainty_def (𝓟 : Set (Measure Y)) :
    epistemicUncertainty 𝓟 = upperEntropy 𝓟 - lowerEntropy 𝓟 := by rfl

/-- Additive credal uncertainty decomposition $\mathrm{TU}(\mathcal{P}) =
\mathrm{AU}(\mathcal{P}) + \mathrm{EU}(\mathcal{P})$. -/
theorem totalUncertainty_eq_aleatoric_add_epistemic (𝓟 : Set (Measure Y)) :
    totalUncertainty 𝓟 = aleatoricUncertainty 𝓟 + epistemicUncertainty 𝓟 := by
  rw [totalUncertainty_def, aleatoricUncertainty_def, epistemicUncertainty_def]
  ring

/-- The image `shannonEntropyBase2 '' 𝓟` is bounded above by $\log_2 |Y|$ for any set `𝓟` of
probability measures. -/
lemma bddAbove_shannonEntropyBase2_image [MeasurableSingletonClass Y] {𝓟 : Set (Measure Y)}
    (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) :
    BddAbove (shannonEntropyBase2 '' 𝓟) := by
  refine ⟨Real.logb 2 (Fintype.card Y), ?_⟩
  rintro _ ⟨P, hP, rfl⟩
  have _ := hprob P hP
  exact shannonEntropyBase2_le_logb_card P

/-- The image `shannonEntropyBase2 '' 𝓟` is bounded below by `0` for any set `𝓟` of probability
measures. -/
lemma bddBelow_shannonEntropyBase2_image {𝓟 : Set (Measure Y)}
    (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) :
    BddBelow (shannonEntropyBase2 '' 𝓟) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨P, hP, rfl⟩
  have _ := hprob P hP
  exact shannonEntropyBase2_nonneg P

/-- For any nonempty set `𝓟` of probability measures, $\mathrm{AU}(\mathcal{P}) \le
\mathrm{TU}(\mathcal{P})$. -/
theorem aleatoricUncertainty_le_totalUncertainty [MeasurableSingletonClass Y] {𝓟 : Set (Measure Y)}
    (hne : 𝓟.Nonempty) (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) :
    aleatoricUncertainty 𝓟 ≤ totalUncertainty 𝓟 := by
  rw [aleatoricUncertainty_def, totalUncertainty_def, lowerEntropy_def, upperEntropy_def]
  obtain ⟨P, hP⟩ := hne
  exact (csInf_le (bddBelow_shannonEntropyBase2_image hprob) ⟨P, hP, rfl⟩).trans
    (le_csSup (bddAbove_shannonEntropyBase2_image hprob) ⟨P, hP, rfl⟩)

/-- Epistemic uncertainty $\mathrm{EU}(\mathcal{P})$ is nonnegative for any nonempty set `𝓟` of
probability measures. -/
theorem epistemicUncertainty_nonneg [MeasurableSingletonClass Y] {𝓟 : Set (Measure Y)}
    (hne : 𝓟.Nonempty) (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) :
    0 ≤ epistemicUncertainty 𝓟 := by
  rw [epistemicUncertainty_def]
  exact sub_nonneg.mpr (aleatoricUncertainty_le_totalUncertainty hne hprob)

/-- Total uncertainty $\mathrm{TU}(\mathcal{P})$ is bounded above by $\log_2 |Y|$ for any set `𝓟`
of probability measures on a nonempty finite label set `Y`. -/
theorem totalUncertainty_le_logb_card [Nonempty Y] [MeasurableSingletonClass Y]
    {𝓟 : Set (Measure Y)} (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) :
    totalUncertainty 𝓟 ≤ Real.logb 2 (Fintype.card Y) := by
  by_cases hne : 𝓟.Nonempty
  · rw [totalUncertainty_def, upperEntropy_def]
    refine csSup_le (hne.image shannonEntropyBase2) ?_
    rintro _ ⟨P, hP, rfl⟩
    have _ := hprob P hP
    exact shannonEntropyBase2_le_logb_card P
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    rw [totalUncertainty_def, upperEntropy_def, Set.image_empty, Real.sSup_empty, Real.logb]
    exact div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos))
      (Real.log_pos (by norm_num)).le

end CredalUncertainties

section MixtureEntropy

variable {ι Y : Type*}

/-- Finite convex mixture $\sum_{s} \beta_s P_s$ of a family of measures `P_ex : ι → Measure Y`
weighted by `β : StdSimplex ℝ≥0 ι`. -/
def mixMeasure [Fintype ι] [MeasurableSpace Y] (β : StdSimplex ℝ≥0 ι) (P_ex : ι → Measure Y) :
    Measure Y :=
  ∑ s : ι, ((β.weights s : ℝ≥0) : ℝ≥0∞) • P_ex s

/-- Definitional unfolding of `mixMeasure`. -/
lemma mixMeasure_def [Fintype ι] [MeasurableSpace Y] (β : StdSimplex ℝ≥0 ι)
    (P_ex : ι → Measure Y) :
    mixMeasure β P_ex = ∑ s : ι, ((β.weights s : ℝ≥0) : ℝ≥0∞) • P_ex s := by rfl

/-- Any convex mixture of probability measures is a probability measure. -/
lemma isProbabilityMeasure_mixMeasure [Fintype ι] [MeasurableSpace Y] (β : StdSimplex ℝ≥0 ι)
    (P_ex : ι → Measure Y) (hP : ∀ s, IsProbabilityMeasure (P_ex s)) :
    IsProbabilityMeasure (mixMeasure β P_ex) := by
  refine ⟨?_⟩
  rw [mixMeasure_def, _root_.sum_apply]
  simp only [smul_apply, smul_eq_mul]
  have h1 : ∀ s : ι, ((β.weights s : ℝ≥0) : ℝ≥0∞) * P_ex s Set.univ = (β.weights s : ℝ≥0∞) :=
    fun s ↦ by
      have _ := hP s
      rw [measure_univ, mul_one]
  simp_rw [h1]
  rw [← ENNReal.coe_one, ← β.total_of_fintype]
  push_cast
  rfl

/-- Real-valued measure of an event `A` under `mixMeasure β P_ex`. -/
lemma mixMeasure_real [Fintype ι] [MeasurableSpace Y] (β : StdSimplex ℝ≥0 ι)
    (P_ex : ι → Measure Y) (hP : ∀ s, IsProbabilityMeasure (P_ex s)) (A : Set Y) :
    (mixMeasure β P_ex).real A = ∑ s : ι, (β.weights s : ℝ) * (P_ex s).real A := by
  rw [measureReal_def, mixMeasure_def, _root_.sum_apply]
  simp only [smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_sum fun s _ ↦ by
    have _ := hP s
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top (P_ex s) A)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, measureReal_def]

/-- Probability vector `measureToFun` of `mixMeasure β P_ex`. -/
lemma measureToFun_mixMeasure [Fintype ι] [MeasurableSpace Y] (β : StdSimplex ℝ≥0 ι)
    (P_ex : ι → Measure Y) (hP : ∀ s, IsProbabilityMeasure (P_ex s)) :
    measureToFun (mixMeasure β P_ex) =
      fun y ↦ ∑ s : ι, (β.weights s : ℝ) * measureToFun (P_ex s) y := by
  ext y
  simp_rw [measureToFun_apply]
  exact mixMeasure_real β P_ex hP {y}

/-- Any mixture `mixMeasure β P_ex` of elements from `S` lies in `credalHull S`. -/
theorem mixMeasure_mem_credalHull [Fintype ι] [MeasurableSpace Y]
    {S : Set (Measure Y)} {P_ex : ι → Measure Y} (hS : ∀ s, P_ex s ∈ S)
    (hP : ∀ s, IsProbabilityMeasure (P_ex s)) (β : StdSimplex ℝ≥0 ι) :
    mixMeasure β P_ex ∈ credalHull S := by
  rw [mem_credalHull_iff]
  refine ⟨isProbabilityMeasure_mixMeasure β P_ex hP, ?_⟩
  rw [mem_convexHull_iff_exists_fintype]
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  refine ⟨Fin (Fintype.card ι), inferInstance, fun i ↦ (β.weights (e i) : ℝ),
    fun i ↦ eventFun (P_ex (e i)), fun i ↦ NNReal.coe_nonneg _, ?_,
    fun i ↦ ⟨P_ex (e i), hS (e i), rfl⟩, ?_⟩
  · rw [e.sum_comp (fun s ↦ (β.weights s : ℝ))]
    exact_mod_cast β.total_of_fintype
  · ext A
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, eventFun_apply]
    rw [e.sum_comp (fun s ↦ (β.weights s : ℝ) * (P_ex s).real A)]
    exact (mixMeasure_real β P_ex hP A).symm

/-- A measure `P` belongs to `credalHull (Set.range P_ex)` if and only if `P = mixMeasure β P_ex`
for some simplex weights `β : StdSimplex ℝ≥0 ι`. -/
theorem mem_credalHull_iff_exists_mixMeasure [Fintype ι] [MeasurableSpace Y]
    {P_ex : ι → Measure Y} (hP_ex : ∀ s, IsProbabilityMeasure (P_ex s)) {P : Measure Y} :
    P ∈ credalHull (Set.range P_ex) ↔ ∃ β : StdSimplex ℝ≥0 ι, P = mixMeasure β P_ex := by
  classical
  constructor
  · intro hP
    rw [mem_credalHull_iff, mem_convexHull_iff_exists_fintype] at hP
    obtain ⟨hP_prob, κ, _, w, z, hw0, hw1, hz, hsum⟩ := hP
    have hz' : ∀ i : κ, ∃ s : ι, eventFun (P_ex s) = z i := fun i ↦ by
      obtain ⟨Q, ⟨s, rfl⟩, hQ⟩ := hz i
      exact ⟨s, hQ⟩
    choose idx hidx using hz'
    let βr : ι → ℝ := fun s ↦ ∑ i with idx i = s, w i
    have hβr0 : ∀ s, 0 ≤ βr s := fun s ↦ Finset.sum_nonneg fun i _ ↦ hw0 i
    have hβr1 : ∑ s : ι, βr s = 1 := by
      rw [← hw1]
      exact Finset.sum_fiberwise_of_maps_to (g := idx) (fun _ _ ↦ Finset.mem_univ _) w
    let β : StdSimplex ℝ≥0 ι := funToSimplex βr hβr0 hβr1
    refine ⟨β, ?_⟩
    have hmix_prob := isProbabilityMeasure_mixMeasure β P_ex hP_ex
    refine eventFun_inj_of_isFiniteMeasure ?_
    ext A
    have hmix_A : eventFun (mixMeasure β P_ex) A =
        ∑ s : ι, βr s * eventFun (P_ex s) A := by
      rw [eventFun_apply, mixMeasure_real β P_ex hP_ex A]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [funToSimplex_weights, eventFun_apply]
    have hP_A : eventFun P A = ∑ i : κ, w i * eventFun (P_ex (idx i)) A := by
      have hA := congrFun hsum A
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hA
      rw [← hA]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← hidx i]
    rw [hmix_A, hP_A]
    have hsplit : ∀ s : ι, βr s * eventFun (P_ex s) A =
        ∑ i with idx i = s, w i * eventFun (P_ex (idx i)) A := fun s ↦ by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [(Finset.mem_filter.mp hi).2]
    simp_rw [hsplit]
    exact (Finset.sum_fiberwise_of_maps_to (g := idx) (fun _ _ ↦ Finset.mem_univ _)
      (fun i ↦ w i * eventFun (P_ex (idx i)) A)).symm
  · rintro ⟨β, rfl⟩
    exact mixMeasure_mem_credalHull Set.mem_range_self hP_ex β

/-- Supremum of convex combinations of extreme entropies:
$\sup_{\beta \in \Delta^{S-1}} \sum_s \beta_s H(P_s)$. -/
def supConvexEntropy [Fintype ι] [Fintype Y] [MeasurableSpace Y] (P_ex : ι → Measure Y) : ℝ :=
  sSup (Set.range fun β : StdSimplex ℝ≥0 ι ↦ ∑ s, (β.weights s : ℝ) * shannonEntropyBase2 (P_ex s))

/-- Definitional unfolding of `supConvexEntropy`. -/
lemma supConvexEntropy_def [Fintype ι] [Fintype Y] [MeasurableSpace Y] (P_ex : ι → Measure Y) :
    supConvexEntropy P_ex =
      sSup (Set.range fun β : StdSimplex ℝ≥0 ι ↦
        ∑ s, (β.weights s : ℝ) * shannonEntropyBase2 (P_ex s)) := by rfl

private lemma convex_sum_le_sup' [Fintype ι] [Nonempty ι] (β : StdSimplex ℝ≥0 ι) (f : ι → ℝ) :
    ∑ s, (β.weights s : ℝ) * f s ≤ Finset.univ.sup' Finset.univ_nonempty f := by
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty f
  calc
    ∑ s, (β.weights s : ℝ) * f s
      ≤ ∑ s, (β.weights s : ℝ) * M :=
        Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
          (Finset.le_sup' f (Finset.mem_univ s)) (NNReal.coe_nonneg _)
    _ = M := by
        rw [← Finset.sum_mul, show (∑ s, (β.weights s : ℝ)) = 1 from by
          exact_mod_cast β.total_of_fintype, one_mul]

private lemma bddAbove_convex_entropy [Fintype ι] [Nonempty ι] [Fintype Y] [MeasurableSpace Y]
    (P_ex : ι → Measure Y) :
    BddAbove (Set.range fun β : StdSimplex ℝ≥0 ι ↦
      ∑ s, (β.weights s : ℝ) * shannonEntropyBase2 (P_ex s)) := by
  refine ⟨Finset.univ.sup' Finset.univ_nonempty fun s ↦ shannonEntropyBase2 (P_ex s), ?_⟩
  rintro _ ⟨β, rfl⟩
  exact convex_sum_le_sup' β _

/-- The supremum of convex combinations of entropies equals the maximum entropy:
$\sup_{\beta \in \Delta^{S-1}} \sum_s \beta_s H(P_s) = \max_s H(P_s)$. -/
theorem supConvexEntropy_eq_sup' [Fintype ι] [Nonempty ι] [Fintype Y] [MeasurableSpace Y]
    (P_ex : ι → Measure Y) :
    supConvexEntropy P_ex =
      Finset.univ.sup' Finset.univ_nonempty fun s ↦ shannonEntropyBase2 (P_ex s) := by
  classical
  rw [supConvexEntropy_def]
  have hne : (Set.range fun β : StdSimplex ℝ≥0 ι ↦
      ∑ s, (β.weights s : ℝ) * shannonEntropyBase2 (P_ex s)).Nonempty :=
    ⟨_, StdSimplex.single (Classical.arbitrary ι), rfl⟩
  have hbdd := bddAbove_convex_entropy P_ex
  apply le_antisymm
  · refine csSup_le hne ?_
    rintro _ ⟨β, rfl⟩
    exact convex_sum_le_sup' β _
  · refine Finset.sup'_le _ _ fun s₀ _ ↦ ?_
    refine le_csSup hbdd ⟨StdSimplex.single s₀, ?_⟩
    simp only [StdSimplex.single, Finsupp.single_apply]
    rw [Finset.sum_eq_single s₀ (fun s _ hs ↦ by simp [hs.symm])
      (fun h ↦ False.elim (h (Finset.mem_univ s₀)))]
    simp

/-- **Mixture entropy lower bound (concavity)** without any independence hypothesis:
$\sum_s \beta_s H(P_s) \le H(\sum_s \beta_s P_s)$. -/
theorem weighted_shannonEntropyBase2_le_mixMeasure [Fintype ι] [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (β : StdSimplex ℝ≥0 ι) (P_ex : ι → Measure Y)
    (hP : ∀ s, IsProbabilityMeasure (P_ex s)) :
    ∑ s, (β.weights s : ℝ) * shannonEntropyBase2 (P_ex s) ≤
      shannonEntropyBase2 (mixMeasure β P_ex) := by
  let Q : Measure Y := mixMeasure β P_ex
  have hQ_prob : IsProbabilityMeasure Q := isProbabilityMeasure_mixMeasure β P_ex hP
  let q : Y → ℝ := fun y ↦ Q.real {y}
  let p : ι → Y → ℝ := fun s y ↦ (P_ex s).real {y}
  have hq_eq : ∀ y : Y, q y = ∑ s, (β.weights s : ℝ) * p s y :=
    fun y ↦ mixMeasure_real β P_ex hP {y}
  have hq_nn : ∀ y : Y, 0 ≤ q y := fun _ ↦ measureReal_nonneg
  have hp_nn : ∀ s y, 0 ≤ p s y := fun _ _ ↦ measureReal_nonneg
  have hq_sum : ∑ y : Y, q y = 1 := by simp [q]
  have hp_sum : ∀ s : ι, ∑ y : Y, p s y = 1 := fun s ↦ by
    have _ := hP s
    simp [p]
  have hkl_nn : ∀ s : ι, 0 ≤ (β.weights s : ℝ) * discreteKLDiv (p s) q := fun s ↦ by
    by_cases hβ : (β.weights s : ℝ) = 0
    · simp [hβ]
    · have hβ_pos : 0 < (β.weights s : ℝ) := lt_of_le_of_ne (NNReal.coe_nonneg _) (Ne.symm hβ)
      refine mul_nonneg hβ_pos.le (discreteKLDiv_nonneg (hp_nn s) hq_nn (hp_sum s) hq_sum ?_)
      intro y hqy
      have hterm0 : (β.weights s : ℝ) * p s y = 0 := by
        have hsum0 : ∑ t : ι, (β.weights t : ℝ) * p t y = 0 := (hq_eq y).symm.trans hqy
        exact (Finset.sum_eq_zero_iff_of_nonneg fun t _ ↦
          mul_nonneg (NNReal.coe_nonneg _) (hp_nn t y)).mp hsum0 s (Finset.mem_univ s)
      exact (mul_eq_zero.mp hterm0).resolve_left hβ
  have hkl_eq : ∀ s : ι, (β.weights s : ℝ) * discreteKLDiv (p s) q =
      -(β.weights s : ℝ) * shannonEntropyReal (P_ex s) -
        ∑ y : Y, ((β.weights s : ℝ) * p s y) * Real.log (q y) := fun s ↦ by
    by_cases hβ : (β.weights s : ℝ) = 0
    · simp [hβ]
    · have hβ_pos : 0 < (β.weights s : ℝ) := lt_of_le_of_ne (NNReal.coe_nonneg _) (Ne.symm hβ)
      rw [discreteKLDiv_eq_sum, Finset.mul_sum, shannonEntropyReal_def, neg_mul, Finset.mul_sum,
        ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hpsy : p s y = 0
      · simp [p, hpsy]
      · have hpsy_pos : 0 < p s y := lt_of_le_of_ne (hp_nn s y) (Ne.symm hpsy)
        have hqy_pos : 0 < q y := by
          rw [hq_eq y]
          exact lt_of_lt_of_le (mul_pos hβ_pos hpsy_pos)
            (Finset.single_le_sum (fun t _ ↦ mul_nonneg (NNReal.coe_nonneg _) (hp_nn t y))
              (Finset.mem_univ s))
        rw [Real.negMulLog_def, Real.log_div hpsy hqy_pos.ne']
        dsimp only [p]
        ring
  have htot_nn : 0 ≤ ∑ s : ι, (β.weights s : ℝ) * discreteKLDiv (p s) q :=
    Finset.sum_nonneg fun s _ ↦ hkl_nn s
  simp_rw [hkl_eq, Finset.sum_sub_distrib] at htot_nn
  rw [Finset.sum_comm] at htot_nn
  simp_rw [← Finset.sum_mul] at htot_nn
  have hq_ent : ∑ y : Y, (∑ s : ι, (β.weights s : ℝ) * p s y) * Real.log (q y) =
      -shannonEntropyReal Q := by
    rw [shannonEntropyReal_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← hq_eq y, Real.negMulLog_def]
    dsimp only [q]
    ring
  rw [hq_ent] at htot_nn
  have hreal_le : ∑ s : ι, (β.weights s : ℝ) * shannonEntropyReal (P_ex s) ≤
      shannonEntropyReal Q := by
    have hsum_neg :
        ∑ s : ι, -(β.weights s : ℝ) * shannonEntropyReal (P_ex s) =
          -(∑ s : ι, (β.weights s : ℝ) * shannonEntropyReal (P_ex s)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun s _ ↦ neg_mul _ _
    rw [hsum_neg] at htot_nn
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdiv := div_le_div_of_nonneg_right hreal_le hlog2.le
  rw [Finset.sum_div] at hdiv
  simpa only [shannonEntropyBase2_def, mul_div_assoc] using hdiv

/-- **Mixture entropy upper bound via mixing entropy** (without any independence hypothesis):
$H(\sum_s \beta_s P_s) \le \sum_s \beta_s H(P_s) + H(\mathrm{Cat}(\beta))$. -/
theorem shannonEntropyBase2_mixMeasure_le_add_entropy [Fintype ι] [Fintype Y]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (β : StdSimplex ℝ≥0 ι) (P_ex : ι → Measure Y)
    (hP : ∀ s, IsProbabilityMeasure (P_ex s)) :
    shannonEntropyBase2 (mixMeasure β P_ex) ≤
      ∑ s, (β.weights s : ℝ) * shannonEntropyBase2 (P_ex s) +
        shannonEntropyBase2 (categoricalMeasure β) := by
  classical
  have hP_inst : ∀ s, IsProbabilityMeasure (P_ex s) := hP
  let w : ι × Y → ℝ≥0∞ := fun (s, y) ↦ (β.weights s : ℝ≥0∞) * measureToPMF (P_ex s) y
  have hysum : ∀ s : ι, ∑ y : Y, measureToPMF (P_ex s) y = 1 := fun s ↦
    (tsum_fintype (f := fun y ↦ measureToPMF (P_ex s) y)).symm.trans
      (measureToPMF (P_ex s)).tsum_coe
  have hw_sum : ∑ p : ι × Y, w p = 1 := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ s : ι, ∑ y : Y, w (s, y) = (β.weights s : ℝ≥0∞) := fun s ↦ by
      dsimp only [w]
      rw [← Finset.mul_sum, hysum s, mul_one]
    simp_rw [hinner]
    rw [← ENNReal.coe_one, ← β.total_of_fintype]
    push_cast
    rfl
  let joint : PMF (ι × Y) := PMF.ofFintype w hw_sum
  have hjoint_fst : joint.map Prod.fst = simplexToPMF β := by
    rw [PMF.map_fst_eq_iff_fintype]
    intro s
    simp only [joint, PMF.ofFintype_apply, w, simplexToPMF_apply]
    rw [← Finset.mul_sum, hysum s, mul_one]
  have hmix_prob : IsProbabilityMeasure (mixMeasure β P_ex) :=
    isProbabilityMeasure_mixMeasure β P_ex hP
  have hjoint_snd : joint.map Prod.snd = measureToPMF (mixMeasure β P_ex) := by
    rw [PMF.map_snd_eq_iff_fintype]
    intro y
    simp only [joint, PMF.ofFintype_apply, w, measureToPMF_apply, mixMeasure_def,
      _root_.sum_apply, smul_apply, smul_eq_mul]
  have hfiber_eq : ∀ (s : ι) (hs : joint.map Prod.fst s ≠ 0),
      joint.fiberCond Prod.fst s hs = (measureToPMF (P_ex s)).map (Prod.mk s) := by
    intro s hs
    have hβ_ne : (β.weights s : ℝ≥0∞) ≠ 0 := by
      simpa [hjoint_fst, simplexToPMF_apply] using hs
    have hmap_apply : ∀ (t : ι) (y : Y),
        (measureToPMF (P_ex s)).map (Prod.mk s) (t, y) =
          if t = s then measureToPMF (P_ex s) y else 0 := fun t y ↦ by
      split_ifs with ht
      · subst ht
        rw [PMF.map_apply, tsum_eq_single y (fun a ha ↦ by simp [ha.symm])]
        simp
      · rw [PMF.map_apply]
        refine tsum_eq_zero_iff.mpr fun a ↦ ?_
        simp [ht]
    ext ⟨t, y⟩
    rw [PMF.fiberCond_apply, hjoint_fst, hmap_apply t y]
    split_ifs with ht
    · subst ht
      rw [Set.indicator_of_mem (by simp)]
      simp only [joint, PMF.ofFintype_apply, w, simplexToPMF_apply]
      rw [mul_comm (β.weights t : ℝ≥0∞), mul_assoc,
        ENNReal.mul_inv_cancel hβ_ne ENNReal.coe_ne_top, mul_one]
    · rw [Set.indicator_of_notMem (by simp [ht]), zero_mul]
  have hle_joint : pmfShannonEntropyReal (joint.map Prod.snd) ≤ pmfShannonEntropyReal joint :=
    pmfShannonEntropyReal_map_le joint Prod.snd
  rw [pmfShannonEntropyReal_grouping joint Prod.fst] at hle_joint
  have hcond_sum : (∑ s : ι, if hs : joint.map Prod.fst s ≠ 0 then
        (joint.map Prod.fst s).toReal * pmfShannonEntropyReal (joint.fiberCond Prod.fst s hs)
      else 0) =
      ∑ s : ι, (β.weights s : ℝ) * shannonEntropyReal (P_ex s) := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    split_ifs with hs
    · rw [hfiber_eq s hs, pmfShannonEntropyReal_map_of_injective _
        (fun y₁ y₂ h ↦ (Prod.ext_iff.mp h).2), hjoint_fst, simplexToPMF_toReal,
        ← shannonEntropyReal_toMeasure, measureToPMF_toMeasure]
    · push Not at hs
      rw [hjoint_fst, simplexToPMF_apply] at hs
      have hβ0 : β.weights s = 0 := by exact_mod_cast hs
      simp [hβ0]
  rw [hjoint_snd, hcond_sum, hjoint_fst] at hle_joint
  have hlhs_eq : pmfShannonEntropyReal (measureToPMF (mixMeasure β P_ex)) =
      shannonEntropyReal (mixMeasure β P_ex) := by
    rw [← shannonEntropyReal_toMeasure, measureToPMF_toMeasure]
  have hfst_eq : pmfShannonEntropyReal (simplexToPMF β) =
      shannonEntropyReal (categoricalMeasure β) := by
    rw [← measureToPMF_categoricalMeasure, ← shannonEntropyReal_toMeasure, measureToPMF_toMeasure]
  rw [hlhs_eq, hfst_eq] at hle_joint
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdiv := div_le_div_of_nonneg_right hle_joint hlog2.le
  rw [add_div, Finset.sum_div, add_comm (shannonEntropyReal (categoricalMeasure β) / Real.log 2)]
    at hdiv
  simpa only [shannonEntropyBase2_def, mul_div_assoc] using hdiv

/-- **Mixture entropy upper bound via $\log_2 |\iota|$** (without any independence hypothesis):
$H(\sum_s \beta_s P_s) \le \sum_s \beta_s H(P_s) + \log_2 |\iota|$. -/
theorem shannonEntropyBase2_mixMeasure_le_add_logb [Fintype ι] [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (β : StdSimplex ℝ≥0 ι) (P_ex : ι → Measure Y)
    (hP : ∀ s, IsProbabilityMeasure (P_ex s)) :
    shannonEntropyBase2 (mixMeasure β P_ex) ≤
      ∑ s, (β.weights s : ℝ) * shannonEntropyBase2 (P_ex s) + Real.logb 2 (Fintype.card ι) := by
  let _ : MeasurableSpace ι := ⊤
  have _ : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
  have h1 := shannonEntropyBase2_mixMeasure_le_add_entropy β P_ex hP
  have h2 : shannonEntropyBase2 (categoricalMeasure β) ≤ Real.logb 2 (Fintype.card ι) :=
    shannonEntropyBase2_le_logb_card (categoricalMeasure β)
  linarith

end MixtureEntropy

section FGCSBoundsAndCorollaries

private lemma isProbabilityMeasure_of_range_eq_extremeMeasures {ι Y : Type*}
    [MeasurableSpace Y] {𝓟 : Set (Measure Y)} (h𝓟 : IsFGCS 𝓟) {P_ex : ι → Measure Y}
    (h_range : Set.range P_ex = extremeMeasures 𝓟) (s : ι) : IsProbabilityMeasure (P_ex s) := by
  have hs_mem : P_ex s ∈ extremeMeasures 𝓟 := h_range ▸ Set.mem_range_self s
  exact (isFGCS_iff.mp h𝓟).1.isProbabilityMeasure (extremeMeasures_subset 𝓟 hs_mem)

private lemma mem_iff_exists_mixMeasure_of_isFGCS {ι Y : Type*} [Fintype ι] [Finite Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] {𝓟 : Set (Measure Y)} (h𝓟 : IsFGCS 𝓟)
    {P_ex : ι → Measure Y} (h_range : Set.range P_ex = extremeMeasures 𝓟) {P : Measure Y} :
    P ∈ 𝓟 ↔ ∃ β : StdSimplex ℝ≥0 ι, P = mixMeasure β P_ex := by
  have hcred : 𝓟 = credalHull (Set.range P_ex) := by
    rw [h_range]
    exact isFGCS_eq_credalHull_extremeMeasures h𝓟
  rw [hcred]
  exact mem_credalHull_iff_exists_mixMeasure
    (isProbabilityMeasure_of_range_eq_extremeMeasures h𝓟 h_range)

private lemma inf'_image_eq_sInf {ι Y : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Y]
    (P_ex : ι → Measure Y) (f : Measure Y → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty (fun s ↦ f (P_ex s)) = sInf (f '' Set.range P_ex) := by
  apply le_antisymm
  · refine le_csInf ((Set.range_nonempty P_ex).image f) ?_
    rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
    exact Finset.inf'_le (fun s ↦ f (P_ex s)) (Finset.mem_univ s)
  · rw [Finset.le_inf'_iff]
    intro s _
    refine csInf_le ⟨Finset.univ.inf' Finset.univ_nonempty (fun t ↦ f (P_ex t)), ?_⟩
      ⟨P_ex s, ⟨s, rfl⟩, rfl⟩
    rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    exact Finset.inf'_le (fun t ↦ f (P_ex t)) (Finset.mem_univ t)

section OperativeBounds

variable {ι Y : Type*} [Fintype Y] [MeasurableSpace Y]

/-- Operative lower bound $l[\mathrm{TU}(\mathcal{P})]$ on credal total uncertainty. -/
def tuLowerBound [Fintype ι] [Nonempty ι] (P_ex : ι → Measure Y) : ℝ :=
  max (supConvexEntropy P_ex)
    (Finset.univ.sup' Finset.univ_nonempty fun s ↦ shannonEntropyBase2 (P_ex s))

/-- Definitional unfolding of `tuLowerBound`. -/
lemma tuLowerBound_def [Fintype ι] [Nonempty ι] (P_ex : ι → Measure Y) :
    tuLowerBound P_ex =
      max (supConvexEntropy P_ex)
        (Finset.univ.sup' Finset.univ_nonempty fun s ↦ shannonEntropyBase2 (P_ex s)) := by rfl

/-- `tuLowerBound P_ex` simplifies to `supConvexEntropy P_ex`. -/
lemma tuLowerBound_eq_supConvexEntropy [Fintype ι] [Nonempty ι] (P_ex : ι → Measure Y) :
    tuLowerBound P_ex = supConvexEntropy P_ex := by
  rw [tuLowerBound_def, supConvexEntropy_eq_sup', max_self]

/-- `tuLowerBound P_ex` simplifies to the maximum extreme-point entropy. -/
lemma tuLowerBound_eq_sup' [Fintype ι] [Nonempty ι] (P_ex : ι → Measure Y) :
    tuLowerBound P_ex =
      Finset.univ.sup' Finset.univ_nonempty fun s ↦ shannonEntropyBase2 (P_ex s) := by
  rw [tuLowerBound_eq_supConvexEntropy, supConvexEntropy_eq_sup']

/-- Operative upper bound $u[\mathrm{TU}(\mathcal{P})]$ on credal total uncertainty. -/
def tuUpperBound [Fintype ι] (P_ex : ι → Measure Y) : ℝ :=
  supConvexEntropy P_ex + Real.logb 2 (Fintype.card ι)

/-- Definitional unfolding of `tuUpperBound`. -/
lemma tuUpperBound_def [Fintype ι] (P_ex : ι → Measure Y) :
    tuUpperBound P_ex = supConvexEntropy P_ex + Real.logb 2 (Fintype.card ι) := by rfl

end OperativeBounds

variable {ι Y : Type*} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]

/-- The lower Shannon entropy of a nonempty FGCS equals the minimum entropy among its extreme
elements. -/
theorem lowerEntropy_eq_inf'_extreme [Fintype ι] [Nonempty ι] {𝓟 : Set (Measure Y)}
    (h𝓟 : IsFGCS 𝓟) (h𝓟_ne : 𝓟.Nonempty) {P_ex : ι → Measure Y}
    (h_range : Set.range P_ex = extremeMeasures 𝓟) :
    lowerEntropy 𝓟 =
      Finset.univ.inf' Finset.univ_nonempty fun s ↦ shannonEntropyBase2 (P_ex s) := by
  have hP_ex := isProbabilityMeasure_of_range_eq_extremeMeasures h𝓟 h_range
  rw [lowerEntropy_def]
  apply le_antisymm
  · rw [Finset.le_inf'_iff]
    intro s _
    have hs_mem : P_ex s ∈ 𝓟 := extremeMeasures_subset 𝓟 (h_range ▸ Set.mem_range_self s)
    exact csInf_le (bddBelow_shannonEntropyBase2_image fun _ hP ↦
        (isFGCS_iff.mp h𝓟).1.isProbabilityMeasure hP)
      ⟨P_ex s, hs_mem, rfl⟩
  · refine le_csInf (h𝓟_ne.image shannonEntropyBase2) ?_
    rintro _ ⟨P, hP, rfl⟩
    obtain ⟨β, rfl⟩ := (mem_iff_exists_mixMeasure_of_isFGCS h𝓟 h_range).mp hP
    let m : ℝ := Finset.univ.inf' Finset.univ_nonempty fun s ↦ shannonEntropyBase2 (P_ex s)
    have hm_le : m ≤ ∑ s, (β.weights s : ℝ) * shannonEntropyBase2 (P_ex s) := by
      calc
        m = ∑ s, (β.weights s : ℝ) * m := by
              rw [← Finset.sum_mul, show (∑ s, (β.weights s : ℝ)) = 1 from by
                exact_mod_cast β.total_of_fintype, one_mul]
        _ ≤ ∑ s, (β.weights s : ℝ) * shannonEntropyBase2 (P_ex s) :=
              Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
                (Finset.inf'_le (fun s ↦ shannonEntropyBase2 (P_ex s)) (Finset.mem_univ s))
                (NNReal.coe_nonneg _)
    exact hm_le.trans (weighted_shannonEntropyBase2_le_mixMeasure β P_ex hP_ex)

/-- Lower entropy of a nonempty FGCS equals the lower entropy of its set of extreme elements
(`AU(𝓟) = AU(ex 𝓟)`). -/
theorem lowerEntropy_eq_lowerEntropy_extremeMeasures {𝓟 : Set (Measure Y)} (h𝓟 : IsFGCS 𝓟)
    (h𝓟_ne : 𝓟.Nonempty) : lowerEntropy 𝓟 = lowerEntropy (extremeMeasures 𝓟) := by
  let _ : Fintype ↥(extremeMeasures 𝓟) := (isFGCS_iff.mp h𝓟).2.fintype
  have _ : Nonempty ↥(extremeMeasures 𝓟) :=
    ((isFGCS_iff.mp h𝓟).1.extremeMeasures_nonempty h𝓟_ne).to_subtype
  have hrange : Set.range (Subtype.val : ↥(extremeMeasures 𝓟) → Measure Y) = extremeMeasures 𝓟 :=
    Subtype.range_coe
  rw [lowerEntropy_eq_inf'_extreme h𝓟 h𝓟_ne hrange, lowerEntropy_def,
    inf'_image_eq_sInf Subtype.val shannonEntropyBase2, hrange]

/-- Convex-combination lower bound on the upper Shannon entropy of an FGCS:
$\sup_{\beta \in \Delta^{S-1}} \sum_s \beta_s H(P_s^{\mathrm{ex}}) \le
\overline{H}(\mathcal{P})$. -/
theorem supConvexEntropy_le_upperEntropy [Fintype ι] [Nonempty ι] {𝓟 : Set (Measure Y)}
    (h𝓟 : IsFGCS 𝓟) {P_ex : ι → Measure Y} (h_range : Set.range P_ex = extremeMeasures 𝓟) :
    supConvexEntropy P_ex ≤ upperEntropy 𝓟 := by
  have hP_ex := isProbabilityMeasure_of_range_eq_extremeMeasures h𝓟 h_range
  rw [supConvexEntropy_def, upperEntropy_def]
  have hne : (Set.range fun β : StdSimplex ℝ≥0 ι ↦
      ∑ s, (β.weights s : ℝ) * shannonEntropyBase2 (P_ex s)).Nonempty :=
    ⟨_, StdSimplex.single (Classical.arbitrary ι), rfl⟩
  refine csSup_le hne ?_
  rintro _ ⟨β, rfl⟩
  have hmix_mem : mixMeasure β P_ex ∈ 𝓟 :=
    (mem_iff_exists_mixMeasure_of_isFGCS h𝓟 h_range).mpr ⟨β, rfl⟩
  exact (weighted_shannonEntropyBase2_le_mixMeasure β P_ex hP_ex).trans
    (le_csSup (bddAbove_shannonEntropyBase2_image fun _ hP ↦
        (isFGCS_iff.mp h𝓟).1.isProbabilityMeasure hP)
      ⟨mixMeasure β P_ex, hmix_mem, rfl⟩)

/-- Mixing-entropy upper bound on the upper Shannon entropy of a nonempty FGCS:
$\overline{H}(\mathcal{P}) \le \sup_{\beta \in \Delta^{S-1}} (\sum_s \beta_s H(P_s^{\mathrm{ex}}) +
H(\mathrm{Cat}(\beta)))$. -/
theorem upperEntropy_le_sup_add_entropy [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {𝓟 : Set (Measure Y)} (h𝓟 : IsFGCS 𝓟) (h𝓟_ne : 𝓟.Nonempty)
    {P_ex : ι → Measure Y} (h_range : Set.range P_ex = extremeMeasures 𝓟) :
    upperEntropy 𝓟 ≤
      sSup (Set.range fun β : StdSimplex ℝ≥0 ι ↦
        ∑ s, (β.weights s : ℝ) * shannonEntropyBase2 (P_ex s) +
          shannonEntropyBase2 (categoricalMeasure β)) := by
  have hP_ex := isProbabilityMeasure_of_range_eq_extremeMeasures h𝓟 h_range
  have hbdd : BddAbove (Set.range fun β : StdSimplex ℝ≥0 ι ↦
      ∑ s, (β.weights s : ℝ) * shannonEntropyBase2 (P_ex s) +
        shannonEntropyBase2 (categoricalMeasure β)) := by
    refine ⟨Real.logb 2 (Fintype.card Y) + Real.logb 2 (Fintype.card ι), ?_⟩
    rintro _ ⟨β, rfl⟩
    have h1 : ∑ s, (β.weights s : ℝ) * shannonEntropyBase2 (P_ex s) ≤
        Real.logb 2 (Fintype.card Y) := by
      calc
        ∑ s, (β.weights s : ℝ) * shannonEntropyBase2 (P_ex s)
          ≤ ∑ s, (β.weights s : ℝ) * Real.logb 2 (Fintype.card Y) :=
            Finset.sum_le_sum fun s _ ↦ by
              have _ := hP_ex s
              exact mul_le_mul_of_nonneg_left (shannonEntropyBase2_le_logb_card (P_ex s))
                (NNReal.coe_nonneg _)
        _ = Real.logb 2 (Fintype.card Y) := by
            rw [← Finset.sum_mul, show (∑ s, (β.weights s : ℝ)) = 1 from by
              exact_mod_cast β.total_of_fintype, one_mul]
    have h2 : shannonEntropyBase2 (categoricalMeasure β) ≤ Real.logb 2 (Fintype.card ι) :=
      shannonEntropyBase2_le_logb_card (categoricalMeasure β)
    linarith
  rw [upperEntropy_def]
  refine csSup_le (h𝓟_ne.image shannonEntropyBase2) ?_
  rintro _ ⟨P, hP, rfl⟩
  obtain ⟨β, rfl⟩ := (mem_iff_exists_mixMeasure_of_isFGCS h𝓟 h_range).mp hP
  exact (shannonEntropyBase2_mixMeasure_le_add_entropy β P_ex hP_ex).trans
    (le_csSup hbdd ⟨β, rfl⟩)

/-- Cardinality-logarithm upper bound on the upper Shannon entropy of a nonempty FGCS:
$\overline{H}(\mathcal{P}) \le \sup_{\beta \in \Delta^{S-1}} \sum_s \beta_s H(P_s^{\mathrm{ex}}) +
\log_2 |\iota|$. -/
theorem upperEntropy_le_supConvexEntropy_add_logb [Fintype ι] [Nonempty ι] {𝓟 : Set (Measure Y)}
    (h𝓟 : IsFGCS 𝓟) (h𝓟_ne : 𝓟.Nonempty) {P_ex : ι → Measure Y}
    (h_range : Set.range P_ex = extremeMeasures 𝓟) :
    upperEntropy 𝓟 ≤ supConvexEntropy P_ex + Real.logb 2 (Fintype.card ι) := by
  have hP_ex := isProbabilityMeasure_of_range_eq_extremeMeasures h𝓟 h_range
  have hbdd := bddAbove_convex_entropy P_ex
  rw [upperEntropy_def]
  refine csSup_le (h𝓟_ne.image shannonEntropyBase2) ?_
  rintro _ ⟨P, hP, rfl⟩
  obtain ⟨β, rfl⟩ := (mem_iff_exists_mixMeasure_of_isFGCS h𝓟 h_range).mp hP
  have hconv : ∑ s, (β.weights s : ℝ) * shannonEntropyBase2 (P_ex s) ≤ supConvexEntropy P_ex :=
    le_csSup hbdd ⟨β, rfl⟩
  linarith [shannonEntropyBase2_mixMeasure_le_add_logb β P_ex hP_ex]

/-- The maximum Shannon entropy among the extreme elements of an FGCS does not exceed its upper
entropy: $\overline{H}(P^{\mathrm{ex}}) \le \overline{H}(\mathcal{P})$. -/
theorem sup'_extreme_le_upperEntropy [Fintype ι] [Nonempty ι] {𝓟 : Set (Measure Y)}
    (h𝓟 : IsFGCS 𝓟) {P_ex : ι → Measure Y} (h_range : Set.range P_ex = extremeMeasures 𝓟) :
    (Finset.univ.sup' Finset.univ_nonempty fun s ↦ shannonEntropyBase2 (P_ex s)) ≤
      upperEntropy 𝓟 := by
  rw [upperEntropy_def]
  refine Finset.sup'_le _ _ fun s _ ↦ ?_
  have hs_mem : P_ex s ∈ 𝓟 := extremeMeasures_subset 𝓟 (h_range ▸ Set.mem_range_self s)
  exact le_csSup (bddAbove_shannonEntropyBase2_image fun _ hP ↦
      (isFGCS_iff.mp h𝓟).1.isProbabilityMeasure hP)
    ⟨P_ex s, hs_mem, rfl⟩

/-- For any nonempty FGCS, total uncertainty $\mathrm{TU}(\mathcal{P})$ lies in the interval
$[l[\mathrm{TU}(\mathcal{P})], u[\mathrm{TU}(\mathcal{P})]]$. -/
theorem totalUncertainty_mem_Icc [Fintype ι] [Nonempty ι] {𝓟 : Set (Measure Y)} (h𝓟 : IsFGCS 𝓟)
    (h𝓟_ne : 𝓟.Nonempty) {P_ex : ι → Measure Y} (h_range : Set.range P_ex = extremeMeasures 𝓟) :
    totalUncertainty 𝓟 ∈ Set.Icc (tuLowerBound P_ex) (tuUpperBound P_ex) := by
  rw [Set.mem_Icc, totalUncertainty_def, tuLowerBound_def, tuUpperBound_def]
  exact ⟨max_le (supConvexEntropy_le_upperEntropy h𝓟 h_range)
      (sup'_extreme_le_upperEntropy h𝓟 h_range),
    upperEntropy_le_supConvexEntropy_add_logb h𝓟 h𝓟_ne h_range⟩

/-- For any nonempty FGCS, aleatoric uncertainty $\mathrm{AU}(\mathcal{P})$ equals the minimum
Shannon entropy among its extreme elements. -/
theorem aleatoricUncertainty_eq_inf'_extreme [Fintype ι] [Nonempty ι] {𝓟 : Set (Measure Y)}
    (h𝓟 : IsFGCS 𝓟) (h𝓟_ne : 𝓟.Nonempty) {P_ex : ι → Measure Y}
    (h_range : Set.range P_ex = extremeMeasures 𝓟) :
    aleatoricUncertainty 𝓟 =
      Finset.univ.inf' Finset.univ_nonempty fun s ↦ shannonEntropyBase2 (P_ex s) :=
  lowerEntropy_eq_inf'_extreme h𝓟 h𝓟_ne h_range

/-- For any nonempty FGCS, epistemic uncertainty $\mathrm{EU}(\mathcal{P})$ lies in
$[\max\{0, l[\mathrm{TU}(\mathcal{P})] - \underline{H}(P^{\mathrm{ex}})\},
u[\mathrm{TU}(\mathcal{P})] - \underline{H}(P^{\mathrm{ex}})]$. -/
theorem epistemicUncertainty_mem_Icc [Fintype ι] [Nonempty ι] {𝓟 : Set (Measure Y)}
    (h𝓟 : IsFGCS 𝓟) (h𝓟_ne : 𝓟.Nonempty) {P_ex : ι → Measure Y}
    (h_range : Set.range P_ex = extremeMeasures 𝓟) :
    epistemicUncertainty 𝓟 ∈
      Set.Icc
        (max 0 (tuLowerBound P_ex -
          Finset.univ.inf' Finset.univ_nonempty fun s ↦ shannonEntropyBase2 (P_ex s)))
        (tuUpperBound P_ex -
          Finset.univ.inf' Finset.univ_nonempty fun s ↦ shannonEntropyBase2 (P_ex s)) := by
  have htu := totalUncertainty_mem_Icc h𝓟 h𝓟_ne h_range
  have hau := aleatoricUncertainty_eq_inf'_extreme h𝓟 h𝓟_ne h_range
  have heu_nn := epistemicUncertainty_nonneg h𝓟_ne fun _ hP ↦
    (isFGCS_iff.mp h𝓟).1.isProbabilityMeasure hP
  rw [totalUncertainty_def] at htu
  rw [aleatoricUncertainty_def] at hau
  rw [epistemicUncertainty_def, hau] at heu_nn
  rw [Set.mem_Icc, epistemicUncertainty_def, hau]
  exact ⟨max_le heu_nn (sub_le_sub_right htu.1 _), sub_le_sub_right htu.2 _⟩

end FGCSBoundsAndCorollaries

section PredictiveCredalBounds

variable {ι κ Y : Type*} [Fintype Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]

private lemma predictiveCredalSet_nonempty [Finite ι] [Nonempty ι]
    (n : Y → ℝ) (q : ι → Y → ℝ) (hn : ∀ j, 0 ≤ n j) (hq : ∀ s j, 0 ≤ q s j) :
    (predictiveCredalSet n q hn hq).Nonempty :=
  let ⟨P, hP⟩ := extremeMeasures_predictiveCredalSet_nonempty n q hn hq
  ⟨P, extremeMeasures_subset _ hP⟩

/-- Operative upper bound $\mathrm{TU}(\mathcal{P}_{\mathrm{pred}}) \le u[\mathrm{TU}]$ over any
finite nonempty indexing of $\mathrm{ex}\mathcal{P}_{\mathrm{pred}}$. -/
theorem predictiveCredalSet_tu_le [Finite ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    (n : Y → ℝ) (q : ι → Y → ℝ) (hn : ∀ j, 0 ≤ n j) (hq : ∀ s j, 0 ≤ q s j)
    {P_ex : κ → Measure Y}
    (h_range : Set.range P_ex = extremeMeasures (predictiveCredalSet n q hn hq)) :
    totalUncertainty (predictiveCredalSet n q hn hq) ≤ tuUpperBound P_ex :=
  (totalUncertainty_mem_Icc (predictiveCredalSet_isFGCS n q hn hq)
    (predictiveCredalSet_nonempty n q hn hq) h_range).2

/-- Canonical subtype specialization of `predictiveCredalSet_tu_le` using
`(isFGCS_iff.mp (predictiveCredalSet_isFGCS n q hn hq)).2.fintype` and
`extremeMeasures_predictiveCredalSet_nonempty`. -/
theorem predictiveCredalSet_tu_le_extreme [Finite ι] [Nonempty ι]
    (n : Y → ℝ) (q : ι → Y → ℝ) (hn : ∀ j, 0 ≤ n j) (hq : ∀ s j, 0 ≤ q s j) :
    let _ : Fintype ↥(extremeMeasures (predictiveCredalSet n q hn hq)) :=
      (isFGCS_iff.mp (predictiveCredalSet_isFGCS n q hn hq)).2.fintype
    have _ : Nonempty ↥(extremeMeasures (predictiveCredalSet n q hn hq)) :=
      (extremeMeasures_predictiveCredalSet_nonempty n q hn hq).to_subtype
    totalUncertainty (predictiveCredalSet n q hn hq) ≤
      tuUpperBound
        (Subtype.val : ↥(extremeMeasures (predictiveCredalSet n q hn hq)) → Measure Y) := by
  intro _ _
  exact predictiveCredalSet_tu_le n q hn hq Subtype.range_coe

/-- Upper bound on $\mathrm{TU}(\mathcal{P}_{\mathrm{pred}})$ directly over the full ensemble
`nfPredictiveMeasure hn (hq s)`. -/
theorem predictiveCredalSet_tu_le_ensemble [Fintype ι] [Nonempty ι]
    (n : Y → ℝ) (q : ι → Y → ℝ) (hn : ∀ j, 0 ≤ n j) (hq : ∀ s j, 0 ≤ q s j) :
    totalUncertainty (predictiveCredalSet n q hn hq) ≤
      tuUpperBound (fun s ↦ nfPredictiveMeasure hn (hq s)) := by
  let P_ens : ι → Measure Y := fun s ↦ nfPredictiveMeasure hn (hq s)
  have hP_ens : ∀ s, IsProbabilityMeasure (P_ens s) := fun s ↦ by
    dsimp only [P_ens]; rw [nfPredictiveMeasure_def]; infer_instance
  rw [totalUncertainty_def, upperEntropy_def, tuUpperBound_def]
  refine csSup_le ((predictiveCredalSet_nonempty n q hn hq).image shannonEntropyBase2) ?_
  rintro _ ⟨P, hP, rfl⟩
  rw [predictiveCredalSet_def] at hP
  obtain ⟨β, rfl⟩ := (mem_credalHull_iff_exists_mixMeasure hP_ens).mp hP
  have hconv : ∑ s, (β.weights s : ℝ) * shannonEntropyBase2 (P_ens s) ≤ supConvexEntropy P_ens :=
    le_csSup (bddAbove_convex_entropy P_ens) ⟨β, rfl⟩
  linarith [shannonEntropyBase2_mixMeasure_le_add_logb β P_ens hP_ens]

/-- Equality of aleatoric uncertainty of `predictiveCredalSet` with that of its extreme set:
$\mathrm{AU}(\mathcal{P}_{\mathrm{pred}}) = \mathrm{AU}(\mathrm{ex}\mathcal{P}_{\mathrm{pred}})$. -/
theorem predictiveCredalSet_au_eq_extreme [Finite ι] [Nonempty ι]
    (n : Y → ℝ) (q : ι → Y → ℝ) (hn : ∀ j, 0 ≤ n j) (hq : ∀ s j, 0 ≤ q s j) :
    aleatoricUncertainty (predictiveCredalSet n q hn hq) =
      aleatoricUncertainty (extremeMeasures (predictiveCredalSet n q hn hq)) :=
  lowerEntropy_eq_lowerEntropy_extremeMeasures (predictiveCredalSet_isFGCS n q hn hq)
    (predictiveCredalSet_nonempty n q hn hq)

/-- Characterization $\mathrm{AU}(\mathcal{P}_{\mathrm{pred}}) = \min_{s} H(P_s^{\mathrm{ex}})$
over any finite nonempty indexing of $\mathrm{ex}\mathcal{P}_{\mathrm{pred}}$. -/
theorem predictiveCredalSet_au_eq [Finite ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    (n : Y → ℝ) (q : ι → Y → ℝ) (hn : ∀ j, 0 ≤ n j) (hq : ∀ s j, 0 ≤ q s j)
    {P_ex : κ → Measure Y}
    (h_range : Set.range P_ex = extremeMeasures (predictiveCredalSet n q hn hq)) :
    aleatoricUncertainty (predictiveCredalSet n q hn hq) =
      Finset.univ.inf' Finset.univ_nonempty fun s ↦ shannonEntropyBase2 (P_ex s) :=
  aleatoricUncertainty_eq_inf'_extreme (predictiveCredalSet_isFGCS n q hn hq)
    (predictiveCredalSet_nonempty n q hn hq) h_range

omit [MeasurableSingletonClass Y] in
/-- When $|Y| \le |\iota|$ (for nonempty $Y$ and $\iota$), the operative upper bound satisfies
$u[\mathrm{TU}] \ge \log_2 |Y|$. -/
theorem logb_card_le_tuUpperBound_of_card_le [Fintype ι] [Nonempty ι] (P_ex : ι → Measure Y)
    (hP : ∀ s, IsProbabilityMeasure (P_ex s)) (hle : Fintype.card Y ≤ Fintype.card ι) :
    Real.logb 2 (Fintype.card Y) ≤ tuUpperBound P_ex := by
  rw [tuUpperBound_def]
  have hsup_nn : 0 ≤ supConvexEntropy P_ex := by
    rw [supConvexEntropy_eq_sup']
    have s₀ := Classical.arbitrary ι
    have _ := hP s₀
    exact (shannonEntropyBase2_nonneg (P_ex s₀)).trans
      (Finset.le_sup' (fun s ↦ shannonEntropyBase2 (P_ex s)) (Finset.mem_univ s₀))
  have hlog : Real.logb 2 (Fintype.card Y) ≤ Real.logb 2 (Fintype.card ι) := by
    rw [Real.logb, Real.logb]
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (Nat.cast_pos.mpr Fintype.card_pos) (by exact_mod_cast hle))
      (Real.log_pos (by norm_num)).le
  linarith

end PredictiveCredalBounds

section SharpnessWitness

/-- Non-vacuity and sharpness witness on `Bool`: the credal hull of the two Dirac measures
`Measure.dirac false` and `Measure.dirac true` forms a nontrivial FGCS whose extreme measures are
precisely those two Diracs, achieving `AU = 0`, `TU = 1 = tuUpperBound` (attaining equality in
`upperEntropy_le_supConvexEntropy_add_logb`), and `EU = 1`. -/
theorem exists_bool_fgcs_attaining_tuUpperBound :
    ∃ (𝓟 : Set (Measure Bool)) (P_ex : Bool → Measure Bool),
      IsFGCS 𝓟 ∧ 𝓟.Nonempty ∧ Set.range P_ex = extremeMeasures 𝓟 ∧
        aleatoricUncertainty 𝓟 = 0 ∧
        totalUncertainty 𝓟 = tuUpperBound P_ex ∧
        totalUncertainty 𝓟 = 1 ∧
        epistemicUncertainty 𝓟 = 1 := by
  let P_ex : Bool → Measure Bool := fun b ↦ Measure.dirac b
  let 𝓟 : Set (Measure Bool) := credalHull (Set.range P_ex)
  have hP_ex : ∀ b : Bool, IsProbabilityMeasure (P_ex b) := fun _ ↦ by
    dsimp only [P_ex]; infer_instance
  have hfgcs : IsFGCS 𝓟 :=
    isFGCS_credalHull (Set.finite_range _) (by rintro _ ⟨b, rfl⟩; exact hP_ex b)
  have hne : 𝓟.Nonempty :=
    ⟨P_ex false, subset_credalHull (by rintro _ ⟨b, rfl⟩; exact hP_ex b) ⟨false, rfl⟩⟩
  have hrange : Set.range P_ex = extremeMeasures 𝓟 := by
    apply Set.Subset.antisymm
    · rintro _ ⟨b, rfl⟩
      refine (mem_extremeMeasures_iff_not_convexComb
        (fun _ hP ↦ (isFGCS_iff.mp hfgcs).1.isProbabilityMeasure hP)).mpr ?_
      refine ⟨subset_credalHull (by rintro _ ⟨c, rfl⟩; exact hP_ex c) ⟨b, rfl⟩, ?_⟩
      intro Q₁ hQ₁ Q₂ hQ₂ x y hx hy hxy hcomb
      have _ := (isFGCS_iff.mp hfgcs).1.isProbabilityMeasure hQ₁
      have _ := (isFGCS_iff.mp hfgcs).1.isProbabilityMeasure hQ₂
      have hb_eq : x * Q₁.real {b} + y * Q₂.real {b} = 1 := by
        have h := (hcomb {b}).symm
        simpa [P_ex, measureReal_def] using h
      have hq1_le : Q₁.real {b} ≤ 1 :=
        (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
      have hq2_le : Q₂.real {b} ≤ 1 :=
        (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
      have hq1_one : Q₁.real {b} = 1 := by nlinarith
      have hq2_one : Q₂.real {b} = 1 := by nlinarith
      have hsingle_eq :
          ∀ Q : Measure Bool, IsProbabilityMeasure Q → Q.real {b} = 1 → Q = P_ex b := by
        intro Q _ hQb
        refine measureToFun_inj_of_isFiniteMeasure ?_
        ext c
        by_cases hcb : c = b
        · subst hcb
          simp only [measureToFun_apply, P_ex]
          rw [hQb]
          simp [measureReal_def]
        · have hsum := measureToFun_sum_eq_one Q
          rw [Fintype.sum_bool] at hsum
          have hQc : Q.real {c} = 0 := by
            cases b <;> cases c <;> simp_all [measureToFun_apply]
          simp only [measureToFun_apply, P_ex]
          rw [hQc]
          simp [measureReal_def, hcb]
      exact ⟨hsingle_eq Q₁ ‹_› hq1_one, hsingle_eq Q₂ ‹_› hq2_one⟩
    · exact extremeMeasures_credalHull_subset (by rintro _ ⟨b, rfl⟩; exact hP_ex b)
  have hent0 : ∀ b : Bool, shannonEntropyBase2 (P_ex b) = 0 := fun b ↦ by
    simp [shannonEntropyBase2_def, P_ex]
  have hau : aleatoricUncertainty 𝓟 = 0 := by
    rw [aleatoricUncertainty_eq_inf'_extreme hfgcs hne hrange]
    simp [hent0]
  have htu_ub : tuUpperBound P_ex = 1 := by
    rw [tuUpperBound_def, supConvexEntropy_eq_sup']
    simp only [hent0, Finset.sup'_const, zero_add, Fintype.card_bool, Nat.cast_ofNat]
    exact Real.logb_self_eq_one (by norm_num)
  have htu : totalUncertainty 𝓟 = 1 := by
    apply le_antisymm
    · have h := totalUncertainty_le_logb_card (𝓟 := 𝓟)
        fun _ hP ↦ (isFGCS_iff.mp hfgcs).1.isProbabilityMeasure hP
      simpa [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using h
    · let u : StdSimplex ℝ≥0 Bool :=
        StdSimplex.duple (s := (1 / 2 : ℝ≥0)) (t := (1 / 2 : ℝ≥0)) false true
          (by norm_num) (by norm_num) (by norm_num)
      let U : Measure Bool := mixMeasure u P_ex
      have hU_mem : U ∈ 𝓟 := mixMeasure_mem_credalHull Set.mem_range_self hP_ex u
      have hU_prob : IsProbabilityMeasure U := isProbabilityMeasure_mixMeasure u P_ex hP_ex
      have hU_real : ∀ b : Bool, U.real {b} = 1 / 2 := fun b ↦ by
        rw [mixMeasure_real u P_ex hP_ex {b}, Fintype.sum_bool]
        cases b <;> norm_num [u, StdSimplex.duple, P_ex, measureReal_def]
      have hU_ent : shannonEntropyBase2 U = 1 := by
        rw [shannonEntropyBase2_eq_neg_sum_mul_logb, Fintype.sum_bool, hU_real true, hU_real false]
        have hlog : Real.logb 2 (1 / 2 : ℝ) = -1 := by
          rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num)]
        rw [hlog]
        norm_num
      rw [← hU_ent, totalUncertainty_def, upperEntropy_def]
      exact le_csSup (bddAbove_shannonEntropyBase2_image
        fun _ hP ↦ (isFGCS_iff.mp hfgcs).1.isProbabilityMeasure hP) ⟨U, hU_mem, rfl⟩
  have heu : epistemicUncertainty 𝓟 = 1 := by
    have heq := totalUncertainty_eq_aleatoric_add_epistemic 𝓟
    linarith
  exact ⟨𝓟, P_ex, hfgcs, hne, hrange, hau, htu.trans htu_ub.symm, htu, heu⟩

end SharpnessWitness

end Papers.arxiv_2512_05526

end
