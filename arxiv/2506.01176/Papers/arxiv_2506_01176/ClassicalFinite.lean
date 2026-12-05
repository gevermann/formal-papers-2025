module

/- Source paper attribution (adapted work):
Title: Finite Version of the q-Analogue of de Finetti's Theorem
Authors: Adyan Dordzhiev
Source: arXiv:2506.01176 (v1), https://arxiv.org/abs/2506.01176
Copyright: Copyright (c) 2025 Adyan Dordzhiev
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original author does not endorse this adapted work.
See README.md. -/

public import PaperLib.Probability.Exchangeability.BinaryPolya
public import PaperLib.Probability.Exchangeability.FiniteExtendability
public import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
public import TauCeti.Probability.Exchangeability.PathSpace.Law.Extreme

import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.Probability.Distributions.Hypergeometric.Basic

/-!
# Finite Classical Binary de Finetti Theory, Extreme Symmetric Laws, and Total Variation Rates

Classical (`q = 1`) finite and infinite binary exchangeability preliminaries of Adyan Dordzhiev,
*Finite Version of the $q$-Analogue of de Finetti's Theorem* (`arXiv:2506.01176v1`), together with
the Diaconis--Freedman finite binary de Finetti theorem ($4k/n$ upper bound and $1/n$ sharpness),
all formalized inside `namespace Papers.arxiv_2506_01176`:

1. **Finite prefix projections and variational distance**: `finPrefixProj`,
   `tvDist_eq_two_mul_sSup_abs_sub`, `tvDist_fintype_eq_sum_abs_sub`, `tvDist_finsetSum_smul_le`,
   and `tvDist_map_le`.
2. **Bernoulli tuple laws, `[0, 1]` mixtures, non-surjectivity, and extreme points**:
   `bernoulliTupleMeasure`, `classicalFiniteMixture`, `map_finPrefixProj_classicalFiniteMixture`,
   `exists_isSymmetricTupleLaw_ne_classicalFiniteMixture`, `extremeSymmetricBoolMeasure`,
   `eq_sum_extremeSymmetricBoolMeasure`, `coeff_eq_of_eq_sum_extremeSymmetricBoolMeasure`,
   `extremePoints_symmetricBoolProbabilityMeasures`, and
   `extremePoints_exchangeableProbabilityMeasures_bool`.
3. **Diaconis--Freedman finite binary de Finetti theorem and rate sharpness**:
   `diaconis_freedman_finite_bool` and `diaconis_freedman_finite_bool_sharp`.

## Main declarations

* `finPrefixProj`, `finPrefixProj_def`, `finPrefixProj_apply`, `measurable_finPrefixProj`,
  `finPrefixProj_self`, `finPrefixProj_comp`
* `two_mul_abs_measureReal_sub_le_tvDist`, `tvDist_eq_two_mul_sSup_abs_sub`,
  `tvDist_fintype_eq_sum_abs_sub`, `tvDist_finsetSum_smul_le`, `tvDist_map_le`
* `bernoulliTupleMeasure`, `bernoulliTupleMeasure_real_singleton`,
  `isSymmetricTupleLaw_bernoulliTupleMeasure`, `map_finPrefixProj_bernoulliTupleMeasure`
* `classicalFiniteMixture`, `classicalFiniteMixture_apply`, `classicalFiniteMixture_real_apply`,
  `isSymmetricTupleLaw_classicalFiniteMixture`, `map_finPrefixProj_classicalFiniteMixture`,
  `exists_isSymmetricTupleLaw_ne_classicalFiniteMixture`
* `extremeSymmetricBoolMeasure`, `eq_sum_extremeSymmetricBoolMeasure`,
  `coeff_eq_of_eq_sum_extremeSymmetricBoolMeasure`,
  `extremePoints_symmetricBoolProbabilityMeasures`,
  `extremePoints_exchangeableProbabilityMeasures_bool`
* `diaconis_freedman_finite_bool`, `diaconis_freedman_finite_bool_sharp`

## Source correspondence

* `\label{classicalversion}` (`main.tex`, Section 1):
  `extremePoints_exchangeableProbabilityMeasures_bool`.
* `\label{finclintegral}` (`main.tex`, Section 2.2): `bernoulliTupleMeasure`,
  `classicalFiniteMixture`, `classicalFiniteMixture_real_apply`,
  `exists_isSymmetricTupleLaw_ne_classicalFiniteMixture`, `finPrefixProj`,
  `map_finPrefixProj_classicalFiniteMixture`, `tvDist_eq_two_mul_sSup_abs_sub`,
  `tvDist_fintype_eq_sum_abs_sub`, `tvDist_finsetSum_smul_le`.
* `\label{classicalfinform}` (`main.tex`, Section 2.2):
  `diaconis_freedman_finite_bool`, `diaconis_freedman_finite_bool_sharp`.
* Section 2.3 (`main.tex`, claims (1) for classical exchangeability and (2) at `q = 1`):
  `extremePoints_exchangeableProbabilityMeasures_bool`, `extremeSymmetricBoolMeasure`,
  `eq_sum_extremeSymmetricBoolMeasure`, `extremePoints_symmetricBoolProbabilityMeasures`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_01176

open MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal Topology

/-! ### 1. Finite prefix projection and discrete total variation -/

/-- Canonical projection `π_k` restricting an `n`-tuple `w : Fin n → α` to its initial `k ≤ n`
coordinates `fun i ↦ w (i.castLE hkn)`. -/
def finPrefixProj {α : Type*} {n k : ℕ} (hkn : k ≤ n) (w : Fin n → α) : Fin k → α :=
  fun i ↦ w (i.castLE hkn)

/-- Definitional expansion of `finPrefixProj hkn w`. -/
theorem finPrefixProj_def {α : Type*} {n k : ℕ} (hkn : k ≤ n) (w : Fin n → α) :
    finPrefixProj hkn w = fun i ↦ w (i.castLE hkn) := rfl

/-- Coordinatewise evaluation of `finPrefixProj hkn w` at `i : Fin k`. -/
@[simp, grind =] theorem finPrefixProj_apply {α : Type*} {n k : ℕ} (hkn : k ≤ n)
    (w : Fin n → α) (i : Fin k) : finPrefixProj hkn w i = w (i.castLE hkn) := rfl

/-- `finPrefixProj hkn` is measurable with respect to the product σ-algebras. -/
@[fun_prop] theorem measurable_finPrefixProj {α : Type*} [MeasurableSpace α] {n k : ℕ}
    (hkn : k ≤ n) : Measurable (finPrefixProj (α := α) hkn) :=
  Measurable.of_eval fun i ↦ measurable_pi_apply (i.castLE hkn)

/-- Projecting `Fin n → α` onto all `n` coordinates is the identity map. -/
theorem finPrefixProj_self {α : Type*} {n : ℕ} (hn : n ≤ n) :
    finPrefixProj (α := α) hn = id := by ext w i; simp

/-- Composing initial-segment projections `Fin n → α → Fin m → α → Fin k → α` gives the direct
projection onto `Fin k → α`. -/
theorem finPrefixProj_comp {α : Type*} {n m k : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) :
    finPrefixProj (α := α) hkm ∘ finPrefixProj hmn = finPrefixProj (hkm.trans hmn) := rfl

private lemma isProbabilityMeasure_map_finPrefixProj {α : Type*} [MeasurableSpace α] {n k : ℕ}
    (P : Measure (Fin n → α)) [IsProbabilityMeasure P] (hkn : k ≤ n) :
    IsProbabilityMeasure (P.map (finPrefixProj hkn)) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_finPrefixProj hkn).aemeasurable).mpr
    inferInstance

/-- For two probability measures `μ` and `ν` on a measurable space `Ω`, twice the absolute real-mass
difference on any measurable event `A` is bounded by `tvDist μ ν`. -/
theorem two_mul_abs_measureReal_sub_le_tvDist {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {A : Set Ω} (hA : MeasurableSet A) : 2 * |μ.real A - ν.real A| ≤ tvDist μ ν := by
  have hle : etvDist μ ν ≤ 2 * (etvDist μ ν / 2) := by
    rw [ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top]
  have hbound := (etvDist_le_two_mul_iff (by simp : μ Set.univ = ν Set.univ)).mp hle
  have hhalf_ne : etvDist μ ν / 2 ≠ ⊤ := ENNReal.div_ne_top (etvDist_ne_top μ ν) two_ne_zero
  have hhalf_tr : (etvDist μ ν / 2).toReal = tvDist μ ν / 2 := by
    rw [ENNReal.toReal_div, ENNReal.toReal_ofNat, tvDist]
  have h1 : μ.real A ≤ ν.real A + tvDist μ ν / 2 := by
    have hm := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top ν A, hhalf_ne⟩)
      (hbound A hA)
    rwa [ENNReal.toReal_add (measure_ne_top ν A) hhalf_ne, hhalf_tr,
      ← measureReal_def, ← measureReal_def] at hm
  have h2 : μ.real Aᶜ ≤ ν.real Aᶜ + tvDist μ ν / 2 := by
    have hm := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top ν Aᶜ, hhalf_ne⟩)
      (hbound Aᶜ hA.compl)
    rwa [ENNReal.toReal_add (measure_ne_top ν Aᶜ) hhalf_ne, hhalf_tr,
      ← measureReal_def, ← measureReal_def] at hm
  have hμc : μ.real A + μ.real Aᶜ = 1 := by
    rw [← measureReal_union disjoint_compl_right hA.compl, Set.union_compl_self, probReal_univ]
  have hνc : ν.real A + ν.real Aᶜ = 1 := by
    rw [← measureReal_union disjoint_compl_right hA.compl, Set.union_compl_self, probReal_univ]
  rcases le_total (ν.real A) (μ.real A) with hle_r | hle_r
  · rw [abs_of_nonneg (sub_nonneg.mpr hle_r)]; linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr hle_r)]; linarith

/-- Variational distance formula for probability measures `μ, ν` on any measurable space `Ω`:
`tvDist μ ν = 2 * sup_{A measurable} |μ.real A - ν.real A|`. -/
theorem tvDist_eq_two_mul_sSup_abs_sub {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    tvDist μ ν = 2 * sSup ((fun A : Set Ω ↦ |μ.real A - ν.real A|) '' {A | MeasurableSet A}) := by
  let S : Set ℝ := (fun A : Set Ω ↦ |μ.real A - ν.real A|) '' {A | MeasurableSet A}
  have h0_mem : (0 : ℝ) ∈ S := ⟨∅, MeasurableSet.empty, by simp⟩
  have hbdd : BddAbove S :=
    ⟨tvDist μ ν, by rintro _ ⟨A, hA, rfl⟩; exact abs_measureReal_sub_le_tvDist hA⟩
  have hsSup_nonneg : 0 ≤ sSup S := le_csSup hbdd h0_mem
  apply le_antisymm
  · have hetv : etvDist μ ν ≤ 2 * ENNReal.ofReal (sSup S) := by
      rw [etvDist_le_two_mul_iff (by simp : μ Set.univ = ν Set.univ)]
      intro A hA
      have hsub : μ.real A - ν.real A ≤ sSup S :=
        (le_abs_self _).trans (le_csSup hbdd ⟨A, hA, rfl⟩)
      rw [← ofReal_measureReal (s := A), ← ofReal_measureReal (μ := ν) (s := A),
        ← ENNReal.ofReal_add measureReal_nonneg hsSup_nonneg]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two] at hetv
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hetv
    rwa [ENNReal.toReal_ofReal (mul_nonneg zero_le_two hsSup_nonneg), ← tvDist] at htr
  · have hsSup_le : sSup S ≤ tvDist μ ν / 2 := by
      refine csSup_le ⟨0, h0_mem⟩ ?_
      rintro _ ⟨A, hA, rfl⟩; linarith [two_mul_abs_measureReal_sub_le_tvDist μ ν hA]
    change 2 * sSup S ≤ tvDist μ ν; linarith

/-- On a finite discrete measurable space `Ω`, the total variation distance between two finite
measures equals the finite `ℓ¹` sum `∑ ω : Ω, |μ.real {ω} - ν.real {ω}|`. -/
theorem tvDist_fintype_eq_sum_abs_sub {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    tvDist μ ν = ∑ ω : Ω, |μ.real {ω} - ν.real {ω}| := by
  rw [tvDist_eq_tsum_abs_singleton, tsum_fintype]

private lemma isFiniteMeasure_finsetSum_smul {Ω ι : Type*} [MeasurableSpace Ω]
    (s : Finset ι) (α : ι → ℝ≥0∞) (μ : ι → Measure Ω)
    (hα : ∀ i ∈ s, α i ≠ ⊤) [∀ i, IsFiniteMeasure (μ i)] :
    IsFiniteMeasure (∑ i ∈ s, α i • μ i) := by
  refine ⟨?_⟩; rw [_root_.sum_apply, lt_top_iff_ne_top]
  refine ENNReal.sum_ne_top.mpr fun i hi ↦ ?_
  rw [_root_.smul_apply, smul_eq_mul]
  exact ENNReal.mul_ne_top (hα i hi) (measure_ne_top (μ i) Set.univ)

private lemma finsetSum_smul_real_apply {Ω ι : Type*} [MeasurableSpace Ω]
    (s : Finset ι) (α : ι → ℝ≥0∞) (μ : ι → Measure Ω)
    (hα : ∀ i ∈ s, α i ≠ ⊤) [∀ i, IsFiniteMeasure (μ i)] (A : Set Ω) :
    (∑ i ∈ s, α i • μ i).real A = ∑ i ∈ s, (α i).toReal * (μ i).real A := by
  rw [measureReal_def, _root_.sum_apply, ENNReal.toReal_sum]
  · exact Finset.sum_congr rfl fun i _ ↦ by
      rw [_root_.smul_apply, smul_eq_mul, ENNReal.toReal_mul, measureReal_def]
  · intro i hi; rw [_root_.smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top (hα i hi) (measure_ne_top (μ i) A)

/-- Convexity/subadditivity of total variation distance for finite convex combinations of finite
measures on a finite discrete measurable space. -/
theorem tvDist_finsetSum_smul_le {Ω ι : Type*} [Finite Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] (s : Finset ι) (α : ι → ℝ≥0∞) (μ ν : ι → Measure Ω)
    [∀ i, IsFiniteMeasure (μ i)] [∀ i, IsFiniteMeasure (ν i)] (hα : ∑ i ∈ s, α i = 1) :
    tvDist (∑ i ∈ s, α i • μ i) (∑ i ∈ s, α i • ν i) ≤
      ∑ i ∈ s, (α i).toReal * tvDist (μ i) (ν i) := by
  cases nonempty_fintype Ω
  have hα_ne : ∀ i ∈ s, α i ≠ ⊤ := fun i hi ↦
    ne_top_of_le_ne_top ENNReal.one_ne_top (hα ▸ Finset.single_le_sum (fun _ _ ↦ zero_le) hi)
  let _ : IsFiniteMeasure (∑ i ∈ s, α i • μ i) := isFiniteMeasure_finsetSum_smul s α μ hα_ne
  let _ : IsFiniteMeasure (∑ i ∈ s, α i • ν i) := isFiniteMeasure_finsetSum_smul s α ν hα_ne
  rw [tvDist_fintype_eq_sum_abs_sub]
  calc ∑ ω : Ω, |(∑ i ∈ s, α i • μ i).real {ω} - (∑ i ∈ s, α i • ν i).real {ω}|
      = ∑ ω : Ω, |∑ i ∈ s, (α i).toReal * ((μ i).real {ω} - (ν i).real {ω})| := by
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        rw [finsetSum_smul_real_apply s α μ hα_ne, finsetSum_smul_real_apply s α ν hα_ne,
          ← Finset.sum_sub_distrib]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ ∑ ω : Ω, ∑ i ∈ s, (α i).toReal * |(μ i).real {ω} - (ν i).real {ω}| := by
        refine Finset.sum_le_sum fun ω _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans ?_
        exact Finset.sum_le_sum fun i _ ↦ by rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ = ∑ i ∈ s, (α i).toReal * tvDist (μ i) (ν i) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [← Finset.mul_sum, ← tvDist_fintype_eq_sum_abs_sub]

/-- Data-processing contraction for variational distance: pushing two probability measures forward
along a measurable map `f` does not increase `tvDist`. -/
theorem tvDist_map_le {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : Ω → Ω'} (hf : Measurable f) : tvDist (μ.map f) (ν.map f) ≤ tvDist μ ν := by
  have : IsProbabilityMeasure (μ.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (ν.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  rw [tvDist_eq_two_mul_sSup_abs_sub (μ.map f) (ν.map f)]
  let S' : Set ℝ :=
    (fun B : Set Ω' ↦ |(μ.map f).real B - (ν.map f).real B|) '' {B | MeasurableSet B}
  have hle : sSup S' ≤ tvDist μ ν / 2 := by
    refine csSup_le ⟨0, ∅, MeasurableSet.empty, by simp⟩ ?_
    rintro _ ⟨B, hB, rfl⟩; dsimp only
    rw [map_measureReal_apply hf hB, map_measureReal_apply hf hB]
    linarith [two_mul_abs_measureReal_sub_le_tvDist μ ν (hf hB)]
  change 2 * sSup S' ≤ tvDist μ ν; linarith

/-! ### 2. Finite classical Bernoulli measures, `[0, 1]` mixtures, and extreme points -/

/-- Homogeneous product Bernoulli measure `ν_p` on `Fin n → Bool` with bias `p : unitInterval`. -/
noncomputable def bernoulliTupleMeasure (p : unitInterval) (n : ℕ) : Measure (Fin n → Bool) :=
  Measure.pi fun _ : Fin n ↦ (TauCeti.Probability.coinKernel p : Measure Bool)

/-- Definitional expansion of `bernoulliTupleMeasure p n`. -/
theorem bernoulliTupleMeasure_def (p : unitInterval) (n : ℕ) :
    bernoulliTupleMeasure p n =
      Measure.pi fun _ : Fin n ↦ (TauCeti.Probability.coinKernel p : Measure Bool) := rfl

/-- `bernoulliTupleMeasure p n` is a probability measure for all `p : unitInterval` and `n : ℕ`. -/
instance isProbabilityMeasure_bernoulliTupleMeasure (p : unitInterval) (n : ℕ) :
    IsProbabilityMeasure (bernoulliTupleMeasure p n) := by
  rw [bernoulliTupleMeasure_def]; infer_instance

/-- Real singleton mass of `bernoulliTupleMeasure p n` at `w : Fin n → Bool`:
`p ^ trueCount w * (1 - p) ^ (n - trueCount w)`. -/
@[simp, grind =] theorem bernoulliTupleMeasure_real_singleton (p : unitInterval) {n : ℕ}
    (w : Fin n → Bool) : (bernoulliTupleMeasure p n).real {w} =
      (p : ℝ) ^ trueCount w * (1 - (p : ℝ)) ^ (n - trueCount w) := by
  have hsing : ({w} : Set (Fin n → Bool)) = Set.univ.pi fun i : Fin n ↦ ({w i} : Set Bool) := by
    ext v; simp [funext_iff]
  rw [measureReal_def, bernoulliTupleMeasure_def, hsing, Measure.pi_pi, ENNReal.toReal_prod]
  have hfactor : ∀ i : Fin n, ((TauCeti.Probability.coinKernel p : Measure Bool) {w i}).toReal =
      if w i = true then (p : ℝ) else 1 - (p : ℝ) := fun i ↦ by
    cases hw : w i
    · rw [← one_sub_coe_evalTrueUnit, evalTrueUnit_coinKernel]; simp
    · rw [TauCeti.Probability.coinKernel_apply_true, ENNReal.coe_toReal,
        unitInterval.coe_toNNReal]; simp
  simp_rw [hfactor]
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin n)) (fun i ↦ w i = true)]
  have htrue : (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ w i = true),
      if w i = true then (p : ℝ) else 1 - (p : ℝ)) = (p : ℝ) ^ trueCount w := by
    rw [Finset.prod_congr rfl fun i hi ↦ ite_eq_left (Finset.mem_filter.mp hi).2,
      Finset.prod_const, trueCount_def]
  have hfalse : (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ w i = true),
      if w i = true then (p : ℝ) else 1 - (p : ℝ)) = (1 - (p : ℝ)) ^ (n - trueCount w) := by
    have hcard : (Finset.univ.filter (fun i : Fin n ↦ ¬ w i = true)).card = n - trueCount w := by
      simpa using card_filter_false_eq_sub_trueCount w
    rw [Finset.prod_congr rfl fun i hi ↦ ite_eq_right (Finset.mem_filter.mp hi).2,
      Finset.prod_const, hcard]
  rw [htrue, hfalse]

/-- The Giry map `p ↦ bernoulliTupleMeasure p n` is measurable on `unitInterval`. -/
@[fun_prop] theorem measurable_bernoulliTupleMeasure (n : ℕ) :
    Measurable fun p : unitInterval ↦ bernoulliTupleMeasure p n := by
  refine Measure.measurable_measure.mpr fun s _ ↦ ?_
  have hs : ∀ p : unitInterval, bernoulliTupleMeasure p n s =
      ∑ w ∈ s.toFinite.toFinset,
        ENNReal.ofReal ((p : ℝ) ^ trueCount w * (1 - (p : ℝ)) ^ (n - trueCount w)) := fun p ↦ by
    conv_lhs => rw [← (Set.toFinite s).coe_toFinset, ← sum_measure_singleton]
    exact Finset.sum_congr rfl fun w _ ↦ by
      rw [← ofReal_measureReal, bernoulliTupleMeasure_real_singleton]
  simp_rw [hs]
  refine Finset.measurable_sum _ fun w _ ↦ ENNReal.measurable_ofReal.comp ?_
  exact ((continuous_subtype_val.pow _).mul
    ((continuous_const.sub continuous_subtype_val).pow _)).measurable

/-- Every `bernoulliTupleMeasure p n` is permutation-symmetric on `Fin n → Bool`. -/
theorem isSymmetricTupleLaw_bernoulliTupleMeasure (p : unitInterval) (n : ℕ) :
    IsSymmetricTupleLaw (bernoulliTupleMeasure p n) := by
  rw [bernoulliTupleMeasure_def]; exact isSymmetricTupleLaw_pi _

/-- Prefix consistency of product Bernoulli tuple laws: projecting `bernoulliTupleMeasure p n`
onto the first `k ≤ n` coordinates gives `bernoulliTupleMeasure p k`. -/
@[simp, grind =] theorem map_finPrefixProj_bernoulliTupleMeasure (p : unitInterval) {n k : ℕ}
    (hkn : k ≤ n) : (bernoulliTupleMeasure p n).map (finPrefixProj hkn) =
      bernoulliTupleMeasure p k := by
  have h1 := TauCeti.MeasureTheory.map_prefixProj_infinitePi_const
    (TauCeti.Probability.coinKernel p) n
  have h2 := TauCeti.MeasureTheory.map_prefixProj_infinitePi_const
    (TauCeti.Probability.coinKernel p) k
  rw [bernoulliTupleMeasure_def, bernoulliTupleMeasure_def, ← h1, ← h2]
  exact Measure.map_map (measurable_finPrefixProj hkn)
    (Measurable.of_eval fun i ↦ measurable_pi_apply i.val)

/-- Classical finite Bernoulli mixture `ℙ_{μ, n} = ∫_{[0, 1]} ν_p dμ(p)` on `Fin n → Bool`
directed by a Borel measure `μ` on `unitInterval`. -/
noncomputable def classicalFiniteMixture (μ : Measure unitInterval) (n : ℕ) :
    Measure (Fin n → Bool) :=
  μ.bind fun p ↦ bernoulliTupleMeasure p n

/-- Definitional expansion of `classicalFiniteMixture μ n`. -/
theorem classicalFiniteMixture_def (μ : Measure unitInterval) (n : ℕ) :
    classicalFiniteMixture μ n = μ.bind fun p ↦ bernoulliTupleMeasure p n := rfl

/-- Evaluation of `classicalFiniteMixture μ n` on a measurable event `A ⊆ Fin n → Bool` as a
Lebesgue integral `∫⁻ p, ν_p(A) dμ(p)`. -/
theorem classicalFiniteMixture_apply (μ : Measure unitInterval) (n : ℕ)
    {A : Set (Fin n → Bool)} (hA : MeasurableSet A) :
    classicalFiniteMixture μ n A = ∫⁻ p : unitInterval, bernoulliTupleMeasure p n A ∂μ :=
  Measure.bind_apply hA (measurable_bernoulliTupleMeasure n).aemeasurable

/-- Real-valued integral formula `ℙ_{μ, n}(A) = ∫ p, ν_p(A) dμ(p)` for mixing measures `μ`
on `unitInterval`. -/
theorem classicalFiniteMixture_real_apply (μ : Measure unitInterval) (n : ℕ)
    {A : Set (Fin n → Bool)} (hA : MeasurableSet A) :
    (classicalFiniteMixture μ n).real A =
      ∫ p : unitInterval, (bernoulliTupleMeasure p n).real A ∂μ := by
  have hm : Measurable fun p : unitInterval ↦ bernoulliTupleMeasure p n A :=
    (Measure.measurable_coe hA).comp (measurable_bernoulliTupleMeasure n)
  rw [measureReal_def, classicalFiniteMixture_apply μ n hA,
    ← integral_toReal hm.aemeasurable (.of_forall fun _ ↦ measure_lt_top _ _)]
  rfl

/-- Directing `classicalFiniteMixture` by `Measure.dirac p` recovers `bernoulliTupleMeasure p n`. -/
@[simp, grind =] theorem classicalFiniteMixture_dirac (p : unitInterval) (n : ℕ) :
    classicalFiniteMixture (Measure.dirac p) n = bernoulliTupleMeasure p n :=
  Measure.dirac_bind (measurable_bernoulliTupleMeasure n) p

/-- Directing `classicalFiniteMixture` by the zero measure yields `0`. -/
@[simp, grind =] theorem classicalFiniteMixture_zero (n : ℕ) : classicalFiniteMixture 0 n = 0 :=
  Measure.bind_zero_left _

/-- Scalar homogeneity of `classicalFiniteMixture` in the mixing measure. -/
@[simp, grind =] theorem classicalFiniteMixture_smul (c : ℝ≥0∞) (μ : Measure unitInterval) (n : ℕ) :
    classicalFiniteMixture (c • μ) n = c • classicalFiniteMixture μ n :=
  Measure.bind_smul c μ (measurable_bernoulliTupleMeasure n).aemeasurable

/-- Linearity of `classicalFiniteMixture` across finite weighted sums of mixing measures. -/
theorem classicalFiniteMixture_finsetSum {ι : Type*} (s : Finset ι) (α : ι → ℝ≥0∞)
    (μ : ι → Measure unitInterval) (n : ℕ) :
    classicalFiniteMixture (∑ i ∈ s, α i • μ i) n =
      ∑ i ∈ s, α i • classicalFiniteMixture (μ i) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hj ih =>
    have hadd : ∀ ν₁ ν₂ : Measure unitInterval,
        classicalFiniteMixture (ν₁ + ν₂) n =
          classicalFiniteMixture ν₁ n + classicalFiniteMixture ν₂ n := fun ν₁ ν₂ ↦ by
      rw [classicalFiniteMixture_def, classicalFiniteMixture_def, classicalFiniteMixture_def,
        ← Measure.sum_cond ν₁ ν₂,
        Measure.bind_sum _ _ (measurable_bernoulliTupleMeasure n).aemeasurable, Measure.sum_bool]
      rfl
    rw [Finset.sum_insert hj, hadd, classicalFiniteMixture_smul, ih, Finset.sum_insert hj]

/-- When `μ` is a probability measure on `unitInterval`, `classicalFiniteMixture μ n` is a
probability measure on `Fin n → Bool`. -/
instance isProbabilityMeasure_classicalFiniteMixture (μ : Measure unitInterval)
    [IsProbabilityMeasure μ] (n : ℕ) : IsProbabilityMeasure (classicalFiniteMixture μ n) :=
  isProbabilityMeasure_bind (measurable_bernoulliTupleMeasure n).aemeasurable
    (.of_forall fun _ ↦ inferInstance)

/-- Every `classicalFiniteMixture μ n` is permutation-symmetric on `Fin n → Bool`. -/
theorem isSymmetricTupleLaw_classicalFiniteMixture (μ : Measure unitInterval) (n : ℕ) :
    IsSymmetricTupleLaw (classicalFiniteMixture μ n) := fun σ ↦ by
  have hm : Measurable fun (x : Fin n → Bool) i ↦ x (σ i) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (σ i)
  refine Measure.ext fun A hA ↦ ?_
  rw [Measure.map_apply hm hA, classicalFiniteMixture_apply _ _ (hm hA),
    classicalFiniteMixture_apply _ _ hA]
  exact lintegral_congr fun p ↦ by
    rw [← Measure.map_apply hm hA, isSymmetricTupleLaw_bernoulliTupleMeasure p n σ]

/-- Prefix consistency `(ℙ_{μ, n})_k = ℙ_{μ, k}`: projecting `classicalFiniteMixture μ n` onto the
first `k ≤ n` coordinates yields `classicalFiniteMixture μ k`. -/
@[simp, grind =] theorem map_finPrefixProj_classicalFiniteMixture (μ : Measure unitInterval)
    {n k : ℕ} (hkn : k ≤ n) :
    (classicalFiniteMixture μ n).map (finPrefixProj hkn) = classicalFiniteMixture μ k := by
  refine Measure.ext fun A hA ↦ ?_
  rw [Measure.map_apply (measurable_finPrefixProj hkn) hA,
    classicalFiniteMixture_apply _ _ (measurable_finPrefixProj hkn hA),
    classicalFiniteMixture_apply _ _ hA]
  exact lintegral_congr fun p ↦ by
    rw [← Measure.map_apply (measurable_finPrefixProj hkn) hA,
      map_finPrefixProj_bernoulliTupleMeasure p hkn]

/-- Extreme classical finite exchangeable measure `e_{n, k}` on `Fin n → Bool`: assigns mass
`(n.choose k : ℝ≥0∞)⁻¹` to each word `w` with `trueCount w = k`, and `0` otherwise (in particular
vanishing identically for `n < k`). -/
noncomputable def extremeSymmetricBoolMeasure (n k : ℕ) : Measure (Fin n → Bool) :=
  ∑ w ∈ Finset.univ.filter (fun w : Fin n → Bool ↦ trueCount w = k),
    (n.choose k : ℝ≥0∞)⁻¹ • Measure.dirac w

/-- Definitional expansion of `extremeSymmetricBoolMeasure n k`. -/
theorem extremeSymmetricBoolMeasure_def (n k : ℕ) :
    extremeSymmetricBoolMeasure n k =
      ∑ w ∈ Finset.univ.filter (fun w : Fin n → Bool ↦ trueCount w = k),
        (n.choose k : ℝ≥0∞)⁻¹ • Measure.dirac w := rfl

/-- When `n < k`, `extremeSymmetricBoolMeasure n k` vanishes identically. -/
@[simp, grind =] theorem extremeSymmetricBoolMeasure_eq_zero_of_lt {n k : ℕ} (hnk : n < k) :
    extremeSymmetricBoolMeasure n k = 0 := by
  rw [extremeSymmetricBoolMeasure_def]
  refine Finset.sum_eq_zero fun w hw ↦ ?_
  have hle := trueCount_le w; have heq := (Finset.mem_filter.mp hw).2; omega

/-- Singleton mass of `extremeSymmetricBoolMeasure n k` at `w : Fin n → Bool`. -/
@[simp, grind =] theorem extremeSymmetricBoolMeasure_singleton (n k : ℕ) (w : Fin n → Bool) :
    extremeSymmetricBoolMeasure n k {w} =
      if trueCount w = k then (n.choose k : ℝ≥0∞)⁻¹ else 0 := by
  rw [extremeSymmetricBoolMeasure_def, _root_.sum_apply]
  split_ifs with hw
  · rw [Finset.sum_eq_single w]
    · simp
    · intro v _ hvw; simp [hvw.symm]
    · intro hnot; exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩))
  · refine Finset.sum_eq_zero fun v hv ↦ ?_
    have hvw : v ≠ w := fun h ↦ hw (h ▸ (Finset.mem_filter.mp hv).2)
    simp [hvw.symm]

/-- Real singleton mass of `extremeSymmetricBoolMeasure n k` at `w : Fin n → Bool`. -/
@[simp, grind =] theorem extremeSymmetricBoolMeasure_real_singleton (n k : ℕ) (w : Fin n → Bool) :
    (extremeSymmetricBoolMeasure n k).real {w} =
      if trueCount w = k then (n.choose k : ℝ)⁻¹ else 0 := by
  rw [measureReal_def, extremeSymmetricBoolMeasure_singleton]
  split_ifs with hw
  · rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
  · simp

/-- For `k ≤ n`, `extremeSymmetricBoolMeasure n k` is a probability measure on `Fin n → Bool`. -/
theorem isProbabilityMeasure_extremeSymmetricBoolMeasure {n k : ℕ} (hk : k ≤ n) :
    IsProbabilityMeasure (extremeSymmetricBoolMeasure n k) := by
  refine ⟨?_⟩; rw [extremeSymmetricBoolMeasure_def, _root_.sum_apply]
  simp only [_root_.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one,
    Finset.sum_const, card_filter_trueCount_eq, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (by exact_mod_cast Nat.choose_ne_zero hk) (ENNReal.natCast_ne_top _)

/-- Every `extremeSymmetricBoolMeasure n k` is a finite measure on `Fin n → Bool`. -/
instance isFiniteMeasure_extremeSymmetricBoolMeasure (n k : ℕ) :
    IsFiniteMeasure (extremeSymmetricBoolMeasure n k) := by
  by_cases hk : k ≤ n
  · have := isProbabilityMeasure_extremeSymmetricBoolMeasure hk; infer_instance
  · rw [extremeSymmetricBoolMeasure_eq_zero_of_lt (Nat.lt_of_not_ge hk)]; infer_instance

/-- Every `extremeSymmetricBoolMeasure n k` is permutation-symmetric on `Fin n → Bool`. -/
theorem isSymmetricTupleLaw_extremeSymmetricBoolMeasure (n k : ℕ) :
    IsSymmetricTupleLaw (extremeSymmetricBoolMeasure n k) := fun σ ↦ by
  let e : (Fin n → Bool) ≃ᵐ (Fin n → Bool) := MeasurableEquiv.arrowCongr' σ.symm (.refl Bool)
  have he : ⇑e = fun (x : Fin n → Bool) i ↦ x (σ i) := rfl
  rw [← he]; refine Measure.ext_of_singleton fun w ↦ ?_
  have hpre : e ⁻¹' {w} = {w ∘ σ.symm} := by
    ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, he, Function.comp_apply]
    exact ⟨fun hx i ↦ by simpa using hx (σ.symm i), fun hx i ↦ by simpa using hx (σ i)⟩
  rw [e.map_apply, hpre, extremeSymmetricBoolMeasure_singleton,
    extremeSymmetricBoolMeasure_singleton, trueCount_comp_equiv]

/-- Non-surjectivity of `μ ↦ classicalFiniteMixture μ n` at finite horizons `2 ≤ n`: there exists
a permutation-symmetric probability measure on `Fin n → Bool` (namely
`extremeSymmetricBoolMeasure n 1`) outside the range of `classicalFiniteMixture · n` over all Borel
probability measures on `unitInterval`. -/
theorem exists_isSymmetricTupleLaw_ne_classicalFiniteMixture {n : ℕ} (hn : 2 ≤ n) :
    ∃ P : Measure (Fin n → Bool), IsProbabilityMeasure P ∧ IsSymmetricTupleLaw P ∧
      ∀ μ : Measure unitInterval, IsProbabilityMeasure μ → P ≠ classicalFiniteMixture μ n := by
  refine ⟨extremeSymmetricBoolMeasure n 1,
    isProbabilityMeasure_extremeSymmetricBoolMeasure (by omega),
    isSymmetricTupleLaw_extremeSymmetricBoolMeasure n 1, fun μ hμ hEq ↦ ?_⟩
  let _ : IsProbabilityMeasure μ := hμ
  let w₁ : Fin n → Bool := fun _ ↦ true; let w₀ : Fin n → Bool := fun _ ↦ false
  have hw₁ : (extremeSymmetricBoolMeasure n 1).real {w₁} = 0 := by
    rw [extremeSymmetricBoolMeasure_real_singleton]; simp [w₁]; omega
  have hw₀ : (extremeSymmetricBoolMeasure n 1).real {w₀} = 0 := by
    rw [extremeSymmetricBoolMeasure_real_singleton]; simp [w₀]
  have hsum_zero :
      (classicalFiniteMixture μ n).real {w₁} + (classicalFiniteMixture μ n).real {w₀} = 0 := by
    rw [← hEq, hw₁, hw₀, add_zero]
  rw [classicalFiniteMixture_real_apply μ n (measurableSet_singleton w₁),
    classicalFiniteMixture_real_apply μ n (measurableSet_singleton w₀)] at hsum_zero
  simp only [bernoulliTupleMeasure_real_singleton, w₁, w₀, trueCount_const_true,
    trueCount_const_false, Nat.sub_self, Nat.sub_zero, pow_zero, mul_one, one_mul] at hsum_zero
  have hint₁ : Integrable (fun p : unitInterval ↦ (p : ℝ) ^ n) μ :=
    (continuous_subtype_val.pow n).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hint₀ : Integrable (fun p : unitInterval ↦ (1 - (p : ℝ)) ^ n) μ :=
    ((continuous_const.sub continuous_subtype_val).pow n).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [← integral_add hint₁ hint₀] at hsum_zero
  have hlow : ∀ p : unitInterval, (1 / 2 : ℝ) ^ n ≤ (p : ℝ) ^ n + (1 - (p : ℝ)) ^ n := fun p ↦ by
    rcases le_total (1 / 2 : ℝ) (p : ℝ) with hp | hp
    · linarith [pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 / 2) hp n,
        pow_nonneg (sub_nonneg.mpr p.2.2) n]
    · linarith [pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 / 2)
        (show (1 / 2 : ℝ) ≤ 1 - (p : ℝ) by linarith) n, pow_nonneg p.2.1 n]
  have hint_pos : (1 / 2 : ℝ) ^ n ≤ ∫ p : unitInterval, ((p : ℝ) ^ n + (1 - (p : ℝ)) ^ n) ∂μ := by
    simpa using integral_mono (integrable_const ((1 / 2 : ℝ) ^ n)) (hint₁.add hint₀) hlow
  linarith [ (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ n) ]

/-- Under any permutation-symmetric measure `P` on `Fin n → Bool`, singleton masses depend only on
`trueCount`. -/
theorem IsSymmetricTupleLaw.singleton_eq_of_trueCount_eq {n : ℕ} {P : Measure (Fin n → Bool)}
    (hP : IsSymmetricTupleLaw P) {w w' : Fin n → Bool} (hw : trueCount w = trueCount w') :
    P {w} = P {w'} := by
  obtain ⟨σ, rfl⟩ := exists_perm_comp_eq_of_trueCount_eq hw
  let e : (Fin n → Bool) ≃ᵐ (Fin n → Bool) := MeasurableEquiv.arrowCongr' σ.symm (.refl Bool)
  have he : ⇑e = fun (x : Fin n → Bool) i ↦ x (σ i) := rfl
  have hmap : P.map e = P := by simpa [he] using hP σ
  have hpre : e ⁻¹' {w ∘ σ} = {w} := by
    ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, he, Function.comp_apply]
    exact ⟨fun hx i ↦ by simpa using hx (σ.symm i), fun hx i ↦ by simpa using hx (σ i)⟩
  conv_rhs => rw [← hmap, e.map_apply, hpre]

private lemma extremeSymmetricBoolMeasure_setOf_trueCount_eq {n k r : ℕ} (hk : k ≤ n) :
    extremeSymmetricBoolMeasure n k {w : Fin n → Bool | trueCount w = r} =
      if k = r then 1 else 0 := by
  split_ifs with hkr
  · subst hkr
    have : IsProbabilityMeasure (extremeSymmetricBoolMeasure n k) :=
      isProbabilityMeasure_extremeSymmetricBoolMeasure hk
    let Sc : Set (Fin n → Bool) := {w : Fin n → Bool | trueCount w ≠ k}
    have hcompl : extremeSymmetricBoolMeasure n k Sc = 0 := by
      rw [← (Set.toFinite Sc).coe_toFinset, ← sum_measure_singleton]
      refine Finset.sum_eq_zero fun w hw ↦ ?_
      have hne : trueCount w ≠ k := by simpa [Sc] using hw
      simp [hne]
    have hunion : (Set.univ : Set (Fin n → Bool)) = {w | trueCount w = k} ∪ Sc := by
      ext w; exact ⟨fun _ ↦ eq_or_ne (trueCount w) k, fun _ ↦ trivial⟩
    have hdisj : Disjoint {w : Fin n → Bool | trueCount w = k} Sc :=
      Set.disjoint_left.mpr fun w hw1 hw2 ↦ by simp_all [Sc]
    have hmeas_univ := measure_univ (μ := extremeSymmetricBoolMeasure n k)
    rwa [hunion, measure_union hdisj MeasurableSet.of_discrete, hcompl, add_zero] at hmeas_univ
  · let Sr : Set (Fin n → Bool) := {w : Fin n → Bool | trueCount w = r}
    change extremeSymmetricBoolMeasure n k Sr = 0
    rw [← (Set.toFinite Sr).coe_toFinset, ← sum_measure_singleton]
    refine Finset.sum_eq_zero fun w hw ↦ ?_
    have hwr : trueCount w = r := by simpa [Sr] using hw
    simp [show trueCount w ≠ k from fun h ↦ hkr (h.symm.trans hwr)]

/-- Every permutation-symmetric measure `P` on `Fin n → Bool` decomposes as the weighted sum of the
extreme symmetric laws `extremeSymmetricBoolMeasure n k` with weights `P {w | trueCount w = k}`. -/
theorem eq_sum_extremeSymmetricBoolMeasure {n : ℕ} {P : Measure (Fin n → Bool)}
    (hP : IsSymmetricTupleLaw P) :
    P = ∑ k ∈ Finset.range (n + 1),
      P {w | trueCount w = k} • extremeSymmetricBoolMeasure n k := by
  refine Measure.ext_of_singleton fun w ↦ ?_
  let k₀ := trueCount w
  have hk₀_le : k₀ ≤ n := trueCount_le w
  have hk₀_mem : k₀ ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk₀_le)
  rw [_root_.sum_apply, Finset.sum_eq_single k₀]
  · rw [_root_.smul_apply, smul_eq_mul, extremeSymmetricBoolMeasure_singleton, ite_eq_left rfl]
    let S := Finset.univ.filter (fun v : Fin n → Bool ↦ trueCount v = k₀)
    have hset : {v : Fin n → Bool | trueCount v = k₀} = (S : Set (Fin n → Bool)) := by
      ext v; simp [S]
    have hlevel : P {v : Fin n → Bool | trueCount v = k₀} = (n.choose k₀ : ℝ≥0∞) * P {w} := by
      rw [hset, ← sum_measure_singleton,
        Finset.sum_congr rfl fun v hv ↦
          IsSymmetricTupleLaw.singleton_eq_of_trueCount_eq hP (Finset.mem_filter.mp hv).2,
        Finset.sum_const, nsmul_eq_mul, card_filter_trueCount_eq]
    rw [hlevel, mul_comm _ (P {w}), mul_assoc,
      ENNReal.mul_inv_cancel (by exact_mod_cast Nat.choose_ne_zero hk₀_le)
        (ENNReal.natCast_ne_top _), mul_one]
  · intro k _ hne
    rw [_root_.smul_apply, smul_eq_mul, extremeSymmetricBoolMeasure_singleton,
      ite_eq_right (Ne.symm hne), mul_zero]
  · intro hnot; exact False.elim (hnot hk₀_mem)

/-- Uniqueness of the barycentric weights in `eq_sum_extremeSymmetricBoolMeasure`: if
`P = ∑ k ∈ Finset.range (n + 1), c k • extremeSymmetricBoolMeasure n k`, then
`c k = P {w | trueCount w = k}` for every `k ≤ n`. -/
theorem coeff_eq_of_eq_sum_extremeSymmetricBoolMeasure {n : ℕ} {P : Measure (Fin n → Bool)}
    {c : ℕ → ℝ≥0∞}
    (hP : P = ∑ k ∈ Finset.range (n + 1), c k • extremeSymmetricBoolMeasure n k)
    {k : ℕ} (hk : k ≤ n) : c k = P {w | trueCount w = k} := by
  have hk_mem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
  rw [hP, _root_.sum_apply, Finset.sum_eq_single k]
  · rw [_root_.smul_apply, smul_eq_mul, extremeSymmetricBoolMeasure_setOf_trueCount_eq hk,
      ite_eq_left rfl, mul_one]
  · intro j hj hjk
    have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [_root_.smul_apply, smul_eq_mul, extremeSymmetricBoolMeasure_setOf_trueCount_eq hj_le,
      ite_eq_right hjk, mul_zero]
  · intro hnot; exact False.elim (hnot hk_mem)

private lemma sum_measure_setOf_trueCount_eq_univ {n : ℕ} (P : Measure (Fin n → Bool)) :
    ∑ k ∈ Finset.range (n + 1), P {w | trueCount w = k} = P Set.univ := by
  calc ∑ k ∈ Finset.range (n + 1), P {w | trueCount w = k}
      = ∑ k ∈ Finset.range (n + 1),
          ∑ w ∈ Finset.univ.filter (fun w : Fin n → Bool ↦ trueCount w = k), P {w} := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hset : {w : Fin n → Bool | trueCount w = k} =
            ((Finset.univ.filter fun w : Fin n → Bool ↦ trueCount w = k) :
              Set (Fin n → Bool)) := by ext w; simp
        rw [hset, ← sum_measure_singleton]
    _ = ∑ w : Fin n → Bool, P {w} :=
        Finset.sum_fiberwise_of_maps_to
          (fun w _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (trueCount_le w))) _
    _ = P Set.univ := by simp

private lemma isSymmetricTupleLaw_finsetSum_smul {ι : Type*} {n : ℕ} (s : Finset ι)
    (α : ι → ℝ≥0∞) (ν : ι → Measure (Fin n → Bool)) (hν : ∀ i ∈ s, IsSymmetricTupleLaw (ν i)) :
    IsSymmetricTupleLaw (∑ i ∈ s, α i • ν i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hj ih =>
    rw [Finset.sum_insert hj]
    exact ((hν j (Finset.mem_insert_self j t)).smul _).add
      (ih fun i hi ↦ hν i (Finset.mem_insert_of_mem hi))

/-- The extreme points of the convex set of permutation-symmetric probability measures on
`Fin n → Bool` are precisely `{extremeSymmetricBoolMeasure n k | k ≤ n}`. -/
theorem extremePoints_symmetricBoolProbabilityMeasures (n : ℕ) :
    extremePoints ℝ≥0∞ {P : Measure (Fin n → Bool) | IsSymmetricTupleLaw P ∧ IsProbabilityMeasure P}
      = (fun k ↦ extremeSymmetricBoolMeasure n k) '' Set.Iic n := by
  ext P; constructor
  · intro hP_ext
    rcases mem_extremePoints_iff_left.mp hP_ext with ⟨⟨hPsym, hPprob⟩, hPext⟩
    let _ : IsProbabilityMeasure P := hPprob
    let α : ℕ → ℝ≥0∞ := fun r ↦ P {w | trueCount w = r}
    have hsum : ∑ r ∈ Finset.range (n + 1), α r = 1 := by
      simpa [α] using sum_measure_setOf_trueCount_eq_univ P
    obtain ⟨k, hk_mem, hk_pos⟩ : ∃ k ∈ Finset.range (n + 1), 0 < α k := by
      by_contra! hzero
      exact one_ne_zero (hsum.symm.trans
        (Finset.sum_eq_zero fun r hr ↦ nonpos_iff_eq_zero.mp (hzero r hr)))
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem)
    refine ⟨k, hk_le, ?_⟩
    have hαk_le : α k ≤ 1 := hsum ▸ Finset.single_le_sum (fun _ _ ↦ zero_le) hk_mem
    rcases eq_or_lt_of_le hαk_le with hαk_eq | hαk_lt
    · have herase_zero : ∑ r ∈ (Finset.range (n + 1)).erase k, α r = 0 := by
        have hsplit := Finset.add_sum_erase (Finset.range (n + 1)) α hk_mem
        rw [hαk_eq, hsum] at hsplit
        exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp (by simpa using hsplit)
      have hother : ∀ r ∈ (Finset.range (n + 1)).erase k, α r = 0 := fun r hr ↦
        nonpos_iff_eq_zero.mp (herase_zero ▸ Finset.single_le_sum (fun _ _ ↦ zero_le) hr)
      rw [eq_sum_extremeSymmetricBoolMeasure hPsym, ← Finset.add_sum_erase _ _ hk_mem]
      have htail : (∑ r ∈ (Finset.range (n + 1)).erase k,
          α r • extremeSymmetricBoolMeasure n r) = 0 :=
        Finset.sum_eq_zero fun r hr ↦ by rw [hother r hr, zero_smul]
      change extremeSymmetricBoolMeasure n k = α k • extremeSymmetricBoolMeasure n k + _
      rw [htail, add_zero, hαk_eq, one_smul]
    · exfalso
      let β := 1 - α k
      have hβ_pos : 0 < β := tsub_pos_of_lt hαk_lt
      have hβ_ne_top : β ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
      have hαk_ne_top : α k ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hαk_le
      have herase_sum : ∑ r ∈ (Finset.range (n + 1)).erase k, α r = β := by
        have hsplit := Finset.add_sum_erase (Finset.range (n + 1)) α hk_mem
        rw [hsum, ← add_tsub_cancel_of_le hαk_le] at hsplit
        exact (ENNReal.add_right_inj hαk_ne_top).mp hsplit
      let R := ∑ r ∈ (Finset.range (n + 1)).erase k, α r • extremeSymmetricBoolMeasure n r
      let Q := β⁻¹ • R
      have hQ_sym : IsSymmetricTupleLaw Q :=
        (isSymmetricTupleLaw_finsetSum_smul _ α _
          fun r _ ↦ isSymmetricTupleLaw_extremeSymmetricBoolMeasure n r).smul β⁻¹
      have hR_univ : R Set.univ = β := by
        rw [_root_.sum_apply]
        have h1 : ∀ r ∈ (Finset.range (n + 1)).erase k,
            (α r • extremeSymmetricBoolMeasure n r) Set.univ = α r := fun r hr ↦ by
          have : IsProbabilityMeasure (extremeSymmetricBoolMeasure n r) :=
            isProbabilityMeasure_extremeSymmetricBoolMeasure
              (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_of_mem_erase hr)))
          simp
        rw [Finset.sum_congr rfl h1, herase_sum]
      have hQ_prob : IsProbabilityMeasure Q := ⟨by
        rw [_root_.smul_apply, smul_eq_mul, hR_univ, ENNReal.inv_mul_cancel hβ_pos.ne' hβ_ne_top]⟩
      have hseg : P ∈ openSegment ℝ≥0∞ (extremeSymmetricBoolMeasure n k) Q := by
        refine ⟨α k, β, hk_pos, hβ_pos, add_tsub_cancel_of_le hαk_le, ?_⟩
        have hβQ : β • Q = R := by
          change β • (β⁻¹ • R) = R
          rw [smul_smul, ENNReal.mul_inv_cancel hβ_pos.ne' hβ_ne_top, one_smul]
        rw [hβQ]
        simpa [α, R] using (Finset.add_sum_erase (Finset.range (n + 1))
          (fun r ↦ α r • extremeSymmetricBoolMeasure n r) hk_mem).trans
            (eq_sum_extremeSymmetricBoolMeasure hPsym).symm
      have heq := hPext (extremeSymmetricBoolMeasure n k)
        ⟨isSymmetricTupleLaw_extremeSymmetricBoolMeasure n k,
          isProbabilityMeasure_extremeSymmetricBoolMeasure hk_le⟩
        Q ⟨hQ_sym, hQ_prob⟩ hseg
      have h1 := congrArg (fun ρ : Measure (Fin n → Bool) ↦ ρ {w | trueCount w = k}) heq
      rw [extremeSymmetricBoolMeasure_setOf_trueCount_eq hk_le, ite_eq_left rfl] at h1
      exact hαk_lt.ne h1.symm
  · rintro ⟨k, hk_le : k ≤ n, rfl⟩
    rw [mem_extremePoints_iff_left]
    refine ⟨⟨isSymmetricTupleLaw_extremeSymmetricBoolMeasure n k,
      isProbabilityMeasure_extremeSymmetricBoolMeasure hk_le⟩, ?_⟩
    rintro P₁ ⟨hP₁_sym, hP₁_prob⟩ P₂ ⟨_, _⟩ ⟨a, b, ha, _, _, hcomb⟩
    let _ : IsProbabilityMeasure P₁ := hP₁_prob
    have hvanish : ∀ r ≤ n, r ≠ k → P₁ {w | trueCount w = r} = 0 := fun r _ hrk ↦ by
      have heval := congrArg (fun ρ : Measure (Fin n → Bool) ↦ ρ {w | trueCount w = r}) hcomb
      rw [_root_.add_apply, _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul,
        extremeSymmetricBoolMeasure_setOf_trueCount_eq hk_le,
        ite_eq_right (Ne.symm hrk)] at heval
      exact (mul_eq_zero.mp (nonpos_iff_eq_zero.mp (heval ▸ le_self_add))).resolve_left ha.ne'
    have hsum₁ : ∑ r ∈ Finset.range (n + 1), P₁ {w | trueCount w = r} = 1 := by
      simpa using sum_measure_setOf_trueCount_eq_univ P₁
    have hk_mem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le)
    rw [Finset.sum_eq_single k (fun r hr hrk ↦
      hvanish r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) hrk)
      (fun hnot ↦ False.elim (hnot hk_mem))] at hsum₁
    rw [eq_sum_extremeSymmetricBoolMeasure hP₁_sym, Finset.sum_eq_single k]
    · rw [hsum₁, one_smul]
    · intro r hr hrk; rw [hvanish r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) hrk, zero_smul]
    · intro hnot; exact False.elim (hnot hk_mem)

/-- Infinite classical binary extreme points: the extreme points of the convex set of exchangeable
probability measures on `ℕ → Bool` are precisely the homogeneous infinite Bernoulli product laws
parametrized by `p : unitInterval`. -/
theorem extremePoints_exchangeableProbabilityMeasures_bool :
    extremePoints ℝ≥0∞ (TauCeti.Probability.exchangeableProbabilityMeasures Bool) =
      Set.range (fun p : unitInterval ↦
        Measure.infinitePi fun _ : ℕ ↦ (TauCeti.Probability.coinKernel p : Measure Bool)) := by
  ext ρ
  rw [TauCeti.Probability.exchangeable_extreme_iff_iid, Set.mem_range]
  exact ⟨fun ⟨P, hP⟩ ↦ ⟨evalTrueUnit P, by rw [coinKernel_evalTrueUnit, hP]⟩,
    fun ⟨p, hp⟩ ↦ ⟨TauCeti.Probability.coinKernel p, hp.symm⟩⟩

/-! ### 3. Diaconis--Freedman finite binary de Finetti theorem and rate sharpness -/

private noncomputable def empUnit {n r : ℕ} (hr : r ≤ n) : unitInterval :=
  ⟨(r : ℝ) / (n : ℝ), div_nonneg (Nat.cast_nonneg r) (Nat.cast_nonneg n),
    div_le_one_of_le₀ (Nat.cast_le.mpr hr) (Nat.cast_nonneg n)⟩

@[simp] private lemma coe_empUnit {n r : ℕ} (hr : r ≤ n) :
    (empUnit hr : ℝ) = (r : ℝ) / (n : ℝ) := rfl

private def finSplitEquiv (n m : ℕ) (hm : m ≤ n) :
    (Fin n → Bool) ≃ (Fin m → Bool) × (Fin (n - m) → Bool) where
  toFun w := (finPrefixProj hm w, fun j ↦ w ⟨m + j.val, by omega⟩)
  invFun p i := if hi : i.val < m then p.1 ⟨i.val, hi⟩ else p.2 ⟨i.val - m, by omega⟩
  left_inv w := by
    ext i; dsimp only; split_ifs with hi
    · rfl
    · exact congrArg w (Fin.ext (by dsimp; omega))
  right_inv p := by
    ext i
    · simp
    · dsimp only; rw [dite_eq_right (show ¬ (m + i.val < m) by omega)]
      exact congrArg p.2 (Fin.ext (by dsimp; omega))

private lemma trueCount_finSplitEquiv_symm {n m : ℕ} (hm : m ≤ n)
    (u : Fin m → Bool) (v : Fin (n - m) → Bool) :
    trueCount ((finSplitEquiv n m hm).symm (u, v)) = trueCount u + trueCount v := by
  rw [trueCount_def, trueCount_def, trueCount_def, Finset.card_filter, Finset.card_filter,
    Finset.card_filter]
  let e : Fin m ⊕ Fin (n - m) ≃ Fin n :=
    finSumFinEquiv.trans (Fin.castOrderIso (Nat.add_sub_of_le hm)).toEquiv
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type]; congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (e (Sum.inl i)).val < m := by simp [e]
    have hw_eq : (finSplitEquiv n m hm).symm (u, v) (e (Sum.inl i)) = u i := by
      dsimp only [finSplitEquiv, Equiv.coe_fn_symm_mk]
      rw [dite_eq_left hi]; exact congrArg u (Fin.ext (by simp [e]))
    rw [hw_eq]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : ¬ (e (Sum.inr j)).val < m := by simp [e]
    have hw_eq : (finSplitEquiv n m hm).symm (u, v) (e (Sum.inr j)) = v j := by
      dsimp only [finSplitEquiv, Equiv.coe_fn_symm_mk]
      rw [dite_eq_right hj]; exact congrArg v (Fin.ext (by simp [e]))
    rw [hw_eq]

private lemma map_finPrefixProj_extremeSymmetricBoolMeasure_real_singleton
    {n r m : ℕ} (hm : m ≤ n) (u : Fin m → Bool) :
    ((extremeSymmetricBoolMeasure n r).map (finPrefixProj hm)).real {u} =
      if trueCount u ≤ r then
        ((n - m).choose (r - trueCount u) : ℝ) / (n.choose r : ℝ)
      else 0 := by
  rw [map_measureReal_apply (measurable_finPrefixProj hm) (measurableSet_singleton u)]
  let S : Finset (Fin n → Bool) :=
    Finset.univ.filter (fun w : Fin n → Bool ↦ finPrefixProj hm w = u)
  have hpre : finPrefixProj hm ⁻¹' {u} = (S : Set (Fin n → Bool)) := by ext w; simp [S]
  rw [hpre, ← sum_measureReal_singleton]
  by_cases hsr : trueCount u ≤ r
  · rw [ite_eq_left hsr]
    by_cases hrn : r ≤ n
    · let T : Finset (Fin (n - m) → Bool) :=
        Finset.univ.filter (fun v : Fin (n - m) → Bool ↦ trueCount v = r - trueCount u)
      have hsum : (∑ w ∈ S, (extremeSymmetricBoolMeasure n r).real {w}) =
          ∑ v ∈ T, (n.choose r : ℝ)⁻¹ := by
        rw [← Finset.sum_filter_add_sum_filter_not S (fun w ↦ trueCount w = r)]
        have hzero : (∑ w ∈ S.filter (fun w ↦ ¬ trueCount w = r),
            (extremeSymmetricBoolMeasure n r).real {w}) = 0 :=
          Finset.sum_eq_zero fun w hw ↦ by
            rw [extremeSymmetricBoolMeasure_real_singleton,
              ite_eq_right (Finset.mem_filter.mp hw).2]
        rw [hzero, add_zero]
        refine Finset.sum_bij (fun w _ ↦ ((finSplitEquiv n m hm) w).2) ?_ ?_ ?_ ?_
        · intro w hw
          rcases Finset.mem_filter.mp hw with ⟨hwS, hwr⟩
          have hw1 : ((finSplitEquiv n m hm) w).1 = u := (Finset.mem_filter.mp hwS).2
          have htc := trueCount_finSplitEquiv_symm hm (((finSplitEquiv n m hm) w).1)
            (((finSplitEquiv n m hm) w).2)
          rw [Prod.eta, Equiv.symm_apply_apply, hw1, hwr] at htc
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        · intro w₁ hw₁ w₂ hw₂ h2
          apply (finSplitEquiv n m hm).injective; ext1
          · exact ((Finset.mem_filter.mp (Finset.mem_filter.mp hw₁).1).2).trans
              ((Finset.mem_filter.mp (Finset.mem_filter.mp hw₂).1).2).symm
          · exact h2
        · intro v hv
          let w := (finSplitEquiv n m hm).symm (u, v)
          have hw_eq : (finSplitEquiv n m hm) w = (u, v) :=
            (finSplitEquiv n m hm).apply_symm_apply _
          have hw_tc : trueCount w = r := by
            have h1 := trueCount_finSplitEquiv_symm hm u v
            have h2 := (Finset.mem_filter.mp hv).2
            change trueCount ((finSplitEquiv n m hm).symm (u, v)) = r; omega
          have hw_fst : finPrefixProj hm w = u := congrArg Prod.fst hw_eq
          exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_fst⟩,
            hw_tc⟩, congrArg Prod.snd hw_eq⟩
        · intro w hw
          rw [extremeSymmetricBoolMeasure_real_singleton, ite_eq_left (Finset.mem_filter.mp hw).2]
      rw [hsum, Finset.sum_const, card_filter_trueCount_eq, nsmul_eq_mul, div_eq_mul_inv]
    · have hle_u : trueCount u ≤ m := trueCount_le u
      have hchoose_top : (n - m).choose (r - trueCount u) = 0 :=
        Nat.choose_eq_zero_of_lt (by omega)
      simp [hchoose_top, extremeSymmetricBoolMeasure_eq_zero_of_lt (Nat.lt_of_not_ge hrn)]
  · rw [ite_eq_right hsr]
    refine Finset.sum_eq_zero fun w hw ↦ ?_
    have hw1 : ((finSplitEquiv n m hm) w).1 = u := (Finset.mem_filter.mp hw).2
    have htc := trueCount_finSplitEquiv_symm hm (((finSplitEquiv n m hm) w).1)
      (((finSplitEquiv n m hm) w).2)
    rw [Prod.eta, Equiv.symm_apply_apply, hw1] at htc
    rw [extremeSymmetricBoolMeasure_real_singleton, ite_eq_right (show trueCount w ≠ r by omega)]

private lemma choose_mul_choose_swap (A a b : ℕ) :
    A.choose a * (A - a).choose b = A.choose b * (A - b).choose a := by
  calc A.choose a * (A - a).choose b
      = A.choose (a + b) * (a + b).choose a := by
        simpa using (Nat.choose_mul (n := A) (Nat.le_add_right a b)).symm
    _ = A.choose (a + b) * (a + b).choose b := by
        rw [← Nat.choose_symm (Nat.le_add_left b a), add_tsub_cancel_right]
    _ = A.choose b * (A - b).choose a := by
        simpa [add_comm] using Nat.choose_mul (n := A) (Nat.le_add_right b a)

private lemma sum_prefix_extremeSymmetricBoolMeasure_filter_trueCount
    {n r m s : ℕ} (hr : r ≤ n) (hm : m ≤ n) (hs : s ≤ m) :
    (∑ u ∈ Finset.univ.filter (fun u : Fin m → Bool ↦ trueCount u = s),
        ((extremeSymmetricBoolMeasure n r).map (finPrefixProj hm)).real {u}) =
      (TauCeti.Probability.hypergeometricWeight n r m s).toReal := by
  rw [TauCeti.Probability.hypergeometricWeight_of_le hs, ENNReal.toReal_div, ENNReal.toReal_mul]
  simp only [ENNReal.toReal_natCast]
  have hconst : ∀ u ∈ Finset.univ.filter (fun u : Fin m → Bool ↦ trueCount u = s),
      ((extremeSymmetricBoolMeasure n r).map (finPrefixProj hm)).real {u} =
        if s ≤ r then ((n - m).choose (r - s) : ℝ) / (n.choose r : ℝ) else 0 := fun u hu ↦ by
    rw [map_finPrefixProj_extremeSymmetricBoolMeasure_real_singleton hm u,
      (Finset.mem_filter.mp hu).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_filter_trueCount_eq, nsmul_eq_mul]
  by_cases hsr : s ≤ r
  · rw [ite_eq_left hsr]
    have h1 := Nat.choose_mul (n := n) hs; have h2 := Nat.choose_mul (n := n) hsr
    have h3 := choose_mul_choose_swap (n - s) (m - s) (r - s)
    rw [show n - s - (m - s) = n - m by omega, show n - s - (r - s) = n - r by omega] at h3
    have hnat : n.choose m * (m.choose s * (n - m).choose (r - s)) =
        n.choose r * (r.choose s * (n - r).choose (m - s)) := by
      calc n.choose m * (m.choose s * (n - m).choose (r - s))
          = (n.choose m * m.choose s) * (n - m).choose (r - s) := by ring
        _ = n.choose s * ((n - s).choose (m - s) * (n - m).choose (r - s)) := by rw [h1]; ring
        _ = n.choose s * ((n - s).choose (r - s) * (n - r).choose (m - s)) := by rw [h3]
        _ = (n.choose s * (n - s).choose (r - s)) * (n - r).choose (m - s) := by ring
        _ = n.choose r * (r.choose s * (n - r).choose (m - s)) := by rw [← h2]; ring
    have hreal : (n.choose m : ℝ) * ((m.choose s : ℝ) * ((n - m).choose (r - s) : ℝ)) =
        (n.choose r : ℝ) * ((r.choose s : ℝ) * ((n - r).choose (m - s) : ℝ)) := by
      exact_mod_cast hnat
    have hcm0 : (n.choose m : ℝ) ≠ 0 := by exact_mod_cast Nat.choose_ne_zero hm
    have hcr0 : (n.choose r : ℝ) ≠ 0 := by exact_mod_cast Nat.choose_ne_zero hr
    field_simp [hcm0, hcr0]; linarith
  · rw [ite_eq_right hsr, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hsr)]; simp

private lemma snoc_true_extremeSymmetricBoolMeasure_real_singleton
    {n m : ℕ} (r : ℕ) (hm1 : m + 1 ≤ n) (u : Fin m → Bool) :
    ((extremeSymmetricBoolMeasure n r).map (finPrefixProj hm1)).real {Fin.snoc u true} =
      ((extremeSymmetricBoolMeasure n r).map (finPrefixProj (Nat.le_of_succ_le hm1))).real {u} *
        (((r : ℝ) - (trueCount u : ℝ)) / ((n : ℝ) - (m : ℝ))) := by
  let s := trueCount u; have hm : m ≤ n := Nat.le_of_succ_le hm1
  have hnm_pos : (0 : ℝ) < (n : ℝ) - (m : ℝ) := by
    have : (m : ℝ) < (n : ℝ) := by exact_mod_cast (show m < n by omega)
    linarith
  rw [map_finPrefixProj_extremeSymmetricBoolMeasure_real_singleton hm1 (Fin.snoc u true),
    map_finPrefixProj_extremeSymmetricBoolMeasure_real_singleton hm u, trueCount_snoc]
  simp only [↓reduceIte]
  change (if s + 1 ≤ r then ((n - (m + 1)).choose (r - (s + 1)) : ℝ) / (n.choose r : ℝ) else 0) =
    (if s ≤ r then ((n - m).choose (r - s) : ℝ) / (n.choose r : ℝ) else 0) *
      (((r : ℝ) - (s : ℝ)) / ((n : ℝ) - (m : ℝ)))
  by_cases hsr1 : s + 1 ≤ r
  · have hsr : s ≤ r := by omega
    rw [ite_eq_left hsr1, ite_eq_left hsr]
    have hchoose_id : (n - m) * (n - (m + 1)).choose (r - (s + 1)) =
        (r - s) * (n - m).choose (r - s) := by
      obtain ⟨N', hN'⟩ : ∃ N', n - m = N' + 1 := ⟨n - (m + 1), by omega⟩
      obtain ⟨K', hK'⟩ : ∃ K', r - s = K' + 1 := ⟨r - (s + 1), by omega⟩
      rw [hN', hK', show n - (m + 1) = N' by omega, show r - (s + 1) = K' by omega]
      linarith [Nat.add_one_mul_choose_eq N' K']
    have hchoose_real : ((n : ℝ) - (m : ℝ)) * ((n - (m + 1)).choose (r - (s + 1)) : ℝ) =
        ((r : ℝ) - (s : ℝ)) * ((n - m).choose (r - s) : ℝ) := by
      rw [← Nat.cast_sub hm, ← Nat.cast_sub hsr]; exact_mod_cast hchoose_id
    by_cases hcr : n.choose r = 0
    · simp [hcr]
    · have hcrR : (n.choose r : ℝ) ≠ 0 := by exact_mod_cast hcr
      field_simp [hnm_pos.ne', hcrR]; linarith
  · rw [ite_eq_right hsr1]
    by_cases hsr : s ≤ r
    · simp [show s = r by omega]
    · rw [ite_eq_right hsr, zero_mul]

private lemma snoc_false_extremeSymmetricBoolMeasure_real_singleton
    {n m : ℕ} (r : ℕ) (hm1 : m + 1 ≤ n) (u : Fin m → Bool) :
    ((extremeSymmetricBoolMeasure n r).map (finPrefixProj hm1)).real {Fin.snoc u false} =
      ((extremeSymmetricBoolMeasure n r).map (finPrefixProj (Nat.le_of_succ_le hm1))).real {u} *
        (1 - ((r : ℝ) - (trueCount u : ℝ)) / ((n : ℝ) - (m : ℝ))) := by
  let P_m1 := (extremeSymmetricBoolMeasure n r).map (finPrefixProj hm1)
  let P_m := (extremeSymmetricBoolMeasure n r).map (finPrefixProj (Nat.le_of_succ_le hm1))
  have hproj : P_m1.map (finPrefixProj (Nat.le_succ m)) = P_m := by
    rw [Measure.map_map (measurable_finPrefixProj (Nat.le_succ m))
      (measurable_finPrefixProj hm1), finPrefixProj_comp]
  have hcast : ∀ i : Fin m, i.castLE (Nat.le_succ m) = i.castSucc := fun _ ↦ rfl
  have hpre : finPrefixProj (Nat.le_succ m) ⁻¹' {u} = {Fin.snoc u false, Fin.snoc u true} := by
    ext v; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_insert_iff]
    refine ⟨fun hv ↦ ?_, ?_⟩
    · have hinit : Fin.init v = u := by
        ext i; simpa [Fin.init, finPrefixProj_apply, hcast] using congrFun hv i
      have hsnoc := (Fin.snoc_init_self v).symm; rw [hinit] at hsnoc
      cases hb : v (Fin.last m)
      · exact Or.inl (by simpa [hb] using hsnoc)
      · exact Or.inr (by simpa [hb] using hsnoc)
    · rintro (rfl | rfl) <;> ext i <;> simp [finPrefixProj_apply, hcast]
  have hne : (Fin.snoc u false : Fin (m + 1) → Bool) ≠ Fin.snoc u true := fun h ↦ by
    have hlast := congrFun h (Fin.last m); simp at hlast
  have hsum : P_m.real {u} = P_m1.real {Fin.snoc u false} + P_m1.real {Fin.snoc u true} := by
    rw [← hproj, map_measureReal_apply (measurable_finPrefixProj _) (measurableSet_singleton u),
      hpre, Set.insert_eq, measureReal_union (Set.disjoint_singleton.mpr hne)
        (measurableSet_singleton _)]
  have htrue := snoc_true_extremeSymmetricBoolMeasure_real_singleton r hm1 u
  change P_m1.real {Fin.snoc u false} = P_m.real {u} * _
  change P_m1.real {Fin.snoc u true} = P_m.real {u} * _ at htrue
  linarith

private lemma mul_log_mul_div_eq {a b₀ x y : ℝ}
    (ha : 0 < a) (hb₀ : 0 < b₀) (hx : 0 ≤ x) (hy : 0 < y) :
    (a * x) * Real.log ((a * x) / (b₀ * y)) =
      (a * x) * Real.log (a / b₀) + (a * x) * Real.log (x / y) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp
  · rw [show (a * x) / (b₀ * y) = (a / b₀) * (x / y) by ring,
      Real.log_mul (div_pos ha hb₀).ne' (div_pos hx_pos hy).ne']; ring

private lemma binary_kl_le_chiSq {q p : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hp0 : 0 < p) (hp1 : p < 1) :
    q * Real.log (q / p) + (1 - q) * Real.log ((1 - q) / (1 - p)) ≤
      (q - p) ^ 2 / (p * (1 - p)) := by
  have hlog : ∀ {x y : ℝ}, 0 ≤ x → 0 < y → x * Real.log (x / y) ≤ x * (x / y - 1) := fun hx hy ↦ by
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · simp
    · exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hx_pos hy)) hx
  have hp1_pos : 0 < 1 - p := sub_pos.mpr hp1
  have hid : q * (q / p - 1) + (1 - q) * ((1 - q) / (1 - p) - 1) =
      (q - p) ^ 2 / (p * (1 - p)) := by field_simp [hp0.ne', hp1_pos.ne']; ring
  linarith [hlog hq0 hp0, hlog (sub_nonneg.mpr hq1) hp1_pos]

private noncomputable def finiteKLSum {m : ℕ} (P Q : Measure (Fin m → Bool)) : ℝ :=
  ∑ w : Fin m → Bool, P.real {w} * Real.log (P.real {w} / Q.real {w})

private lemma finiteKLSum_snoc_sub_le {n r m : ℕ} (hr0 : 1 ≤ r) (hrn : r < n)
    (hm1 : m + 1 ≤ n) (u : Fin m → Bool) :
    let hr_le : r ≤ n := le_of_lt hrn
    let P_m1 := (extremeSymmetricBoolMeasure n r).map (finPrefixProj hm1)
    let P_m := (extremeSymmetricBoolMeasure n r).map (finPrefixProj (Nat.le_of_succ_le hm1))
    let Q_m1 := bernoulliTupleMeasure (empUnit hr_le) (m + 1)
    let Q_m := bernoulliTupleMeasure (empUnit hr_le) m
    let p : ℝ := (r : ℝ) / (n : ℝ)
    (P_m1.real {Fin.snoc u true} * Real.log (P_m1.real {Fin.snoc u true} /
        Q_m1.real {Fin.snoc u true}) +
      P_m1.real {Fin.snoc u false} * Real.log (P_m1.real {Fin.snoc u false} /
        Q_m1.real {Fin.snoc u false})) -
      P_m.real {u} * Real.log (P_m.real {u} / Q_m.real {u}) ≤
    P_m.real {u} *
      (((trueCount u : ℝ) - (m : ℝ) * (r : ℝ) / (n : ℝ)) ^ 2 /
        (((n : ℝ) - (m : ℝ)) ^ 2 * (p * (1 - p)))) := by
  intro hr_le P_m1 P_m Q_m1 Q_m p
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hnm_pos : (0 : ℝ) < (n : ℝ) - (m : ℝ) := by
    have : (m : ℝ) < (n : ℝ) := by exact_mod_cast (show m < n by omega)
    linarith
  have hp0 : 0 < p := div_pos (by exact_mod_cast (show 0 < r by omega)) hn_pos
  have hp1 : p < 1 := (div_lt_one hn_pos).mpr (by exact_mod_cast hrn)
  have hp1_pos : 0 < 1 - p := sub_pos.mpr hp1
  let a := P_m.real {u}; let b₀ := Q_m.real {u}
  let q := ((r : ℝ) - (trueCount u : ℝ)) / ((n : ℝ) - (m : ℝ))
  have hQt : Q_m1.real {Fin.snoc u true} = b₀ * p := by
    simp only [Q_m1, Q_m, b₀, bernoulliTupleMeasure_real_singleton, coe_empUnit,
      trueCount_snoc, ↓reduceIte]
    rw [show m + 1 - (trueCount u + 1) = m - trueCount u by omega, pow_succ]; ring
  have hQf : Q_m1.real {Fin.snoc u false} = b₀ * (1 - p) := by
    simp only [Q_m1, Q_m, b₀, bernoulliTupleMeasure_real_singleton, coe_empUnit,
      trueCount_snoc, Bool.false_eq_true, ↓reduceIte, add_zero]
    have hle_u : trueCount u ≤ m := trueCount_le u
    rw [show m + 1 - trueCount u = (m - trueCount u) + 1 by omega, pow_succ]; ring
  have hPt := snoc_true_extremeSymmetricBoolMeasure_real_singleton r hm1 u
  have hPf := snoc_false_extremeSymmetricBoolMeasure_real_singleton r hm1 u
  change P_m1.real {Fin.snoc u true} = a * q at hPt
  change P_m1.real {Fin.snoc u false} = a * (1 - q) at hPf
  rw [hPt, hPf, hQt, hQf]
  rcases eq_or_lt_of_le (measureReal_nonneg : 0 ≤ a) with ha0 | ha_pos
  · change _ - a * Real.log (a / b₀) ≤ a * _; simp [show a = 0 from ha0.symm]
  · have hb₀_pos : 0 < b₀ := by
      dsimp only [b₀, Q_m]; rw [bernoulliTupleMeasure_real_singleton, coe_empUnit]
      exact mul_pos (pow_pos hp0 _) (pow_pos hp1_pos _)
    have ha_form := map_finPrefixProj_extremeSymmetricBoolMeasure_real_singleton
      (r := r) (Nat.le_of_succ_le hm1) u
    change a = _ at ha_form
    have hsr : trueCount u ≤ r := by
      by_contra hnot; rw [ite_eq_right hnot] at ha_form; linarith
    have hchoose_pos : (n - m).choose (r - trueCount u) ≠ 0 := by
      intro hz; rw [ite_eq_left hsr, hz] at ha_form; simp at ha_form; linarith
    have hq0 : 0 ≤ q := div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hsr)) hnm_pos.le
    have hq1 : q ≤ 1 := (div_le_one hnm_pos).mpr (by
      rw [← Nat.cast_sub hsr, ← Nat.cast_sub (Nat.le_of_succ_le hm1)]
      exact_mod_cast Nat.choose_ne_zero_iff.mp hchoose_pos)
    rw [mul_log_mul_div_eq ha_pos hb₀_pos hq0 hp0,
      mul_log_mul_div_eq ha_pos hb₀_pos (sub_nonneg.mpr hq1) hp1_pos]
    have hcancel :
        ((a * q) * Real.log (a / b₀) + (a * q) * Real.log (q / p) +
          ((a * (1 - q)) * Real.log (a / b₀) + (a * (1 - q)) * Real.log ((1 - q) / (1 - p)))) -
        a * Real.log (a / b₀) =
        a * (q * Real.log (q / p) + (1 - q) * Real.log ((1 - q) / (1 - p))) := by ring
    rw [hcancel]
    have hkl := mul_le_mul_of_nonneg_left (binary_kl_le_chiSq hq0 hq1 hp0 hp1) ha_pos.le
    have hsq_eq : (q - p) ^ 2 / (p * (1 - p)) =
        ((trueCount u : ℝ) - (m : ℝ) * (r : ℝ) / (n : ℝ)) ^ 2 /
          (((n : ℝ) - (m : ℝ)) ^ 2 * (p * (1 - p))) := by
      dsimp only [q, p]; field_simp [hn_pos.ne', hnm_pos.ne', hp0.ne', hp1_pos.ne']; ring
    rwa [hsq_eq] at hkl

private lemma finiteKLSum_step_le {n r m : ℕ} (hr0 : 1 ≤ r) (hrn : r < n) (hm1 : m + 1 ≤ n) :
    let hr_le : r ≤ n := le_of_lt hrn
    finiteKLSum ((extremeSymmetricBoolMeasure n r).map (finPrefixProj hm1))
        (bernoulliTupleMeasure (empUnit hr_le) (m + 1)) -
      finiteKLSum
        ((extremeSymmetricBoolMeasure n r).map (finPrefixProj (Nat.le_of_succ_le hm1)))
        (bernoulliTupleMeasure (empUnit hr_le) m) ≤
      (m : ℝ) / (((n : ℝ) - 1) * ((n : ℝ) - (m : ℝ))) := by
  intro hr_le; let p : ℝ := (r : ℝ) / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < n by omega))
  have hnm_pos : (0 : ℝ) < (n : ℝ) - (m : ℝ) :=
    sub_pos.mpr (by exact_mod_cast (show m < n by omega))
  have hnr_pos : (0 : ℝ) < (n : ℝ) - (r : ℝ) := sub_pos.mpr (by exact_mod_cast hrn)
  have hp0 : 0 < p := div_pos (by exact_mod_cast (show 0 < r by omega)) hn_pos
  have hp1_pos : 0 < 1 - p := sub_pos.mpr ((div_lt_one hn_pos).mpr (by exact_mod_cast hrn))
  let P_m1 := (extremeSymmetricBoolMeasure n r).map (finPrefixProj hm1)
  let P_m := (extremeSymmetricBoolMeasure n r).map (finPrefixProj (Nat.le_of_succ_le hm1))
  let Q_m1 := bernoulliTupleMeasure (empUnit hr_le) (m + 1)
  let Q_m := bernoulliTupleMeasure (empUnit hr_le) m
  have hsnoc_sum : finiteKLSum P_m1 Q_m1 =
      ∑ u : Fin m → Bool,
        (P_m1.real {Fin.snoc u true} * Real.log (P_m1.real {Fin.snoc u true} /
            Q_m1.real {Fin.snoc u true}) +
          P_m1.real {Fin.snoc u false} * Real.log (P_m1.real {Fin.snoc u false} /
            Q_m1.real {Fin.snoc u false})) := by
    change (∑ w : Fin (m + 1) → Bool, _) = _
    rw [← (Fin.snocEquiv fun _ : Fin (m + 1) ↦ Bool).sum_comp, Fintype.sum_prod_type_right]
    exact Finset.sum_congr rfl fun u _ ↦ by rw [Fintype.sum_bool]; rfl
  have hdiff_le : finiteKLSum P_m1 Q_m1 - finiteKLSum P_m Q_m ≤
      (∑ u : Fin m → Bool, P_m.real {u} *
        ((trueCount u : ℝ) - (m : ℝ) * (r : ℝ) / (n : ℝ)) ^ 2) /
        (((n : ℝ) - (m : ℝ)) ^ 2 * (p * (1 - p))) := by
    rw [hsnoc_sum, finiteKLSum, ← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_le_sum fun u _ ↦ by
      simpa only [mul_div_assoc] using finiteKLSum_snoc_sub_le hr0 hrn hm1 u
  let μ_H := (TauCeti.Probability.hypergeometricMeasure n r m).map (Nat.cast : ℕ → ℝ)
  have hm_le : m ≤ n := Nat.le_of_succ_le hm1
  have _ : IsProbabilityMeasure (TauCeti.Probability.hypergeometricMeasure n r m) :=
    TauCeti.Probability.isProbabilityMeasure_hypergeometricMeasure hr_le hm_le
  have hvar_sum : (∑ u : Fin m → Bool, P_m.real {u} *
      ((trueCount u : ℝ) - (m : ℝ) * (r : ℝ) / (n : ℝ)) ^ 2) = variance id μ_H := by
    have hmem : MemLp id 2 μ_H :=
      (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr
        (TauCeti.Probability.integrable_map_cast_hypergeometricMeasure (fun x : ℝ ↦ x ^ 2) n r m)
    rw [variance_eq_integral hmem.aemeasurable]; simp only [id_eq]
    rw [TauCeti.Probability.integral_id_map_cast_hypergeometricMeasure hr_le hm_le,
      TauCeti.Probability.integral_map_cast_hypergeometricMeasure _ hr_le]
    simp only [smul_eq_mul]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (m + 1))
      (g := trueCount)
      (fun u _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (trueCount_le u)))]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs_le : s ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have h1 : ∀ u ∈ Finset.univ.filter (fun u : Fin m → Bool ↦ trueCount u = s),
        P_m.real {u} * ((trueCount u : ℝ) - (m : ℝ) * (r : ℝ) / (n : ℝ)) ^ 2 =
          P_m.real {u} * ((s : ℝ) - (m : ℝ) * (r : ℝ) / (n : ℝ)) ^ 2 := fun u hu ↦ by
      rw [(Finset.mem_filter.mp hu).2]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_mul,
      sum_prefix_extremeSymmetricBoolMeasure_filter_trueCount hr_le hm_le hs_le]
  rw [hvar_sum, TauCeti.Probability.variance_id_map_cast_hypergeometricMeasure hr_le hm_le]
    at hdiff_le
  have hsimpl : ((m : ℝ) * ((r : ℝ) / (n : ℝ)) * (1 - (r : ℝ) / (n : ℝ)) *
      (((n : ℝ) - (m : ℝ)) / ((n : ℝ) - 1))) /
      (((n : ℝ) - (m : ℝ)) ^ 2 * (p * (1 - p))) =
      (m : ℝ) / (((n : ℝ) - 1) * ((n : ℝ) - (m : ℝ))) := by
    dsimp only [p]; field_simp [hn_pos.ne', hn1_pos.ne', hnm_pos.ne', hnr_pos.ne', hp0.ne',
      hp1_pos.ne']
  rwa [hsimpl] at hdiff_le

private lemma measureReal_singleton_fin_zero (P : Measure (Fin 0 → Bool))
    [IsProbabilityMeasure P] (w : Fin 0 → Bool) : P.real {w} = 1 := by
  have huniv : ({w} : Set (Fin 0 → Bool)) = Set.univ :=
    Set.eq_univ_of_forall fun v ↦ Subsingleton.elim v w
  rw [huniv, probReal_univ]

private lemma tvDist_prob_le_two {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] : tvDist P Q ≤ 2 := by
  rw [tvDist_eq_two_mul_sSup_abs_sub P Q]
  let S : Set ℝ := (fun A : Set Ω ↦ |P.real A - Q.real A|) '' {A | MeasurableSet A}
  have hle : sSup S ≤ 1 := by
    refine csSup_le ⟨0, ∅, MeasurableSet.empty, by simp⟩ ?_
    rintro _ ⟨A, _, rfl⟩; dsimp only
    rcases le_total (Q.real A) (P.real A) with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      linarith [measureReal_le_one (μ := P) (s := A), measureReal_nonneg (μ := Q) (s := A)]
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      linarith [measureReal_le_one (μ := Q) (s := A), measureReal_nonneg (μ := P) (s := A)]
  change 2 * sSup S ≤ 2; linarith

private lemma extremeSymmetricBoolMeasure_zero_eq_dirac (n : ℕ) :
    extremeSymmetricBoolMeasure n 0 = Measure.dirac (fun _ : Fin n ↦ false) := by
  refine Measure.ext_of_singleton fun w ↦ ?_
  rw [extremeSymmetricBoolMeasure_singleton, Measure.dirac_apply' _ (measurableSet_singleton _)]
  by_cases hw : w = fun _ : Fin n ↦ false
  · subst hw; simp
  · have htc : trueCount w ≠ 0 := fun h0 ↦ hw <| funext fun i ↦ by
      cases hwi : w i
      · rfl
      · have hmem : i ∈ Finset.univ.filter (fun j : Fin n ↦ w j = true) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwi⟩
        have hpos := Finset.card_pos.mpr ⟨i, hmem⟩
        rw [← trueCount_def] at hpos; omega
    simp [htc, hw]

private lemma extremeSymmetricBoolMeasure_self_eq_dirac (n : ℕ) :
    extremeSymmetricBoolMeasure n n = Measure.dirac (fun _ : Fin n ↦ true) := by
  refine Measure.ext_of_singleton fun w ↦ ?_
  rw [extremeSymmetricBoolMeasure_singleton, Measure.dirac_apply' _ (measurableSet_singleton _)]
  by_cases hw : w = fun _ : Fin n ↦ true
  · subst hw; simp
  · have htc : trueCount w ≠ n := fun hfull ↦ hw <| funext fun i ↦ by
      cases hwi : w i
      · have hfalse := card_filter_false_eq_sub_trueCount w
        rw [hfull, Nat.sub_self] at hfalse
        have hmem : i ∈ Finset.univ.filter (fun j : Fin n ↦ w j = false) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwi⟩
        have hpos := Finset.card_pos.mpr ⟨i, hmem⟩; omega
      · rfl
    simp [htc, hw]

private lemma finiteKLSum_extremeSymmetricBoolMeasure_le
    {n r k : ℕ} (hr_pos : 1 ≤ r) (hr_lt : r < n) (h2k_lt : 2 * k < n) (hkn : k ≤ n) :
    let hr : r ≤ n := le_of_lt hr_lt
    finiteKLSum ((extremeSymmetricBoolMeasure n r).map (finPrefixProj hkn))
      (bernoulliTupleMeasure (empUnit hr) k) ≤ 2 * (k : ℝ) ^ 2 / (n : ℝ) ^ 2 := by
  intro hr
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have _ : IsProbabilityMeasure (extremeSymmetricBoolMeasure n r) :=
    isProbabilityMeasure_extremeSymmetricBoolMeasure hr
  have hkl_ind : ∀ j (hjk : j ≤ k),
      finiteKLSum ((extremeSymmetricBoolMeasure n r).map (finPrefixProj (hjk.trans hkn)))
        (bernoulliTupleMeasure (empUnit hr) j) ≤
      ∑ m ∈ Finset.range j, (m : ℝ) / (((n : ℝ) - 1) * ((n : ℝ) - (m : ℝ))) := by
    intro j; induction j with
    | zero =>
      intro hj0
      have _ := isProbabilityMeasure_map_finPrefixProj (extremeSymmetricBoolMeasure n r)
        (hj0.trans hkn)
      rw [Finset.sum_range_zero, finiteKLSum, Fintype.sum_unique,
        measureReal_singleton_fin_zero, measureReal_singleton_fin_zero]; simp
    | succ j ih =>
      intro hj1
      rw [Finset.sum_range_succ]
      linarith [finiteKLSum_step_le hr_pos hr_lt (hj1.trans hkn), ih (Nat.le_of_succ_le hj1)]
  have hterm_bound : ∀ m ∈ Finset.range k,
      (m : ℝ) / (((n : ℝ) - 1) * ((n : ℝ) - (m : ℝ))) ≤ 4 * (m : ℝ) / (n : ℝ) ^ 2 := by
    intro m hm; have hm_lt : m < k := Finset.mem_range.mp hm
    have hn1_ge : (n : ℝ) / 2 ≤ (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
      linarith
    have hnm_ge : (n : ℝ) / 2 ≤ (n : ℝ) - (m : ℝ) := by
      have : 2 * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 * m ≤ n by omega)
      linarith
    have hden_ge : (n : ℝ) ^ 2 / 4 ≤ ((n : ℝ) - 1) * ((n : ℝ) - (m : ℝ)) := by
      calc (n : ℝ) ^ 2 / 4 = ((n : ℝ) / 2) * ((n : ℝ) / 2) := by ring
        _ ≤ ((n : ℝ) - 1) * ((n : ℝ) - (m : ℝ)) :=
          mul_le_mul hn1_ge hnm_ge (by positivity) (by linarith)
    calc (m : ℝ) / (((n : ℝ) - 1) * ((n : ℝ) - (m : ℝ)))
        ≤ (m : ℝ) / ((n : ℝ) ^ 2 / 4) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg m) (by positivity) hden_ge
      _ = 4 * (m : ℝ) / (n : ℝ) ^ 2 := by field_simp [hn_pos.ne']
  have hsum_arith : ∀ j : ℕ, 2 * ∑ m ∈ Finset.range j, (m : ℝ) ≤ (j : ℝ) ^ 2 := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih => rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]; nlinarith
  calc finiteKLSum ((extremeSymmetricBoolMeasure n r).map (finPrefixProj hkn))
          (bernoulliTupleMeasure (empUnit hr) k)
      ≤ ∑ m ∈ Finset.range k, (m : ℝ) / (((n : ℝ) - 1) * ((n : ℝ) - (m : ℝ))) := hkl_ind k le_rfl
    _ ≤ ∑ m ∈ Finset.range k, 4 * (m : ℝ) / (n : ℝ) ^ 2 := Finset.sum_le_sum hterm_bound
    _ = 4 * (∑ m ∈ Finset.range k, (m : ℝ)) / (n : ℝ) ^ 2 := by
          rw [← Finset.sum_div, ← Finset.mul_sum]
    _ ≤ 2 * (k : ℝ) ^ 2 / (n : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right (by linarith [hsum_arith k]) (sq_nonneg _)

private lemma tvDist_extremeSymmetricBoolMeasure_bernoulliTupleMeasure_le
    {n r k : ℕ} (hn : 1 ≤ n) (hr : r ≤ n) (hkn : k ≤ n) :
    tvDist ((extremeSymmetricBoolMeasure n r).map (finPrefixProj hkn))
      (bernoulliTupleMeasure (empUnit hr) k) ≤ 4 * (k : ℝ) / (n : ℝ) := by
  have _ : IsProbabilityMeasure (extremeSymmetricBoolMeasure n r) :=
    isProbabilityMeasure_extremeSymmetricBoolMeasure hr
  have _ := isProbabilityMeasure_map_finPrefixProj (extremeSymmetricBoolMeasure n r) hkn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hrhs_nonneg : 0 ≤ 4 * (k : ℝ) / (n : ℝ) := by positivity
  by_cases hk0 : k = 0
  · subst hk0
    rw [tvDist_fintype_eq_sum_abs_sub, Fintype.sum_unique,
      measureReal_singleton_fin_zero, measureReal_singleton_fin_zero]; simp
  by_cases hr0 : r = 0
  · subst hr0
    have hmap_dirac : (extremeSymmetricBoolMeasure n 0).map (finPrefixProj hkn) =
        Measure.dirac (fun _ : Fin k ↦ false) := by
      rw [extremeSymmetricBoolMeasure_zero_eq_dirac,
        Measure.map_dirac' (measurable_finPrefixProj hkn)]; rfl
    rw [hmap_dirac, tvDist_dirac_left, bernoulliTupleMeasure_real_singleton]
    simp [coe_empUnit, hrhs_nonneg]
  rcases eq_or_lt_of_le hr with rfl | hr_lt
  · have hmap_dirac : (extremeSymmetricBoolMeasure r r).map (finPrefixProj hkn) =
        Measure.dirac (fun _ : Fin k ↦ true) := by
      rw [extremeSymmetricBoolMeasure_self_eq_dirac,
        Measure.map_dirac' (measurable_finPrefixProj hkn)]; rfl
    rw [hmap_dirac, tvDist_dirac_left, bernoulliTupleMeasure_real_singleton]
    simp [coe_empUnit, div_self hn_pos.ne', hrhs_nonneg]
  by_cases h2k : n ≤ 2 * k
  · have h2le : (2 : ℝ) ≤ 4 * (k : ℝ) / (n : ℝ) := by
      rw [le_div_iff₀ hn_pos]
      have : (n : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast h2k
      linarith
    exact (tvDist_prob_le_two _ _).trans h2le
  have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero hr0
  have hkl_sum_bound :=
    finiteKLSum_extremeSymmetricBoolMeasure_le hr_pos hr_lt (Nat.lt_of_not_ge h2k) hkn
  let P_k := (extremeSymmetricBoolMeasure n r).map (finPrefixProj hkn)
  let Q_k := bernoulliTupleMeasure (empUnit hr) k
  have hQ_ne0 : ∀ w : Fin k → Bool, Q_k {w} ≠ 0 := fun w h0 ↦ by
    have hreal : Q_k.real {w} = 0 := by simp [measureReal_def, h0]
    rw [bernoulliTupleMeasure_real_singleton, coe_empUnit] at hreal
    have hp0 : 0 < (r : ℝ) / (n : ℝ) := div_pos (by exact_mod_cast hr_pos) hn_pos
    have hp1 : 0 < 1 - (r : ℝ) / (n : ℝ) :=
      sub_pos.mpr ((div_lt_one hn_pos).mpr (by exact_mod_cast hr_lt))
    linarith [mul_pos (pow_pos hp0 (trueCount w)) (pow_pos hp1 (k - trueCount w))]
  have hklDiv_eq : klDiv P_k Q_k = ENNReal.ofReal (finiteKLSum P_k Q_k) := by
    rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hQ_ne0, probReal_univ, probReal_univ,
      add_sub_cancel_right]; rfl
  have hetv_bound : etvDist P_k Q_k ^ 2 ≤ ENNReal.ofReal ((2 * (k : ℝ) / (n : ℝ)) ^ 2) := by
    calc etvDist P_k Q_k ^ 2
        ≤ 2 * klDiv P_k Q_k := TauCeti.etvDist_sq_le_two_mul_klDiv
      _ = 2 * ENNReal.ofReal (finiteKLSum P_k Q_k) := by rw [hklDiv_eq]
      _ ≤ 2 * ENNReal.ofReal (2 * (k : ℝ) ^ 2 / (n : ℝ) ^ 2) := by gcongr
      _ = ENNReal.ofReal ((2 * (k : ℝ) / (n : ℝ)) ^ 2) := by
            rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]; congr 1; ring
  have htv_sq : tvDist P_k Q_k ^ 2 ≤ (2 * (k : ℝ) / (n : ℝ)) ^ 2 := by
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hetv_bound
    rwa [ENNReal.toReal_pow, ENNReal.toReal_ofReal (sq_nonneg _), ← tvDist] at htr
  have htv_le_2k : tvDist P_k Q_k ≤ 2 * (k : ℝ) / (n : ℝ) :=
    (abs_le_of_sq_le_sq' htv_sq (by positivity)).2
  exact htv_le_2k.trans (div_le_div_of_nonneg_right
    (by linarith [Nat.cast_nonneg (α := ℝ) k]) hn_pos.le)

private lemma map_finsetSum_smul {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (s : Finset ι) (α : ι → ℝ≥0∞) (ν : ι → Measure Ω) {f : Ω → Ω'} (hf : Measurable f) :
    (∑ i ∈ s, α i • ν i).map f = ∑ i ∈ s, α i • (ν i).map f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hj ih =>
    rw [Finset.sum_insert hj, Measure.map_add _ _ hf, Measure.map_smul _ hf.aemeasurable, ih,
      Finset.sum_insert hj]

/-- Diaconis--Freedman finite binary de Finetti theorem: for every permutation-symmetric probability
measure `P` on `Fin n → Bool`, there exists a Borel probability measure `μ` on `unitInterval` such
that for every `k ≤ n`, the variational distance between the `k`-prefix pushforward of `P` and
`classicalFiniteMixture μ k` is at most `4 * k / n`. -/
theorem diaconis_freedman_finite_bool {n : ℕ} (P : Measure (Fin n → Bool))
    [IsProbabilityMeasure P] (hP : IsSymmetricTupleLaw P) :
    ∃ μ : Measure unitInterval, IsProbabilityMeasure μ ∧
      ∀ (k : ℕ) (hkn : k ≤ n),
        tvDist (P.map (finPrefixProj hkn)) (classicalFiniteMixture μ k) ≤
          4 * (k : ℝ) / (n : ℝ) := by
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨Measure.dirac 0, inferInstance, fun k hk0 ↦ ?_⟩
    obtain rfl : k = 0 := Nat.le_zero.mp hk0
    have _ := isProbabilityMeasure_map_finPrefixProj P hk0
    rw [classicalFiniteMixture_dirac, tvDist_fintype_eq_sum_abs_sub, Fintype.sum_unique,
      measureReal_singleton_fin_zero, measureReal_singleton_fin_zero]; simp
  have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
  let α : ℕ → ℝ≥0∞ := fun r ↦ P {w | trueCount w = r}
  let p_r : ℕ → unitInterval := fun r ↦ if hr : r ≤ n then empUnit hr else 0
  let μ : Measure unitInterval := ∑ r ∈ Finset.range (n + 1), α r • Measure.dirac (p_r r)
  have hsum_α : ∑ r ∈ Finset.range (n + 1), α r = 1 := by
    simpa [α] using sum_measure_setOf_trueCount_eq_univ P
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    dsimp only [μ]; rw [_root_.sum_apply]
    simp only [_root_.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul,
      mul_one, hsum_α]⟩
  refine ⟨μ, hμ_prob, fun k hkn ↦ ?_⟩
  have hP_map : P.map (finPrefixProj hkn) =
      ∑ r ∈ Finset.range (n + 1),
        α r • (extremeSymmetricBoolMeasure n r).map (finPrefixProj hkn) := by
    conv_lhs => rw [eq_sum_extremeSymmetricBoolMeasure hP]
    exact map_finsetSum_smul _ _ _ (measurable_finPrefixProj hkn)
  have hmix : classicalFiniteMixture μ k =
      ∑ r ∈ Finset.range (n + 1), α r • bernoulliTupleMeasure (p_r r) k := by
    dsimp only [μ]; rw [classicalFiniteMixture_finsetSum]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [classicalFiniteMixture_dirac]
  have _ : ∀ r, IsFiniteMeasure ((extremeSymmetricBoolMeasure n r).map (finPrefixProj hkn)) :=
    fun r ↦ Measure.isFiniteMeasure_map _ _
  rw [hP_map, hmix]
  have hsum_toReal : ∑ r ∈ Finset.range (n + 1), (α r).toReal = 1 := by
    have htr := congrArg ENNReal.toReal hsum_α
    rwa [ENNReal.toReal_sum (fun r _ ↦ measure_ne_top P _), ENNReal.toReal_one] at htr
  calc tvDist (∑ r ∈ Finset.range (n + 1),
          α r • (extremeSymmetricBoolMeasure n r).map (finPrefixProj hkn))
        (∑ r ∈ Finset.range (n + 1), α r • bernoulliTupleMeasure (p_r r) k)
      ≤ ∑ r ∈ Finset.range (n + 1), (α r).toReal *
          tvDist ((extremeSymmetricBoolMeasure n r).map (finPrefixProj hkn))
            (bernoulliTupleMeasure (p_r r) k) :=
        tvDist_finsetSum_smul_le _ α _ _ hsum_α
    _ ≤ ∑ r ∈ Finset.range (n + 1), (α r).toReal * (4 * (k : ℝ) / (n : ℝ)) := by
        refine Finset.sum_le_sum fun r hr ↦ ?_
        have hr_le : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        rw [show p_r r = empUnit hr_le from dite_eq_left hr_le]
        exact mul_le_mul_of_nonneg_left
          (tvDist_extremeSymmetricBoolMeasure_bernoulliTupleMeasure_le hn hr_le hkn)
          ENNReal.toReal_nonneg
    _ = 4 * (k : ℝ) / (n : ℝ) := by rw [← Finset.sum_mul, hsum_toReal, one_mul]

/-- Sharpness of the `O(1 / n)` finite de Finetti rate: for all `2 ≤ k` and `k ≤ n`, taking the
balanced extreme symmetric measure `P = extremeSymmetricBoolMeasure n (n / 2)`, **every** Borel
probability measure `μ` on `unitInterval` satisfies
`1 / n ≤ tvDist (P.map (finPrefixProj hkn)) (classicalFiniteMixture μ k)`. -/
theorem diaconis_freedman_finite_bool_sharp {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    (μ : Measure unitInterval) [IsProbabilityMeasure μ] :
    (1 : ℝ) / (n : ℝ) ≤
      tvDist ((extremeSymmetricBoolMeasure n (n / 2)).map (finPrefixProj hkn))
        (classicalFiniteMixture μ k) := by
  have hn2 : 2 ≤ n := hk.trans hkn; let r := n / 2; have hr_le : r ≤ n := Nat.div_le_self n 2
  let P := extremeSymmetricBoolMeasure n r
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_extremeSymmetricBoolMeasure hr_le
  have _ := isProbabilityMeasure_map_finPrefixProj P hkn
  let P₂ := P.map (finPrefixProj hn2)
  have _ : IsProbabilityMeasure P₂ := isProbabilityMeasure_map_finPrefixProj P hn2
  have hproj : (P.map (finPrefixProj hkn)).map (finPrefixProj hk) = P₂ := by
    rw [Measure.map_map (measurable_finPrefixProj hk) (measurable_finPrefixProj hkn),
      finPrefixProj_comp]
  have hmono : tvDist P₂ (classicalFiniteMixture μ 2) ≤
      tvDist (P.map (finPrefixProj hkn)) (classicalFiniteMixture μ k) := by
    calc tvDist P₂ (classicalFiniteMixture μ 2)
        = tvDist ((P.map (finPrefixProj hkn)).map (finPrefixProj hk))
            ((classicalFiniteMixture μ k).map (finPrefixProj hk)) := by
          rw [hproj, map_finPrefixProj_classicalFiniteMixture]
      _ ≤ tvDist (P.map (finPrefixProj hkn)) (classicalFiniteMixture μ k) :=
          tvDist_map_le _ _ (measurable_finPrefixProj hk)
  let A : Set (Fin 2 → Bool) := {w : Fin 2 → Bool | trueCount w = 1}
  have hA_fin : A = ((Finset.univ.filter fun w : Fin 2 → Bool ↦ trueCount w = 1) :
      Set (Fin 2 → Bool)) := by ext w; simp [A]
  have hbern_A : ∀ p : unitInterval, (bernoulliTupleMeasure p 2).real A ≤ 1 / 2 := fun p ↦ by
    rw [hA_fin, ← sum_measureReal_singleton]
    have h1 : ∀ w ∈ Finset.univ.filter (fun w : Fin 2 → Bool ↦ trueCount w = 1),
        (bernoulliTupleMeasure p 2).real {w} = (p : ℝ) * (1 - (p : ℝ)) := fun w hw ↦ by
      rw [bernoulliTupleMeasure_real_singleton, (Finset.mem_filter.mp hw).2]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_const, card_filter_trueCount_eq, nsmul_eq_mul,
      show (2 : ℕ).choose 1 = 2 by decide, Nat.cast_ofNat]
    nlinarith [sq_nonneg ((p : ℝ) - 1 / 2)]
  have hQ₂_A : (classicalFiniteMixture μ 2).real A ≤ 1 / 2 := by
    rw [classicalFiniteMixture_real_apply μ 2 MeasurableSet.of_discrete]
    have hm : Measurable fun p : unitInterval ↦ (bernoulliTupleMeasure p 2).real A :=
      ENNReal.measurable_toReal.comp
        ((Measure.measurable_coe MeasurableSet.of_discrete).comp
          (measurable_bernoulliTupleMeasure 2))
    have hint : Integrable (fun p : unitInterval ↦ (bernoulliTupleMeasure p 2).real A) μ :=
      Integrable.of_bound hm.aestronglyMeasurable 1 (.of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    simpa using integral_mono hint (integrable_const (1 / 2 : ℝ)) hbern_A
  have hP₂_A : P₂.real A = 2 * (r : ℝ) * ((n : ℝ) - (r : ℝ)) / ((n : ℝ) * ((n : ℝ) - 1)) := by
    rw [hA_fin, ← sum_measureReal_singleton]
    have hsum := sum_prefix_extremeSymmetricBoolMeasure_filter_trueCount hr_le hn2
      (by omega : 1 ≤ 2)
    change ∑ u ∈ _, P₂.real {u} = _ at hsum
    rw [hsum, TauCeti.Probability.hypergeometricWeight_of_le (by omega : 1 ≤ 2),
      ENNReal.toReal_div, ENNReal.toReal_mul, show 2 - 1 = 1 from rfl]
    simp only [ENNReal.toReal_natCast, Nat.choose_one_right]
    have hc2_nat : 2 * n.choose 2 = n * (n - 1) := by
      obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
      have hsucc := Nat.add_one_mul_choose_eq N 1
      simp only [Nat.choose_one_right, Nat.add_sub_cancel] at hsucc ⊢; linarith
    have hc2_eq : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
      have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
      have hreal : 2 * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
        rw [← hn1]; exact_mod_cast hc2_nat
      linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
      linarith
    rw [Nat.cast_sub hr_le, hc2_eq]; field_simp [hn_pos.ne', hn1_pos.ne']
  have hP₂_excess : 1 / 2 + 1 / (2 * (n : ℝ)) ≤ P₂.real A := by
    rw [hP₂_A]
    rcases Nat.mod_two_eq_zero_or_one n with hmod | hmod
    · obtain ⟨m, hm_eq⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
      have hm1 : 1 ≤ m := by omega
      have hr_eq : r = m := by dsimp [r]; omega
      rw [hm_eq, hr_eq]; push_cast
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
      have h2m1_pos : (0 : ℝ) < 2 * (m : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        linarith
      field_simp [hm_pos.ne', h2m1_pos.ne']
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      nlinarith
    · obtain ⟨m, hm_eq⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
      have hm1 : 1 ≤ m := by omega
      have hr_eq : r = m := by dsimp [r]; omega
      rw [hm_eq, hr_eq]; push_cast
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
      have h2m1_pos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
      rw [show 2 * (m : ℝ) + 1 - 1 = 2 * (m : ℝ) by ring,
        show 2 * (m : ℝ) + 1 - (m : ℝ) = (m : ℝ) + 1 by ring]
      field_simp [hm_pos.ne', h2m1_pos.ne']; nlinarith
  have htv₂ : (1 : ℝ) / (n : ℝ) ≤ tvDist P₂ (classicalFiniteMixture μ 2) := by
    have hev := two_mul_abs_measureReal_sub_le_tvDist P₂ (classicalFiniteMixture μ 2)
      (A := A) MeasurableSet.of_discrete
    have habs := le_abs_self (P₂.real A - (classicalFiniteMixture μ 2).real A)
    have h1n : 2 * (1 / (2 * (n : ℝ))) = (1 : ℝ) / (n : ℝ) := by
      have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      field_simp [hn_ne]
    linarith
  exact htv₂.trans hmono

end Papers.arxiv_2506_01176
