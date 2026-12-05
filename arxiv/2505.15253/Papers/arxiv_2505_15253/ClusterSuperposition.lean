module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Théo Leblanc, "Exponential moments for
   Hawkes processes under minimal assumptions", arXiv:2505.15253 (v1),
   https://arxiv.org/abs/2505.15253v1, DOI: https://doi.org/10.1214/24-ECP625. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
public import Papers.arxiv_2505_15253.ClusterPartition
public import TauCeti.Analysis.SpecialFunctions.Log.ERealExp
public import TauCeti.Probability.PointProcess.Poisson.Laplace
public import TauCeti.Probability.RandomMeasure.Determination

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Mecke
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.MeasurableSpace.CountablyGenerated

/-!
# Hawkes–Oakes Cluster Superposition and Positive-Sign Campbell Formula (`arXiv:2505.15253v1`)

Constructs the stationary multitype Hawkes–Oakes immigrant-cluster superposition process and proves
the positive-sign exponential Campbell formula for general Poisson random measures, forming the
bridge between individual multitype `Pois(h)`-clusters (`ClusterPartition`) and multivariate linear
Hawkes processes (`PredictableIntensity`) in Théo Leblanc, *Exponential moments for Hawkes processes
under minimal assumptions*
(`moment_exp_ECP_post_print.tex`, lines 198–269, 503–523):

* Positive-sign Campbell exponential formula
  `lintegral_erealExp_lintegral_poissonRandomMeasure` for arbitrary `σ`-finite
  Poisson random measures using `EReal.exp`.
* Measurable marked configuration-to-measure bridge `toMarkedMeasure` /
  `fromMarkedMeasure`, Laplace-functional determination of `M → PointConfig ℝ`
  laws (`identDistrib_of_laplaceFunctional_toMarkedMeasure_eq`), and bounded
  interval-supported test reduction
  (`identDistrib_of_laplaceFunctional_bounded_Ioc_eq`).
* Canonical Hawkes–Oakes immigrant-cluster intensity
  `hawkesImmigrantClusterIntensity`, Poisson cluster law
  `hawkesClusterProcessLaw`, per-immigrant cluster measure
  `singleClusterMeasure`, superposition measure
  `hawkesClusterSuperpositionMeasure`, and point-configuration projection
  `hawkesClusterPointConfig`.
* Under `SatisfiesAssumptionOne h`: finite mean counts on bounded sets
  (`lintegral_hawkesClusterSuperpositionMeasure_lt_top`), almost-sure local
  finiteness, integrality, simplicity, and pairwise mark disjointness
  (`ae_isSimpleLocallyFiniteIntegerValued_hawkesClusterSuperpositionMeasure`),
  almost-sure retraction identity (`ae_toMeasure_hawkesClusterPointConfig`), and
  joint stationarity (`isStationaryPointProcess_hawkesClusterPointConfig`).
* Exact Laplace functional (`laplaceFunctional_hawkesClusterPointConfig`) and
  positive-sign exponential-moment Campbell formula
  (`lintegral_erealExp_hawkesFunctionalENN_hawkesClusterPointConfig`) for the
  Hawkes–Oakes cluster superposition.

## Main declarations

* `lintegral_erealExp_lintegral_poissonRandomMeasure`.
* `toMarkedMeasure`, `fromMarkedMeasure`,
  `measurable_toMarkedMeasure`, `measurable_fromMarkedMeasure`,
  `fromMarkedMeasure_toMarkedMeasure`,
  `lintegral_toMarkedMeasure`,
  `identDistrib_of_laplaceFunctional_toMarkedMeasure_eq`,
  `identDistrib_of_laplaceFunctional_bounded_Ioc_eq`.
* `hawkesImmigrantClusterIntensity`,
  `instSigmaFiniteHawkesImmigrantClusterIntensity`,
  `hawkesClusterProcessLaw`,
  `instIsProbabilityMeasureHawkesClusterProcessLaw`,
  `isPoissonRandomMeasure_hawkesClusterProcessLaw`,
  `singleClusterMeasure`, `measurable_singleClusterMeasure`,
  `hawkesClusterSuperpositionMeasure`,
  `measurable_hawkesClusterSuperpositionMeasure`,
  `hawkesClusterPointConfig`,
  `measurable_hawkesClusterPointConfig`.
* `lintegral_hawkesClusterSuperpositionMeasure_lt_top`,
  `ae_isSimpleLocallyFiniteIntegerValued_hawkesClusterSuperpositionMeasure`,
  `ae_toMeasure_hawkesClusterPointConfig`,
  `isStationaryPointProcess_hawkesClusterPointConfig`.
* `laplaceFunctional_hawkesClusterPointConfig`,
  `lintegral_erealExp_hawkesFunctionalENN_hawkesClusterPointConfig`.

## Source correspondence

* `moment_exp_ECP_post_print.tex`:
  * Section 2 cluster superposition (, lines 208–217):
    `hawkesImmigrantClusterIntensity`,
    `hawkesClusterProcessLaw`,
    `singleClusterMeasure`,
    `hawkesClusterSuperpositionMeasure`,
    `hawkesClusterPointConfig`,
    `ae_isSimpleLocallyFiniteIntegerValued_hawkesClusterSuperpositionMeasure`,
    `isStationaryPointProcess_hawkesClusterPointConfig`.
  * Section 3 exponential-moment Campbell reduction (, lines 260–269,
    503–514): `lintegral_erealExp_lintegral_poissonRandomMeasure`,
    `laplaceFunctional_hawkesClusterPointConfig`,
    `lintegral_erealExp_hawkesFunctionalENN_hawkesClusterPointConfig`.
-/

@[expose] public section

noncomputable section

open Bornology Filter Function MeasureTheory Set TauCeti.Probability ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2505_15253

/-! ### 1. Positive-sign Campbell exponential formula for Poisson random measures -/

section PositiveCampbell

private lemma ereal_coe_ennreal_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) :
    ((∑ i ∈ s, f i : ℝ≥0∞) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih => simp [hat, EReal.coe_ennreal_add, ih]

private lemma lintegral_erealExp_mul_natCast_poissonMeasure (r : ℝ≥0) (c : ℝ≥0∞) :
    ∫⁻ k : ℕ, EReal.exp ((c * (k : ℝ≥0∞) : ℝ≥0∞) : EReal) ∂poissonMeasure r =
      EReal.exp (((r : ℝ≥0∞) * (EReal.exp (c : EReal) - 1) : ℝ≥0∞) : EReal) := by
  by_cases hc : c = ⊤
  · subst hc
    by_cases hr : r = 0
    · subst hr; simp [poissonMeasure_zero]
    · have hr_pos : (0 : ℝ≥0∞) < r := ENNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr)
      rw [show EReal.exp (((r : ℝ≥0∞) * (EReal.exp ((⊤ : ℝ≥0∞) : EReal) - 1) : ℝ≥0∞) : EReal) = ⊤
        by simp [ENNReal.mul_top hr_pos.ne']]
      refine top_unique ?_
      have h1 : (poissonMeasure r) {1} ≠ 0 :=
        (poissonMeasure_singleton_ne_zero_iff r 1).mpr (Or.inl hr)
      calc (⊤ : ℝ≥0∞) = ⊤ * (poissonMeasure r) {1} := (ENNReal.top_mul h1).symm
        _ = ∫⁻ k in ({1} : Set ℕ), EReal.exp ((⊤ * (k : ℝ≥0∞) : ℝ≥0∞) : EReal)
              ∂poissonMeasure r := by rw [lintegral_singleton]; simp
        _ ≤ _ := setLIntegral_le_lintegral _ _
  · let a : ℝ := c.toReal
    have ha : 0 ≤ a := ENNReal.toReal_nonneg
    have hpt (k : ℕ) : EReal.exp ((c * (k : ℝ≥0∞) : ℝ≥0∞) : EReal) =
        ENNReal.ofReal ((Real.exp a) ^ k) := by
      rw [← ENNReal.ofReal_toReal hc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul ha,
        EReal.coe_ennreal_ofReal, max_eq_left (mul_nonneg ha (Nat.cast_nonneg k)),
        EReal.exp_coe, ← Real.exp_nat_mul, mul_comm (k : ℝ) a]
    simp_rw [hpt]
    rw [lintegral_ofReal_poissonMeasure (fun k ↦ pow_nonneg (Real.exp_nonneg a) k) r
      (hasSum_pow_poissonMeasure r (Real.exp a))]
    have hexp_c : EReal.exp (c : EReal) = ENNReal.ofReal (Real.exp a) := by
      rw [← ENNReal.ofReal_toReal hc, EReal.coe_ennreal_ofReal, max_eq_left ha, EReal.exp_coe]
    have hmul : (r : ℝ≥0∞) * (EReal.exp (c : EReal) - 1) =
        ENNReal.ofReal ((Real.exp a - 1) * (r : ℝ)) := by
      rw [hexp_c, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ zero_le_one,
        ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg r), mul_comm]
    rw [hmul, EReal.coe_ennreal_ofReal,
      max_eq_left (mul_nonneg (sub_nonneg.mpr (Real.one_le_exp ha)) (NNReal.coe_nonneg r)),
      EReal.exp_coe]

private lemma lintegral_erealExp_lintegral_simple {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] {P : Measure Ω} {Ξ : Ω → Measure X} {Λ : Measure X}
    [IsFiniteMeasure Λ] (hΞ : IsPoissonRandomMeasure P Ξ Λ) (f : SimpleFunc X ℝ≥0∞) :
    ∫⁻ ω, EReal.exp ((∫⁻ x, f x ∂Ξ ω : ℝ≥0∞) : EReal) ∂P =
      EReal.exp ((∫⁻ x, (EReal.exp (f x : EReal) - 1) ∂Λ : ℝ≥0∞) : EReal) := by
  classical
  let e := Fintype.equivFin f.range
  let A (i : f.range) : Set X := f ⁻¹' {i.val}
  have hm (i : f.range) : MeasurableSet (A i) := f.measurableSet_preimage _
  have hi : iIndepFun (fun i : f.range ↦ fun ω ↦ Ξ ω (A i)) P :=
    iIndepFun.of_precomp e.symm.surjective <| hΞ.iIndepFun (fun i ↦ hm (e.symm i))
      (fun _ ↦ measure_lt_top _ _) fun _ _ hij ↦ (Set.disjoint_singleton.mpr
        (fun heq ↦ hij (e.symm.injective (Subtype.ext heq)))).preimage f
  have hprod_lhs (ω : Ω) : EReal.exp ((∫⁻ x, f x ∂Ξ ω : ℝ≥0∞) : EReal) =
      ∏ i : f.range, EReal.exp ((i.val * Ξ ω (A i) : ℝ≥0∞) : EReal) := by
    rw [f.lintegral_eq_lintegral, SimpleFunc.lintegral,
      ← Finset.sum_coe_sort f.range (fun y ↦ y * Ξ ω (f ⁻¹' {y})),
      ereal_coe_ennreal_finset_sum, TauCeti.EReal.exp_sum]
  have htransform (i : f.range) :
      ∫⁻ ω, EReal.exp ((i.val * Ξ ω (A i) : ℝ≥0∞) : EReal) ∂P =
        EReal.exp ((Λ (A i) * (EReal.exp (i.val : EReal) - 1) : ℝ≥0∞) : EReal) := by
    have hcomp : Measurable fun t : ℝ≥0∞ ↦ EReal.exp ((i.val * t : ℝ≥0∞) : EReal) := by fun_prop
    rw [(hΞ.hasLaw (hm i) (measure_lt_top _ _)).lintegral_comp hcomp.aemeasurable,
      lintegral_map hcomp Measurable.of_discrete,
      lintegral_erealExp_mul_natCast_poissonMeasure, ENNReal.coe_toNNReal (measure_ne_top _ _)]
  simp_rw [hprod_lhs]
  have hmeas (i : f.range) :
      Measurable fun ω ↦ EReal.exp ((i.val * Ξ ω (A i) : ℝ≥0∞) : EReal) :=
    (by fun_prop : Measurable fun t : ℝ≥0∞ ↦ EReal.exp ((i.val * t : ℝ≥0∞) : EReal)).comp
      ((Measure.measurable_coe (hm i)).comp hΞ.measurable)
  have hi' : iIndepFun (fun i : f.range ↦ fun ω ↦
      EReal.exp ((i.val * Ξ ω (A i) : ℝ≥0∞) : EReal)) P := by
    simpa only [Function.comp_def] using
      hi.comp (fun i t ↦ EReal.exp ((i.val * t : ℝ≥0∞) : EReal)) (fun _ ↦ by fun_prop)
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hi' hmeas]
  simp_rw [htransform]
  rw [← TauCeti.EReal.exp_sum, ← ereal_coe_ennreal_finset_sum]; congr 2
  have hmap := (f.map (fun t : ℝ≥0∞ ↦ EReal.exp (t : EReal) - 1)).lintegral_eq_lintegral Λ
  simp only [SimpleFunc.map_apply] at hmap
  rw [hmap, SimpleFunc.map_lintegral,
    ← Finset.sum_coe_sort f.range (fun t ↦ (EReal.exp (t : EReal) - 1) * Λ (f ⁻¹' {t}))]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma lintegral_erealExp_lintegral_monotone {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] {P : Measure Ω} {Ξ : Ω → Measure X} {Λ : Measure X}
    (hΞ : Measurable Ξ) {f : ℕ → X → ℝ≥0∞} (hf : ∀ n, Measurable (f n)) (hmono : Monotone f)
    (hformula : ∀ n,
      ∫⁻ ω, EReal.exp ((∫⁻ x, f n x ∂Ξ ω : ℝ≥0∞) : EReal) ∂P =
        EReal.exp ((∫⁻ x, (EReal.exp (f n x : EReal) - 1) ∂Λ : ℝ≥0∞) : EReal)) :
    ∫⁻ ω, EReal.exp ((∫⁻ x, (⨆ n, f n x) ∂Ξ ω : ℝ≥0∞) : EReal) ∂P =
      EReal.exp ((∫⁻ x, (EReal.exp ((⨆ n, f n x : ℝ≥0∞) : EReal) - 1) ∂Λ : ℝ≥0∞) : EReal) := by
  have hcont : Continuous fun r : ℝ≥0∞ ↦ EReal.exp (r : EReal) :=
    ENNReal.continuous_exp.comp continuous_coe_ennreal_ereal
  have hme : Monotone fun r : ℝ≥0∞ ↦ EReal.exp (r : EReal) :=
    fun _ _ hab ↦ EReal.exp_monotone (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hab)
  have hexp_iSup (g : ℕ → ℝ≥0∞) (hg : Monotone g) :
      EReal.exp ((⨆ n, g n : ℝ≥0∞) : EReal) = ⨆ n, EReal.exp ((g n : ℝ≥0∞) : EReal) :=
    (iSup_eq_of_tendsto (fun _ _ h ↦ hme (hg h))
      (hcont.continuousAt.tendsto.comp (tendsto_atTop_iSup hg))).symm
  have hlhs_eq : (fun ω ↦ EReal.exp ((∫⁻ x, (⨆ n, f n x) ∂Ξ ω : ℝ≥0∞) : EReal)) =
      fun ω ↦ ⨆ n, EReal.exp ((∫⁻ x, f n x ∂Ξ ω : ℝ≥0∞) : EReal) := by
    ext ω; rw [lintegral_iSup hf hmono]; exact hexp_iSup _ fun _ _ h ↦ lintegral_mono (hmono h)
  have hm_l (n : ℕ) : Measurable fun ω ↦ EReal.exp ((∫⁻ x, f n x ∂Ξ ω : ℝ≥0∞) : EReal) :=
    hcont.measurable.comp ((Measure.measurable_lintegral (hf n)).comp hΞ)
  have hm_r (n : ℕ) : Measurable fun x ↦ EReal.exp (f n x : EReal) - 1 :=
    (hcont.measurable.comp (hf n)).sub measurable_const
  rw [hlhs_eq, lintegral_iSup hm_l (fun _ _ h _ ↦ hme (lintegral_mono (hmono h)))]
  simp_rw [hformula]
  rw [← hexp_iSup _ fun _ _ h ↦ lintegral_mono fun x ↦ tsub_le_tsub_right (hme (hmono h x)) 1]
  congr 2
  rw [← lintegral_iSup hm_r (fun _ _ h x ↦ tsub_le_tsub_right (hme (hmono h x)) 1)]
  exact lintegral_congr fun x ↦ iSup_eq_of_tendsto
    (fun _ _ h ↦ tsub_le_tsub_right (hme (hmono h x)) 1)
    ((ENNReal.continuous_sub_right (1 : ℝ≥0∞)).continuousAt.tendsto.comp
      (hcont.continuousAt.tendsto.comp (tendsto_atTop_iSup fun _ _ h ↦ hmono h x)))

/-- **Positive-sign Campbell exponential formula** for an arbitrary `σ`-finite Poisson random
measure `Ξ` with intensity `Λ`: for every measurable `F : X → ℝ≥0∞`,
`∫⁻ ω, EReal.exp (∫⁻ x, F x ∂Ξ ω) ∂P = EReal.exp (∫⁻ x, (EReal.exp (F x) - 1) ∂Λ)`. -/
theorem lintegral_erealExp_lintegral_poissonRandomMeasure {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] {P : Measure Ω} {Ξ : Ω → Measure X} {Λ : Measure X} [SigmaFinite Λ]
    (hΞ : IsPoissonRandomMeasure P Ξ Λ) {F : X → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, EReal.exp ((∫⁻ x, F x ∂Ξ ω : ℝ≥0∞) : EReal) ∂P =
      EReal.exp ((∫⁻ x, (EReal.exp (F x : EReal) - 1) ∂Λ : ℝ≥0∞) : EReal) := by
  let g (n : ℕ) : X → ℝ≥0∞ := (spanningSets Λ n).indicator F
  have hsup : (fun x ↦ ⨆ n, g n x) = F := by
    ext x
    obtain ⟨n₀, hn₀⟩ := Set.mem_iUnion.mp (by rw [iUnion_spanningSets Λ]; exact Set.mem_univ x)
    exact le_antisymm (iSup_le fun _ ↦ Set.indicator_le_self _ _ x)
      ((Set.indicator_of_mem hn₀ F).symm.trans_le (le_iSup (fun n ↦ g n x) n₀))
  rw [← hsup]
  refine lintegral_erealExp_lintegral_monotone hΞ.measurable
    (fun n ↦ hF.indicator (measurableSet_spanningSets Λ n))
    (fun _ _ hmn x ↦ Set.indicator_le_indicator_of_subset (monotone_spanningSets Λ hmn)
      (fun _ ↦ bot_le) x) fun n ↦ ?_
  have hSn : MeasurableSet (spanningSets Λ n) := measurableSet_spanningSets Λ n
  have _ : IsFiniteMeasure (Λ.restrict (spanningSets Λ n)) :=
    isFiniteMeasure_restrict.mpr (measure_spanningSets_lt_top Λ n).ne
  have hfin : ∫⁻ ω, EReal.exp ((∫⁻ x, F x ∂(Ξ ω).restrict (spanningSets Λ n) : ℝ≥0∞) : EReal) ∂P =
      EReal.exp ((∫⁻ x, (EReal.exp (F x : EReal) - 1) ∂Λ.restrict (spanningSets Λ n) : ℝ≥0∞) :
        EReal) := by
    simpa only [SimpleFunc.iSup_eapprox_apply hF] using
      lintegral_erealExp_lintegral_monotone (hΞ.restrict hSn).measurable
        (fun k ↦ (SimpleFunc.eapprox F k).measurable) (SimpleFunc.monotone_eapprox F)
        (fun k ↦ lintegral_erealExp_lintegral_simple (hΞ.restrict hSn) (SimpleFunc.eapprox F k))
  rw [lintegral_congr fun _ ↦ by rw [lintegral_indicator hSn], hfin]; congr 2
  rw [← lintegral_indicator hSn]
  exact lintegral_congr fun x ↦ by by_cases hx : x ∈ spanningSets Λ n <;> simp [g, hx]

end PositiveCampbell

/-! ### 2. Marked configuration-to-measure bridge and Laplace determination -/

section MarkedMeasureBridge

/-- Sum of mark-tagged counting measures on `M × ℝ` associated to `f : M → PointConfig ℝ`. -/
def toMarkedMeasure {M : Type*} [MeasurableSpace M] (f : M → PointConfig ℝ) :
    Measure (M × ℝ) :=
  Measure.sum fun m : M ↦ (f m).toMeasure.map (Prod.mk m)

theorem toMarkedMeasure_def {M : Type*} [MeasurableSpace M] (f : M → PointConfig ℝ) :
    toMarkedMeasure f = Measure.sum fun m : M ↦ (f m).toMeasure.map (Prod.mk m) := rfl

/-- Retraction from a measure `ν : Measure (M × ℝ)` to a mark-indexed family of point
configurations on `ℝ`. -/
def fromMarkedMeasure {M : Type*} [MeasurableSpace M] (ν : Measure (M × ℝ)) (m : M) :
    PointConfig ℝ :=
  PointConfig.ofMeasure ((ν.restrict ({m} ×ˢ Set.univ)).map Prod.snd)

theorem fromMarkedMeasure_def {M : Type*} [MeasurableSpace M] (ν : Measure (M × ℝ)) (m : M) :
    fromMarkedMeasure ν m = PointConfig.ofMeasure ((ν.restrict ({m} ×ˢ Set.univ)).map Prod.snd) :=
  rfl

/-- `toMarkedMeasure` is measurable from `M → PointConfig ℝ` into `Measure (M × ℝ)`. -/
@[fun_prop]
theorem measurable_toMarkedMeasure {M : Type*} [Countable M] [MeasurableSpace M] :
    Measurable (toMarkedMeasure (M := M)) :=
  Measure.measurable_sum.comp (measurable_pi_iff.mpr fun m ↦
    (Measure.measurable_map _ measurable_prodMk_left).comp
      (PointConfig.measurable_toMeasure.comp (measurable_pi_apply m)))

/-- `fromMarkedMeasure` is measurable from `Measure (M × ℝ)` into `M → PointConfig ℝ`. -/
@[fun_prop]
theorem measurable_fromMarkedMeasure {M : Type*} [MeasurableSpace M] [MeasurableSingletonClass M] :
    Measurable (fromMarkedMeasure (M := M)) := by
  refine measurable_pi_iff.mpr fun m ↦ ?_
  have hres : Measurable fun ν : Measure (M × ℝ) ↦ ν.restrict ({m} ×ˢ Set.univ) :=
    Measure.measurable_measure.mpr fun s hs ↦ by
      simpa only [Measure.restrict_apply hs] using
        Measure.measurable_coe (hs.inter ((measurableSet_singleton m).prod MeasurableSet.univ))
  exact PointConfig.measurable_ofMeasure.comp
    ((Measure.measurable_map Prod.snd measurable_snd).comp hres)

/-- `fromMarkedMeasure` is a left inverse to `toMarkedMeasure`. -/
@[simp, grind =]
theorem fromMarkedMeasure_toMarkedMeasure {M : Type*} [MeasurableSpace M]
    [MeasurableSingletonClass M] (f : M → PointConfig ℝ) :
    fromMarkedMeasure (toMarkedMeasure f) = f := by
  ext m x
  have hmeas_eq : ((toMarkedMeasure f).restrict ({m} ×ˢ Set.univ)).map Prod.snd =
      (f m).toMeasure := by
    ext A hA
    have hAm : MeasurableSet (Prod.snd ⁻¹' A ∩ ({m} ×ˢ Set.univ)) :=
      (measurable_snd hA).inter ((measurableSet_singleton m).prod MeasurableSet.univ)
    rw [Measure.map_apply measurable_snd hA, Measure.restrict_apply (measurable_snd hA),
      toMarkedMeasure_def, Measure.sum_apply _ hAm, tsum_eq_single m]
    · rw [Measure.map_apply measurable_prodMk_left hAm]
      congr 1; ext t; simp
    · intro m' hm'
      rw [Measure.map_apply measurable_prodMk_left hAm,
        show Prod.mk m' ⁻¹' (Prod.snd ⁻¹' A ∩ ({m} ×ˢ Set.univ)) = ∅ by ext t; simp [hm'],
        measure_empty]
  rw [fromMarkedMeasure_def, hmeas_eq, PointConfig.ofMeasure_toMeasure]

/-- Lebesgue integration against `toMarkedMeasure f` splits as a finite sum over marks `m : M`. -/
theorem lintegral_toMarkedMeasure {M : Type*} [Fintype M] [MeasurableSpace M]
    (f : M → PointConfig ℝ) {φ : M × ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ p, φ p ∂toMarkedMeasure f = ∑ m : M, ∫⁻ t, φ (m, t) ∂(f m).toMeasure := by
  rw [toMarkedMeasure_def, lintegral_sum_measure, tsum_fintype]
  exact Finset.sum_congr rfl fun m _ ↦ lintegral_map hφ measurable_prodMk_left

/-- Equality of Laplace functionals of `toMarkedMeasure ∘ N` and `toMarkedMeasure ∘ N'` on all
measurable `φ : M × ℝ → ℝ≥0∞` implies `IdentDistrib N N' P Q`. -/
theorem identDistrib_of_laplaceFunctional_toMarkedMeasure_eq {Ω Ω' M : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [Countable M] [MeasurableSpace M]
    [MeasurableSingletonClass M] {P : Measure Ω} {Q : Measure Ω'}
    [IsProbabilityMeasure P]
    {N : Ω → M → PointConfig ℝ} {N' : Ω' → M → PointConfig ℝ}
    (hN : Measurable N) (hN' : Measurable N')
    (hlap : ∀ φ : M × ℝ → ℝ≥0∞, Measurable φ →
      P.laplaceFunctional (toMarkedMeasure ∘ N) φ =
        Q.laplaceFunctional (toMarkedMeasure ∘ N') φ) :
    IdentDistrib N N' P Q := by
  have hmap : P.map (toMarkedMeasure ∘ N) = Q.map (toMarkedMeasure ∘ N') :=
    Measure.map_eq_of_laplaceFunctional_eq (measurable_toMarkedMeasure.comp hN).aemeasurable
      (measurable_toMarkedMeasure.comp hN').aemeasurable hlap
  refine ⟨hN.aemeasurable, hN'.aemeasurable, ?_⟩
  have h1 : fromMarkedMeasure ∘ (toMarkedMeasure ∘ N) = N := funext fun _ ↦
    fromMarkedMeasure_toMarkedMeasure _
  have h2 : fromMarkedMeasure ∘ (toMarkedMeasure ∘ N') = N' := funext fun _ ↦
    fromMarkedMeasure_toMarkedMeasure _
  rw [← h1, ← h2,
    ← Measure.map_map measurable_fromMarkedMeasure (measurable_toMarkedMeasure.comp hN),
    ← Measure.map_map measurable_fromMarkedMeasure (measurable_toMarkedMeasure.comp hN'), hmap]

/-- Equality of Laplace functionals of `toMarkedMeasure ∘ N` and `toMarkedMeasure ∘ N'` on all
bounded nonnegative measurable test functions supported on bounded half-open intervals `(a, b]`
already implies `IdentDistrib N N' P Q`. -/
theorem identDistrib_of_laplaceFunctional_bounded_Ioc_eq {Ω Ω' M : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [Countable M] [MeasurableSpace M]
    [DiscreteMeasurableSpace M] {P : Measure Ω} {Q : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {N : Ω → M → PointConfig ℝ} {N' : Ω' → M → PointConfig ℝ}
    (hN : Measurable N) (hN' : Measurable N')
    (hlap : ∀ (a b C : ℝ), a < b → 0 ≤ C →
      ∀ φ : M → ℝ → ℝ, (∀ m, Measurable (φ m)) →
        (∀ m t, 0 ≤ φ m t) → (∀ m t, φ m t ≤ C) →
        (∀ m t, t ∉ Set.Ioc a b → φ m t = 0) →
        P.laplaceFunctional (toMarkedMeasure ∘ N) (fun p ↦ ENNReal.ofReal (φ p.1 p.2)) =
          Q.laplaceFunctional (toMarkedMeasure ∘ N') (fun p ↦ ENNReal.ofReal (φ p.1 p.2))) :
    IdentDistrib N N' P Q := by
  refine identDistrib_of_laplaceFunctional_toMarkedMeasure_eq hN hN' fun ψ hψ ↦ ?_
  let ψn (n : ℕ) (p : M × ℝ) : ℝ≥0∞ :=
    if p.2 ∈ Set.Ioc (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ) then
      min (ψ p) ((n + 1 : ℕ) : ℝ≥0∞) else 0
  have hm (n : ℕ) : Measurable (ψn n) :=
    Measurable.ite (measurableSet_Ioc.preimage measurable_snd)
      (hψ.min measurable_const) measurable_const
  have hmono : Monotone ψn := fun i j hij p ↦ by
    have hr : ((i + 1 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hij 1
    have he : ((i + 1 : ℕ) : ℝ≥0∞) ≤ ((j + 1 : ℕ) : ℝ≥0∞) := by
      exact_mod_cast Nat.add_le_add_right hij 1
    dsimp only [ψn]; split_ifs with hi hj hj
    · exact min_le_min le_rfl he
    · exact False.elim (hj ⟨by linarith [hi.1], by linarith [hi.2]⟩)
    · exact bot_le
    · exact le_rfl
  have hsup : (fun p ↦ ⨆ n, ψn n p) = ψ := by
    ext p
    refine le_antisymm (iSup_le fun n ↦ by
      dsimp only [ψn]; split_ifs; exacts [min_le_left _ _, bot_le]) ?_
    obtain ⟨k₁, hk₁⟩ := exists_nat_gt |p.2|
    have hmem (k : ℕ) : p.2 ∈ Set.Ioc (-((max k₁ k + 1 : ℕ) : ℝ)) ((max k₁ k + 1 : ℕ) : ℝ) := by
      have h1 : |p.2| < ((max k₁ k + 1 : ℕ) : ℝ) := by
        have : (k₁ : ℝ) ≤ (max k₁ k : ℝ) := by exact_mod_cast le_max_left k₁ k
        push_cast; linarith
      exact ⟨by linarith [(abs_lt.mp h1).1], (abs_lt.mp h1).2.le⟩
    by_cases htop : ψ p = ⊤
    · rw [htop, ← ENNReal.iSup_natCast]
      refine iSup_le fun k ↦ (show (k : ℝ≥0∞) ≤ ((max k₁ k + 1 : ℕ) : ℝ≥0∞) by
        exact_mod_cast (le_max_right k₁ k).trans (Nat.le_succ _)).trans
        (le_trans ?_ (le_iSup (fun m ↦ ψn m p) (max k₁ k)))
      dsimp only [ψn]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (hmem k) h, htop, min_eq_right le_top]
    · obtain ⟨k₂, hk₂⟩ := exists_nat_ge (ψ p).toReal
      refine le_trans ?_ (le_iSup (fun m ↦ ψn m p) (max k₁ k₂))
      dsimp only [ψn]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (hmem k₂) h, min_eq_left ?_]
      rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (hk₂.trans (by
        exact_mod_cast (le_max_right k₁ k₂).trans (Nat.le_succ _)))
  have heq (n : ℕ) :
      P.laplaceFunctional (toMarkedMeasure ∘ N) (ψn n) =
        Q.laplaceFunctional (toMarkedMeasure ∘ N') (ψn n) := by
    let φ (m : M) (t : ℝ) : ℝ := (ψn n (m, t)).toReal
    have hφ : (fun p : M × ℝ ↦ ENNReal.ofReal (φ p.1 p.2)) = ψn n := funext fun p ↦
      ENNReal.ofReal_toReal (by
        dsimp only [ψn]; split_ifs
        · exact ((min_le_right _ _).trans_lt (ENNReal.natCast_lt_top (n + 1))).ne
        · exact ENNReal.zero_ne_top)
    rw [← hφ]
    have hab : -((n + 1 : ℕ) : ℝ) < ((n + 1 : ℕ) : ℝ) := by
      have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      linarith
    refine hlap (-((n + 1 : ℕ) : ℝ)) ((n + 1 : ℕ) : ℝ) ((n + 1 : ℕ) : ℝ) hab (by positivity) φ
      (fun m ↦ ENNReal.measurable_toReal.comp ((hm n).comp measurable_prodMk_left))
      (fun _ _ ↦ ENNReal.toReal_nonneg) (fun m t ↦ ?_) (fun m t ht ↦ ?_)
    · dsimp only [φ, ψn]; split_ifs
      · rw [← ENNReal.toReal_natCast (n + 1)]
        exact ENNReal.toReal_mono (ENNReal.natCast_ne_top (n + 1)) (min_le_right _ _)
      · simp only [ENNReal.toReal_zero]; positivity
    · dsimp only [φ, ψn]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht, ENNReal.toReal_zero]
  have htP := Measure.tendsto_laplaceFunctional_iSup (P := P)
    (measurable_toMarkedMeasure.comp hN) hm hmono
  have htQ := Measure.tendsto_laplaceFunctional_iSup (P := Q)
    (measurable_toMarkedMeasure.comp hN') hm hmono
  rw [hsup] at htP htQ; simp_rw [heq] at htP; exact tendsto_nhds_unique htP htQ

end MarkedMeasureBridge

/-! ### 3. Hawkes–Oakes immigrant-cluster Poisson model and superposition -/

section HawkesClusterModel

/-- Immigrant-cluster intensity measure on `(M × ℝ) × ClusterSample M` pairing the mark-rate
counting measure and Lebesgue measure on `M × ℝ` with `poissonClusterMeasure h`. -/
def hawkesImmigrantClusterIntensity {M : Type*} [Fintype M] [MeasurableSpace M]
    (μ : M → ℝ≥0) (h : M → M → ℝ≥0 → ℝ≥0) :
    Measure ((M × ℝ) × ClusterSample M) :=
  ((Measure.count.withDensity fun m ↦ (μ m : ℝ≥0∞)).prod (volume : Measure ℝ)).prod
    (poissonClusterMeasure h)

theorem hawkesImmigrantClusterIntensity_def {M : Type*} [Fintype M] [MeasurableSpace M]
    (μ : M → ℝ≥0) (h : M → M → ℝ≥0 → ℝ≥0) :
    hawkesImmigrantClusterIntensity μ h =
      ((Measure.count.withDensity fun m ↦ (μ m : ℝ≥0∞)).prod (volume : Measure ℝ)).prod
        (poissonClusterMeasure h) := rfl

private lemma isFiniteMeasure_count_withDensity_rates {M : Type*} [Finite M] [MeasurableSpace M]
    [MeasurableSingletonClass M] (μ : M → ℝ≥0) :
    IsFiniteMeasure (Measure.count.withDensity fun m : M ↦ (μ m : ℝ≥0∞)) := by
  have _ := Fintype.ofFinite M
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count, tsum_fintype]
  exact ENNReal.sum_lt_top.mpr fun m _ ↦ ENNReal.coe_lt_top

/-- `hawkesImmigrantClusterIntensity μ h` is `σ`-finite. -/
instance instSigmaFiniteHawkesImmigrantClusterIntensity {M : Type*} [Fintype M]
    [MeasurableSpace M] [MeasurableSingletonClass M] (μ : M → ℝ≥0) (h : M → M → ℝ≥0 → ℝ≥0) :
    SigmaFinite (hawkesImmigrantClusterIntensity μ h) := by
  have _ := isFiniteMeasure_count_withDensity_rates μ
  rw [hawkesImmigrantClusterIntensity_def]; infer_instance

/-- Canonical Hawkes–Oakes Poisson random-measure law on `Measure ((M × ℝ) × ClusterSample M)`. -/
def hawkesClusterProcessLaw {M : Type*} [Fintype M] [MeasurableSpace M]
    [MeasurableSingletonClass M] (μ : M → ℝ≥0) (h : M → M → ℝ≥0 → ℝ≥0) :
    Measure (Measure ((M × ℝ) × ClusterSample M)) :=
  (hawkesImmigrantClusterIntensity μ h).poissonLaw

theorem hawkesClusterProcessLaw_def {M : Type*} [Fintype M] [MeasurableSpace M]
    [MeasurableSingletonClass M] (μ : M → ℝ≥0) (h : M → M → ℝ≥0 → ℝ≥0) :
    hawkesClusterProcessLaw μ h = (hawkesImmigrantClusterIntensity μ h).poissonLaw := rfl

/-- `hawkesClusterProcessLaw μ h` is a probability measure. -/
instance instIsProbabilityMeasureHawkesClusterProcessLaw {M : Type*} [Fintype M]
    [MeasurableSpace M] [MeasurableSingletonClass M] (μ : M → ℝ≥0) (h : M → M → ℝ≥0 → ℝ≥0) :
    IsProbabilityMeasure (hawkesClusterProcessLaw μ h) := by
  rw [hawkesClusterProcessLaw_def]; infer_instance

/-- Under `hawkesClusterProcessLaw μ h`, the identity coordinate map is a Poisson random measure
with intensity `hawkesImmigrantClusterIntensity μ h`. -/
theorem isPoissonRandomMeasure_hawkesClusterProcessLaw {M : Type*} [Fintype M]
    [MeasurableSpace M] [MeasurableSingletonClass M] (μ : M → ℝ≥0) (h : M → M → ℝ≥0 → ℝ≥0) :
    IsPoissonRandomMeasure (hawkesClusterProcessLaw μ h) id
      (hawkesImmigrantClusterIntensity μ h) := by
  rw [hawkesClusterProcessLaw_def]
  exact isPoissonRandomMeasure_poissonLaw (hawkesImmigrantClusterIntensity μ h)

private lemma lintegral_hawkesImmigrantClusterIntensity {M : Type*} [Fintype M]
    [MeasurableSpace M] [MeasurableSingletonClass M] (μ : M → ℝ≥0) (h : M → M → ℝ≥0 → ℝ≥0)
    {g : ((M × ℝ) × ClusterSample M) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p, g p ∂hawkesImmigrantClusterIntensity μ h =
      ∑ m : M, (μ m : ℝ≥0∞) * ∫⁻ x : ℝ, ∫⁻ γ, g ((m, x), γ) ∂poissonClusterMeasure h ∂volume := by
  have _ := isFiniteMeasure_count_withDensity_rates μ
  rw [hawkesImmigrantClusterIntensity_def, lintegral_prod _ hg.aemeasurable]
  have hm_inner : Measurable fun q : M × ℝ ↦ ∫⁻ γ, g (q, γ) ∂poissonClusterMeasure h :=
    hg.lintegral_prod_right'
  rw [lintegral_prod _ hm_inner.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _
      (Measurable.of_discrete (f := fun m : M ↦ (μ m : ℝ≥0∞)))
      hm_inner.lintegral_prod_right',
    lintegral_count, tsum_fintype]
  rfl

/-- Counting measure of type-`m` birth dates generated by a single immigrant of type `m₀` at time
`x` with canonical cluster sample `γ`. -/
def singleClusterMeasure {M : Type*} [Fintype M] (m₀ : M) (x : ℝ) (γ : ClusterSample M)
    (m : M) : Measure ℝ := by
  classical
  exact Measure.sum fun u : List ℕ ↦
    if u ∈ clusterTree m₀ γ ∧ clusterType m₀ γ u = m then
      Measure.dirac (clusterBirthDate m₀ x γ u)
    else 0

theorem singleClusterMeasure_def {M : Type*} [Fintype M] (m₀ : M) (x : ℝ) (γ : ClusterSample M)
    (m : M) :
    singleClusterMeasure m₀ x γ m = by
      classical
      exact Measure.sum fun u : List ℕ ↦
        if u ∈ clusterTree m₀ γ ∧ clusterType m₀ γ u = m then
          Measure.dirac (clusterBirthDate m₀ x γ u)
        else 0 := rfl

private lemma singleClusterMeasure_apply {M : Type*} [Fintype M] (m₀ : M) (x : ℝ)
    (γ : ClusterSample M) (m : M) {B : Set ℝ} (hB : MeasurableSet B) :
    singleClusterMeasure m₀ x γ m B =
      ∑' u : List ℕ, {u' : List ℕ | u' ∈ clusterTree m₀ γ ∧ clusterType m₀ γ u' = m ∧
        clusterBirthDate m₀ x γ u' ∈ B}.indicator (fun _ ↦ (1 : ℝ≥0∞)) u := by
  classical
  rw [singleClusterMeasure_def, Measure.sum_apply _ hB]
  refine tsum_congr fun u ↦ ?_
  by_cases h1 : u ∈ clusterTree m₀ γ ∧ clusterType m₀ γ u = m
  · simp [h1, Measure.dirac_apply' _ hB, Set.indicator_apply]
  · simp [h1]

private lemma lintegral_singleClusterMeasure {M : Type*} [Fintype M] (m₀ : M) (x : ℝ)
    (γ : ClusterSample M) (m : M) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ t, g t ∂singleClusterMeasure m₀ x γ m =
      ∑' u : List ℕ, {u' : List ℕ | u' ∈ clusterTree m₀ γ ∧ clusterType m₀ γ u' = m}.indicator
        (fun u' ↦ g (clusterBirthDate m₀ x γ u')) u := by
  classical
  rw [singleClusterMeasure_def, lintegral_sum_measure]
  refine tsum_congr fun u ↦ ?_
  by_cases h1 : u ∈ clusterTree m₀ γ ∧ clusterType m₀ γ u = m <;>
    simp [h1, lintegral_dirac' _ hg]

private lemma sum_lintegral_singleClusterMeasure {M : Type*} [Fintype M] (m₀ : M) (x : ℝ)
    (γ : ClusterSample M) {φ : M → ℝ → ℝ≥0∞} (hφ : ∀ m, Measurable (φ m)) :
    ∑ m : M, ∫⁻ t, φ m t ∂singleClusterMeasure m₀ x γ m =
      ∑' u : List ℕ, {γ' : ClusterSample M | u ∈ clusterTree m₀ γ'}.indicator
        (fun γ' ↦ φ (clusterType m₀ γ' u) (clusterBirthDate m₀ x γ' u)) γ := by
  classical
  simp_rw [fun m ↦ lintegral_singleClusterMeasure m₀ x γ m (hφ m)]
  rw [← Summable.tsum_finsetSum (fun _ _ ↦ CompleteLattice.summable)]
  refine tsum_congr fun u ↦ ?_
  by_cases hu : u ∈ clusterTree m₀ γ <;> simp [hu, Set.indicator_apply]

/-- Joint measurability of `p ↦ singleClusterMeasure p.1.1 p.1.2 p.2 m` in
`p : (M × ℝ) × ClusterSample M`. -/
@[fun_prop]
theorem measurable_singleClusterMeasure {M : Type*} [Fintype M] [MeasurableSpace M]
    [MeasurableSingletonClass M] (m : M) :
    Measurable fun p : (M × ℝ) × ClusterSample M ↦ singleClusterMeasure p.1.1 p.1.2 p.2 m := by
  classical
  refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
  let E (u : List ℕ) (m₀ : M) : Set ((M × ℝ) × ClusterSample M) :=
    ((({m₀} : Set M) ×ˢ (Set.univ : Set ℝ)) ×ˢ
      {γ : ClusterSample M | u ∈ clusterTree m₀ γ ∧ clusterType m₀ γ u = m}) ∩
    (fun q : (M × ℝ) × ClusterSample M ↦
      ({γ : ClusterSample M | u ∈ clusterTree m₀ γ}.indicator
        (fun γ ↦ clusterBirthDate m₀ 0 γ u) q.2) + q.1.2) ⁻¹' B
  have heq : (fun p : (M × ℝ) × ClusterSample M ↦ singleClusterMeasure p.1.1 p.1.2 p.2 m B) =
      fun p ↦ ∑' u : List ℕ, ∑ m₀ : M, (E u m₀).indicator (fun _ ↦ (1 : ℝ≥0∞)) p := by
    ext ⟨⟨m₀, x⟩, γ⟩
    rw [singleClusterMeasure_apply m₀ x γ m hB]
    refine tsum_congr fun u ↦ ?_
    rw [Finset.sum_eq_single m₀]
    · by_cases h1 : u ∈ clusterTree m₀ γ ∧ clusterType m₀ γ u = m
      · have hmem : ((m₀, x), γ) ∈ E u m₀ ↔ clusterBirthDate m₀ x γ u ∈ B := by
          simp [E, h1, ← clusterBirthDate_eq_add]
        simp [h1, Set.indicator_apply, hmem]
      · have hnmem : ((m₀, x), γ) ∉ E u m₀ := fun h ↦ h1 h.1.2
        have h1' : u ∉ {u' | u' ∈ clusterTree m₀ γ ∧ clusterType m₀ γ u' = m ∧
            clusterBirthDate m₀ x γ u' ∈ B} := fun h ↦ h1 ⟨h.1, h.2.1⟩
        rw [Set.indicator_of_notMem h1', Set.indicator_of_notMem hnmem]
    · intro m' _ hm'
      exact Set.indicator_of_notMem (show ((m₀, x), γ) ∉ E u m' from
        fun h ↦ hm' (Set.mem_singleton_iff.mp h.1.1.1).symm) _
    · intro h; exact False.elim (h (Finset.mem_univ m₀))
  rw [heq]
  exact Measurable.tsum fun u ↦ Finset.measurable_sum Finset.univ fun m₀ _ ↦
    measurable_const.indicator
      ((((measurableSet_singleton m₀).prod MeasurableSet.univ).prod
        (measurableSet_clusterTree_type m₀ u m)).inter
        ((((measurable_indicator_clusterBirthDate m₀ 0 u).comp measurable_snd).add
          (measurable_snd.comp measurable_fst)) hB))

/-- Superposition counting measure of all type-`m` events generated by an immigrant-cluster
configuration `Ξ : Measure ((M × ℝ) × ClusterSample M)`. -/
def hawkesClusterSuperpositionMeasure {M : Type*} [Fintype M] [MeasurableSpace M]
    (Ξ : Measure ((M × ℝ) × ClusterSample M)) (m : M) : Measure ℝ :=
  Ξ.bind fun p ↦ singleClusterMeasure p.1.1 p.1.2 p.2 m

theorem hawkesClusterSuperpositionMeasure_def {M : Type*} [Fintype M] [MeasurableSpace M]
    (Ξ : Measure ((M × ℝ) × ClusterSample M)) (m : M) :
    hawkesClusterSuperpositionMeasure Ξ m =
      Ξ.bind fun p ↦ singleClusterMeasure p.1.1 p.1.2 p.2 m := rfl

/-- Measurability of `Ξ ↦ hawkesClusterSuperpositionMeasure Ξ m`. -/
@[fun_prop]
theorem measurable_hawkesClusterSuperpositionMeasure {M : Type*} [Fintype M] [MeasurableSpace M]
    [MeasurableSingletonClass M] (m : M) :
    Measurable fun Ξ : Measure ((M × ℝ) × ClusterSample M) ↦
      hawkesClusterSuperpositionMeasure Ξ m :=
  Measure.measurable_bind' (measurable_singleClusterMeasure m)

/-- Point-configuration projection of the Hawkes–Oakes cluster superposition measure for mark
`m : M`. -/
def hawkesClusterPointConfig {M : Type*} [Fintype M] [MeasurableSpace M]
    (Ξ : Measure ((M × ℝ) × ClusterSample M)) (m : M) : PointConfig ℝ :=
  PointConfig.ofMeasure (hawkesClusterSuperpositionMeasure Ξ m)

theorem hawkesClusterPointConfig_def {M : Type*} [Fintype M] [MeasurableSpace M]
    (Ξ : Measure ((M × ℝ) × ClusterSample M)) (m : M) :
    hawkesClusterPointConfig Ξ m =
      PointConfig.ofMeasure (hawkesClusterSuperpositionMeasure Ξ m) := rfl

/-- Measurability of `Ξ ↦ hawkesClusterPointConfig Ξ` as a map into `M → PointConfig ℝ`. -/
@[fun_prop]
theorem measurable_hawkesClusterPointConfig {M : Type*} [Fintype M] [MeasurableSpace M]
    [MeasurableSingletonClass M] :
    Measurable (hawkesClusterPointConfig (M := M)) :=
  measurable_pi_iff.mpr fun m ↦
    PointConfig.measurable_ofMeasure.comp (measurable_hawkesClusterSuperpositionMeasure m)

end HawkesClusterModel

/-! ### 4. Finiteness, simplicity, disjointness, and stationarity under Assumption 1 -/

section SimplicityAndStationarity

private lemma lintegral_tsum_clusterTree_lt_top {M : Type*} [Fintype M] {h : M → M → ℝ≥0 → ℝ≥0}
    (hA1 : SatisfiesAssumptionOne h) (m₀ : M) :
    ∫⁻ γ, (∑' u : List ℕ, {γ' : ClusterSample M | u ∈ clusterTree m₀ γ'}.indicator
        (fun _ ↦ (1 : ℝ≥0∞)) γ) ∂poissonClusterMeasure h < ⊤ := by
  obtain ⟨r, K, _, hr0, hr1, _, hGe⟩ := hA1.exists_hawkesMatrixInGe
  have hGW := isPoissonGWTree_clusterTree h m₀
  have hxi_pos : 0 < hawkesXi r K := hawkesXi_pos hr0 hr1 hGe.inGelfandClass.K_nonneg
  have hint := (integrable_exp_mul_ncard_of_isPoissonGWTree hGW hr0 hr1 hGe.inGelfandClass
    (t := hawkesXi r K) le_rfl).const_mul (hawkesXi r K)⁻¹
  refine (lintegral_mono_ae ?_).trans_lt hint.2
  filter_upwards [ae_finite_of_isPoissonGWTree hGW hr0 hr1 hGe.inGelfandClass] with γ hfin
  rw [Real.eNorm_eq_ofReal (mul_nonneg (inv_nonneg.mpr hxi_pos.le) (Real.exp_pos _).le)]
  have htsum : (∑' u : List ℕ, {γ' : ClusterSample M | u ∈ clusterTree m₀ γ'}.indicator
      (fun _ ↦ (1 : ℝ≥0∞)) γ) = ((clusterTree m₀ γ).ncard : ℝ≥0∞) := by
    rw [tsum_eq_sum (s := hfin.toFinset)]
    · rw [Finset.sum_congr rfl fun u hu ↦ Set.indicator_of_mem
        (show γ ∈ {γ' | u ∈ clusterTree m₀ γ'} from hfin.mem_toFinset.mp hu) _]
      simp [Set.ncard_eq_toFinset_card _ hfin]
    · exact fun u hu ↦ Set.indicator_of_notMem
        (show γ ∉ {γ' | u ∈ clusterTree m₀ γ'} from fun h ↦ hu (hfin.mem_toFinset.mpr h)) _
  rw [htsum, ← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  have hlin : hawkesXi r K * ((clusterTree m₀ γ).ncard : ℝ) ≤
      Real.exp (hawkesXi r K * ((clusterTree m₀ γ).ncard : ℝ)) := by
    linarith [Real.add_one_le_exp (hawkesXi r K * ((clusterTree m₀ γ).ncard : ℝ))]
  have hmul := mul_le_mul_of_nonneg_left hlin (inv_nonneg.mpr hxi_pos.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hxi_pos.ne', one_mul] at hmul

/-- Under `SatisfiesAssumptionOne h`, the expected number of mark-`m` events in any bounded
measurable set `B ⊆ ℝ` is finite. -/
theorem lintegral_hawkesClusterSuperpositionMeasure_lt_top {M : Type*} [Fintype M]
    [MeasurableSpace M] [MeasurableSingletonClass M] (μ : M → ℝ≥0) {h : M → M → ℝ≥0 → ℝ≥0}
    (hA1 : SatisfiesAssumptionOne h) (m : M) {B : Set ℝ} (hB_bdd : IsBounded B)
    (hB_meas : MeasurableSet B) :
    ∫⁻ Ξ, hawkesClusterSuperpositionMeasure Ξ m B ∂hawkesClusterProcessLaw μ h < ⊤ := by
  have hmeas_eval : Measurable fun p : (M × ℝ) × ClusterSample M ↦
      singleClusterMeasure p.1.1 p.1.2 p.2 m B :=
    (Measure.measurable_coe hB_meas).comp (measurable_singleClusterMeasure m)
  have hbind : (∫⁻ Ξ, hawkesClusterSuperpositionMeasure Ξ m B ∂hawkesClusterProcessLaw μ h) =
      ∫⁻ p, singleClusterMeasure p.1.1 p.1.2 p.2 m B ∂hawkesImmigrantClusterIntensity μ h := by
    rw [show (fun Ξ : Measure ((M × ℝ) × ClusterSample M) ↦
          hawkesClusterSuperpositionMeasure Ξ m B) =
        fun Ξ ↦ ∫⁻ p, singleClusterMeasure p.1.1 p.1.2 p.2 m B ∂Ξ from funext fun _ ↦
          Measure.bind_apply hB_meas (measurable_singleClusterMeasure m).aemeasurable]
    exact (isPoissonRandomMeasure_hawkesClusterProcessLaw μ h).lintegral_lintegral_eq hmeas_eval
  rw [hbind, lintegral_hawkesImmigrantClusterIntensity μ h hmeas_eval]
  refine ENNReal.sum_lt_top.mpr fun m₀ _ ↦ ENNReal.mul_lt_top ENNReal.coe_lt_top ?_
  have hm_pair : Measurable fun q : ℝ × ClusterSample M ↦ singleClusterMeasure m₀ q.1 q.2 m B :=
    hmeas_eval.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  rw [lintegral_lintegral_swap hm_pair.aemeasurable]
  have hinner (γ : ClusterSample M) : ∫⁻ x : ℝ, singleClusterMeasure m₀ x γ m B ∂volume ≤
      volume B * ∑' u : List ℕ, {γ' : ClusterSample M | u ∈ clusterTree m₀ γ'}.indicator
        (fun _ ↦ (1 : ℝ≥0∞)) γ := by
    classical
    have hle_sum (x : ℝ) : singleClusterMeasure m₀ x γ m B ≤
        ∑' u : List ℕ, if u ∈ clusterTree m₀ γ then
          B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (clusterBirthDate m₀ 0 γ u + x) else 0 := by
      rw [singleClusterMeasure_apply m₀ x γ m hB_meas]
      refine tsum_le_tsum fun u ↦ ?_
      by_cases hu : u ∈ clusterTree m₀ γ
      · simp only [Set.indicator_apply, hu, ↓reduceIte, Set.mem_ofPred_eq]
        rw [clusterBirthDate_eq_add m₀ x γ u]
        by_cases hm : clusterType m₀ γ u = m <;> simp [hm]
      · simp [hu]
    refine (lintegral_mono hle_sum).trans ?_
    have hm_u (u : List ℕ) : Measurable fun x : ℝ ↦ if u ∈ clusterTree m₀ γ then
        B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (clusterBirthDate m₀ 0 γ u + x) else 0 := by
      by_cases hu : u ∈ clusterTree m₀ γ
      · simp only [hu, ↓reduceIte]
        exact (measurable_const.indicator hB_meas).comp (measurable_const.add measurable_id)
      · simp only [hu, ↓reduceIte]; exact measurable_const
    rw [lintegral_tsum fun u ↦ (hm_u u).aemeasurable, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun u ↦ ?_
    by_cases hu : u ∈ clusterTree m₀ γ
    · have hγ : γ ∈ {γ' : ClusterSample M | u ∈ clusterTree m₀ γ'} := hu
      simp only [hu, ↓reduceIte, Set.indicator_of_mem hγ, mul_one]
      rw [lintegral_add_left_eq_self (fun t ↦ B.indicator (fun _ ↦ (1 : ℝ≥0∞)) t)
        (clusterBirthDate m₀ 0 γ u), lintegral_indicator_const hB_meas, one_mul]
    · simp [hu]
  refine (lintegral_mono hinner).trans_lt ?_
  rw [lintegral_const_mul _ (Measurable.tsum fun u ↦
    measurable_const.indicator (measurableSet_clusterTree m₀ u))]
  exact ENNReal.mul_lt_top hB_bdd.measure_lt_top (lintegral_tsum_clusterTree_lt_top hA1 m₀)

private lemma ae_isLocallyFiniteMeasure_hawkesClusterSuperpositionMeasure {M : Type*} [Fintype M]
    [MeasurableSpace M] [MeasurableSingletonClass M] (μ : M → ℝ≥0) {h : M → M → ℝ≥0 → ℝ≥0}
    (hA1 : SatisfiesAssumptionOne h) :
    ∀ᵐ Ξ ∂hawkesClusterProcessLaw μ h,
      ∀ m : M, IsLocallyFiniteMeasure (hawkesClusterSuperpositionMeasure Ξ m) := by
  have hall (m : M) (k : ℕ) : ∀ᵐ Ξ ∂hawkesClusterProcessLaw μ h,
      hawkesClusterSuperpositionMeasure Ξ m (Metric.closedBall (0 : ℝ) k) < ⊤ :=
    ae_lt_top ((Measure.measurable_coe measurableSet_closedBall).comp
      (measurable_hawkesClusterSuperpositionMeasure m))
      (lintegral_hawkesClusterSuperpositionMeasure_lt_top μ hA1 m
        Metric.isBounded_closedBall measurableSet_closedBall).ne
  filter_upwards [ae_all_iff.mpr fun m ↦ ae_all_iff.mpr (hall m)] with Ξ hΞ m
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (|x| + 1)
  refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x zero_lt_one, (measure_mono ?_).trans_lt (hΞ m k)⟩
  intro y hy
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
  rw [Metric.mem_ball, Real.dist_eq] at hy
  have htri : |y| ≤ |y - x| + |x| := by simpa [sub_add_cancel] using abs_add_le (y - x) x
  linarith

private lemma lintegral_hawkesClusterSuperpositionMeasure_singleton {M : Type*} [Fintype M]
    [MeasurableSpace M] [MeasurableSingletonClass M] (μ : M → ℝ≥0) (h : M → M → ℝ≥0 → ℝ≥0)
    (m : M) (t : ℝ) :
    ∫⁻ Ξ, hawkesClusterSuperpositionMeasure Ξ m {t} ∂hawkesClusterProcessLaw μ h = 0 := by
  have hmeas_t : Measurable fun p : (M × ℝ) × ClusterSample M ↦
      singleClusterMeasure p.1.1 p.1.2 p.2 m {t} :=
    (Measure.measurable_coe (measurableSet_singleton t)).comp (measurable_singleClusterMeasure m)
  have hcamp := (isPoissonRandomMeasure_hawkesClusterProcessLaw μ h).lintegral_lintegral_eq hmeas_t
  simp only [id_eq] at hcamp
  rw [show (fun Ξ : Measure ((M × ℝ) × ClusterSample M) ↦
        hawkesClusterSuperpositionMeasure Ξ m {t}) =
      fun Ξ ↦ ∫⁻ p, singleClusterMeasure p.1.1 p.1.2 p.2 m {t} ∂Ξ from funext fun _ ↦
        Measure.bind_apply (measurableSet_singleton t)
          (measurable_singleClusterMeasure m).aemeasurable,
    hcamp, lintegral_hawkesImmigrantClusterIntensity μ h hmeas_t]
  refine Finset.sum_eq_zero fun m₀ _ ↦ ?_
  have hm_pair : Measurable fun q : ℝ × ClusterSample M ↦ singleClusterMeasure m₀ q.1 q.2 m {t} :=
    hmeas_t.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  rw [lintegral_lintegral_swap hm_pair.aemeasurable]
  suffices hz : ∫⁻ γ, ∫⁻ x : ℝ, singleClusterMeasure m₀ x γ m {t}
      ∂volume ∂poissonClusterMeasure h = 0 by rw [hz, mul_zero]
  refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun γ ↦ ?_)
  dsimp only [Pi.zero_apply]
  have hle (x : ℝ) : singleClusterMeasure m₀ x γ m {t} ≤
      ∑' u : List ℕ,
        ({t - clusterBirthDate m₀ 0 γ u} : Set ℝ).indicator (fun _ ↦ (1 : ℝ≥0∞)) x := by
    classical
    rw [singleClusterMeasure_apply m₀ x γ m (measurableSet_singleton t)]
    refine tsum_le_tsum fun u ↦ ?_
    simp only [Set.indicator_apply]
    split_ifs with hc hx
    · exact le_rfl
    · exfalso
      have hbd : clusterBirthDate m₀ x γ u = t := Set.mem_singleton_iff.mp hc.2.2
      rw [clusterBirthDate_eq_add] at hbd
      exact hx (Set.mem_singleton_iff.mpr (by linarith))
    · exact bot_le
    · exact le_rfl
  refine le_antisymm ((lintegral_mono hle).trans (le_of_eq ?_)) bot_le
  rw [lintegral_tsum fun _ ↦ (measurable_const.indicator (measurableSet_singleton _)).aemeasurable]
  refine (tsum_eq_zero_iff (α := ℝ≥0∞)).mpr fun _ ↦ ?_
  rw [lintegral_indicator_const (measurableSet_singleton _), Real.volume_singleton, mul_zero]

private lemma tsum_nat_or_top_of_mem {ι : Type*} {g : ι → ℝ≥0∞}
    (hg : ∀ i, g i ∈ Set.range (Nat.cast : ℕ → ℝ≥0∞) ∪ {⊤}) :
    (∑' i, g i) ∈ Set.range (Nat.cast : ℕ → ℝ≥0∞) ∪ {⊤} := by
  classical
  by_cases hlt : (∑' i, g i) < ⊤
  · have hnat (i : ι) : ∃ d : ℕ, g i = d := by
      rcases hg i with ⟨d, hd⟩ | htop
      · exact ⟨d, hd.symm⟩
      · exact False.elim (lt_irrefl ⊤ (Set.mem_singleton_iff.mp htop ▸ (le_tsum _ i).trans_lt hlt))
    choose d hd using hnat
    have hfin : {i : ι | g i ≠ 0}.Finite :=
      (ENNReal.finite_const_le_of_tsum_ne_top hlt.ne one_ne_zero).subset fun i hi ↦ by
        change 1 ≤ g i; have hi' : g i ≠ 0 := hi; rw [hd i] at hi' ⊢
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by simpa using hi')
    refine Or.inl ⟨∑ i ∈ hfin.toFinset, d i, ?_⟩
    rw [tsum_eq_sum (s := hfin.toFinset) (fun i hi ↦ by simpa using hi)]; simp [hd]
  · exact Or.inr (Set.mem_singleton_iff.mpr (top_unique (not_lt.mp hlt)))

private lemma ae_isIntegerValued_hawkesClusterSuperpositionMeasure {M : Type*} [Fintype M]
    [MeasurableSpace M] [MeasurableSingletonClass M] (μ : M → ℝ≥0) {h : M → M → ℝ≥0 → ℝ≥0}
    (hA1 : SatisfiesAssumptionOne h) :
    ∀ᵐ Ξ ∂hawkesClusterProcessLaw μ h,
      ∀ m : M, (hawkesClusterSuperpositionMeasure Ξ m).IsIntegerValued := by
  classical
  have hprm := isPoissonRandomMeasure_hawkesClusterProcessLaw μ h
  obtain ⟨C, hC_count, hC_pi, hC_univ, hC_gen⟩ :=
    MeasurableSpace.exists_countable_isPiSystem_generateFrom (α := ℝ)
  have hCm (A : Set ℝ) (hA : A ∈ C) : MeasurableSet A :=
    hC_gen ▸ MeasurableSpace.measurableSet_generateFrom hA
  have hset_nat (m : M) {B : Set ℝ} (hB : MeasurableSet B) :
      ∀ᵐ Ξ ∂hawkesClusterProcessLaw μ h,
        hawkesClusterSuperpositionMeasure Ξ m B ∈ Set.range (Nat.cast : ℕ → ℝ≥0∞) ∪ {⊤} := by
    let f (p : (M × ℝ) × ClusterSample M) : ℝ≥0∞ := singleClusterMeasure p.1.1 p.1.2 p.2 m B
    have hf : Measurable f := (Measure.measurable_coe hB).comp (measurable_singleClusterMeasure m)
    have hsingle_nat (p : (M × ℝ) × ClusterSample M) :
        f p ∈ Set.range (Nat.cast : ℕ → ℝ≥0∞) ∪ {⊤} := by
      have hint_s : (singleClusterMeasure p.1.1 p.1.2 p.2 m).IsIntegerValued := by
        rw [singleClusterMeasure_def]
        exact Measure.IsIntegerValued.sum fun _ ↦ by
          split_ifs; exacts [Measure.isIntegerValued_dirac _, Measure.isIntegerValued_zero]
      rcases Measure.isIntegerValued_iff.mp hint_s B hB with ⟨k, hk⟩ | htop
      · exact Or.inl ⟨k, hk.symm⟩
      · exact Or.inr htop
    let S (k : ℕ) := disjointed (spanningSets (hawkesImmigrantClusterIntensity μ h)) k
    have hSm (k : ℕ) : MeasurableSet (S k) :=
      MeasurableSet.disjointed (measurableSet_spanningSets _) k
    have hint_k (k : ℕ) : ∀ᵐ Ξ ∂hawkesClusterProcessLaw μ h,
        (∫⁻ p in S k, f p ∂Ξ) ∈ Set.range (Nat.cast : ℕ → ℝ≥0∞) ∪ {⊤} := by
      have hSk_fin : hawkesImmigrantClusterIntensity μ h (S k) < ⊤ :=
        (measure_mono (disjointed_subset _ _)).trans_lt (measure_spanningSets_lt_top _ k)
      let val (v : Option ℕ) : ℝ≥0∞ := Option.elim v ⊤ Nat.cast
      have hcount (v : Option ℕ) : ∀ᵐ Ξ ∂hawkesClusterProcessLaw μ h,
          ∃ c : ℕ, Ξ (S k ∩ f ⁻¹' {val v}) = (c : ℝ≥0∞) :=
        hprm.ae_exists_eq_natCast ((hSm k).inter (hf (measurableSet_singleton _)))
          ((measure_mono Set.inter_subset_left).trans_lt hSk_fin)
      filter_upwards [ae_all_iff.mpr hcount] with Ξ hΞ
      have hcov : (⋃ v : Option ℕ, S k ∩ f ⁻¹' {val v}) = S k := by
        ext p
        simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
        refine ⟨fun ⟨_, hp, _⟩ ↦ hp, fun hp ↦ ?_⟩
        rcases hsingle_nat p with ⟨n, hn⟩ | htop
        · exact ⟨some n, hp, hn.symm⟩
        · exact ⟨none, hp, htop⟩
      have hdisj : Pairwise (Disjoint on fun v : Option ℕ ↦ S k ∩ f ⁻¹' {val v}) :=
        fun v₁ v₂ hne ↦ Set.disjoint_left.mpr fun _ hp₁ hp₂ ↦ by
          cases v₁ <;> cases v₂
          · exact hne rfl
          · exact ENNReal.natCast_ne_top _ (hp₂.2.symm.trans hp₁.2)
          · exact ENNReal.natCast_ne_top _ (hp₁.2.symm.trans hp₂.2)
          · exact hne (congrArg some (Nat.cast_injective (hp₁.2.symm.trans hp₂.2)))
      rw [← hcov, lintegral_iUnion (fun v ↦ (hSm k).inter (hf (measurableSet_singleton _))) hdisj]
      refine tsum_nat_or_top_of_mem fun v ↦ ?_
      obtain ⟨c, hc⟩ := hΞ v
      rw [setLIntegral_congr_fun ((hSm k).inter (hf (measurableSet_singleton _))) (fun _ hp ↦ hp.2),
        setLIntegral_const, hc]
      cases v with
      | none => cases c with
        | zero => exact Or.inl ⟨0, by simp [val]⟩
        | succ c' => exact Or.inr (by simp [val])
      | some n => exact Or.inl ⟨n * c, by simp [val]⟩
    filter_upwards [ae_all_iff.mpr hint_k] with Ξ hΞ
    have hcovS : (⋃ k, S k) = Set.univ := by
      dsimp only [S]; rw [iUnion_disjointed, iUnion_spanningSets]
    rw [hawkesClusterSuperpositionMeasure_def,
      Measure.bind_apply hB (measurable_singleClusterMeasure m).aemeasurable,
      ← Measure.restrict_univ (μ := Ξ), ← hcovS, lintegral_iUnion hSm (disjoint_disjointed _)]
    exact tsum_nat_or_top_of_mem hΞ
  filter_upwards [ae_isLocallyFiniteMeasure_hawkesClusterSuperpositionMeasure μ hA1,
    ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun k : ℕ ↦ (ae_ball_iff hC_count).mpr fun A hA ↦
      hset_nat m ((hCm A hA).inter measurableSet_closedBall)] with Ξ hlf hC m
  have _ : IsLocallyFiniteMeasure (hawkesClusterSuperpositionMeasure Ξ m) := hlf m
  have hcov : (⋃ k : ℕ, Metric.closedBall (0 : ℝ) k) = Set.univ := by ext x; simp
  refine Measure.isIntegerValued_of_restrict hcov fun k ↦
    Measure.isIntegerValued_of_isPiSystem hC_gen hC_pi (fun A hA ↦ ?_) ?_
  · rw [Measure.restrict_apply (hCm A hA)]
    have hlt : hawkesClusterSuperpositionMeasure Ξ m (A ∩ Metric.closedBall (0 : ℝ) k) < ⊤ :=
      (measure_mono Set.inter_subset_right).trans_lt (isCompact_closedBall (0 : ℝ) k).measure_lt_top
    rcases hC m k A hA with ⟨n, hn⟩ | htop
    · exact ⟨n, hn.symm⟩
    · exact False.elim (hlt.ne (Set.mem_singleton_iff.mp htop))
  · rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    rcases hC m k Set.univ hC_univ with ⟨n, hn⟩ | htop
    · exact ⟨n, by simpa only [Set.univ_inter] using hn.symm⟩
    · exact False.elim ((isCompact_closedBall (0 : ℝ) k).measure_lt_top.ne
        (by simpa only [Set.univ_inter] using Set.mem_singleton_iff.mp htop))

private lemma ae_totalSingleton_le_one_ball {M : Type*} [Fintype M] [MeasurableSpace M]
    [MeasurableSingletonClass M] (μ : M → ℝ≥0) {h : M → M → ℝ≥0 → ℝ≥0}
    (hA1 : SatisfiesAssumptionOne h) (k : ℕ) :
    ∀ᵐ Ξ ∂hawkesClusterProcessLaw μ h,
      ∀ t ∈ Metric.closedBall (0 : ℝ) k,
        ∑ m : M, hawkesClusterSuperpositionMeasure Ξ m {t} ≤ 1 := by
  classical
  obtain ⟨r, K, _, hr0, hr1, _, hGe⟩ := hA1.exists_hawkesMatrixInGe
  have hprm := isPoissonRandomMeasure_hawkesClusterProcessLaw μ h
  let Mtot (Ξ : Measure ((M × ℝ) × ClusterSample M)) : Measure ℝ :=
    Measure.sum fun m : M ↦ hawkesClusterSuperpositionMeasure Ξ m
  have hMtot_meas : Measurable Mtot :=
    Measure.measurable_sum.comp (measurable_pi_iff.mpr fun m ↦
      measurable_hawkesClusterSuperpositionMeasure m)
  have hMtot_apply (Ξ : Measure ((M × ℝ) × ClusterSample M)) {A : Set ℝ} (hA : MeasurableSet A) :
      Mtot Ξ A = ∑ m : M, hawkesClusterSuperpositionMeasure Ξ m A := by
    rw [Measure.sum_apply _ hA, tsum_fintype]
  let B : Set ℝ := Metric.closedBall (0 : ℝ) k
  have hBm : MeasurableSet B := measurableSet_closedBall
  have hMtot_lt_top : ∀ᵐ Ξ ∂hawkesClusterProcessLaw μ h, Mtot Ξ B < ⊤ := by
    filter_upwards [ae_isLocallyFiniteMeasure_hawkesClusterSuperpositionMeasure μ hA1] with Ξ hlf
    rw [hMtot_apply _ hBm]
    refine ENNReal.sum_lt_top.mpr fun m _ ↦ ?_
    have _ : IsLocallyFiniteMeasure (hawkesClusterSuperpositionMeasure Ξ m) := hlf m
    exact (isCompact_closedBall (0 : ℝ) k).measure_lt_top
  let evalB (t : ℝ) (ν : Measure ℝ) : ℝ≥0∞ :=
    {q : ℝ × Measure ℝ | q.2 B < ⊤}.indicator
      (fun q ↦ ∫⁻ y in B, {r : ℝ × ℝ | r.1 = r.2}.indicator (1 : ℝ × ℝ → ℝ≥0∞) (q.1, y) ∂q.2)
      (t, ν)
  have hevalB_meas : Measurable fun q : ℝ × Measure ℝ ↦ evalB q.1 q.2 :=
    Measure.measurable_indicator_lt_top_setLIntegral_param hBm
      ((measurable_one.indicator (measurableSet_eq_fun measurable_fst measurable_snd)).comp
        (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
  have hevalB_eq (t : ℝ) (ht : t ∈ B) (ν : Measure ℝ) (hν : ν B < ⊤) : evalB t ν = ν {t} := by
    dsimp only [evalB]
    rw [Set.indicator_of_mem (show (t, ν) ∈ {q : ℝ × Measure ℝ | q.2 B < ⊤} from hν)]
    have hpt (y : ℝ) : {r : ℝ × ℝ | r.1 = r.2}.indicator (1 : ℝ × ℝ → ℝ≥0∞) (t, y) =
        ({t} : Set ℝ).indicator 1 y := by by_cases h : t = y <;> simp [h, eq_comm]
    simp_rw [hpt]
    rw [lintegral_indicator_one (measurableSet_singleton t),
      Measure.restrict_apply (measurableSet_singleton t),
      Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr ht)]
  let g (q : ((M × ℝ) × ClusterSample M) × Measure ((M × ℝ) × ClusterSample M)) : ℝ≥0∞ :=
    ∑' u : List ℕ, ∑ m₀ : M,
      (((({m₀} : Set M) ×ˢ (Set.univ : Set ℝ)) ×ˢ
        {γ : ClusterSample M | u ∈ clusterTree m₀ γ}) ×ˢ Set.univ).indicator
        (fun r ↦ let t := ({γ : ClusterSample M | u ∈ clusterTree m₀ γ}.indicator
            (fun γ ↦ clusterBirthDate m₀ 0 γ u) r.1.2) + r.1.1.2
          B.indicator (fun _ ↦ (1 : ℝ≥0∞)) t * (evalB t (Mtot r.2) - 1)) q
  have hg_meas : Measurable g := by
    refine Measurable.tsum fun u ↦ Finset.measurable_sum Finset.univ fun m₀ _ ↦ ?_
    have hm_t : Measurable fun r : ((M × ℝ) × ClusterSample M) ×
        Measure ((M × ℝ) × ClusterSample M) ↦
        ({γ : ClusterSample M | u ∈ clusterTree m₀ γ}.indicator
          (fun γ ↦ clusterBirthDate m₀ 0 γ u) r.1.2) + r.1.1.2 :=
      ((measurable_indicator_clusterBirthDate m₀ 0 u).comp (measurable_snd.comp measurable_fst)).add
        (measurable_snd.comp (measurable_fst.comp measurable_fst))
    exact (((measurable_const.indicator hBm).comp hm_t).mul
      ((hevalB_meas.comp (hm_t.prodMk (hMtot_meas.comp measurable_snd))).sub
        measurable_const)).indicator
      ((((measurableSet_singleton m₀).prod MeasurableSet.univ).prod
        (measurableSet_clusterTree m₀ u)).prod MeasurableSet.univ)
  have hg_eval (p : (M × ℝ) × ClusterSample M) (Ξ : Measure ((M × ℝ) × ClusterSample M))
      (hB_lt : Mtot Ξ B < ⊤) :
      g (p, Ξ) = ∑' u : List ℕ, if u ∈ clusterTree p.1.1 p.2 ∧
        clusterBirthDate p.1.1 p.1.2 p.2 u ∈ B then
        Mtot Ξ {clusterBirthDate p.1.1 p.1.2 p.2 u} - 1 else 0 := by
    dsimp only [g]
    refine tsum_congr fun u ↦ ?_
    rw [Finset.sum_eq_single p.1.1]
    · by_cases hu : u ∈ clusterTree p.1.1 p.2
      · have hmem : (p, Ξ) ∈ (((({p.1.1} : Set M) ×ˢ (Set.univ : Set ℝ)) ×ˢ
            {γ : ClusterSample M | u ∈ clusterTree p.1.1 γ}) ×ˢ Set.univ) :=
          ⟨⟨⟨Set.mem_singleton _, Set.mem_univ _⟩, hu⟩, Set.mem_univ _⟩
        rw [Set.indicator_of_mem hmem]
        dsimp only
        rw [Set.indicator_of_mem (show p.2 ∈ {γ | u ∈ clusterTree p.1.1 γ} from hu),
          ← clusterBirthDate_eq_add]
        by_cases htB : clusterBirthDate p.1.1 p.1.2 p.2 u ∈ B
        · simp [hu, htB, hevalB_eq _ htB _ hB_lt]
        · simp [hu, htB]
      · simp [hu]
    · intro m' _ hm'
      exact Set.indicator_of_notMem (show (p, Ξ) ∉ (((({m'} : Set M) ×ˢ (Set.univ : Set ℝ)) ×ˢ
        {γ : ClusterSample M | u ∈ clusterTree m' γ}) ×ˢ Set.univ) from
        fun h ↦ hm' (Set.mem_singleton_iff.mp h.1.1.1).symm) _
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hsingle_sum (m₀ : M) (x : ℝ) (γ : ClusterSample M) {A : Set ℝ} (hA : MeasurableSet A) :
      ∑ m : M, singleClusterMeasure m₀ x γ m A =
        ∑' u : List ℕ, if u ∈ clusterTree m₀ γ ∧ clusterBirthDate m₀ x γ u ∈ A then
          (1 : ℝ≥0∞) else 0 := by
    have heq := sum_lintegral_singleClusterMeasure
      (φ := fun _ ↦ A.indicator (fun _ ↦ (1 : ℝ≥0∞))) m₀ x γ
      fun _ ↦ measurable_const.indicator hA
    simp_rw [lintegral_indicator_const hA, one_mul] at heq
    rw [heq]; refine tsum_congr fun u ↦ ?_
    by_cases hu : u ∈ clusterTree m₀ γ <;> simp [hu, Set.indicator_apply]
  have hmecke := hprm.lintegral_mecke hg_meas
  simp only [id_eq] at hmecke
  have hrhs_zero : ∫⁻ p, ∫⁻ Ξ, g (p, Ξ + Measure.dirac p) ∂hawkesClusterProcessLaw μ h
      ∂hawkesImmigrantClusterIntensity μ h = 0 := by
    have hm_inner : Measurable fun p : (M × ℝ) × ClusterSample M ↦
        ∫⁻ Ξ, g (p, Ξ + Measure.dirac p) ∂hawkesClusterProcessLaw μ h :=
      (hg_meas.comp (measurable_fst.prodMk
        (measurable_snd.add (Measure.measurable_dirac.comp measurable_fst)))).lintegral_prod_right'
    rw [lintegral_hawkesImmigrantClusterIntensity μ h hm_inner]
    refine Finset.sum_eq_zero fun m₀ _ ↦ ?_
    suffices hz : ∫⁻ x : ℝ, ∫⁻ γ, ∫⁻ Ξ, g (((m₀, x), γ), Ξ + Measure.dirac ((m₀, x), γ))
        ∂hawkesClusterProcessLaw μ h ∂poissonClusterMeasure h ∂volume = 0 by rw [hz, mul_zero]
    refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun x ↦
      lintegral_eq_zero_of_ae_eq_zero ?_)
    filter_upwards [ae_injOn_clusterBirthDate hA1.1 m₀ x,
      ae_finite_of_isPoissonGWTree (isPoissonGWTree_clusterTree h m₀) hr0 hr1
        hGe.inGelfandClass] with γ hinj hfin
    dsimp only [Pi.zero_apply]
    have hzero_t (u : List ℕ) : ∀ᵐ Ξ ∂hawkesClusterProcessLaw μ h,
        Mtot Ξ {clusterBirthDate m₀ x γ u} = 0 := by
      have hzero_m (m : M) : ∀ᵐ Ξ ∂hawkesClusterProcessLaw μ h,
          hawkesClusterSuperpositionMeasure Ξ m {clusterBirthDate m₀ x γ u} = 0 :=
        (lintegral_eq_zero_iff ((Measure.measurable_coe (measurableSet_singleton _)).comp
          (measurable_hawkesClusterSuperpositionMeasure m))).mp
          (lintegral_hawkesClusterSuperpositionMeasure_singleton μ h m _)
      filter_upwards [ae_all_iff.mpr hzero_m] with Ξ hΞ
      rw [hMtot_apply _ (measurableSet_singleton _)]; exact Finset.sum_eq_zero fun m _ ↦ hΞ m
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [hMtot_lt_top, ae_all_iff.mpr hzero_t] with Ξ hΞB hΞ_t
    dsimp only [Pi.zero_apply]
    have hadd_apply {A : Set ℝ} (hA : MeasurableSet A) :
        Mtot (Ξ + Measure.dirac ((m₀, x), γ)) A =
          Mtot Ξ A + ∑ m : M, singleClusterMeasure m₀ x γ m A := by
      rw [hMtot_apply _ hA, hMtot_apply _ hA, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hfm : Measurable fun a : (M × ℝ) × ClusterSample M ↦
          singleClusterMeasure a.1.1 a.1.2 a.2 m A :=
        (Measure.measurable_coe hA).comp (measurable_singleClusterMeasure m)
      rw [hawkesClusterSuperpositionMeasure_def, hawkesClusterSuperpositionMeasure_def,
        Measure.bind_apply hA (measurable_singleClusterMeasure m).aemeasurable,
        Measure.bind_apply hA (measurable_singleClusterMeasure m).aemeasurable,
        lintegral_add_measure, lintegral_dirac' _ hfm]
    have hadd_lt : Mtot (Ξ + Measure.dirac ((m₀, x), γ)) B < ⊤ := by
      rw [hadd_apply hBm, hsingle_sum m₀ x γ hBm]
      refine ENNReal.add_lt_top.mpr ⟨hΞB, ?_⟩
      rw [tsum_eq_sum (s := hfin.toFinset) fun u hu ↦ by
        simp [show u ∉ clusterTree m₀ γ from fun h ↦ hu (hfin.mem_toFinset.mpr h)]]
      exact ENNReal.sum_lt_top.mpr fun _ _ ↦ by split_ifs <;> simp
    rw [hg_eval ((m₀, x), γ) _ hadd_lt]
    refine tsum_eq_zero_iff.mpr fun u ↦ ?_
    split_ifs with huB
    · rw [hadd_apply (measurableSet_singleton _), hΞ_t u, zero_add,
        hsingle_sum m₀ x γ (measurableSet_singleton _), tsum_eq_single u]
      · simp [huB.1]
      · intro u' hu'; simp [show ¬(u' ∈ clusterTree m₀ γ ∧
          clusterBirthDate m₀ x γ u' = clusterBirthDate m₀ x γ u) from
          fun h ↦ hu' (hinj h.1 huB.1 h.2)]
    · rfl
  rw [hrhs_zero] at hmecke
  have hzero_ae : ∀ᵐ Ξ ∂hawkesClusterProcessLaw μ h, ∫⁻ p, g (p, Ξ) ∂Ξ = 0 := by
    let S (j : ℕ) := disjointed (spanningSets (hawkesImmigrantClusterIntensity μ h)) j
    have hSm (j : ℕ) : MeasurableSet (S j) :=
      MeasurableSet.disjointed (measurableSet_spanningSets _) j
    let hpair (q : Unit × ((M × ℝ) × ClusterSample M) × Measure ((M × ℝ) × ClusterSample M)) :
        ℝ≥0∞ := g q.2
    let Ψ (Ξ : Measure ((M × ℝ) × ClusterSample M)) : ℝ≥0∞ :=
      ∑' j : ℕ, {q : Unit × Measure ((M × ℝ) × ClusterSample M) | q.2 (S j) < ⊤}.indicator
        (fun q ↦ ∫⁻ p in S j, hpair (q.1, p, q.2) ∂q.2) ((), Ξ)
    have hΨ_meas : Measurable Ψ := Measurable.tsum fun j ↦
      (Measure.measurable_indicator_lt_top_setLIntegral_param (hSm j)
        (hg_meas.comp measurable_snd)).comp (measurable_const.prodMk measurable_id)
    have hae_eq : (fun Ξ ↦ ∫⁻ p, g (p, Ξ) ∂Ξ) =ᵐ[hawkesClusterProcessLaw μ h] Ψ := by
      filter_upwards [ae_all_iff.mpr fun j ↦ hprm.ae_lt_top (hSm j)
        ((measure_mono (disjointed_subset _ _)).trans_lt (measure_spanningSets_lt_top _ j))]
        with Ξ hΞj
      have hcov : (⋃ j, S j) = Set.univ := by
        dsimp only [S]; rw [iUnion_disjointed, iUnion_spanningSets]
      calc ∫⁻ p, g (p, Ξ) ∂Ξ
          = ∫⁻ p in (⋃ j, S j), g (p, Ξ) ∂Ξ := by rw [hcov, Measure.restrict_univ]
        _ = ∑' j : ℕ, ∫⁻ p in S j, g (p, Ξ) ∂Ξ := lintegral_iUnion hSm (disjoint_disjointed _) _
        _ = Ψ Ξ := tsum_congr fun j ↦ (Set.indicator_of_mem
              (show ((), Ξ) ∈ {q : Unit × Measure ((M × ℝ) × ClusterSample M) | q.2 (S j) < ⊤} from
                hΞj j) (fun q ↦ ∫⁻ p in S j, hpair (q.1, p, q.2) ∂q.2)).symm
    have hΨ0 : ∫⁻ Ξ, Ψ Ξ ∂hawkesClusterProcessLaw μ h = 0 := by rwa [← lintegral_congr_ae hae_eq]
    filter_upwards [hae_eq, (lintegral_eq_zero_iff hΨ_meas).mp hΨ0] with Ξ heq h0
    exact heq.trans h0
  filter_upwards [hMtot_lt_top, hzero_ae] with Ξ hΞB hΞ0 t htB
  rw [← hMtot_apply Ξ (measurableSet_singleton t)]
  by_contra hgt; push Not at hgt
  have hMtot_eq : Mtot Ξ {t} =
      ∫⁻ p, (∑ m : M, singleClusterMeasure p.1.1 p.1.2 p.2 m {t}) ∂Ξ := by
    rw [hMtot_apply _ (measurableSet_singleton t)]
    have hterm (m : M) : hawkesClusterSuperpositionMeasure Ξ m {t} =
        ∫⁻ p, singleClusterMeasure p.1.1 p.1.2 p.2 m {t} ∂Ξ :=
      Measure.bind_apply (measurableSet_singleton t)
        (measurable_singleClusterMeasure m).aemeasurable
    simp_rw [hterm]
    exact (lintegral_finsetSum Finset.univ fun m _ ↦
      (Measure.measurable_coe (measurableSet_singleton t)).comp
        (measurable_singleClusterMeasure m)).symm
  have hle_g (p : (M × ℝ) × ClusterSample M) :
      (Mtot Ξ {t} - 1) * (∑ m : M, singleClusterMeasure p.1.1 p.1.2 p.2 m {t}) ≤ g (p, Ξ) := by
    rw [hg_eval p Ξ hΞB, hsingle_sum p.1.1 p.1.2 p.2 (measurableSet_singleton t),
      ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun u ↦ ?_
    by_cases hu : u ∈ clusterTree p.1.1 p.2 ∧ clusterBirthDate p.1.1 p.1.2 p.2 u = t
    · have htB' : t ∈ B := htB
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hu.1, Set.mem_singleton_iff.mpr hu.2⟩ h, mul_one,
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨hu.1, hu.2.symm ▸ htB'⟩ h, hu.2]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, Set.mem_singleton_iff.mp h.2⟩ hu, mul_zero]
      exact bot_le
  have hsum_meas : Measurable fun p : (M × ℝ) × ClusterSample M ↦
      ∑ m : M, singleClusterMeasure p.1.1 p.1.2 p.2 m {t} :=
    Finset.measurable_sum Finset.univ fun m _ ↦
      (Measure.measurable_coe (measurableSet_singleton t)).comp
        (measurable_singleClusterMeasure m)
  have hcontra : (Mtot Ξ {t} - 1) * Mtot Ξ {t} ≤ 0 :=
    calc (Mtot Ξ {t} - 1) * Mtot Ξ {t}
        = (Mtot Ξ {t} - 1) *
            ∫⁻ p, (∑ m : M, singleClusterMeasure p.1.1 p.1.2 p.2 m {t}) ∂Ξ := by rw [hMtot_eq]
      _ = ∫⁻ p, (Mtot Ξ {t} - 1) * (∑ m : M, singleClusterMeasure p.1.1 p.1.2 p.2 m {t}) ∂Ξ :=
            (lintegral_const_mul _ hsum_meas).symm
      _ ≤ ∫⁻ p, g (p, Ξ) ∂Ξ := lintegral_mono hle_g
      _ = 0 := hΞ0
  exact absurd ((ENNReal.mul_pos (tsub_pos_of_lt hgt).ne'
    (zero_lt_one.trans hgt).ne').trans_le hcontra) (lt_irrefl 0)

/-- Under `SatisfiesAssumptionOne h`, `hawkesClusterProcessLaw μ h`-almost surely every mark
superposition measure `hawkesClusterSuperpositionMeasure Ξ m` is locally finite, integer-valued,
and simple, distinct mark point configurations are pairwise disjoint, and
`(hawkesClusterPointConfig Ξ m).toMeasure = hawkesClusterSuperpositionMeasure Ξ m`. -/
theorem ae_isSimpleLocallyFiniteIntegerValued_hawkesClusterSuperpositionMeasure {M : Type*}
    [Fintype M] [MeasurableSpace M] [MeasurableSingletonClass M] (μ : M → ℝ≥0)
    {h : M → M → ℝ≥0 → ℝ≥0} (hA1 : SatisfiesAssumptionOne h) :
    ∀ᵐ Ξ ∂hawkesClusterProcessLaw μ h,
      (∀ m : M, IsLocallyFiniteMeasure (hawkesClusterSuperpositionMeasure Ξ m) ∧
        (hawkesClusterSuperpositionMeasure Ξ m).IsIntegerValued ∧
        ∀ t : ℝ, hawkesClusterSuperpositionMeasure Ξ m {t} ≤ 1) ∧
      Pairwise (fun m₁ m₂ : M ↦
        Disjoint (hawkesClusterPointConfig Ξ m₁).pts (hawkesClusterPointConfig Ξ m₂).pts) ∧
      ∀ m : M, (hawkesClusterPointConfig Ξ m).toMeasure =
        hawkesClusterSuperpositionMeasure Ξ m := by
  classical
  filter_upwards [ae_isLocallyFiniteMeasure_hawkesClusterSuperpositionMeasure μ hA1,
    ae_isIntegerValued_hawkesClusterSuperpositionMeasure μ hA1,
    ae_all_iff.mpr (ae_totalSingleton_le_one_ball μ hA1)] with Ξ hlf hint htotB
  have htot (t : ℝ) : ∑ m : M, hawkesClusterSuperpositionMeasure Ξ m {t} ≤ 1 := by
    obtain ⟨k, hk⟩ := exists_nat_ge |t|
    exact htotB k t (by simpa [Metric.mem_closedBall, Real.dist_eq] using hk)
  have hsimp (m : M) (t : ℝ) : hawkesClusterSuperpositionMeasure Ξ m {t} ≤ 1 :=
    (Finset.single_le_sum (fun _ _ ↦ bot_le) (Finset.mem_univ m)).trans (htot t)
  have hto (m : M) : (hawkesClusterPointConfig Ξ m).toMeasure =
      hawkesClusterSuperpositionMeasure Ξ m := by
    have _ : IsLocallyFiniteMeasure (hawkesClusterSuperpositionMeasure Ξ m) := hlf m
    exact PointConfig.toMeasure_ofMeasure (hint m) (hsimp m)
  refine ⟨fun m ↦ ⟨hlf m, hint m, hsimp m⟩, fun m₁ m₂ hne ↦ Set.disjoint_left.mpr fun t h₁ h₂ ↦ ?_,
    hto⟩
  have hm₁ : hawkesClusterSuperpositionMeasure Ξ m₁ {t} = 1 := by
    rw [← hto m₁, PointConfig.toMeasure_singleton_apply, Set.indicator_of_mem h₁, Pi.one_apply]
  have hm₂ : hawkesClusterSuperpositionMeasure Ξ m₂ {t} = 1 := by
    rw [← hto m₂, PointConfig.toMeasure_singleton_apply, Set.indicator_of_mem h₂, Pi.one_apply]
  have hsum := Finset.sum_le_sum_of_subset (Finset.subset_univ ({m₁, m₂} : Finset M))
    (f := fun m : M ↦ hawkesClusterSuperpositionMeasure Ξ m {t})
  rw [Finset.sum_pair hne, hm₁, hm₂] at hsum
  exact absurd (show (2 : ℝ≥0∞) ≤ 1 by simpa [one_add_one_eq_two] using hsum.trans (htot t))
    (by norm_num)

/-- Under `SatisfiesAssumptionOne h`, `hawkesClusterProcessLaw μ h`-almost surely
`(hawkesClusterPointConfig Ξ m).toMeasure = hawkesClusterSuperpositionMeasure Ξ m` for all
`m : M`. -/
theorem ae_toMeasure_hawkesClusterPointConfig {M : Type*} [Fintype M] [MeasurableSpace M]
    [MeasurableSingletonClass M] (μ : M → ℝ≥0) {h : M → M → ℝ≥0 → ℝ≥0}
    (hA1 : SatisfiesAssumptionOne h) :
    ∀ᵐ Ξ ∂hawkesClusterProcessLaw μ h,
      ∀ m : M, (hawkesClusterPointConfig Ξ m).toMeasure =
        hawkesClusterSuperpositionMeasure Ξ m :=
  (ae_isSimpleLocallyFiniteIntegerValued_hawkesClusterSuperpositionMeasure μ hA1).mono
    fun _ h ↦ h.2.2

/-- Under `SatisfiesAssumptionOne h`, the Hawkes–Oakes cluster superposition
`hawkesClusterPointConfig` under `hawkesClusterProcessLaw μ h` is a stationary multivariate point
process (`IsStationaryPointProcess`). -/
theorem isStationaryPointProcess_hawkesClusterPointConfig {M : Type*} [Fintype M]
    [MeasurableSpace M] [MeasurableSingletonClass M] (μ : M → ℝ≥0) {h : M → M → ℝ≥0 → ℝ≥0}
    (hA1 : SatisfiesAssumptionOne h) :
    IsStationaryPointProcess (hawkesClusterProcessLaw μ h) hawkesClusterPointConfig := by
  rw [isStationaryPointProcess_iff]; intro s
  let T : ((M × ℝ) × ClusterSample M) → ((M × ℝ) × ClusterSample M) :=
    fun p ↦ ((p.1.1, p.1.2 - s), p.2)
  have hT_meas : Measurable T :=
    ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).sub measurable_const)).prodMk measurable_snd
  have hT_mp : MeasurePreserving T (hawkesImmigrantClusterIntensity μ h)
      (hawkesImmigrantClusterIntensity μ h) := by
    have _ := isFiniteMeasure_count_withDensity_rates μ
    exact ((MeasurePreserving.id _).prod (measurePreserving_sub_right volume s)).prod
      (MeasurePreserving.id _)
  have hprm := isPoissonRandomMeasure_hawkesClusterProcessLaw μ h
  have hprm_map : IsPoissonRandomMeasure (hawkesClusterProcessLaw μ h)
      (fun Ξ ↦ Ξ.map T) (hawkesImmigrantClusterIntensity μ h) := by
    have hm := hprm.map hT_meas; rwa [hT_mp.map_eq] at hm
  have hsingle_shift (m₀ : M) (x : ℝ) (γ : ClusterSample M) (m : M) :
      singleClusterMeasure m₀ (x - s) γ m = (singleClusterMeasure m₀ x γ m).shift s := by
    classical
    ext B hB
    rw [Measure.shift_apply, singleClusterMeasure_apply m₀ (x - s) γ m hB,
      singleClusterMeasure_apply m₀ x γ m (measurable_sub_const' s hB)]
    refine tsum_congr fun u ↦ ?_
    have hbd (u' : List ℕ) : clusterBirthDate m₀ (x - s) γ u' = clusterBirthDate m₀ x γ u' - s := by
      rw [clusterBirthDate_eq_add m₀ (x - s) γ u', clusterBirthDate_eq_add m₀ x γ u']; ring
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_preimage, hbd]
  have hsup_shift (Ξ : Measure ((M × ℝ) × ClusterSample M)) (m : M) :
      hawkesClusterSuperpositionMeasure (Ξ.map T) m =
        (hawkesClusterSuperpositionMeasure Ξ m).shift s := by
    rw [hawkesClusterSuperpositionMeasure_def, hawkesClusterSuperpositionMeasure_def,
      Measure.bind_map hT_meas.aemeasurable (measurable_singleClusterMeasure m).aemeasurable]
    ext B hB
    have hcomp_m : Measurable fun a : (M × ℝ) × ClusterSample M ↦
        singleClusterMeasure (T a).1.1 (T a).1.2 (T a).2 m :=
      (measurable_singleClusterMeasure m).comp hT_meas
    rw [Measure.shift_apply, Measure.bind_apply hB hcomp_m.aemeasurable,
      Measure.bind_apply (measurable_sub_const' s hB)
        (measurable_singleClusterMeasure m).aemeasurable]
    exact lintegral_congr fun p ↦ by dsimp only [T]; rw [hsingle_shift, Measure.shift_apply]
  have hae_eq : (fun Ξ m ↦ (hawkesClusterPointConfig Ξ m).shift s) =ᵐ[hawkesClusterProcessLaw μ h]
      (hawkesClusterPointConfig ∘ fun Ξ ↦ Ξ.map T) := by
    filter_upwards [ae_toMeasure_hawkesClusterPointConfig μ hA1] with Ξ hΞ
    ext m t
    rw [Function.comp_apply, hawkesClusterPointConfig_def (Ξ.map T) m, hsup_shift, ← hΞ m,
      ← PointConfig.toMeasure_shift, PointConfig.ofMeasure_toMeasure]
  exact (IdentDistrib.of_ae_eq (measurable_pi_iff.mpr fun m ↦
    (PointConfig.measurable_shift s).comp
      ((measurable_pi_apply m).comp measurable_hawkesClusterPointConfig)).aemeasurable
    hae_eq).trans ((hprm_map.identDistrib hprm).comp measurable_hawkesClusterPointConfig)

end SimplicityAndStationarity

/-! ### 5. Laplace functional and positive-sign Campbell formula for Hawkes–Oakes clusters -/

section HawkesClusterCampbell

/-- Exact Laplace functional of the marked Hawkes–Oakes cluster superposition
`toMarkedMeasure ∘ hawkesClusterPointConfig` under `hawkesClusterProcessLaw μ h` and
`SatisfiesAssumptionOne h`. -/
theorem laplaceFunctional_hawkesClusterPointConfig {M : Type*} [Fintype M] [MeasurableSpace M]
    [DiscreteMeasurableSpace M] (μ : M → ℝ≥0) {h : M → M → ℝ≥0 → ℝ≥0}
    (hA1 : SatisfiesAssumptionOne h) {φ : M → ℝ → ℝ} (hφ_meas : ∀ m, Measurable (φ m)) :
    (hawkesClusterProcessLaw μ h).laplaceFunctional (toMarkedMeasure ∘ hawkesClusterPointConfig)
        (fun p ↦ ENNReal.ofReal (φ p.1 p.2)) =
      (ENNReal.expNeg (∑ m : M, (μ m : ℝ≥0∞) * ∫⁻ x : ℝ,
        (1 - ∫⁻ γ, (ENNReal.expNeg (∑' u : List ℕ,
          {γ' : ClusterSample M | u ∈ clusterTree m γ'}.indicator
            (fun γ' ↦ ENNReal.ofReal (φ (clusterType m γ' u) (clusterBirthDate m x γ' u))) γ) :
            ℝ≥0∞) ∂poissonClusterMeasure h) ∂volume) : ℝ≥0∞) := by
  have hφ_joint : Measurable fun p : M × ℝ ↦ ENNReal.ofReal (φ p.1 p.2) :=
    ENNReal.measurable_ofReal.comp (measurable_from_prod_countable_right hφ_meas)
  let F : ((M × ℝ) × ClusterSample M) → ℝ≥0∞ := fun p ↦
    ∑ m : M, ∫⁻ t, ENNReal.ofReal (φ m t) ∂singleClusterMeasure p.1.1 p.1.2 p.2 m
  have hFm (m : M) : Measurable fun p : (M × ℝ) × ClusterSample M ↦
      ∫⁻ t, ENNReal.ofReal (φ m t) ∂singleClusterMeasure p.1.1 p.1.2 p.2 m :=
    (Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp (hφ_meas m))).comp
      (measurable_singleClusterMeasure m)
  have hF_meas : Measurable F := Finset.measurable_sum Finset.univ fun m _ ↦ hFm m
  have hF_eq (m₀ : M) (x : ℝ) (γ : ClusterSample M) :
      F ((m₀, x), γ) = ∑' u : List ℕ,
        {γ' : ClusterSample M | u ∈ clusterTree m₀ γ'}.indicator
          (fun γ' ↦ ENNReal.ofReal (φ (clusterType m₀ γ' u) (clusterBirthDate m₀ x γ' u))) γ :=
    sum_lintegral_singleClusterMeasure (φ := fun m t ↦ ENNReal.ofReal (φ m t)) m₀ x γ
      fun m ↦ ENNReal.measurable_ofReal.comp (hφ_meas m)
  have hlhs_ae : (fun Ξ ↦ (ENNReal.expNeg
        (∫⁻ p, ENNReal.ofReal (φ p.1 p.2) ∂(toMarkedMeasure ∘ hawkesClusterPointConfig) Ξ) : ℝ≥0∞))
      =ᵐ[hawkesClusterProcessLaw μ h]
      fun Ξ ↦ (ENNReal.expNeg (∫⁻ p, F p ∂Ξ) : ℝ≥0∞) := by
    filter_upwards [ae_toMeasure_hawkesClusterPointConfig μ hA1] with Ξ hΞ
    congr 2
    rw [Function.comp_apply, lintegral_toMarkedMeasure _ hφ_joint]
    simp_rw [hΞ, hawkesClusterSuperpositionMeasure_def]
    have hterm (m : M) :
        ∫⁻ t, ENNReal.ofReal (φ m t) ∂(Ξ.bind fun p ↦ singleClusterMeasure p.1.1 p.1.2 p.2 m) =
          ∫⁻ p, (∫⁻ t, ENNReal.ofReal (φ m t) ∂singleClusterMeasure p.1.1 p.1.2 p.2 m) ∂Ξ :=
      Measure.lintegral_bind (measurable_singleClusterMeasure m).aemeasurable
        (ENNReal.measurable_ofReal.comp (hφ_meas m)).aemeasurable
    simp_rw [hterm]
    exact (lintegral_finsetSum Finset.univ fun m _ ↦ hFm m).symm
  rw [Measure.laplaceFunctional_def, lintegral_congr_ae hlhs_ae]
  have hprm := (isPoissonRandomMeasure_hawkesClusterProcessLaw μ h).laplaceFunctional_eq_expNeg
    hF_meas
  simp only [Measure.laplaceFunctional_def, id_eq] at hprm
  rw [hprm]; congr 2
  have hm_sub : Measurable fun p : (M × ℝ) × ClusterSample M ↦
      1 - (ENNReal.expNeg (F p) : ℝ≥0∞) :=
    measurable_const.sub
      (measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp hF_meas))
  rw [lintegral_hawkesImmigrantClusterIntensity μ h hm_sub]
  refine Finset.sum_congr rfl fun m _ ↦ congrArg _ (lintegral_congr fun x ↦ ?_)
  have hm_exp : Measurable fun γ : ClusterSample M ↦ (ENNReal.expNeg (F ((m, x), γ)) : ℝ≥0∞) :=
    (measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp hF_meas)).comp
      measurable_prodMk_left
  have hle_one : ∀ᵐ γ ∂poissonClusterMeasure h, (ENNReal.expNeg (F ((m, x), γ)) : ℝ≥0∞) ≤ 1 :=
    Eventually.of_forall fun _ ↦ ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)
  have hlt : ∫⁻ γ, (ENNReal.expNeg (F ((m, x), γ)) : ℝ≥0∞) ∂poissonClusterMeasure h ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((lintegral_mono_ae hle_one).trans (by simp))
  rw [lintegral_sub hm_exp hlt hle_one, lintegral_const, measure_univ, mul_one]
  simp_rw [hF_eq]

/-- Positive-sign exponential-moment Campbell formula for `hawkesFunctionalENN` of the
Hawkes–Oakes cluster superposition `hawkesClusterPointConfig` under `hawkesClusterProcessLaw μ h`
and `SatisfiesAssumptionOne h`. -/
theorem lintegral_erealExp_hawkesFunctionalENN_hawkesClusterPointConfig {M : Type*} [Fintype M]
    [MeasurableSpace M] [MeasurableSingletonClass M] (μ : M → ℝ≥0) {h : M → M → ℝ≥0 → ℝ≥0}
    (hA1 : SatisfiesAssumptionOne h) {f : ℝ → ℝ} (hf_meas : Measurable f) {ξ : ℝ} :
    ∫⁻ Ξ, EReal.exp ((ENNReal.ofReal ξ *
          hawkesFunctionalENN hawkesClusterPointConfig f Ξ : ℝ≥0∞) : EReal)
        ∂hawkesClusterProcessLaw μ h =
      EReal.exp ((∑ m : M, (μ m : ℝ≥0∞) * ∫⁻ x : ℝ,
        ((∫⁻ γ, EReal.exp ((ENNReal.ofReal ξ *
            clusterFunctionalENN (clusterTree m) (clusterBirthDate m 0)
              (fun y ↦ f (y + x)) γ : ℝ≥0∞) : EReal)
            ∂poissonClusterMeasure h) - 1) ∂volume : ℝ≥0∞) : EReal) := by
  let F : ((M × ℝ) × ClusterSample M) → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal ξ * ∑ m : M, ∫⁻ t, ENNReal.ofReal (f t) ∂singleClusterMeasure p.1.1 p.1.2 p.2 m
  have hFm (m : M) : Measurable fun p : (M × ℝ) × ClusterSample M ↦
      ∫⁻ t, ENNReal.ofReal (f t) ∂singleClusterMeasure p.1.1 p.1.2 p.2 m :=
    (Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hf_meas)).comp
      (measurable_singleClusterMeasure m)
  have hF_meas : Measurable F :=
    measurable_const.mul (Finset.measurable_sum Finset.univ fun m _ ↦ hFm m)
  have hF_eq (m₀ : M) (x : ℝ) (γ : ClusterSample M) :
      F ((m₀, x), γ) = ENNReal.ofReal ξ *
        clusterFunctionalENN (clusterTree m₀) (clusterBirthDate m₀ 0) (fun y ↦ f (y + x)) γ := by
    dsimp only [F]; congr 1
    rw [sum_lintegral_singleClusterMeasure (φ := fun _ t ↦ ENNReal.ofReal (f t)) m₀ x γ
        fun _ ↦ ENNReal.measurable_ofReal.comp hf_meas,
      ← clusterFunctionalENN_def, clusterFunctionalENN_canonical_shift]
  have hlhs_ae : (fun Ξ ↦ EReal.exp ((ENNReal.ofReal ξ *
        hawkesFunctionalENN hawkesClusterPointConfig f Ξ : ℝ≥0∞) : EReal))
      =ᵐ[hawkesClusterProcessLaw μ h]
      fun Ξ ↦ EReal.exp ((∫⁻ p, F p ∂Ξ : ℝ≥0∞) : EReal) := by
    filter_upwards [ae_toMeasure_hawkesClusterPointConfig μ hA1] with Ξ hΞ
    congr 2
    rw [hawkesFunctionalENN_eq_sum_lintegral]
    simp_rw [hΞ, hawkesClusterSuperpositionMeasure_def]
    have hterm (m : M) :
        ∫⁻ t, ENNReal.ofReal (f t) ∂(Ξ.bind fun p ↦ singleClusterMeasure p.1.1 p.1.2 p.2 m) =
          ∫⁻ p, (∫⁻ t, ENNReal.ofReal (f t) ∂singleClusterMeasure p.1.1 p.1.2 p.2 m) ∂Ξ :=
      Measure.lintegral_bind (measurable_singleClusterMeasure m).aemeasurable
        (ENNReal.measurable_ofReal.comp hf_meas).aemeasurable
    simp_rw [hterm]
    rw [← lintegral_finsetSum Finset.univ fun m _ ↦ hFm m,
      ← lintegral_const_mul _ (Finset.measurable_sum Finset.univ fun m _ ↦ hFm m)]
  rw [lintegral_congr_ae hlhs_ae]
  have hcamp := lintegral_erealExp_lintegral_poissonRandomMeasure
    (isPoissonRandomMeasure_hawkesClusterProcessLaw μ h) hF_meas
  simp only [id_eq] at hcamp
  rw [hcamp]; congr 2
  have hm_sub : Measurable fun p : (M × ℝ) × ClusterSample M ↦ EReal.exp (F p : EReal) - 1 :=
    ((ENNReal.continuous_exp.comp continuous_coe_ennreal_ereal).measurable.comp hF_meas).sub
      measurable_const
  rw [lintegral_hawkesImmigrantClusterIntensity μ h hm_sub]
  refine Finset.sum_congr rfl fun m _ ↦ congrArg _ (lintegral_congr fun x ↦ ?_)
  have hge_one : ∀ᵐ γ ∂poissonClusterMeasure h, (1 : ℝ≥0∞) ≤ EReal.exp (F ((m, x), γ) : EReal) :=
    Eventually.of_forall fun _ ↦ EReal.one_le_exp_iff.mpr (EReal.coe_ennreal_nonneg _)
  rw [lintegral_sub measurable_const (by simp) hge_one, lintegral_const, measure_univ, mul_one]
  simp_rw [hF_eq]

end HawkesClusterCampbell

end Papers.arxiv_2505_15253

