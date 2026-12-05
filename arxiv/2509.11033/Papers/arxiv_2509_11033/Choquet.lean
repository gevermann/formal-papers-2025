module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tetsuya Hattori, "Choquet integration with
   submodular function on measurable space with sigma-algebra generating chain",
   arXiv:2509.11033, https://arxiv.org/abs/2509.11033. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.Submodule.Basic
public import PaperLib.Probability.Decision.RiskMeasure
public import Papers.arxiv_2509_11033.Representation

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Order.Monotone

/-!
# Choquet Integration, Monotone Convergence, and Coherent Risk Measures

This module formalizes Section 3 of Tetsuya Hattori, *Choquet integration with submodular function
on measurable space with sigma-algebra generating chain* (`arXiv:2509.11033`):

- Bridge between `MeasureTheory.choquetIntegral` and the strict-superlevel improper integral
  `(Choquetgen)` and lower-bounded formula `(Choquetbd)`, bounded integrability, translation
  equivariance, monotonicity, and the simple function Choquet integral `(simplefcnChoquetint)`.
- Capacity null sets `IsCapNull` (`(nullset)`), capacity a.s. convergence `TendstoCapAE`
  (`(asconvergence)`), and **Theorem 3.1** (`tendsto_choquetIntegral_of_monotone`,
  `\thma{monconvthm}`).
- Dyadic simple function approximation `dyadicSimpleApprox` (`(simplfcnapp)`), **Theorem 3.2**
  (`choquetIntegral_eq_sSup_extremalMeasure`, `\thma{genDelbaenKusuoka}`), **Corollary 3.3**
  (`choquetRisk_coherent`, `\cora{Choquet2cohrentriskmeasure}`), and the bridge to
  `ProbabilityTheory.IsCoherentRiskMeasure`.

## Main declarations

- `Papers.arxiv_2509_11033.choquetIntegral_eq_strict`
- `Papers.arxiv_2509_11033.tendsto_choquetIntegral_of_isChoquetIntegrable`
- `Papers.arxiv_2509_11033.choquetIntegral_eq_of_le`
- `Papers.arxiv_2509_11033.choquetIntegral_sum_indicator_of_chain`
- `Papers.arxiv_2509_11033.IsCapNull`, `Papers.arxiv_2509_11033.TendstoCapAE`
- `Papers.arxiv_2509_11033.tendsto_choquetIntegral_of_monotone`
- `Papers.arxiv_2509_11033.dyadicSimpleApprox`
- `Papers.arxiv_2509_11033.choquetIntegral_eq_sSup_extremalMeasure`
- `Papers.arxiv_2509_11033.choquetRisk`, `Papers.arxiv_2509_11033.choquetRisk_coherent`
- `Papers.arxiv_2509_11033.isCoherentRiskMeasure_choquetRisk`

## Source correspondence

- `cmod24TMJt.tex` (Section 3, lines 1031–1521):
  `(Choquetgen)`, `(Choquetbd)`, `(simplefcnChoquetint)`, `(nullset)`, `(asconvergence)`,
  `\thma{monconvthm}`, `(simplfcnapp)`, `\thma{genDelbaenKusuoka}`,
  `\cora{Choquet2cohrentriskmeasure}`.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2509_11033

section ChoquetIntegralBridge

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

private lemma antitone_strict_superlevel_cap {v : Set Ω → ℝ} (hv : IsMonotoneCapacity v)
    {f : Ω → ℝ} (hf : Measurable f) : Antitone (fun z : ℝ ↦ v {ω | z < f ω}) :=
  fun _ _ hxy ↦ hv.mono (measurableSet_lt measurable_const hf)
    (measurableSet_lt measurable_const hf)
    (Set.ofPred_subset_ofPred.mpr fun _ h ↦ lt_of_le_of_lt hxy h)

private lemma antitone_le_superlevel_cap {v : Set Ω → ℝ} (hv : IsMonotoneCapacity v)
    {f : Ω → ℝ} (hf : Measurable f) : Antitone (fun z : ℝ ↦ v {ω | z ≤ f ω}) :=
  fun _ _ hxy ↦ hv.mono (measurableSet_le measurable_const hf)
    (measurableSet_le measurable_const hf)
    (Set.ofPred_subset_ofPred.mpr fun _ h ↦ le_trans hxy h)

private lemma integrableOn_strict_superlevel_Ioc {v : Set Ω → ℝ} (hv : IsMonotoneCapacity v)
    {f : Ω → ℝ} (hf : Measurable f) (a b : ℝ) :
    IntegrableOn (fun z : ℝ ↦ v {ω | z < f ω}) (Set.Ioc a b) volume := by
  refine IntegrableOn.of_bound measure_Ioc_lt_top
    (antitone_strict_superlevel_cap hv hf).measurable.aestronglyMeasurable (v Set.univ) ?_
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_of_nonneg (hv.nonneg (measurableSet_lt measurable_const hf))]
  exact hv.mono (measurableSet_lt measurable_const hf) MeasurableSet.univ (Set.subset_univ _)

/-- For a monotone capacity `v` and measurable `f`, `v {ω | z < f ω} = v {ω | z ≤ f ω}` for
Lebesgue-a.e. `z : ℝ`. -/
theorem ae_eq_strict_superlevel_capacity {v : Set Ω → ℝ} (hv : IsMonotoneCapacity v)
    {f : Ω → ℝ} (hf : Measurable f) :
    (fun z : ℝ ↦ v {ω | z < f ω}) =ᵐ[volume] fun z : ℝ ↦ v {ω | z ≤ f ω} := by
  let g : ℝ → ℝ := fun z ↦ v {ω | z ≤ f ω}
  have hnull : volume {z : ℝ | ¬ ContinuousAt g z} = 0 :=
    (antitone_le_superlevel_cap hv hf).countable_not_continuousAt.measure_zero volume
  filter_upwards [ae_iff.mpr (by simpa using hnull)] with z hz
  refine le_antisymm
    (hv.mono (measurableSet_lt measurable_const hf) (measurableSet_le measurable_const hf)
      (Set.ofPred_subset_ofPred.mpr fun _ h ↦ le_of_lt h))
    (le_of_tendsto (hz.continuousWithinAt (s := Set.Ioi z)) ?_)
  filter_upwards [self_mem_nhdsWithin] with u (hu : z < u)
  exact hv.mono (measurableSet_le measurable_const hf) (measurableSet_lt measurable_const hf)
    (Set.ofPred_subset_ofPred.mpr fun _ h ↦ lt_of_lt_of_le hu h)

/-- A measurable function `f` is Choquet integrable iff its non-strict superlevel capacity
integrands are integrable on `(0, ∞)` and `(-∞, 0]`. -/
theorem isChoquetIntegrable_iff_le {v : Set Ω → ℝ} (hv : IsMonotoneCapacity v)
    {f : Ω → ℝ} (hf : Measurable f) :
    IsChoquetIntegrable v f ↔
      IntegrableOn (fun z : ℝ ↦ v {ω | z ≤ f ω}) (Set.Ioi 0) volume ∧
      IntegrableOn (fun z : ℝ ↦ v {ω | z ≤ f ω} - v Set.univ) (Set.Iic 0) volume := by
  have hae := ae_eq_strict_superlevel_capacity hv hf
  rw [isChoquetIntegrable_iff, integrableOn_congr_fun_ae (ae_restrict_of_ae hae),
    integrableOn_congr_fun_ae
      (ae_restrict_of_ae (hae.mono fun _ hz ↦ congrArg (· - v Set.univ) hz))]

/-- Expression of `MeasureTheory.choquetIntegral` using strict superlevel sets `{ω | z < f ω}`. -/
theorem choquetIntegral_eq_strict {v : Set Ω → ℝ} (hv : IsMonotoneCapacity v)
    {f : Ω → ℝ} (hf : Measurable f) :
    choquetIntegral v f =
      (∫ z in Set.Ioi (0 : ℝ), v {ω | z < f ω}) +
        ∫ z in Set.Iic (0 : ℝ), (v {ω | z < f ω} - v Set.univ) := by
  have hae := ae_eq_strict_superlevel_capacity hv hf
  rw [choquetIntegral_def]
  congr 1
  · exact (integral_congr_ae (ae_restrict_of_ae hae)).symm
  · exact (integral_congr_ae
      (ae_restrict_of_ae (hae.mono fun _ hz ↦ congrArg (· - v Set.univ) hz))).symm

private lemma choquet_trunc_eq_of_nonpos {v : Set Ω → ℝ} (hv : IsMonotoneCapacity v)
    {f : Ω → ℝ} (hf : Measurable f) (hf_int : IsChoquetIntegrable v f) {y : ℝ} (hy : y ≤ 0) :
    y * v Set.univ + ∫ z in Set.Ioi y, v {ω | z < f ω} =
      (∫ z in Set.Ioi (0 : ℝ), v {ω | z < f ω}) +
        ∫ z in Set.Ioc y 0, (v {ω | z < f ω} - v Set.univ) := by
  obtain ⟨hpos, _⟩ := isChoquetIntegrable_iff.mp hf_int
  have hIoc := integrableOn_strict_superlevel_Ioc hv hf y 0
  have hdisj : Disjoint (Set.Ioc y 0) (Set.Ioi 0) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h2 h1.2
  rw [← Set.Ioc_union_Ioi_eq_Ioi hy, setIntegral_union hdisj measurableSet_Ioi hIoc hpos,
    integral_sub hIoc (integrableOn_const measure_Ioc_lt_top.ne), setIntegral_const,
    Real.volume_real_Ioc_of_le hy, smul_eq_mul]
  ring

/-- Equation `(Choquetgen)`: improper integral limit characterization of `choquetIntegral`. -/
theorem tendsto_choquetIntegral_of_isChoquetIntegrable {v : Set Ω → ℝ} (hv : IsMonotoneCapacity v)
    {f : Ω → ℝ} (hf : Measurable f) (hf_int : IsChoquetIntegrable v f) :
    Tendsto (fun y : ℝ ↦ y * v Set.univ + ∫ z in Set.Ioi y, v {ω | z < f ω})
      atBot (𝓝 (choquetIntegral v f)) := by
  obtain ⟨_, hneg⟩ := isChoquetIntegrable_iff.mp hf_int
  rw [choquetIntegral_eq_strict hv hf]
  have hcongr : ∀ᶠ y : ℝ in atBot,
      y * v Set.univ + ∫ z in Set.Ioi y, v {ω | z < f ω} =
        (∫ z in Set.Ioi (0 : ℝ), v {ω | z < f ω}) +
          ((∫ z in Set.Iic (0 : ℝ), (v {ω | z < f ω} - v Set.univ)) -
            ∫ z in Set.Iic y, (v {ω | z < f ω} - v Set.univ)) := by
    filter_upwards [eventually_le_atBot (0 : ℝ)] with y hy
    have hdisj : Disjoint (Set.Iic y) (Set.Ioc y 0) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h2.1 h1
    have hadd := setIntegral_union hdisj measurableSet_Ioc
      (hneg.mono_set (Set.Iic_subset_Iic.mpr hy)) (hneg.mono_set Set.Ioc_subset_Iic_self)
    rw [Set.Iic_union_Ioc_eq_Iic hy] at hadd
    linarith [choquet_trunc_eq_of_nonpos hv hf hf_int hy]
  have htend := (tendsto_const_nhds (x := ∫ z in Set.Ioi (0 : ℝ), v {ω | z < f ω})).add
    ((tendsto_const_nhds (x := ∫ z in Set.Iic (0 : ℝ), (v {ω | z < f ω} - v Set.univ))).sub
      (tendsto_integral_Iic_zero (μ := volume)
        (f := fun z : ℝ ↦ v {ω | z < f ω} - v Set.univ) tendsto_id))
  rw [sub_zero] at htend
  exact htend.congr' (hcongr.mono fun _ h ↦ h.symm)

/-- Equation `(Choquetbd)`: lower-bounded representation of `choquetIntegral`. -/
theorem choquetIntegral_eq_of_le {v : Set Ω → ℝ} (hv : IsMonotoneCapacity v)
    {f : Ω → ℝ} (hf : Measurable f) (hf_int : IsChoquetIntegrable v f)
    {x : ℝ} (hfx : ∀ ω, x ≤ f ω) :
    choquetIntegral v f = x * v Set.univ + ∫ z in Set.Ioi x, v {ω | z < f ω} := by
  obtain ⟨hpos, hneg⟩ := isChoquetIntegrable_iff.mp hf_int
  have hlt : ∀ z, z < x → {ω | z < f ω} = Set.univ := fun z hz ↦ by
    ext ω; simp [lt_of_lt_of_le hz (hfx ω)]
  by_cases hx0 : x ≤ 0
  · rw [choquet_trunc_eq_of_nonpos hv hf hf_int hx0, choquetIntegral_eq_strict hv hf]
    congr 1
    have hdisj : Disjoint (Set.Iic x) (Set.Ioc x 0) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h2.1 h1
    rw [← Set.Iic_union_Ioc_eq_Iic hx0, setIntegral_union hdisj measurableSet_Ioc
      (hneg.mono_set (Set.Iic_subset_Iic.mpr hx0)) (hneg.mono_set Set.Ioc_subset_Iic_self),
      setIntegral_congr_set Iio_ae_eq_Iic.symm,
      setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ by rw [hlt z hz, sub_self], zero_add]
  · push Not at hx0
    rw [choquetIntegral_eq_strict hv hf]
    have hIic0 : ∫ z in Set.Iic (0 : ℝ), (v {ω | z < f ω} - v Set.univ) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ by
        rw [hlt z (lt_of_le_of_lt hz hx0), sub_self]
    have hdisj : Disjoint (Set.Ioc 0 x) (Set.Ioi x) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h2 h1.2
    rw [hIic0, add_zero, ← Set.Ioc_union_Ioi_eq_Ioi hx0.le,
      setIntegral_union hdisj measurableSet_Ioi
        (hpos.mono_set Set.Ioc_subset_Ioi_self) (hpos.mono_set (Set.Ioi_subset_Ioi hx0.le)),
      setIntegral_congr_set Ioo_ae_eq_Ioc.symm,
      setIntegral_congr_fun measurableSet_Ioo
        (fun z hz ↦ show v {ω | z < f ω} = v Set.univ by rw [hlt z hz.2]),
      setIntegral_const, Real.volume_real_Ioo_of_le hx0.le, sub_zero, smul_eq_mul]

/-- For a nonnegative measurable function `f`, `choquetIntegral v f` equals the integral of
`v {ω | z < f ω}` over `(0, ∞)`. -/
theorem choquetIntegral_eq_strict_of_nonneg {v : Set Ω → ℝ} (hv : IsMonotoneCapacity v)
    {f : Ω → ℝ} (hf : Measurable f) (hf0 : ∀ ω, 0 ≤ f ω) :
    choquetIntegral v f = ∫ z in Set.Ioi (0 : ℝ), v {ω | z < f ω} := by
  rw [choquetIntegral_eq_strict hv hf]
  have hzero : ∫ z in Set.Iic (0 : ℝ), (v {ω | z < f ω} - v Set.univ) = 0 := by
    rw [setIntegral_congr_set Iio_ae_eq_Iic.symm]
    exact setIntegral_eq_zero_of_forall_eq_zero fun z (hz : z < 0) ↦ by
      rw [show {ω | z < f ω} = Set.univ by ext ω; simp [lt_of_lt_of_le hz (hf0 ω)], sub_self]
  rw [hzero, add_zero]

/-- Bounded measurable functions are Choquet integrable with respect to any monotone capacity. -/
theorem isChoquetIntegrable_of_bdd {v : Set Ω → ℝ} (hv : IsMonotoneCapacity v)
    {f : Ω → ℝ} (hf : Measurable f) (hf_bdd : ∃ M, ∀ ω, |f ω| ≤ M) :
    IsChoquetIntegrable v f := by
  rcases hf_bdd with ⟨M, hM⟩
  let B : ℝ := max M 0
  have hB0 : 0 ≤ B := le_max_right M 0
  have hMB : M ≤ B := le_max_left M 0
  rw [isChoquetIntegrable_iff]
  refine ⟨?_, ?_⟩
  · rw [← Set.Ioc_union_Ioi_eq_Ioi hB0]
    refine (integrableOn_strict_superlevel_Ioc hv hf 0 B).union
      ((integrableOn_zero (μ := volume) (s := Set.Ioi B)).congr_fun (fun z hz ↦ ?_)
        measurableSet_Ioi)
    have hgt : {ω | z < f ω} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact le_trans (le_trans (le_abs_self _) (hM ω)) (le_trans hMB (le_of_lt hz))
    simp [hgt, hv.map_empty]
  · rw [← Set.Iic_union_Ioc_eq_Iic (neg_nonpos.mpr hB0)]
    refine IntegrableOn.union ?_ ((integrableOn_strict_superlevel_Ioc hv hf (-B) 0).sub
      (integrableOn_const measure_Ioc_lt_top.ne))
    rw [integrableOn_congr_set_ae Iio_ae_eq_Iic.symm]
    refine (integrableOn_zero (μ := volume) (s := Set.Iio (-B))).congr_fun
      (fun z (hz : z < -B) ↦ ?_) measurableSet_Iio
    have hlt : {ω | z < f ω} = Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      linarith [(abs_le.mp (hM ω)).1, hMB]
    simp [hlt]

/-- Choquet integrability is preserved under adding a constant. -/
theorem isChoquetIntegrable_add_const {v : Set Ω → ℝ} (hv : IsMonotoneCapacity v)
    {f : Ω → ℝ} (hf : Measurable f) (hf_int : IsChoquetIntegrable v f) (a : ℝ) :
    IsChoquetIntegrable v (fun ω ↦ f ω + a) := by
  obtain ⟨hpos, hneg⟩ := isChoquetIntegrable_iff.mp hf_int
  have heq : ∀ z, v {ω | z < f ω + a} = v {ω | z - a < f ω} := fun z ↦ by
    congr 1; ext ω; simp [sub_lt_iff_lt_add]
  simp_rw [isChoquetIntegrable_iff, heq]
  refine ⟨?_, ?_⟩
  · rw [← integrable_indicator_iff measurableSet_Ioi]
    have hcomp : Integrable ((Set.Ioi (-a)).indicator (fun z : ℝ ↦ v {ω | z < f ω})) volume := by
      rw [integrable_indicator_iff measurableSet_Ioi]
      by_cases ha0 : 0 ≤ a
      · rw [← Set.Ioc_union_Ioi_eq_Ioi (neg_nonpos.mpr ha0)]
        exact (integrableOn_strict_superlevel_Ioc hv hf (-a) 0).union hpos
      · exact hpos.mono_set (Set.Ioi_subset_Ioi (by linarith))
    exact (hcomp.comp_sub_right a).congr
      (ae_of_all volume fun z ↦ by by_cases hz : 0 < z <;> simp [hz])
  · rw [← integrable_indicator_iff measurableSet_Iic]
    have hcomp : Integrable ((Set.Iic (-a)).indicator
        (fun z : ℝ ↦ v {ω | z < f ω} - v Set.univ)) volume := by
      rw [integrable_indicator_iff measurableSet_Iic]
      by_cases ha0 : 0 ≤ a
      · exact hneg.mono_set (Set.Iic_subset_Iic.mpr (neg_nonpos.mpr ha0))
      · rw [← Set.Iic_union_Ioc_eq_Iic (by linarith : 0 ≤ -a)]
        exact hneg.union ((integrableOn_strict_superlevel_Ioc hv hf 0 (-a)).sub
          (integrableOn_const measure_Ioc_lt_top.ne))
    exact (hcomp.comp_sub_right a).congr
      (ae_of_all volume fun z ↦ by by_cases hz : z ≤ 0 <;> simp [hz])

/-- Translation equivariance of `choquetIntegral` for Choquet integrable functions. -/
theorem choquetIntegral_add_const_of_isChoquetIntegrable {v : Set Ω → ℝ}
    (hv : IsMonotoneCapacity v) {f : Ω → ℝ} (hf : Measurable f)
    (hf_int : IsChoquetIntegrable v f) (a : ℝ) :
    choquetIntegral v (fun ω ↦ f ω + a) = a * v Set.univ + choquetIntegral v f := by
  have h1 := tendsto_choquetIntegral_of_isChoquetIntegrable hv (hf.add_const a)
    (isChoquetIntegrable_add_const hv hf hf_int a)
  have hsub : Tendsto (fun y : ℝ ↦ y - a) atBot atBot :=
    tendsto_atBot.mpr fun b ↦ (eventually_le_atBot (b + a)).mono fun _ hy ↦ by linarith
  have h2 := (tendsto_const_nhds (x := a * v Set.univ)).add
    ((tendsto_choquetIntegral_of_isChoquetIntegrable hv hf hf_int).comp hsub)
  have heq : (fun y : ℝ ↦ y * v Set.univ + ∫ z in Set.Ioi y, v {ω | z < f ω + a}) =
      fun y : ℝ ↦ a * v Set.univ +
        ((y - a) * v Set.univ + ∫ z in Set.Ioi (y - a), v {ω | z < f ω}) := by
    ext y
    have hint : ∫ z in Set.Ioi y, v {ω | z < f ω + a} =
        ∫ z in Set.Ioi (y - a), v {ω | z < f ω} := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
        ← integral_add_right_eq_self _ a]
      congr 1; ext z
      by_cases hz : y - a < z
      · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hz),
          Set.indicator_of_mem (Set.mem_Ioi.mpr (by linarith : y < z + a))]
        congr 1; ext ω; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
      · rw [Set.indicator_of_notMem (mt Set.mem_Ioi.mp hz),
          Set.indicator_of_notMem (mt Set.mem_Ioi.mp (by linarith))]
    rw [hint]; ring
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

/-- Monotonicity of `choquetIntegral` for Choquet integrable functions. -/
theorem choquetIntegral_mono_of_isChoquetIntegrable {v : Set Ω → ℝ} (hv : IsMonotoneCapacity v)
    {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf_int : IsChoquetIntegrable v f) (hg_int : IsChoquetIntegrable v g)
    (hfg : ∀ ω, f ω ≤ g ω) :
    choquetIntegral v f ≤ choquetIntegral v g := by
  obtain ⟨hf_pos, hf_neg⟩ := isChoquetIntegrable_iff.mp hf_int
  obtain ⟨hg_pos, hg_neg⟩ := isChoquetIntegrable_iff.mp hg_int
  rw [choquetIntegral_eq_strict hv hf, choquetIntegral_eq_strict hv hg]
  exact add_le_add
    (setIntegral_mono hf_pos hg_pos fun _ ↦ hv.mono (measurableSet_lt measurable_const hf)
      (measurableSet_lt measurable_const hg)
      (Set.ofPred_subset_ofPred.mpr fun ω h ↦ lt_of_lt_of_le h (hfg ω)))
    (setIntegral_mono hf_neg hg_neg fun _ ↦ sub_le_sub_right
      (hv.mono (measurableSet_lt measurable_const hf) (measurableSet_lt measurable_const hg)
        (Set.ofPred_subset_ofPred.mpr fun ω h ↦ lt_of_lt_of_le h (hfg ω))) _)

private lemma choquetIntegral_indicator_eq {v : Set Ω → ℝ} (hv : IsMonotoneCapacity v)
    {A : Set Ω} (hA : MeasurableSet A) :
    choquetIntegral v (A.indicator (1 : Ω → ℝ)) = v A := by
  rw [choquetIntegral_eq_add_intervalIntegral hv (f := A.indicator 1)
    (measurable_const.indicator hA) zero_le_one (Set.indicator_nonneg fun _ _ ↦ zero_le_one)
    (Set.indicator_le_self' fun _ _ ↦ zero_le_one), zero_mul, zero_add]
  have heq : EqOn (fun t : ℝ ↦ v {x | t ≤ A.indicator (1 : Ω → ℝ) x}) (fun _ ↦ v A)
      (Set.Ioo 0 1) := fun _ ht ↦ by
    dsimp only; congr 1; ext ω
    by_cases hω : ω ∈ A <;> simp [hω, ht.2.le, ht.1.not_ge]
  rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_set Ioo_ae_eq_Ioc.symm,
    setIntegral_congr_fun measurableSet_Ioo heq, setIntegral_const,
    Real.volume_real_Ioo_of_le zero_le_one, sub_zero, smul_eq_mul, one_mul]

omit mΩ in
private lemma sum_indicator_bdd {m : ℕ} (a : Fin m → ℝ) (ha : ∀ i, 0 ≤ a i) (A : Fin m → Set Ω) :
    ∃ M, ∀ ω, |∑ i : Fin m, a i * (A i).indicator 1 ω| ≤ M :=
  ⟨∑ i : Fin m, a i, fun ω ↦ by
    have hnn : 0 ≤ ∑ i : Fin m, a i * (A i).indicator 1 ω :=
      Finset.sum_nonneg fun i _ ↦
        mul_nonneg (ha i) (Set.indicator_nonneg (f := (1 : Ω → ℝ)) (fun _ _ ↦ zero_le_one) ω)
    rw [abs_of_nonneg hnn]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_of_le_one_right (ha i)
        (Set.indicator_le_self' (f := (1 : Ω → ℝ)) (fun _ _ ↦ zero_le_one) ω)⟩

private lemma choquetIntegral_sum_nonneg_chain {v : Set Ω → ℝ} (hv : IsMonotoneCapacity v) :
    ∀ {m : ℕ} (a : Fin m → ℝ) (A : Fin m → Set Ω),
      (∀ i, 0 ≤ a i) → (∀ i, MeasurableSet (A i)) → Monotone A →
      choquetIntegral v (fun ω ↦ ∑ i : Fin m, a i * (A i).indicator 1 ω) =
        ∑ i : Fin m, a i * v (A i) := by
  intro m
  induction m with
  | zero =>
    intro a A _ _ _
    have h0 : (fun ω ↦ ∑ i : Fin 0, a i * (A i).indicator 1 ω) = 0 := by ext ω; simp
    rw [h0, choquetIntegral_zero hv]; simp
  | succ m ih =>
    intro a A ha hA_meas hA_mono
    let f1 : Ω → ℝ := fun ω ↦ ∑ i : Fin m, a i.castSucc * (A i.castSucc).indicator 1 ω
    let f2 : Ω → ℝ := fun ω ↦ a (Fin.last m) * (A (Fin.last m)).indicator 1 ω
    have hfun : (fun ω ↦ ∑ i : Fin (m + 1), a i * (A i).indicator 1 ω) = f1 + f2 := by
      ext ω; exact Fin.sum_univ_castSucc _
    have hf1_meas : Measurable f1 := Finset.measurable_sum _ fun i _ ↦
      measurable_const.mul (measurable_const.indicator (hA_meas i.castSucc))
    have hf2_meas : Measurable f2 :=
      measurable_const.mul (measurable_const.indicator (hA_meas (Fin.last m)))
    have hf1_bdd := sum_indicator_bdd (fun i : Fin m ↦ a i.castSucc) (fun i ↦ ha i.castSucc)
      (fun i ↦ A i.castSucc)
    have hf2_bdd : ∃ M, ∀ ω, |f2 ω| ≤ M := ⟨a (Fin.last m), fun ω ↦ by
      have hnn : 0 ≤ f2 ω := mul_nonneg (ha _)
        (Set.indicator_nonneg (f := (1 : Ω → ℝ)) (fun _ _ ↦ zero_le_one) ω)
      rw [abs_of_nonneg hnn]
      exact mul_le_of_le_one_right (ha _)
        (Set.indicator_le_self' (f := (1 : Ω → ℝ)) (fun _ _ ↦ zero_le_one) ω)⟩
    have hcom : ∀ s t, 0 ≤ (f1 s - f1 t) * (f2 s - f2 t) := fun s t ↦ by
      by_cases hs : s ∈ A (Fin.last m) <;> by_cases ht : t ∈ A (Fin.last m)
      · simp [f2, hs, ht]
      · have hft : f1 t = 0 := Finset.sum_eq_zero fun i _ ↦ by
          simp [show t ∉ A i.castSucc from fun hti ↦ ht (hA_mono (Fin.le_last i.castSucc) hti)]
        have hfs : 0 ≤ f1 s := Finset.sum_nonneg fun i _ ↦
          mul_nonneg (ha _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) s)
        rw [hft, sub_zero]; exact mul_nonneg hfs (by simp [f2, hs, ht, ha (Fin.last m)])
      · have hfs : f1 s = 0 := Finset.sum_eq_zero fun i _ ↦ by
          simp [show s ∉ A i.castSucc from fun hsi ↦ hs (hA_mono (Fin.le_last i.castSucc) hsi)]
        have hft : 0 ≤ f1 t := Finset.sum_nonneg fun i _ ↦
          mul_nonneg (ha _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) t)
        rw [hfs, zero_sub]
        exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hft)
          (by simp [f2, hs, ht, ha (Fin.last m)])
      · simp [f2, hs, ht]
    have hf2_val : choquetIntegral v f2 = a (Fin.last m) * v (A (Fin.last m)) := by
      have hind_bdd : ∃ M, ∀ ω, |(A (Fin.last m)).indicator (1 : Ω → ℝ) ω| ≤ M :=
        ⟨1, fun ω ↦ by by_cases h : ω ∈ A (Fin.last m) <;> simp [h]⟩
      change choquetIntegral v (fun ω ↦ a (Fin.last m) * (A (Fin.last m)).indicator 1 ω) = _
      rw [choquetIntegral_smul_of_nonneg hv (f := (A (Fin.last m)).indicator 1)
        (measurable_const.indicator (hA_meas _)) hind_bdd (ha _),
        choquetIntegral_indicator_eq hv (hA_meas _)]
    rw [hfun, choquetIntegral_add_of_comonotone hv hf1_meas hf2_meas hf1_bdd hf2_bdd hcom,
      ih (fun i ↦ a i.castSucc) (fun i ↦ A i.castSucc) (fun i ↦ ha i.castSucc)
        (fun i ↦ hA_meas i.castSucc) (fun _ _ hij ↦ hA_mono hij), hf2_val,
      Fin.sum_univ_castSucc]

/-- Equation `(simplefcnChoquetint)`: Choquet integral of a simple function represented on an
increasing chain of measurable sets terminating at `Set.univ`. -/
theorem choquetIntegral_sum_indicator_of_chain {v : Set Ω → ℝ} (hv : IsMonotoneCapacity v)
    {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℝ) (ha : ∀ i : Fin n, i.1 < n - 1 → 0 ≤ a i)
    (A : Fin n → Set Ω) (hA_meas : ∀ i, MeasurableSet (A i)) (hA_mono : Monotone A)
    (hA_univ : A ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = Set.univ) :
    choquetIntegral v (fun ω ↦ ∑ i : Fin n, a i * (A i).indicator 1 ω) =
      ∑ i : Fin n, a i * v (A i) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
  have hlast : A (Fin.last m) = Set.univ := hA_univ
  let g : Ω → ℝ := fun ω ↦ ∑ i : Fin m, a i.castSucc * (A i.castSucc).indicator 1 ω
  have hg_meas : Measurable g := Finset.measurable_sum _ fun i _ ↦
    measurable_const.mul (measurable_const.indicator (hA_meas i.castSucc))
  have hg_bdd := sum_indicator_bdd (fun i : Fin m ↦ a i.castSucc)
    (fun i ↦ ha i.castSucc (by simp [i.isLt])) (fun i ↦ A i.castSucc)
  have hfun : (fun ω ↦ ∑ i : Fin (m + 1), a i * (A i).indicator 1 ω) =
      fun ω ↦ g ω + a (Fin.last m) := by
    ext ω; rw [Fin.sum_univ_castSucc]; simp [g, hlast]
  have hpref := choquetIntegral_sum_nonneg_chain hv (fun i : Fin m ↦ a i.castSucc)
    (fun i : Fin m ↦ A i.castSucc) (fun i ↦ ha i.castSucc (by simp [i.isLt]))
    (fun i ↦ hA_meas i.castSucc) (fun _ _ hij ↦ hA_mono hij)
  rw [hfun, choquetIntegral_add_const hv hg_meas hg_bdd (a (Fin.last m)), hpref,
    Fin.sum_univ_castSucc, hlast]

end ChoquetIntegralBridge

section NullSetsAndMonotoneConvergence

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- A measurable set `N` is a `v`-null set if `v (N ∪ A) = v A` and `v (Nᶜ ∩ A) = v A` for every
measurable set `A` (Eq. `(nullset)`). -/
def IsCapNull (v : Set Ω → ℝ) (N : Set Ω) : Prop :=
  MeasurableSet N ∧ ∀ A, MeasurableSet A → v (N ∪ A) = v A ∧ v (Nᶜ ∩ A) = v A

/-- Definitional unfolding of `IsCapNull`. -/
theorem isCapNull_def (v : Set Ω → ℝ) (N : Set Ω) :
    IsCapNull v N ↔
      MeasurableSet N ∧ ∀ A, MeasurableSet A → v (N ∪ A) = v A ∧ v (Nᶜ ∩ A) = v A :=
  Iff.rfl

/-- Logical characterization of `IsCapNull`. -/
@[simp]
theorem isCapNull_iff {v : Set Ω → ℝ} {N : Set Ω} :
    IsCapNull v N ↔
      MeasurableSet N ∧ ∀ A, MeasurableSet A → v (N ∪ A) = v A ∧ v (Nᶜ ∩ A) = v A :=
  Iff.rfl

/-- The empty set is `v`-null for any set function `v`. -/
theorem isCapNull_empty (v : Set Ω → ℝ) : IsCapNull v ∅ :=
  ⟨MeasurableSet.empty, fun A _ ↦ by simp⟩

theorem IsCapNull.measurableSet {v : Set Ω → ℝ} {N : Set Ω} (hN : IsCapNull v N) :
    MeasurableSet N := hN.1

theorem IsCapNull.union_eq {v : Set Ω → ℝ} {N : Set Ω} (hN : IsCapNull v N)
    {A : Set Ω} (hA : MeasurableSet A) : v (N ∪ A) = v A :=
  (hN.2 A hA).1

theorem IsCapNull.compl_inter_eq {v : Set Ω → ℝ} {N : Set Ω} (hN : IsCapNull v N)
    {A : Set Ω} (hA : MeasurableSet A) : v (Nᶜ ∩ A) = v A :=
  (hN.2 A hA).2

theorem IsCapNull.compl_eq_univ {v : Set Ω → ℝ} {N : Set Ω} (hN : IsCapNull v N) :
    v Nᶜ = v Set.univ := by
  simpa using hN.compl_inter_eq MeasurableSet.univ

/-- A sequence `f : ℕ → Ω → ℝ` converges `v`-almost surely to `g` if there is a `v`-null set `N`
such that `f n ω → g ω` for every `ω ∈ Nᶜ` (Eq. `(asconvergence)`). -/
def TendstoCapAE (v : Set Ω → ℝ) (f : ℕ → Ω → ℝ) (g : Ω → ℝ) : Prop :=
  ∃ N, IsCapNull v N ∧ ∀ ω ∈ Nᶜ, Tendsto (fun n ↦ f n ω) atTop (𝓝 (g ω))

/-- Definitional unfolding of `TendstoCapAE`. -/
theorem tendstoCapAE_def (v : Set Ω → ℝ) (f : ℕ → Ω → ℝ) (g : Ω → ℝ) :
    TendstoCapAE v f g ↔
      ∃ N, IsCapNull v N ∧ ∀ ω ∈ Nᶜ, Tendsto (fun n ↦ f n ω) atTop (𝓝 (g ω)) :=
  Iff.rfl

/-- Logical characterization of `TendstoCapAE`. -/
@[simp]
theorem tendstoCapAE_iff {v : Set Ω → ℝ} {f : ℕ → Ω → ℝ} {g : Ω → ℝ} :
    TendstoCapAE v f g ↔
      ∃ N, IsCapNull v N ∧ ∀ ω ∈ Nᶜ, Tendsto (fun n ↦ f n ω) atTop (𝓝 (g ω)) :=
  Iff.rfl

/-- Everywhere pointwise convergence implies `v`-almost sure convergence. -/
theorem tendstoCapAE_of_tendsto (v : Set Ω → ℝ) {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (h : ∀ ω, Tendsto (fun n ↦ f n ω) atTop (𝓝 (g ω))) : TendstoCapAE v f g :=
  ⟨∅, isCapNull_empty v, fun ω _ ↦ h ω⟩

/-- Monotonicity of `choquetIntegral` under `v`-a.e. pointwise inequality. -/
theorem choquetIntegral_mono_of_isCapNull {v : Set Ω → ℝ} (hv : IsMonotoneCapacity v)
    {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf_int : IsChoquetIntegrable v f) (hg_int : IsChoquetIntegrable v g)
    {N : Set Ω} (hN : IsCapNull v N) (hfg : ∀ ω ∈ Nᶜ, f ω ≤ g ω) :
    choquetIntegral v f ≤ choquetIntegral v g := by
  classical
  obtain ⟨hf_pos, hf_neg⟩ := isChoquetIntegrable_iff.mp hf_int
  obtain ⟨hg_pos, hg_neg⟩ := isChoquetIntegrable_iff.mp hg_int
  have hcap : ∀ z : ℝ, v {ω | z < f ω} ≤ v {ω | z < g ω} := fun z ↦ by
    have hsub : {ω | z < f ω} ⊆ N ∪ {ω | z < g ω} := fun ω hω ↦
      if hωN : ω ∈ N then Or.inl hωN else Or.inr (lt_of_lt_of_le hω (hfg ω hωN))
    have hle := hv.mono (measurableSet_lt measurable_const hf)
      (hN.measurableSet.union (measurableSet_lt measurable_const hg)) hsub
    rwa [hN.union_eq (measurableSet_lt measurable_const hg)] at hle
  rw [choquetIntegral_eq_strict hv hf, choquetIntegral_eq_strict hv hg]
  exact add_le_add (setIntegral_mono hf_pos hg_pos hcap)
    (setIntegral_mono hf_neg hg_neg fun z ↦ sub_le_sub_right (hcap z) _)

private lemma isChoquetIntegrable_max_const {v : Set Ω → ℝ} (hv : IsMonotoneCapacity v)
    {f : Ω → ℝ} (hf : Measurable f) (hf_int : IsChoquetIntegrable v f) (y₀ : ℝ) :
    IsChoquetIntegrable v (fun ω ↦ max (f ω) y₀) := by
  obtain ⟨hf_pos, hf_neg⟩ := isChoquetIntegrable_iff.mp hf_int
  have hf'_meas : Measurable (fun ω ↦ max (f ω) y₀) := hf.max measurable_const
  have hgt : ∀ z, y₀ ≤ z → {ω | z < max (f ω) y₀} = {ω | z < f ω} := fun z hz ↦ by
    ext ω; simp [lt_max_iff, hz.not_gt]
  have hlt : ∀ z, z < y₀ → v {ω | z < max (f ω) y₀} - v Set.univ = 0 := fun z hz ↦ by
    rw [show {ω | z < max (f ω) y₀} = Set.univ by ext ω; simp [lt_max_iff, hz], sub_self]
  rw [isChoquetIntegrable_iff]
  refine ⟨?_, ?_⟩
  · by_cases hy0 : y₀ ≤ 0
    · exact hf_pos.congr_fun (fun z (hz : 0 < z) ↦
        show v {ω | z < f ω} = v {ω | z < max (f ω) y₀} by rw [hgt z (hy0.trans hz.le)])
        measurableSet_Ioi
    · push Not at hy0
      rw [← Set.Ioc_union_Ioi_eq_Ioi hy0.le]
      exact (integrableOn_strict_superlevel_Ioc hv hf'_meas 0 y₀).union
        ((hf_pos.mono_set (Set.Ioi_subset_Ioi hy0.le)).congr_fun
          (fun z (hz : y₀ < z) ↦
            show v {ω | z < f ω} = v {ω | z < max (f ω) y₀} by rw [hgt z hz.le])
          measurableSet_Ioi)
  · by_cases hy0 : y₀ ≤ 0
    · rw [← Set.Iic_union_Ioc_eq_Iic hy0]
      refine IntegrableOn.union ?_ ((hf_neg.mono_set Set.Ioc_subset_Iic_self).congr_fun
        (fun z hz ↦ show v {ω | z < f ω} - v Set.univ = v {ω | z < max (f ω) y₀} - v Set.univ by
          rw [hgt z hz.1.le]) measurableSet_Ioc)
      rw [integrableOn_congr_set_ae Iio_ae_eq_Iic.symm]
      exact (integrableOn_zero (μ := volume) (s := Set.Iio y₀)).congr_fun
        (fun z (hz : z < y₀) ↦ (hlt z hz).symm) measurableSet_Iio
    · push Not at hy0
      exact (integrableOn_zero (μ := volume) (s := Set.Iic 0)).congr_fun
        (fun z (hz : z ≤ 0) ↦ (hlt z (lt_of_le_of_lt hz hy0)).symm) measurableSet_Iic

private lemma choquetIntegral_max_const_sub {v : Set Ω → ℝ} (hv : IsMonotoneCapacity v)
    {f : Ω → ℝ} (hf : Measurable f) (hf_int : IsChoquetIntegrable v f) {y₀ : ℝ} (hy₀ : y₀ ≤ 0) :
    choquetIntegral v (fun ω ↦ max (f ω) y₀) - choquetIntegral v f =
      ∫ z in Set.Iic y₀, (v Set.univ - v {ω | z < f ω}) := by
  obtain ⟨_, hf_neg⟩ := isChoquetIntegrable_iff.mp hf_int
  have h1 : choquetIntegral v (fun ω ↦ max (f ω) y₀) =
      y₀ * v Set.univ + ∫ z in Set.Ioi y₀, v {ω | z < f ω} := by
    rw [choquetIntegral_eq_of_le hv (hf.max measurable_const)
      (isChoquetIntegrable_max_const hv hf hf_int y₀) (fun _ ↦ le_max_right _ _)]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioi fun z (hz : y₀ < z) ↦
      show v {ω | z < max (f ω) y₀} = v {ω | z < f ω} by
        congr 1; ext ω; simp [lt_max_iff, hz.le.not_gt]
  have h2 := choquet_trunc_eq_of_nonpos hv hf hf_int hy₀
  have h3 := choquetIntegral_eq_strict hv hf
  have hdisj : Disjoint (Set.Iic y₀) (Set.Ioc y₀ 0) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h2.1 h1
  have hIic := setIntegral_union hdisj measurableSet_Ioc
    (hf_neg.mono_set (Set.Iic_subset_Iic.mpr hy₀)) (hf_neg.mono_set Set.Ioc_subset_Iic_self)
  rw [Set.Iic_union_Ioc_eq_Iic hy₀] at hIic
  have hneg : -(∫ z in Set.Iic y₀, (v {ω | z < f ω} - v Set.univ)) =
      ∫ z in Set.Iic y₀, (v Set.univ - v {ω | z < f ω}) := by
    rw [← integral_neg]; exact setIntegral_congr_fun measurableSet_Iic fun _ _ ↦ by ring
  linarith

private lemma tendsto_choquetIntegral_of_monotone_nonneg (hX : (generatingChains Ω).Nonempty)
    {v : Set Ω → ℝ} (hv : IsContinuousCapacity v)
    {f : ℕ → Ω → ℝ} {g : Ω → ℝ} (hf_meas : ∀ n, Measurable (f n)) (hg_meas : Measurable g)
    (hf_int : ∀ n, IsChoquetIntegrable v (f n)) (hg_int : IsChoquetIntegrable v g)
    (hf_mono : ∀ ω, Monotone (fun n ↦ f n ω)) (hconv : TendstoCapAE v f g)
    (hf0 : ∀ ω, 0 ≤ f 0 ω) :
    Tendsto (fun n ↦ choquetIntegral v (f n)) atTop (𝓝 (choquetIntegral v g)) := by
  have hvm := hv.isMonotoneCapacity
  obtain ⟨hupper, _⟩ := isUpperContinuous_and_isLowerContinuous_of_continuous hX hv
  rw [isUpperContinuous_iff] at hupper
  obtain ⟨N, hN, hN_lim⟩ := hconv
  have hg_nonneg_Nc : ∀ ω ∈ Nᶜ, 0 ≤ g ω := fun ω hω ↦ ge_of_tendsto (hN_lim ω hω)
    (Eventually.of_forall fun n ↦ le_trans (hf0 ω) (hf_mono ω (Nat.zero_le n)))
  have hf_eq : ∀ n, choquetIntegral v (f n) = ∫ z in Set.Ioi (0 : ℝ), v {ω | z < f n ω} :=
    fun n ↦ choquetIntegral_eq_strict_of_nonneg hvm (hf_meas n)
      fun ω ↦ le_trans (hf0 ω) (hf_mono ω (Nat.zero_le n))
  have hg_eq : choquetIntegral v g = ∫ z in Set.Ioi (0 : ℝ), v {ω | z < g ω} := by
    rw [choquetIntegral_eq_strict hvm hg_meas]
    have hIic : ∫ z in Set.Iic (0 : ℝ), (v {ω | z < g ω} - v Set.univ) = 0 := by
      rw [setIntegral_congr_set Iio_ae_eq_Iic.symm]
      refine setIntegral_eq_zero_of_forall_eq_zero fun z (hz : z < 0) ↦ ?_
      have h1 : v Set.univ ≤ v {ω | z < g ω} := by
        rw [← hN.compl_eq_univ]
        exact hvm.mono hN.measurableSet.compl (measurableSet_lt measurable_const hg_meas)
          fun ω hω ↦ lt_of_lt_of_le hz (hg_nonneg_Nc ω hω)
      have h2 : v {ω | z < g ω} ≤ v Set.univ :=
        hvm.mono (measurableSet_lt measurable_const hg_meas) MeasurableSet.univ (Set.subset_univ _)
      linarith [le_antisymm h2 h1]
    rw [hIic, add_zero]
  have hpt : ∀ z : ℝ, Tendsto (fun n ↦ v {ω | z < f n ω}) atTop (𝓝 (v {ω | z < g ω})) := by
    intro z
    let C : ℕ → Set Ω := fun n ↦ {ω | z < f n ω}
    have hC_meas : ∀ n, MeasurableSet (C n) := fun n ↦ measurableSet_lt measurable_const (hf_meas n)
    have htend_U := hupper C hC_meas fun _ _ hij _ hω ↦ lt_of_lt_of_le hω (hf_mono _ hij)
    have hsub1 : Nᶜ ∩ (⋃ n, C n) ⊆ {ω | z < g ω} := by
      rintro ω ⟨hωN, hU⟩
      rcases Set.mem_iUnion.mp hU with ⟨n, hn⟩
      exact lt_of_lt_of_le hn (ge_of_tendsto (hN_lim ω hωN)
        ((eventually_ge_atTop n).mono fun _ hm ↦ hf_mono ω hm))
    have hsub2 : {ω | z < g ω} ⊆ N ∪ ⋃ n, C n := fun ω hω ↦ by
      by_cases hωN : ω ∈ N
      · exact Or.inl hωN
      · obtain ⟨n, hn⟩ := ((hN_lim ω hωN).eventually (eventually_gt_nhds hω)).exists
        exact Or.inr (Set.mem_iUnion.mpr ⟨n, hn⟩)
    have hU_meas : MeasurableSet (⋃ n, C n) := MeasurableSet.iUnion hC_meas
    have hle1 : v (⋃ n, C n) ≤ v {ω | z < g ω} := by
      rw [← hN.compl_inter_eq hU_meas]
      exact hvm.mono (hN.measurableSet.compl.inter hU_meas)
        (measurableSet_lt measurable_const hg_meas) hsub1
    have hle2 : v {ω | z < g ω} ≤ v (⋃ n, C n) := by
      rw [← hN.union_eq hU_meas]
      exact hvm.mono (measurableSet_lt measurable_const hg_meas)
        (hN.measurableSet.union hU_meas) hsub2
    rwa [← le_antisymm hle2 hle1] at htend_U
  simp_rw [hf_eq, hg_eq]
  refine integral_tendsto_of_tendsto_of_monotone (fun n ↦ (isChoquetIntegrable_iff.mp (hf_int n)).1)
    (isChoquetIntegrable_iff.mp hg_int).1 ?_ (ae_of_all _ hpt)
  exact ae_of_all _ fun z _ _ hij ↦ hvm.mono (measurableSet_lt measurable_const (hf_meas _))
    (measurableSet_lt measurable_const (hf_meas _)) fun ω hω ↦ lt_of_lt_of_le hω (hf_mono ω hij)

private lemma tendsto_choquetIntegral_of_monotone_bdd_below (hX : (generatingChains Ω).Nonempty)
    {v : Set Ω → ℝ} (hv : IsContinuousCapacity v)
    {f : ℕ → Ω → ℝ} {g : Ω → ℝ} (hf_meas : ∀ n, Measurable (f n)) (hg_meas : Measurable g)
    (hf_int : ∀ n, IsChoquetIntegrable v (f n)) (hg_int : IsChoquetIntegrable v g)
    (hf_mono : ∀ ω, Monotone (fun n ↦ f n ω)) (hconv : TendstoCapAE v f g)
    {y₀ : ℝ} (hy₀ : ∀ ω, y₀ ≤ f 0 ω) :
    Tendsto (fun n ↦ choquetIntegral v (f n)) atTop (𝓝 (choquetIntegral v g)) := by
  have hvm := hv.isMonotoneCapacity
  let f' : ℕ → Ω → ℝ := fun n ω ↦ f n ω + (-y₀)
  let g' : Ω → ℝ := fun ω ↦ g ω + (-y₀)
  have hconv' : TendstoCapAE v f' g' := by
    obtain ⟨N, hN, hlim⟩ := hconv
    exact ⟨N, hN, fun ω hω ↦ (hlim ω hω).add tendsto_const_nhds⟩
  have htend := tendsto_choquetIntegral_of_monotone_nonneg hX hv
    (fun n ↦ (hf_meas n).add_const (-y₀)) (hg_meas.add_const (-y₀))
    (fun n ↦ isChoquetIntegrable_add_const hvm (hf_meas n) (hf_int n) (-y₀))
    (isChoquetIntegrable_add_const hvm hg_meas hg_int (-y₀))
    (fun ω _ _ hij ↦ by dsimp only [f']; linarith [hf_mono ω hij])
    hconv' (fun ω ↦ by linarith [hy₀ ω])
  have heq_f : ∀ n, choquetIntegral v (f n) = choquetIntegral v (f' n) + y₀ * v Set.univ :=
    fun n ↦ by
      have h := choquetIntegral_add_const_of_isChoquetIntegrable hvm (hf_meas n) (hf_int n) (-y₀)
      change choquetIntegral v (f' n) = (-y₀) * v Set.univ + choquetIntegral v (f n) at h
      linarith
  have heq_g : choquetIntegral v g = choquetIntegral v g' + y₀ * v Set.univ := by
    have h := choquetIntegral_add_const_of_isChoquetIntegrable hvm hg_meas hg_int (-y₀)
    change choquetIntegral v g' = (-y₀) * v Set.univ + choquetIntegral v g at h
    linarith
  simp_rw [heq_f, heq_g]
  exact htend.add tendsto_const_nhds

/-- **Theorem 3.1** (`\thma{monconvthm}`): Monotone convergence theorem for Choquet integrals
with respect to a continuous monotone capacity. -/
theorem tendsto_choquetIntegral_of_monotone (hX : (generatingChains Ω).Nonempty)
    {v : Set Ω → ℝ} (hv : IsContinuousCapacity v)
    (f : ℕ → Ω → ℝ) (g : Ω → ℝ) (hf_meas : ∀ n, Measurable (f n)) (hg_meas : Measurable g)
    (hf_int : ∀ n, IsChoquetIntegrable v (f n)) (hg_int : IsChoquetIntegrable v g)
    (hf_mono : ∀ ω, Monotone (fun n ↦ f n ω)) (hconv : TendstoCapAE v f g) :
    Tendsto (fun n ↦ choquetIntegral v (f n)) atTop (𝓝 (choquetIntegral v g)) := by
  have hvm := hv.isMonotoneCapacity
  rw [Metric.tendsto_atTop]
  intro δ hδ
  let ε : ℝ := δ / 3
  have hε : 0 < ε := by positivity
  have h3ε : 3 * ε = δ := by dsimp only [ε]; ring
  have htend_y := tendsto_choquetIntegral_of_isChoquetIntegrable hvm (hf_meas 0) (hf_int 0)
  have hev : ∀ᶠ y : ℝ in atBot,
      y ≤ 0 ∧ y * v Set.univ + ∫ z in Set.Ioi y, v {ω | z < f 0 ω} ≤
        choquetIntegral v (f 0) + ε := by
    filter_upwards [eventually_le_atBot (0 : ℝ),
      htend_y.eventually (Metric.ball_mem_nhds _ hε)] with y hy hy_ball
    exact ⟨hy, by linarith [(abs_lt.mp (Metric.mem_ball.mp hy_ball)).2]⟩
  obtain ⟨y₀, hy₀_nonpos, hy₀_le⟩ := hev.exists
  let f' : ℕ → Ω → ℝ := fun n ω ↦ max (f n ω) y₀
  let g' : Ω → ℝ := fun ω ↦ max (g ω) y₀
  have hf'_meas : ∀ n, Measurable (f' n) := fun n ↦ (hf_meas n).max measurable_const
  have hg'_meas : Measurable g' := hg_meas.max measurable_const
  have hf'_int : ∀ n, IsChoquetIntegrable v (f' n) := fun n ↦
    isChoquetIntegrable_max_const hvm (hf_meas n) (hf_int n) y₀
  have hg'_int : IsChoquetIntegrable v g' := isChoquetIntegrable_max_const hvm hg_meas hg_int y₀
  obtain ⟨N, hN, hN_lim⟩ := hconv
  have htend' := tendsto_choquetIntegral_of_monotone_bdd_below hX hv hf'_meas hg'_meas
    hf'_int hg'_int (fun ω _ _ hij ↦ max_le_max_right y₀ (hf_mono ω hij))
    ⟨N, hN, fun ω hω ↦ (hN_lim ω hω).max tendsto_const_nhds⟩ (fun _ ↦ le_max_right _ _)
  have hdiff0 : choquetIntegral v (f' 0) - choquetIntegral v (f 0) ≤ ε := by
    rw [choquetIntegral_eq_of_le hvm (hf'_meas 0) (hf'_int 0) (fun _ ↦ le_max_right _ _)]
    have heq : (∫ z in Set.Ioi y₀, v {ω | z < f' 0 ω}) = ∫ z in Set.Ioi y₀, v {ω | z < f 0 ω} :=
      setIntegral_congr_fun measurableSet_Ioi fun z (hz : y₀ < z) ↦
        show v {ω | z < f' 0 ω} = v {ω | z < f 0 ω} by
          congr 1; ext ω; simp [f', lt_max_iff, hz.le.not_gt]
    rw [heq]; linarith
  have hdiff_n : ∀ n, choquetIntegral v (f' n) - choquetIntegral v (f n) ≤ ε := fun n ↦ by
    rw [choquetIntegral_max_const_sub hvm (hf_meas n) (hf_int n) hy₀_nonpos]
    refine le_trans ?_ hdiff0
    rw [choquetIntegral_max_const_sub hvm (hf_meas 0) (hf_int 0) hy₀_nonpos]
    have hsub_eq (k : ℕ) : (fun z : ℝ ↦ v Set.univ - v {ω | z < f k ω}) =
        -(fun z : ℝ ↦ v {ω | z < f k ω} - v Set.univ) := by ext z; simp
    rw [hsub_eq n, hsub_eq 0]
    refine setIntegral_mono
      ((isChoquetIntegrable_iff.mp (hf_int n)).2.mono_set (Set.Iic_subset_Iic.mpr hy₀_nonpos)).neg
      ((isChoquetIntegrable_iff.mp (hf_int 0)).2.mono_set (Set.Iic_subset_Iic.mpr hy₀_nonpos)).neg
      fun z ↦ ?_
    have hle := hvm.mono (measurableSet_lt (measurable_const (a := z)) (hf_meas 0))
      (measurableSet_lt (measurable_const (a := z)) (hf_meas n))
      fun ω hω ↦ lt_of_lt_of_le hω (hf_mono ω (Nat.zero_le n))
    simp only [Pi.neg_apply]; linarith
  have hg_le_g' : choquetIntegral v g ≤ choquetIntegral v g' :=
    choquetIntegral_mono_of_isChoquetIntegrable hvm hg_meas hg'_meas hg_int hg'_int
      fun _ ↦ le_max_left _ _
  have hfn_le_g : ∀ n, choquetIntegral v (f n) ≤ choquetIntegral v g := fun n ↦
    choquetIntegral_mono_of_isCapNull hvm (hf_meas n) hg_meas (hf_int n) hg_int hN
      fun ω hω ↦ ge_of_tendsto (hN_lim ω hω)
        ((eventually_ge_atTop n).mono fun _ hm ↦ hf_mono ω hm)
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp htend') ε hε
  refine ⟨K, fun n hn ↦ ?_⟩
  have hball := hK n hn
  rw [Real.dist_eq] at hball ⊢
  have hlow : choquetIntegral v g' - ε < choquetIntegral v (f' n) := by
    linarith [(abs_lt.mp hball).1]
  have hdn := hdiff_n n
  have hup := hfn_le_g n
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

end NullSetsAndMonotoneConvergence

section DyadicApproxPure

variable {Ω : Type*}

/-- Dyadic simple function approximation `f_k` of a function `f` (Eq. `(simplfcnapp)`). -/
noncomputable def dyadicSimpleApprox (f : Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  (∑ i : Fin (k * 2 ^ k),
    ((2 : ℝ)⁻¹ ^ k * (i.1 : ℝ)) *
      {ω' : Ω | (2 : ℝ)⁻¹ ^ k * (i.1 : ℝ) < f ω' ∧
        f ω' ≤ (2 : ℝ)⁻¹ ^ k * ((i.1 : ℝ) + 1)}.indicator (fun _ ↦ (1 : ℝ)) ω) +
  (k : ℝ) * {ω' : Ω | (k : ℝ) < f ω'}.indicator (fun _ ↦ (1 : ℝ)) ω

/-- Definitional unfolding of `dyadicSimpleApprox`. -/
theorem dyadicSimpleApprox_def (f : Ω → ℝ) (k : ℕ) (ω : Ω) :
    dyadicSimpleApprox f k ω =
      (∑ i : Fin (k * 2 ^ k),
        ((2 : ℝ)⁻¹ ^ k * (i.1 : ℝ)) *
          {ω' : Ω | (2 : ℝ)⁻¹ ^ k * (i.1 : ℝ) < f ω' ∧
            f ω' ≤ (2 : ℝ)⁻¹ ^ k * ((i.1 : ℝ) + 1)}.indicator (fun _ ↦ (1 : ℝ)) ω) +
      (k : ℝ) * {ω' : Ω | (k : ℝ) < f ω'}.indicator (fun _ ↦ (1 : ℝ)) ω := by
  rfl

/-- Nonnegativity of `dyadicSimpleApprox`. -/
theorem dyadicSimpleApprox_nonneg (f : Ω → ℝ) (k : ℕ) (ω : Ω) :
    0 ≤ dyadicSimpleApprox f k ω :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity)
    (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω))
    (mul_nonneg (Nat.cast_nonneg _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω))

private lemma dyadic_cancel {k : ℕ} (x : ℝ) : (2 : ℝ)⁻¹ ^ k * ((2 : ℝ) ^ k * x) = x := by
  rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow, one_mul]

private lemma dyadicSimpleApprox_eq_zero_of_nonpos {f : Ω → ℝ} {k : ℕ} {ω : Ω} (hfω : f ω ≤ 0) :
    dyadicSimpleApprox f k ω = 0 := by
  have hnot_gt : ω ∉ {ω' : Ω | (k : ℝ) < f ω'} :=
    not_lt.mpr (le_trans hfω (Nat.cast_nonneg k))
  have hsum : (∑ i : Fin (k * 2 ^ k), ((2 : ℝ)⁻¹ ^ k * (i.1 : ℝ)) *
      {ω' : Ω | (2 : ℝ)⁻¹ ^ k * (i.1 : ℝ) < f ω' ∧
        f ω' ≤ (2 : ℝ)⁻¹ ^ k * ((i.1 : ℝ) + 1)}.indicator (fun _ ↦ (1 : ℝ)) ω) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      have hi : ω ∉ {ω' : Ω | (2 : ℝ)⁻¹ ^ k * (i.1 : ℝ) < f ω' ∧
          f ω' ≤ (2 : ℝ)⁻¹ ^ k * ((i.1 : ℝ) + 1)} := fun h ↦ by
        rw [Set.mem_ofPred_eq] at h
        linarith [show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ k * (i.1 : ℝ) by positivity, h.1]
      rw [Set.indicator_of_notMem hi, mul_zero]
  rw [dyadicSimpleApprox, hsum, Set.indicator_of_notMem hnot_gt, mul_zero, add_zero]

private lemma dyadicSimpleApprox_eq_k_of_gt {f : Ω → ℝ} {k : ℕ} {ω : Ω} (hk : (k : ℝ) < f ω) :
    dyadicSimpleApprox f k ω = k := by
  have hsum : (∑ i : Fin (k * 2 ^ k), ((2 : ℝ)⁻¹ ^ k * (i.1 : ℝ)) *
      {ω' : Ω | (2 : ℝ)⁻¹ ^ k * (i.1 : ℝ) < f ω' ∧
        f ω' ≤ (2 : ℝ)⁻¹ ^ k * ((i.1 : ℝ) + 1)}.indicator (fun _ ↦ (1 : ℝ)) ω) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      have hi : ω ∉ {ω' : Ω | (2 : ℝ)⁻¹ ^ k * (i.1 : ℝ) < f ω' ∧
          f ω' ≤ (2 : ℝ)⁻¹ ^ k * ((i.1 : ℝ) + 1)} := fun h ↦ by
        rw [Set.mem_ofPred_eq] at h
        have hle : (i.1 : ℝ) + 1 ≤ (k : ℝ) * (2 : ℝ) ^ k := by exact_mod_cast Nat.succ_le_of_lt i.2
        have hbd : (2 : ℝ)⁻¹ ^ k * ((i.1 : ℝ) + 1) ≤ k := by
          calc (2 : ℝ)⁻¹ ^ k * ((i.1 : ℝ) + 1)
              ≤ (2 : ℝ)⁻¹ ^ k * ((2 : ℝ) ^ k * (k : ℝ)) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            _ = (k : ℝ) := dyadic_cancel (k : ℝ)
        linarith [h.2]
      rw [Set.indicator_of_notMem hi, mul_zero]
  rw [dyadicSimpleApprox, hsum,
    Set.indicator_of_mem (show ω ∈ {ω' : Ω | (k : ℝ) < f ω'} from hk), mul_one, zero_add]

private lemma dyadicSimpleApprox_cases_mid {f : Ω → ℝ} {k : ℕ} {ω : Ω}
    (hf0 : 0 < f ω) (hfk : f ω ≤ k) :
    ∃ i : Fin (k * 2 ^ k), (2 : ℝ)⁻¹ ^ k * (i.1 : ℝ) < f ω ∧
      f ω ≤ (2 : ℝ)⁻¹ ^ k * ((i.1 : ℝ) + 1) ∧
      dyadicSimpleApprox f k ω = (2 : ℝ)⁻¹ ^ k * (i.1 : ℝ) := by
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  let m : ℕ := Nat.ceil ((2 : ℝ) ^ k * f ω)
  have hm_pos : 1 ≤ m := Nat.ceil_pos.mpr (mul_pos h2k_pos hf0)
  have hm_le : m ≤ k * 2 ^ k := by
    refine Nat.ceil_le.mpr ?_; push_cast; rw [mul_comm (k : ℝ)]
    exact mul_le_mul_of_nonneg_left hfk h2k_pos.le
  let i₀ : Fin (k * 2 ^ k) := ⟨m - 1, by omega⟩
  have h_lt : (2 : ℝ)⁻¹ ^ k * (i₀.1 : ℝ) < f ω := by
    have hcast : ((m - 1 : ℕ) : ℝ) < (2 : ℝ) ^ k * f ω := by
      by_contra hle; push Not at hle; have hcm := Nat.ceil_le.mpr hle; omega
    have hinv := mul_lt_mul_of_pos_left hcast (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k)
    rwa [dyadic_cancel (f ω)] at hinv
  have h_le : f ω ≤ (2 : ℝ)⁻¹ ^ k * ((i₀.1 : ℝ) + 1) := by
    have hm_eq : (i₀.1 : ℝ) + 1 = (m : ℝ) := by
      dsimp only [i₀]; rw [Nat.cast_sub hm_pos, Nat.cast_one]; ring
    have hinv := mul_le_mul_of_nonneg_left (Nat.le_ceil ((2 : ℝ) ^ k * f ω))
      (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ k)
    rwa [dyadic_cancel (f ω), ← hm_eq] at hinv
  refine ⟨i₀, h_lt, h_le, ?_⟩
  have huniq : ∀ j : Fin (k * 2 ^ k), j ≠ i₀ →
      ω ∉ {ω' : Ω | (2 : ℝ)⁻¹ ^ k * (j.1 : ℝ) < f ω' ∧
        f ω' ≤ (2 : ℝ)⁻¹ ^ k * ((j.1 : ℝ) + 1)} := by
    intro j hj hmem
    rw [Set.mem_ofPred_eq] at hmem
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with hlt | hgt
    · have h1 : (j.1 : ℝ) + 1 ≤ (i₀.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ k)
      linarith [hmem.2]
    · have h1 : (i₀.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ k)
      linarith [hmem.1]
  have hsum : (∑ j : Fin (k * 2 ^ k), ((2 : ℝ)⁻¹ ^ k * (j.1 : ℝ)) *
      {ω' : Ω | (2 : ℝ)⁻¹ ^ k * (j.1 : ℝ) < f ω' ∧
        f ω' ≤ (2 : ℝ)⁻¹ ^ k * ((j.1 : ℝ) + 1)}.indicator (fun _ ↦ (1 : ℝ)) ω) =
      (2 : ℝ)⁻¹ ^ k * (i₀.1 : ℝ) := by
    rw [Finset.sum_eq_single i₀]
    · rw [Set.indicator_of_mem (Set.mem_ofPred_eq.mpr ⟨h_lt, h_le⟩), mul_one]
    · intro j _ hj; rw [Set.indicator_of_notMem (huniq j hj), mul_zero]
    · intro hi0; exact absurd (Finset.mem_univ i₀) hi0
  rw [dyadicSimpleApprox, hsum, Set.indicator_of_notMem (not_lt.mpr hfk), mul_zero, add_zero]

/-- When `0 ≤ f ω`, `dyadicSimpleApprox f k ω ≤ f ω`. -/
theorem dyadicSimpleApprox_le_self {f : Ω → ℝ} {k : ℕ} {ω : Ω} (hf0 : 0 ≤ f ω) :
    dyadicSimpleApprox f k ω ≤ f ω := by
  by_cases hgt : (k : ℝ) < f ω
  · rw [dyadicSimpleApprox_eq_k_of_gt hgt]; exact hgt.le
  · push Not at hgt
    rcases eq_or_lt_of_le hf0 with h0 | hpos
    · rw [dyadicSimpleApprox_eq_zero_of_nonpos (le_of_eq h0.symm), ← h0]
    · obtain ⟨_, hlt, _, heq⟩ := dyadicSimpleApprox_cases_mid hpos hgt
      rw [heq]; exact hlt.le

private lemma dyadicSimpleApprox_abs_le (f : Ω → ℝ) (k : ℕ) (ω : Ω) :
    |dyadicSimpleApprox f k ω| ≤ k := by
  rw [abs_of_nonneg (dyadicSimpleApprox_nonneg f k ω)]
  by_cases hf0 : f ω ≤ 0
  · rw [dyadicSimpleApprox_eq_zero_of_nonpos hf0]; exact Nat.cast_nonneg k
  push Not at hf0
  by_cases hgt : (k : ℝ) < f ω
  · rw [dyadicSimpleApprox_eq_k_of_gt hgt]
  · exact le_trans (dyadicSimpleApprox_le_self hf0.le) (not_lt.mp hgt)

/-- `dyadicSimpleApprox` is monotone nondecreasing in `k`. -/
theorem monotone_dyadicSimpleApprox (f : Ω → ℝ) (ω : Ω) :
    Monotone (fun k ↦ dyadicSimpleApprox f k ω) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  by_cases hf0 : f ω ≤ 0
  · rw [dyadicSimpleApprox_eq_zero_of_nonpos hf0, dyadicSimpleApprox_eq_zero_of_nonpos hf0]
  push Not at hf0
  have hstep : ∀ m : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) * (m : ℝ) < f ω →
      f ω ≤ ((k + 1 : ℕ) : ℝ) → (2 : ℝ)⁻¹ ^ (k + 1) * (m : ℝ) ≤
        dyadicSimpleApprox f (k + 1) ω := fun m hm hfk1 ↦ by
    obtain ⟨j, _, hj_le, hj_eq⟩ := dyadicSimpleApprox_cases_mid hf0 hfk1
    rw [hj_eq]
    have hlt_nat : m < j.1 + 1 := by
      exact_mod_cast lt_of_mul_lt_mul_left (lt_of_lt_of_le hm hj_le) (by positivity)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.lt_succ_iff.mp hlt_nat) (by positivity)
  by_cases hfk : f ω ≤ k
  · obtain ⟨i, hi_lt, _, hi_eq⟩ := dyadicSimpleApprox_cases_mid hf0 hfk
    rw [hi_eq, show (2 : ℝ)⁻¹ ^ k * (i.1 : ℝ) = (2 : ℝ)⁻¹ ^ (k + 1) * ((2 * i.1 : ℕ) : ℝ) by
      rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat]; ring]
    exact hstep _ (by rw [← show (2 : ℝ)⁻¹ ^ k * (i.1 : ℝ) =
      (2 : ℝ)⁻¹ ^ (k + 1) * ((2 * i.1 : ℕ) : ℝ) by
        rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat]; ring]; exact hi_lt)
      (by push_cast; linarith)
  · push Not at hfk
    rw [dyadicSimpleApprox_eq_k_of_gt hfk]
    by_cases hfk1 : f ω ≤ ((k + 1 : ℕ) : ℝ)
    · have hpow : (k : ℝ) = (2 : ℝ)⁻¹ ^ (k + 1) * ((k * 2 ^ (k + 1) : ℕ) : ℝ) := by
        push_cast; rw [mul_comm (k : ℝ), dyadic_cancel]
      rw [hpow]; exact hstep _ (by rwa [← hpow]) hfk1
    · push Not at hfk1
      rw [dyadicSimpleApprox_eq_k_of_gt hfk1]; exact_mod_cast Nat.le_succ k

/-- Pointwise convergence of `dyadicSimpleApprox f k ω` to `f ω` when `0 ≤ f ω`. -/
theorem tendsto_dyadicSimpleApprox {f : Ω → ℝ} {ω : Ω} (hf0 : 0 ≤ f ω) :
    Tendsto (fun k ↦ dyadicSimpleApprox f k ω) atTop (𝓝 (f ω)) := by
  rcases eq_or_lt_of_le hf0 with h0 | hpos
  · have hconst : (fun k ↦ dyadicSimpleApprox f k ω) = fun _ ↦ (0 : ℝ) := by
      ext k; exact dyadicSimpleApprox_eq_zero_of_nonpos (le_of_eq h0.symm)
    rw [hconst, ← h0]; exact tendsto_const_nhds
  · have hev : ∀ᶠ k : ℕ in atTop,
        f ω - (2 : ℝ)⁻¹ ^ k ≤ dyadicSimpleApprox f k ω ∧ dyadicSimpleApprox f k ω ≤ f ω := by
      filter_upwards [eventually_ge_atTop (Nat.ceil (f ω))] with k hk
      obtain ⟨i, _, hi_le, hi_eq⟩ := dyadicSimpleApprox_cases_mid hpos
        (le_trans (Nat.le_ceil _) (by exact_mod_cast hk))
      refine ⟨?_, dyadicSimpleApprox_le_self hf0⟩
      rw [hi_eq]; linarith [show (2 : ℝ)⁻¹ ^ k * ((i.1 : ℝ) + 1) =
        (2 : ℝ)⁻¹ ^ k * (i.1 : ℝ) + (2 : ℝ)⁻¹ ^ k by ring]
    have hpow : Tendsto (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hlow := (tendsto_const_nhds (x := f ω)).sub hpow
    rw [sub_zero] at hlow
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
      (hev.mono fun _ h ↦ h.1) (hev.mono fun _ h ↦ h.2)

private lemma sum_fin_tail_ite (N : ℕ) (c : ℝ) :
    ∀ j : ℕ, j ≤ N → (∑ r : Fin N, if N - r.1 ≤ j then c else 0) = (j : ℝ) * c := by
  intro j
  induction j with
  | zero =>
    intro _
    rw [Nat.cast_zero, zero_mul]
    exact Finset.sum_eq_zero fun r _ ↦ ite_eq_right (Nat.not_le.mpr (Nat.sub_pos_of_lt r.isLt))
  | succ j ih =>
    intro hj
    let r₀ : Fin N := ⟨N - (j + 1), by omega⟩
    have hr₀ : N - r₀.1 = j + 1 := by dsimp only [r₀]; omega
    have hsplit : ∀ r : Fin N, (if N - r.1 ≤ j + 1 then c else 0) =
        (if N - r.1 ≤ j then c else 0) + (if r = r₀ then c else 0) := fun r ↦ by
      by_cases h1 : N - r.1 ≤ j
      · have hne : r ≠ r₀ := fun heq ↦ by rw [heq, hr₀] at h1; omega
        simp [h1, Nat.le_succ_of_le h1, hne]
      · by_cases heq : r = r₀
        · subst heq; simp [hr₀]
        · have hne' : r.1 ≠ r₀.1 := Fin.val_ne_of_ne heq
          have h2 : ¬ (N - r.1 ≤ j + 1) := by dsimp only [r₀] at hne'; omega
          simp [h1, h2, heq]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      ih (Nat.le_of_succ_le hj), Nat.cast_succ]
    ring

/-- Representation of `dyadicSimpleApprox` as a positive linear combination of indicators along an
increasing chain of superlevel sets. -/
theorem dyadicSimpleApprox_eq_sum_chain (f : Ω → ℝ) (k : ℕ) (ω : Ω) :
    dyadicSimpleApprox f k ω =
      ∑ r : Fin (k * 2 ^ k), (2 : ℝ)⁻¹ ^ k *
        {ω' : Ω | ((k * 2 ^ k - r.1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ k < f ω'}.indicator 1 ω := by
  let N := k * 2 ^ k
  change dyadicSimpleApprox f k ω =
    ∑ r : Fin N, (2 : ℝ)⁻¹ ^ k *
      {ω' : Ω | ((N - r.1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ k < f ω'}.indicator 1 ω
  have hite : ∀ r : Fin N,
      (2 : ℝ)⁻¹ ^ k * {ω' : Ω | ((N - r.1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ k < f ω'}.indicator 1 ω =
        if ((N - r.1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ k < f ω then (2 : ℝ)⁻¹ ^ k else 0 := fun r ↦ by
    by_cases hmem : ((N - r.1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ k < f ω
    · have hmem' : ω ∈ {ω' : Ω | ((N - r.1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ k < f ω'} := hmem
      rw [Set.indicator_of_mem hmem', Pi.one_apply, mul_one, ite_eq_left hmem]
    · have hmem' : ω ∉ {ω' : Ω | ((N - r.1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ k < f ω'} := hmem
      rw [Set.indicator_of_notMem hmem', mul_zero, ite_eq_right hmem]
  simp_rw [hite]
  by_cases hf0 : f ω ≤ 0
  · rw [dyadicSimpleApprox_eq_zero_of_nonpos hf0]
    symm; refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hpos : (0 : ℝ) < ((N - r.1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ k := by
      have := Nat.sub_pos_of_lt r.isLt; positivity
    exact ite_eq_right (not_lt.mpr (le_trans hf0 hpos.le))
  push Not at hf0
  by_cases hfk : f ω ≤ k
  · obtain ⟨i, hi_lt, hi_le, hi_eq⟩ := dyadicSimpleApprox_cases_mid hf0 hfk
    rw [hi_eq]
    have hiff : ∀ r : Fin N,
        (((N - r.1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ k < f ω) ↔ N - r.1 ≤ i.1 := fun r ↦ by
      constructor
      · intro h; by_contra hnot; push Not at hnot
        have h1 : (i.1 : ℝ) + 1 ≤ ((N - r.1 : ℕ) : ℝ) := by exact_mod_cast hnot
        linarith [mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ k)]
      · intro h
        have h1 : ((N - r.1 : ℕ) : ℝ) ≤ (i.1 : ℝ) := by exact_mod_cast h
        linarith [mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ k)]
    simp_rw [hiff]
    rw [sum_fin_tail_ite N ((2 : ℝ)⁻¹ ^ k) i.1 i.isLt.le, mul_comm]
  · push Not at hfk
    rw [dyadicSimpleApprox_eq_k_of_gt hfk]
    have hall : ∀ r : Fin N, ((N - r.1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ k < f ω := fun r ↦ by
      have h1 : ((N - r.1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N r.1
      have h2 : (N : ℝ) * (2 : ℝ)⁻¹ ^ k = (k : ℝ) := by
        dsimp only [N]; push_cast; rw [mul_comm, mul_comm (k : ℝ), dyadic_cancel]
      linarith [mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ k)]
    rw [Finset.sum_congr rfl fun r _ ↦ ite_eq_left (hall r), Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul]
    dsimp only [N]; push_cast; rw [mul_comm, mul_comm (k : ℝ), dyadic_cancel]

end DyadicApproxPure

section DyadicApproxAndRepresentation

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- Measurability of `dyadicSimpleApprox`. -/
theorem measurable_dyadicSimpleApprox {f : Ω → ℝ} (hf : Measurable f) (k : ℕ) :
    Measurable (dyadicSimpleApprox f k) := by
  unfold dyadicSimpleApprox
  exact Measurable.add (Finset.measurable_sum Finset.univ fun _ _ ↦
    measurable_const.mul (measurable_const.indicator
      ((measurableSet_lt measurable_const hf).inter (measurableSet_le hf measurable_const))))
    (measurable_const.mul (measurable_const.indicator (measurableSet_lt measurable_const hf)))

private lemma measurableSet_dyadic_level {f : Ω → ℝ} (hf : Measurable f) (k : ℕ)
    (r : Fin (k * 2 ^ k)) :
    MeasurableSet {ω' : Ω | ((k * 2 ^ k - r.1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ k < f ω'} :=
  measurableSet_lt measurable_const hf

omit mΩ in
private lemma monotone_dyadic_level (f : Ω → ℝ) (k : ℕ) :
    Monotone (fun r : Fin (k * 2 ^ k) ↦
      {ω' : Ω | ((k * 2 ^ k - r.1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ k < f ω'}) := fun r₁ r₂ hr ω hω ↦ by
  have hle : ((k * 2 ^ k - r₂.1 : ℕ) : ℝ) ≤ ((k * 2 ^ k - r₁.1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_le_sub_left hr (k * 2 ^ k)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle (by positivity)) hω

/-- Chain Choquet integral formula for `dyadicSimpleApprox`. -/
theorem choquetIntegral_dyadicSimpleApprox {v : Set Ω → ℝ} (hv : IsMonotoneCapacity v)
    {f : Ω → ℝ} (hf : Measurable f) (k : ℕ) :
    choquetIntegral v (dyadicSimpleApprox f k) =
      ∑ r : Fin (k * 2 ^ k), (2 : ℝ)⁻¹ ^ k *
        v {ω' : Ω | ((k * 2 ^ k - r.1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ k < f ω'} := by
  rw [show dyadicSimpleApprox f k = fun ω ↦ ∑ r : Fin (k * 2 ^ k), (2 : ℝ)⁻¹ ^ k *
      {ω' : Ω | ((k * 2 ^ k - r.1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ k < f ω'}.indicator 1 ω from
    funext (dyadicSimpleApprox_eq_sum_chain f k)]
  exact choquetIntegral_sum_nonneg_chain hv _ _ (fun _ ↦ by positivity)
    (measurableSet_dyadic_level hf k) (monotone_dyadic_level f k)

/-- Convergence of `choquetIntegral v (dyadicSimpleApprox f k)` to `choquetIntegral v f` for
nonnegative Choquet integrable `f`. -/
theorem tendsto_choquetIntegral_dyadicSimpleApprox (hX : (generatingChains Ω).Nonempty)
    {v : Set Ω → ℝ} (hv : IsContinuousCapacity v) {f : Ω → ℝ} (hf : Measurable f)
    (hf0 : ∀ ω, 0 ≤ f ω) (hf_int : IsChoquetIntegrable v f) :
    Tendsto (fun k ↦ choquetIntegral v (dyadicSimpleApprox f k)) atTop
      (𝓝 (choquetIntegral v f)) :=
  tendsto_choquetIntegral_of_monotone hX hv (dyadicSimpleApprox f) f
    (measurable_dyadicSimpleApprox hf) hf
    (fun k ↦ isChoquetIntegrable_of_bdd hv.isMonotoneCapacity (measurable_dyadicSimpleApprox hf k)
      ⟨k, dyadicSimpleApprox_abs_le f k⟩)
    hf_int (fun ω ↦ monotone_dyadicSimpleApprox f ω)
    (tendstoCapAE_of_tendsto v fun ω ↦ tendsto_dyadicSimpleApprox (hf0 ω))

private lemma integrable_of_bdd (μ : Measure Ω) [IsFiniteMeasure μ] {f : Ω → ℝ}
    (hf : Measurable f) {M : ℝ} (hM : ∀ ω, |f ω| ≤ M) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable M (ae_of_all _ fun ω ↦ by
    rw [Real.norm_eq_abs]; exact hM ω)

private lemma integral_dyadicSimpleApprox (μ : Measure Ω) [IsFiniteMeasure μ]
    {f : Ω → ℝ} (hf : Measurable f) (k : ℕ) :
    ∫ ω, dyadicSimpleApprox f k ω ∂μ =
      ∑ r : Fin (k * 2 ^ k), (2 : ℝ)⁻¹ ^ k *
        μ.real {ω' : Ω | ((k * 2 ^ k - r.1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ k < f ω'} := by
  rw [show dyadicSimpleApprox f k = fun ω ↦ ∑ r : Fin (k * 2 ^ k), (2 : ℝ)⁻¹ ^ k *
      {ω' : Ω | ((k * 2 ^ k - r.1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ k < f ω'}.indicator 1 ω from
    funext (dyadicSimpleApprox_eq_sum_chain f k), integral_finsetSum]
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [integral_const_mul, integral_indicator (measurableSet_dyadic_level hf k r)]
    simp only [Pi.one_apply, setIntegral_one_eq_measureReal]
  · intro r _
    refine Integrable.const_mul ?_ _
    rw [integrable_indicator_iff (measurableSet_dyadic_level hf k r)]
    exact integrableOn_const (measure_ne_top μ _)

private lemma choquetIntegral_eq_sSup_extremalMeasure_of_nonneg
    (hX : (generatingChains Ω).Nonempty) {v : Set Ω → ℝ} (hv_cont : IsContinuousCapacity v)
    (hv_sub : IsSubmodularCapacity v) {f : Ω → ℝ} (hf_meas : Measurable f)
    (hf0 : ∀ ω, 0 ≤ f ω) (hf_bdd : ∃ M, ∀ ω, |f ω| ≤ M) :
    choquetIntegral v f =
      sSup {r : ℝ | ∃ (ℐ : Set (Set Ω)) (hℐ : IsGeneratingChain ℐ),
        r = ∫ ω, f ω ∂(extremalMeasure v hv_cont ℐ hℐ)} := by
  have hvm := hv_cont.isMonotoneCapacity
  have hf_int := isChoquetIntegrable_of_bdd hvm hf_meas hf_bdd
  let S : Set ℝ := {r : ℝ | ∃ (ℐ : Set (Set Ω)) (hℐ : IsGeneratingChain ℐ),
    r = ∫ ω, f ω ∂(extremalMeasure v hv_cont ℐ hℐ)}
  have hS_ne : S.Nonempty := by
    rcases hX with ⟨ℐ, hℐ⟩; rw [mem_generatingChains] at hℐ; exact ⟨_, ℐ, hℐ, rfl⟩
  have h_le_choquet : ∀ (ℐ : Set (Set Ω)) (hℐ : IsGeneratingChain ℐ),
      ∫ ω, f ω ∂(extremalMeasure v hv_cont ℐ hℐ) ≤ choquetIntegral v f := by
    intro ℐ hℐ
    let μ := extremalMeasure v hv_cont ℐ hℐ
    have hfin : IsFiniteMeasure μ := isFiniteMeasure_extremalMeasure hv_cont hℐ
    have hcore := mem_localLowerCore.mp
      (extremalMeasure_mem_localLowerCore_of_submodular hX hv_cont hv_sub hℐ)
    have hfk_le : ∀ k, ∫ ω, dyadicSimpleApprox f k ω ∂μ ≤ choquetIntegral v f := fun k ↦ by
      rw [integral_dyadicSimpleApprox μ hf_meas k]
      have h1 : (∑ r : Fin (k * 2 ^ k), (2 : ℝ)⁻¹ ^ k *
          μ.real {ω' | ((k * 2 ^ k - r.1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ k < f ω'}) ≤
          ∑ r : Fin (k * 2 ^ k), (2 : ℝ)⁻¹ ^ k *
          v {ω' | ((k * 2 ^ k - r.1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ k < f ω'} :=
        Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left
          (hcore.2.2.2 _ (measurableSet_dyadic_level hf_meas k r) (Set.subset_univ _))
          (by positivity)
      rw [← choquetIntegral_dyadicSimpleApprox hvm hf_meas k] at h1
      exact le_trans h1 (choquetIntegral_mono_of_isChoquetIntegrable hvm
        (measurable_dyadicSimpleApprox hf_meas k) hf_meas
        (isChoquetIntegrable_of_bdd hvm (measurable_dyadicSimpleApprox hf_meas k)
          ⟨k, dyadicSimpleApprox_abs_le f k⟩)
        hf_int (fun _ ↦ dyadicSimpleApprox_le_self (hf0 _)))
    rcases hf_bdd with ⟨M, hM⟩
    exact le_of_tendsto (integral_tendsto_of_tendsto_of_monotone
      (fun k ↦ integrable_of_bdd μ (measurable_dyadicSimpleApprox hf_meas k)
        (dyadicSimpleApprox_abs_le f k))
      (integrable_of_bdd μ hf_meas hM) (ae_of_all _ (monotone_dyadicSimpleApprox f))
      (ae_of_all _ fun ω ↦ tendsto_dyadicSimpleApprox (hf0 ω))) (Eventually.of_forall hfk_le)
  have hS_bdd : BddAbove S := ⟨choquetIntegral v f, by
    rintro r ⟨ℐ, hℐ, rfl⟩; exact h_le_choquet ℐ hℐ⟩
  have hsSup_le : sSup S ≤ choquetIntegral v f := csSup_le hS_ne fun r ⟨ℐ, hℐ, hr⟩ ↦
    hr ▸ h_le_choquet ℐ hℐ
  obtain ⟨ℐ₀, hℐ₀⟩ := id hX; rw [mem_generatingChains] at hℐ₀
  have hchoquet_le_sSup : choquetIntegral v f ≤ sSup S := by
    refine le_of_tendsto (tendsto_choquetIntegral_dyadicSimpleApprox hX hv_cont hf_meas hf0 hf_int)
      (Eventually.of_forall fun k ↦ ?_)
    let N := k * 2 ^ k
    let B : ℕ → Set Ω := fun n ↦
      if n < N then {ω' | ((N - n : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ k < f ω'} else Set.univ
    have hB_meas : ∀ n, MeasurableSet (B n) := fun n ↦ by
      dsimp only [B]; split_ifs
      · exact measurableSet_lt measurable_const hf_meas
      · exact MeasurableSet.univ
    have hB_mono : Monotone B := fun i j hij ω hω ↦ by
      by_cases hj : j < N
      · have hi : i < N := lt_of_le_of_lt hij hj
        simp only [B, ite_eq_left hi, ite_eq_left hj, Set.mem_ofPred_eq] at hω ⊢
        have hle : ((N - j : ℕ) : ℝ) ≤ ((N - i : ℕ) : ℝ) := by
          exact_mod_cast Nat.sub_le_sub_left hij N
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle (by positivity)) hω
      · simp [B, hj]
    obtain ⟨hB_mem, _, hℐk⟩ := insertIncSeq_mem_generatingChains hℐ₀ hB_meas hB_mono
    let μk := extremalMeasure v hv_cont (insertIncSeq ℐ₀ B) hℐk
    have hfin : IsFiniteMeasure μk := isFiniteMeasure_extremalMeasure hv_cont hℐk
    have h1 : choquetIntegral v (dyadicSimpleApprox f k) =
        ∫ ω, dyadicSimpleApprox f k ω ∂μk := by
      rw [choquetIntegral_dyadicSimpleApprox hvm hf_meas k,
        integral_dyadicSimpleApprox μk hf_meas k]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hBeq : B r.1 = {ω' : Ω | ((N - r.1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ k < f ω'} :=
        ite_eq_left r.isLt
      rw [extremalMeasure_real_of_mem_chain hv_cont hℐk (hBeq ▸ hB_mem r.1)]
    rcases hf_bdd with ⟨M, hM⟩
    have h2 : ∫ ω, dyadicSimpleApprox f k ω ∂μk ≤ ∫ ω, f ω ∂μk := integral_mono
      (integrable_of_bdd μk (measurable_dyadicSimpleApprox hf_meas k)
        (dyadicSimpleApprox_abs_le f k))
      (integrable_of_bdd μk hf_meas hM) (fun _ ↦ dyadicSimpleApprox_le_self (hf0 _))
    exact le_trans (le_of_eq h1) (le_trans h2 (le_csSup hS_bdd ⟨insertIncSeq ℐ₀ B, hℐk, rfl⟩))
  exact le_antisymm hchoquet_le_sSup hsSup_le

private lemma integral_extremalMeasure_bdd_ne (hX : (generatingChains Ω).Nonempty)
    {v : Set Ω → ℝ} (hv_cont : IsContinuousCapacity v) {f : Ω → ℝ} (hf_meas : Measurable f)
    {M : ℝ} (hM : ∀ ω, |f ω| ≤ M) :
    BddAbove {r : ℝ | ∃ (ℐ : Set (Set Ω)) (hℐ : IsGeneratingChain ℐ),
      r = ∫ ω, f ω ∂(extremalMeasure v hv_cont ℐ hℐ)} ∧
    {r : ℝ | ∃ (ℐ : Set (Set Ω)) (hℐ : IsGeneratingChain ℐ),
      r = ∫ ω, f ω ∂(extremalMeasure v hv_cont ℐ hℐ)}.Nonempty := by
  refine ⟨⟨max M 0 * v Set.univ, ?_⟩, ?_⟩
  · rintro r ⟨ℐ, hℐ, rfl⟩
    let μ := extremalMeasure v hv_cont ℐ hℐ
    have hfin : IsFiniteMeasure μ := isFiniteMeasure_extremalMeasure hv_cont hℐ
    have hle : ∫ ω, f ω ∂μ ≤ ∫ ω, max M 0 ∂μ := integral_mono (integrable_of_bdd μ hf_meas hM)
      (integrable_const _) fun ω ↦ le_trans (le_trans (le_abs_self _) (hM ω)) (le_max_left M 0)
    rwa [integral_const, smul_eq_mul, mul_comm _ (max M 0),
      extremalMeasure_real_univ hv_cont hℐ] at hle
  · rcases hX with ⟨ℐ, hℐ⟩; rw [mem_generatingChains] at hℐ; exact ⟨_, ℐ, hℐ, rfl⟩

private lemma sSup_extremal_add_const (hX : (generatingChains Ω).Nonempty)
    {v : Set Ω → ℝ} (hv_cont : IsContinuousCapacity v) {f : Ω → ℝ} (hf_meas : Measurable f)
    {M : ℝ} (hM : ∀ ω, |f ω| ≤ M) (c : ℝ) :
    sSup {r : ℝ | ∃ (ℐ : Set (Set Ω)) (hℐ : IsGeneratingChain ℐ),
        r = ∫ ω, (f ω + c) ∂(extremalMeasure v hv_cont ℐ hℐ)} =
      sSup {r : ℝ | ∃ (ℐ : Set (Set Ω)) (hℐ : IsGeneratingChain ℐ),
        r = ∫ ω, f ω ∂(extremalMeasure v hv_cont ℐ hℐ)} + c * v Set.univ := by
  obtain ⟨hBf, hNef⟩ := integral_extremalMeasure_bdd_ne hX hv_cont hf_meas hM
  obtain ⟨hBfc, hNefc⟩ := integral_extremalMeasure_bdd_ne hX hv_cont (hf_meas.add_const c)
    (M := M + |c|) fun ω ↦ le_trans (abs_add_le _ _) (add_le_add (hM ω) le_rfl)
  have hint : ∀ (ℐ : Set (Set Ω)) (hℐ : IsGeneratingChain ℐ),
      ∫ ω, (f ω + c) ∂(extremalMeasure v hv_cont ℐ hℐ) =
        (∫ ω, f ω ∂(extremalMeasure v hv_cont ℐ hℐ)) + c * v Set.univ := fun ℐ hℐ ↦ by
    let μ := extremalMeasure v hv_cont ℐ hℐ
    have hfin : IsFiniteMeasure μ := isFiniteMeasure_extremalMeasure hv_cont hℐ
    rw [integral_add (integrable_of_bdd μ hf_meas hM) (integrable_const c), integral_const,
      smul_eq_mul, mul_comm _ c, extremalMeasure_real_univ hv_cont hℐ]
  refine le_antisymm ?_ ?_
  · refine csSup_le hNefc ?_
    rintro r ⟨ℐ, hℐ, rfl⟩; rw [hint ℐ hℐ]
    linarith [le_csSup hBf ⟨ℐ, hℐ, rfl⟩]
  · rw [← le_sub_iff_add_le]
    refine csSup_le hNef ?_
    rintro r ⟨ℐ, hℐ, rfl⟩
    have hmem : (∫ ω, f ω ∂(extremalMeasure v hv_cont ℐ hℐ)) + c * v Set.univ ∈
        {r : ℝ | ∃ (ℐ : Set (Set Ω)) (hℐ : IsGeneratingChain ℐ),
          r = ∫ ω, (f ω + c) ∂(extremalMeasure v hv_cont ℐ hℐ)} := ⟨ℐ, hℐ, (hint ℐ hℐ).symm⟩
    linarith [le_csSup hBfc hmem]

/-- **Theorem 3.2** (`\thma{genDelbaenKusuoka}`): for a continuous submodular capacity `v` and
bounded measurable `f`, the Choquet integral equals the supremum of integrals over extremal
measures. -/
theorem choquetIntegral_eq_sSup_extremalMeasure (hX : (generatingChains Ω).Nonempty)
    {v : Set Ω → ℝ} (hv_cont : IsContinuousCapacity v) (hv_sub : IsSubmodularCapacity v)
    (f : Ω → ℝ) (hf_meas : Measurable f) (hf_bdd : ∃ M, ∀ ω, |f ω| ≤ M) :
    choquetIntegral v f =
      sSup {r : ℝ | ∃ (ℐ : Set (Set Ω)) (hℐ : IsGeneratingChain ℐ),
        r = ∫ ω, f ω ∂(extremalMeasure v hv_cont ℐ hℐ)} := by
  have hvm := hv_cont.isMonotoneCapacity
  rcases hf_bdd with ⟨M, hM⟩
  let C : ℝ := max M 0
  let g : Ω → ℝ := fun ω ↦ f ω + C
  have hg0 : ∀ ω, 0 ≤ g ω := fun ω ↦ by
    have h1 := (abs_le.mp (hM ω)).1
    have h2 : M ≤ C := le_max_left M 0
    dsimp only [g]; linarith
  have hg_bdd : ∃ M', ∀ ω, |g ω| ≤ M' := ⟨M + C, fun ω ↦ le_trans (abs_add_le _ _)
    (add_le_add (hM ω) (le_of_eq (abs_of_nonneg (le_max_right M 0))))⟩
  have hrep_g := choquetIntegral_eq_sSup_extremalMeasure_of_nonneg hX hv_cont hv_sub
    (hf_meas.add_const C) hg0 hg_bdd
  have hchoq_g : choquetIntegral v g = C * v Set.univ + choquetIntegral v f :=
    choquetIntegral_add_const_of_isChoquetIntegrable hvm hf_meas
      (isChoquetIntegrable_of_bdd hvm hf_meas ⟨M, hM⟩) C
  have hsSup_eq := sSup_extremal_add_const hX hv_cont hf_meas hM C
  linarith

end DyadicApproxAndRepresentation

section BoundedMeasurableSubmodule

variable {Ω : Type*}

/-- The real vector space (submodule of `Ω → ℝ`) of bounded measurable functions on `(Ω, mΩ)`. -/
def boundedMeasurableSubmodule (mΩ : MeasurableSpace Ω) : Submodule ℝ (Ω → ℝ) :=
  let _ : MeasurableSpace Ω := mΩ
  { carrier := {f : Ω → ℝ | Measurable f ∧ ∃ M, ∀ ω, |f ω| ≤ M}
    zero_mem' := ⟨measurable_const, 0, fun _ ↦ by simp⟩
    add_mem' := by
      rintro f g ⟨hf, Mf, hMf⟩ ⟨hg, Mg, hMg⟩
      exact ⟨hf.add hg, Mf + Mg,
        fun ω ↦ le_trans (abs_add_le (f ω) (g ω)) (add_le_add (hMf ω) (hMg ω))⟩
    smul_mem' := by
      rintro c f ⟨hf, M, hM⟩
      refine ⟨?_, |c| * M, fun ω ↦ ?_⟩
      · have hcf : c • f = fun ω ↦ c * f ω := funext fun ω ↦ by simp
        rw [hcf]
        exact measurable_const.mul hf
      · calc |(c • f) ω| = |c * f ω| := by simp
          _ = |c| * |f ω| := abs_mul c (f ω)
          _ ≤ |c| * M := mul_le_mul_of_nonneg_left (hM ω) (abs_nonneg c) }

/-- Membership characterization of `boundedMeasurableSubmodule`. -/
@[simp]
theorem mem_boundedMeasurableSubmodule {mΩ : MeasurableSpace Ω} {f : Ω → ℝ} :
    f ∈ boundedMeasurableSubmodule mΩ ↔ Measurable[mΩ] f ∧ ∃ M, ∀ ω, |f ω| ≤ M :=
  Iff.rfl

/-- The constant function `1` belongs to `boundedMeasurableSubmodule mΩ`. -/
theorem one_mem_boundedMeasurableSubmodule (mΩ : MeasurableSpace Ω) :
    (1 : Ω → ℝ) ∈ boundedMeasurableSubmodule mΩ :=
  let _ : MeasurableSpace Ω := mΩ
  ⟨measurable_const, 1, fun _ ↦ by simp⟩

end BoundedMeasurableSubmodule

section CoherentRiskMeasure

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- The risk functional `ρ(f) = v(-f) / v(Ω)` associated to a capacity `v` (Corollary 3.3,
`\cora{Choquet2cohrentriskmeasure}`). -/
noncomputable def choquetRisk (v : Set Ω → ℝ) (f : Ω → ℝ) : ℝ :=
  choquetIntegral v (fun ω ↦ -f ω) / v Set.univ

omit mΩ in
/-- Definitional unfolding of `choquetRisk`. -/
theorem choquetRisk_def (v : Set Ω → ℝ) (f : Ω → ℝ) :
    choquetRisk v f = choquetIntegral v (fun ω ↦ -f ω) / v Set.univ := by
  rfl

omit mΩ in
/-- Pointwise evaluation of `choquetRisk`. -/
@[simp]
theorem choquetRisk_apply (v : Set Ω → ℝ) (f : Ω → ℝ) :
    choquetRisk v f = choquetIntegral v (fun ω ↦ -f ω) / v Set.univ := by
  rfl

/-- Non-negativity property of `choquetRisk` (Corollary 3.3(1)): if `f ≥ 0`, then
`choquetRisk v f ≤ 0`. -/
theorem choquetRisk_nonpos_of_nonneg (hX : (generatingChains Ω).Nonempty)
    {v : Set Ω → ℝ} (hv_cont : IsContinuousCapacity v) (hv_sub : IsSubmodularCapacity v)
    (hv_pos : 0 < v Set.univ) {f : Ω → ℝ} (hf_meas : Measurable f)
    (hf_bdd : ∃ M, ∀ ω, |f ω| ≤ M) (hf0 : ∀ ω, 0 ≤ f ω) :
    choquetRisk v f ≤ 0 := by
  rw [choquetRisk_apply, choquetIntegral_eq_sSup_extremalMeasure hX hv_cont hv_sub
    (fun ω ↦ -f ω) hf_meas.neg
    (by rcases hf_bdd with ⟨M, hM⟩; exact ⟨M, fun ω ↦ by simpa using hM ω⟩)]
  refine div_nonpos_of_nonpos_of_nonneg ?_ hv_pos.le
  rcases hX with ⟨ℐ, hℐ⟩; rw [mem_generatingChains] at hℐ
  refine csSup_le ⟨_, ℐ, hℐ, rfl⟩ ?_
  rintro r ⟨ℐ', hℐ', rfl⟩
  have hfin := isFiniteMeasure_extremalMeasure hv_cont hℐ'
  exact integral_nonpos_of_ae (ae_of_all _ fun ω ↦ neg_nonpos.mpr (hf0 ω))

/-- Subadditivity of `choquetRisk` (Corollary 3.3(2)). -/
theorem choquetRisk_add_le (hX : (generatingChains Ω).Nonempty)
    {v : Set Ω → ℝ} (hv_cont : IsContinuousCapacity v) (hv_sub : IsSubmodularCapacity v)
    (hv_pos : 0 < v Set.univ) {f g : Ω → ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_bdd : ∃ M, ∀ ω, |f ω| ≤ M) (hg_bdd : ∃ M, ∀ ω, |g ω| ≤ M) :
    choquetRisk v (f + g) ≤ choquetRisk v f + choquetRisk v g := by
  rcases hf_bdd with ⟨Mf, hMf⟩; rcases hg_bdd with ⟨Mg, hMg⟩
  have hneg_f : ∃ M, ∀ ω, |-f ω| ≤ M := ⟨Mf, fun ω ↦ by simpa using hMf ω⟩
  have hneg_g : ∃ M, ∀ ω, |-g ω| ≤ M := ⟨Mg, fun ω ↦ by simpa using hMg ω⟩
  have hneg_fg : ∃ M, ∀ ω, |-(f + g) ω| ≤ M := ⟨Mf + Mg, fun ω ↦ by
    rw [abs_neg]; exact le_trans (abs_add_le (f ω) (g ω)) (add_le_add (hMf ω) (hMg ω))⟩
  obtain ⟨hBf, _⟩ := integral_extremalMeasure_bdd_ne hX hv_cont hf_meas.neg fun ω ↦ by
    simpa using hMf ω
  obtain ⟨hBg, _⟩ := integral_extremalMeasure_bdd_ne hX hv_cont hg_meas.neg fun ω ↦ by
    simpa using hMg ω
  rw [choquetRisk_apply, choquetRisk_apply, choquetRisk_apply, ← add_div]
  refine div_le_div_of_nonneg_right ?_ hv_pos.le
  rw [choquetIntegral_eq_sSup_extremalMeasure hX hv_cont hv_sub (fun ω ↦ -(f + g) ω)
      (hf_meas.add hg_meas).neg hneg_fg,
    choquetIntegral_eq_sSup_extremalMeasure hX hv_cont hv_sub (fun ω ↦ -f ω) hf_meas.neg hneg_f,
    choquetIntegral_eq_sSup_extremalMeasure hX hv_cont hv_sub (fun ω ↦ -g ω) hg_meas.neg hneg_g]
  rcases hX with ⟨ℐ₀, hℐ₀⟩; rw [mem_generatingChains] at hℐ₀
  refine csSup_le ⟨_, ℐ₀, hℐ₀, rfl⟩ ?_
  rintro r ⟨ℐ, hℐ, rfl⟩
  let μ := extremalMeasure v hv_cont ℐ hℐ
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_extremalMeasure hv_cont hℐ
  have hfi : Integrable (fun ω ↦ -f ω) μ :=
    integrable_of_bdd μ hf_meas.neg fun ω ↦ by simpa using hMf ω
  have hgi : Integrable (fun ω ↦ -g ω) μ :=
    integrable_of_bdd μ hg_meas.neg fun ω ↦ by simpa using hMg ω
  rw [show (fun ω ↦ -(f + g) ω) = fun ω ↦ (-f ω) + (-g ω) from by ext ω; simp; ring,
    integral_add hfi hgi]
  exact add_le_add (le_csSup hBf ⟨ℐ, hℐ, rfl⟩) (le_csSup hBg ⟨ℐ, hℐ, rfl⟩)

/-- Positive homogeneity of `choquetRisk` (Corollary 3.3(3)). -/
theorem choquetRisk_smul_of_nonneg (hX : (generatingChains Ω).Nonempty)
    {v : Set Ω → ℝ} (hv_cont : IsContinuousCapacity v) (hv_sub : IsSubmodularCapacity v)
    {f : Ω → ℝ} (hf_meas : Measurable f) (hf_bdd : ∃ M, ∀ ω, |f ω| ≤ M)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    choquetRisk v (fun ω ↦ lam * f ω) = lam * choquetRisk v f := by
  rcases hf_bdd with ⟨Mf, hMf⟩
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · have h0 : (fun ω ↦ -(0 * f ω)) = 0 := by ext ω; simp
    rw [choquetRisk_apply, h0, choquetIntegral_zero hv_cont.isMonotoneCapacity, zero_div, zero_mul]
  · have hbd_lf : ∀ ω, |-(lam * f ω)| ≤ lam * Mf := fun ω ↦ by
      rw [abs_neg, abs_mul, abs_of_pos hlam_pos]
      exact mul_le_mul_of_nonneg_left (hMf ω) hlam_pos.le
    obtain ⟨hBf, hNef⟩ := integral_extremalMeasure_bdd_ne hX hv_cont hf_meas.neg fun ω ↦ by
      simpa using hMf ω
    obtain ⟨hBlf, hNelf⟩ := integral_extremalMeasure_bdd_ne hX hv_cont
      (measurable_const.mul hf_meas).neg hbd_lf
    rw [choquetRisk_apply, choquetRisk_apply, mul_div_assoc',
      choquetIntegral_eq_sSup_extremalMeasure hX hv_cont hv_sub (fun ω ↦ -(lam * f ω))
        (measurable_const.mul hf_meas).neg ⟨lam * Mf, hbd_lf⟩,
      choquetIntegral_eq_sSup_extremalMeasure hX hv_cont hv_sub (fun ω ↦ -f ω) hf_meas.neg
        ⟨Mf, fun ω ↦ by simpa using hMf ω⟩]
    congr 1; refine le_antisymm ?_ ?_
    · refine csSup_le hNelf ?_
      rintro r ⟨ℐ, hℐ, rfl⟩
      rw [show (fun ω ↦ -(lam * f ω)) = fun ω ↦ lam * (-f ω) from by ext ω; ring,
        integral_const_mul]
      exact mul_le_mul_of_nonneg_left (le_csSup hBf ⟨ℐ, hℐ, rfl⟩) hlam_pos.le
    · rw [← le_div_iff₀' hlam_pos]
      refine csSup_le hNef ?_
      rintro r ⟨ℐ, hℐ, rfl⟩
      rw [le_div_iff₀' hlam_pos, ← integral_const_mul,
        show (fun ω ↦ lam * (-f ω)) = fun ω ↦ -(lam * f ω) from by ext ω; ring]
      exact le_csSup hBlf ⟨ℐ, hℐ, rfl⟩

/-- Translational invariance of `choquetRisk` (Corollary 3.3(4)). -/
theorem choquetRisk_add_const (hX : (generatingChains Ω).Nonempty)
    {v : Set Ω → ℝ} (hv_cont : IsContinuousCapacity v) (hv_sub : IsSubmodularCapacity v)
    (hv_pos : 0 < v Set.univ) {f : Ω → ℝ} (hf_meas : Measurable f)
    (hf_bdd : ∃ M, ∀ ω, |f ω| ≤ M) (a : ℝ) :
    choquetRisk v (fun ω ↦ f ω + a) = choquetRisk v f - a := by
  rcases hf_bdd with ⟨Mf, hMf⟩
  have hneg_f : ∃ M, ∀ ω, |-f ω| ≤ M := ⟨Mf, fun ω ↦ by simpa using hMf ω⟩
  have hneg_fa : ∃ M, ∀ ω, |-(f ω + a)| ≤ M := ⟨Mf + |a|, fun ω ↦ by
    rw [abs_neg]; exact le_trans (abs_add_le _ _) (add_le_add (hMf ω) le_rfl)⟩
  rw [choquetRisk_apply, choquetRisk_apply,
    choquetIntegral_eq_sSup_extremalMeasure hX hv_cont hv_sub (fun ω ↦ -(f ω + a))
      (hf_meas.add_const a).neg hneg_fa,
    choquetIntegral_eq_sSup_extremalMeasure hX hv_cont hv_sub (fun ω ↦ -f ω) hf_meas.neg hneg_f]
  have hsSup_eq := sSup_extremal_add_const hX hv_cont (f := fun ω ↦ -f ω) hf_meas.neg
    (fun ω ↦ by simpa using hMf ω) (-a)
  rw [show (fun ω ↦ -(f ω + a)) = fun ω ↦ (-f ω) + (-a) from by ext ω; ring, hsSup_eq,
    add_div, neg_mul, neg_div, mul_div_cancel_right₀ a hv_pos.ne']
  ring

/-- **Corollary 3.3** (`\cora{Choquet2cohrentriskmeasure}`): `choquetRisk v` satisfies all four
axioms of a coherent risk measure on bounded measurable functions (in financial gain convention). -/
theorem choquetRisk_coherent (hX : (generatingChains Ω).Nonempty)
    {v : Set Ω → ℝ} (hv_cont : IsContinuousCapacity v) (hv_sub : IsSubmodularCapacity v)
    (hv_pos : 0 < v Set.univ) :
    (∀ {f : Ω → ℝ}, Measurable f → (∃ M, ∀ ω, |f ω| ≤ M) →
      (∀ ω, 0 ≤ f ω) → choquetRisk v f ≤ 0) ∧
    (∀ {f g : Ω → ℝ}, Measurable f → Measurable g →
      (∃ M, ∀ ω, |f ω| ≤ M) → (∃ M, ∀ ω, |g ω| ≤ M) →
      choquetRisk v (f + g) ≤ choquetRisk v f + choquetRisk v g) ∧
    (∀ {f : Ω → ℝ}, Measurable f → (∃ M, ∀ ω, |f ω| ≤ M) →
      ∀ {lam : ℝ}, 0 ≤ lam → choquetRisk v (fun ω ↦ lam * f ω) = lam * choquetRisk v f) ∧
    (∀ {f : Ω → ℝ}, Measurable f → (∃ M, ∀ ω, |f ω| ≤ M) →
      ∀ a : ℝ, choquetRisk v (fun ω ↦ f ω + a) = choquetRisk v f - a) :=
  ⟨fun hf hf_bdd hf0 ↦ choquetRisk_nonpos_of_nonneg hX hv_cont hv_sub hv_pos hf hf_bdd hf0,
   fun hf hg hf_bdd hg_bdd ↦ choquetRisk_add_le hX hv_cont hv_sub hv_pos hf hg hf_bdd hg_bdd,
   fun hf hf_bdd _ hlam ↦ choquetRisk_smul_of_nonneg hX hv_cont hv_sub hf hf_bdd hlam,
   fun hf hf_bdd a ↦ choquetRisk_add_const hX hv_cont hv_sub hv_pos hf hf_bdd a⟩

/-- Bridge connecting `choquetRisk v` (in the loss sign convention `f ↦ choquetRisk v (-f.1)`) on
`boundedMeasurableSubmodule mΩ` to `ProbabilityTheory.IsCoherentRiskMeasure`. -/
theorem isCoherentRiskMeasure_choquetRisk (hX : (generatingChains Ω).Nonempty)
    {v : Set Ω → ℝ} (hv_cont : IsContinuousCapacity v) (hv_sub : IsSubmodularCapacity v)
    (hv_pos : 0 < v Set.univ) :
    ProbabilityTheory.IsCoherentRiskMeasure
      (⟨1, one_mem_boundedMeasurableSubmodule mΩ⟩ : boundedMeasurableSubmodule mΩ)
      (fun f : boundedMeasurableSubmodule mΩ ↦ choquetRisk v (-f.1)) := by
  have hcoh := choquetRisk_coherent hX hv_cont hv_sub hv_pos
  rw [ProbabilityTheory.isCoherentRiskMeasure_iff, ProbabilityTheory.isMonetaryRiskMeasure_iff]
  refine ⟨⟨fun f g hfg ↦ ?_, fun f c ↦ ?_⟩, fun c hc f ↦ ?_, fun f g ↦ ?_⟩
  · obtain ⟨Mg, hMg⟩ := g.2.2; obtain ⟨Mf, hMf⟩ := f.2.2
    have hdiff_bdd : ∃ M, ∀ ω, |(g.1 - f.1) ω| ≤ M := ⟨Mg + Mf, fun ω ↦ by
      simpa using le_trans (abs_sub (g.1 ω) (f.1 ω)) (add_le_add (hMg ω) (hMf ω))⟩
    have h1 := hcoh.1 (g.2.1.sub f.2.1) hdiff_bdd fun ω ↦ sub_nonneg.mpr (hfg ω)
    have h2 := hcoh.2.1 g.2.1.neg (g.2.1.sub f.2.1) ⟨Mg, fun ω ↦ by simpa using hMg ω⟩ hdiff_bdd
    rw [show (-g.1) + (g.1 - f.1) = -f.1 from by ext ω; simp; ring] at h2
    linarith
  · rw [show -(f + c • (⟨1, one_mem_boundedMeasurableSubmodule mΩ⟩ :
        boundedMeasurableSubmodule mΩ)).1 = fun ω ↦ (-f.1 ω) + (-c) from by ext ω; simp; ring]
    have htr := hcoh.2.2.2 f.2.1.neg
      (by obtain ⟨M, hM⟩ := f.2.2; exact ⟨M, fun ω ↦ by simpa using hM ω⟩) (-c)
    change choquetRisk v (fun ω ↦ -f.1 ω + -c) = choquetRisk v (-f.1) - (-c) at htr
    linarith
  · rw [show -(c • f).1 = fun ω ↦ c * (-f.1 ω) from by ext ω; simp]
    exact hcoh.2.2.1 f.2.1.neg
      (by obtain ⟨M, hM⟩ := f.2.2; exact ⟨M, fun ω ↦ by simpa using hM ω⟩) hc
  · rw [show -(f + g).1 = (-f.1) + (-g.1) from by ext ω; simp; ring]
    exact hcoh.2.1 f.2.1.neg g.2.1.neg
      (by obtain ⟨M, hM⟩ := f.2.2; exact ⟨M, fun ω ↦ by simpa using hM ω⟩)
      (by obtain ⟨M, hM⟩ := g.2.2; exact ⟨M, fun ω ↦ by simpa using hM ω⟩)

end CoherentRiskMeasure

end Papers.arxiv_2509_11033
