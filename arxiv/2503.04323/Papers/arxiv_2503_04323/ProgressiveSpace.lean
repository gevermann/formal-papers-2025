module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Abi Jaber, Alessandro Bondi, Nathan
   De Carvalho, Eyal Neuman, Sturmius Tuschmann, "Fredholm Approach to Nonlinear Propagator
   Models", arXiv:2503.04323 (v1), https://arxiv.org/abs/2503.04323. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Process.Adapted
public import TauCeti.Probability.Process.Filtration.Progressive
import Mathlib.MeasureTheory.Covering.Differentiation
import Mathlib.MeasureTheory.Covering.OneDim
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L1Space.AEEqFun
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Progressive Function Spaces and Slicewise Conditional Expectation

Filtered probability space and progressive Banach/Hilbert space infrastructure on `[0, T] × Ω`
for `arXiv:2503.04323v1` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2503.04323».progressive_le_prod`: ambient-product inclusion of
  `MeasureTheory.Filtration.progressive` on `Set.Icc (0 : ℝ) T × Ω`.
* `Papers.«arxiv-2503.04323».timeMeasure`, `Papers.«arxiv-2503.04323».ambMeasure`: Lebesgue measure
  on `Set.Icc (0 : ℝ) T` and product measure `dt ⊗ P` on `Set.Icc (0 : ℝ) T × Ω`.
* `Papers.«arxiv-2503.04323».ProgLp`, `Papers.«arxiv-2503.04323».ProgL2`: progressive `Lᵖ` Banach
  space and progressive `L²` Hilbert space.
* `Papers.«arxiv-2503.04323».pathL2Sq`, `Papers.«arxiv-2503.04323».MemProgLinftyL2`,
  `Papers.«arxiv-2503.04323».essSupPathL2Sq`, `Papers.«arxiv-2503.04323».MemProgL4L2`: pathwise
  `L²([0, T])` energy and mixed spaces `ℒ^∞(Ω, L²([0, T]))` and `ℒ⁴(Ω, L²([0, T]))`.
* `Papers.«arxiv-2503.04323».progCondExpL2`, `Papers.«arxiv-2503.04323».progCondExpL1`,
  `Papers.«arxiv-2503.04323».ae_time_progCondExp_ae_eq_condExp`: progressive conditional
  expectation and its `dt`-a.e. identification with slicewise `ℱ t`-conditional expectation.

## Source correspondence

* Section 2, `\label{s:problem_formulation_and_main_results}` (`Nonlinear_Impact_paper.tex`,
  lines 285–294, 500–504, 534–546, 593–595): `\label{eq:def_mathcal_L_p}`,
  `\label{eq:definition_ess_sup}`, and `\label{eq:assumption_on_optimal_strategy_for_stability}`.
-/

public section

namespace Papers.arxiv_2503_04323

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

section ProgressiveSigmaAlgebra

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {T : ℝ}

/-- `ℱ.progressive` is bounded by the product `σ`-algebra for every `T : ℝ`. -/
theorem progressive_le_prod (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) :
    ℱ.progressive ≤ Prod.instMeasurableSpace := by
  by_cases hT : 0 ≤ T
  · exact ℱ.progressive_le_prod_of_cover (fun _ ↦ ⟨T, ⟨hT, le_rfl⟩⟩)
      (fun _ ↦ measurableSet_Iic) (fun t ↦ ⟨0, t.2.2⟩)
  · intro S _
    have hEmpty : S = ∅ := by
      ext ⟨⟨s, hs₀, hsT⟩, _⟩; exact False.elim (hT (hs₀.trans hsT))
    rw [hEmpty]; exact MeasurableSet.empty

/-- The time projection on `Set.Icc (0 : ℝ) T × Ω` is progressively measurable. -/
theorem measurable_progressive_fst (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) :
    Measurable[ℱ.progressive] (Prod.fst : Set.Icc (0 : ℝ) T × Ω → Set.Icc (0 : ℝ) T) := by
  rw [ℱ.measurable_progressive_iff]
  exact fun _ ↦ measurable_subtype_coe.comp measurable_fst

/-- Any measurable deterministic function of time is progressively measurable on `[0, T] × Ω`. -/
theorem measurable_progressive_det {β : Type*} [MeasurableSpace β]
    (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) {f : Set.Icc (0 : ℝ) T → β} (hf : Measurable f) :
    Measurable[ℱ.progressive] (fun p : Set.Icc (0 : ℝ) T × Ω ↦ f p.1) :=
  hf.comp (measurable_progressive_fst ℱ)

/-- Forward progressivity of adapted right-intervals `([t₁, r] ∩ [0, T]) ×ˢ A` for `A ∈ ℱ t₁`. -/
theorem measurableSet_progressive_Icc_prod (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ)
    (t₁ : Set.Icc (0 : ℝ) T) (r : ℝ) {A : Set Ω} (hA : MeasurableSet[ℱ t₁] A) :
    MeasurableSet[ℱ.progressive] ((Subtype.val ⁻¹' Set.Icc (t₁ : ℝ) r) ×ˢ A) := by
  rw [Filtration.measurableSet_progressive_iff]
  intro t
  have hpre :
      (fun p : Set.Iic t × Ω ↦ (p.1.1, p.2)) ⁻¹' ((Subtype.val ⁻¹' Set.Icc (t₁ : ℝ) r) ×ˢ A) =
        ((fun s : Set.Iic t ↦ (s.1 : ℝ)) ⁻¹' Set.Icc (t₁ : ℝ) r) ×ˢ A := by ext ⟨s, ω⟩; rfl
  rw [hpre]
  by_cases ht : t₁ ≤ t
  · exact ((measurable_subtype_coe.comp measurable_subtype_coe) measurableSet_Icc).prod
      (ℱ.mono ht A hA)
  · have hEmpty : ((fun s : Set.Iic t ↦ (s.1 : ℝ)) ⁻¹' Set.Icc (t₁ : ℝ) r) = ∅ := by
      ext s; simp only [mem_preimage, mem_Icc, mem_empty_iff_false, iff_false, not_and]
      exact fun hle _ ↦ ht (Subtype.coe_le_coe.mp (hle.trans s.2))
    rw [hEmpty, empty_prod]
    exact @MeasurableSet.empty _ (Subtype.instMeasurableSpace.prod (ℱ t))

end ProgressiveSigmaAlgebra

section Spaces

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {T : ℝ}

/-- Lebesgue measure restricted to `Set.Icc (0 : ℝ) T`. -/
noncomputable def timeMeasure (T : ℝ) : Measure (Set.Icc (0 : ℝ) T) :=
  Measure.comap Subtype.val (volume : Measure ℝ)

theorem timeMeasure_def (T : ℝ) :
    timeMeasure T = Measure.comap Subtype.val (volume : Measure ℝ) := by rfl

@[simp]
theorem timeMeasure_univ_ennreal (T : ℝ) : timeMeasure T Set.univ = ENNReal.ofReal T := by
  rw [timeMeasure, comap_subtype_coe_apply measurableSet_Icc, image_univ, Subtype.range_coe,
    Real.volume_Icc, sub_zero]

instance instIsFiniteMeasureTimeMeasure (T : ℝ) : IsFiniteMeasure (timeMeasure T) :=
  ⟨by rw [timeMeasure_univ_ennreal]; exact ENNReal.ofReal_lt_top⟩

theorem timeMeasure_univ {T : ℝ} (hT : 0 ≤ T) : (timeMeasure T).real Set.univ = T := by
  rw [measureReal_def, timeMeasure_univ_ennreal, ENNReal.toReal_ofReal hT]

theorem timeMeasure_eq_zero_of_nonpos {T : ℝ} (hT : T ≤ 0) : timeMeasure T = 0 := by
  rw [← Measure.measure_univ_eq_zero, timeMeasure_univ_ennreal, ENNReal.ofReal_eq_zero]; exact hT

/-- Bridge from integrals over `timeMeasure T` to set integrals on `Set.Icc (0 : ℝ) T`. -/
theorem integral_timeMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) (f : ℝ → E) :
    ∫ t : Set.Icc (0 : ℝ) T, f t.1 ∂(timeMeasure T) = ∫ t in Set.Icc (0 : ℝ) T, f t :=
  integral_subtype_comap measurableSet_Icc f

/-- Bridge from integrability on `timeMeasure T` to `IntegrableOn` on `Set.Icc (0 : ℝ) T`. -/
theorem integrable_timeMeasure_iff {E : Type*} [NormedAddCommGroup E] (T : ℝ) (f : ℝ → E) :
    Integrable (fun t : Set.Icc (0 : ℝ) T ↦ f t.1) (timeMeasure T) ↔
      IntegrableOn f (Set.Icc (0 : ℝ) T) :=
  (integrableOn_iff_comap_subtypeVal measurableSet_Icc).symm

private theorem setIntegral_preimage_timeMeasure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : ℝ} {J : Set ℝ} (hJ : MeasurableSet J) (hJT : J ⊆ Set.Icc (0 : ℝ) T)
    (f : ℝ → E) :
    ∫ s : Set.Icc (0 : ℝ) T in Subtype.val ⁻¹' J, f s.1 ∂(timeMeasure T) = ∫ s in J, f s := by
  rw [← integral_indicator (measurable_subtype_coe hJ)]
  have hind : (fun s : Set.Icc (0 : ℝ) T ↦ (Subtype.val ⁻¹' J).indicator (fun q ↦ f q.1) s) =
      fun s : Set.Icc (0 : ℝ) T ↦ J.indicator f s.1 := by
    ext s; by_cases hs : s.1 ∈ J
    · exact (indicator_of_mem (a := s) hs _).trans (indicator_of_mem hs f).symm
    · exact (indicator_of_notMem (a := s) hs _).trans (indicator_of_notMem hs f).symm
  rw [hind, integral_timeMeasure, integral_indicator hJ,
    Measure.restrict_restrict hJ, inter_eq_self_of_subset_left hJT]

/-- Bridge for restricted integrals on `Set.Iic t` with `t ∈ [0, T]`. -/
theorem setIntegral_Iic_timeMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : Set.Icc (0 : ℝ) T) (f : ℝ → E) :
    ∫ s : Set.Icc (0 : ℝ) T in Set.Iic t, f s.1 ∂(timeMeasure T) =
      ∫ s in Set.Icc (0 : ℝ) t.1, f s := by
  rw [show (Set.Iic t : Set (Set.Icc (0 : ℝ) T)) = Subtype.val ⁻¹' Set.Icc (0 : ℝ) t.1 by
    ext s; exact ⟨fun hs ↦ ⟨s.2.1, hs⟩, fun hs ↦ hs.2⟩]
  exact setIntegral_preimage_timeMeasure measurableSet_Icc (Icc_subset_Icc_right t.2.2) f

/-- Bridge for restricted integrals on `Set.Ici t` with `t ∈ [0, T]`. -/
theorem setIntegral_Ici_timeMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : Set.Icc (0 : ℝ) T) (f : ℝ → E) :
    ∫ s : Set.Icc (0 : ℝ) T in Set.Ici t, f s.1 ∂(timeMeasure T) =
      ∫ s in Set.Icc t.1 T, f s := by
  rw [show (Set.Ici t : Set (Set.Icc (0 : ℝ) T)) = Subtype.val ⁻¹' Set.Icc t.1 T by
    ext s; exact ⟨fun hs ↦ ⟨hs, s.2.2⟩, fun hs ↦ hs.1⟩]
  exact setIntegral_preimage_timeMeasure measurableSet_Icc (Icc_subset_Icc_left t.2.1) f

/-- Product measure `dt ⊗ P` on `Set.Icc (0 : ℝ) T × Ω`. -/
noncomputable def ambMeasure (T : ℝ) (P : Measure Ω) : Measure (Set.Icc (0 : ℝ) T × Ω) :=
  (timeMeasure T).prod P

theorem ambMeasure_def (T : ℝ) (P : Measure Ω) : ambMeasure T P = (timeMeasure T).prod P := by rfl

instance instIsFiniteMeasureAmbMeasure (T : ℝ) (P : Measure Ω) [IsFiniteMeasure P] :
    IsFiniteMeasure (ambMeasure T P) := by rw [ambMeasure]; infer_instance

instance instSigmaFiniteAmbMeasure (T : ℝ) (P : Measure Ω) [SigmaFinite P] :
    SigmaFinite (ambMeasure T P) := by rw [ambMeasure]; infer_instance

instance instSFiniteAmbMeasure (T : ℝ) (P : Measure Ω) [SFinite P] :
    SFinite (ambMeasure T P) := by rw [ambMeasure]; infer_instance

/-- The progressive `Lᵖ` submodule `ℒᵖ([0, T] × Ω)` (`\label{eq:def_mathcal_L_p}`). -/
noncomputable abbrev ProgLp (p : ℝ≥0∞) (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω) :
    Submodule ℝ (Lp ℝ p (ambMeasure T P)) :=
  MeasureTheory.lpMeas ℝ ℝ ℱ.progressive p (ambMeasure T P)

/-- The progressive `L²` Hilbert space `ℒ²([0, T] × Ω)` (`\label{eq:def_mathcal_L_p}`). -/
noncomputable abbrev ProgL2 (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω) :
    Submodule ℝ (Lp ℝ 2 (ambMeasure T P)) := ProgLp 2 ℱ P

theorem completeSpace_progLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ)
    (P : Measure Ω) : CompleteSpace (ProgLp p ℱ P) := by
  have : Fact (ℱ.progressive ≤ Prod.instMeasurableSpace) := ⟨progressive_le_prod ℱ⟩
  infer_instance

theorem completeSpace_progL2 (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω) :
    CompleteSpace (ProgL2 ℱ P) := completeSpace_progLp ℱ P

variable {ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ} {P : Measure Ω}

theorem progL2_ext_ae {u v : ProgL2 ℱ P} :
    u = v ↔ (u : Set.Icc (0 : ℝ) T × Ω → ℝ) =ᵐ[ambMeasure T P] (v : Set.Icc (0 : ℝ) T × Ω → ℝ) := by
  rw [Subtype.ext_iff, Lp.ext_iff]

/-- Inner product on `ProgL2 ℱ P` as an ambient integral over `ambMeasure T P`. -/
theorem inner_progL2_ambMeasure (u v : ProgL2 ℱ P) :
    ⟪u, v⟫_ℝ = ∫ p : Set.Icc (0 : ℝ) T × Ω,
      (u : Set.Icc (0 : ℝ) T × Ω → ℝ) p * (v : Set.Icc (0 : ℝ) T × Ω → ℝ) p ∂(ambMeasure T P) := by
  change ⟪(u : Lp ℝ 2 (ambMeasure T P)), (v : Lp ℝ 2 (ambMeasure T P))⟫_ℝ = _
  rw [L2.inner_def]; exact integral_congr_ae (Eventually.of_forall fun p ↦ by simp [mul_comm])

/-- Iterated expectation-time formula for the Hilbert inner product on `ProgL2 ℱ P`. -/
theorem inner_progL2_eq [SFinite P] (u v : ProgL2 ℱ P) :
    ⟪u, v⟫_ℝ = ∫ ω, (∫ t : Set.Icc (0 : ℝ) T,
      (u : Set.Icc (0 : ℝ) T × Ω → ℝ) (t, ω) * (v : Set.Icc (0 : ℝ) T × Ω → ℝ) (t, ω)
      ∂(timeMeasure T)) ∂P := by
  have hint : Integrable (fun p : Set.Icc (0 : ℝ) T × Ω ↦
      (u : Set.Icc (0 : ℝ) T × Ω → ℝ) p * (v : Set.Icc (0 : ℝ) T × Ω → ℝ) p)
      ((timeMeasure T).prod P) :=
    (Lp.memLp (u : Lp ℝ 2 (ambMeasure T P))).integrable_mul
      (Lp.memLp (v : Lp ℝ 2 (ambMeasure T P)))
  rw [inner_progL2_ambMeasure]; exact integral_prod_symm _ hint

/-- Time-first Fubini representation of the Hilbert inner product on `ProgL2 ℱ P`. -/
theorem inner_progL2_eq_time_integral [SFinite P] (u v : ProgL2 ℱ P) :
    ⟪u, v⟫_ℝ = ∫ t : Set.Icc (0 : ℝ) T, (∫ ω,
      (u : Set.Icc (0 : ℝ) T × Ω → ℝ) (t, ω) * (v : Set.Icc (0 : ℝ) T × Ω → ℝ) (t, ω)
      ∂P) ∂(timeMeasure T) := by
  have hint : Integrable (fun p : Set.Icc (0 : ℝ) T × Ω ↦
      (u : Set.Icc (0 : ℝ) T × Ω → ℝ) p * (v : Set.Icc (0 : ℝ) T × Ω → ℝ) p)
      ((timeMeasure T).prod P) :=
    (Lp.memLp (u : Lp ℝ 2 (ambMeasure T P))).integrable_mul
      (Lp.memLp (v : Lp ℝ 2 (ambMeasure T P)))
  rw [inner_progL2_ambMeasure]; exact integral_prod _ hint

/-- Squared norm identity on `ProgL2 ℱ P` as an iterated expectation of time-integrated squares. -/
theorem norm_progL2_sq_eq [SFinite P] (u : ProgL2 ℱ P) :
    ‖u‖ ^ 2 = ∫ ω, (∫ t : Set.Icc (0 : ℝ) T,
      ((u : Set.Icc (0 : ℝ) T × Ω → ℝ) (t, ω)) ^ 2 ∂(timeMeasure T)) ∂P := by
  rw [← real_inner_self_eq_norm_sq, inner_progL2_eq]; simp_rw [sq]

/-- Constructor building an element of `ProgL2 ℱ P` from a progressively measurable process `u`. -/
noncomputable def mkProgL2 (u : Set.Icc (0 : ℝ) T → Ω → ℝ)
    (hu_prog : MeasureTheory.IsProgressive ℱ u)
    (hu_mem : MemLp (Function.uncurry u) 2 (ambMeasure T P)) : ProgL2 ℱ P :=
  ⟨hu_mem.toLp (Function.uncurry u), by
    rw [mem_lpMeas_iff_aestronglyMeasurable]
    exact ((ℱ.measurable_progressive_iff (f := Function.uncurry u)).mpr
      hu_prog).stronglyMeasurable.aestronglyMeasurable.congr hu_mem.coeFn_toLp.symm⟩

/-- Almost-everywhere evaluation rule for `mkProgL2`. -/
theorem mkProgL2_coeFn (u : Set.Icc (0 : ℝ) T → Ω → ℝ) (hu_prog : MeasureTheory.IsProgressive ℱ u)
    (hu_mem : MemLp (Function.uncurry u) 2 (ambMeasure T P)) :
    (mkProgL2 u hu_prog hu_mem : Set.Icc (0 : ℝ) T × Ω → ℝ) =ᵐ[ambMeasure T P]
      Function.uncurry u :=
  hu_mem.coeFn_toLp

/-- Iterated-integrability criterion for `MemLp (Function.uncurry u) 2 (ambMeasure T P)`. -/
theorem memLp_uncurry_two_of_iterated [SFinite P] {u : Set.Icc (0 : ℝ) T → Ω → ℝ}
    (hu_prog : MeasureTheory.IsProgressive ℱ u)
    (hu_time : ∀ᵐ ω ∂P, Integrable (fun t : Set.Icc (0 : ℝ) T ↦ (u t ω) ^ 2) (timeMeasure T))
    (hu_om : Integrable (fun ω ↦ ∫ t : Set.Icc (0 : ℝ) T, (u t ω) ^ 2 ∂(timeMeasure T)) P) :
    MemLp (Function.uncurry u) 2 (ambMeasure T P) := by
  have hmeas : Measurable (Function.uncurry u) :=
    ((ℱ.measurable_progressive_iff (f := Function.uncurry u)).mpr hu_prog).mono
      (progressive_le_prod ℱ) le_rfl
  rw [memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable, ambMeasure_def,
    integrable_prod_iff' (hmeas.pow_const 2).aestronglyMeasurable]
  refine ⟨hu_time, hu_om.congr (Eventually.of_forall fun ω ↦ ?_)⟩
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ (Real.norm_of_nonneg (sq_nonneg _)).symm)

end Spaces

section MixedSpaces

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {T : ℝ}
  {ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ} {P : Measure Ω}

/-- Pathwise squared `L²([0, T])` norm `ω ↦ ∫_0^T u(t, ω)² dt` of `u : ProgL2 ℱ P`. -/
noncomputable def pathL2Sq (u : ProgL2 ℱ P) (ω : Ω) : ℝ :=
  ∫ t : Set.Icc (0 : ℝ) T, ((u : Set.Icc (0 : ℝ) T × Ω → ℝ) (t, ω)) ^ 2 ∂(timeMeasure T)

theorem pathL2Sq_def (u : ProgL2 ℱ P) (ω : Ω) :
    pathL2Sq u ω = ∫ t : Set.Icc (0 : ℝ) T,
      ((u : Set.Icc (0 : ℝ) T × Ω → ℝ) (t, ω)) ^ 2 ∂(timeMeasure T) := by rfl

/-- Pathwise `L²([0, T])` norm `ω ↦ √(∫_0^T u(t, ω)² dt)` of `u : ProgL2 ℱ P`. -/
noncomputable def pathL2Norm (u : ProgL2 ℱ P) (ω : Ω) : ℝ := Real.sqrt (pathL2Sq u ω)

theorem pathL2Sq_nonneg (u : ProgL2 ℱ P) (ω : Ω) : 0 ≤ pathL2Sq u ω :=
  integral_nonneg fun _ ↦ sq_nonneg _

theorem pathL2Norm_nonneg (u : ProgL2 ℱ P) (ω : Ω) : 0 ≤ pathL2Norm u ω := Real.sqrt_nonneg _

@[simp]
theorem sq_pathL2Norm (u : ProgL2 ℱ P) (ω : Ω) : (pathL2Norm u ω) ^ 2 = pathL2Sq u ω :=
  Real.sq_sqrt (pathL2Sq_nonneg u ω)

/-- For `P`-almost every `ω`, `t ↦ u(t, ω)²` is integrable on `[0, T]`. -/
theorem ae_integrable_time_sq [SFinite P] (u : ProgL2 ℱ P) :
    ∀ᵐ ω ∂P, Integrable (fun t : Set.Icc (0 : ℝ) T ↦
      ((u : Set.Icc (0 : ℝ) T × Ω → ℝ) (t, ω)) ^ 2) (timeMeasure T) :=
  ((Lp.memLp (u : Lp ℝ 2 (ambMeasure T P))).integrable_sq).prod_left_ae

/-- `pathL2Sq u` is `P`-integrable for every `u : ProgL2 ℱ P`. -/
theorem integrable_pathL2Sq [SFinite P] (u : ProgL2 ℱ P) : Integrable (pathL2Sq u) P :=
  ((Lp.memLp (u : Lp ℝ 2 (ambMeasure T P))).integrable_sq).integral_prod_right

/-- The expectation of `pathL2Sq u` equals `‖u‖ ^ 2`. -/
theorem integral_pathL2Sq_eq_norm_sq [SFinite P] (u : ProgL2 ℱ P) :
    ∫ ω, pathL2Sq u ω ∂P = ‖u‖ ^ 2 := (norm_progL2_sq_eq u).symm

/-- Membership in `ℒ^∞(Ω, L²([0, T]))` (`\label{eq:definition_ess_sup}`). -/
def MemProgLinftyL2 (u : ProgL2 ℱ P) : Prop :=
  essSup (fun ω ↦ ENNReal.ofReal (pathL2Sq u ω)) P < ⊤

@[simp]
theorem memProgLinftyL2_iff (u : ProgL2 ℱ P) :
    MemProgLinftyL2 u ↔ essSup (fun ω ↦ ENNReal.ofReal (pathL2Sq u ω)) P < ⊤ := by rfl

/-- Essential supremum `M_γ(u)` (`\label{eq:definition_ess_sup}`). -/
noncomputable def essSupPathL2Sq (u : ProgL2 ℱ P) : ℝ :=
  (essSup (fun ω ↦ ENNReal.ofReal (pathL2Sq u ω)) P).toReal

/-- Definitional unfolding of `essSupPathL2Sq`. -/
theorem essSupPathL2Sq_def (u : ProgL2 ℱ P) :
    essSupPathL2Sq u = (essSup (fun ω ↦ ENNReal.ofReal (pathL2Sq u ω)) P).toReal := by rfl

theorem essSupPathL2Sq_nonneg (u : ProgL2 ℱ P) : 0 ≤ essSupPathL2Sq u := ENNReal.toReal_nonneg

/-- Upper bound `essSupPathL2Sq u ≤ C` from an a.e. bound `pathL2Sq u ω ≤ C` and `0 ≤ C`. -/
theorem essSupPathL2Sq_le_of_ae {u : ProgL2 ℱ P} {C : ℝ} (hC : 0 ≤ C)
    (hae : ∀ᵐ ω ∂P, pathL2Sq u ω ≤ C) : essSupPathL2Sq u ≤ C := by
  rw [essSupPathL2Sq_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (essSup_le_of_ae_le _ (hae.mono fun _ h ↦ ENNReal.ofReal_le_ofReal h))).trans_eq
    (ENNReal.toReal_ofReal hC)

/-- Under `MemProgLinftyL2 u`, `pathL2Sq u ω ≤ essSupPathL2Sq u` holds `P`-almost everywhere. -/
theorem ae_pathL2Sq_le_essSupPathL2Sq {u : ProgL2 ℱ P} (hu : MemProgLinftyL2 u) :
    ∀ᵐ ω ∂P, pathL2Sq u ω ≤ essSupPathL2Sq u := by
  filter_upwards [ENNReal.ae_le_essSup (fun ω ↦ ENNReal.ofReal (pathL2Sq u ω))] with ω hω
  rwa [essSupPathL2Sq, ← ENNReal.ofReal_le_iff_le_toReal hu.ne]

/-- Characterization of `MemProgLinftyL2 u` via an a.e. finite upper bound on `pathL2Sq u`. -/
theorem memProgLinftyL2_iff_exists_bound (u : ProgL2 ℱ P) :
    MemProgLinftyL2 u ↔ ∃ C : ℝ, ∀ᵐ ω ∂P, pathL2Sq u ω ≤ C := by
  refine ⟨fun hu ↦ ⟨essSupPathL2Sq u, ae_pathL2Sq_le_essSupPathL2Sq hu⟩, fun ⟨C, hC⟩ ↦ ?_⟩
  refine lt_of_le_of_lt (essSup_le_of_ae_le (ENNReal.ofReal C) ?_) ENNReal.ofReal_lt_top
  filter_upwards [hC] with ω hω using ENNReal.ofReal_le_ofReal hω

/-- Membership in `ℒ⁴(Ω, L²([0, T]))` (`\label{eq:assumption_on_optimal_strategy_for_stability}`).
-/
def MemProgL4L2 (u : ProgL2 ℱ P) : Prop := Integrable (fun ω ↦ (pathL2Sq u ω) ^ 2) P

@[simp]
theorem memProgL4L2_iff (u : ProgL2 ℱ P) :
    MemProgL4L2 u ↔ Integrable (fun ω ↦ (pathL2Sq u ω) ^ 2) P := by rfl

end MixedSpaces

section SliceCondExp

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {T : ℝ}

/-- Orthogonal projection `Lp ℝ 2 (ambMeasure T P) →L[ℝ] ProgL2 ℱ P` realizing progressive
conditional expectation in `L²`. -/
noncomputable def progCondExpL2 (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω) :
    Lp ℝ 2 (ambMeasure T P) →L[ℝ] ProgL2 ℱ P :=
  MeasureTheory.condExpL2 ℝ ℝ (progressive_le_prod ℱ)

theorem progCondExpL2_def (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω) :
    progCondExpL2 ℱ P = MeasureTheory.condExpL2 ℝ ℝ (progressive_le_prod ℱ) := by rfl

@[simp]
theorem progCondExpL2_coe (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω)
    (u : ProgL2 ℱ P) : progCondExpL2 ℱ P (u : Lp ℝ 2 (ambMeasure T P)) = u := by
  have : Fact (ℱ.progressive ≤ Prod.instMeasurableSpace) := ⟨progressive_le_prod ℱ⟩
  rw [progCondExpL2, condExpL2]; exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self u

theorem norm_progCondExpL2_le (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω)
    (W : Lp ℝ 2 (ambMeasure T P)) : ‖progCondExpL2 ℱ P W‖ ≤ ‖W‖ :=
  norm_condExpL2_le (progressive_le_prod ℱ) W

/-- Orthogonal projection identity `⟪v, progCondExpL2 ℱ P W⟫_ℝ = ∫ v * W ∂(ambMeasure T P)`. -/
theorem inner_progCondExpL2_right (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω)
    (v : ProgL2 ℱ P) (W : Lp ℝ 2 (ambMeasure T P)) :
    ⟪v, progCondExpL2 ℱ P W⟫_ℝ = ∫ p : Set.Icc (0 : ℝ) T × Ω,
      (v : Set.Icc (0 : ℝ) T × Ω → ℝ) p * (W : Set.Icc (0 : ℝ) T × Ω → ℝ) p ∂(ambMeasure T P) := by
  rw [real_inner_comm]
  change ⟪(condExpL2 ℝ ℝ (progressive_le_prod ℱ) W : Lp ℝ 2 (ambMeasure T P)),
    (v : Lp ℝ 2 (ambMeasure T P))⟫_ℝ = _
  rw [inner_condExpL2_eq_inner_fun (progressive_le_prod ℱ) W (v : Lp ℝ 2 (ambMeasure T P))
    (lpMeas.aestronglyMeasurable v), L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp)

/-- Ambient `L¹` progressive conditional expectation `(ambMeasure T P)[W | ℱ.progressive]`. -/
noncomputable def progCondExpL1 (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω)
    (W : Set.Icc (0 : ℝ) T × Ω → ℝ) : Set.Icc (0 : ℝ) T × Ω → ℝ :=
  (ambMeasure T P)[W | ℱ.progressive]

/-- Lift of `Z : Lp ℝ 2 P` to a time-constant element of `Lp ℝ 2 (ambMeasure T P)`. -/
noncomputable def liftOmegaL2 (T : ℝ) (P : Measure Ω) [SFinite P] (Z : Lp ℝ 2 P) :
    Lp ℝ 2 (ambMeasure T P) :=
  ((Lp.memLp Z).comp_snd (timeMeasure T)).toLp (fun p ↦ (Z : Ω → ℝ) p.2)

theorem liftOmegaL2_coeFn (T : ℝ) (P : Measure Ω) [SFinite P] (Z : Lp ℝ 2 P) :
    (liftOmegaL2 T P Z : Set.Icc (0 : ℝ) T × Ω → ℝ) =ᵐ[ambMeasure T P]
      fun p ↦ (Z : Ω → ℝ) p.2 := ((Lp.memLp Z).comp_snd (timeMeasure T)).coeFn_toLp

private noncomputable def sliceToL1 {α β : Type*} [MeasurableSpace β]
    (ν : Measure β) (F : α × β → ℝ) (x : α) : Lp ℝ 1 ν := by
  classical exact if h : Integrable (fun y ↦ F (x, y)) ν then h.toL1 (fun y ↦ F (x, y)) else 0

private noncomputable def setIntegralCLM {β : Type*} [MeasurableSpace β] (ν : Measure β)
    (A : Set β) : Lp ℝ 1 ν →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ∫ y in A, (u : β → ℝ) y ∂ν
      map_add' := fun u v ↦ by
        rw [← integral_add (L1.integrable_coeFn u).integrableOn
          (L1.integrable_coeFn v).integrableOn]
        exact integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_add u v))
      map_smul' := fun c u ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        exact integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_smul c u)) }
    1 (fun u ↦ by
      rw [one_mul]; exact (norm_integral_le_integral_norm _).trans <|
        (setIntegral_le_integral (L1.integrable_coeFn u).norm
          (Eventually.of_forall fun _ ↦ norm_nonneg _)).trans (L1.norm_eq_integral_norm u).symm.le)

private theorem sliceToL1_of_integrable {α β : Type*} [MeasurableSpace β]
    (ν : Measure β) (F : α × β → ℝ) (x : α) (hx : Integrable (fun y ↦ F (x, y)) ν) :
    sliceToL1 ν F x = hx.toL1 (fun y ↦ F (x, y)) := by
  classical exact dite_eq_left_of_eq_true (eq_true hx)

private theorem sliceToL1_empty {α β : Type*} [MeasurableSpace β]
    (ν : Measure β) : sliceToL1 ν ((∅ : Set (α × β)).indicator fun _ ↦ (1 : ℝ)) = 0 := by
  ext1 x; dsimp only [Pi.zero_apply]; rw [indicator_empty]
  exact (sliceToL1_of_integrable ν _ x (integrable_zero β ℝ ν)).trans (Integrable.toL1_zero _)

private theorem setIntegralCLM_sliceToL1 {α β : Type*} [MeasurableSpace β]
    {ν : Measure β} (A : Set β) {F : α × β → ℝ} {x : α} (hx : Integrable (fun y ↦ F (x, y)) ν) :
    setIntegralCLM ν A (sliceToL1 ν F x) = ∫ y in A, F (x, y) ∂ν := by
  rw [sliceToL1_of_integrable ν F x hx]; exact integral_congr_ae (ae_restrict_of_ae hx.coeFn_toL1)

private theorem norm_sliceToL1_sub_eq {α β : Type*} [MeasurableSpace β]
    {ν : Measure β} {F G : α × β → ℝ} {x : α}
    (hF : Integrable (fun y ↦ F (x, y)) ν) (hG : Integrable (fun y ↦ G (x, y)) ν) :
    ‖sliceToL1 ν F x - sliceToL1 ν G x‖ = ∫ y, ‖F (x, y) - G (x, y)‖ ∂ν := by
  rw [sliceToL1_of_integrable ν F x hF, sliceToL1_of_integrable ν G x hG,
    ← Integrable.toL1_sub, L1.norm_eq_integral_norm]
  exact integral_congr_ae ((hF.sub hG).coeFn_toL1.mono fun _ hy ↦ congrArg norm hy)

private theorem sliceToL1_indicator_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ν : Measure β) [IsFiniteMeasure ν] {s : Set (α × β)} (hs : MeasurableSet s) (c : ℝ) (x : α) :
    sliceToL1 ν (s.indicator fun _ ↦ c) x =
      ((integrable_const c).indicator (measurable_prodMk_left hs)).toL1
        ((Prod.mk x ⁻¹' s).indicator fun _ ↦ c) := by
  have hfun : (fun y ↦ s.indicator (fun _ ↦ c) (x, y)) =
      (Prod.mk x ⁻¹' s).indicator fun _ ↦ c := by ext y; by_cases hxy : (x, y) ∈ s <;> simp [hxy]
  rw [sliceToL1_of_integrable ν _ x (hfun ▸ (integrable_const c).indicator
    (measurable_prodMk_left hs))]
  exact (Integrable.toL1_eq_toL1_iff _ _ _ _).mpr (Eventually.of_forall (congr_fun hfun))

private theorem aestronglyMeasurable_sliceToL1_indicator_one {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    [IsFiniteMeasure ν] {s : Set (α × β)} (hs : MeasurableSet s) :
    AEStronglyMeasurable (sliceToL1 ν (s.indicator fun _ ↦ (1 : ℝ))) μ := by
  refine MeasurableSpace.induction_on_inter
    (C := fun t _ ↦ AEStronglyMeasurable (sliceToL1 ν (t.indicator fun _ ↦ (1 : ℝ))) μ)
    generateFrom_prod.symm isPiSystem_prod ?_ ?_ ?_ ?_ s hs
  · rw [sliceToL1_empty]; exact aestronglyMeasurable_zero
  · rintro _ ⟨A, hA, B, hB, rfl⟩
    let vB : Lp ℝ 1 ν := ((integrable_const (1 : ℝ)).indicator hB).toL1 (B.indicator fun _ ↦ 1)
    refine ((stronglyMeasurable_const (b := vB)).indicator hA).aestronglyMeasurable.congr
      (Eventually.of_forall fun x ↦ ?_)
    rw [sliceToL1_indicator_eq ν (hA.prod hB) 1 x]
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx]
      exact (Integrable.toL1_eq_toL1_iff _ _ _ _).mpr (Eventually.of_forall fun _ ↦ by simp [hx])
    · rw [indicator_of_notMem hx, ← Integrable.toL1_zero (integrable_zero β ℝ ν)]
      exact (Integrable.toL1_eq_toL1_iff _ _ _ _).mpr (Eventually.of_forall fun _ ↦ by simp [hx])
  · intro t ht htm
    let vU : Lp ℝ 1 ν := (integrable_const (1 : ℝ)).toL1 (fun _ ↦ (1 : ℝ))
    have hu : AEStronglyMeasurable
        (sliceToL1 ν ((Set.univ : Set (α × β)).indicator fun _ ↦ (1 : ℝ))) μ :=
      (aestronglyMeasurable_const (b := vU)).congr (Eventually.of_forall fun x ↦ by
        rw [sliceToL1_indicator_eq ν MeasurableSet.univ 1 x]
        exact (Integrable.toL1_eq_toL1_iff _ _ _ _).mpr (Eventually.of_forall fun _ ↦ by simp))
    refine (hu.sub htm).congr (Eventually.of_forall fun x ↦ ?_)
    rw [Pi.sub_apply, sliceToL1_indicator_eq ν MeasurableSet.univ 1 x,
      sliceToL1_indicator_eq ν ht 1 x, sliceToL1_indicator_eq ν ht.compl 1 x, ← Integrable.toL1_sub]
    exact (Integrable.toL1_eq_toL1_iff _ _ _ _).mpr
      (Eventually.of_forall fun y ↦ by by_cases hxy : (x, y) ∈ t <;> simp [hxy])
  · intro g hdisj hgm hg_ih
    let G : ℕ → Set (α × β) := fun N ↦ ⋃ n ∈ Finset.range N, g n
    have hG_meas : ∀ N, MeasurableSet (G N) := fun N ↦
      Finset.measurableSet_biUnion _ fun n _ ↦ hgm n
    have hG_aem : ∀ N, AEStronglyMeasurable (sliceToL1 ν ((G N).indicator fun _ ↦ (1 : ℝ))) μ := by
      intro N; induction N with
      | zero =>
        have h0 : G 0 = ∅ := by simp [G]
        rw [h0, sliceToL1_empty]; exact aestronglyMeasurable_zero
      | succ N ih =>
        have hGN : G (N + 1) = G N ∪ g N := by
          ext z; simp only [G, mem_iUnion, Finset.mem_range, mem_union]
          exact ⟨fun ⟨i, hi, hz⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp hi).elim
            (fun h ↦ Or.inl ⟨i, h, hz⟩) (fun h ↦ Or.inr (h ▸ hz)),
            fun h ↦ h.elim (fun ⟨i, hi, hz⟩ ↦ ⟨i, Nat.lt_succ_of_lt hi, hz⟩)
              (fun hz ↦ ⟨N, Nat.lt_succ_self N, hz⟩)⟩
        have hdisjN : Disjoint (G N) (g N) := Set.disjoint_left.mpr fun z hzG hzg ↦ by
          obtain ⟨n, hn, hzn⟩ := mem_iUnion₂.mp hzG
          exact Set.disjoint_left.mp (hdisj (Finset.mem_range.mp hn).ne) hzn hzg
        refine (ih.add (hg_ih N)).congr (Eventually.of_forall fun x ↦ ?_)
        rw [Pi.add_apply, sliceToL1_indicator_eq ν (hG_meas N) 1 x,
          sliceToL1_indicator_eq ν (hgm N) 1 x, sliceToL1_indicator_eq ν (hG_meas (N + 1)) 1 x,
          ← Integrable.toL1_add]
        refine (Integrable.toL1_eq_toL1_iff _ _ _ _).mpr (Eventually.of_forall fun _ ↦ ?_)
        rw [show Prod.mk x ⁻¹' G (N + 1) = (Prod.mk x ⁻¹' G N) ∪ (Prod.mk x ⁻¹' g N) by
          rw [hGN, preimage_union], indicator_union_of_disjoint (hdisjN.preimage _)]; rfl
    refine aestronglyMeasurable_of_tendsto_ae atTop hG_aem (Eventually.of_forall fun x ↦ ?_)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    let diffFn : ℕ → β → ℝ := fun N y ↦
      ‖(G N).indicator (fun _ ↦ (1 : ℝ)) (x, y) - (⋃ n, g n).indicator (fun _ ↦ (1 : ℝ)) (x, y)‖
    simp_rw [show ∀ N, ‖sliceToL1 ν ((G N).indicator fun _ ↦ (1 : ℝ)) x -
        sliceToL1 ν ((⋃ n, g n).indicator fun _ ↦ (1 : ℝ)) x‖ = ∫ y, diffFn N y ∂ν from fun N ↦
      norm_sliceToL1_sub_eq ((integrable_const 1).indicator (measurable_prodMk_left (hG_meas N)))
        ((integrable_const 1).indicator (measurable_prodMk_left (MeasurableSet.iUnion hgm)))]
    have hdom := tendsto_integral_of_dominated_convergence (F := diffFn) (f := fun _ ↦ (0 : ℝ))
      (fun _ : β ↦ (1 : ℝ))
      (fun N ↦ (((measurable_const.indicator (hG_meas N)).comp measurable_prodMk_left).sub
        ((measurable_const.indicator (MeasurableSet.iUnion hgm)).comp
          measurable_prodMk_left)).norm.aestronglyMeasurable)
      (integrable_const (μ := ν) 1)
      (fun N ↦ Eventually.of_forall fun y ↦ by
        dsimp only [diffFn]; rw [Real.norm_of_nonneg (norm_nonneg _)]
        by_cases h1 : (x, y) ∈ G N <;> by_cases h2 : (x, y) ∈ ⋃ n, g n <;> simp [h1, h2])
      (Eventually.of_forall fun y ↦ by
        by_cases hy : (x, y) ∈ ⋃ n, g n
        · obtain ⟨n₀, hn₀⟩ := mem_iUnion.mp hy; refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_gt_atTop n₀] with N hN
          have hyN : (x, y) ∈ G N := mem_iUnion₂.mpr ⟨n₀, Finset.mem_range.mpr hN, hn₀⟩
          simp [diffFn, indicator_of_mem hy, indicator_of_mem hyN]
        · refine tendsto_const_nhds.congr' (Eventually.of_forall fun N ↦ ?_)
          have hyN : (x, y) ∉ G N := fun h ↦
            hy (let ⟨n, _, hn⟩ := mem_iUnion₂.mp h; mem_iUnion.mpr ⟨n, hn⟩)
          simp [diffFn, indicator_of_notMem hy, indicator_of_notMem hyN])
    rwa [integral_zero] at hdom

private theorem integrable_sliceToL1 {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {F : α × β → ℝ} (hF : Integrable F (μ.prod ν)) : Integrable (sliceToL1 ν F) μ := by
  have hae_meas : AEStronglyMeasurable (sliceToL1 ν F) μ := by
    refine Integrable.induction (μ := μ.prod ν)
      (P := fun f ↦ AEStronglyMeasurable (sliceToL1 ν f) μ) ?_ ?_ ?_ ?_ hF
    · intro c s hs _
      refine ((aestronglyMeasurable_sliceToL1_indicator_one (μ := μ) (ν := ν) hs).const_smul
        c).congr (Eventually.of_forall fun x ↦ ?_)
      rw [Pi.smul_apply, sliceToL1_indicator_eq ν hs 1 x, sliceToL1_indicator_eq ν hs c x,
        ← Integrable.toL1_smul]
      exact (Integrable.toL1_eq_toL1_iff _ _ _ _).mpr
        (Eventually.of_forall fun y ↦ by by_cases hxy : (x, y) ∈ s <;> simp [hxy])
    · intro f g _ hf hg hPf hPg; refine (hPf.add hPg).congr ?_
      filter_upwards [hf.prod_right_ae, hg.prod_right_ae] with x hfx hgx
      rw [Pi.add_apply, sliceToL1_of_integrable ν f x hfx, sliceToL1_of_integrable ν g x hgx,
        sliceToL1_of_integrable ν (f + g) x (hfx.add hgx), ← Integrable.toL1_add]; rfl
    · rw [← isSeqClosed_iff_isClosed]; intro u f hu huf
      refine TendstoInMeasure.aestronglyMeasurable (u := atTop) hu (tendstoInMeasure_iff_eNorm.mpr
        fun ε hε hεtop ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ ↦ (0 : ℝ≥0∞))
          (h := fun n ↦ ‖u n - f‖ₑ / ε) tendsto_const_nhds ?_ (fun _ ↦ zero_le) ?_)
      · have hnorm0 : Tendsto (fun n ↦ ‖u n - f‖ₑ) atTop (𝓝 0) := by
          simpa using ((continuous_sub_right f).tendsto f |>.comp huf).eNorm
        simpa [ENNReal.zero_div] using ENNReal.Tendsto.div_const hnorm0 (Or.inr hε.ne')
      · intro n; dsimp only
        let diff_n : α × β → ℝ := (u n : α × β → ℝ) - (f : α × β → ℝ)
        let g_n : α → ℝ≥0∞ := fun x ↦ ∫⁻ y, ‖diff_n (x, y)‖ₑ ∂ν
        have hd_meas : Measurable fun z ↦ ‖diff_n z‖ₑ :=
          ((Lp.stronglyMeasurable (u n)).sub (Lp.stronglyMeasurable f)).eNorm
        have hae : ∀ᵐ x ∂μ, ‖sliceToL1 ν (u n) x - sliceToL1 ν f x‖ₑ = g_n x := by
          filter_upwards [(L1.integrable_coeFn (u n)).prod_right_ae,
            (L1.integrable_coeFn f).prod_right_ae] with x hun hf_x
          change ‖sliceToL1 ν (u n) x - sliceToL1 ν f x‖ₑ =
            ∫⁻ y, ‖((fun y ↦ (u n : α × β → ℝ) (x, y)) - fun y ↦ (f : α × β → ℝ) (x, y)) y‖ₑ ∂ν
          rw [← eNorm_integral_norm_eq_lintegral_eNorm (hun.sub hf_x), eNorm_eq_iff_norm_eq,
            norm_sliceToL1_sub_eq hun hf_x,
            Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]; rfl
        have hmeas_eq :
            μ {x | ε ≤ ‖sliceToL1 ν (u n) x - sliceToL1 ν f x‖ₑ} = μ {x | ε ≤ g_n x} :=
          measure_congr (hae.mono fun x hx ↦ by simp only [mem_ofPred_eq, hx])
        rw [hmeas_eq, ENNReal.le_div_iff_mul_le (Or.inl hε.ne') (Or.inl hεtop), mul_comm]
        refine (mul_meas_ge_le_lintegral₀ hd_meas.lintegral_prod_right'.aemeasurable ε).trans_eq ?_
        rw [← lintegral_prod (fun z ↦ ‖diff_n z‖ₑ) hd_meas.aemeasurable]
        dsimp only [diff_n]
        rw [← eLpNorm_one_eq_lintegral_eNorm
          ((Lp.aestronglyMeasurable (u n)).sub (Lp.aestronglyMeasurable f)),
          ← eLpNorm_congr_ae (Lp.coeFn_sub (u n) f), ← Lp.eNorm_def]
    · intro f g hfg hf hPf; refine hPf.congr ?_
      filter_upwards [Measure.ae_ae_of_ae_prod hfg, hf.prod_right_ae] with x hfgx hfx
      rw [sliceToL1_of_integrable ν f x hfx, sliceToL1_of_integrable ν g x (hfx.congr hfgx)]
      exact (Integrable.toL1_eq_toL1_iff _ _ _ _).mpr hfgx
  refine ⟨hae_meas, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
  have hlin : (∫⁻ x, ‖sliceToL1 ν F x‖ₑ ∂μ) = ∫⁻ x, ‖∫ y, ‖F (x, y)‖ ∂ν‖ₑ ∂μ := by
    refine lintegral_congr_ae ?_; filter_upwards [hF.prod_right_ae] with x hFx
    rw [eNorm_eq_iff_norm_eq, Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
      sliceToL1_of_integrable ν F x hFx, L1.norm_eq_integral_norm]
    exact integral_congr_ae (hFx.coeFn_toL1.mono fun _ hy ↦ congrArg norm hy)
  rw [hlin]; exact hF.integral_norm_prod_left.2

private noncomputable def sliceRealL1 (T : ℝ) (P : Measure Ω) (F : Set.Icc (0 : ℝ) T × Ω → ℝ)
    (s : ℝ) : Lp ℝ 1 P := if hs : s ∈ Set.Icc (0 : ℝ) T then sliceToL1 P F ⟨s, hs⟩ else 0

private theorem integrable_sliceRealL1 {P : Measure Ω} [IsFiniteMeasure P]
    {F : Set.Icc (0 : ℝ) T × Ω → ℝ} (hF : Integrable F (ambMeasure T P)) :
    Integrable (sliceRealL1 T P F) (volume : Measure ℝ) := by
  have hint_on : IntegrableOn (sliceRealL1 T P F) (Set.Icc (0 : ℝ) T) (volume : Measure ℝ) := by
    rw [← integrable_timeMeasure_iff]
    exact (integrable_sliceToL1 hF).congr (Eventually.of_forall fun t ↦ by simp [sliceRealL1, t.2])
  have heq : (Set.Icc (0 : ℝ) T).indicator (sliceRealL1 T P F) = sliceRealL1 T P F := by
    ext1 s; by_cases hs : s ∈ Set.Icc (0 : ℝ) T <;> simp [sliceRealL1, hs]
  rw [← heq]; exact hint_on.integrable_indicator measurableSet_Icc

private theorem setIntegralCLM_average_sliceRealL1 {P : Measure Ω} [IsFiniteMeasure P]
    {F : Set.Icc (0 : ℝ) T × Ω → ℝ} (hF : Integrable F (ambMeasure T P))
    (t : Set.Icc (0 : ℝ) T) {r : ℝ} (htr : t.1 < r) (hrT : r ≤ T) (A : Set Ω) :
    setIntegralCLM P A (⨍ s in Set.Icc t.1 r, sliceRealL1 T P F s ∂volume) =
      (r - t.1)⁻¹ * ∫ p in (Subtype.val ⁻¹' Set.Icc t.1 r) ×ˢ A, F p ∂(ambMeasure T P) := by
  have hint : Integrable (sliceRealL1 T P F) (volume.restrict (Set.Icc t.1 r)) :=
    (integrable_sliceRealL1 hF).integrableOn
  have hvol : (volume.restrict (Set.Icc t.1 r)).real Set.univ = r - t.1 := by
    rw [Measure.real, Measure.restrict_apply_univ, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr htr.le)]
  rw [average_eq, map_smul, smul_eq_mul, ← (setIntegralCLM P A).integral_comp_comm hint, hvol]
  congr 1
  have hsub : Set.Icc t.1 r ⊆ Set.Icc (0 : ℝ) T := Icc_subset_Icc t.2.1 hrT
  rw [ambMeasure_def, setIntegral_prod _ hF.integrableOn,
    ← integral_indicator (measurable_subtype_coe measurableSet_Icc)]
  have hfun :
      (fun s : Set.Icc (0 : ℝ) T ↦
        (Subtype.val ⁻¹' Set.Icc t.1 r).indicator (fun q ↦ ∫ ω in A, F (q, ω) ∂P) s)
        =ᵐ[timeMeasure T]
      fun s : Set.Icc (0 : ℝ) T ↦
        (Set.Icc t.1 r).indicator (fun u ↦ setIntegralCLM P A (sliceRealL1 T P F u)) s.1 := by
    filter_upwards [hF.prod_right_ae] with s hs_int
    by_cases hs : s.1 ∈ Set.Icc t.1 r
    · have hs' : s ∈ Subtype.val ⁻¹' Set.Icc t.1 r := hs
      rw [indicator_of_mem hs', indicator_of_mem hs]
      simp only [sliceRealL1, s.2, dite_true]; exact (setIntegralCLM_sliceToL1 A hs_int).symm
    · have hs' : s ∉ Subtype.val ⁻¹' Set.Icc t.1 r := hs
      rw [indicator_of_notMem hs', indicator_of_notMem hs]
  rw [integral_congr_ae hfun, integral_timeMeasure, integral_indicator measurableSet_Icc,
    Measure.restrict_restrict measurableSet_Icc, inter_eq_self_of_subset_left hsub]

/-- **Fundamental slicewise conditional expectation theorem**: for any finite measure `P` and any
`ambMeasure T P`-integrable process `W`, at `timeMeasure T`-almost every `t ∈ [0, T]` the slice of
`(ambMeasure T P)[W | ℱ.progressive]` agrees `P`-almost everywhere with
`P[fun ω ↦ W (t, ω) | ℱ t]`. -/
theorem ae_time_progCondExp_ae_eq_condExp (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ)
    (P : Measure Ω) [IsFiniteMeasure P] {W : Set.Icc (0 : ℝ) T × Ω → ℝ}
    (hW : Integrable W (ambMeasure T P)) :
    ∀ᵐ t : Set.Icc (0 : ℝ) T ∂(timeMeasure T),
      (fun ω ↦ ((ambMeasure T P)[W | ℱ.progressive]) (t, ω)) =ᵐ[P]
        P[fun ω ↦ W (t, ω) | ℱ t] := by
  by_cases hT : 0 < T
  swap; · rw [timeMeasure_eq_zero_of_nonpos (not_lt.mp hT), ae_zero]; exact eventually_bot
  let M : Set.Icc (0 : ℝ) T × Ω → ℝ := (ambMeasure T P)[W | ℱ.progressive]
  have hM_int : Integrable M (ambMeasure T P) := integrable_condExp
  have hM_adapted : ∀ t : Set.Icc (0 : ℝ) T, StronglyMeasurable[ℱ t] (fun ω ↦ M (t, ω)) :=
    fun t ↦ (((ℱ.measurable_progressive_iff (f := M)).mp
      stronglyMeasurable_condExp.measurable).adapted t).stronglyMeasurable
  let v := IsUnifLocDoublingMeasure.vitaliFamily (volume : Measure ℝ) 1
  have hcomap_ae : ∀ {Q : ℝ → Prop}, (∀ᵐ x ∂(volume : Measure ℝ), Q x) →
      ∀ᵐ t : Set.Icc (0 : ℝ) T ∂(timeMeasure T), Q t.1 := fun hQ ↦ by
    rw [ae_iff] at hQ ⊢; rw [timeMeasure, comap_subtype_coe_apply measurableSet_Icc]
    exact measure_mono_null (by rintro _ ⟨t, ht, rfl⟩; exact ht) hQ
  have hvit : ∀ {F : Set.Icc (0 : ℝ) T × Ω → ℝ}, Integrable F (ambMeasure T P) →
      ∀ᵐ t : Set.Icc (0 : ℝ) T ∂(timeMeasure T),
        Tendsto (fun r ↦ ⨍ y in Set.Icc t.1 r, sliceRealL1 T P F y ∂volume)
          (𝓝[>] t.1) (𝓝 (sliceRealL1 T P F t.1)) := fun hF ↦ hcomap_ae <| by
    filter_upwards [v.ae_tendsto_average (integrable_sliceRealL1 hF).locallyIntegrable] with x hx
    exact hx.comp (Real.tendsto_Icc_vitaliFamily_right x)
  have hneT : ∀ᵐ x : ℝ ∂volume, x ≠ T := by
    rw [ae_iff]; have hset : {x : ℝ | ¬x ≠ T} = {T} := by ext x; simp
    rw [hset]; exact measure_singleton T
  filter_upwards [hvit hW, hvit hM_int, hcomap_ae hneT, hW.prod_right_ae, hM_int.prod_right_ae]
    with t htW htM htne htW_int htM_int
  refine ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le t) htW_int
    (fun _ _ _ ↦ htM_int.integrableOn) (fun A hA _ ↦ ?_) (hM_adapted t).aestronglyMeasurable
  have hlim : ∀ {F : Set.Icc (0 : ℝ) T × Ω → ℝ} (htF : Integrable (fun ω ↦ F (t, ω)) P),
      Tendsto (fun r ↦ ⨍ y in Set.Icc t.1 r, sliceRealL1 T P F y ∂volume)
        (𝓝[>] t.1) (𝓝 (sliceRealL1 T P F t.1)) →
      Tendsto (fun r ↦ setIntegralCLM P A (⨍ y in Set.Icc t.1 r, sliceRealL1 T P F y ∂volume))
        (𝓝[>] t.1) (𝓝 (∫ ω in A, F (t, ω) ∂P)) := fun {F} htF ht_avg ↦ by
    have hval : setIntegralCLM P A (sliceRealL1 T P F t.1) = ∫ ω in A, F (t, ω) ∂P := by
      simp only [sliceRealL1, t.2, dite_true, setIntegralCLM_sliceToL1 A htF]
    rw [← hval]; exact ((setIntegralCLM P A).continuous.tendsto _).comp ht_avg
  have hev :
      (fun r ↦ setIntegralCLM P A (⨍ y in Set.Icc t.1 r, sliceRealL1 T P M y ∂volume)) =ᶠ[𝓝[>] t.1]
      (fun r ↦ setIntegralCLM P A (⨍ y in Set.Icc t.1 r, sliceRealL1 T P W y ∂volume)) := by
    filter_upwards [Ioo_mem_nhdsGT (lt_of_le_of_ne t.2.2 htne)] with r ⟨htr, hrT⟩
    rw [setIntegralCLM_average_sliceRealL1 hM_int t htr hrT.le A,
      setIntegralCLM_average_sliceRealL1 hW t htr hrT.le A]; congr 1
    exact setIntegral_condExp (progressive_le_prod ℱ) hW
      (measurableSet_progressive_Icc_prod ℱ t r hA)
  exact tendsto_nhds_unique (hlim htM_int htM) ((hlim htW_int htW).congr' hev.symm)

/-- Slicewise `ℱ t`-conditional expectation representation for `progCondExpL2 ℱ P W`. -/
theorem ae_time_progCondExpL2_ae_eq_condExp (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ)
    (P : Measure Ω) [IsFiniteMeasure P] (W : Lp ℝ 2 (ambMeasure T P)) :
    ∀ᵐ t : Set.Icc (0 : ℝ) T ∂(timeMeasure T),
      (fun ω ↦ (progCondExpL2 ℱ P W : Set.Icc (0 : ℝ) T × Ω → ℝ) (t, ω)) =ᵐ[P]
        P[fun ω ↦ (W : Set.Icc (0 : ℝ) T × Ω → ℝ) (t, ω) | ℱ t] := by
  have hL2_eq : (progCondExpL2 ℱ P W : Set.Icc (0 : ℝ) T × Ω → ℝ) =ᵐ[ambMeasure T P]
      (ambMeasure T P)[(W : Set.Icc (0 : ℝ) T × Ω → ℝ) | ℱ.progressive] := by
    have htoLp : (Lp.memLp W).toLp W = W := Lp.ext (Lp.memLp W).coeFn_toLp
    have h := (Lp.memLp W).condExpL2_ae_eq_condExp (𝕜 := ℝ) (progressive_le_prod ℱ)
    rwa [htoLp] at h
  have hW_int : Integrable (W : Set.Icc (0 : ℝ) T × Ω → ℝ) (ambMeasure T P) :=
    (Lp.memLp W).integrable one_le_two
  filter_upwards [Measure.ae_ae_of_ae_prod hL2_eq,
    ae_time_progCondExp_ae_eq_condExp ℱ P hW_int] with t ht_eq ht_ce
  exact EventuallyEq.trans ht_eq ht_ce

/-- Slicewise `ℱ t`-conditional expectation of a time-constant `L¹(P)` random variable `Z`. -/
theorem ae_time_progCondExpL1_const_ae_eq_condExp (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ)
    (P : Measure Ω) [IsFiniteMeasure P] {Z : Ω → ℝ} (hZ : Integrable Z P) :
    ∀ᵐ t : Set.Icc (0 : ℝ) T ∂(timeMeasure T),
      (fun ω ↦ progCondExpL1 ℱ P (fun p ↦ Z p.2) (t, ω)) =ᵐ[P] P[Z | ℱ t] :=
  ae_time_progCondExp_ae_eq_condExp ℱ P (hZ.comp_snd (timeMeasure T))

/-- Slicewise `ℱ t`-conditional expectation of `progCondExpL2 ℱ P (liftOmegaL2 T P Z)`. -/
theorem ae_time_progCondExpL2_liftOmegaL2_ae_eq_condExp (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ)
    (P : Measure Ω) [IsFiniteMeasure P] (Z : Lp ℝ 2 P) :
    ∀ᵐ t : Set.Icc (0 : ℝ) T ∂(timeMeasure T),
      (fun ω ↦
        (progCondExpL2 ℱ P (liftOmegaL2 T P Z) : Set.Icc (0 : ℝ) T × Ω → ℝ) (t, ω)) =ᵐ[P]
        P[(Z : Ω → ℝ) | ℱ t] := by
  filter_upwards [ae_time_progCondExpL2_ae_eq_condExp ℱ P (liftOmegaL2 T P Z),
    Measure.ae_ae_of_ae_prod (liftOmegaL2_coeFn T P Z)] with t ht hZ
  exact EventuallyEq.trans ht (condExp_congr_ae hZ)

end SliceCondExp

end Papers.arxiv_2503_04323
