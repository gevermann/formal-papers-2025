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

public import Papers.arxiv_2503_04323.AprioriEstimates
public import Papers.arxiv_2503_04323.ExponentialMonotonicity
public import Papers.arxiv_2503_04323.IterativeScheme
public import Papers.arxiv_2503_04323.Stability
public import Papers.arxiv_2503_04323.WeakContinuity
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Existence and Large-Slippage Uniqueness Beyond Monotonicity, and Joint Non-Vacuity

Existence of optimal controls and nonlinear Fredholm solutions over countable power-set probability
spaces (`\label{T:existence_beyond_monotonicity}`), large-slippage uniqueness and `ℒ^∞(Ω, L²)`
regularity (`\label{T:existence_uniqueness_beyond_monotonicity}`), and joint non-vacuity checks
on a genuine non-degenerate two-state filtered probability space for `arXiv:2503.04323v1`.

## Main declarations

* `Papers.«arxiv-2503.04323».exists_optimalStrategy_beyond_monotonicity`: global maximizer
  existence on countable power-set probability spaces via weak coercivity and weak sequential
  lower semicontinuity (`\label{T:existence_beyond_monotonicity}`).
* `Papers.«arxiv-2503.04323».isFredholmSolution_of_isOptimalStrategy`: first-order Fredholm
  equation for any global maximizer under `HasBoundedDeriv h`.
* `Papers.«arxiv-2503.04323».exists_optimalStrategy_and_isFredholmSolution_beyond_monotonicity`:
  combined statement of Theorem 2.10 (`\label{T:existence_beyond_monotonicity}`).
* `Papers.«arxiv-2503.04323».existsUnique_optimalStrategy_beyond_monotonicity`: large-`γ`
  existence, uniqueness, `MemProgLinftyL2` regularity, and iterative-scheme convergence
  (`\label{T:existence_uniqueness_beyond_monotonicity}`).
* `Papers.«arxiv-2503.04323».nonvacuity_mainNonlinear`,
  `Papers.«arxiv-2503.04323».nonvacuity_existence_beyond_monotonicity`,
  `Papers.«arxiv-2503.04323».nonvacuity_existenceUnique_beyond_monotonicity`,
  `Papers.«arxiv-2503.04323».nonvacuity_stability_kernel`,
  `Papers.«arxiv-2503.04323».nonvacuity_stability_signals`: joint non-vacuity witnesses.

## Source correspondence

* Sections 2.2, 6.3, and 9 (`Nonlinear_Impact_paper.tex`, lines 495–520, 1384–1388, 1692–1695):
  `\label{T:existence_beyond_monotonicity}`, `\label{ss:everything_together_existence}`,
  `\label{T:existence_uniqueness_beyond_monotonicity}`, and
  `\label{s:proof_existence_uniqueness_beyond_monotonicity}`.
-/

public section

namespace Papers.arxiv_2503_04323

open Bornology Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

section BeyondMonotonicity

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {T : ℝ}

/-- Existence of an optimal trading strategy beyond operator monotonicity on countable power-set
probability spaces (`\label{T:existence_beyond_monotonicity}`, first assertion). -/
theorem exists_optimalStrategy_beyond_monotonicity
    (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω) [Countable Ω]
    [IsProbabilityMeasure P] (hmΩ : mΩ = ⊤) (hT : 0 ≤ T) (X₀ : ℝ) {γ φ ϱ : ℝ}
    (hγ : 0 < γ) (hφ : 0 ≤ φ) (hϱ : 0 ≤ ϱ) {G : ℝ → ℝ → ℝ}
    (hG : IsAdmissibleKernel T G) {K : ℝ≥0} {h : ℝ → ℝ} (hK : LipschitzWith K h)
    (hsub : HasStrictSublinearGrowth h) (α g : ProgL2 ℱ P) (S_T : Lp ℝ 2 P) :
    ∃ u_hat : ProgL2 ℱ P,
      IsOptimalStrategy ℱ P hT X₀ γ φ ϱ hG (LipschitzWith.hasLinearGrowth hK) α g S_T u_hat := by
  have hwlsc := (isWeakSeqLowerSemicontinuous_neg_gainFunctional_of_eq_top ℱ P hmΩ hT X₀ hγ.le
    hφ hϱ hG hK hsub α g S_T).1
  have hcoerc := isNormCoercive_neg_gainFunctional_of_strictSublinear ℱ P hT X₀ hγ hφ hϱ hG
    (LipschitzWith.hasLinearGrowth hK) hsub α g S_T
  have : CompleteSpace (ProgL2 ℱ P) := completeSpace_progL2 ℱ P
  obtain ⟨u_hat, -, hmin, -⟩ := TauCeti.exists_isMinOn_of_isWeakSeqLowerSemicontinuousOn
    TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace ⟨0, mem_univ 0⟩
    TauCeti.isWeakSeqClosed_univ (TauCeti.isWeakSeqLowerSemicontinuousOn_univ.mpr hwlsc)
    (Or.inr (TauCeti.isNormCoerciveOn_univ.mpr hcoerc))
  refine ⟨u_hat, ?_⟩
  rw [isOptimalStrategy_iff]
  exact fun _ hu ↦ neg_le_neg_iff.mp (EReal.coe_le_coe_iff.mp (hmin hu))

/-- Every global maximizer of `gainFunctional` solves the nonlinear stochastic Fredholm equation
under `HasBoundedDeriv h` (`\label{T:existence_beyond_monotonicity}`, second assertion). -/
theorem isFredholmSolution_of_isOptimalStrategy
    (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω) [IsFiniteMeasure P]
    (hT : 0 ≤ T) (X₀ γ φ ϱ : ℝ) {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    {h : ℝ → ℝ} (hh : HasBoundedDeriv h) {hh_lin : HasLinearGrowth h}
    (α g : ProgL2 ℱ P) (S_T : Lp ℝ 2 P) {u_hat : ProgL2 ℱ P}
    (hopt : IsOptimalStrategy ℱ P hT X₀ γ φ ϱ hG hh_lin α g S_T u_hat) :
    IsFredholmSolution ℱ P X₀ γ φ ϱ hG hh α g u_hat := by
  have : CompleteSpace (ProgL2 ℱ P) := completeSpace_progL2 ℱ P
  have hmax : IsMaxOn (gainFunctional ℱ P hT X₀ γ φ ϱ hG hh.hasLinearGrowth α g S_T)
      Set.univ u_hat := by simpa only [isOptimalStrategy_iff] using hopt
  have hd : gateauxDeriv ℝ
      (gainFunctional ℱ P hT X₀ γ φ ϱ hG hh.hasLinearGrowth α g S_T) u_hat = 0 :=
    (hmax.isLocalMax univ_mem).hasGateauxDerivAt_eq_zero
      (gateauxDifferentiableAt_gainFunctional ℱ P hT X₀ γ φ ϱ hG hh α g S_T u_hat).hasGateauxDerivAt
  exact (gateauxGrad_gainFunctional_eq_zero_iff_isFredholmSolution ℱ P hT X₀ γ φ ϱ hG hh α g S_T
    u_hat).mp ((gateauxGrad_eq_zero_iff _ u_hat).mpr hd)

/-- Combined existence of an optimal strategy and nonlinear Fredholm solution beyond monotonicity
(`\label{T:existence_beyond_monotonicity}`). -/
theorem exists_optimalStrategy_and_isFredholmSolution_beyond_monotonicity
    (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω) [Countable Ω]
    [IsProbabilityMeasure P] (hmΩ : mΩ = ⊤) (hT : 0 ≤ T) (X₀ : ℝ) {γ φ ϱ : ℝ}
    (hγ : 0 < γ) (hφ : 0 ≤ φ) (hϱ : 0 ≤ ϱ) {G : ℝ → ℝ → ℝ}
    (hG : IsAdmissibleKernel T G) {K : ℝ≥0} {h : ℝ → ℝ} (hK : LipschitzWith K h)
    (hsub : HasStrictSublinearGrowth h) (α g : ProgL2 ℱ P) (S_T : Lp ℝ 2 P) :
    ∃ u_hat : ProgL2 ℱ P,
      IsOptimalStrategy ℱ P hT X₀ γ φ ϱ hG (LipschitzWith.hasLinearGrowth hK) α g S_T u_hat ∧
      ∀ hh : HasBoundedDeriv h, IsFredholmSolution ℱ P X₀ γ φ ϱ hG hh α g u_hat := by
  obtain ⟨u_hat, hopt⟩ := exists_optimalStrategy_beyond_monotonicity ℱ P hmΩ hT X₀ hγ hφ hϱ hG hK
    hsub α g S_T
  exact ⟨u_hat, hopt, fun hh ↦ isFredholmSolution_of_isOptimalStrategy ℱ P hT X₀ γ φ ϱ hG hh α g
    S_T hopt⟩

/-- Existence, uniqueness, `ℒ^∞(Ω, L²([0, T]))` regularity, and iterative-scheme convergence beyond
monotonicity for sufficiently large slippage `γ`
(`\label{T:existence_uniqueness_beyond_monotonicity}`). -/
theorem existsUnique_optimalStrategy_beyond_monotonicity
    (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω) [Countable Ω]
    [IsProbabilityMeasure P] (hmΩ : mΩ = ⊤) (hT : 0 ≤ T) (X₀ : ℝ) {φ ϱ : ℝ}
    (hφ : 0 ≤ φ) (hϱ : 0 ≤ ϱ) {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    (hGd : IsAdmissibleDualKernel T G) (hpsd : IsPosSemidefKernel ℱ P hG)
    {h : ℝ → ℝ} (hh : HasBoundedDeriv h) {L : ℝ≥0} (hL : LipschitzWith L (deriv h))
    (hsub : HasStrictSublinearGrowth h) (α g : ProgL2 ℱ P) (hα : MemProgLinftyL2 α)
    (hg : MemProgLinftyL2 g) (S_T : Lp ℝ 2 P) :
    ∃ γ₀ > 0, ∀ (γ : ℝ) (hγ : 0 < γ), γ₀ < γ →
      (∃! u_hat : ProgL2 ℱ P,
        IsOptimalStrategy ℱ P hT X₀ γ φ ϱ hG hh.hasLinearGrowth α g S_T u_hat) ∧
      (∃! u_hat : ProgL2 ℱ P,
        IsFredholmSolution ℱ P X₀ γ φ ϱ hG hh α g u_hat) ∧
      (∀ u_hat : ProgL2 ℱ P,
        IsOptimalStrategy ℱ P hT X₀ γ φ ϱ hG hh.hasLinearGrowth α g S_T u_hat →
          MemProgLinftyL2 u_hat ∧
          IsFredholmSolution ℱ P X₀ γ φ ϱ hG hh α g u_hat ∧
          Tendsto (fun n ↦ schemeIter ℱ P hT X₀ hγ hφ hϱ hG hpsd hh α g n) atTop (𝓝 u_hat)) ∧
      (∀ u : ProgL2 ℱ P,
        IsOptimalStrategy ℱ P hT X₀ γ φ ϱ hG hh.hasLinearGrowth α g S_T u ↔
          IsFredholmSolution ℱ P X₀ γ φ ϱ hG hh α g u) := by
  obtain ⟨γ₁, hγ₁_pos, M, hM_nn, hM⟩ :=
    exists_uniform_essSup_bound_of_large_gamma hT X₀ φ ϱ hG hGd hh α g hα hg
  let C_sc : ℝ := 2 * Real.sqrt (T * kernelConst T G) *
    (1 + derivSupNorm h + ((L : ℝ) / 2) * Real.sqrt (kernelConst T G * M))
  refine ⟨max γ₁ C_sc, lt_of_lt_of_le hγ₁_pos (le_max_left _ _), fun γ hγ hγ₀ ↦ ?_⟩
  have hγ₁ : γ₁ < γ := lt_of_le_of_lt (le_max_left _ _) hγ₀
  have hC_sc : C_sc < γ := lt_of_le_of_lt (le_max_right _ _) hγ₀
  have hsol_props : ∀ v : ProgL2 ℱ P, IsFredholmSolution ℱ P X₀ γ φ ϱ hG hh α g v →
      MemProgLinftyL2 v ∧ schemeRatioConst T G h (L : ℝ) v < γ := fun v hv ↦ by
    obtain ⟨hm_v, hess_v⟩ := (hM γ hγ₁ v).2.2 hv
    refine ⟨hm_v, ?_⟩
    have hess_le : essSupPathL2Sq v ≤ M := by rwa [essSupPathL2Sq_def]
    have hC_nn : 0 ≤ kernelConst T G := kernelConst_nonneg hT hG
    have hsc_le : schemeRatioConst T G h (L : ℝ) v ≤ C_sc := by
      rw [schemeRatioConst_def]; dsimp only [C_sc]; gcongr
    exact hsc_le.trans_lt hC_sc
  obtain ⟨u₀, hopt₀⟩ := exists_optimalStrategy_beyond_monotonicity ℱ P hmΩ hT X₀ hγ hφ hϱ hG
    hh.lipschitzWith hsub α g S_T
  have hopt₀' : IsOptimalStrategy ℱ P hT X₀ γ φ ϱ hG hh.hasLinearGrowth α g S_T u₀ := hopt₀
  have hsol₀ : IsFredholmSolution ℱ P X₀ γ φ ϱ hG hh α g u₀ :=
    isFredholmSolution_of_isOptimalStrategy ℱ P hT X₀ γ φ ϱ hG hh α g S_T hopt₀'
  obtain ⟨hm₀, hr₀⟩ := hsol_props u₀ hsol₀
  have huniq_sol : ∀ v : ProgL2 ℱ P, IsFredholmSolution ℱ P X₀ γ φ ϱ hG hh α g v → v = u₀ :=
    fun v hv ↦ let ⟨hmv, hrv⟩ := hsol_props v hv
      eq_of_isFredholmSolution_of_schemeRatioConst_lt ℱ P hT X₀ hγ hφ hϱ hG hpsd hh hL α g
        hv hmv hrv hsol₀ hm₀ hr₀
  have hequiv : ∀ u : ProgL2 ℱ P,
      IsOptimalStrategy ℱ P hT X₀ γ φ ϱ hG hh.hasLinearGrowth α g S_T u ↔
        IsFredholmSolution ℱ P X₀ γ φ ϱ hG hh α g u := fun u ↦
    ⟨fun hu ↦ isFredholmSolution_of_isOptimalStrategy ℱ P hT X₀ γ φ ϱ hG hh α g S_T hu,
      fun hu ↦ (huniq_sol u hu).symm ▸ hopt₀'⟩
  refine ⟨⟨u₀, hopt₀', fun v hv ↦ huniq_sol v ((hequiv v).mp hv)⟩,
    ⟨u₀, hsol₀, huniq_sol⟩, fun u_hat hu_hat ↦ ?_, hequiv⟩
  have hsol_hat := (hequiv u_hat).mp hu_hat
  obtain ⟨hm_hat, hr_hat⟩ := hsol_props u_hat hsol_hat
  exact ⟨hm_hat, hsol_hat,
    tendsto_schemeIter_of_ratio_lt ℱ P hT X₀ hγ hφ hϱ hG hpsd hh hL α g hsol_hat hm_hat hr_hat⟩

end BeyondMonotonicity

section NonVacuityWitnesses

private noncomputable def nvProb : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true

private theorem nvProb_false : nvProb {false} = 1 / 2 := by
  simp [nvProb, Measure.dirac_apply' _ (measurableSet_singleton _)]

private theorem nvProb_true : nvProb {true} = 1 / 2 := by
  simp [nvProb, Measure.dirac_apply' _ (measurableSet_singleton _)]

private instance instIsProbabilityMeasureNvProb : IsProbabilityMeasure nvProb := ⟨by
  rw [show (Set.univ : Set Bool) = {false} ∪ {true} by ext b; cases b <;> simp,
    measure_union (by simp) (measurableSet_singleton _), nvProb_false, nvProb_true,
    ENNReal.add_halves]⟩

private theorem nvProb_eq_zero_iff (N : Set Bool) : nvProb N = 0 ↔ N = ∅ := by
  refine ⟨fun h0 ↦ Set.ext fun b ↦ ⟨fun hb ↦ ?_, False.elim⟩, fun h ↦ by simp [h]⟩
  have hle : nvProb {b} ≤ 0 := (measure_mono (singleton_subset_iff.mpr hb)).trans_eq h0
  rw [nonpos_iff_eq_zero] at hle
  cases b <;> [rw [nvProb_false] at hle; rw [nvProb_true] at hle] <;> norm_num at hle

private theorem ae_nvProb_iff {Q : Bool → Prop} : (∀ᵐ ω ∂nvProb, Q ω) ↔ ∀ ω, Q ω := by
  rw [ae_iff, nvProb_eq_zero_iff]
  exact ⟨fun h ω ↦ by_contra fun hn ↦ (Set.ext_iff.mp h ω).mp hn, fun h ↦ by ext ω; simp [h ω]⟩

private theorem integral_nvProb (f : Bool → ℝ) : ∫ ω, f ω ∂nvProb = (f false + f true) / 2 := by
  have hsm : StronglyMeasurable f := Measurable.of_discrete.stronglyMeasurable
  rw [nvProb, integral_add_measure ((integrable_dirac (by simp)).smul_measure (by norm_num))
      ((integrable_dirac (by simp)).smul_measure (by norm_num)), integral_smul_measure,
    integral_smul_measure, integral_dirac' f false hsm, integral_dirac' f true hsm, smul_eq_mul,
    smul_eq_mul, show ((1 / 2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) by norm_num]; ring

private theorem measSpace_bool_top : (inferInstance : MeasurableSpace Bool) = ⊤ :=
  MeasurableSpace.ext fun _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ MeasurableSet.of_discrete⟩

private noncomputable def nvFiltration :
    Filtration (Set.Icc (0 : ℝ) 1) (inferInstance : MeasurableSpace Bool) where
  seq t := if t.1 < 1 / 2 then ⊥ else ⊤
  mono' {s t} hst := by
    dsimp only; split_ifs with hs ht ht
    · exact le_rfl
    · exact bot_le
    · exact False.elim (hs (lt_of_le_of_lt hst ht))
    · exact le_top
  le' _ := measSpace_bool_top ▸ le_top

private theorem nvFiltration_rightContinuous (t : Set.Icc (0 : ℝ) 1) :
    (⨅ s ∈ Set.Ioi t, nvFiltration s) = nvFiltration t := by
  refine le_antisymm ?_ (le_iInf₂ fun _ hs ↦ nvFiltration.mono hs.le)
  change (⨅ s ∈ Set.Ioi t, nvFiltration.seq s) ≤ nvFiltration.seq t
  dsimp only [nvFiltration]; by_cases ht : t.1 < 1 / 2
  · have hm : ((t.1 + 1 / 2) / 2 : ℝ) < 1 / 2 := by linarith
    rw [ite_eq_left ht]
    exact (iInf₂_le ⟨(t.1 + 1 / 2) / 2, ⟨by linarith [t.2.1], by linarith⟩⟩
      (show t.1 < (t.1 + 1 / 2) / 2 by linarith)).trans_eq (ite_eq_left hm)
  · rw [ite_eq_right ht]; exact le_top

private noncomputable def nvRawStep (c₀ c₁ c₂ : ℝ) (t : Set.Icc (0 : ℝ) 1) (ω : Bool) : ℝ :=
  if t.1 < 1 / 2 then c₀ else if ω = false then c₁ else c₂

private theorem isProgressive_nvRawStep (c₀ c₁ c₂ : ℝ) :
    MeasureTheory.IsProgressive nvFiltration (nvRawStep c₀ c₁ c₂) := fun t₀ ↦ by
  by_cases ht₀ : t₀.1 < 1 / 2
  · rw [show (fun p : Set.Iic t₀ × Bool ↦ nvRawStep c₀ c₁ c₂ p.1.1 p.2) = fun _ ↦ c₀ from
      funext fun p ↦ ite_eq_left (lt_of_le_of_lt p.1.2 ht₀)]
    exact measurable_const
  · rw [show nvFiltration.seq t₀ = ⊤ from ite_eq_right ht₀]
    exact Measurable.ite (measurableSet_lt (measurable_subtype_coe.comp
        (measurable_subtype_coe.comp measurable_fst)) measurable_const) measurable_const
      (Measurable.ite (@measurable_snd (Set.Iic t₀) Bool Subtype.instMeasurableSpace ⊤
        {false} trivial) measurable_const measurable_const)

private noncomputable def nvStep (c₀ c₁ c₂ : ℝ) : ProgL2 nvFiltration nvProb :=
  mkProgL2 (nvRawStep c₀ c₁ c₂) (isProgressive_nvRawStep c₀ c₁ c₂) (by
    have hm :=
      ((nvFiltration.measurable_progressive_iff (f := Function.uncurry (nvRawStep c₀ c₁ c₂))).mpr
        (isProgressive_nvRawStep c₀ c₁ c₂)).mono (progressive_le_prod nvFiltration) le_rfl
    refine (memLp_const (μ := ambMeasure 1 nvProb) (max |c₀| (max |c₁| |c₂|))).mono'
      hm.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
    dsimp only [Function.uncurry, nvRawStep]; rw [Real.norm_eq_abs]; split_ifs
    · exact le_max_left _ _
    · exact (le_max_left |c₁| |c₂|).trans (le_max_right _ _)
    · exact (le_max_right |c₁| |c₂|).trans (le_max_right _ _))

private theorem nvStep_coeFn (c₀ c₁ c₂ : ℝ) :
    (nvStep c₀ c₁ c₂ : Set.Icc (0 : ℝ) 1 × Bool → ℝ) =ᵐ[ambMeasure 1 nvProb]
      Function.uncurry (nvRawStep c₀ c₁ c₂) := mkProgL2_coeFn _ _ _

private theorem nvStep_ae_slice (c₀ c₁ c₂ : ℝ) (ω : Bool) :
    ∀ᵐ t ∂(timeMeasure 1), (nvStep c₀ c₁ c₂ : _ → ℝ) (t, ω) =
      Function.uncurry (nvRawStep c₀ c₁ c₂) (t, ω) := by
  have h1 : (nvStep c₀ c₁ c₂ : _ → ℝ) =ᵐ[(timeMeasure 1).prod nvProb]
      Function.uncurry (nvRawStep c₀ c₁ c₂) := by
    rw [← ambMeasure_def]; exact nvStep_coeFn c₀ c₁ c₂
  exact ae_nvProb_iff.mp (Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h1)) ω

private theorem integral_nvRawStep (a₀ a₁ a₂ : ℝ) (ω : Bool) :
    ∫ t : Set.Icc (0 : ℝ) 1, nvRawStep a₀ a₁ a₂ t ω ∂(timeMeasure 1) =
      (a₀ + if ω = false then a₁ else a₂) / 2 := by
  let aω : ℝ := if ω = false then a₁ else a₂
  change ∫ t : Set.Icc (0 : ℝ) 1, (if t.1 < 1 / 2 then a₀ else aω) ∂(timeMeasure 1) = (a₀ + aω) / 2
  rw [integral_timeMeasure 1 (fun t : ℝ ↦ if t < 1 / 2 then a₀ else aω)]
  have heq1 : EqOn (fun t : ℝ ↦ if t < 1 / 2 then a₀ else aω) (fun _ ↦ a₀) (Set.Ico 0 (1 / 2)) :=
    fun _ ht ↦ ite_eq_left ht.2
  have heq2 : EqOn (fun t : ℝ ↦ if t < 1 / 2 then a₀ else aω) (fun _ ↦ aω) (Set.Icc (1 / 2) 1) :=
    fun _ ht ↦ ite_eq_right ht.1.not_gt
  rw [← Set.Ico_union_Icc_eq_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1),
    setIntegral_union (Set.disjoint_left.mpr fun _ (h1 : _ ∈ Set.Ico _ _) (h2 : _ ∈ Set.Icc _ _) ↦
      h1.2.not_ge h2.1) measurableSet_Icc
      ((integrableOn_const (hs := measure_Ico_lt_top.ne)).congr_fun heq1.symm measurableSet_Ico)
      ((integrableOn_const (hs := measure_Icc_lt_top.ne)).congr_fun heq2.symm measurableSet_Icc),
    setIntegral_congr_fun measurableSet_Ico heq1, setIntegral_congr_fun measurableSet_Icc heq2,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, measureReal_def,
    measureReal_def, Real.volume_Ico, Real.volume_Icc,
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]; ring

private theorem pathL2Sq_nvStep (c₀ c₁ c₂ : ℝ) (ω : Bool) :
    pathL2Sq (nvStep c₀ c₁ c₂) ω = (c₀ ^ 2 + if ω = false then c₁ ^ 2 else c₂ ^ 2) / 2 := by
  rw [pathL2Sq_def, show (∫ t, ((nvStep c₀ c₁ c₂ : _ → ℝ) (t, ω)) ^ 2 ∂(timeMeasure 1)) =
      ∫ t, nvRawStep (c₀ ^ 2) (c₁ ^ 2) (c₂ ^ 2) t ω ∂(timeMeasure 1) from
    integral_congr_ae ((nvStep_ae_slice c₀ c₁ c₂ ω).mono fun _ ht ↦ by
      dsimp only; rw [ht]; dsimp only [Function.uncurry, nvRawStep]; split_ifs <;> rfl),
    integral_nvRawStep]

private theorem nvStep_ne_zero {c₀ c₁ c₂ : ℝ} (h : c₀ ≠ 0 ∨ c₁ ≠ 0 ∨ c₂ ≠ 0) :
    nvStep c₀ c₁ c₂ ≠ 0 := by
  intro h0
  have hn : ‖nvStep c₀ c₁ c₂‖ ^ 2 = 0 := by rw [h0, norm_zero, zero_pow two_ne_zero]
  rw [← integral_pathL2Sq_eq_norm_sq, integral_nvProb, pathL2Sq_nvStep, pathL2Sq_nvStep] at hn
  simp only [↓reduceIte, Bool.true_eq_false] at hn
  rcases h with h0' | h1' | h2'
  · exact h0' (by nlinarith)
  · exact h1' (by nlinarith)
  · exact h2' (by nlinarith)

private theorem compProgL2_nvStep {h : ℝ → ℝ} (hh : HasLinearGrowth h) (c₀ c₁ c₂ : ℝ) :
    compProgL2 nvFiltration nvProb hh (nvStep c₀ c₁ c₂) =
      nvStep (h c₀) (h c₁) (h c₂) := by
  rw [progL2_ext_ae]
  filter_upwards [compProgL2_coeFn nvFiltration nvProb hh (nvStep c₀ c₁ c₂),
    nvStep_coeFn c₀ c₁ c₂, nvStep_coeFn (h c₀) (h c₁) (h c₂)] with p h1 h2 h3
  rw [h1, h2, h3]; dsimp only [Function.uncurry, nvRawStep]; split_ifs <;> rfl

private theorem inner_nvStep_indHalf (c₀ c₁ c₂ : ℝ) :
    ⟪nvStep c₀ c₁ c₂, nvStep 1 0 0⟫_ℝ = c₀ / 2 := by
  rw [inner_progL2_eq, integral_nvProb]
  have hf : ∀ ω : Bool, (∫ t : Set.Icc (0 : ℝ) 1, (nvStep c₀ c₁ c₂ : _ → ℝ) (t, ω) *
      (nvStep 1 0 0 : _ → ℝ) (t, ω) ∂(timeMeasure 1)) = c₀ / 2 := fun ω ↦ by
    rw [show (∫ t, (nvStep c₀ c₁ c₂ : _ → ℝ) (t, ω) * (nvStep 1 0 0 : _ → ℝ) (t, ω)
        ∂(timeMeasure 1)) = ∫ t, nvRawStep c₀ 0 0 t ω ∂(timeMeasure 1) from
      integral_congr_ae (((nvStep_ae_slice c₀ c₁ c₂ ω).and (nvStep_ae_slice 1 0 0 ω)).mono
        fun _ ⟨h1, h2⟩ ↦ by
          dsimp only; rw [h1, h2]; dsimp only [Function.uncurry, nvRawStep]; split_ifs <;> ring),
      integral_nvRawStep]; simp
  rw [hf false, hf true]; ring

private theorem inner_penaltyDrift_indHalf :
    1 / 2 ≤ ⟪penaltyDrift nvFiltration nvProb 1 1 1, nvStep 1 0 0⟫_ℝ := by
  rw [inner_progL2_eq]
  have hint_const : ∀ ω : Bool, 1 / 2 ≤ ∫ t : Set.Icc (0 : ℝ) 1,
      (penaltyDrift nvFiltration nvProb 1 1 1 : _ → ℝ) (t, ω) *
        (nvStep 1 0 0 : _ → ℝ) (t, ω) ∂(timeMeasure 1) := fun ω ↦ by
    have hpd := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
      (by rw [← ambMeasure_def]; exact penaltyDrift_coeFn nvFiltration nvProb 1 1 1))
    have hpdω := ae_nvProb_iff.mp hpd ω
    have hmul : (fun t : Set.Icc (0 : ℝ) 1 ↦
        (penaltyDrift nvFiltration nvProb 1 1 1 : _ → ℝ) (t, ω) *
          (nvStep 1 0 0 : _ → ℝ) (t, ω)) =ᵐ[timeMeasure 1]
        fun t ↦ (2 - t.1) * (if t.1 < 1 / 2 then (1 : ℝ) else 0) :=
      (hpdω.and (nvStep_ae_slice 1 0 0 ω)).mono fun t ⟨h1, h2⟩ ↦ by
        dsimp only [Prod.swap] at h1 h2 ⊢; rw [h1, h2]; dsimp only [Function.uncurry, nvRawStep]
        by_cases ht : t.1 < 1 / 2
        · simp only [ht, ↓reduceIte]; ring
        · simp only [ht, ↓reduceIte, mul_zero]; split_ifs <;> simp
    have hI_m : Measurable (fun t : Set.Icc (0 : ℝ) 1 ↦ if t.1 < 1 / 2 then (1 : ℝ) else 0) :=
      Measurable.ite (measurableSet_lt measurable_subtype_coe measurable_const)
        measurable_const measurable_const
    have hint1 : Integrable (fun t : Set.Icc (0 : ℝ) 1 ↦ nvRawStep 1 0 0 t ω) (timeMeasure 1) :=
      (integrable_const (1 : ℝ)).mono' (hI_m.aestronglyMeasurable.congr (.of_forall fun t ↦ by
        dsimp only [nvRawStep]; split_ifs <;> rfl))
        (Eventually.of_forall fun t ↦ by
          rw [Real.norm_eq_abs]; dsimp only [nvRawStep]; split_ifs <;> norm_num)
    have hint2 : Integrable (fun t : Set.Icc (0 : ℝ) 1 ↦
        (2 - t.1) * (if t.1 < 1 / 2 then (1 : ℝ) else 0)) (timeMeasure 1) :=
      (integrable_const (2 : ℝ)).mono'
        (((measurable_const.sub measurable_subtype_coe).mul hI_m).aestronglyMeasurable)
        (Eventually.of_forall fun t ↦ by
          rw [Real.norm_eq_abs]; split_ifs
          · rw [mul_one, abs_of_nonneg (by linarith [t.2.2])]; linarith [t.2.1]
          · rw [mul_zero, abs_zero]; norm_num)
    rw [integral_congr_ae hmul]
    have hlow : ∫ t : Set.Icc (0 : ℝ) 1, nvRawStep 1 0 0 t ω ∂(timeMeasure 1) = 1 / 2 := by
      rw [integral_nvRawStep]; simp
    refine hlow.symm.trans_le (integral_mono hint1 hint2 fun t ↦ ?_)
    dsimp only [nvRawStep]; by_cases ht : t.1 < 1 / 2
    · simp only [ht, ↓reduceIte, mul_one]; linarith [t.2.2]
    · simp only [ht, ↓reduceIte, mul_zero]; split_ifs <;> rfl
  rw [integral_nvProb]
  linarith [hint_const false, hint_const true]

private theorem isFredholmSolution_zero_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {T : ℝ}
    (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω) [IsFiniteMeasure P]
    (X₀ γ φ ϱ : ℝ) {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G) {h : ℝ → ℝ}
    (hh : HasBoundedDeriv h) (α g : ProgL2 ℱ P) :
    IsFredholmSolution ℱ P X₀ γ φ ϱ hG hh α g 0 ↔
      compProgL2 ℱ P hh.hasLinearGrowth g = effectiveSignal ℱ P X₀ φ ϱ α := by
  have hmul0 : mulBoundedProgL2 ℱ P (measurable_deriv h) (abs_deriv_le_derivSupNorm hh)
      g 0 = 0 := by
    rw [progL2_ext_ae]
    exact (mulBoundedProgL2_coeFn ℱ P _ _ _ 0).trans ((Lp.coeFn_zero ℝ 2 (ambMeasure T P)).mono
      fun _ hp ↦ by
        dsimp only; change _ * ((0 : Lp ℝ 2 (ambMeasure T P)) _) = _
        rw [show ((0 : ProgL2 ℱ P) : Lp ℝ 2 (ambMeasure T P)) = 0 from rfl]
        simp only [hp, Pi.zero_apply, mul_zero])
  rw [isFredholmSolution_iff, smul_zero, zero_add, nonlinearOp_def, distortionProcess_def,
    map_zero, add_zero, hmul0, map_zero, add_zero, map_zero, map_zero, add_zero, add_zero]

private theorem optimal_ne_zero_of_step {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel 1 G)
    {h : ℝ → ℝ} (hh : HasBoundedDeriv h) (hh0 : h 0 = 0) {g u_hat : ProgL2 nvFiltration nvProb}
    (hg : g = 0 ∨ g = nvStep 0 1 (-1)) {γ : ℝ}
    (hsol : IsFredholmSolution nvFiltration nvProb 1 γ 1 1 hG hh (nvStep 0 2 (-2)) g u_hat) :
    u_hat ≠ 0 := by
  intro hu0
  have heq := ((isFredholmSolution_zero_iff nvFiltration nvProb 1 γ 1 1 hG hh (nvStep 0 2 (-2))
    g).mp (hu0 ▸ hsol))
  have hin_l : ⟪compProgL2 nvFiltration nvProb hh.hasLinearGrowth g, nvStep 1 0 0⟫_ℝ = 0 := by
    rcases hg with rfl | rfl
    · have hc0 : compProgL2 nvFiltration nvProb hh.hasLinearGrowth 0 = 0 := by
        rw [progL2_ext_ae]
        exact (compProgL2_coeFn nvFiltration nvProb hh.hasLinearGrowth 0).trans
          ((Lp.coeFn_zero ℝ 2 (ambMeasure 1 nvProb)).mono fun _ hp ↦ by
            change h ((0 : Lp ℝ 2 _) _) = ((0 : Lp ℝ 2 _) _); simp only [hp, Pi.zero_apply, hh0])
      rw [hc0, inner_zero_left]
    · rw [compProgL2_nvStep hh.hasLinearGrowth 0 1 (-1), inner_nvStep_indHalf, hh0, zero_div]
  have hin_r : ⟪effectiveSignal nvFiltration nvProb 1 1 1 (nvStep 0 2 (-2)),
      nvStep 1 0 0⟫_ℝ ≤ -(1 / 2) := by
    rw [effectiveSignal_def, inner_sub_left, inner_nvStep_indHalf]
    linarith [inner_penaltyDrift_indHalf]
  have hin_eq := congrArg (fun w ↦ ⟪w, nvStep 1 0 0⟫_ℝ) heq
  linarith

private theorem memProgLinftyL2_nvProb (u : ProgL2 nvFiltration nvProb) : MemProgLinftyL2 u :=
  (memProgLinftyL2_iff_exists_bound u).mpr
    ⟨max (pathL2Sq u false) (pathL2Sq u true), ae_nvProb_iff.mpr fun ω ↦ by
      cases ω <;> [exact le_max_left _ _; exact le_max_right _ _]⟩

private theorem memProgL4L2_nvProb (u : ProgL2 nvFiltration nvProb) : MemProgL4L2 u := by
  rw [memProgL4L2_iff]
  refine (integrable_const (max (pathL2Sq u false ^ 2) (pathL2Sq u true ^ 2))).mono'
    Measurable.of_discrete.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  cases ω <;> [exact le_max_left _ _; exact le_max_right _ _]

private theorem hasBoundedDeriv_arctan : HasBoundedDeriv Real.arctan := by
  rw [hasBoundedDeriv_iff]
  refine ⟨fun x ↦ (Real.hasDerivAt_arctan x).differentiableAt, 1, ?_⟩
  rintro _ ⟨x, rfl⟩; dsimp only
  rw [(Real.hasDerivAt_arctan x).deriv, abs_div, abs_one, abs_of_pos (by positivity)]
  exact div_le_one_of_le₀ (by linarith [sq_nonneg x]) (by positivity)

private theorem lipschitzWith_deriv_arctan : LipschitzWith 1 (deriv Real.arctan) := by
  have hd2 : ∀ z : ℝ, HasDerivAt (deriv Real.arctan) (-((2 * z) / (1 + z ^ 2) ^ 2)) z := fun z ↦ by
    rw [show deriv Real.arctan = fun x ↦ (1 + x ^ 2)⁻¹ from
      funext fun x ↦ (Real.hasDerivAt_arctan' x).deriv]
    have hden : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * z) z := by
      simpa using (hasDerivAt_pow 2 z).const_add (1 : ℝ)
    exact (hden.inv (by positivity)).congr_deriv (by ring)
  rw [lipschitzWith_iff_dist_le_mul]; intro x y
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one]
  simpa only [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun z _ ↦ (hd2 z).differentiableAt) (fun z _ ↦ by
      rw [(hd2 z).deriv, Real.norm_eq_abs, abs_neg, abs_div,
        abs_of_pos (by positivity : 0 < (1 + z ^ 2) ^ 2), div_le_one (by positivity), abs_mul,
        abs_of_pos zero_lt_two]
      nlinarith [sq_nonneg (|z| - 1), sq_abs z, sq_nonneg z]) (mem_univ y) (mem_univ x)

private theorem hasStrictSublinearGrowth_arctan : HasStrictSublinearGrowth Real.arctan := by
  rw [hasStrictSublinearGrowth_iff]
  refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, Real.pi / 2, by positivity, fun x ↦ ?_⟩
  have hpi : |Real.arctan x| ≤ Real.pi / 2 :=
    abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan x).le, (Real.arctan_lt_pi_div_two x).le⟩
  nlinarith [Real.rpow_nonneg (abs_nonneg x) (1 / 2 : ℝ), Real.pi_pos]

/-- Joint non-vacuity check for Theorem 2.6 (`existsUnique_optimalStrategy_mainNonlinear`) on a
non-degenerate two-state filtered probability space with `G = expKernel 1 1` and
`h = impactSpec 1 (1 / 2)`. -/
theorem nonvacuity_mainNonlinear :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration (Set.Icc (0 : ℝ) 1) (inferInstance : MeasurableSpace Bool))
      (G : ℝ → ℝ → ℝ) (hG : IsAdmissibleKernel 1 G) (h : ℝ → ℝ) (hh : IsAdmissibleImpact h)
      (α g : ProgL2 ℱ P) (S_T : Lp ℝ 2 P) (u_hat : ProgL2 ℱ P),
      (∀ t : Set.Icc (0 : ℝ) 1, (⨅ s ∈ Set.Ioi t, ℱ s) = ℱ t) ∧
      α ≠ 0 ∧ u_hat ≠ 0 ∧
      IsMonotoneOp ℱ P hG hh.hasBoundedDeriv g ∧
      IsOptimalStrategy ℱ P zero_le_one 1 1 1 1 hG hh.hasLinearGrowth α g S_T u_hat ∧
      IsFredholmSolution ℱ P 1 1 1 1 hG hh.hasBoundedDeriv α g u_hat := by
  let G := expKernel 1 1; let hG := isAdmissibleKernel_expKernel 1 1 1
  let h := impactSpec 1 (1 / 2)
  have hh := isAdmissibleImpact_impactSpec (x₀ := 1) (c := 1 / 2) zero_lt_one
    ⟨by norm_num, by norm_num⟩
  let α := nvStep 0 2 (-2); let S_T := Lp.const 2 nvProb (1 : ℝ)
  have hmono := isMonotoneOp_expKernel_impactSpec nvFiltration nvProb zero_le_one zero_lt_one
    zero_le_one zero_lt_one ⟨le_rfl, by norm_num⟩
  obtain ⟨⟨u_hat, hopt, _⟩, _, hequiv⟩ := existsUnique_optimalStrategy_mainNonlinear nvFiltration
    nvProb zero_le_one 1 zero_lt_one zero_le_one zero_le_one hG hh α 0 S_T hmono
  have hsol := (hequiv u_hat).mp hopt
  exact ⟨nvProb, instIsProbabilityMeasureNvProb, nvFiltration, G, hG, h, hh, α, 0, S_T, u_hat,
    nvFiltration_rightContinuous, nvStep_ne_zero (Or.inr (Or.inl (by norm_num))),
    optimal_ne_zero_of_step hG hh.hasBoundedDeriv (impactSpec_zero 1 (1 / 2)) (Or.inl rfl) hsol,
    hmono, hopt, hsol⟩

/-- Joint non-vacuity check for Theorem 2.10 (`exists_optimalStrategy_beyond_monotonicity`) on a
non-degenerate two-state filtered probability space with shifted fractional propagator
`G = shiftedFracKernel 1 (3 / 4) (1 / 4)`, `h = impactSpec 1 (1 / 2)`, and nonzero `g`. -/
theorem nonvacuity_existence_beyond_monotonicity :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration (Set.Icc (0 : ℝ) 1) (inferInstance : MeasurableSpace Bool))
      (G : ℝ → ℝ → ℝ) (hG : IsAdmissibleKernel 1 G) (K : ℝ≥0) (h : ℝ → ℝ)
      (hK : LipschitzWith K h) (hh : HasBoundedDeriv h)
      (α g : ProgL2 ℱ P) (S_T : Lp ℝ 2 P) (u_hat : ProgL2 ℱ P),
      (inferInstance : MeasurableSpace Bool) = ⊤ ∧
      HasStrictSublinearGrowth h ∧
      α ≠ 0 ∧ g ≠ 0 ∧ u_hat ≠ 0 ∧
      IsOptimalStrategy ℱ P zero_le_one 1 1 1 1 hG (LipschitzWith.hasLinearGrowth hK) α g S_T
        u_hat ∧
      IsFredholmSolution ℱ P 1 1 1 1 hG hh α g u_hat := by
  let G := shiftedFracKernel 1 (3 / 4) (1 / 4)
  have hG := isAdmissibleKernel_shiftedFracKernel 1 1 (3 / 4) (1 / 4) (by norm_num)
    ⟨by norm_num, by norm_num⟩
  let h := impactSpec 1 (1 / 2)
  have hh := hasBoundedDeriv_impactSpec (x₀ := 1) (c := 1 / 2) zero_lt_one
    ⟨by norm_num, by norm_num⟩
  have hsub := hasStrictSublinearGrowth_impactSpec (x₀ := 1) (c := 1 / 2) zero_lt_one
    ⟨by norm_num, by norm_num⟩
  let α := nvStep 0 2 (-2); let g := nvStep 0 1 (-1); let S_T := Lp.const 2 nvProb (1 : ℝ)
  obtain ⟨u_hat, hopt, hsol⟩ := exists_optimalStrategy_and_isFredholmSolution_beyond_monotonicity
    nvFiltration nvProb measSpace_bool_top zero_le_one 1 zero_lt_one zero_le_one zero_le_one hG
    hh.lipschitzWith hsub α g S_T
  exact ⟨nvProb, instIsProbabilityMeasureNvProb, nvFiltration, G, hG, _, h, hh.lipschitzWith, hh,
    α, g, S_T, u_hat, measSpace_bool_top, hsub, nvStep_ne_zero (Or.inr (Or.inl (by norm_num))),
    nvStep_ne_zero (Or.inr (Or.inl one_ne_zero)),
    optimal_ne_zero_of_step hG hh (impactSpec_zero 1 (1 / 2)) (Or.inr rfl) (hsol hh), hopt,
    hsol hh⟩

/-- Joint non-vacuity check for Theorem 2.11 (`existsUnique_optimalStrategy_beyond_monotonicity`)
and Proposition 2.16 on the two-state filtered probability space with `G = expKernel 1 1`,
`h = Real.arctan`, and nonzero `g`. -/
theorem nonvacuity_existenceUnique_beyond_monotonicity :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration (Set.Icc (0 : ℝ) 1) (inferInstance : MeasurableSpace Bool))
      (G : ℝ → ℝ → ℝ) (hG : IsAdmissibleKernel 1 G)
      (hpsd : IsPosSemidefKernel ℱ P hG) (h : ℝ → ℝ) (hh : HasBoundedDeriv h) (L : ℝ≥0)
      (α g : ProgL2 ℱ P) (S_T : Lp ℝ 2 P) (γ : ℝ) (hγ : 0 < γ) (u_hat : ProgL2 ℱ P),
      IsAdmissibleDualKernel 1 G ∧ LipschitzWith L (deriv h) ∧ HasStrictSublinearGrowth h ∧
      MemProgLinftyL2 α ∧ MemProgLinftyL2 g ∧
      α ≠ 0 ∧ g ≠ 0 ∧ u_hat ≠ 0 ∧ MemProgLinftyL2 u_hat ∧
      (∀ v : ProgL2 ℱ P,
        IsOptimalStrategy ℱ P zero_le_one 1 γ 1 1 hG hh.hasLinearGrowth α g S_T v → v = u_hat) ∧
      (∀ v : ProgL2 ℱ P, IsFredholmSolution ℱ P 1 γ 1 1 hG hh α g v → v = u_hat) ∧
      IsOptimalStrategy ℱ P zero_le_one 1 γ 1 1 hG hh.hasLinearGrowth α g S_T u_hat ∧
      IsFredholmSolution ℱ P 1 γ 1 1 hG hh α g u_hat ∧
      Tendsto (fun n ↦ schemeIter ℱ P zero_le_one 1 hγ zero_le_one zero_le_one hG hpsd hh α g n)
        atTop (𝓝 u_hat) := by
  let G := expKernel 1 1
  have hG := isAdmissibleKernel_expKernel 1 1 1
  have hGd := isAdmissibleDualKernel_expKernel 1 1 1
  have hpsd := isPosSemidefKernel_expKernel nvFiltration nvProb zero_le_one zero_le_one zero_le_one
  let α := nvStep 0 2 (-2); let g := nvStep 0 1 (-1); let S_T := Lp.const 2 nvProb (1 : ℝ)
  obtain ⟨γ₀, hγ₀, hall⟩ := existsUnique_optimalStrategy_beyond_monotonicity nvFiltration nvProb
    measSpace_bool_top zero_le_one 1 zero_le_one zero_le_one hG hGd hpsd hasBoundedDeriv_arctan
    lipschitzWith_deriv_arctan hasStrictSublinearGrowth_arctan α g (memProgLinftyL2_nvProb α)
    (memProgLinftyL2_nvProb g) S_T
  have hγ : 0 < γ₀ + 1 := by linarith
  obtain ⟨⟨u_hat, hopt, huniq_opt⟩, ⟨_, _, huniq_sol⟩, hprop, _⟩ :=
    hall (γ₀ + 1) hγ (by linarith)
  obtain ⟨hm_hat, hsol_hat, htend⟩ := hprop u_hat hopt
  exact ⟨nvProb, instIsProbabilityMeasureNvProb, nvFiltration, G, hG, hpsd, Real.arctan,
    hasBoundedDeriv_arctan, 1, α, g, S_T, γ₀ + 1, hγ, u_hat, hGd, lipschitzWith_deriv_arctan,
    hasStrictSublinearGrowth_arctan, memProgLinftyL2_nvProb α, memProgLinftyL2_nvProb g,
    nvStep_ne_zero (Or.inr (Or.inl (by norm_num))), nvStep_ne_zero (Or.inr (Or.inl one_ne_zero)),
    optimal_ne_zero_of_step hG hasBoundedDeriv_arctan Real.arctan_zero (Or.inr rfl) hsol_hat,
    hm_hat, huniq_opt, fun v hv ↦ (huniq_sol v hv).trans (huniq_sol u_hat hsol_hat).symm,
    hopt, hsol_hat, htend⟩

/-- Joint non-vacuity check for Proposition 2.13 (`stability_optimalStrategy_kernel`) with
approximating exponential kernels `expKernel (1 + (n + 1)⁻¹) 1 → expKernel 1 1`. -/
theorem nonvacuity_stability_kernel :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration (Set.Icc (0 : ℝ) 1) (inferInstance : MeasurableSpace Bool))
      (G : ℝ → ℝ → ℝ) (hG : IsAdmissibleKernel 1 G) (G_seq : ℕ → ℝ → ℝ → ℝ)
      (hGn : ∀ n, IsAdmissibleKernel 1 (G_seq n)) (α g : ProgL2 ℱ P) (S_T : Lp ℝ 2 P)
      (u_hat : ProgL2 ℱ P) (u_seq : ℕ → ProgL2 ℱ P),
      α ≠ 0 ∧ g ≠ 0 ∧ u_hat ≠ 0 ∧
      IsOptimalStrategy ℱ P zero_le_one 1 1 1 1 hG hasBoundedDeriv_id.hasLinearGrowth α g S_T
        u_hat ∧
      (∀ n, IsOptimalStrategy ℱ P zero_le_one 1 1 1 1 (hGn n) hasBoundedDeriv_id.hasLinearGrowth α g
        S_T (u_seq n)) ∧
      Tendsto (fun n ↦ kernelConst 1 (fun t s ↦ G_seq n t s - G t s)) atTop (𝓝 0) ∧
      IsBounded (Set.range u_seq) ∧ Tendsto u_seq atTop (𝓝 u_hat) := by
  let G := expKernel 1 1; let G_seq : ℕ → ℝ → ℝ → ℝ := fun n ↦ expKernel (1 + (n + 1 : ℝ)⁻¹) 1
  have hG := isAdmissibleKernel_expKernel 1 1 1
  have hGn : ∀ n, IsAdmissibleKernel 1 (G_seq n) := fun n ↦ isAdmissibleKernel_expKernel 1 _ 1
  let α := nvStep 0 2 (-2); let g := nvStep 0 1 (-1); let S_T := Lp.const 2 nvProb (1 : ℝ)
  have hmono : IsMonotoneOp nvFiltration nvProb hG hasBoundedDeriv_id g :=
    (isMonotoneOp_id_iff_isPosSemidefKernel nvFiltration nvProb hG g).mpr
      (isPosSemidefKernel_expKernel nvFiltration nvProb zero_le_one zero_le_one zero_le_one)
  have hmono_n : ∀ n, IsMonotoneOp nvFiltration nvProb (hGn n) hasBoundedDeriv_id g := fun n ↦
    (isMonotoneOp_id_iff_isPosSemidefKernel nvFiltration nvProb (hGn n) g).mpr
      (isPosSemidefKernel_expKernel nvFiltration nvProb zero_le_one (by positivity) zero_le_one)
  obtain ⟨⟨u_hat, hopt, _⟩, _, hequiv⟩ := existsUnique_optimalStrategy_of_isMonotoneOp nvFiltration
    nvProb zero_le_one 1 zero_lt_one zero_le_one zero_le_one hG hasBoundedDeriv_id α g S_T hmono
  have hseq : ∀ n, ∃ u_n, IsOptimalStrategy nvFiltration nvProb zero_le_one 1 1 1 1 (hGn n)
      hasBoundedDeriv_id.hasLinearGrowth α g S_T u_n := fun n ↦
    let ⟨⟨u_n, hopt_n, _⟩, _⟩ := existsUnique_optimalStrategy_of_isMonotoneOp nvFiltration nvProb
      zero_le_one 1 zero_lt_one zero_le_one zero_le_one (hGn n) hasBoundedDeriv_id α g S_T
      (hmono_n n)
    ⟨u_n, hopt_n⟩
  let u_seq : ℕ → ProgL2 nvFiltration nvProb := fun n ↦ (hseq n).choose
  have hopt_seq : ∀ n, IsOptimalStrategy nvFiltration nvProb zero_le_one 1 1 1 1 (hGn n)
      hasBoundedDeriv_id.hasLinearGrowth α g S_T (u_seq n) := fun n ↦ (hseq n).choose_spec
  have hdiff_eq : ∀ n : ℕ, (fun t s ↦ G_seq n t s - G t s) = expKernel (n + 1 : ℝ)⁻¹ 1 := fun n ↦ by
    ext t s; dsimp only [G_seq, G]
    rw [expKernel_apply, expKernel_apply, expKernel_apply]; split_ifs <;> ring
  have hinv : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
      (tendsto_const_nhds (x := (1 : ℝ))))
  have hkern_t : Tendsto (fun n ↦ kernelConst 1 (fun t s ↦ G_seq n t s - G t s)) atTop (𝓝 0) := by
    refine squeeze_zero (g := fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹) ^ 2)
      (fun n ↦ kernelConst_nonneg zero_le_one ((hGn n).sub hG)) (fun n ↦ ?_) ?_
    · rw [hdiff_eq n]
      exact (kernelConst_expKernel_le zero_le_one zero_le_one).trans_eq (one_mul _)
    · simpa only [zero_pow two_ne_zero] using hinv.pow 2
  have hL0 : LipschitzWith 0 (deriv (id : ℝ → ℝ)) := by
    rw [lipschitzWith_iff_dist_le_mul]; intro x y; simp
  have hstab := stability_optimalStrategy_kernel nvFiltration nvProb zero_le_one 1 zero_lt_one
    zero_le_one zero_le_one hasBoundedDeriv_id hG hGn α g S_T hmono hmono_n hopt hopt_seq hkern_t
  exact ⟨nvProb, instIsProbabilityMeasureNvProb, nvFiltration, G, hG, G_seq, hGn, α, g, S_T, u_hat,
    u_seq, nvStep_ne_zero (Or.inr (Or.inl (by norm_num))),
    nvStep_ne_zero (Or.inr (Or.inl one_ne_zero)),
    optimal_ne_zero_of_step hG hasBoundedDeriv_id rfl (Or.inr rfl) ((hequiv u_hat).mp hopt),
    hopt, hopt_seq, hkern_t, hstab.1, hstab.2 hL0 (memProgL4L2_nvProb u_hat)⟩

/-- Joint non-vacuity check for Proposition 2.15 (`tendsto_iSup_gainFunctional_of_tendsto_signals`)
with fractional propagator `shiftedFracKernel 1 (3 / 4) (1 / 4)` and `h = impactSpec 1 (1 / 2)`. -/
theorem nonvacuity_stability_signals :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration (Set.Icc (0 : ℝ) 1) (inferInstance : MeasurableSpace Bool))
      (G : ℝ → ℝ → ℝ) (hG : IsAdmissibleKernel 1 G) (K : ℝ≥0) (h : ℝ → ℝ)
      (hK : LipschitzWith K h) (α g : ProgL2 ℱ P) (α_seq g_seq : ℕ → ProgL2 ℱ P)
      (S_T : Lp ℝ 2 P),
      α ≠ 0 ∧ g ≠ 0 ∧ Tendsto α_seq atTop (𝓝 α) ∧ Tendsto g_seq atTop (𝓝 g) ∧
      Tendsto (fun n : ℕ ↦ ⨆ u : ProgL2 ℱ P, gainFunctional ℱ P zero_le_one 1 1 1 1 hG
        (LipschitzWith.hasLinearGrowth hK) (α_seq n) (g_seq n) S_T u) atTop
        (𝓝 (⨆ u : ProgL2 ℱ P, gainFunctional ℱ P zero_le_one 1 1 1 1 hG
          (LipschitzWith.hasLinearGrowth hK) α g S_T u)) := by
  let G := shiftedFracKernel 1 (3 / 4) (1 / 4)
  have hG := isAdmissibleKernel_shiftedFracKernel 1 1 (3 / 4) (1 / 4) (by norm_num)
    ⟨by norm_num, by norm_num⟩
  let h := impactSpec 1 (1 / 2)
  have hh := hasBoundedDeriv_impactSpec (x₀ := 1) (c := 1 / 2) zero_lt_one
    ⟨by norm_num, by norm_num⟩
  have hsub := hasStrictSublinearGrowth_impactSpec (x₀ := 1) (c := 1 / 2) zero_lt_one
    ⟨by norm_num, by norm_num⟩
  let α := nvStep 0 2 (-2); let g := nvStep 0 1 (-1); let S_T := Lp.const 2 nvProb (1 : ℝ)
  let α_seq : ℕ → ProgL2 nvFiltration nvProb := fun n ↦ (1 + (n + 1 : ℝ)⁻¹) • α
  let g_seq : ℕ → ProgL2 nvFiltration nvProb := fun n ↦ (1 + (n + 1 : ℝ)⁻¹) • g
  have hcoeff : Tendsto (fun n : ℕ ↦ (1 + (n + 1 : ℝ)⁻¹)) atTop (𝓝 1) := by
    simpa only [add_zero, Function.comp_def] using (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
        (tendsto_const_nhds (x := (1 : ℝ)))))
  have hα : Tendsto α_seq atTop (𝓝 α) := by
    simpa only [one_smul] using hcoeff.smul (tendsto_const_nhds (x := α))
  have hg : Tendsto g_seq atTop (𝓝 g) := by
    simpa only [one_smul] using hcoeff.smul (tendsto_const_nhds (x := g))
  exact ⟨nvProb, instIsProbabilityMeasureNvProb, nvFiltration, G, hG, _, h, hh.lipschitzWith,
    α, g, α_seq, g_seq, S_T, nvStep_ne_zero (Or.inr (Or.inl (by norm_num))),
    nvStep_ne_zero (Or.inr (Or.inl one_ne_zero)), hα, hg,
    tendsto_iSup_gainFunctional_of_tendsto_signals nvFiltration nvProb zero_le_one 1 zero_lt_one
      zero_le_one zero_le_one hG hh.lipschitzWith hsub S_T α g α_seq g_seq hα hg⟩

end NonVacuityWitnesses

end Papers.arxiv_2503_04323
