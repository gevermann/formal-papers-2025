module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Dolinsky, "Exponential hedging for the
   Ornstein–Uhlenbeck process in the presence of linear price impact", arXiv:2509.25472,
   https://arxiv.org/abs/2509.25472, DOI: https://doi.org/10.1017/jpr.2026.10124. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticCalculus.Girsanov
public import PaperLib.Probability.StochasticCalculus.StochasticExponential
public import Papers.arxiv_2509_25472.DualOptimality
public import TauCeti.Probability.Finance.SimpleStrategy.Basic

import PaperLib.Probability.StochasticCalculus.Novikov
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
import TauCeti.Probability.Density

/-!
# Simple Dual Measures and Density Bounds

This module formalizes the class of simple bounded adapted dual drift processes from `\eqref{2}`
in Section 2 of `arxiv.tex`, their induced Girsanov probability
measures `simpleDualMeasure`, exact relative entropy, and uniform `L^q` density moment bounds under
uniformly bounded drifts.

## Main declarations

* `Papers.«arxiv-2509.25472».IsSimpleDualRate`: bounded adapted step processes
  `simpleHolding τ n a` changing values only at finitely many deterministic times
  `0 = τ 0 ≤ … ≤ τ n ≤ T`.
* `Papers.«arxiv-2509.25472».simpleDualMeasure`,
  `Papers.«arxiv-2509.25472».simpleDualBrownian`: Girsanov dual measure `\eqref{2}` relative to
  the Hitsuda–Girsanov reference measure `refMeasure` and its `Q`-Brownian motion `W^Q`.
* `Papers.«arxiv-2509.25472».isDualAdmissibleMeasure_simpleDualMeasure`,
  `Papers.«arxiv-2509.25472».klDiv_simpleDualMeasure_refMeasure`,
  `Papers.«arxiv-2509.25472».integral_rpow_stochasticExp_le_of_bdd_on_Ioc`: admissibility, finite
  Kullback–Leibler divergence, and uniform `L^q` stochastic-exponential bounds.

## Source correspondence

* Section 2, Lemma 2.1 (`\label{lem1}`), `\eqref{2}`, lines 342–371 of
  `arxiv.tex`.
-/

public section

noncomputable section

open Filter Finset InformationTheory MeasureTheory ProbabilityTheory Real Set
  TauCeti TauCeti.Finance TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2509_25472

/-! ### 1. Simple Bounded Adapted Dual Drift Processes and Induced Measures -/

section SimpleDualDefs

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Predicate characterizing bounded adapted dual drift processes changing values only at finitely
many deterministic times on `(0, T]`, realized via `TauCeti.Finance.simpleHolding τ n a`. -/
def IsSimpleDualRate (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0) (η : ℝ≥0 → Ω → ℝ) : Prop :=
  ∃ (n : ℕ) (τ : ℕ → ℝ≥0) (a : ℕ → Ω → ℝ) (K : ℝ),
    0 ≤ K ∧ τ 0 = 0 ∧ MonotoneOn τ (Set.Iic n) ∧ τ n ≤ T ∧
    (∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j)) ∧
    (∀ j < n, ∀ ω, |a j ω| ≤ K) ∧
    η = simpleHolding τ n a

/-- Unfolding equation for `IsSimpleDualRate`. -/
theorem isSimpleDualRate_def (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0) (η : ℝ≥0 → Ω → ℝ) :
    IsSimpleDualRate ℱ T η =
      ∃ (n : ℕ) (τ : ℕ → ℝ≥0) (a : ℕ → Ω → ℝ) (K : ℝ),
        0 ≤ K ∧ τ 0 = 0 ∧ MonotoneOn τ (Set.Iic n) ∧ τ n ≤ T ∧
        (∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j)) ∧
        (∀ j < n, ∀ ω, |a j ω| ≤ K) ∧
        η = simpleHolding τ n a := by rfl

/-- Equivalence characterization of `IsSimpleDualRate`. -/
@[simp, grind =]
theorem isSimpleDualRate_iff (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0) (η : ℝ≥0 → Ω → ℝ) :
    IsSimpleDualRate ℱ T η ↔
      ∃ (n : ℕ) (τ : ℕ → ℝ≥0) (a : ℕ → Ω → ℝ) (K : ℝ),
        0 ≤ K ∧ τ 0 = 0 ∧ MonotoneOn τ (Set.Iic n) ∧ τ n ≤ T ∧
        (∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j)) ∧
        (∀ j < n, ∀ ω, |a j ω| ≤ K) ∧
        η = simpleHolding τ n a := .rfl

/-- The zero process is a simple dual drift rate on `[0, T]`. -/
theorem isSimpleDualRate_zero (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0) :
    IsSimpleDualRate ℱ T (0 : ℝ≥0 → Ω → ℝ) := by
  refine ⟨0, fun _ ↦ 0, fun _ _ ↦ 0, 0, le_rfl, rfl, fun _ _ _ _ _ ↦ le_rfl, bot_le,
    fun _ hj ↦ absurd hj (Nat.not_lt_zero _), fun _ hj ↦ absurd hj (Nat.not_lt_zero _), ?_⟩
  ext t ω; simp [simpleHolding_def]

/-- Any `IsSimpleDualRate ℱ T η` is strongly `ℱ`-predictable. -/
theorem IsSimpleDualRate.isStronglyPredictable {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0}
    {η : ℝ≥0 → Ω → ℝ} (hη : IsSimpleDualRate ℱ T η) : IsStronglyPredictable ℱ η := by
  obtain ⟨n, τ, a, _, _, _, _, _, ha, _, rfl⟩ := hη
  exact isStronglyPredictable_simpleHolding ha

/-- Any `IsSimpleDualRate ℱ T η` vanishes strictly after `T`. -/
theorem IsSimpleDualRate.eq_zero_of_gt {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0}
    {η : ℝ≥0 → Ω → ℝ} (hη : IsSimpleDualRate ℱ T η) {t : ℝ≥0} (ht : T < t) (ω : Ω) :
    η t ω = 0 := by
  obtain ⟨n, τ, a, _, _, _, hτ, hτn, _, _, rfl⟩ := hη
  exact simpleHolding_of_notMem_Ioc hτ (fun hmem ↦ (hτn.trans_lt ht).not_ge hmem.2) ω

/-- Any `IsSimpleDualRate ℱ T η` is globally uniformly bounded. -/
theorem IsSimpleDualRate.exists_abs_le {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0}
    {η : ℝ≥0 → Ω → ℝ} (hη : IsSimpleDualRate ℱ T η) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s ω, |η s ω| ≤ K := by
  obtain ⟨n, τ, a, K, hK, _, hτ, _, _, hb, rfl⟩ := hη
  refine ⟨K, hK, fun s ω ↦ ?_⟩
  by_cases hs : ∃ j < n, s ∈ Set.Ioc (τ j) (τ (j + 1))
  · obtain ⟨j, hj, hsj⟩ := hs
    rw [simpleHolding_of_mem_Ioc hτ hj hsj ω]
    exact hb j hj ω
  · push Not at hs
    have hsum0 : simpleHolding τ n a s ω = 0 := by
      rw [simpleHolding_def]
      exact Finset.sum_eq_zero fun j hj ↦
        Set.indicator_of_notMem (hs j (Finset.mem_range.mp hj)) _
    simpa [hsum0] using hK

/-- Any `IsSimpleDualRate ℱ T η` is `BrownianIntegrable ℱ Q η` for any finite measure `Q`. -/
theorem IsSimpleDualRate.brownianIntegrable {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0}
    {η : ℝ≥0 → Ω → ℝ} (hη : IsSimpleDualRate ℱ T η) {Q : Measure Ω} [IsFiniteMeasure Q] :
    BrownianIntegrable ℱ Q η := by
  obtain ⟨K, _, hKb⟩ := hη.exists_abs_le
  refine ⟨hη.isStronglyPredictable, fun _ ↦ ?_⟩
  exact MemLp.of_bound (hη.isStronglyPredictable.mono ℱ.predictable_le_prod).aestronglyMeasurable K
    (.of_forall fun p ↦ by simpa [Real.norm_eq_abs, Function.uncurry] using hKb p.1 p.2)

/-- Any `IsSimpleDualRate ℱ T η` is `LocallyBrownianIntegrable ℱ Q η` for any finite measure `Q`.
-/
theorem IsSimpleDualRate.locallyBrownianIntegrable {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0}
    {η : ℝ≥0 → Ω → ℝ} (hη : IsSimpleDualRate ℱ T η) {Q : Measure Ω} [IsFiniteMeasure Q] :
    LocallyBrownianIntegrable ℱ Q η :=
  hη.brownianIntegrable.locallyBrownianIntegrable

/-- Girsanov dual probability measure `\eqref{2}` relative to `refMeasure hW μ S₀ T` with
stochastic-exponential drift `η`. -/
def simpleDualMeasure {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω)
    (μ S₀ : ℝ) (T : ℝ≥0) (η : ℝ≥0 → Ω → ℝ) : Measure Ω :=
  girsanovMeasure (refMeasure hW μ S₀ T)
    ((isFilteredPreBrownianReal_ouRefBrownian hW hWc μ S₀ T).1.stochasticExp η) T

/-- Unfolding equation for `simpleDualMeasure`. -/
theorem simpleDualMeasure_def {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω)
    (μ S₀ : ℝ) (T : ℝ≥0) (η : ℝ≥0 → Ω → ℝ) :
    simpleDualMeasure hW hWc μ S₀ T η =
      girsanovMeasure (refMeasure hW μ S₀ T)
        ((isFilteredPreBrownianReal_ouRefBrownian hW hWc μ S₀ T).1.stochasticExp η) T := by rfl

/-- Set evaluation rule for `simpleDualMeasure`. -/
@[simp, grind =]
theorem simpleDualMeasure_apply {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω)
    (μ S₀ : ℝ) (T : ℝ≥0) (η : ℝ≥0 → Ω → ℝ) {A : Set Ω} (hA : MeasurableSet A) :
    simpleDualMeasure hW hWc μ S₀ T η A =
      ∫⁻ ω in A, ENNReal.ofReal
        ((isFilteredPreBrownianReal_ouRefBrownian hW hWc μ S₀ T).1.stochasticExp η T ω)
        ∂(refMeasure hW μ S₀ T) :=
  girsanovMeasure_apply _ _ T hA

/-- Drift-compensated `Q`-Brownian motion
$W^Q_s = \hat{B}_s - \int_0^{s \wedge T} \eta_r\,\mathrm{d}r$ associated with
`simpleDualMeasure`. -/
def simpleDualBrownian (μ S₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (η : ℝ≥0 → Ω → ℝ)
    (s : ℝ≥0) (ω : Ω) : ℝ :=
  girsanovDrift (ouRefBrownian μ S₀ W T) η T s ω

/-- Unfolding equation for `simpleDualBrownian`. -/
theorem simpleDualBrownian_def (μ S₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (η : ℝ≥0 → Ω → ℝ) :
    simpleDualBrownian μ S₀ W T η = girsanovDrift (ouRefBrownian μ S₀ W T) η T := by rfl

/-- Pointwise evaluation rule for `simpleDualBrownian`. -/
@[simp, grind =]
theorem simpleDualBrownian_apply (μ S₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (η : ℝ≥0 → Ω → ℝ)
    (s : ℝ≥0) (ω : Ω) :
    simpleDualBrownian μ S₀ W T η s ω = girsanovDrift (ouRefBrownian μ S₀ W T) η T s ω := by rfl

end SimpleDualDefs

/-! ### 2. Pathwise Continuity, Girsanov Admissibility, KL Divergence, and `L^q` Bounds -/

section SimpleDualProps

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Everywhere sample-path continuity of `ouRefBrownian μ S₀ W T` when `W` has everywhere
continuous sample paths. -/
theorem continuous_ouRefBrownian (μ S₀ : ℝ) {W : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {ω : Ω}
    (hWc : Continuous fun t : ℝ≥0 ↦ W t ω) :
    Continuous fun t : ℝ≥0 ↦ ouRefBrownian μ S₀ W T t ω := by
  have hcont : Continuous fun s : ℝ≥0 ↦ (-ouDrift μ S₀ W) s ω :=
    (continuous_const.sub (continuous_ouStockPrice μ S₀ hWc)).neg
  have hprim : Continuous fun t : ℝ≥0 ↦
      ∫ s in Ioc 0 (min t T), (-ouDrift μ S₀ W) s ω ∂nnvolume := by
    have heq : (fun t : ℝ≥0 ↦ ∫ s in Ioc 0 (min t T), (-ouDrift μ S₀ W) s ω ∂nnvolume) =
        fun t : ℝ≥0 ↦ ∫ x in (0 : ℝ)..((min t T : ℝ≥0) : ℝ), (-ouDrift μ S₀ W) x.toNNReal ω := by
      ext t
      rw [← setIntegral_Ioc_nnvolume_eq_intervalIntegral_real]
      exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by simp [Real.toNNReal_coe]
    rw [heq]
    let g : ℝ → ℝ := fun x ↦ (-ouDrift μ S₀ W) x.toNNReal ω
    have hg : Continuous g := hcont.comp continuous_real_toNNReal
    have hI : Continuous fun r : ℝ ↦ ∫ x in (0 : ℝ)..r, g x :=
      continuous_iff_continuousAt.mpr fun r ↦
        (intervalIntegral.integral_hasStrictDerivAt_right (hg.intervalIntegrable 0 r)
          (hg.stronglyMeasurableAtFilter volume (𝓝 r)) hg.continuousAt).hasDerivAt.continuousAt
    exact hI.comp (NNReal.continuous_coe.comp (continuous_id.min continuous_const))
  have heq_sub : (fun t : ℝ≥0 ↦ ouRefBrownian μ S₀ W T t ω) =
      (fun t ↦ W t ω) - fun t ↦ ∫ s in Ioc 0 (min t T), (-ouDrift μ S₀ W) s ω ∂nnvolume := by
    ext t; simp [girsanovDrift_apply]
  rw [heq_sub]
  exact hWc.sub hprim

/-- Everywhere sample-path continuity of `simpleDualBrownian μ S₀ W T η` whenever `W` has
everywhere continuous paths and `η` is bounded on `(0, T]` with measurable paths. -/
theorem continuous_simpleDualBrownian (μ S₀ : ℝ) {W : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    {η : ℝ≥0 → Ω → ℝ} {K : ℝ} (hη_bdd : ∀ s ∈ Ioc 0 T, ∀ ω, |η s ω| ≤ K)
    (hη_meas : ∀ ω, AEStronglyMeasurable (fun s ↦ η s ω) (nnvolume.restrict (Ioc 0 T)))
    {ω : Ω} (hWc : Continuous fun t : ℝ≥0 ↦ W t ω) :
    Continuous fun t : ℝ≥0 ↦ simpleDualBrownian μ S₀ W T η t ω := by
  have hBhatc := continuous_ouRefBrownian μ S₀ (T := T) hWc
  let g : ℝ → ℝ := (Ioc (0 : ℝ) (T : ℝ)).indicator fun x ↦ η x.toNNReal ω
  have hint_g : Integrable g volume := by
    have hsub : Set.Ici (0 : ℝ) ∩ Set.Ioc (0 : ℝ) (T : ℝ) = Set.Ioc (0 : ℝ) (T : ℝ) :=
      Set.inter_eq_right.mpr fun u hu ↦ Set.mem_Ici.mpr hu.1.le
    have hmap : (nnvolume.restrict (Ioc 0 T)).map ((↑) : ℝ≥0 → ℝ) =
        volume.restrict (Ioc (0 : ℝ) (T : ℝ)) := by
      rw [nnvolume_def, ← NNReal.comap_volume_restrict_Ioc,
        NNReal.isClosedEmbedding_coe.measurableEmbedding.map_comap, NNReal.range_coe,
        Measure.restrict_restrict measurableSet_Ici, hsub]
    have hcomp : AEStronglyMeasurable (fun x : ℝ ↦ η x.toNNReal ω)
        (volume.restrict (Ioc (0 : ℝ) (T : ℝ))) := by
      rw [← hmap, aestronglyMeasurable_iff_aemeasurable,
        NNReal.isClosedEmbedding_coe.measurableEmbedding.aemeasurable_map_iff]
      have hae : (fun x : ℝ ↦ η x.toNNReal ω) ∘ ((↑) : ℝ≥0 → ℝ) =ᵐ[nnvolume.restrict (Ioc 0 T)]
          fun s ↦ η s ω := .of_forall fun s ↦ by simp [Real.toNNReal_coe]
      exact (hη_meas ω).aemeasurable.congr hae.symm
    have hIoc : IntegrableOn (fun x : ℝ ↦ η x.toNNReal ω) (Ioc (0 : ℝ) (T : ℝ)) volume := by
      refine IntegrableOn.of_bound (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
        hcomp (max K 0) ((ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ ?_)
      rw [Real.norm_eq_abs]
      have hxnn : x.toNNReal ∈ Ioc 0 T := by
        refine ⟨Real.toNNReal_pos.mpr hx.1, ?_⟩
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal x hx.1.le]; exact hx.2
      exact (hη_bdd x.toNNReal hxnn ω).trans (le_max_left K 0)
    exact hIoc.integrable_indicator measurableSet_Ioc
  have hint_cont : Continuous fun r : ℝ ↦ ∫ x in (0 : ℝ)..r, g x :=
    (intervalIntegral.continuous_primitive (fun a b ↦ hint_g.intervalIntegrable)) 0
  have heq_nn : (fun t : ℝ≥0 ↦ ∫ s in Ioc 0 (min t T), η s ω ∂nnvolume) =
      fun t : ℝ≥0 ↦ ∫ x in (0 : ℝ)..((min t T : ℝ≥0) : ℝ), g x := by
    ext t
    rw [← setIntegral_Ioc_nnvolume_eq_intervalIntegral_real]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hsT : (s : ℝ) ∈ Ioc (0 : ℝ) (T : ℝ) :=
      ⟨NNReal.coe_pos.mpr hs.1, (NNReal.coe_le_coe.mpr hs.2).trans (NNReal.coe_le_coe.mpr
        (min_le_right t T))⟩
    simp [g, Set.indicator_of_mem hsT, Real.toNNReal_coe]
  have hprim : Continuous fun t : ℝ≥0 ↦ ∫ s in Ioc 0 (min t T), η s ω ∂nnvolume := by
    rw [heq_nn]
    exact hint_cont.comp (NNReal.continuous_coe.comp (continuous_id.min continuous_const))
  have heq_sub : (fun t : ℝ≥0 ↦ simpleDualBrownian μ S₀ W T η t ω) =
      (fun t ↦ ouRefBrownian μ S₀ W T t ω) - fun t ↦ ∫ s in Ioc 0 (min t T), η s ω ∂nnvolume := by
    ext t; simp [girsanovDrift_apply]
  rw [heq_sub]
  exact hBhatc.sub hprim

/-- Under `LocallyBrownianIntegrable` and uniform boundedness of `η` on `(0, T]`,
`simpleDualMeasure` is a probability measure equivalent to both `refMeasure` and `P`, and
`simpleDualBrownian` is a continuous filtered Brownian motion under `(ℱ, simpleDualMeasure)`. -/
theorem isFilteredPreBrownianReal_simpleDualMeasure {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) (μ S₀ : ℝ) (T : ℝ≥0)
    {η : ℝ≥0 → Ω → ℝ} (hη_loc : LocallyBrownianIntegrable ℱ (refMeasure hW μ S₀ T) η)
    {K : ℝ} (hbdd : ∀ s ∈ Ioc 0 T, ∀ ω, |η s ω| ≤ K) :
    let R := refMeasure hW μ S₀ T
    let Q := simpleDualMeasure hW hWc μ S₀ T η
    let W_Q := simpleDualBrownian μ S₀ W T η
    IsProbabilityMeasure Q ∧ Q ≪ R ∧ R ≪ Q ∧ Q ≪ P ∧ P ≪ Q ∧
      IsFilteredPreBrownianReal ℱ W_Q Q ∧ IsBrownianReal W_Q Q := by
  have : IsProbabilityMeasure (refMeasure hW μ S₀ T) :=
    isProbabilityMeasure_refMeasure hW hWc μ S₀ T
  obtain ⟨hR_bm, _⟩ := isFilteredPreBrownianReal_ouRefBrownian hW hWc μ S₀ T
  have hcBhat : ∀ᵐ ω ∂(refMeasure hW μ S₀ T), Continuous fun t : ℝ≥0 ↦
      ouRefBrownian μ S₀ W T t ω :=
    .of_forall fun ω ↦ continuous_ouRefBrownian μ S₀ (hWc ω)
  obtain ⟨hQ, hQR, hRQ, hWQ, hWQb⟩ :=
    hR_bm.isFilteredPreBrownianReal_girsanovDrift_of_bdd_on_Ioc hcBhat hη_loc hbdd
  exact ⟨hQ, hQR, hRQ, hQR.trans (refMeasure_absolutelyContinuous hW μ S₀ T),
    (absolutelyContinuous_refMeasure hW hWc μ S₀ T).trans hRQ, hWQ, hWQb⟩

/-- Specialization of `isFilteredPreBrownianReal_simpleDualMeasure` to any `IsSimpleDualRate ℱ T η`.
-/
theorem isFilteredPreBrownianReal_simpleDualMeasure_of_isSimpleDualRate
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω)
    (μ S₀ : ℝ) (T : ℝ≥0) {η : ℝ≥0 → Ω → ℝ} (hη : IsSimpleDualRate ℱ T η) :
    let R := refMeasure hW μ S₀ T
    let Q := simpleDualMeasure hW hWc μ S₀ T η
    let W_Q := simpleDualBrownian μ S₀ W T η
    IsProbabilityMeasure Q ∧ Q ≪ R ∧ R ≪ Q ∧ Q ≪ P ∧ P ≪ Q ∧
      IsFilteredPreBrownianReal ℱ W_Q Q ∧ IsBrownianReal W_Q Q := by
  have : IsProbabilityMeasure (refMeasure hW μ S₀ T) :=
    isProbabilityMeasure_refMeasure hW hWc μ S₀ T
  obtain ⟨K, _, hKb⟩ := hη.exists_abs_le
  exact isFilteredPreBrownianReal_simpleDualMeasure hW hWc μ S₀ T hη.locallyBrownianIntegrable
    fun s _ ω ↦ hKb s ω

/-- Uniform `L^p` moment bound (`1 ≤ p`) for the Doléans–Dade stochastic exponential of any
`LocallyBrownianIntegrable` integrand bounded by `K` on `(0, T]`:
$$\int_{\Omega} \mathcal{E}(H \bullet B)_T^p\,\mathrm{d}R
  \le \exp\Bigl(\frac{p(p - 1)}{2} K^2 T\Bigr).$$ -/
theorem integral_rpow_stochasticExp_le_of_bdd_on_Ioc {ℱ : Filtration ℝ≥0 mΩ} {R : Measure Ω}
    {B H : ℝ≥0 → Ω → ℝ} (hB : IsFilteredPreBrownianReal ℱ B R)
    (hc : ∀ᵐ ω ∂R, Continuous fun t : ℝ≥0 ↦ B t ω)
    (hH : LocallyBrownianIntegrable ℱ R H) {T : ℝ≥0} {K : ℝ}
    (hbdd : ∀ s ∈ Ioc 0 T, ∀ ω, |H s ω| ≤ K) {p : ℝ} (hp : 1 ≤ p) :
    MemLp (hB.stochasticExp H T) (ENNReal.ofReal p) R ∧
      ∫ ω, (hB.stochasticExp H T ω) ^ p ∂R ≤ Real.exp (p * (p - 1) / 2 * K ^ 2 * (T : ℝ)) :=
  (hB.martingale_stochasticExp_of_bdd_on_Ioc hc hH T hbdd).1 p hp

private lemma setIntegral_Ioc_simpleHolding_mul_right (τ : ℕ → ℝ≥0) (n : ℕ)
    (a : ℕ → Ω → ℝ) (hτ : MonotoneOn τ (Set.Iic n)) {T : ℝ≥0} (hτn : τ n ≤ T)
    (hτ0 : τ 0 = 0) (ω : Ω) :
    (∑ j ∈ Finset.range n, a j ω *
        (∫ s in Ioc (τ j) (τ (j + 1)), simpleHolding τ n a s ω ∂nnvolume)) =
      itoQuadVar (simpleHolding τ n a) T ω := by
  have hsum : (∑ j ∈ Finset.range n, a j ω *
        (∫ s in Ioc (τ j) (τ (j + 1)), simpleHolding τ n a s ω ∂nnvolume)) =
      ∑ j ∈ Finset.range n, (a j ω) ^ 2 * ((τ (j + 1) : ℝ) - (τ j : ℝ)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' := Finset.mem_range.mp hj
    have hcongr : (∫ s in Ioc (τ j) (τ (j + 1)), simpleHolding τ n a s ω ∂nnvolume) =
        ∫ _ in Ioc (τ j) (τ (j + 1)), a j ω ∂nnvolume :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs ↦
        simpleHolding_of_mem_Ioc hτ hj' hs ω
    have hτj : τ j ≤ τ (j + 1) := hτ hj'.le hj' (Nat.le_succ j)
    rw [hcongr, setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc,
      ENNReal.coe_toReal, NNReal.coe_sub hτj]
    ring
  have hsq : ∀ s, (simpleHolding τ n a s ω) ^ 2 =
      ∑ j ∈ Finset.range n, (Ioc (τ j) (τ (j + 1))).indicator (fun _ ↦ (a j ω) ^ 2) s := by
    intro s
    by_cases hex : ∃ j < n, s ∈ Ioc (τ j) (τ (j + 1))
    · obtain ⟨j, hj, hsj⟩ := hex
      rw [simpleHolding_of_mem_Ioc hτ hj hsj ω,
        Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj), Set.indicator_of_mem hsj]
      intro k hk hkj
      refine Set.indicator_of_notMem (fun hsk ↦ ?_) _
      have hk' := Finset.mem_range.mp hk
      rcases lt_or_gt_of_ne hkj with hlt | hgt
      · exact (hsk.2.trans (hτ (hlt.trans hj) hj.le hlt)).not_gt hsj.1
      · exact (hsj.2.trans (hτ (hgt.trans hk') hk'.le hgt)).not_gt hsk.1
    · push Not at hex
      have h0 : simpleHolding τ n a s ω = 0 := by
        rw [simpleHolding_def]
        exact Finset.sum_eq_zero fun j hj ↦
          Set.indicator_of_notMem (hex j (Finset.mem_range.mp hj)) _
      rw [h0, sq, mul_zero]
      exact (Finset.sum_eq_zero fun j hj ↦
        Set.indicator_of_notMem (hex j (Finset.mem_range.mp hj)) _).symm
  have hint_term : ∀ j ∈ Finset.range n,
      IntegrableOn (fun s ↦ (Ioc (τ j) (τ (j + 1))).indicator (fun _ ↦ (a j ω) ^ 2) s)
        (Ioc 0 T) nnvolume := fun j _ ↦
    (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top) :
      IntegrableOn (fun _ : ℝ≥0 ↦ (a j ω) ^ 2) (Ioc 0 T) nnvolume).indicator measurableSet_Ioc
  have hqv : itoQuadVar (simpleHolding τ n a) T ω =
      ∑ j ∈ Finset.range n, (a j ω) ^ 2 * ((τ (j + 1) : ℝ) - (τ j : ℝ)) := by
    rw [itoQuadVar_apply]
    simp_rw [hsq]
    rw [integral_finsetSum _ hint_term]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' := Finset.mem_range.mp hj
    have hτj : τ j ≤ τ (j + 1) := hτ hj'.le hj' (Nat.le_succ j)
    have hsub : Ioc (τ j) (τ (j + 1)) ⊆ Ioc 0 T :=
      Ioc_subset_Ioc (hτ0 ▸ hτ (Nat.zero_le n) hj'.le (Nat.zero_le j))
        ((hτ hj' Set.self_mem_Iic hj').trans hτn)
    rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub, setIntegral_const,
      smul_eq_mul, Measure.real_def, nnvolume_Ioc, ENNReal.coe_toReal, NNReal.coe_sub hτj, mul_comm]
  rw [hsum, hqv]

private lemma simpleGains_ouRefBrownian_sub_simpleDualBrownian {μ S₀ : ℝ}
    {W : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {η : ℝ≥0 → Ω → ℝ} (τ : ℕ → ℝ≥0) (n : ℕ) (a : ℕ → Ω → ℝ)
    (hτ : MonotoneOn τ (Set.Iic n)) (hτ0 : τ 0 = 0) (hτn : τ n ≤ T)
    (hη : η = simpleHolding τ n a) (ω : Ω) :
    simpleGains τ n a (ouRefBrownian μ S₀ W T) T ω =
      simpleGains τ n a (simpleDualBrownian μ S₀ W T η) T ω + itoQuadVar η T ω := by
  subst hη
  have hτ_le_T : ∀ j ≤ n, τ j ≤ T := fun j hj ↦
    (hτ hj Set.self_mem_Iic hj).trans hτn
  have hint_on : IntegrableOn (fun s ↦ simpleHolding τ n a s ω) (Ioc 0 T) nnvolume := by
    let M : ℝ≥0 := Finset.sup (Finset.range n) fun j ↦ ‖a j ω‖₊
    refine IntegrableOn.of_bound (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top) ?_ (M : ℝ) ?_
    · have heq_sum : (fun s ↦ simpleHolding τ n a s ω) =
          fun s ↦ ∑ j ∈ Finset.range n, (Ioc (τ j) (τ (j + 1))).indicator (fun _ ↦ a j ω) s := by
        ext s; rw [simpleHolding_def]
      rw [heq_sum]
      refine Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦ ?_
      exact aestronglyMeasurable_const.indicator measurableSet_Ioc
    · refine (ae_restrict_mem measurableSet_Ioc).mono fun s _ ↦ ?_
      by_cases hex : ∃ j ∈ Finset.range n, s ∈ Ioc (τ j) (τ (j + 1))
      · obtain ⟨j, hj, hsj⟩ := hex
        rw [simpleHolding_of_mem_Ioc hτ (Finset.mem_range.mp hj) hsj ω, ← coe_nnNorm]
        exact NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun j ↦ ‖a j ω‖₊) hj)
      · push Not at hex
        have h0 : simpleHolding τ n a s ω = 0 := by
          rw [simpleHolding_def]
          exact Finset.sum_eq_zero fun j hj ↦ Set.indicator_of_notMem (hex j hj) _
        rw [h0, norm_zero]
        exact M.coe_nonneg
  have hBhat_diff (j : ℕ) (hj : j < n) :
      ouRefBrownian μ S₀ W T (τ (j + 1)) ω - ouRefBrownian μ S₀ W T (τ j) ω =
        (simpleDualBrownian μ S₀ W T (simpleHolding τ n a) (τ (j + 1)) ω -
            simpleDualBrownian μ S₀ W T (simpleHolding τ n a) (τ j) ω) +
          ∫ s in Ioc (τ j) (τ (j + 1)), simpleHolding τ n a s ω ∂nnvolume := by
    have h1 := hτ_le_T (j + 1) hj
    have h2 := hτ_le_T j hj.le
    have hjj : τ j ≤ τ (j + 1) := hτ hj.le hj (Nat.le_succ j)
    have hun : Ioc 0 (τ j) ∪ Ioc (τ j) (τ (j + 1)) = Ioc 0 (τ (j + 1)) :=
      Ioc_union_Ioc_eq_Ioc bot_le hjj
    have hint1 : IntegrableOn (fun s ↦ simpleHolding τ n a s ω) (Ioc 0 (τ j)) nnvolume :=
      hint_on.mono_set (Ioc_subset_Ioc_right h2)
    have hint2 : IntegrableOn (fun s ↦ simpleHolding τ n a s ω) (Ioc (τ j) (τ (j + 1)))
        nnvolume :=
      hint_on.mono_set (Ioc_subset_Ioc (bot_le.trans (hτ (Nat.zero_le n) hj.le (Nat.zero_le j))) h1)
    have hsplit : (∫ s in Ioc 0 (τ (j + 1)), simpleHolding τ n a s ω ∂nnvolume) =
        (∫ s in Ioc 0 (τ j), simpleHolding τ n a s ω ∂nnvolume) +
          ∫ s in Ioc (τ j) (τ (j + 1)), simpleHolding τ n a s ω ∂nnvolume := by
      rw [← hun]
      exact setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hint1 hint2
    rw [simpleDualBrownian_apply, girsanovDrift_apply, simpleDualBrownian_apply,
      girsanovDrift_apply, min_eq_left h1, min_eq_left h2, hsplit]
    ring
  rw [simpleGains_of_ge hτ hτn, simpleGains_of_ge hτ hτn,
    simpleGains_apply_eq_sum hτ le_rfl, simpleGains_apply_eq_sum hτ le_rfl]
  have hsum_eq : (∑ j ∈ Finset.range n, a j ω *
        (ouRefBrownian μ S₀ W T (τ (j + 1)) ω - ouRefBrownian μ S₀ W T (τ j) ω)) =
      (∑ j ∈ Finset.range n, a j ω *
        (simpleDualBrownian μ S₀ W T (simpleHolding τ n a) (τ (j + 1)) ω -
          simpleDualBrownian μ S₀ W T (simpleHolding τ n a) (τ j) ω)) +
        ∑ j ∈ Finset.range n, a j ω *
          (∫ s in Ioc (τ j) (τ (j + 1)), simpleHolding τ n a s ω ∂nnvolume) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hBhat_diff j (Finset.mem_range.mp hj), mul_add]
  rw [hsum_eq, setIntegral_Ioc_simpleHolding_mul_right τ n a hτ hτn hτ0 ω]

/-- Log-likelihood ratio of `simpleDualMeasure` relative to `refMeasure` (under both `R` and `Q`)
for any `IsSimpleDualRate ℱ T η`. -/
theorem llr_simpleDualMeasure_refMeasure_ae_eq {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) (μ S₀ : ℝ) (T : ℝ≥0)
    {η : ℝ≥0 → Ω → ℝ} (hη : IsSimpleDualRate ℱ T η) :
    let R := refMeasure hW μ S₀ T
    let Q := simpleDualMeasure hW hWc μ S₀ T η
    let hR_bm := (isFilteredPreBrownianReal_ouRefBrownian hW hWc μ S₀ T).1
    let hWQ_bm := (isFilteredPreBrownianReal_simpleDualMeasure_of_isSimpleDualRate
      hW hWc μ S₀ T hη).2.2.2.2.2.1
    (llr Q R =ᵐ[R] fun ω ↦ hR_bm.localItoIntegral η T ω - (1 / 2 : ℝ) * itoQuadVar η T ω) ∧
      (llr Q R =ᵐ[Q] fun ω ↦ hWQ_bm.itoIntegral η T ω + (1 / 2 : ℝ) * itoQuadVar η T ω) := by
  let R := refMeasure hW μ S₀ T
  let Q := simpleDualMeasure hW hWc μ S₀ T η
  have : IsProbabilityMeasure R := isProbabilityMeasure_refMeasure hW hWc μ S₀ T
  obtain ⟨hR_bm, _⟩ := isFilteredPreBrownianReal_ouRefBrownian hW hWc μ S₀ T
  obtain ⟨hQ_prob, hQR, _, _, _, hWQ_bm, _⟩ :=
    isFilteredPreBrownianReal_simpleDualMeasure_of_isSimpleDualRate hW hWc μ S₀ T hη
  have hQ_eq : Q = R.withDensity (fun ω ↦ ENNReal.ofReal
      (Real.exp (hR_bm.localItoIntegral η T ω - (1 / 2 : ℝ) * itoQuadVar η T ω))) := by
    dsimp only [Q, R]
    rw [simpleDualMeasure_def, girsanovMeasure_def]
    congr 1; ext ω; rw [hR_bm.stochasticExp_apply]
  have hmeas_exp : Measurable (fun ω ↦ hR_bm.localItoIntegral η T ω -
      (1 / 2 : ℝ) * itoQuadVar η T ω) := by
    have hI :=
      ((hR_bm.isStronglyPredictable_localItoIntegral η).stronglyAdapted T).mono (ℱ.le T)
    have hqv :=
      ((isStronglyPredictable_itoQuadVar hη.isStronglyPredictable).stronglyAdapted T).mono (ℱ.le T)
    exact (hI.sub (hqv.const_mul (1 / 2 : ℝ))).measurable
  have hllr_R : llr Q R =ᵐ[R] fun ω ↦ hR_bm.localItoIntegral η T ω -
      (1 / 2 : ℝ) * itoQuadVar η T ω := by
    have hll := TauCeti.llr_withDensity_exp (R := R) hmeas_exp.aemeasurable
    rwa [← hQ_eq] at hll
  refine ⟨hllr_R, ?_⟩
  obtain ⟨n, τ, a, K, hK, hτ0, hτ, hτn, ha, hKb, rfl⟩ := hη
  have ha_L2_R (j : ℕ) (hj : j < n) : MemLp (a j) 2 R :=
    MemLp.of_bound ((ha j hj).mono (ℱ.le _)).aestronglyMeasurable K
      (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hKb j hj ω)
  have ha_L2_Q (j : ℕ) (hj : j < n) : MemLp (a j) 2 Q :=
    MemLp.of_bound ((ha j hj).mono (ℱ.le _)).aestronglyMeasurable K
      (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hKb j hj ω)
  have hsimple : IsSimpleDualRate ℱ T (simpleHolding τ n a) :=
    (isSimpleDualRate_iff ℱ T _).mpr ⟨n, τ, a, K, hK, hτ0, hτ, hτn, ha, hKb, rfl⟩
  have hη_biR : BrownianIntegrable ℱ R (simpleHolding τ n a) := hsimple.brownianIntegrable
  have hη_biQ : BrownianIntegrable ℱ Q (simpleHolding τ n a) := hsimple.brownianIntegrable
  have hcR : ∀ᵐ ω ∂R, Continuous fun t ↦ ouRefBrownian μ S₀ W T t ω :=
    .of_forall fun ω ↦ continuous_ouRefBrownian μ S₀ (hWc ω)
  have hcQ : ∀ᵐ ω ∂Q,
      Continuous fun t ↦ simpleDualBrownian μ S₀ W T (simpleHolding τ n a) t ω :=
    .of_forall fun ω ↦ continuous_simpleDualBrownian μ S₀
      (fun _ _ ω' ↦ hsimple.exists_abs_le.choose_spec.2 _ ω')
      (fun ω' ↦ (hη_biQ.isStronglyPredictable.mono ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const) |>.aestronglyMeasurable) (hWc ω)
  have hlocR := (hR_bm.localItoIntegral_eq_itoIntegral_indist hcR hη_biR).ae_eq_eval T
  have hsimpR := (hR_bm.itoIntegral_simpleHolding_indist hcR hτ ha ha_L2_R).ae_eq_eval T
  have hsimpQ := (hWQ_bm.itoIntegral_simpleHolding_indist hcQ hτ ha ha_L2_Q).ae_eq_eval T
  filter_upwards [hQR hllr_R, hQR hlocR, hQR hsimpR, hsimpQ] with ω h1 h2 h3 h4
  rw [h1, h2, h3, h4,
    simpleGains_ouRefBrownian_sub_simpleDualBrownian τ n a hτ hτ0 hτn rfl ω]
  ring

/-- Exact Kullback–Leibler divergence of `simpleDualMeasure` relative to `refMeasure` for any
`IsSimpleDualRate ℱ T η`:
$$D_{\mathrm{KL}}(Q \parallel \hat{\mathbb{P}})
  = \frac{1}{2}\mathbb{E}_Q\bigl[\langle \eta \rangle_T\bigr] < \infty.$$ -/
theorem klDiv_simpleDualMeasure_refMeasure {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) (μ S₀ : ℝ) (T : ℝ≥0)
    {η : ℝ≥0 → Ω → ℝ} (hη : IsSimpleDualRate ℱ T η) :
    klDiv (simpleDualMeasure hW hWc μ S₀ T η) (refMeasure hW μ S₀ T) ≠ ∞ ∧
      (klDiv (simpleDualMeasure hW hWc μ S₀ T η) (refMeasure hW μ S₀ T)).toReal =
        (1 / 2 : ℝ) * ∫ ω, itoQuadVar η T ω ∂(simpleDualMeasure hW hWc μ S₀ T η) := by
  let R := refMeasure hW μ S₀ T
  let Q := simpleDualMeasure hW hWc μ S₀ T η
  have : IsProbabilityMeasure R := isProbabilityMeasure_refMeasure hW hWc μ S₀ T
  obtain ⟨hQ_prob, hQR, _, _, _, hWQ_bm, _⟩ :=
    isFilteredPreBrownianReal_simpleDualMeasure_of_isSimpleDualRate hW hWc μ S₀ T hη
  obtain ⟨K, hK, hKb⟩ := hη.exists_abs_le
  have hη_biQ : BrownianIntegrable ℱ Q η := hη.brownianIntegrable
  have hcQ : ∀ᵐ ω ∂Q, Continuous fun t ↦ simpleDualBrownian μ S₀ W T η t ω :=
    .of_forall fun ω ↦ continuous_simpleDualBrownian μ S₀ (fun s _ ω' ↦ hKb s ω')
      (fun ω' ↦ (hη_biQ.isStronglyPredictable.mono ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const) |>.aestronglyMeasurable) (hWc ω)
  have hI_int : Integrable (hWQ_bm.itoIntegral η T) Q :=
    (hWQ_bm.memLp_itoIntegral hcQ hη_biQ T).integrable one_le_two
  have hqv_int : Integrable (itoQuadVar η T) Q := by
    have hsm : StronglyMeasurable (itoQuadVar η T) :=
      ((isStronglyPredictable_itoQuadVar hη.isStronglyPredictable).stronglyAdapted T).mono (ℱ.le T)
    refine Integrable.of_bound hsm.aestronglyMeasurable (K ^ 2 * (T : ℝ)) (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (itoQuadVar_nonneg η T ω), itoQuadVar_apply]
    calc ∫ s in Ioc 0 T, (η s ω) ^ 2 ∂nnvolume
        ≤ ∫ _ in Ioc 0 T, K ^ 2 ∂nnvolume :=
          setIntegral_mono_on
            (by
              have hmeas : AEStronglyMeasurable (fun s ↦ (η s ω) ^ 2)
                  (nnvolume.restrict (Ioc 0 T)) :=
                (((hη.isStronglyPredictable.mono ℱ.predictable_le_prod).measurable.comp
                  (measurable_id.prodMk measurable_const)).pow_const 2).aestronglyMeasurable
              exact IntegrableOn.of_bound (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
                hmeas (K ^ 2) ((ae_restrict_mem measurableSet_Ioc).mono fun s _ ↦ by
                  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
                  exact pow_le_pow_left₀ (abs_nonneg _) (hKb s ω) 2))
            (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top))
            measurableSet_Ioc fun s _ ↦ by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hKb s ω) 2
      _ = K ^ 2 * (T : ℝ) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
            ENNReal.coe_toReal, mul_comm]
  have hllr_ae := (llr_simpleDualMeasure_refMeasure_ae_eq hW hWc μ S₀ T hη).2
  have hllr_int : Integrable (llr Q R) Q :=
    (hI_int.add (hqv_int.const_mul (1 / 2 : ℝ))).congr hllr_ae.symm
  have hne_top : klDiv Q R ≠ ∞ := klDiv_ne_top hQR hllr_int
  refine ⟨hne_top, ?_⟩
  rw [toReal_klDiv_of_measure_eq hQR (by simp only [measure_univ]),
    integral_congr_ae hllr_ae, integral_add hI_int (hqv_int.const_mul (1 / 2 : ℝ)),
    hWQ_bm.integral_itoIntegral_eq_zero hcQ hη_biQ T, zero_add, integral_const_mul]

/-- Every `simpleDualMeasure` induced by `IsSimpleDualRate ℱ T η` belongs to the dual
admissible measure class `IsDualAdmissibleMeasure hW μ S₀ T`. -/
theorem isDualAdmissibleMeasure_simpleDualMeasure {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) (μ S₀ : ℝ) (T : ℝ≥0)
    {η : ℝ≥0 → Ω → ℝ} (hη : IsSimpleDualRate ℱ T η) :
    IsDualAdmissibleMeasure hW μ S₀ T (simpleDualMeasure hW hWc μ S₀ T η) := by
  obtain ⟨hQ, hQR, hRQ, _, _, _, _⟩ :=
    isFilteredPreBrownianReal_simpleDualMeasure_of_isSimpleDualRate hW hWc μ S₀ T hη
  rw [isDualAdmissibleMeasure_iff]
  exact ⟨hQ, hQR, hRQ, (klDiv_simpleDualMeasure_refMeasure hW hWc μ S₀ T hη).1⟩

end SimpleDualProps

end Papers.arxiv_2509_25472

end

