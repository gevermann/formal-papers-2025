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

public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess.Basic
public import Papers.arxiv_2509_25472.HitsudaGirsanov

import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
import PaperLib.Probability.StochasticCalculus.Novikov
import PaperLib.Probability.StochasticCalculus.StochasticExpSDE
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Process.StochasticInterval

/-!
# One-Dimensional Continuous Itô-Process Calculus Helpers

This module provides paper-local one-dimensional continuous Brownian Itô-process algebra
(`isItoProcess_smul`, `isItoProcess_sub`, `isItoProcess_congr`, `isItoProcess_sq`,
`isItoProcess_mul`, `isItoProcess_of_integral`, `isItoProcess_det_cut`), Itô-process realizations
for the Ornstein–Uhlenbeck price and centered increment processes, and a partitioned subinterval
Novikov martingale criterion used across the Riccati–Itô factorization and dual measure arguments
for `arXiv:2509.25472`.

## Main declarations

* `Papers.«arxiv-2509.25472».isItoProcess_smul`,
  `Papers.«arxiv-2509.25472».isItoProcess_sub`,
  `Papers.«arxiv-2509.25472».isItoProcess_congr`,
  `Papers.«arxiv-2509.25472».isItoProcess_sq`,
  `Papers.«arxiv-2509.25472».isItoProcess_mul`,
  `Papers.«arxiv-2509.25472».isItoProcess_of_integral`,
  `Papers.«arxiv-2509.25472».isItoProcess_det_cut`: algebraic and time-dependent calculus rules
  for `ProbabilityTheory.IsItoProcess`.
* `Papers.«arxiv-2509.25472».isItoProcess_ouStockPrice`,
  `Papers.«arxiv-2509.25472».isItoProcess_ouCenteredPrice`: canonical Itô-process structures for
  `ouStockPrice` and `ouCenteredPrice`.
* `Papers.«arxiv-2509.25472».martingale_stochasticExp_min_of_subinterval_novikov`: global
  horizon-stopped Novikov martingale theorem from uniform small-step exponential square
  integrability.

## Source correspondence

* Technical stochastic-calculus infrastructure supporting Section 2 of
  `arxiv.tex`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2509_25472

section ItoCalculus

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Equality between Lebesgue integral over `(0, t]` wrt `nnvolume` and real interval integral on
`0..t`. -/
theorem setIntegral_Ioc_nnvolume_eq_intervalIntegral_real (t : ℝ≥0) (f : ℝ → ℝ) :
    (∫ s in Ioc 0 t, f (s : ℝ) ∂nnvolume) = ∫ u in (0 : ℝ)..(t : ℝ), f u := by
  have hsub : Set.Ici (0 : ℝ) ∩ Set.Ioc (0 : ℝ) t = Set.Ioc (0 : ℝ) t :=
    Set.inter_eq_right.mpr fun u (hu : u ∈ Set.Ioc (0 : ℝ) t) ↦ Set.mem_Ici.mpr hu.1.le
  have hmap : (nnvolume.restrict (Ioc 0 t)).map ((↑) : ℝ≥0 → ℝ) =
      volume.restrict (Ioc (0 : ℝ) t) := by
    rw [nnvolume_def, ← NNReal.comap_volume_restrict_Ioc,
      NNReal.isClosedEmbedding_coe.measurableEmbedding.map_comap, NNReal.range_coe,
      Measure.restrict_restrict measurableSet_Ici, hsub]
  by_cases hint : IntegrableOn f (Ioc (0 : ℝ) t) volume
  · rw [intervalIntegral.integral_of_le t.coe_nonneg, ← hmap,
      integral_map NNReal.continuous_coe.measurable.aemeasurable
        (by rw [hmap]; exact hint.aestronglyMeasurable)]
  · have hnot : ¬ IntegrableOn (fun s : ℝ≥0 ↦ f (s : ℝ)) (Ioc 0 t) nnvolume := fun h ↦
      hint (by
        rw [IntegrableOn, ← hmap]
        exact NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff.mpr h)
    rw [intervalIntegral.integral_of_le t.coe_nonneg, integral_undef hnot, integral_undef hint]

/-- Cutoff at a deterministic horizon `T` preserves `IsStronglyPredictable`. -/
theorem isStronglyPredictable_ite_le_const {ℱ : Filtration ℝ≥0 mΩ} (T : ℝ≥0)
    {μ : ℝ≥0 → Ω → ℝ} (hμ : IsStronglyPredictable ℱ μ) :
    IsStronglyPredictable ℱ (fun t ω ↦ if t ≤ T then μ t ω else 0) := by
  classical
  simpa only [Function.const_apply, WithTop.coe_le_coe] using
    (hμ.ite_le (isStoppingTime_const ℱ T) :
      IsStronglyPredictable ℱ (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ T then μ t ω else 0))

/-- Any strongly adapted process with everywhere continuous sample paths belongs to
`LocallyBrownianIntegrable`. -/
theorem locallyBrownianIntegrable_of_continuous {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {σ : ℝ≥0 → Ω → ℝ} (hadp : StronglyAdapted ℱ σ)
    (hcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ σ t ω) :
    LocallyBrownianIntegrable ℱ P σ := by
  refine ⟨hadp.isStronglyPredictable_of_continuous hcont, .of_forall fun ω T ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ≥0) T) (hcont ω).continuousOn
  have : IsFiniteMeasure (nnvolume.restrict (Ioc 0 T)) :=
    ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  exact MemLp.of_bound ((hcont ω).measurable.aestronglyMeasurable) C
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ hC s ⟨bot_le, hs.2⟩)

/-- Every continuous function on `ℝ≥0` is integrable on `Ioc 0 T` with respect to `nnvolume`. -/
theorem integrableOn_Ioc_of_continuous {f : ℝ≥0 → ℝ} (hf : Continuous f) (T : ℝ≥0) :
    IntegrableOn f (Ioc 0 T) nnvolume := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ≥0) T) hf.continuousOn
  exact IntegrableOn.of_bound (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
    hf.aestronglyMeasurable C
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ hC s ⟨bot_le, hs.2⟩)

/-- Scalar multiple of an `IsItoProcess`. -/
theorem isItoProcess_smul {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {X μ σ : ℝ≥0 → Ω → ℝ} (hX : IsItoProcess ℱ W P X μ σ) (c : ℝ) :
    IsItoProcess ℱ W P (fun t ω ↦ c * X t ω) (fun t ω ↦ c * μ t ω)
      (fun t ω ↦ c * σ t ω) := by
  have hW := hX.isFilteredPreBrownian
  refine ⟨hW, hX.ae_continuous_W, hX.isStronglyPredictable_X.const_mul c,
    hX.ae_continuous_X.mono fun _ hc ↦ continuous_const.mul hc,
    hX.stronglyPredictable_drift.const_mul c,
    hX.ae_integrableOn_drift.mono fun _ hi T ↦ (hi T).const_mul c,
    hX.locallyBrownianIntegrable_diff.const_mul c, ?_⟩
  filter_upwards [hX.eq_indist, hX.ae_integrableOn_drift,
    hW.localItoIntegral_const_mul_indist hX.ae_continuous_W c
      hX.locallyBrownianIntegrable_diff] with ω heq _ hmul t
  rw [heq t, integral_const_mul, hmul t]
  ring

/-- Difference of two `IsItoProcess` instances driven by the same `(ℱ, W, P)`. -/
theorem isItoProcess_sub {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {X₁ μ₁ σ₁ X₂ μ₂ σ₂ : ℝ≥0 → Ω → ℝ}
    (h₁ : IsItoProcess ℱ W P X₁ μ₁ σ₁) (h₂ : IsItoProcess ℱ W P X₂ μ₂ σ₂) :
    IsItoProcess ℱ W P (X₁ - X₂) (μ₁ - μ₂) (σ₁ - σ₂) := by
  have hneg := isItoProcess_smul h₂ (-1)
  have hsum := h₁.add hneg
  have hX : X₁ + (fun t ω ↦ (-1 : ℝ) * X₂ t ω) = X₁ - X₂ := by ext t ω; simp [sub_eq_add_neg]
  have hμ : μ₁ + (fun t ω ↦ (-1 : ℝ) * μ₂ t ω) = μ₁ - μ₂ := by ext t ω; simp [sub_eq_add_neg]
  have hσ : σ₁ + (fun t ω ↦ (-1 : ℝ) * σ₂ t ω) = σ₁ - σ₂ := by ext t ω; simp [sub_eq_add_neg]
  rwa [hX, hμ, hσ] at hsum

/-- Congruence of drift and diffusion for `IsItoProcess`. -/
theorem isItoProcess_congr {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {X μ₁ σ₁ μ₂ σ₂ : ℝ≥0 → Ω → ℝ} (hX : IsItoProcess ℱ W P X μ₁ σ₁)
    (hμ₂_pred : IsStronglyPredictable ℱ μ₂) (hσ₂_pred : IsStronglyPredictable ℱ σ₂)
    (hμ_eq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, μ₁ t ω = μ₂ t ω)
    (hσ_eq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, σ₁ t ω = σ₂ t ω) :
    IsItoProcess ℱ W P X μ₂ σ₂ := by
  have hW := hX.isFilteredPreBrownian
  have hμ₂_int : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, IntegrableOn (fun s ↦ μ₂ s ω) (Ioc 0 T) nnvolume := by
    filter_upwards [hX.ae_integrableOn_drift, hμ_eq] with ω hi heq T
    exact (hi T).congr_fun (fun s _ ↦ heq s) measurableSet_Ioc
  have hσ₂_loc : LocallyBrownianIntegrable ℱ P σ₂ :=
    hX.locallyBrownianIntegrable_diff.congr hσ₂_pred
      (hσ_eq.mono fun ω hω _ ↦ .of_forall fun s ↦ hω s)
  have hito_eq : hW.localItoIntegral σ₁ ≡ᵐ[P] hW.localItoIntegral σ₂ :=
    hW.localItoIntegral_congr_indist hX.ae_continuous_W hX.locallyBrownianIntegrable_diff hσ₂_pred
      (fun _ ↦ hσ_eq.mono fun ω hω ↦ .of_forall fun s ↦ hω s)
  refine ⟨hW, hX.ae_continuous_W, hX.isStronglyPredictable_X, hX.ae_continuous_X,
    hμ₂_pred, hμ₂_int, hσ₂_loc, ?_⟩
  filter_upwards [hX.eq_indist, hμ_eq, hito_eq] with ω heq hm hi t
  rw [heq t, hi t]
  congr 2
  exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ hm s

/-- Itô formula for the square `X ^ 2` of a continuous Itô process. -/
theorem isItoProcess_sq {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {X μ σ : ℝ≥0 → Ω → ℝ} (hX : IsItoProcess ℱ W P X μ σ) :
    IsItoProcess ℱ W P (fun t ω ↦ (X t ω) ^ 2)
      (fun t ω ↦ 2 * X t ω * μ t ω + (σ t ω) ^ 2)
      (fun t ω ↦ 2 * X t ω * σ t ω) := by
  have hcomp := hX.comp_contDiff (show ContDiff ℝ 2 (fun x : ℝ ↦ x ^ 2) by
    simpa only [id_eq] using (contDiff_id (𝕜 := ℝ) (E := ℝ)).pow 2)
  have hd1 : (deriv fun x : ℝ ↦ x ^ 2) = fun x : ℝ ↦ 2 * x := by
    ext x; simp [pow_one, mul_comm]
  have hd2 : (deriv (deriv fun x : ℝ ↦ x ^ 2)) = fun _ : ℝ ↦ (2 : ℝ) := by
    rw [hd1]; ext x; simp
  have hμ_pred : IsStronglyPredictable ℱ (fun t ω ↦ 2 * X t ω * μ t ω + (σ t ω) ^ 2) :=
    ((hX.isStronglyPredictable_X.const_mul 2).mul hX.stronglyPredictable_drift).add
      (hX.locallyBrownianIntegrable_diff.isStronglyPredictable.pow 2)
  have hσ_pred : IsStronglyPredictable ℱ (fun t ω ↦ 2 * X t ω * σ t ω) :=
    (hX.isStronglyPredictable_X.const_mul 2).mul
      hX.locallyBrownianIntegrable_diff.isStronglyPredictable
  refine isItoProcess_congr hcomp hμ_pred hσ_pred (.of_forall fun ω t ↦ ?_)
    (.of_forall fun ω t ↦ ?_)
  · rw [hd2, hd1]; ring
  · rw [hd1]

/-- Itô integration-by-parts product rule `X₁ * X₂` for two continuous Itô processes. -/
theorem isItoProcess_mul {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {X₁ μ₁ σ₁ X₂ μ₂ σ₂ : ℝ≥0 → Ω → ℝ}
    (h₁ : IsItoProcess ℱ W P X₁ μ₁ σ₁) (h₂ : IsItoProcess ℱ W P X₂ μ₂ σ₂) :
    IsItoProcess ℱ W P (fun t ω ↦ X₁ t ω * X₂ t ω)
      (fun t ω ↦ X₁ t ω * μ₂ t ω + X₂ t ω * μ₁ t ω + σ₁ t ω * σ₂ t ω)
      (fun t ω ↦ X₁ t ω * σ₂ t ω + X₂ t ω * σ₁ t ω) := by
  have hpol := isItoProcess_smul
    (isItoProcess_sub (isItoProcess_sub (isItoProcess_sq (h₁.add h₂)) (isItoProcess_sq h₁))
      (isItoProcess_sq h₂)) (1 / 2 : ℝ)
  have hX_eq : (fun t ω ↦ (1 / 2 : ℝ) *
      ((((fun t ω ↦ ((X₁ + X₂) t ω) ^ 2) - fun t ω ↦ (X₁ t ω) ^ 2) -
        fun t ω ↦ (X₂ t ω) ^ 2) t ω)) = fun t ω ↦ X₁ t ω * X₂ t ω := by
    ext t ω; simp only [Pi.sub_apply, Pi.add_apply]; ring
  have hμ_pred : IsStronglyPredictable ℱ
      (fun t ω ↦ X₁ t ω * μ₂ t ω + X₂ t ω * μ₁ t ω + σ₁ t ω * σ₂ t ω) :=
    ((h₁.isStronglyPredictable_X.mul h₂.stronglyPredictable_drift).add
      (h₂.isStronglyPredictable_X.mul h₁.stronglyPredictable_drift)).add
      (h₁.locallyBrownianIntegrable_diff.isStronglyPredictable.mul
        h₂.locallyBrownianIntegrable_diff.isStronglyPredictable)
  have hσ_pred : IsStronglyPredictable ℱ
      (fun t ω ↦ X₁ t ω * σ₂ t ω + X₂ t ω * σ₁ t ω) :=
    (h₁.isStronglyPredictable_X.mul h₂.locallyBrownianIntegrable_diff.isStronglyPredictable).add
      (h₂.isStronglyPredictable_X.mul h₁.locallyBrownianIntegrable_diff.isStronglyPredictable)
  rw [hX_eq] at hpol
  refine isItoProcess_congr hpol hμ_pred hσ_pred (.of_forall fun ω t ↦ ?_)
    (.of_forall fun ω t ↦ ?_)
  · simp only [Pi.sub_apply, Pi.add_apply]; ring
  · simp only [Pi.sub_apply, Pi.add_apply]; ring

/-- Finite-variation continuous integral processes are `IsItoProcess` with zero diffusion. -/
theorem isItoProcess_of_integral {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    {X μ : ℝ≥0 → Ω → ℝ} (hXp : IsStronglyPredictable ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω) (hμp : IsStronglyPredictable ℱ μ)
    (hμi : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, IntegrableOn (fun s ↦ μ s ω) (Ioc 0 T) nnvolume)
    (hXeq : X ≡ᵐ[P] fun t ω ↦ X 0 ω + ∫ s in Ioc 0 t, μ s ω ∂nnvolume) :
    IsItoProcess ℱ W P X μ 0 := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  refine ⟨hW, hc, hXp, hXc, hμp, hμi,
    (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const, ?_⟩
  filter_upwards [hXeq, hW.localItoIntegral_zero_indist hc] with ω heq h0 t
  simp [heq t, h0 t]

/-- Deterministic `C¹` time-reversed function stopped at `T`, as a zero-diffusion `IsItoProcess`. -/
theorem isItoProcess_det_cut {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    (T : ℝ≥0) {f f' : ℝ → ℝ} (hf_cont : ContinuousOn f (Ici 0))
    (hf'_cont : ContinuousOn f' (Ici 0))
    (hderiv : ∀ u ∈ Ici (0 : ℝ), HasDerivAt f (f' u) u) :
    IsItoProcess ℱ W P (fun t _ ↦ f ((T : ℝ) - ((min t T : ℝ≥0) : ℝ)))
      (fun t _ ↦ if t ≤ T then -f' ((T : ℝ) - (t : ℝ)) else 0) 0 := by
  let X : ℝ≥0 → Ω → ℝ := fun t _ ↦ f ((T : ℝ) - ((min t T : ℝ≥0) : ℝ))
  let μ : ℝ≥0 → Ω → ℝ := fun t _ ↦ if t ≤ T then -f' ((T : ℝ) - (t : ℝ)) else 0
  have hXc : ∀ ω, Continuous fun t : ℝ≥0 ↦ X t ω := fun _ ↦ by
    refine hf_cont.comp_continuous (continuous_const.sub (NNReal.continuous_coe.comp
      (continuous_id.min continuous_const))) fun t ↦ ?_
    rw [mem_Ici, sub_nonneg, NNReal.coe_le_coe]
    exact min_le_right t T
  have hXp : IsStronglyPredictable ℱ X :=
    StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const) hXc
  have hf'_glob : Continuous fun x : ℝ ↦ f' (max 0 x) :=
    hf'_cont.comp_continuous (continuous_const.max continuous_id) fun _ ↦ le_max_left 0 _
  let μ₀ : ℝ≥0 → Ω → ℝ := fun t _ ↦ -f' (max 0 ((T : ℝ) - (t : ℝ)))
  have hμ₀ : IsStronglyPredictable ℱ μ₀ :=
    StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
      fun _ ↦ (hf'_glob.comp (continuous_const.sub NNReal.continuous_coe)).neg
  have hμ_eq : μ = fun t ω ↦ if t ≤ T then μ₀ t ω else 0 := by
    ext t ω; dsimp only [μ, μ₀]
    split_ifs with h
    · rw [max_eq_right (sub_nonneg.mpr (NNReal.coe_le_coe.mpr h))]
    · rfl
  have hμp : IsStronglyPredictable ℱ μ :=
    hμ_eq ▸ isStronglyPredictable_ite_le_const T hμ₀
  have hμi : ∀ᵐ ω ∂P, ∀ S : ℝ≥0, IntegrableOn (fun s ↦ μ s ω) (Ioc 0 S) nnvolume :=
    .of_forall fun ω S ↦ by
      have hμ₀_cont : Continuous fun s : ℝ≥0 ↦ -f' (max 0 ((T : ℝ) - (s : ℝ))) :=
        (hf'_glob.comp (continuous_const.sub NNReal.continuous_coe)).neg
      refine ((integrableOn_Ioc_of_continuous hμ₀_cont S).indicator
        (measurableSet_Iic (a := T))).congr_fun ?_ measurableSet_Ioc
      intro s _
      dsimp only [μ, μ₀]
      by_cases hs : s ≤ T
      · rw [indicator_of_mem hs, ite_eq_left hs,
          max_eq_right (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs))]
      · rw [indicator_of_notMem hs, ite_eq_right hs]
  refine isItoProcess_of_integral hW hc hXp (.of_forall hXc) hμp hμi (.of_forall fun ω t ↦ ?_)
  let r : ℝ≥0 := min t T
  have hrT : r ≤ T := min_le_right t T
  have hinter : Ioc (0 : ℝ≥0) t ∩ Iic T = Ioc 0 r := by
    ext s; simp only [mem_inter_iff, mem_Ioc, mem_Iic, r, le_min_iff]; tauto
  have hint_cut : (∫ s in Ioc 0 t, μ s ω ∂nnvolume) =
      ∫ s in Ioc 0 r, (-f' ((T : ℝ) - (s : ℝ))) ∂nnvolume := by
    have h1 : (∫ s in Ioc 0 t, μ s ω ∂nnvolume) =
        ∫ s in Ioc 0 t, (Iic T).indicator (fun u : ℝ≥0 ↦ -f' ((T : ℝ) - (u : ℝ))) s ∂nnvolume :=
      setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by
        dsimp only [μ]; by_cases hs : s ≤ T <;> simp [hs]
    rw [h1, setIntegral_indicator measurableSet_Iic, hinter]
  have hint_real : (∫ s in Ioc 0 r, (-f' ((T : ℝ) - (s : ℝ))) ∂nnvolume) =
      ∫ u in (0 : ℝ)..(r : ℝ), (-f' ((T : ℝ) - u)) :=
    setIntegral_Ioc_nnvolume_eq_intervalIntegral_real r (fun u ↦ -f' ((T : ℝ) - u))
  have hftc : ∫ u in (0 : ℝ)..(r : ℝ), (-f' ((T : ℝ) - u)) = f ((T : ℝ) - (r : ℝ)) - f T := by
    have hcont_g : ContinuousOn (fun u : ℝ ↦ f ((T : ℝ) - u)) (Icc 0 (r : ℝ)) := by
      refine hf_cont.comp (continuous_const.sub continuous_id).continuousOn fun u hu ↦ ?_
      rw [mem_Ici, sub_nonneg]
      exact hu.2.trans (NNReal.coe_le_coe.mpr hrT)
    have hderiv_g : ∀ u ∈ Ioo (0 : ℝ) (r : ℝ),
        HasDerivAt (fun x : ℝ ↦ f ((T : ℝ) - x)) (-f' ((T : ℝ) - u)) u := by
      intro u hu
      have huT : (T : ℝ) - u ∈ Ici (0 : ℝ) := by
        rw [mem_Ici, sub_nonneg]
        exact hu.2.le.trans (NNReal.coe_le_coe.mpr hrT)
      have hc1 : HasDerivAt (fun x : ℝ ↦ (T : ℝ) - x) (-1) u := by
        simpa using (hasDerivAt_id u).const_sub (T : ℝ)
      exact ((hderiv ((T : ℝ) - u) huT).comp u hc1).congr_deriv (mul_neg_one _)
    have hint_g : IntervalIntegrable (fun u : ℝ ↦ -f' ((T : ℝ) - u)) volume 0 (r : ℝ) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le r.coe_nonneg]
      have hint_base : IntegrableOn (fun u : ℝ ↦ -f' (max 0 ((T : ℝ) - u)))
          (Ioc 0 (r : ℝ)) volume :=
        ((hf'_glob.comp (continuous_const.sub
          continuous_id)).neg.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      refine hint_base.congr_fun (fun u hu ↦ ?_) measurableSet_Ioc
      dsimp only
      rw [max_eq_right (sub_nonneg.mpr (hu.2.trans (NNReal.coe_le_coe.mpr hrT)))]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      r.coe_nonneg hcont_g hderiv_g hint_g).trans (by simp)
  change X t ω = X 0 ω + ∫ s in Ioc 0 t, μ s ω ∂nnvolume
  rw [hint_cut, hint_real, hftc]
  dsimp only [X, r]
  have h0T : (0 : ℝ≥0) ≤ T := bot_le
  simp only [NNReal.coe_zero, min_eq_left h0T, sub_zero]
  ring

/-- `ouStockPrice μ S₀ W` is an `IsItoProcess` with drift `ouDrift μ S₀ W` and diffusion `1`. -/
theorem isItoProcess_ouStockPrice {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) (μ S₀ : ℝ) :
    IsItoProcess ℱ W P (ouStockPrice μ S₀ W) (ouDrift μ S₀ W) 1 := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hc : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω := .of_forall hWc
  have hW_adp : StronglyAdapted ℱ W := fun t ↦ (hW.adapted t).stronglyMeasurable
  have hWp : IsStronglyPredictable ℱ W := hW_adp.isStronglyPredictable_of_continuous hWc
  have hH_loc := locallyBrownianIntegrable_ouDrift hW hWc μ S₀
  have hconst : IsItoProcess ℱ W P (fun _ ω ↦ S₀ - W 0 ω) 0 0 :=
    IsItoProcess.const hW hc (stronglyMeasurable_const.sub (hW_adp 0))
  have hW_ito : IsItoProcess ℱ W P W 0 1 := IsItoProcess.of_brownian hW hc hWp
  have hint_eq (ω : Ω) (t : ℝ≥0) : (∫ s in Ioc 0 t, ouDrift μ S₀ W s ω ∂nnvolume) =
      ouStockPrice μ S₀ W t ω - S₀ - (W t ω - W 0 ω) := by
    have heq := ouStockPrice_eq_integral μ S₀ (hWc ω) t
    have hc1 : (∫ s in Ioc 0 t, ouDrift μ S₀ W s ω ∂nnvolume) =
        ∫ s in Ioc 0 t, (μ - ouStockPrice μ S₀ W s ω) ∂nnvolume :=
      setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ouDrift_apply μ S₀ W s ω
    linarith [heq, hc1]
  have hD_cont : ∀ ω, Continuous fun t : ℝ≥0 ↦ ∫ s in Ioc 0 t, ouDrift μ S₀ W s ω ∂nnvolume := by
    intro ω
    have heq : (fun t : ℝ≥0 ↦ ∫ s in Ioc 0 t, ouDrift μ S₀ W s ω ∂nnvolume) =
        fun t : ℝ≥0 ↦ ouStockPrice μ S₀ W t ω - S₀ - (W t ω - W 0 ω) :=
      funext (hint_eq ω)
    rw [heq]
    exact ((continuous_ouStockPrice μ S₀ (hWc ω)).sub continuous_const).sub
      ((hWc ω).sub continuous_const)
  have hD_adp : StronglyAdapted ℱ (fun t ω ↦ ∫ s in Ioc 0 t, ouDrift μ S₀ W s ω ∂nnvolume) := by
    intro t
    have heq : (fun ω ↦ ∫ s in Ioc 0 t, ouDrift μ S₀ W s ω ∂nnvolume) =
        fun ω ↦ ouStockPrice μ S₀ W t ω - S₀ - (W t ω - W 0 ω) :=
      funext fun ω ↦ hint_eq ω t
    dsimp only
    rw [heq]
    exact ((stronglyAdapted_ouStockPrice μ S₀ hW_adp hWc t).sub stronglyMeasurable_const).sub
      ((hW_adp t).sub ((hW_adp 0).mono (ℱ.mono bot_le)))
  have hD_ito : IsItoProcess ℱ W P (fun t ω ↦ ∫ s in Ioc 0 t, ouDrift μ S₀ W s ω ∂nnvolume)
      (ouDrift μ S₀ W) 0 :=
    isItoProcess_of_integral hW hc (hD_adp.isStronglyPredictable_of_continuous hD_cont)
      (.of_forall hD_cont) hH_loc.isStronglyPredictable hH_loc.ae_integrableOn
      (.of_forall fun ω t ↦ by simp)
  have hsum := (hconst.add hW_ito).add hD_ito
  have hX : (fun _ ω ↦ S₀ - W 0 ω) + W +
      (fun t ω ↦ ∫ s in Ioc 0 t, ouDrift μ S₀ W s ω ∂nnvolume) = ouStockPrice μ S₀ W := by
    ext t ω; simp only [Pi.add_apply]; linarith [hint_eq ω t]
  have hμ : (0 : ℝ≥0 → Ω → ℝ) + 0 + ouDrift μ S₀ W = ouDrift μ S₀ W := by ext t ω; simp
  have hσ : (0 : ℝ≥0 → Ω → ℝ) + 1 + 0 = 1 := by ext t ω; simp
  rwa [hX, hμ, hσ] at hsum

/-- `ouCenteredPrice μ S₀ W` is an `IsItoProcess` with drift `ouDrift μ S₀ W` and diffusion `1`. -/
theorem isItoProcess_ouCenteredPrice {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) (μ S₀ : ℝ) :
    IsItoProcess ℱ W P (ouCenteredPrice μ S₀ W) (ouDrift μ S₀ W) 1 := by
  have hc : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω := .of_forall hWc
  have hS := isItoProcess_ouStockPrice hW hWc μ S₀
  have h0 := IsItoProcess.const hW hc (ξ := fun _ ↦ S₀) stronglyMeasurable_const
  have hsub := isItoProcess_sub hS h0
  have hX : ouStockPrice μ S₀ W - (fun _ _ ↦ S₀) = ouCenteredPrice μ S₀ W := by
    ext t ω; simp only [Pi.sub_apply, ouCenteredPrice_apply]
  have hμ : ouDrift μ S₀ W - 0 = ouDrift μ S₀ W := by ext t ω; simp
  have hσ : (1 : ℝ≥0 → Ω → ℝ) - 0 = 1 := by ext t ω; simp
  rwa [hX, hμ, hσ] at hsub

/-- Horizon-stopped Novikov martingale theorem from uniform small-step exponential square
integrability: if `Δ > 0` satisfies `exp ((1 / 2) * ∫ s in Ioc a b, (H s ω) ^ 2) ∈ L¹(P)` on
every subinterval `(a, b] ⊆ (0, T]` with `b - a ≤ Δ`, then `t ↦ hW.stochasticExp H (min t T)` is
a true `(ℱ, P)`-martingale. -/
theorem martingale_stochasticExp_min_of_subinterval_novikov {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W H : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω) (hH : LocallyBrownianIntegrable ℱ P H)
    {T : ℝ≥0} {Δ : ℝ} (hΔ : 0 < Δ)
    (hstep : ∀ a b : ℝ≥0, a ≤ b → b ≤ T → (b : ℝ) - (a : ℝ) ≤ Δ →
      Integrable (fun ω ↦ Real.exp ((1 / 2 : ℝ) * ∫ s in Ioc a b, (H s ω) ^ 2 ∂nnvolume)) P) :
    Martingale (fun t ↦ hW.stochasticExp H (min t T)) ℱ P := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  rw [hW.martingale_stochasticExp_min_iff_integral_eq_one hc hH T]
  obtain ⟨N, hN⟩ := exists_nat_gt ((T : ℝ) / Δ)
  let τ : ℕ → ℝ≥0 := fun k ↦ (k : ℝ≥0) * T / (N + 1 : ℝ≥0)
  have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hN_nn : (0 : ℝ≥0) < N + 1 := by positivity
  have hτ_zero : τ 0 = 0 := by simp [τ]
  have hτ_last : τ (N + 1) = T := by
    dsimp only [τ]; push_cast; exact mul_div_cancel_left₀ T hN_nn.ne'
  have hτ_mono : Monotone τ := fun _ _ hij ↦
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) zero_le) hN_nn.le
  have hτ_le_T : ∀ k ≤ N + 1, τ k ≤ T := fun k hk ↦ hτ_last ▸ hτ_mono hk
  have hstep_le (k : ℕ) : (τ (k + 1) : ℝ) - (τ k : ℝ) ≤ Δ := by
    have hdiff : (τ (k + 1) : ℝ) - (τ k : ℝ) = (T : ℝ) / ((N : ℝ) + 1) := by
      dsimp only [τ]; push_cast; ring
    rw [hdiff, div_le_iff₀ hN_pos]
    have hT_lt : (T : ℝ) < (N : ℝ) * Δ := (div_lt_iff₀ hΔ).mp hN
    linarith
  have hind : ∀ k ≤ N + 1, ∫ ω, hW.stochasticExp H (τ k) ω ∂P = 1 := by
    intro k hk
    induction k with
    | zero =>
      rw [hτ_zero, integral_congr_ae (hW.stochasticExp_zero_time_ae_eq hc hH)]
      simp
    | succ k ih =>
      have hk_le : τ k ≤ τ (k + 1) := hτ_mono (Nat.le_succ k)
      have hk1_T : τ (k + 1) ≤ T := hτ_le_T (k + 1) hk
      let Hk : ℝ≥0 → Ω → ℝ := fun s ω ↦ if s ≤ τ k then H s ω else 0
      let Dk : ℝ≥0 → Ω → ℝ := fun s ω ↦ if s ∈ Ioc (τ k) (τ (k + 1)) then H s ω else 0
      have hHk_loc : LocallyBrownianIntegrable ℱ P Hk :=
        isStronglyPredictable_ite_le_const (τ k) hH.isStronglyPredictable |> fun hp ↦
          (hH.ite_le (isStoppingTime_const ℱ (τ k))).congr hp
            (.of_forall fun _ _ ↦ .of_forall fun _ ↦ by
              dsimp only [Hk]; simp only [WithTop.coe_le_coe])
      have hH_cut : LocallyBrownianIntegrable ℱ P
          (fun s ω ↦ if s ≤ τ (k + 1) then H s ω else 0) :=
        (hH.ite_le (isStoppingTime_const ℱ (τ (k + 1)))).congr
          (isStronglyPredictable_ite_le_const (τ (k + 1)) hH.isStronglyPredictable)
          (.of_forall fun _ _ ↦ .of_forall fun _ ↦ by
            simp only [WithTop.coe_le_coe])
      have hDk_eq : Dk = (fun s ω ↦ if s ≤ τ (k + 1) then H s ω else 0) - Hk := by
        ext s ω; change Dk s ω = _ - Hk s ω
        dsimp only [Dk, Hk]
        by_cases h1 : s ≤ τ k
        · have h2 : s ≤ τ (k + 1) := h1.trans hk_le
          have hnot : s ∉ Set.Ioc (τ k) (τ (k + 1)) := fun h ↦ h.1.not_ge h1
          rw [ite_eq_left h1, ite_eq_left h2, ite_eq_right hnot, sub_self]
        · have hlt : τ k < s := lt_of_not_ge h1
          by_cases h2 : s ≤ τ (k + 1)
          · rw [ite_eq_left ⟨hlt, h2⟩, ite_eq_left h2, ite_eq_right h1, sub_zero]
          · have hnot : s ∉ Set.Ioc (τ k) (τ (k + 1)) := fun h ↦ h2 h.2
            rw [ite_eq_right hnot, ite_eq_right h2, ite_eq_right h1, sub_self]
      have hDk_loc : LocallyBrownianIntegrable ℱ P Dk := hDk_eq ▸ hH_cut.sub hHk_loc
      have hsum_eq : Hk + Dk = fun s ω ↦ if s ≤ τ (k + 1) then H s ω else 0 := by
        rw [hDk_eq]; ext s ω; simp
      have hcov_zero (ω : Ω) : itoCovariation Hk Dk (τ (k + 1)) ω = 0 := by
        rw [itoCovariation_apply]
        refine setIntegral_eq_zero_of_forall_eq_zero fun s _ ↦ ?_
        change Hk s ω * Dk s ω = 0
        dsimp only [Hk, Dk]
        by_cases hs : s ≤ τ k
        · have hnot : s ∉ Set.Ioc (τ k) (τ (k + 1)) := fun h ↦ h.1.not_ge hs
          rw [ite_eq_right hnot, mul_zero]
        · rw [ite_eq_right hs, zero_mul]
      have hDk_nov : Integrable (fun ω ↦ Real.exp ((1 / 2) * itoQuadVar Dk (τ (k + 1)) ω)) P := by
        have hqv_eq : ∀ᵐ ω ∂P, itoQuadVar Dk (τ (k + 1)) ω =
            ∫ s in Ioc (τ k) (τ (k + 1)), (H s ω) ^ 2 ∂nnvolume := by
          filter_upwards [hH.ae_integrableOn_sq] with ω hsq
          have h0k : (0 : ℝ≥0) ≤ τ k := bot_le
          have hun : Ioc 0 (τ k) ∪ Ioc (τ k) (τ (k + 1)) = Ioc 0 (τ (k + 1)) :=
            Ioc_union_Ioc_eq_Ioc h0k hk_le
          have hint_full : IntegrableOn (fun s ↦ (H s ω) ^ 2) (Ioc 0 (τ (k + 1))) nnvolume :=
            hsq (τ (k + 1))
          have h1 : IntegrableOn (fun s ↦ (Dk s ω) ^ 2) (Ioc 0 (τ k)) nnvolume :=
            (integrableOn_zero (μ := nnvolume)).congr_fun (fun s hs ↦ by
              dsimp only [Dk]
              rw [ite_eq_right (fun h : s ∈ Ioc (τ k) (τ (k + 1)) ↦ hs.2.not_gt h.1), sq,
                mul_zero]) measurableSet_Ioc
          have h2 : IntegrableOn (fun s ↦ (Dk s ω) ^ 2) (Ioc (τ k) (τ (k + 1))) nnvolume :=
            (hint_full.mono_set (Ioc_subset_Ioc_left h0k)).congr_fun (fun s hs ↦ by
              dsimp only [Dk]; rw [ite_eq_left hs]) measurableSet_Ioc
          rw [itoQuadVar_apply, ← hun,
            setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc h1 h2]
          have hz : ∫ s in Ioc 0 (τ k), (Dk s ω) ^ 2 ∂nnvolume = 0 :=
            setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
              dsimp only [Dk]
              rw [ite_eq_right (fun h : s ∈ Ioc (τ k) (τ (k + 1)) ↦ hs.2.not_gt h.1), sq, mul_zero]
          have heq2 : ∫ s in Ioc (τ k) (τ (k + 1)), (Dk s ω) ^ 2 ∂nnvolume =
              ∫ s in Ioc (τ k) (τ (k + 1)), (H s ω) ^ 2 ∂nnvolume :=
            setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
              dsimp only [Dk]; rw [ite_eq_left hs]
          rw [hz, zero_add, heq2]
        exact (hstep (τ k) (τ (k + 1)) hk_le hk1_T (hstep_le k)).congr
          (hqv_eq.mono fun ω hω ↦ by simp only [hω])
      have hDk_mart := hW.martingale_stochasticExp_min_of_novikov hc hDk_loc hDk_nov
      have hDk_zero : hW.stochasticExp Dk (τ k) =ᵐ[P] 1 := by
        have hI0 : hW.localItoIntegral Dk (τ k) =ᵐ[P] 0 := by
          filter_upwards [hW.localItoIntegral_eq_zero_on_event_ae hc hDk_loc (τ k)] with ω hω
          exact hω fun s hs ↦ by
            dsimp only [Dk]; exact ite_eq_right fun h ↦ hs.2.not_gt h.1
        have hQ0 (ω : Ω) : itoQuadVar Dk (τ k) ω = 0 := by
          rw [itoQuadVar_apply]
          refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
          dsimp only [Dk]; rw [ite_eq_right fun h ↦ hs.2.not_gt h.1, sq, mul_zero]
        filter_upwards [hI0] with ω hω
        rw [hW.stochasticExp_apply, hω, hQ0 ω]; simp
      have hDk_ce : P[hW.stochasticExp Dk (τ (k + 1)) | ℱ (τ k)] =ᵐ[P] 1 := by
        have hm := hDk_mart.condExp_ae_eq hk_le
        simp only [min_self, min_eq_left hk_le] at hm
        exact hm.trans hDk_zero
      have hprod_ae : hW.stochasticExp H (τ (k + 1)) =ᵐ[P]
          fun ω ↦ hW.stochasticExp H (τ k) ω * hW.stochasticExp Dk (τ (k + 1)) ω := by
        filter_upwards [(hW.stochasticExp_mul_indist hc hHk_loc hDk_loc).ae_eq_eval (τ (k + 1)),
          (hW.stoppedProcess_stochasticExp_indist hc hH
            (isStoppingTime_const ℱ (τ k))).ae_eq_eval (τ (k + 1)),
          (hW.stoppedProcess_stochasticExp_indist hc hH
            (isStoppingTime_const ℱ (τ (k + 1)))).ae_eq_eval (τ (k + 1))]
          with ω hmul hs_k hs_k1
        simp only [WithTop.coe_le_coe] at hs_k hs_k1
        have hk1_eq : stoppedProcess (hW.stochasticExp H)
            (fun _ ↦ (τ (k + 1) : WithTop ℝ≥0)) (τ (k + 1)) ω =
            hW.stochasticExp H (τ (k + 1)) ω :=
          stoppedProcess_eq_of_le le_rfl
        have hk_eq : stoppedProcess (hW.stochasticExp H)
            (fun _ ↦ (τ k : WithTop ℝ≥0)) (τ (k + 1)) ω = hW.stochasticExp H (τ k) ω :=
          stoppedProcess_eq_of_ge (WithTop.coe_le_coe.mpr hk_le)
        rw [← hk1_eq, hs_k1, ← hsum_eq, ← mul_one (hW.stochasticExp (Hk + Dk) (τ (k + 1)) ω),
          ← Real.exp_zero, ← hcov_zero ω, ← hmul, ← hs_k, hk_eq]
      have hZk_int : Integrable (hW.stochasticExp H (τ k)) P :=
        (hW.supermartingale_stochasticExp hc hH).integrable (τ k)
      have hZk1_int : Integrable (hW.stochasticExp H (τ (k + 1))) P :=
        (hW.supermartingale_stochasticExp hc hH).integrable (τ (k + 1))
      have hprod_int : Integrable (fun ω ↦ hW.stochasticExp H (τ k) ω *
          hW.stochasticExp Dk (τ (k + 1)) ω) P := hZk1_int.congr hprod_ae
      have hDk1_int : Integrable (hW.stochasticExp Dk (τ (k + 1))) P := by
        simpa only [min_self] using hDk_mart.integrable (τ (k + 1))
      have hZk_sm : StronglyMeasurable[ℱ (τ k)] (hW.stochasticExp H (τ k)) :=
        hW.stronglyAdapted_stochasticExp hH.isStronglyPredictable (τ k)
      have hpull := condExp_mul_of_stronglyMeasurable_left hZk_sm hprod_int hDk1_int
      rw [integral_congr_ae hprod_ae, ← integral_condExp (ℱ.le (τ k))]
      have hce_eq : P[fun ω ↦ hW.stochasticExp H (τ k) ω *
          hW.stochasticExp Dk (τ (k + 1)) ω | ℱ (τ k)] =ᵐ[P] hW.stochasticExp H (τ k) := by
        filter_upwards [hpull, hDk_ce] with ω hp h1
        have hp' : P[fun ω' ↦ hW.stochasticExp H (τ k) ω' *
            hW.stochasticExp Dk (τ (k + 1)) ω' | ℱ (τ k)] ω =
            hW.stochasticExp H (τ k) ω *
              P[hW.stochasticExp Dk (τ (k + 1)) | ℱ (τ k)] ω := hp
        rw [hp', h1, Pi.one_apply, mul_one]
      rw [integral_congr_ae hce_eq]
      exact ih (Nat.le_of_succ_le hk)
  simpa only [hτ_last] using hind (N + 1) le_rfl

end ItoCalculus

end Papers.arxiv_2509_25472

end
