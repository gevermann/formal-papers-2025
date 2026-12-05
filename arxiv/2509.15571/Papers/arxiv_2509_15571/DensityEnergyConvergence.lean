module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Elamvazhuthi, Sachin Shivakumar,
   "Uniform Sampling from the Reachable Set Using Optimal Transport", arXiv:2509.15571,
   https://arxiv.org/abs/2509.15571. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_15571.OptimizationProblems

import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Normed.Module.Ball.Retraction
import TauCeti.MeasureTheory.Function.Lp.Convolution
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Density-Energy Convergence Estimates for Mollified Approximations

This auxiliary module provides the analytic convergence estimates linking the mollified
$L^2$-density energy $\mathcal{F}_{\varepsilon,\delta}$ and the unmollified $L^2$-density energy
$\mathcal{F}_\varepsilon$ as the mollification bandwidth $\delta \to 0^+$:

* `integrable_mollifiedDensity_sq`: square integrability of $k_\delta * \mu$ against Lebesgue
  measure for every $\delta > 0$ and $\mu \in \mathcal{P}(\mathbb{R}^d)$.
* `l2DensityEnergy_le_liminf_mollifiedDensityEnergy`: weak lower semicontinuity estimate
  $\mathcal{F}_\varepsilon(\mu) \le \liminf_{n \to \infty}
  \mathcal{F}_{\varepsilon,\delta_n}(\mu_n)$ whenever $\mu_n \rightharpoonup \mu$ and $\mu$ is
  compactly supported, proved via radial retraction, compactly supported cutoffs, Fubini's theorem,
  uniform convergence $k_{\delta_n} * \psi_m \to \psi_m$, dominated convergence, and the
  Legendre–Fenchel dual characterization
  `MeasureTheory.Measure.sqDensityEnergy_eq_iSup_continuousMap`.
* `mollifiedDensityEnergy_le_l2DensityEnergy`: Young's $L^2$-convolution bound
  $\mathcal{F}_{\varepsilon,\delta}(\mu) \le \mathcal{F}_\varepsilon(\mu)$ via
  `TauCeti.convolutionLp`.

## Source correspondence

* Section III (`prop:gamma1` (iii)–(iv) density estimates):
  `l2DensityEnergy_le_liminf_mollifiedDensityEnergy`, `mollifiedDensityEnergy_le_l2DensityEnergy`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal Topology BoundedContinuousFunction Convolution

namespace Papers.arxiv_2509_15571

section ClosedBallHelpers

private lemma comap_closedBall_pushforward {d : ℕ} {K : Set (State d)} (R : ℝ)
    (hKR : K ⊆ Metric.closedBall (0 : State d) R) (μ : ProbabilityMeasure (State d))
    (hμK : (μ : Measure (State d)) Kᶜ = 0) :
    let B : Set (State d) := Metric.closedBall 0 R
    let μX : Measure ↥B := (μ : Measure (State d)).comap Subtype.val
    let νX : Measure ↥B := (volume.restrict B).comap Subtype.val
    IsFiniteMeasure μX ∧ IsFiniteMeasure νX ∧
      μX.map Subtype.val = (μ : Measure (State d)) ∧ νX.map Subtype.val = volume.restrict B := by
  let B : Set (State d) := Metric.closedBall 0 R
  have hB_mble : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hEmb : MeasurableEmbedding (Subtype.val : ↥B → State d) :=
    MeasurableEmbedding.subtype_coe hB_mble
  let μX : Measure ↥B := (μ : Measure (State d)).comap Subtype.val
  let νX : Measure ↥B := (volume.restrict B).comap Subtype.val
  have hμX_fin : IsFiniteMeasure μX := by
    refine ⟨?_⟩
    dsimp only [μX]
    rw [hEmb.comap_apply, image_univ, Subtype.range_coe_subtype]
    exact measure_lt_top _ _
  have hνX_fin : IsFiniteMeasure νX := by
    refine ⟨?_⟩
    dsimp only [νX]
    rw [hEmb.comap_apply, image_univ, Subtype.range_coe_subtype]
    exact lt_of_le_of_lt (Measure.restrict_apply_le _ _)
      (isCompact_closedBall (0 : State d) R).measure_lt_top
  have hμB : (μ : Measure (State d)) Bᶜ = 0 :=
    nonpos_iff_eq_zero.mp ((measure_mono (compl_subset_compl.mpr hKR)).trans_eq hμK)
  have hpush_μ : μX.map Subtype.val = (μ : Measure (State d)) := by
    ext s hs
    rw [Measure.map_apply continuous_subtype_val.measurable hs, hEmb.comap_apply,
      Subtype.image_preimage_coe]
    have hsub : (μ : Measure (State d)) (s \ B) = 0 :=
      nonpos_iff_eq_zero.mp ((measure_mono (Set.sdiff_subset_compl _ _)).trans_eq hμB)
    have hsum := measure_inter_add_sdiff s hB_mble (μ := (μ : Measure (State d)))
    rw [hsub, add_zero, inter_comm] at hsum
    exact hsum
  have hpush_ν : νX.map Subtype.val = volume.restrict B := by
    ext s hs
    dsimp only [νX]
    rw [Measure.map_apply continuous_subtype_val.measurable hs, hEmb.comap_apply,
      Subtype.image_preimage_coe, Measure.restrict_apply (hB_mble.inter hs),
      Measure.restrict_apply hs, inter_comm B s, inter_assoc, inter_self, inter_comm]
  exact ⟨hμX_fin, hνX_fin, hpush_μ, hpush_ν⟩

private lemma sqDensityEnergy_eq_sqDensityEnergy_closedBall {d : ℕ} {K : Set (State d)}
    {R : ℝ} (hR_nn : 0 ≤ R) (hKR : K ⊆ Metric.closedBall (0 : State d) R)
    (μ : ProbabilityMeasure (State d)) (hμK : (μ : Measure (State d)) Kᶜ = 0) :
    (μ : Measure (State d)).sqDensityEnergy volume =
      ((μ : Measure (State d)).comap
          (Subtype.val : ↥(Metric.closedBall (0 : State d) R) → _)).sqDensityEnergy
        ((volume.restrict (Metric.closedBall (0 : State d) R)).comap Subtype.val) := by
  let B : Set (State d) := Metric.closedBall 0 R
  let X := ↥B
  have hB_mble : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hEmb : MeasurableEmbedding (Subtype.val : X → State d) :=
    MeasurableEmbedding.subtype_coe hB_mble
  let μX : Measure X := (μ : Measure (State d)).comap Subtype.val
  let νX : Measure X := (volume.restrict B).comap Subtype.val
  obtain ⟨hμX_fin, hνX_fin, hpush_μ, hpush_ν⟩ := comap_closedBall_pushforward R hKR μ hμK
  have hmap_μX : μX.map Subtype.val = (μ : Measure (State d)) := hpush_μ
  have hmap_νX : νX.map Subtype.val = volume.restrict B := hpush_ν
  have hac_iff : (μ : Measure (State d)) ≪ volume ↔ μX ≪ νX := by
    constructor
    · intro hac s hs
      obtain ⟨t, hst, htm, ht0⟩ := exists_measurable_superset_of_null hs
      dsimp only [νX] at ht0
      rw [Measure.comap_apply _ hEmb.injective hEmb.measurableSet_image' _ htm,
        Measure.restrict_apply (hEmb.measurableSet_image.mpr htm),
        inter_eq_self_of_subset_left (Subtype.coe_image_subset _ _)] at ht0
      refine measure_mono_null hst ?_
      dsimp only [μX]
      rw [Measure.comap_apply _ hEmb.injective hEmb.measurableSet_image' _ htm]
      exact hac ht0
    · intro hac s hs
      obtain ⟨t, hst, htm, ht0⟩ := exists_measurable_superset_of_null hs
      refine measure_mono_null hst ?_
      rw [← hmap_μX, Measure.map_apply continuous_subtype_val.measurable htm]
      refine hac ?_
      dsimp only [νX]
      rw [Measure.comap_apply _ hEmb.injective hEmb.measurableSet_image' _
          (continuous_subtype_val.measurable htm),
        Measure.restrict_apply
          (hEmb.measurableSet_image.mpr (continuous_subtype_val.measurable htm)),
        Subtype.image_preimage_coe]
      exact nonpos_iff_eq_zero.mp
        ((measure_mono (Set.inter_subset_left.trans Set.inter_subset_right)).trans_eq ht0)
  by_cases hac : (μ : Measure (State d)) ≪ volume
  · have hacX : μX ≪ νX := hac_iff.mp hac
    rw [Measure.sqDensityEnergy_eq_lintegral hac, Measure.sqDensityEnergy_eq_lintegral hacX]
    let τ : C(State d, X) :=
      ⟨TauCeti.radialRetractionToClosedBall hR_nn,
        TauCeti.continuous_radialRetractionToClosedBall hR_nn⟩
    have hτ_val : ∀ x : X, τ x.1 = x := fun x ↦ Subtype.ext <| by
      dsimp only [τ, ContinuousMap.coe_mk]
      rw [TauCeti.coe_radialRetractionToClosedBall hR_nn,
        TauCeti.radialRetraction_of_norm_le
          (by simpa only [B, Metric.mem_closedBall, dist_zero_right] using x.2)]
    let g : State d → ℝ≥0∞ := B.indicator ((μX.rnDeriv νX) ∘ τ)
    have hg_meas : Measurable g :=
      ((μX.measurable_rnDeriv νX).comp τ.continuous.measurable).indicator hB_mble
    have hg_val : ∀ x : X, g x.1 = μX.rnDeriv νX x := fun x ↦ by simp [g, x.2, hτ_val x]
    have hwd_g : volume.withDensity g = (μ : Measure (State d)) := by
      ext s hs
      rw [withDensity_apply _ hs]
      nth_rw 1 [← hmap_μX]
      rw [Measure.map_apply continuous_subtype_val.measurable hs,
        ← μX.withDensity_rnDeriv_eq νX hacX,
        withDensity_apply _ (continuous_subtype_val.measurable hs)]
      have h1 : ∫⁻ x in Subtype.val ⁻¹' s, μX.rnDeriv νX x ∂νX =
          ∫⁻ z in s, g z ∂(νX.map Subtype.val) := by
        rw [← lintegral_indicator (continuous_subtype_val.measurable hs),
          ← lintegral_indicator hs,
          lintegral_map (hg_meas.indicator hs) continuous_subtype_val.measurable]
        refine lintegral_congr fun x ↦ ?_
        by_cases hx : x.1 ∈ s <;> simp [hx, hg_val x]
      rw [h1, hmap_νX, Measure.restrict_restrict hs, lintegral_indicator hB_mble,
        Measure.restrict_restrict hB_mble, ← lintegral_indicator (hB_mble.inter hs),
        ← lintegral_indicator (hs.inter hB_mble)]
      refine lintegral_congr fun z ↦ ?_
      by_cases hz1 : z ∈ B <;> by_cases hz2 : z ∈ s <;> simp [g, hz1, hz2]
    have hrn_eq : (μ : Measure (State d)).rnDeriv volume =ᵐ[volume] g := by
      rw [← hwd_g]; exact Measure.rnDeriv_withDensity volume hg_meas
    calc ∫⁻ x, ((μ : Measure (State d)).rnDeriv volume x) ^ 2
      _ = ∫⁻ x, (g x) ^ 2 := lintegral_congr_ae (hrn_eq.mono fun x hx ↦ congrArg (· ^ 2) hx)
      _ = ∫⁻ x, (B.indicator (fun z ↦ (g z) ^ 2)) x := by
          refine lintegral_congr fun z ↦ ?_
          by_cases hz : z ∈ B <;> simp [g, hz]
      _ = ∫⁻ x in B, (g x) ^ 2 := lintegral_indicator (f := fun z ↦ (g z) ^ 2) hB_mble
      _ = ∫⁻ x, (g x.1) ^ 2 ∂νX := by
          rw [← hpush_ν, lintegral_map (hg_meas.pow_const 2) continuous_subtype_val.measurable]
      _ = ∫⁻ x, (μX.rnDeriv νX x) ^ 2 ∂νX := lintegral_congr fun x ↦ by rw [hg_val x]
  · have hacX : ¬ μX ≪ νX := mt hac_iff.mpr hac
    rw [Measure.sqDensityEnergy_of_not_ac hac, Measure.sqDensityEnergy_of_not_ac hacX]

end ClosedBallHelpers

section MollifiedEstimates

private lemma mollifiedKernel_uniform_bound {d : ℕ} (k : SymmetricPositiveMollifier d)
    {δ : ℝ} (hδ : 0 < δ) : ∃ Mk, 0 ≤ Mk ∧ ∀ y : State d, ‖mollifiedKernel k δ y‖ ≤ Mk := by
  obtain ⟨M, hM_nn, hM⟩ := k.bounded
  refine ⟨δ ^ (-(d : ℤ)) * M, mul_nonneg (zpow_nonneg hδ.le _) hM_nn, fun y ↦ ?_⟩
  rw [Real.norm_of_nonneg (mollifiedKernel_nonneg k hδ y)]
  exact mul_le_mul_of_nonneg_left (hM _) (zpow_nonneg hδ.le _)

/-- The mollified density $k_\delta * \mu$ belongs to $L^2(\mathbb{R}^d)$ for every $\delta > 0$
and probability measure $\mu$. -/
theorem integrable_mollifiedDensity_sq {d : ℕ} (k : SymmetricPositiveMollifier d)
    {δ : ℝ} (hδ : 0 < δ) (μ : ProbabilityMeasure (State d)) :
    Integrable (fun y : State d ↦ (mollifiedDensity k δ μ y) ^ 2) := by
  obtain ⟨Mk, _, hbound⟩ := mollifiedKernel_uniform_bound k hδ
  have h_le_Mk : ∀ y : State d, mollifiedDensity k δ μ y ≤ Mk := fun y ↦ by
    calc mollifiedDensity k δ μ y
      _ = ∫ x, mollifiedKernel k δ (y - x) ∂(μ : Measure (State d)) := rfl
      _ ≤ ∫ _x, Mk ∂(μ : Measure (State d)) := by
          refine integral_mono_of_nonneg
            (Eventually.of_forall fun x ↦ mollifiedKernel_nonneg k hδ _)
            (integrable_const _) (Eventually.of_forall fun x ↦ ?_)
          exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm ▸ hbound _)
      _ = Mk := by simp
  have h_l1 : Integrable (fun y : State d ↦ mollifiedDensity k δ μ y) := by
    have hcont : Continuous (fun y : State d ↦ mollifiedDensity k δ μ y) :=
      (continuous_mollifiedDensity_of_measure k hδ).comp (continuous_const.prodMk continuous_id)
    have h_tonelli : ∫⁻ y : State d, ENNReal.ofReal (mollifiedDensity k δ μ y) = 1 := by
      have h_inner : ∀ y : State d, ENNReal.ofReal (mollifiedDensity k δ μ y) =
          ∫⁻ x : State d, ENNReal.ofReal (mollifiedKernel k δ (y - x))
            ∂(μ : Measure (State d)) := fun y ↦ by
        have hc : Continuous (fun x ↦ mollifiedKernel k δ (y - x)) :=
          (mollifiedKernel_continuous k δ).comp (continuous_const.sub continuous_id)
        have hi : Integrable (fun x ↦ mollifiedKernel k δ (y - x)) (μ : Measure (State d)) :=
          Integrable.of_bound hc.aestronglyMeasurable Mk (Eventually.of_forall fun x ↦ hbound _)
        exact ofReal_integral_eq_lintegral_ofReal hi
          (Eventually.of_forall fun x ↦ mollifiedKernel_nonneg k hδ _)
      simp_rw [h_inner]
      rw [lintegral_lintegral_swap]
      · have h_x : ∀ x : State d,
            ∫⁻ y : State d, ENNReal.ofReal (mollifiedKernel k δ (y - x)) = 1 := fun x ↦ by
          rw [lintegral_sub_right_eq_self (μ := volume)
              (fun y ↦ ENNReal.ofReal (mollifiedKernel k δ y)) x,
            ← ofReal_integral_eq_lintegral_ofReal (mollifiedKernel_integrable k hδ)
              (Eventually.of_forall fun y ↦ mollifiedKernel_nonneg k hδ y),
            integral_mollifiedKernel k hδ, ENNReal.ofReal_one]
        simp_rw [h_x]
        simp
      · exact ((mollifiedKernel_continuous k δ).comp
          (continuous_fst.sub continuous_snd)).measurable.ennreal_ofReal.aemeasurable
    refine ⟨hcont.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (fun y : State d ↦ ‖mollifiedDensity k δ μ y‖ₑ) =
        fun y ↦ ENNReal.ofReal (mollifiedDensity k δ μ y) := funext fun y ↦ by
      rw [Real.eNorm_eq_ofReal (mollifiedDensity_nonneg k hδ μ y)]
    rw [heq, h_tonelli]
    exact ENNReal.one_lt_top
  refine (h_l1.const_mul Mk).mono' ?_ ?_
  · exact ((continuous_mollifiedDensity_of_measure k hδ).comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable.pow 2
  · filter_upwards with y
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right (h_le_Mk y) (mollifiedDensity_nonneg k hδ μ y)

private lemma integrable_mollifiedDensity_mul_of_hasCompactSupport {d : ℕ}
    (k : SymmetricPositiveMollifier d) {δ : ℝ} (hδ : 0 < δ) (μ : ProbabilityMeasure (State d))
    {ψ : State d → ℝ} (hψ_cont : Continuous ψ) (hψ_supp : HasCompactSupport ψ) :
    Integrable (fun y : State d ↦ mollifiedDensity k δ μ y * ψ y) := by
  obtain ⟨Mk, _, hM⟩ := mollifiedKernel_uniform_bound k hδ
  have hbound : ∀ y : State d, mollifiedDensity k δ μ y ≤ Mk := fun y ↦ by
    calc mollifiedDensity k δ μ y
      _ = ∫ x, mollifiedKernel k δ (y - x) ∂(μ : Measure (State d)) := rfl
      _ ≤ ∫ _x, Mk ∂(μ : Measure (State d)) := by
          refine integral_mono_of_nonneg
            (Eventually.of_forall fun x ↦ mollifiedKernel_nonneg k hδ _)
            (integrable_const _) (Eventually.of_forall fun x ↦ ?_)
          exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm ▸ hM _)
      _ = Mk := by simp
  have hcont : Continuous (fun y : State d ↦ mollifiedDensity k δ μ y * ψ y) :=
    ((continuous_mollifiedDensity_of_measure k hδ).comp
      (continuous_const.prodMk continuous_id)).mul hψ_cont
  refine ((hψ_cont.integrable_of_hasCompactSupport hψ_supp).norm.const_mul Mk).mono'
    hcont.aestronglyMeasurable ?_
  filter_upwards with y
  rw [norm_mul, Real.norm_of_nonneg (mollifiedDensity_nonneg k hδ μ y)]
  exact mul_le_mul_of_nonneg_right (hbound y) (norm_nonneg _)

private lemma liminf_const_mul_ennreal {c a : ℝ≥0∞} (hc0 : c ≠ 0) (hc_top : c ≠ ⊤)
    {u : ℕ → ℝ≥0∞} (h : a ≤ liminf u atTop) :
    c * a ≤ liminf (fun n ↦ c * u n) atTop := by
  rw [le_liminf_iff]
  intro b hb
  have hlt : c⁻¹ * b < a := by
    have h1 : c⁻¹ * b < c⁻¹ * (c * a) :=
      ENNReal.mul_lt_mul_right (ENNReal.inv_ne_zero.mpr hc_top) (ENNReal.inv_ne_top.mpr hc0) hb
    rwa [← mul_assoc, ENNReal.inv_mul_cancel hc0 hc_top, one_mul] at h1
  filter_upwards [eventually_lt_of_lt_liminf (hlt.trans_le h)] with n hn
  have h1 : c * (c⁻¹ * b) < c * u n := ENNReal.mul_lt_mul_right hc0 hc_top hn
  rwa [← mul_assoc, ENNReal.mul_inv_cancel hc0 hc_top, one_mul] at h1

/-- Weak lower semicontinuity of `l2DensityEnergy` along mollified approximations `δ n → 0⁺`
and `μ_seq n → μ` narrowly when `μ` is compactly supported. -/
theorem l2DensityEnergy_le_liminf_mollifiedDensityEnergy {d : ℕ}
    (k : SymmetricPositiveMollifier d) {ε : ℝ} (hε : 0 < ε) {δ : ℕ → ℝ} (hδ_pos : ∀ n, 0 < δ n)
    (hδ_lim : Tendsto δ atTop (𝓝 0)) {K : Set (State d)} (hK : IsCompact K)
    {μ_seq : ℕ → ProbabilityMeasure (State d)} {μ : ProbabilityMeasure (State d)}
    (hμ_lim : Tendsto μ_seq atTop (𝓝 μ)) (hsupp : (μ : Measure (State d)) Kᶜ = 0) :
    l2DensityEnergy ε μ ≤
      liminf (fun n ↦ mollifiedDensityEnergy k ε (δ n) (μ_seq n)) atTop := by
  obtain ⟨R₀_raw, hR₀_raw⟩ := hK.isBounded.subset_closedBall (0 : State d)
  set R₀ : ℝ := max R₀_raw 1
  have hR₀_nn : 0 ≤ R₀ := by positivity
  have hKR₀ : K ⊆ Metric.closedBall (0 : State d) R₀ :=
    hR₀_raw.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  let B₀ : Set (State d) := Metric.closedBall 0 R₀
  let X := ↥B₀
  have : CompactSpace X := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 R₀)
  have : BorelSpace X := Subtype.borelSpace _
  have hB₀_mble : MeasurableSet B₀ := Metric.isClosed_closedBall.measurableSet
  let νX : Measure X := (volume.restrict B₀).comap Subtype.val
  let μX : Measure X := (μ : Measure (State d)).comap Subtype.val
  obtain ⟨hμX_fin, hνX_fin, hpush_μ, hpush_ν⟩ := comap_closedBall_pushforward R₀ hKR₀ μ hsupp
  let τ : C(State d, X) :=
    ⟨TauCeti.radialRetractionToClosedBall hR₀_nn,
      TauCeti.continuous_radialRetractionToClosedBall hR₀_nn⟩
  have hτ_val : ∀ x ∈ B₀, (τ x : State d) = x := fun x hx ↦ by
    dsimp only [τ, ContinuousMap.coe_mk]
    rw [TauCeti.coe_radialRetractionToClosedBall hR₀_nn,
      TauCeti.radialRetraction_of_norm_le
        (by simpa only [B₀, Metric.mem_closedBall, dist_zero_right] using hx)]
  have hsq_eq : (μ : Measure (State d)).sqDensityEnergy volume = μX.sqDensityEnergy νX :=
    sqDensityEnergy_eq_sqDensityEnergy_closedBall hR₀_nn hKR₀ μ hsupp
  rw [l2DensityEnergy_def]
  refine liminf_const_mul_ennreal (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hε).ne') ?_
  rw [hsq_eq, Measure.sqDensityEnergy_eq_iSup_continuousMap μX νX]
  refine iSup_le fun φ ↦ ?_
  let Φ : State d → ℝ := fun x ↦ φ (τ x)
  have hΦ_cont : Continuous Φ := φ.continuous.comp τ.continuous
  obtain ⟨Mφ_raw, hMφ_raw⟩ := isCompact_univ.exists_bound_of_continuousOn
    (φ.continuous.continuousOn)
  set Mφ : ℝ := max Mφ_raw 0
  have hMφ_nn : 0 ≤ Mφ := le_max_right _ _
  have hΦ_bdd : ∀ x : State d, |Φ x| ≤ Mφ := fun x ↦
    (hMφ_raw (τ x) (mem_univ _)).trans (le_max_left _ _)
  let χ : ℕ → State d → ℝ := fun m x ↦
    max 0 (min 1 (1 - ((m : ℝ) + 1) * (‖x‖ - R₀)))
  let ψ : ℕ → State d → ℝ := fun m x ↦ χ m x * Φ x
  have hχ_cont : ∀ m, Continuous (χ m) := fun m ↦
    continuous_const.max (continuous_const.min
      (continuous_const.sub (continuous_const.mul (continuous_norm.sub continuous_const))))
  have hχ_nonneg : ∀ m x, 0 ≤ χ m x := fun m x ↦ le_max_left _ _
  have hχ_le_one : ∀ m x, χ m x ≤ 1 := fun m x ↦ max_le zero_le_one (min_le_left _ _)
  have hχ_eq_one : ∀ m, ∀ x ∈ B₀, χ m x = 1 := fun m x hx ↦ by
    have hnorm : ‖x‖ ≤ R₀ := by simpa only [B₀, Metric.mem_closedBall, dist_zero_right] using hx
    have hge : 1 ≤ 1 - ((m : ℝ) + 1) * (‖x‖ - R₀) := by
      have : ((m : ℝ) + 1) * (‖x‖ - R₀) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hnorm)
      linarith
    simp only [χ, min_eq_left hge, max_eq_right zero_le_one]
  have hχ_zero_out : ∀ m x, R₀ + 1 ≤ ‖x‖ → χ m x = 0 := fun m x hx ↦ by
    have h1 : 1 ≤ ‖x‖ - R₀ := by linarith
    have hm : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hprod : 1 ≤ ((m : ℝ) + 1) * (‖x‖ - R₀) := by nlinarith
    have hle0 : 1 - ((m : ℝ) + 1) * (‖x‖ - R₀) ≤ 0 := by linarith
    exact max_eq_left ((min_le_right _ _).trans hle0)
  have hψ_cont : ∀ m, Continuous (ψ m) := fun m ↦ (hχ_cont m).mul hΦ_cont
  have hψ_supp : ∀ m, HasCompactSupport (ψ m) := fun m ↦ by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (R₀ + 1))
      fun x hx ↦ ?_
    by_contra hnot
    have hgt : R₀ + 1 < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hnot
    exact hx (by simp [ψ, hχ_zero_out m x hgt.le])
  have hψ_eq_on_B₀ : ∀ m, ∀ x ∈ B₀, ψ m x = Φ x := fun m x hx ↦ by
    simp [ψ, hχ_eq_one m x hx]
  have hψ_int_μ : ∀ m, ∫ x, ψ m x ∂(μ : Measure (State d)) = ∫ x, φ x ∂μX := fun m ↦ by
    rw [← hpush_μ, integral_map continuous_subtype_val.measurable.aemeasurable
      (hψ_cont m).aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [hψ_eq_on_B₀ m x.1 x.2]
    have hx : τ x.1 = x := Subtype.ext (hτ_val x.1 x.2)
    simp [Φ, hx]
  have hψ_sq_tend : Tendsto (fun m ↦ ∫ y : State d, (ψ m y) ^ 2) atTop
      (𝓝 (∫ x : X, (φ x) ^ 2 ∂νX)) := by
    have hlim_eq : ∫ x : X, (φ x) ^ 2 ∂νX = ∫ y : State d, (B₀.indicator Φ y) ^ 2 := by
      have h1 : (fun y : State d ↦ (B₀.indicator Φ y) ^ 2) =
          B₀.indicator (fun y ↦ (Φ y) ^ 2) := by
        ext y; by_cases hy : y ∈ B₀ <;> simp [hy]
      have hmap_νX : νX.map Subtype.val = volume.restrict B₀ := hpush_ν
      have hΦ_sq_cont : Continuous (fun y : State d ↦ Φ y ^ 2) := hΦ_cont.pow 2
      rw [h1, integral_indicator hB₀_mble, ← hmap_νX,
        integral_map continuous_subtype_val.measurable.aemeasurable
          hΦ_sq_cont.aestronglyMeasurable]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      have hx : τ x.1 = x := Subtype.ext (hτ_val x.1 x.2)
      simp [Φ, hx]
    rw [hlim_eq]
    have hdom_int : Integrable (fun y : State d ↦
        (Metric.closedBall (0 : State d) (R₀ + 1)).indicator (fun _ ↦ Mφ ^ 2) y) := by
      rw [integrable_indicator_iff Metric.isClosed_closedBall.measurableSet]
      exact integrableOn_const
        (hs := (isCompact_closedBall (0 : State d) (R₀ + 1)).measure_lt_top.ne)
    refine tendsto_integral_of_dominated_convergence
      (fun y ↦ (Metric.closedBall (0 : State d) (R₀ + 1)).indicator (fun _ ↦ Mφ ^ 2) y)
      (fun m ↦ ((hψ_cont m).pow 2).aestronglyMeasurable) hdom_int ?_ ?_
    · intro m
      filter_upwards with y
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      by_cases hy : y ∈ Metric.closedBall (0 : State d) (R₀ + 1)
      · rw [indicator_of_mem hy]
        have h1 : |ψ m y| ≤ Mφ := by
          rw [abs_mul, abs_of_nonneg (hχ_nonneg m y)]
          calc χ m y * |Φ y| ≤ 1 * Mφ :=
                mul_le_mul (hχ_le_one m y) (hΦ_bdd y) (abs_nonneg _) zero_le_one
            _ = Mφ := one_mul Mφ
        have := pow_le_pow_left₀ (abs_nonneg _) h1 2
        simpa [sq_abs] using this
      · have hgt : R₀ + 1 < ‖y‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
        rw [indicator_of_notMem hy]
        simp [ψ, hχ_zero_out m y hgt.le]
    · filter_upwards with y
      by_cases hy : y ∈ B₀
      · have hconst : (fun m ↦ (ψ m y) ^ 2) = fun _ ↦ (B₀.indicator Φ y) ^ 2 := funext fun m ↦ by
          rw [hψ_eq_on_B₀ m y hy, indicator_of_mem hy]
        rw [hconst]
        exact tendsto_const_nhds
      · rw [indicator_of_notMem hy, zero_pow two_ne_zero]
        have hgt : 0 < ‖y‖ - R₀ := by
          have : R₀ < ‖y‖ := by simpa [B₀, Metric.mem_closedBall, dist_zero_right] using hy
          linarith
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hgt
        have hev : ∀ᶠ m in atTop, (ψ m y) ^ 2 = 0 := by
          filter_upwards [eventually_ge_atTop N] with m hm
          have hm1 : 1 / ((m : ℝ) + 1) ≤ ‖y‖ - R₀ := by
            have hle : (N : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hm
            exact (one_div_le_one_div_of_le (by positivity) hle).trans hN.le
          have hprod : 1 ≤ ((m : ℝ) + 1) * (‖y‖ - R₀) := by
            rw [div_le_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)] at hm1
            linarith
          have hχ0 : χ m y = 0 :=
            max_eq_left ((min_le_right _ _).trans (by linarith))
          simp [ψ, hχ0]
        exact tendsto_const_nhds.congr' (hev.mono fun m hm ↦ hm.symm)
  have h_fixed_m : ∀ m : ℕ,
      ENNReal.ofReal (2 * ∫ x, φ x ∂μX - ∫ y : State d, (ψ m y) ^ 2) ≤
        liminf (fun n ↦
          ENNReal.ofReal (∫ y : State d, (mollifiedDensity k (δ n) (μ_seq n) y) ^ 2)) atTop := by
    intro m
    let ψm := ψ m
    have hψm_cont : Continuous ψm := hψ_cont m
    have hψm_supp : HasCompactSupport ψm := hψ_supp m
    have hψm_uc : UniformContinuous ψm := hψm_supp.uniformContinuous_of_continuous hψm_cont
    have hψm_bdd : ∀ y, |ψm y| ≤ Mφ := fun y ↦ by
      rw [abs_mul, abs_of_nonneg (hχ_nonneg m y)]
      calc χ m y * |Φ y| ≤ 1 * Mφ :=
            mul_le_mul (hχ_le_one m y) (hΦ_bdd y) (abs_nonneg _) zero_le_one
        _ = Mφ := one_mul Mφ
    let ψm_bcf : State d →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨ψm, hψm_cont⟩ (2 * Mφ)
      fun x y ↦ by
        dsimp only [ContinuousMap.coe_mk]
        rw [Real.dist_eq]
        exact (abs_sub _ _).trans (by linarith [hψm_bdd x, hψm_bdd y])
    obtain ⟨Rk_raw, hRk_raw⟩ := k.hasCompactSupport_toFun.isBounded.subset_closedBall (0 : State d)
    set Rk : ℝ := max Rk_raw 1 + 1
    have hRk_pos : 0 < Rk := by positivity
    have hsupp_k_ball : ∀ n,
        support (mollifiedKernel k (δ n)) ⊆ Metric.ball (0 : State d) (δ n * Rk) := by
      intro n z hz
      have hk_ne : (k : State d → ℝ) ((δ n)⁻¹ • z) ≠ 0 := by
        intro h0
        apply hz
        rw [mollifiedKernel_apply, h0, mul_zero]
      have hmem : (δ n)⁻¹ • z ∈ Metric.closedBall (0 : State d) Rk_raw :=
        hRk_raw (subset_tsupport _ hk_ne)
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (hδ_pos n).le)] at hmem
      rw [Metric.mem_ball, dist_zero_right]
      have hlt : (δ n)⁻¹ * ‖z‖ < Rk :=
        hmem.trans_lt (by dsimp only [Rk]; linarith [le_max_left Rk_raw 1])
      calc ‖z‖ = δ n * ((δ n)⁻¹ * ‖z‖) := by field_simp [(hδ_pos n).ne']
        _ < δ n * Rk := mul_lt_mul_of_pos_left hlt (hδ_pos n)
    have hfubini : ∀ n,
        ∫ y : State d, mollifiedDensity k (δ n) (μ_seq n) y * ψm y =
          ∫ x : State d,
            (mollifiedKernel k (δ n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψm) x
            ∂(μ_seq n : Measure (State d)) := by
      intro n
      have hρ_int : ∫ y : State d, mollifiedDensity k (δ n) (μ_seq n) y * ψm y =
          ∫ y : State d, ∫ x : State d, mollifiedKernel k (δ n) (y - x) * ψm y
            ∂(μ_seq n : Measure (State d)) := by
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        dsimp only
        rw [mollifiedDensity_apply, ← integral_mul_const]
      rw [hρ_int]
      obtain ⟨Mk, _, hMk⟩ := mollifiedKernel_uniform_bound k (hδ_pos n)
      have hprod_int : Integrable (Function.uncurry fun y x : State d ↦
          mollifiedKernel k (δ n) (y - x) * ψm y)
          (volume.prod (μ_seq n : Measure (State d))) := by
        have hc : Continuous (fun p : State d × State d ↦
            mollifiedKernel k (δ n) (p.1 - p.2) * ψm p.1) :=
          ((mollifiedKernel_continuous k (δ n)).comp (continuous_fst.sub continuous_snd)).mul
            (hψm_cont.comp continuous_fst)
        refine (integrable_prod_iff hc.aestronglyMeasurable).mpr
          ⟨Eventually.of_forall fun y ↦ ?_, ?_⟩
        · refine Integrable.of_bound
            ((hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
            (Mk * |ψm y|) (Eventually.of_forall fun x ↦ ?_)
          rw [norm_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hMk _) (abs_nonneg _)
        · have hdom : Integrable (fun y : State d ↦ Mk * |ψm y|) :=
            (hψm_cont.integrable_of_hasCompactSupport hψm_supp).abs.const_mul Mk
          refine hdom.mono' (hc.stronglyMeasurable.norm.integral_prod_right').aestronglyMeasurable
            (Eventually.of_forall fun y ↦ ?_)
          have hnn : 0 ≤ ∫ x, ‖mollifiedKernel k (δ n) (y - x) * ψm y‖
              ∂(μ_seq n : Measure (State d)) := integral_nonneg fun _ ↦ norm_nonneg _
          rw [Real.norm_of_nonneg hnn]
          calc ∫ x, ‖mollifiedKernel k (δ n) (y - x) * ψm y‖ ∂(μ_seq n : Measure (State d))
            _ ≤ ∫ _x, Mk * |ψm y| ∂(μ_seq n : Measure (State d)) := by
                refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
                  (integrable_const _) (Eventually.of_forall fun x ↦ ?_)
                dsimp only
                rw [norm_mul, Real.norm_eq_abs]
                exact mul_le_mul_of_nonneg_right (hMk _) (abs_nonneg _)
            _ = Mk * |ψm y| := by simp
      rw [integral_integral_swap hprod_int]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      calc ∫ y : State d, mollifiedKernel k (δ n) (y - x) * ψm y
        _ = ∫ y : State d, mollifiedKernel k (δ n) (x - y) * ψm y := by
            refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
            dsimp only
            rw [← neg_sub x y, mollifiedKernel_even]
        _ = (mollifiedKernel k (δ n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψm) x := by
            rw [MeasureTheory.convolution_lsmul_swap]
            rfl
    have hconv_tend : Tendsto (fun n ↦
        ∫ x : State d, (mollifiedKernel k (δ n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψm) x
          ∂(μ_seq n : Measure (State d)))
        atTop (𝓝 (∫ x : State d, ψm x ∂(μ : Measure (State d)))) := by
      have hweak : Tendsto (fun n ↦ ∫ x : State d, ψm_bcf x ∂(μ_seq n : Measure (State d))) atTop
          (𝓝 (∫ x : State d, ψm_bcf x ∂(μ : Measure (State d)))) :=
        ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ_lim ψm_bcf
      rw [Metric.tendsto_nhds]
      intro η hη
      obtain ⟨r, hr_pos, hr⟩ := Metric.uniformContinuous_iff.mp hψm_uc (η / 2) (by positivity)
      have hδ_ev : ∀ᶠ n in atTop, δ n * Rk < r := by
        have hlim : Tendsto (fun n ↦ δ n * Rk) atTop (𝓝 0) := by
          simpa using hδ_lim.mul_const Rk
        exact hlim.eventually (gt_mem_nhds hr_pos)
      have hweak_ev := Metric.tendsto_nhds.mp hweak (η / 2) (by positivity)
      filter_upwards [hδ_ev, hweak_ev] with n hn_δ hn_weak
      have h_unif : ∀ x₀ : State d,
          dist ((mollifiedKernel k (δ n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψm) x₀)
            (ψm x₀) ≤ η / 2 := fun x₀ ↦ by
        refine MeasureTheory.dist_convolution_le (by positivity) (hsupp_k_ball n)
          (mollifiedKernel_nonneg k (hδ_pos n)) (integral_mollifiedKernel k (hδ_pos n))
          hψm_cont.aestronglyMeasurable fun x hx ↦ ?_
        exact (hr ((Metric.mem_ball.mp hx).trans hn_δ)).le
      have hc_conv : Continuous
          (mollifiedKernel k (δ n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψm) :=
        (mollifiedKernel_hasCompactSupport k (hδ_pos n)).continuous_convolution_left _
          (mollifiedKernel_continuous k (δ n)) hψm_cont.locallyIntegrable
      have hi_conv : Integrable
          (mollifiedKernel k (δ n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψm)
          (μ_seq n : Measure (State d)) := by
        refine Integrable.of_bound hc_conv.aestronglyMeasurable (η / 2 + Mφ)
          (Eventually.of_forall fun x ↦ ?_)
        have h1 : ‖(mollifiedKernel k (δ n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψm) x‖ ≤
            dist ((mollifiedKernel k (δ n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψm) x)
              (ψm x) + ‖ψm x‖ := by
          have := norm_sub_norm_le
            ((mollifiedKernel k (δ n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψm) x) (ψm x)
          rw [← dist_eq_norm] at this
          linarith
        exact h1.trans (add_le_add (h_unif x) (hψm_bdd x))
      have hi_ψ : Integrable ψm (μ_seq n : Measure (State d)) := ψm_bcf.integrable _
      have hdiff1 : |∫ x, (mollifiedKernel k (δ n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψm) x
            ∂(μ_seq n : Measure (State d)) -
          ∫ x, ψm x ∂(μ_seq n : Measure (State d))| ≤ η / 2 := by
        rw [← integral_sub hi_conv hi_ψ]
        calc |∫ x, ((mollifiedKernel k (δ n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψm) x - ψm x)
              ∂(μ_seq n : Measure (State d))|
          _ ≤ ∫ x, |(mollifiedKernel k (δ n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψm) x - ψm x|
                ∂(μ_seq n : Measure (State d)) := abs_integral_le_integral_abs
          _ ≤ ∫ _x, η / 2 ∂(μ_seq n : Measure (State d)) := by
              refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
                (integrable_const _) (Eventually.of_forall fun x ↦ ?_)
              dsimp only
              rw [← Real.dist_eq]
              exact h_unif x
          _ = η / 2 := by simp
      rw [Real.dist_eq] at hn_weak ⊢
      have htri := abs_sub_le
        (∫ x, (mollifiedKernel k (δ n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψm) x
          ∂(μ_seq n : Measure (State d)))
        (∫ x, ψm x ∂(μ_seq n : Measure (State d)))
        (∫ x, ψm x ∂(μ : Measure (State d)))
      change |∫ x, ψm x ∂(μ_seq n : Measure (State d)) -
        ∫ x, ψm x ∂(μ : Measure (State d))| < η / 2 at hn_weak
      linarith
    have hcs_n : ∀ n,
        2 * (∫ y : State d, mollifiedDensity k (δ n) (μ_seq n) y * ψm y) -
          ∫ y : State d, (ψm y) ^ 2 ≤
          ∫ y : State d, (mollifiedDensity k (δ n) (μ_seq n) y) ^ 2 := by
      intro n
      have h1 : Integrable (fun y : State d ↦ mollifiedDensity k (δ n) (μ_seq n) y * ψm y) :=
        integrable_mollifiedDensity_mul_of_hasCompactSupport k (hδ_pos n) (μ_seq n) hψm_cont
          hψm_supp
      have h2 : Integrable (fun y : State d ↦ (ψm y) ^ 2) :=
        (hψm_cont.pow 2).integrable_of_hasCompactSupport (hψm_supp.comp_left (zero_pow two_ne_zero))
      have h3 : Integrable (fun y : State d ↦ (mollifiedDensity k (δ n) (μ_seq n) y) ^ 2) :=
        integrable_mollifiedDensity_sq k (hδ_pos n) (μ_seq n)
      rw [← integral_const_mul, ← integral_sub (h1.const_mul 2) h2]
      refine integral_mono ((h1.const_mul 2).sub h2) h3 fun y ↦ ?_
      have : 0 ≤ (mollifiedDensity k (δ n) (μ_seq n) y - ψm y) ^ 2 := sq_nonneg _
      linarith
    have hlim_lhs : Tendsto (fun n ↦ ENNReal.ofReal
        (2 * (∫ y : State d, mollifiedDensity k (δ n) (μ_seq n) y * ψm y) -
          ∫ y : State d, (ψm y) ^ 2)) atTop
        (𝓝 (ENNReal.ofReal (2 * ∫ x, φ x ∂μX - ∫ y : State d, (ψm y) ^ 2))) := by
      rw [← hψ_int_μ m]
      refine ENNReal.continuous_ofReal.tendsto _ |>.comp ?_
      refine ((tendsto_const_nhds.mul ?_).sub tendsto_const_nhds)
      simpa only [hfubini] using hconv_tend
    calc ENNReal.ofReal (2 * ∫ x, φ x ∂μX - ∫ y : State d, (ψm y) ^ 2)
      _ = liminf (fun n ↦ ENNReal.ofReal
            (2 * (∫ y : State d, mollifiedDensity k (δ n) (μ_seq n) y * ψm y) -
              ∫ y : State d, (ψm y) ^ 2)) atTop := hlim_lhs.liminf_eq.symm
      _ ≤ liminf (fun n ↦ ENNReal.ofReal
            (∫ y : State d, (mollifiedDensity k (δ n) (μ_seq n) y) ^ 2)) atTop :=
          liminf_le_liminf (Eventually.of_forall fun n ↦ ENNReal.ofReal_le_ofReal (hcs_n n))
  have hlim_m : Tendsto (fun m ↦ ENNReal.ofReal (2 * ∫ x, φ x ∂μX - ∫ y : State d, (ψ m y) ^ 2))
      atTop (𝓝 (ENNReal.ofReal (2 * ∫ x, φ x ∂μX - ∫ x : X, (φ x) ^ 2 ∂νX))) :=
    ENNReal.continuous_ofReal.tendsto _ |>.comp (tendsto_const_nhds.sub hψ_sq_tend)
  exact le_of_tendsto hlim_m (Eventually.of_forall h_fixed_m)

/-- **Pointwise upper bound on the mollified density energy**: for all `δ > 0`, `ε > 0`, and
`μ ∈ P(ℝ^d)`, `mollifiedDensityEnergy k ε δ μ ≤ l2DensityEnergy ε μ` by Young's inequality on
`L²`. -/
theorem mollifiedDensityEnergy_le_l2DensityEnergy {d : ℕ} (k : SymmetricPositiveMollifier d)
    (ε : ℝ) {δ : ℝ} (hδ : 0 < δ) (μ : ProbabilityMeasure (State d)) :
    mollifiedDensityEnergy k ε δ μ ≤ l2DensityEnergy ε μ := by
  rw [mollifiedDensityEnergy_def, l2DensityEnergy_def]
  gcongr
  let ν : Measure (State d) := (μ : Measure (State d))
  by_cases hlt : ν.sqDensityEnergy volume < ⊤
  · have hac : ν ≪ volume := Measure.absolutelyContinuous_of_sqDensityEnergy_lt_top hlt
    have hρ : MemLp (fun x ↦ (ν.rnDeriv volume x).toReal) 2 volume :=
      Measure.memLp_toReal_rnDeriv_of_sqDensityEnergy_lt_top hlt
    let fLp : Lp ℝ 2 volume := hρ.toLp (fun x ↦ (ν.rnDeriv volume x).toReal)
    have hfLp_sq : ‖fLp‖ ^ 2 = (ν.sqDensityEnergy volume).toReal := by
      rw [← Lp.integral_norm_sq_eq_norm_sq fLp, Measure.sqDensityEnergy_eq_ofReal_integral_sq hlt,
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]
      refine integral_congr_ae ?_
      filter_upwards [hρ.coeFn_toLp] with x hx
      rw [hx, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨one_le_two⟩
    let gLp : Lp ℝ 2 volume :=
      TauCeti.convolutionLp (F := ℝ) (p := 2) (by norm_num) (mollifiedKernel k δ) volume fLp
    have hg_op : ‖gLp‖ ≤ ‖fLp‖ := by
      have hnorm := TauCeti.norm_convolutionLp_le (F := ℝ) (p := 2) (by norm_num)
        (mollifiedKernel k δ) (μ := volume)
      have hL1 : ∫ y : State d, ‖mollifiedKernel k δ y‖ = 1 := by
        calc ∫ y : State d, ‖mollifiedKernel k δ y‖
          _ = ∫ y : State d, mollifiedKernel k δ y := by
              refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
              exact Real.norm_of_nonneg (mollifiedKernel_nonneg k hδ y)
          _ = 1 := integral_mollifiedKernel k hδ
      calc ‖gLp‖ ≤ ‖TauCeti.convolutionLp (F := ℝ) (p := 2) (by norm_num)
            (mollifiedKernel k δ) volume‖ * ‖fLp‖ :=
          ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * ‖fLp‖ := mul_le_mul_of_nonneg_right (hL1 ▸ hnorm) (norm_nonneg _)
        _ = ‖fLp‖ := one_mul _
    have hg_ae : (gLp : State d → ℝ) =ᵐ[volume] mollifiedDensity k δ μ := by
      have hconv_ae := TauCeti.convolutionLp_ae_eq_convolution (F := ℝ) (p := 2) (by norm_num)
        (mollifiedKernel_integrable k hδ) hρ
      filter_upwards [hconv_ae] with y hy
      rw [hy, MeasureTheory.convolution_lsmul_swap]
      simp only [smul_eq_mul, mollifiedDensity_apply]
      calc ∫ t : State d, mollifiedKernel k δ (y - t) * (ν.rnDeriv volume t).toReal
        _ = ∫ t : State d, (ν.rnDeriv volume t).toReal * mollifiedKernel k δ (y - t) := by
            refine integral_congr_ae (Eventually.of_forall fun t ↦ mul_comm _ _)
        _ = ∫ x : State d, mollifiedKernel k δ (y - x) ∂ν :=
            MeasureTheory.integral_toReal_rnDeriv_mul hac
    have hgLp_sq : ‖gLp‖ ^ 2 = ∫ y : State d, (mollifiedDensity k δ μ y) ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq gLp]
      refine integral_congr_ae (hg_ae.mono fun y hy ↦ ?_)
      dsimp only
      rw [hy, Real.norm_of_nonneg (mollifiedDensity_nonneg k hδ μ y)]
    rw [← ENNReal.ofReal_toReal hlt.ne]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← hgLp_sq, ← hfLp_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hg_op 2
  · rw [not_lt, top_le_iff] at hlt
    change _ ≤ ν.sqDensityEnergy volume
    rw [hlt]
    exact le_top

end MollifiedEstimates

end Papers.arxiv_2509_15571
