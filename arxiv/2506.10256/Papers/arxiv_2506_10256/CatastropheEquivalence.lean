module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaqi Wang, Gennady Samorodnitsky,
   "Clustering of large deviations events in heavy-tailed moving average processes: The
   catastrophe principle in the short-memory case", arXiv:2506.10256,
   https://arxiv.org/abs/2506.10256, DOI: https://doi.org/10.1016/j.spa.2025.104850. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_10256.MovingAverage
public import Papers.arxiv_2506_10256.OperatorNegligibility

import PaperLib.Probability.RegularVariation.SingleBigJump
import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Catastrophe Principle Asymptotic Equivalences for Short-Memory Moving Averages

Asymptotic large-deviation equivalences for consecutive block sums
$S_0^n = \sum_{k = 0}^{n - 1} X_k$ of heavy-tailed short-memory moving average processes
(`arXiv:2506.10256v1`), proved under standard Lean axioms.

## Main declarations

* Main/secondary asymptotics (`\label{e:main.p}`, `\label{e:sec.p}`):
  `le_liminf_mainPart_div_single_tail`, `limsup_mainPart_div_single_tail_le`,
  `tendsto_secondarySum_shortMemory_div_norm_tail_zero`,
  `tendsto_secondarySum_shortMemory_div_smul_zero`.
* Moving-average Portmanteau bounds (`\label{rk:equiv}`):
  `le_liminf_rareEvent_div_single_tail`, `limsup_rareEvent_div_single_tail_le`,
  `le_liminf_rareEvent_div_norm_ge`, `limsup_rareEvent_div_norm_ge_le`,
  `tendsto_rareEvent_div_norm_ge`.
* Exact rare-event asymptotics (`\label{e:LRprob}`): `tendsto_rareEvent_div_single_tail`,
  `asymptoticallyEquivalent_rareEvent_single_tail`, `eventually_measure_rareEvent_pos`.
* Five-way catastrophe equivalence (`\label{prop:equiProb}`, `\label{e:1.enough}`,
  `\label{e:with.eps}`): `equiProb_one_two`, `equiProb_two_three`, `equiProb_three_four`,
  `equiProb_four_five`, `catastrophe_equiProb`.
* Symmetric-difference approximation, shift covariance, and double jumps
  (`\label{e:almost.same}`, `\label{l:elem.fact}`, `\label{e:two.big.sum}`):
  `tendsto_symmDiff_rareEvent_exists_jump_div`, `measureReal_symmDiff_rareEvent_shift_eq`,
  `tendsto_sum_double_norm_gt_div_rareEvent_zero`,
  `tendsto_sum_double_norm_gt_neg_floor_div_rareEvent_zero`.

## Source correspondence

Corresponds to Section 2 (`\label{prop:equiProb}`, `\label{rk:equiv}`, `\label{e:LRprob}`,
`\label{e:almost.same}`), Section 3 (`\label{l:elem.fact}`), and Section 4 (`\label{e:main.p}`,
`\label{e:sec.p}`, `\label{e:1.enough}`, `\label{e:with.eps}`) of
`ClusteringLDPheavy0609.tex` (`arXiv:2506.10256v1`).
-/

public section

noncomputable section

open Asymptotics Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Pointwise ProbabilityTheory Topology

namespace Papers.arxiv_2506_10256

/-! ### 1. Positive Dimension, Pushforward Tail Measure, and Measure Helpers -/

section Helpers

private lemma neZero_of_rv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {Z : Ω → EuclideanSpace ℝ (Fin d)} {ν : LocallyFiniteMeasure (PuncturedERealSpace d)}
    {α : ℝ} (hRV : IsVaguelyRegularlyVarying Z P ν α) : NeZero d := by
  refine ⟨fun hd ↦ ?_⟩; subst hd
  obtain ⟨u, _, hupos⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (isVaguelyRegularlyVarying_iff.mp hRV).2.1).exists
  have hempty : {ω : Ω | u < ‖Z ω‖} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun ω hω ↦ by
    change u < ‖Z ω‖ at hω; rw [Subsingleton.elim (Z ω) 0, norm_zero] at hω; linarith
  simp [hempty] at hupos

section TailHelpers

variable {d : ℕ} (ν : LocallyFiniteMeasure (PuncturedERealSpace d))
  (𝒜 : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))

private lemma subset_compl_closedBall_preimage_cle {Ψ : Set (EuclideanSpace ℝ (Fin d))}
    (hΨ_bdd : ∃ δ₀ > 0, Ψ ⊆ (Metric.closedBall 0 δ₀)ᶜ) :
    ∃ δ₁ > 0, 𝒜 ⁻¹' Ψ ⊆ (Metric.closedBall 0 δ₁)ᶜ := by
  obtain ⟨δ₀, hδ₀, hΨ⟩ := hΨ_bdd
  let T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) := 𝒜
  have hM : 0 < max ‖T‖ 1 := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨δ₀ / max ‖T‖ 1, div_pos hδ₀ hM, fun x hx hxb ↦ hΨ hx ?_⟩
  simp only [Metric.mem_closedBall, dist_zero_right] at hxb ⊢
  exact (T.le_opNorm x).trans ((mul_le_mul (le_max_left ‖T‖ 1) hxb (norm_nonneg x) hM.le).trans_eq
    (mul_div_cancel₀ δ₀ hM.ne'))

private lemma preimage_ne_top_of_bdd {Ψ : Set (EuclideanSpace ℝ (Fin d))}
    (hΨ_bdd : ∃ δ₀ > 0, Ψ ⊆ (Metric.closedBall 0 δ₀)ᶜ) :
    tailMeasureEuclidean ν (𝒜 ⁻¹' Ψ) ≠ ∞ := by
  obtain ⟨δ₁, hδ₁, hsub⟩ := subset_compl_closedBall_preimage_cle 𝒜 hΨ_bdd
  exact ((measure_mono (hsub.trans (Set.compl_subset_compl.mpr Metric.ball_subset_closedBall)))
    |>.trans_lt (tailMeasureEuclidean_compl_ball_lt_top ν hδ₁)).ne

private lemma cthickening_half_preimage_ne_top {Ψ : Set (EuclideanSpace ℝ (Fin d))} {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) (hΨ : Ψ ⊆ (Metric.closedBall 0 δ₀)ᶜ) :
    tailMeasureEuclidean ν (𝒜 ⁻¹' Metric.cthickening (δ₀ / 2) Ψ) ≠ ∞ :=
  preimage_ne_top_of_bdd ν 𝒜 ⟨(δ₀ - δ₀ / 2) / 2, by linarith,
    cthickening_subset_compl_closedBall hΨ (half_pos hδ₀).le (half_lt_self hδ₀)⟩

private lemma closure_preimage_ne_top {Ψ : Set (EuclideanSpace ℝ (Fin d))}
    (hΨ_bdd : ∃ δ₀ > 0, Ψ ⊆ (Metric.closedBall 0 δ₀)ᶜ) :
    tailMeasureEuclidean ν (𝒜 ⁻¹' closure Ψ) ≠ ∞ := by
  obtain ⟨δ₀, hδ₀, hΨ⟩ := hΨ_bdd
  exact ((measure_mono (Set.preimage_mono (Metric.closure_subset_cthickening (δ₀ / 2) Ψ))).trans_lt
    (cthickening_half_preimage_ne_top ν 𝒜 hδ₀ hΨ).lt_top).ne

private lemma tailMeasureEuclidean_mapCLE_apply {B : Set (EuclideanSpace ℝ (Fin d))}
    (hB : MeasurableSet B) : tailMeasureEuclidean (mapContinuousLinearEquivTailMeasure ν 𝒜) B =
      (((tailMeasureEuclidean ν).real {x | 1 < ‖𝒜 x‖})⁻¹.toNNReal : ℝ≥0∞) *
        tailMeasureEuclidean ν (𝒜 ⁻¹' B) := by
  rw [tailMeasureEuclidean_apply _ hB, mapContinuousLinearEquivTailMeasure_apply ν 𝒜
    (measurableSet_imageEuclidean hB), preimageEuclidean_imageEuclidean,
    show 𝒜 ⁻¹' (B \ {0}) = (𝒜 ⁻¹' B) \ {0} by ext x; simp [map_eq_zero_iff 𝒜 𝒜.injective],
    measure_sdiff_null (tailMeasureEuclidean_singleton_zero ν)]

private lemma tailMeasureEuclidean_real_mapCLE_apply
    (hc₀ : 0 < (tailMeasureEuclidean ν).real {x | 1 < ‖𝒜 x‖})
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) :
    (tailMeasureEuclidean (mapContinuousLinearEquivTailMeasure ν 𝒜)).real B =
      ((tailMeasureEuclidean ν).real {x | 1 < ‖𝒜 x‖})⁻¹ *
        (tailMeasureEuclidean ν).real (𝒜 ⁻¹' B) := by
  rw [measureReal_def, tailMeasureEuclidean_mapCLE_apply ν 𝒜 hB, ENNReal.toReal_mul,
    ENNReal.coe_toReal, Real.coe_toNNReal _ (inv_nonneg.mpr hc₀.le), ← measureReal_def]

private lemma transformedFailure_props (hc₀ : 0 < (tailMeasureEuclidean ν).real {x | 1 < ‖𝒜 x‖})
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFailureSet ν 𝒜 Γ) :
    0 < (tailMeasureEuclidean (mapContinuousLinearEquivTailMeasure ν 𝒜)).real Γ ∧
      tailMeasureEuclidean (mapContinuousLinearEquivTailMeasure ν 𝒜) (frontier Γ) = 0 := by
  obtain ⟨hΓ_meas, _, hΓ_pos, hΓ_front⟩ := isFailureSet_iff.mp hΓ
  refine ⟨by rw [tailMeasureEuclidean_real_mapCLE_apply ν 𝒜 hc₀ hΓ_meas]; positivity, ?_⟩
  rw [tailMeasureEuclidean_mapCLE_apply ν 𝒜 isClosed_frontier.measurableSet]
  have hfeq : 𝒜 ⁻¹' frontier Γ = frontier (𝒜 ⁻¹' Γ) := by
    simpa using 𝒜.toHomeomorph.preimage_frontier Γ
  simp [hfeq, hΓ_front]

private lemma tendsto_real_preimage_biInter_gt {F : ℝ → Set (EuclideanSpace ℝ (Fin d))}
    (hF_meas : ∀ r > 0, MeasurableSet (F r)) (hF_mono : ∀ ⦃i j : ℝ⦄, 0 < i → i ≤ j → F i ⊆ F j)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hfin : tailMeasureEuclidean ν (𝒜 ⁻¹' F r₀) ≠ ∞) :
    Tendsto (fun ε : ℝ ↦ (tailMeasureEuclidean ν).real (𝒜 ⁻¹' F ε)) (𝓝[>] 0)
      (𝓝 ((tailMeasureEuclidean ν).real (𝒜 ⁻¹' ⋂ r > (0 : ℝ), F r))) := by
  have hsub : (⋂ r > (0 : ℝ), F r) ⊆ F r₀ := fun x hx ↦ by
    simp only [Set.mem_iInter] at hx; exact hx r₀ hr₀
  have hIfin := ((measure_mono (Set.preimage_mono hsub)).trans_lt hfin.lt_top).ne
  have hm := tendsto_measure_biInter_gt (μ := tailMeasureEuclidean ν) (s := fun ε ↦ 𝒜 ⁻¹' F ε)
    (a := 0) (fun r hr ↦ (𝒜.continuous.measurable (hF_meas r hr)).nullMeasurableSet)
    (fun _ _ hi hij ↦ Set.preimage_mono (hF_mono hi hij)) ⟨r₀, hr₀, hfin⟩
  rw [← Set.preimage_iInter₂] at hm; exact (ENNReal.tendsto_toReal hIfin).comp hm

private lemma tendsto_preimage_cthickening {Ψ : Set (EuclideanSpace ℝ (Fin d))}
    (hΨ_bdd : ∃ δ₀ > 0, Ψ ⊆ (Metric.closedBall 0 δ₀)ᶜ) :
    Tendsto (fun ε : ℝ ↦ (tailMeasureEuclidean ν).real (𝒜 ⁻¹' Metric.cthickening ε Ψ))
      (𝓝[>] 0) (𝓝 ((tailMeasureEuclidean ν).real (𝒜 ⁻¹' closure Ψ))) := by
  obtain ⟨δ₀, hδ₀, hΨ⟩ := hΨ_bdd
  have hm := tendsto_real_preimage_biInter_gt ν 𝒜
    (fun _ _ ↦ Metric.isClosed_cthickening.measurableSet)
    (fun _ _ _ hij ↦ Metric.cthickening_mono hij Ψ) (half_pos hδ₀)
    (cthickening_half_preimage_ne_top ν 𝒜 hδ₀ hΨ)
  rwa [← Metric.closure_eq_iInter_cthickening Ψ] at hm

private lemma tendsto_preimage_closure_sdiff_inner {Ψ : Set (EuclideanSpace ℝ (Fin d))}
    (hΨ_bdd : ∃ δ₀ > 0, Ψ ⊆ (Metric.closedBall 0 δ₀)ᶜ) :
    Tendsto (fun ε : ℝ ↦ (tailMeasureEuclidean ν).real (𝒜 ⁻¹' (closure Ψ \ innerCthickening ε Ψ)))
      (𝓝[>] 0) (𝓝 ((tailMeasureEuclidean ν).real (frontier (𝒜 ⁻¹' Ψ)))) := by
  have hcl_fin := closure_preimage_ne_top ν 𝒜 hΨ_bdd
  have hm := tendsto_real_preimage_biInter_gt ν 𝒜
    (fun r _ ↦ isClosed_closure.measurableSet.diff (isOpen_innerCthickening r Ψ).measurableSet)
    (fun _ _ _ hij ↦ sdiff_le_sdiff_left (innerCthickening_anti hij Ψ)) zero_lt_one
    (((measure_mono (Set.preimage_mono sdiff_subset)).trans_lt hcl_fin.lt_top).ne)
  have h1 : (⋂ r > (0 : ℝ), (closure Ψ \ innerCthickening r Ψ)) = frontier Ψ := by
    ext x; simp only [Set.mem_iInter, Set.mem_sdiff, frontier]
    rw [← iUnion_innerCthickening_eq_interior Ψ, Set.mem_iUnion₂]
    exact ⟨fun h ↦ ⟨(h 1 zero_lt_one).1, fun ⟨r, hr, hxr⟩ ↦ (h r hr).2 hxr⟩,
      fun ⟨hcl, hint⟩ r hr ↦ ⟨hcl, fun hxr ↦ hint ⟨r, hr, hxr⟩⟩⟩
  have hInter : 𝒜 ⁻¹' (⋂ r > (0 : ℝ), (closure Ψ \ innerCthickening r Ψ)) = frontier (𝒜 ⁻¹' Ψ) := by
    rw [h1]; simpa using 𝒜.toHomeomorph.preimage_frontier Ψ
  rwa [hInter] at hm

private lemma preimage_sdiff_real_eq {U Ψ : Set (EuclideanSpace ℝ (Fin d))}
    (hU_open : IsOpen U) (hU_sub : U ⊆ closure Ψ)
    (hcl_fin : tailMeasureEuclidean ν (𝒜 ⁻¹' closure Ψ) ≠ ∞) :
    (tailMeasureEuclidean ν).real (𝒜 ⁻¹' (closure Ψ \ U)) =
      (tailMeasureEuclidean ν).real (𝒜 ⁻¹' closure Ψ) -
        (tailMeasureEuclidean ν).real (𝒜 ⁻¹' U) := by
  have hadd := measureReal_inter_add_sdiff (μ := tailMeasureEuclidean ν)
    (s := 𝒜 ⁻¹' closure Ψ) (t := 𝒜 ⁻¹' U) (𝒜.continuous.measurable hU_open.measurableSet) hcl_fin
  rw [inter_eq_right.mpr (Set.preimage_mono hU_sub), ← Set.preimage_sdiff] at hadd; linarith

private lemma tendsto_preimage_innerCthickening {Ψ : Set (EuclideanSpace ℝ (Fin d))}
    (hΨ_bdd : ∃ δ₀ > 0, Ψ ⊆ (Metric.closedBall 0 δ₀)ᶜ) :
    Tendsto (fun ε : ℝ ↦ (tailMeasureEuclidean ν).real (𝒜 ⁻¹' innerCthickening ε Ψ))
      (𝓝[>] 0) (𝓝 ((tailMeasureEuclidean ν).real (𝒜 ⁻¹' interior Ψ))) := by
  have hcl_fin := closure_preimage_ne_top ν 𝒜 hΨ_bdd
  have hsub := (tendsto_const_nhds (x := (tailMeasureEuclidean ν).real (𝒜 ⁻¹' closure Ψ))).sub
    (tendsto_preimage_closure_sdiff_inner ν 𝒜 hΨ_bdd)
  have hfeq : 𝒜 ⁻¹' (closure Ψ \ interior Ψ) = frontier (𝒜 ⁻¹' Ψ) := by
    simpa using 𝒜.toHomeomorph.preimage_frontier Ψ
  have hlim_eq := preimage_sdiff_real_eq ν 𝒜 (isOpen_interior (s := Ψ))
    (interior_subset.trans subset_closure) hcl_fin
  rw [hfeq] at hlim_eq
  rw [show (tailMeasureEuclidean ν).real (𝒜 ⁻¹' closure Ψ) -
      (tailMeasureEuclidean ν).real (frontier (𝒜 ⁻¹' Ψ)) =
      (tailMeasureEuclidean ν).real (𝒜 ⁻¹' interior Ψ) by linarith] at hsub
  refine hsub.congr' (Eventually.of_forall fun ε ↦ ?_)
  have hε := preimage_sdiff_real_eq ν 𝒜 (isOpen_innerCthickening ε Ψ)
    ((innerCthickening_subset_interior ε Ψ).trans (interior_subset.trans subset_closure)) hcl_fin
  dsimp only; linarith

private lemma preimage_interior_closure_eq {Ψ : Set (EuclideanSpace ℝ (Fin d))}
    (hΨ_bdd : ∃ δ₀ > 0, Ψ ⊆ (Metric.closedBall 0 δ₀)ᶜ)
    (hΨ_front : tailMeasureEuclidean ν (frontier (𝒜 ⁻¹' Ψ)) = 0) :
    (tailMeasureEuclidean ν).real (𝒜 ⁻¹' interior Ψ) = (tailMeasureEuclidean ν).real (𝒜 ⁻¹' Ψ) ∧
      (tailMeasureEuclidean ν).real (𝒜 ⁻¹' closure Ψ) =
        (tailMeasureEuclidean ν).real (𝒜 ⁻¹' Ψ) := by
  have hcl_fin := closure_preimage_ne_top ν 𝒜 hΨ_bdd
  have hfeq : 𝒜 ⁻¹' (closure Ψ \ interior Ψ) = frontier (𝒜 ⁻¹' Ψ) := by
    simpa using 𝒜.toHomeomorph.preimage_frontier Ψ
  have hdiff := preimage_sdiff_real_eq ν 𝒜 (isOpen_interior (s := Ψ))
    (interior_subset.trans subset_closure) hcl_fin
  rw [hfeq, show (tailMeasureEuclidean ν).real (frontier (𝒜 ⁻¹' Ψ)) = 0 by
    simp [measureReal_def, hΨ_front]] at hdiff
  have h1 := measureReal_mono (Set.preimage_mono interior_subset)
    (((measure_mono (Set.preimage_mono subset_closure)).trans_lt hcl_fin.lt_top).ne)
  have h2 := measureReal_mono (Set.preimage_mono (subset_closure (s := Ψ))) hcl_fin
  exact ⟨by linarith, by linarith⟩

end TailHelpers

private lemma isFailureSet_unitNormGe {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {Z₀ : Ω → EuclideanSpace ℝ (Fin d)} (hZ₀ : AEMeasurable Z₀ P)
    {ν : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
    (hRV : IsVaguelyRegularlyVarying Z₀ P ν α)
    (𝒜 : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
    IsFailureSet ν 𝒜 {y : EuclideanSpace ℝ (Fin d) | 1 ≤ ‖y‖} := by
  obtain ⟨hc₀, hRV_Y⟩ := hRV.comp_continuousLinearEquiv hZ₀ 𝒜
  have hbdd : ∃ δ₀ > 0, {y : EuclideanSpace ℝ (Fin d) | 1 ≤ ‖y‖} ⊆ (Metric.closedBall 0 δ₀)ᶜ :=
    ⟨1 / 2, by positivity, fun y (hy : 1 ≤ ‖y‖) hyb ↦ by
      simp only [Metric.mem_closedBall, dist_zero_right] at hyb; linarith⟩
  have hpos := hc₀.trans_le (measureReal_mono (fun _ (hx : 1 < ‖𝒜 _‖) ↦ hx.le)
    (preimage_ne_top_of_bdd ν 𝒜 hbdd))
  have hμ0 := (isVaguelyRegularlyVarying_iff.mp hRV_Y).1.tailMeasureEuclidean_sphere_eq_zero
    zero_lt_one
  rw [tailMeasureEuclidean_mapCLE_apply ν 𝒜
    (isClosed_eq continuous_norm continuous_const).measurableSet] at hμ0
  have hsphere : tailMeasureEuclidean ν {x | ‖𝒜 x‖ = 1} = 0 :=
    (mul_eq_zero.mp hμ0).resolve_left (by simp [hc₀])
  refine isFailureSet_iff.mpr ⟨(isClosed_le continuous_const continuous_norm).measurableSet, hbdd,
    hpos, measure_mono_null (fun x hx ↦ ?_) hsphere⟩
  have hfeq : frontier (𝒜 ⁻¹' {y : EuclideanSpace ℝ (Fin d) | 1 ≤ ‖y‖}) =
      𝒜 ⁻¹' frontier {y : EuclideanSpace ℝ (Fin d) | 1 ≤ ‖y‖} := by
    simpa using (𝒜.toHomeomorph.preimage_frontier {y : EuclideanSpace ℝ (Fin d) | 1 ≤ ‖y‖}).symm
  rw [hfeq] at hx; obtain ⟨hx_cl, hx_int⟩ := hx
  rw [(isClosed_le continuous_const continuous_norm).closure_eq] at hx_cl
  exact le_antisymm (not_lt.mp fun hgt ↦ hx_int <|
    interior_maximal (t := {z : EuclideanSpace ℝ (Fin d) | 1 < ‖z‖})
      (fun _ (hz : 1 < ‖_‖) ↦ hz.le) (isOpen_lt continuous_const continuous_norm) hgt) hx_cl

private lemma setOf_mem_smul_unitNormGe {Ω : Type*} {d : ℕ} (Z₀ : Ω → EuclideanSpace ℝ (Fin d))
    (𝒜 : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) {n : ℕ} (hn : 1 ≤ n) :
    {ω : Ω | 𝒜 (Z₀ ω) ∈ (n : ℝ) • {y : EuclideanSpace ℝ (Fin d) | 1 ≤ ‖y‖}} =
      {ω : Ω | (n : ℝ) ≤ ‖𝒜 (Z₀ ω)‖} := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
  ext ω; simp only [Set.mem_ofPred_eq, Set.mem_smul_set]
  refine ⟨fun ⟨y, hy, hyn⟩ ↦ ?_, fun h ↦ ⟨(n : ℝ)⁻¹ • 𝒜 (Z₀ ω), ?_, smul_inv_smul₀ hn_pos.ne' _⟩⟩
  · rw [← hyn, norm_smul, Real.norm_of_nonneg hn_pos.le]; nlinarith
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
    exact (le_inv_mul_iff₀ hn_pos).mpr (by linarith)

private lemma eventually_single_tail_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {Z₀ : Ω → EuclideanSpace ℝ (Fin d)} (hZ₀ : AEMeasurable Z₀ P)
    {ν : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
    (hRV : IsVaguelyRegularlyVarying Z₀ P ν α)
    (𝒜 : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFailureSet ν 𝒜 Γ) :
    ∀ᶠ n : ℕ in atTop, 0 < P.real {ω | 𝒜 (Z₀ ω) ∈ (n : ℝ) • Γ} := by
  obtain ⟨hΓ_meas, hΓ_bdd, hΓ_pos, hΓ_front⟩ := isFailureSet_iff.mp hΓ
  have hlim := (hRV.tendsto_map_tail_ratio hZ₀ 𝒜 hΓ_meas hΓ_bdd hΓ_front).comp
    (tendsto_natCast_atTop_atTop : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop)
  filter_upwards [(tendsto_natCast_atTop_atTop : Tendsto (Nat.cast : ℕ → ℝ) _ _).eventually
    (isVaguelyRegularlyVarying_iff.mp hRV).2.1,
    hlim.eventually (lt_mem_nhds hΓ_pos)] with n hnorm hrat
  exact (div_pos_iff_of_pos_right hnorm).mp hrat

private lemma measureReal_le_add_of_ae_subset {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {B U₁ U₂ : Set Ω} {p : Ω → Prop} (hp : ∀ᵐ ω ∂P, p ω)
    (hsub : ∀ ω, ω ∈ B → p ω → ω ∈ U₁ ∪ U₂) : P.real B ≤ P.real U₁ + P.real U₂ := by
  classical
  have hEc : P {ω | p ω}ᶜ = 0 := mem_ae_iff.mp hp
  have hcov : B ⊆ (U₁ ∪ U₂) ∪ {ω | p ω}ᶜ := fun ω hω ↦
    if h : p ω then Or.inl (hsub ω hω h) else Or.inr h
  have hle : P B ≤ P U₁ + P U₂ := (measure_mono hcov).trans <|
    (measure_union_le _ _).trans <| by rw [hEc, add_zero]; exact measure_union_le _ _
  rw [measureReal_def, measureReal_def, measureReal_def,
    ← ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top P _, measure_ne_top P _⟩) hle

private lemma measureReal_biUnion_ge_sum_sub_pairs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (s : Finset ℤ) {F : ℤ → Set Ω}
    (hF : ∀ i ∈ s, NullMeasurableSet (F i) P) :
    (∑ i ∈ s, P.real (F i)) - (∑ i ∈ s, ∑ j ∈ s.erase i, P.real (F i ∩ F j)) ≤
      P.real (⋃ i ∈ s, F i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha IH =>
    have hFt : ∀ i ∈ t, NullMeasurableSet (F i) P := fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    let U : Set Ω := ⋃ j ∈ t, F j
    have hIE := measureReal_union_add_inter₀ (μ := P) (s := F a) (t.nullMeasurableSet_biUnion hFt)
      (measure_ne_top P _) (measure_ne_top P _)
    have hinter_le : P.real (F a ∩ U) ≤ ∑ j ∈ t, P.real (F a ∩ F j) := by
      rw [show F a ∩ U = ⋃ j ∈ t, (F a ∩ F j) by dsimp only [U]; rw [Set.inter_iUnion₂]]
      exact measureReal_biUnion_finset_le t _
    have hpairs_eq : (∑ i ∈ insert a t, ∑ j ∈ (insert a t).erase i, P.real (F i ∩ F j)) =
        (∑ j ∈ t, P.real (F a ∩ F j)) +
          ∑ i ∈ t, (P.real (F i ∩ F a) + ∑ j ∈ t.erase i, P.real (F i ∩ F j)) := by
      rw [Finset.sum_insert ha, Finset.erase_insert ha]; congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have herase : (insert a t).erase i = insert a (t.erase i) := by ext x; aesop
      rw [herase, Finset.sum_insert fun hm ↦ ha (Finset.mem_erase.mp hm).2]
    rw [Finset.sum_insert ha, hpairs_eq, Finset.sum_add_distrib,
      show (⋃ i ∈ insert a t, F i) = F a ∪ U by simp [U]]
    linarith [IH hFt, Finset.sum_nonneg fun i (_ : i ∈ t) ↦
      (measureReal_nonneg : 0 ≤ P.real (F i ∩ F a))]

private lemma measureReal_preimage_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)} (h_ident : ∀ i : ℤ, IdentDistrib (Z i) (Z 0) P P)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (i : ℤ) :
    P.real {ω | Z i ω ∈ S} = P.real {ω | Z 0 ω ∈ S} := by
  simp only [measureReal_def]; congr 1; exact (h_ident i).measure_mem_eq hS

private lemma measureReal_inter_preimage_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)}
    (h_indep : iIndepFun Z P) (h_ident : ∀ i : ℤ, IdentDistrib (Z i) (Z 0) P P)
    {S₁ S₂ : Set (EuclideanSpace ℝ (Fin d))} (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂)
    {i j : ℤ} (hij : i ≠ j) : P.real ({ω | Z i ω ∈ S₁} ∩ {ω | Z j ω ∈ S₂}) =
      P.real {ω | Z 0 ω ∈ S₁} * P.real {ω | Z 0 ω ∈ S₂} := by
  have hind := (h_indep.indepFun hij).measure_inter_preimage_eq_mul _ _ hS₁ hS₂
  change P.real (Z i ⁻¹' S₁ ∩ Z j ⁻¹' S₂) = _
  rw [measureReal_def, hind, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
    ← measureReal_preimage_eq h_ident hS₁ i, ← measureReal_preimage_eq h_ident hS₂ j]; rfl

private lemma card_Icc_ceil_neg_floor_le {M : ℝ} (hM : 0 < M) {n : ℕ} (hn : 1 ≤ n) :
    ((Finset.Icc ⌈-(n : ℝ) * M⌉ ⌊(n : ℝ) * M⌋).card : ℝ) ≤ (2 * M + 1) * (n : ℝ) := by
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  rw [neg_mul, Int.ceil_neg]; let k : ℤ := ⌊(n : ℝ) * M⌋
  have hk0 : 0 ≤ k := Int.floor_nonneg.mpr (by positivity)
  have hcard : (Finset.Icc (-k) k).card = (2 * k + 1).toNat := by rw [Int.card_Icc]; congr 1; omega
  rw [show ⌊(n : ℝ) * M⌋ = k from rfl, hcard]
  have hcast : (((2 * k + 1).toNat : ℕ) : ℝ) = 2 * (k : ℝ) + 1 := by
    exact_mod_cast Int.toNat_of_nonneg (a := 2 * k + 1) (by omega)
  rw [hcast]; nlinarith [Int.floor_le ((n : ℝ) * M)]

private lemma asymptoticallyEquivalent_of_tendsto_one {a b : ℕ → ℝ}
    (hb : ∀ᶠ n in atTop, 0 < b n) (hlim : Tendsto (fun n ↦ a n / b n) atTop (𝓝 1)) :
    AsymptoticallyEquivalent b a := by
  refine (asymptoticallyEquivalent_iff.mpr ⟨?_, hb.mono fun _ h ↦ h.ne', hlim⟩).symm
  filter_upwards [hb, hlim.eventually (lt_mem_nhds zero_lt_one)] with n hbn hrat
  exact ((div_pos_iff_of_pos_right hbn).mp hrat).ne'

private lemma asymptoticallyEquivalent_of_sandwich {a b r : ℕ → ℝ}
    (hb : ∀ᶠ n in atTop, 0 < b n) (hle : ∀ᶠ n in atTop, a n ≤ b n ∧ b n ≤ a n + r n)
    (hr : Tendsto (fun n ↦ r n / b n) atTop (𝓝 0)) : AsymptoticallyEquivalent b a := by
  refine asymptoticallyEquivalent_of_tendsto_one hb
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using tendsto_const_nhds.sub hr)
      tendsto_const_nhds ?_ ?_)
  · filter_upwards [hb, hle] with n hbn ⟨_, h2⟩
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hbn, one_mul]; exact h2
  · filter_upwards [hb, hle] with n hbn ⟨h1, _⟩; exact (div_le_one hbn).mpr h1

end Helpers

/-! ### 2. Main-Part Asymptotics -/

section MainPartAsymptotics

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
  {Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)} (h_indep : iIndepFun Z P)
  (h_ident : ∀ i : ℤ, IdentDistrib (Z i) (Z 0) P P) (hmean0 : ∫ ω, Z 0 ω ∂P = 0)
  {ν : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
  (hRV : IsVaguelyRegularlyVarying (Z 0) P ν α) (hα : 1 < α)
include h_indep h_ident hmean0 hRV hα

private lemma transformedWalk_props (𝒜 : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
    0 < (tailMeasureEuclidean ν).real {x | 1 < ‖𝒜 x‖} ∧ iIndepFun (fun i ω ↦ 𝒜 (Z i ω)) P ∧
      (∀ i : ℤ, IdentDistrib (fun ω ↦ 𝒜 (Z i ω)) (fun ω ↦ 𝒜 (Z 0 ω)) P P) ∧
      ∫ ω, 𝒜 (Z 0 ω) ∂P = 0 ∧ IsVaguelyRegularlyVarying (fun ω ↦ 𝒜 (Z 0 ω)) P
        (mapContinuousLinearEquivTailMeasure ν 𝒜) α := by
  have hZ0 := (h_ident 0).aemeasurable_snd
  obtain ⟨hc₀, hRV_Y⟩ := hRV.comp_continuousLinearEquiv hZ0 𝒜
  have hcomm := (𝒜 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)).integral_comp_comm
    (hRV.integrable hZ0 hα)
  exact ⟨hc₀, h_indep.comp (fun _ ↦ 𝒜) fun _ ↦ 𝒜.continuous.measurable,
    fun i ↦ (h_ident i).comp 𝒜.continuous.measurable, hcomm.trans (by simp [hmean0]), hRV_Y⟩

/-- Portmanteau lower bound for the main random-walk part
$C_n = \sum_{i = 0}^{n - 1} \mathcal{A} Z_i$ normalized by $n P(\mathcal{A} Z_0 \in n \Gamma)$. -/
theorem le_liminf_mainPart_div_single_tail
    (𝒜 : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {Ψ Γ : Set (EuclideanSpace ℝ (Fin d))} (hΨ_bdd : ∃ δ₀ > 0, Ψ ⊆ (Metric.closedBall 0 δ₀)ᶜ)
    (hΓ : IsFailureSet ν 𝒜 Γ) :
    (tailMeasureEuclidean ν).real (𝒜 ⁻¹' interior Ψ) / (tailMeasureEuclidean ν).real (𝒜 ⁻¹' Γ) ≤
      Filter.liminf (fun n : ℕ ↦ P.real {ω | mainPart
        (𝒜 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) Z n ω ∈ (n : ℝ) • Ψ} /
        ((n : ℝ) * P.real {ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • Γ})) atTop := by
  obtain ⟨hc₀, hY_indep, hY_ident, hY_mean, hRV_Y⟩ :=
    transformedWalk_props h_indep h_ident hmean0 hRV hα 𝒜
  obtain ⟨hμ_pos, hμ_front⟩ := transformedFailure_props ν 𝒜 hc₀ hΓ
  obtain ⟨hΓ_meas, hΓ_bdd, _, _⟩ := isFailureSet_iff.mp hΓ
  have hlim := hRV_Y.le_liminf_partialSum_div_single_tail hY_indep hY_ident hY_mean hα hΨ_bdd
    hΓ_meas hΓ_bdd hμ_pos hμ_front
  rw [tailMeasureEuclidean_real_mapCLE_apply ν 𝒜 hc₀ (isOpen_interior (s := Ψ)).measurableSet,
    tailMeasureEuclidean_real_mapCLE_apply ν 𝒜 hc₀ hΓ_meas,
    mul_div_mul_left _ _ (inv_ne_zero hc₀.ne')] at hlim
  simp_rw [mainPart_apply]; exact hlim

/-- Portmanteau upper bound for the main random-walk part
$C_n = \sum_{i = 0}^{n - 1} \mathcal{A} Z_i$ normalized by $n P(\mathcal{A} Z_0 \in n \Gamma)$. -/
theorem limsup_mainPart_div_single_tail_le
    (𝒜 : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {Ψ Γ : Set (EuclideanSpace ℝ (Fin d))} (hΨ_bdd : ∃ δ₀ > 0, Ψ ⊆ (Metric.closedBall 0 δ₀)ᶜ)
    (hΓ : IsFailureSet ν 𝒜 Γ) :
    Filter.limsup (fun n : ℕ ↦ P.real {ω | mainPart
        (𝒜 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) Z n ω ∈ (n : ℝ) • Ψ} /
        ((n : ℝ) * P.real {ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • Γ})) atTop ≤
      (tailMeasureEuclidean ν).real (𝒜 ⁻¹' closure Ψ) /
        (tailMeasureEuclidean ν).real (𝒜 ⁻¹' Γ) := by
  obtain ⟨hc₀, hY_indep, hY_ident, hY_mean, hRV_Y⟩ :=
    transformedWalk_props h_indep h_ident hmean0 hRV hα 𝒜
  obtain ⟨hμ_pos, hμ_front⟩ := transformedFailure_props ν 𝒜 hc₀ hΓ
  obtain ⟨hΓ_meas, hΓ_bdd, _, _⟩ := isFailureSet_iff.mp hΓ
  have hlim := hRV_Y.limsup_partialSum_div_single_tail_le hY_indep hY_ident hY_mean hα hΨ_bdd
    hΓ_meas hΓ_bdd hμ_pos hμ_front
  rw [tailMeasureEuclidean_real_mapCLE_apply ν 𝒜 hc₀ isClosed_closure.measurableSet,
    tailMeasureEuclidean_real_mapCLE_apply ν 𝒜 hc₀ hΓ_meas,
    mul_div_mul_left _ _ (inv_ne_zero hc₀.ne')] at hlim
  simp_rw [mainPart_apply]; exact hlim

private lemma isBoundedUnder_mainPart_div_single_tail
    (𝒜 : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {Ψ Γ : Set (EuclideanSpace ℝ (Fin d))} (hΨ_bdd : ∃ δ₀ > 0, Ψ ⊆ (Metric.closedBall 0 δ₀)ᶜ)
    (hΓ : IsFailureSet ν 𝒜 Γ) :
    IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ P.real {ω | mainPart
      (𝒜 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) Z n ω ∈ (n : ℝ) • Ψ} /
      ((n : ℝ) * P.real {ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • Γ})) := by
  obtain ⟨r, hr, hΨ⟩ := hΨ_bdd
  obtain ⟨hc₀, hY_indep, hY_ident, hY_mean, hRV_Y⟩ :=
    transformedWalk_props h_indep h_ident hmean0 hRV hα 𝒜
  obtain ⟨hμ_pos, hμ_front⟩ := transformedFailure_props ν 𝒜 hc₀ hΓ
  obtain ⟨hΓ_meas, hΓ_bdd, _, _⟩ := isFailureSet_iff.mp hΓ
  let μ := mapContinuousLinearEquivTailMeasure ν 𝒜
  let Br : Set (EuclideanSpace ℝ (Fin d)) := {y | r < ‖y‖}
  have hBr_bdd : ∃ δ₀ > 0, Br ⊆ (Metric.closedBall 0 δ₀)ᶜ :=
    ⟨r / 2, half_pos hr, fun y (hy : r < ‖y‖) hyb ↦ by
      simp only [Metric.mem_closedBall, dist_zero_right] at hyb; linarith⟩
  have hBr_front : tailMeasureEuclidean μ (frontier Br) = 0 :=
    measure_mono_null (fun y ⟨hy_cl, hy_int⟩ ↦ le_antisymm
      (not_lt.mp fun hgt ↦ hy_int <| by
        rwa [(isOpen_lt continuous_const continuous_norm).interior_eq])
      (closure_minimal (s := Br) (fun _ (hz : r < ‖_‖) ↦ hz.le)
        (isClosed_le continuous_const continuous_norm) hy_cl))
      ((isVaguelyRegularlyVarying_iff.mp hRV_Y).1.tailMeasureEuclidean_sphere_eq_zero hr)
  have hlim := hRV_Y.tendsto_partialSum_div_single_tail hY_indep hY_ident hY_mean hα
    hBr_bdd hBr_front hΓ_meas hΓ_bdd hμ_pos hμ_front
  refine ⟨(tailMeasureEuclidean μ).real Br / (tailMeasureEuclidean μ).real Γ + 1,
    Filter.eventually_map.mpr ?_⟩
  filter_upwards [hlim.eventually (gt_mem_nhds (lt_add_one _))] with n hlt
  have hsub : Ψ ⊆ Br := fun y hy ↦ by
    simpa [Br, Metric.mem_closedBall, dist_zero_right] using hΨ hy
  simp_rw [mainPart_apply]
  refine (div_le_div_of_nonneg_right ?_
    (mul_nonneg (Nat.cast_nonneg n) measureReal_nonneg)).trans hlt.le
  exact measureReal_mono (fun _ hω ↦ Set.smul_set_mono hsub hω) (measure_ne_top P _)

end MainPartAsymptotics

/-! ### 3. Innovation Union Equivalence, Punctured Independence, and Shift Covariance -/

section PureNoiseAndShift

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
  {Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)}

/-- Equivalence of quantities (2) and (3): $|I_n| P(\mathcal{A} Z_0 \in n \Gamma) \sim
P(\exists i \in I_n,\, \mathcal{A} Z_i \in n \Gamma)$ for $I_n \subset \{0, \dots, n - 1\}$ with
$|I_n| \to \infty$. -/
theorem equiProb_two_three (h_indep : iIndepFun Z P)
    (h_ident : ∀ i : ℤ, IdentDistrib (Z i) (Z 0) P P)
    {ν : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
    (hRV : IsVaguelyRegularlyVarying (Z 0) P ν α) (hα : 1 < α)
    (𝒜 : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFailureSet ν 𝒜 Γ)
    {I : ℕ → Finset ℤ} (hI_sub : ∀ n : ℕ, 1 ≤ n → I n ⊆ Finset.Ico (0 : ℤ) (n : ℤ))
    (hI_card : Tendsto (fun n : ℕ ↦ (I n).card) atTop atTop) :
    AsymptoticallyEquivalent
      (fun n : ℕ ↦ ((I n).card : ℝ) * P.real {ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • Γ})
      (fun n : ℕ ↦ P.real {ω | ∃ i ∈ I n, 𝒜 (Z i ω) ∈ (n : ℝ) • Γ}) := by
  obtain ⟨hΓ_meas, hΓ_bdd, _, _⟩ := isFailureSet_iff.mp hΓ; have hZ0 := (h_ident 0).aemeasurable_snd
  obtain ⟨c, hc, hpre_bdd⟩ := subset_compl_closedBall_preimage_cle 𝒜 hΓ_bdd
  let p : ℕ → ℝ := fun n ↦ P.real {ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • Γ}
  have hnp_zero : Tendsto (fun n : ℕ ↦ (n : ℝ) * p n) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n ↦ mul_nonneg (Nat.cast_nonneg n)
      measureReal_nonneg) ?_ (hRV.tendsto_nat_mul_norm_tail_zero hZ0 hα hc)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
    refine mul_le_mul_of_nonneg_left (measureReal_mono (fun ω ⟨y, hyΓ, hy⟩ ↦ ?_)
      (measure_ne_top P _)) hn_pos.le
    have hxy : Z 0 ω = (n : ℝ) • 𝒜.symm y :=
      𝒜.injective (by rw [← hy, map_smul, 𝒜.apply_symm_apply])
    have hgt : c < ‖𝒜.symm y‖ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hpre_bdd (by simpa using hyΓ)
    simp only [Set.mem_ofPred_eq, hxy, norm_smul, Real.norm_of_nonneg hn_pos.le]
    exact mul_lt_mul_of_pos_left hgt hn_pos
  have hq2_pos : ∀ᶠ n : ℕ in atTop, 0 < ((I n).card : ℝ) * p n := by
    filter_upwards [hI_card.eventually_ge_atTop 1, eventually_single_tail_pos hZ0 hRV 𝒜 hΓ]
      with n hIc hp; exact mul_pos (Nat.cast_pos.mpr (Nat.succ_le_iff.mp hIc)) hp
  refine asymptoticallyEquivalent_of_sandwich
    (r := fun n ↦ (((I n).card : ℝ) * p n) * ((n : ℝ) * p n)) hq2_pos ?_
    (hnp_zero.congr' (hq2_pos.mono fun n hq2 ↦ (mul_div_cancel_left₀ _ hq2.ne').symm))
  filter_upwards [eventually_ge_atTop 1] with n hn
  let S_n := 𝒜 ⁻¹' ((n : ℝ) • Γ); let F : ℤ → Set Ω := fun i ↦ {ω | Z i ω ∈ S_n}
  have hmS : MeasurableSet S_n := 𝒜.continuous.measurable (measurableSet_nat_smul n hΓ_meas)
  have hunion : {ω | ∃ i ∈ I n, 𝒜 (Z i ω) ∈ (n : ℝ) • Γ} = ⋃ i ∈ I n, F i := by ext ω; simp [F, S_n]
  have hsum1 : ∑ i ∈ I n, P.real (F i) = ((I n).card : ℝ) * p n := by
    simp_rw [F, measureReal_preimage_eq h_ident hmS, Finset.sum_const, nsmul_eq_mul]; rfl
  rw [hunion]; refine ⟨(measureReal_biUnion_finset_le (I n) F).trans_eq hsum1, ?_⟩
  have hbonf := measureReal_biUnion_ge_sum_sub_pairs (I n) (F := F)
    fun i _ ↦ (h_ident i).aemeasurable_fst.nullMeasurable hmS
  have hcard_le : ((I n).card : ℝ) ≤ n := by
    have hle := Finset.card_le_card (hI_sub n hn)
    rw [Int.card_Ico, sub_zero, Int.toNat_natCast] at hle; exact_mod_cast hle
  have hpairs : (∑ i ∈ I n, ∑ j ∈ (I n).erase i, P.real (F i ∩ F j)) ≤
      (((I n).card : ℝ) * p n) * ((n : ℝ) * p n) := calc
    ∑ i ∈ I n, ∑ j ∈ (I n).erase i, P.real (F i ∩ F j)
      = ∑ i ∈ I n, (((I n).erase i).card : ℝ) * p n ^ 2 := Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.sum_congr rfl fun j hj ↦ by
            rw [measureReal_inter_preimage_eq h_indep h_ident hmS hmS
              (Finset.ne_of_mem_erase hj).symm, ← sq], Finset.sum_const, nsmul_eq_mul]; rfl
    _ ≤ ∑ _i ∈ I n, ((I n).card : ℝ) * p n ^ 2 := Finset.sum_le_sum fun _ _ ↦
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr Finset.card_erase_le) (sq_nonneg _)
    _ = (((I n).card : ℝ) * p n) * (((I n).card : ℝ) * p n) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (((I n).card : ℝ) * p n) * ((n : ℝ) * p n) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard_le measureReal_nonneg)
            (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg)
  linarith

section ShiftAndPunctured

variable {A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
  (hA_sum : Summable fun i : ℤ ↦ ‖A i‖) (h_indep : iIndepFun Z P)
  (h_ident : ∀ i : ℤ, IdentDistrib (Z i) (Z 0) P P)
  {ν : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
  (hRV : IsVaguelyRegularlyVarying (Z 0) P ν α) (hα : 1 < α)
include hA_sum h_indep h_ident hRV hα

private lemma indepFun_punctured_windowWeight_tsum (n : ℕ) (i : ℤ) :
    (fun ω ↦ ∑' l : ℤ, if l = i then 0 else windowWeight A n l (Z l ω)) ⟂ᵢ[P] Z i := by
  let S : Set ℤ := ({i} : Set ℤ)ᶜ; let T : Set ℤ := {i}
  have hmZ : ∀ l : ℤ, AEMeasurable (Z l) P := fun l ↦ (h_ident l).aemeasurable_fst
  let Z_mk : ℤ → Ω → EuclideanSpace ℝ (Fin d) := fun l ↦ (hmZ l).mk (Z l)
  let f : Ω → (S → EuclideanSpace ℝ (Fin d)) := fun ω l ↦ Z_mk l.val ω
  let g : Ω → (T → EuclideanSpace ℝ (Fin d)) := fun ω l ↦ Z_mk l.val ω
  have hf_meas : Measurable f := measurable_pi_iff.mpr fun l ↦ (hmZ l.val).measurable_mk
  have hg_meas : Measurable g := measurable_pi_iff.mpr fun l ↦ (hmZ l.val).measurable_mk
  have hfg : f ⟂ᵢ[P] g := (h_indep.congr fun l ↦ (hmZ l).ae_eq_mk).indepFun_set S T
    (Set.disjoint_singleton_right.mpr fun h ↦ h rfl) fun l ↦ (hmZ l).measurable_mk
  let QS : Measure (S → EuclideanSpace ℝ (Fin d)) := P.map f
  let _ : IsProbabilityMeasure QS :=
    (Measure.isProbabilityMeasure_map_iff hf_meas.aemeasurable).mpr inferInstance
  let W : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    fun l ↦ if l = i then 0 else windowWeight A n l
  have hW_sum : Summable fun l : ℤ ↦ ‖W l‖ :=
    (summable_norm_windowWeight hA_sum n).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun l ↦ by dsimp only [W]; split_ifs <;> simp
  let i1 : S := ⟨i + 1, by simp [S]⟩
  let Y : ℤ → (S → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
    fun l z ↦ if h : l ≠ i then z ⟨l, h⟩ else z i1
  have hY_meas : ∀ l : ℤ, Measurable (Y l) := fun l ↦ by
    dsimp only [Y]; split_ifs with h
    · exact measurable_pi_apply (⟨l, h⟩ : S)
    · exact measurable_pi_apply i1
  have hY_map : ∀ l : ℤ, QS.map (Y l) = P.map (Z 0) := fun l ↦ by
    dsimp only [QS]; rw [Measure.map_map (hY_meas l) hf_meas]
    by_cases h : l ≠ i
    · rw [show Y l ∘ f = Z_mk l from funext fun _ ↦ by simp [Y, f, h]]
      exact (Measure.map_congr (hmZ l).ae_eq_mk.symm).trans (h_ident l).map_eq
    · rw [show Y l ∘ f = Z_mk (i + 1) from funext fun _ ↦ by simp [Y, f, h, i1]]
      exact (Measure.map_congr (hmZ (i + 1)).ae_eq_mk.symm).trans (h_ident (i + 1)).map_eq
  have hY_ident : ∀ l : ℤ, IdentDistrib (Y l) (Y 0) QS QS := fun l ↦
    ⟨(hY_meas l).aemeasurable, (hY_meas 0).aemeasurable, (hY_map l).trans (hY_map 0).symm⟩
  have hY0_int : Integrable (Y 0) QS :=
    (IdentDistrib.integrable_iff ⟨(hY_meas 0).aemeasurable, hmZ 0, hY_map 0⟩).mpr
      (integrable_innovation h_ident hRV hα 0)
  let φ : (S → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ ∑' l : ℤ, W l (Y l z)
  have hφ_ae : AEMeasurable φ QS :=
    (ae_summable_and_integrable_tsum_op hW_sum hY_ident hY0_int).2.2.1.aemeasurable
  have hind_mk := hfg.comp₀ hf_meas.aemeasurable hg_meas.aemeasurable hφ_ae
    (measurable_pi_apply (⟨i, rfl⟩ : T)).aemeasurable
  have hae_eq : (φ ∘ f) =ᵐ[P]
      fun ω ↦ ∑' l : ℤ, if l = i then 0 else windowWeight A n l (Z l ω) := by
    filter_upwards [ae_all_iff.mpr fun l ↦ (hmZ l).ae_eq_mk] with ω hω
    dsimp only [Function.comp_apply, φ, W, Y, f]; refine tsum_congr fun l ↦ ?_
    by_cases h : l = i
    · simp [h]
    · simp [h, hω l]; rfl
  exact hind_mk.congr hae_eq (hmZ i).ae_eq_mk.symm

private lemma measureReal_not_mem_smul_inter_inner_le
    (𝒜 : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (h𝒜 : (𝒜 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) = totalCoeff A)
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ_meas : MeasurableSet Γ)
    {n : ℕ} (hn1 : 1 ≤ n) {ε τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ) (i : ℤ)
    (hop : ‖(𝒜 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) -
      windowWeight A n i‖ ≤ τ * (ε / 2)) :
    P.real {ω | partialSum A Z n 0 ω ∉ (n : ℝ) • Γ ∧
        𝒜 (Z i ω) ∈ (n : ℝ) • innerCthickening ε Γ} ≤
      (P.real {ω | (n : ℝ) * (ε / 4) < ‖partialSum A Z n 0 ω‖} +
        P.real {ω | (n : ℝ) * (ε / (4 * coeffAbsSum A)) < ‖Z 0 ω‖}) *
          P.real {ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • Γ} + P.real {ω | (n : ℝ) * τ⁻¹ < ‖Z 0 ω‖} := by
  let _ : NeZero d := neZero_of_rv hRV
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn1)
  have hB_pos : 0 < coeffAbsSum A := coeffAbsSum_pos hA_sum 𝒜 h𝒜
  let 𝒜_clm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) := 𝒜
  let R_i : Ω → EuclideanSpace ℝ (Fin d) :=
    fun ω ↦ ∑' l : ℤ, if l = i then 0 else windowWeight A n l (Z l ω)
  have hae_fub : ∀ᵐ ω ∂P, partialSum A Z n 0 ω = windowWeight A n i (Z i ω) + R_i ω := by
    filter_upwards [partialSum_ae_eq_tsum_windowWeight hA_sum h_ident hRV hα n 0,
      (ae_summable_and_integrable_tsum_op (summable_norm_windowWeight hA_sum n) h_ident
        (integrable_innovation h_ident hRV hα 0)).2.1] with ω hS hsum
    simp only [sub_zero] at hS
    have hsub := (hsum.hasSum.sub (hasSum_ite_eq i (windowWeight A n i (Z i ω)))).tsum_eq
    rw [show (fun l ↦ windowWeight A n l (Z l ω) - if l = i then windowWeight A n i (Z i ω) else 0)
      = fun l ↦ if l = i then 0 else windowWeight A n l (Z l ω) from
      funext fun l ↦ by by_cases h : l = i <;> simp [h]] at hsub
    dsimp only [R_i]; rw [hsub, hS, add_sub_cancel]
  have hsplit : P.real {ω | partialSum A Z n 0 ω ∉ (n : ℝ) • Γ ∧
        𝒜 (Z i ω) ∈ (n : ℝ) • innerCthickening ε Γ} ≤
      P.real ({ω | (n : ℝ) * (ε / 2) < ‖R_i ω‖} ∩ {ω | 𝒜 (Z i ω) ∈ (n : ℝ) • Γ}) +
        P.real {ω | (n : ℝ) * (ε / 2) < ‖(𝒜_clm - windowWeight A n i) (Z i ω)‖} := by
    refine measureReal_le_add_of_ae_subset hae_fub fun ω ⟨hnotΓ, hin⟩ hω_eq ↦ ?_
    have hAΓ := Set.smul_set_mono (innerCthickening_subset ε Γ) hin
    rw [smul_innerCthickening hn_pos ε Γ] at hin
    have hgt : (n : ℝ) * ε < ‖(windowWeight A n i - 𝒜_clm) (Z i ω) + R_i ω‖ := by
      by_contra hle; push Not at hle
      have heq : 𝒜 (Z i ω) + ((windowWeight A n i - 𝒜_clm) (Z i ω) + R_i ω) =
          partialSum A Z n 0 ω := by rw [hω_eq, sub_apply]; dsimp [𝒜_clm]; abel
      exact hnotΓ (heq ▸ add_mem_of_mem_innerCthickening hin hle)
    by_cases hR : (n : ℝ) * (ε / 2) < ‖R_i ω‖
    · exact Or.inl ⟨hR, hAΓ⟩
    · refine Or.inr ?_
      have htri := norm_add_le ((windowWeight A n i - 𝒜_clm) (Z i ω)) (R_i ω)
      have hrev : ‖(windowWeight A n i - 𝒜_clm) (Z i ω)‖ =
          ‖(𝒜_clm - windowWeight A n i) (Z i ω)‖ := by rw [← neg_sub 𝒜_clm, neg_apply, norm_neg]
      simp only [Set.mem_ofPred_eq]; linarith [not_lt.mp hR]
  have hm_Γ : MeasurableSet (𝒜 ⁻¹' ((n : ℝ) • Γ)) :=
    𝒜.continuous.measurable (measurableSet_nat_smul n hΓ_meas)
  have hind := (indepFun_punctured_windowWeight_tsum hA_sum h_indep h_ident hRV hα n i)
    |>.measure_inter_preimage_eq_mul {v | (n : ℝ) * (ε / 2) < ‖v‖} (𝒜 ⁻¹' ((n : ℝ) • Γ))
    (isOpen_lt continuous_const continuous_norm).measurableSet hm_Γ
  have hfactor : P.real ({ω | (n : ℝ) * (ε / 2) < ‖R_i ω‖} ∩ {ω | 𝒜 (Z i ω) ∈ (n : ℝ) • Γ}) =
      P.real {ω | (n : ℝ) * (ε / 2) < ‖R_i ω‖} * P.real {ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • Γ} := by
    change P.real (R_i ⁻¹' {v | (n : ℝ) * (ε / 2) < ‖v‖} ∩ Z i ⁻¹' (𝒜 ⁻¹' ((n : ℝ) • Γ))) = _
    rw [measureReal_def, hind, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
    exact congrArg (_ * ·) (measureReal_preimage_eq h_ident hm_Γ i)
  have hR_le : P.real {ω | (n : ℝ) * (ε / 2) < ‖R_i ω‖} ≤
      P.real {ω | (n : ℝ) * (ε / 4) < ‖partialSum A Z n 0 ω‖} +
        P.real {ω | (n : ℝ) * (ε / (4 * coeffAbsSum A)) < ‖Z 0 ω‖} := by
    rw [show P.real {ω | (n : ℝ) * (ε / (4 * coeffAbsSum A)) < ‖Z 0 ω‖} =
        P.real {ω | (n : ℝ) * (ε / (4 * coeffAbsSum A)) < ‖Z i ω‖} from
      (measureReal_preimage_eq h_ident (S := {v | (n : ℝ) * (ε / (4 * coeffAbsSum A)) < ‖v‖})
        (isOpen_lt continuous_const continuous_norm).measurableSet i).symm]
    refine measureReal_le_add_of_ae_subset hae_fub fun ω hR_gt hω_eq ↦ ?_
    by_contra hnot
    rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_or, not_lt, not_lt] at hnot
    have hw : ‖windowWeight A n i (Z i ω)‖ ≤ (n : ℝ) * (ε / 4) := calc
      ‖windowWeight A n i (Z i ω)‖ ≤ coeffAbsSum A * ((n : ℝ) * (ε / (4 * coeffAbsSum A))) :=
        ((windowWeight A n i).le_opNorm _).trans
          (mul_le_mul (norm_windowWeight_le hA_sum n i) hnot.2 (norm_nonneg _) hB_pos.le)
      _ = (n : ℝ) * (ε / 4) := by field_simp [hB_pos.ne']
    have hsub_eq : R_i ω = partialSum A Z n 0 ω - windowWeight A n i (Z i ω) := by
      rw [hω_eq, add_sub_cancel_left]
    rw [Set.mem_ofPred_eq, hsub_eq] at hR_gt
    linarith [norm_sub_le (partialSum A Z n 0 ω) (windowWeight A n i (Z i ω)), hnot.1]
  have hop_le : P.real {ω | (n : ℝ) * (ε / 2) < ‖(𝒜_clm - windowWeight A n i) (Z i ω)‖} ≤
      P.real {ω | (n : ℝ) * τ⁻¹ < ‖Z 0 ω‖} := by
    rw [show P.real {ω | (n : ℝ) * τ⁻¹ < ‖Z 0 ω‖} = P.real {ω | (n : ℝ) * τ⁻¹ < ‖Z i ω‖} from
      (measureReal_preimage_eq h_ident (S := {v | (n : ℝ) * τ⁻¹ < ‖v‖})
        (isOpen_lt continuous_const continuous_norm).measurableSet i).symm]
    refine measureReal_mono (fun ω (hω : (n : ℝ) * (ε / 2) < _) ↦ ?_) (measure_ne_top P _)
    have hlt := hω.trans_le (((𝒜_clm - windowWeight A n i).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hop (norm_nonneg _)))
    exact (mul_inv_lt_iff₀ hτ).mpr (by nlinarith [hε])
  rw [hfactor] at hsplit
  exact hsplit.trans (add_le_add (mul_le_mul_of_nonneg_right hR_le measureReal_nonneg) hop_le)

/-- Shift invariance of the symmetric-difference probability between $B_m(n, \Gamma)$ and
$\{\exists i \in \{m, \dots, m + n - 1\},\, \mathcal{A} Z_i \in n \Gamma\}$ for every $n \in
\mathbb{N}$ and $m \in \mathbb{Z}$. -/
theorem measureReal_symmDiff_rareEvent_shift_eq
    (𝒜 : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : MeasurableSet Γ) (n : ℕ) (m : ℤ) :
    P.real (symmDiff (rareEvent A Z n Γ m)
        {ω | ∃ i ∈ Finset.Ico m (m + (n : ℤ)), 𝒜 (Z i ω) ∈ (n : ℝ) • Γ}) =
      P.real (symmDiff (rareEvent A Z n Γ 0)
        {ω | ∃ i ∈ Finset.Ico (0 : ℤ) (n : ℤ), 𝒜 (Z i ω) ∈ (n : ℝ) • Γ}) := by
  let S₀ : Finset ℤ := Finset.Ico (0 : ℤ) (n : ℤ)
  let β := EuclideanSpace ℝ (Fin d) × (S₀ → EuclideanSpace ℝ (Fin d))
  let Φ : (ℤ → EuclideanSpace ℝ (Fin d)) → β :=
    fun z ↦ (seqPartialSum A n 0 z, fun i : S₀ ↦ 𝒜 (z i.val))
  have hΦ : AEMeasurable Φ (P.map fun ω (i : ℤ) ↦ Z i ω) :=
    (aemeasurable_seqPartialSum hA_sum h_indep h_ident hRV hα n 0).prodMk
      (aemeasurable_pi_iff.mpr fun i ↦
        (𝒜.continuous.comp (continuous_apply i.val)).measurable.aemeasurable)
  let f : Ω → β := fun ω ↦ (partialSum A Z n m ω, fun i : S₀ ↦ 𝒜 (Z (i.val + m) ω))
  let g : Ω → β := fun ω ↦ (partialSum A Z n 0 ω, fun i : S₀ ↦ 𝒜 (Z i.val ω))
  have hf : AEMeasurable f P := (aemeasurable_partialSum hA_sum h_ident hRV hα n m).prodMk
    (aemeasurable_pi_iff.mpr fun i ↦
      𝒜.continuous.measurable.comp_aemeasurable (h_ident (i.val + m)).aemeasurable_fst)
  have hg : AEMeasurable g P := (aemeasurable_partialSum hA_sum h_ident hRV hα n 0).prodMk
    (aemeasurable_pi_iff.mpr fun i ↦
      𝒜.continuous.measurable.comp_aemeasurable (h_ident i.val).aemeasurable_fst)
  have hid := identDistrib_comp_reindexed_seq h_indep h_ident (Equiv.addRight m) Φ hΦ hf hg
    (fun ω ↦ Prod.ext (by
      dsimp only [f, Φ]; rw [← zero_add m, partialSum_add_shift A Z n 0 m ω,
        partialSum_eq_seqPartialSum A (shiftedNoise Z m) n 0 ω]
      simp only [zero_add, shiftedNoise_apply]; rfl) rfl)
    (fun ω ↦ Prod.ext (partialSum_eq_seqPartialSum A Z n 0 ω) rfl)
  let hm_smul := measurableSet_nat_smul n hΓ
  let T : Set β := symmDiff (Prod.fst ⁻¹' ((n : ℝ) • Γ))
    (⋃ i : S₀, (fun p : β ↦ p.2 i) ⁻¹' ((n : ℝ) • Γ))
  have hT : MeasurableSet T := (hm_smul.preimage measurable_fst).symmDiff
    (MeasurableSet.iUnion fun i ↦ hm_smul.preimage ((measurable_pi_apply i).comp measurable_snd))
  have hpre_f : f ⁻¹' T = symmDiff (rareEvent A Z n Γ m)
      {ω | ∃ j ∈ Finset.Ico m (m + (n : ℤ)), 𝒜 (Z j ω) ∈ (n : ℝ) • Γ} := by
    rw [rareEvent_def]
    change symmDiff (f ⁻¹' (Prod.fst ⁻¹' ((n : ℝ) • Γ))) (f ⁻¹' ⋃ i : S₀, _) = _; congr 1; ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Subtype.exists, S₀, Finset.mem_Ico,
      Set.mem_ofPred_eq, f]
    exact ⟨fun ⟨i, ⟨h1, h2⟩, hA⟩ ↦ ⟨i + m, ⟨by omega, by omega⟩, hA⟩,
      fun ⟨j, ⟨h1, h2⟩, hA⟩ ↦ ⟨j - m, ⟨by omega, by omega⟩, by simpa [sub_add_cancel] using hA⟩⟩
  have hpre_g : g ⁻¹' T = symmDiff (rareEvent A Z n Γ 0)
      {ω | ∃ i ∈ Finset.Ico (0 : ℤ) (n : ℤ), 𝒜 (Z i ω) ∈ (n : ℝ) • Γ} := by
    rw [rareEvent_def]
    change symmDiff (g ⁻¹' (Prod.fst ⁻¹' ((n : ℝ) • Γ))) (g ⁻¹' ⋃ i : S₀, _) = _; congr 1
    ext ω; simp [S₀, g]
  rw [← hpre_f, ← hpre_g, measureReal_def, measureReal_def, hid.measure_mem_eq hT]

end ShiftAndPunctured

end PureNoiseAndShift

/-! ### 4. Short-Memory Portmanteau Bounds, Catastrophe Equivalence, and Double Jumps -/

section ShortMemoryCatastrophe

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
  {Z : ℤ → Ω → EuclideanSpace ℝ (Fin d)} (h_indep : iIndepFun Z P)
  (h_ident : ∀ i : ℤ, IdentDistrib (Z i) (Z 0) P P) (hmean0 : ∫ ω, Z 0 ω ∂P = 0)
  {ν : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
  (hRV : IsVaguelyRegularlyVarying (Z 0) P ν α) (hα : 1 < α)
  {A : ℤ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
  (hA_sum : Summable fun i : ℤ ↦ ‖A i‖)
  (𝒜 : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
  (h𝒜 : (𝒜 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) = totalCoeff A)
include h_indep h_ident hmean0 hRV hα hA_sum h𝒜

/-- Short-memory secondary-sum tail negligibility relative to $n P(\|Z_0\| > n)$: under
$\sum_{i \in \mathbb{Z}} \|A_i\| < \infty$ and $\mathcal{A} = \sum_{i \in \mathbb{Z}} A_i$,
$P(\|D_n\| > n \varepsilon) / (n P(\|Z_0\| > n)) \to 0$ for every $\varepsilon > 0$. -/
theorem tendsto_secondarySum_shortMemory_div_norm_tail_zero {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real {ω | (n : ℝ) * ε <
      ‖secondarySum A (𝒜 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) Z n ω‖} /
        ((n : ℝ) * P.real {ω | (n : ℝ) < ‖Z 0 ω‖})) atTop (𝓝 0) := by
  let _ : NeZero d := neZero_of_rv hRV
  exact tendsto_secondarySum_norm_gt_div_norm_tail_zero h_indep h_ident hmean0 hRV hα
    (coeffAbsSum_pos hA_sum 𝒜 h𝒜) (fun i n ↦ norm_secondaryWeight_le hA_sum h𝒜 n i)
    (summable_norm_secondaryWeight hA_sum)
    (tendsto_tsum_norm_secondaryWeight_div_zero hA_sum h𝒜) hε

/-- Short-memory secondary-sum tail negligibility relative to $n P(\mathcal{A} Z_0 \in n \Gamma)$:
under $\sum_{i \in \mathbb{Z}} \|A_i\| < \infty$, $\mathcal{A} = \sum_{i \in \mathbb{Z}} A_i$, and
`IsFailureSet ν 𝒜 Γ`, $P(\|D_n\| > n \varepsilon) / (n P(\mathcal{A} Z_0 \in n \Gamma)) \to 0$ for
every $\varepsilon > 0$. -/
theorem tendsto_secondarySum_shortMemory_div_smul_zero
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFailureSet ν 𝒜 Γ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real {ω | (n : ℝ) * ε <
      ‖secondarySum A (𝒜 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) Z n ω‖} /
        ((n : ℝ) * P.real {ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • Γ})) atTop (𝓝 0) := by
  let _ : NeZero d := neZero_of_rv hRV
  exact tendsto_secondarySum_norm_gt_div_smul_zero h_indep h_ident hmean0 hRV hα 𝒜 hΓ
    (coeffAbsSum_pos hA_sum 𝒜 h𝒜) (fun i n ↦ norm_secondaryWeight_le hA_sum h𝒜 n i)
    (summable_norm_secondaryWeight hA_sum)
    (tendsto_tsum_norm_secondaryWeight_div_zero hA_sum h𝒜) hε

private lemma eventually_rareEvent_div_single_tail_bounds
    {Ψ Γ : Set (EuclideanSpace ℝ (Fin d))} (hΨ_bdd : ∃ δ₀ > 0, Ψ ⊆ (Metric.closedBall 0 δ₀)ᶜ)
    (hΓ : IsFailureSet ν 𝒜 Γ) {η : ℝ} (hη : 0 < η) :
    (∀ᶠ n : ℕ in atTop, (tailMeasureEuclidean ν).real (𝒜 ⁻¹' interior Ψ) /
        (tailMeasureEuclidean ν).real (𝒜 ⁻¹' Γ) - η ≤
      P.real (rareEvent A Z n Ψ 0) / ((n : ℝ) * P.real {ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • Γ})) ∧
    (∀ᶠ n : ℕ in atTop, P.real (rareEvent A Z n Ψ 0) /
        ((n : ℝ) * P.real {ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • Γ}) ≤
      (tailMeasureEuclidean ν).real (𝒜 ⁻¹' closure Ψ) /
        (tailMeasureEuclidean ν).real (𝒜 ⁻¹' Γ) + η) := by
  obtain ⟨δ₀, hδ₀, hΨ⟩ := hΨ_bdd; let cΓ : ℝ := (tailMeasureEuclidean ν).real (𝒜 ⁻¹' Γ)
  let 𝒜_clm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) := 𝒜
  refine ⟨?_, ?_⟩
  · obtain ⟨ε, hε_lt, hε_pos⟩ := (((tendsto_preimage_innerCthickening ν 𝒜
      ⟨δ₀, hδ₀, hΨ⟩).div_const cΓ).eventually
        (lt_mem_nhds (sub_lt_self _ (show 0 < η / 3 by positivity)))
      |>.and self_mem_nhdsWithin).exists
    let Ψ_in := innerCthickening ε Ψ
    have hΨ_in_bdd : ∃ r > 0, Ψ_in ⊆ (Metric.closedBall 0 r)ᶜ :=
      ⟨δ₀, hδ₀, (innerCthickening_subset ε Ψ).trans hΨ⟩
    have hmain_low := le_liminf_mainPart_div_single_tail h_indep h_ident hmean0 hRV hα 𝒜
      hΨ_in_bdd hΓ
    rw [(isOpen_innerCthickening ε Ψ).interior_eq] at hmain_low
    have hlt_liminf : (tailMeasureEuclidean ν).real (𝒜 ⁻¹' interior Ψ) / cΓ - 2 * (η / 3) <
        Filter.liminf (fun n : ℕ ↦ P.real {ω | mainPart 𝒜_clm Z n ω ∈ (n : ℝ) • Ψ_in} /
          ((n : ℝ) * P.real {ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • Γ})) atTop := by
      dsimp only [cΓ, 𝒜_clm] at hε_lt ⊢; linarith [hε_lt, hmain_low]
    have hev_main := eventually_lt_of_lt_liminf hlt_liminf
      ⟨0, eventually_map.mpr (Eventually.of_forall fun _ ↦
        div_nonneg measureReal_nonneg (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg))⟩
    have hev_sec := (tendsto_secondarySum_shortMemory_div_smul_zero h_indep h_ident hmean0
      hRV hα hA_sum 𝒜 h𝒜 hΓ hε_pos).eventually (gt_mem_nhds (show 0 < η / 3 by positivity))
    filter_upwards [eventually_ge_atTop 1, hev_main, hev_sec] with n hn1 hmn hsc
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn1)
    have hinc : P.real {ω | mainPart 𝒜_clm Z n ω ∈ (n : ℝ) • Ψ_in} ≤
        P.real (rareEvent A Z n Ψ 0) + P.real {ω | (n : ℝ) * ε < ‖secondarySum A 𝒜_clm Z n ω‖} :=
      measureReal_le_add_of_ae_subset
        (partialSum_zero_ae_eq_mainPart_add_secondarySum hA_sum h_ident hRV hα 𝒜_clm n)
        fun ω hωC hω_eq ↦ by
          by_cases hD : (n : ℝ) * ε < ‖secondarySum A 𝒜_clm Z n ω‖
          · exact Or.inr hD
          · rw [Set.mem_ofPred_eq, smul_innerCthickening hn_pos ε Ψ] at hωC
            exact Or.inl <| mem_rareEvent_iff.mpr <| hω_eq ▸
              add_mem_of_mem_innerCthickening hωC (not_lt.mp hD)
    have hdiv := div_le_div_of_nonneg_right
      (c := (n : ℝ) * P.real {ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • Γ}) hinc
      (mul_nonneg hn_pos.le measureReal_nonneg)
    rw [add_div] at hdiv; linarith
  · have hev_ε := (((tendsto_preimage_cthickening ν 𝒜 ⟨δ₀, hδ₀, hΨ⟩).div_const cΓ).eventually
      (gt_mem_nhds (lt_add_of_pos_right _ (show 0 < η / 3 by positivity)))).and
      (eventually_nhdsWithin_iff.mpr ((gt_mem_nhds (half_pos hδ₀)).mono fun _ hx _ ↦ hx))
    obtain ⟨ε, ⟨hε_gt, hε_lt_half⟩, hε_pos⟩ := (hev_ε.and self_mem_nhdsWithin).exists
    let Ψ_out := Metric.cthickening ε Ψ
    have hΨ_out_bdd : ∃ r > 0, Ψ_out ⊆ (Metric.closedBall 0 r)ᶜ := ⟨(δ₀ - ε) / 2, by linarith,
      cthickening_subset_compl_closedBall hΨ hε_pos.le (hε_lt_half.trans (half_lt_self hδ₀))⟩
    have hmain_up := limsup_mainPart_div_single_tail_le h_indep h_ident hmean0 hRV hα 𝒜
      hΨ_out_bdd hΓ
    rw [Metric.isClosed_cthickening.closure_eq] at hmain_up
    have hev_main := eventually_lt_of_limsup_lt
      (hmain_up.trans_lt (lt_add_of_pos_right _ (show 0 < η / 3 by positivity)))
      (isBoundedUnder_mainPart_div_single_tail h_indep h_ident hmean0 hRV hα 𝒜 hΨ_out_bdd hΓ)
    have hev_sec := (tendsto_secondarySum_shortMemory_div_smul_zero h_indep h_ident hmean0
      hRV hα hA_sum 𝒜 h𝒜 hΓ hε_pos).eventually (gt_mem_nhds (show 0 < η / 3 by positivity))
    filter_upwards [eventually_ge_atTop 1, hev_main, hev_sec] with n hn1 hmn hsc
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn1)
    have hinc : P.real (rareEvent A Z n Ψ 0) ≤
        P.real {ω | mainPart 𝒜_clm Z n ω ∈ (n : ℝ) • Ψ_out} +
          P.real {ω | (n : ℝ) * ε < ‖secondarySum A 𝒜_clm Z n ω‖} :=
      measureReal_le_add_of_ae_subset
        (partialSum_zero_ae_eq_mainPart_add_secondarySum hA_sum h_ident hRV hα 𝒜_clm n)
        fun ω hωS hω_eq ↦ by
          by_cases hD : (n : ℝ) * ε < ‖secondarySum A 𝒜_clm Z n ω‖
          · exact Or.inr hD
          · rw [mem_rareEvent_iff, hω_eq] at hωS
            rw [Set.mem_ofPred_eq, smul_cthickening hn_pos ε Ψ]
            exact Or.inl (mem_cthickening_of_add_mem hωS (not_lt.mp hD))
    have hdiv := div_le_div_of_nonneg_right
      (c := (n : ℝ) * P.real {ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • Γ}) hinc
      (mul_nonneg hn_pos.le measureReal_nonneg)
    rw [add_div] at hdiv; linarith

/-- Portmanteau lower bound for $P(S_0^n \in n \Psi) / (n P(\mathcal{A} Z_0 \in n \Gamma))$ for
any set $\Psi$ bounded away from the origin (without requiring $\Psi$ to be a continuity set). -/
theorem le_liminf_rareEvent_div_single_tail
    {Ψ Γ : Set (EuclideanSpace ℝ (Fin d))} (hΨ_bdd : ∃ δ₀ > 0, Ψ ⊆ (Metric.closedBall 0 δ₀)ᶜ)
    (hΓ : IsFailureSet ν 𝒜 Γ) :
    (tailMeasureEuclidean ν).real (𝒜 ⁻¹' interior Ψ) / (tailMeasureEuclidean ν).real (𝒜 ⁻¹' Γ) ≤
      Filter.liminf (fun n : ℕ ↦ P.real (rareEvent A Z n Ψ 0) /
        ((n : ℝ) * P.real {ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • Γ})) atTop := by
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ P.real (rareEvent A Z n Ψ 0) /
      ((n : ℝ) * P.real {ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • Γ})) :=
    ⟨_, Filter.eventually_map.mpr (eventually_rareEvent_div_single_tail_bounds h_indep h_ident
      hmean0 hRV hα hA_sum 𝒜 h𝒜 hΨ_bdd hΓ zero_lt_one).2⟩
  refine le_of_forall_pos_le_add fun η hη ↦ sub_le_iff_le_add.mp <|
    le_liminf_of_le hbdd.isCoboundedUnder_ge (eventually_rareEvent_div_single_tail_bounds h_indep
      h_ident hmean0 hRV hα hA_sum 𝒜 h𝒜 hΨ_bdd hΓ hη).1

/-- Portmanteau upper bound for $P(S_0^n \in n \Psi) / (n P(\mathcal{A} Z_0 \in n \Gamma))$ for
any set $\Psi$ bounded away from the origin (without requiring $\Psi$ to be a continuity set). -/
theorem limsup_rareEvent_div_single_tail_le
    {Ψ Γ : Set (EuclideanSpace ℝ (Fin d))} (hΨ_bdd : ∃ δ₀ > 0, Ψ ⊆ (Metric.closedBall 0 δ₀)ᶜ)
    (hΓ : IsFailureSet ν 𝒜 Γ) :
    Filter.limsup (fun n : ℕ ↦ P.real (rareEvent A Z n Ψ 0) /
        ((n : ℝ) * P.real {ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • Γ})) atTop ≤
      (tailMeasureEuclidean ν).real (𝒜 ⁻¹' closure Ψ) / (tailMeasureEuclidean ν).real (𝒜 ⁻¹' Γ) :=
  le_of_forall_pos_le_add fun _ hη ↦ limsup_le_of_le
    (isCoboundedUnder_le_of_eventually_le atTop (Eventually.of_forall fun _ ↦
      div_nonneg measureReal_nonneg (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg)))
    (eventually_rareEvent_div_single_tail_bounds h_indep h_ident hmean0 hRV hα hA_sum 𝒜 h𝒜
      hΨ_bdd hΓ hη).2

/-- Portmanteau lower bound for $P(S_0^n \in n \Gamma) / (n P(\|\mathcal{A} Z_0\| \ge n))$ for any
set $\Gamma$ bounded away from $0$ (without assuming $\nu \circ \mathcal{A}^{-1}$-continuity). -/
theorem le_liminf_rareEvent_div_norm_ge
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ_bdd : ∃ δ₀ > 0, Γ ⊆ (Metric.closedBall 0 δ₀)ᶜ) :
    (tailMeasureEuclidean ν).real (𝒜 ⁻¹' interior Γ) /
        (tailMeasureEuclidean ν).real {y | 1 ≤ ‖𝒜 y‖} ≤
      Filter.liminf (fun n : ℕ ↦ P.real (rareEvent A Z n Γ 0) /
        ((n : ℝ) * P.real {ω | (n : ℝ) ≤ ‖𝒜 (Z 0 ω)‖})) atTop := by
  refine (le_liminf_rareEvent_div_single_tail h_indep h_ident hmean0 hRV hα hA_sum 𝒜 h𝒜 hΓ_bdd
    (isFailureSet_unitNormGe (h_ident 0).aemeasurable_snd hRV 𝒜)).trans_eq (Filter.liminf_congr ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn; rw [setOf_mem_smul_unitNormGe (Z 0) 𝒜 hn]

/-- Portmanteau upper bound for $P(S_0^n \in n \Gamma) / (n P(\|\mathcal{A} Z_0\| \ge n))$ for any
set $\Gamma$ bounded away from $0$ (without assuming $\nu \circ \mathcal{A}^{-1}$-continuity). -/
theorem limsup_rareEvent_div_norm_ge_le
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ_bdd : ∃ δ₀ > 0, Γ ⊆ (Metric.closedBall 0 δ₀)ᶜ) :
    Filter.limsup (fun n : ℕ ↦ P.real (rareEvent A Z n Γ 0) /
        ((n : ℝ) * P.real {ω | (n : ℝ) ≤ ‖𝒜 (Z 0 ω)‖})) atTop ≤
      (tailMeasureEuclidean ν).real (𝒜 ⁻¹' closure Γ) /
        (tailMeasureEuclidean ν).real {y | 1 ≤ ‖𝒜 y‖} := by
  refine (Filter.limsup_congr ?_).trans_le (limsup_rareEvent_div_single_tail_le h_indep h_ident
    hmean0 hRV hα hA_sum 𝒜 h𝒜 hΓ_bdd (isFailureSet_unitNormGe (h_ident 0).aemeasurable_snd hRV 𝒜))
  filter_upwards [eventually_ge_atTop 1] with n hn; rw [setOf_mem_smul_unitNormGe (Z 0) 𝒜 hn]

/-- Continuity-set limit $P(S_0^n \in n \Gamma) / (n P(\|\mathcal{A} Z_0\| \ge n)) \to
\nu_{\mathbb{R}^d}(\mathcal{A}^{-1} \Gamma) / \nu_{\mathbb{R}^d}(\{y : \|\mathcal{A} y\| \ge 1\})$
when $\nu_{\mathbb{R}^d}(\partial(\mathcal{A}^{-1} \Gamma)) = 0$. -/
theorem tendsto_rareEvent_div_norm_ge
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ_bdd : ∃ δ₀ > 0, Γ ⊆ (Metric.closedBall 0 δ₀)ᶜ)
    (hΓ_front : tailMeasureEuclidean ν (frontier (𝒜 ⁻¹' Γ)) = 0) :
    Tendsto (fun n : ℕ ↦ P.real (rareEvent A Z n Γ 0) /
        ((n : ℝ) * P.real {ω | (n : ℝ) ≤ ‖𝒜 (Z 0 ω)‖})) atTop
      (𝓝 ((tailMeasureEuclidean ν).real (𝒜 ⁻¹' Γ) /
        (tailMeasureEuclidean ν).real {y | 1 ≤ ‖𝒜 y‖})) := by
  obtain ⟨hint_eq, hcl_eq⟩ := preimage_interior_closure_eq ν 𝒜 hΓ_bdd hΓ_front
  have hlo := le_liminf_rareEvent_div_norm_ge h_indep h_ident hmean0 hRV hα hA_sum 𝒜 h𝒜 hΓ_bdd
  have hhi := limsup_rareEvent_div_norm_ge_le h_indep h_ident hmean0 hRV hα hA_sum 𝒜 h𝒜 hΓ_bdd
  rw [hint_eq] at hlo; rw [hcl_eq] at hhi
  have hev_up := ((eventually_ge_atTop 1).and (eventually_rareEvent_div_single_tail_bounds h_indep
    h_ident hmean0 hRV hα hA_sum 𝒜 h𝒜 hΓ_bdd
    (isFailureSet_unitNormGe (h_ident 0).aemeasurable_snd hRV 𝒜) zero_lt_one).2).mono
    fun n ⟨hn, h⟩ ↦ by rwa [setOf_mem_smul_unitNormGe (Z 0) 𝒜 hn] at h
  exact tendsto_of_le_liminf_of_limsup_le hlo hhi ⟨_, eventually_map.mpr hev_up⟩
    ⟨0, eventually_map.mpr (Eventually.of_forall fun _ ↦
      div_nonneg measureReal_nonneg (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg))⟩

/-- Exact rare-event large-deviation limit
$P(S_0^n \in n \Gamma) / (n P(\mathcal{A} Z_0 \in n \Gamma)) \to 1$ for any admissible failure set
$\Gamma$. -/
theorem tendsto_rareEvent_div_single_tail
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFailureSet ν 𝒜 Γ) :
    Tendsto (fun n : ℕ ↦ P.real (rareEvent A Z n Γ 0) /
      ((n : ℝ) * P.real {ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • Γ})) atTop (𝓝 1) := by
  obtain ⟨_, hΓ_bdd, hΓ_pos, hΓ_front⟩ := isFailureSet_iff.mp hΓ
  obtain ⟨hint_eq, hcl_eq⟩ := preimage_interior_closure_eq ν 𝒜 hΓ_bdd hΓ_front
  have hlo := le_liminf_rareEvent_div_single_tail h_indep h_ident hmean0 hRV hα hA_sum 𝒜 h𝒜
    hΓ_bdd hΓ
  have hhi := limsup_rareEvent_div_single_tail_le h_indep h_ident hmean0 hRV hα hA_sum 𝒜 h𝒜
    hΓ_bdd hΓ
  rw [hint_eq, div_self hΓ_pos.ne'] at hlo; rw [hcl_eq, div_self hΓ_pos.ne'] at hhi
  exact tendsto_of_le_liminf_of_limsup_le hlo hhi
    ⟨_, eventually_map.mpr (eventually_rareEvent_div_single_tail_bounds h_indep h_ident hmean0
      hRV hα hA_sum 𝒜 h𝒜 hΓ_bdd hΓ zero_lt_one).2⟩
    ⟨0, eventually_map.mpr (Eventually.of_forall fun _ ↦
      div_nonneg measureReal_nonneg (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg))⟩

/-- Asymptotic equivalence $P(S_0^n \in n \Gamma) \sim n P(\mathcal{A} Z_0 \in n \Gamma)$ for any
admissible failure set $\Gamma$. -/
theorem asymptoticallyEquivalent_rareEvent_single_tail
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFailureSet ν 𝒜 Γ) :
    AsymptoticallyEquivalent (fun n : ℕ ↦ P.real (rareEvent A Z n Γ 0))
      (fun n : ℕ ↦ (n : ℝ) * P.real {ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • Γ}) := by
  refine (asymptoticallyEquivalent_of_tendsto_one ?_
    (tendsto_rareEvent_div_single_tail h_indep h_ident hmean0 hRV hα hA_sum 𝒜 h𝒜 hΓ)).symm
  filter_upwards [eventually_ge_atTop 1,
    eventually_single_tail_pos (h_ident 0).aemeasurable_snd hRV 𝒜 hΓ] with n hn hp
  exact mul_pos (Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)) hp

/-- Eventual positivity of $P(B_0(n, \Gamma))$ and probability-measure instance on the conditioned
measure $P[\cdot \mid B_0(n, \Gamma)]$. -/
theorem eventually_measure_rareEvent_pos
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFailureSet ν 𝒜 Γ) :
    ∀ᶠ n : ℕ in atTop, P (rareEvent A Z n Γ 0) ≠ 0 ∧ 0 < P.real (rareEvent A Z n Γ 0) ∧
      IsProbabilityMeasure (P[|rareEvent A Z n Γ 0]) := by
  filter_upwards [(asymptoticallyEquivalent_iff.mp
    (asymptoticallyEquivalent_rareEvent_single_tail h_indep h_ident hmean0 hRV hα hA_sum 𝒜 h𝒜
      hΓ)).1] with n hne
  have hP_ne : P (rareEvent A Z n Γ 0) ≠ 0 := fun h0 ↦ hne (by simp [measureReal_def, h0])
  exact ⟨hP_ne, lt_of_le_of_ne measureReal_nonneg hne.symm, cond_isProbabilityMeasure hP_ne⟩

private lemma tendsto_partialSum_norm_gt_zero {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ P.real {ω | (n : ℝ) * δ < ‖partialSum A Z n 0 ω‖}) atTop (𝓝 0) := by
  obtain ⟨_, hY_indep, hY_ident, hY_mean, hRV_Y⟩ :=
    transformedWalk_props h_indep h_ident hmean0 hRV hα 𝒜
  let 𝒜_clm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) := 𝒜
  have hmain := hRV_Y.tendsto_finset_sum_norm_gt_zero hY_indep hY_ident hY_mean hα
    zero_lt_one (half_pos hδ) (J := fun n : ℕ ↦ Finset.Ico (0 : ℤ) (n : ℤ))
    fun n _ ↦ by rw [Int.card_Ico, sub_zero, Int.toNat_natCast, one_mul]
  have hsec_prod := (tendsto_secondarySum_shortMemory_div_norm_tail_zero h_indep h_ident hmean0
    hRV hα hA_sum 𝒜 h𝒜 (half_pos hδ)).mul
    (hRV.tendsto_nat_mul_norm_tail_zero (h_ident 0).aemeasurable_snd hα zero_lt_one)
  rw [mul_zero] at hsec_prod
  have hsec : Tendsto (fun n : ℕ ↦ P.real {ω | (n : ℝ) * (δ / 2) <
      ‖secondarySum A 𝒜_clm Z n ω‖}) atTop (𝓝 0) := by
    refine hsec_prod.congr' ?_
    filter_upwards [eventually_ge_atTop 1,
      (tendsto_natCast_atTop_atTop : Tendsto (Nat.cast : ℕ → ℝ) _ _).eventually
        (isVaguelyRegularlyVarying_iff.mp hRV).2.1] with n hn hpos
    simp only [mul_one]
    exact div_mul_cancel₀ _ (mul_pos (Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)) hpos).ne'
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa using hmain.add hsec)
  filter_upwards [eventually_ge_atTop 1] with n _
  refine measureReal_le_add_of_ae_subset
    (partialSum_zero_ae_eq_mainPart_add_secondarySum hA_sum h_ident hRV hα 𝒜_clm n)
    fun ω hω hω_eq ↦ ?_
  rw [Set.mem_ofPred_eq, hω_eq] at hω
  by_contra hnot
  rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_or, not_lt, not_lt] at hnot
  have h1 : ‖mainPart 𝒜_clm Z n ω‖ ≤ (n : ℝ) * (δ / 2) := by rw [mainPart_apply]; exact hnot.1
  have h2 : ‖secondarySum A 𝒜_clm Z n ω‖ ≤ (n : ℝ) * (δ / 2) := by
    rw [secondarySum_apply]; exact hnot.2
  linarith [norm_add_le (mainPart 𝒜_clm Z n ω) (secondarySum A 𝒜_clm Z n ω)]

/-- Equivalence of quantities (1) and (2): $(|I_n| / n) P(S_0^n \in n \Gamma) \sim
|I_n| P(\mathcal{A} Z_0 \in n \Gamma)$ whenever $|I_n| \to \infty$. -/
theorem equiProb_one_two
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFailureSet ν 𝒜 Γ)
    {I : ℕ → Finset ℤ} (hI_card : Tendsto (fun n : ℕ ↦ (I n).card) atTop atTop) :
    AsymptoticallyEquivalent
      (fun n : ℕ ↦ ((I n).card : ℝ) / (n : ℝ) * P.real (rareEvent A Z n Γ 0))
      (fun n : ℕ ↦ ((I n).card : ℝ) * P.real {ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • Γ}) := by
  have hlim := tendsto_rareEvent_div_single_tail h_indep h_ident hmean0 hRV hα hA_sum 𝒜 h𝒜 hΓ
  have hq2_pos : ∀ᶠ n : ℕ in atTop,
      0 < ((I n).card : ℝ) * P.real {ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • Γ} := by
    filter_upwards [hI_card.eventually_ge_atTop 1,
      eventually_single_tail_pos (h_ident 0).aemeasurable_snd hRV 𝒜 hΓ] with n hIc hp
    exact mul_pos (Nat.cast_pos.mpr (Nat.succ_le_iff.mp hIc)) hp
  refine (asymptoticallyEquivalent_of_tendsto_one hq2_pos (hlim.congr' ?_)).symm
  filter_upwards [eventually_ge_atTop 1, hq2_pos] with n hn hq2
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [left_ne_zero_of_mul hq2.ne', hn0, right_ne_zero_of_mul hq2.ne']

/-- Equivalence of quantities (3) and (4): $P(\exists i \in I_n,\, \mathcal{A} Z_i \in n \Gamma)
\sim P(S_0^n \in n \Gamma \text{ and } \exists i \in I_n,\, \mathcal{A} Z_i \in n \Gamma)$. -/
theorem equiProb_three_four {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFailureSet ν 𝒜 Γ)
    {I : ℕ → Finset ℤ} (hI_sub : ∀ n : ℕ, 1 ≤ n → I n ⊆ Finset.Ico (0 : ℤ) (n : ℤ))
    (hI_card : Tendsto (fun n : ℕ ↦ (I n).card) atTop atTop) :
    AsymptoticallyEquivalent
      (fun n : ℕ ↦ P.real {ω | ∃ i ∈ I n, 𝒜 (Z i ω) ∈ (n : ℝ) • Γ})
      (fun n : ℕ ↦
        P.real {ω | partialSum A Z n 0 ω ∈ (n : ℝ) • Γ ∧ ∃ i ∈ I n, 𝒜 (Z i ω) ∈ (n : ℝ) • Γ}) := by
  classical
  let _ : NeZero d := neZero_of_rv hRV; have hZ0 := (h_ident 0).aemeasurable_snd
  obtain ⟨hΓ_meas, ⟨δ₀, hδ₀, hΓ_sub⟩, hΓ_pos, hΓ_front⟩ := isFailureSet_iff.mp hΓ
  let cΓ : ℝ := (tailMeasureEuclidean ν).real (𝒜 ⁻¹' Γ); have hcΓ : cΓ ≠ 0 := hΓ_pos.ne'
  let p : ℕ → ℝ := fun n ↦ P.real {ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • Γ}
  let q₂ : ℕ → ℝ := fun n ↦ ((I n).card : ℝ) * p n
  let q₃ : ℕ → ℝ := fun n ↦ P.real {ω | ∃ i ∈ I n, 𝒜 (Z i ω) ∈ (n : ℝ) • Γ}
  let r_not : ℕ → ℝ := fun n ↦ ∑ i ∈ I n,
    P.real {ω | partialSum A Z n 0 ω ∉ (n : ℝ) • Γ ∧ 𝒜 (Z i ω) ∈ (n : ℝ) • Γ}
  have hdiff_zero : Tendsto (fun n ↦ r_not n / q₂ n) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro η hη
    have hlim_bdry := tendsto_preimage_closure_sdiff_inner ν 𝒜 ⟨δ₀, hδ₀, hΓ_sub⟩
    rw [show (tailMeasureEuclidean ν).real (frontier (𝒜 ⁻¹' Γ)) = 0 by
      simp [measureReal_def, hΓ_front]] at hlim_bdry
    obtain ⟨ε, hε_bdry, hε_pos⟩ := ((hlim_bdry.eventually
      (gt_mem_nhds (show 0 < (η / 16) * cΓ by positivity))).and self_mem_nhdsWithin).exists
    let S_bdry : Set (EuclideanSpace ℝ (Fin d)) := closure Γ \ innerCthickening ε Γ
    have hS_cl : IsClosed (𝒜 ⁻¹' S_bdry) :=
      (isClosed_closure.sdiff (isOpen_innerCthickening ε Γ)).preimage 𝒜.continuous
    have hS_bdd : ∃ r > 0, 𝒜 ⁻¹' S_bdry ⊆ (Metric.closedBall 0 r)ᶜ :=
      subset_compl_closedBall_preimage_cle 𝒜 ⟨δ₀ / 2, half_pos hδ₀, fun x hx hxb ↦
        closure_minimal (hΓ_sub.trans (Set.compl_subset_compl.mpr Metric.ball_subset_closedBall))
          Metric.isOpen_ball.isClosed_compl hx.1
          (Metric.closedBall_subset_ball (half_lt_self hδ₀) hxb)⟩
    have hev_bdry := (tendsto_natCast_atTop_atTop : Tendsto (Nat.cast : ℕ → ℝ) _ _).eventually
      (eventually_tail_ratio_le_closure_add hZ0 hRV hS_bdd (show 0 < (η / 16) * cΓ by positivity))
    have hden_lim := (hRV.tendsto_map_tail_ratio hZ0 𝒜 hΓ_meas ⟨δ₀, hδ₀, hΓ_sub⟩ hΓ_front).comp
      (tendsto_natCast_atTop_atTop : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop)
    let d_seq : ℕ → ℕ := fun n ↦ Nat.sqrt (I n).card
    have hd_top : Tendsto d_seq atTop atTop := tendsto_atTop.mpr fun K ↦
      (hI_card.eventually_ge_atTop (K * K)).mono fun _ hn ↦ Nat.le_sqrt.mpr hn
    have hd_ratio : Tendsto (fun n : ℕ ↦ 2 * (d_seq n : ℝ) / ((I n).card : ℝ)) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
        ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop (tendsto_natCast_atTop_atTop.comp hd_top))
      filter_upwards [hd_top.eventually_ge_atTop 1] with n hdn
      have hd_pos : (0 : ℝ) < d_seq n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hdn)
      have hsq : (d_seq n : ℝ) * (d_seq n : ℝ) ≤ (I n).card := by exact_mod_cast Nat.sqrt_le _
      calc 2 * (d_seq n : ℝ) / ((I n).card : ℝ)
          ≤ 2 * (d_seq n : ℝ) / ((d_seq n : ℝ) * (d_seq n : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (mul_pos hd_pos hd_pos) hsq
        _ = 2 / (d_seq n : ℝ) := by field_simp [hd_pos.ne']
    have hB_pos : 0 < coeffAbsSum A := coeffAbsSum_pos hA_sum 𝒜 h𝒜
    have hc_pos : 0 < ε / (4 * coeffAbsSum A) := div_pos hε_pos (mul_pos (by positivity) hB_pos)
    have hZ_dec : Tendsto (fun n : ℕ ↦
        P.real {ω | (n : ℝ) * (ε / (4 * coeffAbsSum A)) < ‖Z 0 ω‖}) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
        (hRV.tendsto_nat_mul_norm_tail_zero hZ0 hα hc_pos)
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact le_mul_of_one_le_left measureReal_nonneg (Nat.one_le_cast.mpr hn)
    have hrem_lim : Tendsto (fun n : ℕ ↦
        P.real {ω | (n : ℝ) * (ε / 4) < ‖partialSum A Z n 0 ω‖} +
          P.real {ω | (n : ℝ) * (ε / (4 * coeffAbsSum A)) < ‖Z 0 ω‖}) atTop (𝓝 0) := by
      simpa using (tendsto_partialSum_norm_gt_zero h_indep h_ident hmean0 hRV hα hA_sum 𝒜 h𝒜
        (by positivity : 0 < ε / 4)).add hZ_dec
    let τ : ℝ := min 1 (η * cΓ / 32); have hτ_pos : 0 < τ := lt_min zero_lt_one (by positivity)
    have hnum_τ := ((isRegularlyVarying_norm_tail hZ0 hRV).tendsto_div_mul_right
      (inv_pos.mpr hτ_pos)).comp (tendsto_natCast_atTop_atTop : Tendsto (Nat.cast : ℕ → ℝ) _ _)
    rw [Real.inv_rpow hτ_pos.le, Real.rpow_neg hτ_pos.le, inv_inv] at hnum_τ
    have hτ_rat : Tendsto (fun n : ℕ ↦ P.real {ω | (n : ℝ) * τ⁻¹ < ‖Z 0 ω‖} / p n) atTop
        (𝓝 (τ ^ α / cΓ)) := by
      refine (hnum_τ.div hden_lim hΓ_pos.ne').congr' ?_
      filter_upwards [(tendsto_natCast_atTop_atTop : Tendsto (Nat.cast : ℕ → ℝ) _ _).eventually
        (isVaguelyRegularlyVarying_iff.mp hRV).2.1,
        eventually_single_tail_pos hZ0 hRV 𝒜 hΓ] with n hnorm _
      dsimp only [Pi.div_apply, Function.comp_apply, p]
      exact div_div_div_cancel_right₀ hnorm.ne' _ _
    have hτ_lt : τ ^ α / cΓ < η / 4 := by
      have hpow1 : τ ^ α ≤ τ := by
        simpa using Real.rpow_le_rpow_of_exponent_ge hτ_pos (min_le_left _ _) hα.le
      calc τ ^ α / cΓ ≤ (η * cΓ / 32) / cΓ :=
            div_le_div_of_nonneg_right (hpow1.trans (min_le_right _ _)) hΓ_pos.le
        _ = η / 32 := by field_simp [hcΓ]
        _ < η / 4 := by linarith
    filter_upwards [eventually_ge_atTop 1, hI_card.eventually_ge_atTop 1,
      (tendsto_natCast_atTop_atTop : Tendsto (Nat.cast : ℕ → ℝ) _ _).eventually
        (isVaguelyRegularlyVarying_iff.mp hRV).2.1,
      hev_bdry, hden_lim.eventually (lt_mem_nhds (half_lt_self hΓ_pos)),
      hd_ratio.eventually (gt_mem_nhds (show 0 < η / 4 by positivity)),
      hrem_lim.eventually (gt_mem_nhds (show 0 < η / 4 by positivity)),
      hτ_rat.eventually (gt_mem_nhds hτ_lt),
      ((tendsto_tail_norm_A_zero hA_sum).comp hd_top).eventually
        (gt_mem_nhds (mul_pos hτ_pos (half_pos hε_pos)))]
      with n hn1 hIc1 hnorm_pos hbdry_n hden_n hd_rat_n hrem_n hτ_n htail_n
    have hIc_pos : (0 : ℝ) < (I n).card := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hIc1)
    dsimp only [Function.comp_apply] at hbdry_n hden_n htail_n
    have hp_pos : 0 < p n :=
      (div_pos_iff_of_pos_right hnorm_pos).mp ((half_pos hΓ_pos).trans hden_n)
    have hq2_pos : 0 < q₂ n := mul_pos hIc_pos hp_pos
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg
      (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) hq2_pos.le)]
    let f_in : ℤ → ℝ := fun i ↦ P.real {ω | partialSum A Z n 0 ω ∉ (n : ℝ) • Γ ∧
      𝒜 (Z i ω) ∈ (n : ℝ) • innerCthickening ε Γ}
    have hsplit_Γ : ∀ i ∈ I n,
        P.real {ω | partialSum A Z n 0 ω ∉ (n : ℝ) • Γ ∧ 𝒜 (Z i ω) ∈ (n : ℝ) • Γ} ≤
          f_in i + P.real {ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • S_bdry} := fun i _ ↦ by
      have hi_eq : P.real {ω | 𝒜 (Z i ω) ∈ (n : ℝ) • S_bdry} =
          P.real {ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • S_bdry} :=
        measureReal_preimage_eq h_ident (𝒜.continuous.measurable (measurableSet_nat_smul n
          (isClosed_closure.sdiff (isOpen_innerCthickening ε Γ)).measurableSet)) i
      rw [← hi_eq]; dsimp only [f_in]
      refine (measureReal_mono ?_ (measure_ne_top P _)).trans
        (measureReal_union_le
          {ω | partialSum A Z n 0 ω ∉ (n : ℝ) • Γ ∧ 𝒜 (Z i ω) ∈ (n : ℝ) • innerCthickening ε Γ}
          {ω | 𝒜 (Z i ω) ∈ (n : ℝ) • S_bdry})
      intro ω ⟨hS, y, hyΓ, hy⟩
      by_cases hin : 𝒜 (Z i ω) ∈ (n : ℝ) • innerCthickening ε Γ
      · exact Or.inl ⟨hS, hin⟩
      · exact Or.inr ⟨y, ⟨subset_closure hyΓ, fun hy_in ↦ hin ⟨y, hy_in, hy⟩⟩, hy⟩
    have hbdry_rat : P.real {ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • S_bdry} / p n ≤ η / 4 := by
      rw [hS_cl.closure_eq] at hbdry_n
      have hpre_smul : {ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • S_bdry} =
          {ω | Z 0 ω ∈ (n : ℝ) • (𝒜 ⁻¹' S_bdry)} := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_smul_set, Set.mem_preimage]
        exact ⟨fun ⟨y, hy, hyn⟩ ↦ ⟨𝒜.symm y, by simpa using hy,
            𝒜.injective (by rw [← hyn, map_smul, 𝒜.apply_symm_apply])⟩,
          fun ⟨x, hx, hxn⟩ ↦ ⟨𝒜 x, hx, by rw [← map_smul, hxn]⟩⟩
      rw [← hpre_smul] at hbdry_n
      have hquot : P.real {ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • S_bdry} / p n =
          (P.real {ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • S_bdry} / P.real {ω | (n : ℝ) < ‖Z 0 ω‖}) /
            (p n / P.real {ω | (n : ℝ) < ‖Z 0 ω‖}) :=
        (div_div_div_cancel_right₀ hnorm_pos.ne' _ _).symm
      rw [hquot]
      calc (P.real {ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • S_bdry} / P.real {ω | (n : ℝ) < ‖Z 0 ω‖}) /
              (p n / P.real {ω | (n : ℝ) < ‖Z 0 ω‖})
          ≤ ((η / 8) * cΓ) / (cΓ / 2) :=
            div_le_div₀ (by positivity) (by linarith) (half_pos hΓ_pos) hden_n.le
        _ = η / 4 := by field_simp [hcΓ]; ring
    let P_int : ℤ → Prop := fun i ↦ (d_seq n : ℤ) ≤ i ∧ i ≤ (n : ℤ) - 1 - (d_seq n : ℤ)
    let J_int := (I n).filter P_int; let J_ext := (I n).filter fun i ↦ ¬ P_int i
    have hext_card : (J_ext.card : ℝ) ≤ 2 * (d_seq n : ℝ) := by
      have hsub : J_ext ⊆ Finset.Ico (0 : ℤ) (d_seq n : ℤ) ∪
          Finset.Ico ((n : ℤ) - (d_seq n : ℤ)) (n : ℤ) := fun i hi ↦ by
        obtain ⟨hiI, hnot⟩ := Finset.mem_filter.mp hi
        have := Finset.mem_Ico.mp (hI_sub n hn1 hiI)
        simp only [Finset.mem_union, Finset.mem_Ico, P_int] at hnot ⊢; omega
      exact_mod_cast ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans_eq
        (by simp [Int.card_Ico]; omega)
    have hext_lt : (∑ i ∈ J_ext, f_in i) / q₂ n < η / 4 := by
      have hm_Γ := 𝒜.continuous.measurable (measurableSet_nat_smul n hΓ_meas)
      have hle_p : ∀ i ∈ J_ext, f_in i ≤ p n := fun i _ ↦ by
        rw [show p n = P.real {ω | Z i ω ∈ 𝒜 ⁻¹' ((n : ℝ) • Γ)} from
          (measureReal_preimage_eq h_ident hm_Γ i).symm]
        exact measureReal_mono (fun _ h ↦ Set.smul_set_mono (innerCthickening_subset ε Γ) h.2)
          (measure_ne_top P _)
      calc (∑ i ∈ J_ext, f_in i) / q₂ n
          ≤ ((J_ext.card : ℝ) * p n) / (((I n).card : ℝ) * p n) :=
            div_le_div_of_nonneg_right ((Finset.sum_le_sum hle_p).trans_eq (by simp)) hq2_pos.le
        _ ≤ 2 * (d_seq n : ℝ) / ((I n).card : ℝ) := by
            rw [mul_div_mul_right _ _ hp_pos.ne']
            exact div_le_div_of_nonneg_right hext_card hIc_pos.le
        _ < η / 4 := hd_rat_n
    have hint_lt : (∑ i ∈ J_int, f_in i) / q₂ n < η / 2 := by
      let rem_n := P.real {ω | (n : ℝ) * (ε / 4) < ‖partialSum A Z n 0 ω‖} +
        P.real {ω | (n : ℝ) * (ε / (4 * coeffAbsSum A)) < ‖Z 0 ω‖}
      have hterm : ∀ i ∈ J_int,
          f_in i ≤ rem_n * p n + P.real {ω | (n : ℝ) * τ⁻¹ < ‖Z 0 ω‖} := fun i hi ↦ by
        obtain ⟨_, hlo, hhi⟩ := Finset.mem_filter.mp hi
        exact measureReal_not_mem_smul_inter_inner_le hA_sum h_indep h_ident hRV hα 𝒜 h𝒜 hΓ_meas
          hn1 hε_pos hτ_pos i ((norm_sub_windowWeight_le_tail hA_sum h𝒜 hlo hhi).trans htail_n.le)
      calc (∑ i ∈ J_int, f_in i) / q₂ n
          ≤ ((J_int.card : ℝ) * (rem_n * p n + P.real {ω | (n : ℝ) * τ⁻¹ < ‖Z 0 ω‖})) /
              (((I n).card : ℝ) * p n) :=
            div_le_div_of_nonneg_right ((Finset.sum_le_sum hterm).trans_eq
              (by rw [Finset.sum_const, nsmul_eq_mul])) hq2_pos.le
        _ ≤ (((I n).card : ℝ) * (rem_n * p n + P.real {ω | (n : ℝ) * τ⁻¹ < ‖Z 0 ω‖})) /
              (((I n).card : ℝ) * p n) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
              (Nat.cast_le.mpr (Finset.card_filter_le _ _)) (by positivity)) hq2_pos.le
        _ = rem_n + P.real {ω | (n : ℝ) * τ⁻¹ < ‖Z 0 ω‖} / p n := by
            field_simp [hIc_pos.ne', hp_pos.ne']
        _ < η / 4 + η / 4 := add_lt_add hrem_n hτ_n
        _ = η / 2 := by ring
    have hsum_all : r_not n / q₂ n ≤ (∑ i ∈ J_int, f_in i) / q₂ n +
        (∑ i ∈ J_ext, f_in i) / q₂ n + P.real {ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • S_bdry} / p n := by
      have hs := Finset.sum_le_sum hsplit_Γ
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.sum_filter_add_sum_filter_not (I n) P_int f_in] at hs
      refine (div_le_div_of_nonneg_right hs hq2_pos.le).trans_eq ?_
      dsimp only [q₂, J_int, J_ext]; field_simp [hIc_pos.ne', hp_pos.ne']
    linarith
  obtain ⟨hq2_ne, hq3_ne, h23_lim⟩ := asymptoticallyEquivalent_iff.mp
    (equiProb_two_three h_indep h_ident hRV hα 𝒜 hΓ hI_sub hI_card)
  have hdiff_q3 : Tendsto (fun n ↦ r_not n / q₃ n) atTop (𝓝 0) := by
    have hprod := hdiff_zero.mul h23_lim; rw [zero_mul] at hprod
    exact hprod.congr' (hq2_ne.mono fun _ h ↦ div_mul_div_cancel₀ h)
  refine asymptoticallyEquivalent_of_sandwich
    (hq3_ne.mono fun _ h ↦ lt_of_le_of_ne measureReal_nonneg h.symm)
    (Eventually.of_forall fun n ↦ ⟨measureReal_mono (fun _ h ↦ h.2) (measure_ne_top P _), ?_⟩)
    hdiff_q3
  have hcov : {ω | ∃ i ∈ I n, 𝒜 (Z i ω) ∈ (n : ℝ) • Γ} ⊆
      {ω | partialSum A Z n 0 ω ∈ (n : ℝ) • Γ ∧ ∃ i ∈ I n, 𝒜 (Z i ω) ∈ (n : ℝ) • Γ} ∪
        ⋃ i ∈ I n, {ω | partialSum A Z n 0 ω ∉ (n : ℝ) • Γ ∧ 𝒜 (Z i ω) ∈ (n : ℝ) • Γ} :=
    fun ω ⟨i, hi, hAi⟩ ↦ if hS : partialSum A Z n 0 ω ∈ (n : ℝ) • Γ then Or.inl ⟨hS, i, hi, hAi⟩
      else Or.inr (Set.mem_iUnion₂.mpr ⟨i, hi, hS, hAi⟩)
  exact (measureReal_mono hcov (measure_ne_top P _)).trans <|
    (measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_biUnion_finset_le _ _))

/-- Equivalence of quantities (4) and (5): intersecting $\{S_0^n \in n \Gamma,\,
\exists i \in I_n,\, \mathcal{A} Z_i \in n \Gamma\}$ with the isolated-jump condition
$\{\forall l \in [-n M, n M] \setminus \{i\},\, \|Z_l\| \le n \delta\}$ yields an asymptotically
equivalent probability. -/
theorem equiProb_four_five {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFailureSet ν 𝒜 Γ)
    {M δ : ℝ} (hM : 0 < M) (hδ : 0 < δ)
    {I : ℕ → Finset ℤ} (hI_sub : ∀ n : ℕ, 1 ≤ n → I n ⊆ Finset.Ico (0 : ℤ) (n : ℤ))
    (hI_card : Tendsto (fun n : ℕ ↦ (I n).card) atTop atTop) :
    AsymptoticallyEquivalent
      (fun n : ℕ ↦
        P.real {ω | partialSum A Z n 0 ω ∈ (n : ℝ) • Γ ∧ ∃ i ∈ I n, 𝒜 (Z i ω) ∈ (n : ℝ) • Γ})
      (fun n : ℕ ↦ P.real (singleJumpEvent A
        (𝒜 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) Z Γ M δ n (I n))) := by
  obtain ⟨hΓ_meas, _, _, _⟩ := isFailureSet_iff.mp hΓ
  let 𝒜_clm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) := 𝒜
  let q₂ : ℕ → ℝ := fun n ↦ ((I n).card : ℝ) * P.real {ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • Γ}
  let r_two : ℕ → ℝ := fun n ↦
    q₂ n * ((2 * M + 1) * ((n : ℝ) * P.real {ω | (n : ℝ) * δ < ‖Z 0 ω‖}))
  obtain ⟨_, hq4_ne, h24_lim⟩ := asymptoticallyEquivalent_iff.mp
    ((equiProb_two_three h_indep h_ident hRV hα 𝒜 hΓ hI_sub hI_card).trans
      (equiProb_three_four h_indep h_ident hmean0 hRV hα hA_sum 𝒜 h𝒜 hΓ hI_sub hI_card))
  have hr_lim : Tendsto (fun n ↦ r_two n /
      P.real {ω | partialSum A Z n 0 ω ∈ (n : ℝ) • Γ ∧ ∃ i ∈ I n, 𝒜 (Z i ω) ∈ (n : ℝ) • Γ})
      atTop (𝓝 0) := by
    have hdec := (hRV.tendsto_nat_mul_norm_tail_zero (h_ident 0).aemeasurable_snd hα hδ).const_mul
      (2 * M + 1)
    rw [mul_zero] at hdec
    have hprod := h24_lim.mul hdec; rw [mul_zero] at hprod
    exact hprod.congr (fun _ ↦ (mul_div_right_comm _ _ _).symm)
  refine asymptoticallyEquivalent_of_sandwich
    (hq4_ne.mono fun _ h ↦ lt_of_le_of_ne measureReal_nonneg h.symm) ?_ hr_lim
  filter_upwards [eventually_ge_atTop 1] with n hn1
  refine ⟨measureReal_mono (fun _ h ↦ by
    obtain ⟨hS, i, hi, hAi, _⟩ := mem_singleJumpEvent_iff.mp h; exact ⟨hS, i, hi, hAi⟩)
    (measure_ne_top P _), ?_⟩
  let L_fin := Finset.Icc ⌈-(n : ℝ) * M⌉ ⌊(n : ℝ) * M⌋
  let S_δ : Set (EuclideanSpace ℝ (Fin d)) := {v | (n : ℝ) * δ < ‖v‖}
  have hcov : {ω | partialSum A Z n 0 ω ∈ (n : ℝ) • Γ ∧ ∃ i ∈ I n, 𝒜 (Z i ω) ∈ (n : ℝ) • Γ} ⊆
      singleJumpEvent A 𝒜_clm Z Γ M δ n (I n) ∪ ⋃ i ∈ I n, ⋃ l ∈ L_fin.erase i,
        ({ω | Z i ω ∈ 𝒜 ⁻¹' ((n : ℝ) • Γ)} ∩ {ω | Z l ω ∈ S_δ}) := by
    rintro ω ⟨hS, i, hi, hAi⟩
    by_cases hall : ∀ l ∈ L_fin.erase i, ‖Z l ω‖ ≤ (n : ℝ) * δ
    · exact Or.inl <| mem_singleJumpEvent_iff.mpr ⟨hS, i, hi, hAi, fun l ⟨h1, h2, hne⟩ ↦
        hall l (Finset.mem_erase.mpr ⟨hne, Finset.mem_Icc.mpr
          ⟨Int.ceil_le.mpr h1, Int.le_floor.mpr h2⟩⟩)⟩
    · push Not at hall; obtain ⟨l, hl, hgt⟩ := hall
      exact Or.inr (Set.mem_iUnion₂.mpr ⟨i, hi, Set.mem_iUnion₂.mpr ⟨l, hl, hAi, hgt⟩⟩)
  have hm_Γ := 𝒜.continuous.measurable (measurableSet_nat_smul n hΓ_meas)
  have hm_δ : MeasurableSet S_δ := (isOpen_lt continuous_const continuous_norm).measurableSet
  have hrem_le : P.real (⋃ i ∈ I n, ⋃ l ∈ L_fin.erase i,
      ({ω | Z i ω ∈ 𝒜 ⁻¹' ((n : ℝ) • Γ)} ∩ {ω | Z l ω ∈ S_δ})) ≤ r_two n := calc
    _ ≤ ∑ i ∈ I n, ∑ l ∈ L_fin.erase i,
          P.real ({ω | Z i ω ∈ 𝒜 ⁻¹' ((n : ℝ) • Γ)} ∩ {ω | Z l ω ∈ S_δ}) :=
        (measureReal_biUnion_finset_le _ _).trans
          (Finset.sum_le_sum fun _ _ ↦ measureReal_biUnion_finset_le _ _)
    _ = ∑ i ∈ I n, ((L_fin.erase i).card : ℝ) *
          (P.real {ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • Γ} * P.real {ω | (n : ℝ) * δ < ‖Z 0 ω‖}) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.sum_congr rfl fun l hl ↦ measureReal_inter_preimage_eq h_indep h_ident
            hm_Γ hm_δ (Finset.ne_of_mem_erase hl).symm, Finset.sum_const, nsmul_eq_mul]; rfl
    _ ≤ ∑ _i ∈ I n, ((2 * M + 1) * (n : ℝ)) *
          (P.real {ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • Γ} * P.real {ω | (n : ℝ) * δ < ‖Z 0 ω‖}) :=
        Finset.sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_right
          ((Nat.cast_le.mpr Finset.card_erase_le).trans (card_Icc_ceil_neg_floor_le hM hn1))
          (by positivity)
    _ = r_two n := by rw [Finset.sum_const, nsmul_eq_mul]; dsimp only [r_two, q₂]; ring
  exact (measureReal_mono hcov (measure_ne_top P _)).trans <|
    (measureReal_union_le _ _).trans (add_le_add le_rfl hrem_le)

/-- Full five-way catastrophe equivalence over any growing index sub-window
$I_n \subset \{0, \dots, n - 1\}$ with $|I_n| \to \infty$ and parameters $M, \delta > 0$. -/
theorem catastrophe_equiProb {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFailureSet ν 𝒜 Γ)
    {M δ : ℝ} (hM : 0 < M) (hδ : 0 < δ)
    {I : ℕ → Finset ℤ} (hI_sub : ∀ n : ℕ, 1 ≤ n → I n ⊆ Finset.Ico (0 : ℤ) (n : ℤ))
    (hI_card : Tendsto (fun n : ℕ ↦ (I n).card) atTop atTop) :
    let q₁ : ℕ → ℝ := fun n ↦ ((I n).card : ℝ) / (n : ℝ) * P.real (rareEvent A Z n Γ 0)
    let q₂ : ℕ → ℝ := fun n ↦ ((I n).card : ℝ) * P.real {ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • Γ}
    let q₃ : ℕ → ℝ := fun n ↦ P.real {ω | ∃ i ∈ I n, 𝒜 (Z i ω) ∈ (n : ℝ) • Γ}
    let q₄ : ℕ → ℝ := fun n ↦
      P.real {ω | partialSum A Z n 0 ω ∈ (n : ℝ) • Γ ∧ ∃ i ∈ I n, 𝒜 (Z i ω) ∈ (n : ℝ) • Γ}
    let q₅ : ℕ → ℝ := fun n ↦ P.real (singleJumpEvent A
      (𝒜 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) Z Γ M δ n (I n))
    AsymptoticallyEquivalent q₁ q₂ ∧ AsymptoticallyEquivalent q₂ q₃ ∧
      AsymptoticallyEquivalent q₃ q₄ ∧ AsymptoticallyEquivalent q₄ q₅ ∧
      ∀ a ∈ ({q₁, q₂, q₃, q₄, q₅} : Set (ℕ → ℝ)),
        ∀ b ∈ ({q₁, q₂, q₃, q₄, q₅} : Set (ℕ → ℝ)), AsymptoticallyEquivalent a b := by
  intro q₁ q₂ q₃ q₄ q₅
  have h12 := equiProb_one_two h_indep h_ident hmean0 hRV hα hA_sum 𝒜 h𝒜 hΓ hI_card
  have h23 := equiProb_two_three h_indep h_ident hRV hα 𝒜 hΓ hI_sub hI_card
  have h34 := equiProb_three_four h_indep h_ident hmean0 hRV hα hA_sum 𝒜 h𝒜 hΓ hI_sub hI_card
  have h45 := equiProb_four_five h_indep h_ident hmean0 hRV hα hA_sum 𝒜 h𝒜 hΓ hM hδ hI_sub hI_card
  have to1 : ∀ x ∈ ({q₁, q₂, q₃, q₄, q₅} : Set (ℕ → ℝ)), AsymptoticallyEquivalent q₁ x := by
    rintro x (rfl | rfl | rfl | rfl | rfl)
    exacts [AsymptoticallyEquivalent.refl (asymptoticallyEquivalent_iff.mp h12).1,
      h12, h12.trans h23, (h12.trans h23).trans h34, ((h12.trans h23).trans h34).trans h45]
  exact ⟨h12, h23, h34, h45, fun a ha b hb ↦ (to1 a ha).symm.trans (to1 b hb)⟩

/-- Asymptotic negligibility of the symmetric difference between $B_0(n, \Gamma)$ and
$\{\exists i \in \{0, \dots, n - 1\},\, \mathcal{A} Z_i \in n \Gamma\}$ relative to
$n P(\mathcal{A} Z_0 \in n \Gamma)$. -/
theorem tendsto_symmDiff_rareEvent_exists_jump_div
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFailureSet ν 𝒜 Γ) :
    Tendsto (fun n : ℕ ↦ P.real (symmDiff (rareEvent A Z n Γ 0)
        {ω | ∃ i ∈ Finset.Ico (0 : ℤ) (n : ℤ), 𝒜 (Z i ω) ∈ (n : ℝ) • Γ}) /
      ((n : ℝ) * P.real {ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • Γ})) atTop (𝓝 0) := by
  let I₀ : ℕ → Finset ℤ := fun n ↦ Finset.Ico (0 : ℤ) (n : ℤ)
  have hI₀_sub : ∀ n : ℕ, 1 ≤ n → I₀ n ⊆ Finset.Ico (0 : ℤ) (n : ℤ) := fun _ _ ↦ Subset.rfl
  have hI₀_card : Tendsto (fun n : ℕ ↦ (I₀ n).card) atTop atTop :=
    tendsto_id.congr fun n ↦ by dsimp only [I₀]; rw [Int.card_Ico, sub_zero, Int.toNat_natCast]; rfl
  have h23 := (equiProb_two_three h_indep h_ident hRV hα 𝒜 hΓ hI₀_sub hI₀_card).symm
  have h24 := ((equiProb_two_three h_indep h_ident hRV hα 𝒜 hΓ hI₀_sub hI₀_card).trans
    (equiProb_three_four h_indep h_ident hmean0 hRV hα hA_sum 𝒜 h𝒜 hΓ hI₀_sub hI₀_card)).symm
  have hlim1 := tendsto_rareEvent_div_single_tail h_indep h_ident hmean0 hRV hα hA_sum 𝒜 h𝒜 hΓ
  have hlim3 : Tendsto (fun n : ℕ ↦ P.real {ω | ∃ i ∈ I₀ n, 𝒜 (Z i ω) ∈ (n : ℝ) • Γ} /
      ((n : ℝ) * P.real {ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • Γ})) atTop (𝓝 1) :=
    (asymptoticallyEquivalent_iff.mp h23).2.2.congr fun n ↦ by
      dsimp only [I₀]; rw [Int.card_Ico, sub_zero, Int.toNat_natCast]
  have hlim4 : Tendsto (fun n : ℕ ↦
      P.real (rareEvent A Z n Γ 0 ∩ {ω | ∃ i ∈ I₀ n, 𝒜 (Z i ω) ∈ (n : ℝ) • Γ}) /
        ((n : ℝ) * P.real {ω | 𝒜 (Z 0 ω) ∈ (n : ℝ) • Γ})) atTop (𝓝 1) :=
    (asymptoticallyEquivalent_iff.mp h24).2.2.congr fun n ↦ by
      dsimp only [I₀]; rw [rareEvent_def, Int.card_Ico, sub_zero, Int.toNat_natCast]; rfl
  refine squeeze_zero' (Eventually.of_forall fun n ↦
    div_nonneg measureReal_nonneg (mul_nonneg (Nat.cast_nonneg n) measureReal_nonneg)) ?_
    (by simpa using (hlim1.sub hlim4).add (hlim3.sub hlim4))
  filter_upwards [eventually_ge_atTop 1] with n _
  let B := rareEvent A Z n Γ 0; let C := {ω | ∃ i ∈ I₀ n, 𝒜 (Z i ω) ∈ (n : ℝ) • Γ}
  have hΓ_meas := (isFailureSet_iff.mp hΓ).1
  have hB_null : NullMeasurableSet B P := by
    rw [show B = rareEvent A Z n Γ 0 from rfl, rareEvent_def]
    exact (aemeasurable_partialSum hA_sum h_ident hRV hα n 0).nullMeasurable
      (measurableSet_nat_smul n hΓ_meas)
  have hmS := 𝒜.continuous.measurable (measurableSet_nat_smul n hΓ_meas)
  have hC_null : NullMeasurableSet C P := by
    rw [show C = ⋃ i ∈ I₀ n, {ω | Z i ω ∈ 𝒜 ⁻¹' ((n : ℝ) • Γ)} by ext ω; simp [C]]
    exact (I₀ n).nullMeasurableSet_biUnion fun i _ ↦ (h_ident i).aemeasurable_fst.nullMeasurable hmS
  have hBC := measureReal_inter_add_sdiff₀ (μ := P) (s := B) hC_null (measure_ne_top P _)
  have hCB := measureReal_inter_add_sdiff₀ (μ := P) (s := C) hB_null (measure_ne_top P _)
  rw [Set.inter_comm] at hCB
  have hsymm : P.real (symmDiff B C) ≤ (P.real B - P.real (B ∩ C)) + (P.real C - P.real (B ∩ C)) :=
    by rw [Set.symmDiff_def]; linarith [measureReal_union_le (μ := P) (B \ C) (C \ B)]
  exact (div_le_div_of_nonneg_right hsymm
    (mul_nonneg (Nat.cast_nonneg n) measureReal_nonneg)).trans_eq (by dsimp only [B, C]; ring)

/-- Double-big-jump sum negligibility relative to $P(S_0^n \in n \Gamma)$ over
$[-n M, n M] \cap \mathbb{Z}$ for any $M, \delta > 0$. -/
theorem tendsto_sum_double_norm_gt_div_rareEvent_zero
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFailureSet ν 𝒜 Γ)
    {M δ : ℝ} (hM : 0 < M) (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.Icc ⌈-(n : ℝ) * M⌉ ⌊(n : ℝ) * M⌋,
      ∑ j ∈ (Finset.Icc ⌈-(n : ℝ) * M⌉ ⌊(n : ℝ) * M⌋).erase i,
        P.real {ω | (n : ℝ) * δ < ‖Z i ω‖ ∧ (n : ℝ) * δ < ‖Z j ω‖}) /
      P.real (rareEvent A Z n Γ 0)) atTop (𝓝 0) := by
  obtain ⟨hΓ_meas, hΓ_bdd, hΓ_pos, hΓ_front⟩ := isFailureSet_iff.mp hΓ
  have hZ0 := (h_ident 0).aemeasurable_snd
  have hsq := (hRV.tendsto_nat_mul_norm_tail_sq_div hZ0 hα hδ).const_mul ((2 * M + 1) ^ 2)
  rw [mul_zero] at hsq
  have hden := (tendsto_rareEvent_div_single_tail h_indep h_ident hmean0 hRV hα hA_sum 𝒜 h𝒜 hΓ).mul
    ((hRV.tendsto_map_tail_ratio hZ0 𝒜 hΓ_meas hΓ_bdd hΓ_front).comp
      (tendsto_natCast_atTop_atTop : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop))
  rw [one_mul] at hden
  have hquot := hsq.div hden hΓ_pos.ne'; rw [zero_div] at hquot
  refine squeeze_zero' (Eventually.of_forall fun _ ↦
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)
      measureReal_nonneg) ?_ hquot
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop : Tendsto (Nat.cast : ℕ → ℝ) _ _).eventually
      (isVaguelyRegularlyVarying_iff.mp hRV).2.1,
    eventually_single_tail_pos hZ0 hRV 𝒜 hΓ,
    eventually_measure_rareEvent_pos h_indep h_ident hmean0 hRV hα hA_sum 𝒜 h𝒜 hΓ]
    with n hn1 hnorm_pos hp_pos ⟨_, hB_pos, _⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn1)
  let L_fin := Finset.Icc ⌈-(n : ℝ) * M⌉ ⌊(n : ℝ) * M⌋
  let S_δ : Set (EuclideanSpace ℝ (Fin d)) := {v | (n : ℝ) * δ < ‖v‖}
  have hm_δ : MeasurableSet S_δ := (isOpen_lt continuous_const continuous_norm).measurableSet
  have hcard := card_Icc_ceil_neg_floor_le hM hn1
  have hpair : ∀ i ∈ L_fin, ∀ j ∈ L_fin.erase i,
      P.real {ω | (n : ℝ) * δ < ‖Z i ω‖ ∧ (n : ℝ) * δ < ‖Z j ω‖} =
        P.real {ω | (n : ℝ) * δ < ‖Z 0 ω‖} ^ 2 := fun i _ j hj ↦ by
    change P.real ({ω | Z i ω ∈ S_δ} ∩ {ω | Z j ω ∈ S_δ}) = _
    rw [measureReal_inter_preimage_eq h_indep h_ident hm_δ hm_δ (Finset.ne_of_mem_erase hj).symm,
      ← sq]; rfl
  have hnum_le : (∑ i ∈ L_fin, ∑ j ∈ L_fin.erase i,
      P.real {ω | (n : ℝ) * δ < ‖Z i ω‖ ∧ (n : ℝ) * δ < ‖Z j ω‖}) ≤
      (2 * M + 1) ^ 2 * (n : ℝ) ^ 2 * P.real {ω | (n : ℝ) * δ < ‖Z 0 ω‖} ^ 2 := calc
    _ = ∑ i ∈ L_fin, ((L_fin.erase i).card : ℝ) * P.real {ω | (n : ℝ) * δ < ‖Z 0 ω‖} ^ 2 :=
        Finset.sum_congr rfl fun i hi ↦ by
          rw [Finset.sum_congr rfl fun j hj ↦ hpair i hi j hj, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ _i ∈ L_fin, ((2 * M + 1) * (n : ℝ)) * P.real {ω | (n : ℝ) * δ < ‖Z 0 ω‖} ^ 2 :=
        Finset.sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_right
          ((Nat.cast_le.mpr Finset.card_erase_le).trans hcard) (sq_nonneg _)
    _ ≤ ((2 * M + 1) * (n : ℝ)) * (((2 * M + 1) * (n : ℝ)) *
          P.real {ω | (n : ℝ) * δ < ‖Z 0 ω‖} ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (2 * M + 1) ^ 2 * (n : ℝ) ^ 2 * P.real {ω | (n : ℝ) * δ < ‖Z 0 ω‖} ^ 2 := by ring
  refine (div_le_div_of_nonneg_right hnum_le hB_pos.le).trans_eq ?_
  dsimp only [Pi.div_apply, Function.comp_apply] at hnorm_pos ⊢
  field_simp [hn_pos.ne', hnorm_pos.ne', hp_pos.ne', hB_pos.ne']

/-- Symmetric-interval spelling of `tendsto_sum_double_norm_gt_div_rareEvent_zero` over
`Finset.Icc (-⌊(n : ℝ) * M⌋) ⌊(n : ℝ) * M⌋`. -/
theorem tendsto_sum_double_norm_gt_neg_floor_div_rareEvent_zero
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFailureSet ν 𝒜 Γ)
    {M δ : ℝ} (hM : 0 < M) (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.Icc (-⌊(n : ℝ) * M⌋) ⌊(n : ℝ) * M⌋,
      ∑ j ∈ (Finset.Icc (-⌊(n : ℝ) * M⌋) ⌊(n : ℝ) * M⌋).erase i,
        P.real {ω | (n : ℝ) * δ < ‖Z i ω‖ ∧ (n : ℝ) * δ < ‖Z j ω‖}) /
      P.real (rareEvent A Z n Γ 0)) atTop (𝓝 0) :=
  (tendsto_sum_double_norm_gt_div_rareEvent_zero h_indep h_ident hmean0 hRV hα hA_sum 𝒜 h𝒜 hΓ
    hM hδ).congr fun _ ↦ by rw [neg_mul, Int.ceil_neg]

end ShortMemoryCatastrophe

end Papers.arxiv_2506_10256

end
