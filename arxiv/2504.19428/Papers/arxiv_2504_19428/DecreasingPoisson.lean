/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Conrad J. Burden, Robert C. Griffiths, "The
   Feller diffusion conditioned on a single ancestral founder", arXiv:2504.19428,
   https://arxiv.org/abs/2504.19428, DOI: https://doi.org/10.1016/j.tpb.2025.09.001. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19428.OrderedSimplices

import TauCeti.Probability.PointProcess.Poisson.Count
import TauCeti.Probability.PointProcess.Poisson.IntegerValued
import TauCeti.Probability.PointProcess.Poisson.OccurrenceTime

/-!
# Decreasing Intensity Time-Changes for Poisson Point Processes on `(0, ∞)` and `ℝ`

Time-change inverses, tail count laws, marginal event-time densities, and joint decreasing
event-time densities for smooth strictly decreasing cumulative intensities `Φ : (0, ∞) → (0, ∞)`
and `Φ : ℝ → (0, ∞)` pushing forward a unit-rate homogeneous Poisson random measure on `ℝ≥0`,
following Burden and Griffiths, *The Feller diffusion conditioned on a single ancestral founder*
(`arXiv:2504.19428`). All results are proved under standard Lean axioms.

## Main declarations
- Decreasing intensity maps on `(0, ∞)` (in `Papers.«arxiv-2504.19428»`):
  `exists_decreasingTimeChange_Ioi`, `hasLaw_decreasing_count_Ioi`,
  `hasLaw_decreasing_time_Ioi`, `hasLaw_decreasing_times_joint_Ioi`.
- Decreasing intensity maps on `ℝ`:
  `exists_decreasingTimeChange_real`, `hasLaw_decreasing_count_real`,
  `hasLaw_decreasing_time_real`, `hasLaw_decreasing_times_joint_real`.

## Source correspondence
- `paper_SingleFounder_v56_arxiv.tex` (`arXiv:2504.19428`):
  - Infinite-horizon decreasing cumulative intensities on `(0, ∞)` in Section 4 (Theorem 6,
    `\label{theorem:infT1Distribs}`, lines 617–658) and Section 5 (Theorem 7,
    `\label{theorem:unifT1Distribs}`, lines 754–809):
    `exists_decreasingTimeChange_Ioi`, `hasLaw_decreasing_count_Ioi`,
    `hasLaw_decreasing_time_Ioi`, `hasLaw_decreasing_times_joint_Ioi`.
  - Shifted-timescale decreasing cumulative intensity on `ℝ` in Section 8 (Theorem 11,
    `\label{theorem:LargeXDistribs}`, lines 1178–1212):
    `exists_decreasingTimeChange_real`, `hasLaw_decreasing_count_real`,
    `hasLaw_decreasing_time_real`, `hasLaw_decreasing_times_joint_real`.

-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal Nat NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2504_19428

/-! ### Shared Decreasing-Intensity Pushforward Helpers -/

private lemma decreasing_continuousOn_inv {T : Set ℝ} {Φ ψ G : ℝ → ℝ}
    (hT_conv : ∀ a b, a ∈ T → b ∈ T → Icc a b ⊆ T)
    (hderiv : ∀ s ∈ T, HasDerivAt Φ (-ψ s) s ∧ 0 < ψ s) (hanti : StrictAntiOn Φ T)
    (hG_mem : ∀ u > 0, G u ∈ T) (hG_left : ∀ s ∈ T, G (Φ s) = s)
    (hG_right : ∀ u > 0, Φ (G u) = u) :
    ContinuousOn G (Ioi 0) ∧ StrictAntiOn G (Ioi 0) := by
  have hG_anti : StrictAntiOn G (Ioi 0) := fun u hu v hv huv ↦ by
    by_contra hle
    have := hanti.antitoneOn (hG_mem u hu) (hG_mem v hv) (le_of_not_gt hle)
    rw [hG_right u hu, hG_right v hv] at this; linarith
  refine ⟨fun u hu ↦ ?_, hG_anti⟩
  let a : ℝ := u / 2; let b : ℝ := u + 1
  have ha0 : 0 < a := by dsimp [a]; linarith [mem_Ioi.mp hu]
  have hb0 : 0 < b := by dsimp [b]; linarith [mem_Ioi.mp hu]
  have hsub : Icc (G b) (G a) ⊆ T := hT_conv _ _ (hG_mem b hb0) (hG_mem a ha0)
  have hbij : BijOn Φ (Icc (G b) (G a)) (Icc a b) :=
    ⟨fun x hx ↦ ⟨by rw [← hG_right a ha0]; exact hanti.antitoneOn (hsub hx) (hG_mem a ha0) hx.2,
      by rw [← hG_right b hb0]; exact hanti.antitoneOn (hG_mem b hb0) (hsub hx) hx.1⟩,
      (hanti.mono hsub).injOn, fun y hy ↦ let hy0 := ha0.trans_le hy.1
        ⟨G y, ⟨hG_anti.antitoneOn hy0 hb0 hy.2, hG_anti.antitoneOn ha0 hy0 hy.1⟩, hG_right y hy0⟩⟩
  exact (continuousOn_inv_compact
    (fun x hx ↦ (hderiv x (hsub hx)).1.continuousAt.continuousWithinAt) hbij
    (fun x hx ↦ hG_left x (hsub hx)) u
    ⟨by dsimp [a]; linarith [mem_Ioi.mp hu], by dsimp [b]; linarith⟩).mono_of_mem_nhdsWithin <|
      mem_nhdsWithin.mpr ⟨Ioo a b, isOpen_Ioo,
        ⟨by dsimp [a]; linarith [mem_Ioi.mp hu], by dsimp [b]; linarith⟩,
        fun _ hx ↦ Ioo_subset_Icc_self hx.1⟩

private lemma hasLaw_decreasing_count_aux {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure ℝ≥0} (hM : IsPoissonRandomMeasure P M nnvolume)
    {T : Set ℝ} {Φ G : ℝ → ℝ} (hanti : StrictAntiOn Φ T) (hG_anti : StrictAntiOn G (Ioi 0))
    (hG_meas : Measurable G) (hG_mem : ∀ u > 0, G u ∈ T)
    (hG_left : ∀ s ∈ T, G (Φ s) = s) (hG_right : ∀ u > 0, Φ (G u) = u)
    {s : ℝ} (hs : s ∈ T) (hΦpos : 0 < Φ s) :
    HasLaw (fun ω ↦ ⌊(((M ω).map fun u : ℝ≥0 ↦ G (u : ℝ)) (Ioi s)).toNNReal⌋₊)
      (poissonMeasure (Φ s).toNNReal) P := by
  have hG_nn : Measurable (fun u : ℝ≥0 ↦ G (u : ℝ)) :=
    hG_meas.comp NNReal.continuous_coe.measurable
  have hmapM := hM.map hG_nn
  have hmeas_Ioi : (nnvolume.map fun u : ℝ≥0 ↦ G (u : ℝ)) (Ioi s) = ENNReal.ofReal (Φ s) := by
    rw [Measure.map_apply hG_nn measurableSet_Ioi]
    have hdiff : ((fun u : ℝ≥0 ↦ G (u : ℝ)) ⁻¹' Ioi s) \ {0} = Ioo 0 (Φ s).toNNReal := by
      ext u; simp only [Set.mem_sdiff, mem_preimage, mem_Ioi, mem_singleton_iff, mem_Ioo]
      constructor
      · rintro ⟨hGu, hu0⟩
        have hu_pos_nn : 0 < u := pos_iff_ne_zero.mpr hu0
        have hu_pos : (0 : ℝ) < (u : ℝ) := hu_pos_nn
        refine ⟨hu_pos_nn, ?_⟩
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hΦpos.le]
        have := hanti hs (hG_mem u hu_pos) hGu; rwa [hG_right u hu_pos] at this
      · rintro ⟨hu_pos, hu_lt⟩
        have hu_pos' : (0 : ℝ) < (u : ℝ) := hu_pos
        have hu_lt' : (u : ℝ) < Φ s := by rwa [← Real.coe_toNNReal _ hΦpos.le, NNReal.coe_lt_coe]
        refine ⟨?_, hu_pos.ne'⟩
        have := hG_anti hu_pos' hΦpos hu_lt'; rwa [hG_left s hs] at this
    rw [← measure_sdiff_null (measure_singleton (0 : ℝ≥0)), hdiff, nnvolume_Ioo, tsub_zero,
      ENNReal.ofReal]
  have hfin : (nnvolume.map fun u : ℝ≥0 ↦ G (u : ℝ)) (Ioi s) < ∞ := by
    rw [hmeas_Ioi]; exact ENNReal.ofReal_lt_top
  simpa only [hmeas_Ioi, ENNReal.ofReal, ENNReal.toNNReal_coe] using
    hmapM.hasLaw_natFloor measurableSet_Ioi hfin

private lemma hasLaw_decreasing_time_aux {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure ℝ≥0} (hM : IsPoissonRandomMeasure P M nnvolume)
    {T : Set ℝ} {Φ ψ G : ℝ → ℝ} (hT : MeasurableSet T)
    (hderiv : ∀ s ∈ T, HasDerivAt Φ (-ψ s) s ∧ 0 < ψ s) (hanti : StrictAntiOn Φ T)
    (himg : Φ '' T = Ioi 0) (hG_meas : Measurable G) (hG_left : ∀ s ∈ T, G (Φ s) = s)
    {k : ℕ} (hk : 1 ≤ k) :
    HasLaw (fun ω ↦ G ((M ω).occurrenceTime (k - 1)).toReal)
      (volume.withDensity fun s : ℝ ↦ ENNReal.ofReal (T.indicator
        (fun x ↦ (Φ x) ^ (k - 1) / ((k - 1)! : ℝ) * ψ x * Real.exp (-Φ x)) s)) P := by
  have hM1 : IsPoissonRandomMeasure P M (((1 : ℝ≥0) : ℝ≥0∞) • nnvolume) := by
    simpa only [ENNReal.coe_one, one_smul] using hM
  have hgamma : HasLaw (fun ω ↦ ((M ω).occurrenceTime (k - 1)).toReal)
      (gammaMeasure (k : ℝ) 1) P := by
    have hk_cast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel hk
    simpa only [NNReal.coe_one, hk_cast] using hM1.hasLaw_toReal_occurrenceTime zero_lt_one (k - 1)
  have hcomp := (hasLaw_map (P := gammaMeasure (k : ℝ) 1) hG_meas.aemeasurable).comp hgamma
  have hpush : (gammaMeasure (k : ℝ) 1).map G =
      volume.withDensity fun s : ℝ ↦ ENNReal.ofReal (T.indicator
        (fun x ↦ (Φ x) ^ (k - 1) / ((k - 1)! : ℝ) * ψ x * Real.exp (-Φ x)) s) := by
    rw [gammaMeasure_nat_one_eq_withDensity hk]
    have hcov := map_withDensity_of_inverse_1d (S := Ioi 0) (T := T)
      (F := Φ) (F' := fun s ↦ -ψ s) (G := G) measurableSet_Ioi hT hG_meas
      (fun s hs ↦ (hderiv s hs).1.hasDerivWithinAt) hanti.injOn himg hG_left
      (fun u ↦ ENNReal.ofReal (if 0 < u then u ^ (k - 1) / ((k - 1)! : ℝ) * Real.exp (-u) else 0))
      (fun u hu ↦ by simp [mem_Ioi.not.mp hu])
    rw [hcov]; congr 1; funext s
    by_cases hs : s ∈ T
    · rw [indicator_of_mem hs, indicator_of_mem hs]
      have hΦpos : 0 < Φ s := by
        have : Φ s ∈ Φ '' T := ⟨s, hs, rfl⟩; rwa [himg] at this
      have hψpos : 0 < ψ s := (hderiv s hs).2
      simp only [hΦpos, ↓reduceIte, abs_neg, abs_of_pos hψpos]
      rw [← ENNReal.ofReal_mul hψpos.le]; congr 1; ring
    · rw [indicator_of_notMem hs, indicator_of_notMem hs, ENNReal.ofReal_zero]
  rwa [hpush] at hcomp

private lemma hasLaw_decreasing_times_joint_aux {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure ℝ≥0} (hM : IsPoissonRandomMeasure P M nnvolume)
    {T : Set ℝ} {Φ ψ G : ℝ → ℝ} (hT : MeasurableSet T)
    (hderiv : ∀ s ∈ T, HasDerivAt Φ (-ψ s) s ∧ 0 < ψ s) (hanti : StrictAntiOn Φ T)
    (himg : Φ '' T = Ioi 0) (hG_meas : Measurable G)
    (hG_left : ∀ s ∈ T, G (Φ s) = s) (hG_right : ∀ u > 0, Φ (G u) = u)
    {k : ℕ} (hk : 1 ≤ k) :
    HasLaw (fun ω (i : Fin k) ↦ G ((M ω).occurrenceTime i.1).toReal)
      (volume.withDensity fun s : Fin k → ℝ ↦
        ENNReal.ofReal (({s : Fin k → ℝ | (∀ i, s i ∈ T) ∧ StrictAnti s}).indicator
          (fun v ↦ (∏ j : Fin k, ψ (v j)) * Real.exp (-Φ (v ⟨k - 1, by omega⟩))) s)) P := by
  let w : (Fin k → ℝ) → ℝ≥0∞ := fun u ↦
    ENNReal.ofReal ((orderedPosSimplex k).indicator (fun v ↦ Real.exp (-v ⟨k - 1, by omega⟩)) u)
  have hGpi_meas : Measurable (fun (u : Fin k → ℝ) i ↦ G (u i)) :=
    measurable_pi_iff.mpr fun i ↦ hG_meas.comp (measurable_pi_apply i)
  have hcomp := (hasLaw_map (P := volume.withDensity w) hGpi_meas.aemeasurable).comp
    (hasLaw_unitPoisson_occurrenceTimes hM hk)
  have hpush : (volume.withDensity w).map (fun (u : Fin k → ℝ) i ↦ G (u i)) =
      volume.withDensity fun s : Fin k → ℝ ↦
        ENNReal.ofReal (({s : Fin k → ℝ | (∀ i, s i ∈ T) ∧ StrictAnti s}).indicator
          (fun v ↦ (∏ j : Fin k, ψ (v j)) * Real.exp (-Φ (v ⟨k - 1, by omega⟩))) s) := by
    have hcov := map_withDensity_of_inverse_pi (r := k) (S := Ioi 0) (T := T)
      (F := Φ) (F' := fun s ↦ -ψ s) (G := G) measurableSet_Ioi hT hG_meas
      (fun s hs ↦ (hderiv s hs).1.hasDerivWithinAt) hanti.injOn himg
      hG_left (fun u hu ↦ hG_right u hu) w (unitPoisson_weight_measurable hk)
      (fun _ ↦ unitPoisson_weight_zero_of_notMem hk)
    rw [hcov]; congr 1; funext s
    let A : Set (Fin k → ℝ) := {s | (∀ i, s i ∈ T) ∧ StrictAnti s}
    by_cases hs_box : s ∈ Set.univ.pi fun _ : Fin k ↦ T
    · rw [indicator_of_mem hs_box]
      have hs_T : ∀ i, s i ∈ T := fun i ↦ hs_box i (mem_univ i)
      have hΦ_pos : ∀ i, 0 < Φ (s i) := fun i ↦ by
        have : Φ (s i) ∈ Φ '' T := ⟨s i, hs_T i, rfl⟩; rwa [himg] at this
      have hΦ_mem : (fun i ↦ Φ (s i)) ∈ orderedPosSimplex k ↔ s ∈ A := by
        rw [mem_orderedPosSimplex_iff]
        refine ⟨fun ⟨_, hsm⟩ ↦ ⟨hs_T, fun a b hab ↦ ?_⟩,
          fun ⟨_, hsa⟩ ↦ ⟨hΦ_pos, fun a b hab ↦ hanti (hs_T b) (hs_T a) (hsa hab)⟩⟩
        by_contra hle; linarith [hanti.antitoneOn (hs_T a) (hs_T b) (le_of_not_gt hle), hsm hab]
      by_cases hs_ord : s ∈ A
      · rw [indicator_of_mem hs_ord]; simp only [w, indicator_of_mem (hΦ_mem.mpr hs_ord)]
        have hψ_pos : ∀ i : Fin k, 0 < ψ (s i) := fun i ↦ (hderiv (s i) (hs_T i)).2
        rw [show (∏ i : Fin k, ENNReal.ofReal |-ψ (s i)|) =
            ENNReal.ofReal (∏ i : Fin k, ψ (s i)) by
          rw [ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ (hψ_pos i).le)]
          exact Finset.prod_congr rfl fun i _ ↦ by rw [abs_neg, abs_of_pos (hψ_pos i)],
          ← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ ↦ (hψ_pos i).le)]
      · rw [indicator_of_notMem hs_ord, ENNReal.ofReal_zero]
        simp only [w, indicator_of_notMem (hΦ_mem.not.mpr hs_ord), ENNReal.ofReal_zero, mul_zero]
    · have hnot : s ∉ A := fun h ↦ hs_box fun i _ ↦ h.1 i
      rw [indicator_of_notMem hs_box, indicator_of_notMem hnot, ENNReal.ofReal_zero]
  rwa [hpush] at hcomp

private lemma exists_decreasing_inv_aux {T : Set ℝ} {Φ ψ : ℝ → ℝ}
    (hT_conv : ∀ a b, a ∈ T → b ∈ T → Icc a b ⊆ T)
    (hderiv : ∀ s ∈ T, HasDerivAt Φ (-ψ s) s ∧ 0 < ψ s) (hanti : StrictAntiOn Φ T)
    (himg : Φ '' T = Ioi 0) :
    ∃ G : ℝ → ℝ, Measurable G ∧ ContinuousOn G (Ioi 0) ∧ StrictAntiOn G (Ioi 0) ∧
      (∀ u > 0, G u ∈ T) ∧ (∀ s ∈ T, G (Φ s) = s) ∧ (∀ u > 0, Φ (G u) = u) := by
  classical
  have hex : ∀ u > 0, ∃ s ∈ T, Φ s = u := fun u hu ↦ by
    have : u ∈ Φ '' T := by rw [himg]; exact hu
    exact this
  let G : ℝ → ℝ := fun u ↦ if hu : 0 < u then (hex u hu).choose else 0
  have hG_mem (u : ℝ) (hu : 0 < u) : G u ∈ T := by simpa [G, hu] using (hex u hu).choose_spec.1
  have hG_right (u : ℝ) (hu : 0 < u) : Φ (G u) = u := by
    simpa [G, hu] using (hex u hu).choose_spec.2
  have hG_left (s : ℝ) (hs : s ∈ T) : G (Φ s) = s := by
    have hΦpos : 0 < Φ s := by have : Φ s ∈ Φ '' T := ⟨s, hs, rfl⟩; rwa [himg] at this
    exact hanti.injOn (hG_mem _ hΦpos) hs (hG_right _ hΦpos)
  have ⟨hG_cont, hG_anti⟩ :=
    decreasing_continuousOn_inv hT_conv hderiv hanti hG_mem hG_left hG_right
  have hG_meas : Measurable G := by
    rw [show G = (Ioi 0).piecewise G 0 by
      funext u; by_cases hu : 0 < u <;> simp [G, hu, Set.piecewise]]
    exact ContinuousOn.measurable_piecewise hG_cont continuous_zero.continuousOn measurableSet_Ioi
  exact ⟨G, hG_meas, hG_cont, hG_anti, hG_mem, hG_left, hG_right⟩

/-! ### Decreasing Intensity Maps on `(0, ∞)` -/

private lemma strictAntiOn_Ioi_of_deriv_neg {Φ ψ : ℝ → ℝ}
    (hderiv : ∀ s > 0, HasDerivAt Φ (-ψ s) s ∧ 0 < ψ s) : StrictAntiOn Φ (Ioi 0) := by
  intro a ha b hb hab
  have hsub : Icc a b ⊆ Ioi 0 := fun x hx ↦ ha.trans_le hx.1
  have hcont : ContinuousOn Φ (Icc a b) := fun x hx ↦
    (hderiv x (hsub hx)).1.continuousAt.continuousWithinAt
  exact strictAntiOn_of_deriv_neg (convex_Icc a b) hcont
    (fun x hx ↦ by
      rw [interior_Icc] at hx
      rw [(hderiv x (ha.trans hx.1)).1.deriv]; linarith [(hderiv x (ha.trans hx.1)).2])
    ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab

private lemma decreasing_Ioi_image {Φ ψ : ℝ → ℝ}
    (hderiv : ∀ s > 0, HasDerivAt Φ (-ψ s) s ∧ 0 < ψ s)
    (h0 : Tendsto Φ (𝓝[>] 0) atTop) (hinf : Tendsto Φ atTop (𝓝 0)) : Φ '' Ioi 0 = Ioi 0 := by
  have hanti := strictAntiOn_Ioi_of_deriv_neg hderiv
  ext y; simp only [mem_image, mem_Ioi]
  constructor
  · rintro ⟨s, hs, rfl⟩
    by_contra hle; push Not at hle
    have h1 : Φ (s + 1) < Φ s := hanti hs (show (0 : ℝ) < s + 1 by linarith) (by linarith)
    have hge : ∀ᶠ x in atTop, Φ x ≤ Φ (s + 1) :=
      (eventually_ge_atTop (s + 1)).mono fun _ hx ↦
        hanti.antitoneOn (show (0 : ℝ) < s + 1 by linarith) (show (0 : ℝ) < _ by linarith) hx
    linarith [le_of_tendsto hinf hge]
  · intro hy
    obtain ⟨a, hya, ha0⟩ := ((h0.eventually_ge_atTop y).and self_mem_nhdsWithin).exists
    obtain ⟨b, hby, hba⟩ := ((hinf.eventually (gt_mem_nhds hy)).and (eventually_gt_atTop a)).exists
    have ha0' : 0 < a := ha0
    have hcont : ContinuousOn Φ (Icc a b) := fun x hx ↦
      (hderiv x (ha0'.trans_le hx.1)).1.continuousAt.continuousWithinAt
    obtain ⟨s, hs, hΦs⟩ := intermediate_value_Icc' hba.le hcont ⟨hby.le, hya⟩
    exact ⟨s, ha0'.trans_le hs.1, hΦs⟩

private lemma decreasing_Ioi_pos {Φ ψ : ℝ → ℝ}
    (hderiv : ∀ s > 0, HasDerivAt Φ (-ψ s) s ∧ 0 < ψ s)
    (h0 : Tendsto Φ (𝓝[>] 0) atTop) (hinf : Tendsto Φ atTop (𝓝 0)) {s : ℝ} (hs : 0 < s) :
    0 < Φ s := by
  have : Φ s ∈ Φ '' Ioi 0 := ⟨s, hs, rfl⟩
  rwa [decreasing_Ioi_image hderiv h0 hinf] at this

private lemma decreasing_Ioi_inv_props {Φ ψ G : ℝ → ℝ}
    (hderiv : ∀ s > 0, HasDerivAt Φ (-ψ s) s ∧ 0 < ψ s)
    (hG_pos : ∀ u > 0, 0 < G u) (hG_left : ∀ s > 0, G (Φ s) = s)
    (hG_right : ∀ u > 0, Φ (G u) = u) :
    ContinuousOn G (Ioi 0) ∧ StrictAntiOn G (Ioi 0) :=
  decreasing_continuousOn_inv (T := Ioi 0) (fun _ _ ha _ _ hx ↦ ha.trans_le hx.1)
    hderiv (strictAntiOn_Ioi_of_deriv_neg hderiv) hG_pos hG_left hG_right

/-- Existence of the smooth strictly decreasing inverse `G : ℝ → ℝ` of `Φ : (0, ∞) → (0, ∞)`
satisfying `Φ' = -ψ < 0`, `Φ(0⁺) = ∞`, and `Φ(∞) = 0`. -/
theorem exists_decreasingTimeChange_Ioi {Φ ψ : ℝ → ℝ}
    (hderiv : ∀ s > 0, HasDerivAt Φ (-ψ s) s ∧ 0 < ψ s)
    (h0 : Tendsto Φ (𝓝[>] 0) atTop) (hinf : Tendsto Φ atTop (𝓝 0)) :
    ∃ G : ℝ → ℝ,
      Measurable G ∧ ContinuousOn G (Ioi 0) ∧ StrictAntiOn G (Ioi 0) ∧
      (∀ u > 0, 0 < G u) ∧ (∀ s > 0, G (Φ s) = s) ∧ (∀ u > 0, Φ (G u) = u) :=
  exists_decreasing_inv_aux (T := Ioi 0)
    (fun _ _ ha _ _ hx ↦ (mem_Ioi.mp ha).trans_le hx.1)
    hderiv (strictAntiOn_Ioi_of_deriv_neg hderiv) (decreasing_Ioi_image hderiv h0 hinf)

/-- Count law for a decreasing intensity map `Φ : (0, ∞) → (0, ∞)`: pushing a unit-rate Poisson
random measure `M` on `ℝ≥0` forward along `u ↦ G (u : ℝ)` gives a Poisson random measure on `ℝ`
whose count on `(s, ∞)` (`s > 0`) has law `poissonMeasure (Φ s).toNNReal`. -/
theorem hasLaw_decreasing_count_Ioi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure ℝ≥0} (hM : IsPoissonRandomMeasure P M nnvolume)
    {Φ ψ G : ℝ → ℝ}
    (hderiv : ∀ s > 0, HasDerivAt Φ (-ψ s) s ∧ 0 < ψ s)
    (h0 : Tendsto Φ (𝓝[>] 0) atTop) (hinf : Tendsto Φ atTop (𝓝 0))
    (hG_meas : Measurable G) (hG_pos : ∀ u > 0, 0 < G u)
    (hG_left : ∀ s > 0, G (Φ s) = s) (hG_right : ∀ u > 0, Φ (G u) = u)
    {s : ℝ} (hs : 0 < s) :
    HasLaw (fun ω ↦ ⌊(((M ω).map fun u : ℝ≥0 ↦ G (u : ℝ)) (Ioi s)).toNNReal⌋₊)
      (poissonMeasure (Φ s).toNNReal) P :=
  hasLaw_decreasing_count_aux hM (strictAntiOn_Ioi_of_deriv_neg hderiv)
    (decreasing_Ioi_inv_props hderiv hG_pos hG_left hG_right).2 hG_meas hG_pos hG_left hG_right
    hs (decreasing_Ioi_pos hderiv h0 hinf hs)

/-- Marginal density for a decreasing intensity map `Φ : (0, ∞) → (0, ∞)`: for `k ≥ 1`,
`G ((M ω).occurrenceTime (k - 1)).toReal` has Lebesgue density
`s ↦ Φ(s)^(k - 1) / (k - 1)! * ψ(s) * exp (-Φ(s))` on `(0, ∞)`. -/
theorem hasLaw_decreasing_time_Ioi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure ℝ≥0} (hM : IsPoissonRandomMeasure P M nnvolume)
    {Φ ψ G : ℝ → ℝ}
    (hderiv : ∀ s > 0, HasDerivAt Φ (-ψ s) s ∧ 0 < ψ s)
    (h0 : Tendsto Φ (𝓝[>] 0) atTop) (hinf : Tendsto Φ atTop (𝓝 0))
    (hG_meas : Measurable G) (hG_left : ∀ s > 0, G (Φ s) = s)
    {k : ℕ} (hk : 1 ≤ k) :
    HasLaw (fun ω ↦ G ((M ω).occurrenceTime (k - 1)).toReal)
      (volume.withDensity fun s : ℝ ↦ ENNReal.ofReal (if 0 < s then
        (Φ s) ^ (k - 1) / ((k - 1)! : ℝ) * ψ s * Real.exp (-Φ s) else 0)) P := by
  simpa only [indicator, mem_Ioi] using
    hasLaw_decreasing_time_aux hM measurableSet_Ioi hderiv
      (strictAntiOn_Ioi_of_deriv_neg hderiv) (decreasing_Ioi_image hderiv h0 hinf)
      hG_meas hG_left hk

/-- Joint density for a decreasing intensity map `Φ : (0, ∞) → (0, ∞)`: for `k ≥ 1`, the mapped
arrival tuple `i ↦ G ((M ω).occurrenceTime i.1).toReal` has Lebesgue density
`s ↦ (∏ j, ψ (s j)) * exp (-Φ (s ⟨k - 1, _⟩))` on `orderedAntiPos k`. -/
theorem hasLaw_decreasing_times_joint_Ioi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure ℝ≥0} (hM : IsPoissonRandomMeasure P M nnvolume)
    {Φ ψ G : ℝ → ℝ}
    (hderiv : ∀ s > 0, HasDerivAt Φ (-ψ s) s ∧ 0 < ψ s)
    (h0 : Tendsto Φ (𝓝[>] 0) atTop) (hinf : Tendsto Φ atTop (𝓝 0))
    (hG_meas : Measurable G) (hG_left : ∀ s > 0, G (Φ s) = s)
    (hG_right : ∀ u > 0, Φ (G u) = u)
    {k : ℕ} (hk : 1 ≤ k) :
    HasLaw (fun ω (i : Fin k) ↦ G ((M ω).occurrenceTime i.1).toReal)
      (volume.withDensity fun s : Fin k → ℝ ↦
        ENNReal.ofReal ((orderedAntiPos k).indicator
          (fun v ↦ (∏ j : Fin k, ψ (v j)) * Real.exp (-Φ (v ⟨k - 1, by omega⟩))) s)) P := by
  simpa only [orderedAntiPos_def, mem_Ioi] using
    hasLaw_decreasing_times_joint_aux hM measurableSet_Ioi hderiv
      (strictAntiOn_Ioi_of_deriv_neg hderiv) (decreasing_Ioi_image hderiv h0 hinf)
      hG_meas hG_left hG_right hk

/-! ### Decreasing Intensity Maps on `ℝ` -/

private lemma strictAnti_real_of_deriv_neg {Φ ψ : ℝ → ℝ}
    (hderiv : ∀ s : ℝ, HasDerivAt Φ (-ψ s) s ∧ 0 < ψ s) : StrictAnti Φ :=
  strictAnti_of_deriv_neg (f := Φ) (fun s ↦ by rw [(hderiv s).1.deriv]; linarith [(hderiv s).2])

private lemma decreasing_real_image {Φ ψ : ℝ → ℝ}
    (hderiv : ∀ s : ℝ, HasDerivAt Φ (-ψ s) s ∧ 0 < ψ s)
    (hbot : Tendsto Φ atBot atTop) (htop : Tendsto Φ atTop (𝓝 0)) : Φ '' Set.univ = Ioi 0 := by
  have hanti := strictAnti_real_of_deriv_neg hderiv
  ext y; simp only [mem_image, mem_univ, true_and, mem_Ioi]
  constructor
  · rintro ⟨s, rfl⟩
    by_contra hle; push Not at hle
    have h1 : Φ (s + 1) < Φ s := hanti (by linarith)
    have hge : ∀ᶠ x in atTop, Φ x ≤ Φ (s + 1) :=
      (eventually_ge_atTop (s + 1)).mono fun _ hx ↦ hanti.antitone hx
    linarith [le_of_tendsto htop hge]
  · intro hy
    obtain ⟨a, ha⟩ := (hbot.eventually_ge_atTop y).exists
    obtain ⟨b, hby, hab⟩ := ((htop.eventually (gt_mem_nhds hy)).and (eventually_gt_atTop a)).exists
    have hcont : ContinuousOn Φ (Icc a b) := fun x _ ↦
      (hderiv x).1.continuousAt.continuousWithinAt
    obtain ⟨s, _, hΦs⟩ := intermediate_value_Icc' hab.le hcont ⟨hby.le, ha⟩
    exact ⟨s, hΦs⟩

private lemma decreasing_real_pos {Φ ψ : ℝ → ℝ}
    (hderiv : ∀ s : ℝ, HasDerivAt Φ (-ψ s) s ∧ 0 < ψ s)
    (hbot : Tendsto Φ atBot atTop) (htop : Tendsto Φ atTop (𝓝 0)) (s : ℝ) : 0 < Φ s := by
  have : Φ s ∈ Φ '' Set.univ := ⟨s, mem_univ _, rfl⟩
  rwa [decreasing_real_image hderiv hbot htop] at this

private lemma decreasing_real_inv_props {Φ ψ G : ℝ → ℝ}
    (hderiv : ∀ s : ℝ, HasDerivAt Φ (-ψ s) s ∧ 0 < ψ s)
    (hG_left : ∀ s : ℝ, G (Φ s) = s) (hG_right : ∀ u > 0, Φ (G u) = u) :
    ContinuousOn G (Ioi 0) ∧ StrictAntiOn G (Ioi 0) :=
  decreasing_continuousOn_inv (T := Set.univ) (fun _ _ _ _ _ _ ↦ mem_univ _)
    (fun s _ ↦ hderiv s) ((strictAnti_real_of_deriv_neg hderiv).strictAntiOn _)
    (fun _ _ ↦ mem_univ _) (fun s _ ↦ hG_left s) hG_right

/-- Existence of the smooth strictly decreasing inverse `G : ℝ → ℝ` on `(0, ∞)` of a smooth
strictly decreasing intensity `Φ : ℝ → (0, ∞)` satisfying `Φ' = -ψ < 0`, `Φ(-∞) = ∞`, and
`Φ(+∞) = 0`. -/
theorem exists_decreasingTimeChange_real {Φ ψ : ℝ → ℝ}
    (hderiv : ∀ s : ℝ, HasDerivAt Φ (-ψ s) s ∧ 0 < ψ s)
    (hbot : Tendsto Φ atBot atTop) (htop : Tendsto Φ atTop (𝓝 0)) :
    ∃ G : ℝ → ℝ,
      Measurable G ∧ ContinuousOn G (Ioi 0) ∧ StrictAntiOn G (Ioi 0) ∧
      (∀ s : ℝ, G (Φ s) = s) ∧ (∀ u > 0, Φ (G u) = u) := by
  obtain ⟨G, hG_meas, hG_cont, hG_anti, _, hG_left, hG_right⟩ :=
    exists_decreasing_inv_aux (fun _ _ _ _ _ _ ↦ mem_univ _)
      (fun s _ ↦ hderiv s) ((strictAnti_real_of_deriv_neg hderiv).strictAntiOn _)
      (decreasing_real_image hderiv hbot htop)
  exact ⟨G, hG_meas, hG_cont, hG_anti, fun s ↦ hG_left s (mem_univ s), hG_right⟩

/-- Count law for a decreasing intensity map `Φ : ℝ → (0, ∞)`: pushing a unit-rate Poisson
random measure `M` on `ℝ≥0` forward along `u ↦ G (u : ℝ)` gives a Poisson random measure on `ℝ`
whose count on `(s, ∞)` (`s ∈ ℝ`) has law `poissonMeasure (Φ s).toNNReal`. -/
theorem hasLaw_decreasing_count_real {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure ℝ≥0} (hM : IsPoissonRandomMeasure P M nnvolume)
    {Φ ψ G : ℝ → ℝ}
    (hderiv : ∀ s : ℝ, HasDerivAt Φ (-ψ s) s ∧ 0 < ψ s)
    (hbot : Tendsto Φ atBot atTop) (htop : Tendsto Φ atTop (𝓝 0))
    (hG_meas : Measurable G) (hG_left : ∀ s : ℝ, G (Φ s) = s)
    (hG_right : ∀ u > 0, Φ (G u) = u) (s : ℝ) :
    HasLaw (fun ω ↦ ⌊(((M ω).map fun u : ℝ≥0 ↦ G (u : ℝ)) (Ioi s)).toNNReal⌋₊)
      (poissonMeasure (Φ s).toNNReal) P :=
  hasLaw_decreasing_count_aux hM ((strictAnti_real_of_deriv_neg hderiv).strictAntiOn _)
    (decreasing_real_inv_props hderiv hG_left hG_right).2 hG_meas
    (fun _ _ ↦ mem_univ _) (fun s _ ↦ hG_left s) hG_right (mem_univ s)
    (decreasing_real_pos hderiv hbot htop s)

/-- Marginal density for a decreasing intensity map `Φ : ℝ → (0, ∞)`: for `k ≥ 1`,
`G ((M ω).occurrenceTime (k - 1)).toReal` has Lebesgue density
`s ↦ Φ(s)^(k - 1) / (k - 1)! * ψ(s) * exp (-Φ(s))` on all of `ℝ`. -/
theorem hasLaw_decreasing_time_real {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure ℝ≥0} (hM : IsPoissonRandomMeasure P M nnvolume)
    {Φ ψ G : ℝ → ℝ}
    (hderiv : ∀ s : ℝ, HasDerivAt Φ (-ψ s) s ∧ 0 < ψ s)
    (hbot : Tendsto Φ atBot atTop) (htop : Tendsto Φ atTop (𝓝 0))
    (hG_meas : Measurable G) (hG_left : ∀ s : ℝ, G (Φ s) = s)
    {k : ℕ} (hk : 1 ≤ k) :
    HasLaw (fun ω ↦ G ((M ω).occurrenceTime (k - 1)).toReal)
      (volume.withDensity fun s : ℝ ↦
        ENNReal.ofReal ((Φ s) ^ (k - 1) / ((k - 1)! : ℝ) * ψ s * Real.exp (-Φ s))) P := by
  simpa only [indicator_univ] using
    hasLaw_decreasing_time_aux hM MeasurableSet.univ (fun s _ ↦ hderiv s)
      ((strictAnti_real_of_deriv_neg hderiv).strictAntiOn _)
      (decreasing_real_image hderiv hbot htop) hG_meas (fun s _ ↦ hG_left s) hk

/-- Joint density for a decreasing intensity map `Φ : ℝ → (0, ∞)`: for `k ≥ 1`, the mapped
arrival tuple `i ↦ G ((M ω).occurrenceTime i.1).toReal` has Lebesgue density
`s ↦ (∏ j, ψ (s j)) * exp (-Φ (s ⟨k - 1, _⟩))` on `orderedAntiReal k`. -/
theorem hasLaw_decreasing_times_joint_real {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure ℝ≥0} (hM : IsPoissonRandomMeasure P M nnvolume)
    {Φ ψ G : ℝ → ℝ}
    (hderiv : ∀ s : ℝ, HasDerivAt Φ (-ψ s) s ∧ 0 < ψ s)
    (hbot : Tendsto Φ atBot atTop) (htop : Tendsto Φ atTop (𝓝 0))
    (hG_meas : Measurable G) (hG_left : ∀ s : ℝ, G (Φ s) = s)
    (hG_right : ∀ u > 0, Φ (G u) = u)
    {k : ℕ} (hk : 1 ≤ k) :
    HasLaw (fun ω (i : Fin k) ↦ G ((M ω).occurrenceTime i.1).toReal)
      (volume.withDensity fun s : Fin k → ℝ ↦
        ENNReal.ofReal ((orderedAntiReal k).indicator
          (fun v ↦ (∏ j : Fin k, ψ (v j)) * Real.exp (-Φ (v ⟨k - 1, by omega⟩))) s)) P := by
  simpa only [orderedAntiReal_def, mem_univ, implies_true, true_and] using
    hasLaw_decreasing_times_joint_aux hM MeasurableSet.univ (fun s _ ↦ hderiv s)
      ((strictAnti_real_of_deriv_neg hderiv).strictAntiOn _)
      (decreasing_real_image hderiv hbot htop) hG_meas (fun s _ ↦ hG_left s) hG_right hk

end Papers.arxiv_2504_19428
