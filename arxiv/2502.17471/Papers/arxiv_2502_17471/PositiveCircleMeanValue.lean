module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vilmos Totik, "The mean value property
   (corrected version)", arXiv:2502.17471 (v1), https://arxiv.org/abs/2502.17471. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2502.17471/README.md.
-/

public import Papers.arxiv_2502_17471.DiskSmoothing
import Mathlib.Topology.Compactness.Compact

/-!
# Positive Functions with the Unit-Circle Mean Value Property (Problems 3 and 4)

This module formalizes Problems 3 and 4 (lines 157–170) and the extremal compactness and
functional-equation proof of Section 10 (`\label{sectsol4}`, lines 857–910) of Vilmos Totik's
"The mean value property (corrected version)" (`arXiv:2502.17471v1`), using standard Lean axioms:

- **Compactness and invariances of `𝒦_δ` (`normalizedDoubleSmoothedClosure`, eq. `\ref{ggh}`)**:
  compactness in the product topology on `ℂ → ℝ`, positivity, continuity, `HasUnitCircleMeanValue`,
  and closure under conjugation, unit rotations, and translation-renormalization.
- **Extremal functional equations (`extremalUnitGrowth_eq_one`)**: attainment of the maximal
  unit-shift factors `β` and `γ`, propagation of `h'(z + 1) = β h'(z)` and `h'(z + I) = γ h'(z)`
  to all of `ℂ`, symmetrization `h'''` tending to `+∞` at `∞` when `β > 1`, and contradiction
  with the unit-circle minimum principle (`unit_circle_min_principle`).
- **Solutions to Problems 4 and 3 (`problem4_pos_unit_circle_mean_value_const`,
  `problem4_nonneg_unit_circle_mean_value_const`,
  `problem3_bounded_unit_circle_mean_value_const`)**: constancy of positive, nonnegative, and
  bounded continuous functions with the unit-circle mean value property on `ℂ`.
-/

public section

namespace Papers.arxiv_2502_17471

open Complex Metric Set Filter MeasureTheory Topology

/-! ### Section 10: Compactness of `𝒦_δ` (`\label{ggh}`, lines 857–872) -/

/-- The double-smoothed family `ℱ_{δδ}` of functions `h = (f_δ)_δ` where `f : ℂ → ℝ` is strictly
positive and satisfies `HasUnitCircleMeanValue f` (`meanvalue_c.tex` line 857). -/
@[expose] def doubleSmoothedFamily (δ : ℝ) : Set (ℂ → ℝ) :=
  {h : ℂ → ℝ | ∃ f : ℂ → ℝ,
    HasUnitCircleMeanValue f ∧ (∀ z : ℂ, 0 < f z) ∧ h = diskAverage (diskAverage f δ) δ}

/-- Definitional unfolding of `doubleSmoothedFamily`. -/
theorem doubleSmoothedFamily_def (δ : ℝ) :
    doubleSmoothedFamily δ = {h : ℂ → ℝ | ∃ f : ℂ → ℝ,
      HasUnitCircleMeanValue f ∧ (∀ z : ℂ, 0 < f z) ∧ h = diskAverage (diskAverage f δ) δ} := rfl

@[simp] theorem mem_doubleSmoothedFamily_iff {δ : ℝ} {h : ℂ → ℝ} :
    h ∈ doubleSmoothedFamily δ ↔ ∃ f : ℂ → ℝ,
      HasUnitCircleMeanValue f ∧ (∀ z : ℂ, 0 < f z) ∧ h = diskAverage (diskAverage f δ) δ := Iff.rfl

/-- The compact closure `𝒦_δ` of `{h ∈ ℱ_{δδ} | h 0 = 1}` in the topology of pointwise
convergence on `ℂ → ℝ` (`meanvalue_c.tex` eq. `\ref{ggh}`, lines 864–872). -/
@[expose] def normalizedDoubleSmoothedClosure (δ : ℝ) : Set (ℂ → ℝ) :=
  closure {h ∈ doubleSmoothedFamily δ | h 0 = 1}

/-- Definitional unfolding of `normalizedDoubleSmoothedClosure`. -/
theorem normalizedDoubleSmoothedClosure_def (δ : ℝ) :
    normalizedDoubleSmoothedClosure δ = closure {h ∈ doubleSmoothedFamily δ | h 0 = 1} := rfl

@[simp] theorem mem_normalizedDoubleSmoothedClosure_iff {δ : ℝ} {h : ℂ → ℝ} :
    h ∈ normalizedDoubleSmoothedClosure δ ↔
      h ∈ closure {g ∈ doubleSmoothedFamily δ | g 0 = 1} := Iff.rfl

/-- The constant function `1` belongs to `normalizedDoubleSmoothedClosure δ`, so `𝒦_δ` is
nonempty for every `δ > 0`. -/
theorem nonempty_normalizedDoubleSmoothedClosure {δ : ℝ} (hδ : 0 < δ) :
    (normalizedDoubleSmoothedClosure δ).Nonempty :=
  ⟨fun _ ↦ 1, subset_closure ⟨⟨fun _ ↦ 1, hasUnitCircleMeanValue_const 1, fun _ ↦ zero_lt_one,
    by ext z; rw [show diskAverage (fun _ : ℂ ↦ (1 : ℝ)) δ = fun _ ↦ 1 from
      funext (diskAverage_const 1 hδ), diskAverage_const 1 hδ]⟩, rfl⟩⟩

private theorem mem_doubleSmoothedFamily_harnack {δ R : ℝ} (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    (hR : 0 ≤ R) {h : ℂ → ℝ} (hh : h ∈ doubleSmoothedFamily δ) (hh0 : h 0 = 1)
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) R) :
    harnackLowerBound δ R ≤ h z ∧ h z ≤ harnackUpperBound δ R := by
  obtain ⟨f, hf, hpos, rfl⟩ := hh
  have hharn := (harnack_diskAverage hδ0 hδ4 hR).2.2 (hf.diskAverage hδ0)
    (diskAverage_pos hf.continuous hδ0 hpos) 0 z
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)
  rwa [zero_add, hh0, mul_one, mul_one] at hharn

private theorem mem_doubleSmoothedFamily_lipschitz {δ R : ℝ} (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    (hR : 0 ≤ R) {h : ℂ → ℝ} (hh : h ∈ doubleSmoothedFamily δ) (hh0 : h 0 = 1)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ Metric.closedBall (0 : ℂ) R)
    (hz₂ : z₂ ∈ Metric.closedBall (0 : ℂ) R) :
    |h z₁ - h z₂| ≤ (4 * harnackUpperBound δ (R + δ) ^ 2 / δ) * ‖z₁ - z₂‖ := by
  obtain ⟨f, hf, hpos, rfl⟩ := hh
  have hg_cont : Continuous (diskAverage f δ) := continuous_diskAverage hf.continuous hδ0
  have hU_pos : 0 < harnackUpperBound δ (R + δ) :=
    lt_of_lt_of_le (harnack_diskAverage hδ0 hδ4 (by linarith)).1
      (harnack_diskAverage hδ0 hδ4 (by linarith)).2.1
  have hg0_pos : 0 < diskAverage f δ 0 := diskAverage_pos hf.continuous hδ0 hpos 0
  have hg_bound : ∀ w ∈ Metric.closedBall (0 : ℂ) (R + δ),
      diskAverage f δ w ≤ harnackUpperBound δ (R + δ) * diskAverage f δ 0 := fun w hw ↦ by
    have hharn := (harnack_diskAverage (R := R + δ) hδ0 hδ4 (by linarith)).2.2 hf hpos 0 w
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hw)
    rw [zero_add] at hharn; exact hharn.2
  have hlip := lipschitz_diskAverage_on_closedBall hg_cont
    (fun w ↦ (diskAverage_pos hf.continuous hδ0 hpos w).le) hδ0 hR
    (mul_nonneg hU_pos.le hg0_pos.le) hg_bound hz₁ hz₂
  have hUδ_pos : 0 < harnackUpperBound δ δ :=
    lt_of_lt_of_le (harnack_diskAverage hδ0 hδ4 hδ0.le).1
      (harnack_diskAverage hδ0 hδ4 hδ0.le).2.1
  have hg0_le : diskAverage f δ 0 ≤ harnackUpperBound δ δ := by
    have hint : (Real.pi * δ ^ 2) * (harnackLowerBound δ δ * diskAverage f δ 0) ≤
        ∫ w in Metric.ball (0 : ℂ) δ, diskAverage f δ w := by
      rw [← show (∫ _ in Metric.ball (0 : ℂ) δ, harnackLowerBound δ δ * diskAverage f δ 0) =
        (Real.pi * δ ^ 2) * (harnackLowerBound δ δ * diskAverage f δ 0) by
        rw [setIntegral_const, smul_eq_mul, volume_real_ball_eq 0 hδ0.le]]
      refine setIntegral_mono_on (integrableOn_const (hs := ball_volume_ne_top 0 δ))
        ((hg_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 δ)).mono_set
          Metric.ball_subset_closedBall) measurableSet_ball fun w hw ↦ ?_
      have hh1 := ((harnack_diskAverage hδ0 hδ4 hδ0.le).2.2 hf hpos 0 w
        (by simpa [Metric.mem_ball, dist_zero_right] using hw : ‖w‖ < δ).le).1
      rwa [zero_add] at hh1
    have hle1 : harnackLowerBound δ δ * diskAverage f δ 0 ≤ 1 := by
      rw [← hh0, diskAverage_apply,
        ← mul_le_mul_iff_of_pos_left (by positivity : 0 < Real.pi * δ ^ 2)]
      calc (Real.pi * δ ^ 2) * (harnackLowerBound δ δ * diskAverage f δ 0) ≤
            ∫ w in Metric.ball (0 : ℂ) δ, diskAverage f δ w := hint
        _ = (Real.pi * δ ^ 2) * ((Real.pi * δ ^ 2)⁻¹ *
              ∫ w in Metric.ball (0 : ℂ) δ, diskAverage f δ w) := by
            rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    calc diskAverage f δ 0 =
          harnackUpperBound δ δ * (harnackLowerBound δ δ * diskAverage f δ 0) := by
            rw [harnackLowerBound_def, ← mul_assoc, mul_inv_cancel₀ hUδ_pos.ne', one_mul]
      _ ≤ harnackUpperBound δ δ := by nlinarith [hle1, hUδ_pos]
  have hU_mono : harnackUpperBound δ δ ≤ harnackUpperBound δ (R + δ) :=
    pow_le_pow_right₀ (one_le_harnack_base hδ0 hδ4)
      (Nat.ceil_mono (div_le_div_of_nonneg_right (max_le_max_right 0 (by linarith)) zero_le_two))
  exact hlip.trans (by
    have : harnackUpperBound δ (R + δ) * diskAverage f δ 0 ≤ harnackUpperBound δ (R + δ) ^ 2 := by
      nlinarith [hg0_le.trans hU_mono, hU_pos]
    gcongr)

/-- **Compactness of `𝒦_δ`** (`meanvalue_c.tex` eq. `\ref{ggh}`, lines 865–871):
for `0 < δ ≤ 1 / 4`, the normalized double-smoothed closure `normalizedDoubleSmoothedClosure δ`
is compact in the topology of pointwise convergence on `ℂ → ℝ`. -/
theorem isCompact_normalizedDoubleSmoothedClosure {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4) :
    IsCompact (normalizedDoubleSmoothedClosure δ) := by
  let box : Set (ℂ → ℝ) :=
    {h : ℂ → ℝ | ∀ z : ℂ, h z ∈ Set.Icc (0 : ℝ) (harnackUpperBound δ ‖z‖)}
  have hbox_comp : IsCompact box := isCompact_pi_infinite fun _ ↦ isCompact_Icc
  have hsub_box : {h ∈ doubleSmoothedFamily δ | h 0 = 1} ⊆ box := fun h ⟨hh, hh0⟩ z ↦ by
    have hharn := mem_doubleSmoothedFamily_harnack hδ0 hδ4 (norm_nonneg z) hh hh0
      (by simp [Metric.mem_closedBall] : z ∈ Metric.closedBall (0 : ℂ) ‖z‖)
    exact ⟨(harnack_diskAverage hδ0 hδ4 (norm_nonneg z)).1.le.trans hharn.1, hharn.2⟩
  exact hbox_comp.of_isClosed_subset isClosed_closure
    (hbox_comp.isClosed.closure_subset_iff.mpr hsub_box)

/-! ### Section 10: Properties and Invariances of `𝒦_δ` -/

private theorem exists_approx_of_mem_normalizedDoubleSmoothedClosure {δ : ℝ}
    {h : ℂ → ℝ} (hh : h ∈ normalizedDoubleSmoothedClosure δ) (F : Finset ℂ) {ε : ℝ}
    (hε : 0 < ε) : ∃ g ∈ doubleSmoothedFamily δ, g 0 = 1 ∧ ∀ z ∈ F, |g z - h z| < ε := by
  let U : Set (ℂ → ℝ) := ⋂ z ∈ F, (fun g : ℂ → ℝ ↦ g z) ⁻¹' Metric.ball (h z) ε
  obtain ⟨g, hgU, hgS⟩ := _root_.mem_closure_iff.mp hh U
    (isOpen_biInter_finset fun z _ ↦ Metric.isOpen_ball.preimage (continuous_apply z))
    (Set.mem_iInter₂.mpr fun z _ ↦ by simp [hε])
  exact ⟨g, hgS.1, hgS.2, fun z hz ↦ by simpa [Real.dist_eq] using Set.mem_iInter₂.mp hgU z hz⟩

/-- Every function in `normalizedDoubleSmoothedClosure δ` takes the value `1` at `0`. -/
theorem mem_normalizedDoubleSmoothedClosure_zero {δ : ℝ}
    {h : ℂ → ℝ} (hh : h ∈ normalizedDoubleSmoothedClosure δ) : h 0 = 1 :=
  eq_of_forall_dist_le fun ε hε ↦ by
    obtain ⟨g, _, hg0, ha⟩ := exists_approx_of_mem_normalizedDoubleSmoothedClosure hh {0} hε
    have h0 := ha 0 (Finset.mem_singleton_self 0); rw [hg0, abs_sub_comm] at h0
    rw [Real.dist_eq]; exact h0.le

private theorem mem_normalizedDoubleSmoothedClosure_harnack {δ R : ℝ}
    (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hR : 0 ≤ R)
    {h : ℂ → ℝ} (hh : h ∈ normalizedDoubleSmoothedClosure δ)
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) R) :
    harnackLowerBound δ R ≤ h z ∧ h z ≤ harnackUpperBound δ R := by
  refine ⟨le_of_forall_pos_le_add fun ε hε ↦ ?_, le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  · obtain ⟨g, hg, hg0, ha⟩ := exists_approx_of_mem_normalizedDoubleSmoothedClosure hh {z} hε
    have hgz := ha z (Finset.mem_singleton_self z); rw [abs_lt] at hgz
    linarith [(mem_doubleSmoothedFamily_harnack hδ0 hδ4 hR hg hg0 hz).1]
  · obtain ⟨g, hg, hg0, ha⟩ := exists_approx_of_mem_normalizedDoubleSmoothedClosure hh {z} hε
    have hgz := ha z (Finset.mem_singleton_self z); rw [abs_lt] at hgz
    linarith [(mem_doubleSmoothedFamily_harnack hδ0 hδ4 hR hg hg0 hz).2]

/-- Every function in `normalizedDoubleSmoothedClosure δ` (`0 < δ ≤ 1 / 4`) is strictly
positive everywhere on `ℂ`. -/
theorem mem_normalizedDoubleSmoothedClosure_pos {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    {h : ℂ → ℝ} (hh : h ∈ normalizedDoubleSmoothedClosure δ) (z : ℂ) : 0 < h z :=
  lt_of_lt_of_le (harnack_diskAverage hδ0 hδ4 (norm_nonneg z)).1
    (mem_normalizedDoubleSmoothedClosure_harnack hδ0 hδ4 (norm_nonneg z) hh
      (by simp [Metric.mem_closedBall])).1

private theorem mem_normalizedDoubleSmoothedClosure_lipschitz {δ R : ℝ}
    (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hR : 0 ≤ R)
    {h : ℂ → ℝ} (hh : h ∈ normalizedDoubleSmoothedClosure δ)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ Metric.closedBall (0 : ℂ) R)
    (hz₂ : z₂ ∈ Metric.closedBall (0 : ℂ) R) :
    |h z₁ - h z₂| ≤ (4 * harnackUpperBound δ (R + δ) ^ 2 / δ) * ‖z₁ - z₂‖ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨g, hg, hg0, ha⟩ :=
    exists_approx_of_mem_normalizedDoubleSmoothedClosure hh {z₁, z₂} (half_pos hε)
  have h1 := ha z₁ (Finset.mem_insert_self z₁ {z₂})
  have h2 := ha z₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self z₂))
  have hlip := mem_doubleSmoothedFamily_lipschitz hδ0 hδ4 hR hg hg0 hz₁ hz₂
  rw [abs_sub_comm (g z₁) (h z₁)] at h1
  calc |h z₁ - h z₂| = |(h z₁ - g z₁) + (g z₁ - g z₂) + (g z₂ - h z₂)| := by ring_nf
    _ ≤ |(h z₁ - g z₁) + (g z₁ - g z₂)| + |g z₂ - h z₂| := abs_add_le _ _
    _ ≤ |h z₁ - g z₁| + |g z₁ - g z₂| + |g z₂ - h z₂| := by
        linarith [abs_add_le (h z₁ - g z₁) (g z₁ - g z₂)]
    _ ≤ (4 * harnackUpperBound δ (R + δ) ^ 2 / δ) * ‖z₁ - z₂‖ + ε := by linarith

/-- Every function in `normalizedDoubleSmoothedClosure δ` (`0 < δ ≤ 1 / 4`) is continuous. -/
theorem mem_normalizedDoubleSmoothedClosure_continuous {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    {h : ℂ → ℝ} (hh : h ∈ normalizedDoubleSmoothedClosure δ) : Continuous h := by
  rw [continuous_iff_continuousAt]; intro z₀
  let R : ℝ := ‖z₀‖ + 1; let L : ℝ := 4 * harnackUpperBound δ (R + δ) ^ 2 / δ + 1
  have hL : 0 < L := by positivity
  rw [Metric.continuousAt_iff]; intro ε hε
  refine ⟨min 1 (ε / L), lt_min zero_lt_one (div_pos hε hL), fun {z} hz ↦ ?_⟩
  rw [Real.dist_eq]
  have hz_lt1 : ‖z - z₀‖ < 1 := by simpa [dist_eq_norm] using lt_of_lt_of_le hz (min_le_left _ _)
  have hz_lt_eps : ‖z - z₀‖ < ε / L := by
    simpa [dist_eq_norm] using lt_of_lt_of_le hz (min_le_right _ _)
  have hz₀_cb : z₀ ∈ Metric.closedBall (0 : ℂ) R := by simp [Metric.mem_closedBall, R]
  have hz_cb : z ∈ Metric.closedBall (0 : ℂ) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith [show ‖z‖ ≤ ‖z - z₀‖ + ‖z₀‖ by simpa [sub_add_cancel] using norm_add_le (z - z₀) z₀]
  have hlip := mem_normalizedDoubleSmoothedClosure_lipschitz hδ0 hδ4 (by positivity) hh hz_cb hz₀_cb
  have hmul : L * ‖z - z₀‖ < ε := (lt_div_iff₀' hL).mp hz_lt_eps
  nlinarith [norm_nonneg (z - z₀)]

/-- Every function in `normalizedDoubleSmoothedClosure δ` (`0 < δ ≤ 1 / 4`) satisfies the
unit-circle mean value property `HasUnitCircleMeanValue`. -/
theorem mem_normalizedDoubleSmoothedClosure_hasUnitCircleMeanValue {δ : ℝ}
    (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    {h : ℂ → ℝ} (hh : h ∈ normalizedDoubleSmoothedClosure δ) :
    HasUnitCircleMeanValue h := by
  have hcont := mem_normalizedDoubleSmoothedClosure_continuous hδ0 hδ4 hh
  rw [hasUnitCircleMeanValue_iff]; refine ⟨hcont, fun z ↦ eq_of_forall_dist_le fun ε hε ↦ ?_⟩
  rw [Real.dist_eq]
  let R : ℝ := ‖z‖ + 2; let L : ℝ := 4 * harnackUpperBound δ (R + δ) ^ 2 / δ + 1
  have hL : 0 < L := by positivity
  let η : ℝ := min 1 (ε / (4 * L))
  have hη : 0 < η := lt_min zero_lt_one (div_pos hε (by positivity))
  obtain ⟨s, hs_cov⟩ := (isCompact_closedBall (0 : ℂ) R).elim_finite_subcover
    (fun y : Metric.closedBall (0 : ℂ) R ↦ Metric.ball (y : ℂ) η)
    (fun _ ↦ Metric.isOpen_ball) fun w hw ↦ Set.mem_iUnion.mpr ⟨⟨w, hw⟩, Metric.mem_ball_self hη⟩
  obtain ⟨g, hg, hg0, ha⟩ := exists_approx_of_mem_normalizedDoubleSmoothedClosure
    hh (insert z (s.image Subtype.val)) (by linarith)
  obtain ⟨f, hf, hpos_f, rfl⟩ := hg
  have hg_mv : HasUnitCircleMeanValue (diskAverage (diskAverage f δ) δ) :=
    (hf.diskAverage hδ0).diskAverage hδ0
  have hunif : ∀ w ∈ Metric.closedBall (0 : ℂ) R,
      |diskAverage (diskAverage f δ) δ w - h w| ≤ 3 * ε / 4 := by
    intro w hw; obtain ⟨y, hy_s, hy_ball⟩ := Set.mem_iUnion₂.mp (hs_cov hw)
    rw [Metric.mem_ball, dist_eq_norm] at hy_ball
    have hmul : L * ‖w - y.1‖ < ε / 4 := by
      have := (lt_div_iff₀' (by positivity : 0 < 4 * L)).mp
        (lt_of_lt_of_le hy_ball (min_le_right _ _)); linarith
    have hlip_g := mem_doubleSmoothedFamily_lipschitz hδ0 hδ4 (by positivity)
      ⟨f, hf, hpos_f, rfl⟩ hg0 hw y.2
    have hlip_h :=
      mem_normalizedDoubleSmoothedClosure_lipschitz hδ0 hδ4 (by positivity) hh y.2 hw
    rw [norm_sub_rev] at hlip_h
    have hy_app' : |diskAverage (diskAverage f δ) δ y.1 - h y.1| ≤ ε / (4 * L) :=
      (ha y.1 (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hy_s))).le.trans
        (min_le_right _ _)
    have hK : 4 * harnackUpperBound δ (R + δ) ^ 2 / δ * ‖w - y.1‖ ≤ L * ‖w - y.1‖ := by
      dsimp [L]; nlinarith [norm_nonneg (w - y.1)]
    have htri : |diskAverage (diskAverage f δ) δ w - h w| ≤
        |diskAverage (diskAverage f δ) δ w - diskAverage (diskAverage f δ) δ y.1| +
          |diskAverage (diskAverage f δ) δ y.1 - h y.1| + |h y.1 - h w| := by
      rw [show diskAverage (diskAverage f δ) δ w - h w =
        (diskAverage (diskAverage f δ) δ w - diskAverage (diskAverage f δ) δ y.1 +
          (diskAverage (diskAverage f δ) δ y.1 - h y.1)) + (h y.1 - h w) by ring]
      linarith [abs_add_le
          (diskAverage (diskAverage f δ) δ w - diskAverage (diskAverage f δ) δ y.1 +
            (diskAverage (diskAverage f δ) δ y.1 - h y.1)) (h y.1 - h w),
        abs_add_le (diskAverage (diskAverage f δ) δ w - diskAverage (diskAverage f δ) δ y.1)
          (diskAverage (diskAverage f δ) δ y.1 - h y.1)]
    have hε4 : ε / (4 * L) ≤ ε / 4 := div_le_div_of_nonneg_left hε.le (by norm_num)
      (by dsimp [L]; linarith [show 0 ≤ 4 * harnackUpperBound δ (R + δ) ^ 2 / δ by positivity])
    linarith
  have hcirc_diff :
      |Real.circleAverage h z 1 - Real.circleAverage (diskAverage (diskAverage f δ) δ) z 1| ≤
        3 * ε / 4 := by
    rw [Real.circleAverage_def, Real.circleAverage_def, smul_eq_mul, smul_eq_mul, ← mul_sub,
      abs_mul, abs_of_nonneg (inv_nonneg.mpr (by positivity)),
      ← intervalIntegral.integral_sub
        (f := fun θ ↦ h (circleMap z 1 θ))
        (g := fun θ ↦ diskAverage (diskAverage f δ) δ (circleMap z 1 θ))
        ((hcont.comp (continuous_circleMap z 1)).intervalIntegrable 0 (2 * Real.pi))
        ((hg_mv.continuous.comp (continuous_circleMap z 1)).intervalIntegrable 0 (2 * Real.pi))]
    have habs_int : |(∫ θ in (0 : ℝ)..(2 * Real.pi),
          (h (circleMap z 1 θ) - diskAverage (diskAverage f δ) δ (circleMap z 1 θ)))| ≤
        2 * Real.pi * (3 * ε / 4) := by
      calc |(∫ θ in (0 : ℝ)..(2 * Real.pi),
              (h (circleMap z 1 θ) - diskAverage (diskAverage f δ) δ (circleMap z 1 θ)))| ≤
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              |h (circleMap z 1 θ) - diskAverage (diskAverage f δ) δ (circleMap z 1 θ)| :=
          intervalIntegral.abs_integral_le_integral_abs (by positivity)
        _ ≤ ∫ _ in (0 : ℝ)..(2 * Real.pi), (3 * ε / 4) := by
          refine intervalIntegral.integral_mono_on (by positivity)
            (((hcont.comp (continuous_circleMap z 1)).sub
              (hg_mv.continuous.comp (continuous_circleMap z 1))).norm.intervalIntegrable 0
              (2 * Real.pi)) intervalIntegrable_const fun θ _ ↦ ?_
          rw [abs_sub_comm]; refine hunif _ ?_; rw [Metric.mem_closedBall, dist_zero_right]
          have hcm : ‖circleMap z 1 θ‖ ≤ ‖z‖ + 1 := by
            simpa [circleMap] using norm_add_le z (Complex.exp (↑θ * Complex.I))
          linarith
        _ = 2 * Real.pi * (3 * ε / 4) := by simp [smul_eq_mul]; ring
    calc (2 * Real.pi)⁻¹ * |(∫ θ in (0 : ℝ)..(2 * Real.pi),
            (h (circleMap z 1 θ) - diskAverage (diskAverage f δ) δ (circleMap z 1 θ)))| ≤
          (2 * Real.pi)⁻¹ * (2 * Real.pi * (3 * ε / 4)) :=
        mul_le_mul_of_nonneg_left habs_int (inv_nonneg.mpr (by positivity))
      _ = 3 * ε / 4 := by field_simp [Real.pi_ne_zero]
  rw [hg_mv.circleAverage_eq z] at hcirc_diff
  have hz_app' : |diskAverage (diskAverage f δ) δ z - h z| ≤ ε / 4 := by
    have h1 := (ha z (Finset.mem_insert_self z _)).le.trans (min_le_right _ _)
    have h2 : ε / (4 * L) ≤ ε / 4 := div_le_div_of_nonneg_left hε.le (by norm_num)
      (by dsimp [L]; linarith [show 0 ≤ 4 * harnackUpperBound δ (R + δ) ^ 2 / δ by positivity])
    linarith
  linarith [abs_sub_le (Real.circleAverage h z 1) (diskAverage (diskAverage f δ) δ z) (h z)]

/-- `normalizedDoubleSmoothedClosure δ` is invariant under complex conjugation
`z ↦ h (starRingEnd ℂ z)`. -/
theorem mem_normalizedDoubleSmoothedClosure_conj {δ : ℝ}
    {h : ℂ → ℝ} (hh : h ∈ normalizedDoubleSmoothedClosure δ) :
    (fun z : ℂ ↦ h (starRingEnd ℂ z)) ∈ normalizedDoubleSmoothedClosure δ := by
  let Φ : (ℂ → ℝ) → (ℂ → ℝ) := fun g z ↦ g (starRingEnd ℂ z)
  have hΦ_mem : Φ '' {g ∈ doubleSmoothedFamily δ | g 0 = 1} ⊆
      {g ∈ doubleSmoothedFamily δ | g 0 = 1} := by
    rintro _ ⟨g, ⟨⟨f, hf, hpos, rfl⟩, hg0⟩, rfl⟩
    refine ⟨⟨fun w ↦ f (starRingEnd ℂ w), hf.comp_conj, fun w ↦ hpos _, ?_⟩, by simpa [Φ] using hg0⟩
    have h1 : diskAverage (fun w ↦ f (starRingEnd ℂ w)) δ =
        fun w ↦ diskAverage f δ (starRingEnd ℂ w) := funext (diskAverage_comp_conj f δ)
    ext z; dsimp only [Φ]; rw [h1, diskAverage_comp_conj]
  exact closure_mono hΦ_mem
    (image_closure_subset_closure_image (continuous_pi fun z ↦ continuous_apply (starRingEnd ℂ z))
      ⟨h, hh, rfl⟩)

/-- `normalizedDoubleSmoothedClosure δ` is invariant under unit-modulus rotations
`z ↦ h (u * z)` (`‖u‖ = 1`). -/
theorem mem_normalizedDoubleSmoothedClosure_mul_unit {δ : ℝ}
    {h : ℂ → ℝ} (hh : h ∈ normalizedDoubleSmoothedClosure δ) {u : ℂ} (hu : ‖u‖ = 1) :
    (fun z : ℂ ↦ h (u * z)) ∈ normalizedDoubleSmoothedClosure δ := by
  let Φ : (ℂ → ℝ) → (ℂ → ℝ) := fun g z ↦ g (u * z)
  have hΦ_mem : Φ '' {g ∈ doubleSmoothedFamily δ | g 0 = 1} ⊆
      {g ∈ doubleSmoothedFamily δ | g 0 = 1} := by
    rintro _ ⟨g, ⟨⟨f, hf, hpos, rfl⟩, hg0⟩, rfl⟩
    refine ⟨⟨fun w ↦ f (u * w), hf.comp_mul_left hu, fun w ↦ hpos _, ?_⟩, by simpa [Φ] using hg0⟩
    have h1 : diskAverage (fun w ↦ f (u * w)) δ = fun w ↦ diskAverage f δ (u * w) :=
      funext fun w ↦ diskAverage_comp_mul_unit f δ w hu
    ext z; dsimp only [Φ]; rw [h1, diskAverage_comp_mul_unit _ _ _ hu]
  exact closure_mono hΦ_mem
    (image_closure_subset_closure_image (continuous_pi fun z ↦ continuous_apply (u * z))
      ⟨h, hh, rfl⟩)

/-- `normalizedDoubleSmoothedClosure δ` (`0 < δ ≤ 1 / 4`) is invariant under translation and
renormalization `z ↦ h (z + z₀) / h z₀`. -/
theorem mem_normalizedDoubleSmoothedClosure_shift_div {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    {h : ℂ → ℝ} (hh : h ∈ normalizedDoubleSmoothedClosure δ) (z₀ : ℂ) :
    (fun z : ℂ ↦ h (z + z₀) / h z₀) ∈ normalizedDoubleSmoothedClosure δ := by
  have hz₀_pos : 0 < h z₀ := mem_normalizedDoubleSmoothedClosure_pos hδ0 hδ4 hh z₀
  rw [normalizedDoubleSmoothedClosure_def, _root_.mem_closure_iff]
  intro U hU_open hmemU
  obtain ⟨I, u, hu_open, hsubU⟩ := isOpen_pi_iff.mp hU_open _ hmemU
  have hη_ex : ∀ z ∈ I, ∃ r > 0, Metric.ball (h (z + z₀) / h z₀) r ⊆ u z := fun z hz ↦
    Metric.isOpen_iff.mp (hu_open z hz).1 _ (hu_open z hz).2
  let η : ℂ → ℝ := fun z ↦ if hz : z ∈ I then Classical.choose (hη_ex z hz) else 1
  have hη_pos : ∀ z ∈ I, 0 < η z := fun z hz ↦ by
    dsimp only [η]; split_ifs; exact (Classical.choose_spec (hη_ex z hz)).1
  have hη_sub : ∀ z ∈ I, Metric.ball (h (z + z₀) / h z₀) (η z) ⊆ u z := fun z hz ↦ by
    dsimp only [η]; split_ifs; exact (Classical.choose_spec (hη_ex z hz)).2
  let B : ℝ := 1 + ∑ z ∈ I, |h (z + z₀)|
  have hB_pos : 0 < B := by positivity
  let ε₀ : ℝ := if hI : I.Nonempty then
    min (h z₀ / 2) ((I.inf' hI η) * (h z₀ ^ 2 / 2) / (2 * (h z₀ + B))) else h z₀ / 2
  have hε₀ : 0 < ε₀ := by
    dsimp [ε₀]; split_ifs with hI
    · have hinf : 0 < I.inf' hI η := (Finset.lt_inf'_iff hI).mpr hη_pos
      exact lt_min (half_pos hz₀_pos) (div_pos (by positivity) (by positivity))
    · exact half_pos hz₀_pos
  have hε₀_le_half : ε₀ ≤ h z₀ / 2 := by
    dsimp [ε₀]; split_ifs; · exact min_le_left _ _
    · exact le_rfl
  obtain ⟨g, hg, _, ha⟩ := exists_approx_of_mem_normalizedDoubleSmoothedClosure hh
    (insert z₀ (I.image (· + z₀))) hε₀
  obtain ⟨f, hf, hpos, rfl⟩ := hg
  have hgz₀_app := ha z₀ (Finset.mem_insert_self z₀ _)
  have hgz₀_pos : 0 < diskAverage (diskAverage f δ) δ z₀ := by linarith [(abs_lt.mp hgz₀_app).1]
  let g' : ℂ → ℝ := fun z ↦
    diskAverage (diskAverage f δ) δ (z + z₀) / diskAverage (diskAverage f δ) δ z₀
  refine ⟨g', hsubU fun z hz ↦ hη_sub z hz ?_, ⟨⟨fun w ↦ (diskAverage (diskAverage f δ) δ z₀)⁻¹ *
    f (w + z₀), (hf.comp_add_right z₀).smul _, fun w ↦ mul_pos (inv_pos.mpr hgz₀_pos) (hpos _),
    by ext z; dsimp only [g']; rw [doubleDiskAverage_const_mul_comp_add_right, div_eq_inv_mul,
      mul_comm]⟩, by dsimp only [g']; rw [zero_add, div_self hgz₀_pos.ne']⟩⟩
  rw [Metric.mem_ball, Real.dist_eq]
  have hI_ne : I.Nonempty := ⟨z, hz⟩
  have hinf_le : I.inf' hI_ne η ≤ η z := Finset.inf'_le η hz
  have hε₀_le : ε₀ ≤ (I.inf' hI_ne η) * (h z₀ ^ 2 / 2) / (2 * (h z₀ + B)) := by
    dsimp only [ε₀]; split_ifs; exact min_le_right _ _
  have hzz₀_app := ha (z + z₀) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hz))
  have hhz_le_B : |h (z + z₀)| ≤ B := by
    have := Finset.single_le_sum (f := fun w ↦ |h (w + z₀)|) (fun w _ ↦ abs_nonneg _) hz; linarith
  have hden_pos : 0 < diskAverage (diskAverage f δ) δ z₀ * h z₀ := mul_pos hgz₀_pos hz₀_pos
  have hden_low : h z₀ ^ 2 / 2 ≤ diskAverage (diskAverage f δ) δ z₀ * h z₀ := by
    nlinarith [(abs_lt.mp hgz₀_app).1]
  rw [show g' z - h (z + z₀) / h z₀ =
      ((diskAverage (diskAverage f δ) δ (z + z₀) - h (z + z₀)) * h z₀ +
        h (z + z₀) * (h z₀ - diskAverage (diskAverage f δ) δ z₀)) /
        (diskAverage (diskAverage f δ) δ z₀ * h z₀) by
      dsimp only [g']; rw [div_sub_div _ _ hgz₀_pos.ne' hz₀_pos.ne']; ring,
    abs_div, abs_of_pos hden_pos, div_lt_iff₀ hden_pos]
  have hnum : |(diskAverage (diskAverage f δ) δ (z + z₀) - h (z + z₀)) * h z₀ +
      h (z + z₀) * (h z₀ - diskAverage (diskAverage f δ) δ z₀)| ≤ ε₀ * (h z₀ + B) := by
    calc _ ≤ |(diskAverage (diskAverage f δ) δ (z + z₀) - h (z + z₀)) * h z₀| +
            |h (z + z₀) * (h z₀ - diskAverage (diskAverage f δ) δ z₀)| := abs_add_le _ _
      _ = |diskAverage (diskAverage f δ) δ (z + z₀) - h (z + z₀)| * h z₀ +
            |h (z + z₀)| * |diskAverage (diskAverage f δ) δ z₀ - h z₀| := by
          rw [abs_mul, abs_mul, abs_of_pos hz₀_pos, abs_sub_comm (h z₀)]
      _ ≤ ε₀ * (h z₀ + B) := by
          nlinarith [hzz₀_app.le, hgz₀_app.le, hhz_le_B, hz₀_pos, abs_nonneg (h (z + z₀))]
  have hbound_eps : ε₀ * (h z₀ + B) < η z * (h z₀ ^ 2 / 2) := by
    have h1 : ε₀ * (2 * (h z₀ + B)) ≤ I.inf' hI_ne η * (h z₀ ^ 2 / 2) :=
      (le_div_iff₀ (by positivity)).mp hε₀_le
    nlinarith [hinf_le, sq_pos_of_pos hz₀_pos]
  nlinarith [hη_pos z hz]

/-! ### Section 10: Extremal Functional Equations, Contradiction, and Problems 4 & 3 -/

/-- Extremal unit-shift growth factor `β_δ = sup_{h ∈ 𝒦_δ} h(1)` (`meanvalue_c.tex` line 865). -/
@[expose] noncomputable def extremalUnitGrowth (δ : ℝ) : ℝ :=
  sSup ((fun h : ℂ → ℝ ↦ h 1) '' normalizedDoubleSmoothedClosure δ)

/-- Definitional unfolding of `extremalUnitGrowth`. -/
theorem extremalUnitGrowth_def (δ : ℝ) :
    extremalUnitGrowth δ = sSup ((fun h : ℂ → ℝ ↦ h 1) '' normalizedDoubleSmoothedClosure δ) :=
  rfl

private theorem bddAbove_image_eval_one {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4) :
    BddAbove ((fun h : ℂ → ℝ ↦ h 1) '' normalizedDoubleSmoothedClosure δ) :=
  ⟨harnackUpperBound δ 1, by
    rintro _ ⟨h, hh, rfl⟩
    exact (mem_normalizedDoubleSmoothedClosure_harnack hδ0 hδ4 zero_le_one hh
      (by simp [Metric.mem_closedBall])).2⟩

/-- `1 ≤ extremalUnitGrowth δ` for `0 < δ ≤ 1 / 4`. -/
theorem one_le_extremalUnitGrowth {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4) :
    1 ≤ extremalUnitGrowth δ :=
  le_csSup (bddAbove_image_eval_one hδ0 hδ4) ⟨_, subset_closure ⟨⟨fun _ ↦ 1,
    hasUnitCircleMeanValue_const 1, fun _ ↦ zero_lt_one,
    by ext z; rw [show diskAverage (fun _ : ℂ ↦ (1 : ℝ)) δ = fun _ ↦ 1 from
      funext (diskAverage_const 1 hδ0), diskAverage_const 1 hδ0]⟩, rfl⟩, rfl⟩

private theorem mem_normalizedDoubleSmoothedClosure_shift_unit_le {δ : ℝ}
    (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    {h : ℂ → ℝ} (hh : h ∈ normalizedDoubleSmoothedClosure δ) (z θ : ℂ) (hθ : ‖θ‖ = 1) :
    h (z + θ) ≤ extremalUnitGrowth δ * h z := by
  let h₁ : ℂ → ℝ := fun w ↦ h (w + z) / h z; let h₂ : ℂ → ℝ := fun w ↦ h₁ (θ * w)
  have hh₂ : h₂ ∈ normalizedDoubleSmoothedClosure δ := mem_normalizedDoubleSmoothedClosure_mul_unit
    (mem_normalizedDoubleSmoothedClosure_shift_div hδ0 hδ4 hh z) hθ
  have hle : h₂ 1 ≤ extremalUnitGrowth δ :=
    le_csSup (bddAbove_image_eval_one hδ0 hδ4) ⟨h₂, hh₂, rfl⟩
  have h₂_one : h₂ 1 = h (z + θ) / h z := by simp [h₂, h₁, add_comm]
  rwa [h₂_one, div_le_iff₀ (mem_normalizedDoubleSmoothedClosure_pos hδ0 hδ4 hh z)] at hle

/-- Propagation of an extremal linear functional equation `h(z + θ) ≤ c h(z)` with equality at
`z = 0` (`h(θ) = c h(0)`) to all `z ∈ ℂ` (`meanvalue_c.tex` lines 873–883). -/
private theorem propagate_extremal_shift {δ c : ℝ} (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    {h : ℂ → ℝ} (hh : h ∈ normalizedDoubleSmoothedClosure δ)
    {θ : ℂ} (hle : ∀ z : ℂ, h (z + θ) ≤ c * h z) (heq0 : h θ = c * h 0) :
    ∀ z : ℂ, h (z + θ) = c * h z := by
  have hball2 : ∀ {g : ℂ → ℝ}, g ∈ normalizedDoubleSmoothedClosure δ →
      (∀ w : ℂ, g (w + θ) ≤ c * g w) → g θ = c * g 0 →
      ∀ w ∈ Metric.closedBall (0 : ℂ) 2, g (w + θ) = c * g w := by
    intro g hg hgle hgeq0
    let d : ℂ → ℝ := fun w ↦ c * g w - g (w + θ)
    have hg_mv := mem_normalizedDoubleSmoothedClosure_hasUnitCircleMeanValue hδ0 hδ4 hg
    have hd_mv : HasUnitCircleMeanValue d := (hg_mv.smul c).sub (hg_mv.comp_add_right θ)
    have hd_cont : Continuous d := hd_mv.continuous
    have hd_nonneg : ∀ w : ℂ, 0 ≤ d w := fun w ↦ sub_nonneg.mpr (hgle w)
    have hd0 : d 0 = 0 := by simp [d, hgeq0]
    have hint_zero : (∫ w in Metric.ball (0 : ℂ) 2, d w * iteratedCircleKernel w) = 0 := by
      have h := eq_integral_ball_two_mul_iteratedCircleKernel hd_mv 0; simpa [hd0] using h.symm
    have hd_ball : ∀ w ∈ Metric.ball (0 : ℂ) 2, d w = 0 := by
      intro w hw; by_contra hne
      have hdw_pos : 0 < d w := lt_of_le_of_ne (hd_nonneg w) (Ne.symm hne)
      have hw_ne0 : w ≠ 0 := by rintro rfl; exact hne hd0
      rw [Metric.mem_ball, dist_zero_right] at hw
      obtain ⟨r₀, hr₀, hcont_w⟩ := Metric.continuousAt_iff.mp (hd_cont.continuousAt (x := w))
        (d w / 2) (half_pos hdw_pos)
      let r : ℝ := min r₀ (min (‖w‖ / 2) ((2 - ‖w‖) / 2))
      have hr : 0 < r := lt_min hr₀ (lt_min (half_pos (norm_pos_iff.mpr hw_ne0)) (by linarith))
      have hsub : Metric.ball w r ⊆ Metric.ball (0 : ℂ) 2 := fun u hu ↦ by
        rw [Metric.mem_ball, dist_eq_norm] at hu; rw [Metric.mem_ball, dist_zero_right]
        have : r ≤ (2 - ‖w‖) / 2 := (min_le_right _ _).trans (min_le_right _ _)
        linarith [show ‖u‖ ≤ ‖u - w‖ + ‖w‖ by simpa [sub_add_cancel] using norm_add_le (u - w) w]
      have hpos_int : 0 < ∫ u in Metric.ball (0 : ℂ) 2, d u * iteratedCircleKernel u := by
        rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
          (Eventually.of_forall fun u ↦ mul_nonneg (hd_nonneg u) (iteratedCircleKernel_nonneg u))
          (by simpa using integrableOn_ball_two_mul_iteratedCircleKernel hd_cont 0)]
        have hsub_supp : Metric.ball w r ⊆
            Function.support (fun u ↦ d u * iteratedCircleKernel u) ∩ Metric.ball (0 : ℂ) 2 := by
          intro u hu; refine ⟨?_, hsub hu⟩; have hu' := hu
          rw [Function.mem_support]; rw [Metric.mem_ball, dist_eq_norm] at hu
          have hr_r₀ : r ≤ r₀ := min_le_left _ _
          have hr_w : r ≤ ‖w‖ / 2 := (min_le_right _ _).trans (min_le_left _ _)
          have hdu_pos : 0 < d u := by
            have h1 := hcont_w (by rw [dist_eq_norm]; linarith); rw [Real.dist_eq] at h1
            linarith [(abs_lt.mp h1).1]
          have hu_norm_pos : 0 < ‖u‖ := by
            have h1 : ‖w‖ ≤ ‖w - u‖ + ‖u‖ := by simpa [sub_add_cancel] using norm_add_le (w - u) u
            rw [norm_sub_rev] at h1; linarith
          have hu_norm_lt2 : ‖u‖ < 2 := by
            have := hsub hu'; simpa [Metric.mem_ball, dist_zero_right] using this
          exact (mul_pos hdu_pos (iteratedCircleKernel_pos hu_norm_pos hu_norm_lt2)).ne'
        exact lt_of_lt_of_le (Metric.measure_ball_pos MeasureTheory.volume w hr)
          (measure_mono hsub_supp)
      linarith
    have hd_closed : ∀ w ∈ Metric.closedBall (0 : ℂ) 2, d w = 0 := by
      have hcl : Metric.closedBall (0 : ℂ) 2 ⊆ closure (Metric.ball (0 : ℂ) 2) := by
        rw [closure_ball (0 : ℂ) (by norm_num)]
      intro w hw; exact isClosed_singleton.closure_subset_iff.mpr
        (by rintro _ ⟨u, hu, rfl⟩; exact hd_ball u hu)
        (image_closure_subset_closure_image hd_cont ⟨w, hcl hw, rfl⟩)
    intro w hw; have := hd_closed w hw; dsimp [d] at this; linarith
  refine radial_induction_step_two_const (by rwa [zero_add]) (fun w₁ u ih hu_norm ↦ ?_)
  let h₁ : ℂ → ℝ := fun v ↦ h (v + w₁) / h w₁
  have hw₁_pos : 0 < h w₁ := mem_normalizedDoubleSmoothedClosure_pos hδ0 hδ4 hh w₁
  have h₁_le : ∀ v : ℂ, h₁ (v + θ) ≤ c * h₁ v := fun v ↦ by
    dsimp [h₁]; rw [div_le_iff₀ hw₁_pos, mul_assoc c, div_mul_cancel₀ _ hw₁_pos.ne']
    have := hle (v + w₁); rwa [show v + θ + w₁ = v + w₁ + θ by ring]
  have h₁_eq0 : h₁ θ = c * h₁ 0 := by
    dsimp [h₁]; rw [zero_add, div_self hw₁_pos.ne', mul_one, add_comm, ih,
      mul_div_cancel_right₀ _ hw₁_pos.ne']
  have hu_eq := hball2 (mem_normalizedDoubleSmoothedClosure_shift_div hδ0 hδ4 hh w₁) h₁_le h₁_eq0 u
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hu_norm)
  rw [div_eq_iff hw₁_pos.ne', mul_assoc c, div_mul_cancel₀ _ hw₁_pos.ne'] at hu_eq
  rwa [show w₁ + u + θ = u + θ + w₁ by ring, show w₁ + u = u + w₁ by ring]

/-- Existence of an extremal function `h' ∈ 𝒦_δ` satisfying both functional equations
`h'(z + 1) = β h'(z)` and `h'(z + i) = γ h'(z)` with `1 ≤ γ` (`meanvalue_c.tex` lines
871–890). -/
private theorem exists_extremal_both_shifts {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4) :
    ∃ (h' : ℂ → ℝ) (γ : ℝ),
      h' ∈ normalizedDoubleSmoothedClosure δ ∧ 1 ≤ γ ∧
        (∀ z : ℂ, h' (z + 1) = extremalUnitGrowth δ * h' z) ∧
        (∀ z : ℂ, h' (z + Complex.I) = γ * h' z) := by
  let β := extremalUnitGrowth δ
  obtain ⟨h₀, hh₀, hmax₀⟩ := (isCompact_normalizedDoubleSmoothedClosure hδ0 hδ4).exists_isMaxOn
    (nonempty_normalizedDoubleSmoothedClosure hδ0) (continuous_apply (1 : ℂ)).continuousOn
  have hh₀_one : h₀ 1 = β :=
    le_antisymm (le_csSup (bddAbove_image_eval_one hδ0 hδ4) ⟨h₀, hh₀, rfl⟩)
      (csSup_le ((nonempty_normalizedDoubleSmoothedClosure hδ0).image _)
        (by rintro _ ⟨g, hg, rfl⟩; exact hmax₀ hg))
  have hh₀_eq : ∀ z : ℂ, h₀ (z + 1) = β * h₀ z := propagate_extremal_shift hδ0 hδ4 hh₀
    (fun z ↦ mem_normalizedDoubleSmoothedClosure_shift_unit_le hδ0 hδ4 hh₀ z 1 (by simp))
    (by rw [hh₀_one, mem_normalizedDoubleSmoothedClosure_zero hh₀, mul_one])
  let F' : Set (ℂ → ℝ) :=
    normalizedDoubleSmoothedClosure δ ∩ ⋂ z : ℂ, {h : ℂ → ℝ | h (z + 1) = β * h z}
  have hF'_closed : IsClosed F' :=
    (isCompact_normalizedDoubleSmoothedClosure hδ0 hδ4).isClosed.inter (isClosed_iInter fun z ↦
      isClosed_eq (continuous_apply (z + 1)) (continuous_const.mul (continuous_apply z)))
  obtain ⟨h', hh', hmax'⟩ := ((isCompact_normalizedDoubleSmoothedClosure hδ0 hδ4).of_isClosed_subset
    hF'_closed Set.inter_subset_left).exists_isMaxOn ⟨h₀, hh₀, Set.mem_iInter.mpr hh₀_eq⟩
    (continuous_apply Complex.I).continuousOn
  let γ := h' Complex.I
  have hγ_max : ∀ g ∈ F', g Complex.I ≤ γ := fun g hg ↦ hmax' hg
  have h'_mem : h' ∈ normalizedDoubleSmoothedClosure δ := hh'.1
  have h'_eq1 : ∀ z : ℂ, h' (z + 1) = β * h' z := fun z ↦ Set.mem_iInter.mp hh'.2 z
  have h'_shift_F' : ∀ z : ℂ, (fun w : ℂ ↦ h' (w + z) / h' z) ∈ F' := fun z ↦
    ⟨mem_normalizedDoubleSmoothedClosure_shift_div hδ0 hδ4 h'_mem z, Set.mem_iInter.mpr fun w ↦ by
      change h' (w + 1 + z) / h' z = β * (h' (w + z) / h' z)
      rw [show w + 1 + z = (w + z) + 1 by ring, h'_eq1, mul_div_assoc]⟩
  have h'_conj_F' : (fun z : ℂ ↦ h' (starRingEnd ℂ z)) ∈ F' :=
    ⟨mem_normalizedDoubleSmoothedClosure_conj h'_mem,
      Set.mem_iInter.mpr fun z ↦ by simp [map_add, h'_eq1]⟩
  have h_negI_le : h' (-Complex.I) ≤ γ := by simpa using hγ_max _ h'_conj_F'
  have h_inv_le : (h' (-Complex.I))⁻¹ ≤ γ := by
    simpa [mem_normalizedDoubleSmoothedClosure_zero h'_mem, div_eq_inv_mul] using
      hγ_max _ (h'_shift_F' (-Complex.I))
  have h_negI_pos : 0 < h' (-Complex.I) :=
    mem_normalizedDoubleSmoothedClosure_pos hδ0 hδ4 h'_mem (-Complex.I)
  have hγ_ge_one : 1 ≤ γ := by
    have h1 : 1 ≤ h' (-Complex.I) * γ := (inv_le_iff_one_le_mul₀' h_negI_pos).mp h_inv_le
    nlinarith [h_negI_le]
  have h'_leI : ∀ z : ℂ, h' (z + Complex.I) ≤ γ * h' z := fun z ↦ by
    have hle := hγ_max _ (h'_shift_F' z)
    rwa [add_comm Complex.I z,
      div_le_iff₀ (mem_normalizedDoubleSmoothedClosure_pos hδ0 hδ4 h'_mem z)] at hle
  exact ⟨h', γ, h'_mem, hγ_ge_one, h'_eq1, propagate_extremal_shift hδ0 hδ4 h'_mem h'_leI
    (by rw [mem_normalizedDoubleSmoothedClosure_zero h'_mem, mul_one])⟩

/-- **Totik's main extremal identity**: `β_δ = 1` for every `0 < δ ≤ 1 / 4` (`meanvalue_c.tex`
lines 889–905). -/
theorem extremalUnitGrowth_eq_one {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4) :
    extremalUnitGrowth δ = 1 := by
  refine le_antisymm ?_ (one_le_extremalUnitGrowth hδ0 hδ4)
  by_contra hgt; push Not at hgt; set β := extremalUnitGrowth δ
  obtain ⟨h', γ, hh'_mem, hγ1, h'_eq1, h'_eqI⟩ := exists_extremal_both_shifts hδ0 hδ4
  have h'_nat1 : ∀ (m : ℕ) (z : ℂ), h' (z + (m : ℂ)) = β ^ m * h' z := by
    intro m; induction m with
    | zero => intro z; simp
    | succ m ih => intro z; push_cast; rw [← add_assoc, h'_eq1, ih, pow_succ']; ring
  have h'_natI : ∀ (n : ℕ) (z : ℂ), h' (z + (n : ℂ) * Complex.I) = γ ^ n * h' z := by
    intro n; induction n with
    | zero => intro z; simp
    | succ n ih =>
      intro z; push_cast; rw [add_mul, one_mul, ← add_assoc, h'_eqI, ih, pow_succ']; ring
  let m₀ : ℝ := harnackLowerBound δ 2
  have hm₀ : 0 < m₀ := (harnack_diskAverage hδ0 hδ4 zero_le_two).1
  have hquad : ∀ z : ℂ, 0 ≤ z.re → 0 ≤ z.im → m₀ * β ^ Nat.floor z.re ≤ h' z := by
    intro z hre him
    let m : ℕ := Nat.floor z.re; let n : ℕ := Nat.floor z.im
    let w : ℂ := z - (m : ℂ) - (n : ℂ) * Complex.I
    have hw_cb : w ∈ Metric.closedBall (0 : ℂ) 2 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hw_re : 0 ≤ w.re ∧ w.re ≤ 1 := by
        simp only [w, Complex.sub_re, Complex.natCast_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.natCast_im, Complex.I_im, mul_one, sub_self, sub_zero]; dsimp only [m]
        exact ⟨sub_nonneg.mpr (Nat.floor_le hre), by linarith [Nat.lt_floor_add_one z.re]⟩
      have hw_im : 0 ≤ w.im ∧ w.im ≤ 1 := by
        simp only [w, Complex.sub_im, Complex.natCast_im, Complex.mul_im, Complex.I_re, mul_zero,
          Complex.natCast_re, Complex.I_im, mul_one, sub_zero]; have hfl := Nat.floor_le him
        exact ⟨by dsimp only [n]; linarith, by dsimp only [n]; linarith [Nat.lt_floor_add_one z.im]⟩
      have hnorm_le := Complex.norm_le_abs_re_add_abs_im w
      rw [abs_of_nonneg hw_re.1, abs_of_nonneg hw_im.1] at hnorm_le; linarith
    have hw_low : m₀ ≤ h' w :=
      (mem_normalizedDoubleSmoothedClosure_harnack hδ0 hδ4 zero_le_two hh'_mem hw_cb).1
    conv_rhs => rw [show z = w + (n : ℂ) * Complex.I + (m : ℂ) by dsimp [w]; ring]
    rw [h'_nat1, h'_natI]; have hβm : 0 ≤ β ^ m := by positivity
    calc m₀ * β ^ m = (m₀ * β ^ m) * 1 := (mul_one _).symm
      _ ≤ (h' w * β ^ m) * γ ^ n := mul_le_mul (mul_le_mul_of_nonneg_right hw_low hβm)
          (one_le_pow₀ hγ1) zero_le_one (mul_nonneg (hm₀.le.trans hw_low) hβm)
      _ = β ^ m * (γ ^ n * h' w) := by ring
  let h'' : ℂ → ℝ := fun z ↦ h' z + h' (starRingEnd ℂ z)
  let h''' : ℂ → ℝ := fun z ↦ h'' z + h'' (Complex.I * z) + h'' (-z) + h'' (-Complex.I * z)
  have hh'_mv := mem_normalizedDoubleSmoothedClosure_hasUnitCircleMeanValue hδ0 hδ4 hh'_mem
  have hh''_mv : HasUnitCircleMeanValue h'' := hh'_mv.add hh'_mv.comp_conj
  have hh'''_mv : HasUnitCircleMeanValue h''' :=
    ((hh''_mv.add (hh''_mv.comp_mul_left Complex.norm_I)).add
      (by simpa using hh''_mv.comp_mul_left (by simp : ‖(-1 : ℂ)‖ = 1))).add
      (hh''_mv.comp_mul_left (by simp))
  have hh'_pos := mem_normalizedDoubleSmoothedClosure_pos hδ0 hδ4 hh'_mem
  have hh'''_growth : ∀ z : ℂ, m₀ * β ^ Nat.floor (‖z‖ / 2) ≤ h''' z := by
    intro z
    have hex_u : ∃ u ∈ ({z, starRingEnd ℂ z, Complex.I * z, starRingEnd ℂ (Complex.I * z),
        -z, starRingEnd ℂ (-z), -Complex.I * z, starRingEnd ℂ (-Complex.I * z)} : Finset ℂ),
        ‖z‖ / 2 ≤ u.re ∧ 0 ≤ u.im := by
      have hre_im := Complex.norm_le_abs_re_add_abs_im z
      rcases le_or_gt |z.im| |z.re| with h | h
      · rcases le_or_gt 0 z.re with hre0 | hre0
        · rw [abs_of_nonneg hre0] at hre_im h; rcases le_or_gt 0 z.im with him0 | him0
          · exact ⟨z, by simp, by linarith, him0⟩
          · exact ⟨starRingEnd ℂ z, by simp, by simp; linarith, by simp; linarith⟩
        · rw [abs_of_neg hre0] at hre_im h; rcases le_or_gt 0 z.im with him0 | him0
          · exact ⟨starRingEnd ℂ (-z), by simp, by simp; linarith, by simp; linarith⟩
          · exact ⟨-z, by simp, by simp; linarith, by simp; linarith⟩
      · rcases le_or_gt 0 z.im with him0 | him0
        · rw [abs_of_nonneg him0] at hre_im h; rcases le_or_gt 0 z.re with hre0 | hre0
          · exact ⟨starRingEnd ℂ (-Complex.I * z), by simp, by simp; linarith, by simp; linarith⟩
          · exact ⟨-Complex.I * z, by simp, by simp; linarith, by simp; linarith⟩
        · rw [abs_of_neg him0] at hre_im h; rcases le_or_gt 0 z.re with hre0 | hre0
          · exact ⟨Complex.I * z, by simp, by simp; linarith, by simp; linarith⟩
          · exact ⟨starRingEnd ℂ (Complex.I * z), by simp, by simp; linarith, by simp; linarith⟩
    obtain ⟨u, hu_mem, hu_re, hu_im⟩ := hex_u
    have hu_le : h' u ≤ h''' z := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem
      have hpos_all :
          0 < h' z ∧ 0 < h' (starRingEnd ℂ z) ∧ 0 < h' (Complex.I * z) ∧
            0 < h' (starRingEnd ℂ (Complex.I * z)) ∧ 0 < h' (-z) ∧
            0 < h' (starRingEnd ℂ (-z)) ∧ 0 < h' (-Complex.I * z) ∧
            0 < h' (starRingEnd ℂ (-Complex.I * z)) :=
        ⟨hh'_pos _, hh'_pos _, hh'_pos _, hh'_pos _, hh'_pos _, hh'_pos _, hh'_pos _, hh'_pos _⟩
      rcases hu_mem with h | h | h | h | h | h | h | h <;> rw [h] <;> dsimp [h''', h''] <;>
        linarith [hpos_all.1, hpos_all.2.1, hpos_all.2.2.1, hpos_all.2.2.2.1,
          hpos_all.2.2.2.2.1, hpos_all.2.2.2.2.2.1, hpos_all.2.2.2.2.2.2.1,
          hpos_all.2.2.2.2.2.2.2]
    have hpow : β ^ Nat.floor (‖z‖ / 2) ≤ β ^ Nat.floor u.re :=
      pow_le_pow_right₀ hgt.le (Nat.floor_mono hu_re)
    exact (mul_le_mul_of_nonneg_left hpow hm₀.le).trans
      ((hquad u (by linarith [norm_nonneg z]) hu_im).trans hu_le)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (((tendsto_pow_atTop_atTop_of_one_lt
    hgt).const_mul_atTop hm₀).eventually (Filter.eventually_ge_atTop (h''' 0 + 1)))
  let R : ℝ := 2 * (N : ℝ)
  obtain ⟨z₀, _, hz₀_min⟩ := (isCompact_closedBall (0 : ℂ) R).exists_isMinOn
    (Metric.nonempty_closedBall.mpr (by positivity)) hh'''_mv.continuous.continuousOn
  have hglobal_min : ∀ z : ℂ, h''' z₀ ≤ h''' z := fun z ↦ by
    by_cases hzR : ‖z‖ ≤ R
    · exact hz₀_min (by simpa [Metric.mem_closedBall, dist_zero_right] using hzR)
    · push Not at hzR
      have hpow : m₀ * β ^ N ≤ m₀ * β ^ Nat.floor (‖z‖ / 2) := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hgt.le (Nat.le_floor (by dsimp [R] at hzR; linarith))) hm₀.le
      have h1 : h''' z₀ ≤ h''' 0 := hz₀_min (by simp [Metric.mem_closedBall, R])
      have h2 : h''' 0 + 1 ≤ h''' z := (hN N le_rfl).trans (hpow.trans (hh'''_growth z))
      linarith
  have hconst := unit_circle_min_principle hh'''_mv hglobal_min
  have hpowR : m₀ * β ^ N ≤ m₀ * β ^ Nat.floor (‖(R : ℂ)‖ / 2) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hgt.le (Nat.le_floor (by simp [R]))) hm₀.le
  have h2R : h''' 0 + 1 ≤ h''' (R : ℂ) := (hN N le_rfl).trans (hpowR.trans (hh'''_growth (R : ℂ)))
  linarith [hconst (R : ℂ), hconst 0]

/-- **Problem 4 (positive case, `meanvalue_c.tex` lines 163–170 and Section 10 lines 906–910)**:
every strictly positive function `f : ℂ → ℝ` satisfying the unit-circle mean value property is
constant on `ℂ`. -/
theorem problem4_pos_unit_circle_mean_value_const {f : ℂ → ℝ}
    (hf : HasUnitCircleMeanValue f) (hpos : ∀ z : ℂ, 0 < f z) : ∀ z w : ℂ, f z = f w := by
  have hdouble_const : ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 4 →
      ∀ z : ℂ, diskAverage (diskAverage f δ) δ z = diskAverage (diskAverage f δ) δ 0 := by
    intro δ hδ0 hδ4; let g := diskAverage (diskAverage f δ) δ
    have hg_pos : ∀ z : ℂ, 0 < g z := fun z ↦ diskAverage_pos
      (continuous_diskAverage hf.continuous hδ0) hδ0 (diskAverage_pos hf.continuous hδ0 hpos) z
    let h : ℂ → ℝ := fun z ↦ g z / g 0
    have hh_mem : h ∈ normalizedDoubleSmoothedClosure δ := by
      refine subset_closure ⟨⟨fun w ↦ (g 0)⁻¹ * f (w + 0), (hf.comp_add_right 0).smul _,
        fun w ↦ mul_pos (inv_pos.mpr (hg_pos 0)) (hpos _), ?_⟩,
        by simp [h, div_self (hg_pos 0).ne']⟩
      ext z; dsimp only [h, g]
      rw [doubleDiskAverage_const_mul_comp_add_right, add_zero, div_eq_inv_mul, mul_comm]
    have hunit : ∀ z θ : ℂ, ‖θ‖ = 1 → g (z + θ) = g z := fun z θ hθ ↦ by
      have h1 := mem_normalizedDoubleSmoothedClosure_shift_unit_le hδ0 hδ4 hh_mem z θ hθ
      have h2 := mem_normalizedDoubleSmoothedClosure_shift_unit_le hδ0 hδ4 hh_mem (z + θ) (-θ)
        (by simpa [norm_neg] using hθ)
      rw [extremalUnitGrowth_eq_one hδ0 hδ4, one_mul] at h1 h2; rw [add_neg_cancel_right] at h2
      dsimp [h] at h1 h2; rw [div_le_div_iff_of_pos_right (hg_pos 0)] at h1 h2
      exact le_antisymm h1 h2
    have hball2 : ∀ z w : ℂ, ‖w‖ ≤ 2 → g (z + w) = g z := fun z w hw ↦ by
      obtain ⟨u₁, u₂, hu₁, hu₂, rfl⟩ := exists_unit_vectors_add_eq_of_norm_le_two hw
      rw [← add_assoc, hunit _ _ hu₂, hunit _ _ hu₁]
    intro z; have hrad := radial_induction_step_two_const (P := fun w ↦ g (0 + w) = g 0)
      (by rw [zero_add]) (fun w₁ w₂ ih hw₂ ↦ by rw [← add_assoc, hball2 _ _ hw₂, ih]) z
    rwa [zero_add] at hrad
  have htendsto : ∀ z : ℂ, Filter.Tendsto (fun δ ↦ diskAverage (diskAverage f δ) δ z)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (f z)) := fun z ↦ by
    rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    obtain ⟨η, hη, hcont⟩ := Metric.continuousAt_iff.mp (hf.continuous.continuousAt (x := z))
      (ε / 2) (half_pos hε)
    refine ⟨η / 2, half_pos hη, fun {δ} hδ_pos hδ_dist ↦ ?_⟩
    have hδ0 : 0 < δ := hδ_pos
    have hδ_lt : δ < η / 2 := by simpa [Real.dist_eq, abs_of_pos hδ0] using hδ_dist
    rw [Real.dist_eq]
    refine lt_of_le_of_lt (abs_diskAverage_sub_le_of_ball
      (continuous_diskAverage hf.continuous hδ0) hδ0 fun w hw ↦ ?_) (half_lt_self hε)
    refine abs_diskAverage_sub_le_of_ball hf.continuous hδ0 fun u hu ↦ ?_
    rw [Metric.mem_ball, dist_eq_norm] at hw hu
    have htri : dist u z < η := by
      rw [dist_eq_norm]
      linarith [show ‖u - z‖ ≤ ‖u - w‖ + ‖w - z‖ by
        simpa [sub_add_sub_cancel] using norm_add_le (u - w) (w - z)]
    exact le_of_lt (by simpa [Real.dist_eq] using hcont htri)
  have heq_zero : ∀ z : ℂ, f z = f 0 := fun z ↦ by
    have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot (le_refl 0)
    have hev : (fun δ ↦ diskAverage (diskAverage f δ) δ z) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        (fun δ ↦ diskAverage (diskAverage f δ) δ 0) := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with δ hδ
      exact hdouble_const hδ.1 hδ.2.le z
    exact tendsto_nhds_unique ((htendsto z).congr' hev) (htendsto 0)
  intro z w; rw [heq_zero z, heq_zero w]

/-- **Problem 4 (`meanvalue_c.tex` lines 163–170)**: every nonnegative function `f : ℂ → ℝ`
satisfying the unit-circle mean value property is constant on `ℂ`. -/
theorem problem4_nonneg_unit_circle_mean_value_const {f : ℂ → ℝ}
    (hf : HasUnitCircleMeanValue f) (hnonneg : ∀ z : ℂ, 0 ≤ f z) : ∀ z w : ℂ, f z = f w := by
  have h := problem4_pos_unit_circle_mean_value_const (hf.add (hasUnitCircleMeanValue_const 1))
    (fun z ↦ by linarith [hnonneg z])
  intro z w; have hzw := h z w; linarith

/-- **Problem 3 (`meanvalue_c.tex` lines 157–162)**: every bounded function `f : ℂ → ℝ`
satisfying the unit-circle mean value property is constant on `ℂ`. -/
theorem problem3_bounded_unit_circle_mean_value_const {f : ℂ → ℝ}
    (hf : HasUnitCircleMeanValue f) {M : ℝ} (hbound : ∀ z : ℂ, |f z| ≤ M) :
    ∀ z w : ℂ, f z = f w := by
  have h := problem4_pos_unit_circle_mean_value_const
    ((hf.add (hasUnitCircleMeanValue_const M)).add (hasUnitCircleMeanValue_const 1))
    (fun z ↦ by linarith [(abs_le.mp (hbound z)).1])
  intro z w; have hzw := h z w; linarith

end Papers.arxiv_2502_17471
