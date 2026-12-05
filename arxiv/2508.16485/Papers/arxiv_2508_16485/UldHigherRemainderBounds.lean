module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximilian Scott, Dáire O'Kane, Andraž
   Jelinčič, James Foster, "Underdamped Langevin MCMC with third order convergence",
   arXiv:2508.16485 (v1), https://arxiv.org/abs/2508.16485. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_16485.UldRemainderBounds

/-!
# Higher-Order ULD Remainder Bounds and `SolvesULD` Specializations

This module formalizes the second- and third-order strong `L_2` and weak expectation bounds
for the stationary underdamped Langevin diffusion (`thm:ULD_remainder_bounds`,
`eq:ULD_remainder_strong_bounds_2`–`3` and `eq:ULD_remainder_weak_bounds_2`–`3`), together
with `SolvesULD` specializations for all three orders (`1`–`3`), under standard Lean axioms.

## Source correspondence

* `thm:ULD_remainder_bounds`, `eq:ULD_remainder_strong_bounds_1`–`3`, and
  `eq:ULD_remainder_weak_bounds_1`–`3` in Appendix C (lines 1439–1520) of `arXiv:2508.16485v1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_16485

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators Topology

/-! ### Higher-Order Iterated Integral Helpers -/

section HigherOrderHelpers

private lemma cont_Icc_fst {E : Type*} [TopologicalSpace E] {a b : ℝ} {g : ℝ → E}
    (hg : ContinuousOn g (Icc a b)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ g p.1) (Icc a b ×ˢ Icc a b) :=
  hg.comp continuousOn_fst fun _ h ↦ h.1

private lemma cont_Icc_snd {E : Type*} [TopologicalSpace E] {a b : ℝ} {g : ℝ → E}
    (hg : ContinuousOn g (Icc a b)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ g p.2) (Icc a b ×ˢ Icc a b) :=
  hg.comp continuousOn_snd fun _ h ↦ h.2

private lemma cont_Icc_p11 {E : Type*} [TopologicalSpace E] {a b : ℝ} {g : ℝ → E}
    (hg : ContinuousOn g (Icc a b)) :
    ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ g p.1.1) ((Icc a b ×ˢ Icc a b) ×ˢ Icc a b) :=
  hg.comp (continuous_fst.comp continuous_fst).continuousOn fun _ h ↦ h.1.1

private lemma cont_Icc_p2 {E : Type*} [TopologicalSpace E] {a b : ℝ} {g : ℝ → E}
    (hg : ContinuousOn g (Icc a b)) :
    ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ g p.2) ((Icc a b ×ˢ Icc a b) ×ˢ Icc a b) :=
  hg.comp continuousOn_snd fun _ h ↦ h.2

private lemma sqrt_three_fourth_mul_self :
    (3 : ℝ) ^ (1 / 4 : ℝ) * (3 : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt 3 := by
  rw [← Real.rpow_add (by norm_num), Real.sqrt_eq_rpow]
  norm_num

private lemma fifteen_sixth_cube :
    ((15 : ℝ) ^ (1 / 6 : ℝ)) ^ 3 = Real.sqrt 15 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Real.sqrt_eq_rpow]
  norm_num

private lemma iterated4_self_third_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {M₂ M₃ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha3 : HasPotentialA3 M₂ f) (ha4 : HasPotentialA4 M₃ f)
    {t₀ t₁ : ℝ} (hlt : t₀ ≤ t₁) {x v : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hx_c : ∀ ω, ContinuousOn (fun r ↦ x r ω) (Icc t₀ t₁))
    (hv_c : ∀ ω, ContinuousOn (fun r ↦ v r ω) (Icc t₀ t₁))
    (hx_m : ∀ r ∈ Icc t₀ t₁, Measurable (x r))
    (hv_m : ∀ r ∈ Icc t₀ t₁, Measurable (v r))
    (hv_mem4 : ∀ r ∈ Icc t₀ t₁, MemLp (v r) 4 P)
    (B : ℝ) (hbd : ∀ r₃ r₄, r₃ ∈ Icc t₀ t₁ → r₄ ∈ Icc t₀ t₁ →
      M₂ * lpNorm (v r₄) 4 P * lpNorm (v r₃) 4 P ≤ B) :
    MemLp (fun ω ↦ ∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, ∫ r₄ in t₀..r₃,
        thirdDeriv f (x r₄ ω) (v r₄ ω) (v r₃ ω)) 2 P ∧
      lpNorm (fun ω ↦ ∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, ∫ r₄ in t₀..r₃,
          thirdDeriv f (x r₄ ω) (v r₄ ω) (v r₃ ω)) 2 P ≤
        (1 / 24 : ℝ) * (t₁ - t₀) ^ 4 * B := by
  let Y : ℝ → Ω → EuclideanSpace ℝ (Fin d) := fun r₃ ω ↦
    ∫ r₄ in t₀..r₃, thirdDeriv f (x r₄ ω) (v r₄ ω) (v r₃ ω)
  have hY_c : ∀ ω, ContinuousOn (fun r₃ ↦ Y r₃ ω) (Icc t₀ t₁) := fun ω ↦
    continuousOn_parametric_intervalIntegral_Icc hlt
      (((ha4.continuous_thirdDeriv.comp_continuousOn (cont_Icc_snd (hx_c ω))).clm_apply
        (cont_Icc_snd (hv_c ω))).clm_apply (cont_Icc_fst (hv_c ω)))
  have hY_m : ∀ r₃ ∈ Icc t₀ t₁, Measurable (Y r₃) := fun r₃ hr₃ ↦
    measurable_intervalIntegral_of_continuousOn_of_measurable hr₃.1
      (fun ω ↦ ((ha4.continuous_thirdDeriv.comp_continuousOn
        ((hx_c ω).mono (Icc_subset_Icc_right hr₃.2))).clm_apply
        ((hv_c ω).mono (Icc_subset_Icc_right hr₃.2))).clm_apply continuousOn_const)
      fun r₄ hr₄ ↦ meas_thirdDeriv_apply ha4.continuous_thirdDeriv
        (hx_m r₄ (Icc_subset_Icc_right hr₃.2 hr₄))
        (hv_m r₄ (Icc_subset_Icc_right hr₃.2 hr₄)) (hv_m r₃ hr₃)
  have hY_step : ∀ r₃ ∈ Icc t₀ t₁, MemLp (Y r₃) 2 P ∧ lpNorm (Y r₃) 2 P ≤ B * (r₃ - t₀) := by
    intro r₃ hr₃
    have hsub : Icc t₀ r₃ ⊆ Icc t₀ t₁ := Icc_subset_Icc_right hr₃.2
    have h4_m : ∀ r₄ ∈ Icc t₀ r₃,
        Measurable (fun ω ↦ thirdDeriv f (x r₄ ω) (v r₄ ω) (v r₃ ω)) := fun r₄ hr₄ ↦
      meas_thirdDeriv_apply ha4.continuous_thirdDeriv
        (hx_m r₄ (hsub hr₄)) (hv_m r₄ (hsub hr₄)) (hv_m r₃ hr₃)
    have h4_p := fun r₄ hr₄ ↦ memLp_lpNorm_thirdDeriv_two ha3 (h4_m r₄ hr₄).aestronglyMeasurable
      (hv_mem4 r₄ (hsub hr₄)) (hv_mem4 r₃ hr₃)
    have hp := primitive_pow_bound hr₃.1 one_le_two ENNReal.ofNat_ne_top
      (fun ω ↦ ((ha4.continuous_thirdDeriv.comp_continuousOn
        ((hx_c ω).mono hsub)).clm_apply ((hv_c ω).mono hsub)).clm_apply continuousOn_const)
      h4_m (fun r₄ hr₄ ↦ (h4_p r₄ hr₄).1) 0 B fun r₄ hr₄ ↦ by
        rw [pow_zero, mul_one]
        exact (h4_p r₄ hr₄).2.trans (hbd r₃ r₄ hr₃ (hsub hr₄))
    have hrm := right_mem_Icc.mpr hr₃.1
    exact ⟨hp.2.2.1 r₃ hrm, (hp.2.2.2 r₃ hrm).trans_eq (by ring)⟩
  exact iterated3_linear_bound hlt one_le_two ENNReal.ofNat_ne_top hY_c hY_m
    (fun r₃ hr₃ ↦ (hY_step r₃ hr₃).1) B (fun r₃ hr₃ ↦ (hY_step r₃ hr₃).2)

private lemma iterated4_mixed_r2_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {M₂ M₃ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha3 : HasPotentialA3 M₂ f) (ha4 : HasPotentialA4 M₃ f)
    {t₀ t₁ : ℝ} (hlt : t₀ ≤ t₁) {x₀ : Ω → EuclideanSpace ℝ (Fin d)} (hx₀ : Measurable x₀)
    {a b : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (ha_c : ∀ ω, ContinuousOn (fun r ↦ a r ω) (Icc t₀ t₁))
    (hb_c : ∀ ω, ContinuousOn (fun r ↦ b r ω) (Icc t₀ t₁))
    (ha_m : ∀ r ∈ Icc t₀ t₁, Measurable (a r))
    (hb_m : ∀ r ∈ Icc t₀ t₁, Measurable (b r))
    (ha_mem4 : ∀ r ∈ Icc t₀ t₁, MemLp (a r) 4 P)
    (hb_mem4 : ∀ r ∈ Icc t₀ t₁, MemLp (b r) 4 P)
    (B : ℝ) (hbd : ∀ r₂ r₄, r₂ ∈ Icc t₀ t₁ → r₄ ∈ Icc t₀ t₁ →
      M₂ * lpNorm (a r₄) 4 P * lpNorm (b r₂) 4 P ≤ B) :
    MemLp (fun ω ↦ ∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, ∫ r₄ in t₀..r₃,
        thirdDeriv f (x₀ ω) (a r₄ ω) (b r₂ ω)) 2 P ∧
      lpNorm (fun ω ↦ ∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, ∫ r₄ in t₀..r₃,
          thirdDeriv f (x₀ ω) (a r₄ ω) (b r₂ ω)) 2 P ≤
        (1 / 24 : ℝ) * (t₁ - t₀) ^ 4 * B := by
  let Z : ℝ → Ω → EuclideanSpace ℝ (Fin d) := fun r₂ ω ↦
    ∫ r₃ in t₀..r₂, ∫ r₄ in t₀..r₃, thirdDeriv f (x₀ ω) (a r₄ ω) (b r₂ ω)
  have hZ_c : ∀ ω, ContinuousOn (fun r₂ ↦ Z r₂ ω) (Icc t₀ t₁) := fun ω ↦ by
    have hF3 : ContinuousOn (fun p : ℝ × ℝ ↦
        ∫ r₄ in t₀..p.2, thirdDeriv f (x₀ ω) (a r₄ ω) (b p.1 ω)) (Icc t₀ t₁ ×ˢ Icc t₀ t₁) :=
      continuousOn_parametric_intervalIntegral hlt
        (continuousOn_snd : ContinuousOn (fun p : ℝ × ℝ ↦ p.2) (Icc t₀ t₁ ×ˢ Icc t₀ t₁))
        (fun _ h ↦ h.2)
        (((continuousOn_const (c := thirdDeriv f (x₀ ω))).clm_apply
          (cont_Icc_p2 (ha_c ω))).clm_apply (cont_Icc_p11 (hb_c ω)))
    exact continuousOn_parametric_intervalIntegral_Icc hlt hF3
  have hZ_m : ∀ r₂ ∈ Icc t₀ t₁, Measurable (Z r₂) := fun r₂ hr₂ ↦ by
    have hsub : Icc t₀ r₂ ⊆ Icc t₀ t₁ := Icc_subset_Icc_right hr₂.2
    exact measurable_iteratedIntegral2_of_continuousOn_of_measurable hr₂.1
      (fun ω ↦ ((continuousOn_const (c := thirdDeriv f (x₀ ω))).clm_apply
        (cont_Icc_snd ((ha_c ω).mono hsub))).clm_apply (continuousOn_const (c := b r₂ ω)))
      fun _ _ r₄ hr₄ ↦ meas_thirdDeriv_apply ha4.continuous_thirdDeriv hx₀
        (ha_m r₄ (hsub hr₄)) (hb_m r₂ hr₂)
  have hZ_step : ∀ r₂ ∈ Icc t₀ t₁,
      MemLp (Z r₂) 2 P ∧ lpNorm (Z r₂) 2 P ≤ (1 / 2 : ℝ) * (r₂ - t₀) ^ 2 * B := fun r₂ hr₂ ↦ by
    have hsub : Icc t₀ r₂ ⊆ Icc t₀ t₁ := Icc_subset_Icc_right hr₂.2
    have h4_m : ∀ r₄ ∈ Icc t₀ r₂,
        Measurable (fun ω ↦ thirdDeriv f (x₀ ω) (a r₄ ω) (b r₂ ω)) := fun r₄ hr₄ ↦
      meas_thirdDeriv_apply ha4.continuous_thirdDeriv hx₀ (ha_m r₄ (hsub hr₄)) (hb_m r₂ hr₂)
    have h4_p := fun r₄ hr₄ ↦ memLp_lpNorm_thirdDeriv_two ha3 (h4_m r₄ hr₄).aestronglyMeasurable
      (ha_mem4 r₄ (hsub hr₄)) (hb_mem4 r₂ hr₂)
    exact iterated2_const_bound hr₂.1 one_le_two ENNReal.ofNat_ne_top
      (fun ω ↦ ((continuousOn_const (c := thirdDeriv f (x₀ ω))).clm_apply
        ((ha_c ω).mono hsub)).clm_apply (continuousOn_const (c := b r₂ ω)))
      h4_m (fun r₄ hr₄ ↦ (h4_p r₄ hr₄).1) B
      fun r₄ hr₄ ↦ (h4_p r₄ hr₄).2.trans (hbd r₂ r₄ hr₂ (hsub hr₄))
  have h2 := primitive_pow_bound hlt one_le_two ENNReal.ofNat_ne_top hZ_c hZ_m
    (fun r₂ hr₂ ↦ (hZ_step r₂ hr₂).1) 2 (B / 2)
    fun r₂ hr₂ ↦ (hZ_step r₂ hr₂).2.trans_eq (by ring)
  have h1 := primitive_pow_bound hlt one_le_two ENNReal.ofNat_ne_top h2.1 h2.2.1 h2.2.2.1
    3 (B / 6) fun r₁ hr₁ ↦ (h2.2.2.2 r₁ hr₁).trans_eq (by ring)
  have hrm := right_mem_Icc.mpr hlt
  exact ⟨h1.2.2.1 t₁ hrm, (h1.2.2.2 t₁ hrm).trans_eq (by ring)⟩

private lemma iterated3_smul_r2_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {M₂ M₃ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha3 : HasPotentialA3 M₂ f) (ha4 : HasPotentialA4 M₃ f)
    {t₀ t₁ : ℝ} (hlt : t₀ ≤ t₁) {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hx₀ : Measurable x₀) (hv₀ : Measurable v₀) (hv₀_mem4 : MemLp v₀ 4 P)
    {a : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (ha_c : ∀ ω, ContinuousOn (fun r ↦ a r ω) (Icc t₀ t₁))
    (ha_m : ∀ r ∈ Icc t₀ t₁, Measurable (a r)) (ha_mem4 : ∀ r ∈ Icc t₀ t₁, MemLp (a r) 4 P)
    (B : ℝ) (hbd : ∀ r ∈ Icc t₀ t₁, M₂ * lpNorm (a r) 4 P * lpNorm v₀ 4 P ≤ B) :
    MemLp (fun ω ↦ ∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂,
        thirdDeriv f (x₀ ω) (a r₃ ω) ((r₂ - t₀) • v₀ ω)) 2 P ∧
      lpNorm (fun ω ↦ ∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂,
          thirdDeriv f (x₀ ω) (a r₃ ω) ((r₂ - t₀) • v₀ ω)) 2 P ≤
        (2 / 24 : ℝ) * (t₁ - t₀) ^ 4 * B := by
  let Z : ℝ → Ω → EuclideanSpace ℝ (Fin d) := fun r₂ ω ↦
    ∫ r₃ in t₀..r₂, thirdDeriv f (x₀ ω) (a r₃ ω) ((r₂ - t₀) • v₀ ω)
  have hZ_c : ∀ ω, ContinuousOn (fun r₂ ↦ Z r₂ ω) (Icc t₀ t₁) := fun ω ↦
    continuousOn_parametric_intervalIntegral_Icc hlt
      (((continuousOn_const (c := thirdDeriv f (x₀ ω))).clm_apply
        (cont_Icc_snd (ha_c ω))).clm_apply
        ((continuousOn_fst.sub continuousOn_const).smul continuousOn_const))
  have hZ_m : ∀ r₂ ∈ Icc t₀ t₁, Measurable (Z r₂) := fun r₂ hr₂ ↦
    measurable_intervalIntegral_of_continuousOn_of_measurable hr₂.1
      (fun ω ↦ (continuousOn_const.clm_apply ((ha_c ω).mono (Icc_subset_Icc_right hr₂.2))).clm_apply
        continuousOn_const)
      fun r₃ hr₃ ↦ meas_thirdDeriv_apply ha4.continuous_thirdDeriv hx₀
        (ha_m r₃ (Icc_subset_Icc_right hr₂.2 hr₃)) (hv₀.const_smul (r₂ - t₀))
  have hZ_step : ∀ r₂ ∈ Icc t₀ t₁, MemLp (Z r₂) 2 P ∧ lpNorm (Z r₂) 2 P ≤ B * (r₂ - t₀) ^ 2 := by
    intro r₂ hr₂
    have hsub : Icc t₀ r₂ ⊆ Icc t₀ t₁ := Icc_subset_Icc_right hr₂.2
    have h3_m : ∀ r₃ ∈ Icc t₀ r₂,
        Measurable (fun ω ↦ thirdDeriv f (x₀ ω) (a r₃ ω) ((r₂ - t₀) • v₀ ω)) := fun r₃ hr₃ ↦
      meas_thirdDeriv_apply ha4.continuous_thirdDeriv hx₀
        (ha_m r₃ (hsub hr₃)) (hv₀.const_smul (r₂ - t₀))
    have hsm_mem := lpNorm_memLp_smul (r₂ - t₀) hv₀_mem4 (le_refl (lpNorm v₀ 4 P))
    rw [abs_of_nonneg (sub_nonneg.mpr hr₂.1)] at hsm_mem
    have h3_p := fun r₃ hr₃ ↦ memLp_lpNorm_thirdDeriv_two ha3 (h3_m r₃ hr₃).aestronglyMeasurable
      (ha_mem4 r₃ (hsub hr₃)) hsm_mem.1
    have hp := primitive_pow_bound hr₂.1 one_le_two ENNReal.ofNat_ne_top
      (fun ω ↦ (continuousOn_const.clm_apply ((ha_c ω).mono hsub)).clm_apply continuousOn_const)
      h3_m (fun r₃ hr₃ ↦ (h3_p r₃ hr₃).1) 0 ((r₂ - t₀) * B) fun r₃ hr₃ ↦ by
        simp only [pow_zero, mul_one]
        calc lpNorm (fun ω ↦ thirdDeriv f (x₀ ω) (a r₃ ω) ((r₂ - t₀) • v₀ ω)) 2 P
            ≤ M₂ * lpNorm (a r₃) 4 P * lpNorm (fun ω ↦ (r₂ - t₀) • v₀ ω) 4 P :=
              (h3_p r₃ hr₃).2
          _ ≤ M₂ * lpNorm (a r₃) 4 P * ((r₂ - t₀) * lpNorm v₀ 4 P) :=
              mul_le_mul_of_nonneg_left hsm_mem.2 (mul_nonneg ha3.nonneg lpNorm_nonneg)
          _ = (r₂ - t₀) * (M₂ * lpNorm (a r₃) 4 P * lpNorm v₀ 4 P) := by ring
          _ ≤ (r₂ - t₀) * B :=
              mul_le_mul_of_nonneg_left (hbd r₃ (hsub hr₃)) (sub_nonneg.mpr hr₂.1)
    have hrm := right_mem_Icc.mpr hr₂.1
    exact ⟨hp.2.2.1 r₂ hrm, (hp.2.2.2 r₂ hrm).trans_eq (by ring)⟩
  have h2 := primitive_pow_bound hlt one_le_two ENNReal.ofNat_ne_top hZ_c hZ_m
    (fun r₂ hr₂ ↦ (hZ_step r₂ hr₂).1) 2 B fun r₂ hr₂ ↦ (hZ_step r₂ hr₂).2.trans_eq (by ring)
  have h1 := primitive_pow_bound hlt one_le_two ENNReal.ofNat_ne_top h2.1 h2.2.1 h2.2.2.1
    3 (B / 3) fun r₁ hr₁ ↦ (h2.2.2.2 r₁ hr₁).trans_eq (by ring)
  have hrm := right_mem_Icc.mpr hlt
  exact ⟨h1.2.2.1 t₁ hrm, (h1.2.2.2 t₁ hrm).trans_eq (by ring)⟩

private lemma iterated3_mixed_linear_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {M₃ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha4 : HasPotentialA4 M₃ f) {t₀ t₁ : ℝ} (hlt : t₀ ≤ t₁)
    {x v : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hx_c : ∀ ω, ContinuousOn (fun r ↦ x r ω) (Icc t₀ t₁))
    (hv_c : ∀ ω, ContinuousOn (fun r ↦ v r ω) (Icc t₀ t₁))
    (hx_m : ∀ r ∈ Icc t₀ t₁, Measurable (x r))
    (hv_m : ∀ r ∈ Icc t₀ t₁, Measurable (v r))
    (hx_sub_mem6 : ∀ r ∈ Icc t₀ t₁, MemLp (fun ω ↦ x r ω - x t₀ ω) 6 P)
    (hv_mem6 : ∀ r ∈ Icc t₀ t₁, MemLp (v r) 6 P)
    (B : ℝ) (hbd : ∀ r₂ r₃, r₂ ∈ Icc t₀ t₁ → r₃ ∈ Icc t₀ t₁ →
      M₃ * lpNorm (fun ω ↦ x r₃ ω - x t₀ ω) 6 P * lpNorm (v r₃) 6 P * lpNorm (v r₂) 6 P ≤
        B * (r₃ - t₀)) :
    MemLp (fun ω ↦ ∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂,
        (thirdDeriv f (x r₃ ω) (v r₃ ω) (v r₂ ω) -
          thirdDeriv f (x t₀ ω) (v r₃ ω) (v r₂ ω))) 2 P ∧
      lpNorm (fun ω ↦ ∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂,
          (thirdDeriv f (x r₃ ω) (v r₃ ω) (v r₂ ω) -
            thirdDeriv f (x t₀ ω) (v r₃ ω) (v r₂ ω))) 2 P ≤
        (1 / 24 : ℝ) * (t₁ - t₀) ^ 4 * B := by
  let Z : ℝ → Ω → EuclideanSpace ℝ (Fin d) := fun r₂ ω ↦
    ∫ r₃ in t₀..r₂,
      (thirdDeriv f (x r₃ ω) (v r₃ ω) (v r₂ ω) - thirdDeriv f (x t₀ ω) (v r₃ ω) (v r₂ ω))
  have hZ_c : ∀ ω, ContinuousOn (fun r₂ ↦ Z r₂ ω) (Icc t₀ t₁) := fun ω ↦
    continuousOn_parametric_intervalIntegral_Icc hlt
      ((((ha4.continuous_thirdDeriv.comp_continuousOn (cont_Icc_snd (hx_c ω))).clm_apply
        (cont_Icc_snd (hv_c ω))).clm_apply (cont_Icc_fst (hv_c ω))).sub
        (((continuousOn_const (c := thirdDeriv f (x t₀ ω))).clm_apply
          (cont_Icc_snd (hv_c ω))).clm_apply (cont_Icc_fst (hv_c ω))))
  have hZ_m : ∀ r₂ ∈ Icc t₀ t₁, Measurable (Z r₂) := fun r₂ hr₂ ↦
    measurable_intervalIntegral_of_continuousOn_of_measurable hr₂.1
      (fun ω ↦ (((ha4.continuous_thirdDeriv.comp_continuousOn
        ((hx_c ω).mono (Icc_subset_Icc_right hr₂.2))).clm_apply
        ((hv_c ω).mono (Icc_subset_Icc_right hr₂.2))).clm_apply continuousOn_const).sub
        ((continuousOn_const.clm_apply
          ((hv_c ω).mono (Icc_subset_Icc_right hr₂.2))).clm_apply continuousOn_const))
      fun r₃ hr₃ ↦
        (meas_thirdDeriv_apply ha4.continuous_thirdDeriv
          (hx_m r₃ (Icc_subset_Icc_right hr₂.2 hr₃))
          (hv_m r₃ (Icc_subset_Icc_right hr₂.2 hr₃)) (hv_m r₂ hr₂)).sub
        (meas_thirdDeriv_apply ha4.continuous_thirdDeriv
          (hx_m t₀ (left_mem_Icc.mpr hlt))
          (hv_m r₃ (Icc_subset_Icc_right hr₂.2 hr₃)) (hv_m r₂ hr₂))
  have hZ_step : ∀ r₂ ∈ Icc t₀ t₁,
      MemLp (Z r₂) 2 P ∧ lpNorm (Z r₂) 2 P ≤ (1 / 2 : ℝ) * B * (r₂ - t₀) ^ 2 := fun r₂ hr₂ ↦ by
    have hsub : Icc t₀ r₂ ⊆ Icc t₀ t₁ := Icc_subset_Icc_right hr₂.2
    have h3_m : ∀ r₃ ∈ Icc t₀ r₂, Measurable (fun ω ↦
        thirdDeriv f (x r₃ ω) (v r₃ ω) (v r₂ ω) - thirdDeriv f (x t₀ ω) (v r₃ ω) (v r₂ ω)) :=
      fun r₃ hr₃ ↦
        (meas_thirdDeriv_apply ha4.continuous_thirdDeriv (hx_m r₃ (hsub hr₃))
          (hv_m r₃ (hsub hr₃)) (hv_m r₂ hr₂)).sub
        (meas_thirdDeriv_apply ha4.continuous_thirdDeriv (hx_m t₀ (left_mem_Icc.mpr hlt))
          (hv_m r₃ (hsub hr₃)) (hv_m r₂ hr₂))
    have h3_p : ∀ r₃ ∈ Icc t₀ r₂,
        MemLp (fun ω ↦ thirdDeriv f (x r₃ ω) (v r₃ ω) (v r₂ ω) -
            thirdDeriv f (x t₀ ω) (v r₃ ω) (v r₂ ω)) 2 P ∧
          lpNorm (fun ω ↦ thirdDeriv f (x r₃ ω) (v r₃ ω) (v r₂ ω) -
              thirdDeriv f (x t₀ ω) (v r₃ ω) (v r₂ ω)) 2 P ≤
            M₃ * lpNorm (fun ω ↦ x r₃ ω - x t₀ ω) 6 P * lpNorm (v r₃) 6 P *
              lpNorm (v r₂) 6 P := fun r₃ hr₃ ↦ by
      have hx6 : MemLp (fun ω ↦ x r₃ ω - x t₀ ω) (3 * (2 : ℝ≥0∞)) P := by
        norm_num; exact hx_sub_mem6 r₃ (hsub hr₃)
      have hv3_6 : MemLp (v r₃) (3 * (2 : ℝ≥0∞)) P := by
        norm_num; exact hv_mem6 r₃ (hsub hr₃)
      have hv2_6 : MemLp (v r₂) (3 * (2 : ℝ≥0∞)) P := by norm_num; exact hv_mem6 r₂ hr₂
      have h := lpNorm_le_mul_lpNorm_three_mul (by norm_num) ENNReal.ofNat_ne_top ha4.nonneg
        (h3_m r₃ hr₃).aestronglyMeasurable hx6 hv3_6 hv2_6
        fun ω ↦ ha4.lipschitz (x r₃ ω) (x t₀ ω) (v r₃ ω) (v r₂ ω)
      simpa only [show (3 : ℝ≥0∞) * 2 = 6 by norm_num] using h
    have hp := primitive_pow_bound hr₂.1 one_le_two ENNReal.ofNat_ne_top
      (fun ω ↦ (((ha4.continuous_thirdDeriv.comp_continuousOn
        ((hx_c ω).mono hsub)).clm_apply ((hv_c ω).mono hsub)).clm_apply
          continuousOn_const).sub
        ((continuousOn_const.clm_apply ((hv_c ω).mono hsub)).clm_apply continuousOn_const))
      h3_m (fun r₃ hr₃ ↦ (h3_p r₃ hr₃).1) 1 B fun r₃ hr₃ ↦ by
        rw [pow_one]
        exact (h3_p r₃ hr₃).2.trans (hbd r₂ r₃ hr₂ (hsub hr₃))
    have hrm := right_mem_Icc.mpr hr₂.1
    exact ⟨hp.2.2.1 r₂ hrm, (hp.2.2.2 r₂ hrm).trans_eq (by ring)⟩
  have h2 := primitive_pow_bound hlt one_le_two ENNReal.ofNat_ne_top hZ_c hZ_m
    (fun r₂ hr₂ ↦ (hZ_step r₂ hr₂).1) 2 (B / 2)
    fun r₂ hr₂ ↦ (hZ_step r₂ hr₂).2.trans_eq (by ring)
  have h1 := primitive_pow_bound hlt one_le_two ENNReal.ofNat_ne_top h2.1 h2.2.1 h2.2.2.1
    3 (B / 6) fun r₁ hr₁ ↦ (h2.2.2.2 r₁ hr₁).trans_eq (by ring)
  have hrm := right_mem_Icc.mpr hlt
  exact ⟨h1.2.2.1 t₁ hrm, (h1.2.2.2 t₁ hrm).trans_eq (by ring)⟩

end HigherOrderHelpers

/-! ### Second- and Third-Order Strong ULD Remainder Bounds -/

section OrderTwoAndThree

/-- Second-order ULD remainder strong `L₂` bounds (`eq:ULD_remainder_strong_bounds_2`). -/
theorem uld_remainder_strong_bounds_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ M₂ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f) (ha3 : HasPotentialA3 M₂ f)
    {γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P)
    (hind : IndepFun (fun ω ↦ (x₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P)
    {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (hlt : t₀ ≤ t₁) :
    (MemLp (fun ω ↦ uldRemX2 f γ u t₀ t₁ (fun r ↦ uldPos f γ u W x₀ v₀ r ω)
        (fun r ↦ uldVel f γ u W x₀ v₀ r ω)) 2 P ∧
      lpNorm (fun ω ↦ uldRemX2 f γ u t₀ t₁ (fun r ↦ uldPos f γ u W x₀ v₀ r ω)
          (fun r ↦ uldVel f γ u W x₀ v₀ r ω)) 2 P ≤
        uldRemCX2 γ u M₁ * Real.sqrt d * (t₁ - t₀) ^ 3) ∧
    (MemLp (fun ω ↦ uldRemV2 f γ u t₀ t₁ (fun r ↦ uldPos f γ u W x₀ v₀ r ω)
        (fun r ↦ uldVel f γ u W x₀ v₀ r ω)) 2 P ∧
      lpNorm (fun ω ↦ uldRemV2 f γ u t₀ t₁ (fun r ↦ uldPos f γ u W x₀ v₀ r ω)
          (fun r ↦ uldVel f γ u W x₀ v₀ r ω)) 2 P ≤
        uldRemCV2 γ u M₁ M₂ * d * (t₁ - t₀) ^ 3) := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  obtain ⟨x₀', v₀', hx₀', hv₀', hz₀', hind', hae⟩ :=
    exists_measurable_uld_version (γ := γ) (u := u) hW hz₀ hind
  let x' := uldPos f γ u W x₀' v₀'
  let v' := uldVel f γ u W x₀' v₀'
  have hx_c : ∀ ω, ContinuousOn (fun r ↦ x' r ω) (Icc t₀ t₁) := fun ω ↦
    (continuous_uldPos f γ u hW.continuous_path x₀' v₀' ω).continuousOn
  have hv_c : ∀ ω, ContinuousOn (fun r ↦ v' r ω) (Icc t₀ t₁) := fun ω ↦
    (continuous_uldVel f γ u hW.continuous_path x₀' v₀' ω).continuousOn
  have hx_m : ∀ r ∈ Icc t₀ t₁, Measurable (x' r) := fun r hr ↦
    measurable_uldPos ha2 γ u hW.continuous_path (fun t ↦ hW.measurable_eval t) hx₀' hv₀'
      (ht₀.trans hr.1)
  have hv_m : ∀ r ∈ Icc t₀ t₁, Measurable (v' r) := fun r hr ↦
    measurable_uldVel ha2 γ u hW.continuous_path (fun t ↦ hW.measurable_eval t) hx₀' hv₀'
      (ht₀.trans hr.1)
  have hg_c : ∀ ω, ContinuousOn (fun r ↦ gradient f (x' r ω)) (Icc t₀ t₁) := fun ω ↦
    ha2.continuous_gradient.comp_continuousOn (hx_c ω)
  have hg_m : ∀ r ∈ Icc t₀ t₁, Measurable (fun ω ↦ gradient f (x' r ω)) := fun r hr ↦
    ha2.continuous_gradient.measurable.comp (hx_m r hr)
  have hv_mem : ∀ r ∈ Icc t₀ t₁, MemLp (v' r) 2 P := fun r hr ↦
    (uld_pos_grad_memLp ha1 ha2 hγ.le hu hW hz₀' hind' (ht₀.trans hr.1) (p := 1) le_rfl).1
  have hg_mem : ∀ r ∈ Icc t₀ t₁, MemLp (fun ω ↦ gradient f (x' r ω)) 2 P := fun r hr ↦
    (uld_pos_grad_memLp ha1 ha2 hγ.le hu hW hz₀' hind' (ht₀.trans hr.1) (p := 1) le_rfl).2.2
  have hhv_c : ∀ ω, ContinuousOn (fun r ↦ hessian f (x' r ω) (v' r ω)) (Icc t₀ t₁) := fun ω ↦
    (ha3.continuous_hessian.comp_continuousOn (hx_c ω)).clm_apply (hv_c ω)
  have hhv_m : ∀ r ∈ Icc t₀ t₁, Measurable (fun ω ↦ hessian f (x' r ω) (v' r ω)) := fun r hr ↦
    meas_hessian_apply ha3.continuous_hessian (hx_m r hr) (hv_m r hr)
  have hhv_p : ∀ r ∈ Icc t₀ t₁,
      MemLp (fun ω ↦ hessian f (x' r ω) (v' r ω)) 2 P ∧
        lpNorm (fun ω ↦ hessian f (x' r ω) (v' r ω)) 2 P ≤ M₁ * Real.sqrt (u * d) :=
    fun r hr ↦ by
      have hp := hessian_apply_memLp ha1 ha2 ha3 (hhv_m r hr).aestronglyMeasurable (hv_mem r hr)
      exact ⟨hp.1, hp.2.trans (mul_le_mul_of_nonneg_left
        (global_lp_bounds_v_two ha1 ha2 hγ.le hu hW hz₀' hind' (ht₀.trans hr.1)) ha2.nonneg)⟩
  have hiv3 := iterated3_const_bound hlt one_le_two ENNReal.ofNat_ne_top hv_c hv_m hv_mem
    (Real.sqrt (u * d)) fun r hr ↦
      global_lp_bounds_v_two ha1 ha2 hγ.le hu hW hz₀' hind' (ht₀.trans hr.1)
  have hig3 := iterated3_const_bound hlt one_le_two ENNReal.ofNat_ne_top hg_c hg_m hg_mem
    (Real.sqrt (M₁ * d)) fun r hr ↦
      global_lp_bounds_nabla_f_two ha1 ha2 hγ.le hu hW hz₀' hind' (ht₀.trans hr.1)
  have hihv3 := iterated3_const_bound hlt one_le_two ENNReal.ofNat_ne_top hhv_c hhv_m
    (fun r hr ↦ (hhv_p r hr).1) (M₁ * Real.sqrt (u * d)) fun r hr ↦ (hhv_p r hr).2
  have hae_x2 : (fun ω ↦ uldRemX2 f γ u t₀ t₁ (fun r ↦ x' r ω) (fun r ↦ v' r ω)) =ᵐ[P]
      fun ω ↦ uldRemX2 f γ u t₀ t₁ (fun r ↦ uldPos f γ u W x₀ v₀ r ω)
        (fun r ↦ uldVel f γ u W x₀ v₀ r ω) :=
    hae.mono fun ω hω ↦ by
      simp only [uldRemX2_def]
      have hv_eq : ∀ r, v' r ω = uldVel f γ u W x₀ v₀ r ω := fun r ↦ (hω r).2.symm
      have hx_eq : ∀ r, x' r ω = uldPos f γ u W x₀ v₀ r ω := fun r ↦ (hω r).1.symm
      simp_rw [hv_eq, hx_eq]
  have hae_v2 : (fun ω ↦ uldRemV2 f γ u t₀ t₁ (fun r ↦ x' r ω) (fun r ↦ v' r ω)) =ᵐ[P]
      fun ω ↦ uldRemV2 f γ u t₀ t₁ (fun r ↦ uldPos f γ u W x₀ v₀ r ω)
        (fun r ↦ uldVel f γ u W x₀ v₀ r ω) :=
    hae.mono fun ω hω ↦ by
      simp only [uldRemV2_def]
      have hv_eq : ∀ r, v' r ω = uldVel f γ u W x₀ v₀ r ω := fun r ↦ (hω r).2.symm
      have hx_eq : ∀ r, x' r ω = uldPos f γ u W x₀ v₀ r ω := fun r ↦ (hω r).1.symm
      simp_rw [hv_eq, hx_eq]
  have hrx2 : MemLp (fun ω ↦ uldRemX2 f γ u t₀ t₁ (fun r ↦ x' r ω) (fun r ↦ v' r ω)) 2 P ∧
      lpNorm (fun ω ↦ uldRemX2 f γ u t₀ t₁ (fun r ↦ x' r ω) (fun r ↦ v' r ω)) 2 P ≤
        uldRemCX2 γ u M₁ * Real.sqrt d * (t₁ - t₀) ^ 3 := by
    have t1 := lpNorm_memLp_smul (γ ^ 2) hiv3.1 hiv3.2
    have t2 := lpNorm_memLp_smul (γ * u) hig3.1 hig3.2
    have t3 := lpNorm_memLp_smul u hihv3.1 hihv3.2
    have h12 := lpNorm_memLp_add one_le_two t1.1 t2.1 t1.2 t2.2
    have hcomb := lpNorm_memLp_sub one_le_two h12.1 t3.1 h12.2 t3.2
    simp only [uldRemX2_def]
    refine ⟨hcomb.1, hcomb.2.trans_eq ?_⟩
    rw [abs_of_pos (sq_pos_of_pos hγ), abs_of_pos (mul_pos hγ hu), abs_of_pos hu,
      Real.sqrt_mul hu.le, Real.sqrt_mul ha2.nonneg, uldRemCX2_def]
    ring
  have hrv2 : MemLp (fun ω ↦ uldRemV2 f γ u t₀ t₁ (fun r ↦ x' r ω) (fun r ↦ v' r ω)) 2 P ∧
      lpNorm (fun ω ↦ uldRemV2 f γ u t₀ t₁ (fun r ↦ x' r ω) (fun r ↦ v' r ω)) 2 P ≤
        uldRemCV2 γ u M₁ M₂ * d * (t₁ - t₀) ^ 3 := by
    have hx0 := hx_m t₀ (left_mem_Icc.mpr hlt)
    have hiv3_m : Measurable (fun ω ↦ ∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, v' r₃ ω) :=
      measurable_iteratedIntegral3_of_continuousOn_of_measurable hlt
        (fun ω ↦ (hv_c ω).comp (continuous_snd.comp continuous_snd).continuousOn
          fun _ h ↦ h.2.2)
        fun _ _ _ _ r₃ hr₃ ↦ hv_m r₃ hr₃
    have hig3_m : Measurable (fun ω ↦
        ∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, gradient f (x' r₃ ω)) :=
      measurable_iteratedIntegral3_of_continuousOn_of_measurable hlt
        (fun ω ↦ (hg_c ω).comp (continuous_snd.comp continuous_snd).continuousOn
          fun _ h ↦ h.2.2)
        fun _ _ _ _ r₃ hr₃ ↦ hg_m r₃ hr₃
    have hm1 := meas_hessian_apply ha3.continuous_hessian hx0 hiv3_m
    have hm2 := meas_hessian_apply ha3.continuous_hessian hx0 hig3_m
    have hg1 := gamma_sq_sub_hessian_memLp ha1 ha2 ha3 (γ := γ) hu.le zero_le_one
      (c := 1) hm1.aestronglyMeasurable hiv3.1 hiv3.2
    have hg2 := gamma_sq_sub_hessian_memLp ha1 ha2 ha3 (γ := γ) hu.le zero_le_one
      (c := 1) hm2.aestronglyMeasurable hig3.1 hig3.2
    simp only [one_mul] at hg1 hg2
    have t1 := lpNorm_memLp_neg (lpNorm_memLp_smul γ hg1.1 hg1.2).1
      (lpNorm_memLp_smul γ hg1.1 hg1.2).2
    have t2 := lpNorm_memLp_smul u hg2.1 hg2.2
    have t3 := lpNorm_memLp_smul (γ * u) hihv3.1 hihv3.2
    have hdiff_c : ∀ ω, ContinuousOn (fun r ↦ hessian f (x' r ω) (v' r ω) -
        hessian f (x' t₀ ω) (v' r ω)) (Icc t₀ t₁) := fun ω ↦
      (hhv_c ω).sub ((continuousOn_const.clm_apply (hv_c ω)))
    have hdiff_m : ∀ r ∈ Icc t₀ t₁, Measurable (fun ω ↦
        hessian f (x' r ω) (v' r ω) - hessian f (x' t₀ ω) (v' r ω)) := fun r hr ↦
      (hhv_m r hr).sub (meas_hessian_apply ha3.continuous_hessian hx0 (hv_m r hr))
    have hdiff_p : ∀ r ∈ Icc t₀ t₁,
        MemLp (fun ω ↦ hessian f (x' r ω) (v' r ω) - hessian f (x' t₀ ω) (v' r ω)) 2 P ∧
          lpNorm (fun ω ↦ hessian f (x' r ω) (v' r ω) - hessian f (x' t₀ ω) (v' r ω)) 2 P ≤
            (Real.sqrt 3 * M₂ * u * d) * (r - t₀) := fun r hr ↦ by
      have hx_sub := lpNorm_uldPos_sub_le ha1 ha2 hγ.le hu hW hz₀' hind' ht₀ hr.1
        (p := 2) (by omega)
      have hv4 := global_lp_bounds_v_four ha1 ha2 hγ.le hu hW hz₀' hind' (ht₀.trans hr.1)
      have hv4_mem : MemLp (v' r) 4 P :=
        (uld_pos_grad_memLp ha1 ha2 hγ.le hu hW hz₀' hind' (ht₀.trans hr.1) (p := 2)
          (by omega)).1
      have hx4_mem : MemLp (fun ω ↦ x' r ω - x' t₀ ω) (2 * (2 : ℝ≥0∞)) P := by
        have h := hx_sub.1
        norm_num at h ⊢
        exact h
      have hv4_mem' : MemLp (v' r) (2 * (2 : ℝ≥0∞)) P := by norm_num; exact hv4_mem
      have hpr := lpNorm_le_mul_lpNorm_two_mul ha3.nonneg (hdiff_m r hr).aestronglyMeasurable
        hx4_mem hv4_mem' fun ω ↦ ha3.lipschitz (x' r ω) (x' t₀ ω) (v' r ω)
      have hdf3 : Nat.doubleFactorial (2 * 2 - 1) = 3 := by decide
      have hx4_bd : lpNorm (fun ω ↦ x' r ω - x' t₀ ω) 4 P ≤
          (r - t₀) * (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (u * d) := by
        have h := hx_sub.2
        norm_num [hdf3] at h ⊢
        exact h
      have hpr4 : lpNorm (fun ω ↦ hessian f (x' r ω) (v' r ω) -
            hessian f (x' t₀ ω) (v' r ω)) 2 P ≤
          M₂ * lpNorm (fun ω ↦ x' r ω - x' t₀ ω) 4 P * lpNorm (v' r) 4 P := by
        have h := hpr.2
        rw [show (2 : ℝ≥0∞) * 2 = 4 by norm_num] at h
        exact h
      have hM2 := ha3.nonneg
      have hr0 : 0 ≤ r - t₀ := sub_nonneg.mpr hr.1
      have hle : M₂ * lpNorm (fun ω ↦ x' r ω - x' t₀ ω) 4 P * lpNorm (v' r) 4 P ≤
          M₂ * ((r - t₀) * (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (u * d)) *
            ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (u * d)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hx4_bd hM2) hv4 lpNorm_nonneg
          (mul_nonneg hM2 (by positivity))
      refine ⟨hpr.1, (hpr4.trans hle).trans_eq ?_⟩
      calc M₂ * ((r - t₀) * (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (u * d)) *
            ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (u * d))
          = ((3 : ℝ) ^ (1 / 4 : ℝ) * (3 : ℝ) ^ (1 / 4 : ℝ)) * M₂ *
              (Real.sqrt (u * d) * Real.sqrt (u * d)) * (r - t₀) := by ring
        _ = Real.sqrt 3 * M₂ * (u * d) * (r - t₀) := by
            rw [sqrt_three_fourth_mul_self,
              Real.mul_self_sqrt (mul_nonneg hu.le (Nat.cast_nonneg d))]
        _ = Real.sqrt 3 * M₂ * u * d * (r - t₀) := by ring
    have hd1 := primitive_pow_bound hlt one_le_two ENNReal.ofNat_ne_top hdiff_c hdiff_m
      (fun r hr ↦ (hdiff_p r hr).1) 1 (Real.sqrt 3 * M₂ * u * d)
      fun r hr ↦ by rw [pow_one]; exact (hdiff_p r hr).2
    have hd2 := primitive_pow_bound hlt one_le_two ENNReal.ofNat_ne_top hd1.1 hd1.2.1 hd1.2.2.1
      2 (Real.sqrt 3 * M₂ * u * d / 2) fun r hr ↦ (hd1.2.2.2 r hr).trans_eq (by ring)
    have hrm := right_mem_Icc.mpr hlt
    have t4 := lpNorm_memLp_smul u (hd2.2.2.1 t₁ hrm) (hd2.2.2.2 t₁ hrm)
    have h12 := lpNorm_memLp_sub one_le_two t1.1 t2.1 t1.2 t2.2
    have h123 := lpNorm_memLp_add one_le_two h12.1 t3.1 h12.2 t3.2
    have hcomb := lpNorm_memLp_sub one_le_two h123.1 t4.1 h123.2 t4.2
    simp only [uldRemV2_def]
    refine ⟨hcomb.1, hcomb.2.trans ?_⟩
    rw [abs_of_pos hγ, abs_of_pos hu, abs_of_pos (mul_pos hγ hu),
      Real.sqrt_mul hu.le, Real.sqrt_mul ha2.nonneg, uldRemCV2_def]
    have hsd := sqrt_nat_le_cast d
    have h_le : γ * ((γ ^ 2 + u * M₁) * ((1 / 6 : ℝ) * (t₁ - t₀) ^ 3 *
          (Real.sqrt u * Real.sqrt d))) +
        u * ((γ ^ 2 + u * M₁) * ((1 / 6 : ℝ) * (t₁ - t₀) ^ 3 *
          (Real.sqrt M₁ * Real.sqrt d))) +
        γ * u * ((1 / 6 : ℝ) * (t₁ - t₀) ^ 3 * (M₁ * (Real.sqrt u * Real.sqrt d))) +
        u * (Real.sqrt 3 * M₂ * u * d / 2 / (↑2 + 1) * (t₁ - t₀) ^ (2 + 1)) ≤
      γ * ((γ ^ 2 + u * M₁) * ((1 / 6 : ℝ) * (t₁ - t₀) ^ 3 * (Real.sqrt u * d))) +
        u * ((γ ^ 2 + u * M₁) * ((1 / 6 : ℝ) * (t₁ - t₀) ^ 3 * (Real.sqrt M₁ * d))) +
        γ * u * ((1 / 6 : ℝ) * (t₁ - t₀) ^ 3 * (M₁ * (Real.sqrt u * d))) +
        u * (Real.sqrt 3 * M₂ * u * d / 2 / (↑2 + 1) * (t₁ - t₀) ^ (2 + 1)) := by
      have h0 : 0 ≤ t₁ - t₀ := sub_nonneg.mpr hlt
      have hM1 : 0 ≤ M₁ := ha2.nonneg
      gcongr
    exact h_le.trans_eq (by ring)
  refine ⟨⟨hrx2.1.ae_eq hae_x2, ?_⟩, ⟨hrv2.1.ae_eq hae_v2, ?_⟩⟩
  · simpa [lpNorm, eLpNorm_congr_ae hae_x2] using hrx2.2
  · simpa [lpNorm, eLpNorm_congr_ae hae_v2] using hrv2.2

/-- Third-order ULD remainder strong `L₂` bounds (`eq:ULD_remainder_strong_bounds_3`). -/
theorem uld_remainder_strong_bounds_three {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ M₂ M₃ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    (ha3 : HasPotentialA3 M₂ f) (ha4 : HasPotentialA4 M₃ f)
    {γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P)
    (hind : IndepFun (fun ω ↦ (x₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P)
    {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (hlt : t₀ ≤ t₁) :
    (MemLp (fun ω ↦ uldRemX3 f γ u t₀ t₁ (fun r ↦ uldPos f γ u W x₀ v₀ r ω)
        (fun r ↦ uldVel f γ u W x₀ v₀ r ω)) 2 P ∧
      lpNorm (fun ω ↦ uldRemX3 f γ u t₀ t₁ (fun r ↦ uldPos f γ u W x₀ v₀ r ω)
          (fun r ↦ uldVel f γ u W x₀ v₀ r ω)) 2 P ≤
        uldRemCX3 γ u M₁ M₂ * d * (t₁ - t₀) ^ 4) ∧
    (MemLp (fun ω ↦ uldRemV3 f γ u t₀ t₁ (fun r ↦ uldPos f γ u W x₀ v₀ r ω)
        (fun r ↦ uldVel f γ u W x₀ v₀ r ω)) 2 P ∧
      lpNorm (fun ω ↦ uldRemV3 f γ u t₀ t₁ (fun r ↦ uldPos f γ u W x₀ v₀ r ω)
          (fun r ↦ uldVel f γ u W x₀ v₀ r ω)) 2 P ≤
        uldRemCV3 γ u M₁ M₂ M₃ * (d : ℝ) ^ (1.5 : ℝ) * (t₁ - t₀) ^ 4) := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  obtain ⟨x₀', v₀', hx₀', hv₀', hz₀', hind', hae⟩ :=
    exists_measurable_uld_version (γ := γ) (u := u) hW hz₀ hind
  let x' := uldPos f γ u W x₀' v₀'
  let v' := uldVel f γ u W x₀' v₀'
  have hx_c : ∀ ω, ContinuousOn (fun r ↦ x' r ω) (Icc t₀ t₁) := fun ω ↦
    (continuous_uldPos f γ u hW.continuous_path x₀' v₀' ω).continuousOn
  have hv_c : ∀ ω, ContinuousOn (fun r ↦ v' r ω) (Icc t₀ t₁) := fun ω ↦
    (continuous_uldVel f γ u hW.continuous_path x₀' v₀' ω).continuousOn
  have hx_m : ∀ r ∈ Icc t₀ t₁, Measurable (x' r) := fun r hr ↦
    measurable_uldPos ha2 γ u hW.continuous_path (fun t ↦ hW.measurable_eval t) hx₀' hv₀'
      (ht₀.trans hr.1)
  have hv_m : ∀ r ∈ Icc t₀ t₁, Measurable (v' r) := fun r hr ↦
    measurable_uldVel ha2 γ u hW.continuous_path (fun t ↦ hW.measurable_eval t) hx₀' hv₀'
      (ht₀.trans hr.1)
  have hg_c : ∀ ω, ContinuousOn (fun r ↦ gradient f (x' r ω)) (Icc t₀ t₁) := fun ω ↦
    ha2.continuous_gradient.comp_continuousOn (hx_c ω)
  have hg_m : ∀ r ∈ Icc t₀ t₁, Measurable (fun ω ↦ gradient f (x' r ω)) := fun r hr ↦
    ha2.continuous_gradient.measurable.comp (hx_m r hr)
  have hv_mem2 : ∀ r ∈ Icc t₀ t₁, MemLp (v' r) 2 P := fun r hr ↦
    (uld_pos_grad_memLp ha1 ha2 hγ.le hu hW hz₀' hind' (ht₀.trans hr.1) (p := 1) le_rfl).1
  have hg_mem2 : ∀ r ∈ Icc t₀ t₁, MemLp (fun ω ↦ gradient f (x' r ω)) 2 P := fun r hr ↦
    (uld_pos_grad_memLp ha1 ha2 hγ.le hu hW hz₀' hind' (ht₀.trans hr.1) (p := 1) le_rfl).2.2
  have hv_mem4 : ∀ r ∈ Icc t₀ t₁, MemLp (v' r) 4 P := fun r hr ↦
    (uld_pos_grad_memLp ha1 ha2 hγ.le hu hW hz₀' hind' (ht₀.trans hr.1) (p := 2) (by omega)).1
  have hg_mem4 : ∀ r ∈ Icc t₀ t₁, MemLp (fun ω ↦ gradient f (x' r ω)) 4 P := fun r hr ↦
    (uld_pos_grad_memLp ha1 ha2 hγ.le hu hW hz₀' hind' (ht₀.trans hr.1) (p := 2)
      (by omega)).2.2
  have hv_mem6 : ∀ r ∈ Icc t₀ t₁, MemLp (v' r) 6 P := fun r hr ↦
    (uld_pos_grad_memLp ha1 ha2 hγ.le hu hW hz₀' hind' (ht₀.trans hr.1) (p := 3) (by omega)).1
  have hhv_c : ∀ ω, ContinuousOn (fun r ↦ hessian f (x' r ω) (v' r ω)) (Icc t₀ t₁) := fun ω ↦
    (ha3.continuous_hessian.comp_continuousOn (hx_c ω)).clm_apply (hv_c ω)
  have hhv_m : ∀ r ∈ Icc t₀ t₁, Measurable (fun ω ↦ hessian f (x' r ω) (v' r ω)) := fun r hr ↦
    meas_hessian_apply ha3.continuous_hessian (hx_m r hr) (hv_m r hr)
  have hhv_p : ∀ r ∈ Icc t₀ t₁,
      MemLp (fun ω ↦ hessian f (x' r ω) (v' r ω)) 2 P ∧
        lpNorm (fun ω ↦ hessian f (x' r ω) (v' r ω)) 2 P ≤ M₁ * Real.sqrt (u * d) :=
    fun r hr ↦ by
      have hp := hessian_apply_memLp ha1 ha2 ha3 (hhv_m r hr).aestronglyMeasurable (hv_mem2 r hr)
      exact ⟨hp.1, hp.2.trans (mul_le_mul_of_nonneg_left
        (global_lp_bounds_v_two ha1 ha2 hγ.le hu hW hz₀' hind' (ht₀.trans hr.1)) ha2.nonneg)⟩
  have hiv4 := iterated4_const_bound hlt one_le_two ENNReal.ofNat_ne_top hv_c hv_m hv_mem2
    (Real.sqrt (u * d)) fun r hr ↦
      global_lp_bounds_v_two ha1 ha2 hγ.le hu hW hz₀' hind' (ht₀.trans hr.1)
  have hig4 := iterated4_const_bound hlt one_le_two ENNReal.ofNat_ne_top hg_c hg_m hg_mem2
    (Real.sqrt (M₁ * d)) fun r hr ↦
      global_lp_bounds_nabla_f_two ha1 ha2 hγ.le hu hW hz₀' hind' (ht₀.trans hr.1)
  have hihv4 := iterated4_const_bound hlt one_le_two ENNReal.ofNat_ne_top hhv_c hhv_m
    (fun r hr ↦ (hhv_p r hr).1) (M₁ * Real.sqrt (u * d)) fun r hr ↦ (hhv_p r hr).2
  have hx0 := hx_m t₀ (left_mem_Icc.mpr hlt)
  have hv0 := hv_m t₀ (left_mem_Icc.mpr hlt)
  have hiv4_m : Measurable (fun ω ↦
      ∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, ∫ r₄ in t₀..r₃, v' r₄ ω) :=
    measurable_iteratedIntegral4_of_continuousOn_of_measurable hlt
      (fun ω ↦ (hv_c ω).comp
        (continuous_snd.comp (continuous_snd.comp continuous_snd)).continuousOn fun _ h ↦ h.2.2.2)
      fun _ _ _ _ _ _ r₄ hr₄ ↦ hv_m r₄ hr₄
  have hig4_m : Measurable (fun ω ↦
      ∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, ∫ r₄ in t₀..r₃, gradient f (x' r₄ ω)) :=
    measurable_iteratedIntegral4_of_continuousOn_of_measurable hlt
      (fun ω ↦ (hg_c ω).comp
        (continuous_snd.comp (continuous_snd.comp continuous_snd)).continuousOn fun _ h ↦ h.2.2.2)
      fun _ _ _ _ _ _ r₄ hr₄ ↦ hg_m r₄ hr₄
  have hihv4_m : Measurable (fun ω ↦
      ∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, ∫ r₄ in t₀..r₃,
        hessian f (x' r₄ ω) (v' r₄ ω)) :=
    measurable_iteratedIntegral4_of_continuousOn_of_measurable hlt
      (fun ω ↦ (hhv_c ω).comp
        (continuous_snd.comp (continuous_snd.comp continuous_snd)).continuousOn fun _ h ↦ h.2.2.2)
      fun _ _ _ _ _ _ r₄ hr₄ ↦ hhv_m r₄ hr₄
  have hvv_bd : ∀ r₁ r₂, r₁ ∈ Icc t₀ t₁ → r₂ ∈ Icc t₀ t₁ →
      M₂ * lpNorm (v' r₂) 4 P * lpNorm (v' r₁) 4 P ≤ Real.sqrt 3 * M₂ * u * d :=
    fun r₁ r₂ hr₁ hr₂ ↦ by
      have h1 := global_lp_bounds_v_four ha1 ha2 hγ.le hu hW hz₀' hind' (ht₀.trans hr₁.1)
      have h2 := global_lp_bounds_v_four ha1 ha2 hγ.le hu hW hz₀' hind' (ht₀.trans hr₂.1)
      have hM2 := ha3.nonneg
      have hnn1 : 0 ≤ lpNorm (v' r₁) 4 P := lpNorm_nonneg
      have hle : M₂ * lpNorm (v' r₂) 4 P * lpNorm (v' r₁) 4 P ≤
          M₂ * ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (u * d)) *
            ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (u * d)) := by gcongr
      refine hle.trans_eq ?_
      calc M₂ * ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (u * d)) *
            ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (u * d))
          = ((3 : ℝ) ^ (1 / 4 : ℝ) * (3 : ℝ) ^ (1 / 4 : ℝ)) * M₂ *
              (Real.sqrt (u * d) * Real.sqrt (u * d)) := by ring
        _ = Real.sqrt 3 * M₂ * (u * d) := by
            rw [sqrt_three_fourth_mul_self,
              Real.mul_self_sqrt (mul_nonneg hu.le (Nat.cast_nonneg d))]
        _ = Real.sqrt 3 * M₂ * u * d := by ring
  have hgv_bd : ∀ r₁ r₂, r₁ ∈ Icc t₀ t₁ → r₂ ∈ Icc t₀ t₁ →
      M₂ * lpNorm (fun ω ↦ gradient f (x' r₂ ω)) 4 P * lpNorm (v' r₁) 4 P ≤
        Real.sqrt 3 * M₂ * Real.sqrt u * Real.sqrt M₁ * d :=
    fun r₁ r₂ hr₁ hr₂ ↦ by
      have h1 := global_lp_bounds_v_four ha1 ha2 hγ.le hu hW hz₀' hind' (ht₀.trans hr₁.1)
      have h2 := global_lp_bounds_nabla_f_four ha1 ha2 hγ.le hu hW hz₀' hind' (ht₀.trans hr₂.1)
      have hM2 := ha3.nonneg
      have hnn1 : 0 ≤ lpNorm (v' r₁) 4 P := lpNorm_nonneg
      have hle : M₂ * lpNorm (fun ω ↦ gradient f (x' r₂ ω)) 4 P * lpNorm (v' r₁) 4 P ≤
          M₂ * ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (M₁ * d)) *
            ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (u * d)) := by gcongr
      refine hle.trans_eq ?_
      calc M₂ * ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (M₁ * d)) *
            ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (u * d))
          = ((3 : ℝ) ^ (1 / 4 : ℝ) * (3 : ℝ) ^ (1 / 4 : ℝ)) * M₂ *
              (Real.sqrt M₁ * Real.sqrt d * (Real.sqrt u * Real.sqrt d)) := by
            rw [Real.sqrt_mul ha2.nonneg, Real.sqrt_mul hu.le]; ring
        _ = Real.sqrt 3 * M₂ * Real.sqrt u * Real.sqrt M₁ * (Real.sqrt d * Real.sqrt d) := by
            rw [sqrt_three_fourth_mul_self]; ring
        _ = Real.sqrt 3 * M₂ * Real.sqrt u * Real.sqrt M₁ * d := by
            rw [Real.mul_self_sqrt (Nat.cast_nonneg d)]
  have hself3 := iterated4_self_third_bound ha3 ha4 hlt hx_c hv_c hx_m hv_m hv_mem4
    (Real.sqrt 3 * M₂ * u * d) hvv_bd
  have hae_x3 : (fun ω ↦ uldRemX3 f γ u t₀ t₁ (fun r ↦ x' r ω) (fun r ↦ v' r ω)) =ᵐ[P]
      fun ω ↦ uldRemX3 f γ u t₀ t₁ (fun r ↦ uldPos f γ u W x₀ v₀ r ω)
        (fun r ↦ uldVel f γ u W x₀ v₀ r ω) :=
    hae.mono fun ω hω ↦ by
      simp only [uldRemX3_def]
      have hv_eq : ∀ r, v' r ω = uldVel f γ u W x₀ v₀ r ω := fun r ↦ (hω r).2.symm
      have hx_eq : ∀ r, x' r ω = uldPos f γ u W x₀ v₀ r ω := fun r ↦ (hω r).1.symm
      simp_rw [hv_eq, hx_eq]
  have hae_v3 : (fun ω ↦ uldRemV3 f γ u t₀ t₁ (fun r ↦ x' r ω) (fun r ↦ v' r ω)) =ᵐ[P]
      fun ω ↦ uldRemV3 f γ u t₀ t₁ (fun r ↦ uldPos f γ u W x₀ v₀ r ω)
        (fun r ↦ uldVel f γ u W x₀ v₀ r ω) :=
    hae.mono fun ω hω ↦ by
      simp only [uldRemV3_def]
      have hv_eq : ∀ r, v' r ω = uldVel f γ u W x₀ v₀ r ω := fun r ↦ (hω r).2.symm
      have hx_eq : ∀ r, x' r ω = uldPos f γ u W x₀ v₀ r ω := fun r ↦ (hω r).1.symm
      simp_rw [hv_eq, hx_eq]
  have hrx3 : MemLp (fun ω ↦ uldRemX3 f γ u t₀ t₁ (fun r ↦ x' r ω) (fun r ↦ v' r ω)) 2 P ∧
      lpNorm (fun ω ↦ uldRemX3 f γ u t₀ t₁ (fun r ↦ x' r ω) (fun r ↦ v' r ω)) 2 P ≤
        uldRemCX3 γ u M₁ M₂ * d * (t₁ - t₀) ^ 4 := by
    have hg1 := gamma_sq_sub_hessian_memLp ha1 ha2 ha3 (γ := γ) hu.le zero_le_one
      (c := 1) (meas_hessian_apply ha3.continuous_hessian hx0 hiv4_m).aestronglyMeasurable
      hiv4.1 hiv4.2
    have hg2 := gamma_sq_sub_hessian_memLp ha1 ha2 ha3 (γ := γ) hu.le zero_le_one
      (c := 1) (meas_hessian_apply ha3.continuous_hessian hx0 hig4_m).aestronglyMeasurable
      hig4.1 hig4.2
    simp only [one_mul] at hg1 hg2
    have t1 := lpNorm_memLp_neg (lpNorm_memLp_smul γ hg1.1 hg1.2).1
      (lpNorm_memLp_smul γ hg1.1 hg1.2).2
    have t2 := lpNorm_memLp_smul u hg2.1 hg2.2
    have t3 := lpNorm_memLp_smul (γ * u) hihv4.1 hihv4.2
    have t4 := lpNorm_memLp_smul u hself3.1 hself3.2
    have h12 := lpNorm_memLp_sub one_le_two t1.1 t2.1 t1.2 t2.2
    have h123 := lpNorm_memLp_add one_le_two h12.1 t3.1 h12.2 t3.2
    have hcomb := lpNorm_memLp_sub one_le_two h123.1 t4.1 h123.2 t4.2
    simp only [uldRemX3_def]
    refine ⟨hcomb.1, hcomb.2.trans ?_⟩
    rw [abs_of_pos hγ, abs_of_pos hu, abs_of_pos (mul_pos hγ hu),
      Real.sqrt_mul hu.le, Real.sqrt_mul ha2.nonneg, uldRemCX3_def]
    have hsd := sqrt_nat_le_cast d
    have h_le : γ * ((γ ^ 2 + u * M₁) * ((1 / 24 : ℝ) * (t₁ - t₀) ^ 4 *
          (Real.sqrt u * Real.sqrt d))) +
        u * ((γ ^ 2 + u * M₁) * ((1 / 24 : ℝ) * (t₁ - t₀) ^ 4 *
          (Real.sqrt M₁ * Real.sqrt d))) +
        γ * u * ((1 / 24 : ℝ) * (t₁ - t₀) ^ 4 * (M₁ * (Real.sqrt u * Real.sqrt d))) +
        u * ((1 / 24 : ℝ) * (t₁ - t₀) ^ 4 * (Real.sqrt 3 * M₂ * u * d)) ≤
      γ * ((γ ^ 2 + u * M₁) * ((1 / 24 : ℝ) * (t₁ - t₀) ^ 4 * (Real.sqrt u * d))) +
        u * ((γ ^ 2 + u * M₁) * ((1 / 24 : ℝ) * (t₁ - t₀) ^ 4 * (Real.sqrt M₁ * d))) +
        γ * u * ((1 / 24 : ℝ) * (t₁ - t₀) ^ 4 * (M₁ * (Real.sqrt u * d))) +
        u * ((1 / 24 : ℝ) * (t₁ - t₀) ^ 4 * (Real.sqrt 3 * M₂ * u * d)) := by
      have h0 : 0 ≤ t₁ - t₀ := sub_nonneg.mpr hlt
      have hM1 : 0 ≤ M₁ := ha2.nonneg
      gcongr
    exact h_le.trans_eq (by ring)
  have hrv3 : MemLp (fun ω ↦ uldRemV3 f γ u t₀ t₁ (fun r ↦ x' r ω) (fun r ↦ v' r ω)) 2 P ∧
      lpNorm (fun ω ↦ uldRemV3 f γ u t₀ t₁ (fun r ↦ x' r ω) (fun r ↦ v' r ω)) 2 P ≤
        uldRemCV3 γ u M₁ M₂ M₃ * (d : ℝ) ^ (1.5 : ℝ) * (t₁ - t₀) ^ 4 := by
    have hg1 := gamma_sq_sub_hessian_memLp ha1 ha2 ha3 (γ := γ) hu.le (by norm_num : (0 : ℝ) ≤ 2)
      (c := 2) (meas_hessian_apply ha3.continuous_hessian hx0 hiv4_m).aestronglyMeasurable
      hiv4.1 hiv4.2
    have hg2 := gamma_sq_sub_hessian_memLp ha1 ha2 ha3 (γ := γ) hu.le (by norm_num : (0 : ℝ) ≤ 2)
      (c := 2) (meas_hessian_apply ha3.continuous_hessian hx0 hig4_m).aestronglyMeasurable
      hig4.1 hig4.2
    have hg3 := gamma_sq_sub_hessian_memLp ha1 ha2 ha3 (γ := γ) hu.le zero_le_one
      (c := 1) (meas_hessian_apply ha3.continuous_hessian hx0 hihv4_m).aestronglyMeasurable
      hihv4.1 hihv4.2
    simp only [one_mul] at hg3
    have t1 := lpNorm_memLp_smul (γ ^ 2) hg1.1 hg1.2
    have t2 := lpNorm_memLp_smul (γ * u) hg2.1 hg2.2
    have t3 := lpNorm_memLp_smul u hg3.1 hg3.2
    have t4 := lpNorm_memLp_smul (γ * u) hself3.1 hself3.2
    have hm_t5 := iterated4_mixed_r2_bound ha3 ha4 hlt hx0 hv_c hv_c hv_m hv_m hv_mem4 hv_mem4
      (Real.sqrt 3 * M₂ * u * d) hvv_bd
    have t5 := lpNorm_memLp_smul (γ * u) hm_t5.1 hm_t5.2
    have hm_t6 := iterated4_mixed_r2_bound ha3 ha4 hlt hx0 hg_c hv_c hg_m hv_m hg_mem4 hv_mem4
      (Real.sqrt 3 * M₂ * Real.sqrt u * Real.sqrt M₁ * d) hgv_bd
    have t6 := lpNorm_memLp_smul (u ^ 2) hm_t6.1 hm_t6.2
    have hm_t7 := iterated3_smul_r2_bound ha3 ha4 hlt hx0 hv0
      (hv_mem4 t₀ (left_mem_Icc.mpr hlt)) hv_c hv_m hv_mem4 (Real.sqrt 3 * M₂ * u * d)
      fun r hr ↦ hvv_bd t₀ r (left_mem_Icc.mpr hlt) hr
    have t7 := lpNorm_memLp_smul (γ * u) hm_t7.1 hm_t7.2
    have hm_t8 := iterated3_smul_r2_bound ha3 ha4 hlt hx0 hv0
      (hv_mem4 t₀ (left_mem_Icc.mpr hlt)) hg_c hg_m hg_mem4
      (Real.sqrt 3 * M₂ * Real.sqrt u * Real.sqrt M₁ * d)
      fun r hr ↦ hgv_bd t₀ r (left_mem_Icc.mpr hlt) hr
    have t8 := lpNorm_memLp_smul (u ^ 2) hm_t8.1 hm_t8.2
    have hx_sub_mem6 : ∀ r ∈ Icc t₀ t₁, MemLp (fun ω ↦ x' r ω - x' t₀ ω) 6 P := fun r hr ↦ by
      simpa using (lpNorm_uldPos_sub_le ha1 ha2 hγ.le hu hW hz₀' hind' ht₀ hr.1
        (p := 3) (by omega)).1
    have ht9_bd : ∀ r₂ r₃, r₂ ∈ Icc t₀ t₁ → r₃ ∈ Icc t₀ t₁ →
        M₃ * lpNorm (fun ω ↦ x' r₃ ω - x' t₀ ω) 6 P * lpNorm (v' r₃) 6 P * lpNorm (v' r₂) 6 P ≤
          (Real.sqrt 15 * M₃ * u * Real.sqrt u * (d : ℝ) ^ (1.5 : ℝ)) * (r₃ - t₀) :=
      fun r₂ r₃ hr₂ hr₃ ↦ by
        have hdx := (lpNorm_uldPos_sub_le ha1 ha2 hγ.le hu hW hz₀' hind' ht₀ hr₃.1
          (p := 3) (by omega)).2
        have hv3 := global_lp_bounds_v_six ha1 ha2 hγ.le hu hW hz₀' hind' (ht₀.trans hr₃.1)
        have hv2 := global_lp_bounds_v_six ha1 ha2 hγ.le hu hW hz₀' hind' (ht₀.trans hr₂.1)
        have hdf5 : Nat.doubleFactorial (2 * 3 - 1) = 15 := by decide
        have hdx' : lpNorm (fun ω ↦ x' r₃ ω - x' t₀ ω) 6 P ≤
            (r₃ - t₀) * (15 : ℝ) ^ (1 / 6 : ℝ) * Real.sqrt (u * d) := by
          norm_num [hdf5] at hdx ⊢
          exact hdx
        have hM3 := ha4.nonneg
        have hr0 : 0 ≤ r₃ - t₀ := sub_nonneg.mpr hr₃.1
        have h15 : (0 : ℝ) ≤ (15 : ℝ) ^ (1 / 6 : ℝ) := by positivity
        have hle : M₃ * lpNorm (fun ω ↦ x' r₃ ω - x' t₀ ω) 6 P * lpNorm (v' r₃) 6 P *
              lpNorm (v' r₂) 6 P ≤
            M₃ * ((r₃ - t₀) * (15 : ℝ) ^ (1 / 6 : ℝ) * Real.sqrt (u * d)) *
              ((15 : ℝ) ^ (1 / 6 : ℝ) * Real.sqrt (u * d)) *
              ((15 : ℝ) ^ (1 / 6 : ℝ) * Real.sqrt (u * d)) :=
          mul_le_mul
            (mul_le_mul (mul_le_mul_of_nonneg_left hdx' hM3) hv3 lpNorm_nonneg (by positivity))
            hv2 lpNorm_nonneg (by positivity)
        refine hle.trans_eq ?_
        have h3rt : Real.sqrt (u * d) * (Real.sqrt (u * d) * Real.sqrt (u * d)) =
            u * Real.sqrt u * (d : ℝ) ^ (1.5 : ℝ) := by
          rw [Real.mul_self_sqrt (mul_nonneg hu.le (Nat.cast_nonneg d)),
            Real.sqrt_mul hu.le, rpow_three_halves_nat]
          ring
        calc M₃ * ((r₃ - t₀) * (15 : ℝ) ^ (1 / 6 : ℝ) * Real.sqrt (u * d)) *
              ((15 : ℝ) ^ (1 / 6 : ℝ) * Real.sqrt (u * d)) *
              ((15 : ℝ) ^ (1 / 6 : ℝ) * Real.sqrt (u * d))
            = (((15 : ℝ) ^ (1 / 6 : ℝ)) ^ 3) * M₃ *
                (Real.sqrt (u * d) * (Real.sqrt (u * d) * Real.sqrt (u * d))) * (r₃ - t₀) := by
              ring
          _ = Real.sqrt 15 * M₃ * (u * Real.sqrt u * (d : ℝ) ^ (1.5 : ℝ)) * (r₃ - t₀) := by
              rw [fifteen_sixth_cube, h3rt]
          _ = Real.sqrt 15 * M₃ * u * Real.sqrt u * (d : ℝ) ^ (1.5 : ℝ) * (r₃ - t₀) := by ring
    have hm_t9 := iterated3_mixed_linear_bound ha4 hlt hx_c hv_c hx_m hv_m hx_sub_mem6 hv_mem6
      (Real.sqrt 15 * M₃ * u * Real.sqrt u * (d : ℝ) ^ (1.5 : ℝ)) ht9_bd
    have t9 := lpNorm_memLp_smul u hm_t9.1 hm_t9.2
    have h12 := lpNorm_memLp_add one_le_two t1.1 t2.1 t1.2 t2.2
    have h123 := lpNorm_memLp_sub one_le_two h12.1 t3.1 h12.2 t3.2
    have h1234 := lpNorm_memLp_add one_le_two h123.1 t4.1 h123.2 t4.2
    have h12345 := lpNorm_memLp_add one_le_two h1234.1 t5.1 h1234.2 t5.2
    have h123456 := lpNorm_memLp_add one_le_two h12345.1 t6.1 h12345.2 t6.2
    have h1234567 := lpNorm_memLp_add one_le_two h123456.1 t7.1 h123456.2 t7.2
    have h12345678 := lpNorm_memLp_add one_le_two h1234567.1 t8.1 h1234567.2 t8.2
    have hcomb := lpNorm_memLp_sub one_le_two h12345678.1 t9.1 h12345678.2 t9.2
    simp only [uldRemV3_def]
    refine ⟨hcomb.1, hcomb.2.trans ?_⟩
    rw [abs_of_pos (sq_pos_of_pos hγ), abs_of_pos (mul_pos hγ hu), abs_of_pos hu,
      abs_of_pos (sq_pos_of_pos hu), Real.sqrt_mul hu.le, Real.sqrt_mul ha2.nonneg,
      uldRemCV3_def]
    have hsd := sqrt_le_rpow_three_halves_nat d
    have hcd := cast_le_rpow_three_halves_nat d
    have h0 : 0 ≤ t₁ - t₀ := sub_nonneg.mpr hlt
    have hM1 : 0 ≤ M₁ := ha2.nonneg
    have hM2 : 0 ≤ M₂ := ha3.nonneg
    have hM3 : 0 ≤ M₃ := ha4.nonneg
    have h_le : γ ^ 2 * ((γ ^ 2 + 2 * u * M₁) * ((1 / 24 : ℝ) * (t₁ - t₀) ^ 4 *
          (Real.sqrt u * Real.sqrt d))) +
        γ * u * ((γ ^ 2 + 2 * u * M₁) * ((1 / 24 : ℝ) * (t₁ - t₀) ^ 4 *
          (Real.sqrt M₁ * Real.sqrt d))) +
        u * ((γ ^ 2 + u * M₁) * ((1 / 24 : ℝ) * (t₁ - t₀) ^ 4 *
          (M₁ * (Real.sqrt u * Real.sqrt d)))) +
        γ * u * ((1 / 24 : ℝ) * (t₁ - t₀) ^ 4 * (Real.sqrt 3 * M₂ * u * d)) +
        γ * u * ((1 / 24 : ℝ) * (t₁ - t₀) ^ 4 * (Real.sqrt 3 * M₂ * u * d)) +
        u ^ 2 * ((1 / 24 : ℝ) * (t₁ - t₀) ^ 4 *
          (Real.sqrt 3 * M₂ * Real.sqrt u * Real.sqrt M₁ * d)) +
        γ * u * ((2 / 24 : ℝ) * (t₁ - t₀) ^ 4 * (Real.sqrt 3 * M₂ * u * d)) +
        u ^ 2 * ((2 / 24 : ℝ) * (t₁ - t₀) ^ 4 *
          (Real.sqrt 3 * M₂ * Real.sqrt u * Real.sqrt M₁ * d)) +
        u * ((1 / 24 : ℝ) * (t₁ - t₀) ^ 4 *
          (Real.sqrt 15 * M₃ * u * Real.sqrt u * (d : ℝ) ^ (1.5 : ℝ))) ≤
      γ ^ 2 * ((γ ^ 2 + 2 * u * M₁) * ((1 / 24 : ℝ) * (t₁ - t₀) ^ 4 *
          (Real.sqrt u * (d : ℝ) ^ (1.5 : ℝ)))) +
        γ * u * ((γ ^ 2 + 2 * u * M₁) * ((1 / 24 : ℝ) * (t₁ - t₀) ^ 4 *
          (Real.sqrt M₁ * (d : ℝ) ^ (1.5 : ℝ)))) +
        u * ((γ ^ 2 + u * M₁) * ((1 / 24 : ℝ) * (t₁ - t₀) ^ 4 *
          (M₁ * (Real.sqrt u * (d : ℝ) ^ (1.5 : ℝ))))) +
        γ * u * ((1 / 24 : ℝ) * (t₁ - t₀) ^ 4 * (Real.sqrt 3 * M₂ * u * (d : ℝ) ^ (1.5 : ℝ))) +
        γ * u * ((1 / 24 : ℝ) * (t₁ - t₀) ^ 4 * (Real.sqrt 3 * M₂ * u * (d : ℝ) ^ (1.5 : ℝ))) +
        u ^ 2 * ((1 / 24 : ℝ) * (t₁ - t₀) ^ 4 *
          (Real.sqrt 3 * M₂ * Real.sqrt u * Real.sqrt M₁ * (d : ℝ) ^ (1.5 : ℝ))) +
        γ * u * ((2 / 24 : ℝ) * (t₁ - t₀) ^ 4 * (Real.sqrt 3 * M₂ * u * (d : ℝ) ^ (1.5 : ℝ))) +
        u ^ 2 * ((2 / 24 : ℝ) * (t₁ - t₀) ^ 4 *
          (Real.sqrt 3 * M₂ * Real.sqrt u * Real.sqrt M₁ * (d : ℝ) ^ (1.5 : ℝ))) +
        u * ((1 / 24 : ℝ) * (t₁ - t₀) ^ 4 *
          (Real.sqrt 15 * M₃ * u * Real.sqrt u * (d : ℝ) ^ (1.5 : ℝ))) := by gcongr
    exact h_le.trans_eq (by ring)
  refine ⟨⟨hrx3.1.ae_eq hae_x3, ?_⟩, ⟨hrv3.1.ae_eq hae_v3, ?_⟩⟩
  · simpa [lpNorm, eLpNorm_congr_ae hae_x3] using hrx3.2
  · simpa [lpNorm, eLpNorm_congr_ae hae_v3] using hrv3.2

end OrderTwoAndThree

/-! ### Weak Bounds (`eq:ULD_remainder_weak_bounds_2`–`3`) and `SolvesULD` Specializations -/

section WeakAndSolvesULD

/-- Second-order ULD remainder weak bounds (`eq:ULD_remainder_weak_bounds_2`). -/
theorem uld_remainder_weak_bounds_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ M₂ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f) (ha3 : HasPotentialA3 M₂ f)
    {γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P)
    (hind : IndepFun (fun ω ↦ (x₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P)
    {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (hlt : t₀ ≤ t₁) :
    ‖∫ ω, uldRemX2 f γ u t₀ t₁ (fun r ↦ uldPos f γ u W x₀ v₀ r ω)
        (fun r ↦ uldVel f γ u W x₀ v₀ r ω) ∂P‖ ≤
      uldRemCX2 γ u M₁ * Real.sqrt d * (t₁ - t₀) ^ 3 ∧
    ‖∫ ω, uldRemV2 f γ u t₀ t₁ (fun r ↦ uldPos f γ u W x₀ v₀ r ω)
        (fun r ↦ uldVel f γ u W x₀ v₀ r ω) ∂P‖ ≤
      uldRemCV2 γ u M₁ M₂ * d * (t₁ - t₀) ^ 3 := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  obtain ⟨hx, hv⟩ := uld_remainder_strong_bounds_two ha1 ha2 ha3 hγ hu hW hz₀ hind ht₀ hlt
  exact ⟨(norm_integral_le_lpNorm_two hx.1).trans hx.2,
    (norm_integral_le_lpNorm_two hv.1).trans hv.2⟩

/-- Third-order ULD remainder weak bounds (`eq:ULD_remainder_weak_bounds_3`). -/
theorem uld_remainder_weak_bounds_three {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ M₂ M₃ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    (ha3 : HasPotentialA3 M₂ f) (ha4 : HasPotentialA4 M₃ f)
    {γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P)
    (hind : IndepFun (fun ω ↦ (x₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P)
    {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (hlt : t₀ ≤ t₁) :
    ‖∫ ω, uldRemX3 f γ u t₀ t₁ (fun r ↦ uldPos f γ u W x₀ v₀ r ω)
        (fun r ↦ uldVel f γ u W x₀ v₀ r ω) ∂P‖ ≤
      uldRemCX3 γ u M₁ M₂ * d * (t₁ - t₀) ^ 4 ∧
    ‖∫ ω, uldRemV3 f γ u t₀ t₁ (fun r ↦ uldPos f γ u W x₀ v₀ r ω)
        (fun r ↦ uldVel f γ u W x₀ v₀ r ω) ∂P‖ ≤
      uldRemCV3 γ u M₁ M₂ M₃ * (d : ℝ) ^ (1.5 : ℝ) * (t₁ - t₀) ^ 4 := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  obtain ⟨hx, hv⟩ := uld_remainder_strong_bounds_three ha1 ha2 ha3 ha4 hγ hu hW hz₀ hind ht₀ hlt
  exact ⟨(norm_integral_le_lpNorm_two hx.1).trans hx.2,
    (norm_integral_le_lpNorm_two hv.1).trans hv.2⟩

private lemma integral1_congr_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a ≤ b) {F G : ℝ → E} (h : ∀ r ∈ Icc a b, F r = G r) :
    (∫ r in a..b, F r) = ∫ r in a..b, G r :=
  intervalIntegral.integral_congr fun r hr ↦ by rw [uIcc_of_le hab] at hr; exact h r hr

private lemma integral2_congr_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a ≤ b) {F G : ℝ → ℝ → E}
    (h : ∀ r₁ ∈ Icc a b, ∀ r₂ ∈ Icc a b, F r₁ r₂ = G r₁ r₂) :
    (∫ r₁ in a..b, ∫ r₂ in a..r₁, F r₁ r₂) = ∫ r₁ in a..b, ∫ r₂ in a..r₁, G r₁ r₂ :=
  integral1_congr_Icc hab fun r₁ hr₁ ↦
    integral1_congr_Icc hr₁.1 fun r₂ hr₂ ↦ h r₁ hr₁ r₂ ⟨hr₂.1, hr₂.2.trans hr₁.2⟩

private lemma integral3_congr_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a ≤ b) {F G : ℝ → ℝ → ℝ → E}
    (h : ∀ r₁ ∈ Icc a b, ∀ r₂ ∈ Icc a b, ∀ r₃ ∈ Icc a b, F r₁ r₂ r₃ = G r₁ r₂ r₃) :
    (∫ r₁ in a..b, ∫ r₂ in a..r₁, ∫ r₃ in a..r₂, F r₁ r₂ r₃) =
      ∫ r₁ in a..b, ∫ r₂ in a..r₁, ∫ r₃ in a..r₂, G r₁ r₂ r₃ :=
  integral1_congr_Icc hab fun r₁ hr₁ ↦
    integral2_congr_Icc hr₁.1 fun r₂ hr₂ r₃ hr₃ ↦
      h r₁ hr₁ r₂ ⟨hr₂.1, hr₂.2.trans hr₁.2⟩ r₃ ⟨hr₃.1, hr₃.2.trans hr₁.2⟩

private lemma integral4_congr_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a ≤ b) {F G : ℝ → ℝ → ℝ → ℝ → E}
    (h : ∀ r₁ ∈ Icc a b, ∀ r₂ ∈ Icc a b, ∀ r₃ ∈ Icc a b, ∀ r₄ ∈ Icc a b,
      F r₁ r₂ r₃ r₄ = G r₁ r₂ r₃ r₄) :
    (∫ r₁ in a..b, ∫ r₂ in a..r₁, ∫ r₃ in a..r₂, ∫ r₄ in a..r₃, F r₁ r₂ r₃ r₄) =
      ∫ r₁ in a..b, ∫ r₂ in a..r₁, ∫ r₃ in a..r₂, ∫ r₄ in a..r₃, G r₁ r₂ r₃ r₄ :=
  integral1_congr_Icc hab fun r₁ hr₁ ↦
    integral3_congr_Icc hr₁.1 fun r₂ hr₂ r₃ hr₃ r₄ hr₄ ↦
      h r₁ hr₁ r₂ ⟨hr₂.1, hr₂.2.trans hr₁.2⟩ r₃ ⟨hr₃.1, hr₃.2.trans hr₁.2⟩
        r₄ ⟨hr₄.1, hr₄.2.trans hr₁.2⟩

/-- Pointwise remainder identification between any `SolvesULD` solution `(x, v)` and the
canonical flow `(uldPos, uldVel)` on `[t₀, t₁] ⊆ [0, T]`. -/
theorem solvesULD_rem_congr {Ω : Type*} {d : ℕ} {T : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {M₁ : ℝ} (ha2 : HasPotentialA2 M₁ f)
    {γ u : ℝ} {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hW_c : ∀ ω, Continuous (fun t ↦ W t ω))
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)} {x v : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hsol : SolvesULD T f γ u W x₀ v₀ x v) {t₀ t₁ : ℝ}
    (ht₀ : 0 ≤ t₀) (hlt : t₀ ≤ t₁) (ht₁ : t₁ ≤ T) :
    (fun ω ↦ uldRemX1 f γ u t₀ t₁ (fun r ↦ x r ω) (fun r ↦ v r ω)) =
      (fun ω ↦ uldRemX1 f γ u t₀ t₁ (fun r ↦ uldPos f γ u W x₀ v₀ r ω)
        (fun r ↦ uldVel f γ u W x₀ v₀ r ω)) ∧
    (fun ω ↦ uldRemV1 f γ u t₀ t₁ (fun r ↦ x r ω) (fun r ↦ v r ω)) =
      (fun ω ↦ uldRemV1 f γ u t₀ t₁ (fun r ↦ uldPos f γ u W x₀ v₀ r ω)
        (fun r ↦ uldVel f γ u W x₀ v₀ r ω)) ∧
    (fun ω ↦ uldRemX2 f γ u t₀ t₁ (fun r ↦ x r ω) (fun r ↦ v r ω)) =
      (fun ω ↦ uldRemX2 f γ u t₀ t₁ (fun r ↦ uldPos f γ u W x₀ v₀ r ω)
        (fun r ↦ uldVel f γ u W x₀ v₀ r ω)) ∧
    (fun ω ↦ uldRemV2 f γ u t₀ t₁ (fun r ↦ x r ω) (fun r ↦ v r ω)) =
      (fun ω ↦ uldRemV2 f γ u t₀ t₁ (fun r ↦ uldPos f γ u W x₀ v₀ r ω)
        (fun r ↦ uldVel f γ u W x₀ v₀ r ω)) ∧
    (fun ω ↦ uldRemX3 f γ u t₀ t₁ (fun r ↦ x r ω) (fun r ↦ v r ω)) =
      (fun ω ↦ uldRemX3 f γ u t₀ t₁ (fun r ↦ uldPos f γ u W x₀ v₀ r ω)
        (fun r ↦ uldVel f γ u W x₀ v₀ r ω)) ∧
    (fun ω ↦ uldRemV3 f γ u t₀ t₁ (fun r ↦ x r ω) (fun r ↦ v r ω)) =
      (fun ω ↦ uldRemV3 f γ u t₀ t₁ (fun r ↦ uldPos f γ u W x₀ v₀ r ω)
        (fun r ↦ uldVel f γ u W x₀ v₀ r ω)) := by
  have hsol_flow := solvesULD_uldPos_uldVel T ha2 γ u hW_c x₀ v₀
  have hx : ∀ (ω : Ω) {r : ℝ}, r ∈ Icc t₀ t₁ → x r ω = uldPos f γ u W x₀ v₀ r ω :=
    fun ω r hr ↦ (eqOn_of_solvesULD ha2 γ u hsol hsol_flow ω).1 ⟨ht₀.trans hr.1, hr.2.trans ht₁⟩
  have hv : ∀ (ω : Ω) {r : ℝ}, r ∈ Icc t₀ t₁ → v r ω = uldVel f γ u W x₀ v₀ r ω :=
    fun ω r hr ↦ (eqOn_of_solvesULD ha2 γ u hsol hsol_flow ω).2 ⟨ht₀.trans hr.1, hr.2.trans ht₁⟩
  have h0x : ∀ ω, x t₀ ω = uldPos f γ u W x₀ v₀ t₀ ω := fun ω ↦ hx ω (left_mem_Icc.mpr hlt)
  have h0v : ∀ ω, v t₀ ω = uldVel f γ u W x₀ v₀ t₀ ω := fun ω ↦ hv ω (left_mem_Icc.mpr hlt)
  have e2v : ∀ ω, (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, v r₂ ω) =
      ∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, uldVel f γ u W x₀ v₀ r₂ ω := fun ω ↦
    integral2_congr_Icc hlt fun _ _ r₂ hr₂ ↦ hv ω hr₂
  have e2g : ∀ ω, (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, gradient f (x r₂ ω)) =
      ∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, gradient f (uldPos f γ u W x₀ v₀ r₂ ω) := fun ω ↦
    integral2_congr_Icc hlt fun _ _ r₂ hr₂ ↦ congrArg (gradient f) (hx ω hr₂)
  have e3v : ∀ ω, (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, v r₃ ω) =
      ∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, uldVel f γ u W x₀ v₀ r₃ ω := fun ω ↦
    integral3_congr_Icc hlt fun _ _ _ _ r₃ hr₃ ↦ hv ω hr₃
  have e3g : ∀ ω, (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, gradient f (x r₃ ω)) =
      ∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂,
        gradient f (uldPos f γ u W x₀ v₀ r₃ ω) := fun ω ↦
    integral3_congr_Icc hlt fun _ _ _ _ r₃ hr₃ ↦ congrArg (gradient f) (hx ω hr₃)
  have e3hv : ∀ ω,
      (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, hessian f (x r₃ ω) (v r₃ ω)) =
      ∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂,
        hessian f (uldPos f γ u W x₀ v₀ r₃ ω) (uldVel f γ u W x₀ v₀ r₃ ω) := fun ω ↦
    integral3_congr_Icc hlt fun _ _ _ _ r₃ hr₃ ↦ by rw [hx ω hr₃, hv ω hr₃]
  have e4v : ∀ ω, (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, ∫ r₄ in t₀..r₃, v r₄ ω) =
      ∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, ∫ r₄ in t₀..r₃,
        uldVel f γ u W x₀ v₀ r₄ ω := fun ω ↦
    integral4_congr_Icc hlt fun _ _ _ _ _ _ r₄ hr₄ ↦ hv ω hr₄
  have e4g : ∀ ω, (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, ∫ r₄ in t₀..r₃,
        gradient f (x r₄ ω)) =
      ∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, ∫ r₄ in t₀..r₃,
        gradient f (uldPos f γ u W x₀ v₀ r₄ ω) := fun ω ↦
    integral4_congr_Icc hlt fun _ _ _ _ _ _ r₄ hr₄ ↦ congrArg (gradient f) (hx ω hr₄)
  have e4hv : ∀ ω, (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, ∫ r₄ in t₀..r₃,
        hessian f (x r₄ ω) (v r₄ ω)) =
      ∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, ∫ r₄ in t₀..r₃,
        hessian f (uldPos f γ u W x₀ v₀ r₄ ω) (uldVel f γ u W x₀ v₀ r₄ ω) := fun ω ↦
    integral4_congr_Icc hlt fun _ _ _ _ _ _ r₄ hr₄ ↦ by rw [hx ω hr₄, hv ω hr₄]
  have e4t : ∀ ω, (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, ∫ r₄ in t₀..r₃,
        thirdDeriv f (x r₄ ω) (v r₄ ω) (v r₃ ω)) =
      ∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, ∫ r₄ in t₀..r₃,
        thirdDeriv f (uldPos f γ u W x₀ v₀ r₄ ω) (uldVel f γ u W x₀ v₀ r₄ ω)
          (uldVel f γ u W x₀ v₀ r₃ ω) := fun ω ↦
    integral4_congr_Icc hlt fun _ _ _ _ r₃ hr₃ r₄ hr₄ ↦ by rw [hx ω hr₄, hv ω hr₄, hv ω hr₃]
  have e1g_diff : ∀ ω, (∫ r₁ in t₀..t₁, gradient f (x r₁ ω) - gradient f (x t₀ ω)) =
      ∫ r₁ in t₀..t₁, gradient f (uldPos f γ u W x₀ v₀ r₁ ω) -
        gradient f (uldPos f γ u W x₀ v₀ t₀ ω) := fun ω ↦
    integral1_congr_Icc hlt fun r₁ hr₁ ↦ by rw [hx ω hr₁, h0x ω]
  have e2hv_diff : ∀ ω, (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁,
        hessian f (x r₂ ω) (v r₂ ω) - hessian f (x t₀ ω) (v r₂ ω)) =
      ∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁,
        hessian f (uldPos f γ u W x₀ v₀ r₂ ω) (uldVel f γ u W x₀ v₀ r₂ ω) -
          hessian f (uldPos f γ u W x₀ v₀ t₀ ω) (uldVel f γ u W x₀ v₀ r₂ ω) := fun ω ↦
    integral2_congr_Icc hlt fun _ _ r₂ hr₂ ↦ by rw [hx ω hr₂, h0x ω, hv ω hr₂]
  have e4_vv : ∀ ω, (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, ∫ r₄ in t₀..r₃,
        thirdDeriv f (x t₀ ω) (v r₄ ω) (v r₂ ω)) =
      ∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, ∫ r₄ in t₀..r₃,
        thirdDeriv f (uldPos f γ u W x₀ v₀ t₀ ω)
          (uldVel f γ u W x₀ v₀ r₄ ω) (uldVel f γ u W x₀ v₀ r₂ ω) := fun ω ↦
    integral4_congr_Icc hlt fun _ _ r₂ hr₂ _ _ r₄ hr₄ ↦ by rw [h0x ω, hv ω hr₄, hv ω hr₂]
  have e4_gv : ∀ ω, (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, ∫ r₄ in t₀..r₃,
        thirdDeriv f (x t₀ ω) (gradient f (x r₄ ω)) (v r₂ ω)) =
      ∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂, ∫ r₄ in t₀..r₃,
        thirdDeriv f (uldPos f γ u W x₀ v₀ t₀ ω)
          (gradient f (uldPos f γ u W x₀ v₀ r₄ ω)) (uldVel f γ u W x₀ v₀ r₂ ω) := fun ω ↦
    integral4_congr_Icc hlt fun _ _ r₂ hr₂ _ _ r₄ hr₄ ↦ by rw [h0x ω, hx ω hr₄, hv ω hr₂]
  have e3_v_smul : ∀ ω, (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂,
        thirdDeriv f (x t₀ ω) (v r₃ ω) ((r₂ - t₀) • v t₀ ω)) =
      ∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂,
        thirdDeriv f (uldPos f γ u W x₀ v₀ t₀ ω)
          (uldVel f γ u W x₀ v₀ r₃ ω) ((r₂ - t₀) • uldVel f γ u W x₀ v₀ t₀ ω) := fun ω ↦
    integral3_congr_Icc hlt fun _ _ _ _ r₃ hr₃ ↦ by rw [h0x ω, hv ω hr₃, h0v ω]
  have e3_g_smul : ∀ ω, (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂,
        thirdDeriv f (x t₀ ω) (gradient f (x r₃ ω)) ((r₂ - t₀) • v t₀ ω)) =
      ∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂,
        thirdDeriv f (uldPos f γ u W x₀ v₀ t₀ ω)
          (gradient f (uldPos f γ u W x₀ v₀ r₃ ω))
          ((r₂ - t₀) • uldVel f γ u W x₀ v₀ t₀ ω) := fun ω ↦
    integral3_congr_Icc hlt fun _ _ _ _ r₃ hr₃ ↦ by rw [h0x ω, hx ω hr₃, h0v ω]
  have e3_td_diff : ∀ ω, (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂,
        thirdDeriv f (x r₃ ω) (v r₃ ω) (v r₂ ω) - thirdDeriv f (x t₀ ω) (v r₃ ω) (v r₂ ω)) =
      ∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, ∫ r₃ in t₀..r₂,
        thirdDeriv f (uldPos f γ u W x₀ v₀ r₃ ω) (uldVel f γ u W x₀ v₀ r₃ ω)
            (uldVel f γ u W x₀ v₀ r₂ ω) -
          thirdDeriv f (uldPos f γ u W x₀ v₀ t₀ ω) (uldVel f γ u W x₀ v₀ r₃ ω)
            (uldVel f γ u W x₀ v₀ r₂ ω) := fun ω ↦
    integral3_congr_Icc hlt fun _ _ r₂ hr₂ r₃ hr₃ ↦ by rw [hx ω hr₃, h0x ω, hv ω hr₃, hv ω hr₂]
  refine ⟨funext fun ω ↦ ?_, funext fun ω ↦ ?_, funext fun ω ↦ ?_, funext fun ω ↦ ?_,
      funext fun ω ↦ ?_, funext fun ω ↦ ?_⟩
  · rw [uldRemX1_def, uldRemX1_def, e2v ω, e2g ω]
  · rw [uldRemV1_def, uldRemV1_def, e2v ω, e2g ω, e1g_diff ω]
  · rw [uldRemX2_def, uldRemX2_def, e3v ω, e3g ω, e3hv ω]
  · rw [uldRemV2_def, uldRemV2_def, e3v ω, e3g ω, e3hv ω, e2hv_diff ω, h0x ω]
  · rw [uldRemX3_def, uldRemX3_def, e4v ω, e4g ω, e4hv ω, e4t ω, h0x ω]
  · rw [uldRemV3_def, uldRemV3_def, e4v ω, e4g ω, e4hv ω, e4t ω,
      e4_vv ω, e4_gv ω, e3_v_smul ω, e3_g_smul ω, e3_td_diff ω, h0x ω]

/-- `SolvesULD` form of `eq:ULD_remainder_strong_bounds_1`. -/
theorem SolvesULD.uld_remainder_strong_bounds_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {T : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    {γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)} {x v : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hsol : SolvesULD T f γ u W x₀ v₀ x v)
    (hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P)
    (hind : IndepFun (fun ω ↦ (x₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P)
    {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (hlt : t₀ ≤ t₁) (ht₁ : t₁ ≤ T) :
    (MemLp (fun ω ↦ uldRemX1 f γ u t₀ t₁ (fun r ↦ x r ω) (fun r ↦ v r ω)) 2 P ∧
      lpNorm (fun ω ↦ uldRemX1 f γ u t₀ t₁ (fun r ↦ x r ω) (fun r ↦ v r ω)) 2 P ≤
        uldRemCX1 γ u M₁ * Real.sqrt d * (t₁ - t₀) ^ 2) ∧
    (MemLp (fun ω ↦ uldRemV1 f γ u t₀ t₁ (fun r ↦ x r ω) (fun r ↦ v r ω)) 2 P ∧
      lpNorm (fun ω ↦ uldRemV1 f γ u t₀ t₁ (fun r ↦ x r ω) (fun r ↦ v r ω)) 2 P ≤
        uldRemCV1 γ u M₁ * Real.sqrt d * (t₁ - t₀) ^ 2) := by
  have hc := solvesULD_rem_congr ha2 hW.continuous_path hsol ht₀ hlt ht₁
  rw [hc.1, hc.2.1]
  exact Papers.arxiv_2508_16485.uld_remainder_strong_bounds_one ha1 ha2 hγ hu hW hz₀ hind ht₀ hlt

/-- `SolvesULD` form of `eq:ULD_remainder_strong_bounds_2`. -/
theorem SolvesULD.uld_remainder_strong_bounds_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {T : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ M₂ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f) (ha3 : HasPotentialA3 M₂ f)
    {γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)} {x v : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hsol : SolvesULD T f γ u W x₀ v₀ x v)
    (hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P)
    (hind : IndepFun (fun ω ↦ (x₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P)
    {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (hlt : t₀ ≤ t₁) (ht₁ : t₁ ≤ T) :
    (MemLp (fun ω ↦ uldRemX2 f γ u t₀ t₁ (fun r ↦ x r ω) (fun r ↦ v r ω)) 2 P ∧
      lpNorm (fun ω ↦ uldRemX2 f γ u t₀ t₁ (fun r ↦ x r ω) (fun r ↦ v r ω)) 2 P ≤
        uldRemCX2 γ u M₁ * Real.sqrt d * (t₁ - t₀) ^ 3) ∧
    (MemLp (fun ω ↦ uldRemV2 f γ u t₀ t₁ (fun r ↦ x r ω) (fun r ↦ v r ω)) 2 P ∧
      lpNorm (fun ω ↦ uldRemV2 f γ u t₀ t₁ (fun r ↦ x r ω) (fun r ↦ v r ω)) 2 P ≤
        uldRemCV2 γ u M₁ M₂ * d * (t₁ - t₀) ^ 3) := by
  have hc := solvesULD_rem_congr ha2 hW.continuous_path hsol ht₀ hlt ht₁
  rw [hc.2.2.1, hc.2.2.2.1]
  exact Papers.arxiv_2508_16485.uld_remainder_strong_bounds_two
    ha1 ha2 ha3 hγ hu hW hz₀ hind ht₀ hlt

/-- `SolvesULD` form of `eq:ULD_remainder_strong_bounds_3`. -/
theorem SolvesULD.uld_remainder_strong_bounds_three {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {T : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ M₂ M₃ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    (ha3 : HasPotentialA3 M₂ f) (ha4 : HasPotentialA4 M₃ f)
    {γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)} {x v : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hsol : SolvesULD T f γ u W x₀ v₀ x v)
    (hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P)
    (hind : IndepFun (fun ω ↦ (x₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P)
    {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (hlt : t₀ ≤ t₁) (ht₁ : t₁ ≤ T) :
    (MemLp (fun ω ↦ uldRemX3 f γ u t₀ t₁ (fun r ↦ x r ω) (fun r ↦ v r ω)) 2 P ∧
      lpNorm (fun ω ↦ uldRemX3 f γ u t₀ t₁ (fun r ↦ x r ω) (fun r ↦ v r ω)) 2 P ≤
        uldRemCX3 γ u M₁ M₂ * d * (t₁ - t₀) ^ 4) ∧
    (MemLp (fun ω ↦ uldRemV3 f γ u t₀ t₁ (fun r ↦ x r ω) (fun r ↦ v r ω)) 2 P ∧
      lpNorm (fun ω ↦ uldRemV3 f γ u t₀ t₁ (fun r ↦ x r ω) (fun r ↦ v r ω)) 2 P ≤
        uldRemCV3 γ u M₁ M₂ M₃ * (d : ℝ) ^ (1.5 : ℝ) * (t₁ - t₀) ^ 4) := by
  have hc := solvesULD_rem_congr ha2 hW.continuous_path hsol ht₀ hlt ht₁
  rw [hc.2.2.2.2.1, hc.2.2.2.2.2]
  exact Papers.arxiv_2508_16485.uld_remainder_strong_bounds_three
    ha1 ha2 ha3 ha4 hγ hu hW hz₀ hind ht₀ hlt

/-- `SolvesULD` form of `eq:ULD_remainder_weak_bounds_1`. -/
theorem SolvesULD.uld_remainder_weak_bounds_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {T : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    {γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)} {x v : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hsol : SolvesULD T f γ u W x₀ v₀ x v)
    (hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P)
    (hind : IndepFun (fun ω ↦ (x₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P)
    {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (hlt : t₀ ≤ t₁) (ht₁ : t₁ ≤ T) :
    ‖∫ ω, uldRemX1 f γ u t₀ t₁ (fun r ↦ x r ω) (fun r ↦ v r ω) ∂P‖ ≤
      uldRemCX1 γ u M₁ * Real.sqrt d * (t₁ - t₀) ^ 2 ∧
    ‖∫ ω, uldRemV1 f γ u t₀ t₁ (fun r ↦ x r ω) (fun r ↦ v r ω) ∂P‖ ≤
      uldRemCV1 γ u M₁ * Real.sqrt d * (t₁ - t₀) ^ 2 := by
  have hc := solvesULD_rem_congr ha2 hW.continuous_path hsol ht₀ hlt ht₁
  rw [hc.1, hc.2.1]
  exact Papers.arxiv_2508_16485.uld_remainder_weak_bounds_one ha1 ha2 hγ hu hW hz₀ hind ht₀ hlt

/-- `SolvesULD` form of `eq:ULD_remainder_weak_bounds_2`. -/
theorem SolvesULD.uld_remainder_weak_bounds_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {T : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ M₂ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f) (ha3 : HasPotentialA3 M₂ f)
    {γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)} {x v : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hsol : SolvesULD T f γ u W x₀ v₀ x v)
    (hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P)
    (hind : IndepFun (fun ω ↦ (x₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P)
    {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (hlt : t₀ ≤ t₁) (ht₁ : t₁ ≤ T) :
    ‖∫ ω, uldRemX2 f γ u t₀ t₁ (fun r ↦ x r ω) (fun r ↦ v r ω) ∂P‖ ≤
      uldRemCX2 γ u M₁ * Real.sqrt d * (t₁ - t₀) ^ 3 ∧
    ‖∫ ω, uldRemV2 f γ u t₀ t₁ (fun r ↦ x r ω) (fun r ↦ v r ω) ∂P‖ ≤
      uldRemCV2 γ u M₁ M₂ * d * (t₁ - t₀) ^ 3 := by
  have hc := solvesULD_rem_congr ha2 hW.continuous_path hsol ht₀ hlt ht₁
  rw [hc.2.2.1, hc.2.2.2.1]
  exact Papers.arxiv_2508_16485.uld_remainder_weak_bounds_two
    ha1 ha2 ha3 hγ hu hW hz₀ hind ht₀ hlt

/-- `SolvesULD` form of `eq:ULD_remainder_weak_bounds_3`. -/
theorem SolvesULD.uld_remainder_weak_bounds_three {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {T : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ M₂ M₃ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    (ha3 : HasPotentialA3 M₂ f) (ha4 : HasPotentialA4 M₃ f)
    {γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)} {x v : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hsol : SolvesULD T f γ u W x₀ v₀ x v)
    (hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P)
    (hind : IndepFun (fun ω ↦ (x₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P)
    {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (hlt : t₀ ≤ t₁) (ht₁ : t₁ ≤ T) :
    ‖∫ ω, uldRemX3 f γ u t₀ t₁ (fun r ↦ x r ω) (fun r ↦ v r ω) ∂P‖ ≤
      uldRemCX3 γ u M₁ M₂ * d * (t₁ - t₀) ^ 4 ∧
    ‖∫ ω, uldRemV3 f γ u t₀ t₁ (fun r ↦ x r ω) (fun r ↦ v r ω) ∂P‖ ≤
      uldRemCV3 γ u M₁ M₂ M₃ * (d : ℝ) ^ (1.5 : ℝ) * (t₁ - t₀) ^ 4 := by
  have hc := solvesULD_rem_congr ha2 hW.continuous_path hsol ht₀ hlt ht₁
  rw [hc.2.2.2.2.1, hc.2.2.2.2.2]
  exact Papers.arxiv_2508_16485.uld_remainder_weak_bounds_three
    ha1 ha2 ha3 ha4 hγ hu hW hz₀ hind ht₀ hlt

end WeakAndSolvesULD

end Papers.arxiv_2508_16485

end
