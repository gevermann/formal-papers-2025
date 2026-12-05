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

public import Papers.arxiv_2508_16485.LocalOrder3Components
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.ConditionalExpectation

/-!
# Third-Order Local Error Bounds for QUICSORT

This module proves the order-3 one-step local strong `L_2`, weak expectation, filtered `L_2`
conditional weak, and joint phase-space error bounds (`thm:local_error_bounds`,
`thm:local_error_bounds_app`, `thm:conditional_local_error_bounds_app` in `arXiv:2508.16485v1`),
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2508.16485».local_error_bounds_three`: order-3 strong `L_2` and weak expectation
  bounds (`thm:local_error_bounds_app`).
* `Papers.«arxiv-2508.16485».conditional_local_error_bounds_three`: filtered order-3 conditional
  `L_2` weak bounds (`thm:conditional_local_error_bounds_app`).
* `Papers.«arxiv-2508.16485».local_error_phase_three`: joint phase-space order-3 local error
  bounds (`thm:local_error_bounds`).
* `Papers.«arxiv-2508.16485».SolvesULD.local_error_bounds_three`: `SolvesULD` specialization.

## Source correspondence

* `thm:local_error_bounds` (lines 473–478), `thm:local_error_bounds_app` (lines 1832–1896), and
  `thm:conditional_local_error_bounds_app` (lines 1915–1928) in `arXiv:2508.16485v1`.

## Formalization notes

* See `LocalError.lean` and `LocalOrder3Components.lean` (`γ^2 + u M_1` / `γ^2 + 2 u M_1` on
  lines 1879–1892, missing QUICSORT `L_3` term on line 1886, and `v_{r_2} = v_{t_0} +
  (v_{r_2} - v_{t_0})` centering split on lines 1860 & 1923).
-/

public section

noncomputable section

namespace Papers.arxiv_2508_16485

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators Topology

/-! ### Order-3 Velocity Strong Error Bounds -/

section OrderThreeVelocityStrong

private lemma filtered_vel_T3_strong_step {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ M₂ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    (ha3 : HasPotentialA3 M₂ f) {M₃ : ℝ} (ha4 : HasPotentialA4 M₃ f)
    {γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hx₀_g : Measurable x₀) (hv₀_g : Measurable v₀)
    (hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P)
    (hind : IndepFun (fun ω ↦ (x₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P)
    (t₀ : ℝ≥0) {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) {r₂ : ℝ} (hr₂ : r₂ ∈ Icc (t₀ : ℝ) t₁) :
    let h := t₁ - t₀
    let x := uldPos f γ u W x₀ v₀
    let v := uldVel f γ u W x₀ v₀
    let F3 : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
      ∫ r₃ in (t₀ : ℝ)..r₂, thirdDeriv f (x (t₀ : ℝ) ω) (v r₂ ω) (W r₃ ω - W (t₀ : ℝ) ω)
    MemLp F3 2 P ∧
      lpNorm F3 2 P ≤ (Real.sqrt 3 * M₂ * Real.sqrt u * d * Real.sqrt h) * (r₂ - t₀) := by
  intro h x v F3
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hh0 : 0 < h := sub_pos.mpr hlt
  have hM2 := ha3.nonneg
  have ht₀0 : (0 : ℝ) ≤ (t₀ : ℝ) := t₀.coe_nonneg
  have hsub : Icc (t₀ : ℝ) r₂ ⊆ Icc (t₀ : ℝ) t₁ := Icc_subset_Icc_right hr₂.2
  have hw_c : ∀ ω, ContinuousOn (fun r ↦ W r ω - W (t₀ : ℝ) ω) (Icc (t₀ : ℝ) r₂) := fun ω ↦
    ((hW.continuous_path ω).sub continuous_const).continuousOn
  have hx0_m : Measurable (x (t₀ : ℝ)) :=
    measurable_uldPos ha2 γ u hW.continuous_path (fun s ↦ hW.measurable_eval s) hx₀_g hv₀_g ht₀0
  have hv_r₂_m : Measurable (v r₂) :=
    measurable_uldVel ha2 γ u hW.continuous_path (fun s ↦ hW.measurable_eval s) hx₀_g hv₀_g
      (ht₀0.trans hr₂.1)
  have hv_mem4 : MemLp (v r₂) 4 P :=
    (uld_pos_grad_memLp ha1 ha2 hγ.le hu hW hz₀ hind (ht₀0.trans hr₂.1) (p := 2) (by omega)).1
  have hv_bd4 : lpNorm (v r₂) 4 P ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * (Real.sqrt u * Real.sqrt d) := by
    rw [← Real.sqrt_mul hu.le]
    exact global_lp_bounds_v_four ha1 ha2 hγ.le hu hW hz₀ hind (ht₀0.trans hr₂.1)
  have h_m : ∀ r₃ ∈ Icc (t₀ : ℝ) r₂,
      Measurable (fun ω ↦ thirdDeriv f (x (t₀ : ℝ) ω) (v r₂ ω) (W r₃ ω - W (t₀ : ℝ) ω)) :=
    fun r₃ hr₃ ↦ meas_thirdDeriv_apply ha4.continuous_thirdDeriv hx0_m
      hv_r₂_m (measurable_bmInc hW t₀ hr₃.1)
  have h_p : ∀ r₃ ∈ Icc (t₀ : ℝ) r₂,
      MemLp (fun ω ↦ thirdDeriv f (x (t₀ : ℝ) ω) (v r₂ ω) (W r₃ ω - W (t₀ : ℝ) ω)) 2 P ∧
      lpNorm (fun ω ↦ thirdDeriv f (x (t₀ : ℝ) ω) (v r₂ ω) (W r₃ ω - W (t₀ : ℝ) ω)) 2 P ≤
        Real.sqrt 3 * M₂ * Real.sqrt u * d * Real.sqrt h := fun r₃ hr₃ ↦ by
    have hw4 := memLp_bmInc_four hW t₀ hr₃.1
    have hw_bd : lpNorm (fun ω ↦ W r₃ ω - W (t₀ : ℝ) ω) 4 P ≤
        (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt d * Real.sqrt h :=
      hw4.2.trans (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (sub_le_sub_right (hsub hr₃).2 _)) (by positivity))
    have htd := lpNorm_thirdDeriv_L4_le ha3 ha4 hx0_m.aestronglyMeasurable
      hv_mem4 hw4.1 hv_bd4 hw_bd (by positivity)
    refine ⟨htd.1, htd.2.trans_eq ?_⟩
    calc M₂ * ((3 : ℝ) ^ (1 / 4 : ℝ) * (Real.sqrt u * Real.sqrt d)) *
          ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt d * Real.sqrt h)
        = ((3 : ℝ) ^ (1 / 4 : ℝ) * (3 : ℝ) ^ (1 / 4 : ℝ)) * M₂ * Real.sqrt u *
            (Real.sqrt d * Real.sqrt d) * Real.sqrt h := by ring
      _ = Real.sqrt 3 * M₂ * Real.sqrt u * d * Real.sqrt h := by
          rw [show (3 : ℝ) ^ (1 / 4 : ℝ) * (3 : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt 3 by
              rw [← Real.rpow_add (by norm_num), Real.sqrt_eq_rpow]; norm_num,
            Real.mul_self_sqrt (Nat.cast_nonneg d)]
  have hp := primitive_pow_bound hr₂.1 one_le_two ENNReal.ofNat_ne_top
    (fun ω ↦ (continuousOn_const.clm_apply continuousOn_const).clm_apply (hw_c ω))
    h_m (fun r₃ hr₃ ↦ (h_p r₃ hr₃).1) 0 (Real.sqrt 3 * M₂ * Real.sqrt u * d * Real.sqrt h)
    fun r₃ hr₃ ↦ by simpa using (h_p r₃ hr₃).2
  have hrm := right_mem_Icc.mpr hr₂.1
  exact ⟨hp.2.2.1 r₂ hrm, (hp.2.2.2 r₂ hrm).trans_eq (by norm_cast; ring)⟩

private lemma filtered_vel_strong_three {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ M₂ M₃ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    (ha3 : HasPotentialA3 M₂ f) (ha4 : HasPotentialA4 M₃ f)
    {γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsFilteredStandardBrownianVec ℱ W P)
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)} (hx₀ : Measurable[ℱ 0] x₀) (hv₀ : Measurable[ℱ 0] v₀)
    (hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P)
    (t₀ : ℝ≥0) {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) (hh1 : t₁ - t₀ ≤ 1) :
    let h := t₁ - t₀
    let x := uldPos f γ u W x₀ v₀
    let v := uldVel f γ u W x₀ v₀
    let Δ₃ := fun ω ↦ h ^ 3 • ((1 / 60 : ℝ) • bmH W (t₀ : ℝ) t₁ ω - bmM W (t₀ : ℝ) t₁ ω)
    let Lv := fun ω ↦ ((1 / 8 : ℝ) * h ^ 3) • bmW W (t₀ : ℝ) t₁ ω +
      ((1 / 3 : ℝ) * h ^ 3) • bmH W (t₀ : ℝ) t₁ ω + ((1 / 2 : ℝ) * h ^ 3) • bmK W (t₀ : ℝ) t₁ ω
    let T₁ := fun ω ↦
      -(γ * uldSigma γ u) • (γ ^ 2 • Δ₃ ω - (2 * u) • hessian f (x (t₀ : ℝ) ω) (Δ₃ ω))
    let T₂ := fun ω ↦ -(uldSigma γ u * u) • thirdDeriv f (x (t₀ : ℝ) ω) (v (t₀ : ℝ) ω) (Lv ω)
    let T₃ := fun ω ↦ (uldSigma γ u * u) •
      ∫ r₁ in (t₀ : ℝ)..t₁, ∫ r₂ in (t₀ : ℝ)..r₁, ∫ r₃ in (t₀ : ℝ)..r₂,
        thirdDeriv f (x (t₀ : ℝ) ω) (v r₂ ω) (W r₃ ω - W (t₀ : ℝ) ω)
    let T₄ := fun ω ↦ (uldSigma γ u * u) •
      ∫ r₁ in (t₀ : ℝ)..t₁, ∫ r₂ in (t₀ : ℝ)..r₁,
        thirdDeriv f (x (t₀ : ℝ) ω) (v (t₀ : ℝ) ω) ((r₂ - t₀) • (W r₂ ω - W (t₀ : ℝ) ω))
    let R_V := fun ω ↦ quicsortRemV3 f γ u h (x (t₀ : ℝ) ω) (v (t₀ : ℝ) ω)
        (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω) -
      uldRemV3 f γ u (t₀ : ℝ) t₁ (fun r ↦ x r ω) (fun r ↦ v r ω)
    let Vh := fun ω ↦ (quicsortNext f γ u h (x (t₀ : ℝ) ω) (v (t₀ : ℝ) ω)
      (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω)).2
    (MemLp T₁ 2 P ∧ MemLp T₂ 2 P ∧ MemLp T₃ 2 P ∧ MemLp T₄ 2 P ∧
      MemLp R_V 2 P ∧
      lpNorm R_V 2 P ≤ (quicsortRemCV3 γ u M₁ M₂ M₃ + uldRemCV3 γ u M₁ M₂ M₃) *
        (d : ℝ) ^ (1.5 : ℝ) * h ^ 4) ∧
    (MemLp (fun ω ↦ Vh ω - v t₁ ω) 2 P ∧
      lpNorm (fun ω ↦ Vh ω - v t₁ ω) 2 P ≤
        localStrongCV3 γ u M₁ M₂ M₃ * (d : ℝ) ^ (1.5 : ℝ) * h ^ (3.5 : ℝ)) := by
  intro h x v Δ₃ Lv T₁ T₂ T₃ T₄ R_V Vh
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hW' := hW.toIsStandardBrownianVec
  have hind := indepFun_init_of_filtered hW hx₀ hv₀
  have hh0 : 0 < h := sub_pos.mpr hlt
  have hσ : 0 ≤ uldSigma γ u := uldSigma_nonneg
  have hM1 : 0 ≤ M₁ := ha2.nonneg
  have hM2 : 0 ≤ M₂ := ha3.nonneg
  have ht₀0 : (0 : ℝ) ≤ (t₀ : ℝ) := t₀.coe_nonneg
  have hx₀_g : Measurable x₀ := hx₀.mono (ℱ.le 0) le_rfl
  have hv₀_g : Measurable v₀ := hv₀.mono (ℱ.le 0) le_rfl
  have hΔ₃_p := lpNorm_order3_bmDiff_le hW' t₀ hlt
  have hLv_p := lpNorm_order3_Lv_le hW' t₀ hlt
  have hv_c : ∀ ω, ContinuousOn (fun r ↦ v r ω) (Icc (t₀ : ℝ) t₁) := fun ω ↦
    (continuous_uldVel f γ u hW'.continuous_path x₀ v₀ ω).continuousOn
  have hw_c : ∀ ω, ContinuousOn (fun r ↦ W r ω - W (t₀ : ℝ) ω) (Icc (t₀ : ℝ) t₁) := fun ω ↦
    ((hW'.continuous_path ω).sub continuous_const).continuousOn
  have hv_m : ∀ r ∈ Icc (t₀ : ℝ) t₁, Measurable (v r) := fun r hr ↦
    measurable_uldVel ha2 γ u hW'.continuous_path (fun s ↦ hW'.measurable_eval s) hx₀_g hv₀_g
      (ht₀0.trans hr.1)
  have hw_m : ∀ r ∈ Icc (t₀ : ℝ) t₁, Measurable (fun ω ↦ W r ω - W (t₀ : ℝ) ω) := fun r hr ↦
    measurable_bmInc hW' t₀ hr.1
  have hx0_m : Measurable (x (t₀ : ℝ)) :=
    measurable_uldPos ha2 γ u hW'.continuous_path (fun s ↦ hW'.measurable_eval s) hx₀_g hv₀_g ht₀0
  have hv0_m : Measurable (v (t₀ : ℝ)) := hv_m _ (left_mem_Icc.mpr hlt.le)
  have hv_mem4 : MemLp (v (t₀ : ℝ)) 4 P :=
    (uld_pos_grad_memLp ha1 ha2 hγ.le hu hW' hz₀ hind ht₀0 (p := 2) (by omega)).1
  have hv_bd4 : lpNorm (v (t₀ : ℝ)) 4 P ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (u * d) :=
    global_lp_bounds_v_four ha1 ha2 hγ.le hu hW' hz₀ hind ht₀0
  have hw_mem4 : ∀ r ∈ Icc (t₀ : ℝ) t₁, MemLp (fun ω ↦ W r ω - W (t₀ : ℝ) ω) 4 P := fun r hr ↦
    (memLp_bmInc_four hW' t₀ hr.1).1
  have hw_bd4 : ∀ r ∈ Icc (t₀ : ℝ) t₁,
      lpNorm (fun ω ↦ W r ω - W (t₀ : ℝ) ω) 4 P ≤
        (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt d * Real.sqrt h := fun r hr ↦
    (memLp_bmInc_four hW' t₀ hr.1).2.trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (sub_le_sub_right hr.2 _)) (by positivity))
  have hΔ₃_m : Measurable Δ₃ :=
    (((measurable_bmH hW' t₀ hlt).const_smul (1 / 60 : ℝ)).sub
      (measurable_bmM hW' t₀ hlt)).const_smul (h ^ 3)
  have hHΔ₃_m : Measurable (fun ω ↦ hessian f (x (t₀ : ℝ) ω) (Δ₃ ω)) :=
    meas_hessian_apply ha3.continuous_hessian hx0_m hΔ₃_m
  obtain ⟨_, hqV⟩ :=
    quicsort_remainder_strong_bounds_three ha1 ha2 ha3 ha4 hγ hu hW' hz₀ hind ht₀0 hlt hh1
  obtain ⟨_, huV⟩ :=
    uld_remainder_strong_bounds_three ha1 ha2 ha3 ha4 hγ hu hW' hz₀ hind ht₀0 hlt.le
  have hRV_p : MemLp R_V 2 P ∧
      lpNorm R_V 2 P ≤ (quicsortRemCV3 γ u M₁ M₂ M₃ + uldRemCV3 γ u M₁ M₂ M₃) *
        (d : ℝ) ^ (1.5 : ℝ) * h ^ 4 := by
    have hsub := lpNorm_memLp_sub one_le_two hqV.1 huV.1 hqV.2 huV.2
    exact ⟨hsub.1, hsub.2.trans_eq (by ring)⟩
  have hT₁_p : MemLp T₁ 2 P ∧
      lpNorm T₁ 2 P ≤ γ * uldSigma γ u * (γ ^ 2 + 2 * u * M₁) *
        (d : ℝ) ^ (1.5 : ℝ) * h ^ (3.5 : ℝ) := by
    have hg := gamma_sq_sub_hessian_memLp ha1 ha2 ha3 (γ := γ) hu.le (by norm_num : (0 : ℝ) ≤ 2)
      (c := 2) hHΔ₃_m.aestronglyMeasurable hΔ₃_p.1 hΔ₃_p.2
    have hs := lpNorm_memLp_smul (-(γ * uldSigma γ u)) hg.1 hg.2
    rw [abs_neg, abs_of_nonneg (mul_nonneg hγ.le hσ)] at hs
    refine ⟨hs.1, hs.2.trans ?_⟩
    have hsd := sqrt_le_rpow_three_halves_nat d
    have h0 : 0 ≤ γ * uldSigma γ u * (γ ^ 2 + 2 * u * M₁) :=
      mul_nonneg (mul_nonneg hγ.le hσ) (by positivity)
    have h1 : 0 ≤ h ^ (3.5 : ℝ) := Real.rpow_nonneg hh0.le _
    calc γ * uldSigma γ u * ((γ ^ 2 + 2 * u * M₁) * (Real.sqrt d * h ^ (3.5 : ℝ)))
        = (γ * uldSigma γ u * (γ ^ 2 + 2 * u * M₁)) * Real.sqrt d * h ^ (3.5 : ℝ) := by ring
      _ ≤ (γ * uldSigma γ u * (γ ^ 2 + 2 * u * M₁)) * (d : ℝ) ^ (1.5 : ℝ) * h ^ (3.5 : ℝ) := by
          gcongr
      _ = γ * uldSigma γ u * (γ ^ 2 + 2 * u * M₁) * (d : ℝ) ^ (1.5 : ℝ) * h ^ (3.5 : ℝ) := by
          ring
  have hT₂_p : MemLp T₂ 2 P ∧
      lpNorm T₂ 2 P ≤ Real.sqrt 3 * uldSigma γ u * u * Real.sqrt u * M₂ *
        d * h ^ (3.5 : ℝ) := by
    have hv0_4 := hv_bd4
    rw [Real.sqrt_mul hu.le] at hv0_4
    have htd := lpNorm_thirdDeriv_L4_le ha3 ha4 hx0_m.aestronglyMeasurable
      hv_mem4 hLv_p.1 hv0_4 hLv_p.2 (by positivity)
    have hs := lpNorm_memLp_smul (-(uldSigma γ u * u)) htd.1 htd.2
    rw [abs_neg, abs_of_nonneg (mul_nonneg hσ hu.le)] at hs
    refine ⟨hs.1, hs.2.trans_eq ?_⟩
    calc uldSigma γ u * u *
          (M₂ * ((3 : ℝ) ^ (1 / 4 : ℝ) * (Real.sqrt u * Real.sqrt d)) *
            ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt d * h ^ (3.5 : ℝ)))
        = ((3 : ℝ) ^ (1 / 4 : ℝ) * (3 : ℝ) ^ (1 / 4 : ℝ)) * uldSigma γ u * u * Real.sqrt u *
            M₂ * (Real.sqrt d * Real.sqrt d) * h ^ (3.5 : ℝ) := by ring
      _ = Real.sqrt 3 * uldSigma γ u * u * Real.sqrt u * M₂ * d * h ^ (3.5 : ℝ) := by
          rw [show (3 : ℝ) ^ (1 / 4 : ℝ) * (3 : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt 3 by
              rw [← Real.rpow_add (by norm_num), Real.sqrt_eq_rpow]; norm_num,
            Real.mul_self_sqrt (Nat.cast_nonneg d)]
  have hT₃_p : MemLp T₃ 2 P ∧
      lpNorm T₃ 2 P ≤ (Real.sqrt 3 / 6) * uldSigma γ u * u * Real.sqrt u * M₂ *
        d * h ^ (3.5 : ℝ) := by
    let F3 : ℝ → Ω → EuclideanSpace ℝ (Fin d) := fun r₂ ω ↦
      ∫ r₃ in (t₀ : ℝ)..r₂, thirdDeriv f (x (t₀ : ℝ) ω) (v r₂ ω) (W r₃ ω - W (t₀ : ℝ) ω)
    have hF3_c : ∀ ω, ContinuousOn (fun r₂ ↦ F3 r₂ ω) (Icc (t₀ : ℝ) t₁) := fun ω ↦
      continuousOn_parametric_intervalIntegral_Icc hlt.le
        (((continuousOn_const.clm_apply
          ((hv_c ω).comp continuousOn_fst
            (fun _ (hp : _ ∈ Icc (t₀ : ℝ) t₁ ×ˢ Icc (t₀ : ℝ) t₁) ↦ hp.1))).clm_apply
          ((hw_c ω).comp continuousOn_snd
            (fun _ (hp : _ ∈ Icc (t₀ : ℝ) t₁ ×ˢ Icc (t₀ : ℝ) t₁) ↦ hp.2))))
    have hF3_m : ∀ r₂ ∈ Icc (t₀ : ℝ) t₁, Measurable (F3 r₂) := fun r₂ hr₂ ↦
      measurable_intervalIntegral_of_continuousOn_of_measurable hr₂.1
        (fun ω ↦ (continuousOn_const.clm_apply continuousOn_const).clm_apply
          ((hw_c ω).mono (Icc_subset_Icc_right hr₂.2)))
        fun r₃ hr₃ ↦ meas_thirdDeriv_apply ha4.continuous_thirdDeriv hx0_m
          (hv_m r₂ hr₂) (hw_m r₃ (Icc_subset_Icc_right hr₂.2 hr₃))
    let B₁ : ℝ := Real.sqrt 3 * M₂ * Real.sqrt u * d * Real.sqrt h
    have hF3_step :
        ∀ r₂ ∈ Icc (t₀ : ℝ) t₁, MemLp (F3 r₂) 2 P ∧ lpNorm (F3 r₂) 2 P ≤ B₁ * (r₂ - t₀) :=
      fun r₂ hr₂ ↦
        filtered_vel_T3_strong_step ha1 ha2 ha3 ha4 hγ hu hW' hx₀_g hv₀_g hz₀ hind t₀ hlt hr₂
    have h2 := primitive_pow_bound hlt.le one_le_two ENNReal.ofNat_ne_top hF3_c hF3_m
      (fun r₂ hr₂ ↦ (hF3_step r₂ hr₂).1) 1 B₁ fun r₂ hr₂ ↦ by simpa using (hF3_step r₂ hr₂).2
    have h1 := primitive_pow_bound hlt.le one_le_two ENNReal.ofNat_ne_top h2.1 h2.2.1 h2.2.2.1
      2 (B₁ / 2) fun r₁ hr₁ ↦ (h2.2.2.2 r₁ hr₁).trans_eq (by ring)
    have hrm := right_mem_Icc.mpr hlt.le
    have hs := lpNorm_memLp_smul (uldSigma γ u * u) (h1.2.2.1 t₁ hrm) (h1.2.2.2 t₁ hrm)
    rw [abs_of_nonneg (mul_nonneg hσ hu.le)] at hs
    refine ⟨hs.1, hs.2.trans_eq ?_⟩
    calc uldSigma γ u * u * (B₁ / 2 / ((2 : ℕ) + 1 : ℝ) * h ^ (2 + 1))
        = (Real.sqrt 3 / 6) * uldSigma γ u * u * Real.sqrt u * M₂ * d *
            (h ^ 3 * Real.sqrt h) := by dsimp only [B₁]; ring
      _ = (Real.sqrt 3 / 6) * uldSigma γ u * u * Real.sqrt u * M₂ * d * h ^ (3.5 : ℝ) := by
          rw [rpow_three_halves_real hh0.le]
  have hT₄_p : MemLp T₄ 2 P ∧
      lpNorm T₄ 2 P ≤ (Real.sqrt 3 / 2) * uldSigma γ u * u * Real.sqrt u * M₂ *
        d * h ^ (3.5 : ℝ) := by
    let F2 : ℝ → Ω → EuclideanSpace ℝ (Fin d) := fun r₂ ω ↦
      thirdDeriv f (x (t₀ : ℝ) ω) (v (t₀ : ℝ) ω) ((r₂ - t₀) • (W r₂ ω - W (t₀ : ℝ) ω))
    have hF2_c : ∀ ω, ContinuousOn (fun r₂ ↦ F2 r₂ ω) (Icc (t₀ : ℝ) t₁) := fun ω ↦
      (continuousOn_const.clm_apply continuousOn_const).clm_apply
        ((continuousOn_id.sub continuousOn_const).smul (hw_c ω))
    have hF2_m : ∀ r₂ ∈ Icc (t₀ : ℝ) t₁, Measurable (F2 r₂) := fun r₂ hr₂ ↦
      meas_thirdDeriv_apply ha4.continuous_thirdDeriv hx0_m hv0_m
        ((hw_m r₂ hr₂).const_smul (r₂ - t₀))
    have hF2_p : ∀ r₂ ∈ Icc (t₀ : ℝ) t₁, MemLp (F2 r₂) 2 P ∧
          lpNorm (F2 r₂) 2 P ≤ Real.sqrt 3 * M₂ * Real.sqrt u * d * h * Real.sqrt h :=
      fun r₂ hr₂ ↦ by
        have hv0 := hv_bd4
        rw [Real.sqrt_mul hu.le] at hv0
        have hsm := lpNorm_memLp_smul (r₂ - t₀) (hw_mem4 r₂ hr₂) (hw_bd4 r₂ hr₂)
        rw [abs_of_nonneg (sub_nonneg.mpr hr₂.1)] at hsm
        have hsm' : lpNorm (fun ω ↦ (r₂ - t₀) • (W r₂ ω - W (t₀ : ℝ) ω)) 4 P ≤
            (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt d * h * Real.sqrt h :=
          hsm.2.trans (by
            calc (r₂ - t₀) * ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt d * Real.sqrt h)
                ≤ h * ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt d * Real.sqrt h) := by
                  gcongr; exact sub_le_sub_right hr₂.2 _
              _ = (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt d * h * Real.sqrt h := by ring)
        have htd := lpNorm_thirdDeriv_L4_le ha3 ha4 hx0_m.aestronglyMeasurable
          hv_mem4 hsm.1 hv0 hsm' (by positivity)
        refine ⟨htd.1, htd.2.trans_eq ?_⟩
        calc M₂ * ((3 : ℝ) ^ (1 / 4 : ℝ) * (Real.sqrt u * Real.sqrt d)) *
              ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt d * h * Real.sqrt h)
            = ((3 : ℝ) ^ (1 / 4 : ℝ) * (3 : ℝ) ^ (1 / 4 : ℝ)) * M₂ * Real.sqrt u *
                (Real.sqrt d * Real.sqrt d) * h * Real.sqrt h := by ring
          _ = Real.sqrt 3 * M₂ * Real.sqrt u * d * h * Real.sqrt h := by
              rw [show (3 : ℝ) ^ (1 / 4 : ℝ) * (3 : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt 3 by
                  rw [← Real.rpow_add (by norm_num), Real.sqrt_eq_rpow]; norm_num,
                Real.mul_self_sqrt (Nat.cast_nonneg d)]
    have hi2 := iterated2_const_bound hlt.le one_le_two ENNReal.ofNat_ne_top hF2_c hF2_m
      (fun r₂ hr₂ ↦ (hF2_p r₂ hr₂).1) (Real.sqrt 3 * M₂ * Real.sqrt u * d * h * Real.sqrt h)
      fun r₂ hr₂ ↦ (hF2_p r₂ hr₂).2
    have hs := lpNorm_memLp_smul (uldSigma γ u * u) hi2.1 hi2.2
    rw [abs_of_nonneg (mul_nonneg hσ hu.le)] at hs
    refine ⟨hs.1, hs.2.trans_eq ?_⟩
    calc uldSigma γ u * u *
          ((1 / 2 : ℝ) * h ^ 2 * (Real.sqrt 3 * M₂ * Real.sqrt u * d * h * Real.sqrt h))
        = (Real.sqrt 3 / 2) * uldSigma γ u * u * Real.sqrt u * M₂ * d * (h ^ 3 * Real.sqrt h) := by
          ring
      _ = (Real.sqrt 3 / 2) * uldSigma γ u * u * Real.sqrt u * M₂ * d * h ^ (3.5 : ℝ) := by
          rw [rpow_three_halves_real hh0.le]
  have hV_eq : (fun ω ↦ Vh ω - v t₁ ω) = fun ω ↦ T₁ ω + T₂ ω + T₃ ω + T₄ ω + R_V ω := by
    funext ω
    dsimp only [Vh, x, v, T₁, T₂, T₃, T₄, R_V, Δ₃, Lv, h]
    have hq := quicsortVNext_brownian_taylor_three ha4 γ u hW' hlt
      (uldPos f γ u W x₀ v₀ t₀ ω) (uldVel f γ u W x₀ v₀ t₀ ω) ω
    have hu_exp := uldVel_expansion_3 ha2 ha3 ha4 γ u hW'.continuous_path x₀ v₀ ht₀0 hlt.le ω
    have h3 := bm_levy_space_time_three hW' hlt ω
    rw [quicsortNext_snd, hq, hu_exp, h3, ← uldSigma_eq_langevinSigma, bmW_eq]
    simp only [map_add, map_sub, map_smul, smul_add, smul_sub, smul_smul]
    module
  have hV_strong : MemLp (fun ω ↦ Vh ω - v t₁ ω) 2 P ∧
      lpNorm (fun ω ↦ Vh ω - v t₁ ω) 2 P ≤
        localStrongCV3 γ u M₁ M₂ M₃ * (d : ℝ) ^ (1.5 : ℝ) * h ^ (3.5 : ℝ) := by
    have h12 := lpNorm_memLp_add one_le_two hT₁_p.1 hT₂_p.1 hT₁_p.2 hT₂_p.2
    have h123 := lpNorm_memLp_add one_le_two h12.1 hT₃_p.1 h12.2 hT₃_p.2
    have h1234 := lpNorm_memLp_add one_le_two h123.1 hT₄_p.1 h123.2 hT₄_p.2
    have hh35 := h3_half_le_of_le_one hh0.le hh1
    have hcR : 0 ≤ quicsortRemCV3 γ u M₁ M₂ M₃ + uldRemCV3 γ u M₁ M₂ M₃ :=
      add_nonneg (quicsortRemCV3_pos hγ hu hM1 hM2 ha4.nonneg).le
        (uldRemCV3_pos hγ hu hM1 hM2 ha4.nonneg).le
    have hRV_35 : lpNorm R_V 2 P ≤
        (quicsortRemCV3 γ u M₁ M₂ M₃ + uldRemCV3 γ u M₁ M₂ M₃) *
          (d : ℝ) ^ (1.5 : ℝ) * h ^ (3.5 : ℝ) :=
      hRV_p.2.trans (mul_le_mul_of_nonneg_left hh35 (mul_nonneg hcR (by positivity)))
    have hcomb := lpNorm_memLp_add one_le_two h1234.1 hRV_p.1 h1234.2 hRV_35
    rw [← hV_eq] at hcomb
    refine ⟨hcomb.1, hcomb.2.trans ?_⟩
    have hcd := cast_le_rpow_three_halves_nat d
    have hrt3 : Real.sqrt 3 ≤ 9 / 5 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hsum_coeff : Real.sqrt 3 + Real.sqrt 3 / 6 + Real.sqrt 3 / 2 ≤ 3 := by linarith
    have hmid : (Real.sqrt 3 + Real.sqrt 3 / 6 + Real.sqrt 3 / 2) *
          (uldSigma γ u * u * Real.sqrt u * M₂) * d * h ^ (3.5 : ℝ) ≤
        3 * uldSigma γ u * u * Real.sqrt u * M₂ * (d : ℝ) ^ (1.5 : ℝ) * h ^ (3.5 : ℝ) := by
      have hp : 0 ≤ uldSigma γ u * u * Real.sqrt u * M₂ := by positivity
      have h0 : 0 ≤ h ^ (3.5 : ℝ) := Real.rpow_nonneg hh0.le _
      calc (Real.sqrt 3 + Real.sqrt 3 / 6 + Real.sqrt 3 / 2) *
            (uldSigma γ u * u * Real.sqrt u * M₂) * d * h ^ (3.5 : ℝ)
          ≤ 3 * (uldSigma γ u * u * Real.sqrt u * M₂) * (d : ℝ) ^ (1.5 : ℝ) * h ^ (3.5 : ℝ) := by
            gcongr
        _ = 3 * uldSigma γ u * u * Real.sqrt u * M₂ * (d : ℝ) ^ (1.5 : ℝ) * h ^ (3.5 : ℝ) := by
            ring
    rw [localStrongCV3_def]
    linarith
  exact ⟨⟨hT₁_p.1, hT₂_p.1, hT₃_p.1, hT₄_p.1, hRV_p.1, hRV_p.2⟩, hV_strong⟩

end OrderThreeVelocityStrong

/-! ### Order-3 Conditional Weak & Joint Phase-Space Bounds (`thm:local_error_bounds`,
    `thm:local_error_bounds_app`, `thm:conditional_local_error_bounds_app`) -/

section OrderThreeLocalBounds

private lemma condExp_order3_T3_ctr_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ M₂ M₃ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    (ha3 : HasPotentialA3 M₂ f) (ha4 : HasPotentialA4 M₃ f)
    {γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsFilteredStandardBrownianVec ℱ W P)
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)} (hx₀ : Measurable[ℱ 0] x₀) (hv₀ : Measurable[ℱ 0] v₀)
    (hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P)
    (t₀ : ℝ≥0) {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) :
    let x := uldPos f γ u W x₀ v₀
    let v := uldVel f γ u W x₀ v₀
    P[fun ω ↦ (uldSigma γ u * u) •
      ∫ r₁ in (t₀ : ℝ)..t₁, ∫ r₂ in (t₀ : ℝ)..r₁, ∫ r₃ in (t₀ : ℝ)..r₂,
        thirdDeriv f (x (t₀ : ℝ) ω) (v (t₀ : ℝ) ω) (W r₃ ω - W (t₀ : ℝ) ω) | ℱ t₀] =ᵐ[P] 0 := by
  intro x v
  have hW' := hW.toIsStandardBrownianVec
  have hind := indepFun_init_of_filtered hW hx₀ hv₀
  let h := t₁ - t₀
  have hh0 : 0 ≤ h := (sub_pos.mpr hlt).le
  have hM2 := ha3.nonneg
  have ht₀0 : (0 : ℝ) ≤ (t₀ : ℝ) := t₀.coe_nonneg
  have hx₀_g : Measurable x₀ := hx₀.mono (ℱ.le 0) le_rfl
  have hv₀_g : Measurable v₀ := hv₀.mono (ℱ.le 0) le_rfl
  have hx0_m : Measurable (x (t₀ : ℝ)) :=
    measurable_uldPos ha2 γ u hW'.continuous_path (fun s ↦ hW'.measurable_eval s) hx₀_g hv₀_g ht₀0
  have hv0_m : Measurable (v (t₀ : ℝ)) :=
    measurable_uldVel ha2 γ u hW'.continuous_path (fun s ↦ hW'.measurable_eval s) hx₀_g hv₀_g ht₀0
  have hv_mem4 : MemLp (v (t₀ : ℝ)) 4 P :=
    (uld_pos_grad_memLp ha1 ha2 hγ.le hu hW' hz₀ hind ht₀0 (p := 2) (by omega)).1
  have hv_bd4 : lpNorm (v (t₀ : ℝ)) 4 P ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * (Real.sqrt u * Real.sqrt d) := by
    rw [← Real.sqrt_mul hu.le]
    exact global_lp_bounds_v_four ha1 ha2 hγ.le hu hW' hz₀ hind ht₀0
  have hw_c : ∀ ω, ContinuousOn (fun r ↦ W r ω - W (t₀ : ℝ) ω) (Icc (t₀ : ℝ) t₁) := fun ω ↦
    ((hW'.continuous_path ω).sub continuous_const).continuousOn
  let G3 : ℝ → Ω → EuclideanSpace ℝ (Fin d) := fun r₃ ω ↦
    thirdDeriv f (x (t₀ : ℝ) ω) (v (t₀ : ℝ) ω) (W r₃ ω - W (t₀ : ℝ) ω)
  let B := Real.sqrt 3 * M₂ * Real.sqrt u * d * Real.sqrt h
  have hG3_c : ∀ ω, ContinuousOn (fun r₃ ↦ G3 r₃ ω) (Icc (t₀ : ℝ) t₁) := fun ω ↦
    (continuousOn_const.clm_apply continuousOn_const).clm_apply (hw_c ω)
  have hG3_m : ∀ r₃ ∈ Icc (t₀ : ℝ) t₁, Measurable (G3 r₃) := fun r₃ hr₃ ↦
    meas_thirdDeriv_apply ha4.continuous_thirdDeriv hx0_m hv0_m (measurable_bmInc hW' t₀ hr₃.1)
  have hG3_p : ∀ r₃ ∈ Icc (t₀ : ℝ) t₁, MemLp (G3 r₃) 2 P ∧ lpNorm (G3 r₃) 2 P ≤ B :=
    fun r₃ hr₃ ↦ by
      have hw4 := memLp_bmInc_four hW' t₀ hr₃.1
      have hw_bd : lpNorm (fun ω ↦ W r₃ ω - W (t₀ : ℝ) ω) 4 P ≤
          (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt d * Real.sqrt h :=
        hw4.2.trans (mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (sub_le_sub_right hr₃.2 _)) (by positivity))
      have htd := lpNorm_thirdDeriv_L4_le ha3 ha4 hx0_m.aestronglyMeasurable
        hv_mem4 hw4.1 hv_bd4 hw_bd (by positivity)
      refine ⟨htd.1, htd.2.trans_eq ?_⟩
      calc M₂ * ((3 : ℝ) ^ (1 / 4 : ℝ) * (Real.sqrt u * Real.sqrt d)) *
            ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt d * Real.sqrt h)
          = ((3 : ℝ) ^ (1 / 4 : ℝ) * (3 : ℝ) ^ (1 / 4 : ℝ)) * M₂ * Real.sqrt u *
              (Real.sqrt d * Real.sqrt d) * Real.sqrt h := by ring
        _ = B := by
            rw [show (3 : ℝ) ^ (1 / 4 : ℝ) * (3 : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt 3 by
                rw [← Real.rpow_add (by norm_num), Real.sqrt_eq_rpow]; norm_num,
              Real.mul_self_sqrt (Nat.cast_nonneg d)]
  have hG3_ce : ∀ r₃ ∈ Icc (t₀ : ℝ) t₁, P[G3 r₃ | ℱ t₀] =ᵐ[P] 0 := fun r₃ hr₃ ↦
    condExp_thirdDeriv_indep_eq_zero ha1 ha2 ha3 ha4 hγ.le hu hW hx₀ hv₀ hz₀ t₀
      (measurable_shift_bmInc W t₀ hr₃.1)
      ((memLp_bmInc_four hW' t₀ hr₃.1).1.mono_exponent (by norm_num))
      (integral_bmInc_eq_zero hW' t₀ hr₃.1)
  have hI1 := primitive_pow_bound hlt.le one_le_two ENNReal.ofNat_ne_top hG3_c hG3_m
    (fun r₃ hr₃ ↦ (hG3_p r₃ hr₃).1) 0 B (fun r₃ hr₃ ↦ by simpa using (hG3_p r₃ hr₃).2)
  have hI1_ce : ∀ r₂ ∈ Icc (t₀ : ℝ) t₁,
      P[fun ω ↦ ∫ r₃ in (t₀ : ℝ)..r₂, G3 r₃ ω | ℱ t₀] =ᵐ[P] 0 := fun r₂ hr₂ ↦ by
    have hsub : Icc (t₀ : ℝ) r₂ ⊆ Icc (t₀ : ℝ) t₁ := Icc_subset_Icc_right hr₂.2
    exact condExp_intervalIntegral_eq_zero (ℱ t₀) (ℱ.le t₀) hr₂.1
      (fun ω ↦ (hG3_c ω).mono hsub) (fun r₃ hr₃ ↦ hG3_m r₃ (hsub hr₃))
      (fun r₃ hr₃ ↦ (hG3_p r₃ (hsub hr₃)).1) (fun r₃ hr₃ ↦ (hG3_p r₃ (hsub hr₃)).2)
      (fun r₃ hr₃ ↦ hG3_ce r₃ (hsub hr₃))
  have hI2 := primitive_pow_bound hlt.le one_le_two ENNReal.ofNat_ne_top hI1.1 hI1.2.1 hI1.2.2.1
    1 B (fun r₂ hr₂ ↦ by simpa using (hI1.2.2.2 r₂ hr₂))
  have hI2_ce : ∀ r₁ ∈ Icc (t₀ : ℝ) t₁,
      P[fun ω ↦ ∫ r₂ in (t₀ : ℝ)..r₁, ∫ r₃ in (t₀ : ℝ)..r₂, G3 r₃ ω | ℱ t₀] =ᵐ[P] 0 :=
    fun r₁ hr₁ ↦ by
      have hsub : Icc (t₀ : ℝ) r₁ ⊆ Icc (t₀ : ℝ) t₁ := Icc_subset_Icc_right hr₁.2
      exact condExp_intervalIntegral_eq_zero (ℱ t₀) (ℱ.le t₀) hr₁.1
        (fun ω ↦ (hI1.1 ω).mono hsub) (fun r₂ hr₂ ↦ hI1.2.1 r₂ (hsub hr₂))
        (fun r₂ hr₂ ↦ hI1.2.2.1 r₂ (hsub hr₂))
        (fun r₂ hr₂ ↦ (hI1.2.2.2 r₂ (hsub hr₂)).trans (by
          have h1 : r₂ - t₀ ≤ h := sub_le_sub_right (hsub hr₂).2 _
          simpa using mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ B)))
        (fun r₂ hr₂ ↦ hI1_ce r₂ (hsub hr₂))
  have hI3_ce := condExp_intervalIntegral_eq_zero (ℱ t₀) (ℱ.le t₀) hlt.le hI2.1 hI2.2.1
    hI2.2.2.1 (fun r₁ hr₁ ↦ (hI2.2.2.2 r₁ hr₁).trans (by
      have h1 : (r₁ - t₀) ^ 2 ≤ h ^ 2 := by
        have := sub_le_sub_right hr₁.2 (t₀ : ℝ)
        have := sub_nonneg.mpr hr₁.1
        nlinarith
      have hB : 0 ≤ B := by positivity
      calc B / ((1 : ℕ) + 1 : ℝ) * (r₁ - t₀) ^ (1 + 1)
          ≤ B / 2 * h ^ 2 := by norm_num; nlinarith
        _ = (B / 2) * h ^ 2 := by ring)) hI2_ce
  have hsm := condExp_smul (μ := P) (uldSigma γ u * u)
    (fun ω ↦ ∫ r₁ in (t₀ : ℝ)..t₁, ∫ r₂ in (t₀ : ℝ)..r₁, ∫ r₃ in (t₀ : ℝ)..r₂, G3 r₃ ω) (ℱ t₀)
  refine hsm.trans ?_
  filter_upwards [hI3_ce] with ω hω
  simp [hω]

private lemma condExp_order3_T4_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ M₂ M₃ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    (ha3 : HasPotentialA3 M₂ f) (ha4 : HasPotentialA4 M₃ f)
    {γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsFilteredStandardBrownianVec ℱ W P)
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)} (hx₀ : Measurable[ℱ 0] x₀) (hv₀ : Measurable[ℱ 0] v₀)
    (hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P)
    (t₀ : ℝ≥0) {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) :
    let x := uldPos f γ u W x₀ v₀
    let v := uldVel f γ u W x₀ v₀
    P[fun ω ↦ (uldSigma γ u * u) •
      ∫ r₁ in (t₀ : ℝ)..t₁, ∫ r₂ in (t₀ : ℝ)..r₁,
        thirdDeriv f (x (t₀ : ℝ) ω) (v (t₀ : ℝ) ω)
          ((r₂ - t₀) • (W r₂ ω - W (t₀ : ℝ) ω)) | ℱ t₀] =ᵐ[P] 0 := by
  intro x v
  have hW' := hW.toIsStandardBrownianVec
  have hind := indepFun_init_of_filtered hW hx₀ hv₀
  let h := t₁ - t₀
  have hh0 : 0 ≤ h := (sub_pos.mpr hlt).le
  have hM2 := ha3.nonneg
  have ht₀0 : (0 : ℝ) ≤ (t₀ : ℝ) := t₀.coe_nonneg
  have hx₀_g : Measurable x₀ := hx₀.mono (ℱ.le 0) le_rfl
  have hv₀_g : Measurable v₀ := hv₀.mono (ℱ.le 0) le_rfl
  have hx0_m : Measurable (x (t₀ : ℝ)) :=
    measurable_uldPos ha2 γ u hW'.continuous_path (fun s ↦ hW'.measurable_eval s) hx₀_g hv₀_g ht₀0
  have hv0_m : Measurable (v (t₀ : ℝ)) :=
    measurable_uldVel ha2 γ u hW'.continuous_path (fun s ↦ hW'.measurable_eval s) hx₀_g hv₀_g ht₀0
  have hv_mem4 : MemLp (v (t₀ : ℝ)) 4 P :=
    (uld_pos_grad_memLp ha1 ha2 hγ.le hu hW' hz₀ hind ht₀0 (p := 2) (by omega)).1
  have hv_bd4 : lpNorm (v (t₀ : ℝ)) 4 P ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * (Real.sqrt u * Real.sqrt d) := by
    rw [← Real.sqrt_mul hu.le]
    exact global_lp_bounds_v_four ha1 ha2 hγ.le hu hW' hz₀ hind ht₀0
  have hw_c : ∀ ω, ContinuousOn (fun r ↦ W r ω - W (t₀ : ℝ) ω) (Icc (t₀ : ℝ) t₁) := fun ω ↦
    ((hW'.continuous_path ω).sub continuous_const).continuousOn
  let F2 : ℝ → Ω → EuclideanSpace ℝ (Fin d) := fun r₂ ω ↦
    thirdDeriv f (x (t₀ : ℝ) ω) (v (t₀ : ℝ) ω) ((r₂ - t₀) • (W r₂ ω - W (t₀ : ℝ) ω))
  let B := Real.sqrt 3 * M₂ * Real.sqrt u * d * h * Real.sqrt h
  have hF2_c : ∀ ω, ContinuousOn (fun r₂ ↦ F2 r₂ ω) (Icc (t₀ : ℝ) t₁) := fun ω ↦
    (continuousOn_const.clm_apply continuousOn_const).clm_apply
      ((continuousOn_id.sub continuousOn_const).smul (hw_c ω))
  have hF2_m : ∀ r₂ ∈ Icc (t₀ : ℝ) t₁, Measurable (F2 r₂) := fun r₂ hr₂ ↦
    meas_thirdDeriv_apply ha4.continuous_thirdDeriv hx0_m hv0_m
      ((measurable_bmInc hW' t₀ hr₂.1).const_smul (r₂ - t₀))
  have hF2_p : ∀ r₂ ∈ Icc (t₀ : ℝ) t₁, MemLp (F2 r₂) 2 P ∧ lpNorm (F2 r₂) 2 P ≤ B :=
    fun r₂ hr₂ ↦ by
      have hw4 := memLp_bmInc_four hW' t₀ hr₂.1
      have hw_bd : lpNorm (fun ω ↦ W r₂ ω - W (t₀ : ℝ) ω) 4 P ≤
          (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt d * Real.sqrt h :=
        hw4.2.trans (mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (sub_le_sub_right hr₂.2 _)) (by positivity))
      have hsm := lpNorm_memLp_smul (r₂ - t₀) hw4.1 hw_bd
      rw [abs_of_nonneg (sub_nonneg.mpr hr₂.1)] at hsm
      have hsm' : lpNorm (fun ω ↦ (r₂ - t₀) • (W r₂ ω - W (t₀ : ℝ) ω)) 4 P ≤
          (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt d * h * Real.sqrt h :=
        hsm.2.trans (by
          calc (r₂ - t₀) * ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt d * Real.sqrt h)
              ≤ h * ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt d * Real.sqrt h) := by
                gcongr; exact sub_le_sub_right hr₂.2 _
            _ = (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt d * h * Real.sqrt h := by ring)
      have htd := lpNorm_thirdDeriv_L4_le ha3 ha4 hx0_m.aestronglyMeasurable
        hv_mem4 hsm.1 hv_bd4 hsm' (by positivity)
      refine ⟨htd.1, htd.2.trans_eq ?_⟩
      calc M₂ * ((3 : ℝ) ^ (1 / 4 : ℝ) * (Real.sqrt u * Real.sqrt d)) *
            ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt d * h * Real.sqrt h)
          = ((3 : ℝ) ^ (1 / 4 : ℝ) * (3 : ℝ) ^ (1 / 4 : ℝ)) * M₂ * Real.sqrt u *
              (Real.sqrt d * Real.sqrt d) * h * Real.sqrt h := by ring
        _ = B := by
            rw [show (3 : ℝ) ^ (1 / 4 : ℝ) * (3 : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt 3 by
                rw [← Real.rpow_add (by norm_num), Real.sqrt_eq_rpow]; norm_num,
              Real.mul_self_sqrt (Nat.cast_nonneg d)]
  have hF2_ce : ∀ r₂ ∈ Icc (t₀ : ℝ) t₁, P[F2 r₂ | ℱ t₀] =ᵐ[P] 0 := fun r₂ hr₂ ↦ by
    have hm_inc := (measurable_shift_bmInc W t₀ hr₂.1).const_smul (r₂ - t₀)
    have hmem_inc : MemLp (fun ω ↦ (r₂ - t₀) • (W r₂ ω - W (t₀ : ℝ) ω)) 2 P :=
      ((memLp_bmInc_four hW' t₀ hr₂.1).1.const_smul (r₂ - t₀)).mono_exponent (by norm_num)
    have hint_inc : ∫ ω, (r₂ - t₀) • (W r₂ ω - W (t₀ : ℝ) ω) ∂P = 0 := by
      rw [integral_smul, integral_bmInc_eq_zero hW' t₀ hr₂.1, smul_zero]
    exact condExp_thirdDeriv_indep_eq_zero ha1 ha2 ha3 ha4 hγ.le hu hW hx₀ hv₀ hz₀ t₀
      hm_inc hmem_inc hint_inc
  have hJ1 := primitive_pow_bound hlt.le one_le_two ENNReal.ofNat_ne_top hF2_c hF2_m
    (fun r₂ hr₂ ↦ (hF2_p r₂ hr₂).1) 0 B (fun r₂ hr₂ ↦ by simpa using (hF2_p r₂ hr₂).2)
  have hJ1_ce : ∀ r₁ ∈ Icc (t₀ : ℝ) t₁,
      P[fun ω ↦ ∫ r₂ in (t₀ : ℝ)..r₁, F2 r₂ ω | ℱ t₀] =ᵐ[P] 0 := fun r₁ hr₁ ↦ by
    have hsub : Icc (t₀ : ℝ) r₁ ⊆ Icc (t₀ : ℝ) t₁ := Icc_subset_Icc_right hr₁.2
    exact condExp_intervalIntegral_eq_zero (ℱ t₀) (ℱ.le t₀) hr₁.1
      (fun ω ↦ (hF2_c ω).mono hsub) (fun r₂ hr₂ ↦ hF2_m r₂ (hsub hr₂))
      (fun r₂ hr₂ ↦ (hF2_p r₂ (hsub hr₂)).1) (fun r₂ hr₂ ↦ (hF2_p r₂ (hsub hr₂)).2)
      (fun r₂ hr₂ ↦ hF2_ce r₂ (hsub hr₂))
  have hJ2_ce := condExp_intervalIntegral_eq_zero (ℱ t₀) (ℱ.le t₀) hlt.le hJ1.1 hJ1.2.1
    hJ1.2.2.1 (fun r₁ hr₁ ↦ (hJ1.2.2.2 r₁ hr₁).trans (by
      have h1 : r₁ - t₀ ≤ h := sub_le_sub_right hr₁.2 _
      simpa using mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ B))) hJ1_ce
  have hsm := condExp_smul (μ := P) (uldSigma γ u * u)
    (fun ω ↦ ∫ r₁ in (t₀ : ℝ)..t₁, ∫ r₂ in (t₀ : ℝ)..r₁, F2 r₂ ω) (ℱ t₀)
  refine hsm.trans ?_
  filter_upwards [hJ2_ce] with ω hω
  simp [hω]

private lemma filtered_vel_cweak_three {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ M₂ M₃ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    (ha3 : HasPotentialA3 M₂ f) (ha4 : HasPotentialA4 M₃ f)
    {γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsFilteredStandardBrownianVec ℱ W P)
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)} (hx₀ : Measurable[ℱ 0] x₀) (hv₀ : Measurable[ℱ 0] v₀)
    (hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P)
    (t₀ : ℝ≥0) {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) (hh1 : t₁ - t₀ ≤ 1) :
    let h := t₁ - t₀
    let Vh := fun ω ↦ (quicsortNext f γ u h (uldPos f γ u W x₀ v₀ t₀ ω)
      (uldVel f γ u W x₀ v₀ t₀ ω) (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω)).2
    (MemLp P[fun ω ↦ Vh ω - uldVel f γ u W x₀ v₀ t₁ ω | ℱ t₀] 2 P ∧
      lpNorm P[fun ω ↦ Vh ω - uldVel f γ u W x₀ v₀ t₁ ω | ℱ t₀] 2 P ≤
        localWeakCV3 γ u M₁ M₂ M₃ * (d : ℝ) ^ (1.5 : ℝ) * h ^ 4) ∧
    ‖∫ ω, (Vh ω - uldVel f γ u W x₀ v₀ t₁ ω) ∂P‖ ≤
      localWeakCV3 γ u M₁ M₂ M₃ * (d : ℝ) ^ (1.5 : ℝ) * h ^ 4 := by
  intro h Vh
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hW' := hW.toIsStandardBrownianVec
  have ht₀0 : (0 : ℝ) ≤ (t₀ : ℝ) := t₀.coe_nonneg
  let x := uldPos f γ u W x₀ v₀
  let v := uldVel f γ u W x₀ v₀
  let Δ₃ : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
    h ^ 3 • ((1 / 60 : ℝ) • bmH W (t₀ : ℝ) t₁ ω - bmM W (t₀ : ℝ) t₁ ω)
  let Lv : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
    ((1 / 8 : ℝ) * h ^ 3) • bmW W (t₀ : ℝ) t₁ ω +
      ((1 / 3 : ℝ) * h ^ 3) • bmH W (t₀ : ℝ) t₁ ω +
      ((1 / 2 : ℝ) * h ^ 3) • bmK W (t₀ : ℝ) t₁ ω
  let T₁ := fun ω ↦
    -(γ * uldSigma γ u) • (γ ^ 2 • Δ₃ ω - (2 * u) • hessian f (x (t₀ : ℝ) ω) (Δ₃ ω))
  let T₂ := fun ω ↦ -(uldSigma γ u * u) • thirdDeriv f (x (t₀ : ℝ) ω) (v (t₀ : ℝ) ω) (Lv ω)
  let T₃ := fun ω ↦ (uldSigma γ u * u) •
    ∫ r₁ in (t₀ : ℝ)..t₁, ∫ r₂ in (t₀ : ℝ)..r₁, ∫ r₃ in (t₀ : ℝ)..r₂,
      thirdDeriv f (x (t₀ : ℝ) ω) (v r₂ ω) (W r₃ ω - W (t₀ : ℝ) ω)
  let T₃_ctr := fun ω ↦ (uldSigma γ u * u) •
    ∫ r₁ in (t₀ : ℝ)..t₁, ∫ r₂ in (t₀ : ℝ)..r₁, ∫ r₃ in (t₀ : ℝ)..r₂,
      thirdDeriv f (x (t₀ : ℝ) ω) (v (t₀ : ℝ) ω) (W r₃ ω - W (t₀ : ℝ) ω)
  let T₃_res := fun ω ↦ (uldSigma γ u * u) •
    ∫ r₁ in (t₀ : ℝ)..t₁, ∫ r₂ in (t₀ : ℝ)..r₁, ∫ r₃ in (t₀ : ℝ)..r₂,
      thirdDeriv f (x (t₀ : ℝ) ω) (v r₂ ω - v (t₀ : ℝ) ω) (W r₃ ω - W (t₀ : ℝ) ω)
  let T₄ := fun ω ↦ (uldSigma γ u * u) •
    ∫ r₁ in (t₀ : ℝ)..t₁, ∫ r₂ in (t₀ : ℝ)..r₁,
      thirdDeriv f (x (t₀ : ℝ) ω) (v (t₀ : ℝ) ω) ((r₂ - t₀) • (W r₂ ω - W (t₀ : ℝ) ω))
  let R_V := fun ω ↦ quicsortRemV3 f γ u h (x (t₀ : ℝ) ω) (v (t₀ : ℝ) ω)
      (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω) -
    uldRemV3 f γ u (t₀ : ℝ) t₁ (fun r ↦ x r ω) (fun r ↦ v r ω)
  obtain ⟨⟨hT₁_m, hT₂_m, hT₃_m, hT₄_m, hRV_m, hRV_bd⟩, _⟩ :=
    filtered_vel_strong_three ha1 ha2 ha3 ha4 hγ hu hW hx₀ hv₀ hz₀ t₀ hlt hh1
  obtain ⟨hT₃_split, hT₃_res_p⟩ :=
    filtered_vel_T3_res_three ha1 ha2 ha3 ha4 hγ hu hW hx₀ hv₀ hz₀ t₀ hlt hh1
  have hT₃_split' : T₃ = fun ω ↦ T₃_ctr ω + T₃_res ω := by
    simpa only [T₃, T₃_ctr, T₃_res, x, v] using hT₃_split
  have hT₃_ctr_mem : MemLp T₃_ctr 2 P := by
    have heq : T₃_ctr = fun ω ↦ T₃ ω - T₃_res ω := funext fun ω ↦ by rw [hT₃_split']; module
    rw [heq]; exact hT₃_m.sub hT₃_res_p.1
  have hT₁_ce : P[T₁ | ℱ t₀] =ᵐ[P] 0 := by
    simpa only [T₁, Δ₃, h] using
      condExp_order3_hessDiff_eq_zero ha1 ha2 ha3 hW hx₀ hv₀ t₀ hlt (-(γ * uldSigma γ u)) 2
  have hT₂_ce : P[T₂ | ℱ t₀] =ᵐ[P] 0 := by
    have hLv_m : Measurable[MeasurableSpace.comap
        (fun ω (s : ℝ≥0) ↦ W (t₀ + s : ℝ) ω - W t₀ ω) inferInstance] Lv := by
      have h0 : bmW W (t₀ : ℝ) t₁ = bmVec 0 W (t₀ : ℝ) t₁ :=
        funext fun ω ↦ (bmVec_zero W t₀ t₁ ω).symm
      have h1 : bmH W (t₀ : ℝ) t₁ = bmVec 1 W (t₀ : ℝ) t₁ :=
        funext fun ω ↦ (bmVec_one W t₀ t₁ ω).symm
      have h2 : bmK W (t₀ : ℝ) t₁ = bmVec 2 W (t₀ : ℝ) t₁ :=
        funext fun ω ↦ (bmVec_two W t₀ t₁ ω).symm
      dsimp only [Lv]
      rw [h0, h1, h2]
      exact (((measurable_shift_bmVec hW' t₀ hlt 0).const_smul ((1 / 8 : ℝ) * h ^ 3)).add
        ((measurable_shift_bmVec hW' t₀ hlt 1).const_smul ((1 / 3 : ℝ) * h ^ 3))).add
        ((measurable_shift_bmVec hW' t₀ hlt 2).const_smul ((1 / 2 : ℝ) * h ^ 3))
    have hLv_mem2 : MemLp Lv 2 P :=
      (lpNorm_order3_Lv_le hW' t₀ hlt).1.mono_exponent (by norm_num)
    have hLv_int0 : ∫ ω, Lv ω ∂P = 0 := by
      have i0 : Integrable (fun ω ↦ ((1 / 8 : ℝ) * h ^ 3) • bmW W (t₀ : ℝ) t₁ ω) P :=
        ((memLp_bmW hW' t₀ hlt 2).integrable one_le_two).smul ((1 / 8 : ℝ) * h ^ 3)
      have i1 : Integrable (fun ω ↦ ((1 / 3 : ℝ) * h ^ 3) • bmH W (t₀ : ℝ) t₁ ω) P :=
        ((memLp_bmH hW' t₀ hlt 2).integrable one_le_two).smul ((1 / 3 : ℝ) * h ^ 3)
      have i01 : Integrable (fun ω ↦ ((1 / 8 : ℝ) * h ^ 3) • bmW W (t₀ : ℝ) t₁ ω +
          ((1 / 3 : ℝ) * h ^ 3) • bmH W (t₀ : ℝ) t₁ ω) P := i0.add i1
      have i2 : Integrable (fun ω ↦ ((1 / 2 : ℝ) * h ^ 3) • bmK W (t₀ : ℝ) t₁ ω) P :=
        ((memLp_bmK hW' t₀ hlt 2).integrable one_le_two).smul ((1 / 2 : ℝ) * h ^ 3)
      have hbm0 : bmW W (t₀ : ℝ) t₁ = bmVec 0 W (t₀ : ℝ) t₁ :=
        funext fun ω ↦ (bmVec_zero W t₀ t₁ ω).symm
      have hbm1 : bmH W (t₀ : ℝ) t₁ = bmVec 1 W (t₀ : ℝ) t₁ :=
        funext fun ω ↦ (bmVec_one W t₀ t₁ ω).symm
      have hbm2 : bmK W (t₀ : ℝ) t₁ = bmVec 2 W (t₀ : ℝ) t₁ :=
        funext fun ω ↦ (bmVec_two W t₀ t₁ ω).symm
      dsimp only [Lv]
      rw [integral_add i01 i2, integral_add i0 i1, integral_smul, integral_smul,
        integral_smul, hbm0, hbm1, hbm2, integral_bmVec_eq_zero hW' t₀ hlt 0,
        integral_bmVec_eq_zero hW' t₀ hlt 1, integral_bmVec_eq_zero hW' t₀ hlt 2]
      simp
    have hce := condExp_thirdDeriv_indep_eq_zero ha1 ha2 ha3 ha4 hγ.le hu hW hx₀ hv₀ hz₀ t₀
      hLv_m hLv_mem2 hLv_int0
    have hsm := condExp_smul (μ := P) (-(uldSigma γ u * u))
      (fun ω ↦ thirdDeriv f (x (t₀ : ℝ) ω) (v (t₀ : ℝ) ω) (Lv ω)) (ℱ t₀)
    dsimp only [x, v] at hsm
    refine hsm.trans ?_
    filter_upwards [hce] with ω hω
    simp only [Pi.smul_apply, Pi.zero_apply, hω, smul_zero]
  have hT₃_ctr_ce : P[T₃_ctr | ℱ t₀] =ᵐ[P] 0 :=
    condExp_order3_T3_ctr_eq_zero ha1 ha2 ha3 ha4 hγ hu hW hx₀ hv₀ hz₀ t₀ hlt
  have hT₄_ce : P[T₄ | ℱ t₀] =ᵐ[P] 0 :=
    condExp_order3_T4_eq_zero ha1 ha2 ha3 ha4 hγ hu hW hx₀ hv₀ hz₀ t₀ hlt
  let V_zero : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ T₁ ω + T₂ ω + T₃_ctr ω + T₄ ω
  let V_rem : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ T₃_res ω + R_V ω
  have hVz_mem : MemLp V_zero 2 P := ((hT₁_m.add hT₂_m).add hT₃_ctr_mem).add hT₄_m
  have hVr_p : MemLp V_rem 2 P ∧
      lpNorm V_rem 2 P ≤ localWeakCV3 γ u M₁ M₂ M₃ * (d : ℝ) ^ (1.5 : ℝ) * h ^ 4 := by
    have hadd := lpNorm_memLp_add one_le_two hT₃_res_p.1 hRV_m hT₃_res_p.2 hRV_bd
    exact ⟨hadd.1, hadd.2.trans_eq (by rw [localWeakCV3_def]; ring)⟩
  have hV_split : (fun ω ↦ Vh ω - v t₁ ω) = fun ω ↦ V_zero ω + V_rem ω := by
    funext ω
    have hq := quicsortVNext_brownian_taylor_three ha4 γ u hW' hlt
      (uldPos f γ u W x₀ v₀ t₀ ω) (uldVel f γ u W x₀ v₀ t₀ ω) ω
    have hu_exp := uldVel_expansion_3 ha2 ha3 ha4 γ u hW'.continuous_path x₀ v₀ ht₀0 hlt.le ω
    have h3 := bm_levy_space_time_three hW' hlt ω
    have hT3w := congr_fun hT₃_split' ω
    have hreord : V_zero ω + V_rem ω = T₁ ω + T₂ ω + (T₃_ctr ω + T₃_res ω) + T₄ ω + R_V ω := by
      dsimp only [V_zero, V_rem]; abel
    rw [hreord, ← hT3w]
    dsimp only [Vh, x, v, T₁, T₂, T₃, T₄, R_V, Δ₃, Lv, h]
    rw [quicsortNext_snd, hq, hu_exp, h3, ← uldSigma_eq_langevinSigma, bmW_eq]
    simp only [map_add, map_sub, map_smul, smul_add, smul_sub, smul_smul]
    module
  have hVz_ce : P[V_zero | ℱ t₀] =ᵐ[P] 0 := by
    have i1 := hT₁_m.integrable one_le_two
    have i2 := hT₂_m.integrable one_le_two
    have i3 := hT₃_ctr_mem.integrable one_le_two
    have i4 := hT₄_m.integrable one_le_two
    have c123 := condExp_add ((i1.add i2).add i3) i4 (ℱ t₀)
    have c12 := condExp_add (i1.add i2) i3 (ℱ t₀)
    have c1 := condExp_add i1 i2 (ℱ t₀)
    filter_upwards [c123, c12, c1, hT₁_ce, hT₂_ce, hT₃_ctr_ce, hT₄_ce] with ω
      h123 h12 h1 a1 a2 a3 a4
    change P[T₁ + T₂ + T₃_ctr + T₄ | ℱ t₀] ω = (0 : Ω → EuclideanSpace ℝ (Fin d)) ω
    rw [h123, Pi.add_apply, h12, Pi.add_apply, h1, Pi.add_apply, a1, a2, a3, a4]
    simp
  have hV_ce_eq : P[fun ω ↦ Vh ω - v t₁ ω | ℱ t₀] =ᵐ[P] P[V_rem | ℱ t₀] := by
    rw [hV_split]
    refine (condExp_add (hVz_mem.integrable one_le_two) (hVr_p.1.integrable one_le_two)
      (ℱ t₀)).trans ?_
    filter_upwards [hVz_ce] with ω hω
    simp [hω]
  have hV_cweak : MemLp P[fun ω ↦ Vh ω - v t₁ ω | ℱ t₀] 2 P ∧
      lpNorm P[fun ω ↦ Vh ω - v t₁ ω | ℱ t₀] 2 P ≤
        localWeakCV3 γ u M₁ M₂ M₃ * (d : ℝ) ^ (1.5 : ℝ) * h ^ 4 := by
    have hR := hVr_p.1.condExp one_le_two (m := ℱ t₀)
    have hR_bd := (hVr_p.1.lpNorm_condExp_le_lpNorm one_le_two (m := ℱ t₀)).trans hVr_p.2
    refine ⟨hR.ae_eq hV_ce_eq.symm, ?_⟩
    rwa [show lpNorm P[fun ω ↦ Vh ω - v t₁ ω | ℱ t₀] 2 P = lpNorm P[V_rem | ℱ t₀] 2 P by
      simp only [lpNorm, eLpNorm_congr_ae hV_ce_eq]]
  have hV_weak : ‖∫ ω, (Vh ω - v t₁ ω) ∂P‖ ≤
      localWeakCV3 γ u M₁ M₂ M₃ * (d : ℝ) ^ (1.5 : ℝ) * h ^ 4 := by
    rw [← integral_condExp (ℱ.le t₀)]
    exact (norm_integral_le_lpNorm_two hV_cweak.1).trans hV_cweak.2
  exact ⟨hV_cweak, hV_weak⟩

private lemma filtered_local_error_bounds_three {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ M₂ M₃ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    (ha3 : HasPotentialA3 M₂ f) (ha4 : HasPotentialA4 M₃ f)
    {γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsFilteredStandardBrownianVec ℱ W P)
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)} (hx₀ : Measurable[ℱ 0] x₀) (hv₀ : Measurable[ℱ 0] v₀)
    (hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P)
    (t₀ : ℝ≥0) {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) (hh1 : t₁ - t₀ ≤ 1) :
    let h := t₁ - t₀
    let Xh := fun ω ↦ (quicsortNext f γ u h (uldPos f γ u W x₀ v₀ t₀ ω)
      (uldVel f γ u W x₀ v₀ t₀ ω) (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω)).1
    let Vh := fun ω ↦ (quicsortNext f γ u h (uldPos f γ u W x₀ v₀ t₀ ω)
      (uldVel f γ u W x₀ v₀ t₀ ω) (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω)).2
    (MemLp (fun ω ↦ Xh ω - uldPos f γ u W x₀ v₀ t₁ ω) 2 P ∧
      lpNorm (fun ω ↦ Xh ω - uldPos f γ u W x₀ v₀ t₁ ω) 2 P ≤
        localStrongCX3 γ u M₁ M₂ * d * h ^ (3.5 : ℝ)) ∧
    (MemLp (fun ω ↦ Vh ω - uldVel f γ u W x₀ v₀ t₁ ω) 2 P ∧
      lpNorm (fun ω ↦ Vh ω - uldVel f γ u W x₀ v₀ t₁ ω) 2 P ≤
        localStrongCV3 γ u M₁ M₂ M₃ * (d : ℝ) ^ (1.5 : ℝ) * h ^ (3.5 : ℝ)) ∧
    (MemLp P[fun ω ↦ Xh ω - uldPos f γ u W x₀ v₀ t₁ ω | ℱ t₀] 2 P ∧
      lpNorm P[fun ω ↦ Xh ω - uldPos f γ u W x₀ v₀ t₁ ω | ℱ t₀] 2 P ≤
        localWeakCX3 γ u M₁ M₂ * d * h ^ 4) ∧
    (MemLp P[fun ω ↦ Vh ω - uldVel f γ u W x₀ v₀ t₁ ω | ℱ t₀] 2 P ∧
      lpNorm P[fun ω ↦ Vh ω - uldVel f γ u W x₀ v₀ t₁ ω | ℱ t₀] 2 P ≤
        localWeakCV3 γ u M₁ M₂ M₃ * (d : ℝ) ^ (1.5 : ℝ) * h ^ 4) ∧
    ‖∫ ω, (Xh ω - uldPos f γ u W x₀ v₀ t₁ ω) ∂P‖ ≤ localWeakCX3 γ u M₁ M₂ * d * h ^ 4 ∧
    ‖∫ ω, (Vh ω - uldVel f γ u W x₀ v₀ t₁ ω) ∂P‖ ≤
      localWeakCV3 γ u M₁ M₂ M₃ * (d : ℝ) ^ (1.5 : ℝ) * h ^ 4 := by
  obtain ⟨hsX, hcX, hwX⟩ :=
    filtered_pos_three ha1 ha2 ha3 ha4 hγ hu hW hx₀ hv₀ hz₀ t₀ hlt hh1
  obtain ⟨_, hsV⟩ :=
    filtered_vel_strong_three ha1 ha2 ha3 ha4 hγ hu hW hx₀ hv₀ hz₀ t₀ hlt hh1
  obtain ⟨hcV, hwV⟩ :=
    filtered_vel_cweak_three ha1 ha2 ha3 ha4 hγ hu hW hx₀ hv₀ hz₀ t₀ hlt hh1
  exact ⟨hsX, hsV, hcX, hcV, hwX, hwV⟩

/-- Third-order one-step position and momentum local strong and weak error bounds
(`eq:position_momentum_strong_error_bounds_3`, `eq:position_momentum_weak_error_bounds_3`). -/
theorem local_error_bounds_three {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ M₂ M₃ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    (ha3 : HasPotentialA3 M₂ f) (ha4 : HasPotentialA4 M₃ f)
    {γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P)
    (hind : IndepFun (fun ω ↦ (x₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P)
    {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (hlt : t₀ < t₁) (hh1 : t₁ - t₀ ≤ 1) :
    let h := t₁ - t₀
    let Xh := fun ω ↦ (quicsortNext f γ u h (uldPos f γ u W x₀ v₀ t₀ ω)
      (uldVel f γ u W x₀ v₀ t₀ ω) (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω)).1
    let Vh := fun ω ↦ (quicsortNext f γ u h (uldPos f γ u W x₀ v₀ t₀ ω)
      (uldVel f γ u W x₀ v₀ t₀ ω) (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω)).2
    (MemLp (fun ω ↦ Xh ω - uldPos f γ u W x₀ v₀ t₁ ω) 2 P ∧
      lpNorm (fun ω ↦ Xh ω - uldPos f γ u W x₀ v₀ t₁ ω) 2 P ≤
        localStrongCX3 γ u M₁ M₂ * d * h ^ (3.5 : ℝ)) ∧
    (MemLp (fun ω ↦ Vh ω - uldVel f γ u W x₀ v₀ t₁ ω) 2 P ∧
      lpNorm (fun ω ↦ Vh ω - uldVel f γ u W x₀ v₀ t₁ ω) 2 P ≤
        localStrongCV3 γ u M₁ M₂ M₃ * (d : ℝ) ^ (1.5 : ℝ) * h ^ (3.5 : ℝ)) ∧
    ‖∫ ω, (Xh ω - uldPos f γ u W x₀ v₀ t₁ ω) ∂P‖ ≤ localWeakCX3 γ u M₁ M₂ * d * h ^ 4 ∧
    ‖∫ ω, (Vh ω - uldVel f γ u W x₀ v₀ t₁ ω) ∂P‖ ≤
      localWeakCV3 γ u M₁ M₂ M₃ * (d : ℝ) ^ (1.5 : ℝ) * h ^ 4 := by
  intro h Xh Vh
  obtain ⟨x₀', v₀', hx₀', hv₀', hz₀', hind', hae⟩ :=
    exists_measurable_uld_version (γ := γ) (u := u) hW hz₀ hind
  have hW_nat := isFilteredStandardBrownianVec_sup_comap hW (hx₀'.prodMk hv₀') hind'
  have hx₀_f : Measurable[(MeasurableSpace.comap (fun ω ↦ (x₀' ω, v₀' ω)) inferInstance ⊔
      Filtration.natural (u := fun (s : ℝ≥0) ω ↦ W (s : ℝ) ω)
        (fun s ↦ (hW.measurable_eval s).stronglyMeasurable) 0)] x₀' :=
    (measurable_fst.comp (measurable_iff_comap_le.mpr le_rfl)).mono le_sup_left le_rfl
  have hv₀_f : Measurable[(MeasurableSpace.comap (fun ω ↦ (x₀' ω, v₀' ω)) inferInstance ⊔
      Filtration.natural (u := fun (s : ℝ≥0) ω ↦ W (s : ℝ) ω)
        (fun s ↦ (hW.measurable_eval s).stronglyMeasurable) 0)] v₀' :=
    (measurable_snd.comp (measurable_iff_comap_le.mpr le_rfl)).mono le_sup_left le_rfl
  let t₀' : ℝ≥0 := ⟨t₀, ht₀⟩
  have ht₀_eq : (t₀' : ℝ) = t₀ := NNReal.coe_mk t₀ ht₀
  have hlt' : (t₀' : ℝ) < t₁ := by rwa [ht₀_eq]
  have hh1' : t₁ - t₀' ≤ 1 := by rwa [ht₀_eq]
  obtain ⟨hsX, hsV, _, _, hwX, hwV⟩ :=
    filtered_local_error_bounds_three ha1 ha2 ha3 ha4 hγ hu hW_nat hx₀_f hv₀_f hz₀' t₀' hlt' hh1'
  have hae_X : (fun ω ↦ (quicsortNext f γ u (t₁ - t₀') (uldPos f γ u W x₀' v₀' t₀' ω)
        (uldVel f γ u W x₀' v₀' t₀' ω) (bmW W t₀' t₁ ω) (bmH W t₀' t₁ ω)
        (bmK W t₀' t₁ ω)).1 - uldPos f γ u W x₀' v₀' t₁ ω) =ᵐ[P]
      fun ω ↦ Xh ω - uldPos f γ u W x₀ v₀ t₁ ω :=
    hae.mono fun ω hω ↦ by
      dsimp only [Xh, h]
      rw [ht₀_eq, (hω t₀).1, (hω t₀).2, (hω t₁).1]
  have hae_V : (fun ω ↦ (quicsortNext f γ u (t₁ - t₀') (uldPos f γ u W x₀' v₀' t₀' ω)
        (uldVel f γ u W x₀' v₀' t₀' ω) (bmW W t₀' t₁ ω) (bmH W t₀' t₁ ω)
        (bmK W t₀' t₁ ω)).2 - uldVel f γ u W x₀' v₀' t₁ ω) =ᵐ[P]
      fun ω ↦ Vh ω - uldVel f γ u W x₀ v₀ t₁ ω :=
    hae.mono fun ω hω ↦ by
      dsimp only [Vh, h]
      rw [ht₀_eq, (hω t₀).1, (hω t₀).2, (hω t₁).2]
  have hsX' : MemLp (fun ω ↦ Xh ω - uldPos f γ u W x₀ v₀ t₁ ω) 2 P ∧
      lpNorm (fun ω ↦ Xh ω - uldPos f γ u W x₀ v₀ t₁ ω) 2 P ≤
        localStrongCX3 γ u M₁ M₂ * d * h ^ (3.5 : ℝ) := by
    refine ⟨hsX.1.ae_eq hae_X, ?_⟩
    rw [show lpNorm (fun ω ↦ Xh ω - uldPos f γ u W x₀ v₀ t₁ ω) 2 P =
        lpNorm (fun ω ↦ (quicsortNext f γ u (t₁ - t₀') (uldPos f γ u W x₀' v₀' t₀' ω)
          (uldVel f γ u W x₀' v₀' t₀' ω) (bmW W t₀' t₁ ω) (bmH W t₀' t₁ ω)
          (bmK W t₀' t₁ ω)).1 - uldPos f γ u W x₀' v₀' t₁ ω) 2 P by
      simp only [lpNorm, eLpNorm_congr_ae hae_X]]
    simpa only [ht₀_eq] using hsX.2
  have hsV' : MemLp (fun ω ↦ Vh ω - uldVel f γ u W x₀ v₀ t₁ ω) 2 P ∧
      lpNorm (fun ω ↦ Vh ω - uldVel f γ u W x₀ v₀ t₁ ω) 2 P ≤
        localStrongCV3 γ u M₁ M₂ M₃ * (d : ℝ) ^ (1.5 : ℝ) * h ^ (3.5 : ℝ) := by
    refine ⟨hsV.1.ae_eq hae_V, ?_⟩
    rw [show lpNorm (fun ω ↦ Vh ω - uldVel f γ u W x₀ v₀ t₁ ω) 2 P =
        lpNorm (fun ω ↦ (quicsortNext f γ u (t₁ - t₀') (uldPos f γ u W x₀' v₀' t₀' ω)
          (uldVel f γ u W x₀' v₀' t₀' ω) (bmW W t₀' t₁ ω) (bmH W t₀' t₁ ω)
          (bmK W t₀' t₁ ω)).2 - uldVel f γ u W x₀' v₀' t₁ ω) 2 P by
      simp only [lpNorm, eLpNorm_congr_ae hae_V]]
    simpa only [ht₀_eq] using hsV.2
  have hwX' : ‖∫ ω, (Xh ω - uldPos f γ u W x₀ v₀ t₁ ω) ∂P‖ ≤
      localWeakCX3 γ u M₁ M₂ * d * h ^ 4 := by
    rw [← integral_congr_ae hae_X]; simpa only [ht₀_eq] using hwX
  have hwV' : ‖∫ ω, (Vh ω - uldVel f γ u W x₀ v₀ t₁ ω) ∂P‖ ≤
      localWeakCV3 γ u M₁ M₂ M₃ * (d : ℝ) ^ (1.5 : ℝ) * h ^ 4 := by
    rw [← integral_congr_ae hae_V]; simpa only [ht₀_eq] using hwV
  exact ⟨hsX', hsV', hwX', hwV'⟩

/-- Filtered order-3 conditional `L_2` local error bounds
(`eq:position_momentum_L2_weak_error_bounds_3`). -/
theorem conditional_local_error_bounds_three {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {m M₁ M₂ M₃ : ℝ} (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    (ha3 : HasPotentialA3 M₂ f) (ha4 : HasPotentialA4 M₃ f)
    {γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsFilteredStandardBrownianVec ℱ W P)
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)} (hx₀ : Measurable[ℱ 0] x₀) (hv₀ : Measurable[ℱ 0] v₀)
    (hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P)
    (t₀ : ℝ≥0) {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) (hh1 : t₁ - t₀ ≤ 1) :
    let h := t₁ - t₀
    let Xh := fun ω ↦ (quicsortNext f γ u h (uldPos f γ u W x₀ v₀ t₀ ω)
      (uldVel f γ u W x₀ v₀ t₀ ω) (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω)).1
    let Vh := fun ω ↦ (quicsortNext f γ u h (uldPos f γ u W x₀ v₀ t₀ ω)
      (uldVel f γ u W x₀ v₀ t₀ ω) (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω)).2
    (MemLp P[fun ω ↦ Xh ω - uldPos f γ u W x₀ v₀ t₁ ω | ℱ t₀] 2 P ∧
      lpNorm P[fun ω ↦ Xh ω - uldPos f γ u W x₀ v₀ t₁ ω | ℱ t₀] 2 P ≤
        localWeakCX3 γ u M₁ M₂ * d * h ^ 4) ∧
    (MemLp P[fun ω ↦ Vh ω - uldVel f γ u W x₀ v₀ t₁ ω | ℱ t₀] 2 P ∧
      lpNorm P[fun ω ↦ Vh ω - uldVel f γ u W x₀ v₀ t₁ ω | ℱ t₀] 2 P ≤
        localWeakCV3 γ u M₁ M₂ M₃ * (d : ℝ) ^ (1.5 : ℝ) * h ^ 4) := by
  obtain ⟨_, _, hcX, hcV, _, _⟩ :=
    filtered_local_error_bounds_three ha1 ha2 ha3 ha4 hγ hu hW hx₀ hv₀ hz₀ t₀ hlt hh1
  exact ⟨hcX, hcV⟩

/-- Joint phase-space order-3 local error bounds (`thm:local_error_bounds`, order 3). -/
theorem local_error_phase_three {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {m M₁ M₂ M₃ : ℝ} (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    (ha3 : HasPotentialA3 M₂ f) (ha4 : HasPotentialA4 M₃ f)
    {γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsFilteredStandardBrownianVec ℱ W P)
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)} (hx₀ : Measurable[ℱ 0] x₀) (hv₀ : Measurable[ℱ 0] v₀)
    (hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P)
    (t₀ : ℝ≥0) {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) (hh1 : t₁ - t₀ ≤ 1) :
    let h := t₁ - t₀
    let err := fun ω ↦ phasePack d
      ((quicsortNext f γ u h (uldPos f γ u W x₀ v₀ t₀ ω) (uldVel f γ u W x₀ v₀ t₀ ω)
          (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω)).1 - uldPos f γ u W x₀ v₀ t₁ ω,
        (quicsortNext f γ u h (uldPos f γ u W x₀ v₀ t₀ ω) (uldVel f γ u W x₀ v₀ t₀ ω)
          (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω)).2 - uldVel f γ u W x₀ v₀ t₁ ω)
    (MemLp err 2 P ∧ lpNorm err 2 P ≤
      (localStrongCX3 γ u M₁ M₂ + localStrongCV3 γ u M₁ M₂ M₃) *
        (d : ℝ) ^ (1.5 : ℝ) * h ^ (3.5 : ℝ)) ∧
    ‖∫ ω, err ω ∂P‖ ≤
      (localWeakCX3 γ u M₁ M₂ + localWeakCV3 γ u M₁ M₂ M₃) * (d : ℝ) ^ (1.5 : ℝ) * h ^ 4 ∧
    (MemLp P[err | ℱ t₀] 2 P ∧ lpNorm P[err | ℱ t₀] 2 P ≤
      (localWeakCX3 γ u M₁ M₂ + localWeakCV3 γ u M₁ M₂ M₃) * (d : ℝ) ^ (1.5 : ℝ) * h ^ 4) := by
  intro h err
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  obtain ⟨hsX, hsV, hcX, hcV, hwX, hwV⟩ :=
    filtered_local_error_bounds_three ha1 ha2 ha3 ha4 hγ hu hW hx₀ hv₀ hz₀ t₀ hlt hh1
  have hcd := cast_le_rpow_three_halves_nat d
  have h0_35 : 0 ≤ h ^ (3.5 : ℝ) := Real.rpow_nonneg (sub_pos.mpr hlt).le _
  have h0_4 : 0 ≤ h ^ 4 := pow_nonneg (sub_pos.mpr hlt).le 4
  have hcXs : 0 ≤ localStrongCX3 γ u M₁ M₂ := (localStrongCX3_pos hγ hu ha2.nonneg ha3.nonneg).le
  have hcXw : 0 ≤ localWeakCX3 γ u M₁ M₂ := (localWeakCX3_pos hγ hu ha2.nonneg ha3.nonneg).le
  have hX_s : lpNorm (fun ω ↦ (quicsortNext f γ u h (uldPos f γ u W x₀ v₀ t₀ ω)
        (uldVel f γ u W x₀ v₀ t₀ ω) (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω)).1 -
        uldPos f γ u W x₀ v₀ t₁ ω) 2 P ≤
      localStrongCX3 γ u M₁ M₂ * (d : ℝ) ^ (1.5 : ℝ) * h ^ (3.5 : ℝ) := by
    dsimp only [h]; exact hsX.2.trans (by gcongr)
  have hX_w : ‖∫ ω, ((quicsortNext f γ u h (uldPos f γ u W x₀ v₀ t₀ ω)
        (uldVel f γ u W x₀ v₀ t₀ ω) (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω)).1 -
        uldPos f γ u W x₀ v₀ t₁ ω) ∂P‖ ≤
      localWeakCX3 γ u M₁ M₂ * (d : ℝ) ^ (1.5 : ℝ) * h ^ 4 := by
    dsimp only [h]; exact hwX.trans (by gcongr)
  have hX_cw : lpNorm P[fun ω ↦ (quicsortNext f γ u h (uldPos f γ u W x₀ v₀ t₀ ω)
        (uldVel f γ u W x₀ v₀ t₀ ω) (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω)).1 -
        uldPos f γ u W x₀ v₀ t₁ ω | ℱ t₀] 2 P ≤
      localWeakCX3 γ u M₁ M₂ * (d : ℝ) ^ (1.5 : ℝ) * h ^ 4 := by
    dsimp only [h]; exact hcX.2.trans (by gcongr)
  have hp := lpNorm_phasePack_le hsX.1 hsV.1
  have hs : MemLp err 2 P ∧ lpNorm err 2 P ≤
      (localStrongCX3 γ u M₁ M₂ + localStrongCV3 γ u M₁ M₂ M₃) *
        (d : ℝ) ^ (1.5 : ℝ) * h ^ (3.5 : ℝ) :=
    ⟨hp.1, hp.2.trans ((add_le_add hX_s hsV.2).trans_eq (by dsimp only [h]; ring))⟩
  have hw : ‖∫ ω, err ω ∂P‖ ≤
      (localWeakCX3 γ u M₁ M₂ + localWeakCV3 γ u M₁ M₂ M₃) * (d : ℝ) ^ (1.5 : ℝ) * h ^ 4 :=
    (norm_integral_phasePack_le (hsX.1.integrable one_le_two)
      (hsV.1.integrable one_le_two)).trans
        ((add_le_add hX_w hwV).trans_eq (by dsimp only [h]; ring))
  have hc : MemLp P[err | ℱ t₀] 2 P ∧ lpNorm P[err | ℱ t₀] 2 P ≤
      (localWeakCX3 γ u M₁ M₂ + localWeakCV3 γ u M₁ M₂ M₃) * (d : ℝ) ^ (1.5 : ℝ) * h ^ 4 := by
    let errX := fun ω ↦ (quicsortNext f γ u h (uldPos f γ u W x₀ v₀ t₀ ω)
      (uldVel f γ u W x₀ v₀ t₀ ω) (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω)).1 -
      uldPos f γ u W x₀ v₀ t₁ ω
    let errV := fun ω ↦ (quicsortNext f γ u h (uldPos f γ u W x₀ v₀ t₀ ω)
      (uldVel f γ u W x₀ v₀ t₀ ω) (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω)).2 -
      uldVel f γ u W x₀ v₀ t₁ ω
    have hsplit : err = fun ω ↦ phasePack d (errX ω, 0) + phasePack d (0, errV ω) := by
      funext ω; dsimp only [err, errX, errV]; simp [← map_add]
    have hm_1 : MemLp (fun ω ↦ phasePack d (errX ω, 0)) 2 P :=
      (lpNorm_phasePack_le hsX.1 MemLp.zero).1
    have hm_2 : MemLp (fun ω ↦ phasePack d (0, errV ω)) 2 P :=
      (lpNorm_phasePack_le MemLp.zero hsV.1).1
    have hm_cX : MemLp P[fun ω ↦ phasePack d (errX ω, 0) | ℱ t₀] 2 P ∧
        lpNorm P[fun ω ↦ phasePack d (errX ω, 0) | ℱ t₀] 2 P ≤
          localWeakCX3 γ u M₁ M₂ * (d : ℝ) ^ (1.5 : ℝ) * h ^ 4 := by
      let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (d + d)) :=
        (phasePack d).toContinuousLinearMap.comp
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
      have hcomm := condExp_comp_clm (ℱ t₀) (ℱ.le t₀) L (hsX.1.integrable one_le_two)
      have heq_f : P[fun ω ↦ phasePack d (errX ω, 0) | ℱ t₀] =ᵐ[P]
          fun ω ↦ phasePack d (P[errX | ℱ t₀] ω, 0) := by
        simpa [L, errX] using hcomm
      have h_mem : MemLp (fun ω ↦ phasePack d (P[errX | ℱ t₀] ω, 0)) 2 P :=
        (lpNorm_phasePack_le hcX.1 MemLp.zero).1
      have h_bd : lpNorm (fun ω ↦ phasePack d (P[errX | ℱ t₀] ω, 0)) 2 P ≤
          localWeakCX3 γ u M₁ M₂ * (d : ℝ) ^ (1.5 : ℝ) * h ^ 4 := by
        have h0 := (lpNorm_phasePack_le hcX.1 MemLp.zero).2
        simp only [lpNorm_zero, add_zero] at h0
        exact h0.trans hX_cw
      refine ⟨h_mem.ae_eq heq_f.symm, ?_⟩
      rwa [show lpNorm P[fun ω ↦ phasePack d (errX ω, 0) | ℱ t₀] 2 P =
          lpNorm (fun ω ↦ phasePack d (P[errX | ℱ t₀] ω, 0)) 2 P by
        simp only [lpNorm, eLpNorm_congr_ae heq_f]]
    have hm_cV : MemLp P[fun ω ↦ phasePack d (0, errV ω) | ℱ t₀] 2 P ∧
        lpNorm P[fun ω ↦ phasePack d (0, errV ω) | ℱ t₀] 2 P ≤
          localWeakCV3 γ u M₁ M₂ M₃ * (d : ℝ) ^ (1.5 : ℝ) * h ^ 4 := by
      let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (d + d)) :=
        (phasePack d).toContinuousLinearMap.comp
          (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
      have hcomm := condExp_comp_clm (ℱ t₀) (ℱ.le t₀) L (hsV.1.integrable one_le_two)
      have heq_f : P[fun ω ↦ phasePack d (0, errV ω) | ℱ t₀] =ᵐ[P]
          fun ω ↦ phasePack d (0, P[errV | ℱ t₀] ω) := by
        simpa [L, errV] using hcomm
      have h_mem : MemLp (fun ω ↦ phasePack d (0, P[errV | ℱ t₀] ω)) 2 P :=
        (lpNorm_phasePack_le MemLp.zero hcV.1).1
      have h_bd : lpNorm (fun ω ↦ phasePack d (0, P[errV | ℱ t₀] ω)) 2 P ≤
          localWeakCV3 γ u M₁ M₂ M₃ * (d : ℝ) ^ (1.5 : ℝ) * h ^ 4 := by
        have h0 := (lpNorm_phasePack_le MemLp.zero hcV.1).2
        simp only [lpNorm_zero, zero_add] at h0
        exact h0.trans hcV.2
      refine ⟨h_mem.ae_eq heq_f.symm, ?_⟩
      rwa [show lpNorm P[fun ω ↦ phasePack d (0, errV ω) | ℱ t₀] 2 P =
          lpNorm (fun ω ↦ phasePack d (0, P[errV | ℱ t₀] ω)) 2 P by
        simp only [lpNorm, eLpNorm_congr_ae heq_f]]
    have hadd := lpNorm_memLp_add one_le_two hm_cX.1 hm_cV.1 hm_cX.2 hm_cV.2
    have hce_sum : P[err | ℱ t₀] =ᵐ[P]
        fun ω ↦ P[fun ω ↦ phasePack d (errX ω, 0) | ℱ t₀] ω +
          P[fun ω ↦ phasePack d (0, errV ω) | ℱ t₀] ω := by
      rw [hsplit]
      exact condExp_add (hm_1.integrable one_le_two) (hm_2.integrable one_le_two) (ℱ t₀)
    refine ⟨hadd.1.ae_eq hce_sum.symm, ?_⟩
    rw [show lpNorm P[err | ℱ t₀] 2 P =
        lpNorm (fun ω ↦ P[fun ω ↦ phasePack d (errX ω, 0) | ℱ t₀] ω +
          P[fun ω ↦ phasePack d (0, errV ω) | ℱ t₀] ω) 2 P by
      simp only [lpNorm, eLpNorm_congr_ae hce_sum]]
    exact hadd.2.trans_eq (by dsimp only [h]; ring)
  exact ⟨hs, hw, hc⟩

/-- `SolvesULD` form of `local_error_bounds_three`. -/
theorem SolvesULD.local_error_bounds_three {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {T : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ M₂ M₃ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    (ha3 : HasPotentialA3 M₂ f) (ha4 : HasPotentialA4 M₃ f)
    {γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)} {x v : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hsol : SolvesULD T f γ u W x₀ v₀ x v)
    (hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P)
    (hind : IndepFun (fun ω ↦ (x₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P)
    {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (hlt : t₀ < t₁) (hh1 : t₁ - t₀ ≤ 1) (ht₁ : t₁ ≤ T) :
    let h := t₁ - t₀
    let Xh := fun ω ↦ (quicsortNext f γ u h (x t₀ ω) (v t₀ ω)
      (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω)).1
    let Vh := fun ω ↦ (quicsortNext f γ u h (x t₀ ω) (v t₀ ω)
      (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω)).2
    (MemLp (fun ω ↦ Xh ω - x t₁ ω) 2 P ∧
      lpNorm (fun ω ↦ Xh ω - x t₁ ω) 2 P ≤ localStrongCX3 γ u M₁ M₂ * d * h ^ (3.5 : ℝ)) ∧
    (MemLp (fun ω ↦ Vh ω - v t₁ ω) 2 P ∧
      lpNorm (fun ω ↦ Vh ω - v t₁ ω) 2 P ≤
        localStrongCV3 γ u M₁ M₂ M₃ * (d : ℝ) ^ (1.5 : ℝ) * h ^ (3.5 : ℝ)) ∧
    ‖∫ ω, (Xh ω - x t₁ ω) ∂P‖ ≤ localWeakCX3 γ u M₁ M₂ * d * h ^ 4 ∧
    ‖∫ ω, (Vh ω - v t₁ ω) ∂P‖ ≤ localWeakCV3 γ u M₁ M₂ M₃ * (d : ℝ) ^ (1.5 : ℝ) * h ^ 4 := by
  have hsol_flow := solvesULD_uldPos_uldVel T ha2 γ u hW.continuous_path x₀ v₀
  have h0 : t₀ ∈ Icc 0 T := ⟨ht₀, hlt.le.trans ht₁⟩
  have h1 : t₁ ∈ Icc 0 T := ⟨ht₀.trans hlt.le, ht₁⟩
  have hx0 : x t₀ = uldPos f γ u W x₀ v₀ t₀ :=
    funext fun ω ↦ (eqOn_of_solvesULD ha2 γ u hsol hsol_flow ω).1 h0
  have hv0 : v t₀ = uldVel f γ u W x₀ v₀ t₀ :=
    funext fun ω ↦ (eqOn_of_solvesULD ha2 γ u hsol hsol_flow ω).2 h0
  have hx1 : x t₁ = uldPos f γ u W x₀ v₀ t₁ :=
    funext fun ω ↦ (eqOn_of_solvesULD ha2 γ u hsol hsol_flow ω).1 h1
  have hv1 : v t₁ = uldVel f γ u W x₀ v₀ t₁ :=
    funext fun ω ↦ (eqOn_of_solvesULD ha2 γ u hsol hsol_flow ω).2 h1
  simpa only [hx0, hv0, hx1, hv1] using
    Papers.arxiv_2508_16485.local_error_bounds_three
      ha1 ha2 ha3 ha4 hγ hu hW hz₀ hind ht₀ hlt hh1

end OrderThreeLocalBounds

end Papers.arxiv_2508_16485

end
