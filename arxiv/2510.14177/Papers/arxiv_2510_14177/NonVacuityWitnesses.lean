module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Bobrovnikov, Madison Jones,
   Shriya Prasanna, Josiah Smith, Alexei Rybkin, Efim Pelinovsky, "Reconstruction of the
   non-linear wave at a buoy from shoreline data and applications to the tsunami inverse problem
   for piece-wise sloping bathymetry", arXiv:2510.14177, https://arxiv.org/abs/2510.14177.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_14177.BuoyReconstruction

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Joint Non-Vacuity Witnesses for Four-Step and Stitched Buoy Reconstruction

This module constructs explicit non-degenerate intended-domain joint non-vacuity witnesses under
standard Lean axioms for the four end-to-end reconstruction theorems in `BuoyReconstruction.lean`:

1. **`fourStep_buoy_reconstruction_nonvacuity`**:
   Constructs a causal smooth buoy potential $\psi_b(\tau) = c\,\tau^4 e^{-\tau}$ ($\tau > 0$)
   scaled so that $|\varphi(1, 1)| < 1 / 4$, paired with an explicit piecewise-affine non-breaking
   NSWE solution $(\eta, u)$ on two disjoint open space-time neighborhoods $V_0 \cup V_1$ covering
   the stationary shoreline $(0, 0)$ and the virtual buoy $(L, t_b)$, establishing joint
   satisfiability of all hypotheses and conclusions of `fourStep_buoy_reconstruction` together with
   $\psi_b(1) \neq 0$ and $\eta(L, t_b) + u(L, t_b)^2 / 2 \neq 0$.
2. **`smoothWindow12` and stitched offshore inversion witnesses**:
   Defines the compactly supported $C^2$ quintic Hermite window cutoff $\chi \in C^2(\mathbb{R})$
   supported on $[0, 3]$ and identically $1$ on $[1, 2]$, and proves joint non-vacuity for:
   - `stitched_boussinesq_twoSoliton_recovery_nonvacuity` (Hirota two-soliton Boussinesq wave),
   - `stitched_synolakisSoliton_recovery_nonvacuity` (Synolakis single-soliton shallow water wave),
   - `stitched_synolakisNWave_recovery_nonvacuity` (Synolakis N-wave shallow water profile).

## Main declarations

* `Papers.arxiv_2510_14177.smoothWindow12`
* `Papers.arxiv_2510_14177.contDiff_smoothWindow12`
* `Papers.arxiv_2510_14177.fourStep_buoy_reconstruction_nonvacuity`
* `Papers.arxiv_2510_14177.stitched_boussinesq_twoSoliton_recovery_nonvacuity`
* `Papers.arxiv_2510_14177.stitched_synolakisSoliton_recovery_nonvacuity`
* `Papers.arxiv_2510_14177.stitched_synolakisNWave_recovery_nonvacuity`
-/

public section

noncomputable section

namespace Papers.arxiv_2510_14177

open Filter LaplaceTransform MeasureTheory Set
open scoped Topology Real ContDiff

/-! ### 1. Compactly Supported $C^2$ Quintic Hermite Window Cutoff -/

private def quinticStep (s : ℝ) : ℝ :=
  6 * s ^ 5 - 15 * s ^ 4 + 10 * s ^ 3

private def quinticStepDeriv1 (s : ℝ) : ℝ :=
  30 * s ^ 4 - 60 * s ^ 3 + 30 * s ^ 2

private def quinticStepDeriv2 (s : ℝ) : ℝ :=
  120 * s ^ 3 - 180 * s ^ 2 + 60 * s

/-- Smooth $C^2$ quintic Hermite step function on $\mathbb{R}$, equal to $0$ on $(-\infty, 0]$
and $1$ on $[1, \infty)$. -/
def smoothStep01 (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else if s < 1 then quinticStep s else 1

private def smoothStep01Deriv1 (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else if s < 1 then quinticStepDeriv1 s else 0

private def smoothStep01Deriv2 (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else if s < 1 then quinticStepDeriv2 s else 0

private lemma hasDerivAt_quinticStep (s : ℝ) :
    HasDerivAt quinticStep (quinticStepDeriv1 s) s := by
  have h5 := (hasDerivAt_pow 5 s).const_mul 6
  have h4 := (hasDerivAt_pow 4 s).const_mul 15
  have h3 := (hasDerivAt_pow 3 s).const_mul 10
  exact ((h5.sub h4).add h3).congr_deriv (by
    dsimp only [quinticStepDeriv1]; simp only [Nat.cast_ofNat]; ring)

private lemma hasDerivAt_quinticStepDeriv1 (s : ℝ) :
    HasDerivAt quinticStepDeriv1 (quinticStepDeriv2 s) s := by
  have h4 := (hasDerivAt_pow 4 s).const_mul 30
  have h3 := (hasDerivAt_pow 3 s).const_mul 60
  have h2 := (hasDerivAt_pow 2 s).const_mul 30
  exact ((h4.sub h3).add h2).congr_deriv (by
    dsimp only [quinticStepDeriv2]; simp only [Nat.cast_ofNat]; ring)

private lemma hasDerivAt_piecewise01 {p q : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hpq : ∀ s : ℝ, HasDerivAt p (q s) s) (hp0 : p 0 = v₀) (hp1 : p 1 = v₁)
    (hq0 : q 0 = 0) (hq1 : q 1 = 0) :
    ∀ s : ℝ,
      HasDerivAt (fun t ↦ if t ≤ 0 then v₀ else if t < 1 then p t else v₁)
        (if s ≤ 0 then 0 else if s < 1 then q s else 0) s := by
  intro s
  rcases lt_trichotomy s 0 with hneg | rfl | hpos
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hneg.le h]
    exact (hasDerivAt_const s v₀).congr_of_eventuallyEq
      (eventually_of_mem (Iio_mem_nhds hneg) fun t ht ↦
        ite_eq_left_iff.mpr fun h ↦ absurd ht.le h)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, hasDerivAt_iff_tendsto_slope_zero]
    have h0_val : (if (0 : ℝ) ≤ 0 then v₀ else if (0 : ℝ) < 1 then p 0 else v₁) = v₀ := by
      simp
    have hp_lim : Tendsto (fun t : ℝ ↦ t⁻¹ * (p t - v₀)) (𝓝[≠] 0) (𝓝 0) := by
      have h := hasDerivAt_iff_tendsto_slope_zero.mp (hpq 0)
      simpa only [zero_add, hp0, hq0, smul_eq_mul] using h
    rw [tendsto_zero_iff_norm_tendsto_zero] at hp_lim ⊢
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hp_lim
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with t (ht1 : t < 1)
    simp only [zero_add, h0_val, smul_eq_mul]
    by_cases ht0 : t ≤ 0
    · simp only [ht0, ↓reduceIte, sub_self, norm_zero, mul_zero]
      exact norm_nonneg _
    · simp only [ht0, ↓reduceIte, ht1]
      exact le_rfl
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hpos)]
    rcases lt_trichotomy s 1 with hlt1 | rfl | hgt1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt1 h]
      exact (hpq s).congr_of_eventuallyEq
        (eventually_of_mem (Ioo_mem_nhds hpos hlt1) fun t ht ↦ by
          simp [not_le.mpr ht.1, ht.2])
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 1), hasDerivAt_iff_tendsto_slope_zero]
      have h1_val : (if (1 : ℝ) ≤ 0 then v₀ else if (1 : ℝ) < 1 then p 1 else v₁) = v₁ := by
        norm_num
      have hp_lim : Tendsto (fun t : ℝ ↦ t⁻¹ * (p (1 + t) - v₁)) (𝓝[≠] 0) (𝓝 0) := by
        have h := hasDerivAt_iff_tendsto_slope_zero.mp (hpq 1)
        simpa only [hp1, hq1, smul_eq_mul] using h
      rw [tendsto_zero_iff_norm_tendsto_zero] at hp_lim ⊢
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hp_lim
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0))] with t ht
      simp only [h1_val, smul_eq_mul]
      have h1t_pos : ¬(1 + t ≤ 0) := by linarith [show (-1 : ℝ) < t from ht]
      by_cases h1t_lt : 1 + t < 1
      · simp only [h1t_pos, ↓reduceIte, h1t_lt]
        exact le_rfl
      · simp only [h1t_pos, ↓reduceIte, h1t_lt, sub_self, norm_zero, mul_zero]
        exact norm_nonneg _
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hgt1.le)]
      exact (hasDerivAt_const s v₁).congr_of_eventuallyEq
        (eventually_of_mem (Ioi_mem_nhds hgt1) fun t ht ↦ by
          simp [not_le.mpr (zero_lt_one.trans ht), not_lt.mpr ht.le])

private lemma hasDerivAt_smoothStep01 (s : ℝ) :
    HasDerivAt smoothStep01 (smoothStep01Deriv1 s) s :=
  hasDerivAt_piecewise01 hasDerivAt_quinticStep
    (by simp [quinticStep]) (by norm_num [quinticStep])
    (by simp [quinticStepDeriv1]) (by norm_num [quinticStepDeriv1]) s

private lemma hasDerivAt_smoothStep01Deriv1 (s : ℝ) :
    HasDerivAt smoothStep01Deriv1 (smoothStep01Deriv2 s) s :=
  hasDerivAt_piecewise01 hasDerivAt_quinticStepDeriv1
    (by simp [quinticStepDeriv1]) (by norm_num [quinticStepDeriv1])
    (by simp [quinticStepDeriv2]) (by norm_num [quinticStepDeriv2]) s

private lemma continuous_smoothStep01Deriv2 : Continuous smoothStep01Deriv2 := by
  rw [continuous_iff_continuousAt]
  intro s
  rcases lt_trichotomy s 0 with hneg | rfl | hpos
  · exact (continuousAt_const (y := (0 : ℝ))).congr
      (eventually_of_mem (Iio_mem_nhds hneg) fun t ht ↦
        (ite_eq_left_iff.mpr fun h ↦ absurd ht.le h).symm)
  · have hq_cont : Continuous quinticStepDeriv2 := by unfold quinticStepDeriv2; fun_prop
    have hq_lim : Tendsto quinticStepDeriv2 (𝓝 0) (𝓝 0) := by
      simpa [quinticStepDeriv2] using (hq_cont.continuousAt (x := (0 : ℝ))).tendsto
    rw [ContinuousAt, show smoothStep01Deriv2 0 = 0 by simp [smoothStep01Deriv2],
      tendsto_zero_iff_norm_tendsto_zero]
    rw [tendsto_zero_iff_norm_tendsto_zero] at hq_lim
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hq_lim
    dsimp only [smoothStep01Deriv2]
    split_ifs
    · simp
    · exact le_rfl
    · simp
  · rcases lt_trichotomy s 1 with hlt1 | rfl | hgt1
    · have hq_cont : Continuous quinticStepDeriv2 := by unfold quinticStepDeriv2; fun_prop
      exact hq_cont.continuousAt.congr
        (eventually_of_mem (Ioo_mem_nhds hpos hlt1) fun t ht ↦ by
          simp [smoothStep01Deriv2, not_le.mpr ht.1, ht.2])
    · have hq_cont : Continuous quinticStepDeriv2 := by unfold quinticStepDeriv2; fun_prop
      have hq_lim : Tendsto quinticStepDeriv2 (𝓝 1) (𝓝 0) := by
        rw [show (0 : ℝ) = quinticStepDeriv2 1 by norm_num [quinticStepDeriv2]]
        exact hq_cont.continuousAt.tendsto
      rw [ContinuousAt, show smoothStep01Deriv2 1 = 0 by simp [smoothStep01Deriv2],
        tendsto_zero_iff_norm_tendsto_zero]
      rw [tendsto_zero_iff_norm_tendsto_zero] at hq_lim
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hq_lim
      dsimp only [smoothStep01Deriv2]
      split_ifs
      · simp
      · exact le_rfl
      · simp
    · exact (continuousAt_const (y := (0 : ℝ))).congr
        (eventually_of_mem (Ioi_mem_nhds hgt1) fun t ht ↦ by
          simp [smoothStep01Deriv2, not_le.mpr (zero_lt_one.trans ht), not_lt.mpr ht.le])

private lemma contDiff_smoothStep01 : ContDiff ℝ 2 smoothStep01 := by
  have hc1 : ContDiff ℝ 1 smoothStep01Deriv1 := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by rfl, contDiff_succ_iff_deriv]
    refine ⟨fun s ↦ (hasDerivAt_smoothStep01Deriv1 s).differentiableAt, fun h ↦ by simp at h, ?_⟩
    rw [show deriv smoothStep01Deriv1 = smoothStep01Deriv2 from
      funext fun s ↦ (hasDerivAt_smoothStep01Deriv1 s).deriv]
    exact contDiff_zero.mpr continuous_smoothStep01Deriv2
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by rfl, contDiff_succ_iff_deriv]
  refine ⟨fun s ↦ (hasDerivAt_smoothStep01 s).differentiableAt, fun h ↦ by simp at h, ?_⟩
  rw [show deriv smoothStep01 = smoothStep01Deriv1 from
    funext fun s ↦ (hasDerivAt_smoothStep01 s).deriv]
  exact hc1

/-- Compactly supported $C^2$ quintic Hermite window function on $\mathbb{R}$, vanishing for
$\tau \le 0$ and $\tau \ge 3$, rising smoothly via $6 \tau^5 - 15 \tau^4 + 10 \tau^3$ on $[0, 1]$,
and identically equal to $1$ on the cropping window $[1, 2]$. -/
def smoothWindow12 (τ : ℝ) : ℝ :=
  smoothStep01 τ * smoothStep01 (3 - τ)

/-- Unfolding formula for `smoothWindow12`. -/
theorem smoothWindow12_def (τ : ℝ) :
    smoothWindow12 τ = smoothStep01 τ * smoothStep01 (3 - τ) := by rfl

/-- `smoothWindow12` vanishes identically for `τ ≤ 0`. -/
@[simp, grind =]
theorem smoothWindow12_of_nonpos {τ : ℝ} (hτ : τ ≤ 0) : smoothWindow12 τ = 0 := by
  simp [smoothWindow12, smoothStep01, hτ]

/-- `smoothWindow12` vanishes identically for `3 ≤ τ`. -/
@[simp, grind =]
theorem smoothWindow12_of_ge_three {τ : ℝ} (hτ : 3 ≤ τ) : smoothWindow12 τ = 0 := by
  have h3 : 3 - τ ≤ 0 := by linarith
  simp [smoothWindow12, smoothStep01, h3]

/-- `smoothWindow12` equals `1` everywhere on `[1, 2]`. -/
theorem smoothWindow12_eq_one_on_Icc {τ : ℝ} (hτ : τ ∈ Icc (1 : ℝ) 2) :
    smoothWindow12 τ = 1 := by
  have h1 : ¬(τ ≤ 0) := by linarith [hτ.1]
  have h2 : ¬(τ < 1) := not_lt.mpr hτ.1
  have h3 : ¬(3 - τ ≤ 0) := by linarith [hτ.2]
  have h4 : ¬(3 - τ < 1) := by linarith [hτ.2]
  simp [smoothWindow12, smoothStep01, h1, h2, h3, h4]

/-- `smoothWindow12` is globally $C^2(\mathbb{R})$. -/
theorem contDiff_smoothWindow12 : ContDiff ℝ 2 smoothWindow12 := by
  rw [show smoothWindow12 = fun τ ↦ smoothStep01 τ * smoothStep01 (3 - τ) from rfl]
  exact contDiff_smoothStep01.mul (contDiff_smoothStep01.comp (contDiff_const.sub contDiff_id))

private lemma deriv_smoothWindow12_zero : deriv smoothWindow12 0 = 0 := by
  have hd : HasDerivAt smoothWindow12
      (smoothStep01Deriv1 0 * smoothStep01 3 +
        smoothStep01 0 * (smoothStep01Deriv1 3 * (-1))) 0 := by
    have h1 := hasDerivAt_smoothStep01 0
    have h2 : HasDerivAt (fun τ : ℝ ↦ smoothStep01 (3 - τ))
        (smoothStep01Deriv1 (3 - 0) * (-1)) 0 := by
      have hlin : HasDerivAt (fun τ : ℝ ↦ 3 - τ) (-1) 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).const_sub (3 : ℝ)
      simpa [Function.comp_def] using (hasDerivAt_smoothStep01 (3 - 0)).comp 0 hlin
    simpa [sub_zero] using (h1.fun_mul h2).congr_of_eventuallyEq
      (Eventually.of_forall fun τ ↦ smoothWindow12_def τ)
  rw [hd.deriv]
  simp [smoothStep01, smoothStep01Deriv1]

private lemma exists_bound_iteratedDeriv_two_mul_smoothWindow12 {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) :
    ∃ M : ℝ, ∀ t ∈ Ici (0 : ℝ), |iteratedDeriv 2 (fun τ ↦ smoothWindow12 τ * f τ) t| ≤ M := by
  let g : ℝ → ℝ := fun τ ↦ smoothWindow12 τ * f τ
  have hg : ContDiff ℝ 2 g := contDiff_smoothWindow12.mul hf
  obtain ⟨tm, _, htm⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0, by norm_num⟩ : (Icc (0 : ℝ) 3).Nonempty)
    (hg.continuous_iteratedDeriv' 2).abs.continuousOn
  refine ⟨|iteratedDeriv 2 g tm|, fun t (ht : 0 ≤ t) ↦ ?_⟩
  by_cases ht3 : t ≤ 3
  · exact htm ⟨ht, ht3⟩
  · push Not at ht3
    have hev : g =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds ht3] with y hy
      simp [g, smoothWindow12_of_ge_three hy.le]
    have hd2 : iteratedDeriv 2 g t = 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv.deriv_eq]
      simp
    rw [hd2, abs_zero]
    exact abs_nonneg _

/-! ### 2. Joint Non-Vacuity Witness for `fourStep_buoy_reconstruction` -/

private lemma abs_hodographPhi_scaled_witness_lt_quarter :
    let S : ℝ := ∑' k : ℕ, besselRoot k * |shorelineWeight k| / shorelineFreq 1 k
    let c : ℝ := 1 / (4 * (96 * S + 1))
    let ψ_b : ℝ → ℝ := fun τ' ↦ c * witnessBuoyPsi τ'
    0 < c ∧
      (∀ t ∈ Ici (0 : ℝ), |iteratedDeriv 2 ψ_b t| ≤ c * 96) ∧
      |hodographPhi 1 ψ_b 1 1| < 1 / 4 := by
  intro S c ψ_b
  have hsum : Summable (fun k : ℕ ↦ besselRoot k * |shorelineWeight k| / shorelineFreq 1 k) :=
    summable_besselRoot_mul_abs_shorelineWeight_div_freq zero_lt_one
  have hS_nn : 0 ≤ S := tsum_nonneg fun k ↦
    div_nonneg (mul_nonneg (besselRoot_pos k).le (abs_nonneg _))
      (shorelineFreq_pos zero_lt_one k).le
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hC3 : ContDiff ℝ 3 witnessBuoyPsi := contDiff_witnessBuoyPsi
  have hC2 : ContDiff ℝ 2 witnessBuoyPsi := hC3.of_le (by norm_num)
  have hbdd_w : ∀ t ∈ Ici (0 : ℝ), |iteratedDeriv 2 witnessBuoyPsi t| ≤ 96 :=
    (witnessBuoyPsi_joint_nonvacuity zero_lt_one zero_lt_one).2.2.2.2.2.2.1
  have hψ_C2 : ContDiff ℝ 2 ψ_b := contDiff_const.mul hC2
  have hbdd_ψ : ∀ t ∈ Ici (0 : ℝ), |iteratedDeriv 2 ψ_b t| ≤ c * 96 := fun t ht ↦ by
    have hd2 : iteratedDeriv 2 ψ_b t = c * iteratedDeriv 2 witnessBuoyPsi t := by
      dsimp only [ψ_b]
      rw [iteratedDeriv_const_mul_field]
    rw [hd2, abs_mul, abs_of_pos hc_pos]
    exact mul_le_mul_of_nonneg_left (hbdd_w t ht) hc_pos.le
  have hterm : ∀ k : ℕ,
      ‖besselRoot k * modalIntCoeff 1 ψ_b k 1 *
          Real.besselJ 1 (besselRoot k * Real.sqrt (1 / 1))‖ ≤
        (192 * c) * (besselRoot k * |shorelineWeight k| / shorelineFreq 1 k) := by
    intro k
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (besselRoot_pos k)]
    have hJ : |Real.besselJ 1 (besselRoot k * Real.sqrt (1 / 1))| ≤ 1 := by
      simpa using Real.abs_besselJ_natCast_le_one 1 (besselRoot k * Real.sqrt (1 / 1))
    have hint : |∫ ξ in (0 : ℝ)..1,
        (1 - Real.cos (Real.sqrt (shorelineFreq 1 k) * (1 - ξ))) * iteratedDeriv 2 ψ_b ξ| ≤
        192 * c := by
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
        (C := 192 * c) fun ξ hξ ↦ by
        rw [uIoc_of_le zero_le_one] at hξ
        rw [Real.norm_eq_abs, abs_mul]
        have hcos : |1 - Real.cos (Real.sqrt (shorelineFreq 1 k) * (1 - ξ))| ≤ 2 := by
          calc |1 - Real.cos (Real.sqrt (shorelineFreq 1 k) * (1 - ξ))|
              ≤ |(1 : ℝ)| + |Real.cos (Real.sqrt (shorelineFreq 1 k) * (1 - ξ))| := abs_sub _ _
            _ ≤ 1 + 1 := by simpa using Real.abs_cos_le_one _
            _ = 2 := by norm_num
        have h2 := hbdd_ψ ξ hξ.1.le
        calc |1 - Real.cos (Real.sqrt (shorelineFreq 1 k) * (1 - ξ))| * |iteratedDeriv 2 ψ_b ξ|
            ≤ 2 * (c * 96) := mul_le_mul hcos h2 (abs_nonneg _) (by positivity)
          _ = 192 * c := by ring
      simpa [Real.norm_eq_abs] using hnorm
    have hfreq_pos : 0 < shorelineFreq 1 k := shorelineFreq_pos zero_lt_one k
    have hmod_le : |modalIntCoeff 1 ψ_b k 1| ≤
        (|shorelineWeight k| / shorelineFreq 1 k) * (192 * c) := by
      rw [modalIntCoeff_eq_integral_one_sub_cos zero_lt_one hψ_C2 k 1, abs_mul, abs_div,
        abs_of_pos hfreq_pos]
      exact mul_le_mul_of_nonneg_left hint (div_nonneg (abs_nonneg _) hfreq_pos.le)
    have hmod_nn : 0 ≤ (|shorelineWeight k| / shorelineFreq 1 k) * (192 * c) :=
      mul_nonneg (div_nonneg (abs_nonneg _) hfreq_pos.le) (by positivity)
    calc besselRoot k * |modalIntCoeff 1 ψ_b k 1| *
            |Real.besselJ 1 (besselRoot k * Real.sqrt (1 / 1))|
        ≤ besselRoot k * ((|shorelineWeight k| / shorelineFreq 1 k) * (192 * c)) * 1 := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left hmod_le (besselRoot_pos k).le) hJ
            (abs_nonneg _) (mul_nonneg (besselRoot_pos k).le hmod_nn)
      _ = (192 * c) * (besselRoot k * |shorelineWeight k| / shorelineFreq 1 k) := by ring
  have hsum_dom : Summable (fun k : ℕ ↦
      (192 * c) * (besselRoot k * |shorelineWeight k| / shorelineFreq 1 k)) :=
    hsum.mul_left (192 * c)
  have hsum_abs : Summable (fun k : ℕ ↦
      ‖besselRoot k * modalIntCoeff 1 ψ_b k 1 *
        Real.besselJ 1 (besselRoot k * Real.sqrt (1 / 1))‖) :=
    hsum_dom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  have htsum_le : |∑' k : ℕ, besselRoot k * modalIntCoeff 1 ψ_b k 1 *
      Real.besselJ 1 (besselRoot k * Real.sqrt (1 / 1))| ≤ (192 * c) * S := by
    calc |∑' k : ℕ, besselRoot k * modalIntCoeff 1 ψ_b k 1 *
            Real.besselJ 1 (besselRoot k * Real.sqrt (1 / 1))|
        ≤ ∑' k : ℕ, ‖besselRoot k * modalIntCoeff 1 ψ_b k 1 *
            Real.besselJ 1 (besselRoot k * Real.sqrt (1 / 1))‖ :=
          norm_tsum_le_tsum_norm hsum_abs
      _ ≤ ∑' k : ℕ, (192 * c) * (besselRoot k * |shorelineWeight k| / shorelineFreq 1 k) :=
          hsum_abs.tsum_le_tsum hterm hsum_dom
      _ = (192 * c) * S := tsum_mul_left
  have hphi_le : |hodographPhi 1 ψ_b 1 1| ≤ 96 * c * S := by
    rw [hodographPhi_def, abs_mul, abs_mul]
    have hpre : |(1 : ℝ) / (2 * 1)| * |Real.sqrt (1 / 1)| = 1 / 2 := by
      rw [div_one, Real.sqrt_one, abs_one, mul_one, abs_of_pos (by norm_num)]
      norm_num
    rw [hpre]
    linarith
  have hstrict : 96 * c * S < 1 / 4 := by
    dsimp only [c]
    rw [show 96 * (1 / (4 * (96 * S + 1))) * S = (96 * S) / (4 * (96 * S + 1)) by ring,
      div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  exact ⟨hc_pos, hbdd_ψ, hphi_le.trans_lt hstrict⟩

/-- Joint intended-domain non-vacuity witness for `fourStep_buoy_reconstruction`: exhibits an
explicit non-trivial smooth causal buoy potential $\psi_b(\tau) = c\,\tau^4 e^{-\tau}$ ($\tau > 0$)
and piecewise-affine non-breaking physical NSWE fields $(\eta, u)$ on two disjoint open
neighborhoods covering $(0, 0)$ and $(L, t_b)$, simultaneously satisfying every hypothesis and
conclusion of `fourStep_buoy_reconstruction` with $\psi_b(1) \neq 0$ and
$\eta(L, t_b) + u(L, t_b)^2 / 2 \neq 0$. -/
theorem fourStep_buoy_reconstruction_nonvacuity :
    let S : ℝ := ∑' k : ℕ, besselRoot k * |shorelineWeight k| / shorelineFreq 1 k
    let c : ℝ := 1 / (4 * (96 * S + 1))
    let ψ_b : ℝ → ℝ := fun τ' ↦ c * witnessBuoyPsi τ'
    let ψ_sh : ℝ → ℝ := shorelinePsi 1 ψ_b
    let φ₁ : ℝ := hodographPhi 1 ψ_b 1 1
    let ψ₁ : ℝ := hodographPsi 1 ψ_b 1 1
    let L : ℝ := 1 - ψ₁ + φ₁ ^ 2 / 2
    let t_b : ℝ := 1 + φ₁
    let V₀ : Set (ℝ × ℝ) := Ioo (-1 / 4) (1 / 4) ×ˢ Ioo (-1 / 4) (1 / 4)
    let V₁ : Set (ℝ × ℝ) := Ioo (L - 1 / 4) (L + 1 / 4) ×ˢ Ioo (t_b - 1 / 4) (t_b + 1 / 4)
    let η : ℝ → ℝ → ℝ := fun _ t ↦ if t < 1 / 2 then 0 else (ψ₁ - φ₁ ^ 2 / 2) + φ₁ * (t_b - t)
    let u : ℝ → ℝ → ℝ := fun _ t ↦ if t < 1 / 2 then 0 else φ₁
    let x_sh : ℝ → ℝ := fun _ ↦ 0
    let R : ℝ → ℝ := fun _ ↦ 0
    let F : ℂ → ℂ := fun s ↦ laplaceTransform ψ_sh s * (shorelineTransfer 1 s)⁻¹
    let ψ_rec : ℝ → ℝ := bromwichHalfPlaneReal 1 F
    0 < c ∧
      |φ₁| < 1 / 4 ∧
      ψ_b 1 = c * Real.exp (-1) ∧
      ψ_b 1 ≠ 0 ∧
      η L t_b + (u L t_b) ^ 2 / 2 = ψ_b 1 ∧
      η L t_b + (u L t_b) ^ 2 / 2 ≠ 0 ∧
      SolvesDimensionlessNSWEOn η u (V₀ ∪ V₁) ∧
      (x_sh 0, 0) ∈ V₀ ∪ V₁ ∧
      (L, t_b) ∈ V₀ ∪ V₁ ∧
      cgCoord η u (L, t_b) = (1, 1) ∧
      (u (x_sh 0) 0 = -deriv R 0 ∧
        cgCoord η u (x_sh 0, 0) = (0, shorelineTau R 0) ∧
        ψ_sh (shorelineTau R 0) = shorelinePsiFromRunup R 0) ∧
      EqOn ψ_rec ψ_b (Ici 0) ∧
      (hodographPsi 1 ψ_rec 0 1 = ψ_sh 1 ∧
        hodographPsi 1 ψ_rec 1 1 = ψ_b 1 ∧
        hodographPhi 1 ψ_rec 1 1 = hodographPhi 1 ψ_b 1 1) ∧
      (IsBuoyCurveAt L (hodographPhi 1 ψ_rec) (hodographPsi 1 ψ_rec) 1 1 ∧
        invCgCoord (hodographPhi 1 ψ_rec) (hodographPsi 1 ψ_rec) (1, 1) = (L, t_b) ∧
        invCgEta (hodographPhi 1 ψ_rec) (hodographPsi 1 ψ_rec) 1 1 = η L t_b ∧
        invCgVel (hodographPhi 1 ψ_rec) 1 1 = u L t_b) := by
  intro S c ψ_b ψ_sh φ₁ ψ₁ L t_b V₀ V₁ η u x_sh R F ψ_rec
  obtain ⟨hc_pos, hbdd_ψ, hφ_lt⟩ := abs_hodographPhi_scaled_witness_lt_quarter
  obtain ⟨hφ_gt, hφ_ub⟩ := abs_lt.mp hφ_lt
  have htb_gt : 1 / 2 < t_b := by dsimp [t_b]; linarith
  have hψ₁_eq : ψ₁ = ψ_b 1 := hodographPsi_right_boundary zero_lt_one ψ_b 1
  have hψb1_val : ψ_b 1 = c * Real.exp (-1) := by
    dsimp only [ψ_b]
    rw [witnessBuoyPsi_of_pos zero_lt_one, one_pow, one_mul]
  have hψb1_ne : ψ_b 1 ≠ 0 := by
    rw [hψb1_val]
    exact mul_ne_zero hc_pos.ne' (Real.exp_ne_zero _)
  have hC2_w : ContDiff ℝ 2 witnessBuoyPsi := contDiff_witnessBuoyPsi.of_le (by norm_num)
  have hψ_C2 : ContDiff ℝ 2 ψ_b := contDiff_const.mul hC2_w
  have hψ0 : ψ_b 0 = 0 := by simp [ψ_b]
  have hdψ0 : deriv ψ_b 0 = 0 := by
    have hd : HasDerivAt ψ_b 0 0 := by
      have h := ((hC2_w.differentiable (by norm_num) 0).hasDerivAt.const_mul c)
      have h0' : deriv witnessBuoyPsi 0 = 0 :=
        (witnessBuoyPsi_joint_nonvacuity zero_lt_one zero_lt_one).2.2.2.2.1
      rw [h0', mul_zero] at h
      exact h
    exact hd.deriv
  have hNSWE : SolvesDimensionlessNSWEOn η u (V₀ ∪ V₁) := by
    rw [solvesDimensionlessNSWEOn_def]
    refine ⟨fun p hp ↦ ?_, fun x t hp ↦ ?_⟩
    · rcases hp with hp0 | hp1
      · have ht_lt : p.2 < 1 / 2 := by linarith [hp0.2.2]
        have hev_η : Function.uncurry η =ᶠ[𝓝 p] fun _ ↦ (0 : ℝ) := by
          filter_upwards [(continuous_snd.isOpen_preimage _ isOpen_Iio).mem_nhds ht_lt] with q hq
          dsimp only [Function.uncurry_def, η]
          exact ite_eq_left_iff.mpr fun h ↦ absurd hq h
        have hev_u : Function.uncurry u =ᶠ[𝓝 p] fun _ ↦ (0 : ℝ) := by
          filter_upwards [(continuous_snd.isOpen_preimage _ isOpen_Iio).mem_nhds ht_lt] with q hq
          dsimp only [Function.uncurry_def, u]
          exact ite_eq_left_iff.mpr fun h ↦ absurd hq h
        exact ⟨(differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq hev_η,
          (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq hev_u⟩
      · have ht_gt : 1 / 2 < p.2 := by linarith [hp1.2.1]
        have hev_η : Function.uncurry η =ᶠ[𝓝 p]
            fun q : ℝ × ℝ ↦ (ψ₁ - φ₁ ^ 2 / 2) + φ₁ * (t_b - q.2) := by
          filter_upwards [(continuous_snd.isOpen_preimage _ isOpen_Ioi).mem_nhds ht_gt] with q hq
          dsimp only [Function.uncurry_def, η]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (show 1 / 2 < q.2 from hq).le)
        have hev_u : Function.uncurry u =ᶠ[𝓝 p] fun _ ↦ φ₁ := by
          filter_upwards [(continuous_snd.isOpen_preimage _ isOpen_Ioi).mem_nhds ht_gt] with q hq
          dsimp only [Function.uncurry_def, u]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (show 1 / 2 < q.2 from hq).le)
        have hd_aff : DifferentiableAt ℝ
            (fun q : ℝ × ℝ ↦ (ψ₁ - φ₁ ^ 2 / 2) + φ₁ * (t_b - q.2)) p :=
          (differentiableAt_const _).add
            ((differentiableAt_const _).mul ((differentiableAt_const _).sub differentiableAt_snd))
        exact ⟨hd_aff.congr_of_eventuallyEq hev_η,
          (differentiableAt_const φ₁).congr_of_eventuallyEq hev_u⟩
    · rcases hp with hp0 | hp1
      · have ht_lt : t < 1 / 2 := by linarith [hp0.2.2]
        have hev_t : (fun t' ↦ η x t') =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
          filter_upwards [Iio_mem_nhds ht_lt] with t' ht'
          dsimp only [η]
          exact ite_eq_left_iff.mpr fun h ↦ absurd ht' h
        have hux : u x t = 0 := by
          dsimp only [u]
          exact ite_eq_left_iff.mpr fun h ↦ absurd ht_lt h
        have hd_ηt : deriv (fun t' ↦ η x t') t = 0 := hev_t.deriv_eq.trans (deriv_const t 0)
        have hd_ux : deriv (fun x' ↦ u x' t) x = 0 := deriv_const x _
        have hd_ηx : deriv (fun x' ↦ η x' t) x = 0 := deriv_const x _
        have hd_ut : deriv (fun t' ↦ u x t') t = 0 := by
          have hev_ut : (fun t' ↦ u x t') =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
            filter_upwards [Iio_mem_nhds ht_lt] with t' ht'
            dsimp only [u]
            exact ite_eq_left_iff.mpr fun h ↦ absurd ht' h
          exact hev_ut.deriv_eq.trans (deriv_const t 0)
        rw [hux, hd_ηt, hd_ux, hd_ηx, hd_ut]
        constructor <;> ring
      · have ht_gt : 1 / 2 < t := by linarith [hp1.2.1]
        have hev_ηt : (fun t' ↦ η x t') =ᶠ[𝓝 t]
            fun t' ↦ (ψ₁ - φ₁ ^ 2 / 2) + φ₁ * (t_b - t') := by
          filter_upwards [Ioi_mem_nhds ht_gt] with t' ht'
          dsimp only [η]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (show 1 / 2 < t' from ht').le)
        have hev_ut : (fun t' ↦ u x t') =ᶠ[𝓝 t] fun _ ↦ φ₁ := by
          filter_upwards [Ioi_mem_nhds ht_gt] with t' ht'
          dsimp only [u]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (show 1 / 2 < t' from ht').le)
        have hd_aff : HasDerivAt (fun t' ↦ (ψ₁ - φ₁ ^ 2 / 2) + φ₁ * (t_b - t')) (-φ₁) t := by
          have h1 : HasDerivAt (fun t' : ℝ ↦ t_b - t') (-1) t := by
            simpa using (hasDerivAt_id' t).const_sub t_b
          have h2 : HasDerivAt (fun t' : ℝ ↦ φ₁ * (t_b - t')) (-φ₁) t := by
            simpa using h1.const_mul φ₁
          exact h2.const_add (ψ₁ - φ₁ ^ 2 / 2)
        have hd_ηt : deriv (fun t' ↦ η x t') t = -φ₁ := hev_ηt.deriv_eq.trans hd_aff.deriv
        have hd_ut : deriv (fun t' ↦ u x t') t = 0 := hev_ut.deriv_eq.trans (deriv_const t φ₁)
        have hd_ux : deriv (fun x' ↦ u x' t) x = 0 := deriv_const x _
        have hd_ηx : deriv (fun x' ↦ η x' t) x = 0 := deriv_const x _
        have hd_totx : deriv (fun x' ↦ x' + η x' t) x = 1 := by
          have hηx : (fun x' ↦ x' + η x' t) = fun x' ↦ x' + η 0 t := by
            ext x'; rfl
          rw [hηx]
          exact ((hasDerivAt_id' x).add_const (η 0 t)).deriv
        have hux : u x t = φ₁ := by
          dsimp only [u]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht_gt.le)
        rw [hux, hd_ηt, hd_ut, hd_ux, hd_ηx, hd_totx]
        constructor <;> ring
  have hmem0 : (x_sh 0, 0) ∈ V₀ ∪ V₁ :=
    Or.inl ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have hmemL : (L, t_b) ∈ V₀ ∪ V₁ :=
    Or.inr ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hη_L : η L t_b = ψ₁ - φ₁ ^ 2 / 2 := by
    dsimp only [η]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr htb_gt.le)]
    ring
  have hu_L : u L t_b = φ₁ := by
    dsimp only [u]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr htb_gt.le)
  have hcg_L : cgCoord η u (L, t_b) = (1, 1) := by
    refine Prod.ext ?_ ?_
    · rw [cgCoord_fst, hη_L]
      dsimp only [L]
      ring
    · rw [cgCoord_snd, hu_L]
      dsimp only [t_b]
      ring
  have hτ_sh : 0 ≤ shorelineTau R 0 := by
    rw [shorelineTau_apply]
    dsimp only [R]
    rw [deriv_const]
    norm_num
  have hx_sh_ev : ∀ᶠ t' in 𝓝 (0 : ℝ), x_sh t' + η (x_sh t') t' = 0 := by
    filter_upwards [Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)] with t' ht'
    dsimp only [x_sh, η]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (show t' < 1 / 2 from ht') h, add_zero]
  have hR_ev : ∀ᶠ t' in 𝓝 (0 : ℝ), R t' = η (x_sh t') t' := by
    filter_upwards [Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)] with t' ht'
    dsimp only [x_sh, R, η]
    exact (ite_eq_left_iff.mpr fun h ↦ absurd ht' h).symm
  have hslope : 1 + deriv (fun x' ↦ η x' 0) (x_sh 0) ≠ 0 := by
    rw [deriv_const]; norm_num
  have hCG_sh : hodographPsi 1 ψ_b (cgCoord η u (x_sh 0, 0)).1 (cgCoord η u (x_sh 0, 0)).2 =
      cgPsiVal η u (x_sh 0) 0 := by
    have h00 : cgCoord η u (x_sh 0, 0) = (0, 0) := by
      refine Prod.ext ?_ ?_
      · rw [cgCoord_fst]
        dsimp only [x_sh, η]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num : (0 : ℝ) < 1 / 2) h, add_zero]
      · rw [cgCoord_snd]
        dsimp only [x_sh, u]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num : (0 : ℝ) < 1 / 2) h, sub_zero]
    rw [h00, hodographPsi_init hψ0, cgPsiVal_apply]
    dsimp only [x_sh, η, u]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num : (0 : ℝ) < 1 / 2) h,
      ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num : (0 : ℝ) < 1 / 2) h]
    norm_num
  have h4 := fourStep_buoy_reconstruction zero_lt_one zero_le_one hτ_sh
    (differentiableAt_const (0 : ℝ)) hx_sh_ev hR_ev hNSWE hmem0 hslope hCG_sh hcg_L
    (by rw [cgPhiVal_apply, hu_L]) (by rw [cgPsiVal_apply, hη_L, hu_L]; ring)
    (eqOn_refl _ _) hψ_C2 hψ0 hdψ0 hbdd_ψ zero_lt_one
  have henergy : η L t_b + (u L t_b) ^ 2 / 2 = ψ_b 1 := by
    rw [hη_L, hu_L, hψ₁_eq]; ring
  exact ⟨hc_pos, hφ_lt, hψb1_val, hψb1_ne, henergy, by rwa [henergy], hNSWE, hmem0, hmemL, hcg_L,
    h4.1, h4.2.1, ⟨h4.2.2.1.1, h4.2.2.1.2.1, h4.2.2.1.2.2.2⟩, h4.2.2.2⟩

/-! ### 3. Joint Non-Vacuity Witnesses for Stitched Offshore Recovery Theorems -/

private lemma smoothWindow12_mul_admissible {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    let ψ_b : ℝ → ℝ := fun τ ↦ smoothWindow12 τ * f τ
    ContDiff ℝ 2 ψ_b ∧ ψ_b 0 = 0 ∧ deriv ψ_b 0 = 0 ∧ EqOn ψ_b f (Icc 1 2) ∧
      ∃ M : ℝ, ∀ t ∈ Ici (0 : ℝ), |iteratedDeriv 2 ψ_b t| ≤ M := by
  intro ψ_b
  refine ⟨contDiff_smoothWindow12.mul hf, by simp [ψ_b], ?_,
    fun t ht ↦ by simp [ψ_b, smoothWindow12_eq_one_on_Icc ht],
    exists_bound_iteratedDeriv_two_mul_smoothWindow12 hf⟩
  have h1 := (contDiff_smoothWindow12.differentiable (by norm_num) 0).hasDerivAt
  have h2 := (hf.differentiable (by norm_num) 0).hasDerivAt
  exact (h1.mul h2).deriv.trans
    (by rw [deriv_smoothWindow12_zero, smoothWindow12_of_nonpos le_rfl]; ring)

/-- Joint intended-domain non-vacuity witness for `stitched_boussinesq_twoSoliton_recovery`:
multiplying Hirota's two-soliton buoy profile (`L = 200`, `q₁ = 1/10`, `q₂ = 1/5`, `ε₁ = ε₂ = -1`,
`t₁ = 60`, `t₂ = 65`) by `smoothWindow12` yields a globally $C^2$ causal buoy potential with
$\psi_b(0) = \psi_b'(0) = 0$ and globally bounded $\psi_b''$ on $[0, \infty)$ that matches the
two-soliton trace on $[1, 2]$ and satisfies every hypothesis and conclusion of
`stitched_boussinesq_twoSoliton_recovery` with non-vanishing trace at $\tau = 3 / 2$. -/
theorem stitched_boussinesq_twoSoliton_recovery_nonvacuity :
    let I : Set ℝ := Icc 1 2
    let ψ_b : ℝ → ℝ :=
      fun τ ↦ smoothWindow12 τ * boussinesqBuoyData 200 (1 / 10) (1 / 5) (-1) (-1) 60 65 τ
    let ψ_sh : ℝ → ℝ := shorelinePsi 200 ψ_b
    let F : ℂ → ℂ := fun s ↦ laplaceTransform ψ_sh s * (shorelineTransfer 200 s)⁻¹
    let ηOff : ℝ → ℝ → ℝ := boussinesqTwoSoliton (1 / 10) (1 / 5) (-1) (-1) 60 65
    I ⊆ Ici 0 ∧
      EqOn ψ_b (boussinesqBuoyData 200 (1 / 10) (1 / 5) (-1) (-1) 60 65) I ∧
      ContDiff ℝ 2 ψ_b ∧
      ψ_b 0 = 0 ∧
      deriv ψ_b 0 = 0 ∧
      (∃ M : ℝ, ∀ t ∈ Ici (0 : ℝ), |iteratedDeriv 2 ψ_b t| ≤ M) ∧
      boussinesqBuoyData 200 (1 / 10) (1 / 5) (-1) (-1) 60 65 (3 / 2) ≠ 0 ∧
      ψ_b (3 / 2) ≠ 0 ∧
      (∀ t ∈ I,
        bromwichHalfPlaneReal 1 F t = boussinesqBuoyData 200 (1 / 10) (1 / 5) (-1) (-1) 60 65 t) ∧
      SolvesClassicalBoussinesq ηOff ∧
      SolvesDimensionalBoussinesq 5 (98 / 10) (boussinesqDimEta 5 (98 / 10) ηOff) ∧
      (∀ x₁ x₂ tEvent : ℝ,
        (solitonPhase (1 / 10) (-1) 60 x₁ tEvent = 0 ↔
          x₁ = -1 * solitonSpeed (1 / 10) * (tEvent - 60)) ∧
        (solitonPhase (1 / 5) (-1) 65 x₂ tEvent = 0 ↔
          x₂ = -1 * solitonSpeed (1 / 5) * (tEvent - 65))) := by
  intro I ψ_b ψ_sh F ηOff
  have hI : I ⊆ Ici 0 := fun _ ht ↦ zero_le_one.trans ht.1
  have h_target_C2 : ContDiff ℝ 2 (boussinesqBuoyData 200 (1 / 10) (1 / 5) (-1) (-1) 60 65) := by
    rw [boussinesqBuoyData_def]
    have hinf := (contDiff_boussinesqTwoSoliton (1 / 10) (1 / 5) (-1) (-1) 60 65).comp
      ((contDiff_const (c := (200 : ℝ))).prodMk contDiff_id)
    exact hinf.of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨hψ, hψ0, hdψ0, hstitch, M, hbdd⟩ := smoothWindow12_mul_admissible h_target_C2
  have hne_target : boussinesqBuoyData 200 (1 / 10) (1 / 5) (-1) (-1) 60 65 (3 / 2) ≠ 0 := by
    rw [boussinesqBuoyData_apply]
    exact (boussinesqTwoSoliton_pos (by norm_num) (by norm_num) _ _ _ _ _ _).ne'
  have hne_ψb : ψ_b (3 / 2) ≠ 0 := by
    have h32 : ψ_b (3 / 2) = boussinesqBuoyData 200 (1 / 10) (1 / 5) (-1) (-1) 60 65 (3 / 2) :=
      hstitch ⟨by norm_num, by norm_num⟩
    rwa [h32]
  have hrec := stitched_boussinesq_twoSoliton_recovery (L := 200) (σ_L := 200) (M := M) (σ := 1)
    (q₁ := 1 / 10) (q₂ := 1 / 5) (ε₁ := -1) (ε₂ := -1) (t₁ := 60) (t₂ := 65)
    (H₀ := 5) (g := 98 / 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hI (eqOn_refl _ _) hstitch hψ hψ0 hdψ0 hbdd
    zero_lt_one
  exact ⟨hI, hstitch, hψ, hψ0, hdψ0, ⟨M, hbdd⟩, hne_target, hne_ψb, hrec.1, hrec.2.1, hrec.2.2.1,
    hrec.2.2.2⟩

/-- Joint intended-domain non-vacuity witness for `stitched_synolakisSoliton_recovery`:
multiplying the Synolakis single-soliton buoy profile (`L = 200`, `H₀ = 5`, `g = 98 / 10`) by
`smoothWindow12` yields a globally $C^2$ causal buoy potential satisfying every hypothesis and
conclusion of `stitched_synolakisSoliton_recovery` on `[1, 2]` with non-vanishing trace at
$\tau = 3 / 2$. -/
theorem stitched_synolakisSoliton_recovery_nonvacuity :
    let I : Set ℝ := Icc 1 2
    let c : ℝ := linearWaveSpeed (98 / 10) 5
    let ψ_b : ℝ → ℝ := fun τ ↦ smoothWindow12 τ * synolakisSoliton c (98 / 10) 200 τ
    let ψ_sh : ℝ → ℝ := shorelinePsi 200 ψ_b
    let F : ℂ → ℂ := fun s ↦ laplaceTransform ψ_sh s * (shorelineTransfer 200 s)⁻¹
    I ⊆ Ici 0 ∧
      EqOn ψ_b (fun t ↦ synolakisSoliton c (98 / 10) 200 t) I ∧
      ContDiff ℝ 2 ψ_b ∧
      ψ_b 0 = 0 ∧
      deriv ψ_b 0 = 0 ∧
      (∃ M : ℝ, ∀ t ∈ Ici (0 : ℝ), |iteratedDeriv 2 ψ_b t| ≤ M) ∧
      synolakisSoliton c (98 / 10) 200 (3 / 2) ≠ 0 ∧
      ψ_b (3 / 2) ≠ 0 ∧
      SolvesLinearSWEWaveEq c (synolakisSoliton c (98 / 10)) ∧
      ∀ x tEvent : ℝ, (x - 200) / c + tEvent ∈ I →
        synolakisSoliton c (98 / 10) x tEvent =
          bromwichHalfPlaneReal 1 F ((x - 200) / c + tEvent) := by
  intro I c ψ_b ψ_sh F
  have hI : I ⊆ Ici 0 := fun _ ht ↦ zero_le_one.trans ht.1
  have h_target_C2 : ContDiff ℝ 2 (fun t ↦ synolakisSoliton c (98 / 10) 200 t) :=
    ((solvesLinearSWEWaveEq_def c _).mp
      (solvesLinearSWEWaveEq_synolakisSoliton c (98 / 10))).2.1 200
  obtain ⟨hψ, hψ0, hdψ0, hstitch, M, hbdd⟩ := smoothWindow12_mul_admissible h_target_C2
  have hne_target : synolakisSoliton c (98 / 10) 200 (3 / 2) ≠ 0 :=
    (synolakisSoliton_pos c (98 / 10) 200 (3 / 2)).ne'
  have hne_ψb : ψ_b (3 / 2) ≠ 0 := by
    have h32 : ψ_b (3 / 2) = synolakisSoliton c (98 / 10) 200 (3 / 2) :=
      hstitch ⟨by norm_num, by norm_num⟩
    rwa [h32]
  have hrec := stitched_synolakisSoliton_recovery (L := 200) (σ_L := 200) (M := M) (σ := 1)
    (g := 98 / 10) (H₀ := 5) (by norm_num) (by norm_num) (by norm_num) hI (eqOn_refl _ _)
    hstitch hψ hψ0 hdψ0 hbdd zero_lt_one
  exact ⟨hI, hstitch, hψ, hψ0, hdψ0, ⟨M, hbdd⟩, hne_target, hne_ψb, hrec.1, hrec.2⟩

private lemma synolakisNWave_benchmark_ne_zero :
    synolakisNWave (linearWaveSpeed (98 / 10) 5) (98 / 10) 200 (3 / 2) ≠ 0 := by
  have hc : linearWaveSpeed (98 / 10) 5 = 7 := by
    rw [linearWaveSpeed_def, show ((98 / 10 : ℝ) * 5) = 7 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [hc, synolakisNWave_def]
  set a₁ : ℝ := (200 + 7 * (3 / 2 - 100)) / (98 / 10)
  set a₂ : ℝ := (200 + 7 * (3 / 2 - 90)) / (98 / 10)
  have ha_rel : a₁ = a₂ - 50 / 7 := by dsimp [a₁, a₂]; norm_num
  have ha₂_neg : a₂ < 0 := by dsimp [a₂]; norm_num
  have hcosh_sub : Real.cosh a₁ =
      Real.cosh a₂ * Real.cosh (50 / 7) - Real.sinh a₂ * Real.sinh (50 / 7) := by
    rw [ha_rel, Real.cosh_sub]
  have hsinh_a₂ : Real.sinh a₂ < 0 := Real.sinh_neg_iff.mpr ha₂_neg
  have hsinh_50 : 0 < Real.sinh (50 / 7) := Real.sinh_pos_iff.mpr (by norm_num)
  have hcosh_50 : 2 < Real.cosh (50 / 7) := by
    rw [Real.cosh_eq]
    have hexp1 : 50 / 7 + 1 ≤ Real.exp (50 / 7) := Real.add_one_le_exp (50 / 7)
    have hexp2 : 0 < Real.exp (-(50 / 7)) := Real.exp_pos _
    linarith only [hexp1, hexp2]
  have hcosh_a₂_pos : 0 < Real.cosh a₂ := Real.cosh_pos a₂
  have hcosh_cmp : 2 * Real.cosh a₂ < Real.cosh a₁ := by
    have hmul : 2 * Real.cosh a₂ < Real.cosh a₂ * Real.cosh (50 / 7) := by
      simpa [mul_comm] using mul_lt_mul_of_pos_right hcosh_50 hcosh_a₂_pos
    have hprod : 0 < -(Real.sinh a₂ * Real.sinh (50 / 7)) :=
      neg_pos.mpr (mul_neg_of_neg_of_pos hsinh_a₂ hsinh_50)
    rw [hcosh_sub, sub_eq_add_neg]
    exact hmul.trans (lt_add_of_pos_right _ hprod)
  have hsq_cmp : 2 * (Real.cosh a₂) ^ 2 < (Real.cosh a₁) ^ 2 := by
    nlinarith only [hcosh_cmp, hcosh_a₂_pos]
  have hsech_lt : (Real.sech a₁) ^ 2 < (1 / 2 : ℝ) * (Real.sech a₂) ^ 2 := by
    rw [Real.sech_def, Real.sech_def, inv_pow, inv_pow,
      show (1 / 2 : ℝ) * ((Real.cosh a₂) ^ 2)⁻¹ = (2 * (Real.cosh a₂) ^ 2)⁻¹ by ring]
    exact inv_strictAnti₀ (by positivity) hsq_cmp
  linarith only [hsech_lt]

/-- Joint intended-domain non-vacuity witness for `stitched_synolakisNWave_recovery`:
multiplying the Synolakis N-wave buoy profile (`L = 200`, `H₀ = 5`, `g = 98 / 10`) by
`smoothWindow12` yields a globally $C^2$ causal buoy potential satisfying every hypothesis and
conclusion of `stitched_synolakisNWave_recovery` on `[1, 2]` with non-vanishing trace at
$\tau = 3 / 2$. -/
theorem stitched_synolakisNWave_recovery_nonvacuity :
    let I : Set ℝ := Icc 1 2
    let c : ℝ := linearWaveSpeed (98 / 10) 5
    let ψ_b : ℝ → ℝ := fun τ ↦ smoothWindow12 τ * synolakisNWave c (98 / 10) 200 τ
    let ψ_sh : ℝ → ℝ := shorelinePsi 200 ψ_b
    let F : ℂ → ℂ := fun s ↦ laplaceTransform ψ_sh s * (shorelineTransfer 200 s)⁻¹
    I ⊆ Ici 0 ∧
      EqOn ψ_b (fun t ↦ synolakisNWave c (98 / 10) 200 t) I ∧
      ContDiff ℝ 2 ψ_b ∧
      ψ_b 0 = 0 ∧
      deriv ψ_b 0 = 0 ∧
      (∃ M : ℝ, ∀ t ∈ Ici (0 : ℝ), |iteratedDeriv 2 ψ_b t| ≤ M) ∧
      synolakisNWave c (98 / 10) 200 (3 / 2) ≠ 0 ∧
      ψ_b (3 / 2) ≠ 0 ∧
      SolvesLinearSWEWaveEq c (synolakisNWave c (98 / 10)) ∧
      ∀ x tEvent : ℝ, (x - 200) / c + tEvent ∈ I →
        synolakisNWave c (98 / 10) x tEvent =
          bromwichHalfPlaneReal 1 F ((x - 200) / c + tEvent) := by
  intro I c ψ_b ψ_sh F
  have hI : I ⊆ Ici 0 := fun _ ht ↦ zero_le_one.trans ht.1
  have h_target_C2 : ContDiff ℝ 2 (fun t ↦ synolakisNWave c (98 / 10) 200 t) :=
    ((solvesLinearSWEWaveEq_def c _).mp
      (solvesLinearSWEWaveEq_synolakisNWave c (98 / 10))).2.1 200
  obtain ⟨hψ, hψ0, hdψ0, hstitch, M, hbdd⟩ := smoothWindow12_mul_admissible h_target_C2
  have hne_target : synolakisNWave c (98 / 10) 200 (3 / 2) ≠ 0 :=
    synolakisNWave_benchmark_ne_zero
  have hne_ψb : ψ_b (3 / 2) ≠ 0 := by
    have h32 : ψ_b (3 / 2) = synolakisNWave c (98 / 10) 200 (3 / 2) :=
      hstitch ⟨by norm_num, by norm_num⟩
    rwa [h32]
  have hrec := stitched_synolakisNWave_recovery (L := 200) (σ_L := 200) (M := M) (σ := 1)
    (g := 98 / 10) (H₀ := 5) (by norm_num) (by norm_num) (by norm_num) hI (eqOn_refl _ _)
    hstitch hψ hψ0 hdψ0 hbdd zero_lt_one
  exact ⟨hI, hstitch, hψ, hψ0, hdψ0, ⟨M, hbdd⟩, hne_target, hne_ψb, hrec.1, hrec.2⟩

end Papers.arxiv_2510_14177

end
