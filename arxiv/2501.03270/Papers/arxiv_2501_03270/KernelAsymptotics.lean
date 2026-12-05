module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kosto V. Mitov, Nikolay M. Yanev, "Markov
   branching process with infinite variance and non-homogeneous immigration with infinite mean",
   arXiv:2501.03270, https://arxiv.org/abs/2501.03270v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_03270.Model

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Kernel Asymptotics and Boundary Moment Remarks (Section 3)

Formalizes the asymptotic kernel lemmas and boundary moment comments of Mitov and Yanev
(arXiv:2501.03270v1, Section 3):
- Lemma 3.1: $q(t; s) / q(t) \to 1$ as $t \to \infty$ for fixed $s \in [0, 1)$,
- Lemma 3.2: $q(c t; \exp(-\lambda / W(\mu t))) / q(t) \to
  (c + \lambda^{-\gamma})^{-\alpha / \gamma}$ as $t \to \infty$ for $\lambda, c > 0$,
- Comment 3.1: finite offspring second factorial moment $\sum_{k=0}^\infty
  k(k-1)\nu(k) = 2b$ when $\gamma = 1$ and $L(x) \to b$,
- Comment 3.2: finite immigrant mean $\sum_{k=0}^\infty k\,\eta(k) = m$ when
  $\alpha = 1$ and $l(x) \to m$.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory Topology

namespace Papers.arxiv_2501_03270

namespace IsCriticalMBPNPI

variable {μ : ℝ} {ν η : PMF ℕ} {r : ℝ → ℝ} {γ α θ : ℝ} {L l LR : ℝ → ℝ}

/-- **Lemma 3.1**: For every fixed $s \in [0, 1)$,
$q(t; s) / q(t) \to 1$ as $t \to \infty$. -/
theorem lemma_3_1 (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) {s : ℝ}
    (hs : s ∈ Ico (0 : ℝ) 1) :
    Tendsto (fun t ↦ branchingImmigrationQ μ ν η t s / qZero μ ν η t) atTop (𝓝 1) := by
  let v₀ : ℝ := branchingScaleV ν (1 - s)⁻¹
  let W_ext : ℝ → ℝ := fun y ↦ if 0 ≤ y then branchingScaleW ν y else 0
  have hW_mono : Monotone W_ext := by
    intro y₁ y₂ hle
    dsimp only [W_ext]
    split_ifs with h₁ h₂ h₃
    · exact (strictMonoOn_branchingScaleW h.offspringMean_eq_one h.nu_one_lt_one).monotoneOn
        h₁ h₂ hle
    · exact absurd (h₁.trans hle) h₂
    · exact zero_le_one.trans (one_le_branchingScaleW ν y₂)
    · exact le_rfl
  have hW_meas : Measurable W_ext := hW_mono.measurable
  have hW_rv : IsRegularlyVarying W_ext γ⁻¹ :=
    h.isRegularlyVarying_scaleW.congr
      ((eventually_ge_atTop (0 : ℝ)).mono fun _ hy ↦ (ite_eq_left hy).symm)
  have hW_ratio : Tendsto (fun t ↦
      branchingScaleW ν (μ * t + v₀) / branchingScaleW ν (μ * t)) atTop (𝓝 1) := by
    have hunif := hW_rv.tendstoUniformlyOn_div hW_meas (a := (1 : ℝ)) (b := 2) zero_lt_one
    have h_ev_mem : ∀ᶠ t : ℝ in atTop, (μ * t + v₀) / (μ * t) ∈ Icc (1 : ℝ) 2 := by
      have hV_nn : 0 ≤ v₀ := by
        dsimp only [v₀]; rw [← branchingScaleV_one ν]
        exact (strictMonoOn_branchingScaleV h.offspringMean_eq_one h.nu_one_lt_one).monotoneOn
          le_rfl ((one_le_inv₀ (sub_pos.mpr hs.2)).mpr (by linarith [hs.1]))
          ((one_le_inv₀ (sub_pos.mpr hs.2)).mpr (by linarith [hs.1]))
      filter_upwards [eventually_gt_atTop (max 0 (v₀ / μ))] with t ht
      have ht0 : 0 < t := (le_max_left 0 _).trans_lt ht
      have hμt : 0 < μ * t := mul_pos h.hμ ht0
      have hv_lt : v₀ < t * μ := (div_lt_iff₀ h.hμ).mp ((le_max_right 0 _).trans_lt ht)
      rw [mem_Icc, le_div_iff₀ hμt, div_le_iff₀ hμt]
      exact ⟨by linarith, by linarith⟩
    have h_c_lim : Tendsto (fun t ↦ ((μ * t + v₀) / (μ * t)) ^ γ⁻¹) atTop (𝓝 (1 ^ γ⁻¹)) := by
      refine ((continuous_id.continuousAt.rpow_const (Or.inl one_ne_zero)).tendsto.comp ?_)
      have h_split : (fun t ↦ (μ * t + v₀) / (μ * t)) =ᶠ[atTop]
          fun t ↦ 1 + v₀ * (μ * t)⁻¹ := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        field_simp [h.hμ.ne', ht.ne']
      have h_lim1 : Tendsto (fun t ↦ 1 + v₀ * (μ * t)⁻¹) atTop (𝓝 (1 + v₀ * 0)) :=
        tendsto_const_nhds.add
          (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop h.hμ)))
      rw [mul_zero, add_zero] at h_lim1
      exact h_lim1.congr' (EventuallyEq.symm h_split)
    rw [Real.one_rpow] at h_c_lim
    rw [Metric.tendsto_atTop] at h_c_lim ⊢
    intro ε hε
    obtain ⟨U₁, hU₁⟩ := eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp hunif (ε / 2) (half_pos hε))
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp <|
      (eventually_gt_atTop (0 : ℝ)).and <| h_ev_mem.and <|
      ((tendsto_id.const_mul_atTop h.hμ).eventually_ge_atTop U₁).and <|
      (eventually_atTop.mpr (h_c_lim (ε / 2) (half_pos hε)))
    refine ⟨T₁, fun t ht ↦ ?_⟩
    obtain ⟨ht0, hmem, hμt_ge, hc⟩ := hT₁ t ht
    have hμt : 0 < μ * t := mul_pos h.hμ ht0
    have hu' := hU₁ (μ * t) hμt_ge ((μ * t + v₀) / (μ * t)) hmem
    have hnum_nn : 0 ≤ μ * t + v₀ := by
      have := (mem_Icc.mp hmem).1; rw [le_div_iff₀ hμt] at this; linarith
    dsimp only [W_ext] at hu'
    rw [div_mul_cancel₀ _ hμt.ne', ite_eq_left hnum_nn, ite_eq_left hμt.le,
      Real.dist_eq, abs_sub_comm] at hu'
    rw [Real.dist_eq] at hc ⊢
    linarith [abs_sub_le (branchingScaleW ν (μ * t + v₀) / branchingScaleW ν (μ * t))
      (((μ * t + v₀) / (μ * t)) ^ γ⁻¹) 1]
  have hPsi_ratio : Tendsto (fun t ↦
      immigrantScalePsi η (branchingScaleW ν (μ * t + v₀)) /
        immigrantScalePsi η (branchingScaleW ν (μ * t))) atTop (𝓝 1) := by
    have hunif := h.isRegularlyVarying_immigrantScalePsi.tendstoUniformlyOn_div
      h.monotone_immigrantScalePsi.measurable (a := (1 / 2 : ℝ)) (b := 2) (by norm_num)
    have hW_top : Tendsto (fun t ↦ branchingScaleW ν (μ * t)) atTop atTop :=
      h.tendsto_scaleW_atTop.comp (tendsto_id.const_mul_atTop h.hμ)
    have h_c_lim : Tendsto (fun t ↦
        (branchingScaleW ν (μ * t + v₀) / branchingScaleW ν (μ * t)) ^ α) atTop (𝓝 (1 ^ α)) :=
      ((continuous_id.continuousAt.rpow_const (Or.inl one_ne_zero)).tendsto.comp hW_ratio)
    rw [Real.one_rpow] at h_c_lim
    rw [Metric.tendsto_atTop] at hW_ratio h_c_lim ⊢
    intro ε hε
    obtain ⟨U₁, hU₁⟩ := eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp hunif (ε / 2) (half_pos hε))
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp <|
      (hW_top.eventually_ge_atTop (max 1 U₁)).and <|
      (eventually_atTop.mpr (hW_ratio (1 / 2) (by norm_num))).and <|
      (eventually_atTop.mpr (h_c_lim (ε / 2) (half_pos hε)))
    refine ⟨T₁, fun t ht ↦ ?_⟩
    obtain ⟨hWt_ge, hWr, hc⟩ := hT₁ t ht
    have hWt_pos : 0 < branchingScaleW ν (μ * t) :=
      zero_lt_one.trans_le ((le_max_left 1 U₁).trans hWt_ge)
    rw [Real.dist_eq, abs_lt] at hWr
    have hmem : branchingScaleW ν (μ * t + v₀) / branchingScaleW ν (μ * t) ∈ Icc (1 / 2 : ℝ) 2 :=
      ⟨by linarith, by linarith⟩
    have hu' := hU₁ _ ((le_max_right 1 U₁).trans hWt_ge) _ hmem
    rw [div_mul_cancel₀ _ hWt_pos.ne', Real.dist_eq, abs_sub_comm] at hu'
    rw [Real.dist_eq] at hc ⊢
    linarith [abs_sub_le
      (immigrantScalePsi η (branchingScaleW ν (μ * t + v₀)) /
        immigrantScalePsi η (branchingScaleW ν (μ * t)))
      ((branchingScaleW ν (μ * t + v₀) / branchingScaleW ν (μ * t)) ^ α) 1]
  have h_inv_ratio := hPsi_ratio.inv₀ one_ne_zero
  rw [inv_one] at h_inv_ratio
  refine h_inv_ratio.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [h.q_eq_inv_psi_W ht hs, h.qZero_eq_inv_psi_W ht, inv_div, div_inv_eq_mul,
    div_eq_mul_inv, mul_comm]

/-- **Lemma 3.2**: For $\lambda > 0$, $c > 0$, and
$s(t) = \exp(-\lambda / W(\mu t))$,
$$\lim_{t \to \infty} \frac{q(c t; s(t))}{q(t)} = (c + \lambda^{-\gamma})^{-\alpha / \gamma}.$$ -/
theorem lemma_3_2 (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) {lam c : ℝ}
    (hlam : 0 < lam) (hc : 0 < c) :
    Tendsto (fun t ↦
      branchingImmigrationQ μ ν η (c * t) (Real.exp (-lam / branchingScaleW ν (μ * t))) /
        qZero μ ν η t)
      atTop (𝓝 ((c + lam ^ (-γ)) ^ (-α / γ))) := by
  let s : ℝ → ℝ := fun t ↦ Real.exp (-lam / branchingScaleW ν (μ * t))
  have hW_top : Tendsto (fun t ↦ branchingScaleW ν (μ * t)) atTop atTop :=
    h.tendsto_scaleW_atTop.comp (tendsto_id.const_mul_atTop h.hμ)
  have hs_mem : ∀ t : ℝ, s t ∈ Ico (0 : ℝ) 1 := fun t ↦ by
    have hW_pos : 0 < branchingScaleW ν (μ * t) :=
      zero_lt_one.trans_le (one_le_branchingScaleW ν (μ * t))
    refine ⟨(Real.exp_pos _).le, Real.exp_lt_one_iff.mpr ?_⟩
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hlam) hW_pos
  have h_one_sub_s : Tendsto (fun t ↦ (1 - s t)⁻¹ / (lam⁻¹ * branchingScaleW ν (μ * t)))
      atTop (𝓝 1) := by
    have h_exp_lim : Tendsto (fun x : ℝ ↦ (1 - Real.exp (-x)) / x) (𝓝[>] 0) (𝓝 1) := by
      have hd : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-x)) 1 0 := by
        have := ((hasDerivAt_id (0 : ℝ)).neg.exp).const_sub 1
        simpa using this
      have h_sl := hd.tendsto_slope_zero.mono_left
        (nhdsWithin_mono (0 : ℝ) fun _ (hx : _ ∈ Ioi (0 : ℝ)) ↦ ne_of_gt hx)
      refine h_sl.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      simp [div_eq_mul_inv, mul_comm]
    have h_pos_arg : Tendsto (fun t ↦ lam / branchingScaleW ν (μ * t)) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hW_top).const_mul lam
      · exact Eventually.of_forall fun t ↦
          div_pos hlam (zero_lt_one.trans_le (one_le_branchingScaleW ν (μ * t)))
    have h_rat := (h_exp_lim.comp h_pos_arg).inv₀ one_ne_zero
    rw [inv_one] at h_rat
    refine h_rat.congr fun t ↦ ?_
    dsimp only [s, Function.comp_apply]
    have hW_pos : 0 < branchingScaleW ν (μ * t) :=
      zero_lt_one.trans_le (one_le_branchingScaleW ν (μ * t))
    rw [show -lam / branchingScaleW ν (μ * t) = -(lam / branchingScaleW ν (μ * t)) by ring]
    field_simp [hlam.ne', hW_pos.ne']
  let V_ext : ℝ → ℝ := fun x ↦ if 1 ≤ x then branchingScaleV ν x else 0
  have hV_meas : Measurable V_ext := by
    have hmono : Monotone V_ext := by
      intro x₁ x₂ hle
      dsimp only [V_ext]
      split_ifs with h₁ h₂ h₃
      · exact (strictMonoOn_branchingScaleV h.offspringMean_eq_one h.nu_one_lt_one).monotoneOn
          h₁ h₂ hle
      · exact absurd (h₁.trans hle) h₂
      · rw [← branchingScaleV_one ν]
        exact (strictMonoOn_branchingScaleV h.offspringMean_eq_one h.nu_one_lt_one).monotoneOn
          le_rfl h₃ h₃
      · exact le_rfl
    exact hmono.measurable
  have hV_rv : IsRegularlyVarying V_ext γ :=
    h.isRegularlyVarying_scaleV.congr
      ((eventually_ge_atTop (1 : ℝ)).mono fun _ hx ↦ (ite_eq_left hx).symm)
  let W_ext : ℝ → ℝ := fun y ↦ if 0 ≤ y then branchingScaleW ν y else 0
  have hW_meas : Measurable W_ext := by
    have hmono : Monotone W_ext := by
      intro y₁ y₂ hle
      dsimp only [W_ext]
      split_ifs with h₁ h₂ h₃
      · exact (strictMonoOn_branchingScaleW h.offspringMean_eq_one h.nu_one_lt_one).monotoneOn
          h₁ h₂ hle
      · exact absurd (h₁.trans hle) h₂
      · exact zero_le_one.trans (one_le_branchingScaleW ν y₂)
      · exact le_rfl
    exact hmono.measurable
  have hW_rv : IsRegularlyVarying W_ext γ⁻¹ :=
    h.isRegularlyVarying_scaleW.congr
      ((eventually_ge_atTop (0 : ℝ)).mono fun _ hy ↦ (ite_eq_left hy).symm)
  have hV_ratio : Tendsto (fun t ↦
      branchingScaleV ν (1 - s t)⁻¹ / (μ * t)) atTop (𝓝 (lam ^ (-γ))) := by
    have hunif := hV_rv.tendstoUniformlyOn_div hV_meas
      (a := lam⁻¹ / 2) (b := 2 * lam⁻¹) (half_pos (inv_pos.mpr hlam))
    have h_c_lim : Tendsto (fun t ↦
        ((1 - s t)⁻¹ / branchingScaleW ν (μ * t)) ^ γ) atTop (𝓝 ((lam⁻¹) ^ γ)) := by
      refine ((continuous_id.continuousAt.rpow_const
        (Or.inl (inv_pos.mpr hlam).ne')).tendsto.comp ?_)
      have h_mul := h_one_sub_s.const_mul (lam⁻¹)
      rw [mul_one] at h_mul
      refine h_mul.congr fun t ↦ ?_
      have hW_pos : 0 < branchingScaleW ν (μ * t) :=
        zero_lt_one.trans_le (one_le_branchingScaleW ν (μ * t))
      field_simp [hlam.ne', hW_pos.ne']
    rw [Real.inv_rpow hlam.le, ← Real.rpow_neg hlam.le] at h_c_lim
    rw [Metric.tendsto_atTop] at h_one_sub_s h_c_lim ⊢
    intro ε hε
    obtain ⟨U₁, hU₁⟩ := eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp hunif (ε / 2) (half_pos hε))
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp <|
      (eventually_gt_atTop (0 : ℝ)).and <|
      (hW_top.eventually_ge_atTop (max 1 U₁)).and <|
      (eventually_atTop.mpr (h_one_sub_s (1 / 2) (by norm_num))).and <|
      (eventually_atTop.mpr (h_c_lim (ε / 2) (half_pos hε)))
    refine ⟨T₁, fun t ht ↦ ?_⟩
    obtain ⟨ht0, hWt_ge, h1s, hc_ev⟩ := hT₁ t ht
    have hWt1 : 1 ≤ branchingScaleW ν (μ * t) := (le_max_left 1 U₁).trans hWt_ge
    have hWt_pos : 0 < branchingScaleW ν (μ * t) := zero_lt_one.trans_le hWt1
    rw [Real.dist_eq, abs_lt] at h1s
    have h_ratio_bounds : (1 - s t)⁻¹ / branchingScaleW ν (μ * t) ∈
        Icc (lam⁻¹ / 2) (2 * lam⁻¹) := by
      have h1s_lo : 1 / 2 ≤ (1 - s t)⁻¹ / (lam⁻¹ * branchingScaleW ν (μ * t)) := by linarith
      have h1s_hi : (1 - s t)⁻¹ / (lam⁻¹ * branchingScaleW ν (μ * t)) ≤ 2 := by linarith
      rw [le_div_iff₀ (mul_pos (inv_pos.mpr hlam) hWt_pos)] at h1s_lo
      rw [div_le_iff₀ (mul_pos (inv_pos.mpr hlam) hWt_pos)] at h1s_hi
      rw [mem_Icc, le_div_iff₀ hWt_pos, div_le_iff₀ hWt_pos]
      exact ⟨by linarith, by linarith⟩
    have hu' := hU₁ _ ((le_max_right 1 U₁).trans hWt_ge) _ h_ratio_bounds
    dsimp only [V_ext] at hu'
    rw [div_mul_cancel₀ _ hWt_pos.ne', ite_eq_left hWt1,
      ite_eq_left ((one_le_inv₀ (sub_pos.mpr (hs_mem t).2)).mpr (by linarith [(hs_mem t).1])),
      branchingScaleV_branchingScaleW h.offspringMean_eq_one h.nu_one_lt_one
        (mul_nonneg h.hμ.le ht0.le), Real.dist_eq, abs_sub_comm] at hu'
    rw [Real.dist_eq] at hc_ev ⊢
    linarith [abs_sub_le (branchingScaleV ν (1 - s t)⁻¹ / (μ * t))
      (((1 - s t)⁻¹ / branchingScaleW ν (μ * t)) ^ γ) (lam ^ (-γ))]
  have h_sum_ratio : Tendsto (fun t ↦
      (μ * (c * t) + branchingScaleV ν (1 - s t)⁻¹) / (μ * t)) atTop
      (𝓝 (c + lam ^ (-γ))) := by
    have h_eq : (fun t ↦ (μ * (c * t) + branchingScaleV ν (1 - s t)⁻¹) / (μ * t)) =ᶠ[atTop]
        fun t ↦ c + branchingScaleV ν (1 - s t)⁻¹ / (μ * t) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      field_simp [h.hμ.ne', ht.ne']
    have h_lim := (tendsto_const_nhds (x := c)).add hV_ratio
    exact h_lim.congr' (EventuallyEq.symm h_eq)
  have hcl_pos : 0 < c + lam ^ (-γ) := add_pos hc (Real.rpow_pos_of_pos hlam _)
  have hW_ratio : Tendsto (fun t ↦
      branchingScaleW ν (μ * (c * t) + branchingScaleV ν (1 - s t)⁻¹) /
        branchingScaleW ν (μ * t)) atTop (𝓝 ((c + lam ^ (-γ)) ^ γ⁻¹)) := by
    have hunif := hW_rv.tendstoUniformlyOn_div hW_meas
      (a := (c + lam ^ (-γ)) / 2) (b := 2 * (c + lam ^ (-γ))) (half_pos hcl_pos)
    have h_c_lim : Tendsto (fun t ↦
        ((μ * (c * t) + branchingScaleV ν (1 - s t)⁻¹) / (μ * t)) ^ γ⁻¹) atTop
        (𝓝 ((c + lam ^ (-γ)) ^ γ⁻¹)) :=
      ((continuous_id.continuousAt.rpow_const (Or.inl hcl_pos.ne')).tendsto.comp h_sum_ratio)
    rw [Metric.tendsto_atTop] at h_sum_ratio h_c_lim ⊢
    intro ε hε
    obtain ⟨U₁, hU₁⟩ := eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp hunif (ε / 2) (half_pos hε))
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp <|
      (eventually_gt_atTop (0 : ℝ)).and <|
      ((tendsto_id.const_mul_atTop h.hμ).eventually_ge_atTop U₁).and <|
      (eventually_atTop.mpr (h_sum_ratio ((c + lam ^ (-γ)) / 2) (half_pos hcl_pos))).and <|
      (eventually_atTop.mpr (h_c_lim (ε / 2) (half_pos hε)))
    refine ⟨T₁, fun t ht ↦ ?_⟩
    obtain ⟨ht0, hμt_ge, hs_b, hc_ev⟩ := hT₁ t ht
    have hμt : 0 < μ * t := mul_pos h.hμ ht0
    rw [Real.dist_eq, abs_lt] at hs_b
    have hmem : (μ * (c * t) + branchingScaleV ν (1 - s t)⁻¹) / (μ * t) ∈
        Icc ((c + lam ^ (-γ)) / 2) (2 * (c + lam ^ (-γ))) :=
      ⟨by linarith, by linarith⟩
    have hu' := hU₁ (μ * t) hμt_ge _ hmem
    have hnum_nn : 0 ≤ μ * (c * t) + branchingScaleV ν (1 - s t)⁻¹ := by
      have h1 := (mem_Icc.mp hmem).1
      rw [le_div_iff₀ hμt] at h1
      nlinarith [half_pos hcl_pos]
    dsimp only [W_ext] at hu'
    rw [div_mul_cancel₀ _ hμt.ne', ite_eq_left hnum_nn, ite_eq_left hμt.le,
      Real.dist_eq, abs_sub_comm] at hu'
    rw [Real.dist_eq] at hc_ev ⊢
    linarith [abs_sub_le
      (branchingScaleW ν (μ * (c * t) + branchingScaleV ν (1 - s t)⁻¹) / branchingScaleW ν (μ * t))
      (((μ * (c * t) + branchingScaleV ν (1 - s t)⁻¹) / (μ * t)) ^ γ⁻¹)
      ((c + lam ^ (-γ)) ^ γ⁻¹)]
  have hcl_pow_pos : 0 < (c + lam ^ (-γ)) ^ γ⁻¹ := Real.rpow_pos_of_pos hcl_pos _
  have hPsi_ratio : Tendsto (fun t ↦
      immigrantScalePsi η (branchingScaleW ν (μ * (c * t) + branchingScaleV ν (1 - s t)⁻¹)) /
        immigrantScalePsi η (branchingScaleW ν (μ * t))) atTop
      (𝓝 ((c + lam ^ (-γ)) ^ (α / γ))) := by
    have hunif := h.isRegularlyVarying_immigrantScalePsi.tendstoUniformlyOn_div
      h.monotone_immigrantScalePsi.measurable
      (a := (c + lam ^ (-γ)) ^ γ⁻¹ / 2) (b := 2 * (c + lam ^ (-γ)) ^ γ⁻¹)
      (half_pos hcl_pow_pos)
    have h_c_lim : Tendsto (fun t ↦
        (branchingScaleW ν (μ * (c * t) + branchingScaleV ν (1 - s t)⁻¹) /
          branchingScaleW ν (μ * t)) ^ α) atTop
        (𝓝 (((c + lam ^ (-γ)) ^ γ⁻¹) ^ α)) :=
      ((continuous_id.continuousAt.rpow_const (Or.inl hcl_pow_pos.ne')).tendsto.comp hW_ratio)
    rw [← Real.rpow_mul hcl_pos.le, show γ⁻¹ * α = α / γ by ring] at h_c_lim
    rw [Metric.tendsto_atTop] at hW_ratio h_c_lim ⊢
    intro ε hε
    obtain ⟨U₁, hU₁⟩ := eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp hunif (ε / 2) (half_pos hε))
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp <|
      (hW_top.eventually_ge_atTop (max 1 U₁)).and <|
      (eventually_atTop.mpr (hW_ratio ((c + lam ^ (-γ)) ^ γ⁻¹ / 2) (half_pos hcl_pow_pos))).and <|
      (eventually_atTop.mpr (h_c_lim (ε / 2) (half_pos hε)))
    refine ⟨T₁, fun t ht ↦ ?_⟩
    obtain ⟨hWt_ge, hWr, hc_ev⟩ := hT₁ t ht
    have hWt_pos : 0 < branchingScaleW ν (μ * t) :=
      zero_lt_one.trans_le ((le_max_left 1 U₁).trans hWt_ge)
    rw [Real.dist_eq, abs_lt] at hWr
    have hmem : branchingScaleW ν (μ * (c * t) + branchingScaleV ν (1 - s t)⁻¹) /
        branchingScaleW ν (μ * t) ∈
        Icc ((c + lam ^ (-γ)) ^ γ⁻¹ / 2) (2 * (c + lam ^ (-γ)) ^ γ⁻¹) :=
      ⟨by linarith, by linarith⟩
    have hu' := hU₁ _ ((le_max_right 1 U₁).trans hWt_ge) _ hmem
    rw [div_mul_cancel₀ _ hWt_pos.ne', Real.dist_eq, abs_sub_comm] at hu'
    rw [Real.dist_eq] at hc_ev ⊢
    linarith [abs_sub_le
      (immigrantScalePsi η (branchingScaleW ν (μ * (c * t) + branchingScaleV ν (1 - s t)⁻¹)) /
        immigrantScalePsi η (branchingScaleW ν (μ * t)))
      ((branchingScaleW ν (μ * (c * t) + branchingScaleV ν (1 - s t)⁻¹) /
        branchingScaleW ν (μ * t)) ^ α)
      ((c + lam ^ (-γ)) ^ (α / γ))]
  have h_inv_ratio := hPsi_ratio.inv₀ (Real.rpow_pos_of_pos hcl_pos _).ne'
  rw [← Real.rpow_neg hcl_pos.le, ← neg_div] at h_inv_ratio
  refine h_inv_ratio.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [h.q_eq_inv_psi_W (mul_nonneg hc.le ht) (hs_mem t), h.qZero_eq_inv_psi_W ht, inv_div,
    div_inv_eq_mul, div_eq_mul_inv, mul_comm]

/-! ### 4. Comments 3.1–3.2 (Boundary Finite-Variance and Finite-Mean Cases) -/

/-- **Comment 3.1**: When $\gamma = 1$ and $L(x) \to b \in (0, \infty)$ as
$x \to \infty$, the offspring law $\nu$ has finite second factorial moment
$\sum_{k=0}^\infty k(k-1)\nu(k) = 2b < \infty$ (finite offspring variance). -/
theorem comment_3_1_finite_offspring_variance (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    (hγ1 : γ = 1) {b : ℝ} (hb : Tendsto L atTop (𝓝 b)) :
    Summable (fun k : ℕ ↦ (k : ℝ) * ((k : ℝ) - 1) * (ν k).toReal) ∧
      ∑' k : ℕ, (k : ℝ) * ((k : ℝ) - 1) * (ν k).toReal = 2 * b := by
  have h_diff_lim : Tendsto (fun s : ℝ ↦
      2 * ((TauCeti.Probability.pgf id ν.toMeasure s - s) / (1 - s) ^ 2)) (𝓝[<] 1) (𝓝 (2 * b)) := by
    have hsub : Tendsto (fun s : ℝ ↦ 1 - s) (𝓝[<] 1) (𝓝 0) := by
      have h1 : Tendsto (fun s : ℝ ↦ (1 : ℝ) - s) (𝓝 1) (𝓝 (1 - 1)) :=
        tendsto_const_nhds.sub tendsto_id
      rw [sub_self] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    have h_inv_top : Tendsto (fun s : ℝ ↦ (1 - s)⁻¹) (𝓝[<] 1) atTop :=
      tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsub
        (eventually_mem_nhdsWithin.mono fun _ hs ↦ sub_pos.mpr hs))
    refine ((hb.comp h_inv_top).const_mul 2).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
    have h1s : 0 < 1 - s := sub_pos.mpr hs.2
    dsimp only [Function.comp_apply]
    rw [h.hf s ⟨hs.1.le, hs.2⟩, hγ1]
    have hpow : (1 - s) ^ ((1 : ℝ) + 1) = (1 - s) ^ 2 := by norm_num
    rw [hpow, add_sub_cancel_left, mul_div_cancel_left₀ _ (pow_ne_zero 2 h1s.ne')]
  have h_poly : ∀ (k : ℕ) (s : ℝ),
      2 * (s ^ k - (k : ℝ) * s + ((k : ℝ) - 1)) =
        (1 - s) ^ 2 * ∑ j ∈ Finset.range k, (2 * (j : ℝ)) * s ^ (k - 1 - j) := by
    intro k s
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
      have h_shift : ∑ j ∈ Finset.range k, (2 * (j : ℝ)) * s ^ (k - j) =
          s * ∑ j ∈ Finset.range k, (2 * (j : ℝ)) * s ^ (k - 1 - j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk : 1 ≤ k - j := Nat.sub_pos_of_lt (Finset.mem_range.mp hj)
        have hpow_s : s * s ^ (k - 1 - j) = s ^ (k - j) := by
          rw [← pow_succ', show k - 1 - j + 1 = k - j by omega]
        calc (2 * (j : ℝ)) * s ^ (k - j) = (2 * (j : ℝ)) * (s * s ^ (k - 1 - j)) := by rw [hpow_s]
          _ = s * ((2 * (j : ℝ)) * s ^ (k - 1 - j)) := by ring
      rw [h_shift]
      calc 2 * (s ^ (k + 1) - ((k + 1 : ℕ) : ℝ) * s + (((k + 1 : ℕ) : ℝ) - 1))
          = s * (2 * (s ^ k - (k : ℝ) * s + ((k : ℝ) - 1))) + (1 - s) ^ 2 * (2 * (k : ℝ)) := by
            push_cast; ring
        _ = s * ((1 - s) ^ 2 * ∑ j ∈ Finset.range k, (2 * (j : ℝ)) * s ^ (k - 1 - j)) +
            (1 - s) ^ 2 * (2 * (k : ℝ)) := by rw [← ih]
        _ = (1 - s) ^ 2 * (s * ∑ j ∈ Finset.range k, (2 * (j : ℝ)) * s ^ (k - 1 - j) +
            2 * (k : ℝ)) := by ring
  have h_part_bound : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, (k : ℝ) * ((k : ℝ) - 1) * (ν k).toReal ≤ 2 * b := by
    intro N
    have h_lim_N : Tendsto (fun s : ℝ ↦
        ∑ k ∈ Finset.range N, (ν k).toReal *
          ∑ j ∈ Finset.range k, (2 * (j : ℝ)) * s ^ (k - 1 - j))
        (𝓝[<] 1) (𝓝 (∑ k ∈ Finset.range N, (k : ℝ) * ((k : ℝ) - 1) * (ν k).toReal)) := by
      induction N with
      | zero => simp
      | succ n ih =>
        simp only [Finset.sum_range_succ]
        refine ih.add ?_
        clear ih
        have h_inner : Tendsto (fun s : ℝ ↦
            ∑ j ∈ Finset.range n, (2 * (j : ℝ)) * s ^ (n - 1 - j))
            (𝓝[<] 1) (𝓝 (∑ j ∈ Finset.range n, (2 * (j : ℝ)))) := by
          induction n with
          | zero => simp
          | succ r ihr =>
            simp only [Finset.sum_range_succ]
            have h_shift_r : Tendsto (fun s : ℝ ↦
                ∑ j ∈ Finset.range r, (2 * (j : ℝ)) * s ^ (r - j))
                (𝓝[<] 1) (𝓝 (∑ j ∈ Finset.range r, (2 * (j : ℝ)))) := by
              have h_mul := (tendsto_id.mono_left nhdsWithin_le_nhds).mul ihr
              rw [one_mul] at h_mul
              refine h_mul.congr fun s ↦ ?_
              dsimp only [id_eq]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              have hjr : 1 ≤ r - j := Nat.sub_pos_of_lt (Finset.mem_range.mp hj)
              rw [← mul_left_comm, ← pow_succ', show r - 1 - j + 1 = r - j by omega]
            refine h_shift_r.add ?_
            simp
        have h_sum_id : ∑ j ∈ Finset.range n, (2 * (j : ℝ)) = (n : ℝ) * ((n : ℝ) - 1) := by
          clear h_inner
          induction n with
          | zero => simp
          | succ r ihr =>
            rw [Finset.sum_range_succ, ihr]; push_cast; ring
        rw [h_sum_id] at h_inner
        simpa [mul_comm] using h_inner.const_mul (ν n).toReal
    have h_int_eq : ∀ s ∈ Ioo (0 : ℝ) 1,
        Integrable (fun k : ℕ ↦ ∑ j ∈ Finset.range k, (2 * (j : ℝ)) * s ^ (k - 1 - j))
          ν.toMeasure ∧
        2 * ((TauCeti.Probability.pgf id ν.toMeasure s - s) / (1 - s) ^ 2) =
          ∫ k : ℕ, (∑ j ∈ Finset.range k, (2 * (j : ℝ)) * s ^ (k - 1 - j)) ∂ν.toMeasure := by
      intro s hs
      have h1s : 0 < 1 - s := sub_pos.mpr hs.2
      have h1s2 : (1 - s) ^ 2 ≠ 0 := pow_ne_zero 2 h1s.ne'
      have hint_s : Integrable (fun k : ℕ ↦ s ^ k) ν.toMeasure :=
        TauCeti.Probability.integrable_pow_of_abs_le_one aemeasurable_id
          (abs_le.mpr ⟨by linarith [hs.1], hs.2.le⟩)
      have hint_k : Integrable (fun k : ℕ ↦ (k : ℝ)) ν.toMeasure :=
        h.hasFiniteOffspringMean.integrable_natCast
      have hint_poly : Integrable (fun k : ℕ ↦
          2 * (s ^ k - (k : ℝ) * s + ((k : ℝ) - 1))) ν.toMeasure :=
        (((hint_s.sub (hint_k.mul_const s)).add (hint_k.sub (integrable_const 1))).const_mul 2)
      have h_id_fn : (fun k : ℕ ↦ ∑ j ∈ Finset.range k, (2 * (j : ℝ)) * s ^ (k - 1 - j)) =
          fun k : ℕ ↦ ((1 - s) ^ 2)⁻¹ * (2 * (s ^ k - (k : ℝ) * s + ((k : ℝ) - 1))) := by
        ext k
        rw [h_poly k s, inv_mul_cancel_left₀ h1s2]
      refine ⟨h_id_fn ▸ hint_poly.const_mul ((1 - s) ^ 2)⁻¹, ?_⟩
      have h_lin : ∫ k : ℕ, 2 * (s ^ k - (k : ℝ) * s + ((k : ℝ) - 1)) ∂ν.toMeasure =
          2 * ((∫ k : ℕ, s ^ k ∂ν.toMeasure) - s * (∫ k : ℕ, (k : ℝ) ∂ν.toMeasure) +
            ((∫ k : ℕ, (k : ℝ) ∂ν.toMeasure) - 1)) := by
        rw [integral_const_mul]
        congr 1
        have h1 : (∫ k : ℕ, (s ^ k - (k : ℝ) * s + ((k : ℝ) - 1)) ∂ν.toMeasure) =
            (∫ k : ℕ, (s ^ k - (k : ℝ) * s) ∂ν.toMeasure) +
              (∫ k : ℕ, ((k : ℝ) - 1) ∂ν.toMeasure) :=
          integral_add (hint_s.sub (hint_k.mul_const s)) (hint_k.sub (integrable_const 1))
        have h2 : (∫ k : ℕ, (s ^ k - (k : ℝ) * s) ∂ν.toMeasure) =
            (∫ k : ℕ, s ^ k ∂ν.toMeasure) - (∫ k : ℕ, (k : ℝ) * s ∂ν.toMeasure) :=
          integral_sub hint_s (hint_k.mul_const s)
        have h3 : (∫ k : ℕ, ((k : ℝ) - 1) ∂ν.toMeasure) =
            (∫ k : ℕ, (k : ℝ) ∂ν.toMeasure) - (∫ _ : ℕ, (1 : ℝ) ∂ν.toMeasure) :=
          integral_sub hint_k (integrable_const 1)
        rw [h1, h2, h3, integral_mul_const, integral_const]
        simp only [probReal_univ, one_smul]
        ring
      have hmean : ∫ k : ℕ, (k : ℝ) ∂ν.toMeasure = 1 := by
        simpa [offspringMean_def] using h.offspringMean_eq_one
      rw [h_id_fn, integral_const_mul, h_lin, ← TauCeti.Probability.pgf_def, hmean]
      change 2 * ((TauCeti.Probability.pgf id ν.toMeasure s - s) / (1 - s) ^ 2) =
        ((1 - s) ^ 2)⁻¹ * (2 * (TauCeti.Probability.pgf id ν.toMeasure s - s * 1 + (1 - 1)))
      field_simp [h1s2]
      ring
    refine le_of_tendsto_of_tendsto h_lim_N h_diff_lim ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
    obtain ⟨hint_series, heq_series⟩ := h_int_eq s hs
    rw [heq_series]
    have h_fin_eq : ∑ k ∈ Finset.range N, (ν k).toReal *
        ∑ j ∈ Finset.range k, (2 * (j : ℝ)) * s ^ (k - 1 - j) =
        ∫ k in (Finset.range N : Set ℕ),
          (∑ j ∈ Finset.range k, (2 * (j : ℝ)) * s ^ (k - 1 - j)) ∂ν.toMeasure := by
      rw [setIntegral_finset (Finset.range N) hint_series.integrableOn]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), mul_comm]
    rw [h_fin_eq]
    exact setIntegral_le_integral hint_series (Eventually.of_forall fun k ↦
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (by positivity) (pow_nonneg hs.1.le _))
  have hfact_nn : ∀ k : ℕ, 0 ≤ (k : ℝ) * ((k : ℝ) - 1) := fun k ↦ by
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hk0)
      exact mul_nonneg (Nat.cast_nonneg k) (by linarith)
  have hsumm : Summable (fun k : ℕ ↦ (k : ℝ) * ((k : ℝ) - 1) * (ν k).toReal) :=
    summable_of_sum_range_le (fun k ↦ mul_nonneg (hfact_nn k) ENNReal.toReal_nonneg) h_part_bound
  refine ⟨hsumm, le_antisymm (hsumm.tsum_le_of_sum_range_le h_part_bound) ?_⟩
  have hint_fact : Integrable (fun k : ℕ ↦ (k : ℝ) * ((k : ℝ) - 1)) ν.toMeasure := by
    refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hfact_nn),
      lintegral_countable']
    have h_eq_tsum : (∑' k : ℕ, ENNReal.ofReal ((k : ℝ) * ((k : ℝ) - 1)) * ν.toMeasure {k}) =
        ENNReal.ofReal (∑' k : ℕ, (k : ℝ) * ((k : ℝ) - 1) * (ν k).toReal) := by
      rw [ENNReal.ofReal_tsum_of_nonneg
        (fun k ↦ mul_nonneg (hfact_nn k) ENNReal.toReal_nonneg) hsumm]
      refine tsum_congr fun k ↦ ?_
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        ENNReal.ofReal_mul (hfact_nn k), ENNReal.ofReal_toReal (PMF.apply_ne_top ν k)]
    rw [h_eq_tsum]
    exact ENNReal.ofReal_lt_top
  have h_fact_tsum : ∫ k : ℕ, (k : ℝ) * ((k : ℝ) - 1) ∂ν.toMeasure =
      ∑' k : ℕ, (k : ℝ) * ((k : ℝ) - 1) * (ν k).toReal := by
    rw [integral_countable hint_fact]
    refine tsum_congr fun k ↦ ?_
    simp [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), mul_comm]
  have h_le_diff : ∀ s ∈ Ioo (0 : ℝ) 1,
      2 * ((TauCeti.Probability.pgf id ν.toMeasure s - s) / (1 - s) ^ 2) ≤
        ∑' k : ℕ, (k : ℝ) * ((k : ℝ) - 1) * (ν k).toReal := by
    intro s hs
    have h1s : 0 < 1 - s := sub_pos.mpr hs.2
    have h1s2 : (1 - s) ^ 2 ≠ 0 := pow_ne_zero 2 h1s.ne'
    have hint_s : Integrable (fun k : ℕ ↦ s ^ k) ν.toMeasure :=
      TauCeti.Probability.integrable_pow_of_abs_le_one aemeasurable_id
        (abs_le.mpr ⟨by linarith [hs.1], hs.2.le⟩)
    have hint_k : Integrable (fun k : ℕ ↦ (k : ℝ)) ν.toMeasure :=
      h.hasFiniteOffspringMean.integrable_natCast
    have hint_poly : Integrable (fun k : ℕ ↦
        2 * (s ^ k - (k : ℝ) * s + ((k : ℝ) - 1))) ν.toMeasure :=
      (((hint_s.sub (hint_k.mul_const s)).add (hint_k.sub (integrable_const 1))).const_mul 2)
    have h_id_fn : (fun k : ℕ ↦ ∑ j ∈ Finset.range k, (2 * (j : ℝ)) * s ^ (k - 1 - j)) =
        fun k : ℕ ↦ ((1 - s) ^ 2)⁻¹ * (2 * (s ^ k - (k : ℝ) * s + ((k : ℝ) - 1))) := by
      ext k
      rw [h_poly k s, inv_mul_cancel_left₀ h1s2]
    have hint_series : Integrable (fun k : ℕ ↦
        ∑ j ∈ Finset.range k, (2 * (j : ℝ)) * s ^ (k - 1 - j)) ν.toMeasure :=
      h_id_fn ▸ hint_poly.const_mul ((1 - s) ^ 2)⁻¹
    have h_lin : ∫ k : ℕ, 2 * (s ^ k - (k : ℝ) * s + ((k : ℝ) - 1)) ∂ν.toMeasure =
        2 * ((∫ k : ℕ, s ^ k ∂ν.toMeasure) - s * (∫ k : ℕ, (k : ℝ) ∂ν.toMeasure) +
          ((∫ k : ℕ, (k : ℝ) ∂ν.toMeasure) - 1)) := by
      rw [integral_const_mul]
      congr 1
      have h1 : (∫ k : ℕ, (s ^ k - (k : ℝ) * s + ((k : ℝ) - 1)) ∂ν.toMeasure) =
          (∫ k : ℕ, (s ^ k - (k : ℝ) * s) ∂ν.toMeasure) +
            (∫ k : ℕ, ((k : ℝ) - 1) ∂ν.toMeasure) :=
        integral_add (hint_s.sub (hint_k.mul_const s)) (hint_k.sub (integrable_const 1))
      have h2 : (∫ k : ℕ, (s ^ k - (k : ℝ) * s) ∂ν.toMeasure) =
          (∫ k : ℕ, s ^ k ∂ν.toMeasure) - (∫ k : ℕ, (k : ℝ) * s ∂ν.toMeasure) :=
        integral_sub hint_s (hint_k.mul_const s)
      have h3 : (∫ k : ℕ, ((k : ℝ) - 1) ∂ν.toMeasure) =
          (∫ k : ℕ, (k : ℝ) ∂ν.toMeasure) - (∫ _ : ℕ, (1 : ℝ) ∂ν.toMeasure) :=
        integral_sub hint_k (integrable_const 1)
      rw [h1, h2, h3, integral_mul_const, integral_const]
      simp only [probReal_univ, one_smul]
      ring
    have hmean : ∫ k : ℕ, (k : ℝ) ∂ν.toMeasure = 1 := by
      simpa [offspringMean_def] using h.offspringMean_eq_one
    have heq_series : 2 * ((TauCeti.Probability.pgf id ν.toMeasure s - s) / (1 - s) ^ 2) =
        ∫ k : ℕ, (∑ j ∈ Finset.range k, (2 * (j : ℝ)) * s ^ (k - 1 - j)) ∂ν.toMeasure := by
      rw [h_id_fn, integral_const_mul, h_lin, ← TauCeti.Probability.pgf_def, hmean]
      change 2 * ((TauCeti.Probability.pgf id ν.toMeasure s - s) / (1 - s) ^ 2) =
        ((1 - s) ^ 2)⁻¹ * (2 * (TauCeti.Probability.pgf id ν.toMeasure s - s * 1 + (1 - 1)))
      field_simp [h1s2]
      ring
    rw [heq_series, ← h_fact_tsum]
    refine integral_mono hint_series hint_fact fun k ↦ ?_
    have h_sum_id : ∑ j ∈ Finset.range k, (2 * (j : ℝ)) = (k : ℝ) * ((k : ℝ) - 1) := by
      induction k with
      | zero => simp
      | succ r ihr =>
        rw [Finset.sum_range_succ, ihr]; push_cast; ring
    rw [← h_sum_id]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hs.1.le hs.2.le)
  exact le_of_tendsto h_diff_lim
    (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun s hs ↦ h_le_diff s hs)

/-- **Comment 3.2**: When $\alpha = 1$ and $l(x) \to m \in (0, \infty)$ as
$x \to \infty$, the immigrant batch distribution $\eta$ has finite first moment
$\sum_{k=0}^\infty k \, \eta(k) = m$. -/
theorem comment_3_2_finite_immigrant_mean (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    (hα1 : α = 1) {m : ℝ} (hm : Tendsto l atTop (𝓝 m)) :
    Summable (fun k : ℕ ↦ (k : ℝ) * (η k).toReal) ∧
      ∑' k : ℕ, (k : ℝ) * (η k).toReal = m := by
  have h_diff_lim : Tendsto (fun s : ℝ ↦
      (1 - TauCeti.Probability.pgf id η.toMeasure s) / (1 - s)) (𝓝[<] 1) (𝓝 m) := by
    have hsub : Tendsto (fun s : ℝ ↦ 1 - s) (𝓝[<] 1) (𝓝 0) := by
      have h1 : Tendsto (fun s : ℝ ↦ (1 : ℝ) - s) (𝓝 1) (𝓝 (1 - 1)) :=
        tendsto_const_nhds.sub tendsto_id
      rw [sub_self] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    have h_inv_top : Tendsto (fun s : ℝ ↦ (1 - s)⁻¹) (𝓝[<] 1) atTop :=
      tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsub
        (eventually_mem_nhdsWithin.mono fun _ hs ↦ sub_pos.mpr hs))
    refine (hm.comp h_inv_top).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
    have h1s : 0 < 1 - s := sub_pos.mpr hs.2
    dsimp only [Function.comp_apply]
    rw [h.hg s ⟨hs.1.le, hs.2⟩, hα1, Real.rpow_one, sub_sub_cancel,
      mul_div_cancel_left₀ _ h1s.ne']
  have h_part_bound : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, (k : ℝ) * (η k).toReal ≤ m := by
    intro N
    have h_lim_N : Tendsto (fun s : ℝ ↦
        ∑ k ∈ Finset.range N, (η k).toReal * (∑ j ∈ Finset.range k, s ^ j))
        (𝓝[<] 1) (𝓝 (∑ k ∈ Finset.range N, (k : ℝ) * (η k).toReal)) := by
      induction N with
      | zero => simp
      | succ n ih =>
        simp only [Finset.sum_range_succ]
        refine ih.add ?_
        clear ih
        have hs_sum : Tendsto (fun s : ℝ ↦ ∑ j ∈ Finset.range n, s ^ j)
            (𝓝[<] 1) (𝓝 (n : ℝ)) := by
          induction n with
          | zero => simp
          | succ r ihr =>
            simp only [Finset.sum_range_succ, Nat.cast_succ]
            exact ihr.add (((continuous_pow r).continuousAt.tendsto.mono_left
              nhdsWithin_le_nhds).trans (by simp))
        simpa [mul_comm] using hs_sum.const_mul (η n).toReal
    refine le_of_tendsto_of_tendsto h_lim_N h_diff_lim ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
    have h1s : 0 < 1 - s := sub_pos.mpr hs.2
    have hsumm1 : Summable (fun k : ℕ ↦ (η k).toReal) :=
      ENNReal.summable_toReal (by rw [η.tsum_coe]; exact ENNReal.one_ne_top)
    have hsumms : Summable (fun k : ℕ ↦ (η k).toReal * s ^ k) :=
      hsumm1.of_nonneg_of_le (fun k ↦ mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hs.1.le k))
        fun k ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (pow_le_one₀ hs.1.le hs.2.le)
    have hsum1 : ∑' k : ℕ, (η k).toReal = 1 := by
      have hts := ENNReal.tsum_toReal_eq (fun k ↦ PMF.apply_ne_top η k)
      rw [η.tsum_coe, ENNReal.toReal_one] at hts
      exact hts.symm
    have h_eq_tsum : (1 - TauCeti.Probability.pgf id η.toMeasure s) / (1 - s) =
        ∑' k : ℕ, (η k).toReal * (∑ j ∈ Finset.range k, s ^ j) := by
      have hpgf_s := TauCeti.Probability.pgf_eq_tsum η.toMeasure
        (abs_le.mpr ⟨by linarith [hs.1], hs.2.le⟩)
      simp only [Measure.real,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] at hpgf_s
      rw [hpgf_s]
      have h_num : (1 - ∑' n : ℕ, (η n).toReal * s ^ n) / (1 - s) =
          (∑' k : ℕ, (η k).toReal - ∑' k : ℕ, (η k).toReal * s ^ k) / (1 - s) := by
        rw [hsum1]
      rw [h_num, ← hsumm1.tsum_sub hsumms, ← tsum_div_const]
      refine tsum_congr fun k ↦ ?_
      have hgeom : (∑ j ∈ Finset.range k, s ^ j) * (1 - s) = 1 - s ^ k := by
        linarith [mul_neg_geom_sum s k]
      rw [show (η k).toReal - (η k).toReal * s ^ k = (η k).toReal * (1 - s ^ k) by ring,
        ← hgeom, mul_div_assoc, mul_div_cancel_right₀ _ h1s.ne']
    rw [h_eq_tsum]
    have hsumm_geom : Summable (fun k : ℕ ↦ (η k).toReal * ∑ j ∈ Finset.range k, s ^ j) := by
      refine (hsumm1.mul_right (1 / (1 - s))).of_nonneg_of_le
        (fun k ↦ mul_nonneg ENNReal.toReal_nonneg
          (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hs.1.le _))
        fun k ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      have hgeom : (∑ j ∈ Finset.range k, s ^ j) = (1 - s ^ k) / (1 - s) :=
        eq_div_of_mul_eq h1s.ne' (by linarith [mul_neg_geom_sum s k])
      rw [hgeom]
      exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hs.1.le k)) h1s.le
    exact hsumm_geom.sum_le_tsum (Finset.range N) fun k _ ↦
      mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hs.1.le _)
  have hsumm : Summable (fun k : ℕ ↦ (k : ℝ) * (η k).toReal) :=
    summable_of_sum_range_le (fun k ↦ mul_nonneg (Nat.cast_nonneg k) ENNReal.toReal_nonneg)
      h_part_bound
  refine ⟨hsumm, le_antisymm (hsumm.tsum_le_of_sum_range_le h_part_bound) ?_⟩
  have h_le_diff : ∀ s ∈ Ioo (0 : ℝ) 1,
      (1 - TauCeti.Probability.pgf id η.toMeasure s) / (1 - s) ≤
        ∑' k : ℕ, (k : ℝ) * (η k).toReal := by
    intro s hs
    have h1s : 0 < 1 - s := sub_pos.mpr hs.2
    have hsumm1 : Summable (fun k : ℕ ↦ (η k).toReal) :=
      ENNReal.summable_toReal (by rw [η.tsum_coe]; exact ENNReal.one_ne_top)
    have hsumms : Summable (fun k : ℕ ↦ (η k).toReal * s ^ k) :=
      hsumm1.of_nonneg_of_le (fun k ↦ mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hs.1.le k))
        fun k ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (pow_le_one₀ hs.1.le hs.2.le)
    have hsum1 : ∑' k : ℕ, (η k).toReal = 1 := by
      have hts := ENNReal.tsum_toReal_eq (fun k ↦ PMF.apply_ne_top η k)
      rw [η.tsum_coe, ENNReal.toReal_one] at hts
      exact hts.symm
    have hpgf_s := TauCeti.Probability.pgf_eq_tsum η.toMeasure
      (abs_le.mpr ⟨by linarith [hs.1], hs.2.le⟩)
    simp only [Measure.real,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] at hpgf_s
    rw [hpgf_s]
    have h_num : (1 - ∑' n : ℕ, (η n).toReal * s ^ n) / (1 - s) =
        (∑' k : ℕ, (η k).toReal - ∑' k : ℕ, (η k).toReal * s ^ k) / (1 - s) := by
      rw [hsum1]
    rw [h_num, ← hsumm1.tsum_sub hsumms, ← tsum_div_const]
    have hsumm_lhs : Summable (fun k : ℕ ↦ ((η k).toReal - (η k).toReal * s ^ k) / (1 - s)) :=
      (hsumm1.sub hsumms).div_const (1 - s)
    refine hsumm_lhs.tsum_le_tsum (fun k ↦ ?_) hsumm
    have hgeom : (∑ j ∈ Finset.range k, s ^ j) * (1 - s) = 1 - s ^ k := by
      linarith [mul_neg_geom_sum s k]
    rw [show (η k).toReal - (η k).toReal * s ^ k = (η k).toReal * (1 - s ^ k) by ring,
      ← hgeom, mul_div_assoc, mul_div_cancel_right₀ _ h1s.ne', mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
    calc ∑ j ∈ Finset.range k, s ^ j
        ≤ ∑ _ ∈ Finset.range k, (1 : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ pow_le_one₀ hs.1.le hs.2.le
      _ = k := by simp
  exact le_of_tendsto h_diff_lim
    (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun s hs ↦ h_le_diff s hs)

end IsCriticalMBPNPI

end Papers.arxiv_2501_03270
