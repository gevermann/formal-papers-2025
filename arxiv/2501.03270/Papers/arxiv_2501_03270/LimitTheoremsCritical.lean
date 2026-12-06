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

public import Papers.arxiv_2501_03270.LimitTheorems
public import PaperLib.Probability.MarkovBranching.LimitDistributions
public import PaperLib.Probability.MarkovBranching.StationaryImmigration

import Papers.arxiv_2501_03270.NonExtinction
import Papers.arxiv_2501_03270.TauberianHelpers
import PaperLib.Probability.MarkovBranching.ParameterizedConvolutions
import PaperLib.Probability.MarkovBranching.TailConvolutions
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Limit Theorems in the Critical and Infinite-Mean Regimes (Section 5)

Formalizes Theorems 5.3–5.5 and Comments 5.3–5.5 of Mitov and Yanev (arXiv:2501.03270v1,
Section 5) under standard Lean axioms:
- **Theorem 5.3** & **Comment 5.3**: Boundary case $\theta = 1$,
  $\alpha = \gamma$, $Q(t) \to \infty$, $r(t) Q(t) / (q(t) R(t)) \to d \ge 0$ (limit $D_{\gamma, d}$
  with atom $d / (1 + d)$ at $0$, `cdf` convergence for $x \ne 0$ and all $x$ when $d = 0$, and
  Feller Tauberian tail decay for $\gamma \in (0, 1)$).
- **Theorem 5.4** & **Comment 5.4**: Cross-regimes
  ($\theta \ge 1, 0 < \alpha / \gamma < 1$) and ($0 < \theta < 1, \alpha / \gamma \ge 1,
  Q < \infty$) with limits $D(\alpha, \gamma)$ and stationary discrete law $\pi$.
- **Theorem 5.5** & **Comment 5.5**: Infinite-mean /
  slow-decay regime $0 < \theta < 1$, $0 < \alpha / \gamma < 1$ across $t r(t) q(t) \to 0, K,
  \infty$ with normalizations $W(\mu t)$ and $\overleftarrow{\Psi}(R(t))$, exponent
  $-\alpha / \gamma$, normalizing indices, and Feller Tauberian tail decay for $D_1$ and $D_2$.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory Topology

namespace Papers.arxiv_2501_03270

namespace IsCriticalMBPNPI

variable {μ : ℝ} {ν η : PMF ℕ} {r : ℝ → ℝ} {γ α θ : ℝ} {L l LR : ℝ → ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Measure ImmigrationMark}

/-! ### 1. Shared Scale, Kernel, and Asymptotic Ratio Helpers -/

private lemma qZero_eq_q_zero (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) {u : ℝ} (hu : 0 ≤ u) :
    qZero μ ν η u = branchingImmigrationQ μ ν η u 0 := by
  rw [h.qZero_eq_inv_psi_W hu, h.q_eq_inv_psi_W hu ⟨le_rfl, zero_lt_one⟩,
    sub_zero, inv_one, branchingScaleV_one, add_zero]

private lemma qZero_nonneg (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ qZero μ ν η u := (qZero_eq_q_zero h hu) ▸ h.q_nonneg u ⟨le_rfl, zero_le_one⟩

/-- Under unit offspring mean, $\sum_{k=0}^\infty k \, \nu(\{k\}) = 1$. -/
theorem tsum_natCast_mul_pmf_eq_one (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) :
    ∑' k : ℕ, (k : ℝ) * (ν k).toReal = 1 := by
  have hm := h.offspringMean_eq_one
  rw [offspringMean_def, integral_countable h.hasFiniteOffspringMean.integrable_natCast] at hm
  refine (tsum_congr fun k ↦ ?_).trans hm
  simp [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), mul_comm]

private lemma measurable_primitive_r (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) :
    Measurable (fun t ↦ if 0 ≤ t then ∫ u in (0 : ℝ)..t, r u else 0) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, r u) (Ici 0) := by
    intro t ht; obtain ⟨n, hn⟩ := exists_nat_gt t
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hprim := intervalIntegral.continuousOn_primitive_interval
      (a := (0 : ℝ)) (b := (n : ℝ) + 1) (by
        rw [uIcc_of_le hn_pos.le]
        exact (h.hr_loc.mono_set Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc)
    have hnhds : 𝓝[Ici (0 : ℝ)] t ≤ 𝓝[uIcc 0 ((n : ℝ) + 1)] t := by
      rw [uIcc_of_le hn_pos.le, nhdsWithin_le_iff, mem_nhdsWithin]
      exact ⟨Iio ((n : ℝ) + 1), isOpen_Iio, (by linarith : t < (n : ℝ) + 1),
        fun _ ⟨hx1, hx2⟩ ↦ ⟨hx2, le_of_lt hx1⟩⟩
    exact (hprim t (Icc_subset_uIcc ⟨ht, by linarith⟩)).mono_left hnhds
  have h_eq : (fun t ↦ if 0 ≤ t then ∫ u in (0 : ℝ)..t, r u else 0) =
      Function.extend (Subtype.val : Ici (0 : ℝ) → ℝ)
        (fun x : Ici (0 : ℝ) ↦ ∫ u in (0 : ℝ)..x.1, r u) (fun _ ↦ 0) := by
    ext t; by_cases ht : 0 ≤ t
    · rw [ite_eq_left ht]
      exact (Subtype.val_injective.extend_apply
        (fun x : Ici (0 : ℝ) ↦ ∫ u in (0 : ℝ)..x.1, r u) (fun _ ↦ 0) ⟨t, ht⟩).symm
    · simp [ht]
  rw [h_eq]; exact (MeasurableEmbedding.subtype_coe measurableSet_Ici).measurable_extend
    (continuousOn_iff_continuous_domRestrict.mp hcont).measurable measurable_const

private def scaleVExt (ν : PMF ℕ) (x : ℝ) : ℝ := if 1 ≤ x then branchingScaleV ν x else 0

private lemma monotone_scaleVExt (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) :
    Monotone (scaleVExt ν) := fun x₁ x₂ hle ↦ by
  have hsm := (strictMonoOn_branchingScaleV h.offspringMean_eq_one h.nu_one_lt_one).monotoneOn
  dsimp only [scaleVExt]; split_ifs with h₁ h₂ h₃
  · exact hsm h₁ h₂ hle
  · exact absurd (h₁.trans hle) h₂
  · rw [← branchingScaleV_one ν]; exact hsm le_rfl h₃ h₃
  · exact le_rfl

private lemma isRegularlyVarying_scaleVExt (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) :
    IsRegularlyVarying (scaleVExt ν) γ :=
  h.isRegularlyVarying_scaleV.congr
    ((eventually_ge_atTop (1 : ℝ)).mono fun _ hx ↦ (ite_eq_left hx).symm)

private def qZeroExt (μ : ℝ) (ν η : PMF ℕ) (u : ℝ) : ℝ :=
  if 0 ≤ u then qZero μ ν η u else qZero μ ν η 0

private lemma antitone_qZeroExt (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) :
    Antitone (qZeroExt μ ν η) := fun x y hxy ↦ by
  dsimp only [qZeroExt]; split_ifs with hy hx hx
  · exact h.antitoneOn_qZero hx hy hxy
  · exact h.antitoneOn_qZero le_rfl hy hy
  · exact absurd (hx.trans hxy) hy
  · exact le_rfl

private lemma isRegularlyVarying_qZeroExt (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) :
    IsRegularlyVarying (qZeroExt μ ν η) (-α / γ) :=
  h.isRegularlyVarying_qZero.congr
    ((eventually_ge_atTop (0 : ℝ)).mono fun _ hu ↦ (ite_eq_left hu).symm)

private lemma tendsto_scaleW_mul_atTop (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) :
    Tendsto (fun t ↦ branchingScaleW ν (μ * t)) atTop atTop :=
  h.tendsto_scaleW_atTop.comp (tendsto_id.const_mul_atTop h.hμ)

private def scaleWExt (ν : PMF ℕ) (y : ℝ) : ℝ := if 0 ≤ y then branchingScaleW ν y else 0

private lemma monotone_scaleWExt (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) :
    Monotone (scaleWExt ν) := fun y₁ y₂ hle ↦ by
  dsimp only [scaleWExt]; split_ifs with h₁ h₂ h₃
  · exact (strictMonoOn_branchingScaleW h.offspringMean_eq_one h.nu_one_lt_one).monotoneOn h₁ h₂ hle
  · exact absurd (h₁.trans hle) h₂
  · exact zero_le_one.trans (one_le_branchingScaleW ν y₂)
  · exact le_rfl

private lemma isRegularlyVarying_scaleWExt (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) :
    IsRegularlyVarying (scaleWExt ν) γ⁻¹ :=
  h.isRegularlyVarying_scaleW.congr
    ((eventually_ge_atTop (0 : ℝ)).mono fun _ hy ↦ (ite_eq_left hy).symm)

private lemma isRegularlyVarying_scaleW_mul (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) :
    IsRegularlyVarying (fun t ↦ branchingScaleW ν (μ * t)) (1 / γ) := by
  have hlin : IsRegularlyVarying (fun t ↦ μ * t) 1 := by
    simpa [mul_comm, Real.rpow_one] using (isSlowlyVarying_const h.hμ).rpow_mul 1
  have hcomp := (isRegularlyVarying_scaleWExt h).comp (monotone_scaleWExt h).measurable
    hlin (measurable_const.mul measurable_id) zero_lt_one
  rw [mul_one, ← one_div] at hcomp; refine hcomp.congr ((eventually_ge_atTop (0 : ℝ)).mono ?_)
  intro t ht; dsimp only [Function.comp_apply, scaleWExt]
  rw [ite_eq_left (mul_nonneg h.hμ.le ht)]

private lemma tendsto_rpow_ratio_of_isRegularlyVarying
    {f g k : ℝ → ℝ} {ρ c : ℝ} (hc : 0 < c)
    (hf_rv : IsRegularlyVarying f ρ) (hf_meas : Measurable f)
    (hk_top : Tendsto k atTop atTop) (hg_rat : Tendsto (fun t ↦ g t / k t) atTop (𝓝 c)) :
    Tendsto (fun t ↦ f (g t) / f (k t)) atTop (𝓝 (c ^ ρ)) := by
  have hunif := hf_rv.tendstoUniformlyOn_div hf_meas (a := c / 2) (b := 2 * c) (half_pos hc)
  have h_c_lim : Tendsto (fun t ↦ (g t / k t) ^ ρ) atTop (𝓝 (c ^ ρ)) :=
    (continuous_id.continuousAt.rpow_const (Or.inl hc.ne')).tendsto.comp hg_rat
  rw [Metric.tendsto_atTop] at hg_rat h_c_lim ⊢; intro ε hε
  obtain ⟨U₁, hU₁⟩ := eventually_atTop.mp
    (Metric.tendstoUniformlyOn_iff.mp hunif (ε / 2) (half_pos hε))
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp <|
    (hk_top.eventually (eventually_gt_atTop (max 0 U₁))).and <|
    (eventually_atTop.mpr (hg_rat (c / 2) (half_pos hc))).and
      (eventually_atTop.mpr (h_c_lim (ε / 2) (half_pos hε)))
  refine ⟨T₁, fun t ht ↦ ?_⟩
  obtain ⟨hkt_gt, hgk, hc_ev⟩ := hT₁ t ht
  have hkt_pos : 0 < k t := (le_max_left 0 U₁).trans_lt hkt_gt
  rw [Real.dist_eq, abs_lt] at hgk
  have hu' := hU₁ (k t) ((le_max_right 0 U₁).trans hkt_gt.le) (g t / k t)
    ⟨by linarith, by linarith⟩
  rw [div_mul_cancel₀ _ hkt_pos.ne', Real.dist_eq, abs_sub_comm] at hu'
  rw [Real.dist_eq] at hc_ev ⊢
  linarith [abs_sub_le (f (g t) / f (k t)) ((g t / k t) ^ ρ) (c ^ ρ)]

private lemma tendsto_inv_one_sub_exp_neg_div
    {a : ℝ → ℝ} (ha_top : Tendsto a atTop atTop) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun t ↦ (1 - Real.exp (-lam / a t))⁻¹ / a t) atTop (𝓝 (lam⁻¹)) := by
  have h_exp_lim : Tendsto (fun x : ℝ ↦ (1 - Real.exp (-x)) / x) (𝓝[>] 0) (𝓝 1) := by
    have hd : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-x)) 1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).neg.exp).const_sub 1
    refine (hd.tendsto_slope_zero.mono_left
      (nhdsWithin_mono (0 : ℝ) fun _ (hx : _ ∈ Ioi (0 : ℝ)) ↦ ne_of_gt hx)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x _; simp [div_eq_mul_inv, mul_comm]
  have h_pos_arg : Tendsto (fun t ↦ lam / a t) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp ha_top).const_mul lam)
      ((ha_top.eventually (eventually_gt_atTop 0)).mono fun _ hat ↦ div_pos hlam hat)
  have h_rat := ((h_exp_lim.comp h_pos_arg).inv₀ one_ne_zero).const_mul (lam⁻¹)
  rw [inv_one, mul_one] at h_rat
  refine h_rat.congr' ((ha_top.eventually (eventually_gt_atTop 0)).mono fun t hat ↦ ?_)
  dsimp only [Function.comp_apply]; rw [show -lam / a t = -(lam / a t) by ring]
  field_simp [hlam.ne', hat.ne']

private lemma tendsto_q_zero_arg_div_qZero (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun t ↦
      branchingImmigrationQ μ ν η 0 (Real.exp (-lam / branchingScaleW ν (μ * t))) /
        qZero μ ν η t) atTop (𝓝 (lam ^ α)) := by
  have hPsi_ratio := tendsto_rpow_ratio_of_isRegularlyVarying (inv_pos.mpr hlam)
    h.isRegularlyVarying_immigrantScalePsi h.monotone_immigrantScalePsi.measurable
    (tendsto_scaleW_mul_atTop h)
    (tendsto_inv_one_sub_exp_neg_div (tendsto_scaleW_mul_atTop h) hlam)
  have h_inv := hPsi_ratio.inv₀ (Real.rpow_pos_of_pos (inv_pos.mpr hlam) α).ne'
  rw [Real.inv_rpow hlam.le, inv_inv] at h_inv
  refine h_inv.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
  have hW_pos : 0 < branchingScaleW ν (μ * t) :=
    zero_lt_one.trans_le (one_le_branchingScaleW ν (μ * t))
  have hs_mem : Real.exp (-lam / branchingScaleW ν (μ * t)) ∈ Ico (0 : ℝ) 1 :=
    ⟨(Real.exp_pos _).le,
      Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hlam) hW_pos)⟩
  have h1_le : 1 ≤ (1 - Real.exp (-lam / branchingScaleW ν (μ * t)))⁻¹ :=
    (one_le_inv₀ (sub_pos.mpr hs_mem.2)).mpr (by linarith [hs_mem.1])
  dsimp only; rw [h.q_eq_inv_psi_W le_rfl hs_mem, mul_zero, zero_add,
    branchingScaleW_branchingScaleV h.offspringMean_eq_one h.nu_one_lt_one h1_le,
    h.qZero_eq_inv_psi_W ht]; field_simp

private lemma tendsto_I_div_R_mul_qZero_of_ge_one (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    (hθ : 1 ≤ θ) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun t ↦
      branchingImmigrationI μ ν η r t (Real.exp (-lam / branchingScaleW ν (μ * t))) /
        ((∫ u in (0 : ℝ)..t, r u) * qZero μ ν η t))
      atTop (𝓝 (lam ^ α / (1 + lam ^ γ) ^ (α / γ))) := by
  let s : ℝ → ℝ := fun t ↦ Real.exp (-lam / branchingScaleW ν (μ * t))
  have hs_mem : ∀ t : ℝ, s t ∈ Icc (0 : ℝ) 1 := fun t ↦
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hlam.le) (zero_lt_one.trans_le (one_le_branchingScaleW ν (μ * t))).le)⟩
  refine (Asymptotics.tendsto_convolution_div_of_ge_one hθ h.hα.1 h.hγ.1 hlam
    h.hr_meas h.hr_loc h.hr_nn h.isRegularlyVarying_r h.isRegularlyVarying_qZero.1
    (fun t _ u _ ↦ h.q_nonneg u (hs_mem t))
    (fun t _ u hu ↦ by
      rw [qZero_eq_q_zero h hu]
      exact h.q_anti_arg u ⟨le_rfl, zero_le_one⟩ (hs_mem t) (hs_mem t).1)
    (fun t _ ↦ h.antitoneOn_q (hs_mem t))
    (tendsto_q_zero_arg_div_qZero h hlam) (fun c hc ↦ h.lemma_3_2 hlam hc)).congr fun t ↦ ?_
  dsimp only [branchingImmigrationI_def, s]

private lemma tendsto_I_div_trq_of_lt_one (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    (hθ1 : θ < 1) (hαγ : α / γ < 1) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun t ↦
      branchingImmigrationI μ ν η r t (Real.exp (-lam / branchingScaleW ν (μ * t))) /
        (t * r t * qZero μ ν η t)) atTop
      (𝓝 (lam ^ α * ∫ u in (0 : ℝ)..1, (1 - u) ^ (-θ) * (u * lam ^ γ + 1) ^ (-α / γ))) := by
  let s : ℝ → ℝ := fun t ↦ Real.exp (-lam / branchingScaleW ν (μ * t))
  have hs_mem : ∀ t : ℝ, s t ∈ Icc (0 : ℝ) 1 := fun t ↦
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hlam.le) (zero_lt_one.trans_le (one_le_branchingScaleW ν (μ * t))).le)⟩
  have hq'_eq : ∀ u ≥ 0, qZeroExt μ ν η u = qZero μ ν η u := fun _ hu ↦ ite_eq_left hu
  refine (Asymptotics.tendsto_convolution_div_of_lt_one h.hθ hθ1
    (div_pos h.hα.1 h.hγ.1) h.hα.1 h.hγ.1 hαγ hlam
    h.hr_meas h.hr_loc h.hr_nn h.isRegularlyVarying_r (antitone_qZeroExt h).measurable
    (fun x hx ↦ by
      obtain ⟨U, hU, hInt⟩ := h.locallyIntegrableOn_qZero x hx
      obtain ⟨V, hV_open, hxV, hVU⟩ := mem_nhdsWithin.mp hU
      exact ⟨V ∩ Ici 0,
        inter_mem (mem_nhdsWithin_of_mem_nhds (hV_open.mem_nhds hxV)) self_mem_nhdsWithin,
        (hInt.mono_set hVU).congr_fun (fun _ hu ↦ (hq'_eq _ hu.2).symm)
          (hV_open.measurableSet.inter measurableSet_Ici)⟩)
    ((antitone_qZeroExt h).antitoneOn (Ici 0))
    (fun u hu ↦ by rw [hq'_eq u hu]; exact qZero_nonneg h hu)
    (by convert isRegularlyVarying_qZeroExt h using 1; ring)
    (fun t _ u _ ↦ h.q_nonneg u (hs_mem t))
    (fun t _ u hu ↦ by
      rw [hq'_eq u hu, qZero_eq_q_zero h hu]
      exact h.q_anti_arg u ⟨le_rfl, zero_le_one⟩ (hs_mem t) (hs_mem t).1)
    (fun t _ ↦ h.antitoneOn_q (hs_mem t))
    (fun c hc ↦ (h.lemma_3_2 hlam hc).congr'
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by dsimp only; rw [hq'_eq t ht]))).congr'
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by
      dsimp only [branchingImmigrationI_def, s]; rw [hq'_eq t ht])

private lemma isEquivalent_const_mul_of_div_tendsto {f B : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hlim : Tendsto (fun t ↦ f t / B t) atTop (𝓝 c)) : f ~[atTop] (fun t ↦ c * B t) := by
  refine isEquivalent_of_tendsto_one ?_
  have h1 := hlim.div_const c; rw [div_self hc.ne'] at h1
  exact h1.congr fun _ ↦ by dsimp only [Pi.div_apply]; rw [div_div, mul_comm _ c]

private lemma eventually_pos_and_tendsto_zero_of_isEquivalent {f A : ℝ → ℝ} (hfA : f ~[atTop] A)
    (hA_pos : ∀ᶠ t in atTop, 0 < A t) (hA0 : Tendsto A atTop (𝓝 0)) :
    (∀ᶠ t in atTop, 0 < f t) ∧ Tendsto f atTop (𝓝 0) := by
  have hf_rat := (isEquivalent_iff_tendsto_one (hA_pos.mono fun _ ht ↦ ht.ne')).mp hfA
  refine ⟨?_, ?_⟩
  · filter_upwards [hA_pos, hf_rat.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))]
      with t hAt hgt
    exact (mul_pos (by norm_num) hAt).trans_le ((le_div_iff₀ hAt).mp hgt.le)
  · have h1 := hf_rat.mul hA0; rw [one_mul] at h1
    exact h1.congr' (hA_pos.mono fun _ hAt ↦ div_mul_cancel₀ _ hAt.ne')

private lemma tendsto_one_sub_exp_div_of_isEquivalent
    {f g A B : ℝ → ℝ} {L : ℝ} (hfA : f ~[atTop] A) (hgB : g ~[atTop] B)
    (hA_pos : ∀ᶠ t in atTop, 0 < A t) (hB_pos : ∀ᶠ t in atTop, 0 < B t)
    (hA0 : Tendsto A atTop (𝓝 0)) (hB0 : Tendsto B atTop (𝓝 0))
    (hAB : Tendsto (fun t ↦ A t / B t) atTop (𝓝 L)) :
    Tendsto (fun t ↦ (1 - Real.exp (-f t)) / (1 - Real.exp (-g t))) atTop (𝓝 L) := by
  have h_exp_lim : Tendsto (fun x : ℝ ↦ (1 - Real.exp (-x)) / x) (𝓝[≠] 0) (𝓝 1) := by
    have hd : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-x)) 1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).neg.exp).const_sub 1
    refine hd.tendsto_slope_zero.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x _; simp [div_eq_mul_inv, mul_comm]
  have hf_rat := (isEquivalent_iff_tendsto_one (hA_pos.mono fun _ ht ↦ ht.ne')).mp hfA
  have hg_rat := (isEquivalent_iff_tendsto_one (hB_pos.mono fun _ ht ↦ ht.ne')).mp hgB
  obtain ⟨hf_pos, hf_zero⟩ := eventually_pos_and_tendsto_zero_of_isEquivalent hfA hA_pos hA0
  obtain ⟨hg_pos, hg_zero⟩ := eventually_pos_and_tendsto_zero_of_isEquivalent hgB hB_pos hB0
  have h1 := h_exp_lim.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hf_zero
    (hf_pos.mono fun _ ht ↦ ht.ne'))
  have h2 := (h_exp_lim.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hg_zero
    (hg_pos.mono fun _ ht ↦ ht.ne'))).inv₀ one_ne_zero
  rw [inv_one] at h2
  have h3 := ((h1.mul h2).mul (hf_rat.div hg_rat one_ne_zero)).mul hAB
  rw [one_mul, div_one, one_mul, one_mul] at h3; refine h3.congr' ?_
  filter_upwards [hf_pos, hg_pos, hA_pos, hB_pos] with t hft hgt hAt hBt
  dsimp only [Function.comp_apply, Pi.div_apply]; field_simp [hft.ne', hgt.ne', hAt.ne', hBt.ne']

private lemma eventually_prob_pos_of_isEquivalent_I0
    (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (immigrationIntensity μ ν η r))
    {B : ℝ → ℝ} (hB_pos : ∀ᶠ t in atTop, 0 < B t)
    (hIB : (fun t ↦ branchingImmigrationI μ ν η r t 0) ~[atTop] B) :
    (∀ᶠ t in atTop, 0 < P.real {ω | 0 < immigrationBranchingCount t (N ω)}) ∧
      (∀ᶠ t in atTop, P {ω | 0 < immigrationBranchingCount t (N ω)} ≠ 0) := by
  have h_rat := (isEquivalent_iff_tendsto_one (hB_pos.mono fun _ ht ↦ ht.ne')).mp hIB
  have hI_pos : ∀ᶠ t in atTop, 0 < branchingImmigrationI μ ν η r t 0 := by
    filter_upwards [hB_pos, h_rat.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))]
      with t hBt hgt
    exact (mul_pos (by norm_num) hBt).trans_le ((le_div_iff₀ hBt).mp hgt.le)
  have h_real_pos : ∀ᶠ t in atTop, 0 < P.real {ω | 0 < immigrationBranchingCount t (N ω)} := by
    filter_upwards [eventually_ge_atTop (0 : ℝ), hI_pos] with t ht hIt
    rw [h.prob_pos_eq hN ht, immigrationPGF_def, sub_pos, Real.exp_lt_one_iff]
    exact neg_lt_zero.mpr hIt
  refine ⟨h_real_pos, h_real_pos.mono fun t ht h0 ↦ ?_⟩; simp [Measure.real, h0] at ht

private lemma tendsto_condLaplace_zero [IsFiniteMeasure P]
    (h_prob_ne : ∀ᶠ t in atTop, P {ω | 0 < immigrationBranchingCount t (N ω)} ≠ 0) :
    Tendsto (fun t ↦ ∫ ω, Real.exp (-(0 : ℝ) * ((immigrationBranchingCount t (N ω) : ℝ) /
      branchingScaleW ν (μ * t))) ∂(P[| {ω | 0 < immigrationBranchingCount t (N ω)}]))
      atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' (h_prob_ne.mono fun t ht ↦ ?_)
  have := cond_isProbabilityMeasure ht; simp

private lemma condLaplace_eq_one_sub_div
    (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (immigrationIntensity μ ν η r))
    {t lam : ℝ} (ht : 0 ≤ t) (hpos : 0 < P.real {ω | 0 < immigrationBranchingCount t (N ω)})
    (hlam : 0 ≤ lam) :
    (∫ ω, Real.exp (-lam * ((immigrationBranchingCount t (N ω) : ℝ) /
      branchingScaleW ν (μ * t))) ∂(P[| {ω | 0 < immigrationBranchingCount t (N ω)}])) =
      1 - (1 - Real.exp (-branchingImmigrationI μ ν η r t
            (Real.exp (-lam / branchingScaleW ν (μ * t))))) /
          (1 - Real.exp (-branchingImmigrationI μ ν η r t 0)) := by
  have ha_pos : 0 < branchingScaleW ν (μ * t) :=
    zero_lt_one.trans_le (one_le_branchingScaleW ν (μ * t))
  rw [condLaplace_immigrationBranchingCount_eq h.hμ ν η h.hasFiniteOffspringMean
    h.hr_meas h.hr_loc h.hr_nn hN ht hpos hlam ha_pos]; simp only [immigrationPGF_def]

private lemma tendsto_condW_cdf_of_laplace
    (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (immigrationIntensity μ ν η r))
    {B : ℝ → ℝ} (hB_pos : ∀ᶠ t in atTop, 0 < B t)
    (hIB : (fun t ↦ branchingImmigrationI μ ν η r t 0) ~[atTop] B)
    (M : Measure ℝ) (hM_prob : IsProbabilityMeasure M) (hM_supp : M (Iio 0) = 0)
    (hlap : ∀ lam : ℝ, 0 ≤ lam →
      Tendsto (fun t ↦ ∫ ω, Real.exp (-lam * ((immigrationBranchingCount t (N ω) : ℝ) /
        branchingScaleW ν (μ * t))) ∂(P[| {ω | 0 < immigrationBranchingCount t (N ω)}]))
        atTop (𝓝 (∫ x, Real.exp (-(lam * x)) ∂M)))
    {x : ℝ} (hx : ContinuousAt (cdf M) x) :
    Tendsto (fun t ↦ cdf ((P[| {ω | 0 < immigrationBranchingCount t (N ω)}]).map
      (fun ω ↦ (immigrationBranchingCount t (N ω) : ℝ) / branchingScaleW ν (μ * t))) x)
      atTop (𝓝 (cdf M x)) := by
  have _ := hN.isProbabilityMeasure
  obtain ⟨h_real_pos, h_prob_ne⟩ := eventually_prob_pos_of_isEquivalent_I0 h hN hB_pos hIB
  refine tendsto_condNormalizedLaw_cdf_eventually P (fun t ω ↦ immigrationBranchingCount t (N ω))
    (fun t ↦ (measurable_immigrationBranchingCount t).comp hN.measurable)
    (fun t ↦ branchingScaleW ν (μ * t))
    (Eventually.of_forall fun t ↦ zero_lt_one.trans_le (one_le_branchingScaleW ν (μ * t)))
    (immigrationPGF μ ν η r)
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht s hs ↦ (h.sevastyanov_yanev_pgf_eq hN ht hs).symm)
    h_prob_ne M hM_prob hM_supp (fun lam hlam ↦ ?_) hx
  refine (hlap lam hlam).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ), h_real_pos] with t ht hpos
  rw [condLaplace_immigrationBranchingCount_eq h.hμ ν η h.hasFiniteOffspringMean
    h.hr_meas h.hr_loc h.hr_nn hN ht hpos hlam
    (zero_lt_one.trans_le (one_le_branchingScaleW ν (μ * t)))]

private lemma eventually_pos_primitive_r_mul_qZero (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) :
    ∀ᶠ t in atTop, 0 < (∫ u in (0 : ℝ)..t, r u) * qZero μ ν η t := by
  filter_upwards [eventually_pos_integral_of_rpow_mul h.hLR h.hr_loc h.hr_nn h.hr_eq,
    h.isRegularlyVarying_qZero.1] with t hRt hqt
  exact mul_pos hRt hqt

private lemma eventually_pos_trq (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) :
    ∀ᶠ t in atTop, 0 < t * r t * qZero μ ν η t := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), h.isRegularlyVarying_r.1,
    h.isRegularlyVarying_qZero.1] with t ht hrt hqt
  exact mul_pos (mul_pos ht hrt) hqt

private lemma tendsto_primitive_r_mul_qZero_zero_of_ge_one
    (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) (hθ : 1 ≤ θ) :
    Tendsto (fun t ↦ (∫ u in (0 : ℝ)..t, r u) * qZero μ ν η t) atTop (𝓝 0) := by
  let L₁ : ℝ → ℝ := fun t ↦ if 0 < t then t ^ θ * r t else 0
  have hL₁_sv : IsSlowlyVarying L₁ := by
    refine h.hLR.congr ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
    dsimp only [L₁]; rw [ite_eq_left ht, h.hr_eq t ht, ← mul_assoc, ← Real.rpow_add ht,
      add_neg_cancel, Real.rpow_zero, one_mul]
  have hR_sv : IsSlowlyVarying (fun t ↦ if 0 ≤ t then ∫ u in (0 : ℝ)..t, r u else 0) :=
    (isSlowlyVarying_integral_of_ge_one hθ hL₁_sv h.hr_meas h.hr_loc h.hr_nn fun t ht ↦ by
      dsimp only [L₁]; rw [ite_eq_left ht, ← mul_assoc, ← Real.rpow_add ht, neg_add_cancel,
        Real.rpow_zero, one_mul]).congr
      ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦ (ite_eq_left ht).symm)
  have hprod_rv : IsRegularlyVarying
      (fun t ↦ (if 0 ≤ t then ∫ u in (0 : ℝ)..t, r u else 0) * qZeroExt μ ν η t) (-α / γ) := by
    simpa [zero_add] using hR_sv.isRegularlyVarying.mul (isRegularlyVarying_qZeroExt h)
  refine (hprod_rv.tendsto_nhds_zero_of_neg
    ((measurable_primitive_r h).mul (antitone_qZeroExt h).measurable)
    (div_neg_of_neg_of_pos (neg_lt_zero.mpr h.hα.1) h.hγ.1)).congr'
    ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦ by
      dsimp only [qZeroExt]; rw [ite_eq_left ht, ite_eq_left ht])

private lemma branchingImmigrationI_zero_eq_conv_qZero (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) :
    (fun t ↦ branchingImmigrationI μ ν η r t 0) =ᶠ[atTop]
      fun t ↦ ∫ u in (0 : ℝ)..t, r (t - u) * qZero μ ν η u :=
  (eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦ by
    dsimp only [branchingImmigrationI_def]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun u hu ↦ ?_)
    rw [uIoc_of_le ht] at hu; rw [qZero_eq_q_zero h hu.1.le]

private lemma branchingImmigrationI_zero_isEquivalent_of_ge_one_ge_one
    (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) (hθ : 1 ≤ θ) (hαγ : 1 ≤ α / γ) :
    (fun t ↦ branchingImmigrationI μ ν η r t 0) ~[atTop]
      (fun t ↦ (∫ u in (0 : ℝ)..t, r u) * qZero μ ν η t +
        (∫ u in (0 : ℝ)..t, qZero μ ν η u) * r t) :=
  (Asymptotics.convolution_isEquivalent_of_ge_one_ge_one_of_antitone
    (η := α / γ) hθ hαγ h.hr_meas h.hr_loc h.hr_nn h.isRegularlyVarying_r
    h.antitoneOn_qZero (fun _ hu ↦ qZero_nonneg h hu)
    (by convert h.isRegularlyVarying_qZero using 1; ring)).congr'
    ((branchingImmigrationI_zero_eq_conv_qZero h).symm.sub EventuallyEq.rfl) EventuallyEq.rfl

private lemma branchingImmigrationI_zero_isEquivalent_of_ge_one_lt_one
    (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) (hθ : 1 ≤ θ) (hαγ : α / γ < 1) :
    (fun t ↦ branchingImmigrationI μ ν η r t 0) ~[atTop]
      (fun t ↦ (∫ u in (0 : ℝ)..t, r u) * qZero μ ν η t) :=
  (Asymptotics.convolution_isEquivalent_of_ge_one_lt_one_of_antitone
    (η := α / γ) hθ (div_pos h.hα.1 h.hγ.1) hαγ
    h.hr_meas h.hr_loc h.hr_nn h.isRegularlyVarying_r
    h.antitoneOn_qZero (fun _ hu ↦ qZero_nonneg h hu)
    (by convert h.isRegularlyVarying_qZero using 1; ring)).congr'
    ((branchingImmigrationI_zero_eq_conv_qZero h).symm.sub EventuallyEq.rfl) EventuallyEq.rfl

/-! ### 2. Theorem 5.3 and Comment 5.3 (Boundary Case $\theta = 1, \alpha = \gamma$) -/

private lemma eventually_pos_sum_Rq_Qr (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) :
    ∀ᶠ t in atTop,
      0 < (∫ u in (0 : ℝ)..t, r u) * qZero μ ν η t + (∫ u in (0 : ℝ)..t, qZero μ ν η u) * r t := by
  filter_upwards [eventually_pos_primitive_r_mul_qZero h, eventually_ge_atTop (0 : ℝ)] with t h1 ht
  linarith [mul_nonneg (intervalIntegral.integral_nonneg (μ := volume) ht
    fun _ hu ↦ qZero_nonneg h hu.1) (h.hr_nn t ht)]

/-- **Theorem 5.3** (Section 5, conditional Laplace transform): When $\theta = 1$,
$\alpha = \gamma$, $Q(t) \to \infty$, and $r(t) Q(t) / (q(t) R(t)) \to d \ge 0$, for every
$\lambda \ge 0$, $\mathbb{E}[e^{-\lambda Y(t) / W(\mu t)} \mid Y(t) > 0] \to
\frac{d}{1 + d} + \frac{1}{1 + d} \frac{1}{1 + \lambda^\gamma}$. -/
theorem theorem_5_3_laplace (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (immigrationIntensity μ ν η r))
    (hθ : θ = 1) (hα : α = γ)
    (_hQ_top : Tendsto (fun t ↦ ∫ u in (0 : ℝ)..t, qZero μ ν η u) atTop atTop)
    {d : ℝ} (hd_nn : 0 ≤ d)
    (hd : Tendsto (fun t ↦ (r t * ∫ u in (0 : ℝ)..t, qZero μ ν η u) /
      (qZero μ ν η t * ∫ u in (0 : ℝ)..t, r u)) atTop (𝓝 d))
    {lam : ℝ} (hlam : 0 ≤ lam) :
    Tendsto (fun t ↦ ∫ ω, Real.exp (-lam * ((immigrationBranchingCount t (N ω) : ℝ) /
      branchingScaleW ν (μ * t))) ∂(P[| {ω | 0 < immigrationBranchingCount t (N ω)}]))
      atTop (𝓝 (∫ x, Real.exp (-(lam * x)) ∂(branchingMittagLefflerMixtureMeasure γ d))) := by
  have _ := hN.isProbabilityMeasure
  have hIB := branchingImmigrationI_zero_isEquivalent_of_ge_one_ge_one h hθ.ge
    (by rw [hα, div_self h.hγ.1.ne'])
  have hRq_pos := eventually_pos_primitive_r_mul_qZero h
  have hQr_nn : ∀ᶠ t in atTop, 0 ≤ (∫ u in (0 : ℝ)..t, qZero μ ν η u) * r t :=
    (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ mul_nonneg
      (intervalIntegral.integral_nonneg (μ := volume) ht fun _ hu ↦ qZero_nonneg h hu.1)
      (h.hr_nn t ht)
  obtain ⟨h_real_pos, h_prob_ne⟩ :=
    eventually_prob_pos_of_isEquivalent_I0 h hN (eventually_pos_sum_Rq_Qr h) hIB
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · rw [integral_exp_neg_mul_branchingMittagLefflerMixtureMeasure h.hγ hd_nn le_rfl,
      Real.zero_rpow h.hγ.1.ne']
    have h_one : (d / (1 + d) + 1 / (1 + d) * (1 / (1 + 0))) = 1 := by
      have h1d : 1 + d ≠ 0 := by linarith
      field_simp [h1d]; ring
    rw [h_one]; simpa using tendsto_condLaplace_zero (P := P) (N := N) (μ := μ) (ν := ν) h_prob_ne
  · let c : ℝ := 1 / (1 + lam ^ (-γ))
    have hc_pos : 0 < c := by positivity
    have hIs_lim := tendsto_I_div_R_mul_qZero_of_ge_one h hθ.ge hlam_pos
    have h_val_c : lam ^ α / (1 + lam ^ γ) ^ (α / γ) = c := by
      rw [hα, div_self h.hγ.1.ne', Real.rpow_one]
      have h_id : lam ^ γ * lam ^ (-γ) = 1 := by
        rw [← Real.rpow_add hlam_pos, add_neg_cancel, Real.rpow_zero]
      dsimp only [c]
      field_simp [(by positivity : 0 < 1 + lam ^ γ).ne', (by positivity : 0 < 1 + lam ^ (-γ)).ne']
      linarith
    rw [h_val_c] at hIs_lim
    have hfA := isEquivalent_const_mul_of_div_tendsto hc_pos hIs_lim
    have hRq_zero := tendsto_primitive_r_mul_qZero_zero_of_ge_one h hθ.ge
    have hQr_zero : Tendsto (fun t ↦ (∫ u in (0 : ℝ)..t, qZero μ ν η u) * r t) atTop (𝓝 0) := by
      have h1 := hd.mul hRq_zero; rw [mul_zero] at h1
      refine h1.congr' (hRq_pos.mono fun t ht ↦ ?_)
      rw [show qZero μ ν η t * ∫ u in (0 : ℝ)..t, r u =
        (∫ u in (0 : ℝ)..t, r u) * qZero μ ν η t from mul_comm _ _,
        div_mul_cancel₀ _ ht.ne', mul_comm]
    have hAB : Tendsto (fun t ↦ (c * ((∫ u in (0 : ℝ)..t, r u) * qZero μ ν η t)) /
        ((∫ u in (0 : ℝ)..t, r u) * qZero μ ν η t + (∫ u in (0 : ℝ)..t, qZero μ ν η u) * r t))
        atTop (𝓝 (c / (1 + d))) := by
      refine (tendsto_const_nhds.div (tendsto_const_nhds.add hd) (by linarith)).congr' ?_
      filter_upwards [hRq_pos, hQr_nn] with t h1t h2t
      have hden_ne : (∫ u in (0 : ℝ)..t, r u) * qZero μ ν η t +
          (∫ u in (0 : ℝ)..t, qZero μ ν η u) * r t ≠ 0 := by linarith
      dsimp only [Pi.div_apply]
      field_simp [hden_ne, left_ne_zero_of_mul h1t.ne', right_ne_zero_of_mul h1t.ne']
    have h_ratio := tendsto_one_sub_exp_div_of_isEquivalent hfA hIB
      (hRq_pos.mono fun t ht ↦ mul_pos hc_pos ht) (eventually_pos_sum_Rq_Qr h)
      (by simpa using hRq_zero.const_mul c) (by simpa using hRq_zero.add hQr_zero) hAB
    have h_sub := (tendsto_const_nhds (x := (1 : ℝ))).sub h_ratio
    have h_target : 1 - c / (1 + d) =
        ∫ x, Real.exp (-(lam * x)) ∂(branchingMittagLefflerMixtureMeasure γ d) := by
      rw [integral_exp_neg_mul_branchingMittagLefflerMixtureMeasure h.hγ hd_nn hlam_pos.le]
      have h_id : lam ^ γ * lam ^ (-γ) = 1 := by
        rw [← Real.rpow_add hlam_pos, add_neg_cancel, Real.rpow_zero]
      have h1d : 1 + d ≠ 0 := by linarith
      have h1g : 1 + lam ^ γ ≠ 0 := by positivity
      have h1ng : 1 + lam ^ (-γ) ≠ 0 := by positivity
      dsimp only [c]; field_simp [h1d, h1g, h1ng]; linarith
    rw [h_target] at h_sub; refine h_sub.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ), h_real_pos] with t ht hpos
    exact (condLaplace_eq_one_sub_div h hN ht hpos hlam_pos.le).symm

private lemma tendsto_condW_cdf_of_eq_one_eq_one (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (immigrationIntensity μ ν η r))
    (hθ : θ = 1) (hα : α = γ)
    (hQ_top : Tendsto (fun t ↦ ∫ u in (0 : ℝ)..t, qZero μ ν η u) atTop atTop)
    {d : ℝ} (hd_nn : 0 ≤ d)
    (hd : Tendsto (fun t ↦ (r t * ∫ u in (0 : ℝ)..t, qZero μ ν η u) /
      (qZero μ ν η t * ∫ u in (0 : ℝ)..t, r u)) atTop (𝓝 d))
    {x : ℝ} (hx : ContinuousAt (cdf (branchingMittagLefflerMixtureMeasure γ d)) x) :
    Tendsto (fun t ↦ cdf ((P[| {ω | 0 < immigrationBranchingCount t (N ω)}]).map
      (fun ω ↦ (immigrationBranchingCount t (N ω) : ℝ) / branchingScaleW ν (μ * t))) x)
      atTop (𝓝 (cdf (branchingMittagLefflerMixtureMeasure γ d) x)) :=
  tendsto_condW_cdf_of_laplace h hN (eventually_pos_sum_Rq_Qr h)
    (branchingImmigrationI_zero_isEquivalent_of_ge_one_ge_one h hθ.ge
      (by rw [hα, div_self h.hγ.1.ne']))
    (branchingMittagLefflerMixtureMeasure γ d)
    (isProbabilityMeasure_branchingMittagLefflerMixtureMeasure h.hγ hd_nn)
    (branchingMittagLefflerMixtureMeasure_Iio_zero γ d)
    (fun _ hlam ↦ theorem_5_3_laplace h hN hθ hα hQ_top hd_nn hd hlam) hx

/-- **Theorem 5.3** (Section 5, conditional `cdf` away from $0$): Under the hypotheses of
`theorem_5_3_laplace`, for every $x \ne 0$,
$\mathbb{P}\{ Y(t) / W(\mu t) \le x \mid Y(t) > 0 \} \to D_{\gamma, d}(x)$. -/
theorem theorem_5_3_cdf (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (immigrationIntensity μ ν η r))
    (hθ : θ = 1) (hα : α = γ)
    (hQ_top : Tendsto (fun t ↦ ∫ u in (0 : ℝ)..t, qZero μ ν η u) atTop atTop)
    {d : ℝ} (hd_nn : 0 ≤ d)
    (hd : Tendsto (fun t ↦ (r t * ∫ u in (0 : ℝ)..t, qZero μ ν η u) /
      (qZero μ ν η t * ∫ u in (0 : ℝ)..t, r u)) atTop (𝓝 d)) {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun t ↦ cdf ((P[| {ω | 0 < immigrationBranchingCount t (N ω)}]).map
      (fun ω ↦ (immigrationBranchingCount t (N ω) : ℝ) / branchingScaleW ν (μ * t))) x)
      atTop (𝓝 (cdf (branchingMittagLefflerMixtureMeasure γ d) x)) :=
  tendsto_condW_cdf_of_eq_one_eq_one h hN hθ hα hQ_top hd_nn hd
    (continuousAt_cdf_branchingMittagLefflerMixtureMeasure_of_ne_zero h.hγ hd_nn hx)

/-- **Theorem 5.3** (Section 5, global `cdf` convergence when $d = 0$): When $d = 0$, the
limit $D_{\gamma, 0} = \mathrm{ML}(\gamma, 1)$ is atomless, so conditional `cdf` convergence
holds for every $x \in \mathbb{R}$. -/
theorem theorem_5_3_cdf_of_eq_zero (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (immigrationIntensity μ ν η r))
    (hθ : θ = 1) (hα : α = γ)
    (hQ_top : Tendsto (fun t ↦ ∫ u in (0 : ℝ)..t, qZero μ ν η u) atTop atTop)
    (hd : Tendsto (fun t ↦ (r t * ∫ u in (0 : ℝ)..t, qZero μ ν η u) /
      (qZero μ ν η t * ∫ u in (0 : ℝ)..t, r u)) atTop (𝓝 0)) (x : ℝ) :
    Tendsto (fun t ↦ cdf ((P[| {ω | 0 < immigrationBranchingCount t (N ω)}]).map
      (fun ω ↦ (immigrationBranchingCount t (N ω) : ℝ) / branchingScaleW ν (μ * t))) x)
      atTop (𝓝 (cdf (branchingMittagLefflerMixtureMeasure γ 0) x)) :=
  tendsto_condW_cdf_of_eq_one_eq_one h hN hθ hα hQ_top le_rfl hd
    ((continuous_cdf_branchingMittagLefflerMixtureMeasure_zero h.hγ).continuousAt)

/-- **Comment 5.3**: $D_{\gamma, d}$ has an atom $d / (1 + d)$ at $0$, satisfies
$1 - \hat{D}_{\gamma, d}(\lambda) \sim \lambda^\gamma / (1 + d)$ as $\lambda \downarrow 0$, and
under $q(t) \sim t^{-\alpha / \gamma} L_Q(t)$, the balance condition is equivalent to
$L_R(t) Q(t) / (L_Q(t) R(t)) \to d$. -/
theorem comment_5_3_atom_zero (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) {d : ℝ} (hd_nn : 0 ≤ d) :
    cdf (branchingMittagLefflerMixtureMeasure γ d) 0 = d / (1 + d) ∧
    (branchingMittagLefflerMixtureMeasure γ d).real {0} = d / (1 + d) ∧
    Tendsto (fun lam : ℝ ↦
      (1 - ∫ x, Real.exp (-(lam * x)) ∂(branchingMittagLefflerMixtureMeasure γ d)) / lam ^ γ)
      (𝓝[>] 0) (𝓝 (1 / (1 + d))) ∧
    (∀ (LQ : ℝ → ℝ), θ = 1 → α = γ →
      (qZero μ ν η) ~[atTop] (fun t ↦ t ^ (-α / γ) * LQ t) →
      Tendsto (fun t ↦ (r t * ∫ u in (0 : ℝ)..t, qZero μ ν η u) /
        (qZero μ ν η t * ∫ u in (0 : ℝ)..t, r u)) atTop (𝓝 d) →
      Tendsto (fun t ↦ (LR t * ∫ u in (0 : ℝ)..t, qZero μ ν η u) /
        (LQ t * ∫ u in (0 : ℝ)..t, r u)) atTop (𝓝 d)) := by
  have _ := isProbabilityMeasure_branchingMittagLefflerMixtureMeasure h.hγ hd_nn
  have h1d : 0 < 1 + d := by linarith
  refine ⟨cdf_branchingMittagLefflerMixtureMeasure_zero_arg h.hγ hd_nn, ?_, ?_, ?_⟩
  · have h0 := cdf_branchingMittagLefflerMixtureMeasure_zero_arg h.hγ hd_nn
    rw [cdf_eq_real, ← Iio_union_right,
      measureReal_union (disjoint_singleton_right.mpr (lt_irrefl 0)) (measurableSet_singleton 0),
      measureReal_def, branchingMittagLefflerMixtureMeasure_Iio_zero, ENNReal.toReal_zero,
      zero_add] at h0
    exact h0
  · have hp0 : (0 : ℝ) ^ γ = 0 := Real.zero_rpow h.hγ.1.ne'
    have hp : Tendsto (fun lam : ℝ ↦ lam ^ γ) (𝓝[>] 0) (𝓝 0) :=
      ((by simpa [hp0] using ((continuousAt_id (x := (0 : ℝ))).rpow_const
        (Or.inr h.hγ.1.le)).tendsto : Tendsto (fun lam : ℝ ↦ lam ^ γ) (𝓝 0) (𝓝 0))).mono_left
        nhdsWithin_le_nhds
    have h_lim0 : Tendsto (fun lam : ℝ ↦ (1 / (1 + d)) * (1 / (1 + lam ^ γ)))
        (𝓝[>] 0) (𝓝 ((1 / (1 + d)) * (1 / (1 + 0)))) :=
      tendsto_const_nhds.mul
        (tendsto_const_nhds.div (tendsto_const_nhds.add hp) (by norm_num : (1 : ℝ) + 0 ≠ 0))
    rw [add_zero, div_one, mul_one] at h_lim0; refine h_lim0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
    rw [integral_exp_neg_mul_branchingMittagLefflerMixtureMeasure h.hγ hd_nn hlam.le]
    field_simp [h1d.ne', (Real.rpow_pos_of_pos hlam γ).ne', (by positivity : 1 + lam ^ γ ≠ 0)]; ring
  · intro LQ hθ hα hq_asymp hd_lim
    have hq_pos := h.isRegularlyVarying_qZero.1
    have hR_pos := eventually_pos_integral_of_rpow_mul h.hLR h.hr_loc h.hr_nn h.hr_eq
    have h_ratio := ((isEquivalent_iff_tendsto_one (hq_pos.mono fun _ ht ↦ ht.ne')).mp
      hq_asymp.symm).inv₀ one_ne_zero
    rw [inv_one] at h_ratio
    have h_prod := h_ratio.mul hd_lim; rw [one_mul] at h_prod
    refine h_prod.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hq_pos, hR_pos] with t ht hqt hRt
    have ht_pow : t ^ (-θ) = t ^ (-α / γ) := by
      congr 1; rw [hθ, hα, neg_div, div_self h.hγ.1.ne']
    dsimp only [Pi.div_apply]; rw [h.hr_eq t ht, ht_pow]
    field_simp [hqt.ne', hRt.ne', (Real.rpow_pos_of_pos ht _).ne']

/-- **Comment 5.3** (Section 5, Feller Tauberian tail decay): When $\gamma \in (0, 1)$ and
$d \ge 0$, the limiting distribution $D_{\gamma, d}$ satisfies
$1 - D_{\gamma, d}(x) \sim x^{-\gamma} / [(1 + d) \Gamma(1 - \gamma)]$ as $x \to \infty$. -/
theorem comment_5_3_tail (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    (hγ1 : γ < 1) {d : ℝ} (hd_nn : 0 ≤ d) :
    (fun x : ℝ ↦ 1 - cdf (branchingMittagLefflerMixtureMeasure γ d) x) ~[atTop]
      (fun x ↦ x ^ (-γ) / ((1 + d) * Real.Gamma (1 - γ))) := by
  have _ := isProbabilityMeasure_branchingMittagLefflerMixtureMeasure h.hγ hd_nn
  have h1d : 0 < 1 / (1 + d) := div_pos one_pos (by linarith)
  have h_lim := (h.comment_5_3_atom_zero hd_nn).2.2.1
  refine (feller_tauberian_tail_of_div_tendsto
    (branchingMittagLefflerMixtureMeasure_Iio_zero γ d) ⟨h.hγ.1, hγ1⟩ h1d h_lim).congr_right
    (Eventually.of_forall fun x ↦ ?_)
  simp only [div_eq_mul_inv, mul_inv]; ring

/-! ### 3. Theorem 5.4 and Comment 5.4 (Cross-Regimes) -/

private def stationaryIntegrand (μ : ℝ) (ν η : PMF ℕ) (u : ℝ) : ℝ :=
  (1 - TauCeti.Probability.pgf id η.toMeasure u) /
    (μ * (TauCeti.Probability.pgf id ν.toMeasure u - u))

private lemma continuousOn_stationaryIntegrand (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) :
    ContinuousOn (stationaryIntegrand μ ν η) (Ico 0 1) :=
  ContinuousOn.div
    (continuousOn_const.sub ((continuousOn_pmf_pgf_Icc η).mono Ico_subset_Icc_self))
    (continuousOn_const.mul (((continuousOn_pmf_pgf_Icc ν).mono Ico_subset_Icc_self).sub
      continuousOn_id))
    fun _ hu ↦ mul_ne_zero h.hμ.ne'
      (sub_pos.mpr (sub_lt_pgf_of_isCritical h.offspringMean_eq_one h.nu_one_lt_one hu)).ne'

private lemma nonneg_stationaryIntegrand (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) : 0 ≤ stationaryIntegrand μ ν η u := by
  have hg_le : TauCeti.Probability.pgf id η.toMeasure u ≤ 1 := by
    rw [TauCeti.Probability.pgf_def]
    calc ∫ k : ℕ, u ^ k ∂η.toMeasure
        ≤ ∫ _ : ℕ, (1 : ℝ) ∂η.toMeasure := integral_mono
          (TauCeti.Probability.integrable_pow_of_abs_le_one aemeasurable_id
            (abs_le.mpr ⟨by linarith [hu.1], hu.2.le⟩))
          (integrable_const 1) fun k ↦ pow_le_one₀ hu.1 hu.2.le
      _ = 1 := by simp
  exact div_nonneg (sub_nonneg.mpr hg_le)
    (mul_nonneg h.hμ.le
      (sub_pos.mpr (sub_lt_pgf_of_isCritical h.offspringMean_eq_one h.nu_one_lt_one hu)).le)

private lemma tendsto_continuousBranchingPGF_zero_atTop
    (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) :
    Tendsto (fun T : ℝ ↦ continuousBranchingPGF μ ν T 0) atTop (𝓝 1) := by
  have hinv_lim : Tendsto (fun T : ℝ ↦ 1 - continuousBranchingPGF μ ν T 0) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp (tendsto_scaleW_mul_atTop h)).congr'
      ((eventually_ge_atTop (0 : ℝ)).mono fun T hT ↦ by
        dsimp only [Function.comp_apply]; rw [← h.inv_one_sub_pgf_zero_eq hT, inv_inv])
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv_lim

/-- **Theorem 5.4-(i)** (Section 5, conditional Laplace transform): When $\theta \ge 1$ and
$0 < \alpha / \gamma < 1$, for every $\lambda \ge 0$,
$\mathbb{E}[e^{-\lambda Y(t) / W(\mu t)} \mid Y(t) > 0] \to
1 - \lambda^\alpha / (1 + \lambda^\gamma)^{\alpha / \gamma}$. -/
theorem theorem_5_4_i_laplace (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (immigrationIntensity μ ν η r))
    (hθ : 1 ≤ θ) (hαγ : α / γ < 1) {lam : ℝ} (hlam : 0 ≤ lam) :
    Tendsto (fun t ↦ ∫ ω, Real.exp (-lam * ((immigrationBranchingCount t (N ω) : ℝ) /
      branchingScaleW ν (μ * t))) ∂(P[| {ω | 0 < immigrationBranchingCount t (N ω)}]))
      atTop (𝓝 (∫ x, Real.exp (-(lam * x)) ∂(branchingPowerLimitMeasure α γ))) := by
  have _ := hN.isProbabilityMeasure
  have hIB := branchingImmigrationI_zero_isEquivalent_of_ge_one_lt_one h hθ hαγ
  have hB_pos := eventually_pos_primitive_r_mul_qZero h
  obtain ⟨h_real_pos, h_prob_ne⟩ := eventually_prob_pos_of_isEquivalent_I0 h hN hB_pos hIB
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · rw [integral_exp_neg_mul_branchingPowerLimitMeasure h.hα h.hγ le_rfl,
      Real.zero_rpow h.hα.1.ne', zero_div, sub_zero]
    exact tendsto_condLaplace_zero h_prob_ne
  · let c : ℝ := lam ^ α / (1 + lam ^ γ) ^ (α / γ)
    have hc_pos : 0 < c := by positivity
    have hfA := isEquivalent_const_mul_of_div_tendsto hc_pos
      (tendsto_I_div_R_mul_qZero_of_ge_one h hθ hlam_pos)
    have hRq_zero := tendsto_primitive_r_mul_qZero_zero_of_ge_one h hθ
    have hAB : Tendsto (fun t ↦ (c * ((∫ u in (0 : ℝ)..t, r u) * qZero μ ν η t)) /
        ((∫ u in (0 : ℝ)..t, r u) * qZero μ ν η t)) atTop (𝓝 c) :=
      tendsto_const_nhds.congr' (hB_pos.mono fun _ ht ↦ (mul_div_cancel_right₀ _ ht.ne').symm)
    have h_ratio := tendsto_one_sub_exp_div_of_isEquivalent hfA hIB
      (hB_pos.mono fun _ ht ↦ mul_pos hc_pos ht) hB_pos
      (by simpa using hRq_zero.const_mul c) hRq_zero hAB
    have h_sub := (tendsto_const_nhds (x := (1 : ℝ))).sub h_ratio
    rw [← integral_exp_neg_mul_branchingPowerLimitMeasure h.hα h.hγ hlam_pos.le] at h_sub
    refine h_sub.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ), h_real_pos] with t ht hpos
    exact (condLaplace_eq_one_sub_div h hN ht hpos hlam_pos.le).symm

/-- **Theorem 5.4-(i)** (Section 5, conditional `cdf` convergence): When $\theta \ge 1$ and
$0 < \alpha / \gamma < 1$, for every $x \in \mathbb{R}$,
$\mathbb{P}\{ Y(t) / W(\mu t) \le x \mid Y(t) > 0 \} \to D(\alpha, \gamma; x)$. -/
theorem theorem_5_4_i_cdf (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (immigrationIntensity μ ν η r))
    (hθ : 1 ≤ θ) (hαγ : α / γ < 1) (x : ℝ) :
    Tendsto (fun t ↦ cdf ((P[| {ω | 0 < immigrationBranchingCount t (N ω)}]).map
      (fun ω ↦ (immigrationBranchingCount t (N ω) : ℝ) / branchingScaleW ν (μ * t))) x)
      atTop (𝓝 (cdf (branchingPowerLimitMeasure α γ) x)) :=
  tendsto_condW_cdf_of_laplace h hN (eventually_pos_primitive_r_mul_qZero h)
    (branchingImmigrationI_zero_isEquivalent_of_ge_one_lt_one h hθ hαγ)
    (branchingPowerLimitMeasure α γ)
    (isProbabilityMeasure_branchingPowerLimitMeasure h.hα h.hγ)
    (branchingPowerLimitMeasure_Iio_zero α γ)
    (fun _ hlam ↦ theorem_5_4_i_laplace h hN hθ hαγ hlam)
    ((continuous_cdf_branchingPowerLimitMeasure h.hα h.hγ).continuousAt)

private lemma setIntegral_q_Ioi_eq_deltaTotal (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    (hQ_int : IntegrableOn (qZero μ ν η) (Ioi 0) volume)
    {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    (∫ u in Ioi (0 : ℝ), branchingImmigrationQ μ ν η u s) = deltaTotal μ ν η s := by
  have hprop := ((h.proposition_3_1 hQ_int).1 s (Ico_subset_Icc_self hs)); rw [hprop.2]
  have hFT_lim : Tendsto (fun T : ℝ ↦ continuousBranchingPGF μ ν T s) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_continuousBranchingPGF_zero_atTop h) tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with T _
      rw [continuousBranchingPGF_def, continuousBranchingPGF_def,
        TauCeti.Probability.pgf_def, TauCeti.Probability.pgf_def]
      have := isProbabilityMeasure_continuousBranchingMeasure h.hμ ν
      exact integral_mono (TauCeti.Probability.integrable_pow_of_abs_le_one
        (measurable_continuousBranchingCount T).aemeasurable
        (abs_le.mpr ⟨by norm_num, zero_le_one⟩)) (TauCeti.Probability.integrable_pow_of_abs_le_one
        (measurable_continuousBranchingCount T).aemeasurable
        (abs_le.mpr ⟨by linarith [hs.1], hs.2.le⟩)) fun _ ↦ pow_le_pow_left₀ le_rfl hs.1 _
    · exact (eventually_ge_atTop (0 : ℝ)).mono fun T _ ↦
        continuousBranchingPGF_le_one h.hμ ν T (Ico_subset_Icc_self hs)
  have hcont_prim := (intervalIntegral.continuousOn_primitive_interval (a := s) (b := 1) (by
    rw [uIcc_of_le hs.2.le]
    exact ((h.integrableOn_stationaryIntegrand hQ_int).congr_set_ae Ioo_ae_eq_Icc.symm).mono_set
      (Icc_subset_Icc_left hs.1))).mono Icc_subset_uIcc
  have h_within : Tendsto (fun T : ℝ ↦ continuousBranchingPGF μ ν T s) atTop (𝓝[Icc s 1] 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hFT_lim
      ((eventually_ge_atTop (0 : ℝ)).mono fun T hT ↦
        ⟨(continuousBranchingPGF_zero_time h.hμ ν s).symm.trans_le
          (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
            ((continuousOn_continuousBranchingPGF h.hμ ν h.hasFiniteOffspringMean
              (Ico_subset_Icc_self hs)).mono Icc_subset_Ici_self)
            (fun τ hτ ↦ (h.backward_kolmogorov_eq (interior_Icc.subset hτ).1
              (Ico_subset_Icc_self hs)).hasDerivWithinAt)
            (fun τ hτ ↦ mul_nonneg h.hμ.le (sub_nonneg.mpr (sub_lt_pgf_of_isCritical
              h.offspringMean_eq_one h.nu_one_lt_one ⟨continuousBranchingPGF_nonneg μ ν τ hs.1,
                continuousBranchingPGF_one_time_lt_one h.hμ ν
                  (interior_Icc.subset hτ).1.le hs⟩).le))
            (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT),
          continuousBranchingPGF_le_one h.hμ ν T (Ico_subset_Icc_self hs)⟩)
  exact tendsto_nhds_unique
    ((intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ)) hprop.1 tendsto_id).congr'
      ((eventually_ge_atTop (0 : ℝ)).mono fun T hT ↦ h.intervalIntegral_q_eq hT hs))
    ((hcont_prim 1 ⟨hs.2.le, le_rfl⟩).tendsto.comp h_within)

private lemma branchingImmigrationI_isEquivalent_deltaTotal_mul_r
    (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) (hθ1 : θ < 1) (hαγ : 1 ≤ α / γ)
    (hQ_int : IntegrableOn (qZero μ ν η) (Ioi 0) volume) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    (fun t ↦ branchingImmigrationI μ ν η r t s) ~[atTop]
      (fun t ↦ deltaTotal μ ν η s * r t) := by
  let f' : ℝ → ℝ := fun u ↦ if 0 ≤ u then branchingImmigrationQ μ ν η u s else 0
  have hq'_eq : ∀ u ≥ 0, qZeroExt μ ν η u = qZero μ ν η u := fun _ hu ↦ ite_eq_left hu
  have h_conv := (Asymptotics.convolution_tail_isEquivalent_of_integrable h.hθ hαγ
    h.hr_meas h.hr_loc h.hr_nn h.isRegularlyVarying_r
    (h.measurable_q_Ici (Ico_subset_Icc_self hs))
    (fun x hx ↦ by
      obtain ⟨U, hU, hInt⟩ := h.locallyIntegrableOn_q (Ico_subset_Icc_self hs) x hx
      obtain ⟨V, hV_open, hxV, hVU⟩ := mem_nhdsWithin.mp hU
      exact ⟨V ∩ Ici 0,
        inter_mem (mem_nhdsWithin_of_mem_nhds (hV_open.mem_nhds hxV)) self_mem_nhdsWithin,
        (hInt.mono_set hVU).congr_fun (fun _ hu ↦ (ite_eq_left hu.2).symm)
          (hV_open.measurableSet.inter measurableSet_Ici)⟩)
    ((h.antitoneOn_q (Ico_subset_Icc_self hs)).congr fun _ hu ↦ (ite_eq_left hu).symm)
    (fun u hu ↦ by rw [ite_eq_left hu]; exact h.q_nonneg u (Ico_subset_Icc_self hs))
    (hQ_int.congr_fun (fun _ hu ↦ (hq'_eq _ hu.le).symm) measurableSet_Ioi)
    (by convert isRegularlyVarying_qZeroExt h using 1; ring)
    (fun u hu ↦ by
      rw [ite_eq_left hu, hq'_eq u hu, qZero_eq_q_zero h hu]
      exact h.q_anti_arg u ⟨le_rfl, zero_le_one⟩ (Ico_subset_Icc_self hs) hs.1)
    ((isEquivalent_of_tendsto_one (h.lemma_3_1 hs)).congr'
      ((eventually_ge_atTop (0 : ℝ)).mono fun _ hu ↦ by
        dsimp only [Pi.sub_apply, f', qZeroExt]; rw [ite_eq_left hu, ite_eq_left hu])
      ((eventually_ge_atTop (0 : ℝ)).mono fun _ hu ↦ (hq'_eq _ hu).symm))).2 hθ1
  rw [(setIntegral_congr_fun measurableSet_Ioi fun _ hu ↦ ite_eq_left hu.le).trans
    (setIntegral_q_Ioi_eq_deltaTotal h hQ_int hs)] at h_conv
  refine h_conv.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ?_) EventuallyEq.rfl
  dsimp only [Pi.sub_apply, f', branchingImmigrationI_def]; congr 1
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun _ hu ↦ ?_)
  rw [uIoc_of_le ht] at hu; rw [ite_eq_left hu.1.le]

private lemma deltaTotal_zero_eq_qTotal (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    (hQ_int : IntegrableOn (qZero μ ν η) (Ioi 0) volume) :
    deltaTotal μ ν η 0 = qTotal μ ν η := by
  have hp := h.proposition_3_1 hQ_int; rw [(hp.1 0 ⟨le_rfl, zero_le_one⟩).2, hp.2]

private lemma deltaTotal_pos (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    (hQ_int : IntegrableOn (qZero μ ν η) (Ioi 0) volume)
    {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) : 0 < deltaTotal μ ν η s := by
  have hp := (h.proposition_3_1 hQ_int).1 s (Ico_subset_Icc_self hs)
  rw [hp.2, intervalIntegral.integral_of_le hs.2.le]
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_
    (((h.integrableOn_stationaryIntegrand hQ_int).congr_set_ae Ioo_ae_eq_Ioc.symm).mono_set
      (Ioc_subset_Ioc_left hs.1))).mpr ?_
  · have h_ne1 : ∀ᵐ u ∂volume.restrict (Ioc s 1), u ≠ 1 := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_mem measurableSet_Ioc, h_ne1] with _ hu hu1
    exact nonneg_stationaryIntegrand h ⟨hs.1.trans hu.1.le, lt_of_le_of_ne hu.2 hu1⟩
  · refine lt_of_lt_of_le (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hs.2))
      (measure_mono fun u hu ↦ ⟨?_, Ioo_subset_Ioc_self hu⟩)
    have hu_ico : u ∈ Ico (0 : ℝ) 1 := ⟨hs.1.trans hu.1.le, hu.2⟩
    rw [Function.mem_support]; exact (div_pos (sub_pos.mpr (h.pgf_eta_lt_one hu_ico))
      (mul_pos h.hμ (sub_pos.mpr
        (sub_lt_pgf_of_isCritical h.offspringMean_eq_one h.nu_one_lt_one hu_ico)))).ne'

private lemma eventually_I0_isEquivalent_qTotal_mul_r (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    (hθ1 : θ < 1) (hαγ : 1 ≤ α / γ) (hQ_int : IntegrableOn (qZero μ ν η) (Ioi 0) volume) :
    0 < qTotal μ ν η ∧
      ((fun t ↦ branchingImmigrationI μ ν η r t 0) ~[atTop] (fun t ↦ qTotal μ ν η * r t)) ∧
      (∀ᶠ t in atTop, 0 < qTotal μ ν η * r t) := by
  have hQ_pos : 0 < qTotal μ ν η := by
    rw [← deltaTotal_zero_eq_qTotal h hQ_int]; exact deltaTotal_pos h hQ_int ⟨le_rfl, zero_lt_one⟩
  refine ⟨hQ_pos, ?_, h.isRegularlyVarying_r.1.mono fun _ hrt ↦ mul_pos hQ_pos hrt⟩
  rw [← deltaTotal_zero_eq_qTotal h hQ_int]
  exact branchingImmigrationI_isEquivalent_deltaTotal_mul_r h hθ1 hαγ hQ_int
    (⟨le_rfl, zero_lt_one⟩ : (0 : ℝ) ∈ Ico 0 1)

/-- **Theorem 5.4-(ii)** (Section 5, conditional PGF convergence): When $0 < \theta < 1$ and
$\alpha / \gamma \ge 1$ with $Q = \int_0^\infty q(u)\,\mathrm{d}u < \infty$, for every
$s \in [0, 1)$, $\mathbb{E}[s^{Y(t)} \mid Y(t) > 0] \to 1 - \Delta(s) / Q$. -/
theorem theorem_5_4_ii_pgf (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (immigrationIntensity μ ν η r))
    (hθ1 : θ < 1) (hαγ : 1 ≤ α / γ)
    (hQ_int : IntegrableOn (qZero μ ν η) (Ioi 0) volume)
    {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    Tendsto (fun t ↦ TauCeti.Probability.pgf (fun ω ↦ immigrationBranchingCount t (N ω))
      (P[| {ω | 0 < immigrationBranchingCount t (N ω)}]) s)
      atTop (𝓝 (1 - deltaTotal μ ν η s / qTotal μ ν η)) := by
  obtain ⟨_, hI0, hB_pos⟩ := eventually_I0_isEquivalent_qTotal_mul_r h hθ1 hαγ hQ_int
  obtain ⟨h_real_pos, _⟩ := eventually_prob_pos_of_isEquivalent_I0 h hN hB_pos hI0
  have h_ratio := tendsto_one_sub_exp_div_of_isEquivalent
    (branchingImmigrationI_isEquivalent_deltaTotal_mul_r h hθ1 hαγ hQ_int hs) hI0
    (h.isRegularlyVarying_r.1.mono fun _ hrt ↦ mul_pos (deltaTotal_pos h hQ_int hs) hrt) hB_pos
    (by simpa using h.hr_tendsto_zero.const_mul (deltaTotal μ ν η s))
    (by simpa using h.hr_tendsto_zero.const_mul (qTotal μ ν η))
    (tendsto_const_nhds.congr'
      (h.isRegularlyVarying_r.1.mono fun _ hrt ↦ (mul_div_mul_right _ _ hrt.ne').symm))
  refine ((tendsto_const_nhds (x := (1 : ℝ))).sub h_ratio).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ), h_real_pos] with t ht hpos
  rw [h.condPGF_eq hN ht hpos (Ico_subset_Icc_self hs)]; simp only [immigrationPGF_def]

/-- **Theorem 5.4-(ii)** (Section 5, conditional PMF convergence): Under the hypotheses of
`theorem_5_4_ii_pgf`, for every $k \in \mathbb{N}$,
$\mathbb{P}\{ Y(t) = k \mid Y(t) > 0 \} \to \pi(\{k\})$. -/
theorem theorem_5_4_ii_pmf (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (immigrationIntensity μ ν η r))
    (hθ1 : θ < 1) (hαγ : 1 ≤ α / γ)
    (hQ_int : IntegrableOn (qZero μ ν η) (Ioi 0) volume) (k : ℕ) :
    Tendsto (fun t ↦ (P[| {ω | 0 < immigrationBranchingCount t (N ω)}]).real
      {ω | immigrationBranchingCount t (N ω) = k}) atTop
      (𝓝 ((h.stationaryLimitPMF hQ_int k).toReal)) := by
  have _ := hN.isProbabilityMeasure
  obtain ⟨_, hI0, hB_pos⟩ := eventually_I0_isEquivalent_qTotal_mul_r h hθ1 hαγ hQ_int
  obtain ⟨h_real_pos, h_prob_ne⟩ := eventually_prob_pos_of_isEquivalent_I0 h hN hB_pos hI0
  simpa using tendsto_condPMF_of_pgf P (fun t ω ↦ immigrationBranchingCount t (N ω))
    (fun t ↦ (measurable_immigrationBranchingCount t).comp hN.measurable)
    (fun t s ↦ if 0 ≤ t then immigrationPGF μ ν η r t s else
      TauCeti.Probability.pgf (fun ω ↦ immigrationBranchingCount t (N ω)) P s)
    (fun t s hs ↦ by
      by_cases ht : 0 ≤ t
      · rw [ite_eq_left ht]; exact (h.sevastyanov_yanev_pgf_eq hN ht (Ico_subset_Icc_self hs)).symm
      · rw [ite_eq_right ht])
    h_prob_ne (h.stationaryLimitPMF hQ_int) zero_le_one le_rfl
    (fun s hs ↦ by
      rw [one_mul, h.pgf_stationaryLimitPMF hQ_int (Ico_subset_Icc_self hs)]
      refine (theorem_5_4_ii_pgf h hN hθ1 hαγ hQ_int hs).congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ), h_real_pos] with t ht hpos
      rw [ite_eq_left ht, ite_eq_left ht, h.condPGF_eq hN ht hpos (Ico_subset_Icc_self hs)]) k

/-- **Comment 5.4**: The conditional limiting distributions in Theorem 5.4-(i)
and (ii) coincide with those in Theorems 5.2-(ii) and 5.1-(ii) ($D(\alpha, \gamma)$) and
Thms 5.2-(i) and 5.1-(i) (the stationary distribution $\pi$ with PGF $1 - \Delta(s) / Q$). -/
theorem comment_5_4_coincidence (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) :
    (branchingZeroMixturePowerLimitMeasure 0 α γ = branchingPowerLimitMeasure α γ ∧
      ∀ lam : ℝ, 0 ≤ lam →
        ∫ x, Real.exp (-(lam * x)) ∂(branchingPowerLimitMeasure α γ) =
          1 - lam ^ α / (1 + lam ^ γ) ^ (α / γ)) ∧
    (∀ (hQ_int : IntegrableOn (qZero μ ν η) (Ioi 0) volume) {s : ℝ}, s ∈ Icc (0 : ℝ) 1 →
      TauCeti.Probability.pgf id (h.stationaryLimitPMF hQ_int).toMeasure s =
        1 - deltaTotal μ ν η s / qTotal μ ν η) := by
  refine ⟨⟨?_, fun lam hlam ↦ integral_exp_neg_mul_branchingPowerLimitMeasure h.hα h.hγ hlam⟩,
    fun hQ_int _ hs ↦ h.pgf_stationaryLimitPMF hQ_int hs⟩
  change ENNReal.ofReal 0 • Measure.dirac 0 +
    ENNReal.ofReal (1 - 0) • branchingPowerLimitMeasure α γ = branchingPowerLimitMeasure α γ
  simp

/-! ### 4. Theorem 5.5 and Comment 5.5 (Infinite-Mean / Slow-Decay Regime) -/

private lemma branchingImmigrationI_zero_isEquivalent_of_lt_one_lt_one
    (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) (hθ1 : θ < 1) (hαγ : α / γ < 1) :
    (fun t ↦ branchingImmigrationI μ ν η r t 0) ~[atTop]
      (fun t ↦ t * r t * qZero μ ν η t * beta (1 - α / γ) (1 - θ)) :=
  (Asymptotics.convolution_isEquivalent_of_lt_one_lt_one_of_antitone
    (η := α / γ) h.hθ hθ1 (div_pos h.hα.1 h.hγ.1) hαγ
    h.hr_meas h.hr_loc h.hr_nn h.isRegularlyVarying_r
    h.antitoneOn_qZero (fun _ hu ↦ qZero_nonneg h hu)
    (by convert h.isRegularlyVarying_qZero using 1; ring)).congr'
    ((branchingImmigrationI_zero_eq_conv_qZero h).symm.sub EventuallyEq.rfl) EventuallyEq.rfl

private lemma eventually_pos_trq_mul_beta
    (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) (hθ1 : θ < 1) (hαγ : α / γ < 1) :
    ∀ᶠ t in atTop, 0 < t * r t * qZero μ ν η t * beta (1 - α / γ) (1 - θ) :=
  (eventually_pos_trq h).mono fun _ ht ↦ mul_pos ht (beta_pos (sub_pos.mpr hαγ) (sub_pos.mpr hθ1))

/-- **Theorem 5.5-(i)** (Section 5, conditional Laplace transform): When $0 < \theta < 1$,
$0 < \alpha / \gamma < 1$, and $t r(t) q(t) \to 0$, for every $\lambda \ge 0$,
$\mathbb{E}[e^{-\lambda Y(t) / W(\mu t)} \mid Y(t) > 0] \to
1 - \frac{\lambda^\alpha}{\mathrm{B}(1 - \theta, 1 - \alpha / \gamma)}
\int_0^1 (1 - u)^{-\theta} (u \lambda^\gamma + 1)^{-\alpha / \gamma}\,\mathrm{d}u$. -/
theorem theorem_5_5_i_laplace (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (immigrationIntensity μ ν η r))
    (hθ1 : θ < 1) (hαγ : α / γ < 1)
    (h0 : Tendsto (fun t ↦ t * r t * qZero μ ν η t) atTop (𝓝 0)) {lam : ℝ} (hlam : 0 ≤ lam) :
    Tendsto (fun t ↦ ∫ ω, Real.exp (-lam * ((immigrationBranchingCount t (N ω) : ℝ) /
      branchingScaleW ν (μ * t))) ∂(P[| {ω | 0 < immigrationBranchingCount t (N ω)}]))
      atTop (𝓝 (∫ x, Real.exp (-(lam * x)) ∂(branchingBetaPowerLimitMeasure θ α γ))) := by
  have _ := hN.isProbabilityMeasure
  have hIB := branchingImmigrationI_zero_isEquivalent_of_lt_one_lt_one h hθ1 hαγ
  have htrq_pos := eventually_pos_trq h
  have hB_pos := eventually_pos_trq_mul_beta h hθ1 hαγ
  obtain ⟨h_real_pos, h_prob_ne⟩ := eventually_prob_pos_of_isEquivalent_I0 h hN hB_pos hIB
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · rw [integral_exp_neg_mul_branchingBetaPowerLimitMeasure ⟨h.hθ, hθ1⟩ h.hα h.hγ hαγ le_rfl,
      Real.zero_rpow h.hα.1.ne', zero_div, zero_mul, sub_zero]
    exact tendsto_condLaplace_zero h_prob_ne
  · let J : ℝ := ∫ u in (0 : ℝ)..1, (1 - u) ^ (-θ) * (u * lam ^ γ + 1) ^ (-α / γ)
    have hJ_pos : 0 < J := by
      dsimp only [J]; rw [intervalIntegral.integral_of_le zero_le_one]
      refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ ?_).mpr ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with _ hu
        exact mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hu.2) _)
          (Real.rpow_nonneg (by have := hu.1; positivity) _)
      · have hdom : IntegrableOn (fun u : ℝ ↦ (1 - u) ^ (-θ) * (1 : ℝ)) (Ioc 0 1) volume := by
          have h1 : IntervalIntegrable (fun w : ℝ ↦ w ^ (-θ)) volume 0 1 :=
            intervalIntegral.intervalIntegrable_rpow' (by linarith)
          exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
            ((by simpa only [sub_self, sub_zero] using (h1.comp_sub_left 1).symm :
              IntervalIntegrable (fun w : ℝ ↦ (1 - w) ^ (-θ)) volume 0 1).mul_const 1)
        refine hdom.mono' (((measurable_const.sub measurable_id).pow_const (-θ)).mul
          (((measurable_id.mul measurable_const).add measurable_const).pow_const
            (-α / γ))).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hu.2) _)
          (Real.rpow_nonneg (by have := hu.1; positivity) _)), mul_one]
        have h_le : (u * lam ^ γ + 1) ^ (-α / γ) ≤ 1 := by
          have hbase : 1 ≤ u * lam ^ γ + 1 :=
            le_add_of_nonneg_left (mul_nonneg hu.1.le (Real.rpow_nonneg hlam_pos.le γ))
          simpa only [neg_div, Real.one_rpow] using Real.rpow_le_rpow_of_nonpos zero_lt_one hbase
            (neg_nonpos.mpr (div_pos h.hα.1 h.hγ.1).le)
        exact (mul_le_mul_of_nonneg_left h_le
          (Real.rpow_nonneg (sub_nonneg.mpr hu.2) (-θ))).trans_eq (mul_one _)
      · refine lt_of_lt_of_le (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by norm_num))
          (measure_mono fun _ hu ↦ ⟨?_, Ioo_subset_Ioc_self hu⟩)
        rw [Function.mem_support]; exact (mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr hu.2) _)
          (Real.rpow_pos_of_pos (by have := hu.1; positivity) _)).ne'
    let c : ℝ := lam ^ α * J
    have hc_pos : 0 < c := mul_pos (Real.rpow_pos_of_pos hlam_pos α) hJ_pos
    have hfA := isEquivalent_const_mul_of_div_tendsto hc_pos
      (tendsto_I_div_trq_of_lt_one h hθ1 hαγ hlam_pos)
    have hAB : Tendsto (fun t ↦ (c * (t * r t * qZero μ ν η t)) /
        (t * r t * qZero μ ν η t * beta (1 - α / γ) (1 - θ)))
        atTop (𝓝 (c / beta (1 - α / γ) (1 - θ))) :=
      tendsto_const_nhds.congr' (htrq_pos.mono fun t ht ↦ by
        dsimp only; rw [mul_comm (t * r t * qZero μ ν η t), mul_div_mul_right _ _ ht.ne'])
    have h_ratio := tendsto_one_sub_exp_div_of_isEquivalent hfA hIB
      (htrq_pos.mono fun _ ht ↦ mul_pos hc_pos ht) hB_pos
      (by simpa using h0.const_mul c) (by simpa using h0.mul_const _) hAB
    have h_sub := (tendsto_const_nhds (x := (1 : ℝ))).sub h_ratio
    have h_target : 1 - c / beta (1 - α / γ) (1 - θ) =
        ∫ x, Real.exp (-(lam * x)) ∂(branchingBetaPowerLimitMeasure θ α γ) := by
      rw [integral_exp_neg_mul_branchingBetaPowerLimitMeasure ⟨h.hθ, hθ1⟩ h.hα h.hγ hαγ
        hlam_pos.le, beta_comm]; dsimp only [c, J]; ring
    rw [h_target] at h_sub; refine h_sub.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ), h_real_pos] with t ht hpos
    exact (condLaplace_eq_one_sub_div h hN ht hpos hlam_pos.le).symm

/-- **Theorem 5.5-(i)** (Section 5, conditional `cdf` convergence): Under the hypotheses of
`theorem_5_5_i_laplace`, for every $x \in \mathbb{R}$,
$\mathbb{P}\{ Y(t) / W(\mu t) \le x \mid Y(t) > 0 \} \to D_1(\theta, \alpha, \gamma; x)$. -/
theorem theorem_5_5_i_cdf (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (immigrationIntensity μ ν η r))
    (hθ1 : θ < 1) (hαγ : α / γ < 1)
    (h0 : Tendsto (fun t ↦ t * r t * qZero μ ν η t) atTop (𝓝 0)) (x : ℝ) :
    Tendsto (fun t ↦ cdf ((P[| {ω | 0 < immigrationBranchingCount t (N ω)}]).map
      (fun ω ↦ (immigrationBranchingCount t (N ω) : ℝ) / branchingScaleW ν (μ * t))) x)
      atTop (𝓝 (cdf (branchingBetaPowerLimitMeasure θ α γ) x)) :=
  tendsto_condW_cdf_of_laplace h hN (eventually_pos_trq_mul_beta h hθ1 hαγ)
    (branchingImmigrationI_zero_isEquivalent_of_lt_one_lt_one h hθ1 hαγ)
    (branchingBetaPowerLimitMeasure θ α γ)
    (isProbabilityMeasure_branchingBetaPowerLimitMeasure ⟨h.hθ, hθ1⟩ h.hα h.hγ hαγ)
    (branchingBetaPowerLimitMeasure_Iio_zero ⟨h.hθ, hθ1⟩ h.hα h.hγ hαγ)
    (fun _ hlam ↦ theorem_5_5_i_laplace h hN hθ1 hαγ h0 hlam)
    ((continuous_cdf_branchingBetaPowerLimitMeasure ⟨h.hθ, hθ1⟩ h.hα h.hγ hαγ).continuousAt)

/-- **Theorem 5.5-(ii)** (Section 5, conditional Laplace transform): When $0 < \theta < 1$,
$0 < \alpha / \gamma < 1$, and $t r(t) q(t) \to K \in (0, \infty)$, for every $\lambda \ge 0$,
$\mathbb{E}[e^{-\lambda Y(t) / W(\mu t)} \mid Y(t) > 0] \to
1 - \frac{1 - \exp(-K \lambda^\alpha \int_0^1 (1 - u)^{-\theta}
(u \lambda^\gamma + 1)^{-\alpha / \gamma}\,\mathrm{d}u)}
{1 - \exp(-K \mathrm{B}(1 - \theta, 1 - \alpha / \gamma))}$. -/
theorem theorem_5_5_ii_laplace (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (immigrationIntensity μ ν η r))
    (hθ1 : θ < 1) (hαγ : α / γ < 1) {K : ℝ} (hK : 0 < K)
    (hK_lim : Tendsto (fun t ↦ t * r t * qZero μ ν η t) atTop (𝓝 K))
    {lam : ℝ} (hlam : 0 ≤ lam) :
    Tendsto (fun t ↦ ∫ ω, Real.exp (-lam * ((immigrationBranchingCount t (N ω) : ℝ) /
      branchingScaleW ν (μ * t))) ∂(P[| {ω | 0 < immigrationBranchingCount t (N ω)}]))
      atTop (𝓝 (∫ x, Real.exp (-(lam * x)) ∂(branchingCompoundLimitMeasure K θ α γ))) := by
  have _ := hN.isProbabilityMeasure
  have hIB := branchingImmigrationI_zero_isEquivalent_of_lt_one_lt_one h hθ1 hαγ
  have htrq_pos := eventually_pos_trq h
  have hB_pos := eventually_pos_trq_mul_beta h hθ1 hαγ
  obtain ⟨h_real_pos, h_prob_ne⟩ := eventually_prob_pos_of_isEquivalent_I0 h hN hB_pos hIB
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · rw [integral_exp_neg_mul_branchingCompoundLimitMeasure hK ⟨h.hθ, hθ1⟩ h.hα h.hγ hαγ le_rfl,
      Real.zero_rpow h.hα.1.ne']
    simp only [mul_zero, zero_mul, neg_zero, Real.exp_zero, sub_self, zero_div, sub_zero]
    simpa using tendsto_condLaplace_zero (P := P) (N := N) (μ := μ) (ν := ν) h_prob_ne
  · let J : ℝ := ∫ u in (0 : ℝ)..1, (1 - u) ^ (-θ) * (u * lam ^ γ + 1) ^ (-α / γ)
    have hIs_lim : Tendsto (fun t ↦ branchingImmigrationI μ ν η r t
        (Real.exp (-lam / branchingScaleW ν (μ * t)))) atTop (𝓝 (K * (lam ^ α * J))) := by
      have h1 := (tendsto_I_div_trq_of_lt_one h hθ1 hαγ hlam_pos).mul hK_lim
      rw [mul_comm (lam ^ α * J) K] at h1
      exact h1.congr' (htrq_pos.mono fun _ ht ↦ div_mul_cancel₀ _ ht.ne')
    have hI0_rat := (isEquivalent_iff_tendsto_one (hB_pos.mono fun _ ht ↦ ht.ne')).mp hIB
    have hI0_lim : Tendsto (fun t ↦ branchingImmigrationI μ ν η r t 0)
        atTop (𝓝 (K * beta (1 - θ) (1 - α / γ))) := by
      have h1 := hI0_rat.mul (hK_lim.mul_const (beta (1 - α / γ) (1 - θ))); rw [one_mul] at h1
      have h2 := h1.congr' (hB_pos.mono fun _ ht ↦ div_mul_cancel₀ _ ht.ne')
      rwa [beta_comm (1 - α / γ) (1 - θ)] at h2
    have h_num : Tendsto (fun t ↦ 1 - Real.exp (-branchingImmigrationI μ ν η r t
        (Real.exp (-lam / branchingScaleW ν (μ * t)))))
        atTop (𝓝 (1 - Real.exp (-(K * (lam ^ α * J))))) :=
      tendsto_const_nhds.sub (Real.continuous_exp.continuousAt.tendsto.comp hIs_lim.neg)
    have h_den : Tendsto (fun t ↦ 1 - Real.exp (-branchingImmigrationI μ ν η r t 0))
        atTop (𝓝 (1 - Real.exp (-(K * beta (1 - θ) (1 - α / γ))))) :=
      tendsto_const_nhds.sub (Real.continuous_exp.continuousAt.tendsto.comp hI0_lim.neg)
    have h_den_ne : 1 - Real.exp (-(K * beta (1 - θ) (1 - α / γ))) ≠ 0 := by
      have hc : 0 < K * beta (1 - θ) (1 - α / γ) :=
        mul_pos hK (beta_pos (sub_pos.mpr hθ1) (sub_pos.mpr hαγ))
      linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc)]
    have h_sub := (tendsto_const_nhds (x := (1 : ℝ))).sub (h_num.div h_den h_den_ne)
    have h_target : 1 - (1 - Real.exp (-(K * (lam ^ α * J)))) /
        (1 - Real.exp (-(K * beta (1 - θ) (1 - α / γ)))) =
        ∫ x, Real.exp (-(lam * x)) ∂(branchingCompoundLimitMeasure K θ α γ) := by
      rw [integral_exp_neg_mul_branchingCompoundLimitMeasure hK ⟨h.hθ, hθ1⟩ h.hα h.hγ hαγ
        hlam_pos.le]; dsimp only [J]
      have hint_eq : (∫ u in (0 : ℝ)..1, (1 - u) ^ (-θ) * (u * lam ^ γ + 1) ^ (-α / γ)) =
          ∫ u in (0 : ℝ)..1, (1 - u) ^ (-θ) * (lam ^ γ * u + 1) ^ (-(α / γ)) :=
        intervalIntegral.integral_congr fun u _ ↦ by rw [mul_comm u (lam ^ γ), neg_div]
      rw [hint_eq, mul_assoc, neg_mul, neg_mul]
    rw [h_target] at h_sub; refine h_sub.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ), h_real_pos] with t ht hpos
    exact (condLaplace_eq_one_sub_div h hN ht hpos hlam_pos.le).symm

/-- **Theorem 5.5-(ii)** (Section 5, conditional `cdf` convergence): Under the hypotheses of
`theorem_5_5_ii_laplace`, for every $x \in \mathbb{R}$,
$\mathbb{P}\{ Y(t) / W(\mu t) \le x \mid Y(t) > 0 \} \to D_2(\theta, \alpha, \gamma; x)$. -/
theorem theorem_5_5_ii_cdf (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (immigrationIntensity μ ν η r))
    (hθ1 : θ < 1) (hαγ : α / γ < 1) {K : ℝ} (hK : 0 < K)
    (hK_lim : Tendsto (fun t ↦ t * r t * qZero μ ν η t) atTop (𝓝 K)) (x : ℝ) :
    Tendsto (fun t ↦ cdf ((P[| {ω | 0 < immigrationBranchingCount t (N ω)}]).map
      (fun ω ↦ (immigrationBranchingCount t (N ω) : ℝ) / branchingScaleW ν (μ * t))) x)
      atTop (𝓝 (cdf (branchingCompoundLimitMeasure K θ α γ) x)) :=
  tendsto_condW_cdf_of_laplace h hN (eventually_pos_trq_mul_beta h hθ1 hαγ)
    (branchingImmigrationI_zero_isEquivalent_of_lt_one_lt_one h hθ1 hαγ)
    (branchingCompoundLimitMeasure K θ α γ)
    (isProbabilityMeasure_branchingCompoundLimitMeasure hK ⟨h.hθ, hθ1⟩ h.hα h.hγ hαγ)
    (branchingCompoundLimitMeasure_Iio_zero ⟨h.hθ, hθ1⟩ h.hα h.hγ hαγ)
    (fun _ hlam ↦ theorem_5_5_ii_laplace h hN hθ1 hαγ hK hK_lim hlam)
    ((continuous_cdf_branchingCompoundLimitMeasure hK ⟨h.hθ, hθ1⟩ h.hα h.hγ hαγ).continuousAt)

private lemma tendsto_div_zero_of_isRegularlyVarying_of_monotone {f u v : ℝ → ℝ} {ρ x₀ : ℝ}
    (hx₀ : 0 ≤ x₀) (hf : IsRegularlyVarying f ρ) (_hρ : 0 < ρ) (hmono : MonotoneOn f (Ici x₀))
    (hu : Tendsto u atTop atTop) (hv : Tendsto v atTop atTop)
    (h_ratio : Tendsto (fun t ↦ f (u t) / f (v t)) atTop (𝓝 0)) :
    Tendsto (fun t ↦ u t / v t) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  let δ : ℝ := min (ε / 2) 1
  have hδ_pos : 0 < δ := lt_min (half_pos hε) zero_lt_one
  have hδ_pow : 0 < δ ^ ρ := Real.rpow_pos_of_pos hδ_pos ρ
  obtain ⟨T, hT⟩ := eventually_atTop.mp <| (hu.eventually (eventually_ge_atTop x₀)).and <|
    (hv.eventually (eventually_gt_atTop 0)).and <|
    (hv.eventually (eventually_ge_atTop (x₀ / δ))).and <| (hv.eventually hf.1).and <|
    (hv.eventually ((hf.tendsto_div hδ_pos).eventually (Ioi_mem_nhds (half_lt_self hδ_pow)))).and
      (h_ratio.eventually (Iio_mem_nhds (half_pos hδ_pow)))
  refine ⟨T, fun t ht ↦ ?_⟩
  obtain ⟨hu_ge, hv_pos, hv_ge, hfv_pos, h_low, h_hi⟩ := hT t ht
  have h_lt : f (u t) < f (δ * v t) :=
    ((div_lt_iff₀ hfv_pos).mp h_hi).trans ((lt_div_iff₀ hfv_pos).mp h_low)
  have hu_lt : u t < δ * v t := by
    by_contra! hle
    exact h_lt.not_ge (hmono (by rw [mul_comm]; exact (div_le_iff₀ hδ_pos).mp hv_ge) hu_ge hle)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (hx₀.trans hu_ge) hv_pos.le)]
  exact ((div_lt_iff₀ hv_pos).mpr hu_lt).trans ((min_le_left _ _).trans_lt (half_lt_self hε))

private lemma tendsto_map_div_zero_of_isRegularlyVarying_of_monotone {f u v : ℝ → ℝ} {ρ : ℝ}
    (hf : IsRegularlyVarying f ρ) (hρ : 0 < ρ) (hmono : Monotone f)
    (hf_nn : ∀ x, 0 ≤ f x) (hv : Tendsto v atTop atTop)
    (huv : Tendsto (fun t ↦ u t / v t) atTop (𝓝 0)) :
    Tendsto (fun t ↦ f (u t) / f (v t)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  let δ : ℝ := (ε / 2) ^ ρ⁻¹; have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (half_pos hε) ρ⁻¹
  have h_div := hf.tendsto_div hδ_pos
  rw [show δ ^ ρ = ε / 2 by
    dsimp only [δ]; rw [← Real.rpow_mul (half_pos hε).le, inv_mul_cancel₀ hρ.ne', Real.rpow_one]]
    at h_div
  obtain ⟨T, hT⟩ := eventually_atTop.mp <| (hv.eventually (eventually_gt_atTop 0)).and <|
    (hv.eventually hf.1).and <|
    (hv.eventually (h_div.eventually (Iio_mem_nhds (half_lt_self hε)))).and
      (huv.eventually (Iio_mem_nhds hδ_pos))
  refine ⟨T, fun t ht ↦ ?_⟩
  obtain ⟨hv_pos, hfv_pos, h_hi, huv_lt⟩ := hT t ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (hf_nn _) hfv_pos.le)]
  exact (div_le_div_of_nonneg_right (hmono ((div_lt_iff₀ hv_pos).mp huv_lt).le)
    hfv_pos.le).trans_lt h_hi

private lemma tendsto_immigrantScalePsiInv_primitive_r_atTop
    (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) (hθ1 : θ < 1) :
    Tendsto (fun t ↦ immigrantScalePsiInv η (∫ u in (0 : ℝ)..t, r u)) atTop atTop :=
  h.isAsymptoticInverseAtTop_immigrantScalePsiInv.1.comp
    (tendsto_integral_atTop_of_lt_one hθ1 h.hLR h.hr_loc h.hr_eq)

private lemma tendsto_I_stable_regime (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    (hθ1 : θ < 1) (htop : Tendsto (fun t ↦ t * r t * qZero μ ν η t) atTop atTop)
    {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun t ↦ branchingImmigrationI μ ν η r t
      (Real.exp (-lam / immigrantScalePsiInv η (∫ u in (0 : ℝ)..t, r u))))
      atTop (𝓝 (lam ^ α)) := by
  let R : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, r u
  let a : ℝ → ℝ := fun t ↦ immigrantScalePsiInv η (R t)
  let s : ℝ → ℝ := fun t ↦ Real.exp (-lam / a t)
  have hR_top : Tendsto R atTop atTop := tendsto_integral_atTop_of_lt_one hθ1 h.hLR h.hr_loc h.hr_eq
  have hPsi_inv := h.isAsymptoticInverseAtTop_immigrantScalePsiInv
  have ha_top : Tendsto a atTop atTop := hPsi_inv.1.comp hR_top
  have hPsi_R_rat : Tendsto (fun t ↦ R t / immigrantScalePsi η (a t)) atTop (𝓝 1) := by
    have h1 := ((isEquivalent_iff_tendsto_one
      ((hR_top.eventually (eventually_gt_atTop 0)).mono fun _ ht ↦ ht.ne')).mp
      (hPsi_inv.2.comp_tendsto hR_top)).inv₀ one_ne_zero
    rw [inv_one] at h1; exact h1.congr fun _ ↦ inv_div _ _
  have h1s_a : Tendsto (fun t ↦ (1 - s t)⁻¹ / a t) atTop (𝓝 (lam⁻¹)) :=
    tendsto_inv_one_sub_exp_neg_div ha_top hlam
  have h1s_top : Tendsto (fun t ↦ (1 - s t)⁻¹) atTop atTop :=
    (Filter.Tendsto.pos_mul_atTop (inv_pos.mpr hlam) h1s_a ha_top).congr'
      ((ha_top.eventually (eventually_gt_atTop 0)).mono fun _ hat ↦ div_mul_cancel₀ _ hat.ne')
  have h_step : ∀ c ≥ 0,
      Tendsto (fun t ↦ branchingScaleW ν (μ * (c * t) + branchingScaleV ν ((1 - s t)⁻¹)) / a t)
        atTop (𝓝 (lam⁻¹)) →
      Tendsto (fun t ↦ R t * branchingImmigrationQ μ ν η (c * t) (s t)) atTop (𝓝 (lam ^ α)) := by
    intro c hc hW_a
    have hPsi_rat := tendsto_rpow_ratio_of_isRegularlyVarying (inv_pos.mpr hlam)
      h.isRegularlyVarying_immigrantScalePsi h.monotone_immigrantScalePsi.measurable ha_top hW_a
    have h_prod : Tendsto (fun t ↦ R t * branchingImmigrationQ μ ν η (c * t) (s t))
        atTop (𝓝 (1 * (lam⁻¹ ^ α)⁻¹)) :=
      (hPsi_R_rat.mul (hPsi_rat.inv₀ (Real.rpow_pos_of_pos (inv_pos.mpr hlam) α).ne')).congr' ?_
    · rw [one_mul, Real.inv_rpow hlam.le, inv_inv] at h_prod; exact h_prod
    · filter_upwards [eventually_ge_atTop (0 : ℝ), ha_top.eventually (eventually_gt_atTop 1)]
        with t ht hat1
      have hs_mem : s t ∈ Ico (0 : ℝ) 1 := ⟨(Real.exp_pos _).le, Real.exp_lt_one_iff.mpr
        (div_neg_of_neg_of_pos (neg_lt_zero.mpr hlam) (zero_lt_one.trans hat1))⟩
      have hPsi_a_pos : 0 < immigrantScalePsi η (a t) := by
        rw [h.immigrantScalePsi_eq hat1]
        exact div_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hat1) α) (h.l_pos hat1)
      change R t / immigrantScalePsi η (a t) * (immigrantScalePsi η
        (branchingScaleW ν (μ * (c * t) + branchingScaleV ν ((1 - s t)⁻¹))) /
          immigrantScalePsi η (a t))⁻¹ = R t * branchingImmigrationQ μ ν η (c * t) (s t)
      rw [h.q_eq_inv_psi_W (mul_nonneg hc ht) hs_mem]; field_simp [hPsi_a_pos.ne']
  have hW_div_a : Tendsto (fun t ↦ branchingScaleW ν (μ * t) / a t) atTop (𝓝 0) := by
    have hPsi_div : Tendsto
        (fun t ↦ immigrantScalePsi η (branchingScaleW ν (μ * t)) / immigrantScalePsi η (a t))
        atTop (𝓝 0) := by
      have hR_tr := (isEquivalent_iff_tendsto_one
        (((eventually_gt_atTop (0 : ℝ)).and h.isRegularlyVarying_r.1).mono fun t ht ↦
          (div_pos (mul_pos ht.1 ht.2) (sub_pos.mpr hθ1)).ne')).mp
        (isEquivalent_integral_of_lt_one hθ1 h.hLR h.hr_loc h.hr_eq)
      have h_prod : Tendsto (fun t ↦ immigrantScalePsi η (branchingScaleW ν (μ * t)) /
          immigrantScalePsi η (a t)) atTop (𝓝 ((1 - θ) * (1 * 1⁻¹ * 0))) :=
        ((tendsto_const_nhds (x := 1 - θ)).mul ((hPsi_R_rat.mul (hR_tr.inv₀ one_ne_zero)).mul
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop htop))).congr' ?_
      · rw [mul_zero, mul_zero] at h_prod; exact h_prod
      · filter_upwards [eventually_gt_atTop (0 : ℝ), h.isRegularlyVarying_r.1,
          h.isRegularlyVarying_qZero.1, hR_top.eventually (eventually_gt_atTop 0),
          ha_top.eventually (eventually_gt_atTop 1)] with t ht hrt hqt hRt hat1
        have hPsi_a_pos : 0 < immigrantScalePsi η (a t) := by
          rw [h.immigrantScalePsi_eq hat1]
          exact div_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hat1) α) (h.l_pos hat1)
        dsimp only [Pi.div_apply, R]; rw [h.qZero_eq_inv_psi_W ht.le]
        field_simp [ht.ne', hrt.ne', hqt.ne', hRt.ne', hPsi_a_pos.ne', (sub_pos.mpr hθ1).ne']
        exact mul_div_cancel_left₀ _ hRt.ne'
    exact tendsto_div_zero_of_isRegularlyVarying_of_monotone le_rfl
      h.isRegularlyVarying_immigrantScalePsi h.hα.1
      (h.monotone_immigrantScalePsi.monotoneOn (Ici 0)) (tendsto_scaleW_mul_atTop h) ha_top hPsi_div
  have hW_div_1s : Tendsto (fun t ↦ branchingScaleW ν (μ * t) / (1 - s t)⁻¹) atTop (𝓝 0) := by
    have h1 := hW_div_a.mul (h1s_a.inv₀ (inv_pos.mpr hlam).ne'); rw [zero_mul] at h1
    refine h1.congr' (ha_top.eventually (eventually_gt_atTop 0) |>.and
      (h1s_top.eventually (eventually_gt_atTop 0)) |>.mono fun t ⟨hat, h1st⟩ ↦ ?_)
    field_simp [hat.ne', h1st.ne']
  have hV_nn : ∀ x, 0 ≤ scaleVExt ν x := fun x ↦ by
    dsimp only [scaleVExt]; split_ifs with hx
    · rw [← branchingScaleV_one ν]
      exact (strictMonoOn_branchingScaleV h.offspringMean_eq_one h.nu_one_lt_one).monotoneOn
        le_rfl hx hx
    · exact le_rfl
  have hV_1s_top : Tendsto (fun t ↦ branchingScaleV ν ((1 - s t)⁻¹)) atTop atTop :=
    (((isRegularlyVarying_scaleVExt h).tendsto_atTop_of_pos
      (monotone_scaleVExt h).measurable h.hγ.1).comp h1s_top).congr'
      ((h1s_top.eventually (eventually_ge_atTop 1)).mono fun _ ht ↦ by
        dsimp only [Function.comp_apply, scaleVExt]; rw [ite_eq_left ht])
  have hμt_div_V : Tendsto (fun t ↦ (μ * t) / branchingScaleV ν ((1 - s t)⁻¹)) atTop (𝓝 0) := by
    refine (tendsto_map_div_zero_of_isRegularlyVarying_of_monotone (isRegularlyVarying_scaleVExt h)
      h.hγ.1 (monotone_scaleVExt h) hV_nn h1s_top hW_div_1s).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ), h1s_top.eventually (eventually_ge_atTop 1)]
      with t ht h1s1
    dsimp only [scaleVExt]
    rw [ite_eq_left (one_le_branchingScaleW ν (μ * t)), ite_eq_left h1s1,
      branchingScaleV_branchingScaleW h.offspringMean_eq_one h.nu_one_lt_one
        (mul_nonneg h.hμ.le ht)]
  let h_ker : ℝ → ℝ → ℝ := fun t u ↦ if 0 ≤ a t then branchingImmigrationQ μ ν η u (s t) else 0
  have hs_mem_of_nn : ∀ {t : ℝ}, 0 ≤ a t → s t ∈ Icc (0 : ℝ) 1 := fun ha ↦
    ⟨(Real.exp_pos _).le,
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam.le) ha)⟩
  have hconv := Asymptotics.tendsto_convolution_stable_regime
    (h := h_ker) h.hθ hθ1 h.hα.1 hlam h.hr_meas h.hr_loc h.hr_nn h.isRegularlyVarying_r
    (fun t _ u _ ↦ by
      change 0 ≤ if 0 ≤ a t then branchingImmigrationQ μ ν η u (s t) else 0
      split_ifs with ha; · exact h.q_nonneg u (hs_mem_of_nn ha)
      · exact le_rfl)
    (fun t _ ↦ by
      by_cases ha : 0 ≤ a t
      · simpa only [h_ker, ha, ↓reduceIte] using h.antitoneOn_q (hs_mem_of_nn ha)
      · intro _ _ _ _ _; change (if 0 ≤ a t then _ else 0) ≤ (if 0 ≤ a t then _ else 0)
        rw [ite_eq_right ha, ite_eq_right ha])
    ((h_step 0 le_rfl (h1s_a.congr' ((h1s_top.eventually (eventually_ge_atTop 1)).mono
      fun t h1s1 ↦ by
        change (1 - s t)⁻¹ / a t =
          branchingScaleW ν (μ * (0 * t) + branchingScaleV ν ((1 - s t)⁻¹)) / a t
        rw [zero_mul, mul_zero, zero_add,
          branchingScaleW_branchingScaleV h.offspringMean_eq_one h.nu_one_lt_one h1s1]))).congr'
      ((ha_top.eventually (eventually_ge_atTop 0)).mono fun t ha ↦ by
        change R t * branchingImmigrationQ μ ν η (0 * t) (s t) =
          (∫ u in (0 : ℝ)..t, r u) * (if 0 ≤ a t then branchingImmigrationQ μ ν η 0 (s t) else 0)
        rw [ite_eq_left ha, zero_mul]))
    (fun c hc ↦ by
      have h_arg_rat : Tendsto (fun t ↦
          (μ * (c * t) + branchingScaleV ν ((1 - s t)⁻¹)) / branchingScaleV ν ((1 - s t)⁻¹))
          atTop (𝓝 1) := by
        have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add (hμt_div_V.const_mul c)
        rw [mul_zero, add_zero] at h1; refine h1.congr'
          ((hV_1s_top.eventually (eventually_gt_atTop 0)).mono fun _ hV_pos ↦ ?_)
        field_simp [hV_pos.ne']; ring
      have hW_rat : Tendsto (fun t ↦
          branchingScaleW ν (μ * (c * t) + branchingScaleV ν ((1 - s t)⁻¹)) /
            branchingScaleW ν (branchingScaleV ν ((1 - s t)⁻¹))) atTop (𝓝 1) := by
        have h1 := tendsto_rpow_ratio_of_isRegularlyVarying zero_lt_one
          (isRegularlyVarying_scaleWExt h) (monotone_scaleWExt h).measurable hV_1s_top h_arg_rat
        rw [Real.one_rpow] at h1; refine h1.congr' ?_
        filter_upwards [eventually_ge_atTop (0 : ℝ),
          hV_1s_top.eventually (eventually_gt_atTop 0)] with t ht hV_pos
        dsimp only [scaleWExt]
        rw [ite_eq_left (add_nonneg (mul_nonneg h.hμ.le (mul_nonneg hc.1.le ht)) hV_pos.le),
          ite_eq_left hV_pos.le]
      have hW_a : Tendsto (fun t ↦
          branchingScaleW ν (μ * (c * t) + branchingScaleV ν ((1 - s t)⁻¹)) / a t)
          atTop (𝓝 (lam⁻¹)) := by
        have h1 := hW_rat.mul h1s_a; rw [one_mul] at h1
        refine h1.congr' ((h1s_top.eventually (eventually_ge_atTop 1)).mono fun t h1s1 ↦ ?_)
        rw [branchingScaleW_branchingScaleV h.offspringMean_eq_one h.nu_one_lt_one h1s1]
        exact div_mul_div_cancel₀ (inv_ne_zero (inv_pos.mp (zero_lt_one.trans_le h1s1)).ne')
      exact (h_step c hc.1.le hW_a).congr'
        ((ha_top.eventually (eventually_ge_atTop 0)).mono fun t ha ↦ by
          change R t * branchingImmigrationQ μ ν η (c * t) (s t) = (∫ u in (0 : ℝ)..t, r u) *
            (if 0 ≤ a t then branchingImmigrationQ μ ν η (c * t) (s t) else 0)
          rw [ite_eq_left ha]))
  refine hconv.congr' ((ha_top.eventually (eventually_ge_atTop 0)).mono fun t ha ↦ ?_)
  change (∫ u in (0 : ℝ)..t, r (t - u) *
    (if 0 ≤ a t then branchingImmigrationQ μ ν η u (s t) else 0)) =
    ∫ u in (0 : ℝ)..t, r (t - u) * branchingImmigrationQ μ ν η u (s t)
  exact intervalIntegral.integral_congr fun _ _ ↦ by rw [ite_eq_left ha]

/-- **Theorem 5.5-(iii)** (Section 5, unconditional Laplace transform): When
$0 < \theta < 1$, $0 < \alpha / \gamma < 1$, and $t r(t) q(t) \to \infty$,
$\mathbb{E}[e^{-\lambda Y(t) / \overleftarrow{\Psi}(R(t))}] \to e^{-\lambda^\alpha}$
for every $\lambda \ge 0$. -/
theorem theorem_5_5_iii_laplace (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (immigrationIntensity μ ν η r))
    (hθ1 : θ < 1) (_hαγ : α / γ < 1)
    (htop : Tendsto (fun t ↦ t * r t * qZero μ ν η t) atTop atTop) {lam : ℝ} (hlam : 0 ≤ lam) :
    Tendsto (fun t ↦ ∫ ω, Real.exp (-lam * ((immigrationBranchingCount t (N ω) : ℝ) /
      immigrantScalePsiInv η (∫ u in (0 : ℝ)..t, r u))) ∂P)
      atTop (𝓝 (∫ x, Real.exp (-(lam * x)) ∂(branchingStableLimitMeasure α))) := by
  have _ := hN.isProbabilityMeasure
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · rw [integral_exp_neg_mul_branchingStableLimitMeasure h.hα le_rfl,
      Real.zero_rpow h.hα.1.ne', neg_zero, Real.exp_zero]; simp
  · have ha_top := tendsto_immigrantScalePsiInv_primitive_r_atTop h hθ1
    have h_exp := Real.continuous_exp.continuousAt.tendsto.comp
      (tendsto_I_stable_regime h hθ1 htop hlam_pos).neg
    rw [← integral_exp_neg_mul_branchingStableLimitMeasure h.hα hlam_pos.le] at h_exp
    refine h_exp.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ), ha_top.eventually (eventually_gt_atTop 0)]
      with t ht hat
    rw [laplace_immigrationBranchingCount_eq h.hμ ν η h.hasFiniteOffspringMean
      h.hr_meas h.hr_loc h.hr_nn hN ht hlam_pos.le hat]
    simp only [immigrationPGF_def, Function.comp_apply]

private lemma tendsto_uncond_psiInv_cdf_of_lt_one (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (immigrationIntensity μ ν η r))
    (hθ1 : θ < 1) (hαγ : α / γ < 1)
    (htop : Tendsto (fun t ↦ t * r t * qZero μ ν η t) atTop atTop)
    {x : ℝ} (hx : ContinuousAt (cdf (branchingStableLimitMeasure α)) x) :
    Tendsto (fun t ↦ cdf (P.map (fun ω ↦ (immigrationBranchingCount t (N ω) : ℝ) /
      immigrantScalePsiInv η (∫ u in (0 : ℝ)..t, r u))) x)
      atTop (𝓝 (cdf (branchingStableLimitMeasure α) x)) := by
  have _ := hN.isProbabilityMeasure
  let a : ℝ → ℝ := fun t ↦ immigrantScalePsiInv η (∫ u in (0 : ℝ)..t, r u)
  have ha_top := tendsto_immigrantScalePsiInv_primitive_r_atTop h hθ1
  have hmeas : ∀ t : ℝ, Measurable (fun ω ↦ (immigrationBranchingCount t (N ω) : ℝ) / a t) :=
    fun t ↦ (measurable_from_top.comp
      ((measurable_immigrationBranchingCount t).comp hN.measurable)).div_const (a t)
  refine tendsto_cdf_of_tendsto_laplace_atTop
    (Eventually.of_forall fun t ↦
      (Measure.isProbabilityMeasure_map_iff (hmeas t).aemeasurable).mpr inferInstance)
    (isProbabilityMeasure_branchingStableLimitMeasure h.hα)
    ((ha_top.eventually (eventually_gt_atTop 0)).mono fun t hat ↦ by
      rw [Measure.map_apply (hmeas t) measurableSet_Iio,
        show (fun ω ↦ (immigrationBranchingCount t (N ω) : ℝ) / a t) ⁻¹' Iio 0 = ∅ from
          eq_empty_of_forall_notMem fun ω hω ↦
            not_lt.mpr (div_nonneg (Nat.cast_nonneg _) hat.le) hω, measure_empty])
    (branchingStableLimitMeasure_Iio_zero α)
    (fun lam hlam ↦ (theorem_5_5_iii_laplace h hN hθ1 hαγ htop hlam).congr fun t ↦ by
      rw [integral_map (hmeas t).aemeasurable (by fun_prop)]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_); dsimp only [a]; ring_nf) hx

/-- **Theorem 5.5-(iii)** (Section 5, unconditional `cdf` for $\alpha < 1$): When
$0 < \theta < 1$, $0 < \alpha < 1$, $\alpha / \gamma < 1$, and $t r(t) q(t) \to \infty$,
$\mathbb{P}\{ Y(t) / \overleftarrow{\Psi}(R(t)) \le x \} \to D_3(\alpha; x)$
for every $x \in \mathbb{R}$. -/
theorem theorem_5_5_iii_cdf_of_lt_one (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (immigrationIntensity μ ν η r))
    (hθ1 : θ < 1) (hα1 : α < 1) (hαγ : α / γ < 1)
    (htop : Tendsto (fun t ↦ t * r t * qZero μ ν η t) atTop atTop) (x : ℝ) :
    Tendsto (fun t ↦ cdf (P.map (fun ω ↦ (immigrationBranchingCount t (N ω) : ℝ) /
      immigrantScalePsiInv η (∫ u in (0 : ℝ)..t, r u))) x)
      atTop (𝓝 (cdf (branchingStableLimitMeasure α) x)) :=
  tendsto_uncond_psiInv_cdf_of_lt_one h hN hθ1 hαγ htop
    ((continuous_cdf_branchingStableLimitMeasure ⟨h.hα.1, hα1⟩).continuousAt)

/-- **Theorem 5.5-(iii) boundary note** (Section 5, degenerate $\alpha = 1$ regime): When
$0 < \theta < 1$ and $\alpha = 1$, the offspring index $\gamma \in (0, 1]$ forces
$\alpha / \gamma = 1 / \gamma \ge 1$ (so the Theorem 5.5-(iii) regime $\alpha / \gamma < 1$,
$t r(t) q(t) \to \infty$ is empty at $\alpha = 1$). Consequently $\mathbb{P}\{Y(t) > 0\} \to 0$
(`comment_4_2_ii`), and the unconditional normalized ratio
$Y(t) / \overleftarrow{\Psi}(R(t))$ converges in `cdf` at every $x \in \mathbb{R}$ to
$\delta_0$ (rather than $D_3(1) = \delta_1$). -/
theorem theorem_5_5_iii_cdf_of_eq_one (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (immigrationIntensity μ ν η r))
    (hθ1 : θ < 1) (hα1 : α = 1) (x : ℝ) :
    Tendsto (fun t ↦ cdf (P.map (fun ω ↦ (immigrationBranchingCount t (N ω) : ℝ) /
      immigrantScalePsiInv η (∫ u in (0 : ℝ)..t, r u))) x)
      atTop (𝓝 (cdf (Measure.dirac 0) x)) :=
  have _ := hN.isProbabilityMeasure
  tendsto_cdf_div_dirac_zero (fun t ↦ (measurable_immigrationBranchingCount t).comp hN.measurable)
    (tendsto_immigrantScalePsiInv_primitive_r_atTop h hθ1)
    (h.tendsto_prob_pos_zero_of_lt_one_of_one_le hN hθ1
      (by rw [hα1]; exact (one_le_div h.hγ.1).mpr h.hγ.2)) x

/-- **Comment 5.5**: Regular variation indices in Theorem 5.5: $W(\mu t)$ has
index $1 / \gamma$, and for $0 < \theta < 1$, $\overleftarrow{\Psi}(R(t))$ has index
$(1 - \theta) / \alpha$ ($1 / \gamma$ on $\theta + \alpha / \gamma = 1$, and $\theta / \alpha$
when $\theta = 1 / 2$). -/
theorem comment_5_5_normalizing_indices (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) :
    IsRegularlyVarying (fun t ↦ branchingScaleW ν (μ * t)) (1 / γ) ∧
    (θ < 1 → IsRegularlyVarying
      (fun t ↦ immigrantScalePsiInv η (∫ u in (0 : ℝ)..t, r u)) ((1 - θ) / α)) ∧
    (θ + α / γ = 1 → (1 - θ) / α = 1 / γ) ∧
    (θ + α / γ = 1 → θ = 1 / 2 → (1 - θ) / α = θ / α) := by
  refine ⟨isRegularlyVarying_scaleW_mul h, fun hθ1 ↦ ?_, fun hsum ↦ ?_, fun _ hhalf ↦ ?_⟩
  · let R_ext : ℝ → ℝ := fun t ↦ if 0 ≤ t then ∫ u in (0 : ℝ)..t, r u else 0
    have hR_rv : IsRegularlyVarying R_ext (1 - θ) :=
      (isRegularlyVarying_integral_of_lt_one hθ1 h.hLR h.hr_loc h.hr_eq).congr
        ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦ (ite_eq_left ht).symm)
    have hR_top : Tendsto R_ext atTop atTop :=
      (tendsto_integral_atTop_of_lt_one hθ1 h.hLR h.hr_loc h.hr_eq).congr'
        ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦ (ite_eq_left ht).symm)
    let g : ℝ → ℝ := fun t ↦ immigrantScalePsiInv η (R_ext t)
    have hPsi_inv := h.isAsymptoticInverseAtTop_immigrantScalePsiInv
    have hg_top : Tendsto g atTop atTop := hPsi_inv.1.comp hR_top
    have hPsi_g := hPsi_inv.2.comp_tendsto hR_top
    have hg_rv : IsRegularlyVarying g ((1 - θ) / α) := by
      refine ⟨hg_top.eventually (eventually_gt_atTop 0), fun c hc ↦ ?_⟩
      let p : ℝ := c ^ ((1 - θ) / α); have hp_pos : 0 < p := Real.rpow_pos_of_pos hc _
      have h2 : (fun t ↦ immigrantScalePsi η (p * g t)) ~[atTop]
          (fun t ↦ c ^ (1 - θ) * R_ext t) := by
        have h2a := isEquivalent_const_mul_of_div_tendsto (Real.rpow_pos_of_pos hp_pos _)
          ((h.isRegularlyVarying_immigrantScalePsi.2 p hp_pos).comp hg_top)
        rw [show p ^ α = c ^ (1 - θ) by
          dsimp only [p]; rw [← Real.rpow_mul hc.le, div_mul_cancel₀ _ h.hα.1.ne']] at h2a
        exact h2a.trans ((IsEquivalent.refl (u := fun _ ↦ c ^ (1 - θ))).mul hPsi_g)
      have heq := h.isRegularlyVarying_immigrantScalePsi.isEquivalent_of_comp_isEquivalent
        h.monotone_immigrantScalePsi.measurable h.hα.1.ne'
        (hg_top.comp (tendsto_id.const_mul_atTop hc)) (hg_top.const_mul_atTop hp_pos)
        (((hPsi_g.comp_tendsto (tendsto_id.const_mul_atTop hc)).trans
          (isEquivalent_const_mul_of_div_tendsto
            (Real.rpow_pos_of_pos hc _) (hR_rv.2 c hc))).trans h2.symm)
      have h_lim := ((isEquivalent_iff_tendsto_one ((hg_top.eventually (eventually_gt_atTop 0)).mono
        fun _ ht ↦ mul_ne_zero hp_pos.ne' ht.ne')).mp heq).const_mul p
      rw [mul_one] at h_lim; exact h_lim.congr fun _ ↦ by
        dsimp only [Pi.div_apply, Function.comp_apply, id_eq]; field_simp [hp_pos.ne']
    exact hg_rv.congr ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦ by
      dsimp only [g, R_ext]; rw [ite_eq_left ht])
  · rw [show 1 - θ = α / γ by linarith]; field_simp [h.hα.1.ne', h.hγ.1.ne']
  · rw [hhalf]; norm_num

/-- **Comment 5.5-(i)** (Section 5, Feller Tauberian tail decay): When $0 < \theta < 1$ and
$0 < \alpha / \gamma < 1$, the limiting distribution $D_1(\theta, \alpha, \gamma)$ satisfies
$$1 - D_1(\theta, \alpha, \gamma; x) \sim
  \frac{x^{-\alpha}}{\Gamma(1 - \alpha) (1 - \theta) \mathrm{B}(1 - \theta, 1 - \alpha / \gamma)},
  \qquad x \to \infty.$$ -/
theorem comment_5_5_i_tail (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    (hθ1 : θ < 1) (hαγ : α / γ < 1) :
    (fun x : ℝ ↦ 1 - cdf (branchingBetaPowerLimitMeasure θ α γ) x) ~[atTop]
      (fun x ↦ x ^ (-α) / (Real.Gamma (1 - α) * (1 - θ) *
        ProbabilityTheory.beta (1 - θ) (1 - α / γ))) :=
  tail_branchingBetaPowerLimitMeasure ⟨h.hθ, hθ1⟩ h.hα h.hγ hαγ

/-- **Comment 5.5-(ii)** (Section 5, Feller Tauberian tail decay): When $0 < \theta < 1$,
$\theta + \alpha / \gamma = 1$, and $K > 0$, the limiting distribution $D_2(\theta, \alpha, \gamma)$
satisfies
$$1 - D_2(\theta, \alpha, \gamma; x) \sim \frac{K x^{-\alpha}}{\Gamma(1 - \alpha) (1 - \theta)
  [1 - \exp(-K \mathrm{B}(\theta, 1 - \theta))]}, \qquad x \to \infty.$$ -/
theorem comment_5_5_ii_tail (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    (hθ1 : θ < 1) (hsum : θ + α / γ = 1) {K : ℝ} (hK : 0 < K) :
    (fun x : ℝ ↦ 1 - cdf (branchingCompoundLimitMeasure K θ α γ) x) ~[atTop]
      (fun x ↦ K * x ^ (-α) / (Real.Gamma (1 - α) * (1 - θ) *
        (1 - Real.exp (-(K * ProbabilityTheory.beta θ (1 - θ)))))) :=
  tail_branchingCompoundLimitMeasure hK ⟨h.hθ, hθ1⟩ h.hα h.hγ hsum

end IsCriticalMBPNPI

end Papers.arxiv_2501_03270
