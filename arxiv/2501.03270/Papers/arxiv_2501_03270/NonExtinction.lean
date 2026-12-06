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

public import Mathlib.Probability.Distributions.Beta
public import Papers.arxiv_2501_03270.Model

import PaperLib.Probability.MarkovBranching.ConvolutionAsymptotics
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Non-Extinction Probability Asymptotics (Section 4)

Formalizes the asymptotic behavior of the non-extinction probability
$P_t = \mathbf{P}\{Y(t) > 0\} = 1 - \Phi(t; 0) = 1 - \exp(-I(t))$ of Mitov and Yanev
(arXiv:2501.03270v1, Section 4):
- Exponential-to-integral asymptotic bridge `isEquivalent_prob_pos_of_tendsto_zero`,
- Theorem 4.1 (Section 4, eq. `(11)`) and Comment 4.1 for
  $\theta \ge 1$ and $\alpha / \gamma \ge 1$,
- Theorem 4.2-(i)–(ii) and Comment 4.2 in the mixed
  boundary regimes ($\theta \ge 1$, $0 < \alpha / \gamma < 1$ and
  $0 < \theta < 1$, $\alpha / \gamma \ge 1$),
- Theorem 4.3-(i)–(iii) and Comment 4.3 in the doubly
  regularly varying regime $0 < \theta < 1$, $0 < \alpha / \gamma < 1$.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory Topology

namespace Papers.arxiv_2501_03270

namespace IsCriticalMBPNPI

variable {μ : ℝ} {ν η : PMF ℕ} {r : ℝ → ℝ} {γ α θ : ℝ} {L l LR : ℝ → ℝ}

/-! ### 1. Private Helpers for Measurable Extensions and Asymptotic Algebra -/

private lemma isRegularlyVarying_qZero_neg_div (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) :
    IsRegularlyVarying (qZero μ ν η) (-(α / γ)) := by
  rw [← neg_div]; exact h.isRegularlyVarying_qZero

private def qZeroMeas (μ : ℝ) (ν η : PMF ℕ) (t : ℝ) : ℝ :=
  if 0 ≤ t then qZero μ ν η t else 0

private lemma measurable_qZeroMeas (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) :
    Measurable (qZeroMeas μ ν η) :=
  h.measurable_q_Ici ⟨le_rfl, zero_le_one⟩

private lemma qZeroMeas_eq_of_nonneg (t : ℝ) (ht : 0 ≤ t) :
    qZeroMeas μ ν η t = qZero μ ν η t :=
  ite_eq_left ht

private lemma locallyIntegrableOn_qZeroMeas (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) :
    LocallyIntegrableOn (qZeroMeas μ ν η) (Ici 0) volume :=
  h.locallyIntegrableOn_qZero.congr
    (ae_restrict_of_forall_mem measurableSet_Ici fun t ht ↦ (qZeroMeas_eq_of_nonneg t ht).symm)

private lemma qZeroMeas_nonneg (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) :
    ∀ t ≥ 0, 0 ≤ qZeroMeas μ ν η t := fun t ht ↦ by
  rw [qZeroMeas_eq_of_nonneg t ht]
  exact h.q_nonneg t ⟨le_rfl, zero_le_one⟩

private lemma isRegularlyVarying_qZeroMeas (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) :
    IsRegularlyVarying (qZeroMeas μ ν η) (-(α / γ)) :=
  (isRegularlyVarying_qZero_neg_div h).congr
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (qZeroMeas_eq_of_nonneg t ht).symm)

private lemma cumQ_eq_integral_qZeroMeas (t : ℝ) (ht : 0 ≤ t) :
    cumQ μ ν η t = ∫ u in (0 : ℝ)..t, qZeroMeas μ ν η u := by
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun u hu ↦ ?_)
  rw [uIoc_of_le ht] at hu
  exact (qZeroMeas_eq_of_nonneg u hu.1.le).symm

private lemma integrableOn_qZero_iff_qZeroMeas :
    IntegrableOn (qZero μ ν η) (Ioi 0) volume ↔
      IntegrableOn (qZeroMeas μ ν η) (Ioi 0) volume :=
  integrableOn_congr_fun (fun u hu ↦ (qZeroMeas_eq_of_nonneg u hu.le).symm) measurableSet_Ioi

private lemma qTotal_eq_integral_qZeroMeas :
    qTotal μ ν η = ∫ u in Ioi (0 : ℝ), qZeroMeas μ ν η u :=
  setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ (qZeroMeas_eq_of_nonneg u hu.le).symm

private def slowPart (f : ℝ → ℝ) (ρ : ℝ) (t : ℝ) : ℝ :=
  if 0 < t then t ^ ρ * f t else 0

private lemma measurable_slowPart {f : ℝ → ℝ} (hf : Measurable f) (ρ : ℝ) :
    Measurable (slowPart f ρ) :=
  Measurable.ite measurableSet_Ioi ((measurable_id.pow_const ρ).mul hf) measurable_const

private lemma isSlowlyVarying_slowPart {f : ℝ → ℝ} {ρ : ℝ} (hf : IsRegularlyVarying f (-ρ)) :
    IsSlowlyVarying (slowPart f ρ) := by
  have h0 := isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp hf
  rw [neg_neg] at h0
  refine h0.congr ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
  exact (ite_eq_left ht).symm

private lemma eq_rpow_neg_mul_slowPart {f : ℝ → ℝ} {ρ t : ℝ} (ht : 0 < t) :
    f t = t ^ (-ρ) * slowPart f ρ t := by
  dsimp only [slowPart]
  rw [ite_eq_left ht, ← mul_assoc, ← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero, one_mul]

private lemma isEquivalent_slowPart_of_isEquivalent {f L : ℝ → ℝ} {ρ : ℝ}
    (hL : IsSlowlyVarying L) (heq : f ~[atTop] fun t ↦ t ^ (-ρ) * L t) :
    slowPart f ρ ~[atTop] L := by
  have hpos : ∀ᶠ t in atTop, 0 < t ^ (-ρ) * L t := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hL.1] with t ht hLt
    exact mul_pos (Real.rpow_pos_of_pos ht _) hLt
  have hlim := (isEquivalent_iff_tendsto_one (hpos.mono fun _ ht ↦ ht.ne')).mp heq
  refine isEquivalent_of_tendsto_one ?_
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hL.eventually_ne_zero] with t ht hLt
  dsimp only [slowPart, Pi.div_apply]
  rw [ite_eq_left ht, Real.rpow_neg ht.le]
  field_simp [(Real.rpow_pos_of_pos ht ρ).ne', hLt]

private def qZeroSlow (μ : ℝ) (ν η : PMF ℕ) (α γ : ℝ) : ℝ → ℝ :=
  slowPart (qZeroMeas μ ν η) (α / γ)

private lemma measurable_qZeroSlow (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) :
    Measurable (qZeroSlow μ ν η α γ) :=
  measurable_slowPart (measurable_qZeroMeas h) (α / γ)

private lemma isSlowlyVarying_qZeroSlow (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) :
    IsSlowlyVarying (qZeroSlow μ ν η α γ) :=
  isSlowlyVarying_slowPart (isRegularlyVarying_qZeroMeas h)

private lemma qZeroMeas_eq_rpow_mul_qZeroSlow (t : ℝ) (ht : 0 < t) :
    qZeroMeas μ ν η t = t ^ (-(α / γ)) * qZeroSlow μ ν η α γ t :=
  eq_rpow_neg_mul_slowPart ht

private lemma qZeroSlow_isEquivalent_of_isEquivalent
    {LQ : ℝ → ℝ} (hLQ : IsSlowlyVarying LQ)
    (hq_asymp : qZero μ ν η ~[atTop] fun t ↦ t ^ (-α / γ) * LQ t) :
    qZeroSlow μ ν η α γ ~[atTop] LQ := by
  have hq'_asymp : qZeroMeas μ ν η ~[atTop] fun t ↦ t ^ (-(α / γ)) * LQ t := by
    refine (EventuallyEq.isEquivalent ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
      qZeroMeas_eq_of_nonneg t ht)).trans ?_
    simpa only [neg_div] using hq_asymp
  exact isEquivalent_slowPart_of_isEquivalent hLQ hq'_asymp

private def rSlow (r : ℝ → ℝ) (θ : ℝ) : ℝ → ℝ :=
  slowPart r θ

private lemma measurable_rSlow (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) :
    Measurable (rSlow r θ) :=
  measurable_slowPart h.hr_meas θ

private lemma isSlowlyVarying_rSlow (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) :
    IsSlowlyVarying (rSlow r θ) :=
  isSlowlyVarying_slowPart h.isRegularlyVarying_r

private lemma r_eq_rpow_mul_rSlow {t : ℝ} (ht : 0 < t) :
    r t = t ^ (-θ) * rSlow r θ t :=
  eq_rpow_neg_mul_slowPart ht

private lemma rSlow_isEquivalent_LR (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) :
    rSlow r θ ~[atTop] LR :=
  isEquivalent_slowPart_of_isEquivalent h.hLR
    (EventuallyEq.isEquivalent ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ h.hr_eq t ht))

private def monotoneIntegralNonneg (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  if 0 ≤ t then ∫ u in (0 : ℝ)..t, f u else 0

private lemma measurable_monotoneIntegralNonneg {f : ℝ → ℝ}
    (hloc : LocallyIntegrableOn f (Ici 0) volume) (hf_nn : ∀ t ≥ 0, 0 ≤ f t) :
    Measurable (monotoneIntegralNonneg f) := by
  have hmono : Monotone (monotoneIntegralNonneg f) := by
    intro a b hab
    dsimp only [monotoneIntegralNonneg]
    split_ifs with ha hb hb
    · have h0a : IntervalIntegrable f volume 0 a :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ha).mpr
          ((hloc.mono_set Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc)
      have hab_int : IntervalIntegrable f volume a b :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
          ((hloc.mono_set (Icc_subset_Ici_self.trans
            (Ici_subset_Ici.mpr ha))).integrableOn_isCompact isCompact_Icc)
      have hadd := intervalIntegral.integral_add_adjacent_intervals h0a hab_int
      have hnn := intervalIntegral.integral_nonneg (μ := volume) hab fun u hu ↦
        hf_nn u (ha.trans hu.1)
      linarith
    · exact absurd (ha.trans hab) hb
    · exact intervalIntegral.integral_nonneg hb fun u hu ↦ hf_nn u hu.1
    · exact le_rfl
  exact hmono.measurable

private lemma eventually_pos_cumQ (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) :
    ∀ᶠ t in atTop, 0 < cumQ μ ν η t := by
  have hq'_pos := eventually_pos_integral_of_rpow_mul (isSlowlyVarying_qZeroSlow h)
    (locallyIntegrableOn_qZeroMeas h) (qZeroMeas_nonneg h) qZeroMeas_eq_rpow_mul_qZeroSlow
  filter_upwards [eventually_ge_atTop (0 : ℝ), hq'_pos] with t ht hqt
  rwa [cumQ_eq_integral_qZeroMeas t ht]

private lemma isSlowlyVarying_cumIntensity_nonneg
    (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) (hθ : 1 ≤ θ) :
    IsSlowlyVarying (monotoneIntegralNonneg r) :=
  (isSlowlyVarying_integral_of_ge_one hθ h.hLR h.hr_meas h.hr_loc h.hr_nn h.hr_eq).congr
    ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦ (ite_eq_left ht).symm)

private lemma isSlowlyVarying_cumQ_nonneg
    (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) (hαγ : 1 ≤ α / γ) :
    IsSlowlyVarying (monotoneIntegralNonneg (qZeroMeas μ ν η)) :=
  (isSlowlyVarying_integral_of_ge_one hαγ (isSlowlyVarying_qZeroSlow h)
    (measurable_qZeroMeas h) (locallyIntegrableOn_qZeroMeas h) (qZeroMeas_nonneg h)
    qZeroMeas_eq_rpow_mul_qZeroSlow).congr
    ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦ (ite_eq_left ht).symm)

private lemma tendsto_cumIntensity_mul_qZero_zero
    (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) (hθ : 1 ≤ θ) :
    Tendsto (fun t ↦ cumIntensity r t * qZero μ ν η t) atTop (𝓝 0) := by
  have h_sv := (isSlowlyVarying_cumIntensity_nonneg h hθ).mul (isSlowlyVarying_qZeroSlow h)
  have h_meas := (measurable_monotoneIntegralNonneg h.hr_loc h.hr_nn).mul (measurable_qZeroSlow h)
  refine (h_sv.tendsto_rpow_neg_mul_nhds_zero h_meas (div_pos h.hα.1 h.hγ.1)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  dsimp only [monotoneIntegralNonneg]
  rw [ite_eq_left ht.le, ← qZeroMeas_eq_of_nonneg t ht.le,
    qZeroMeas_eq_rpow_mul_qZeroSlow t ht]
  change t ^ (-(α / γ)) * (cumIntensity r t * qZeroSlow μ ν η α γ t) =
    cumIntensity r t * (t ^ (-(α / γ)) * qZeroSlow μ ν η α γ t)
  ring

private lemma tendsto_cumQ_mul_r_zero
    (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR) (hαγ : 1 ≤ α / γ) :
    Tendsto (fun t ↦ cumQ μ ν η t * r t) atTop (𝓝 0) := by
  have h_sv := (isSlowlyVarying_cumQ_nonneg h hαγ).mul (isSlowlyVarying_rSlow h)
  have h_meas := (measurable_monotoneIntegralNonneg
    (locallyIntegrableOn_qZeroMeas h) (qZeroMeas_nonneg h)).mul (measurable_rSlow h)
  refine (h_sv.tendsto_rpow_neg_mul_nhds_zero h_meas h.hθ).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  dsimp only [monotoneIntegralNonneg]
  rw [ite_eq_left ht.le, ← cumQ_eq_integral_qZeroMeas t ht.le,
    r_eq_rpow_mul_rSlow (r := r) (θ := θ) ht]
  ring

private lemma eventually_pos_of_isEquivalent {f g : ℝ → ℝ}
    (hfg : f ~[atTop] g) (hg : ∀ᶠ t in atTop, 0 < g t) :
    ∀ᶠ t in atTop, 0 < f t := by
  have hlim := (isEquivalent_iff_tendsto_one (hg.mono fun _ ht ↦ ht.ne')).mp hfg
  filter_upwards [hg, hlim.eventually (lt_mem_nhds zero_lt_one)] with t hgt hdiv
  exact (div_pos_iff_of_pos_right hgt).mp hdiv

private lemma tendsto_zero_of_isEquivalent_of_tendsto_zero {f g : ℝ → ℝ}
    (hfg : f ~[atTop] g) (hg_ne : ∀ᶠ t in atTop, g t ≠ 0)
    (hg0 : Tendsto g atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  have hlim := (isEquivalent_iff_tendsto_one hg_ne).mp hfg
  have hprod := hlim.mul hg0
  rw [one_mul] at hprod
  refine hprod.congr' (hg_ne.mono fun t ht ↦ ?_)
  dsimp only [Pi.div_apply]
  exact div_mul_cancel₀ _ ht

private lemma isEquivalent_add_of_isEquivalent_of_tendsto_zero {f g h : ℝ → ℝ}
    (hfg : f ~[atTop] g) (hg_pos : ∀ᶠ t in atTop, 0 < g t)
    (hh : Tendsto (fun t ↦ h t / g t) atTop (𝓝 0)) :
    (fun t ↦ f t + h t) ~[atTop] g := by
  have hlim1 := (isEquivalent_iff_tendsto_one (hg_pos.mono fun _ ht ↦ ht.ne')).mp hfg
  have hsum := hlim1.add hh
  rw [add_zero] at hsum
  refine isEquivalent_of_tendsto_one ?_
  refine hsum.congr' (hg_pos.mono fun t ht ↦ ?_)
  dsimp only [Pi.div_apply]
  rw [add_div]

private lemma isEquivalent_add_of_pos {f₁ g₁ f₂ g₂ : ℝ → ℝ}
    (h₁ : f₁ ~[atTop] g₁) (h₂ : f₂ ~[atTop] g₂)
    (hg₁ : ∀ᶠ t in atTop, 0 < g₁ t) (hg₂ : ∀ᶠ t in atTop, 0 < g₂ t) :
    (fun t ↦ f₁ t + f₂ t) ~[atTop] (fun t ↦ g₁ t + g₂ t) := by
  have hlim₁ := (isEquivalent_iff_tendsto_one (hg₁.mono fun _ ht ↦ ht.ne')).mp h₁
  have hlim₂ := (isEquivalent_iff_tendsto_one (hg₂.mono fun _ ht ↦ ht.ne')).mp h₂
  rw [Metric.tendsto_atTop] at hlim₁ hlim₂
  refine isEquivalent_of_tendsto_one ?_
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T₁, hT₁⟩ := hlim₁ ε hε
  obtain ⟨T₂, hT₂⟩ := hlim₂ ε hε
  obtain ⟨T₃, hT₃⟩ := eventually_atTop.mp (hg₁.and hg₂)
  refine ⟨max T₁ (max T₂ T₃), fun t ht ↦ ?_⟩
  obtain ⟨hg₁t, hg₂t⟩ := hT₃ t ((le_max_right _ _).trans ((le_max_right _ _).trans ht))
  have hd₁ := hT₁ t ((le_max_left _ _).trans ht)
  have hd₂ := hT₂ t ((le_max_left _ _).trans ((le_max_right _ _).trans ht))
  dsimp only [Pi.div_apply] at hd₁ hd₂ ⊢
  rw [Real.dist_eq, abs_lt] at hd₁ hd₂ ⊢
  have hf₁_eq : f₁ t = (f₁ t / g₁ t) * g₁ t := (div_mul_cancel₀ _ hg₁t.ne').symm
  have hf₂_eq : f₂ t = (f₂ t / g₂ t) * g₂ t := (div_mul_cancel₀ _ hg₂t.ne').symm
  have hsum_pos : 0 < g₁ t + g₂ t := add_pos hg₁t hg₂t
  rw [sub_lt_iff_lt_add, lt_sub_iff_add_lt, div_lt_iff₀ hsum_pos, lt_div_iff₀ hsum_pos]
  constructor
  · nlinarith
  · nlinarith

/-! ### 2. Exponential-to-Integral Asymptotic Bridge -/

/-- When $I(t) = \int_0^t r(t - u) q(u)\,\mathrm{d}u > 0$ eventually and $I(t) \to 0$ as
$t \to \infty$, the non-extinction probability $P_t = 1 - \exp(-I(t))$ satisfies
$P_t \sim I(t)$ (Section 4, eq. `(10)`). -/
theorem isEquivalent_prob_pos_of_tendsto_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure ImmigrationMark} (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (immigrationIntensity μ ν η r))
    (hI_zero : Tendsto (fun t ↦ ∫ u in (0 : ℝ)..t, r (t - u) * qZero μ ν η u) atTop (𝓝 0))
    (hI_pos : ∀ᶠ t in atTop, 0 < ∫ u in (0 : ℝ)..t, r (t - u) * qZero μ ν η u) :
    (fun t ↦ P.real {ω | 0 < immigrationBranchingCount t (N ω)}) ~[atTop]
      fun t ↦ ∫ u in (0 : ℝ)..t, r (t - u) * qZero μ ν η u := by
  have hd : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-x)) 1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).neg.exp).const_sub 1
  have h_slope : Tendsto (fun x : ℝ ↦ (1 - Real.exp (-x)) / x) (𝓝[≠] 0) (𝓝 1) := by
    refine hd.tendsto_slope_zero.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x _
    simp [div_eq_mul_inv, mul_comm]
  have hI_within : Tendsto (fun t ↦ ∫ u in (0 : ℝ)..t, r (t - u) * qZero μ ν η u)
      atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hI_zero
      (hI_pos.mono fun _ ht ↦ ht.ne')
  refine isEquivalent_of_tendsto_one ?_
  refine (h_slope.comp hI_within).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  dsimp only [Function.comp_apply, Pi.div_apply]
  rw [h.prob_pos_eq hN ht, immigrationPGF_def, branchingImmigrationI_def]
  rfl

/-! ### 3. Theorem 4.1 and Comment 4.1 ($\theta \ge 1$ and $\alpha / \gamma \ge 1$) -/

/-- **Theorem 4.1** (Section 4, eq. `(11)`): When $\theta \ge 1$ and $\alpha / \gamma \ge 1$,
$$\mathbf{P}\{Y(t) > 0\} \sim R(t) q(t) + Q(t) r(t), \qquad t \to \infty.$$ -/
theorem theorem_4_1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure ImmigrationMark} (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (immigrationIntensity μ ν η r))
    (hθ : 1 ≤ θ) (hαγ : 1 ≤ α / γ) :
    (fun t ↦ P.real {ω | 0 < immigrationBranchingCount t (N ω)}) ~[atTop]
      fun t ↦ cumIntensity r t * qZero μ ν η t + cumQ μ ν η t * r t := by
  have h_conv := convolution_isEquivalent_of_ge_one_ge_one_of_antitone hθ hαγ
    h.hr_meas h.hr_loc h.hr_nn h.isRegularlyVarying_r
    h.antitoneOn_qZero (fun u _ ↦ h.q_nonneg u ⟨le_rfl, zero_le_one⟩)
    (isRegularlyVarying_qZero_neg_div h)
  have hRHS_pos : ∀ᶠ t in atTop, 0 < cumIntensity r t * qZero μ ν η t + cumQ μ ν η t * r t := by
    filter_upwards [eventually_pos_integral_of_rpow_mul h.hLR h.hr_loc h.hr_nn h.hr_eq,
      h.isRegularlyVarying_qZero.eventually_pos,
      eventually_pos_cumQ h, h.isRegularlyVarying_r.eventually_pos] with t hRt hqt hQt hrt
    exact add_pos (mul_pos hRt hqt) (mul_pos hQt hrt)
  have hRHS_zero : Tendsto (fun t ↦ cumIntensity r t * qZero μ ν η t + cumQ μ ν η t * r t)
      atTop (𝓝 (0 + 0)) :=
    (tendsto_cumIntensity_mul_qZero_zero h hθ).add (tendsto_cumQ_mul_r_zero h hαγ)
  rw [add_zero] at hRHS_zero
  have hI_pos := eventually_pos_of_isEquivalent h_conv hRHS_pos
  have hI_zero := tendsto_zero_of_isEquivalent_of_tendsto_zero h_conv
    (hRHS_pos.mono fun _ ht ↦ ht.ne') hRHS_zero
  exact (h.isEquivalent_prob_pos_of_tendsto_zero hN hI_zero hI_pos).trans h_conv

/-- **Comment 4.1** (Section 4, case $\theta > \alpha / \gamma \ge 1$):
$R = \int_{(0, \infty)} r(u)\,\mathrm{d}u < \infty$ and
$P_t \sim R L_Q(t) t^{-\alpha / \gamma}$ as $t \to \infty$. -/
theorem comment_4_1_gt_right {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure ImmigrationMark} (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (immigrationIntensity μ ν η r))
    (hθ : α / γ < θ) (hαγ : 1 ≤ α / γ)
    {LQ : ℝ → ℝ} (hLQ : IsSlowlyVarying LQ)
    (hq_asymp : qZero μ ν η ~[atTop] fun t ↦ t ^ (-α / γ) * LQ t) :
    IntegrableOn r (Ioi 0) volume ∧
      Tendsto (cumIntensity r) atTop (𝓝 (∫ u in Ioi (0 : ℝ), r u)) ∧
      (fun t ↦ P.real {ω | 0 < immigrationBranchingCount t (N ω)}) ~[atTop]
        fun t ↦ (∫ u in Ioi (0 : ℝ), r u) * LQ t * t ^ (-α / γ) := by
  have hθ1 : 1 < θ := hαγ.trans_lt hθ
  have hr_int := integrableOn_Ioi_of_gt_one hθ1 h.hLR h.hr_meas h.hr_loc h.hr_eq
  have hR_lim := tendsto_integral_atTop_of_gt_one hθ1 h.hLR h.hr_meas h.hr_loc h.hr_eq
  refine ⟨hr_int, hR_lim, ?_⟩
  let R_tot : ℝ := ∫ u in Ioi (0 : ℝ), r u
  have hR_pos : 0 < R_tot := by
    obtain ⟨t₀, ht₀_nn, ht₀_pos⟩ :=
      ((eventually_ge_atTop (0 : ℝ)).and
        (eventually_pos_integral_of_rpow_mul h.hLR h.hr_loc h.hr_nn h.hr_eq)).exists
    refine lt_of_lt_of_le ht₀_pos (ge_of_tendsto hR_lim ?_)
    filter_upwards [eventually_ge_atTop t₀] with t ht
    have h0t₀ : IntervalIntegrable r volume 0 t₀ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht₀_nn).mpr
        ((h.hr_loc.mono_set Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc)
    have ht₀t : IntervalIntegrable r volume t₀ t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr
        ((h.hr_loc.mono_set (Icc_subset_Ici_self.trans
          (Ici_subset_Ici.mpr ht₀_nn))).integrableOn_isCompact isCompact_Icc)
    have hadd := intervalIntegral.integral_add_adjacent_intervals h0t₀ ht₀t
    have hnn := intervalIntegral.integral_nonneg (μ := volume) ht fun u hu ↦
      h.hr_nn u (ht₀_nn.trans hu.1)
    change ∫ u in (0 : ℝ)..t₀, r u ≤ ∫ u in (0 : ℝ)..t, r u
    linarith
  have hR_eq : cumIntensity r ~[atTop] fun _ ↦ R_tot :=
    (isEquivalent_const_iff_tendsto hR_pos.ne').mpr hR_lim
  have hRq_asymp : (fun t ↦ cumIntensity r t * qZero μ ν η t) ~[atTop]
      fun t ↦ R_tot * LQ t * t ^ (-α / γ) := by
    refine (hR_eq.mul hq_asymp).trans (EventuallyEq.isEquivalent (Eventually.of_forall fun t ↦ ?_))
    dsimp only [Pi.mul_apply]; ring
  have h_sv_ratio : IsSlowlyVarying
      (fun t ↦ monotoneIntegralNonneg (qZeroMeas μ ν η) t * rSlow r θ t / qZeroSlow μ ν η α γ t) :=
    ((isSlowlyVarying_cumQ_nonneg h hαγ).mul (isSlowlyVarying_rSlow h)).div
      (isSlowlyVarying_qZeroSlow h)
  have h_meas_ratio : Measurable
      (fun t ↦ monotoneIntegralNonneg (qZeroMeas μ ν η) t * rSlow r θ t / qZeroSlow μ ν η α γ t) :=
    ((measurable_monotoneIntegralNonneg
      (locallyIntegrableOn_qZeroMeas h) (qZeroMeas_nonneg h)).mul (measurable_rSlow h)).div
      (measurable_qZeroSlow h)
  have h_decay := (h_sv_ratio.tendsto_rpow_neg_mul_nhds_zero h_meas_ratio
    (sub_pos.mpr hθ)).const_mul R_tot⁻¹
  rw [mul_zero] at h_decay
  have hLQ_ratio : Tendsto (fun t ↦ qZeroSlow μ ν η α γ t / LQ t) atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one hLQ.eventually_ne_zero).mp
      (qZeroSlow_isEquivalent_of_isEquivalent hLQ hq_asymp)
  have h_div_zero : Tendsto
      (fun t ↦ (cumQ μ ν η t * r t) / (R_tot * LQ t * t ^ (-α / γ))) atTop (𝓝 0) := by
    have hprod := h_decay.mul hLQ_ratio
    rw [zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hLQ.eventually_ne_zero,
      (isSlowlyVarying_qZeroSlow h).eventually_ne_zero] with t ht hLQt hLQ₀t
    have h_cumQ : monotoneIntegralNonneg (qZeroMeas μ ν η) t = cumQ μ ν η t := by
      rw [monotoneIntegralNonneg, ite_eq_left ht.le, cumQ_eq_integral_qZeroMeas t ht.le]
    have h_rpow_split : t ^ (-θ) = t ^ (-(θ - α / γ)) * t ^ (-α / γ) := by
      rw [← Real.rpow_add ht]; congr 1; ring
    rw [h_cumQ, r_eq_rpow_mul_rSlow (r := r) (θ := θ) ht, h_rpow_split]
    field_simp [hR_pos.ne', hLQt, hLQ₀t, (Real.rpow_pos_of_pos ht (-α / γ)).ne']
  have hRHS_pos : ∀ᶠ t in atTop, 0 < R_tot * LQ t * t ^ (-α / γ) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hLQ.1] with t ht hLQt
    exact mul_pos (mul_pos hR_pos hLQt) (Real.rpow_pos_of_pos ht _)
  exact (h.theorem_4_1 hN hθ1.le hαγ).trans
    (isEquivalent_add_of_isEquivalent_of_tendsto_zero hRq_asymp hRHS_pos h_div_zero)

/-- **Comment 4.1** (Section 4, case $\alpha / \gamma > \theta \ge 1$):
$Q = \int_{(0, \infty)} q(u)\,\mathrm{d}u < \infty$ and
$P_t \sim Q L_R(t) t^{-\theta}$ as $t \to \infty$. -/
theorem comment_4_1_gt_left {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure ImmigrationMark} (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (immigrationIntensity μ ν η r))
    (hθ : 1 ≤ θ) (hαγ : θ < α / γ) :
    IntegrableOn (qZero μ ν η) (Ioi 0) volume ∧
      Tendsto (cumQ μ ν η) atTop (𝓝 (qTotal μ ν η)) ∧
      (fun t ↦ P.real {ω | 0 < immigrationBranchingCount t (N ω)}) ~[atTop]
        fun t ↦ qTotal μ ν η * LR t * t ^ (-θ) := by
  have hαγ1 : 1 < α / γ := hθ.trans_lt hαγ
  have hq'_int := integrableOn_Ioi_of_gt_one hαγ1 (isSlowlyVarying_qZeroSlow h)
    (measurable_qZeroMeas h) (locallyIntegrableOn_qZeroMeas h) qZeroMeas_eq_rpow_mul_qZeroSlow
  have hQ'_lim := tendsto_integral_atTop_of_gt_one hαγ1 (isSlowlyVarying_qZeroSlow h)
    (measurable_qZeroMeas h) (locallyIntegrableOn_qZeroMeas h) qZeroMeas_eq_rpow_mul_qZeroSlow
  have hQ_lim : Tendsto (cumQ μ ν η) atTop (𝓝 (qTotal μ ν η)) := by
    rw [qTotal_eq_integral_qZeroMeas]
    refine hQ'_lim.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
    exact (cumQ_eq_integral_qZeroMeas t ht).symm
  refine ⟨integrableOn_qZero_iff_qZeroMeas.mpr hq'_int, hQ_lim, ?_⟩
  have hQ_pos : 0 < qTotal μ ν η := by
    obtain ⟨t₀, ht₀_nn, ht₀_pos⟩ :=
      ((eventually_ge_atTop (0 : ℝ)).and
        (eventually_pos_integral_of_rpow_mul (isSlowlyVarying_qZeroSlow h)
          (locallyIntegrableOn_qZeroMeas h) (qZeroMeas_nonneg h)
          qZeroMeas_eq_rpow_mul_qZeroSlow)).exists
    rw [qTotal_eq_integral_qZeroMeas]
    refine lt_of_lt_of_le ht₀_pos (ge_of_tendsto hQ'_lim ?_)
    filter_upwards [eventually_ge_atTop t₀] with t ht
    have hloc := locallyIntegrableOn_qZeroMeas h
    have h0t₀ : IntervalIntegrable (qZeroMeas μ ν η) volume 0 t₀ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht₀_nn).mpr
        ((hloc.mono_set Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc)
    have ht₀t : IntervalIntegrable (qZeroMeas μ ν η) volume t₀ t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr
        ((hloc.mono_set (Icc_subset_Ici_self.trans
          (Ici_subset_Ici.mpr ht₀_nn))).integrableOn_isCompact isCompact_Icc)
    have hadd := intervalIntegral.integral_add_adjacent_intervals h0t₀ ht₀t
    have hnn := intervalIntegral.integral_nonneg (μ := volume) ht fun u hu ↦
      qZeroMeas_nonneg h u (ht₀_nn.trans hu.1)
    linarith
  have hQ_eq : cumQ μ ν η ~[atTop] fun _ ↦ qTotal μ ν η :=
    (isEquivalent_const_iff_tendsto hQ_pos.ne').mpr hQ_lim
  have hr_asymp : r ~[atTop] fun t ↦ t ^ (-θ) * LR t :=
    EventuallyEq.isEquivalent ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ h.hr_eq t ht)
  have hQr_asymp : (fun t ↦ cumQ μ ν η t * r t) ~[atTop]
      fun t ↦ qTotal μ ν η * LR t * t ^ (-θ) := by
    refine (hQ_eq.mul hr_asymp).trans (EventuallyEq.isEquivalent (Eventually.of_forall fun t ↦ ?_))
    dsimp only [Pi.mul_apply]; ring
  have h_sv_ratio : IsSlowlyVarying
      (fun t ↦ monotoneIntegralNonneg r t * qZeroSlow μ ν η α γ t / rSlow r θ t) :=
    ((isSlowlyVarying_cumIntensity_nonneg h hθ).mul (isSlowlyVarying_qZeroSlow h)).div
      (isSlowlyVarying_rSlow h)
  have h_meas_ratio : Measurable
      (fun t ↦ monotoneIntegralNonneg r t * qZeroSlow μ ν η α γ t / rSlow r θ t) :=
    ((measurable_monotoneIntegralNonneg h.hr_loc h.hr_nn).mul (measurable_qZeroSlow h)).div
      (measurable_rSlow h)
  have h_decay := (h_sv_ratio.tendsto_rpow_neg_mul_nhds_zero h_meas_ratio
    (sub_pos.mpr hαγ)).const_mul (qTotal μ ν η)⁻¹
  rw [mul_zero] at h_decay
  have hLR_ratio : Tendsto (fun t ↦ rSlow r θ t / LR t) atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one h.hLR.eventually_ne_zero).mp (rSlow_isEquivalent_LR h)
  have h_div_zero : Tendsto
      (fun t ↦ (cumIntensity r t * qZero μ ν η t) / (qTotal μ ν η * LR t * t ^ (-θ)))
      atTop (𝓝 0) := by
    have hprod := h_decay.mul hLR_ratio
    rw [zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), h.hLR.eventually_ne_zero,
      (isSlowlyVarying_rSlow h).eventually_ne_zero] with t ht hLRt hLR₀t
    have h_cumR : monotoneIntegralNonneg r t = cumIntensity r t := by
      rw [monotoneIntegralNonneg, ite_eq_left ht.le]; rfl
    have hq_t : qZero μ ν η t = t ^ (-α / γ) * qZeroSlow μ ν η α γ t := by
      rw [← qZeroMeas_eq_of_nonneg t ht.le,
        qZeroMeas_eq_rpow_mul_qZeroSlow (α := α) (γ := γ) t ht, neg_div]
    have h_rpow_split : t ^ (-α / γ) = t ^ (-(α / γ - θ)) * t ^ (-θ) := by
      rw [← Real.rpow_add ht]; congr 1; ring
    rw [h_cumR, hq_t, h_rpow_split]
    field_simp [hQ_pos.ne', hLRt, hLR₀t, (Real.rpow_pos_of_pos ht (-θ)).ne']
  have hRHS_pos : ∀ᶠ t in atTop, 0 < qTotal μ ν η * LR t * t ^ (-θ) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), h.hLR.1] with t ht hLRt
    exact mul_pos (mul_pos hQ_pos hLRt) (Real.rpow_pos_of_pos ht _)
  refine (h.theorem_4_1 hN hθ hαγ1.le).trans ?_
  have h_comm : (fun t ↦ cumIntensity r t * qZero μ ν η t + cumQ μ ν η t * r t) =
      fun t ↦ cumQ μ ν η t * r t + cumIntensity r t * qZero μ ν η t :=
    funext fun _ ↦ add_comm _ _
  rw [h_comm]
  exact isEquivalent_add_of_isEquivalent_of_tendsto_zero hQr_asymp hRHS_pos h_div_zero

/-- **Comment 4.1** (Section 4, case $\theta = \alpha / \gamma > 1$):
$P_t \sim [R L_Q(t) + Q L_R(t)] t^{-\theta}$ as $t \to \infty$. -/
theorem comment_4_1_eq_gt_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure ImmigrationMark} (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (immigrationIntensity μ ν η r))
    (hθ : 1 < θ) (heq : θ = α / γ)
    {LQ : ℝ → ℝ} (hLQ : IsSlowlyVarying LQ)
    (hq_asymp : qZero μ ν η ~[atTop] fun t ↦ t ^ (-α / γ) * LQ t) :
    IntegrableOn r (Ioi 0) volume ∧
      IntegrableOn (qZero μ ν η) (Ioi 0) volume ∧
      (fun t ↦ P.real {ω | 0 < immigrationBranchingCount t (N ω)}) ~[atTop]
        fun t ↦ ((∫ u in Ioi (0 : ℝ), r u) * LQ t + qTotal μ ν η * LR t) * t ^ (-θ) := by
  have hαγ1 : 1 < α / γ := heq ▸ hθ
  have hr_int := integrableOn_Ioi_of_gt_one hθ h.hLR h.hr_meas h.hr_loc h.hr_eq
  have hR_lim := tendsto_integral_atTop_of_gt_one hθ h.hLR h.hr_meas h.hr_loc h.hr_eq
  have hq'_int := integrableOn_Ioi_of_gt_one hαγ1 (isSlowlyVarying_qZeroSlow h)
    (measurable_qZeroMeas h) (locallyIntegrableOn_qZeroMeas h) qZeroMeas_eq_rpow_mul_qZeroSlow
  have hQ'_lim := tendsto_integral_atTop_of_gt_one hαγ1 (isSlowlyVarying_qZeroSlow h)
    (measurable_qZeroMeas h) (locallyIntegrableOn_qZeroMeas h) qZeroMeas_eq_rpow_mul_qZeroSlow
  have hQ_lim : Tendsto (cumQ μ ν η) atTop (𝓝 (qTotal μ ν η)) := by
    rw [qTotal_eq_integral_qZeroMeas]
    refine hQ'_lim.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
    exact (cumQ_eq_integral_qZeroMeas t ht).symm
  refine ⟨hr_int, integrableOn_qZero_iff_qZeroMeas.mpr hq'_int, ?_⟩
  let R_tot : ℝ := ∫ u in Ioi (0 : ℝ), r u
  have hR_pos : 0 < R_tot := by
    obtain ⟨t₀, ht₀_nn, ht₀_pos⟩ :=
      ((eventually_ge_atTop (0 : ℝ)).and
        (eventually_pos_integral_of_rpow_mul h.hLR h.hr_loc h.hr_nn h.hr_eq)).exists
    refine lt_of_lt_of_le ht₀_pos (ge_of_tendsto hR_lim ?_)
    filter_upwards [eventually_ge_atTop t₀] with t ht
    have h0t₀ : IntervalIntegrable r volume 0 t₀ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht₀_nn).mpr
        ((h.hr_loc.mono_set Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc)
    have ht₀t : IntervalIntegrable r volume t₀ t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr
        ((h.hr_loc.mono_set (Icc_subset_Ici_self.trans
          (Ici_subset_Ici.mpr ht₀_nn))).integrableOn_isCompact isCompact_Icc)
    have hadd := intervalIntegral.integral_add_adjacent_intervals h0t₀ ht₀t
    have hnn := intervalIntegral.integral_nonneg (μ := volume) ht fun u hu ↦
      h.hr_nn u (ht₀_nn.trans hu.1)
    change ∫ u in (0 : ℝ)..t₀, r u ≤ ∫ u in (0 : ℝ)..t, r u
    linarith
  have hQ_pos : 0 < qTotal μ ν η := by
    obtain ⟨t₀, ht₀_nn, ht₀_pos⟩ :=
      ((eventually_ge_atTop (0 : ℝ)).and
        (eventually_pos_integral_of_rpow_mul (isSlowlyVarying_qZeroSlow h)
          (locallyIntegrableOn_qZeroMeas h) (qZeroMeas_nonneg h)
          qZeroMeas_eq_rpow_mul_qZeroSlow)).exists
    rw [qTotal_eq_integral_qZeroMeas]
    refine lt_of_lt_of_le ht₀_pos (ge_of_tendsto hQ'_lim ?_)
    filter_upwards [eventually_ge_atTop t₀] with t ht
    have hloc := locallyIntegrableOn_qZeroMeas h
    have h0t₀ : IntervalIntegrable (qZeroMeas μ ν η) volume 0 t₀ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht₀_nn).mpr
        ((hloc.mono_set Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc)
    have ht₀t : IntervalIntegrable (qZeroMeas μ ν η) volume t₀ t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr
        ((hloc.mono_set (Icc_subset_Ici_self.trans
          (Ici_subset_Ici.mpr ht₀_nn))).integrableOn_isCompact isCompact_Icc)
    have hadd := intervalIntegral.integral_add_adjacent_intervals h0t₀ ht₀t
    have hnn := intervalIntegral.integral_nonneg (μ := volume) ht fun u hu ↦
      qZeroMeas_nonneg h u (ht₀_nn.trans hu.1)
    linarith
  have hR_eq : cumIntensity r ~[atTop] fun _ ↦ R_tot :=
    (isEquivalent_const_iff_tendsto hR_pos.ne').mpr hR_lim
  have hQ_eq : cumQ μ ν η ~[atTop] fun _ ↦ qTotal μ ν η :=
    (isEquivalent_const_iff_tendsto hQ_pos.ne').mpr hQ_lim
  have hr_asymp : r ~[atTop] fun t ↦ t ^ (-θ) * LR t :=
    EventuallyEq.isEquivalent ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ h.hr_eq t ht)
  have h₁ : (fun t ↦ cumIntensity r t * qZero μ ν η t) ~[atTop]
      fun t ↦ R_tot * LQ t * t ^ (-θ) := by
    refine (hR_eq.mul hq_asymp).trans (EventuallyEq.isEquivalent (Eventually.of_forall fun t ↦ ?_))
    dsimp only [Pi.mul_apply]; rw [neg_div, ← heq]; ring
  have h₂ : (fun t ↦ cumQ μ ν η t * r t) ~[atTop]
      fun t ↦ qTotal μ ν η * LR t * t ^ (-θ) := by
    refine (hQ_eq.mul hr_asymp).trans (EventuallyEq.isEquivalent (Eventually.of_forall fun t ↦ ?_))
    dsimp only [Pi.mul_apply]; ring
  have hg₁ : ∀ᶠ t in atTop, 0 < R_tot * LQ t * t ^ (-θ) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hLQ.1] with t ht hLQt
    exact mul_pos (mul_pos hR_pos hLQt) (Real.rpow_pos_of_pos ht _)
  have hg₂ : ∀ᶠ t in atTop, 0 < qTotal μ ν η * LR t * t ^ (-θ) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), h.hLR.1] with t ht hLRt
    exact mul_pos (mul_pos hQ_pos hLRt) (Real.rpow_pos_of_pos ht _)
  refine (h.theorem_4_1 hN hθ.le hαγ1.le).trans
    ((isEquivalent_add_of_pos h₁ h₂ hg₁ hg₂).trans
      (EventuallyEq.isEquivalent (Eventually.of_forall fun t ↦ ?_)))
  dsimp only [R_tot]; ring

/-- **Comment 4.1** (Section 4, case $\theta = \alpha / \gamma = 1$):
$R(t)$ and $Q(t)$ are slowly varying and
$P_t \sim [R(t) L_Q(t) + Q(t) L_R(t)] t^{-1}$ as $t \to \infty$. -/
theorem comment_4_1_eq_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure ImmigrationMark} (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (immigrationIntensity μ ν η r))
    (hθ : θ = 1) (hαγ : α / γ = 1)
    {LQ : ℝ → ℝ} (hLQ : IsSlowlyVarying LQ)
    (hq_asymp : qZero μ ν η ~[atTop] fun t ↦ t ^ (-α / γ) * LQ t) :
    IsSlowlyVarying (cumIntensity r) ∧
      IsSlowlyVarying (cumQ μ ν η) ∧
      (fun t ↦ P.real {ω | 0 < immigrationBranchingCount t (N ω)}) ~[atTop]
        fun t ↦ (cumIntensity r t * LQ t + cumQ μ ν η t * LR t) * t ^ (-1 : ℝ) := by
  have hR_sv : IsSlowlyVarying (cumIntensity r) :=
    isSlowlyVarying_integral_of_ge_one (by linarith) h.hLR h.hr_meas h.hr_loc h.hr_nn h.hr_eq
  have hQ_sv : IsSlowlyVarying (cumQ μ ν η) :=
    (isSlowlyVarying_integral_of_ge_one (by linarith) (isSlowlyVarying_qZeroSlow h)
      (measurable_qZeroMeas h) (locallyIntegrableOn_qZeroMeas h) (qZeroMeas_nonneg h)
      qZeroMeas_eq_rpow_mul_qZeroSlow).congr
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (cumQ_eq_integral_qZeroMeas t ht).symm)
  refine ⟨hR_sv, hQ_sv, ?_⟩
  have hr_asymp : r ~[atTop] fun t ↦ t ^ (-1 : ℝ) * LR t :=
    EventuallyEq.isEquivalent ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ by
      rw [h.hr_eq t ht, hθ])
  have h₁ : (fun t ↦ cumIntensity r t * qZero μ ν η t) ~[atTop]
      fun t ↦ cumIntensity r t * LQ t * t ^ (-1 : ℝ) := by
    refine (IsEquivalent.refl.mul hq_asymp).trans
      (EventuallyEq.isEquivalent (Eventually.of_forall fun t ↦ ?_))
    dsimp only [Pi.mul_apply]; rw [neg_div, hαγ]; ring
  have h₂ : (fun t ↦ cumQ μ ν η t * r t) ~[atTop]
      fun t ↦ cumQ μ ν η t * LR t * t ^ (-1 : ℝ) := by
    refine (IsEquivalent.refl.mul hr_asymp).trans
      (EventuallyEq.isEquivalent (Eventually.of_forall fun t ↦ ?_))
    dsimp only [Pi.mul_apply]; ring
  have hg₁ : ∀ᶠ t in atTop, 0 < cumIntensity r t * LQ t * t ^ (-1 : ℝ) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hR_sv.1, hLQ.1] with t ht hRt hLQt
    exact mul_pos (mul_pos hRt hLQt) (Real.rpow_pos_of_pos ht _)
  have hg₂ : ∀ᶠ t in atTop, 0 < cumQ μ ν η t * LR t * t ^ (-1 : ℝ) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hQ_sv.1, h.hLR.1] with t ht hQt hLRt
    exact mul_pos (mul_pos hQt hLRt) (Real.rpow_pos_of_pos ht _)
  refine (h.theorem_4_1 hN (by linarith) (by linarith)).trans
    ((isEquivalent_add_of_pos h₁ h₂ hg₁ hg₂).trans
      (EventuallyEq.isEquivalent (Eventually.of_forall fun t ↦ ?_)))
  ring

/-! ### 4. Theorem 4.2 and Comment 4.2 (Mixed Regimes) -/

/-- **Theorem 4.2-(i)**: When $\theta \ge 1$ and $0 < \alpha / \gamma < 1$,
$$\mathbf{P}\{Y(t) > 0\} \sim R(t) \cdot q(t), \qquad t \to \infty.$$ -/
theorem theorem_4_2_i {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure ImmigrationMark} (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (immigrationIntensity μ ν η r))
    (hθ : 1 ≤ θ) (hαγ : α / γ < 1) :
    (fun t ↦ P.real {ω | 0 < immigrationBranchingCount t (N ω)}) ~[atTop]
      fun t ↦ cumIntensity r t * qZero μ ν η t := by
  have h_conv := convolution_isEquivalent_of_ge_one_lt_one_of_antitone hθ
    (div_pos h.hα.1 h.hγ.1) hαγ
    h.hr_meas h.hr_loc h.hr_nn h.isRegularlyVarying_r
    h.antitoneOn_qZero (fun u _ ↦ h.q_nonneg u ⟨le_rfl, zero_le_one⟩)
    (isRegularlyVarying_qZero_neg_div h)
  have hRHS_pos : ∀ᶠ t in atTop, 0 < cumIntensity r t * qZero μ ν η t := by
    filter_upwards [eventually_pos_integral_of_rpow_mul h.hLR h.hr_loc h.hr_nn h.hr_eq,
      h.isRegularlyVarying_qZero.eventually_pos] with t hRt hqt
    exact mul_pos hRt hqt
  have hRHS_zero := tendsto_cumIntensity_mul_qZero_zero h hθ
  have hI_pos := eventually_pos_of_isEquivalent h_conv hRHS_pos
  have hI_zero := tendsto_zero_of_isEquivalent_of_tendsto_zero h_conv
    (hRHS_pos.mono fun _ ht ↦ ht.ne') hRHS_zero
  exact (h.isEquivalent_prob_pos_of_tendsto_zero hN hI_zero hI_pos).trans h_conv

/-- **Theorem 4.2-(ii)**: When $0 < \theta < 1$ and $\alpha / \gamma \ge 1$,
$$\mathbf{P}\{Y(t) > 0\} \sim r(t) \cdot Q(t), \qquad t \to \infty.$$ -/
theorem theorem_4_2_ii {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure ImmigrationMark} (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (immigrationIntensity μ ν η r))
    (hθ : θ < 1) (hαγ : 1 ≤ α / γ) :
    (fun t ↦ P.real {ω | 0 < immigrationBranchingCount t (N ω)}) ~[atTop]
      fun t ↦ r t * cumQ μ ν η t := by
  have h_conv := convolution_isEquivalent_of_lt_one_ge_one_of_antitone h.hθ hθ hαγ
    h.hr_meas h.hr_loc h.hr_nn h.isRegularlyVarying_r
    h.antitoneOn_qZero (fun u _ ↦ h.q_nonneg u ⟨le_rfl, zero_le_one⟩)
    (isRegularlyVarying_qZero_neg_div h)
  have hRHS_pos : ∀ᶠ t in atTop, 0 < r t * cumQ μ ν η t := by
    filter_upwards [h.isRegularlyVarying_r.eventually_pos, eventually_pos_cumQ h] with t hrt hQt
    exact mul_pos hrt hQt
  have hRHS_zero : Tendsto (fun t ↦ r t * cumQ μ ν η t) atTop (𝓝 0) :=
    (tendsto_cumQ_mul_r_zero h hαγ).congr fun t ↦ mul_comm _ _
  have hI_pos := eventually_pos_of_isEquivalent h_conv hRHS_pos
  have hI_zero := tendsto_zero_of_isEquivalent_of_tendsto_zero h_conv
    (hRHS_pos.mono fun _ ht ↦ ht.ne') hRHS_zero
  exact (h.isEquivalent_prob_pos_of_tendsto_zero hN hI_zero hI_pos).trans h_conv

/-- When $0 < \theta < 1$ and $\alpha / \gamma \ge 1$, the non-extinction probability vanishes:
$\mathbb{P}\{Y(t) > 0\} \to 0$ as $t \to \infty$. -/
theorem tendsto_prob_pos_zero_of_lt_one_of_one_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure ImmigrationMark} (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (immigrationIntensity μ ν η r))
    (hθ : θ < 1) (hαγ : 1 ≤ α / γ) :
    Tendsto (fun t ↦ P.real {ω | 0 < immigrationBranchingCount t (N ω)}) atTop (𝓝 0) :=
  tendsto_zero_of_isEquivalent_of_tendsto_zero (h.theorem_4_2_ii hN hθ hαγ)
    ((h.isRegularlyVarying_r.eventually_pos.and (eventually_pos_cumQ h)).mono
      fun _ ⟨hrt, hQt⟩ ↦ (mul_pos hrt hQt).ne')
    ((tendsto_cumQ_mul_r_zero h hαγ).congr fun _ ↦ mul_comm _ _)

/-- **Comment 4.2-(i)**: If $\theta \ge 1$ and $0 < \alpha / \gamma < 1$, then
$R(t)$ is slowly varying and $P_t \sim R(t) L_Q(t) t^{-\alpha / \gamma}$ as $t \to \infty$. -/
theorem comment_4_2_i {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure ImmigrationMark} (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (immigrationIntensity μ ν η r))
    (hθ : 1 ≤ θ) (hαγ : α / γ < 1)
    {LQ : ℝ → ℝ} (hq_asymp : qZero μ ν η ~[atTop] fun t ↦ t ^ (-α / γ) * LQ t) :
    IsSlowlyVarying (cumIntensity r) ∧
      (fun t ↦ P.real {ω | 0 < immigrationBranchingCount t (N ω)}) ~[atTop]
        fun t ↦ cumIntensity r t * LQ t * t ^ (-α / γ) := by
  refine ⟨isSlowlyVarying_integral_of_ge_one hθ h.hLR h.hr_meas h.hr_loc h.hr_nn h.hr_eq, ?_⟩
  refine (h.theorem_4_2_i hN hθ hαγ).trans
    ((IsEquivalent.refl.mul hq_asymp).trans
      (EventuallyEq.isEquivalent (Eventually.of_forall fun t ↦ ?_)))
  dsimp only [Pi.mul_apply]; ring

/-- **Comment 4.2-(ii)**: If $0 < \theta < 1$ and $\alpha / \gamma \ge 1$, then
$Q(t)$ is slowly varying and $P_t \sim Q(t) L_R(t) t^{-\theta}$ as $t \to \infty$. -/
theorem comment_4_2_ii {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure ImmigrationMark} (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (immigrationIntensity μ ν η r))
    (hθ : θ < 1) (hαγ : 1 ≤ α / γ) :
    IsSlowlyVarying (cumQ μ ν η) ∧
      (fun t ↦ P.real {ω | 0 < immigrationBranchingCount t (N ω)}) ~[atTop]
        fun t ↦ cumQ μ ν η t * LR t * t ^ (-θ) := by
  have hQ_sv : IsSlowlyVarying (cumQ μ ν η) :=
    (isSlowlyVarying_integral_of_ge_one hαγ (isSlowlyVarying_qZeroSlow h)
      (measurable_qZeroMeas h) (locallyIntegrableOn_qZeroMeas h) (qZeroMeas_nonneg h)
      fun t ht ↦ by simpa [neg_div] using qZeroMeas_eq_rpow_mul_qZeroSlow t ht).congr
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (cumQ_eq_integral_qZeroMeas t ht).symm)
  refine ⟨hQ_sv, (h.theorem_4_2_ii hN hθ hαγ).trans (EventuallyEq.isEquivalent ?_)⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [h.hr_eq t ht]; ring

/-! ### 5. Theorem 4.3 and Comment 4.3 ($0 < \theta < 1$ and $0 < \alpha / \gamma < 1$) -/

private lemma id_mul_r_mul_qZero_isEquivalent (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    (hθ : θ < 1) {LQ : ℝ → ℝ} (hq_asymp : qZero μ ν η ~[atTop] fun t ↦ t ^ (-α / γ) * LQ t) :
    (fun t ↦ t * r t * qZero μ ν η t) ~[atTop]
      fun t ↦ t ^ (1 - θ - α / γ) * (LR t * LQ t) := by
  have htr : (fun t ↦ t * r t) ~[atTop] fun t ↦ t ^ (1 - θ) * LR t :=
    EventuallyEq.isEquivalent ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ by
      dsimp only
      rw [h.hr_eq t ht, ← mul_assoc,
        ← Real.rpow_one_add' ht.le (by linarith : (1 : ℝ) + (-θ) ≠ 0)]
      congr 1)
  refine (htr.mul hq_asymp).trans (EventuallyEq.isEquivalent ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  dsimp only [Pi.mul_apply]
  have h_add : t ^ (1 - θ) * t ^ (-α / γ) = t ^ (1 - θ - α / γ) := by
    rw [← Real.rpow_add ht]; congr 1; ring
  calc t ^ (1 - θ) * LR t * (t ^ (-α / γ) * LQ t)
      = (t ^ (1 - θ) * t ^ (-α / γ)) * (LR t * LQ t) := by ring
    _ = t ^ (1 - θ - α / γ) * (LR t * LQ t) := by rw [h_add]

private lemma convolution_isEquivalent_beta_and_rpow (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    (hθ : θ < 1) (hαγ : α / γ < 1)
    {LQ : ℝ → ℝ} (hq_asymp : qZero μ ν η ~[atTop] fun t ↦ t ^ (-α / γ) * LQ t) :
    ((fun t ↦ ∫ u in (0 : ℝ)..t, r (t - u) * qZero μ ν η u) ~[atTop]
      fun t ↦ t * r t * qZero μ ν η t * ProbabilityTheory.beta (1 - α / γ) (1 - θ)) ∧
    ((fun t ↦ ∫ u in (0 : ℝ)..t, r (t - u) * qZero μ ν η u) ~[atTop]
      fun t ↦ t ^ (1 - θ - α / γ) * (LR t * LQ t) *
        ProbabilityTheory.beta (1 - α / γ) (1 - θ)) := by
  have h_conv := convolution_isEquivalent_of_lt_one_lt_one_of_antitone h.hθ hθ
    (div_pos h.hα.1 h.hγ.1) hαγ
    h.hr_meas h.hr_loc h.hr_nn h.isRegularlyVarying_r
    h.antitoneOn_qZero (fun u _ ↦ h.q_nonneg u ⟨le_rfl, zero_le_one⟩)
    (isRegularlyVarying_qZero_neg_div h)
  exact ⟨h_conv,
    h_conv.trans ((id_mul_r_mul_qZero_isEquivalent h hθ hq_asymp).mul IsEquivalent.refl)⟩

/-- **Theorem 4.3-(i)**: When $0 < \theta < 1$, $0 < \alpha / \gamma < 1$, and
either $\theta + \alpha / \gamma > 1$ or ($\theta + \alpha / \gamma = 1$ and
$L_R(t) L_Q(t) \to 0$),
$$\mathbf{P}\{Y(t) > 0\} \sim t \cdot r(t) \cdot q(t) \cdot
\mathbb{B}(1 - \alpha / \gamma, 1 - \theta), \qquad t \to \infty.$$ -/
theorem theorem_4_3_i {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure ImmigrationMark} (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (immigrationIntensity μ ν η r))
    (hθ : θ < 1) (hαγ : α / γ < 1)
    {LQ : ℝ → ℝ} (hLQ : IsSlowlyVarying LQ)
    (hq_asymp : qZero μ ν η ~[atTop] fun t ↦ t ^ (-α / γ) * LQ t)
    (hcase : 1 < θ + α / γ ∨ (θ + α / γ = 1 ∧ Tendsto (fun t ↦ LR t * LQ t) atTop (𝓝 0))) :
    (fun t ↦ P.real {ω | 0 < immigrationBranchingCount t (N ω)}) ~[atTop]
      fun t ↦ t * r t * qZero μ ν η t * ProbabilityTheory.beta (1 - α / γ) (1 - θ) := by
  obtain ⟨h_conv, h_rpow⟩ := convolution_isEquivalent_beta_and_rpow h hθ hαγ hq_asymp
  have hB_pos : 0 < ProbabilityTheory.beta (1 - α / γ) (1 - θ) :=
    ProbabilityTheory.beta_pos (sub_pos.mpr hαγ) (sub_pos.mpr hθ)
  have hRHS_pos : ∀ᶠ t in atTop,
      0 < t * r t * qZero μ ν η t * ProbabilityTheory.beta (1 - α / γ) (1 - θ) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), h.isRegularlyVarying_r.eventually_pos,
      h.isRegularlyVarying_qZero.eventually_pos] with t ht hrt hqt
    exact mul_pos (mul_pos (mul_pos ht hrt) hqt) hB_pos
  have hI_pos := eventually_pos_of_isEquivalent h_conv hRHS_pos
  have h_rpow_pos : ∀ᶠ t in atTop,
      0 < t ^ (1 - θ - α / γ) * (LR t * LQ t) *
        ProbabilityTheory.beta (1 - α / γ) (1 - θ) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), h.hLR.1, hLQ.1] with t ht hLRt hLQt
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos ht _) (mul_pos hLRt hLQt)) hB_pos
  have h_rpow_zero : Tendsto (fun t ↦ t ^ (1 - θ - α / γ) * (LR t * LQ t) *
      ProbabilityTheory.beta (1 - α / γ) (1 - θ)) atTop (𝓝 0) := by
    rcases hcase with hgt | ⟨heq, hprod0⟩
    · have h_sv := (isSlowlyVarying_rSlow h).mul (isSlowlyVarying_qZeroSlow h)
      have h_decay := ((h_sv.tendsto_rpow_neg_mul_nhds_zero
        ((measurable_rSlow h).mul (measurable_qZeroSlow h))
        (sub_pos.mpr hgt)).mul_const (ProbabilityTheory.beta (1 - α / γ) (1 - θ)))
      rw [zero_mul] at h_decay
      have h_equiv : (fun t ↦ t ^ (1 - θ - α / γ) * (LR t * LQ t) *
          ProbabilityTheory.beta (1 - α / γ) (1 - θ)) ~[atTop]
          fun t ↦ t ^ (-(θ + α / γ - 1)) * (rSlow r θ t * qZeroSlow μ ν η α γ t) *
            ProbabilityTheory.beta (1 - α / γ) (1 - θ) := by
        refine ((IsEquivalent.refl.mul
          ((rSlow_isEquivalent_LR h).symm.mul
            (qZeroSlow_isEquivalent_of_isEquivalent hLQ hq_asymp).symm)).mul
          IsEquivalent.refl).trans
          (EventuallyEq.isEquivalent (Eventually.of_forall fun t ↦ ?_))
        dsimp only [Pi.mul_apply]
        have h_exp : 1 - θ - α / γ = -(θ + α / γ - 1) := by ring
        rw [h_exp]
      have hg_ne : ∀ᶠ t in atTop, t ^ (-(θ + α / γ - 1)) *
          (rSlow r θ t * qZeroSlow μ ν η α γ t) *
          ProbabilityTheory.beta (1 - α / γ) (1 - θ) ≠ 0 := by
        filter_upwards [eventually_gt_atTop (0 : ℝ), (isSlowlyVarying_rSlow h).eventually_ne_zero,
          (isSlowlyVarying_qZeroSlow h).eventually_ne_zero] with t ht h1 h2
        exact mul_ne_zero (mul_ne_zero (Real.rpow_pos_of_pos ht _).ne'
          (mul_ne_zero h1 h2)) hB_pos.ne'
      exact tendsto_zero_of_isEquivalent_of_tendsto_zero h_equiv hg_ne h_decay
    · have h_lim := ((tendsto_const_nhds (x := (1 : ℝ))).mul hprod0).mul_const
        (ProbabilityTheory.beta (1 - α / γ) (1 - θ))
      rw [one_mul, zero_mul] at h_lim
      refine h_lim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
      dsimp only
      have h_exp : 1 - θ - α / γ = 0 := by linarith
      rw [h_exp, Real.rpow_zero]
  have hI_zero := tendsto_zero_of_isEquivalent_of_tendsto_zero h_rpow
    (h_rpow_pos.mono fun _ ht ↦ ht.ne') h_rpow_zero
  exact (h.isEquivalent_prob_pos_of_tendsto_zero hN hI_zero hI_pos).trans h_conv

/-- **Theorem 4.3-(ii)**: When $0 < \theta < 1$, $0 < \alpha / \gamma < 1$,
$\theta + \alpha / \gamma = 1$, and $L_R(t) L_Q(t) \to K \in (0, \infty)$,
$$\mathbf{P}\{Y(t) > 0\} \to 1 - e^{-K \pi / \sin(\pi \theta)}, \qquad t \to \infty.$$ -/
theorem theorem_4_3_ii {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure ImmigrationMark} (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (immigrationIntensity μ ν η r))
    (hθ : θ < 1) (hαγ : α / γ < 1) (hsum : θ + α / γ = 1)
    {LQ : ℝ → ℝ} (hq_asymp : qZero μ ν η ~[atTop] fun t ↦ t ^ (-α / γ) * LQ t)
    {K : ℝ} (hK : Tendsto (fun t ↦ LR t * LQ t) atTop (𝓝 K)) :
    Tendsto (fun t ↦ P.real {ω | 0 < immigrationBranchingCount t (N ω)}) atTop
      (𝓝 (1 - Real.exp (-K * Real.pi / Real.sin (Real.pi * θ)))) := by
  obtain ⟨_, h_rpow⟩ := convolution_isEquivalent_beta_and_rpow h hθ hαγ hq_asymp
  have hB_eq : ProbabilityTheory.beta (1 - α / γ) (1 - θ) = Real.pi / Real.sin (Real.pi * θ) := by
    have h1 : 1 - α / γ = θ := by linarith
    rw [h1, ProbabilityTheory.beta_comm, beta_one_sub_eq_pi_div_sin h.hθ hθ]
  have h_sin_pos : 0 < Real.sin (Real.pi * θ) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h.hθ)
      (mul_lt_of_lt_one_right Real.pi_pos hθ)
  have h_rhs_lim : Tendsto (fun t ↦ t ^ (1 - θ - α / γ) * (LR t * LQ t) *
      ProbabilityTheory.beta (1 - α / γ) (1 - θ)) atTop
      (𝓝 (K * (Real.pi / Real.sin (Real.pi * θ)))) := by
    have h_lim := ((tendsto_const_nhds (x := (1 : ℝ))).mul hK).mul_const
      (Real.pi / Real.sin (Real.pi * θ))
    rw [one_mul] at h_lim
    refine h_lim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
    dsimp only
    have h_exp : 1 - θ - α / γ = 0 := by linarith
    rw [h_exp, Real.rpow_zero, hB_eq]
  have hI_lim : Tendsto (fun t ↦ ∫ u in (0 : ℝ)..t, r (t - u) * qZero μ ν η u) atTop
      (𝓝 (K * (Real.pi / Real.sin (Real.pi * θ)))) := by
    by_cases hK0 : K = 0
    · subst hK0; rw [zero_mul] at h_rhs_lim ⊢
      have h_lo := h_rpow.isLittleO.bound zero_lt_one
      have h2_lim : Tendsto (fun t ↦ ‖t ^ (1 - θ - α / γ) * (LR t * LQ t) *
          ProbabilityTheory.beta (1 - α / γ) (1 - θ)‖ * 2) atTop (𝓝 (‖(0 : ℝ)‖ * 2)) :=
        h_rhs_lim.norm.mul_const 2
      rw [norm_zero, zero_mul] at h2_lim
      refine squeeze_zero_norm' ?_ h2_lim
      filter_upwards [h_lo] with t ht
      dsimp only [Pi.sub_apply] at ht
      rw [one_mul] at ht
      have h_tri := norm_sub_norm_le (∫ u in (0 : ℝ)..t, r (t - u) * qZero μ ν η u)
        (t ^ (1 - θ - α / γ) * (LR t * LQ t) * ProbabilityTheory.beta (1 - α / γ) (1 - θ))
      linarith
    · have h_rhs_ne : ∀ᶠ t in atTop,
          t ^ (1 - θ - α / γ) * (LR t * LQ t) *
            ProbabilityTheory.beta (1 - α / γ) (1 - θ) ≠ 0 :=
        h_rhs_lim.eventually_ne (mul_ne_zero hK0 (div_ne_zero Real.pi_ne_zero h_sin_pos.ne'))
      have h_rat := (isEquivalent_iff_tendsto_one h_rhs_ne).mp h_rpow
      have h_prod := h_rat.mul h_rhs_lim
      rw [one_mul] at h_prod
      refine h_prod.congr' (h_rhs_ne.mono fun t ht ↦ ?_)
      dsimp only [Pi.div_apply]
      exact div_mul_cancel₀ _ ht
  have h_exp_lim : Tendsto (fun t ↦ 1 - Real.exp
      (-(∫ u in (0 : ℝ)..t, r (t - u) * qZero μ ν η u))) atTop
      (𝓝 (1 - Real.exp (-K * Real.pi / Real.sin (Real.pi * θ)))) := by
    have h_c := (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((Real.continuous_exp.tendsto _).comp hI_lim.neg)
    have h_arg : -(K * (Real.pi / Real.sin (Real.pi * θ))) =
        -K * Real.pi / Real.sin (Real.pi * θ) := by ring
    rwa [Function.comp_def, h_arg] at h_c
  refine h_exp_lim.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
  dsimp only
  rw [h.prob_pos_eq hN ht, immigrationPGF_def, branchingImmigrationI_def]
  rfl

/-- **Theorem 4.3-(iii)**: When $0 < \theta < 1$, $0 < \alpha / \gamma < 1$, and
either $\theta + \alpha / \gamma < 1$ or ($\theta + \alpha / \gamma = 1$ and
$L_R(t) L_Q(t) \to \infty$),
$$\mathbf{P}\{Y(t) > 0\} \to 1, \qquad t \to \infty.$$ -/
theorem theorem_4_3_iii {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure ImmigrationMark} (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (immigrationIntensity μ ν η r))
    (hθ : θ < 1) (hαγ : α / γ < 1)
    {LQ : ℝ → ℝ} (hLQ : IsSlowlyVarying LQ)
    (hq_asymp : qZero μ ν η ~[atTop] fun t ↦ t ^ (-α / γ) * LQ t)
    (hcase : θ + α / γ < 1 ∨ (θ + α / γ = 1 ∧ Tendsto (fun t ↦ LR t * LQ t) atTop atTop)) :
    Tendsto (fun t ↦ P.real {ω | 0 < immigrationBranchingCount t (N ω)}) atTop (𝓝 1) := by
  obtain ⟨_, h_rpow⟩ := convolution_isEquivalent_beta_and_rpow h hθ hαγ hq_asymp
  have hB_pos : 0 < ProbabilityTheory.beta (1 - α / γ) (1 - θ) :=
    ProbabilityTheory.beta_pos (sub_pos.mpr hαγ) (sub_pos.mpr hθ)
  have h_rpow_top : Tendsto (fun t ↦ t ^ (1 - θ - α / γ) * (LR t * LQ t) *
      ProbabilityTheory.beta (1 - α / γ) (1 - θ)) atTop atTop := by
    rcases hcase with hlt | ⟨heq, hprod_top⟩
    · have h_sv := (isSlowlyVarying_rSlow h).mul (isSlowlyVarying_qZeroSlow h)
      have h_grow := (h_sv.tendsto_rpow_mul_atTop
        ((measurable_rSlow h).mul (measurable_qZeroSlow h))
        (sub_pos.mpr hlt)).atTop_mul_const hB_pos
      have h_equiv : (fun t ↦ t ^ (1 - θ - α / γ) * (LR t * LQ t) *
          ProbabilityTheory.beta (1 - α / γ) (1 - θ)) ~[atTop]
          fun t ↦ t ^ (1 - (θ + α / γ)) * (rSlow r θ t * qZeroSlow μ ν η α γ t) *
            ProbabilityTheory.beta (1 - α / γ) (1 - θ) := by
        refine ((IsEquivalent.refl.mul
          ((rSlow_isEquivalent_LR h).symm.mul
            (qZeroSlow_isEquivalent_of_isEquivalent hLQ hq_asymp).symm)).mul
          IsEquivalent.refl).trans
          (EventuallyEq.isEquivalent (Eventually.of_forall fun t ↦ ?_))
        dsimp only [Pi.mul_apply]
        have h_exp : 1 - θ - α / γ = 1 - (θ + α / γ) := by ring
        rw [h_exp]
      have hg_pos : ∀ᶠ t in atTop, 0 < t ^ (1 - (θ + α / γ)) *
          (rSlow r θ t * qZeroSlow μ ν η α γ t) *
          ProbabilityTheory.beta (1 - α / γ) (1 - θ) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ), (isSlowlyVarying_rSlow h).1,
          (isSlowlyVarying_qZeroSlow h).1] with t ht h1 h2
        exact mul_pos (mul_pos (Real.rpow_pos_of_pos ht _) (mul_pos h1 h2)) hB_pos
      have h_rat := (isEquivalent_iff_tendsto_one (hg_pos.mono fun _ ht ↦ ht.ne')).mp h_equiv
      have h_half : ∀ᶠ t in atTop,
          (1 / 2 : ℝ) * (t ^ (1 - (θ + α / γ)) * (rSlow r θ t * qZeroSlow μ ν η α γ t) *
            ProbabilityTheory.beta (1 - α / γ) (1 - θ)) ≤
            t ^ (1 - θ - α / γ) * (LR t * LQ t) *
              ProbabilityTheory.beta (1 - α / γ) (1 - θ) := by
        filter_upwards [hg_pos, h_rat.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))]
          with t hgt hgt_half
        exact (le_div_iff₀ hgt).mp hgt_half.le
      exact tendsto_atTop_mono' atTop h_half (h_grow.const_mul_atTop (by norm_num))
    · have h_top := hprod_top.atTop_mul_const hB_pos
      refine h_top.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
      dsimp only
      have h_exp : 1 - θ - α / γ = 0 := by linarith
      rw [h_exp, Real.rpow_zero, one_mul]
  have hI_top : Tendsto (fun t ↦ ∫ u in (0 : ℝ)..t, r (t - u) * qZero μ ν η u) atTop atTop := by
    have h_pos := h_rpow_top.eventually (eventually_gt_atTop 0)
    have h_rat := (isEquivalent_iff_tendsto_one (h_pos.mono fun _ ht ↦ ht.ne')).mp h_rpow
    have h_half : ∀ᶠ t in atTop,
        (1 / 2 : ℝ) * (t ^ (1 - θ - α / γ) * (LR t * LQ t) *
          ProbabilityTheory.beta (1 - α / γ) (1 - θ)) ≤
          ∫ u in (0 : ℝ)..t, r (t - u) * qZero μ ν η u := by
      filter_upwards [h_pos, h_rat.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))]
        with t hgt hgt_half
      exact (le_div_iff₀ hgt).mp hgt_half.le
    exact tendsto_atTop_mono' atTop h_half (h_rpow_top.const_mul_atTop (by norm_num))
  have h_exp_lim : Tendsto (fun t ↦ 1 - Real.exp
      (-(∫ u in (0 : ℝ)..t, r (t - u) * qZero μ ν η u))) atTop (𝓝 (1 - 0)) :=
    (tendsto_const_nhds (x := (1 : ℝ))).sub
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hI_top))
  rw [sub_zero] at h_exp_lim
  refine h_exp_lim.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
  dsimp only
  rw [h.prob_pos_eq hN ht, immigrationPGF_def, branchingImmigrationI_def]
  rfl

/-- **Comment 4.3** (Section 4, case $\theta + \alpha / \gamma > 1$):
$P_t \sim L_R(t) L_Q(t) \mathbb{B}(1 - \alpha / \gamma, 1 - \theta)
t^{-(\theta + \alpha / \gamma - 1)} \to 0$ as $t \to \infty$. -/
theorem comment_4_3_gt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure ImmigrationMark} (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (immigrationIntensity μ ν η r))
    (hθ : θ < 1) (hαγ : α / γ < 1) (hsum : 1 < θ + α / γ)
    {LQ : ℝ → ℝ} (hLQ : IsSlowlyVarying LQ)
    (hq_asymp : qZero μ ν η ~[atTop] fun t ↦ t ^ (-α / γ) * LQ t) :
    (fun t ↦ P.real {ω | 0 < immigrationBranchingCount t (N ω)}) ~[atTop]
      (fun t ↦ LR t * LQ t * ProbabilityTheory.beta (1 - α / γ) (1 - θ) *
        t ^ (-(θ + α / γ - 1))) ∧
    Tendsto (fun t ↦ P.real {ω | 0 < immigrationBranchingCount t (N ω)}) atTop (𝓝 0) := by
  have hB_pos : 0 < ProbabilityTheory.beta (1 - α / γ) (1 - θ) :=
    ProbabilityTheory.beta_pos (sub_pos.mpr hαγ) (sub_pos.mpr hθ)
  have h_asymp : (fun t ↦ P.real {ω | 0 < immigrationBranchingCount t (N ω)}) ~[atTop]
      fun t ↦ LR t * LQ t * ProbabilityTheory.beta (1 - α / γ) (1 - θ) *
        t ^ (-(θ + α / γ - 1)) := by
    refine (h.theorem_4_3_i hN hθ hαγ hLQ hq_asymp (Or.inl hsum)).trans
      (((id_mul_r_mul_qZero_isEquivalent h hθ hq_asymp).mul IsEquivalent.refl).trans
        (EventuallyEq.isEquivalent (Eventually.of_forall fun t ↦ ?_)))
    dsimp only [Pi.mul_apply]
    have h_exp : 1 - θ - α / γ = -(θ + α / γ - 1) := by ring
    rw [h_exp]; ring
  refine ⟨h_asymp, ?_⟩
  have h_sv := (isSlowlyVarying_rSlow h).mul (isSlowlyVarying_qZeroSlow h)
  have h_decay := ((h_sv.tendsto_rpow_neg_mul_nhds_zero
    ((measurable_rSlow h).mul (measurable_qZeroSlow h)) (sub_pos.mpr hsum)).mul_const
    (ProbabilityTheory.beta (1 - α / γ) (1 - θ)))
  rw [zero_mul] at h_decay
  have h_asymp₀ : (fun t ↦ P.real {ω | 0 < immigrationBranchingCount t (N ω)}) ~[atTop]
      fun t ↦ t ^ (-(θ + α / γ - 1)) * (rSlow r θ t * qZeroSlow μ ν η α γ t) *
        ProbabilityTheory.beta (1 - α / γ) (1 - θ) := by
    refine h_asymp.trans ((((rSlow_isEquivalent_LR h).symm.mul
      (qZeroSlow_isEquivalent_of_isEquivalent hLQ hq_asymp).symm).mul
      IsEquivalent.refl).mul IsEquivalent.refl |>.trans
      (EventuallyEq.isEquivalent (Eventually.of_forall fun t ↦ ?_)))
    dsimp only [Pi.mul_apply]; ring
  have hg_ne : ∀ᶠ t in atTop, t ^ (-(θ + α / γ - 1)) *
      (rSlow r θ t * qZeroSlow μ ν η α γ t) *
      ProbabilityTheory.beta (1 - α / γ) (1 - θ) ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), (isSlowlyVarying_rSlow h).eventually_ne_zero,
      (isSlowlyVarying_qZeroSlow h).eventually_ne_zero] with t ht h1 h2
    exact mul_ne_zero (mul_ne_zero (Real.rpow_pos_of_pos ht _).ne'
      (mul_ne_zero h1 h2)) hB_pos.ne'
  exact tendsto_zero_of_isEquivalent_of_tendsto_zero h_asymp₀ hg_ne h_decay

/-- **Comment 4.3** (Section 4, case $\theta + \alpha / \gamma = 1$):
$P_t \sim L_R(t) L_Q(t) \mathbb{B}(1 - \alpha / \gamma, 1 - \theta) \to 0$ as $t \to \infty$. -/
theorem comment_4_3_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure ImmigrationMark} (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (immigrationIntensity μ ν η r))
    (hθ : θ < 1) (hαγ : α / γ < 1) (hsum : θ + α / γ = 1)
    {LQ : ℝ → ℝ} (hLQ : IsSlowlyVarying LQ)
    (hq_asymp : qZero μ ν η ~[atTop] fun t ↦ t ^ (-α / γ) * LQ t)
    (hprod : Tendsto (fun t ↦ LR t * LQ t) atTop (𝓝 0)) :
    (fun t ↦ P.real {ω | 0 < immigrationBranchingCount t (N ω)}) ~[atTop]
      (fun t ↦ LR t * LQ t * ProbabilityTheory.beta (1 - α / γ) (1 - θ)) ∧
    Tendsto (fun t ↦ P.real {ω | 0 < immigrationBranchingCount t (N ω)}) atTop (𝓝 0) := by
  have hB_pos : 0 < ProbabilityTheory.beta (1 - α / γ) (1 - θ) :=
    ProbabilityTheory.beta_pos (sub_pos.mpr hαγ) (sub_pos.mpr hθ)
  have h_asymp : (fun t ↦ P.real {ω | 0 < immigrationBranchingCount t (N ω)}) ~[atTop]
      fun t ↦ LR t * LQ t * ProbabilityTheory.beta (1 - α / γ) (1 - θ) := by
    refine (h.theorem_4_3_i hN hθ hαγ hLQ hq_asymp (Or.inr ⟨hsum, hprod⟩)).trans
      (((id_mul_r_mul_qZero_isEquivalent h hθ hq_asymp).mul IsEquivalent.refl).trans
        (EventuallyEq.isEquivalent ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_)))
    dsimp only [Pi.mul_apply]
    have h_exp : 1 - θ - α / γ = 0 := by linarith
    rw [h_exp, Real.rpow_zero, one_mul]
  refine ⟨h_asymp, ?_⟩
  have hg_ne : ∀ᶠ t in atTop, LR t * LQ t * ProbabilityTheory.beta (1 - α / γ) (1 - θ) ≠ 0 := by
    filter_upwards [h.hLR.eventually_ne_zero, hLQ.eventually_ne_zero] with t h1 h2
    exact mul_ne_zero (mul_ne_zero h1 h2) hB_pos.ne'
  have hg_zero : Tendsto (fun t ↦ LR t * LQ t * ProbabilityTheory.beta (1 - α / γ) (1 - θ))
      atTop (𝓝 0) := by
    simpa using hprod.mul_const (ProbabilityTheory.beta (1 - α / γ) (1 - θ))
  exact tendsto_zero_of_isEquivalent_of_tendsto_zero h_asymp hg_ne hg_zero

end IsCriticalMBPNPI

end Papers.arxiv_2501_03270
