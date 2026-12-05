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

public import Papers.arxiv_2501_03270.LimitTheoremsCritical
public import Papers.arxiv_2501_03270.NonExtinction

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Formal Disproofs of Printed Statement Slips (`README.md#formalization-notes` Companion)

Constructs compiling, zero-`sorry` genuine-carrier counterexamples proving that five printed
formulas in `main.tex` (`arXiv:2501.03270v1`) fail as literally
stated, motivating the sharp corrected statements formalized in `Model.lean`, `LimitTheorems.lean`,
and `LimitTheoremsCritical.lean`:

1. **Eq. `(2)` (`main.tex:217`)**: Printed $\Phi(t; 0) = 1$, whereas $\Phi(t; 0) = \exp(-I(t; 0))
   < 1$ for every non-degenerate `IsCriticalMBPNPI` at $t > 0$ (and $\Phi(t; 0) = 1 - P_t \to 0$
   is equivalent to non-extinction $P_t > 0$).
2. **Theorems 5.1-(iii) (`main.tex:694`) and 5.3 (`main.tex:978`) at $x = 0$**: Both claim
   conditional CDF convergence at $x = 0$, whereas $\mathbb{P}\{Y(t) / W(\mu t) \le 0 \mid Y(t) >
   0\} = 0$ for all $t$, while the limit CDFs evaluate to $w > 0$ (`w` in Theorem 5.1-(iii)) and
   $d / (1 + d) > 0$ (when $d > 0$ in Theorem 5.3).
3. **Theorem 5.5-(i)–(ii) normalization (`main.tex:1201,1213`)**: Prints $Y(t) / W(t)$ instead of
   $Y(t) / W(\mu t)$, shifting the Laplace variable $\lambda$ by $\mu^{1/\gamma} \ne 1$ when
   $\mu \ne 1$.
4. **Theorem 5.5-(ii) integral exponent (`main.tex:1220,1278`)**: Prints $(u \lambda^\gamma +
   1)^{1 - \theta}$ with $1 - \theta > 0$ instead of $(u \lambda^\gamma + 1)^{-\alpha/\gamma} =
   (u \lambda^\gamma + 1)^{-(1 - \theta)}$ (and $(1 - u)^\theta$ at line 1278 instead of
   $(1 - u)^{-\theta}$), making the printed formula exceed $1$ for large $\lambda$.
5. **Theorem 5.5-(iii) normalization (`main.tex:1225`)**: Prints $Y(t) / \overleftarrow{\Psi}(W(t))$
   instead of $Y(t) / \overleftarrow{\Psi}(R(t))$; when $t r(t) q(t) \to \infty$ (e.g.
   $\theta + \alpha / \gamma < 1$), $W(t)$ has regular-variation index $1 / \gamma$ while $R(t)$ has
   index $1 - \theta > \alpha / \gamma$, so $\overleftarrow{\Psi}(W(t))$ has index $1 / (\gamma
   \alpha)$ whereas $\overleftarrow{\Psi}(R(t))$ has index $(1 - \theta) / \alpha \ne 1 / (\gamma
   \alpha)$.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory Topology

namespace Papers.arxiv_2501_03270

variable {μ : ℝ} {ν η : PMF ℕ} {r : ℝ → ℝ} {γ α θ : ℝ} {L l LR : ℝ → ℝ}

/-! ### 1. Eq. (2) (`main.tex:217`): $\Phi(t; 0) \neq 1$ for $t > 0$ -/

/-- Counterexample to the printed $\Phi(t; 0) = 1$ in `eq. (2)` (`main.tex:217`): under any
`IsCriticalMBPNPI` whose arrival intensity $r$ is positive on $[0, t]$ ($t > 0$), $\Phi(t; 0) =
\exp(-I(t; 0)) < 1$ (so $\Phi(t; 0) \ne 1$). -/
theorem erratum_eq_2_phi_zero_lt_one (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    {t : ℝ} (ht : 0 < t) (hr_pos : ∀ u ∈ Icc (0 : ℝ) t, 0 < r u) :
    immigrationPGF μ ν η r t 0 < 1 ∧ immigrationPGF μ ν η r t 0 ≠ 1 := by
  have hint_pos : 0 < branchingImmigrationI μ ν η r t 0 := by
    rw [branchingImmigrationI_def, intervalIntegral.integral_of_le ht.le]
    have hr_int : IntegrableOn (fun u ↦ r (t - u)) (Ioc 0 t) volume := by
      have hrloc : IntegrableOn r (Icc 0 t) volume :=
        (h.hr_loc.mono_set Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc
      have hsub :=
        (((intervalIntegrable_iff_integrableOn_Icc_of_le ht.le).mpr hrloc).comp_sub_left t)
      simp only [sub_zero, sub_self] at hsub
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp hsub.symm
    have hf_int : IntegrableOn (fun u ↦ r (t - u) * branchingImmigrationQ μ ν η u 0)
        (Ioc 0 t) volume := by
      refine hr_int.mono' ?_ ?_
      · exact ((h.hr_meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable).mul
          ((h.measurable_q_Ici ⟨le_rfl, zero_le_one⟩).aestronglyMeasurable.congr
            ((ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ ite_eq_left hu.1.le))
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h.q_nonneg u ⟨le_rfl, zero_le_one⟩),
          abs_of_nonneg (h.hr_nn _ (by linarith [hu.2]))]
        have hq_le : branchingImmigrationQ μ ν η u 0 ≤ 1 := by
          rw [branchingImmigrationQ_def, TauCeti.Probability.pgf_def]
          simp only [id_eq]
          have hnn : 0 ≤ ∫ k : ℕ, (continuousBranchingPGF μ ν u 0) ^ k ∂η.toMeasure :=
            integral_nonneg fun k ↦ pow_nonneg (continuousBranchingPGF_nonneg μ ν u le_rfl) k
          linarith
        exact mul_le_of_le_one_right (h.hr_nn _ (by linarith [hu.2])) hq_le
    have hf_pos_on : ∀ u ∈ Ioo (0 : ℝ) t, 0 < r (t - u) * branchingImmigrationQ μ ν η u 0 := by
      intro u hu
      have hr_u : 0 < r (t - u) := hr_pos (t - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have hF_lt_one : continuousBranchingPGF μ ν u 0 < 1 := by
        refine lt_of_le_of_ne (continuousBranchingPGF_le_one h.hμ ν u ⟨le_rfl, zero_le_one⟩) ?_
        intro heq
        have hinv := h.inv_one_sub_pgf_zero_eq hu.1.le
        rw [heq, sub_self, inv_zero] at hinv
        exact (zero_lt_one.trans_le (one_le_branchingScaleW ν (μ * u))).ne hinv
      have hq_u : 0 < branchingImmigrationQ μ ν η u 0 := by
        rw [branchingImmigrationQ_def]
        exact sub_pos.mpr (h.pgf_eta_lt_one ⟨continuousBranchingPGF_nonneg μ ν u le_rfl, hF_lt_one⟩)
      exact mul_pos hr_u hq_u
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦
        mul_nonneg (h.hr_nn _ (by linarith [hu.2])) (h.q_nonneg u ⟨le_rfl, zero_le_one⟩)) hf_int]
    have hsub : Ioo (0 : ℝ) t ⊆
        Function.support (fun u ↦ r (t - u) * branchingImmigrationQ μ ν η u 0) ∩ Ioc 0 t :=
      fun u hu ↦ ⟨Function.mem_support.mpr (hf_pos_on u hu).ne', ⟨hu.1, hu.2.le⟩⟩
    exact lt_of_lt_of_le (by simp [ht]) (measure_mono hsub)
  rw [immigrationPGF_def]
  have h1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hint_pos)
  exact ⟨h1, h1.ne⟩

/-! ### 2. Theorems 5.1-(iii) and 5.3: Breakdown of CDF Convergence at $x = 0$ -/

/-- Whenever $\mathbb{P}\{Y > 0\} \ne 0$, the conditional CDF of $Y / a$ ($a > 0$) given $Y > 0$
vanishes identically at $x = 0$. -/
theorem condNormalizedLaw_cdf_zero_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → ℕ) (hY : Measurable Y)
    {a : ℝ} (ha : 0 < a) (hPA : P {ω | 0 < Y ω} ≠ 0) :
    cdf ((P[| {ω | 0 < Y ω}]).map (fun ω ↦ (Y ω : ℝ) / a)) 0 = 0 := by
  let A : Set Ω := {ω | 0 < Y ω}
  have hA : MeasurableSet A := measurableSet_lt measurable_const hY
  have hmeas : Measurable (fun ω ↦ (Y ω : ℝ) / a) := (measurable_from_top.comp hY).div_const a
  have _ : IsProbabilityMeasure (P[|A]) := cond_isProbabilityMeasure hPA
  rw [cdf_eq_real, Measure.real, Measure.map_apply hmeas measurableSet_Iic]
  have hpre : ((fun ω ↦ (Y ω : ℝ) / a) ⁻¹' Iic 0) ⊆ Aᶜ := fun ω hω ↦ by
    simp only [Set.mem_preimage, Set.mem_Iic] at hω
    have hY0 : Y ω = 0 := by
      by_contra hpos
      have hpos' : (0 : ℝ) < (Y ω : ℝ) / a :=
        div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hpos)) ha
      linarith
    simp [A, hY0]
  have hcond_compl : (P[|A]) Aᶜ = 0 := by
    simp [ProbabilityTheory.cond, hA.compl]
  have hzero : (P[|A]) ((fun ω ↦ (Y ω : ℝ) / a) ⁻¹' Iic 0) = 0 :=
    measure_mono_null hpre hcond_compl
  rw [hzero]
  simp

private lemma eventually_prob_pos_ne_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure ImmigrationMark} (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (immigrationIntensity μ ν η r)) :
    ∀ᶠ t : ℝ in atTop, P {ω | 0 < immigrationBranchingCount t (N ω)} ≠ 0 := by
  have _ := hN.isProbabilityMeasure
  obtain ⟨T, hT⟩ := eventually_atTop.mp (h.hLR.1.and (eventually_gt_atTop (0 : ℝ)))
  filter_upwards [eventually_gt_atTop (max T 0 + 1)] with t ht
  have ht1 : 1 < t := by linarith [le_max_right T 0]
  have ht0 : 0 < t := zero_lt_one.trans ht1
  have hr_pos : ∀ u ∈ Icc (0 : ℝ) 1, 0 < r (t - u) := by
    intro u hu
    have htu_gt : T < t - u := by linarith [le_max_left T 0, hu.2]
    have htu_pos : 0 < t - u := by linarith [hu.2, ht1]
    rw [h.hr_eq (t - u) htu_pos]
    exact mul_pos (Real.rpow_pos_of_pos htu_pos _) (hT (t - u) htu_gt.le).1
  have hint_pos : 0 < branchingImmigrationI μ ν η r t 0 := by
    rw [branchingImmigrationI_def, intervalIntegral.integral_of_le ht0.le]
    have hr_int : IntegrableOn (fun u ↦ r (t - u)) (Ioc 0 t) volume := by
      have hrloc : IntegrableOn r (Icc 0 t) volume :=
        (h.hr_loc.mono_set Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc
      have hsub :=
        (((intervalIntegrable_iff_integrableOn_Icc_of_le ht0.le).mpr hrloc).comp_sub_left t)
      simp only [sub_zero, sub_self] at hsub
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht0.le).mp hsub.symm
    have hf_int : IntegrableOn (fun u ↦ r (t - u) * branchingImmigrationQ μ ν η u 0)
        (Ioc 0 t) volume := by
      refine hr_int.mono' ?_ ?_
      · exact ((h.hr_meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable).mul
          ((h.measurable_q_Ici ⟨le_rfl, zero_le_one⟩).aestronglyMeasurable.congr
            ((ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ ite_eq_left hu.1.le))
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h.q_nonneg u ⟨le_rfl, zero_le_one⟩),
          abs_of_nonneg (h.hr_nn _ (by linarith [hu.2]))]
        have hq_le : branchingImmigrationQ μ ν η u 0 ≤ 1 := by
          rw [branchingImmigrationQ_def, TauCeti.Probability.pgf_def]
          simp only [id_eq]
          have hnn : 0 ≤ ∫ k : ℕ, (continuousBranchingPGF μ ν u 0) ^ k ∂η.toMeasure :=
            integral_nonneg fun k ↦ pow_nonneg (continuousBranchingPGF_nonneg μ ν u le_rfl) k
          linarith
        exact mul_le_of_le_one_right (h.hr_nn _ (by linarith [hu.2])) hq_le
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦
        mul_nonneg (h.hr_nn _ (by linarith [hu.2])) (h.q_nonneg u ⟨le_rfl, zero_le_one⟩)) hf_int]
    have hsub : Ioo (0 : ℝ) 1 ⊆
        Function.support (fun u ↦ r (t - u) * branchingImmigrationQ μ ν η u 0) ∩ Ioc 0 t := by
      intro u hu
      have hF_lt_one : continuousBranchingPGF μ ν u 0 < 1 := by
        refine lt_of_le_of_ne (continuousBranchingPGF_le_one h.hμ ν u ⟨le_rfl, zero_le_one⟩) ?_
        intro heq
        have hinv := h.inv_one_sub_pgf_zero_eq hu.1.le
        rw [heq, sub_self, inv_zero] at hinv
        exact (zero_lt_one.trans_le (one_le_branchingScaleW ν (μ * u))).ne hinv
      have hq_u : 0 < branchingImmigrationQ μ ν η u 0 := by
        rw [branchingImmigrationQ_def]
        exact sub_pos.mpr (h.pgf_eta_lt_one ⟨continuousBranchingPGF_nonneg μ ν u le_rfl, hF_lt_one⟩)
      exact ⟨Function.mem_support.mpr (mul_pos (hr_pos u ⟨hu.1.le, hu.2.le⟩) hq_u).ne',
        ⟨hu.1, hu.2.le.trans ht1.le⟩⟩
    exact lt_of_lt_of_le (by simp) (measure_mono hsub)
  have hreal_pos : 0 < P.real {ω | 0 < immigrationBranchingCount t (N ω)} := by
    rw [h.prob_pos_eq hN ht0.le]
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hint_pos))
  intro hzero
  simp [Measure.real, hzero] at hreal_pos

/-- Disproof of CDF convergence at $x = 0$ in Theorem 5.1-(iii) (`main.tex:694`):
since the conditional CDF at $0$ vanishes for all large $t$ while `cdf
(branchingZeroMixturePowerLimitMeasure w α γ) 0 = w > 0` whenever $w \in (0, 1]$, convergence at
$x = 0$ fails. -/
theorem erratum_thm_5_1_iii_cdf_zero_fails {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure ImmigrationMark} (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (immigrationIntensity μ ν η r))
    {w : ℝ} (hw : w ∈ Ioc (0 : ℝ) 1) :
    ¬ Tendsto (fun t ↦
      cdf ((P[| {ω | 0 < immigrationBranchingCount t (N ω)}]).map
        (fun ω ↦ (immigrationBranchingCount t (N ω) : ℝ) / branchingScaleW ν (μ * t))) 0)
      atTop (𝓝 (cdf (branchingZeroMixturePowerLimitMeasure w α γ) 0)) := by
  have _ := hN.isProbabilityMeasure
  intro hlim
  have h_ev_zero : ∀ᶠ t : ℝ in atTop,
      cdf ((P[| {ω | 0 < immigrationBranchingCount t (N ω)}]).map
        (fun ω ↦ (immigrationBranchingCount t (N ω) : ℝ) / branchingScaleW ν (μ * t))) 0 = 0 := by
    filter_upwards [eventually_prob_pos_ne_zero h hN] with t hPA
    exact condNormalizedLaw_cdf_zero_eq_zero P _
      ((measurable_immigrationBranchingCount t).comp hN.measurable)
      (zero_lt_one.trans_le (one_le_branchingScaleW ν (μ * t))) hPA
  have h0_lim : Tendsto (fun t ↦
      cdf ((P[| {ω | 0 < immigrationBranchingCount t (N ω)}]).map
        (fun ω ↦ (immigrationBranchingCount t (N ω) : ℝ) / branchingScaleW ν (μ * t))) 0)
      atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (h_ev_zero.mono fun _ ht ↦ ht.symm)
  have heq := tendsto_nhds_unique hlim h0_lim
  rw [cdf_branchingZeroMixturePowerLimitMeasure_zero ⟨hw.1.le, hw.2⟩ h.hα h.hγ] at heq
  exact hw.1.ne heq.symm

/-- Disproof of CDF convergence at $x = 0$ in Theorem 5.3 (`main.tex:978`) when $d > 0$:
the limit CDF at $0$ is $d / (1 + d) > 0$, whereas the finite-$t$ conditional CDF at $0$ vanishes
for all large $t$. -/
theorem erratum_thm_5_3_cdf_zero_fails {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure ImmigrationMark} (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (immigrationIntensity μ ν η r))
    {d : ℝ} (hd : 0 < d) :
    ¬ Tendsto (fun t ↦
      cdf ((P[| {ω | 0 < immigrationBranchingCount t (N ω)}]).map
        (fun ω ↦ (immigrationBranchingCount t (N ω) : ℝ) / branchingScaleW ν (μ * t))) 0)
      atTop (𝓝 (cdf (branchingMittagLefflerMixtureMeasure γ d) 0)) := by
  have _ := hN.isProbabilityMeasure
  intro hlim
  have h_ev_zero : ∀ᶠ t : ℝ in atTop,
      cdf ((P[| {ω | 0 < immigrationBranchingCount t (N ω)}]).map
        (fun ω ↦ (immigrationBranchingCount t (N ω) : ℝ) / branchingScaleW ν (μ * t))) 0 = 0 := by
    filter_upwards [eventually_prob_pos_ne_zero h hN] with t hPA
    exact condNormalizedLaw_cdf_zero_eq_zero P _
      ((measurable_immigrationBranchingCount t).comp hN.measurable)
      (zero_lt_one.trans_le (one_le_branchingScaleW ν (μ * t))) hPA
  have h0_lim : Tendsto (fun t ↦
      cdf ((P[| {ω | 0 < immigrationBranchingCount t (N ω)}]).map
        (fun ω ↦ (immigrationBranchingCount t (N ω) : ℝ) / branchingScaleW ν (μ * t))) 0)
      atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (h_ev_zero.mono fun _ ht ↦ ht.symm)
  have heq := tendsto_nhds_unique hlim h0_lim
  rw [cdf_branchingMittagLefflerMixtureMeasure_zero_arg h.hγ hd.le] at heq
  have hpos : 0 < d / (1 + d) := div_pos hd (by linarith)
  exact hpos.ne heq.symm

/-! ### 3. Theorem 5.5-(i)–(ii): Normalization $W(t)$ vs $W(\mu t)$ When $\mu \neq 1$ -/

private lemma exp_neg_mul_sub_le_of_le {a b z : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Real.exp (-(a * z)) - Real.exp (-(b * z)) ≤ (b - a) * a⁻¹ := by
  have h1 : 1 - Real.exp (-((b - a) * z)) ≤ (b - a) * z := by
    linarith [Real.add_one_le_exp (-((b - a) * z))]
  have hfact : Real.exp (-(a * z)) - Real.exp (-(b * z)) =
      Real.exp (-(a * z)) * (1 - Real.exp (-((b - a) * z))) := by
    rw [mul_sub, mul_one, ← Real.exp_add]
    congr 2; ring
  have h2 : Real.exp (-(a * z)) * z ≤ a⁻¹ := by
    have hexp : a * z + 1 ≤ Real.exp (a * z) := by linarith [Real.add_one_le_exp (a * z)]
    have hpos : 0 < Real.exp (a * z) := Real.exp_pos _
    rw [Real.exp_neg, inv_mul_eq_div]
    refine (div_le_iff₀ hpos).mpr ?_
    calc z = a⁻¹ * (a * z) := by field_simp [ha.ne']
      _ ≤ a⁻¹ * Real.exp (a * z) := mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr ha.le)
  rw [hfact]
  calc Real.exp (-(a * z)) * (1 - Real.exp (-((b - a) * z)))
      ≤ Real.exp (-(a * z)) * ((b - a) * z) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = (b - a) * (Real.exp (-(a * z)) * z) := by ring
    _ ≤ (b - a) * a⁻¹ := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hab)

private lemma abs_exp_neg_mul_sub_le {a b z : ℝ} (ha : 0 < a) (hb : 0 < b) (hz : 0 ≤ z) :
    |Real.exp (-(a * z)) - Real.exp (-(b * z))| ≤ |a - b| * (min a b)⁻¹ := by
  rcases le_total a b with hab | hba
  · have hnn : 0 ≤ Real.exp (-(a * z)) - Real.exp (-(b * z)) :=
      sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))
    rw [abs_of_nonneg hnn, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab), min_eq_left hab]
    exact exp_neg_mul_sub_le_of_le ha hab
  · have hnp : Real.exp (-(a * z)) - Real.exp (-(b * z)) ≤ 0 :=
      sub_nonpos.mpr (Real.exp_le_exp.mpr (by nlinarith))
    rw [abs_of_nonpos hnp, neg_sub, abs_of_nonneg (sub_nonneg.mpr hba), min_eq_right hba]
    exact exp_neg_mul_sub_le_of_le hb hba

private lemma laplace_betaPowerLimitMeasure_lt_one {θ α γ : ℝ} (hθ : θ ∈ Ioo 0 1)
    (hα : α ∈ Ioc 0 1) (hγ : γ ∈ Ioc 0 1) (hαγ : α / γ < 1) :
    ∫ x, Real.exp (-x) ∂(branchingBetaPowerLimitMeasure θ α γ) < 1 := by
  have h1 := integral_exp_neg_mul_branchingBetaPowerLimitMeasure hθ hα hγ hαγ zero_le_one
  simp only [one_mul, mul_one, Real.one_rpow, one_div] at h1
  rw [h1]
  have hbeta_pos : 0 < ProbabilityTheory.beta (1 - θ) (1 - α / γ) :=
    ProbabilityTheory.beta_pos (by linarith [hθ.2]) (by linarith)
  have hint_pos : 0 < ∫ u in (0 : ℝ)..1, (1 - u) ^ (-θ) * (u + 1) ^ (-α / γ) := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    have hbeta_int : IntervalIntegrable (fun u : ℝ ↦ (1 - u) ^ (-θ)) volume 0 1 := by
      have hi : IntervalIntegrable (fun u : ℝ ↦ u ^ (-θ)) volume 0 1 :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith [hθ.2] : (-1 : ℝ) < -θ)
      simpa using (hi.comp_sub_left 1).symm
    have h_int : IntegrableOn (fun u : ℝ ↦ (1 - u) ^ (-θ) * (u + 1) ^ (-α / γ))
        (Ioc 0 1) volume := by
      refine (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (hbeta_int.mul_continuousOn (ContinuousOn.rpow_const (by fun_prop) fun u hu ↦ Or.inl ?_))
      rw [uIcc_of_le zero_le_one] at hu; linarith [hu.1]
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦
        mul_nonneg (Real.rpow_nonneg (by linarith [hu.2]) _)
          (Real.rpow_nonneg (by linarith [hu.1]) _)) h_int]
    have hsub : Ioo (0 : ℝ) 1 ⊆
        Function.support (fun u : ℝ ↦ (1 - u) ^ (-θ) * (u + 1) ^ (-α / γ)) ∩ Ioc 0 1 := by
      intro u hu
      have hpos : 0 < (1 - u) ^ (-θ) * (u + 1) ^ (-α / γ) :=
        mul_pos (Real.rpow_pos_of_pos (by linarith [hu.2]) _)
          (Real.rpow_pos_of_pos (by linarith [hu.1]) _)
      exact ⟨Function.mem_support.mpr hpos.ne', ⟨hu.1, hu.2.le⟩⟩
    exact lt_of_lt_of_le (by simp) (measure_mono hsub)
  have hprod_pos : 0 < (ProbabilityTheory.beta (1 - θ) (1 - α / γ))⁻¹ *
      ∫ u in (0 : ℝ)..1, (1 - u) ^ (-θ) * (u + 1) ^ (-α / γ) :=
    mul_pos (inv_pos.mpr hbeta_pos) hint_pos
  linarith

private lemma laplace_betaPowerLimitMeasure_injective {θ α γ : ℝ} (hθ : θ ∈ Ioo 0 1)
    (hα : α ∈ Ioc 0 1) (hγ : γ ∈ Ioc 0 1) (hαγ : α / γ < 1)
    {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (heq : ∫ x, Real.exp (-(s₁ * x)) ∂(branchingBetaPowerLimitMeasure θ α γ) =
      ∫ x, Real.exp (-(s₂ * x)) ∂(branchingBetaPowerLimitMeasure θ α γ)) :
    s₁ = s₂ := by
  let L := branchingBetaPowerLimitMeasure θ α γ
  have _ : IsProbabilityMeasure L :=
    isProbabilityMeasure_branchingBetaPowerLimitMeasure hθ hα hγ hαγ
  have hae_nn : ∀ᵐ x ∂L, 0 ≤ x := by
    rw [ae_iff]
    simp only [not_le]
    exact branchingBetaPowerLimitMeasure_Iio_zero hθ hα hγ hαγ
  have hint_fn : ∀ {s : ℝ}, 0 < s → Integrable (fun x : ℝ ↦ Real.exp (-(s * x))) L := by
    intro s hs
    refine Integrable.of_bound (by fun_prop) 1 (hae_nn.mono fun x hx ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact neg_nonpos.mpr (mul_nonneg hs.le hx)
  have h_ae_zero_of_lt : ∀ {a b : ℝ}, 0 < a → a < b →
      (∫ x, Real.exp (-(a * x)) ∂L = ∫ x, Real.exp (-(b * x)) ∂L) → False := by
    intro a b ha hab heq'
    have hdiff_int : ∫ x, (Real.exp (-(a * x)) - Real.exp (-(b * x))) ∂L = 0 := by
      rw [integral_sub (hint_fn ha) (hint_fn (ha.trans hab)), heq', sub_self]
    have hdiff_nn : 0 ≤ᶠ[ae L] fun x ↦ Real.exp (-(a * x)) - Real.exp (-(b * x)) :=
      hae_nn.mono fun x hx ↦ sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))
    have hae_diff0 := (integral_eq_zero_iff_of_nonneg_ae hdiff_nn
      ((hint_fn ha).sub (hint_fn (ha.trans hab)))).mp hdiff_int
    have hae_x0 : ∀ᵐ x ∂L, x = 0 := by
      filter_upwards [hae_diff0] with x hx
      dsimp only [Pi.zero_apply] at hx
      have hexp_eq : Real.exp (-(a * x)) = Real.exp (-(b * x)) := sub_eq_zero.mp hx
      have hmul_eq : a * x = b * x := neg_inj.mp (Real.exp_injective hexp_eq)
      have hfac : (a - b) * x = 0 := by linarith
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hab.ne)
    have h1_eq : ∫ x, Real.exp (-x) ∂L = 1 := by
      have hcongr : (fun x : ℝ ↦ Real.exp (-x)) =ᶠ[ae L] fun _ ↦ (1 : ℝ) :=
        hae_x0.mono fun x hx ↦ by simp [hx]
      rw [integral_congr_ae hcongr, integral_const]
      simp
    linarith [laplace_betaPowerLimitMeasure_lt_one hθ hα hγ hαγ]
  rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
  · exact absurd heq (h_ae_zero_of_lt hs₁ hlt)
  · rfl
  · exact absurd heq.symm (h_ae_zero_of_lt hs₂ hgt)

/-- Disproof of the printed normalization $Y(t) / W(t)$ in Theorem 5.5-(i) (`main.tex:1201`):
since $W(\mu t) / W(t) \to \mu^{1/\gamma}$, normalizing by $W(t)$ instead of $W(\mu t)$ shifts
the limiting Laplace transform at $\lambda = 1$ from $1 - B(1-\theta, 1-\alpha/\gamma)^{-1}
\int_0^1 (1-u)^{-\theta}(u+1)^{-\alpha/\gamma}\,du$ to the strictly different value evaluated at
$\lambda = \mu^{1/\gamma}$ whenever $\mu \ne 1$. -/
theorem erratum_thm_5_5_i_wrong_norm_mu_ne_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure ImmigrationMark} (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (immigrationIntensity μ ν η r))
    (hμ_ne : μ ≠ 1) (hθ1 : θ < 1) (hαγ : α / γ < 1)
    (h0 : Tendsto (fun t ↦ t * r t * qZero μ ν η t) atTop (𝓝 0)) :
    ¬ Tendsto (fun t ↦ ∫ ω, Real.exp (-((immigrationBranchingCount t (N ω) : ℝ) /
        branchingScaleW ν t)) ∂(P[| {ω | 0 < immigrationBranchingCount t (N ω)}]))
      atTop (𝓝 (∫ x, Real.exp (-x) ∂(branchingBetaPowerLimitMeasure θ α γ))) := by
  have _ := hN.isProbabilityMeasure
  set lam0 : ℝ := μ ^ γ⁻¹
  have hlam0_pos : 0 < lam0 := Real.rpow_pos_of_pos h.hμ _
  have hlam0_ne : lam0 ≠ 1 := by
    intro heq
    have hpow := congrArg (fun x : ℝ ↦ x ^ γ) heq
    dsimp only [lam0] at hpow
    rw [← Real.rpow_mul h.hμ.le, inv_mul_cancel₀ h.hγ.1.ne', Real.rpow_one, Real.one_rpow] at hpow
    exact hμ_ne hpow
  have hW_rat : Tendsto (fun t ↦ branchingScaleW ν (μ * t) / branchingScaleW ν t)
      atTop (𝓝 lam0) :=
    h.isRegularlyVarying_scaleW.2 μ h.hμ
  have h_true_lim : Tendsto (fun t ↦
      ∫ ω, Real.exp (-(lam0 * ((immigrationBranchingCount t (N ω) : ℝ) /
        branchingScaleW ν (μ * t))))
        ∂(P[| {ω | 0 < immigrationBranchingCount t (N ω)}]))
      atTop (𝓝 (∫ x, Real.exp (-(lam0 * x)) ∂(branchingBetaPowerLimitMeasure θ α γ))) :=
    (h.theorem_5_5_i_laplace hN hθ1 hαγ h0 hlam0_pos.le).congr fun t ↦
      integral_congr_ae (ae_of_all _ fun _ ↦ by rw [neg_mul])
  have h_diff_zero : Tendsto (fun t ↦
      (∫ ω, Real.exp (-((immigrationBranchingCount t (N ω) : ℝ) / branchingScaleW ν t))
        ∂(P[| {ω | 0 < immigrationBranchingCount t (N ω)}])) -
      (∫ ω, Real.exp (-(lam0 * ((immigrationBranchingCount t (N ω) : ℝ) /
        branchingScaleW ν (μ * t))))
        ∂(P[| {ω | 0 < immigrationBranchingCount t (N ω)}]))) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop] at hW_rat ⊢
    intro ε hε
    obtain ⟨T, hT⟩ := hW_rat (min (lam0 / 2) (ε * (lam0 / 2) / 2))
      (lt_min (half_pos hlam0_pos) (half_pos (mul_pos hε (half_pos hlam0_pos))))
    refine ⟨max T 0, fun t ht ↦ ?_⟩
    have hdist := hT t ((le_max_left T 0).trans ht)
    rw [Real.dist_eq, lt_min_iff, abs_lt] at hdist
    let c : ℝ := branchingScaleW ν (μ * t) / branchingScaleW ν t
    have hc_pos : 0 < c := by
      have hW1 := zero_lt_one.trans_le (one_le_branchingScaleW ν (μ * t))
      have hW2 := zero_lt_one.trans_le (one_le_branchingScaleW ν t)
      exact div_pos hW1 hW2
    have hmin_ge : lam0 / 2 ≤ min c lam0 := le_min (by linarith [hdist.1.1]) (by linarith)
    let Pc := P[| {ω | 0 < immigrationBranchingCount t (N ω)}]
    have hPc_le_one : Pc.real Set.univ ≤ 1 := by
      by_cases hPA : P {ω | 0 < immigrationBranchingCount t (N ω)} = 0
      · simp [Pc, ProbabilityTheory.cond, hPA, Measure.real]
      · have _ : IsProbabilityMeasure Pc := cond_isProbabilityMeasure hPA
        simp
    have hint1 : Integrable (fun ω ↦
        Real.exp (-((immigrationBranchingCount t (N ω) : ℝ) / branchingScaleW ν t))) Pc := by
      refine Integrable.of_bound
        ((measurable_from_top.comp
          ((measurable_immigrationBranchingCount t).comp hN.measurable)).div_const
          (branchingScaleW ν t)).neg.exp.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      exact neg_nonpos.mpr (div_nonneg (Nat.cast_nonneg _)
        (zero_le_one.trans (one_le_branchingScaleW ν t)))
    have hint2 : Integrable (fun ω ↦
        Real.exp (-(lam0 * ((immigrationBranchingCount t (N ω) : ℝ) /
          branchingScaleW ν (μ * t))))) Pc := by
      refine Integrable.of_bound
        (((measurable_from_top.comp
          ((measurable_immigrationBranchingCount t).comp hN.measurable)).div_const
          (branchingScaleW ν (μ * t))).const_mul lam0).neg.exp.aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      exact neg_nonpos.mpr (mul_nonneg hlam0_pos.le (div_nonneg (Nat.cast_nonneg _)
        (zero_le_one.trans (one_le_branchingScaleW ν (μ * t)))))
    rw [Real.dist_eq, sub_zero, ← integral_sub hint1 hint2]
    calc |∫ ω, (Real.exp (-((immigrationBranchingCount t (N ω) : ℝ) / branchingScaleW ν t)) -
            Real.exp (-(lam0 * ((immigrationBranchingCount t (N ω) : ℝ) /
              branchingScaleW ν (μ * t))))) ∂Pc|
        ≤ ∫ ω, |Real.exp (-((immigrationBranchingCount t (N ω) : ℝ) / branchingScaleW ν t)) -
            Real.exp (-(lam0 * ((immigrationBranchingCount t (N ω) : ℝ) /
              branchingScaleW ν (μ * t))))| ∂Pc := abs_integral_le_integral_abs
      _ ≤ ∫ _ : Ω, |c - lam0| * (min c lam0)⁻¹ ∂Pc := by
          refine integral_mono (hint1.sub hint2).abs (integrable_const _) fun ω ↦ ?_
          have hW_ne : branchingScaleW ν (μ * t) ≠ 0 :=
            (zero_lt_one.trans_le (one_le_branchingScaleW ν (μ * t))).ne'
          have hrew : (immigrationBranchingCount t (N ω) : ℝ) / branchingScaleW ν t =
              c * ((immigrationBranchingCount t (N ω) : ℝ) / branchingScaleW ν (μ * t)) := by
            dsimp only [c]; field_simp [hW_ne]
          rw [hrew]
          exact abs_exp_neg_mul_sub_le hc_pos hlam0_pos
            (div_nonneg (Nat.cast_nonneg _)
              (zero_le_one.trans (one_le_branchingScaleW ν (μ * t))))
      _ = (|c - lam0| * (min c lam0)⁻¹) * Pc.real Set.univ := by
          simp [mul_comm]
      _ ≤ (|c - lam0| * (lam0 / 2)⁻¹) * 1 := by
          refine mul_le_mul
            (mul_le_mul_of_nonneg_left (inv_anti₀ (half_pos hlam0_pos) hmin_ge) (abs_nonneg _))
            hPc_le_one ENNReal.toReal_nonneg
            (mul_nonneg (abs_nonneg _) (inv_nonneg.mpr (half_pos hlam0_pos).le))
      _ < (ε * (lam0 / 2) / 2) * (lam0 / 2)⁻¹ := by
          rw [mul_one]
          exact mul_lt_mul_of_pos_right hdist.2 (inv_pos.mpr (half_pos hlam0_pos))
      _ = ε / 2 := by field_simp [(half_pos hlam0_pos).ne']
      _ < ε := half_lt_self hε
  have h_wrong_lim : Tendsto (fun t ↦
      ∫ ω, Real.exp (-((immigrationBranchingCount t (N ω) : ℝ) / branchingScaleW ν t))
        ∂(P[| {ω | 0 < immigrationBranchingCount t (N ω)}]))
      atTop (𝓝 (∫ x, Real.exp (-(lam0 * x)) ∂(branchingBetaPowerLimitMeasure θ α γ))) := by
    have hsum := h_diff_zero.add h_true_lim
    rw [zero_add] at hsum
    exact hsum.congr fun t ↦ sub_add_cancel _ _
  intro hlim
  have heq := tendsto_nhds_unique hlim h_wrong_lim
  have heq1 : ∫ x, Real.exp (-(1 * x)) ∂(branchingBetaPowerLimitMeasure θ α γ) =
      ∫ x, Real.exp (-(lam0 * x)) ∂(branchingBetaPowerLimitMeasure θ α γ) := by
    simpa only [one_mul] using heq
  exact hlam0_ne (laplace_betaPowerLimitMeasure_injective ⟨h.hθ, hθ1⟩ h.hα h.hγ hαγ
    zero_lt_one hlam0_pos heq1).symm

/-! ### 4. Theorem 5.5-(ii): Positive Printed Exponent $1 - \theta$ vs $-\alpha / \gamma$ -/

/-- Counterexample to the printed Laplace transform formula for $D_2$ in Theorem 5.5-(ii)
(`main.tex:1220,1278`): with exponent $1 - \theta > 0$ instead of $-\alpha / \gamma < 0$, the
printed formula
$1 - \frac{1 - \exp(-K \lambda^\alpha \int_0^1 (1-u)^{-\theta} (u \lambda^\gamma +
1)^{1-\theta}\,du)}{1 - \exp(-K B(\theta, 1-\theta))}$ takes negative values for large $\lambda$.
Specifically, on the $\theta + \alpha / \gamma = 1$ boundary with $\theta = 1/2$, $\alpha = 1/4$,
$\gamma = 1/2$, $K = 1$, and $\lambda = 16$, the printed integral is at least $4 > \pi =
B(1/2, 1/2)$, making the printed Laplace transform strictly negative. -/
theorem erratum_thm_5_5_ii_printed_exponent_negative :
    let θ : ℝ := 1 / 2
    let α : ℝ := 1 / 4
    let γ : ℝ := 1 / 2
    let K : ℝ := 1
    let lam : ℝ := 16
    let printedI := K * lam ^ α * ∫ u in (0 : ℝ)..1, (1 - u) ^ (-θ) * (u * lam ^ γ + 1) ^ (1 - θ)
    let printedLaplace :=
      1 - (1 - Real.exp (-printedI)) / (1 - Real.exp (-(K * ProbabilityTheory.beta θ (1 - θ))))
    printedLaplace < 0 := by
  dsimp only
  have h16_quarter : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
    calc (16 : ℝ) ^ (1 / 4 : ℝ) = ((2 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by norm_num
      _ = 2 := by rw [← Real.rpow_mul (by norm_num)]; norm_num
  have h16_half : (16 : ℝ) ^ (1 / 2 : ℝ) = 4 := by
    calc (16 : ℝ) ^ (1 / 2 : ℝ) = ((4 : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by norm_num
      _ = 4 := by rw [← Real.rpow_mul (by norm_num)]; norm_num
  have h_beta_pi : ProbabilityTheory.beta (1 / 2 : ℝ) (1 - 1 / 2) = Real.pi := by
    dsimp only [ProbabilityTheory.beta]
    norm_num
    rw [Real.Gamma_one_half_eq, Real.mul_self_sqrt Real.pi_pos.le]
  have h_base_int : ∫ u in (0 : ℝ)..1, (1 - u) ^ (-(1 / 2 : ℝ)) = 2 := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) (1 : ℝ) (a := (0 : ℝ)) (b := 1)
    simp only [sub_zero, sub_self] at hcomp
    rw [hcomp, integral_rpow (Or.inl (by norm_num))]
    norm_num
  have h_int_ge : 2 ≤ ∫ u in (0 : ℝ)..1,
      (1 - u) ^ (-(1 / 2 : ℝ)) * (u * (16 : ℝ) ^ (1 / 2 : ℝ) + 1) ^ (1 - (1 / 2 : ℝ)) := by
    rw [h16_half]
    calc (2 : ℝ) = ∫ u in (0 : ℝ)..1, (1 - u) ^ (-(1 / 2 : ℝ)) := h_base_int.symm
      _ ≤ ∫ u in (0 : ℝ)..1,
            (1 - u) ^ (-(1 / 2 : ℝ)) * (u * 4 + 1) ^ (1 - (1 / 2 : ℝ)) := by
          have hint1 : IntervalIntegrable (fun u : ℝ ↦ (1 - u) ^ (-(1 / 2 : ℝ))) volume 0 1 := by
            have h1 : IntervalIntegrable (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) volume 0 1 :=
              intervalIntegral.intervalIntegrable_rpow' (by norm_num)
            simpa using (h1.comp_sub_left 1).symm
          have hint2 : IntervalIntegrable (fun u : ℝ ↦
              (1 - u) ^ (-(1 / 2 : ℝ)) * (u * 4 + 1) ^ (1 - (1 / 2 : ℝ))) volume 0 1 := by
            refine hint1.mul_continuousOn
              (ContinuousOn.rpow_const (by fun_prop) fun u hu ↦ Or.inl ?_)
            rw [uIcc_of_le zero_le_one] at hu; linarith [hu.1]
          refine intervalIntegral.integral_mono_on zero_le_one hint1 hint2 fun u hu ↦ ?_
          have h1u : 0 ≤ 1 - u := by linarith [hu.2]
          have hfac : 1 ≤ (u * 4 + 1) ^ (1 - (1 / 2 : ℝ)) :=
            Real.one_le_rpow (by linarith [hu.1]) (by norm_num)
          simpa using mul_le_mul_of_nonneg_left hfac (Real.rpow_nonneg h1u _)
  rw [h16_quarter, h_beta_pi, one_mul, one_mul]
  have hI_gt_pi : Real.pi <
      2 * ∫ u in (0 : ℝ)..1,
        (1 - u) ^ (-(1 / 2 : ℝ)) * (u * (16 : ℝ) ^ (1 / 2 : ℝ) + 1) ^ (1 - (1 / 2 : ℝ)) := by
    linarith [Real.pi_lt_four]
  have hden_pos : 0 < 1 - Real.exp (-Real.pi) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr Real.pi_pos))
  have hnum_gt : 1 - Real.exp (-Real.pi) <
      1 - Real.exp (-(2 * ∫ u in (0 : ℝ)..1,
        (1 - u) ^ (-(1 / 2 : ℝ)) * (u * (16 : ℝ) ^ (1 / 2 : ℝ) + 1) ^ (1 - (1 / 2 : ℝ)))) := by
    linarith [Real.exp_lt_exp.mpr (neg_lt_neg hI_gt_pi)]
  have hdiv_gt : 1 < (1 - Real.exp (-(2 * ∫ u in (0 : ℝ)..1,
      (1 - u) ^ (-(1 / 2 : ℝ)) * (u * (16 : ℝ) ^ (1 / 2 : ℝ) + 1) ^ (1 - (1 / 2 : ℝ))))) /
      (1 - Real.exp (-Real.pi)) :=
    (one_lt_div hden_pos).mpr hnum_gt
  linarith

/-! ### 5. Theorem 5.5-(iii): $\overleftarrow{\Psi}(W(t))$ vs $\overleftarrow{\Psi}(R(t))$ -/

/-- Counterexample showing why $\overleftarrow{\Psi}(W(t))$ in Theorem 5.5-(iii) (`main.tex:1225`)
cannot replace $\overleftarrow{\Psi}(R(t))$: along any critical model with $0 < \theta < 1$,
$W(t)$ is regularly varying of index $1 / \gamma$ while $R(t)$ is regularly varying of index
$1 - \theta$, so $\overleftarrow{\Psi}(W(t))$ is regularly varying of index $1 / (\gamma \alpha)$
whereas the true normalization $\overleftarrow{\Psi}(R(t))$ is regularly varying of index
$(1 - \theta) / \alpha \ne 1 / (\gamma \alpha)$ whenever $\theta + 1 / \gamma \ne 1$ (e.g.
throughout $\theta + 1 / \gamma < 1$, which lies inside $\theta + \alpha / \gamma < 1$). -/
theorem erratum_thm_5_5_iii_psiInv_W_vs_R (h : IsCriticalMBPNPI μ ν η r γ α θ L l LR)
    (hθ1 : θ < 1) (hneq : θ + 1 / γ ≠ 1) :
    IsRegularlyVarying (fun t ↦ immigrantScalePsiInv η (branchingScaleW ν t))
      (1 / (γ * α)) ∧
    IsRegularlyVarying (fun t ↦ immigrantScalePsiInv η (∫ u in (0 : ℝ)..t, r u))
      ((1 - θ) / α) ∧
    (1 / (γ * α) ≠ (1 - θ) / α) := by
  refine ⟨?_, (h.comment_5_5_normalizing_indices).2.1 hθ1, ?_⟩
  · let W_ext : ℝ → ℝ := fun t ↦ if 0 ≤ t then branchingScaleW ν t else 0
    have hW_rv : IsRegularlyVarying W_ext (1 / γ) := by
      rw [one_div]
      exact h.isRegularlyVarying_scaleW.congr
        ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦ (ite_eq_left ht).symm)
    have hW_top : Tendsto W_ext atTop atTop :=
      h.tendsto_scaleW_atTop.congr'
        ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦ (ite_eq_left ht).symm)
    let g : ℝ → ℝ := fun t ↦ immigrantScalePsiInv η (W_ext t)
    have hPsi_inv := h.isAsymptoticInverseAtTop_immigrantScalePsiInv
    have hg_top : Tendsto g atTop atTop := hPsi_inv.1.comp hW_top
    have hPsi_g := hPsi_inv.2.comp_tendsto hW_top
    have hg_rv : IsRegularlyVarying g (1 / (γ * α)) := by
      refine ⟨hg_top.eventually (eventually_gt_atTop 0), fun c hc ↦ ?_⟩
      let p : ℝ := c ^ (1 / (γ * α))
      have hp_pos : 0 < p := Real.rpow_pos_of_pos hc _
      have h2 : (fun t ↦ immigrantScalePsi η (p * g t)) ~[atTop]
          (fun t ↦ c ^ (1 / γ) * W_ext t) := by
        have h2a : (fun t ↦ immigrantScalePsi η (p * g t)) ~[atTop]
            (fun t ↦ p ^ α * immigrantScalePsi η (g t)) := by
          refine (isEquivalent_iff_tendsto_one ?_).mpr ?_
          · filter_upwards [hg_top.eventually h.isRegularlyVarying_immigrantScalePsi.1]
              with t ht
            exact mul_ne_zero (Real.rpow_pos_of_pos hp_pos _).ne' ht.ne'
          · have hlim :=
              ((h.isRegularlyVarying_immigrantScalePsi.2 p hp_pos).comp hg_top).div_const (p ^ α)
            rw [div_self (Real.rpow_pos_of_pos hp_pos _).ne'] at hlim
            refine hlim.congr fun t ↦ ?_
            dsimp only [Pi.div_apply, Function.comp_apply]
            rw [div_div, mul_comm (immigrantScalePsi η (g t))]
        rw [show p ^ α = c ^ (1 / γ) by
          dsimp only [p]; rw [← Real.rpow_mul hc.le]
          congr 1; field_simp [h.hα.1.ne', h.hγ.1.ne']] at h2a
        exact h2a.trans ((IsEquivalent.refl (u := fun _ ↦ c ^ (1 / γ))).mul hPsi_g)
      have hW_c : (fun t ↦ W_ext (c * t)) ~[atTop] (fun t ↦ c ^ (1 / γ) * W_ext t) := by
        refine (isEquivalent_iff_tendsto_one ?_).mpr ?_
        · filter_upwards [hW_rv.1] with t ht
          exact mul_ne_zero (Real.rpow_pos_of_pos hc _).ne' ht.ne'
        · have hlim := (hW_rv.2 c hc).div_const (c ^ (1 / γ))
          rw [div_self (Real.rpow_pos_of_pos hc _).ne'] at hlim
          refine hlim.congr fun t ↦ ?_
          dsimp only [Pi.div_apply]; rw [div_div, mul_comm (W_ext t)]
      have heq := h.isRegularlyVarying_immigrantScalePsi.isEquivalent_of_comp_isEquivalent
        h.monotone_immigrantScalePsi.measurable h.hα.1.ne'
        (hg_top.comp (tendsto_id.const_mul_atTop hc)) (hg_top.const_mul_atTop hp_pos)
        (((hPsi_g.comp_tendsto (tendsto_id.const_mul_atTop hc)).trans hW_c).trans h2.symm)
      have h_lim := ((isEquivalent_iff_tendsto_one ((hg_top.eventually (eventually_gt_atTop 0)).mono
        fun _ ht ↦ mul_ne_zero hp_pos.ne' ht.ne')).mp heq).const_mul p
      rw [mul_one] at h_lim
      exact h_lim.congr fun _ ↦ by
        dsimp only [Pi.div_apply, Function.comp_apply, id_eq]; field_simp [hp_pos.ne']
    exact hg_rv.congr ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦ by
      dsimp only [g, W_ext]; rw [ite_eq_left ht])
  · intro heq
    have h1 : 1 / γ = 1 - θ := by
      have hmul := congrArg (fun x : ℝ ↦ x * α) heq
      rw [div_mul_cancel₀ _ h.hα.1.ne'] at hmul
      calc 1 / γ = (1 / (γ * α)) * α := by field_simp [h.hγ.1.ne', h.hα.1.ne']
        _ = 1 - θ := hmul
    exact hneq (by linarith)

end Papers.arxiv_2501_03270
