module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladislav V. Kravchenko, "Spectral
   parameter power series for Zakharov-Shabat direct and inverse scattering problems",
   arXiv:2505.02169 (v1), https://arxiv.org/abs/2505.02169, DOI:
   https://doi.org/10.1002/mma.11205. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_02169.SchrodingerSPPS

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Abel Second Solution Asymptotics, `L¹` Integrability, and Wronskian Identities

This module establishes the analytic foundations for the right Abel recurrent integration
procedure `(481)–(520)` from Section 3.2 of Vladislav V. Kravchenko, *Spectral parameter power
series for Zakharov-Shabat direct and inverse scattering problems* (`arXiv:2505.02169v1`), under
standard Lean axioms:

- Carathéodory Schrödinger solution `isSchrodingerSol_abelSecondRight` and Wronskian normalization
  `e₀ η' - e₀' η = 1` (`wronskian_jostRight_abelSecondRight`);
- `L¹(x, ∞)` integrability and asymptotic behavior of `(e₀ e^{-t/2})'` and `(η e^{-t/2})'`
  (`tendsto_jostRight_mul_exp_neg_half`, `integrableOn_deriv_jostRight_mul_exp_neg`,
  `tendsto_abelSecondRight_mul_exp_neg`, `tendsto_deriv_abelSecondRight_mul_exp_neg`,
  `integrableOn_deriv_abelSecondRight_mul_exp_neg`);
- The half-line Wronskian integral identity `wronskian_factor_eq_integral` linking any bounded
  exponentially normalized `i/2` solution to `ODE.jostRight Q (cayleyDiskToUpper z)`.
-/

public section

namespace Papers.arxiv_2505_02169

open MeasureTheory Filter Set Complex intervalIntegral
open scoped ENNReal Topology

/-! ### 1. Analytic helpers: AC integration by parts, Wronskian FTC, and Tonelli bounds -/

private lemma ac_integration_by_parts_of_le {f g f' g' : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hf_cont : ContinuousOn f (Icc a b)) (hg_cont : ContinuousOn g (Icc a b))
    (hf' : IntervalIntegrable f' volume a b) (hg' : IntervalIntegrable g' volume a b)
    (hf_ftc : ∀ t ∈ Icc a b, f t - f a = ∫ s in a..t, f' s)
    (hg_ftc : ∀ t ∈ Icc a b, g t - g a = ∫ s in a..t, g' s) :
    f b * g b - f a * g a = ∫ t in a..b, (f t * g' t + f' t * g t) := by
  let μ : Measure ℝ := volume.restrict (Ioc a b)
  let K : ℝ × ℝ → ℂ := ({p : ℝ × ℝ | p.1 ≤ p.2}).indicator fun p ↦ f' p.1 * g' p.2
  have hK_int : Integrable K (μ.prod μ) :=
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hf').mul_prod
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hg')).indicator
      (isClosed_le continuous_fst continuous_snd).measurableSet
  have hfub := (integral_prod K hK_int).symm.trans (integral_prod_symm K hK_int)
  have hucc : uIcc a b ⊆ Icc a b := (uIcc_of_le hab).subset
  have hL : (∫ s, ∫ t, K (s, t) ∂μ ∂μ) = (f b - f a) * g b - ∫ s in a..b, f' s * g s := by
    have hrow : ∀ s ∈ Ioc a b, (∫ t, K (s, t) ∂μ) = f' s * (g b - g s) := fun s hs ↦ by
      have hg_diff : ∫ t in s..b, g' t = g b - g s := by
        have ha := intervalIntegral.integral_add_adjacent_intervals
          (hg'.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc.mpr (.inl ⟨hs.1.le, hs.2⟩))))
          (hg'.mono_set (uIcc_subset_uIcc (mem_uIcc.mpr (.inl ⟨hs.1.le, hs.2⟩)) right_mem_uIcc))
        linear_combination ha - hg_ftc b ⟨hab, le_rfl⟩ + hg_ftc s ⟨hs.1.le, hs.2⟩
      rw [show (fun t ↦ K (s, t)) = (Ici s).indicator fun t ↦ f' s * g' t from
          funext fun t ↦ by by_cases hts : s ≤ t <;> simp [K, hts],
        setIntegral_indicator measurableSet_Ici,
        show Ioc a b ∩ Ici s = Icc s b from Set.ext fun t ↦
          ⟨fun ⟨⟨_, h2⟩, hts⟩ ↦ ⟨hts, h2⟩, fun ⟨hts, h2⟩ ↦ ⟨⟨hs.1.trans_le hts, h2⟩, hts⟩⟩,
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs.2,
        intervalIntegral.integral_const_mul, hg_diff]
    rw [setIntegral_congr_fun measurableSet_Ioc hrow, ← intervalIntegral.integral_of_le hab,
      show (fun s ↦ f' s * (g b - g s)) = fun s ↦ f' s * g b - f' s * g s from
        funext fun _ ↦ by ring, intervalIntegral.integral_sub (hf'.mul_const _)
        (hf'.mul_continuousOn (hg_cont.mono hucc)),
      intervalIntegral.integral_mul_const, ← hf_ftc b ⟨hab, le_rfl⟩]
  have hR : (∫ t, ∫ s, K (s, t) ∂μ ∂μ) = (∫ t in a..b, f t * g' t) - f a * (g b - g a) := by
    have hcol : ∀ t ∈ Ioc a b, (∫ s, K (s, t) ∂μ) = (f t - f a) * g' t := fun t ht ↦ by
      rw [show (fun s ↦ K (s, t)) = (Iic t).indicator fun s ↦ f' s * g' t from
          funext fun s ↦ by by_cases hts : s ≤ t <;> simp [K, hts],
        setIntegral_indicator measurableSet_Iic,
        show Ioc a b ∩ Iic t = Ioc a t from Set.ext fun s ↦
          ⟨fun ⟨⟨h1, _⟩, hts⟩ ↦ ⟨h1, hts⟩, fun ⟨h1, hts⟩ ↦ ⟨⟨h1, hts.trans ht.2⟩, hts⟩⟩,
        ← intervalIntegral.integral_of_le ht.1.le, intervalIntegral.integral_mul_const,
        ← hf_ftc t ⟨ht.1.le, ht.2⟩]
    rw [setIntegral_congr_fun measurableSet_Ioc hcol, ← intervalIntegral.integral_of_le hab,
      show (fun t ↦ (f t - f a) * g' t) = fun t ↦ f t * g' t - f a * g' t from
        funext fun _ ↦ by ring, intervalIntegral.integral_sub
        (hg'.continuousOn_mul (hf_cont.mono hucc)) (hg'.const_mul _),
      intervalIntegral.integral_const_mul, ← hg_ftc b ⟨hab, le_rfl⟩]
  rw [hL, hR] at hfub
  rw [intervalIntegral.integral_add
    (hg'.continuousOn_mul (hf_cont.mono hucc)) (hf'.mul_continuousOn (hg_cont.mono hucc))]
  linear_combination hfub

private lemma ftc_sub {f f' : ℝ → ℂ} (hf : ∀ s, HasDerivAt f (f' s) s) (hf' : Continuous f')
    (a b : ℝ) : f b - f a = ∫ s in a..b, f' s :=
  (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hf s)
    (hf'.intervalIntegrable a b)).symm

private lemma wronskian_sub_eq_integral {f g f'' g'' : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hf1 : Differentiable ℝ f) (hf2 : Continuous (deriv f))
    (hg1 : Differentiable ℝ g) (hg2 : Continuous (deriv g))
    (hf'' : IntervalIntegrable f'' volume a b) (hg'' : IntervalIntegrable g'' volume a b)
    (hf_ftc : ∀ t ∈ Icc a b, deriv f t - deriv f a = ∫ s in a..t, f'' s)
    (hg_ftc : ∀ t ∈ Icc a b, deriv g t - deriv g a = ∫ s in a..t, g'' s) :
    (f b * deriv g b - deriv f b * g b) - (f a * deriv g a - deriv f a * g a) =
      ∫ t in a..b, (f t * g'' t - f'' t * g t) := by
  have h1 := ac_integration_by_parts_of_le hab hf1.continuous.continuousOn hg2.continuousOn
    (hf2.intervalIntegrable a b) hg'' (fun t _ ↦ ftc_sub (fun s ↦ (hf1 s).hasDerivAt) hf2 a t)
    hg_ftc
  have h2 := ac_integration_by_parts_of_le hab hf2.continuousOn hg1.continuous.continuousOn
    hf'' (hg2.intervalIntegrable a b) hf_ftc
    (fun t _ ↦ ftc_sub (fun s ↦ (hg1 s).hasDerivAt) hg2 a t)
  have hdm : IntervalIntegrable (fun t ↦ deriv f t * deriv g t) volume a b :=
    (hf2.mul hg2).intervalIntegrable a b
  rw [show (f b * deriv g b - deriv f b * g b) - (f a * deriv g a - deriv f a * g a) =
      (f b * deriv g b - f a * deriv g a) - (deriv f b * g b - deriv f a * g a) by ring, h1, h2,
    ← intervalIntegral.integral_sub ((hg''.continuousOn_mul hf1.continuous.continuousOn).add hdm)
      (hdm.add (hf''.mul_continuousOn hg1.continuous.continuousOn))]
  exact intervalIntegral.integral_congr fun t _ ↦ by ring

private lemma schrodinger_rhs_intervalIntegrable {Q : ℝ → ℂ} (hQ : ODE.IsFaddeevPotential Q)
    (c : ℂ) {f : ℝ → ℂ} (hf : Continuous f) (a b : ℝ) :
    IntervalIntegrable (fun t ↦ (Q t - c) * f t) volume a b :=
  intervalIntegrable_iff.mpr ((((hQ.integrable.locallyIntegrable.sub
    (continuous_const : Continuous fun _ : ℝ ↦ c).locallyIntegrable).mul_continuous
    hf).integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)

private lemma hasDerivAt_cexp_mul (c : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (c * (s : ℂ))) (c * Complex.exp (c * (t : ℂ))) t := by
  simpa [mul_comm] using (by simpa using Complex.ofRealCLM.hasDerivAt.const_mul c :
    HasDerivAt (fun s : ℝ ↦ c * (s : ℂ)) c t).cexp

private lemma hasDerivAt_cexp_neg_div_two (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (-(s : ℂ) / 2))
      (-(1 / 2 : ℂ) * Complex.exp (-(t : ℂ) / 2)) t := by
  rw [show (fun s : ℝ ↦ Complex.exp (-(s : ℂ) / 2)) =
      fun s : ℝ ↦ Complex.exp (-(1 / 2 : ℂ) * (s : ℂ)) from funext fun s ↦ by ring_nf]
  exact (hasDerivAt_cexp_mul (-(1 / 2 : ℂ)) t).congr_deriv (by ring_nf)

private lemma hasDerivAt_cexp_div_two (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp ((s : ℂ) / 2))
      ((1 / 2 : ℂ) * Complex.exp ((t : ℂ) / 2)) t := by
  rw [show (fun s : ℝ ↦ Complex.exp ((s : ℂ) / 2)) =
      fun s : ℝ ↦ Complex.exp ((1 / 2 : ℂ) * (s : ℂ)) from funext fun s ↦ by ring_nf]
  exact (hasDerivAt_cexp_mul (1 / 2 : ℂ) t).congr_deriv (by ring_nf)

private lemma hasDerivAt_cexp_neg (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (-(s : ℂ))) (-Complex.exp (-(t : ℂ))) t := by
  simpa using (hasDerivAt_cexp_mul (-1 : ℂ) t).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ by simp)

private lemma intervalIntegral_exp_mul_sol_comb {Q : ℝ → ℂ} (hQ : ODE.IsFaddeevPotential Q)
    {ρ : ℂ} {u : ℝ → ℂ} (hu : ODE.IsSchrodingerSol Q ρ u) (c α : ℂ) {a b : ℝ} (hab : a ≤ b) :
    Complex.exp (c * (b : ℂ)) * (deriv u b + α * u b) -
      Complex.exp (c * (a : ℂ)) * (deriv u a + α * u a) =
      ∫ t in a..b, Complex.exp (c * (t : ℂ)) *
        ((Q t - ρ ^ 2 + c * α) * u t + (c + α) * deriv u t) := by
  obtain ⟨hu1, hu2, hu_sol⟩ := ODE.isSchrodingerSol_iff.mp hu
  let q : ℝ → ℂ := fun t ↦ Complex.exp (c * (t : ℂ))
  have h1 := fun x y ↦ schrodinger_rhs_intervalIntegrable hQ (ρ ^ 2) hu1.continuous x y
  have h2 := fun x y ↦ (hu2.const_mul α).intervalIntegrable (μ := volume) x y
  have hibp := ac_integration_by_parts_of_le hab (by fun_prop : Continuous q).continuousOn
    (hu2.add (continuous_const.mul hu1.continuous)).continuousOn
    ((by fun_prop : Continuous fun t ↦ c * q t).intervalIntegrable a b) ((h1 a b).add (h2 a b))
    (fun t _ ↦ ftc_sub (hasDerivAt_cexp_mul c) (by fun_prop) a t)
    (fun t _ ↦ by
      change (deriv u t + α * u t) - (deriv u a + α * u a) = _
      rw [show (deriv u t + α * u t) - (deriv u a + α * u a) =
          (deriv u t - deriv u a) + α * (u t - u a) by ring,
        hu_sol a t, ftc_sub (fun s ↦ (hu1 s).hasDerivAt) hu2 a t,
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (h1 a t) (h2 a t)])
  exact hibp.trans (intervalIntegral.integral_congr fun t _ ↦ by dsimp [q]; ring)

private lemma tendsto_cexp_neg_atTop :
    Tendsto (fun b : ℝ ↦ Complex.exp (-(b : ℂ))) atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr <| (Real.tendsto_exp_atBot.comp
    tendsto_neg_atTop_atBot).congr fun b ↦ by simp [Complex.norm_exp]

private lemma bounded_on_Ici_of_continuous_tendsto {f : ℝ → ℂ} {c : ℂ} (hf : Continuous f)
    (ht : Tendsto f atTop (𝓝 c)) (a : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ a, ‖f t‖ ≤ C := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    ((tendsto_iff_norm_sub_tendsto_zero.mp ht).eventually (gt_mem_nhds one_pos))
  obtain ⟨t₀, _, ht₀⟩ := (isCompact_Icc (a := a) (b := max a T)).exists_isMaxOn
    ⟨a, left_mem_Icc.mpr (le_max_left _ _)⟩ hf.norm.continuousOn
  refine ⟨max ‖f t₀‖ (‖c‖ + 1), (norm_nonneg _).trans (le_max_left _ _), fun t ht_a ↦ ?_⟩
  rcases le_or_gt t (max a T) with hle | hgt
  · exact (ht₀ ⟨ht_a, hle⟩).trans (le_max_left _ _)
  · have h1 := norm_add_le (f t - c) c; rw [sub_add_cancel] at h1
    exact (h1.trans (by linarith [hT t ((le_max_right a T).trans hgt.le)])).trans
      (le_max_right _ _)

private lemma integrableOn_cexp_neg_Ioi (a : ℝ) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-(t : ℂ))) (Ioi a) volume :=
  (by simpa [neg_one_mul] using integrableOn_exp_mul_Ioi (a := -1) (by norm_num : (-1 : ℝ) < 0) a :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Ioi a) volume).mono' (by fun_prop)
    (Eventually.of_forall fun t ↦ le_of_eq <| by
      rw [Complex.norm_exp, show (-(t : ℂ)).re = -t by simp])

private lemma continuous_mul_integrableOn_Ioi {f g : ℝ → ℂ} {a : ℝ} {c : ℂ}
    (hf : Continuous f) (ht : Tendsto f atTop (𝓝 c)) (hg : IntegrableOn g (Ioi a) volume) :
    IntegrableOn (fun t ↦ f t * g t) (Ioi a) volume := by
  obtain ⟨C, _, hC⟩ := bounded_on_Ici_of_continuous_tendsto hf ht a
  exact (hg.norm.const_mul C).mono' (hf.aestronglyMeasurable.restrict.mul hg.aestronglyMeasurable)
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht_m ↦ by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC t (mem_Ioi.mp ht_m).le) (norm_nonneg _))

private lemma lintegral_exp_sub_le_one_left (c t : ℝ) :
    (∫⁻ a in Ioi c, if a ≤ t then ENNReal.ofReal (Real.exp (a - t)) else 0) ≤ 1 := by
  rcases le_or_gt t c with htc | hct
  · simp [setLIntegral_congr_fun measurableSet_Ioi fun a ha ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (htc.trans_lt (mem_Ioi.mp ha)))]
  have hcont : Continuous (fun a : ℝ ↦ Real.exp (a - t)) :=
    Real.continuous_exp.comp (continuous_id.sub continuous_const)
  have hle : (∫⁻ a in Ioi c, if a ≤ t then ENNReal.ofReal (Real.exp (a - t)) else 0) ≤
      ∫⁻ a in Ioi c, (Ioc c t).indicator (fun a ↦ ENNReal.ofReal (Real.exp (a - t))) a :=
    setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall fun a ha ↦ by
      by_cases hat : a ≤ t
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hat h,
          indicator_of_mem (mem_Ioc.mpr ⟨mem_Ioi.mp ha, hat⟩)]
      · simp [hat])
  have hval : ∫ a in c..t, Real.exp (a - t) = 1 - Real.exp (c - t) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun a _ ↦ by
      simpa using (hasDerivAt_id a |>.sub_const t).exp) (hcont.intervalIntegrable c t)]; simp
  refine hle.trans ?_
  rw [setLIntegral_indicator measurableSet_Ioc, inter_eq_left.mpr Ioc_subset_Ioi_self,
    ← ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Ioc
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le),
    ← intervalIntegral.integral_of_le hct.le, hval, ENNReal.ofReal_le_one]
  linarith [Real.exp_pos (c - t)]

private lemma lintegral_exp_sub_le_one_right (c s : ℝ) :
    (∫⁻ t in Ioi c, if s ≤ t then ENNReal.ofReal (Real.exp (-(t - s))) else 0) ≤ 1 := by
  have hle : (∫⁻ t in Ioi c, if s ≤ t then ENNReal.ofReal (Real.exp (-(t - s))) else 0) ≤
      ∫⁻ t in Ioi c, (Ici s).indicator (fun t ↦ ENNReal.ofReal (Real.exp (-(t - s)))) t :=
    lintegral_mono fun t ↦ by by_cases hst : s ≤ t <;> simp [hst]
  have hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-(t - s))) (Ioi s) volume :=
    ((integrableOn_exp_mul_Ioi (a := -1) (by norm_num : (-1 : ℝ) < 0) s).const_mul
      (Real.exp s)).congr (Eventually.of_forall fun t ↦ by
        dsimp only; rw [← Real.exp_add]; congr 1; ring)
  refine hle.trans ?_
  rw [setLIntegral_indicator measurableSet_Ici]
  refine (lintegral_mono_set inter_subset_left).trans_eq ?_
  rw [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm,
    ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le),
    show (fun t : ℝ ↦ Real.exp (-(t - s))) = fun t ↦ Real.exp s * Real.exp (-1 * t) from
      funext fun t ↦ by rw [← Real.exp_add]; congr 1; ring,
    MeasureTheory.integral_const_mul,
    integral_exp_mul_Ioi (a := -1) (by norm_num : (-1 : ℝ) < 0) s]
  simp [← Real.exp_add]

private lemma integrableOn_of_le_lintegral_exp_kernel {f : ℝ → ℂ} {g : ℝ → ℝ≥0∞} {c M : ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi c)))
    (K : ℝ × ℝ → ℝ≥0∞) (hK : Measurable K)
    (hcol : ∀ y ∈ Ioi c, (∫⁻ x in Ioi c, K (x, y)) ≤ g y) (hg_fin : (∫⁻ y in Ioi c, g y) < ⊤)
    (hbound : ∀ x ∈ Ioi c, ‖f x‖ₑ ≤ ENNReal.ofReal M * ∫⁻ y in Ioi c, K (x, y)) :
    IntegrableOn f (Ioi c) volume := by
  let μ : Measure ℝ := volume.restrict (Ioi c)
  have h1 : (∫⁻ x in Ioi c, ‖f x‖ₑ) ≤ ENNReal.ofReal M * ∫⁻ x, (∫⁻ y, K (x, y) ∂μ) ∂μ := by
    rw [← lintegral_const_mul _ hK.lintegral_prod_right']
    exact setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall hbound)
  refine ⟨hf_meas, h1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)⟩
  calc ∫⁻ x, (∫⁻ y, K (x, y) ∂μ) ∂μ
      = ∫⁻ p : ℝ × ℝ, K p ∂(μ.prod μ) := (lintegral_prod (μ := μ) (ν := μ) K hK.aemeasurable).symm
    _ = ∫⁻ y, (∫⁻ x, K (x, y) ∂μ) ∂μ := lintegral_prod_symm' K hK
    _ ≤ ∫⁻ y in Ioi c, g y := setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall hcol)
    _ < ⊤ := hg_fin

private lemma measurable_exp_ker_le :
    Measurable (fun p : ℝ × ℝ ↦
      if p.1 ≤ p.2 then ENNReal.ofReal (Real.exp (-(p.2 - p.1))) else 0) :=
  Measurable.ite (measurableSet_le measurable_fst measurable_snd)
    (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (measurable_snd.sub measurable_fst).neg)) measurable_const

private lemma integrableOn_of_le_lintegral_exp_right {f : ℝ → ℂ} {g : ℝ → ℝ≥0∞} (c M : ℝ)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi c))) (hg_meas : Measurable g)
    (hg_fin : (∫⁻ t in Ioi c, g t) < ⊤)
    (hbound : ∀ a ∈ Ioi c, ‖f a‖ₑ ≤ ENNReal.ofReal M * ∫⁻ t in Ioi c,
      (if a ≤ t then ENNReal.ofReal (Real.exp (-(t - a))) else 0) * g t) :
    IntegrableOn f (Ioi c) volume := by
  refine integrableOn_of_le_lintegral_exp_kernel hf_meas
    (fun p ↦ (if p.1 ≤ p.2 then ENNReal.ofReal (Real.exp (-(p.2 - p.1))) else 0) * g p.2)
    (measurable_exp_ker_le.mul (hg_meas.comp measurable_snd)) (fun t _ ↦ ?_) hg_fin hbound
  have hm : Measurable (fun a : ℝ ↦ if a ≤ t then ENNReal.ofReal (Real.exp (a - t)) else 0) :=
    Measurable.ite measurableSet_Iic (ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp (measurable_id.sub measurable_const))) measurable_const
  rw [show (fun a ↦ (if a ≤ t then ENNReal.ofReal (Real.exp (-(t - a))) else 0) * g t) = fun a ↦
      (if a ≤ t then ENNReal.ofReal (Real.exp (a - t)) else 0) * g t from funext fun a ↦ by
        by_cases hat : a ≤ t <;> simp [hat, neg_sub], lintegral_mul_const (g t) hm]
  exact mul_le_of_le_one_left' (lintegral_exp_sub_le_one_left c t)

private lemma integrableOn_of_le_lintegral_exp_left {f : ℝ → ℂ} {g : ℝ → ℝ≥0∞} (c M : ℝ)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi c))) (hg_meas : Measurable g)
    (hg_fin : (∫⁻ s in Ioi c, g s) < ⊤)
    (hbound : ∀ t ∈ Ioi c, ‖f t‖ₑ ≤ ENNReal.ofReal M * ∫⁻ s in Ioi c,
      (if s ≤ t then ENNReal.ofReal (Real.exp (-(t - s))) else 0) * g s) :
    IntegrableOn f (Ioi c) volume := by
  refine integrableOn_of_le_lintegral_exp_kernel hf_meas
    (fun p ↦ (if p.2 ≤ p.1 then ENNReal.ofReal (Real.exp (-(p.1 - p.2))) else 0) * g p.2)
    ((measurable_exp_ker_le.comp measurable_swap).mul (hg_meas.comp measurable_snd))
    (fun s _ ↦ ?_) hg_fin hbound
  have hm : Measurable (fun t : ℝ ↦ if s ≤ t then ENNReal.ofReal (Real.exp (-(t - s))) else 0) :=
    Measurable.ite measurableSet_Ici (ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp (measurable_id.sub measurable_const).neg))
      measurable_const
  rw [lintegral_mul_const (g s) hm]
  exact mul_le_of_le_one_left' (lintegral_exp_sub_le_one_right c s)

/-! ### 2. Abel second solution `abelSecondRight (jostRight Q (I / 2))` -/

private lemma jostRight_diff {Q : ℝ → ℂ} (hQ : ODE.IsFaddeevPotential Q) {ρ : ℂ} (hρ : 0 ≤ ρ.im) :
    Differentiable ℝ (ODE.jostRight Q ρ) :=
  (ODE.isSchrodingerSol_iff.mp (hQ.isSchrodingerSol_jostRight hρ)).1

private lemma jostRight_dcont {Q : ℝ → ℂ} (hQ : ODE.IsFaddeevPotential Q) {ρ : ℂ} (hρ : 0 ≤ ρ.im) :
    Continuous (deriv (ODE.jostRight Q ρ)) :=
  (ODE.isSchrodingerSol_iff.mp (hQ.isSchrodingerSol_jostRight hρ)).2.1

private lemma jostRight_ftc {Q : ℝ → ℂ} (hQ : ODE.IsFaddeevPotential Q) {ρ : ℂ} (hρ : 0 ≤ ρ.im)
    (a b : ℝ) : deriv (ODE.jostRight Q ρ) b - deriv (ODE.jostRight Q ρ) a =
      ∫ t in a..b, (Q t - ρ ^ 2) * ODE.jostRight Q ρ t :=
  (ODE.isSchrodingerSol_iff.mp (hQ.isSchrodingerSol_jostRight hρ)).2.2 a b

private lemma hasDerivAt_abelSecondRight {Q : ℝ → ℂ} (hQ : ODE.IsFaddeevPotential Q)
    (h0 : ∀ t : ℝ, ODE.jostRight Q (Complex.I / 2) t ≠ 0) (x : ℝ) :
    HasDerivAt (abelSecondRight (ODE.jostRight Q (Complex.I / 2)))
      (deriv (ODE.jostRight Q (Complex.I / 2)) x *
        (∫ t in (0 : ℝ)..x, (ODE.jostRight Q (Complex.I / 2) t ^ 2)⁻¹) +
        (ODE.jostRight Q (Complex.I / 2) x)⁻¹) x := by
  let e₀ := ODE.jostRight Q (Complex.I / 2)
  have he₀_diff := jostRight_diff hQ (ρ := Complex.I / 2) (by simp)
  have hinv2_cont : Continuous (fun t : ℝ ↦ (e₀ t ^ 2)⁻¹) :=
    (he₀_diff.continuous.pow 2).inv₀ fun t ↦ pow_ne_zero 2 (h0 t)
  have hI : HasDerivAt (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, (e₀ t ^ 2)⁻¹) ((e₀ x ^ 2)⁻¹) x :=
    intervalIntegral.integral_hasDerivAt_right (hinv2_cont.intervalIntegrable 0 x)
      hinv2_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hinv2_cont.continuousAt
  refine (((he₀_diff x).hasDerivAt.mul hI).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ by simp [abelSecondRight_apply, e₀])).congr_deriv ?_
  have hx := h0 x; dsimp only [e₀]; field_simp [hx]

/-- **Abel second solution solves `-η'' + Q η = (i/2)² η`**: for `Q ∈ L_{1,1}(ℝ)` with
nonvanishing `e(i/2, ·)`, `abelSecondRight (ODE.jostRight Q (I / 2))` is a Carathéodory
solution on `ℝ`. -/
theorem isSchrodingerSol_abelSecondRight {Q : ℝ → ℂ} (hQ : ODE.IsFaddeevPotential Q)
    (h0 : ∀ t : ℝ, ODE.jostRight Q (Complex.I / 2) t ≠ 0) :
    ODE.IsSchrodingerSol Q (Complex.I / 2)
      (abelSecondRight (ODE.jostRight Q (Complex.I / 2))) := by
  let e₀ := ODE.jostRight Q (Complex.I / 2); let η := abelSecondRight e₀
  let Iη : ℝ → ℂ := fun x ↦ ∫ t in (0 : ℝ)..x, (e₀ t ^ 2)⁻¹
  have he₀_diff := jostRight_diff hQ (ρ := Complex.I / 2) (by simp)
  have he₀_dcont := jostRight_dcont hQ (ρ := Complex.I / 2) (by simp)
  have hinv2_cont : Continuous (fun t : ℝ ↦ (e₀ t ^ 2)⁻¹) :=
    (he₀_diff.continuous.pow 2).inv₀ fun t ↦ pow_ne_zero 2 (h0 t)
  have hI_diff : ∀ x, HasDerivAt Iη ((e₀ x ^ 2)⁻¹) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hinv2_cont.intervalIntegrable 0 x)
      hinv2_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hinv2_cont.continuousAt
  have hη_deriv : deriv η = fun x ↦ deriv e₀ x * Iη x + (e₀ x)⁻¹ :=
    funext fun x ↦ (hasDerivAt_abelSecondRight hQ h0 x).deriv
  have hI_cont : Continuous Iη := Differentiable.continuous fun x ↦ (hI_diff x).differentiableAt
  refine ODE.isSchrodingerSol_iff.mpr
    ⟨fun x ↦ (hasDerivAt_abelSecondRight hQ h0 x).differentiableAt,
      hη_deriv ▸ (he₀_dcont.mul hI_cont).add (he₀_diff.continuous.inv₀ h0), fun a b ↦ ?_⟩
  wlog hab : a ≤ b generalizing a b
  · rw [intervalIntegral.integral_symm b a, ← this b a (le_of_not_ge hab)]; ring
  have hf' := schrodinger_rhs_intervalIntegrable hQ ((Complex.I / 2) ^ 2) he₀_diff.continuous a b
  have hibp := ac_integration_by_parts_of_le hab he₀_dcont.continuousOn hI_cont.continuousOn
    hf' (hinv2_cont.intervalIntegrable a b) (fun t _ ↦ jostRight_ftc hQ (by simp) a t)
    (fun t _ ↦ ftc_sub hI_diff hinv2_cont a t)
  have hinv_cont : Continuous (fun t ↦ -deriv e₀ t / e₀ t ^ 2) :=
    he₀_dcont.neg.div (he₀_diff.continuous.pow 2) fun t ↦ pow_ne_zero 2 (h0 t)
  have hinv_ftc : (e₀ b)⁻¹ - (e₀ a)⁻¹ = ∫ t in a..b, (-deriv e₀ t / e₀ t ^ 2) :=
    ftc_sub (fun t ↦ (he₀_diff t).hasDerivAt.inv (h0 t)) hinv_cont a b
  rw [hη_deriv, show (deriv e₀ b * Iη b + (e₀ b)⁻¹) - (deriv e₀ a * Iη a + (e₀ a)⁻¹) =
      (deriv e₀ b * Iη b - deriv e₀ a * Iη a) + ((e₀ b)⁻¹ - (e₀ a)⁻¹) by ring,
    hibp, hinv_ftc, ← intervalIntegral.integral_add
      (((he₀_dcont.intervalIntegrable a b).mul_continuousOn hinv2_cont.continuousOn).add
        (hf'.mul_continuousOn hI_cont.continuousOn)) (hinv_cont.intervalIntegrable a b)]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have ht := h0 t; simp only [abelSecondRight_apply, Iη, e₀]; field_simp [ht]; ring

/-- **Wronskian normalization `(481)`**: `e₀(x) η'(x) - e₀'(x) η(x) = 1` for all `x ∈ ℝ`. -/
theorem wronskian_jostRight_abelSecondRight {Q : ℝ → ℂ} (hQ : ODE.IsFaddeevPotential Q)
    (h0 : ∀ t : ℝ, ODE.jostRight Q (Complex.I / 2) t ≠ 0) (x : ℝ) :
    ODE.jostRight Q (Complex.I / 2) x *
        deriv (abelSecondRight (ODE.jostRight Q (Complex.I / 2))) x -
      deriv (ODE.jostRight Q (Complex.I / 2)) x *
        abelSecondRight (ODE.jostRight Q (Complex.I / 2)) x = 1 := by
  rw [(hasDerivAt_abelSecondRight hQ h0 x).deriv, abelSecondRight_apply]
  linear_combination (mul_inv_cancel₀ (h0 x))

/-! ### 3. Asymptotics and `L¹(x, ∞)` integrability of `(e₀ e^{-t/2})'` and `(η e^{-t/2})'` -/

private lemma exp_neg_mul_exp_half (t : ℝ) :
    Complex.exp (-(t : ℂ)) * Complex.exp ((t : ℂ) / 2) = Complex.exp (-(t : ℂ) / 2) := by
  rw [← Complex.exp_add]; congr 1; ring

private noncomputable def jostRightHalfNorm (Q : ℝ → ℂ) (t : ℝ) : ℂ :=
  ODE.jostRight Q (Complex.I / 2) t * Complex.exp ((t : ℂ) / 2)

private lemma continuous_jostRightHalfNorm {Q : ℝ → ℂ} (hQ : ODE.IsFaddeevPotential Q) :
    Continuous (jostRightHalfNorm Q) :=
  (jostRight_diff hQ (ρ := Complex.I / 2) (by simp)).continuous.mul (by fun_prop)

private lemma tendsto_jostRightHalfNorm {Q : ℝ → ℂ} (hQ : ODE.IsFaddeevPotential Q) :
    Tendsto (jostRightHalfNorm Q) atTop (𝓝 1) :=
  (hQ.tendsto_jostRight_mul_exp_atTop (ρ := Complex.I / 2) (by simp)).congr fun t ↦ by
    simp only [jostRightHalfNorm]; congr 2; ring_nf; simp only [Complex.I_sq]; ring

/-- Asymptotic decay `e(i/2, t) e^{-t/2} → 0` as `t → +∞`. -/
theorem tendsto_jostRight_mul_exp_neg_half {Q : ℝ → ℂ} (hQ : ODE.IsFaddeevPotential Q) :
    Tendsto (fun t : ℝ ↦ ODE.jostRight Q (Complex.I / 2) t * Complex.exp (-(t : ℂ) / 2))
      atTop (𝓝 0) :=
  (show (fun t : ℝ ↦ ODE.jostRight Q (Complex.I / 2) t * Complex.exp (-(t : ℂ) / 2)) =
      fun t : ℝ ↦ Complex.exp (-(t : ℂ)) * jostRightHalfNorm Q t from funext fun t ↦ by
    dsimp [jostRightHalfNorm]; rw [← exp_neg_mul_exp_half t]; ring) ▸
    (by simpa using tendsto_cexp_neg_atTop.mul (tendsto_jostRightHalfNorm hQ))

private lemma hasDerivAt_jostRightHalfNorm {Q : ℝ → ℂ} (hQ : ODE.IsFaddeevPotential Q) (t : ℝ) :
    HasDerivAt (jostRightHalfNorm Q) ((deriv (ODE.jostRight Q (Complex.I / 2)) t +
      (1 / 2 : ℂ) * ODE.jostRight Q (Complex.I / 2) t) * Complex.exp ((t : ℂ) / 2)) t :=
  (((jostRight_diff hQ (ρ := Complex.I / 2) (by simp) t).hasDerivAt).mul
    (hasDerivAt_cexp_div_two t)).congr_deriv (by ring)

private lemma continuous_deriv_jostRightHalfNorm {Q : ℝ → ℂ} (hQ : ODE.IsFaddeevPotential Q) :
    Continuous (deriv (jostRightHalfNorm Q)) :=
  (show deriv (jostRightHalfNorm Q) = fun t ↦ (deriv (ODE.jostRight Q (Complex.I / 2)) t +
      (1 / 2 : ℂ) * ODE.jostRight Q (Complex.I / 2) t) * Complex.exp ((t : ℂ) / 2) from
    funext fun t ↦ (hasDerivAt_jostRightHalfNorm hQ t).deriv) ▸
    ((jostRight_dcont hQ (by simp)).add
      (continuous_const.mul (jostRight_diff hQ (by simp)).continuous)).mul (by fun_prop)

private lemma tendsto_deriv_jostRightHalfNorm {Q : ℝ → ℂ} (hQ : ODE.IsFaddeevPotential Q) :
    Tendsto (deriv (jostRightHalfNorm Q)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ ↦ deriv (ODE.jostRight Q (Complex.I / 2)) t *
      Complex.exp ((t : ℂ) / 2)) atTop (𝓝 (-1 / 2 : ℂ)) := by
    have ht := hQ.tendsto_deriv_jostRight_mul_exp_atTop (ρ := Complex.I / 2) (by simp)
    rw [show Complex.I * (Complex.I / 2) = (-1 / 2 : ℂ) by
      linear_combination (1 / 2 : ℂ) * Complex.I_sq] at ht
    exact ht.congr fun t ↦ by
      congr 2; rw [show -Complex.I * (Complex.I / 2) * (t : ℂ) =
        -(Complex.I * Complex.I) * (t : ℂ) / 2 by ring, Complex.I_mul_I]; ring
  have h2 := h1.add ((tendsto_jostRightHalfNorm hQ).const_mul (1 / 2 : ℂ))
  rw [show (-1 / 2 : ℂ) + 1 / 2 * 1 = 0 by ring] at h2
  exact h2.congr fun t ↦ by
    rw [(hasDerivAt_jostRightHalfNorm hQ t).deriv]; dsimp [jostRightHalfNorm]; ring

private lemma deriv_jostRightHalfNorm_eq_neg_integral {Q : ℝ → ℂ}
    (hQ : ODE.IsFaddeevPotential Q) (a : ℝ) :
    Complex.exp (-(a : ℂ)) * deriv (jostRightHalfNorm Q) a =
      -∫ t in Ioi a, Q t * Complex.exp (-(t : ℂ)) * jostRightHalfNorm Q t := by
  let e₀ := ODE.jostRight Q (Complex.I / 2); let u₀ := jostRightHalfNorm Q
  have hexp : ∀ t : ℝ, Complex.exp (-(t : ℂ)) * Complex.exp ((t : ℂ) / 2) =
      Complex.exp ((-1 / 2 : ℂ) * (t : ℂ)) := fun t ↦ by rw [← Complex.exp_add]; congr 1; ring
  have hid : ∀ b ≥ a, Complex.exp (-(b : ℂ)) * deriv u₀ b - Complex.exp (-(a : ℂ)) * deriv u₀ a =
      ∫ t in a..b, Q t * Complex.exp (-(t : ℂ)) * u₀ t := fun b hab ↦ by
    have hcomb := intervalIntegral_exp_mul_sol_comb hQ
      (hQ.isSchrodingerSol_jostRight (ρ := Complex.I / 2) (by simp)) (-1 / 2) (1 / 2) hab
    have hpt : ∀ t : ℝ, Complex.exp ((-1 / 2 : ℂ) * (t : ℂ)) * (deriv e₀ t + 1 / 2 * e₀ t) =
        Complex.exp (-(t : ℂ)) * deriv u₀ t := fun t ↦ by
      rw [(hasDerivAt_jostRightHalfNorm hQ t).deriv]; dsimp [e₀]; rw [← hexp t]; ring
    rw [hpt b, hpt a] at hcomb; rw [hcomb]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hci : -(Complex.I / 2) ^ 2 + (-1 / 2 : ℂ) * (1 / 2) = 0 := by
      rw [div_pow, Complex.I_sq]; norm_num
    rw [show Q t - (Complex.I / 2) ^ 2 + (-1 / 2 : ℂ) * (1 / 2) = Q t by linear_combination hci,
      show (-1 / 2 : ℂ) + 1 / 2 = 0 by ring, zero_mul, add_zero, ← hexp t]
    dsimp [u₀, jostRightHalfNorm, e₀]; ring
  have hqexp : IntegrableOn (fun t ↦ Q t * Complex.exp (-(t : ℂ))) (Ioi a) volume :=
    (hQ.integrable.integrableOn.norm.const_mul (Real.exp (-a))).mono'
      (hQ.integrable.aestronglyMeasurable.restrict.mul (by fun_prop))
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ by
        rw [norm_mul, Complex.norm_exp, show (-(t : ℂ)).re = -t by simp, mul_comm (Real.exp (-a))]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [mem_Ioi.mp ht]))
          (norm_nonneg _))
  have hint_Ioi : IntegrableOn (fun t ↦ Q t * Complex.exp (-(t : ℂ)) * u₀ t) (Ioi a) volume :=
    (continuous_mul_integrableOn_Ioi (continuous_jostRightHalfNorm hQ)
      (tendsto_jostRightHalfNorm hQ) hqexp).congr_fun (fun _ _ ↦ by ring) measurableSet_Ioi
  have heq := tendsto_nhds_unique (by simpa using (tendsto_cexp_neg_atTop.mul
      (tendsto_deriv_jostRightHalfNorm hQ)).sub_const (Complex.exp (-(a : ℂ)) * deriv u₀ a))
    ((intervalIntegral_tendsto_integral_Ioi a hint_Ioi tendsto_id).congr'
      ((eventually_ge_atTop a).mono fun b hb ↦ (hid b hb).symm))
  linear_combination -heq

private lemma integrableOn_deriv_jostRightHalfNorm {Q : ℝ → ℂ}
    (hQ : ODE.IsFaddeevPotential Q) (c : ℝ) :
    IntegrableOn (deriv (jostRightHalfNorm Q)) (Ioi c) volume := by
  let u₀ := jostRightHalfNorm Q
  obtain ⟨M, _, hM⟩ := bounded_on_Ici_of_continuous_tendsto
    (continuous_jostRightHalfNorm hQ) (tendsto_jostRightHalfNorm hQ) c
  let Qm : ℝ → ℂ := hQ.integrable.aestronglyMeasurable.mk Q
  have hQm_m : Measurable Qm := hQ.integrable.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hQm_ae : Q =ᵐ[volume] Qm := hQ.integrable.aestronglyMeasurable.ae_eq_mk
  refine integrableOn_of_le_lintegral_exp_right c M
    (continuous_deriv_jostRightHalfNorm hQ).aestronglyMeasurable.restrict
    hQm_m.eNorm (Integrable.congr hQ.integrable hQm_ae).integrableOn.2 fun a ha ↦ ?_
  have heq : deriv u₀ a = -∫ t in Ioi a, Qm t * Complex.exp (-((t : ℂ) - (a : ℂ))) * u₀ t := by
    have h1 := congrArg (Complex.exp (a : ℂ) * ·) (deriv_jostRightHalfNorm_eq_neg_integral hQ a)
    have hc : Complex.exp (a : ℂ) * Complex.exp (-(a : ℂ)) = 1 := by rw [← Complex.exp_add]; simp
    rw [← mul_assoc, hc, one_mul, mul_neg, ← MeasureTheory.integral_const_mul] at h1
    rw [h1]; congr 1
    refine setIntegral_congr_ae measurableSet_Ioi (hQm_ae.mono fun t hQt _ ↦ ?_)
    rw [hQt, show Complex.exp (a : ℂ) * (Qm t * Complex.exp (-(t : ℂ)) * u₀ t) =
      Qm t * Complex.exp (-((t : ℂ) - (a : ℂ))) * u₀ t by
      rw [show -((t : ℂ) - (a : ℂ)) = (a : ℂ) + -(t : ℂ) by ring, Complex.exp_add]; ring]
  rw [heq, eNorm_neg]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  have hm_e : Measurable (fun t : ℝ ↦
      (if a ≤ t then ENNReal.ofReal (Real.exp (-(t - a))) else 0) * ‖Qm t‖ₑ) :=
    (Measurable.ite measurableSet_Ici (ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp (measurable_id.sub measurable_const).neg))
      measurable_const).mul hQm_m.eNorm
  rw [← lintegral_const_mul (ENNReal.ofReal M) hm_e]
  refine (setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall fun t ht ↦ ?_)).trans
    (lintegral_mono_set (Ioi_subset_Ioi (mem_Ioi.mp ha).le))
  rw [eNorm_mul, eNorm_mul, ← ofReal_norm (Complex.exp (-((t : ℂ) - (a : ℂ)))),
    Complex.norm_exp, show (-((t : ℂ) - (a : ℂ))).re = -(t - a) by simp,
    ite_eq_left_iff.mpr fun h ↦ absurd (mem_Ioi.mp ht).le h, ← ofReal_norm (u₀ t)]
  calc ‖Qm t‖ₑ * ENNReal.ofReal (Real.exp (-(t - a))) * ENNReal.ofReal ‖u₀ t‖
      ≤ ‖Qm t‖ₑ * ENNReal.ofReal (Real.exp (-(t - a))) * ENNReal.ofReal M := by
        gcongr; exact hM t ((mem_Ioi.mp ha).le.trans (mem_Ioi.mp ht).le)
    _ = ENNReal.ofReal M * (ENNReal.ofReal (Real.exp (-(t - a))) * ‖Qm t‖ₑ) := by ring

/-- Half-line integrability `(e(i/2, ·) e^{-·/2})' ∈ L¹(x, ∞)`. -/
theorem integrableOn_deriv_jostRight_mul_exp_neg {Q : ℝ → ℂ}
    (hQ : ODE.IsFaddeevPotential Q) (x : ℝ) :
    IntegrableOn
      (deriv (fun s : ℝ ↦ ODE.jostRight Q (Complex.I / 2) s * Complex.exp (-(s : ℂ) / 2)))
      (Ioi x) volume := by
  have hf_eq : (fun s : ℝ ↦ ODE.jostRight Q (Complex.I / 2) s * Complex.exp (-(s : ℂ) / 2)) =
      fun s : ℝ ↦ Complex.exp (-(s : ℂ)) * jostRightHalfNorm Q s := funext fun s ↦ by
    dsimp [jostRightHalfNorm]; rw [← exp_neg_mul_exp_half s]; ring
  rw [show deriv (fun s : ℝ ↦ ODE.jostRight Q (Complex.I / 2) s * Complex.exp (-(s : ℂ) / 2)) =
      fun s ↦ (deriv (jostRightHalfNorm Q) s - jostRightHalfNorm Q s) * Complex.exp (-(s : ℂ)) from
    funext fun s ↦ by rw [hf_eq]; exact (((hasDerivAt_cexp_neg s).mul
      (hasDerivAt_jostRightHalfNorm hQ s).differentiableAt.hasDerivAt).congr_deriv
      (by ring)).deriv]
  exact continuous_mul_integrableOn_Ioi
    ((continuous_deriv_jostRightHalfNorm hQ).sub (continuous_jostRightHalfNorm hQ))
    (by simpa using (tendsto_deriv_jostRightHalfNorm hQ).sub (tendsto_jostRightHalfNorm hQ))
    (integrableOn_cexp_neg_Ioi x)

private noncomputable def abelRightInt (Q : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ s in (0 : ℝ)..t, Complex.exp (s : ℂ) * (jostRightHalfNorm Q s ^ 2)⁻¹

private noncomputable def abelRightRem (Q : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ s in (0 : ℝ)..t, Complex.exp (-((t : ℂ) - (s : ℂ))) * deriv (jostRightHalfNorm Q) s /
    jostRightHalfNorm Q s ^ 3

private lemma abelSecondRight_mul_exp_neg_eq {Q : ℝ → ℂ} (t : ℝ) :
    abelSecondRight (ODE.jostRight Q (Complex.I / 2)) t * Complex.exp (-(t : ℂ) / 2) =
      jostRightHalfNorm Q t * (Complex.exp (-(t : ℂ)) * abelRightInt Q t) := by
  simp only [abelSecondRight_apply, jostRightHalfNorm, abelRightInt]
  have h1 : Complex.exp (-(t : ℂ) / 2) = Complex.exp ((t : ℂ) / 2) * Complex.exp (-(t : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have h2 : (fun s : ℝ ↦ (ODE.jostRight Q (Complex.I / 2) s ^ 2)⁻¹) =
      fun s : ℝ ↦ Complex.exp (s : ℂ) * ((ODE.jostRight Q (Complex.I / 2) s *
        Complex.exp ((s : ℂ) / 2)) ^ 2)⁻¹ := funext fun s ↦ by
    rw [mul_pow, mul_inv, ← Complex.exp_nat_mul, Nat.cast_ofNat,
      show (2 : ℂ) * ((s : ℂ) / 2) = (s : ℂ) by ring]
    linear_combination (ODE.jostRight Q (Complex.I / 2) s ^ 2)⁻¹ *
      (mul_inv_cancel₀ (Complex.exp_ne_zero (s : ℂ))).symm
  rw [h1, h2]; ring

private lemma abelRightInt_mul_exp_neg_eq {Q : ℝ → ℂ} (hQ : ODE.IsFaddeevPotential Q)
    (h0 : ∀ t : ℝ, ODE.jostRight Q (Complex.I / 2) t ≠ 0) (t : ℝ) :
    Complex.exp (-(t : ℂ)) * abelRightInt Q t =
      (jostRightHalfNorm Q t ^ 2)⁻¹ -
        Complex.exp (-(t : ℂ)) * (jostRightHalfNorm Q 0 ^ 2)⁻¹ + 2 * abelRightRem Q t := by
  let u₀ := jostRightHalfNorm Q
  have hu₀_ne : ∀ s : ℝ, u₀ s ≠ 0 := fun s ↦ mul_ne_zero (h0 s) (Complex.exp_ne_zero _)
  have hu₀_cont := continuous_jostRightHalfNorm hQ
  let F : ℝ → ℂ := fun s ↦ Complex.exp (s : ℂ) * (u₀ s ^ 2)⁻¹
  have hF_deriv : ∀ s : ℝ, HasDerivAt F (Complex.exp (s : ℂ) * (u₀ s ^ 2)⁻¹ -
      2 * (Complex.exp (s : ℂ) * deriv u₀ s / u₀ s ^ 3)) s := fun s ↦ by
    refine ((by simpa using Complex.ofRealCLM.hasDerivAt.cexp :
      HasDerivAt (fun r : ℝ ↦ Complex.exp (r : ℂ)) (Complex.exp (s : ℂ)) s).mul
      (((hasDerivAt_jostRightHalfNorm hQ s).differentiableAt.hasDerivAt.pow 2).inv
        (pow_ne_zero 2 (hu₀_ne s)))).congr_deriv ?_
    have hs := hu₀_ne s; dsimp [F, u₀] at *; field_simp [hs]; ring
  have hF_c1 : Continuous F := (by fun_prop : Continuous fun s : ℝ ↦ Complex.exp (s : ℂ)).mul
    ((hu₀_cont.pow 2).inv₀ fun s ↦ pow_ne_zero 2 (hu₀_ne s))
  have hF_c2 : Continuous (fun s : ℝ ↦ 2 * (Complex.exp (s : ℂ) * deriv u₀ s / u₀ s ^ 3)) :=
    continuous_const.mul (((by fun_prop : Continuous fun s : ℝ ↦ Complex.exp (s : ℂ)).mul
      (continuous_deriv_jostRightHalfNorm hQ)).div (hu₀_cont.pow 3)
      fun s ↦ pow_ne_zero 3 (hu₀_ne s))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hF_deriv s)
    ((hF_c1.sub hF_c2).intervalIntegrable 0 t)
  rw [intervalIntegral.integral_sub (hF_c1.intervalIntegrable 0 t) (hF_c2.intervalIntegrable 0 t),
    intervalIntegral.integral_const_mul] at hftc
  have hmul : Complex.exp (-(t : ℂ)) * (F t - F 0) =
      Complex.exp (-(t : ℂ)) * abelRightInt Q t - 2 * abelRightRem Q t := by
    rw [← hftc, mul_sub]; congr 1
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      abelRightRem, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ ↦ by
      rw [show -((t : ℂ) - (s : ℂ)) = -(t : ℂ) + (s : ℂ) by ring, Complex.exp_add]; ring
  have hFt : Complex.exp (-(t : ℂ)) * F t = (u₀ t ^ 2)⁻¹ := by
    dsimp [F]; rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  rw [mul_sub, hFt, show Complex.exp (-(t : ℂ)) * F 0 =
    Complex.exp (-(t : ℂ)) * (u₀ 0 ^ 2)⁻¹ by simp [F]] at hmul
  linear_combination -hmul

private lemma inv_jostRightHalfNorm_bound {Q : ℝ → ℂ} (hQ : ODE.IsFaddeevPotential Q)
    (h0 : ∀ t : ℝ, ODE.jostRight Q (Complex.I / 2) t ≠ 0) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ t ≥ 0, ‖jostRightHalfNorm Q t‖⁻¹ ≤ C₁ := by
  have hu₀_ne : ∀ s : ℝ, jostRightHalfNorm Q s ≠ 0 :=
    fun s ↦ mul_ne_zero (h0 s) (Complex.exp_ne_zero _)
  obtain ⟨C₁, hC0, hC₁⟩ := bounded_on_Ici_of_continuous_tendsto
    ((continuous_jostRightHalfNorm hQ).inv₀ hu₀_ne)
    ((tendsto_jostRightHalfNorm hQ).inv₀ one_ne_zero |>.congr fun _ ↦ rfl) 0
  exact ⟨C₁, hC0, fun t ht ↦ by simpa [norm_inv] using hC₁ t ht⟩

private lemma tendsto_abelRightRem {Q : ℝ → ℂ} (hQ : ODE.IsFaddeevPotential Q)
    (h0 : ∀ t : ℝ, ODE.jostRight Q (Complex.I / 2) t ≠ 0) :
    Tendsto (abelRightRem Q) atTop (𝓝 0) := by
  let u₀ := jostRightHalfNorm Q
  have hu₀_ne : ∀ s : ℝ, u₀ s ≠ 0 := fun s ↦ mul_ne_zero (h0 s) (Complex.exp_ne_zero _)
  obtain ⟨C₁, _, hC₁⟩ := inv_jostRightHalfNorm_bound hQ h0
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let G : ℝ → ℝ → ℂ := fun t s ↦ (Ioc (0 : ℝ) t).indicator
    (fun s ↦ Complex.exp (-((t : ℂ) - (s : ℂ))) * deriv u₀ s / u₀ s ^ 3) s
  have hG_eq : ∀ᶠ t in (atTop : Filter ℝ), abelRightRem Q t = ∫ s, G t s ∂μ := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [abelRightRem, intervalIntegral.integral_of_le ht,
      MeasureTheory.setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr Ioc_subset_Ioi_self]
  have htend : Tendsto (fun t : ℝ ↦ ∫ s, G t s ∂μ) atTop (𝓝 (∫ s : ℝ, (0 : ℂ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun s : ℝ ↦ C₁ ^ 3 * ‖deriv u₀ s‖)
      ?_ ?_ ((integrableOn_deriv_jostRightHalfNorm hQ 0).norm.const_mul (C₁ ^ 3)) ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t _
      exact (((by fun_prop : Continuous fun s : ℝ ↦ Complex.exp (-((t : ℂ) - (s : ℂ)))).mul
        (continuous_deriv_jostRightHalfNorm hQ)).div ((continuous_jostRightHalfNorm hQ).pow 3)
        fun s ↦ pow_ne_zero 3 (hu₀_ne s)).aestronglyMeasurable.indicator measurableSet_Ioc
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t _
      refine Eventually.of_forall fun s ↦ ?_
      by_cases hs : s ∈ Ioc (0 : ℝ) t
      · simp only [G, indicator_of_mem hs, norm_mul, norm_pow, Complex.norm_exp,
          show (-((t : ℂ) - (s : ℂ))).re = -(t - s) by simp, div_eq_mul_inv, norm_inv, ← inv_pow]
        calc Real.exp (-(t - s)) * ‖deriv u₀ s‖ * ‖u₀ s‖⁻¹ ^ 3
            ≤ 1 * ‖deriv u₀ s‖ * C₁ ^ 3 :=
              mul_le_mul (mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by linarith [hs.2]))
                (norm_nonneg _)) (pow_le_pow_left₀ (by positivity)
                (hC₁ s hs.1.le) 3) (by positivity) (by positivity)
          _ = C₁ ^ 3 * ‖deriv u₀ s‖ := by ring
      · simp only [G, indicator_of_notMem hs, norm_zero]; positivity
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hev : ∀ᶠ t : ℝ in atTop,
          G t s = Complex.exp (-(t : ℂ)) * (Complex.exp (s : ℂ) * deriv u₀ s / u₀ s ^ 3) :=
        (eventually_ge_atTop s).mono fun t hst ↦ by
          dsimp only [G]; rw [indicator_of_mem (mem_Ioc.mpr ⟨mem_Ioi.mp hs, hst⟩),
            show -((t : ℂ) - (s : ℂ)) = -(t : ℂ) + (s : ℂ) by ring, Complex.exp_add]; ring
      exact (by simpa using tendsto_cexp_neg_atTop.mul_const (Complex.exp (s : ℂ) * deriv u₀ s /
        u₀ s ^ 3) : Tendsto (fun t : ℝ ↦ Complex.exp (-(t : ℂ)) * (Complex.exp (s : ℂ) *
          deriv u₀ s / u₀ s ^ 3)) atTop (𝓝 0)).congr' (hev.mono fun _ h ↦ h.symm)
  rw [MeasureTheory.integral_zero] at htend; exact htend.congr' (hG_eq.mono fun _ h ↦ h.symm)

private lemma tendsto_cexp_neg_mul_abelRightInt {Q : ℝ → ℂ} (hQ : ODE.IsFaddeevPotential Q)
    (h0 : ∀ t : ℝ, ODE.jostRight Q (Complex.I / 2) t ≠ 0) :
    Tendsto (fun t : ℝ ↦ Complex.exp (-(t : ℂ)) * abelRightInt Q t) atTop (𝓝 1) := by
  simpa [abelRightInt_mul_exp_neg_eq hQ h0] using
    ((((tendsto_jostRightHalfNorm hQ).pow 2).inv₀ (by simp)).sub
      (tendsto_cexp_neg_atTop.mul_const ((jostRightHalfNorm Q 0 ^ 2)⁻¹))).add
      ((tendsto_abelRightRem hQ h0).const_mul 2)

/-- Asymptotic limit `η(t) e^{-t/2} → 1` as `t → +∞`. -/
theorem tendsto_abelSecondRight_mul_exp_neg {Q : ℝ → ℂ} (hQ : ODE.IsFaddeevPotential Q)
    (h0 : ∀ t : ℝ, ODE.jostRight Q (Complex.I / 2) t ≠ 0) :
    Tendsto (fun t : ℝ ↦
      abelSecondRight (ODE.jostRight Q (Complex.I / 2)) t * Complex.exp (-(t : ℂ) / 2))
      atTop (𝓝 1) := by
  have h1 := (tendsto_jostRightHalfNorm hQ).mul (tendsto_cexp_neg_mul_abelRightInt hQ h0)
  rw [mul_one] at h1
  exact h1.congr fun t ↦ (abelSecondRight_mul_exp_neg_eq t).symm

private lemma hasDerivAt_abelRightInt_mul_exp_neg {Q : ℝ → ℂ} (hQ : ODE.IsFaddeevPotential Q)
    (h0 : ∀ t : ℝ, ODE.jostRight Q (Complex.I / 2) t ≠ 0) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (-(s : ℂ)) * abelRightInt Q s)
      (Complex.exp (-(t : ℂ)) * (jostRightHalfNorm Q 0 ^ 2)⁻¹ - 2 * abelRightRem Q t) t := by
  let u₀ := jostRightHalfNorm Q
  have hu₀_ne : ∀ s : ℝ, u₀ s ≠ 0 := fun s ↦ mul_ne_zero (h0 s) (Complex.exp_ne_zero _)
  have hF_cont : Continuous (fun s : ℝ ↦ Complex.exp (s : ℂ) * (u₀ s ^ 2)⁻¹) :=
    (by fun_prop : Continuous fun s : ℝ ↦ Complex.exp (s : ℂ)).mul
      (((continuous_jostRightHalfNorm hQ).pow 2).inv₀ fun s ↦ pow_ne_zero 2 (hu₀_ne s))
  refine ((hasDerivAt_cexp_neg t).mul (intervalIntegral.integral_hasDerivAt_right
    (hF_cont.intervalIntegrable 0 t) hF_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
    hF_cont.continuousAt)).congr_deriv ?_
  have hexp_c : Complex.exp (-(t : ℂ)) * (Complex.exp (t : ℂ) * (u₀ t ^ 2)⁻¹) = (u₀ t ^ 2)⁻¹ := by
    rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  have h_eq := abelRightInt_mul_exp_neg_eq hQ h0 t
  dsimp only [u₀] at *; rw [abelRightInt] at h_eq; linear_combination -h_eq + hexp_c

private lemma deriv_abelSecondRight_mul_exp_neg_eq {Q : ℝ → ℂ} (hQ : ODE.IsFaddeevPotential Q)
    (h0 : ∀ t : ℝ, ODE.jostRight Q (Complex.I / 2) t ≠ 0) (t : ℝ) :
    deriv (fun s : ℝ ↦ abelSecondRight (ODE.jostRight Q (Complex.I / 2)) s *
        Complex.exp (-(s : ℂ) / 2)) t =
      (Complex.exp (-(t : ℂ)) * abelRightInt Q t) * deriv (jostRightHalfNorm Q) t +
        jostRightHalfNorm Q t *
          (Complex.exp (-(t : ℂ)) * (jostRightHalfNorm Q 0 ^ 2)⁻¹ - 2 * abelRightRem Q t) := by
  rw [show (fun s : ℝ ↦ abelSecondRight (ODE.jostRight Q (Complex.I / 2)) s *
      Complex.exp (-(s : ℂ) / 2)) =
      fun s ↦ jostRightHalfNorm Q s * (Complex.exp (-(s : ℂ)) * abelRightInt Q s) from
    funext fun s ↦ abelSecondRight_mul_exp_neg_eq s]
  exact ((((hasDerivAt_jostRightHalfNorm hQ t).differentiableAt.hasDerivAt.mul
    (hasDerivAt_abelRightInt_mul_exp_neg hQ h0 t)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)).deriv

/-- Asymptotic limit `η'(t) e^{-t/2} → 1/2` as `t → +∞`. -/
theorem tendsto_deriv_abelSecondRight_mul_exp_neg {Q : ℝ → ℂ}
    (hQ : ODE.IsFaddeevPotential Q) (h0 : ∀ t : ℝ, ODE.jostRight Q (Complex.I / 2) t ≠ 0) :
    Tendsto (fun t : ℝ ↦
      deriv (abelSecondRight (ODE.jostRight Q (Complex.I / 2))) t * Complex.exp (-(t : ℂ) / 2))
      atTop (𝓝 (1 / 2 : ℂ)) := by
  let v₀ : ℝ → ℂ := fun t ↦
    abelSecondRight (ODE.jostRight Q (Complex.I / 2)) t * Complex.exp (-(t : ℂ) / 2)
  have hv₀_deriv : ∀ t : ℝ, deriv v₀ t =
      deriv (abelSecondRight (ODE.jostRight Q (Complex.I / 2))) t * Complex.exp (-(t : ℂ) / 2) -
        (1 / 2 : ℂ) * v₀ t := fun t ↦
    ((((ODE.isSchrodingerSol_iff.mp (isSchrodingerSol_abelSecondRight hQ h0)).1 t).hasDerivAt.mul
      (hasDerivAt_cexp_neg_div_two t)).congr_deriv (by ring)).deriv
  have hdv₀_lim : Tendsto (deriv v₀) atTop (𝓝 0) :=
    (by simpa using ((tendsto_cexp_neg_mul_abelRightInt hQ h0).mul
        (tendsto_deriv_jostRightHalfNorm hQ)).add ((tendsto_jostRightHalfNorm hQ).mul
          ((tendsto_cexp_neg_atTop.mul_const ((jostRightHalfNorm Q 0 ^ 2)⁻¹)).sub
            ((tendsto_abelRightRem hQ h0).const_mul 2))) : Tendsto (fun t : ℝ ↦
        (Complex.exp (-(t : ℂ)) * abelRightInt Q t) * deriv (jostRightHalfNorm Q) t +
          jostRightHalfNorm Q t * (Complex.exp (-(t : ℂ)) * (jostRightHalfNorm Q 0 ^ 2)⁻¹ -
            2 * abelRightRem Q t)) atTop (𝓝 0)).congr
      fun t ↦ (deriv_abelSecondRight_mul_exp_neg_eq hQ h0 t).symm
  simpa using (hdv₀_lim.add
    ((tendsto_abelSecondRight_mul_exp_neg hQ h0).const_mul (1 / 2 : ℂ))).congr
    fun t ↦ by rw [hv₀_deriv t]; dsimp [v₀]; ring

/-- Half-line integrability `(η e^{-·/2})' ∈ L¹(x, ∞)`. -/
theorem integrableOn_deriv_abelSecondRight_mul_exp_neg {Q : ℝ → ℂ}
    (hQ : ODE.IsFaddeevPotential Q) (h0 : ∀ t : ℝ, ODE.jostRight Q (Complex.I / 2) t ≠ 0)
    (x : ℝ) :
    IntegrableOn
      (deriv (fun s : ℝ ↦ abelSecondRight (ODE.jostRight Q (Complex.I / 2)) s *
        Complex.exp (-(s : ℂ) / 2)))
      (Ioi x) volume := by
  let u₀ := jostRightHalfNorm Q; have hu₀_cont := continuous_jostRightHalfNorm hQ
  have hu₀_ne : ∀ s : ℝ, u₀ s ≠ 0 := fun s ↦ mul_ne_zero (h0 s) (Complex.exp_ne_zero _)
  obtain ⟨C₁, _, hC₁⟩ := inv_jostRightHalfNorm_bound hQ h0
  have hR_cont : Continuous (abelRightRem Q) := by
    rw [show abelRightRem Q = fun t : ℝ ↦ Complex.exp (-(t : ℂ)) *
        ∫ s in (0 : ℝ)..t, Complex.exp (s : ℂ) * deriv u₀ s / u₀ s ^ 3 from funext fun t ↦ by
      rw [abelRightRem, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s _ ↦ by
        rw [show -((t : ℂ) - (s : ℂ)) = -(t : ℂ) + (s : ℂ) by ring, Complex.exp_add]; ring]
    have hg_cont : Continuous (fun s : ℝ ↦ Complex.exp (s : ℂ) * deriv u₀ s / u₀ s ^ 3) :=
      ((by fun_prop : Continuous fun s : ℝ ↦ Complex.exp (s : ℂ)).mul
        (continuous_deriv_jostRightHalfNorm hQ)).div (hu₀_cont.pow 3)
        fun s ↦ pow_ne_zero 3 (hu₀_ne s)
    exact (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-(t : ℂ))).mul
      (intervalIntegral.continuous_primitive (fun a b ↦ hg_cont.intervalIntegrable a b) 0)
  have hR_Ioi0 : IntegrableOn (abelRightRem Q) (Ioi (0 : ℝ)) volume := by
    refine integrableOn_of_le_lintegral_exp_left 0 (C₁ ^ 3) hR_cont.aestronglyMeasurable.restrict
      (continuous_deriv_jostRightHalfNorm hQ).measurable.eNorm
      (integrableOn_deriv_jostRightHalfNorm hQ 0).2 fun t ht ↦ ?_
    rw [abelRightRem, intervalIntegral.integral_of_le (mem_Ioi.mp ht).le]
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    have hm_f : Measurable (fun s ↦
        (if s ≤ t then ENNReal.ofReal (Real.exp (-(t - s))) else 0) * ‖deriv u₀ s‖ₑ) :=
      (Measurable.ite measurableSet_Iic (ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.measurable.comp (measurable_const.sub measurable_id).neg))
        measurable_const).mul (continuous_deriv_jostRightHalfNorm hQ).measurable.eNorm
    rw [← lintegral_const_mul (ENNReal.ofReal (C₁ ^ 3)) hm_f]
    refine (setLIntegral_mono_ae' measurableSet_Ioc (Eventually.of_forall fun s hs ↦ ?_)).trans
      (lintegral_mono_set Ioc_subset_Ioi_self)
    rw [div_eq_mul_inv, eNorm_mul, eNorm_mul, eNorm_inv (pow_ne_zero 3 (hu₀_ne s)), eNorm_pow,
      ← ofReal_norm (Complex.exp (-((t : ℂ) - (s : ℂ)))), Complex.norm_exp,
      show (-((t : ℂ) - (s : ℂ))).re = -(t - s) by simp,
      ite_eq_left_iff.mpr fun h ↦ absurd hs.2 h]
    have hinv3 : (‖u₀ s‖ₑ ^ 3)⁻¹ ≤ ENNReal.ofReal (C₁ ^ 3) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_inv_of_pos
        (pow_pos (norm_pos_iff.mpr (hu₀_ne s)) 3), ← inv_pow]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) (hC₁ s hs.1.le) 3)
    calc ENNReal.ofReal (Real.exp (-(t - s))) * ‖deriv u₀ s‖ₑ * (‖u₀ s‖ₑ ^ 3)⁻¹
        ≤ ENNReal.ofReal (Real.exp (-(t - s))) * ‖deriv u₀ s‖ₑ * ENNReal.ofReal (C₁ ^ 3) := by
          gcongr
      _ = ENNReal.ofReal (C₁ ^ 3) * (ENNReal.ofReal (Real.exp (-(t - s))) * ‖deriv u₀ s‖ₑ) := by
          ring
  have hR_Ioix : IntegrableOn (abelRightRem Q) (Ioi x) volume := by
    rcases le_or_gt x 0 with hx0 | hx0
    · exact (hR_cont.integrableOn_Ioc.union hR_Ioi0).mono_set
        fun t ht ↦ (le_or_gt t 0).elim (fun h ↦ Or.inl ⟨ht, h⟩) Or.inr
    · exact hR_Ioi0.mono_set (Ioi_subset_Ioi hx0.le)
  have hI_cont : Continuous (fun t : ℝ ↦ Complex.exp (-(t : ℂ)) * abelRightInt Q t) :=
    Differentiable.continuous
      fun t ↦ (hasDerivAt_abelRightInt_mul_exp_neg hQ h0 t).differentiableAt
  rw [show deriv (fun s : ℝ ↦ abelSecondRight (ODE.jostRight Q (Complex.I / 2)) s *
      Complex.exp (-(s : ℂ) / 2)) = fun t : ℝ ↦
      (Complex.exp (-(t : ℂ)) * abelRightInt Q t) * deriv u₀ t +
        u₀ t * (Complex.exp (-(t : ℂ)) * (u₀ 0 ^ 2)⁻¹ - 2 * abelRightRem Q t) from
    funext (deriv_abelSecondRight_mul_exp_neg_eq hQ h0)]
  exact (continuous_mul_integrableOn_Ioi hI_cont (tendsto_cexp_neg_mul_abelRightInt hQ h0)
      (integrableOn_deriv_jostRightHalfNorm hQ x)).add
    (continuous_mul_integrableOn_Ioi hu₀_cont (tendsto_jostRightHalfNorm hQ)
      (((integrableOn_cexp_neg_Ioi x).mul_const _).sub (hR_Ioix.const_mul 2)))

/-! ### 4. Half-line Wronskian identity for the Cayley parameter `z` -/

/-- Wronskian integral identity on `(x, ∞)` comparing `f` (solving at `ρ = i/2`) with
`w(t) = e^{-t/2} (e(ρ(z), t) e^{-i ρ(z) t})`. -/
theorem wronskian_factor_eq_integral {Q : ℝ → ℂ} (hQ : ODE.IsFaddeevPotential Q)
    {z : ℂ} (hz : ‖z‖ < 1) {f : ℝ → ℂ} (hf : ODE.IsSchrodingerSol Q (Complex.I / 2) f)
    {Lφ B_lim : ℂ}
    (hφ_lim : Tendsto (fun t : ℝ ↦ f t * Complex.exp (-(t : ℂ) / 2)) atTop (𝓝 Lφ))
    (hφ'_int : ∀ x, IntegrableOn
      (deriv (fun s : ℝ ↦ f s * Complex.exp (-(s : ℂ) / 2))) (Ioi x) volume)
    (hB_lim : Tendsto (fun b : ℝ ↦
      let ρ := Complex.cayleyDiskToUpper z
      let w := fun t : ℝ ↦ Complex.exp (-(t : ℂ) / 2) *
        (ODE.jostRight Q ρ t * Complex.exp (-Complex.I * ρ * (t : ℂ)))
      f b * deriv w b - deriv f b * w b) atTop (𝓝 B_lim)) (x : ℝ) :
    let ρ := Complex.cayleyDiskToUpper z
    let m := fun t : ℝ ↦ ODE.jostRight Q ρ t * Complex.exp (-Complex.I * ρ * (t : ℂ))
    let w := fun t : ℝ ↦ Complex.exp (-(t : ℂ) / 2) * m t
    B_lim - (f x * deriv w x - deriv f x * w x) =
      (2 * z / (z + 1)) * (f x * Complex.exp (-(x : ℂ) / 2) * (m x - 1) +
        ∫ t in Ioi x, deriv (fun s : ℝ ↦ f s * Complex.exp (-(s : ℂ) / 2)) t * (m t - 1)) := by
  dsimp only
  let ρ := Complex.cayleyDiskToUpper z; have hρ : 0 < ρ.im := Complex.im_cayleyDiskToUpper_pos hz
  have hz_ne : z + 1 ≠ 0 := fun h ↦ by
    have hnorm := congrArg norm (eq_neg_of_add_eq_zero_left h); simp at hnorm; linarith
  have hβ_eq : (1 / 2 : ℂ) + Complex.I * ρ = z / (z + 1) := by
    dsimp [ρ]; rw [Complex.cayleyDiskToUpper_apply]; field_simp [Complex.I_ne_zero, hz_ne]; ring
  let β : ℂ := (1 / 2 : ℂ) + Complex.I * ρ; let y := ODE.jostRight Q ρ
  let m : ℝ → ℂ := fun t ↦ y t * Complex.exp (-Complex.I * ρ * (t : ℂ))
  let w : ℝ → ℂ := fun t ↦ Complex.exp (-(t : ℂ) / 2) * m t
  let φ : ℝ → ℂ := fun t ↦ f t * Complex.exp (-(t : ℂ) / 2)
  have hy_diff := jostRight_diff hQ hρ.le; have hy_dcont := jostRight_dcont hQ hρ.le
  obtain ⟨hf_diff, hf_dcont, hf_sol⟩ := ODE.isSchrodingerSol_iff.mp hf
  have hw_eq : w = fun t : ℝ ↦ Complex.exp (-β * (t : ℂ)) * y t := funext fun t ↦ by
    dsimp [w, m, β]; rw [mul_comm (y t), ← mul_assoc, ← Complex.exp_add]; congr 2; ring
  have hm_deriv : ∀ t : ℝ, HasDerivAt m
      ((deriv y t - Complex.I * ρ * y t) * Complex.exp (-Complex.I * ρ * (t : ℂ))) t := fun t ↦
    ((hy_diff t).hasDerivAt.mul (hasDerivAt_cexp_mul (-Complex.I * ρ) t)).congr_deriv (by ring)
  have hw_diff : Differentiable ℝ w := fun t ↦
    ((hasDerivAt_cexp_neg_div_two t).mul (hm_deriv t)).differentiableAt
  have hw_deriv_y : ∀ t : ℝ, deriv w t = Complex.exp (-β * (t : ℂ)) * (deriv y t - β * y t) :=
    fun t ↦ by rw [hw_eq]; exact
      (((hasDerivAt_cexp_mul (-β) t).mul (hy_diff t).hasDerivAt).congr_deriv (by ring)).deriv
  have hw_dcont : Continuous (deriv w) :=
    (show deriv w = _ from funext hw_deriv_y) ▸
      (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-β * (t : ℂ))).mul
        (hy_dcont.sub (continuous_const.mul hy_diff.continuous))
  have hm_dcont : Continuous (deriv m) :=
    (show deriv m = _ from funext fun t ↦ (hm_deriv t).deriv) ▸
      (hy_dcont.sub (continuous_const.mul hy_diff.continuous)).mul (by fun_prop)
  have hw_ftc : ∀ a b, a ≤ b → deriv w b - deriv w a = ∫ t in a..b, ((Q t + (1 / 4 : ℂ)) * w t -
      (2 * z / (z + 1)) * Complex.exp (-(t : ℂ) / 2) * deriv m t) := fun a b hab ↦ by
    have hcomb := intervalIntegral_exp_mul_sol_comb hQ (hQ.isSchrodingerSol_jostRight hρ.le)
      (-β) (-β) hab
    rw [show deriv y b + (-β) * y b = deriv y b - β * y b by ring,
      show deriv y a + (-β) * y a = deriv y a - β * y a by ring,
      ← hw_deriv_y b, ← hw_deriv_y a] at hcomb
    rw [hcomb]; refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hm_t : Complex.exp (-(t : ℂ) / 2) * deriv m t =
        Complex.exp (-β * (t : ℂ)) * (deriv y t - Complex.I * ρ * y t) := by
      rw [(hm_deriv t).deriv]
      have hexp : Complex.exp (-(t : ℂ) / 2) * Complex.exp (-Complex.I * ρ * (t : ℂ)) =
          Complex.exp (-β * (t : ℂ)) := by dsimp [β]; rw [← Complex.exp_add]; congr 1; ring
      linear_combination (deriv y t - Complex.I * ρ * y t) * hexp
    have hβ_sq : β ^ 2 - ρ ^ 2 = (1 / 4 : ℂ) + 2 * β * (Complex.I * ρ) := by
      dsimp [β]; ring_nf; simp only [Complex.I_sq]; ring
    rw [mul_assoc (2 * z / (z + 1)), hm_t, congrFun hw_eq t, mul_div_assoc 2 z (z + 1), ← hβ_eq]
    linear_combination Complex.exp (-β * (t : ℂ)) * y t * hβ_sq
  have h_wronsk : ∀ b ≥ x, (f b * deriv w b - deriv f b * w b) - (f x * deriv w x -
      deriv f x * w x) = -(2 * z / (z + 1)) * ∫ t in x..b, φ t * deriv m t := fun b hxb ↦ by
    have hS_int : IntervalIntegrable (fun t ↦ (Q t + (1 / 4 : ℂ)) * w t -
        (2 * z / (z + 1)) * Complex.exp (-(t : ℂ) / 2) * deriv m t) volume x b :=
      ((show (fun t ↦ (Q t + (1 / 4 : ℂ)) * w t) = fun t ↦ (Q t - -(1 / 4 : ℂ)) * w t from
          funext fun _ ↦ by ring) ▸ schrodinger_rhs_intervalIntegrable hQ (-(1 / 4 : ℂ))
          hw_diff.continuous x b).sub
        (((continuous_const.mul (by fun_prop)).mul hm_dcont).intervalIntegrable x b)
    have hf''_int : IntervalIntegrable (fun t ↦ (Q t + (1 / 4 : ℂ)) * f t) volume x b :=
      (show (fun t ↦ (Q t + (1 / 4 : ℂ)) * f t) = fun t ↦ (Q t - -(1 / 4 : ℂ)) * f t from
        funext fun _ ↦ by ring) ▸ schrodinger_rhs_intervalIntegrable hQ (-(1 / 4 : ℂ))
        hf_diff.continuous x b
    have hf_ftc : ∀ t ∈ Icc x b, deriv f t - deriv f x =
        ∫ s in x..t, (Q s + (1 / 4 : ℂ)) * f s := fun t _ ↦ by
      rw [hf_sol x t]; refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [sub_eq_add_neg, show -(Complex.I / 2) ^ 2 = (1 / 4 : ℂ) by
        rw [div_pow, Complex.I_sq]; norm_num]
    rw [wronskian_sub_eq_integral hxb hf_diff hf_dcont hw_diff hw_dcont hf''_int hS_int hf_ftc
      (fun t ht ↦ hw_ftc x t ht.1), ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ by dsimp [φ]; ring
  have h_ibp_phi : ∀ b ≥ x, ∫ t in x..b, φ t * deriv m t =
      (φ b * (m b - 1) - φ x * (m x - 1)) - ∫ t in x..b, deriv φ t * (m t - 1) := fun b _ ↦ by
    have hφ_deriv : ∀ t : ℝ, HasDerivAt φ
        ((deriv f t - (1 / 2 : ℂ) * f t) * Complex.exp (-(t : ℂ) / 2)) t := fun t ↦
      ((hf_diff t).hasDerivAt.mul (hasDerivAt_cexp_neg_div_two t)).congr_deriv (by ring)
    have hφ_dcont : Continuous (deriv φ) :=
      (show deriv φ = _ from funext fun t ↦ (hφ_deriv t).deriv) ▸
        (hf_dcont.sub (continuous_const.mul hf_diff.continuous)).mul (by fun_prop)
    have hexp_cont : Continuous (fun s : ℝ ↦ Complex.exp (-Complex.I * ρ * (s : ℂ))) := by
      fun_prop
    have hi1 : IntervalIntegrable (fun t ↦ deriv φ t * (m t - 1)) volume x b :=
      (hφ_dcont.mul ((hy_diff.continuous.mul hexp_cont).sub
        continuous_const)).intervalIntegrable x b
    have hi2 : IntervalIntegrable (fun t ↦ φ t * deriv m t) volume x b :=
      ((hf_diff.continuous.mul (by fun_prop : Continuous fun s : ℝ ↦
        Complex.exp (-(s : ℂ) / 2))).mul hm_dcont).intervalIntegrable x b
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦
      ((hφ_deriv t).congr_deriv (hφ_deriv t).deriv.symm).mul
        (by simpa using (hm_deriv t).differentiableAt.hasDerivAt.sub_const 1)) (hi1.add hi2)
    change _ = φ b * (m b - 1) - φ x * (m x - 1) at hftc
    rw [intervalIntegral.integral_add hi1 hi2] at hftc; linear_combination hftc
  have hm_tend : Tendsto (fun t : ℝ ↦ m t - 1) atTop (𝓝 0) := by
    simpa [m, neg_mul] using (hQ.tendsto_jostRight_mul_exp_atTop hρ.le).sub_const 1
  have hprod_int : IntegrableOn (fun t : ℝ ↦ deriv φ t * (m t - 1)) (Ioi x) volume :=
    (continuous_mul_integrableOn_Ioi
      ((hy_diff.continuous.mul (by fun_prop)).sub continuous_const) hm_tend (hφ'_int x)).congr_fun
      (fun _ _ ↦ mul_comm _ _) measurableSet_Ioi
  have h_rhs_tend : Tendsto (fun b : ℝ ↦ -(2 * z / (z + 1)) * ((φ b * (m b - 1) -
      φ x * (m x - 1)) - ∫ t in x..b, deriv φ t * (m t - 1))) atTop (𝓝 (-(2 * z / (z + 1)) *
      ((0 - φ x * (m x - 1)) - ∫ t in Ioi x, deriv φ t * (m t - 1)))) :=
    (((by simpa using (hφ_lim.mul hm_tend).sub_const (φ x * (m x - 1)) :
      Tendsto (fun b : ℝ ↦ φ b * (m b - 1) - φ x * (m x - 1)) atTop
        (𝓝 (0 - φ x * (m x - 1))))).sub
      (intervalIntegral_tendsto_integral_Ioi x hprod_int tendsto_id)).const_mul _
  have heq := tendsto_nhds_unique (hB_lim.sub_const _) (h_rhs_tend.congr' (by
    filter_upwards [eventually_ge_atTop x] with b hxb; rw [← h_ibp_phi b hxb, ← h_wronsk b hxb]))
  rw [heq]; dsimp only [φ]; ring

end Papers.arxiv_2505_02169
