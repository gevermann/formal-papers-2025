module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nada Cvetković, Han Cheng Lie, "Upper and
   lower bounds for local Lipschitz stability of Bayesian posteriors", arXiv:2505.23541,
   https://arxiv.org/abs/2505.23541. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_23541.WassersteinContinuity
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Source Statement Discrepancy and Counterexample (`arXiv:2505.23541`, Section 7)

Formalized counterexample to `\Cref{lemma_Wasserstein_continuity_posterior_to_misfit_map}`
(`L1100–1104`, proof `L2251–2273`) of Cvetković–Lie, *Upper and lower bounds for local Lipschitz
stability of Bayesian posteriors* (`arXiv:2505.23541`).

On `Θ = ℝ` with uniform prior `μ = volume.restrict (Icc 0 1)`, the bounded continuous nonnegative
misfits
`Φ_n θ = log (3 / (2 * (1 + (1 / 2) * cos (2π (n + 1) θ))))` and `Φ θ = log (3 / 2)`
are uniformly bounded (`0 ≤ Φ_n θ ≤ log 3`), have constant evidence `Z_{Φ_n, μ} = Z_{Φ, μ} = 2/3`,
and satisfy `W_p(μ_{Φ_n}, μ_Φ) → 0` for every `1 ≤ p < ∞` (by the Riemann–Lebesgue lemma and
moment convergence), yet `‖ℓ_{Φ_n, μ} - ℓ_{Φ, μ}‖_{L²_μ} = √(1 / 8)` and
`‖Φ_n - Φ‖_{L²_μ} ≥ (2 / 3) * √(1 / 8) > 0` for every `n`, so neither `(ℓ_{Φ_n, μ})` nor `(Φ_n)`
has an `L²_μ`-convergent subsequence.

## Main declarations

* `erratum_lemma7_2_subsequence_convergence_fails`: simultaneous counterexample to both
  subsequence-convergence conclusions of Lemma 7.2 (`L1102–1103`) for all `1 ≤ p < ∞`.

## Source correspondence

* `main.tex` (`arXiv:2505.23541`): Section 7 (`L1100–1104`) and
  Appendix G (`L2203–2308`, proof `L2251–2273`).
-/

public section

namespace Papers.arxiv_2505_23541

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

section Lemma72Erratum

private lemma restrict_Icc_integral_eq_interval {f : ℝ → ℝ} :
    ∫ θ, f θ ∂(volume.restrict (Icc (0 : ℝ) 1)) = ∫ θ in (0 : ℝ)..1, f θ := by
  rw [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
    Measure.restrict_congr_set Ioc_ae_eq_Icc]

private lemma intervalIntegral_cos_two_pi_nat_succ (n : ℕ) :
    ∫ θ in (0 : ℝ)..1, Real.cos (2 * Real.pi * ((n : ℝ) + 1) * θ) = 0 := by
  have hc : (2 * Real.pi * ((n : ℝ) + 1)) ≠ 0 := by positivity
  have hcomp := intervalIntegral.integral_comp_mul_left (fun x ↦ Real.cos x) hc (a := 0) (b := 1)
  simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
  rw [hcomp, integral_cos, Real.sin_zero, sub_zero,
    show 2 * Real.pi * ((n : ℝ) + 1) = ↑(2 * (n + 1)) * Real.pi by push_cast; ring,
    Real.sin_nat_mul_pi, mul_zero]

private lemma intervalIntegral_cos_sq_two_pi_nat_succ (n : ℕ) :
    ∫ θ in (0 : ℝ)..1, Real.cos (2 * Real.pi * ((n : ℝ) + 1) * θ) ^ 2 = 1 / 2 := by
  have hc : (2 * Real.pi * ((n : ℝ) + 1)) ≠ 0 := by positivity
  have hcomp := intervalIntegral.integral_comp_mul_left (fun x ↦ Real.cos x ^ 2) hc
    (a := 0) (b := 1)
  simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
  rw [hcomp, integral_cos_sq, Real.sin_zero, mul_zero, sub_zero,
    show 2 * Real.pi * ((n : ℝ) + 1) = ↑(2 * (n + 1)) * Real.pi by push_cast; ring,
    Real.sin_nat_mul_pi, mul_zero, sub_zero, zero_add]
  have hpos : (↑(2 * (n + 1)) * Real.pi : ℝ) ≠ 0 := by positivity
  field_simp [hpos]

private lemma tendsto_integral_mul_cos_two_pi_nat_succ {g : ℝ → ℝ}
    (hg : Integrable g (volume.restrict (Icc (0 : ℝ) 1))) :
    Tendsto (fun n : ℕ ↦
      ∫ θ, g θ * Real.cos (2 * Real.pi * ((n : ℝ) + 1) * θ) ∂(volume.restrict (Icc (0 : ℝ) 1)))
      atTop (𝓝 0) := by
  let h : ℝ → ℂ := (Icc (0 : ℝ) 1).indicator fun θ ↦ (g θ : ℂ)
  have hh_int : Integrable h volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr (hg.ofReal (𝕜 := ℂ))
  have hrl := Real.tendsto_integral_exp_smul_cocompact h
  have hnat : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)) atTop (cocompact ℝ) :=
    (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).mono_right
      atTop_le_cocompact
  have hcomp := (Complex.reCLM.continuous.tendsto 0).comp (hrl.comp hnat)
  simp only [Function.comp_def, Complex.reCLM_apply, Complex.zero_re] at hcomp
  refine hcomp.congr' (Eventually.of_forall fun n ↦ ?_)
  have hf_int : Integrable (fun v : ℝ ↦ Real.fourierChar (-(v * ((n : ℝ) + 1))) • h v) volume := by
    refine hh_int.norm.mono' ?_ (ae_of_all _ fun v ↦ ?_)
    · have hcont : Continuous (fun v : ℝ ↦ Real.fourierChar (-(v * ((n : ℝ) + 1)))) := by fun_prop
      exact hcont.aestronglyMeasurable.smul hh_int.aestronglyMeasurable
    · rw [Circle.norm_smul]
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hf_int]
  simp only [Complex.reCLM_apply]
  have heq : (fun v : ℝ ↦ (Real.fourierChar (-(v * ((n : ℝ) + 1))) • h v).re) =
      (Icc (0 : ℝ) 1).indicator fun θ ↦ g θ * Real.cos (2 * Real.pi * ((n : ℝ) + 1) * θ) := by
    ext v
    by_cases hv : v ∈ Icc (0 : ℝ) 1
    · simp only [h, Set.indicator_of_mem hv, Real.fourierChar_apply, Circle.smul_def,
        smul_eq_mul, Complex.exp_ofReal_mul_I_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      rw [show 2 * Real.pi * -(v * ((n : ℝ) + 1)) = -(2 * Real.pi * ((n : ℝ) + 1) * v) by ring,
        Real.cos_neg, mul_comm]
    · simp [h, Set.indicator_of_notMem hv]
  rw [heq, integral_indicator measurableSet_Icc]

/-- Counterexample to both subsequence-convergence conclusions of Lemma 7.2 (`L1102–1103`):
with uniform prior `μ = volume.restrict (Icc 0 1)` on `ℝ`, uniformly bounded `C_b(ℝ, ℝ_{\ge 0})`
misfits `Φ_n θ = log (3 / (2 * (1 + (1 / 2) * cos (2π (n + 1) θ))))`, and `Φ θ = log (3 / 2)`,
all hypotheses hold (`Z_{Φ_n, μ} = Z_{Φ, μ} = 2 / 3` and `W_p(μ_{Φ_n}, μ_Φ) → 0` for every
`1 ≤ p < ∞`), yet every term satisfies `‖ℓ_{Φ_n, μ} - ℓ_{Φ, μ}‖_{L²_μ} = √(1 / 8)` and
`‖Φ_n - Φ‖_{L²_μ} ≥ (2 / 3) * √(1 / 8) > 0`, precluding any `L²_μ`-convergent subsequence. -/
theorem erratum_lemma7_2_subsequence_convergence_fails :
    let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
    let Φ : ℝ → ℝ := fun _ ↦ Real.log (3 / 2)
    let Φ_n : ℕ → ℝ → ℝ :=
      fun n θ ↦ Real.log (3 / (2 * (1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * ((n : ℝ) + 1) * θ))))
    IsProbabilityMeasure μ ∧
      (∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ∞ → TauCeti.HasFiniteMoment p μ) ∧
      (∀ θ, 0 ≤ Φ θ) ∧ Continuous Φ ∧ (∀ θ, Φ θ ≤ Real.log 3) ∧
      (∀ n θ, 0 ≤ Φ_n n θ) ∧ (∀ n, Continuous (Φ_n n)) ∧ (∀ n θ, Φ_n n θ ≤ Real.log 3) ∧
      IsProbabilityMeasure (gibbsPosterior μ Φ) ∧
      (∀ n, IsProbabilityMeasure (gibbsPosterior μ (Φ_n n))) ∧
      (∀ n, gibbsPartition μ (Φ_n n) = gibbsPartition μ Φ) ∧
      (∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ∞ →
        Tendsto (fun n ↦ TauCeti.wassersteinEDist p (gibbsPosterior μ (Φ_n n))
          (gibbsPosterior μ Φ)) atTop (𝓝 0)) ∧
      (∀ n, lpNorm (fun θ ↦ gibbsDensity μ (Φ_n n) θ - gibbsDensity μ Φ θ) 2 μ = √(1 / 8)) ∧
      (∀ n, (2 / 3 : ℝ) * √(1 / 8) ≤ lpNorm (fun θ ↦ Φ_n n θ - Φ θ) 2 μ) ∧
      (∀ φ : ℕ → ℕ, StrictMono φ →
        ¬ Tendsto (fun k ↦ lpNorm (fun θ ↦ gibbsDensity μ (Φ_n (φ k)) θ - gibbsDensity μ Φ θ) 2 μ)
          atTop (𝓝 0)) ∧
      (∀ φ : ℕ → ℕ, StrictMono φ →
        ¬ Tendsto (fun k ↦ lpNorm (fun θ ↦ Φ_n (φ k) θ - Φ θ) 2 μ) atTop (𝓝 0)) := by
  intro μ Φ Φ_n
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  have hmom : ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ∞ → TauCeti.HasFiniteMoment p μ := fun p _ _ ↦
    TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (0 : ℝ) (Metric.isBounded_Icc 0 1)
      (ae_restrict_mem measurableSet_Icc)
  have hΦ_nn : ∀ θ, 0 ≤ Φ θ := fun _ ↦ Real.log_nonneg (by norm_num)
  have hΦ_le : ∀ θ, Φ θ ≤ Real.log 3 := fun _ ↦ Real.log_le_log (by norm_num) (by norm_num)
  have hΦ_cont : Continuous Φ := continuous_const
  have hcos_bds : ∀ n θ,
      1 ≤ 2 * (1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * ((n : ℝ) + 1) * θ)) ∧
      2 * (1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * ((n : ℝ) + 1) * θ)) ≤ 3 := fun n θ ↦ by
    have h1 := Real.neg_one_le_cos (2 * Real.pi * ((n : ℝ) + 1) * θ)
    have h2 := Real.cos_le_one (2 * Real.pi * ((n : ℝ) + 1) * θ)
    exact ⟨by linarith, by linarith⟩
  have harg_bds : ∀ n θ,
      1 ≤ 3 / (2 * (1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * ((n : ℝ) + 1) * θ))) ∧
      3 / (2 * (1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * ((n : ℝ) + 1) * θ))) ≤ 3 := fun n θ ↦ by
    obtain ⟨hl, hu⟩ := hcos_bds n θ
    refine ⟨(one_le_div (by positivity)).mpr hu, (div_le_iff₀ (by positivity)).mpr (by linarith)⟩
  have hΦn_nn : ∀ n θ, 0 ≤ Φ_n n θ := fun n θ ↦ Real.log_nonneg (harg_bds n θ).1
  have hΦn_le : ∀ n θ, Φ_n n θ ≤ Real.log 3 := fun n θ ↦
    Real.log_le_log (by linarith [(harg_bds n θ).1]) (harg_bds n θ).2
  have hΦn_cont : ∀ n, Continuous (Φ_n n) := fun n ↦ by
    refine Continuous.log ?_ fun θ ↦ by linarith [(harg_bds n θ).1]
    exact continuous_const.div (by fun_prop) fun θ ↦ by linarith [(hcos_bds n θ).1]
  have hexp_Φ : ∀ θ, Real.exp (-Φ θ) = 2 / 3 := fun θ ↦ by
    dsimp only [Φ]; rw [Real.exp_neg, Real.exp_log (by norm_num), inv_div]
  have hexp_Φn : ∀ n θ, Real.exp (-Φ_n n θ) =
      (2 / 3 : ℝ) * (1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * ((n : ℝ) + 1) * θ)) := fun n θ ↦ by
    have hpos : 0 < 3 / (2 * (1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * ((n : ℝ) + 1) * θ))) :=
      by linarith [(harg_bds n θ).1]
    dsimp only [Φ_n]; rw [Real.exp_neg, Real.exp_log hpos, inv_div]
    ring
  have hp : IsProbabilityMeasure (gibbsPosterior μ Φ) :=
    isProbabilityMeasure_gibbsPosterior
      ((Real.continuous_exp.comp hΦ_cont.neg).continuousOn.integrableOn_Icc)
  have hp_n : ∀ n, IsProbabilityMeasure (gibbsPosterior μ (Φ_n n)) := fun n ↦
    isProbabilityMeasure_gibbsPosterior
      ((Real.continuous_exp.comp (hΦn_cont n).neg).continuousOn.integrableOn_Icc)
  have hZ : gibbsPartition μ Φ = 2 / 3 := by
    rw [gibbsPartition_eq_integral]
    simp_rw [hexp_Φ]
    rw [integral_const, probReal_univ, one_smul]
  have hZ_n : ∀ n, gibbsPartition μ (Φ_n n) = 2 / 3 := fun n ↦ by
    rw [gibbsPartition_eq_integral]
    simp_rw [hexp_Φn]
    have hcos_int : Integrable (fun θ ↦ Real.cos (2 * Real.pi * ((n : ℝ) + 1) * θ)) μ :=
      (by fun_prop : Continuous fun θ ↦
        Real.cos (2 * Real.pi * ((n : ℝ) + 1) * θ)).continuousOn.integrableOn_Icc
    rw [integral_const_mul,
      integral_add (integrable_const (1 : ℝ)) (hcos_int.const_mul (1 / 2 : ℝ)),
      integral_const, probReal_univ, one_smul, integral_const_mul,
      restrict_Icc_integral_eq_interval, intervalIntegral_cos_two_pi_nat_succ,
      mul_zero, add_zero, mul_one]
  have hZ_eq : ∀ n, gibbsPartition μ (Φ_n n) = gibbsPartition μ Φ := fun n ↦
    (hZ_n n).trans hZ.symm
  have hdens : ∀ θ, gibbsDensity μ Φ θ = 1 := fun θ ↦ by
    rw [gibbsDensity_apply, hZ, hexp_Φ θ]; norm_num
  have hdens_n : ∀ n θ, gibbsDensity μ (Φ_n n) θ =
      1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * ((n : ℝ) + 1) * θ) := fun n θ ↦ by
    rw [gibbsDensity_apply, hZ_n, hexp_Φn]; ring
  have hW : ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ∞ →
      Tendsto (fun n ↦ TauCeti.wassersteinEDist p (gibbsPosterior μ (Φ_n n))
        (gibbsPosterior μ Φ)) atTop (𝓝 0) := by
    intro p hp1 hp_top
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
    let μs : ℕ → ProbabilityMeasure ℝ := fun n ↦ ⟨gibbsPosterior μ (Φ_n n), hp_n n⟩
    let μ0 : ProbabilityMeasure ℝ := ⟨gibbsPosterior μ Φ, hp⟩
    have hmom0 : TauCeti.HasFiniteMoment p (μ0 : Measure ℝ) :=
      hasFiniteMoment_gibbsPosterior_of_nonneg (hmom p hp1 hp_top) (ae_of_all _ hΦ_nn) hp
    have hW' : Tendsto (fun n ↦ TauCeti.wassersteinEDist p (μs n : Measure ℝ) (μ0 : Measure ℝ))
        atTop (𝓝 0) := by
      refine tendsto_wassersteinEDist_of_forall_tendsto_integral_p_growth hp0 hp_top hmom0 (0 : ℝ)
        fun f hf_cont _ ↦ ?_
      have hf_int : Integrable f μ := hf_cont.continuousOn.integrableOn_Icc
      have hpost0 : ∫ y, f y ∂(μ0 : Measure ℝ) = ∫ θ, f θ ∂μ := by
        change ∫ y, f y ∂(gibbsPosterior μ Φ) = ∫ θ, f θ ∂μ
        rw [integral_gibbsPosterior_eq hp f]
        simp_rw [hdens, one_smul]
      have hcos_tend : Tendsto (fun n : ℕ ↦
          ∫ θ, f θ * Real.cos (2 * Real.pi * ((n : ℝ) + 1) * θ) ∂μ) atTop (𝓝 0) :=
        tendsto_integral_mul_cos_two_pi_nat_succ hf_int
      have hlim := (hcos_tend.const_mul (1 / 2 : ℝ)).const_add (∫ θ, f θ ∂μ)
      simp only [mul_zero, add_zero] at hlim
      rw [hpost0]
      refine hlim.congr' (Eventually.of_forall fun n ↦ ?_)
      change ∫ θ, f θ ∂μ + (1 / 2 : ℝ) *
          ∫ θ, f θ * Real.cos (2 * Real.pi * ((n : ℝ) + 1) * θ) ∂μ =
        ∫ y, f y ∂(gibbsPosterior μ (Φ_n n))
      rw [integral_gibbsPosterior_eq (hp_n n) f]
      have hprod_int : Integrable (fun θ ↦
          (1 / 2 : ℝ) * (f θ * Real.cos (2 * Real.pi * ((n : ℝ) + 1) * θ))) μ := by
        refine hf_int.norm.mono' ?_ (ae_of_all _ fun θ ↦ ?_)
        · have hcont : Continuous fun θ ↦
              (1 / 2 : ℝ) * (f θ * Real.cos (2 * Real.pi * ((n : ℝ) + 1) * θ)) := by fun_prop
          exact hcont.aestronglyMeasurable
        · rw [norm_mul, norm_mul, Real.norm_of_nonneg (by norm_num)]
          calc (1 / 2 : ℝ) * (‖f θ‖ * ‖Real.cos (2 * Real.pi * ((n : ℝ) + 1) * θ)‖)
              ≤ 1 * (‖f θ‖ * 1) := by
                gcongr
                · norm_num
                · rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _
            _ = ‖f θ‖ := by ring
      have hsplit : (fun θ ↦ gibbsDensity μ (Φ_n n) θ • f θ) =
          fun θ ↦ f θ + (1 / 2 : ℝ) * (f θ * Real.cos (2 * Real.pi * ((n : ℝ) + 1) * θ)) := by
        ext θ; rw [smul_eq_mul, hdens_n]; ring
      rw [hsplit, integral_add hf_int hprod_int, integral_const_mul]
    exact hW'
  have hmem_dens : ∀ n, MemLp (fun θ ↦ gibbsDensity μ (Φ_n n) θ - gibbsDensity μ Φ θ) 2 μ :=
    fun n ↦ (memLp_top_of_bound (by
      have hc : Continuous fun θ ↦ gibbsDensity μ (Φ_n n) θ - gibbsDensity μ Φ θ := by
        simp_rw [hdens_n, hdens]; fun_prop
      exact hc.aestronglyMeasurable) (1 / 2 : ℝ) (ae_of_all _ fun θ ↦ by
        rw [hdens_n, hdens, add_sub_cancel_left, Real.norm_eq_abs, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        exact mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one _))).mono_exponent le_top
  have hl2_dens : ∀ n,
      lpNorm (fun θ ↦ gibbsDensity μ (Φ_n n) θ - gibbsDensity μ Φ θ) 2 μ = √(1 / 8) := fun n ↦ by
    rw [lpNorm_two_eq_sqrt_integral_sq (hmem_dens n)]
    have hsq_eq : (fun θ ↦ (gibbsDensity μ (Φ_n n) θ - gibbsDensity μ Φ θ) ^ 2) =
        fun θ ↦ (1 / 4 : ℝ) * Real.cos (2 * Real.pi * ((n : ℝ) + 1) * θ) ^ 2 := by
      ext θ; rw [hdens_n, hdens]; ring
    rw [hsq_eq, integral_const_mul, restrict_Icc_integral_eq_interval,
      intervalIntegral_cos_sq_two_pi_nat_succ]
    norm_num
  have hl2_misfit : ∀ n, (2 / 3 : ℝ) * √(1 / 8) ≤ lpNorm (fun θ ↦ Φ_n n θ - Φ θ) 2 μ :=
    fun n ↦ by
      have hmem_m : MemLp (fun θ ↦ Φ_n n θ - Φ θ) 2 μ :=
        (memLp_top_of_bound ((hΦn_cont n).sub hΦ_cont).aestronglyMeasurable (Real.log 3)
          (ae_of_all _ fun θ ↦ by
            rw [Real.norm_eq_abs, abs_le]
            change -(Real.log 3) ≤ Φ_n n θ - Φ θ ∧ Φ_n n θ - Φ θ ≤ Real.log 3
            exact ⟨by linarith [hΦn_nn n θ, hΦ_le θ],
              by linarith [hΦn_le n θ, hΦ_nn θ]⟩)).mono_exponent le_top
      have hpt : ∀ θ, |gibbsDensity μ (Φ_n n) θ - gibbsDensity μ Φ θ| ≤
          (3 / 2 : ℝ) * |Φ_n n θ - Φ θ| := fun θ ↦ by
        rw [gibbsDensity_apply, gibbsDensity_apply, hZ_n, hZ, ← mul_sub, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < (2 / 3 : ℝ)⁻¹)]
        have hlip := (abs_exp_neg_sub_exp_neg_ge_and_le (Φ_n n θ) (Φ θ)).2
        have hmax : Real.exp (-Φ_n n θ) ⊔ Real.exp (-Φ θ) ≤ 1 :=
          max_le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hΦn_nn n θ)))
            (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hΦ_nn θ)))
        have hle1 := hlip.trans (mul_le_of_le_one_left (abs_nonneg _) hmax)
        calc ((2 / 3 : ℝ)⁻¹ * |Real.exp (-Φ_n n θ) - Real.exp (-Φ θ)|)
            = (3 / 2 : ℝ) * |Real.exp (-Φ_n n θ) - Real.exp (-Φ θ)| := by norm_num
          _ ≤ (3 / 2 : ℝ) * |Φ_n n θ - Φ θ| := mul_le_mul_of_nonneg_left hle1 (by norm_num)
      have hint_d : Integrable (fun θ ↦ (gibbsDensity μ (Φ_n n) θ - gibbsDensity μ Φ θ) ^ 2) μ :=
        (hmem_dens n).integrable_sq
      have hint_m : Integrable (fun θ ↦ ((3 / 2 : ℝ) ^ 2 * (Φ_n n θ - Φ θ) ^ 2)) μ :=
        hmem_m.integrable_sq.const_mul _
      have hint_le : ∫ θ, (gibbsDensity μ (Φ_n n) θ - gibbsDensity μ Φ θ) ^ 2 ∂μ ≤
          (3 / 2 : ℝ) ^ 2 * ∫ θ, (Φ_n n θ - Φ θ) ^ 2 ∂μ := by
        rw [← integral_const_mul]
        refine integral_mono hint_d hint_m fun θ ↦ ?_
        have hsq := pow_le_pow_left₀ (abs_nonneg _) (hpt θ) 2
        simpa only [sq_abs, mul_pow] using hsq
      have hsq' := Real.sqrt_le_sqrt hint_le
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num),
        ← lpNorm_two_eq_sqrt_integral_sq (hmem_dens n),
        ← lpNorm_two_eq_sqrt_integral_sq hmem_m, hl2_dens n] at hsq'
      linarith
  have hsub_dens : ∀ φ : ℕ → ℕ, StrictMono φ →
      ¬ Tendsto (fun k ↦ lpNorm (fun θ ↦ gibbsDensity μ (Φ_n (φ k)) θ - gibbsDensity μ Φ θ) 2 μ)
        atTop (𝓝 0) := fun φ _ ht ↦ by
    obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < √(1 / 8)))).exists
    rw [hl2_dens (φ k)] at hk
    exact lt_irrefl _ hk
  have hsub_misfit : ∀ φ : ℕ → ℕ, StrictMono φ →
      ¬ Tendsto (fun k ↦ lpNorm (fun θ ↦ Φ_n (φ k) θ - Φ θ) 2 μ) atTop (𝓝 0) := fun φ _ ht ↦ by
    have hc : 0 < (2 / 3 : ℝ) * √(1 / 8) := by positivity
    obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds hc)).exists
    exact lt_irrefl _ (hk.trans_le (hl2_misfit (φ k)))
  exact ⟨hμ_prob, hmom, hΦ_nn, hΦ_cont, hΦ_le, hΦn_nn, hΦn_cont, hΦn_le, hp, hp_n, hZ_eq, hW,
    hl2_dens, hl2_misfit, hsub_dens, hsub_misfit⟩

end Lemma72Erratum

end Papers.arxiv_2505_23541
