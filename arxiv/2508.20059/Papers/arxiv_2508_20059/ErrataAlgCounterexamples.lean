module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Le Corre, Julien Cardinal, Ana
   Bušić, "Moment Constrained Optimal Transport for Thermostatically Controlled Loads",
   arXiv:2508.20059, https://arxiv.org/abs/2508.20059. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_20059.Defs
public import Papers.arxiv_2508_20059.DualCalculus
public import Papers.arxiv_2508_20059.Duality
public import Papers.arxiv_2508_20059.StrongDuality
public import Papers.arxiv_2508_20059.DualSGD
public import Papers.arxiv_2508_20059.WaterHeater

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Witnessed Counterexamples for Regularity, Gradient Sign, and Importance Sampling Errata

Formal counterexamples on genuine canonical domains demonstrating `(A2)` without finite relative
entropy, the gradient-sign mismatch in Proposition 2 and Algorithm 1, and importance-sampling
optimal proposal failure in Eq. `\eqref{e:MinG}` (`arXiv:2508.20059`):

1. `erratum3b_a2_without_kl_infeasible`: Assumption `(A2)` (`main.tex:298-300`) without
   `D_{\mathrm{KL}} < \infty` allows MCOT-C to be infeasible (`primalValue = \infty`) even on
   compactly supported measures with positive variance.
2. `erratum4_prop2_sign_and_sgd_ascent` and `erratum4_literal_sgd_exits_cone`: Proposition 2
   (`main.tex:382`) and Algorithms 1–2 / Online SGD (`main.tex:458, 660, 861`) omit the minus sign
   in `\nabla \mathcal{J}(\zeta) = -\langle \mu^{\varepsilon\zeta}, f \rangle`, causing literal
   updates to step uphill on `\mathcal{J}` and exit `\mathbb{R}_{\ge 0}^A`.
3. `erratum5_minG_zero_mean` and `erratum5_minG_sign_changing`: Eq. `\eqref{e:MinG}`
   (`main.tex:433`) fails when `\int f = 0` or `f` changes sign.
-/

public section

open MeasureTheory InformationTheory Real Set Filter Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2508_20059

private lemma integral_half_dirac_add {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (x y : α) (g : α → ℝ) :
    ∫ z, g z ∂((ENNReal.ofReal (1 / 2) • Measure.dirac x) +
      (ENNReal.ofReal (1 / 2) • Measure.dirac y)) = (1 / 2 : ℝ) * g x + (1 / 2 : ℝ) * g y := by
  rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (by norm_num)]
  simp only [smul_eq_mul]

section Erratum3bA2FiniteKL

/-- First marginal `\delta_0` on `ℝ` for the `(A2)` finite-KL counterexample. -/
noncomputable def a2Mu1 : Measure ℝ := Measure.dirac 0

/-- Compactly supported binary measure `\frac{1}{2}\delta_1 + \frac{1}{2}\delta_2` on `ℝ`. -/
noncomputable def a2Mu2 : Measure ℝ :=
  (ENNReal.ofReal (1 / 2) • Measure.dirac (1 : ℝ)) +
  (ENNReal.ofReal (1 / 2) • Measure.dirac (2 : ℝ))

private instance instIsProbA2Mu2 : IsProbabilityMeasure a2Mu2 := by
  refine ⟨?_⟩
  simp only [a2Mu2, FunLike.coe_add, Pi.add_apply, smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

/-- Bounded continuous feature `y \mapsto \max(-1, \min(2, y))` on `ℝ`. -/
def a2Feat (y : ℝ) (_ : Fin 1) : ℝ := max (-1) (min 2 y)

private lemma a2_regularity :
    MCOTRegularity (fun _ : ℝ ↦ ()) a2Mu1 a2Mu2 (fun _ ↦ 0) a2Feat 1 where
  eps_pos := zero_lt_one
  prob_fst := by unfold a2Mu1; infer_instance
  prob_snd := inferInstance
  meas_init := measurable_const
  meas_fiber _ := by simp
  meas_eq_init := by
    rw [show {p : ℝ × ℝ | (() : Unit) = ()} = Set.univ from by ext p; simp]
    exact MeasurableSet.univ
  meas_cost := measurable_const
  cost_nonneg _ := le_rfl
  cost_bdd := ⟨0, le_rfl, fun _ ↦ le_rfl⟩
  meas_feat := measurable_pi_iff.mpr fun _ ↦
    measurable_const.max (measurable_const.min measurable_id)
  feat_bdd := ⟨2, by norm_num, fun y _ ↦ by
    dsimp only [a2Feat]
    exact abs_le.mpr ⟨le_trans (by norm_num) (le_max_left _ _),
      max_le (by norm_num) (min_le_left _ _)⟩⟩
  ae_fiber_pos := by filter_upwards with _; simp

/-- Counterexample to `(A2)` (`main.tex:298-300`): omitting finite relative entropy from `(A2)`
allows compactly supported `\mu_1, \mu_2` with `\mathrm{Var}_{\mu_2}(Y) = 1/4 > 0` and literal
perturbation feasibility (`\gamma_r = \delta_{(0,-1)}`), while every finite-KL plan violates
`\mathcal{P}_f` and `primalValue = \infty`. -/
theorem erratum3b_a2_without_kl_infeasible :
    MCOTRegularity (fun _ : ℝ ↦ ()) a2Mu1 a2Mu2 (fun _ ↦ 0) a2Feat 1 ∧
    (0 < ∫ y : ℝ, y ^ 2 ∂a2Mu2 - (∫ y : ℝ, y ∂a2Mu2) ^ 2) ∧
    (∀ r : Fin 1 → ℝ, (-1 / 2 : ℝ) < r 0 → r 0 < 1 / 2 →
      ∃ γ ∈ initPreservingPlans (fun _ : ℝ ↦ ()) a2Mu1, γ.snd ∈ perturbedMomentSet a2Feat r) ∧
    ¬ SlaterFeasible (fun _ : ℝ ↦ ()) a2Mu1 a2Mu2 (fun _ ↦ 0) a2Feat ∧
    primalValue (fun _ : ℝ ↦ ()) a2Mu1 a2Mu2 (fun _ ↦ 0) a2Feat 1 = ∞ := by
  have ha2Int (g : ℝ → ℝ) : ∫ y, g y ∂a2Mu2 = (1 / 2 : ℝ) * g 1 + (1 / 2 : ℝ) * g 2 := by
    unfold a2Mu2
    exact integral_half_dirac_add 1 2 g
  have hno_kl_feas : ∀ γ ∈ initPreservingPlans (fun _ : ℝ ↦ ()) a2Mu1,
      klDiv γ (a2Mu1.prod a2Mu2) ≠ ∞ → ¬ γ.snd ∈ momentSet a2Feat := by
    intro γ hγ hkl hmom
    have : IsProbabilityMeasure γ := hγ.1
    have : IsProbabilityMeasure γ.snd := hmom.1
    have hγ_ac : γ ≪ a2Mu1.prod a2Mu2 := (klDiv_ne_top_iff.mp hkl).1
    let S : Set ℝ := {(1 : ℝ), (2 : ℝ)}
    have hS : MeasurableSet S := (measurableSet_singleton _).insert _
    have hnull_prod : (a2Mu1.prod a2Mu2) (Set.univ ×ˢ Sᶜ) = 0 := by
      rw [Measure.prod_prod]
      have hμ2 : a2Mu2 Sᶜ = 0 := by
        simp [a2Mu2, S, Measure.dirac_apply' _ hS.compl]
      simp [hμ2]
    have hpre : (Prod.snd ⁻¹' Sᶜ : Set (ℝ × ℝ)) = Set.univ ×ˢ Sᶜ := by ext p; simp
    have hnull_snd : γ.snd Sᶜ = 0 := by
      rw [Measure.snd_apply hS.compl, hpre]
      exact hγ_ac hnull_prod
    have hae : ∀ᵐ y ∂γ.snd, y ∈ S := ae_iff.mpr hnull_snd
    have hge1 : ∀ᵐ y ∂γ.snd, (1 : ℝ) ≤ a2Feat y 0 := by
      filter_upwards [hae] with y hy
      rcases hy with rfl | rfl <;> norm_num [a2Feat]
    have hint_f := (hmom.2 0).1
    have hle_int := integral_mono_ae (integrable_const (1 : ℝ)) hint_f hge1
    rw [integral_const, probReal_univ, one_smul] at hle_int
    have hle0 := (hmom.2 0).2
    simp only [Pi.zero_apply] at hle0
    linarith
  refine ⟨a2_regularity, ?_, ?_, ?_, ?_⟩
  · rw [ha2Int, ha2Int]; norm_num
  · intro r hr_lo _
    let γ : Measure (ℝ × ℝ) := Measure.dirac (0, -1)
    refine ⟨γ, ⟨by dsimp only [γ]; infer_instance, ?_, ?_⟩, ?_⟩
    · ext s hs
      rw [Measure.fst_apply hs, Measure.dirac_apply' _ (hs.preimage measurable_fst),
        a2Mu1, Measure.dirac_apply' _ hs]
      rfl
    · simp
    · rw [show γ.snd = Measure.dirac (-1) from by
        ext s hs
        rw [Measure.snd_apply hs, Measure.dirac_apply' _ (hs.preimage measurable_snd),
          Measure.dirac_apply' _ hs]
        rfl]
      refine ⟨inferInstance, fun a ↦ ⟨integrable_dirac (by simp), ?_⟩⟩
      rw [integral_dirac]
      fin_cases a
      simpa [a2Feat] using le_trans (by norm_num : (-1 : ℝ) ≤ -1 / 2) hr_lo.le
  · rintro ⟨r₀, γ₀, hr₀, hγ₀, hkl₀, _, hmom₀⟩
    refine hno_kl_feas γ₀ hγ₀ hkl₀ ⟨hmom₀.1, fun a ↦ ⟨(hmom₀.2 a).1, ?_⟩⟩
    have hm0 := (hmom₀.2 a).2
    simp only [Pi.zero_apply] at hm0 ⊢
    linarith
  · rw [primalValue_def]
    refine le_antisymm le_top (le_iInf fun γ ↦ le_iInf fun hγ ↦ le_iInf fun hmom ↦ ?_)
    by_cases hkl : klDiv γ (a2Mu1.prod a2Mu2) = ∞
    · rw [primalObj_eq_top (fun h ↦ h.2 hkl)]
    · exact False.elim (hno_kl_feas γ hγ hkl hmom)

end Erratum3bA2FiniteKL

section Erratum4And5AlgSigns

private lemma whBenchmark_log_integrable :
    Integrable (fun x ↦ Real.log (whBenchmarkMu2.real
      {y' | trajInit y' = trajInit x})) whBenchmarkMu1 := by
  rw [whBenchmarkMu1_def, TauCeti.Probability.empiricalFiniteMeasure_toMeasure]
  exact integrable_finsetSum_measure.mpr fun _ _ ↦
    (integrable_dirac (by simp)).smul_measure (by simp)

private lemma whBenchmark_ratio_eq (xOff xOn : Trajectory 1) (hne : xOff ≠ xOn) :
    Real.exp (gibbsLogRatio trajInit whBenchmarkMu2 whBenchmarkCost
      whBenchmarkFeat 1 0 xOff xOn) =
      Real.exp (-1) * Real.exp (gibbsLogRatio trajInit whBenchmarkMu2 whBenchmarkCost
        whBenchmarkFeat 1 0 xOff xOff) := by
  rw [← Real.exp_add, gibbsLogRatio_def, gibbsLogRatio_def]
  have h00 : whBenchmarkCost (xOff, xOff) = 0 := by
    rw [whBenchmarkCost_def]; exact (indicatorCost_eq_zero_iff _ _).mpr rfl
  have h01 : whBenchmarkCost (xOff, xOn) = 1 := by
    rw [whBenchmarkCost_def]; exact (indicatorCost_eq_one_iff _ _).mpr hne
  simp only [inv_one, one_mul, dualTilt_def, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    neg_zero, zero_sub, h00, h01]
  ring_nf

private lemma whBenchmark_int_feat_neg :
    ∫ y, whBenchmarkFeat y 0 ∂gibbsMarginal trajInit whBenchmarkMu1 whBenchmarkMu2
      whBenchmarkCost whBenchmarkFeat 1 0 < 0 := by
  have hreg := whBenchmark_joint_nonvacuity.1
  have hne01 : trajInit whTraj10 ≠ trajInit whTraj00 := trajInit_whTraj00_ne_whTraj10.symm
  have hne10 : trajInit whTraj00 ≠ trajInit whTraj10 := trajInit_whTraj00_ne_whTraj10
  have heq01 : trajInit whTraj01 = trajInit whTraj00 := trajInit_whTraj00_eq_01.symm
  have heq11 : trajInit whTraj11 = trajInit whTraj10 := trajInit_whTraj10_eq_11.symm
  have hw_0 : ∀ y : Trajectory 1, trajInit y = trajInit whTraj00 →
      importanceWeight trajInit whBenchmarkMu1 whBenchmarkMu2
        whBenchmarkCost whBenchmarkFeat 1 0 y =
        (1 / 2 : ℝ) * Real.exp (gibbsLogRatio trajInit whBenchmarkMu2 whBenchmarkCost
          whBenchmarkFeat 1 0 whTraj00 y) := fun y hy ↦ by
    rw [importanceWeight_def, whBenchmark_integral_mu1]
    rw [Set.indicator_of_mem hy.symm,
      Set.indicator_of_notMem (by rw [Set.mem_ofPred_eq, hy]; exact hne01)]
    ring
  have hw_1 : ∀ y : Trajectory 1, trajInit y = trajInit whTraj10 →
      importanceWeight trajInit whBenchmarkMu1 whBenchmarkMu2
        whBenchmarkCost whBenchmarkFeat 1 0 y =
        (1 / 2 : ℝ) * Real.exp (gibbsLogRatio trajInit whBenchmarkMu2 whBenchmarkCost
          whBenchmarkFeat 1 0 whTraj10 y) := fun y hy ↦ by
    rw [importanceWeight_def, whBenchmark_integral_mu1]
    rw [Set.indicator_of_notMem (by rw [Set.mem_ofPred_eq, hy]; exact hne10),
      Set.indicator_of_mem hy.symm]
    ring
  rw [integral_gibbsMarginal_eq_integral_importanceWeight hreg 0, whBenchmark_integral_mu2]
  rw [hw_0 whTraj00 rfl, hw_0 whTraj01 heq01, hw_1 whTraj10 rfl, hw_1 whTraj11 heq11]
  have hf := whBenchmarkFeat_vals 0
  rw [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2,
    whBenchmark_ratio_eq whTraj00 whTraj01 whTraj00_ne_whTraj01,
    whBenchmark_ratio_eq whTraj10 whTraj11 whTraj10_ne_whTraj11]
  have hp0 : 0 < Real.exp (gibbsLogRatio trajInit whBenchmarkMu2 whBenchmarkCost
      whBenchmarkFeat 1 0 whTraj00 whTraj00) := Real.exp_pos _
  have hp1 : 0 < Real.exp (gibbsLogRatio trajInit whBenchmarkMu2 whBenchmarkCost
      whBenchmarkFeat 1 0 whTraj10 whTraj10) := Real.exp_pos _
  have hexp_neg1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  nlinarith

/-- Counterexample to Proposition 2 (`main.tex:382`) and Algorithm 1 (`main.tex:458`):
on `whBenchmark`, `rescaledDualGrad` at `0` has opposite sign to `+\int f \, d\mu^0`, and
literal Algorithm 1 strictly increases `rescaledDual` for small positive step sizes `\rho > 0`. -/
theorem erratum4_prop2_sign_and_sgd_ascent :
    let μ₀ := gibbsMarginal trajInit whBenchmarkMu1 whBenchmarkMu2
      whBenchmarkCost whBenchmarkFeat 1 0
    (rescaledDualGrad trajInit whBenchmarkMu1 whBenchmarkMu2
      whBenchmarkCost whBenchmarkFeat 1 0) (fun _ ↦ 1) ≠ (∫ y, whBenchmarkFeat y 0 ∂μ₀) ∧
    ∃ ρ > 0, rescaledDual trajInit whBenchmarkMu1 whBenchmarkMu2
        whBenchmarkCost whBenchmarkFeat 1 0 <
      rescaledDual trajInit whBenchmarkMu1 whBenchmarkMu2
        whBenchmarkCost whBenchmarkFeat 1
        (sgdStepLiteral (0 : Fin 1 → ℝ) ρ (fun a ↦ ∫ y, whBenchmarkFeat y a ∂μ₀)) := by
  have hreg := whBenchmark_joint_nonvacuity.1
  have hlog := whBenchmark_log_integrable
  set μ₀ := gibbsMarginal trajInit whBenchmarkMu1 whBenchmarkMu2
    whBenchmarkCost whBenchmarkFeat 1 0
  have hlt0 : ∫ y, whBenchmarkFeat y 0 ∂μ₀ < 0 := whBenchmark_int_feat_neg
  have hzero_mul : (fun a : Fin 1 ↦ (1 : ℝ) * (0 : Fin 1 → ℝ) a) = 0 := by ext a; simp
  refine ⟨?_, ?_⟩
  · rw [rescaledDualGrad_apply hreg]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_mul]
    intro heq
    linarith
  · have hderiv := hasDerivAt_rescaledDual_sgdStepLiteral hreg hlog (0 : Fin 1 → ℝ)
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hzero_mul]
      at hderiv
    have hslope := (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
      (nhdsWithin_mono _ (fun t ht ↦ ne_of_gt ht) : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ))
    have hpos : 0 < (∫ y, whBenchmarkFeat y 0 ∂μ₀) ^ 2 := sq_pos_of_ne_zero hlt0.ne
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < slope (fun s : ℝ ↦ rescaledDual trajInit
        whBenchmarkMu1 whBenchmarkMu2 whBenchmarkCost whBenchmarkFeat 1
        (sgdStepLiteral 0 s (fun a ↦ ∫ y, whBenchmarkFeat y a ∂μ₀))) 0 t :=
      hslope.eventually (lt_mem_nhds hpos)
    obtain ⟨ρ, hρ_slope, hρ_pos⟩ := (hev.and self_mem_nhdsWithin).exists
    refine ⟨ρ, hρ_pos, ?_⟩
    rw [slope_def_field, sub_zero, div_pos_iff_of_pos_right hρ_pos] at hρ_slope
    have h0 : sgdStepLiteral (0 : Fin 1 → ℝ) 0 (fun a ↦ ∫ y, whBenchmarkFeat y a ∂μ₀) = 0 := by
      ext a; rw [sgdStepLiteral_def]; simp
    rw [h0] at hρ_slope
    linarith

/-- Counterexample showing unprojected literal Algorithm 1 (`\lambda - \rho G`, `main.tex:458`)
can immediately exit `\mathbb{R}_{\ge 0}^A` on a valid `MCOTRegularity` + `SlaterFeasible` instance
obtained by negating `whBenchmarkFeat` (lower-bound consumption floor). -/
theorem erratum4_literal_sgd_exits_cone :
    let fNeg : Trajectory 1 → Fin 1 → ℝ := fun x a ↦ -whBenchmarkFeat x a
    MCOTRegularity trajInit whBenchmarkMu1 whBenchmarkMu2 whBenchmarkCost fNeg 1 ∧
    SlaterFeasible trajInit whBenchmarkMu1 whBenchmarkMu2 whBenchmarkCost fNeg ∧
    ∀ ρ > 0, sgdStepLiteral (0 : Fin 1 → ℝ) ρ (fun a ↦ ∫ y, fNeg y a ∂
      gibbsMarginal trajInit whBenchmarkMu1 whBenchmarkMu2
        whBenchmarkCost fNeg 1 0) 0 < 0 := by
  intro fNeg
  have hreg0 := whBenchmark_joint_nonvacuity.1
  have hregNeg : MCOTRegularity trajInit whBenchmarkMu1 whBenchmarkMu2
      whBenchmarkCost fNeg 1 :=
    { hreg0 with
      meas_feat := measurable_pi_iff.mpr fun a ↦
        ((measurable_pi_apply a).comp hreg0.meas_feat).neg
      feat_bdd := ⟨hreg0.feat_bdd.choose, hreg0.feat_bdd.choose_spec.1, fun x a ↦ by
        simpa [fNeg, abs_neg] using hreg0.feat_bdd.choose_spec.2 x a⟩ }
  have hslNeg : SlaterFeasible trajInit whBenchmarkMu1 whBenchmarkMu2
      whBenchmarkCost fNeg := by
    let famNeg : Fin 2 → Trajectory 1 × Trajectory 1 :=
      ![(whTraj00, whTraj01), (whTraj10, whTraj11)]
    let γ₀ : Measure (Trajectory 1 × Trajectory 1) :=
      (TauCeti.Probability.empiricalFiniteMeasure famNeg : Measure (Trajectory 1 × Trajectory 1))
    have hproj (proj : Trajectory 1 × Trajectory 1 → Trajectory 1) (hpm : Measurable proj)
        (target : Fin 2 → Trajectory 1) (heq : proj ∘ famNeg = target) :
        γ₀.map proj = (TauCeti.Probability.empiricalFiniteMeasure target :
          Measure (Trajectory 1)) := by
      have hmap := congrArg FiniteMeasure.toMeasure
        (TauCeti.Probability.map_empiricalFiniteMeasure hpm famNeg)
      rw [FiniteMeasure.toMeasure_map] at hmap
      exact hmap.trans (by rw [heq])
    have hγ₀_fst : γ₀.fst = whBenchmarkMu1 := by
      rw [Measure.fst, hproj Prod.fst measurable_fst ![whTraj00, whTraj10]
          (funext fun i ↦ by fin_cases i <;> rfl), whBenchmarkMu1_def]
    have hγ₀_int (g : Trajectory 1 × Trajectory 1 → ℝ) : Integrable g γ₀ := by
      dsimp only [γ₀]
      rw [TauCeti.Probability.empiricalFiniteMeasure_toMeasure]
      exact integrable_finsetSum_measure.mpr fun _ _ ↦
        (integrable_dirac (by simp)).smul_measure (by simp)
    refine ⟨1 / 4, γ₀, by norm_num, ⟨by dsimp only [γ₀]; infer_instance, hγ₀_fst, ?_⟩, ?_,
      hγ₀_int _, ?_⟩
    · have hmeas : MeasurableSet {p : Trajectory 1 × Trajectory 1 | trajInit p.1 ≠ trajInit p.2} :=
        hreg0.meas_eq_init.compl
      dsimp only [γ₀]
      rw [TauCeti.Probability.empiricalFiniteMeasure_apply hmeas, Fin.sum_univ_two]
      simp [famNeg, trajInit_whTraj00_eq_01, trajInit_whTraj10_eq_11]
    · refine klDiv_ne_top (Measure.AbsolutelyContinuous.mk fun s hs hνs ↦ ?_) (hγ₀_int _)
      dsimp only [γ₀]
      rw [TauCeti.Probability.empiricalFiniteMeasure_apply hs, Fin.sum_univ_two]
      have hnm (p : Trajectory 1 × Trajectory 1) (hp1 : (2 : ℝ≥0∞)⁻¹ ≤ whBenchmarkMu1 {p.1})
          (hp2 : (4 : ℝ≥0∞)⁻¹ ≤ whBenchmarkMu2 {p.2}) : p ∉ s := fun hm ↦ by
        have hle := measure_mono (Set.singleton_subset_iff.mpr hm)
          (μ := whBenchmarkMu1.prod whBenchmarkMu2)
        rw [hνs, nonpos_iff_eq_zero, ← Set.singleton_prod_singleton, Measure.prod_prod] at hle
        exact mul_ne_zero (lt_of_lt_of_le (by norm_num) hp1).ne'
          (lt_of_lt_of_le (by norm_num) hp2).ne' hle
      have hnot0 := hnm (whTraj00, whTraj01) (whBenchmarkMu1_singleton_le (Or.inl rfl))
        (whBenchmarkMu2_singleton_le (Or.inr (Or.inl rfl)))
      have hnot1 := hnm (whTraj10, whTraj11) (whBenchmarkMu1_singleton_le (Or.inr rfl))
        (whBenchmarkMu2_singleton_le (Or.inr (Or.inr (Or.inr rfl))))
      simp [famNeg, Set.indicator_of_notMem hnot0, Set.indicator_of_notMem hnot1]
    · rw [Measure.snd, hproj Prod.snd measurable_snd ![whTraj01, whTraj11]
          (funext fun i ↦ by fin_cases i <;> rfl)]
      refine ⟨TauCeti.Probability.isProbabilityMeasure_empiricalFiniteMeasure _, fun a ↦ ⟨?_, ?_⟩⟩
      · rw [TauCeti.Probability.empiricalFiniteMeasure_toMeasure]
        exact integrable_finsetSum_measure.mpr fun _ _ ↦
          (integrable_dirac (by simp)).smul_measure (by simp)
      · rw [TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass]
        have hf := whBenchmarkFeat_vals a
        simp only [Fintype.card_fin, smul_eq_mul, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, fNeg, hf.2.1, hf.2.2.2]
        norm_num
  have hmarg_eq : gibbsMarginal trajInit whBenchmarkMu1 whBenchmarkMu2
      whBenchmarkCost fNeg 1 0 =
      gibbsMarginal trajInit whBenchmarkMu1 whBenchmarkMu2
        whBenchmarkCost whBenchmarkFeat 1 0 := by
    have htilt : ∀ x y, dualTilt whBenchmarkCost fNeg (0 : Fin 1 → ℝ) x y =
        dualTilt whBenchmarkCost whBenchmarkFeat 0 x y := fun x y ↦ by simp [dualTilt_def]
    rw [gibbsMarginal_def, gibbsMarginal_def]
    congr 1; funext y; congr 1
    simp only [importanceWeight_def, gibbsLogRatio_def, regLogMGF_def, condPartition_def, htilt]
  refine ⟨hregNeg, hslNeg, fun ρ hρ ↦ ?_⟩
  rw [sgdStepLiteral_def, hmarg_eq]
  have hint_pos : 0 < ∫ y, fNeg y 0 ∂gibbsMarginal trajInit whBenchmarkMu1 whBenchmarkMu2
      whBenchmarkCost whBenchmarkFeat 1 0 := by
    change 0 < ∫ y, -whBenchmarkFeat y 0 ∂_
    rw [integral_neg]
    linarith [whBenchmark_int_feat_neg]
  simp only [Pi.zero_apply, zero_sub]
  nlinarith

/-- Symmetric two-point proposal measure on `Bool` for the `\eqref{e:MinG}` counterexamples. -/
noncomputable def isCexMu2 : Measure Bool :=
  (ENNReal.ofReal (1 / 2) • Measure.dirac false) +
  (ENNReal.ofReal (1 / 2) • Measure.dirac true)

private instance instIsProbISCexMu2 : IsProbabilityMeasure isCexMu2 := by
  refine ⟨?_⟩
  simp only [isCexMu2, FunLike.coe_add, Pi.add_apply, smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

private lemma isCexMu2_integral (g : Bool → ℝ) :
    ∫ y, g y ∂isCexMu2 = (1 / 2 : ℝ) * g false + (1 / 2 : ℝ) * g true := by
  unfold isCexMu2
  exact integral_half_dirac_add false true g

private lemma isCex_gibbsMarginal_zero (f : Bool → Fin 1 → ℝ) :
    gibbsMarginal (fun _ : Bool ↦ ()) (Measure.dirac false) isCexMu2 (fun _ ↦ 0) f 1 0 =
      isCexMu2 := by
  have huniv : ({y' : Bool | True} : Set Bool) = Set.univ := by ext; simp
  have hw_one : ∀ y : Bool, importanceWeight (fun _ : Bool ↦ ()) (Measure.dirac false) isCexMu2
      (fun _ ↦ 0) f 1 0 y = 1 := fun y ↦ by
    rw [importanceWeight_def, integral_dirac]
    simp only [gibbsLogRatio_def, dualTilt_def, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
      neg_zero, sub_zero, regLogMGF_def, condPartition_def, inv_one, one_mul, mul_zero,
      Real.exp_zero]
    simp only [huniv, Set.indicator_univ, integral_const, probReal_univ, one_smul, Real.log_one,
      sub_zero, Real.exp_zero]
  rw [gibbsMarginal_def]
  simp only [hw_one, ENNReal.ofReal_one]
  ext s hs
  rw [withDensity_apply _ hs, setLIntegral_one]

/-- Counterexample to `\eqref{e:MinG}` (`main.tex:433`): if `\int f \, d\mu^\lambda = 0`, the
ratio `f(y) / \int f(s) \, d\mu^\lambda(s)` divides by zero (evaluating to `0` in Lean) and
cannot represent a positive Radon–Nikodym ratio `\mu_2 / \mu^\lambda`. -/
theorem erratum5_minG_zero_mean :
    let fZero : Bool → Fin 1 → ℝ := fun b _ ↦ if b then 1 else -1
    let μL := gibbsMarginal (fun _ : Bool ↦ ()) (Measure.dirac false) isCexMu2
      (fun _ ↦ 0) fZero 1 0
    (∫ s, fZero s 0 ∂μL = 0) ∧
    (∀ y : Bool, ¬ 0 < fZero y 0 / ∫ s, fZero s 0 ∂μL) := by
  intro fZero μL
  have hμL : μL = isCexMu2 := isCex_gibbsMarginal_zero fZero
  have hint0 : ∫ s, fZero s 0 ∂μL = 0 := by
    rw [hμL, isCexMu2_integral]; simp [fZero]
  refine ⟨hint0, fun y hpos ↦ ?_⟩
  rw [hint0, div_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Counterexample to `\eqref{e:MinG}` (`main.tex:433`): for a sign-changing feature `f` with
`\int f \, d\mu^\lambda > 0`, `f(false) / \int f(s) \, d\mu^\lambda(s) < 0`, which cannot equal
any nonnegative proposal density ratio `\mu_2(false) / \mu^\lambda(false)`. -/
theorem erratum5_minG_sign_changing :
    let fSign : Bool → Fin 1 → ℝ := fun b _ ↦ if b then 2 else -1
    let μL := gibbsMarginal (fun _ : Bool ↦ ()) (Measure.dirac false) isCexMu2
      (fun _ ↦ 0) fSign 1 0
    0 < ∫ s, fSign s 0 ∂μL ∧
    fSign false 0 / ∫ s, fSign s 0 ∂μL < 0 := by
  intro fSign μL
  have hμL : μL = isCexMu2 := isCex_gibbsMarginal_zero fSign
  rw [hμL, isCexMu2_integral]
  simp only [fSign, Bool.false_eq_true, ↓reduceIte]
  norm_num

end Erratum4And5AlgSigns

end Papers.arxiv_2508_20059
