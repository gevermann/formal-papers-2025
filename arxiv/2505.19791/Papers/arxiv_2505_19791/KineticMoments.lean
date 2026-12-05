/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ioannis Markou, "Opinion dynamics for an increasing population of agents. A symmetric continuous
agent model.", arXiv:2505.19791 (2025-05-26), https://arxiv.org/abs/2505.19791. Original paper
copyright (c) 2025 Ioannis Markou, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2505_19791/README.md. -/

public import Papers.arxiv_2505_19791.KineticSupport
public import Papers.arxiv_2505_19791.MicroMomentsBalance

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Kinetic Moments, Energy Dissipation, and Macroscopic Variance (Prop 8, Cor 3)

Moment propagation and ODEs (`M₀`, `M₁`, `M₂`, Proposition 8 `\label{proposition: M_iDeriv}`) and
first-moment asymptotics (Corollary 3 `\label{corollary: M_1}`) for weak solutions of the
growing-population kinetic consensus equation (`arXiv:2505.19791`).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2505_19791

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev ProbEuc (d : ℕ) := ProbabilityMeasure (Euc d)
private abbrev W1Euc (d : ℕ) := TauCeti.WassersteinSpace 1 (Euc d)

section MomentIdentitiesAndBounds

variable {d : ℕ} {ψ : ℝ → ℝ} {Lψ ψM R : ℝ} {b : ℝ → ℝ → ℝ} {N : ℝ → ℝ}
  {X : ℝ → ℝ → EuclideanSpace ℝ (Fin d)}
  {f₀ : TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))} {T : ℝ}
  {f : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))}

/-- The zeroth kinetic moment of any probability measure equals `1`. -/
theorem kineticMomentZero_eq_one (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] : kineticMomentZero μ = 1 := by
  simp [kineticMomentZero_def, measureReal_def]

/-- **Proposition 8 (`\label{proposition: M_iDeriv}`, part (i))**: `d/dt M₀(t) = 0`. -/
theorem hasDerivWithinAt_kineticMomentZero (s : Set ℝ) (t : ℝ) :
    HasDerivWithinAt (fun τ ↦ kineticMomentZero
      ((f τ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d)))) 0 s t :=
  (hasDerivWithinAt_const t s (1 : ℝ)).congr
    (fun _ _ ↦ kineticMomentZero_eq_one _) (kineticMomentZero_eq_one _)

/-- **Proposition 8 (`\label{proposition: M_iDeriv}`, moment propagation):** any weak solution with
bounded weight `ψ ≤ ψM`, `f₀` supported in `closedBall 0 Rin`, and `‖X t (N t)‖ ≤ XB` on `[0, T)`
has finite `p`-th moment for all `p : ℝ≥0∞` and `t ∈ [0, T)`. -/
theorem hasFiniteMoment_of_isKineticConsensusWeakSolution (p : ℝ≥0∞)
    (hf : IsKineticConsensusWeakSolution ψ b N X f₀ T f) (hN : HasPopulationGrowth b N)
    (hψ : IsLipschitzCommWeight ψ Lψ) (hψ_bd : ∀ r ≥ (0 : ℝ), ψ r ≤ ψM)
    (hX_meas : Measurable (fun t ↦ X t (N t))) {Rin XB : ℝ} (hRin : 0 ≤ Rin)
    (hf₀ : ((f₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d)))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rin)ᶜ = 0)
    (hX_bd : ∀ t ∈ Ico 0 T, ‖X t (N t)‖ ≤ XB) {t : ℝ} (ht : t ∈ Ico 0 T) :
    TauCeti.HasFiniteMoment p ((f t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d))) :=
  TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (0 : Euc d) Metric.isBounded_closedBall
    (ae_iff.2 (measure_compl_closedBall_eq_zero_of_isKineticConsensusWeakSolution hf hN hψ hψ_bd
      hX_meas hRin hf₀ hX_bd ht))

/-- Nonnegativity of the kinetic dissipation functional `D(μ)` when `ψ ≥ 0` on `[0, ∞)`. -/
theorem kineticDissipation_nonneg (hψ_nn : ∀ r ≥ (0 : ℝ), 0 ≤ ψ r)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) : 0 ≤ kineticDissipation ψ μ := by
  rw [kineticDissipation_def]
  exact integral_nonneg fun _ ↦ integral_nonneg fun _ ↦
    mul_nonneg (hψ_nn _ (norm_nonneg _)) (sq_nonneg _)

/-- Nonnegativity of `kineticVariance μ`. -/
theorem kineticVariance_nonneg (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    0 ≤ kineticVariance μ := by
  rw [kineticVariance_def]
  exact integral_nonneg fun _ ↦ sq_nonneg _

private lemma ae_prod_mem_closedBall {μ : Measure (Euc d)} [IsProbabilityMeasure μ]
    {R : ℝ} (hsupp : μ (Metric.closedBall (0 : Euc d) R)ᶜ = 0) :
    ∀ᵐ p : Euc d × Euc d ∂(μ.prod μ),
      p.1 ∈ Metric.closedBall (0 : Euc d) R ∧ p.2 ∈ Metric.closedBall (0 : Euc d) R :=
  (Measure.ae_prod_iff_ae_ae (measurableSet_closedBall.prod measurableSet_closedBall)).2
    ((ae_iff.2 hsupp).mono fun _ hx ↦ (ae_iff.2 hsupp).mono fun _ hy ↦ ⟨hx, hy⟩)

private lemma integrable_kernelPair_of_support {μ : Measure (Euc d)} [IsProbabilityMeasure μ]
    (hψ : IsLipschitzCommWeight ψ Lψ) (hψ_bd : ∀ r ≥ (0 : ℝ), ψ r ≤ ψM)
    (hsupp : μ (Metric.closedBall (0 : Euc d) R)ᶜ = 0) :
    Integrable (fun p : Euc d × Euc d ↦ ψ ‖p.1 - p.2‖ * ‖p.1 - p.2‖ ^ 2) (μ.prod μ) := by
  have hR0 : 0 ≤ R := by_contra fun h ↦ by
    simp [Metric.closedBall_eq_empty.2 (not_le.1 h)] at hsupp
  have hψM0 : 0 ≤ ψM := (hψ.nonneg 0 le_rfl).trans (hψ_bd 0 le_rfl)
  have hcont : Continuous (fun p : Euc d × Euc d ↦ ψ ‖p.1 - p.2‖ * ‖p.1 - p.2‖ ^ 2) :=
    (hψ.continuousOn.comp_continuous (continuous_fst.sub continuous_snd).norm
      fun _ ↦ norm_nonneg _).mul ((continuous_fst.sub continuous_snd).norm.pow 2)
  refine (integrable_const (ψM * (2 * R) ^ 2)).mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_prod_mem_closedBall hsupp] with ⟨x, y⟩ ⟨hx, hy⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hx hy
  have hxy : ‖x - y‖ ≤ 2 * R := (norm_sub_le x y).trans (by linarith)
  rw [Real.norm_of_nonneg (mul_nonneg (hψ.nonneg _ (norm_nonneg _)) (sq_nonneg _))]
  exact mul_le_mul (hψ_bd _ (norm_nonneg _))
    (pow_le_pow_left₀ (norm_nonneg _) hxy 2) (sq_nonneg _) hψM0

private lemma kineticDissipation_pair_lip (hψ : IsLipschitzCommWeight ψ Lψ)
    (hψ_bd : ∀ r ≥ (0 : ℝ), ψ r ≤ ψM) (hR : 0 ≤ R) {x₁ x₂ y : Euc d}
    (hx₁ : x₁ ∈ Metric.closedBall (0 : Euc d) R) (hx₂ : x₂ ∈ Metric.closedBall (0 : Euc d) R)
    (hy : y ∈ Metric.closedBall (0 : Euc d) R) :
    |ψ ‖x₁ - y‖ * ‖x₁ - y‖ ^ 2 - ψ ‖x₂ - y‖ * ‖x₂ - y‖ ^ 2| ≤
      (Lψ * (2 * R) ^ 2 + ψM * (4 * R)) * ‖x₁ - x₂‖ := by
  have hψM0 : 0 ≤ ψM := (hψ.nonneg 0 le_rfl).trans (hψ_bd 0 le_rfl)
  rw [Metric.mem_closedBall, dist_zero_right] at hx₁ hx₂ hy
  have h1 : ‖x₁ - y‖ ≤ 2 * R := (norm_sub_le x₁ y).trans (by linarith)
  have h2 : ‖x₂ - y‖ ≤ 2 * R := (norm_sub_le x₂ y).trans (by linarith)
  have hr : |‖x₁ - y‖ - ‖x₂ - y‖| ≤ ‖x₁ - x₂‖ := by
    simpa [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (x₁ - y) (x₂ - y)
  have hlip : |ψ ‖x₁ - y‖ - ψ ‖x₂ - y‖| ≤ Lψ * ‖x₁ - x₂‖ :=
    (hψ.lip _ (norm_nonneg _) _ (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hr hψ.lipConst_nonneg)
  have hsq : |‖x₁ - y‖ ^ 2 - ‖x₂ - y‖ ^ 2| ≤ 4 * R * ‖x₁ - x₂‖ := by
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact mul_le_mul (by linarith) hr (abs_nonneg _) (by positivity)
  have hsplit : ψ ‖x₁ - y‖ * ‖x₁ - y‖ ^ 2 - ψ ‖x₂ - y‖ * ‖x₂ - y‖ ^ 2 =
      (ψ ‖x₁ - y‖ - ψ ‖x₂ - y‖) * ‖x₁ - y‖ ^ 2 + ψ ‖x₂ - y‖ * (‖x₁ - y‖ ^ 2 - ‖x₂ - y‖ ^ 2) := by
    ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖x₁ - y‖),
    abs_of_nonneg (hψ.nonneg _ (norm_nonneg _))]
  have ha := mul_le_mul hlip (pow_le_pow_left₀ (norm_nonneg _) h1 2) (sq_nonneg _)
    (mul_nonneg hψ.lipConst_nonneg (norm_nonneg _))
  have hb := mul_le_mul (hψ_bd ‖x₂ - y‖ (norm_nonneg _)) hsq (abs_nonneg _) hψM0
  linarith

private lemma integral_sub_integral_le_of_lipschitzOn (_hR : 0 ≤ R) {K : ℝ≥0} {g : Euc d → ℝ}
    (hg : LipschitzOnWith K g (Metric.closedBall (0 : Euc d) R)) {μ ν : W1Euc d}
    (hμ : ((μ : ProbEuc d) : Measure (Euc d)) (Metric.closedBall 0 R)ᶜ = 0)
    (hν : ((ν : ProbEuc d) : Measure (Euc d)) (Metric.closedBall 0 R)ᶜ = 0) :
    |∫ x, g x ∂((μ : ProbEuc d) : Measure (Euc d)) -
      ∫ x, g x ∂((ν : ProbEuc d) : Measure (Euc d))| ≤ (K : ℝ) * dist μ ν := by
  obtain ⟨G, hG_lip, hGg⟩ := hg.extend_real
  have hi (η : W1Euc d)
      (hη : ((η : ProbEuc d) : Measure (Euc d)) (Metric.closedBall 0 R)ᶜ = 0) :
      ∫ x, g x ∂((η : ProbEuc d) : Measure (Euc d)) =
        ∫ x, G x ∂((η : ProbEuc d) : Measure (Euc d)) :=
    integral_congr_ae ((ae_iff.2 hη).mono fun _ hx ↦ hGg hx)
  rw [hi μ hμ, hi ν hν]
  have hpos (η₁ η₂ : W1Euc d) :
      ∫ x, G x ∂((η₁ : ProbEuc d) : Measure (Euc d)) -
        ∫ x, G x ∂((η₂ : ProbEuc d) : Measure (Euc d)) ≤ (K : ℝ) * dist η₁ η₂ := by
    rcases eq_or_lt_of_le K.coe_nonneg with hK0 | hKpos
    · have hconst (x : Euc d) : G x = G 0 := dist_le_zero.1 <| by
        simpa [← hK0] using hG_lip.dist_le_mul x 0
      simp [hconst, ← hK0]
    · let g₁ (x : Euc d) : ℝ := (K : ℝ)⁻¹ * G x
      have hg₁ : LipschitzWith 1 g₁ := lipschitzWith_iff_dist_le_mul.2 fun x y ↦ by
        rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.2 hKpos.le),
          NNReal.coe_one, one_mul, mul_comm, ← div_eq_mul_inv, div_le_iff₀ hKpos]
        simpa [Real.dist_eq, mul_comm] using hG_lip.dist_le_mul x y
      have h1 : (K : ℝ)⁻¹ * (∫ x, G x ∂((η₁ : ProbEuc d) : Measure (Euc d)) -
          ∫ x, G x ∂((η₂ : ProbEuc d) : Measure (Euc d))) ≤
          (TauCeti.wassersteinEDist 1 ((η₁ : ProbEuc d) : Measure (Euc d))
            ((η₂ : ProbEuc d) : Measure (Euc d))).toReal :=
        (ENNReal.ofReal_le_iff_le_toReal
          (TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist η₁ η₂)).1 <|
          (show (K : ℝ)⁻¹ * (∫ x, G x ∂((η₁ : ProbEuc d) : Measure (Euc d)) -
              ∫ x, G x ∂((η₂ : ProbEuc d) : Measure (Euc d))) =
            ∫ x, g₁ x ∂((η₁ : ProbEuc d) : Measure (Euc d)) -
              ∫ x, g₁ x ∂((η₂ : ProbEuc d) : Measure (Euc d)) by
            simp [g₁, integral_const_mul, mul_sub]) ▸
          TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hg₁
            (η₁.hasFiniteMoment.integrable_of_lipschitzWith hg₁)
            (η₂.hasFiniteMoment.integrable_of_lipschitzWith hg₁)
      rw [TauCeti.WassersteinSpace.dist_def]
      simpa [mul_inv_cancel_left₀ hKpos.ne'] using mul_le_mul_of_nonneg_left h1 hKpos.le
  have h2 := hpos ν μ
  rw [dist_comm] at h2
  exact abs_le.2 ⟨by linarith, hpos μ ν⟩

/-- Quantitative `W₁` Lipschitz continuity of `μ ↦ kineticDissipation ψ μ` on measures supported
in `closedBall 0 R`. -/
theorem norm_kineticDissipation_sub_le (hψ : IsLipschitzCommWeight ψ Lψ)
    (hψ_bd : ∀ r ≥ (0 : ℝ), ψ r ≤ ψM) (hR : 0 ≤ R)
    {μ ν : TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))}
    (hμ : ((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d)))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ = 0)
    (hν : ((ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d)))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ = 0) :
    |kineticDissipation ψ ((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d))) -
      kineticDissipation ψ ((ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d)))| ≤
      2 * (Lψ * (2 * R) ^ 2 + ψM * (4 * R)) * dist μ ν := by
  let μm := ((μ : ProbEuc d) : Measure (Euc d))
  let νm := ((ν : ProbEuc d) : Measure (Euc d))
  have : IsProbabilityMeasure μm :=
    inferInstanceAs (IsProbabilityMeasure ((μ : ProbEuc d) : Measure (Euc d)))
  let K_D : ℝ := Lψ * (2 * R) ^ 2 + ψM * (4 * R)
  have hψM0 : 0 ≤ ψM := (hψ.nonneg 0 le_rfl).trans (hψ_bd 0 le_rfl)
  have hKD0 : 0 ≤ K_D :=
    add_nonneg (mul_nonneg hψ.lipConst_nonneg (sq_nonneg _)) (mul_nonneg hψM0 (by linarith))
  let KD : ℝ≥0 := ⟨K_D, hKD0⟩
  let F (x y : Euc d) : ℝ := ψ ‖x - y‖ * ‖x - y‖ ^ 2
  have hF_bd (x : Euc d) (hx : x ∈ Metric.closedBall (0 : Euc d) R)
      (η : W1Euc d) (hη : ((η : ProbEuc d) : Measure (Euc d)) (Metric.closedBall 0 R)ᶜ = 0) :
      Integrable (fun y ↦ F x y) ((η : ProbEuc d) : Measure (Euc d)) := by
    have hcont : Continuous fun y : Euc d ↦ F x y :=
      (hψ.continuousOn.comp_continuous (continuous_const.sub continuous_id).norm
        fun _ ↦ norm_nonneg _).mul ((continuous_const.sub continuous_id).norm.pow 2)
    refine (integrable_const (ψM * (2 * R) ^ 2)).mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_iff.2 hη] with y hy
    rw [Metric.mem_closedBall, dist_zero_right] at hx hy
    rw [Real.norm_of_nonneg (mul_nonneg (hψ.nonneg _ (norm_nonneg _)) (sq_nonneg _))]
    exact mul_le_mul (hψ_bd _ (norm_nonneg _))
      (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le x y).trans (by linarith)) 2)
      (sq_nonneg _) hψM0
  have h_row (x : Euc d) (hx : x ∈ Metric.closedBall (0 : Euc d) R) :
      |∫ y, F x y ∂μm - ∫ y, F x y ∂νm| ≤ K_D * dist μ ν := by
    refine integral_sub_integral_le_of_lipschitzOn hR (K := KD) ?_ hμ hν
    exact lipschitzOnWith_iff_dist_le_mul.2 fun y₁ hy₁ y₂ hy₂ ↦ by
      rw [Real.dist_eq, dist_eq_norm, show (KD : ℝ) = K_D from rfl]
      dsimp only [F, K_D]
      simp only [norm_sub_rev x y₁, norm_sub_rev x y₂]
      exact kineticDissipation_pair_lip hψ hψ_bd hR hy₁ hy₂ hx
  let G (x : Euc d) : ℝ := ∫ y, F x y ∂νm
  have hG_lip : LipschitzOnWith KD G (Metric.closedBall 0 R) :=
    lipschitzOnWith_iff_dist_le_mul.2 fun x₁ hx₁ x₂ hx₂ ↦ by
      rw [Real.dist_eq, dist_eq_norm, show (KD : ℝ) = K_D from rfl,
        ← integral_sub (hF_bd x₁ hx₁ ν hν) (hF_bd x₂ hx₂ ν hν)]
      refine (norm_integral_le_integral_norm _).trans <|
        (integral_mono_ae ((hF_bd x₁ hx₁ ν hν).sub (hF_bd x₂ hx₂ ν hν)).norm
          (integrable_const (K_D * ‖x₁ - x₂‖)) ((ae_iff.2 hν).mono fun y hy ↦ by
            dsimp only [Pi.sub_apply, F, K_D]
            rw [Real.norm_eq_abs]
            exact kineticDissipation_pair_lip hψ hψ_bd hR hx₁ hx₂ hy)).trans_eq
          (by simp [measureReal_def])
  have h1_int : Integrable (fun x ↦ ∫ y, F x y ∂μm) μm :=
    (integrable_kernelPair_of_support hψ hψ_bd hμ).integral_prod_left
  have h2_int : Integrable G μm := by
    refine (integrable_const (ψM * (2 * R) ^ 2)).mono' ?_ ?_
    · have hcont : Continuous G := by
        refine continuous_iff_continuousAt.2 fun x₀ ↦
          tendsto_integral_filter_of_dominated_convergence (fun _ ↦ ψM * (2 * (R + ‖x₀‖ + 1)) ^ 2)
            (.of_forall fun x ↦ ((hψ.continuousOn.comp_continuous
              (continuous_const.sub continuous_id).norm fun _ ↦ norm_nonneg _).mul
              ((continuous_const.sub continuous_id).norm.pow 2)).aestronglyMeasurable)
            (eventually_of_mem (Metric.ball_mem_nhds x₀ one_pos) fun x hx ↦
              (ae_iff.2 hν).mono fun y hy ↦ by
                rw [Metric.mem_ball, dist_eq_norm] at hx
                rw [Metric.mem_closedBall, dist_zero_right] at hy
                have hxy : ‖x - y‖ ≤ 2 * (R + ‖x₀‖ + 1) := (norm_sub_le x y).trans
                  (by linarith [norm_sub_norm_le x x₀, norm_nonneg x₀])
                rw [Real.norm_of_nonneg (mul_nonneg (hψ.nonneg _ (norm_nonneg _)) (sq_nonneg _))]
                exact mul_le_mul (hψ_bd _ (norm_nonneg _))
                  (pow_le_pow_left₀ (norm_nonneg _) hxy 2) (sq_nonneg _) hψM0)
            (integrable_const _) (.of_forall fun y ↦
              (((hψ.continuousOn.comp_continuous (continuous_id.sub continuous_const).norm
                fun _ ↦ norm_nonneg _).mul
                ((continuous_id.sub continuous_const).norm.pow 2)).continuousAt).tendsto)
      exact hcont.aestronglyMeasurable
    · filter_upwards [ae_iff.2 hμ] with x hx
      rw [Real.norm_eq_abs]
      refine (abs_integral_le_integral_abs).trans <|
        (integral_mono_ae (hF_bd x hx ν hν).abs (integrable_const (ψM * (2 * R) ^ 2))
          ((ae_iff.2 hν).mono fun y hy ↦ by
            rw [Metric.mem_closedBall, dist_zero_right] at hx hy
            dsimp only [F]
            rw [abs_of_nonneg (mul_nonneg (hψ.nonneg _ (norm_nonneg _)) (sq_nonneg _))]
            exact mul_le_mul (hψ_bd _ (norm_nonneg _))
              (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le x y).trans (by linarith)) 2)
              (sq_nonneg _) hψM0)).trans_eq (by simp [measureReal_def])
  have hterm1 : |∫ x, (∫ y, F x y ∂μm) ∂μm - ∫ x, G x ∂μm| ≤ K_D * dist μ ν := by
    rw [← integral_sub h1_int h2_int]
    refine (norm_integral_le_integral_norm _).trans <|
      (integral_mono_ae (h1_int.sub h2_int).norm (integrable_const (K_D * dist μ ν))
        ((ae_iff.2 hμ).mono fun x hx ↦ h_row x hx)).trans_eq (by simp [measureReal_def])
  have hterm2 : |∫ x, G x ∂μm - ∫ x, G x ∂νm| ≤ K_D * dist μ ν :=
    integral_sub_integral_le_of_lipschitzOn hR hG_lip hμ hν
  rw [kineticDissipation_def, kineticDissipation_def]
  change |∫ x, (∫ y, F x y ∂μm) ∂μm - ∫ x, G x ∂νm| ≤ 2 * K_D * dist μ ν
  have hsub : ∫ x, (∫ y, F x y ∂μm) ∂μm - ∫ x, G x ∂νm =
      (∫ x, (∫ y, F x y ∂μm) ∂μm - ∫ x, G x ∂μm) + (∫ x, G x ∂μm - ∫ x, G x ∂νm) := by ring
  rw [hsub]
  exact ((abs_add_le _ _).trans (add_le_add hterm1 hterm2)).trans_eq (by ring)

/-- Continuity of `t ↦ kineticDissipation ψ (f t)` on `s` under uniform compact support. -/
theorem continuousOn_kineticDissipation {s : Set ℝ} (hψ : IsLipschitzCommWeight ψ Lψ)
    (hψ_bd : ∀ r ≥ (0 : ℝ), ψ r ≤ ψM) (hR : 0 ≤ R) (hf_cont : ContinuousOn f s)
    (hsupp : ∀ t ∈ s, ((f t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d)))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ = 0) :
    ContinuousOn (fun t ↦ kineticDissipation ψ
      ((f t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d)))) s := by
  intro t₀ ht₀
  have hlim : Tendsto (fun t ↦ 2 * (Lψ * (2 * R) ^ 2 + ψM * (4 * R)) * dist (f t) (f t₀))
      (𝓝[s] t₀) (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_iff_dist_tendsto_zero.1 (hf_cont t₀ ht₀)).const_mul
        (2 * (Lψ * (2 * R) ^ 2 + ψM * (4 * R)))
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (eventually_nhdsWithin_iff.2 <| Eventually.of_forall fun t ht ↦ by
      rw [Real.norm_eq_abs]
      exact norm_kineticDissipation_sub_le hψ hψ_bd hR (hsupp t ht) (hsupp t₀ ht₀)) hlim)

/-- Variance-moment decomposition `V(μ) = M₂(μ) - ‖M₁(μ)‖²` for probability measures with finite
second moment. -/
theorem kineticVariance_eq_momentTwo_sub_norm_sq {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] (hμ : TauCeti.HasFiniteMoment 2 μ) :
    kineticVariance μ = kineticMomentTwo μ - ‖kineticMomentOne μ‖ ^ 2 := by
  have hμ1 : TauCeti.HasFiniteMoment 1 μ :=
    let ⟨x₀, hx₀⟩ := TauCeti.hasFiniteMoment_def.1 hμ
    TauCeti.hasFiniteMoment_def.2 ⟨x₀, hx₀.mono_exponent (by norm_num)⟩
  have hi1 : Integrable (fun x : Euc d ↦ x) μ := hμ1.memLp_id.integrable le_rfl
  have hi2 : Integrable (fun x : Euc d ↦ ‖x‖ ^ 2) μ := by
    simpa only [id_eq] using hμ.memLp_id.norm.integrable_sq
  have hinner_int : Integrable (fun x : Euc d ↦ @inner ℝ _ _ x (kineticMomentOne μ)) μ := by
    rw [show (fun x : Euc d ↦ @inner ℝ _ _ x (kineticMomentOne μ)) =
        fun x ↦ innerSL ℝ (kineticMomentOne μ) x from
      funext fun x ↦ by rw [innerSL_apply_apply, real_inner_comm]]
    exact (innerSL ℝ (kineticMomentOne μ)).integrable_comp hi1
  have hinner_eq : ∫ x : Euc d, @inner ℝ _ _ x (kineticMomentOne μ) ∂μ =
      ‖kineticMomentOne μ‖ ^ 2 := by
    have h1 := (innerSL ℝ (kineticMomentOne μ)).integral_comp_comm hi1
    simp only [innerSL_apply_apply, real_inner_comm, ← kineticMomentOne_def,
      real_inner_self_eq_norm_sq] at h1
    exact h1
  have hsub_int : Integrable (fun x : Euc d ↦ ‖x‖ ^ 2 - 2 * @inner ℝ _ _ x (kineticMomentOne μ))
      μ := hi2.sub (hinner_int.const_mul 2)
  rw [kineticVariance_def, kineticMomentTwo_def]
  simp_rw [norm_sub_sq_real]
  rw [integral_add hsub_int (integrable_const _),
    integral_sub hi2 (hinner_int.const_mul 2), integral_const_mul, hinner_eq,
    integral_const, probReal_univ, smul_eq_mul, one_mul]
  ring

/-- Pairwise integral representation `V(μ) = (2 : ℝ)⁻¹ * ∬ ‖x - y‖² dμ(x) dμ(y)`. -/
theorem kineticVariance_eq_half_double_integral {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] (hμ : TauCeti.HasFiniteMoment 2 μ) :
    kineticVariance μ = (2 : ℝ)⁻¹ * ∫ x, ∫ y, ‖x - y‖ ^ 2 ∂μ ∂μ := by
  have hμ1 : TauCeti.HasFiniteMoment 1 μ :=
    let ⟨x₀, hx₀⟩ := TauCeti.hasFiniteMoment_def.1 hμ
    TauCeti.hasFiniteMoment_def.2 ⟨x₀, hx₀.mono_exponent (by norm_num)⟩
  have hi1 : Integrable (fun x : Euc d ↦ x) μ := hμ1.memLp_id.integrable le_rfl
  have hi2 : Integrable (fun x : Euc d ↦ ‖x‖ ^ 2) μ := by
    simpa only [id_eq] using hμ.memLp_id.norm.integrable_sq
  have hrow (x : Euc d) :
      ∫ y : Euc d, ‖x - y‖ ^ 2 ∂μ = ‖x‖ ^ 2 - 2 * @inner ℝ _ _ x (kineticMomentOne μ) +
        kineticMomentTwo μ := by
    have hi_in : Integrable (fun y : Euc d ↦ @inner ℝ _ _ x y) μ :=
      (innerSL ℝ x).integrable_comp hi1
    have hL : ∫ y : Euc d, @inner ℝ _ _ x y ∂μ = @inner ℝ _ _ x (kineticMomentOne μ) := by
      have h1 := (innerSL ℝ x).integral_comp_comm hi1
      simpa only [innerSL_apply_apply, ← kineticMomentOne_def] using h1
    have hsub_in : Integrable (fun y : Euc d ↦ ‖x‖ ^ 2 - 2 * @inner ℝ _ _ x y) μ :=
      (integrable_const _).sub (hi_in.const_mul 2)
    simp_rw [norm_sub_sq_real]
    rw [integral_add hsub_in hi2,
      integral_sub (integrable_const _) (hi_in.const_mul 2), integral_const, probReal_univ,
      smul_eq_mul, one_mul, integral_const_mul, hL, ← kineticMomentTwo_def]
  have h_in1 : Integrable (fun x : Euc d ↦ @inner ℝ _ _ x (kineticMomentOne μ)) μ := by
    rw [show (fun x : Euc d ↦ @inner ℝ _ _ x (kineticMomentOne μ)) =
        fun x ↦ innerSL ℝ (kineticMomentOne μ) x from
      funext fun x ↦ by rw [innerSL_apply_apply, real_inner_comm]]
    exact (innerSL ℝ (kineticMomentOne μ)).integrable_comp hi1
  have hL1 : ∫ x : Euc d, @inner ℝ _ _ x (kineticMomentOne μ) ∂μ =
      ‖kineticMomentOne μ‖ ^ 2 := by
    have h1 := (innerSL ℝ (kineticMomentOne μ)).integral_comp_comm hi1
    simp only [innerSL_apply_apply, real_inner_comm, ← kineticMomentOne_def,
      real_inner_self_eq_norm_sq] at h1
    exact h1
  have hsub_in1 : Integrable (fun x : Euc d ↦ ‖x‖ ^ 2 - 2 * @inner ℝ _ _ x (kineticMomentOne μ))
      μ := hi2.sub (h_in1.const_mul 2)
  simp_rw [hrow]
  rw [integral_add hsub_in1 (integrable_const _),
    integral_sub hi2 (h_in1.const_mul 2), integral_const_mul, hL1, integral_const, probReal_univ,
    smul_eq_mul, one_mul, ← kineticMomentTwo_def, kineticVariance_eq_momentTwo_sub_norm_sq hμ]
  ring

end MomentIdentitiesAndBounds

section KineticMomentEquations

variable {d : ℕ} {ψ : ℝ → ℝ} {Lψ ψM : ℝ} {b : ℝ → ℝ → ℝ} {N : ℝ → ℝ}
  {X : ℝ → ℝ → EuclideanSpace ℝ (Fin d)}
  {f₀ : TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))} {T : ℝ}
  {f : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))}

private lemma integral_test_eq_sub_aux
    (hf : IsKineticConsensusWeakSolution ψ b N X f₀ T f) (hN : HasPopulationGrowth b N)
    (hψ : IsLipschitzCommWeight ψ Lψ) (hψ_bd : ∀ r ≥ (0 : ℝ), ψ r ≤ ψM)
    (hX_meas : Measurable (fun t ↦ X t (N t))) {R T' : ℝ} (hR : 0 ≤ R) (hT'0 : 0 < T')
    (hT'T : T' < T)
    (hsupp : ∀ t ∈ Ico 0 T, ((f t : ProbEuc d) : Measure (Euc d)) (Metric.closedBall 0 R)ᶜ = 0)
    (hX_R : ∀ t ∈ Ico 0 T, ‖X t (N t)‖ ≤ R) {g : Euc d → ℝ} (hg : ContDiff ℝ 1 g)
    {s t : ℝ} (hs : s ∈ Icc 0 T') (ht : t ∈ Icc 0 T') :
    N t * ∫ x, g x ∂((f t : ProbEuc d) : Measure (Euc d)) -
      N s * ∫ x, g x ∂((f s : ProbEuc d) : Measure (Euc d)) =
      (∫ r in s..t, N r * ∫ x, fderiv ℝ g x
        (kineticVelocity ψ ((f r : ProbEuc d) : Measure (Euc d)) x)
          ∂((f r : ProbEuc d) : Measure (Euc d))) +
        ∫ r in s..t, (b r (N r) * N r) * g (X r (N r)) := by
  let τ (r : ℝ) : ℝ := min (max r 0) T'
  have hτ_mem (r : ℝ) : τ r ∈ Icc 0 T' := ⟨le_min (le_max_right r 0) hT'0.le, min_le_right _ _⟩
  have hτ_id {r : ℝ} (hr : r ∈ Icc 0 T') : τ r = r := by simp [τ, hr.1, hr.2]
  have hf' := (isKineticConsensusWeakSolution_iff _ _ _ _ _ _ _).1 hf
  have hf_τ : Continuous (fun r ↦ f (τ r)) :=
    hf'.2.1.comp_continuous ((continuous_id.max continuous_const).min continuous_const)
      fun r ↦ ⟨(hτ_mem r).1, (hτ_mem r).2.trans_lt hT'T⟩
  have hcont_N := hN.continuousOn.comp_continuous
    ((continuous_id.max continuous_const).min continuous_const) fun r ↦ (hτ_mem r).1
  let ν (r : ℝ) : FiniteMeasure (Euc d) :=
    (N (τ r)).toNNReal • (f (τ r) : ProbEuc d).toFiniteMeasure
  have hν_eq (r : ℝ) : (ν r : Measure (Euc d)) =
      ENNReal.ofReal (N (τ r)) • ((f (τ r) : ProbEuc d) : Measure (Euc d)) := by
    simp [ν, ENNReal.ofReal]
  have hc : IsContinuityEquationWithSource (fun r ↦ (ν r : Measure (Euc d)))
      (fun r x ↦ kineticVelocity ψ ((f (τ r) : ProbEuc d) : Measure (Euc d)) x)
      (fun r ↦ ENNReal.ofReal (b (τ r) (N (τ r)) * N (τ r)) •
        Measure.dirac (X (τ r) (N (τ r)))) 0 T' := by
    simpa [hν_eq] using isContinuityEquationWithSource_of_isKineticConsensusWeakSolution hf hN hψ
      hψ_bd hX_meas hT'0 hT'T
  have hν_cont : ContinuousOn ν (Icc 0 T') :=
    continuousOn_finiteMeasure_of_continuousOn_wasserstein hf_τ.continuousOn hcont_N.continuousOn
  let χ : ContDiffBump (0 : Euc d) := ⟨R + 1, R + 2, by positivity, by linarith⟩
  let u : ℝ × Euc d → ℝ := fun q ↦ χ q.2 * g q.2
  have hu_cd : ContDiff ℝ 1 u :=
    ((χ.contDiff (n := 1)).comp contDiff_snd).mul (hg.comp contDiff_snd)
  have hu_supp : HasCompactSupport (fun x : Euc d ↦ χ x * g x) := χ.hasCompactSupport.mul_right
  obtain ⟨M, hM⟩ := ((χ.continuous.mul hg.continuous).bounded_above_of_compact_support hu_supp)
  have hfd_eq (r : ℝ) {x : Euc d} (hx : x ∈ Metric.closedBall (0 : Euc d) R) :
      u (r, x) = g x ∧
        fderiv ℝ u (r, x) (1, kineticVelocity ψ ((f (τ r) : ProbEuc d) : Measure (Euc d)) x) =
          fderiv ℝ g x (kineticVelocity ψ ((f (τ r) : ProbEuc d) : Measure (Euc d)) x) := by
    have hx_ball : x ∈ Metric.ball (0 : Euc d) (R + 1) := by
      rw [Metric.mem_closedBall] at hx; rw [Metric.mem_ball]; linarith
    have hx_cb : x ∈ Metric.closedBall (0 : Euc d) (R + 1) := Metric.ball_subset_closedBall hx_ball
    have h1 : u (r, x) = g x := by simp [u, χ.one_of_mem_closedBall hx_cb]
    have h_ev : u =ᶠ[𝓝 (r, x)] fun q : ℝ × Euc d ↦ g q.2 := by
      refine eventually_of_mem ((isOpen_univ.prod Metric.isOpen_ball).mem_nhds ⟨trivial, hx_ball⟩)
        fun q hq ↦ ?_
      dsimp only [u]; rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hq.2), one_mul]
    have hgq : HasFDerivAt (fun q : ℝ × Euc d ↦ g q.2)
        ((fderiv ℝ g x).comp (ContinuousLinearMap.snd ℝ ℝ (Euc d))) (r, x) :=
      (hg.differentiable one_ne_zero x).hasFDerivAt.comp (r, x)
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := Euc d))
    have hd := hgq.congr_of_eventuallyEq h_ev
    refine ⟨h1, ?_⟩
    rw [hd.fderiv]
    simp
  have hu_fd_bd : ∃ M', ∀ q : ℝ × Euc d, ‖fderiv ℝ u q‖ ≤ M' := by
    let φx : Euc d → ℝ := fun x ↦ χ x * g x
    have hφx_cd : ContDiff ℝ 1 φx := (χ.contDiff (n := 1)).mul hg
    obtain ⟨M', hM'⟩ :=
      (hφx_cd.continuous_fderiv one_ne_zero).bounded_above_of_compact_support (hu_supp.fderiv ℝ)
    refine ⟨M', fun q ↦ ?_⟩
    have hu_eq : fderiv ℝ u q = (fderiv ℝ φx q.2).comp (ContinuousLinearMap.snd ℝ ℝ (Euc d)) :=
      ((hφx_cd.differentiable one_ne_zero q.2).hasFDerivAt.comp q
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := Euc d))).fderiv
    rw [hu_eq]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_snd_le ℝ ℝ (Euc d))
        (norm_nonneg _)).trans (by simpa using hM' q.2))
  obtain ⟨M', hM'⟩ := hu_fd_bd
  have hid := hc.intervalIntegral_integral_fderiv_eq_sub hν_cont hu_cd (M := M) (fun q ↦ hM q.2)
    hM' hs ht
  have hlhs_congr (r : ℝ) (hr : r ∈ Icc 0 T') :
      ∫ x, u (r, x) ∂(ν r : Measure (Euc d)) =
        N r * ∫ x, g x ∂((f r : ProbEuc d) : Measure (Euc d)) := by
    have hrT : r ∈ Ico 0 T := ⟨hr.1, hr.2.trans_lt hT'T⟩
    rw [hν_eq, hτ_id hr, integral_smul_measure, ENNReal.toReal_ofReal (hN.pos hr.1).le, smul_eq_mul]
    exact congr_arg _ <|
      integral_congr_ae ((ae_iff.2 (hsupp r hrT)).mono fun x hx ↦ (hfd_eq r hx).1)
  have hr1_congr :
      ∫ r in s..t, ∫ x, fderiv ℝ u (r, x)
          (1, kineticVelocity ψ ((f (τ r) : ProbEuc d) : Measure (Euc d)) x)
          ∂(ν r : Measure (Euc d)) =
        ∫ r in s..t, N r * ∫ x, fderiv ℝ g x
          (kineticVelocity ψ ((f r : ProbEuc d) : Measure (Euc d)) x)
          ∂((f r : ProbEuc d) : Measure (Euc d)) := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    have hrI : r ∈ Icc 0 T' := uIcc_subset_Icc hs ht hr
    have hrT : r ∈ Ico 0 T := ⟨hrI.1, hrI.2.trans_lt hT'T⟩
    rw [hν_eq, hτ_id hrI, integral_smul_measure, ENNReal.toReal_ofReal (hN.pos hrI.1).le,
      smul_eq_mul]
    refine congr_arg _ <| integral_congr_ae ((ae_iff.2 (hsupp r hrT)).mono fun x hx ↦ ?_)
    simpa [hτ_id hrI] using (hfd_eq r hx).2
  have hr2_congr :
      ∫ r in s..t, ∫ x, u (r, x) ∂(ENNReal.ofReal (b (τ r) (N (τ r)) * N (τ r)) •
          Measure.dirac (X (τ r) (N (τ r)))) =
        ∫ r in s..t, (b r (N r) * N r) * g (X r (N r)) := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    have hrI : r ∈ Icc 0 T' := uIcc_subset_Icc hs ht hr
    have hrT : r ∈ Ico 0 T := ⟨hrI.1, hrI.2.trans_lt hT'T⟩
    rw [hτ_id hrI, integral_smul_measure, integral_dirac,
      ENNReal.toReal_ofReal (mul_nonneg (hN.rate_nonneg hrI.1) (hN.pos hrI.1).le), smul_eq_mul,
      (hfd_eq r (by simpa [Metric.mem_closedBall, dist_zero_right] using hX_R r hrT)).1]
  rw [hlhs_congr t ht, hlhs_congr s hs, hr1_congr, hr2_congr] at hid
  exact hid.symm

/-- Weak-form integral identity for any `C¹` test function `g : EuclideanSpace ℝ (Fin d) → ℝ`
on `[0, T)`. -/
theorem integral_test_eq_sub
    (hf : IsKineticConsensusWeakSolution ψ b N X f₀ T f) (hN : HasPopulationGrowth b N)
    (hψ : IsLipschitzCommWeight ψ Lψ) (hψ_bd : ∀ r ≥ (0 : ℝ), ψ r ≤ ψM)
    (hX_meas : Measurable (fun t ↦ X t (N t))) {Rin XB : ℝ} (hRin : 0 ≤ Rin) (_hXB : 0 ≤ XB)
    (hf₀ : ((f₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d)))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rin)ᶜ = 0)
    (hX_bd : ∀ t ∈ Ico 0 T, ‖X t (N t)‖ ≤ XB) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiff ℝ 1 g) {s t : ℝ} (hs : s ∈ Ico 0 T) (ht : t ∈ Ico 0 T) :
    N t * ∫ x, g x ∂((f t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d))) -
      N s * ∫ x, g x ∂((f s : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d))) =
      (∫ r in s..t, N r * ∫ x, fderiv ℝ g x
        (kineticVelocity ψ ((f r : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
          Measure (EuclideanSpace ℝ (Fin d))) x)
          ∂((f r : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
            Measure (EuclideanSpace ℝ (Fin d)))) +
        ∫ r in s..t, (b r (N r) * N r) * g (X r (N r)) := by
  let T' := (max s t + T) / 2
  have hmax0 : 0 ≤ max s t := le_max_of_le_left hs.1
  have hmaxT : max s t < T := max_lt hs.2 ht.2
  have hT'0 : 0 < T' := by dsimp [T']; linarith
  have hT'T : T' < T := by dsimp [T']; linarith
  exact integral_test_eq_sub_aux hf hN hψ hψ_bd hX_meas (le_max_of_le_left hRin) hT'0 hT'T
    (fun _ hτ ↦ measure_compl_closedBall_eq_zero_of_isKineticConsensusWeakSolution hf hN hψ hψ_bd
      hX_meas hRin hf₀ hX_bd hτ)
    (fun _ hτ ↦ (hX_bd _ hτ).trans (le_max_right Rin XB)) hg
    ⟨hs.1, (le_max_left s t).trans (by dsimp [T']; linarith)⟩
    ⟨ht.1, (le_max_right s t).trans (by dsimp [T']; linarith)⟩

private lemma integral_inner_kineticVelocity_eq_zero (hψ : IsLipschitzCommWeight ψ Lψ)
    (hψ_bd : ∀ r ≥ (0 : ℝ), ψ r ≤ ψM) {μ : Measure (Euc d)} [IsProbabilityMeasure μ]
    {R : ℝ} (hsupp : μ (Metric.closedBall (0 : Euc d) R)ᶜ = 0) (e : Euc d) :
    ∫ x, @inner ℝ _ _ (kineticVelocity ψ μ x) e ∂μ = 0 := by
  have hR0 : 0 ≤ R := by_contra fun h ↦ by
    simp [Metric.closedBall_eq_empty.2 (not_le.1 h)] at hsupp
  have hψM0 : 0 ≤ ψM := (hψ.nonneg 0 le_rfl).trans (hψ_bd 0 le_rfl)
  let F (p : Euc d × Euc d) : ℝ := ψ ‖p.2 - p.1‖ * @inner ℝ _ _ (p.2 - p.1) e
  have hF_int : Integrable F (μ.prod μ) := by
    have hcont : Continuous F :=
      ((hψ.continuousOn.comp_continuous (continuous_snd.sub continuous_fst).norm
        fun _ ↦ norm_nonneg _).mul (continuous_inner.comp
          ((continuous_snd.sub continuous_fst).prodMk continuous_const)))
    refine (integrable_const (ψM * (2 * R * ‖e‖))).mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_prod_mem_closedBall hsupp] with ⟨x, y⟩ ⟨hx, hy⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hx hy
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hψ.nonneg _ (norm_nonneg _))]
    exact mul_le_mul (hψ_bd _ (norm_nonneg _))
      ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
        ((norm_sub_le y x).trans (by linarith)) (norm_nonneg e)))
      (abs_nonneg _) hψM0
  have hrow (x : Euc d) (hx : x ∈ Metric.closedBall (0 : Euc d) R) :
      @inner ℝ _ _ (kineticVelocity ψ μ x) e = ∫ y, F (x, y) ∂μ := by
    have hi : Integrable (fun y ↦ ψ ‖y - x‖ • (y - x)) μ := by
      have hc : Continuous (fun y : Euc d ↦ ψ ‖y - x‖ • (y - x)) :=
        (hψ.continuousOn.comp_continuous (continuous_id.sub continuous_const).norm
          fun _ ↦ norm_nonneg _).smul (continuous_id.sub continuous_const)
      refine (integrable_const (ψM * (2 * R))).mono' hc.aestronglyMeasurable ?_
      filter_upwards [ae_iff.2 hsupp] with y hy
      rw [Metric.mem_closedBall, dist_zero_right] at hx hy
      rw [norm_smul, Real.norm_of_nonneg (hψ.nonneg _ (norm_nonneg _))]
      exact mul_le_mul (hψ_bd _ (norm_nonneg _)) ((norm_sub_le y x).trans (by linarith))
        (norm_nonneg _) hψM0
    rw [kineticVelocity_def]
    simpa [F, innerSL_apply_apply, real_inner_comm, inner_smul_left, mul_comm] using
      ((innerSL ℝ e).integral_comp_comm hi).symm
  have h1 : ∫ x, @inner ℝ _ _ (kineticVelocity ψ μ x) e ∂μ = ∫ p, F p ∂(μ.prod μ) := by
    rw [integral_prod F hF_int]
    exact integral_congr_ae ((ae_iff.2 hsupp).mono fun x hx ↦ hrow x hx)
  have hswap : ∫ p, F p ∂(μ.prod μ) = -∫ p, F p ∂(μ.prod μ) := by
    conv_lhs => rw [integral_prod_symm F hF_int]
    conv_rhs => rw [integral_prod F hF_int, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only; rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [F]
    rw [norm_sub_rev x y, show x - y = -(y - x) by abel, inner_neg_left, mul_neg, neg_neg]
  linarith

private lemma two_mul_integral_inner_kineticVelocity_eq (hψ : IsLipschitzCommWeight ψ Lψ)
    (hψ_bd : ∀ r ≥ (0 : ℝ), ψ r ≤ ψM) {μ : Measure (Euc d)} [IsProbabilityMeasure μ]
    {R : ℝ} (hsupp : μ (Metric.closedBall (0 : Euc d) R)ᶜ = 0) :
    ∫ x, 2 * @inner ℝ _ _ x (kineticVelocity ψ μ x) ∂μ = -kineticDissipation ψ μ := by
  have hR0 : 0 ≤ R := by_contra fun h ↦ by
    simp [Metric.closedBall_eq_empty.2 (not_le.1 h)] at hsupp
  have hψM0 : 0 ≤ ψM := (hψ.nonneg 0 le_rfl).trans (hψ_bd 0 le_rfl)
  let F (p : Euc d × Euc d) : ℝ := 2 * ψ ‖p.2 - p.1‖ * @inner ℝ _ _ p.1 (p.2 - p.1)
  have hF_int : Integrable F (μ.prod μ) := by
    have hcont : Continuous F :=
      ((continuous_const.mul (hψ.continuousOn.comp_continuous
        (continuous_snd.sub continuous_fst).norm fun _ ↦ norm_nonneg _)).mul
        (continuous_inner.comp (continuous_fst.prodMk (continuous_snd.sub continuous_fst))))
    refine (integrable_const (2 * ψM * (R * (2 * R)))).mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_prod_mem_closedBall hsupp] with ⟨x, y⟩ ⟨hx, hy⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hx hy
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg zero_le_two,
      abs_of_nonneg (hψ.nonneg _ (norm_nonneg _))]
    have hxy : ‖y - x‖ ≤ 2 * R := (norm_sub_le y x).trans (by linarith)
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hψ_bd _ (norm_nonneg _)) zero_le_two)
      ((abs_real_inner_le_norm _ _).trans (mul_le_mul hx hxy (norm_nonneg _) hR0))
      (abs_nonneg _) (by positivity)
  have hrow (x : Euc d) (hx : x ∈ Metric.closedBall (0 : Euc d) R) :
      2 * @inner ℝ _ _ x (kineticVelocity ψ μ x) = ∫ y, F (x, y) ∂μ := by
    have hi : Integrable (fun y ↦ ψ ‖y - x‖ • (y - x)) μ := by
      have hc : Continuous (fun y : Euc d ↦ ψ ‖y - x‖ • (y - x)) :=
        (hψ.continuousOn.comp_continuous (continuous_id.sub continuous_const).norm
          fun _ ↦ norm_nonneg _).smul (continuous_id.sub continuous_const)
      refine (integrable_const (ψM * (2 * R))).mono' hc.aestronglyMeasurable ?_
      filter_upwards [ae_iff.2 hsupp] with y hy
      rw [Metric.mem_closedBall, dist_zero_right] at hx hy
      rw [norm_smul, Real.norm_of_nonneg (hψ.nonneg _ (norm_nonneg _))]
      exact mul_le_mul (hψ_bd _ (norm_nonneg _)) ((norm_sub_le y x).trans (by linarith))
        (norm_nonneg _) hψM0
    rw [kineticVelocity_def]
    have hL : @inner ℝ _ _ x (∫ y, ψ ‖y - x‖ • (y - x) ∂μ) =
        ∫ y, ψ ‖y - x‖ * @inner ℝ _ _ x (y - x) ∂μ := by
      simpa [innerSL_apply_apply, inner_smul_right, mul_comm] using
        ((innerSL ℝ x).integral_comp_comm hi).symm
    rw [hL, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by simp only [F]; ring)
  have h1 : ∫ x, 2 * @inner ℝ _ _ x (kineticVelocity ψ μ x) ∂μ = ∫ p, F p ∂(μ.prod μ) := by
    rw [integral_prod F hF_int]
    exact integral_congr_ae ((ae_iff.2 hsupp).mono fun x hx ↦ hrow x hx)
  let G (p : Euc d × Euc d) : ℝ := F (p.2, p.1)
  have hG_int : Integrable G (μ.prod μ) := by
    change Integrable (F ∘ Prod.swap) (μ.prod μ)
    exact (Measure.prod_swap (μ := μ) (ν := μ) ▸ hF_int).comp_measurable measurable_swap
  have hswap : ∫ p, F p ∂(μ.prod μ) = ∫ p, G p ∂(μ.prod μ) := by
    rw [integral_prod_symm G hG_int]; simp [G, integral_prod F hF_int]
  have hD_int : Integrable (fun p : Euc d × Euc d ↦ ψ ‖p.1 - p.2‖ * ‖p.1 - p.2‖ ^ 2)
      (μ.prod μ) := integrable_kernelPair_of_support hψ hψ_bd hsupp
  have hsum : ∫ p, F p ∂(μ.prod μ) + ∫ p, G p ∂(μ.prod μ) =
      -2 * ∫ p, ψ ‖p.1 - p.2‖ * ‖p.1 - p.2‖ ^ 2 ∂(μ.prod μ) := by
    rw [← integral_add hF_int hG_int, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ⟨x, y⟩ ↦ ?_)
    simp only [G, F, norm_sub_rev y x]
    have hsub : y - x = -(x - y) := by abel
    have hinner : @inner ℝ _ _ (x - y) (x - y) = ‖x - y‖ ^ 2 := real_inner_self_eq_norm_sq _
    rw [hsub, inner_neg_right, ← hinner, inner_sub_left]
    ring
  rw [kineticDissipation_def, ← integral_prod _ hD_int]
  linarith

/-- Interval integrability of `(b(r, N r) * N r) • X(r, N r)` on `s..t ⊆ [0, T)`. -/
theorem intervalIntegrable_rate_smul_X (hN : HasPopulationGrowth b N)
    (hX_meas : Measurable (fun t ↦ X t (N t))) {XB : ℝ}
    (hX_bd : ∀ t ∈ Ico 0 T, ‖X t (N t)‖ ≤ XB) {s t : ℝ} (hs : s ∈ Ico 0 T) (ht : t ∈ Ico 0 T) :
    IntervalIntegrable (fun r ↦ (b r (N r) * N r) • X r (N r)) volume s t := by
  wlog hst : s ≤ t generalizing s t
  · exact (this ht hs (le_of_not_ge hst)).symm
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst]
  have hIcc : Icc s t ⊆ Ico 0 T := fun _ hr ↦ ⟨hs.1.trans hr.1, hr.2.trans_lt ht.2⟩
  have hc : ContinuousOn (fun r ↦ b r (N r) * N r) (Icc s t) :=
    (hN.continuousOn_rate.mul hN.continuousOn).mono (hIcc.trans Ico_subset_Ici_self)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hmeas : AEStronglyMeasurable (fun r ↦ (b r (N r) * N r) • X r (N r))
      (volume.restrict (Ioc s t)) :=
    ((hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).smul
      hX_meas.aestronglyMeasurable
  refine (integrableOn_const (C := C * XB) (hs := measure_Ioc_lt_top.ne)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  have hr_cc : r ∈ Icc s t := Ioc_subset_Icc_self hr
  have hr_co : r ∈ Ico 0 T := hIcc hr_cc
  have hbN0 : 0 ≤ b r (N r) * N r := mul_nonneg (hN.rate_nonneg hr_co.1) (hN.pos hr_co.1).le
  rw [norm_smul, Real.norm_of_nonneg hbN0]
  exact mul_le_mul (by simpa [Real.norm_of_nonneg hbN0] using hC r hr_cc)
    (hX_bd r hr_co) (norm_nonneg _) ((norm_nonneg _).trans (hC r hr_cc))

/-- Interval integrability of `(b(r, N r) * N r) * ‖X(r, N r)‖ ^ 2` on `s..t ⊆ [0, T)`. -/
theorem intervalIntegrable_rate_mul_norm_X_sq (hN : HasPopulationGrowth b N)
    (hX_meas : Measurable (fun t ↦ X t (N t))) {XB : ℝ}
    (hX_bd : ∀ t ∈ Ico 0 T, ‖X t (N t)‖ ≤ XB) {s t : ℝ} (hs : s ∈ Ico 0 T) (ht : t ∈ Ico 0 T) :
    IntervalIntegrable (fun r ↦ (b r (N r) * N r) * ‖X r (N r)‖ ^ 2) volume s t := by
  wlog hst : s ≤ t generalizing s t
  · exact (this ht hs (le_of_not_ge hst)).symm
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst]
  have hIcc : Icc s t ⊆ Ico 0 T := fun _ hr ↦ ⟨hs.1.trans hr.1, hr.2.trans_lt ht.2⟩
  have hc : ContinuousOn (fun r ↦ b r (N r) * N r) (Icc s t) :=
    (hN.continuousOn_rate.mul hN.continuousOn).mono (hIcc.trans Ico_subset_Ici_self)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hmeas : AEStronglyMeasurable (fun r ↦ (b r (N r) * N r) * ‖X r (N r)‖ ^ 2)
      (volume.restrict (Ioc s t)) :=
    ((hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).mul
      (hX_meas.norm.pow_const 2).aestronglyMeasurable
  refine (integrableOn_const (C := C * XB ^ 2) (hs := measure_Ioc_lt_top.ne)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  have hr_cc : r ∈ Icc s t := Ioc_subset_Icc_self hr
  have hr_co : r ∈ Ico 0 T := hIcc hr_cc
  have hbN0 : 0 ≤ b r (N r) * N r := mul_nonneg (hN.rate_nonneg hr_co.1) (hN.pos hr_co.1).le
  rw [Real.norm_of_nonneg (mul_nonneg hbN0 (sq_nonneg _))]
  exact mul_le_mul (by simpa [Real.norm_of_nonneg hbN0] using hC r hr_cc)
    (pow_le_pow_left₀ (norm_nonneg _) (hX_bd r hr_co) 2) (sq_nonneg _)
    ((norm_nonneg _).trans (hC r hr_cc))

/-- Integral balance law for `kineticMomentOne` on `[0, T)` (for any measurable bounded `X`). -/
theorem kineticMomentOne_balance
    (hf : IsKineticConsensusWeakSolution ψ b N X f₀ T f) (hN : HasPopulationGrowth b N)
    (hψ : IsLipschitzCommWeight ψ Lψ) (hψ_bd : ∀ r ≥ (0 : ℝ), ψ r ≤ ψM)
    (hX_meas : Measurable (fun t ↦ X t (N t))) {Rin XB : ℝ} (hRin : 0 ≤ Rin) (hXB : 0 ≤ XB)
    (hf₀ : ((f₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d)))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rin)ᶜ = 0)
    (hX_bd : ∀ t ∈ Ico 0 T, ‖X t (N t)‖ ≤ XB) {s t : ℝ} (hs : s ∈ Ico 0 T) (ht : t ∈ Ico 0 T) :
    N t • kineticMomentOne ((f t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d))) -
      N s • kineticMomentOne ((f s : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d))) =
      ∫ r in s..t, (b r (N r) * N r) • X r (N r) := by
  let R := max Rin XB
  have hsupp (r : ℝ) (hr : r ∈ Ico 0 T) :
      ((f r : ProbEuc d) : Measure (Euc d)) (Metric.closedBall 0 R)ᶜ = 0 :=
    measure_compl_closedBall_eq_zero_of_isKineticConsensusWeakSolution hf hN hψ hψ_bd hX_meas hRin
      hf₀ hX_bd hr
  have hX_int := intervalIntegrable_rate_smul_X hN hX_meas hX_bd hs ht
  refine ext_inner_right ℝ fun e ↦ ?_
  have hL := (innerSL ℝ e).intervalIntegral_comp_comm hX_int
  have h_in (r : ℝ) (hr : r ∈ Ico 0 T) :
      @inner ℝ _ _ (kineticMomentOne ((f r : ProbEuc d) : Measure (Euc d))) e =
        ∫ x, @inner ℝ _ _ x e ∂((f r : ProbEuc d) : Measure (Euc d)) := by
    have hi : Integrable (fun x : Euc d ↦ x) ((f r : ProbEuc d) : Measure (Euc d)) :=
      (f r).hasFiniteMoment.memLp_id.integrable le_rfl
    simpa [innerSL_apply_apply, Function.comp_def, real_inner_comm, kineticMomentOne_def] using
      ((innerSL ℝ e).integral_comp_comm hi).symm
  have hL_in : (fun y : Euc d ↦ @inner ℝ _ _ y e) = innerSL ℝ e := funext fun y ↦ by
    rw [innerSL_apply_apply, real_inner_comm]
  have hg : ContDiff ℝ 1 (fun x : Euc d ↦ @inner ℝ _ _ x e) := by
    rw [hL_in]; exact (innerSL ℝ e).contDiff
  have hfd (x v : Euc d) :
      fderiv ℝ (fun y : Euc d ↦ @inner ℝ _ _ y e) x v = @inner ℝ _ _ v e := by
    rw [hL_in, (innerSL ℝ e).fderiv, innerSL_apply_apply, real_inner_comm]
  have hid := integral_test_eq_sub hf hN hψ hψ_bd hX_meas hRin hXB hf₀ hX_bd hg hs ht
  have htr : ∫ r in s..t, N r * ∫ x, fderiv ℝ (fun y : Euc d ↦ @inner ℝ _ _ y e) x
      (kineticVelocity ψ ((f r : ProbEuc d) : Measure (Euc d)) x)
        ∂((f r : ProbEuc d) : Measure (Euc d)) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ 0) fun r hr ↦ ?_,
      intervalIntegral.integral_zero]
    have hrT : r ∈ Ico 0 T :=
      ⟨(le_min hs.1 ht.1).trans hr.1, hr.2.trans_lt (max_lt hs.2 ht.2)⟩
    simp_rw [hfd, integral_inner_kineticVelocity_eq_zero hψ hψ_bd (hsupp r hrT) e, mul_zero]
  rw [htr, zero_add] at hid
  rw [inner_sub_left, inner_smul_left, inner_smul_left, h_in t ht, h_in s hs]
  have hL_eq : ∫ r in s..t, (b r (N r) * N r) * @inner ℝ _ _ (X r (N r)) e =
      @inner ℝ _ _ (∫ r in s..t, (b r (N r) * N r) • X r (N r)) e := by
    rw [show @inner ℝ _ _ (∫ r in s..t, (b r (N r) * N r) • X r (N r)) e =
        (innerSL ℝ e) (∫ r in s..t, (b r (N r) * N r) • X r (N r)) from by
      rw [innerSL_apply_apply, real_inner_comm], ← hL]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    rw [innerSL_apply_apply, inner_smul_right, real_inner_comm e]
  exact hid.trans hL_eq

/-- Semi-explicit formula for `kineticMomentOne` on `[0, T)`. -/
theorem kineticMomentOne_eq_add_inv_smul_integral
    (hf : IsKineticConsensusWeakSolution ψ b N X f₀ T f) (hN : HasPopulationGrowth b N)
    (hψ : IsLipschitzCommWeight ψ Lψ) (hψ_bd : ∀ r ≥ (0 : ℝ), ψ r ≤ ψM)
    (hX_meas : Measurable (fun t ↦ X t (N t))) {Rin XB : ℝ} (hRin : 0 ≤ Rin) (hXB : 0 ≤ XB)
    (hf₀ : ((f₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d)))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rin)ᶜ = 0)
    (hX_bd : ∀ t ∈ Ico 0 T, ‖X t (N t)‖ ≤ XB) {t : ℝ} (ht : t ∈ Ico 0 T) :
    kineticMomentOne ((f t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d))) =
      (N 0 / N t) • kineticMomentOne ((f₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d))) +
      (N t)⁻¹ • ∫ s in (0 : ℝ)..t, (b s (N s) * N s) • X s (N s) := by
  have hT := ((isKineticConsensusWeakSolution_iff _ _ _ _ _ _ _).1 hf).1
  have hf0 := ((isKineticConsensusWeakSolution_iff _ _ _ _ _ _ _).1 hf).2.2.1
  have hbal := kineticMomentOne_balance hf hN hψ hψ_bd hX_meas hRin hXB hf₀ hX_bd
    ⟨le_rfl, hT⟩ ht
  rw [hf0] at hbal
  have hNt := (hN.pos ht.1).ne'
  calc kineticMomentOne ((f t : ProbEuc d) : Measure (Euc d))
      = (N t)⁻¹ • (N t • kineticMomentOne ((f t : ProbEuc d) : Measure (Euc d))) :=
        (inv_smul_smul₀ hNt _).symm
    _ = (N t)⁻¹ • (N 0 • kineticMomentOne ((f₀ : ProbEuc d) : Measure (Euc d)) +
          ∫ s in (0 : ℝ)..t, (b s (N s) * N s) • X s (N s)) := by
        rw [← hbal, add_sub_cancel]
    _ = (N 0 / N t) • kineticMomentOne ((f₀ : ProbEuc d) : Measure (Euc d)) +
          (N t)⁻¹ • ∫ s in (0 : ℝ)..t, (b s (N s) * N s) • X s (N s) := by
        rw [smul_add, smul_smul, inv_mul_eq_div]

/-- `deriv N` form of `kineticMomentOne_eq_add_inv_smul_integral`. -/
theorem kineticMomentOne_eq_add_inv_smul_integral_deriv
    (hf : IsKineticConsensusWeakSolution ψ b N X f₀ T f) (hN : HasPopulationGrowth b N)
    (hψ : IsLipschitzCommWeight ψ Lψ) (hψ_bd : ∀ r ≥ (0 : ℝ), ψ r ≤ ψM)
    (hX_meas : Measurable (fun t ↦ X t (N t))) {Rin XB : ℝ} (hRin : 0 ≤ Rin) (hXB : 0 ≤ XB)
    (hf₀ : ((f₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d)))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rin)ᶜ = 0)
    (hX_bd : ∀ t ∈ Ico 0 T, ‖X t (N t)‖ ≤ XB) {t : ℝ} (ht : t ∈ Ico 0 T) :
    kineticMomentOne ((f t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d))) =
      (N 0 / N t) • kineticMomentOne ((f₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d))) +
      (N t)⁻¹ • ∫ s in (0 : ℝ)..t, deriv N s • X s (N s) := by
  rw [kineticMomentOne_eq_add_inv_smul_integral hf hN hψ hψ_bd hX_meas hRin hXB hf₀ hX_bd ht]
  congr 2
  refine intervalIntegral.integral_congr_ae ?_
  rw [uIoc_of_le ht.1]
  filter_upwards [volume.ae_ne 0] with s hsne hs
  rw [(hN.hasDerivAt (lt_of_le_of_ne hs.1.le hsne.symm)).deriv]

private lemma hasDerivWithinAt_inv_smul_integral_Ico {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {N : ℝ → ℝ} {b : ℝ → ℝ → ℝ}
    (hN : HasPopulationGrowth b N) {T : ℝ}
    {H : ℝ → F} {G : ℝ → F} {t : ℝ} (ht : t ∈ Ico 0 T)
    (hH_cont : ContinuousOn H (Ico 0 T))
    (hG_eq : ∀ τ ∈ Ico 0 T, G τ = (N 0 / N τ) • G 0 + (N τ)⁻¹ • ∫ s in (0 : ℝ)..τ, H s) :
    HasDerivWithinAt G (-(b t (N t) • G t) + (N t)⁻¹ • H t) (Ico 0 T) t := by
  let T' := (t + T) / 2
  have htT' : t < T' := by dsimp [T']; linarith [ht.2]
  have hT'T : T' < T := by dsimp [T']; linarith [ht.2]
  let c (s : ℝ) : ℝ := min (max s 0) T'
  have hc_cont : Continuous c := (continuous_id.max continuous_const).min continuous_const
  have hc_mem (s : ℝ) : c s ∈ Ico 0 T :=
    ⟨le_min (le_max_right s 0) (ht.1.trans htT'.le), (min_le_right _ _).trans_lt hT'T⟩
  have hc_id {s : ℝ} (hs : s ∈ Icc 0 T') : c s = s := by simp [c, hs.1, hs.2]
  let H_ext (s : ℝ) : F := H (c s)
  have hH_ext : Continuous H_ext := hH_cont.comp_continuous hc_cont hc_mem
  have hInt_deriv : HasDerivWithinAt (fun τ ↦ ∫ s in (0 : ℝ)..τ, H_ext s) (H t) (Icc 0 T') t := by
    have ht_cc : t ∈ Icc 0 T' := ⟨ht.1, htT'.le⟩
    simpa [H_ext, hc_id ht_cc] using
      (hH_ext.integral_hasStrictDerivAt 0 t).hasDerivAt.hasDerivWithinAt
  have hInt_congr : HasDerivWithinAt (fun τ ↦ ∫ s in (0 : ℝ)..τ, H s) (H t) (Icc 0 T') t :=
    hInt_deriv.congr
      (fun τ hτ ↦ intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hτ.1] at hs
        exact congrArg H (hc_id ⟨hs.1, hs.2.trans hτ.2⟩).symm)
      (intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le ht.1] at hs
        exact congrArg H (hc_id ⟨hs.1, hs.2.trans htT'.le⟩).symm)
  have hN_deriv : HasDerivWithinAt N (b t (N t) * N t) (Icc 0 T') t :=
    (hN.hasDerivWithinAt t ht.1).mono Icc_subset_Ici_self
  have hinv_deriv : HasDerivWithinAt (fun τ ↦ (N τ)⁻¹)
      (-(b t (N t) * N t) / (N t) ^ 2) (Icc 0 T') t :=
    hN_deriv.inv (hN.pos ht.1).ne'
  let P (τ : ℝ) : F := N 0 • G 0 + ∫ s in (0 : ℝ)..τ, H s
  have hP_deriv : HasDerivWithinAt P (H t) (Icc 0 T') t := by
    simpa only [zero_add] using (hasDerivWithinAt_const t (Icc 0 T') (N 0 • G 0)).fun_add hInt_congr
  have hcomb := hinv_deriv.smul hP_deriv
  have hG_Icc : ∀ τ ∈ Icc 0 T', G τ = (N τ)⁻¹ • P τ := fun τ hτ ↦ by
    rw [hG_eq τ ⟨hτ.1, hτ.2.trans_lt hT'T⟩]
    simp [P, smul_add, smul_smul, div_eq_mul_inv, mul_comm]
  have hG_deriv : HasDerivWithinAt G (-(b t (N t) • G t) + (N t)⁻¹ • H t) (Icc 0 T') t := by
    refine (hcomb.congr hG_Icc (hG_Icc t ⟨ht.1, htT'.le⟩)).congr_deriv ?_
    have hNt : N t ≠ 0 := (hN.pos ht.1).ne'
    have hGt_eq : G t = (N t)⁻¹ • P t := hG_Icc t ⟨ht.1, htT'.le⟩
    rw [hGt_eq]
    calc (N t)⁻¹ • H t + (-(b t (N t) * N t) / N t ^ 2) • P t
        = (-(b t (N t) * N t) / N t ^ 2) • P t + (N t)⁻¹ • H t := add_comm _ _
      _ = (-b t (N t)) • ((N t)⁻¹ • P t) + (N t)⁻¹ • H t := by
            rw [smul_smul]; congr 2; field_simp [hNt]
      _ = -(b t (N t) • ((N t)⁻¹ • P t)) + (N t)⁻¹ • H t := by rw [neg_smul]
  exact hG_deriv.mono_of_mem_nhdsWithin <| mem_of_superset
    (inter_mem_nhdsWithin (Ico 0 T) (Iio_mem_nhds htT')) fun _ hq ↦ ⟨hq.1.1, hq.2.le⟩

/-- **Proposition 8 (`\label{proposition: M_iDeriv}`, part (ii))**: first-moment ODE on `[0, T)`. -/
theorem hasDerivWithinAt_kineticMomentOne
    (hf : IsKineticConsensusWeakSolution ψ b N X f₀ T f) (hN : HasPopulationGrowth b N)
    (hψ : IsLipschitzCommWeight ψ Lψ) (hψ_bd : ∀ r ≥ (0 : ℝ), ψ r ≤ ψM)
    (hX_meas : Measurable (fun t ↦ X t (N t)))
    (hX : ContinuousOn (fun τ ↦ X τ (N τ)) (Ico 0 T)) {Rin XB : ℝ} (hRin : 0 ≤ Rin)
    (hXB : 0 ≤ XB)
    (hf₀ : ((f₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d)))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rin)ᶜ = 0)
    (hX_bd : ∀ t ∈ Ico 0 T, ‖X t (N t)‖ ≤ XB) {t : ℝ} (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt
      (fun τ ↦ kineticMomentOne ((f τ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d))))
      (-b t (N t) • kineticMomentOne ((f t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d))) + b t (N t) • X t (N t)) (Ico 0 T) t := by
  have hf0 := ((isKineticConsensusWeakSolution_iff _ _ _ _ _ _ _).1 hf).2.2.1
  have hH_cont : ContinuousOn (fun r ↦ (b r (N r) * N r) • X r (N r)) (Ico 0 T) :=
    ((hN.continuousOn_rate.mul hN.continuousOn).mono Ico_subset_Ici_self).smul hX
  have hd := hasDerivWithinAt_inv_smul_integral_Ico hN ht hH_cont
    (G := fun τ ↦ kineticMomentOne ((f τ : ProbEuc d) : Measure (Euc d))) fun τ hτ ↦ by
    simpa [hf0] using kineticMomentOne_eq_add_inv_smul_integral hf hN hψ hψ_bd hX_meas hRin hXB
      hf₀ hX_bd hτ
  refine hd.congr_deriv ?_
  rw [smul_smul, mul_left_comm (N t)⁻¹, inv_mul_cancel₀ (hN.pos ht.1).ne', mul_one, neg_smul]

/-- Global `[0, ∞)` first-moment ODE within `Ici 0`. -/
theorem hasDerivWithinAt_kineticMomentOne_Ici
    (hf : ∀ T > (0 : ℝ), IsKineticConsensusWeakSolution ψ b N X f₀ T f)
    (hN : HasPopulationGrowth b N) (hψ : IsLipschitzCommWeight ψ Lψ)
    (hψ_bd : ∀ r ≥ (0 : ℝ), ψ r ≤ ψM) (hX_meas : Measurable (fun t ↦ X t (N t)))
    (hX : ContinuousOn (fun τ ↦ X τ (N τ)) (Ici 0)) {Rin XB : ℝ} (hRin : 0 ≤ Rin)
    (hXB : 0 ≤ XB)
    (hf₀ : ((f₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d)))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rin)ᶜ = 0)
    (hX_bd : ∀ t ≥ (0 : ℝ), ‖X t (N t)‖ ≤ XB) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun τ ↦ kineticMomentOne ((f τ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d))))
      (-b t (N t) • kineticMomentOne ((f t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d))) + b t (N t) • X t (N t)) (Ici 0) t := by
  have hd := hasDerivWithinAt_kineticMomentOne (hf (t + 1) (by linarith)) hN hψ hψ_bd hX_meas
    (hX.mono Ico_subset_Ici_self) hRin hXB hf₀ (fun r hr ↦ hX_bd r hr.1) ⟨ht, by linarith⟩
  exact hd.mono_of_mem_nhdsWithin <| mem_of_superset
    (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds (by linarith : t < t + 1)))
    fun _ hq ↦ ⟨hq.1, hq.2⟩

/-- Integral balance law for `kineticMomentTwo` on `[0, T)`. -/
theorem kineticMomentTwo_balance
    (hf : IsKineticConsensusWeakSolution ψ b N X f₀ T f) (hN : HasPopulationGrowth b N)
    (hψ : IsLipschitzCommWeight ψ Lψ) (hψ_bd : ∀ r ≥ (0 : ℝ), ψ r ≤ ψM)
    (hX_meas : Measurable (fun t ↦ X t (N t))) {Rin XB : ℝ} (hRin : 0 ≤ Rin) (hXB : 0 ≤ XB)
    (hf₀ : ((f₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d)))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rin)ᶜ = 0)
    (hX_bd : ∀ t ∈ Ico 0 T, ‖X t (N t)‖ ≤ XB) {s t : ℝ} (hs : s ∈ Ico 0 T) (ht : t ∈ Ico 0 T) :
    N t * kineticMomentTwo ((f t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d))) -
      N s * kineticMomentTwo ((f s : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d))) =
      -(∫ r in s..t, N r * kineticDissipation ψ
          ((f r : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
            Measure (EuclideanSpace ℝ (Fin d)))) +
        ∫ r in s..t, (b r (N r) * N r) * ‖X r (N r)‖ ^ 2 := by
  let R := max Rin XB
  have hsupp (r : ℝ) (hr : r ∈ Ico 0 T) :
      ((f r : ProbEuc d) : Measure (Euc d)) (Metric.closedBall 0 R)ᶜ = 0 :=
    measure_compl_closedBall_eq_zero_of_isKineticConsensusWeakSolution hf hN hψ hψ_bd hX_meas hRin
      hf₀ hX_bd hr
  have hg : ContDiff ℝ 1 (fun x : Euc d ↦ ‖x‖ ^ 2) := contDiff_id.norm_sq ℝ
  have hfd (x v : Euc d) :
      fderiv ℝ (fun y : Euc d ↦ ‖y‖ ^ 2) x v = 2 * @inner ℝ _ _ x v := by
    simp
  have hid := integral_test_eq_sub hf hN hψ hψ_bd hX_meas hRin hXB hf₀ hX_bd hg hs ht
  have htr :
      (∫ r in s..t, N r * ∫ x, fderiv ℝ (fun y : Euc d ↦ ‖y‖ ^ 2) x
        (kineticVelocity ψ ((f r : ProbEuc d) : Measure (Euc d)) x)
          ∂((f r : ProbEuc d) : Measure (Euc d))) =
        -(∫ r in s..t, N r * kineticDissipation ψ ((f r : ProbEuc d) : Measure (Euc d))) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    have hrT : r ∈ Ico 0 T :=
      ⟨(le_min hs.1 ht.1).trans hr.1, hr.2.trans_lt (max_lt hs.2 ht.2)⟩
    simp_rw [hfd, two_mul_integral_inner_kineticVelocity_eq hψ hψ_bd (hsupp r hrT), mul_neg]
  simp_rw [← kineticMomentTwo_def] at hid
  rw [htr] at hid
  exact hid

/-- **Proposition 8 (`\label{proposition: M_iDeriv}`, part (iii))**: second-moment ODE on
`[0, T)`. -/
theorem hasDerivWithinAt_kineticMomentTwo
    (hf : IsKineticConsensusWeakSolution ψ b N X f₀ T f) (hN : HasPopulationGrowth b N)
    (hψ : IsLipschitzCommWeight ψ Lψ) (hψ_bd : ∀ r ≥ (0 : ℝ), ψ r ≤ ψM)
    (hX_meas : Measurable (fun t ↦ X t (N t)))
    (hX : ContinuousOn (fun τ ↦ X τ (N τ)) (Ico 0 T)) {Rin XB : ℝ} (hRin : 0 ≤ Rin)
    (hXB : 0 ≤ XB)
    (hf₀ : ((f₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d)))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rin)ᶜ = 0)
    (hX_bd : ∀ t ∈ Ico 0 T, ‖X t (N t)‖ ≤ XB) {t : ℝ} (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt
      (fun τ ↦ kineticMomentTwo ((f τ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d))))
      (-b t (N t) * kineticMomentTwo ((f t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d))) +
        b t (N t) * ‖X t (N t)‖ ^ 2 -
        kineticDissipation ψ ((f t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
          Measure (EuclideanSpace ℝ (Fin d)))) (Ico 0 T) t := by
  have hT := ((isKineticConsensusWeakSolution_iff _ _ _ _ _ _ _).1 hf).1
  have hf_cont := ((isKineticConsensusWeakSolution_iff _ _ _ _ _ _ _).1 hf).2.1
  have hD_cont := continuousOn_kineticDissipation hψ hψ_bd (le_max_of_le_left hRin) hf_cont
    fun τ hτ ↦ measure_compl_closedBall_eq_zero_of_isKineticConsensusWeakSolution hf hN hψ hψ_bd
      hX_meas hRin hf₀ hX_bd hτ
  let H (r : ℝ) : ℝ :=
    (b r (N r) * N r) * ‖X r (N r)‖ ^ 2 -
      N r * kineticDissipation ψ ((f r : ProbEuc d) : Measure (Euc d))
  have hH_cont : ContinuousOn H (Ico 0 T) :=
    (((hN.continuousOn_rate.mul hN.continuousOn).mono Ico_subset_Ici_self).mul
      (hX.norm.pow 2)).sub ((hN.continuousOn.mono Ico_subset_Ici_self).mul hD_cont)
  have hD_int (τ : ℝ) (hτ : τ ∈ Ico 0 T) :
      IntervalIntegrable (fun r ↦ N r * kineticDissipation ψ
        ((f r : ProbEuc d) : Measure (Euc d))) volume 0 τ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hτ.1]
    have hc : ContinuousOn (fun r ↦ N r * kineticDissipation ψ
        ((f r : ProbEuc d) : Measure (Euc d))) (Icc 0 τ) :=
      ((hN.continuousOn.mono Icc_subset_Ici_self).mul
        (hD_cont.mono fun _ h ↦ ⟨h.1, h.2.trans_lt hτ.2⟩))
    exact (hc.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hd := hasDerivWithinAt_inv_smul_integral_Ico hN ht hH_cont fun τ hτ ↦ by
    have hbal := kineticMomentTwo_balance hf hN hψ hψ_bd hX_meas hRin hXB hf₀ hX_bd ⟨le_rfl, hT⟩ hτ
    have hX2_int := intervalIntegrable_rate_mul_norm_X_sq hN hX_meas hX_bd ⟨le_rfl, hT⟩ hτ
    have hsplit : ∫ s in (0 : ℝ)..τ, H s =
        (∫ s in (0 : ℝ)..τ, (b s (N s) * N s) * ‖X s (N s)‖ ^ 2) -
          ∫ s in (0 : ℝ)..τ, N s * kineticDissipation ψ ((f s : ProbEuc d) : Measure (Euc d)) :=
      intervalIntegral.integral_sub hX2_int (hD_int τ hτ)
    have hNτ := (hN.pos hτ.1).ne'
    simp only [smul_eq_mul, H, hsplit]
    calc kineticMomentTwo ((f τ : ProbEuc d) : Measure (Euc d))
        = (N τ)⁻¹ * (N τ * kineticMomentTwo ((f τ : ProbEuc d) : Measure (Euc d))) := by
            rw [← mul_assoc, inv_mul_cancel₀ hNτ, one_mul]
      _ = (N τ)⁻¹ * (N 0 * kineticMomentTwo ((f 0 : ProbEuc d) : Measure (Euc d)) +
            ((∫ s in (0 : ℝ)..τ, (b s (N s) * N s) * ‖X s (N s)‖ ^ 2) -
              ∫ s in (0 : ℝ)..τ, N s *
                kineticDissipation ψ ((f s : ProbEuc d) : Measure (Euc d)))) := by
            congr 1; linarith [hbal]
      _ = (N 0 / N τ) * kineticMomentTwo ((f 0 : ProbEuc d) : Measure (Euc d)) +
            (N τ)⁻¹ * ((∫ s in (0 : ℝ)..τ, (b s (N s) * N s) * ‖X s (N s)‖ ^ 2) -
              ∫ s in (0 : ℝ)..τ, N s *
                kineticDissipation ψ ((f s : ProbEuc d) : Measure (Euc d))) := by
            rw [mul_add, ← mul_assoc, mul_comm (N τ)⁻¹ (N 0), ← div_eq_mul_inv]
  refine hd.congr_deriv ?_
  have hNt := (hN.pos ht.1).ne'
  simp only [smul_eq_mul, H]
  field_simp [hNt]
  ring

/-- Global `[0, ∞)` second-moment ODE within `Ici 0`. -/
theorem hasDerivWithinAt_kineticMomentTwo_Ici
    (hf : ∀ T > (0 : ℝ), IsKineticConsensusWeakSolution ψ b N X f₀ T f)
    (hN : HasPopulationGrowth b N) (hψ : IsLipschitzCommWeight ψ Lψ)
    (hψ_bd : ∀ r ≥ (0 : ℝ), ψ r ≤ ψM) (hX_meas : Measurable (fun t ↦ X t (N t)))
    (hX : ContinuousOn (fun τ ↦ X τ (N τ)) (Ici 0)) {Rin XB : ℝ} (hRin : 0 ≤ Rin)
    (hXB : 0 ≤ XB)
    (hf₀ : ((f₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d)))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rin)ᶜ = 0)
    (hX_bd : ∀ t ≥ (0 : ℝ), ‖X t (N t)‖ ≤ XB) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun τ ↦ kineticMomentTwo ((f τ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d))))
      (-b t (N t) * kineticMomentTwo ((f t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d))) +
        b t (N t) * ‖X t (N t)‖ ^ 2 -
        kineticDissipation ψ ((f t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
          Measure (EuclideanSpace ℝ (Fin d)))) (Ici 0) t := by
  have hd := hasDerivWithinAt_kineticMomentTwo (hf (t + 1) (by linarith)) hN hψ hψ_bd hX_meas
    (hX.mono Ico_subset_Ici_self) hRin hXB hf₀ (fun r hr ↦ hX_bd r hr.1) ⟨ht, by linarith⟩
  exact hd.mono_of_mem_nhdsWithin <| mem_of_superset
    (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds (by linarith : t < t + 1)))
    fun _ hq ↦ ⟨hq.1, hq.2⟩

end KineticMomentEquations

section FirstMomentAsymptotics

variable {d : ℕ} {ψ : ℝ → ℝ} {Lψ ψM : ℝ} {b : ℝ → ℝ → ℝ} {N : ℝ → ℝ}
  {X : ℝ → ℝ → EuclideanSpace ℝ (Fin d)}
  {f₀ : TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))}
  {f : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))}

/-- **Corollary 3 (`\label{corollary: M_1}`, `N_∞ = ∞` difference vanishing)**: when `N_∞ = ∞`,
`M₁(t) - (N t)⁻¹ • ∫₀ᵗ deriv N s • X(s, N_s) ds → 0` as `t → ∞`. -/
theorem tendsto_kineticMomentOne_sub_inv_smul_integral_deriv_zero
    (hf : ∀ T > (0 : ℝ), IsKineticConsensusWeakSolution ψ b N X f₀ T f)
    (hN : HasPopulationGrowth b N) (hN_inf : Tendsto N atTop atTop)
    (hψ : IsLipschitzCommWeight ψ Lψ) (hψ_bd : ∀ r ≥ (0 : ℝ), ψ r ≤ ψM)
    (hX_meas : Measurable (fun t ↦ X t (N t))) {Rin XB : ℝ} (hRin : 0 ≤ Rin)
    (hXB : 0 ≤ XB)
    (hf₀ : ((f₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d)))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rin)ᶜ = 0)
    (hX_bd : ∀ t ≥ (0 : ℝ), ‖X t (N t)‖ ≤ XB) :
    Tendsto (fun t ↦ kineticMomentOne ((f t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d))) -
      (N t)⁻¹ • ∫ s in (0 : ℝ)..t, deriv N s • X s (N s)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun t ↦ (N 0 / N t) • kineticMomentOne
      ((f₀ : ProbEuc d) : Measure (Euc d))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop hN_inf).smul_const
      (kineticMomentOne ((f₀ : ProbEuc d) : Measure (Euc d)))
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [kineticMomentOne_eq_add_inv_smul_integral_deriv (hf (t + 1) (by linarith)) hN hψ hψ_bd
    hX_meas hRin hXB hf₀ (fun r hr ↦ hX_bd r hr.1) ⟨ht, by linarith⟩, add_sub_cancel_right]

/-- Equivalence `(C1) ↔ M₁(t) - X(t, N_t) → 0` when `N_∞ = ∞`. -/
theorem hasC1Asymptotic_iff_tendsto_kineticMomentOne_sub
    (hf : ∀ T > (0 : ℝ), IsKineticConsensusWeakSolution ψ b N X f₀ T f)
    (hN : HasPopulationGrowth b N) (hN_inf : Tendsto N atTop atTop)
    (hψ : IsLipschitzCommWeight ψ Lψ) (hψ_bd : ∀ r ≥ (0 : ℝ), ψ r ≤ ψM)
    (hX_meas : Measurable (fun t ↦ X t (N t))) {Rin XB : ℝ} (hRin : 0 ≤ Rin)
    (hXB : 0 ≤ XB)
    (hf₀ : ((f₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d)))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rin)ᶜ = 0)
    (hX_bd : ∀ t ≥ (0 : ℝ), ‖X t (N t)‖ ≤ XB) :
    HasC1Asymptotic N X ↔
      Tendsto (fun t ↦ kineticMomentOne ((f t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d))) - X t (N t)) atTop (𝓝 0) := by
  rw [hasC1Asymptotic_iff]
  have hdiff := tendsto_kineticMomentOne_sub_inv_smul_integral_deriv_zero hf hN hN_inf hψ hψ_bd
    hX_meas hRin hXB hf₀ hX_bd
  exact ⟨fun hc1 ↦ by simpa using hdiff.add hc1, fun hm1 ↦ by simpa using hm1.sub hdiff⟩

/-- **Corollary 3 (`\label{corollary: M_1}`, `N_∞ < ∞` limit)**: when `N_∞ < ∞`,
`M₁(t) → (N₀ / N_∞) M₁(0) + N_∞⁻¹ ∫₀^∞ (b(s, N_s) N_s) X(s, N_s) ds`. -/
theorem tendsto_kineticMomentOne_of_bddAbove
    (hf : ∀ T > (0 : ℝ), IsKineticConsensusWeakSolution ψ b N X f₀ T f)
    (hN : HasPopulationGrowth b N) (hψ : IsLipschitzCommWeight ψ Lψ)
    (hψ_bd : ∀ r ≥ (0 : ℝ), ψ r ≤ ψM) (hX_meas : Measurable (fun t ↦ X t (N t)))
    {Rin XB : ℝ} (hRin : 0 ≤ Rin) (hXB : 0 ≤ XB)
    (hf₀ : ((f₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d)))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rin)ᶜ = 0)
    (hX_bd : ∀ t ≥ (0 : ℝ), ‖X t (N t)‖ ≤ XB) (hbdd : BddAbove (N '' Ici 0)) :
    Tendsto (fun t ↦ kineticMomentOne ((f t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d)))) atTop
      (𝓝 ((N 0 / sSup (N '' Ici 0)) • kineticMomentOne
          ((f₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
            Measure (EuclideanSpace ℝ (Fin d))) +
        (sSup (N '' Ici 0))⁻¹ • ∫ s in Ioi (0 : ℝ), (b s (N s) * N s) • X s (N s))) := by
  let N_inf := sSup (N '' Ici 0)
  have hN_inf_pos : 0 < N_inf := hN.zero_pos.trans_le (le_csSup hbdd ⟨0, mem_Ici.2 le_rfl, rfl⟩)
  have hN_lim : Tendsto N atTop (𝓝 N_inf) := hN.tendsto_limit_of_bddAbove hbdd
  have hb_int : IntegrableOn (fun s ↦ b s (N s)) (Ioi 0) := by
    rwa [← integrableOn_Ici_iff_integrableOn_Ioi, ← hN.bddAbove_iff_integrableOn]
  have hint : IntegrableOn (fun s ↦ (b s (N s) * N s) • X s (N s)) (Ioi 0) := by
    refine (hb_int.const_mul (N_inf * XB)).mono'
      (((hN.continuousOn_rate.mul hN.continuousOn).mono Ioi_subset_Ici_self
        |>.aestronglyMeasurable measurableSet_Ioi).smul hX_meas.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (hN.rate_nonneg hs.le) (hN.pos hs.le).le)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨s, hs.le, rfl⟩)
      (hN.rate_nonneg hs.le)) (hX_bd s hs.le) (norm_nonneg _)
      (mul_nonneg (hN.rate_nonneg hs.le) hN_inf_pos.le)).trans_eq (by ring)
  refine ((((tendsto_const_nhds (x := N 0)).div hN_lim hN_inf_pos.ne').smul_const
    (kineticMomentOne ((f₀ : ProbEuc d) : Measure (Euc d)))).add
      ((hN_lim.inv₀ hN_inf_pos.ne').smul
        (intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id))).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact (kineticMomentOne_eq_add_inv_smul_integral (hf (t + 1) (by linarith)) hN hψ hψ_bd hX_meas
    hRin hXB hf₀ (fun r hr ↦ hX_bd r hr.1) ⟨ht, by linarith⟩).symm

end FirstMomentAsymptotics

end Papers.arxiv_2505_19791
