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

public import Papers.arxiv_2505_19791.KineticDerivation

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.MeasureTheory.Integral.Measurable

/-!
# Kinetic Support Preservation (Proposition 7)

Weight truncation stability and uniform compact-support propagation in
`Metric.closedBall 0 (max Rin XB)` for weak solutions of the growing-population kinetic
consensus equation (Proposition 7 `\label{proposition: Kinet_Well-posedness}`,
`arXiv:2505.19791`).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2505_19791

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev ProbEuc (d : ℕ) := ProbabilityMeasure (Euc d)

section TruncationAndWeights

variable {d : ℕ} {ψ : ℝ → ℝ} {Lψ B R : ℝ} {b : ℝ → ℝ → ℝ} {N : ℝ → ℝ}
  {X : ℝ → ℝ → EuclideanSpace ℝ (Fin d)}
  {f₀ : TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))} {T : ℝ}
  {f : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))}

/-- A Type II communication weight is globally bounded on `[0, ∞)` by `ψ 0 + Lψ`. -/
theorem IsTypeIICommWeight.le (hψ : IsTypeIICommWeight ψ Lψ) {r : ℝ} (hr : 0 ≤ r) :
    ψ r ≤ ψ 0 + Lψ := by
  rcases (isTypeIICommWeight_iff ψ Lψ).1 hψ with ⟨hLip, hsupp⟩
  rcases le_or_gt 1 r with hr1 | hr1
  · rw [hsupp r hr1]; exact add_nonneg (hLip.nonneg 0 le_rfl) hLip.lipConst_nonneg
  · have h1 := (le_abs_self _).trans (hLip.lip r hr 0 le_rfl)
    rw [sub_zero, abs_of_nonneg hr] at h1
    nlinarith [hLip.lipConst_nonneg]

private lemma abs_min_sub_min_le (r₁ r₂ B : ℝ) : |min r₁ B - min r₂ B| ≤ |r₁ - r₂| := by
  simpa [Real.dist_eq] using
    (LipschitzWith.id.min (LipschitzWith.const B) :
      LipschitzWith (max 1 0) (fun r : ℝ ↦ min r B)).dist_le_mul r₁ r₂

/-- Truncating a Lipschitz communication weight at `B ≥ 0` preserves `IsLipschitzCommWeight`. -/
theorem isLipschitzCommWeight_truncatedWeight (hψ : IsLipschitzCommWeight ψ Lψ) (hB : 0 ≤ B) :
    IsLipschitzCommWeight (fun r ↦ ψ (min r B)) Lψ := by
  rw [isLipschitzCommWeight_iff]
  refine ⟨hψ.lipConst_nonneg, fun r hr ↦ hψ.nonneg _ (le_min hr hB), fun r₁ hr₁ r₂ hr₂ ↦ ?_⟩
  exact (hψ.lip _ (le_min hr₁ hB) _ (le_min hr₂ hB)).trans
    (mul_le_mul_of_nonneg_left (abs_min_sub_min_le r₁ r₂ B) hψ.lipConst_nonneg)

/-- On a measure supported in `closedBall 0 R`, truncating `ψ` at `B ≥ 2 * R` does not change
`kineticVelocity ψ μ x` at any point `x ∈ closedBall 0 R`. -/
theorem kineticVelocity_truncatedWeight_eq {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : μ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ = 0)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Metric.closedBall 0 R) (hB : 2 * R ≤ B) :
    kineticVelocity (fun r ↦ ψ (min r B)) μ x = kineticVelocity ψ μ x := by
  rw [kineticVelocity_def, kineticVelocity_def]
  refine integral_congr_ae ((ae_iff.2 hμ).mono fun y hy ↦ ?_)
  have hyR : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
  have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  dsimp only; rw [min_eq_left ((norm_sub_le y x).trans (by linarith))]

private lemma isKineticConsensusWeakSolution_congr_weight {ψ₁ ψ₂ : ℝ → ℝ}
    (hf : IsKineticConsensusWeakSolution ψ₁ b N X f₀ T f)
    (hsupp : ∀ t ∈ Ico 0 T,
      ((f t : ProbEuc d) : Measure (Euc d)) (Metric.closedBall 0 R)ᶜ = 0)
    (h_eq : ∀ {μ : Measure (Euc d)}, μ (Metric.closedBall 0 R)ᶜ = 0 →
      ∀ x ∈ Metric.closedBall 0 R, kineticVelocity ψ₁ μ x = kineticVelocity ψ₂ μ x) :
    IsKineticConsensusWeakSolution ψ₂ b N X f₀ T f := by
  rw [isKineticConsensusWeakSolution_iff] at hf ⊢
  refine ⟨hf.1, hf.2.1, hf.2.2.1, fun φ hφ hφc hφs ↦ ?_⟩
  rw [← hf.2.2.2 hφ hφc hφs]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  refine integral_congr_ae ((ae_iff.2 (hsupp t (Ioo_subset_Ico_self ht))).mono fun x hx ↦ ?_)
  dsimp only
  rw [h_eq (hsupp t (Ioo_subset_Ico_self ht)) x hx]

/-- Truncating `ψ` at `B ≥ 2 * R` preserves weak solutions whose time slices are supported in
`closedBall 0 R`. -/
theorem isKineticConsensusWeakSolution_truncatedWeight
    (hf : IsKineticConsensusWeakSolution ψ b N X f₀ T f)
    (hsupp : ∀ t ∈ Ico 0 T,
      ((f t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d)))
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ = 0)
    (hB : 2 * R ≤ B) :
    IsKineticConsensusWeakSolution (fun r ↦ ψ (min r B)) b N X f₀ T f :=
  isKineticConsensusWeakSolution_congr_weight hf hsupp
    fun hμ _ hx ↦ (kineticVelocity_truncatedWeight_eq hμ hx hB).symm

/-- Conversely, a weak solution for the truncated weight `r ↦ ψ (min r B)` supported in
`closedBall 0 R` (`2 * R ≤ B`) is a weak solution for `ψ`. -/
theorem isKineticConsensusWeakSolution_of_truncatedWeight
    (hf : IsKineticConsensusWeakSolution (fun r ↦ ψ (min r B)) b N X f₀ T f)
    (hsupp : ∀ t ∈ Ico 0 T,
      ((f t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d)))
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ = 0)
    (hB : 2 * R ≤ B) :
    IsKineticConsensusWeakSolution ψ b N X f₀ T f :=
  isKineticConsensusWeakSolution_congr_weight hf hsupp
    fun hμ _ hx ↦ kineticVelocity_truncatedWeight_eq hμ hx hB

end TruncationAndWeights

section SupportPreservation

variable {d : ℕ} {ψ : ℝ → ℝ} {Lψ ψM : ℝ} {b : ℝ → ℝ → ℝ} {N : ℝ → ℝ}
  {X : ℝ → ℝ → EuclideanSpace ℝ (Fin d)}
  {f₀ : TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))} {T : ℝ}
  {f : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))}

private def barrierDeriv (R r : ℝ) : ℝ := max 0 (min (r - R) 1)
private def barrierFun (R r : ℝ) : ℝ := ∫ s in R..r, barrierDeriv R s

private lemma barrierDeriv_nonneg {R r : ℝ} : 0 ≤ barrierDeriv R r := le_max_left _ _
private lemma barrierDeriv_le_one {R r : ℝ} : barrierDeriv R r ≤ 1 :=
  max_le zero_le_one (min_le_right _ _)
private lemma barrierDeriv_monotone (R : ℝ) : Monotone (barrierDeriv R) :=
  fun _ _ h ↦ max_le_max_left 0 (min_le_min_right 1 (sub_le_sub_right h R))
private lemma continuous_barrierDeriv (R : ℝ) : Continuous (barrierDeriv R) :=
  continuous_const.max ((continuous_id.sub continuous_const).min continuous_const)
private lemma barrierDeriv_eq_zero_of_le {R r : ℝ} (hr : r ≤ R) : barrierDeriv R r = 0 :=
  max_eq_left ((min_le_left _ _).trans (sub_nonpos.2 hr))

private lemma barrierFun_eq_zero_of_le {R r : ℝ} (hr : r ≤ R) : barrierFun R r = 0 := by
  rw [barrierFun, intervalIntegral.integral_congr (g := fun _ ↦ 0) fun s hs ↦
    barrierDeriv_eq_zero_of_le (by rw [uIcc_of_ge hr] at hs; exact hs.2),
    intervalIntegral.integral_zero]

private lemma barrierFun_nonneg {R r : ℝ} : 0 ≤ barrierFun R r := by
  rcases le_or_gt r R with hr | hr
  · rw [barrierFun_eq_zero_of_le hr]
  · exact intervalIntegral.integral_nonneg hr.le fun _ _ ↦ barrierDeriv_nonneg

private lemma barrierFun_le_max {R r : ℝ} : barrierFun R r ≤ max (r - R) 0 := by
  rcases le_or_gt r R with hr | hr
  · rw [barrierFun_eq_zero_of_le hr]; exact le_max_right _ _
  · refine (intervalIntegral.integral_mono_on hr.le
      ((continuous_barrierDeriv R).intervalIntegrable R r) intervalIntegrable_const
      fun _ _ ↦ barrierDeriv_le_one).trans ?_
    simp

private lemma barrierFun_pos_of_lt {R r : ℝ} (hr : R < r) : 0 < barrierFun R r :=
  intervalIntegral.integral_pos hr (continuous_barrierDeriv R).continuousOn
    (fun _ _ ↦ barrierDeriv_nonneg)
    ⟨r, right_mem_Icc.2 hr.le, lt_max_of_lt_right (lt_min (sub_pos.2 hr) zero_lt_one)⟩

private lemma hasDerivAt_barrierFun (R r : ℝ) :
    HasDerivAt (barrierFun R) (barrierDeriv R r) r :=
  intervalIntegral.integral_hasDerivAt_right
    ((continuous_barrierDeriv R).intervalIntegrable R r)
    ((continuous_barrierDeriv R).stronglyMeasurableAtFilter _ _)
    (continuous_barrierDeriv R).continuousAt

private def barrierGrad (R : ℝ) (x : Euc d) : Euc d := (barrierDeriv R ‖x‖ / ‖x‖) • x
private def barrierPotential (R : ℝ) (x : Euc d) : ℝ := barrierFun R ‖x‖

private lemma norm_barrierGrad_le {R : ℝ} (x : Euc d) : ‖barrierGrad R x‖ ≤ 1 := by
  by_cases hx : x = 0
  · simp [barrierGrad, hx]
  · rw [barrierGrad, norm_smul,
      Real.norm_of_nonneg (div_nonneg barrierDeriv_nonneg (norm_nonneg _)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 hx)]
    exact barrierDeriv_le_one

private lemma inner_barrierGrad_sub_le_zero {R : ℝ} (hR : 0 ≤ R) (x y : Euc d) :
    @inner ℝ _ _ (barrierGrad R x - barrierGrad R y) (y - x) ≤ 0 := by
  let cx := barrierDeriv R ‖x‖ / ‖x‖
  let cy := barrierDeriv R ‖y‖ / ‖y‖
  have hcx : cx * ‖x‖ = barrierDeriv R ‖x‖ := by
    by_cases hx : x = 0 <;> [simp [cx, hx, barrierDeriv_eq_zero_of_le hR];
      exact div_mul_cancel₀ _ (norm_ne_zero_iff.2 hx)]
  have hcy : cy * ‖y‖ = barrierDeriv R ‖y‖ := by
    by_cases hy : y = 0 <;> [simp [cy, hy, barrierDeriv_eq_zero_of_le hR];
      exact div_mul_cancel₀ _ (norm_ne_zero_iff.2 hy)]
  have hmono : (barrierDeriv R ‖x‖ - barrierDeriv R ‖y‖) * (‖y‖ - ‖x‖) ≤ 0 := by
    rcases le_total ‖x‖ ‖y‖ with hxy | hyx
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (barrierDeriv_monotone R hxy))
        (sub_nonneg.2 hxy)
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (barrierDeriv_monotone R hyx))
        (sub_nonpos.2 hyx)
  have hcs : (cx + cy) * @inner ℝ _ _ x y ≤ (cx + cy) * (‖x‖ * ‖y‖) :=
    mul_le_mul_of_nonneg_left (real_inner_le_norm x y)
      (add_nonneg (div_nonneg barrierDeriv_nonneg (norm_nonneg _))
        (div_nonneg barrierDeriv_nonneg (norm_nonneg _)))
  have hcalc : @inner ℝ _ _ (barrierGrad R x - barrierGrad R y) (y - x) =
      (cx + cy) * @inner ℝ _ _ x y - cx * ‖x‖ ^ 2 - cy * ‖y‖ ^ 2 := by
    simp only [barrierGrad, cx, cy, inner_sub_left, inner_sub_right, inner_smul_left,
      real_inner_comm y x, real_inner_self_eq_norm_sq, starRingEnd_apply, star_trivial]
    ring
  rw [hcalc]
  calc (cx + cy) * @inner ℝ _ _ x y - cx * ‖x‖ ^ 2 - cy * ‖y‖ ^ 2
      ≤ (cx + cy) * (‖x‖ * ‖y‖) - cx * ‖x‖ ^ 2 - cy * ‖y‖ ^ 2 := by linarith [hcs]
    _ = (cx * ‖x‖) * ‖y‖ + (cy * ‖y‖) * ‖x‖ - cx * ‖x‖ * ‖x‖ - cy * ‖y‖ * ‖y‖ := by ring
    _ = (barrierDeriv R ‖x‖ - barrierDeriv R ‖y‖) * (‖y‖ - ‖x‖) := by rw [hcx, hcy]; ring
    _ ≤ 0 := hmono

private lemma hasFDerivAt_barrierPotential {R : ℝ} (hR : 0 < R) (x : Euc d) :
    HasFDerivAt (barrierPotential R) (innerSL ℝ (barrierGrad R x)) x := by
  by_cases hx : x = 0
  · subst hx
    have heq : barrierPotential R =ᶠ[𝓝 (0 : Euc d)] fun _ ↦ (0 : ℝ) :=
      eventually_of_mem (Metric.ball_mem_nhds 0 hR) fun y hy ↦ barrierFun_eq_zero_of_le
        (by simpa [Metric.mem_ball, dist_zero_right] using hy : ‖y‖ < R).le
    have hg0 : barrierGrad R (0 : Euc d) = 0 := by simp [barrierGrad]
    simpa [hg0] using (hasFDerivAt_const (0 : ℝ) (0 : Euc d)).congr_of_eventuallyEq heq
  · have hd := (hasDerivAt_barrierFun R ‖x‖).comp_hasFDerivAt x (TauCeti.hasFDerivAt_norm_of_ne hx)
    have hclm : barrierDeriv R ‖x‖ • (‖x‖⁻¹ • innerSL ℝ x) = innerSL ℝ (barrierGrad R x) := by
      ext v; simp [barrierGrad, div_eq_mul_inv, mul_assoc]
    rwa [hclm] at hd

private lemma contDiff_barrierPotential (d : ℕ) {R : ℝ} (hR : 0 < R) :
    ContDiff ℝ 1 (barrierPotential (d := d) R) := by
  refine contDiff_one_iff_fderiv.2
    ⟨fun x ↦ (hasFDerivAt_barrierPotential hR x).differentiableAt, ?_⟩
  rw [show fderiv ℝ (barrierPotential (d := d) R) = fun x ↦ innerSL ℝ (barrierGrad R x) from
    funext fun x ↦ (hasFDerivAt_barrierPotential hR x).fderiv]
  refine (innerSL ℝ (E := Euc d)).continuous.comp <| continuous_iff_continuousAt.2 fun x ↦ ?_
  by_cases hx : x = 0
  · subst hx
    have heq : barrierGrad (d := d) R =ᶠ[𝓝 (0 : Euc d)] fun _ ↦ (0 : Euc d) :=
      eventually_of_mem (Metric.ball_mem_nhds 0 hR) fun y hy ↦ by
        simp [barrierGrad, barrierDeriv_eq_zero_of_le
          (by simpa [Metric.mem_ball, dist_zero_right] using hy : ‖y‖ < R).le]
    exact continuousAt_const.congr heq.symm
  · exact (((continuous_barrierDeriv R).comp continuous_norm).continuousAt.div
      continuous_norm.continuousAt (norm_ne_zero_iff.2 hx)).smul continuousAt_id

private lemma symmetrize_inner_kineticVelocity_nonpos (hψ : IsLipschitzCommWeight ψ Lψ)
    (hψ_bd : ∀ r ≥ (0 : ℝ), ψ r ≤ ψM) {R : ℝ} (hR : 0 ≤ R) {μ : Measure (Euc d)}
    [IsProbabilityMeasure μ] (hμ : TauCeti.HasFiniteMoment 1 μ) :
    ∫ x, @inner ℝ _ _ (barrierGrad R x) (kineticVelocity ψ μ x) ∂μ ≤ 0 := by
  have hψM0 : 0 ≤ ψM := (hψ.nonneg 0 le_rfl).trans (hψ_bd 0 le_rfl)
  have hid : Integrable (fun y : Euc d ↦ ‖y‖) μ := (hμ.memLp_id.integrable le_rfl).norm
  have hbg : Measurable (barrierGrad (d := d) R) :=
    (((continuous_barrierDeriv R).measurable.comp continuous_norm.measurable).div
      continuous_norm.measurable).smul continuous_id.measurable
  have hKx_int (x : Euc d) : Integrable (fun y : Euc d ↦ ψ ‖y - x‖ • (y - x)) μ :=
    (((hid.add (integrable_const ‖x‖)).const_mul ψM).mono'
      ((hψ.continuousOn.comp_continuous (continuous_id.sub continuous_const).norm
        fun _ ↦ norm_nonneg _).smul (continuous_id.sub continuous_const)).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by
        rw [norm_smul, Real.norm_of_nonneg (hψ.nonneg _ (norm_nonneg _))]
        exact mul_le_mul (hψ_bd _ (norm_nonneg _)) (norm_sub_le y x) (norm_nonneg _) hψM0))
  have hinner_eq (x : Euc d) :
      @inner ℝ _ _ (barrierGrad R x) (kineticVelocity ψ μ x) =
        ∫ y, ψ ‖y - x‖ * @inner ℝ _ _ (barrierGrad R x) (y - x) ∂μ := by
    rw [kineticVelocity_def]
    simpa [innerSL_apply_apply, inner_smul_right, mul_comm] using
      ((innerSL ℝ (barrierGrad R x)).integral_comp_comm (hKx_int x)).symm
  let F₁ (p : Euc d × Euc d) : ℝ := ψ ‖p.2 - p.1‖ * @inner ℝ _ _ (barrierGrad R p.1) (p.2 - p.1)
  let F₂ (p : Euc d × Euc d) : ℝ := ψ ‖p.2 - p.1‖ * @inner ℝ _ _ (barrierGrad R p.2) (p.2 - p.1)
  have hdom : Integrable (fun p : Euc d × Euc d ↦ ψM * (‖p.1‖ + ‖p.2‖)) (μ.prod μ) :=
    ((hid.comp_fst μ).add (hid.comp_snd μ)).const_mul ψM
  have h_int (g : Euc d × Euc d → Euc d) (hg : Measurable g) :
      Integrable (fun p : Euc d × Euc d ↦ ψ ‖p.2 - p.1‖ * @inner ℝ _ _ (barrierGrad R (g p))
        (p.2 - p.1)) (μ.prod μ) :=
    hdom.mono' ((((hψ.continuousOn.comp_continuous (continuous_snd.sub continuous_fst).norm
      fun _ ↦ norm_nonneg _).measurable).mul ((continuous_inner (𝕜 := ℝ) (E := Euc d)
        ).measurable.comp
      ((hbg.comp hg).prodMk (measurable_snd.sub measurable_fst)))).aestronglyMeasurable)
      (ae_of_all _ fun ⟨x, y⟩ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hψ.nonneg _ (norm_nonneg _))]
        refine mul_le_mul (hψ_bd _ (norm_nonneg _)) ?_ (abs_nonneg _) hψM0
        exact (abs_real_inner_le_norm _ _).trans <|
          (mul_le_mul (norm_barrierGrad_le _) (norm_sub_le y x) (norm_nonneg _) zero_le_one).trans
            (by linarith))
  have hF₁_int : Integrable F₁ (μ.prod μ) := h_int Prod.fst measurable_fst
  have hF₂_int : Integrable F₂ (μ.prod μ) := h_int Prod.snd measurable_snd
  have hswap : ∫ p, F₂ p ∂(μ.prod μ) = -∫ p, F₁ p ∂(μ.prod μ) := by
    rw [integral_prod_symm F₂ hF₂_int, integral_prod F₁ hF₁_int, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only; rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [F₁, F₂]
    rw [norm_sub_rev x y, show x - y = -(y - x) by abel, inner_neg_right, mul_neg, neg_neg]
  have hnonpos : ∫ p, (F₁ p - F₂ p) ∂(μ.prod μ) ≤ 0 := integral_nonpos fun ⟨x, y⟩ ↦ by
    dsimp only [F₁, F₂]
    rw [← mul_sub, ← inner_sub_left]
    exact mul_nonpos_of_nonneg_of_nonpos (hψ.nonneg _ (norm_nonneg _))
      (inner_barrierGrad_sub_le_zero hR x y)
  rw [integral_sub hF₁_int hF₂_int, hswap, sub_neg_eq_add] at hnonpos
  simp_rw [hinner_eq]
  rw [← integral_prod F₁ hF₁_int]
  linarith

private lemma measure_compl_closedBall_eq_zero_of_lt
    (hf : IsKineticConsensusWeakSolution ψ b N X f₀ T f) (hN : HasPopulationGrowth b N)
    (hψ : IsLipschitzCommWeight ψ Lψ) (hψ_bd : ∀ r ≥ (0 : ℝ), ψ r ≤ ψM)
    (hX_meas : Measurable (fun t ↦ X t (N t))) {Rin XB : ℝ} (hRin : 0 ≤ Rin)
    (hf₀ : ((f₀ : ProbEuc d) : Measure (Euc d)) (Metric.closedBall 0 Rin)ᶜ = 0)
    (hX_bd : ∀ t ∈ Ico 0 T, ‖X t (N t)‖ ≤ XB) {R : ℝ} (hR : max Rin XB < R) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Ico 0 T) :
    ((f t₀ : ProbEuc d) : Measure (Euc d)) (Metric.closedBall 0 R)ᶜ = 0 := by
  have hR_pos : 0 < R := (le_max_of_le_left hRin).trans_lt hR
  have hf' := (isKineticConsensusWeakSolution_iff _ _ _ _ _ _ _).1 hf
  rcases eq_or_lt_of_le ht₀.1 with rfl | ht₀_pos
  · rw [hf'.2.2.1]
    exact measure_mono_null (compl_subset_compl.2 <| Metric.closedBall_subset_closedBall
      ((le_max_left Rin XB).trans hR.le)) hf₀
  let T' : ℝ := (t₀ + T) / 2
  have hT'0 : 0 < T' := by dsimp [T']; linarith [ht₀_pos, ht₀.2]
  have hT'T : T' < T := by dsimp [T']; linarith [ht₀.2]
  have ht₀_T' : t₀ ≤ T' := by dsimp [T']; linarith [ht₀.2]
  let τ (t : ℝ) : ℝ := min (max t 0) T'
  have hτ_mem (t : ℝ) : τ t ∈ Icc 0 T' := ⟨le_min (le_max_right t 0) hT'0.le, min_le_right _ _⟩
  have hτ_id {t : ℝ} (ht : t ∈ Icc 0 T') : τ t = t := by simp [τ, ht.1, ht.2]
  have hc := isContinuityEquationWithSource_of_isKineticConsensusWeakSolution hf hN hψ hψ_bd
    hX_meas hT'0 hT'T
  let ν (t : ℝ) : FiniteMeasure (Euc d) :=
    (N (τ t)).toNNReal • (f (τ t) : ProbEuc d).toFiniteMeasure
  have hν_eq (t : ℝ) :
      (ν t : Measure (Euc d)) = ENNReal.ofReal (N (τ t)) • (f (τ t) : Measure (Euc d)) := by
    simp [ν, ENNReal.ofReal]
  have hf_τ : Continuous (fun t ↦ f (τ t)) :=
    hf'.2.1.comp_continuous ((continuous_id.max continuous_const).min continuous_const)
      fun t ↦ ⟨(hτ_mem t).1, (hτ_mem t).2.trans_lt hT'T⟩
  have hν_cont : ContinuousOn ν (Icc 0 T') :=
    continuousOn_finiteMeasure_of_continuousOn_wasserstein hf_τ.continuousOn
      (hN.continuousOn.comp_continuous ((continuous_id.max continuous_const).min continuous_const)
        fun t ↦ (hτ_mem t).1).continuousOn
  have hc_ν : IsContinuityEquationWithSource (fun t ↦ (ν t : Measure (Euc d)))
      (fun t x ↦ kineticVelocity ψ (f (τ t) : Measure (Euc d)) x)
      (fun t ↦ ENNReal.ofReal (b (τ t) (N (τ t)) * N (τ t)) • Measure.dirac (X (τ t) (N (τ t))))
      0 T' := by simpa [hν_eq] using hc
  have hψM0 : 0 ≤ ψM := (hψ.nonneg 0 le_rfl).trans (hψ_bd 0 le_rfl)
  obtain ⟨M_dist, hM_dist⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuous_id.dist (continuous_const (y := f 0))).comp hf_τ).continuousOn (s := Icc 0 T')
  let M₁ := ∫ y, ‖y‖ ∂(f 0 : Measure (Euc d)) + M_dist
  have hM₁ {r : ℝ} (hr : r ∈ Icc 0 T') : ∫ y, ‖y‖ ∂(f (τ r) : Measure (Euc d)) ≤ M₁ := by
    have hsub := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one
      (μ := (f (τ r) : Measure (Euc d))) (ν := (f 0 : Measure (Euc d)))
      (f := fun y : Euc d ↦ ‖y‖) (lipschitzWith_iff_dist_le_mul.2 fun y₁ y₂ ↦ by
        simpa [Real.dist_eq, dist_eq_norm] using abs_norm_sub_norm_le y₁ y₂)
      ((f (τ r)).hasFiniteMoment.memLp_id.integrable le_rfl).norm
      ((f 0).hasFiniteMoment.memLp_id.integrable le_rfl).norm
    have hle := (ENNReal.ofReal_le_iff_le_toReal
      (TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist (f (τ r)) (f 0))).1 hsub
    rw [← TauCeti.WassersteinSpace.dist_def] at hle
    have hbd : dist (f (τ r)) (f 0) ≤ M_dist := by
      simpa [Function.comp_def, Real.norm_of_nonneg dist_nonneg] using hM_dist r hr
    linarith
  have hM₁0 : 0 ≤ M₁ := (integral_nonneg fun _ ↦ norm_nonneg _).trans (hM₁ (left_mem_Icc.2 hT'0.le))
  let χ : ContDiffBump (0 : Euc d) := ⟨1, 2, one_pos, one_lt_two⟩
  have hχ_tsupp : tsupport (χ : Euc d → ℝ) ⊆ Metric.closedBall 0 2 :=
    closure_minimal (by rw [χ.support_eq]; exact Metric.ball_subset_closedBall)
      Metric.isClosed_closedBall
  obtain ⟨Cχ, hCχ⟩ :=
    ((χ.contDiff (n := 1)).continuous_fderiv one_ne_zero).bounded_above_of_compact_support
      (χ.hasCompactSupport.fderiv ℝ)
  have hCχ0 : 0 ≤ Cχ := (norm_nonneg _).trans (hCχ 0)
  let s (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  let φn (n : ℕ) (x : Euc d) : ℝ := χ (s n • x) * barrierPotential R x
  have hφn_cd (n : ℕ) : ContDiff ℝ 1 (φn n) :=
    ((χ.contDiff (n := 1)).comp ((s n • ContinuousLinearMap.id ℝ (Euc d)).contDiff)).mul
      (contDiff_barrierPotential d hR_pos)
  have hφn_cpt (n : ℕ) : HasCompactSupport (φn n) :=
    (χ.hasCompactSupport.comp_homeomorph
      (Homeomorph.smulOfNeZero (s n) (by dsimp [s]; positivity))).mul_right
  have hφn_fd (n : ℕ) (x w : Euc d) :
      fderiv ℝ (φn n) x w = χ (s n • x) * @inner ℝ _ _ (barrierGrad R x) w +
        barrierPotential R x * fderiv ℝ χ (s n • x) (s n • w) := by
    have h1 := ((χ.contDiff (n := 1)).differentiable one_ne_zero (s n • x)).hasFDerivAt.comp x
      (s n • ContinuousLinearMap.id ℝ (Euc d)).hasFDerivAt
    have hmul := h1.mul (hasFDerivAt_barrierPotential hR_pos x)
    rw [show φn n = (⇑χ ∘ HSMul.hSMul (s n)) * barrierPotential R from rfl, hmul.fderiv]
    simp
  have hun_fd (n : ℕ) (r : ℝ) (x w : Euc d) :
      fderiv ℝ (φn n ∘ Prod.snd) (r, x) (1, w) = fderiv ℝ (φn n) x w := by
    have h := ((hφn_cd n).differentiable one_ne_zero x).hasFDerivAt.comp (r, x)
      (ContinuousLinearMap.snd ℝ ℝ (Euc d)).hasFDerivAt
    simpa using congrArg (fun L : ℝ × Euc d →L[ℝ] ℝ ↦ L (1, w)) h.fderiv
  have heq_n (n : ℕ) :
      ∫ x, φn n x ∂(ν t₀ : Measure (Euc d)) =
        ∫ r in (0 : ℝ)..t₀,
          ∫ x, fderiv ℝ (φn n) x (kineticVelocity ψ (f (τ r) : Measure (Euc d)) x)
            ∂(ν r : Measure (Euc d)) := by
    obtain ⟨Mφ, hMφ⟩ := (hφn_cd n).continuous.bounded_above_of_compact_support (hφn_cpt n)
    obtain ⟨Cφ, hCφ⟩ :=
      ((hφn_cd n).continuous_fderiv one_ne_zero).bounded_above_of_compact_support
        ((hφn_cpt n).fderiv ℝ)
    have h_id := hc_ν.intervalIntegral_integral_fderiv_eq_sub hν_cont
      ((hφn_cd n).comp contDiff_snd) (M := Mφ) (fun q ↦ hMφ q.2)
      (M' := Cφ * ‖ContinuousLinearMap.snd ℝ ℝ (Euc d)‖) (fun ⟨r, x⟩ ↦ by
        have h := ((hφn_cd n).differentiable one_ne_zero x).hasFDerivAt.comp (r, x)
          (ContinuousLinearMap.snd ℝ ℝ (Euc d)).hasFDerivAt
        rw [show fderiv ℝ (φn n ∘ Prod.snd) (r, x) =
          fderiv ℝ (φn n) x ∘SL ContinuousLinearMap.snd ℝ ℝ (Euc d) from h.fderiv]
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right (hCφ x) (norm_nonneg _)))
      (left_mem_Icc.2 hT'0.le) ⟨ht₀_pos.le, ht₀_T'⟩
    simp only [Function.comp_apply] at h_id
    have h0_eq : ∫ x, φn n x ∂(ν 0 : Measure (Euc d)) = 0 := by
      rw [hν_eq, integral_smul_measure, hτ_id (left_mem_Icc.2 hT'0.le), hf'.2.2.1]
      refine smul_eq_zero_of_right _ (integral_eq_zero_of_ae <|
        (ae_iff.2 hf₀).mono fun x hx ↦ ?_)
      have hxR : ‖x‖ ≤ R := (by simpa [Metric.mem_closedBall, dist_zero_right] using hx :
        ‖x‖ ≤ Rin).trans ((le_max_left Rin XB).trans hR.le)
      simp [φn, barrierPotential, barrierFun_eq_zero_of_le hxR]
    have hsrc_eq : ∫ r in (0 : ℝ)..t₀,
        ∫ x, φn n x ∂(ENNReal.ofReal (b (τ r) (N (τ r)) * N (τ r)) •
          Measure.dirac (X (τ r) (N (τ r)))) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ 0) fun r hr ↦ ?_,
        intervalIntegral.integral_zero]
      have hrI : r ∈ Icc 0 T' := uIcc_subset_Icc (left_mem_Icc.2 hT'0.le) ⟨ht₀_pos.le, ht₀_T'⟩ hr
      rw [integral_smul_measure, integral_dirac]
      have hxR : ‖X (τ r) (N (τ r))‖ ≤ R := by
        rw [hτ_id hrI]
        exact (hX_bd r ⟨hrI.1, hrI.2.trans_lt hT'T⟩).trans ((le_max_right Rin XB).trans hR.le)
      simp [φn, barrierPotential, barrierFun_eq_zero_of_le hxR]
    rw [hsrc_eq, add_zero, h0_eq, sub_zero] at h_id
    simpa [hun_fd] using h_id.symm
  have hs_lim : Tendsto s atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.congr fun _ ↦ one_div _
  have hχ_lim (x : Euc d) : Tendsto (fun n ↦ χ (s n • x)) atTop (𝓝 1) := by
    have h0 := χ.continuous.continuousAt.tendsto.comp
      (by simpa [zero_smul] using hs_lim.smul_const x)
    rwa [χ.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)] at h0
  have hL_lim : Tendsto (fun n ↦ ∫ x, φn n x ∂(ν t₀ : Measure (Euc d))) atTop
      (𝓝 (∫ x, barrierPotential R x ∂(ν t₀ : Measure (Euc d)))) := by
    rw [hν_eq]
    simp_rw [integral_smul_measure]
    refine Tendsto.const_smul ?_ _
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖x‖)
      (fun n ↦ (hφn_cd n).continuous.aestronglyMeasurable)
      ((f (τ t₀)).hasFiniteMoment.memLp_id.integrable le_rfl).norm
      (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
    · unfold φn barrierPotential
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg χ.nonneg, abs_of_nonneg barrierFun_nonneg]
      exact (mul_le_mul χ.le_one barrierFun_le_max barrierFun_nonneg zero_le_one).trans
        (by rw [one_mul]; exact max_le (by linarith [hR_pos]) (norm_nonneg x))
    · simpa [φn] using (hχ_lim x).mul_const (barrierPotential R x)
  let K_bd := (1 + 2 * Cχ) * ψM
  have hK_bd : 0 ≤ K_bd := mul_nonneg (by positivity) hψM0
  have hpt_bd (n : ℕ) {r : ℝ} (hr : r ∈ Icc 0 T') (x : Euc d) :
      ‖fderiv ℝ (φn n) x (kineticVelocity ψ (f (τ r) : Measure (Euc d)) x)‖ ≤
        K_bd * (M₁ + ‖x‖) := by
    let v := kineticVelocity ψ (f (τ r) : Measure (Euc d)) x
    have hv_bd : ‖v‖ ≤ ψM * (M₁ + ‖x‖) :=
      (norm_kineticVelocity_le hψ.nonneg hψ_bd (f (τ r)).hasFiniteMoment x).trans
        (mul_le_mul_of_nonneg_left (add_le_add (hM₁ hr) le_rfl) hψM0)
    rw [hφn_fd, Real.norm_eq_abs]
    refine (abs_add_le _ _).trans ?_
    have h1 : |χ (s n • x) * @inner ℝ _ _ (barrierGrad R x) v| ≤ ψM * (M₁ + ‖x‖) := by
      rw [abs_mul, abs_of_nonneg χ.nonneg]
      exact (mul_le_mul χ.le_one ((abs_real_inner_le_norm _ _).trans <|
        (mul_le_mul (norm_barrierGrad_le x) hv_bd (norm_nonneg _) zero_le_one).trans_eq
          (one_mul _)) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have h2 : |barrierPotential R x * fderiv ℝ χ (s n • x) (s n • v)| ≤
        2 * Cχ * (ψM * (M₁ + ‖x‖)) := by
      by_cases hball : ‖s n • x‖ ≤ 2
      · have hs0 : 0 ≤ s n := by positivity
        have hs_phi : s n * barrierPotential R x ≤ 2 := by
          calc s n * barrierPotential R x
              ≤ s n * ‖x‖ := mul_le_mul_of_nonneg_left
                (barrierFun_le_max.trans (max_le (by linarith) (norm_nonneg x))) hs0
            _ = ‖s n • x‖ := by rw [norm_smul, Real.norm_of_nonneg hs0]
            _ ≤ 2 := hball
        rw [map_smul, smul_eq_mul, abs_mul,
          abs_of_nonneg (show 0 ≤ barrierPotential R x from barrierFun_nonneg),
          show barrierPotential R x * |s n * fderiv ℝ χ (s n • x) v| =
            (s n * barrierPotential R x) * |fderiv ℝ χ (s n • x) v| by
              rw [abs_mul, abs_of_nonneg hs0]; ring]
        exact (mul_le_mul hs_phi ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul (hCχ _) hv_bd (norm_nonneg _) hCχ0)) (abs_nonneg _) zero_le_two).trans_eq
          (by ring)
      · have hnot : s n • x ∉ tsupport (χ : Euc d → ℝ) := fun hm ↦
          hball (by simpa [Metric.mem_closedBall, dist_zero_right] using hχ_tsupp hm)
        rw [fderiv_of_notMem_tsupport ℝ hnot, zero_apply, mul_zero, abs_zero]
        positivity
    exact (add_le_add h1 h2).trans_eq (by dsimp [K_bd]; ring)
  have hv_unc := continuous_kineticVelocity_uncurry hψ hψ_bd hf_τ
  have hR_lim : Tendsto (fun n ↦ ∫ r in (0 : ℝ)..t₀,
        ∫ x, fderiv ℝ (φn n) x (kineticVelocity ψ (f (τ r) : Measure (Euc d)) x)
          ∂(ν r : Measure (Euc d))) atTop
      (𝓝 (∫ r in (0 : ℝ)..t₀, ∫ x, @inner ℝ _ _ (barrierGrad R x)
        (kineticVelocity ψ (f (τ r) : Measure (Euc d)) x) ∂(ν r : Measure (Euc d)))) := by
    simp_rw [intervalIntegral.integral_of_le ht₀_pos.le]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ N T' * (K_bd * (2 * M₁)))
      (fun n ↦ StronglyMeasurable.aestronglyMeasurable_integral_measure
        ((((hφn_cd n).continuous_fderiv one_ne_zero).comp continuous_snd).clm_apply
          hv_unc).stronglyMeasurable hc_ν.measurable (ae_of_all _ fun _ ↦ measure_ne_top _ _))
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) (fun n ↦ ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hr' : r ∈ Icc 0 T' := ⟨hr.1.le, hr.2.trans ht₀_T'⟩
      have hid_r : Integrable (fun x : Euc d ↦ K_bd * (M₁ + ‖x‖)) (f (τ r) : Measure (Euc d)) :=
        ((integrable_const M₁).add
          ((f (τ r)).hasFiniteMoment.memLp_id.integrable le_rfl).norm).const_mul K_bd
      have h_r_int : Integrable (fun x ↦ fderiv ℝ (φn n) x
          (kineticVelocity ψ (f (τ r) : Measure (Euc d)) x)) (f (τ r) : Measure (Euc d)) :=
        hid_r.mono' ((((hφn_cd n).continuous_fderiv one_ne_zero).clm_apply
          (hv_unc.comp (Continuous.prodMk_right r))).aestronglyMeasurable)
          (ae_of_all _ (hpt_bd n hr'))
      rw [hν_eq, integral_smul_measure, smul_eq_mul, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.toReal_ofReal (hN.pos (hτ_mem r).1).le]
      have hN_le : N (τ r) ≤ N T' := by rw [hτ_id hr']; exact hN.monotoneOn hr'.1 hT'0.le hr'.2
      have hint_le : |∫ x, fderiv ℝ (φn n) x (kineticVelocity ψ (f (τ r) : Measure (Euc d)) x)
          ∂(f (τ r) : Measure (Euc d))| ≤ K_bd * (2 * M₁) := by
        refine (norm_integral_le_integral_norm _).trans <|
          (integral_mono h_r_int.norm hid_r (hpt_bd n hr')).trans ?_
        have hid_norm : Integrable (fun x : Euc d ↦ ‖x‖) (f (τ r) : Measure (Euc d)) := by
          simpa only [id_eq] using ((f (τ r)).hasFiniteMoment.memLp_id.integrable le_rfl).norm
        rw [integral_const_mul, integral_add (integrable_const _) hid_norm, integral_const,
          probReal_univ, smul_eq_mul, one_mul]
        nlinarith [hM₁ hr', hK_bd]
      exact mul_le_mul hN_le hint_le (abs_nonneg _) (hN.pos hT'0.le).le
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hr' : r ∈ Icc 0 T' := ⟨hr.1.le, hr.2.trans ht₀_T'⟩
      have hid_r : Integrable (fun x : Euc d ↦ K_bd * (M₁ + ‖x‖)) (ν r : Measure (Euc d)) := by
        rw [hν_eq]
        exact (((integrable_const M₁).add
          ((f (τ r)).hasFiniteMoment.memLp_id.integrable le_rfl).norm).const_mul
            K_bd).smul_measure ENNReal.ofReal_ne_top
      have hv_cont := hv_unc.comp (Continuous.prodMk_right r)
      refine tendsto_integral_of_dominated_convergence (fun x ↦ K_bd * (M₁ + ‖x‖))
        (fun n ↦ (((hφn_cd n).continuous_fderiv one_ne_zero).clm_apply
          hv_cont).aestronglyMeasurable) hid_r (fun n ↦ ae_of_all _ (hpt_bd n hr'))
        (ae_of_all _ fun x ↦ ?_)
      let v := kineticVelocity ψ (f (τ r) : Measure (Euc d)) x
      have h_err : Tendsto (fun n ↦ barrierPotential R x * fderiv ℝ χ (s n • x) (s n • v))
          atTop (𝓝 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.2 <| squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun n ↦ ?_) (by simpa using
            (tendsto_const_nhds (x := |barrierPotential R x| * (Cχ * ‖v‖))).mul hs_lim.norm)
        calc ‖barrierPotential R x * fderiv ℝ χ (s n • x) (s n • v)‖
            = |barrierPotential R x| * (|fderiv ℝ χ (s n • x) v| * |s n|) := by
              rw [map_smul, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_mul, mul_comm |s n|]
          _ ≤ |barrierPotential R x| * (Cχ * ‖v‖ * |s n|) := by
              gcongr; exact (ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right (hCχ _) (norm_nonneg _))
          _ = |barrierPotential R x| * (Cχ * ‖v‖) * ‖s n‖ := by rw [Real.norm_eq_abs]; ring
      simpa [hφn_fd] using ((hχ_lim x).mul_const (@inner ℝ _ _ (barrierGrad R x) v)).add h_err
  have h_eq := tendsto_nhds_unique (hL_lim.congr fun n ↦ heq_n n) hR_lim
  have hR_nonpos : ∫ r in (0 : ℝ)..t₀, ∫ x, @inner ℝ _ _ (barrierGrad R x)
      (kineticVelocity ψ (f (τ r) : Measure (Euc d)) x) ∂(ν r : Measure (Euc d)) ≤ 0 := by
    rw [intervalIntegral.integral_of_le ht₀_pos.le]
    refine setIntegral_nonpos measurableSet_Ioc fun r _ ↦ ?_
    rw [hν_eq, integral_smul_measure, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg
      (symmetrize_inner_kineticVelocity_nonpos hψ hψ_bd hR_pos.le (f (τ r)).hasFiniteMoment)
  have h_le0 : ∫ x, barrierPotential R x ∂(f (τ t₀) : Measure (Euc d)) ≤ 0 := by
    rw [hν_eq, integral_smul_measure, smul_eq_mul,
      ENNReal.toReal_ofReal (hN.pos (hτ_mem t₀).1).le] at h_eq
    nlinarith [hN.pos (hτ_mem t₀).1]
  have h_int_bp : Integrable (barrierPotential R) (f t₀ : Measure (Euc d)) :=
    ((f t₀).hasFiniteMoment.memLp_id.integrable le_rfl).norm.mono'
      ((contDiff_barrierPotential d hR_pos).continuous.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        unfold barrierPotential
        rw [Real.norm_of_nonneg barrierFun_nonneg]
        change barrierFun R ‖x‖ ≤ ‖x‖
        exact barrierFun_le_max.trans (max_le (by linarith [hR_pos]) (norm_nonneg x)))
  have h_eq0 : ∫ x, barrierPotential R x ∂(f t₀ : Measure (Euc d)) = 0 :=
    le_antisymm (by simpa [hτ_id ⟨ht₀_pos.le, ht₀_T'⟩] using h_le0)
      (integral_nonneg fun _ ↦ barrierFun_nonneg)
  refine measure_mono_null
    (show (Metric.closedBall 0 R)ᶜ ⊆ {a | barrierPotential R a ≠ 0} from fun x hx h0 ↦
      (barrierFun_pos_of_lt (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)).ne' h0)
    (ae_iff.1 ((integral_eq_zero_iff_of_nonneg (fun _ ↦ barrierFun_nonneg) h_int_bp).1 h_eq0))

/-- **Proposition 7 (`\label{proposition: Kinet_Well-posedness}`, support preservation):**
any weak solution with `ψ ≤ ψM`, `f₀` supported in `closedBall 0 Rin`, and `‖X t (N t)‖ ≤ XB`
on `[0, T)` remains supported in `closedBall 0 (max Rin XB)` for all `t ∈ [0, T)`. -/
theorem measure_compl_closedBall_eq_zero_of_isKineticConsensusWeakSolution
    (hf : IsKineticConsensusWeakSolution ψ b N X f₀ T f) (hN : HasPopulationGrowth b N)
    (hψ : IsLipschitzCommWeight ψ Lψ) (hψ_bd : ∀ r ≥ (0 : ℝ), ψ r ≤ ψM)
    (hX_meas : Measurable (fun t ↦ X t (N t))) {Rin XB : ℝ} (hRin : 0 ≤ Rin)
    (hf₀ : ((f₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d)))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rin)ᶜ = 0)
    (hX_bd : ∀ t ∈ Ico 0 T, ‖X t (N t)‖ ≤ XB) {t : ℝ} (ht : t ∈ Ico 0 T) :
    ((f t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d)))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (max Rin XB))ᶜ = 0 := by
  have hcov : (Metric.closedBall (0 : Euc d) (max Rin XB))ᶜ =
      ⋃ k : ℕ, (Metric.closedBall (0 : Euc d) (max Rin XB + ((k : ℝ) + 1)⁻¹))ᶜ := by
    ext x
    simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le, mem_iUnion]
    refine ⟨fun hx ↦ ?_, fun ⟨k, hk⟩ ↦ (le_add_of_nonneg_right (by positivity)).trans_lt hk⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hx)
    refine ⟨k, ?_⟩
    rw [one_div] at hk
    linarith
  rw [hcov]
  exact measure_iUnion_null fun k ↦ measure_compl_closedBall_eq_zero_of_lt hf hN hψ hψ_bd hX_meas
    hRin hf₀ hX_bd (lt_add_of_pos_right _ (by positivity)) ht

/-- **Support preservation for arbitrary Lipschitz `ψ` given bounded support on `[0, T)`:**
sharpens any prior support radius `Rs` down to `max Rin XB`. -/
theorem measure_compl_closedBall_eq_zero_of_isKineticConsensusWeakSolution_of_bddSupport
    (hf : IsKineticConsensusWeakSolution ψ b N X f₀ T f) (hN : HasPopulationGrowth b N)
    (hψ : IsLipschitzCommWeight ψ Lψ)
    (hsupp : ∃ Rs : ℝ, ∀ t ∈ Ico 0 T,
      ((f t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d)))
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rs)ᶜ = 0)
    (hX_meas : Measurable (fun t ↦ X t (N t))) {Rin XB : ℝ} (hRin : 0 ≤ Rin)
    (hf₀ : ((f₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d)))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rin)ᶜ = 0)
    (hX_bd : ∀ t ∈ Ico 0 T, ‖X t (N t)‖ ≤ XB) {t : ℝ} (ht : t ∈ Ico 0 T) :
    ((f t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d)))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (max Rin XB))ᶜ = 0 := by
  obtain ⟨Rs, hRs⟩ := hsupp
  let R₀ := max Rs 0
  let B := 2 * R₀ + 1
  have hB0 : 0 ≤ B := by positivity
  have hsupp₀ : ∀ τ ∈ Ico 0 T,
      ((f τ : ProbEuc d) : Measure (Euc d)) (Metric.closedBall 0 R₀)ᶜ = 0 :=
    fun τ hτ ↦ measure_mono_null (compl_subset_compl.2 <| Metric.closedBall_subset_closedBall
      (le_max_left Rs 0)) (hRs τ hτ)
  have htr := isKineticConsensusWeakSolution_truncatedWeight hf hsupp₀ (B := B)
    (by dsimp only [B, R₀]; linarith [le_max_right Rs 0])
  have hψ_tr := isLipschitzCommWeight_truncatedWeight hψ hB0
  have hbd : ∀ r ≥ (0 : ℝ), ψ (min r B) ≤ ψ 0 + Lψ * B := fun r hr ↦ by
    have h1 := (le_abs_self _).trans (hψ.lip (min r B) (le_min hr hB0) 0 le_rfl)
    rw [sub_zero, abs_of_nonneg (le_min hr hB0)] at h1
    nlinarith [min_le_right r B, hψ.lipConst_nonneg]
  exact measure_compl_closedBall_eq_zero_of_isKineticConsensusWeakSolution htr hN hψ_tr hbd
    hX_meas hRin hf₀ hX_bd ht

end SupportPreservation

end Papers.arxiv_2505_19791
