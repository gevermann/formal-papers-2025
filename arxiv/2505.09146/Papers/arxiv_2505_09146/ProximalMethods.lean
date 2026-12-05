module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Antesh Upadhyay, Sang Bin Moon, and Abolfazl Hashemi, "Optimization via First-Order Switching
   Methods: Skew-Symmetric Dynamics and Optimistic Discretization", arXiv:2505.09146 (2025-05-14),
   https://arxiv.org/abs/2505.09146. Original paper copyright (c) 2025 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
public import Papers.arxiv_2505_09146.HardSwitching
public import Papers.arxiv_2505_09146.OptimisticMethods

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Explicit Optimistic Proximal Methods: SSPPM-E and SPPM

Constructive proximal-operator calculus on real Hilbert spaces and non-asymptotic `O(ε⁻²)`
iteration complexity bounds for the explicit Soft Switching Proximal Point Method (SSPPM-E) and
hard Switching Proximal Point Method (SPPM), together with a joint `EuclideanSpace ℝ (Fin 2)`
non-vacuity witness across SSPPM, SSPPM-E, and SPPM.

## Main declarations

* `Papers.arxiv_2505_09146.isMinOn_proximalOp_add_norm_sq_div`,
  `Papers.arxiv_2505_09146.eq_proximalOp_of_isMinOn_add_norm_sq_div`,
  `Papers.arxiv_2505_09146.isMinOn_add_norm_sq_div_existsUnique`,
  `Papers.arxiv_2505_09146.eq_sub_smul_grad_of_isMinOn_add_norm_sq_div`: Hilbert-space proximal
  existence, uniqueness, and first-order optimality characterization.
* `Papers.arxiv_2505_09146.ssppmEObj`, `Papers.arxiv_2505_09146.ssppmEStep`,
  `Papers.arxiv_2505_09146.ssppmEIter`, `Papers.arxiv_2505_09146.isMinOn_ssppmEStep`,
  `Papers.arxiv_2505_09146.ssppmEStep_eq_of_isMinOn`,
  `Papers.arxiv_2505_09146.ssppmEStep_eq_sub_grad`,
  `Papers.arxiv_2505_09146.ssppmE_convex_lipschitz_complexity`,
  `Papers.arxiv_2505_09146.ssppmE_convex_lipschitz_complexity_of_isMinOn`: explicit SSPPM-E
  method and its `O(ε⁻²)` complexity bound.
* `Papers.arxiv_2505_09146.sppmObj`, `Papers.arxiv_2505_09146.sppmStep`,
  `Papers.arxiv_2505_09146.sppmIter`, `Papers.arxiv_2505_09146.isMinOn_sppmStep`,
  `Papers.arxiv_2505_09146.sppmStep_eq_of_isMinOn`,
  `Papers.arxiv_2505_09146.sppmStep_eq_sub_grad`,
  `Papers.arxiv_2505_09146.sppm_convex_lipschitz_complexity`,
  `Papers.arxiv_2505_09146.sppm_convex_lipschitz_complexity_of_isMinOn`: hard-switching SPPM
  method and its `O(ε⁻²)` complexity bound.
* `Papers.arxiv_2505_09146.optimistic_fin2_witness`: concrete `EuclideanSpace ℝ (Fin 2)` witness
  jointly instantiating the trimmed-hinge Lipschitz bound, Banach step contraction, end-to-end
  SSPPM, SSPPM-E, and SPPM.

## Source correspondence

From `main.tex` (arXiv:2505.09146, 2025-05-14),
Section 5.2 and Appendices E–F:

* `\label{eq:SSPPM-E}`, `\label{thm:sgm6}`: `Papers.arxiv_2505_09146.ssppmEObj`,
  `Papers.arxiv_2505_09146.ssppmEStep`, `Papers.arxiv_2505_09146.ssppmEIter`,
  `Papers.arxiv_2505_09146.ssppmE_convex_lipschitz_complexity`,
  `Papers.arxiv_2505_09146.ssppmE_convex_lipschitz_complexity_of_isMinOn`.
* `\label{eq:SPPM}`, `\label{thm:sgm7}`: `Papers.arxiv_2505_09146.sppmObj`,
  `Papers.arxiv_2505_09146.sppmStep`, `Papers.arxiv_2505_09146.sppmIter`,
  `Papers.arxiv_2505_09146.sppm_convex_lipschitz_complexity`,
  `Papers.arxiv_2505_09146.sppm_convex_lipschitz_complexity_of_isMinOn`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Gradient InnerProductSpace NNReal
open Filter Set Topology PaperLib.Optimization.FirstOrder

namespace Papers.arxiv_2505_09146

/-! ### Hilbert-space proximal calculus helpers -/

section ProximalHelpers

private lemma sum_Icc_sub_succ_prox (a : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, (a t - a (t + 1)) = a 1 - a (T + 1) := by
  induction T with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), ih]; ring

private lemma inner_sub_le_norm_sq_sub_div_of_eq_sub_prox {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {wNext wCurr wStar u : H} {eta : ℝ}
    (heta : 0 < eta) (hstep : wNext = wCurr - eta • u) :
    ⟪u, wNext - wStar⟫_ℝ ≤ (‖wCurr - wStar‖ ^ 2 - ‖wNext - wStar‖ ^ 2) / (2 * eta) := by
  have hid : ‖wCurr - wStar‖ ^ 2 =
      ‖wNext - wStar‖ ^ 2 + 2 * eta * ⟪u, wNext - wStar⟫_ℝ + eta ^ 2 * ‖u‖ ^ 2 := by
    have hdiff : wCurr - wStar = (wNext - wStar) + eta • u := by nth_rw 1 [hstep]; abel
    rw [hdiff, norm_add_sq_real, real_inner_smul_right, real_inner_comm (wNext - wStar) u,
      norm_smul, Real.norm_of_nonneg heta.le, mul_pow]; ring
  have hsq_nn : 0 ≤ eta ^ 2 * ‖u‖ ^ 2 := by positivity
  rw [le_div_iff₀ (by positivity)]; linarith

private lemma proximal_coe_regularity {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {h : H → ℝ} (hh_conv : ConvexOn ℝ Set.univ h) (hh_diff : Differentiable ℝ h) (wCurr : H) :
    VariationalAnalysis.IsProperPotential (fun w ↦ (h w : EReal)) ∧
      Convex ℝ {q : H × ℝ | (h q.1 : EReal) ≤ q.2} ∧
      LowerSemicontinuous (fun w : H ↦ (h w : EReal)) := by
  refine ⟨⟨fun _ ↦ EReal.coe_ne_bot _, ⟨wCurr, EReal.coe_ne_top _⟩⟩, ?_,
    (continuous_coe_real_ereal.comp hh_diff.continuous).lowerSemicontinuous⟩
  convert hh_conv.convex_epigraph using 1; ext ⟨z, r⟩; simp [EReal.coe_le_coe_iff]

private lemma mem_moreauYosidaResolvent_coe_iff_isMinOn {H : Type*} [NormedAddCommGroup H]
    {h : H → ℝ} {eta : ℝ} (heta : 0 < eta) (wCurr p : H) :
    let τ : ℝ≥0 := ⟨eta, heta.le⟩
    p ∈ TauCeti.moreauYosidaResolvent (fun w ↦ (h w : EReal)) τ wCurr ↔
      IsMinOn (fun w ↦ h w + ‖w - wCurr‖ ^ 2 / (2 * eta)) Set.univ p := by
  intro τ; have hτ : 0 < τ := NNReal.coe_pos.mp heta
  rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff, isMinOn_univ_iff]
  refine forall_congr' fun z ↦ ?_
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ wCurr p,
    TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ wCurr z,
    dist_comm wCurr p, dist_comm wCurr z, dist_eq_norm, dist_eq_norm]
  change ((h p : EReal) + ((‖p - wCurr‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal)) ≤
      ((h z : EReal) + ((‖z - wCurr‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal)) ↔
    h p + ‖p - wCurr‖ ^ 2 / (2 * eta) ≤ h z + ‖z - wCurr‖ ^ 2 / (2 * eta)
  rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]; rfl

private lemma proximal_sum_telescoping_bound {H : Type*} [NormedAddCommGroup H] {w : ℕ → H}
    {w₁ wStar : H} {G : ℝ} {T : ℕ}
    (hw : w₁ ≠ wStar) (hG : 0 < G) (hT : 0 < T) (hw_one : w 1 = w₁) :
    let D := ‖w₁ - wStar‖
    let eta := D / (G * Real.sqrt (2 * T))
    ∑ t ∈ Finset.Icc 1 T,
        ((‖w t - wStar‖ ^ 2 - ‖w (t + 1) - wStar‖ ^ 2) / (2 * eta) + eta * G ^ 2) ≤
      (Real.sqrt 2 * D * G / Real.sqrt T) * (T : ℝ) := by
  intro D eta
  have hD := norm_pos_iff.mpr (sub_ne_zero.mpr hw); have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsqrtT := Real.sqrt_pos.mpr hT_pos; have hsqrt2 := Real.sqrt_pos.mpr zero_lt_two
  have hsqrt2T := Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * T)
  have heta : 0 < eta := by dsimp only [eta]; positivity
  calc ∑ t ∈ Finset.Icc 1 T, ((‖w t - wStar‖ ^ 2 - ‖w (t + 1) - wStar‖ ^ 2) / (2 * eta) +
          eta * G ^ 2)
      = (‖w 1 - wStar‖ ^ 2 - ‖w (T + 1) - wStar‖ ^ 2) / (2 * eta) +
          (T : ℝ) * (eta * G ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div,
          sum_Icc_sub_succ_prox (fun t ↦ ‖w t - wStar‖ ^ 2) T,
          Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    _ ≤ D ^ 2 / (2 * eta) + (T : ℝ) * (eta * G ^ 2) := by
        rw [hw_one]; gcongr; exact sub_le_self _ (sq_nonneg _)
    _ = (Real.sqrt 2 * D * G / Real.sqrt T) * (T : ℝ) := by
        have hsqrt_mul := Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) T
        have hsq2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
        have hsqT := Real.sq_sqrt hT_pos.le
        dsimp only [eta]
        have hD_ne := hD.ne'; have hG_ne := hG.ne'; have hT_ne := hT_pos.ne'
        have hsqT_ne := hsqrtT.ne'; have hsq2_ne := hsqrt2.ne'; have hsq2T_ne := hsqrt2T.ne'
        rw [hsqrt_mul]; field_simp; rw [hsq2, hsqT]; ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- On any real Hilbert space, `VariationalAnalysis.proximalOp` realizes the global minimizer of
`w ↦ h w + ‖w - wCurr‖ ^ 2 / (2 * eta)` for convex differentiable `h` and `0 < eta`. -/
theorem isMinOn_proximalOp_add_norm_sq_div {h : H → ℝ} {eta : ℝ}
    (hh_conv : ConvexOn ℝ Set.univ h) (hh_diff : Differentiable ℝ h) (heta : 0 < eta)
    (wCurr : H) :
    IsMinOn (fun w ↦ h w + ‖w - wCurr‖ ^ 2 / (2 * eta)) Set.univ
      (VariationalAnalysis.proximalOp (fun w ↦ (h w : EReal)) ⟨eta, heta.le⟩ wCurr) := by
  obtain ⟨hφ, hconv, hlsc⟩ := proximal_coe_regularity hh_conv hh_diff wCurr
  have hτ : (0 : ℝ≥0) < ⟨eta, heta.le⟩ := NNReal.coe_pos.mp heta
  exact (mem_moreauYosidaResolvent_coe_iff_isMinOn heta wCurr _).mp
    (VariationalAnalysis.proximalOp_mem_moreauYosidaResolvent hφ hconv hlsc hτ wCurr)

/-- On any real Hilbert space, any global minimizer of `w ↦ h w + ‖w - wCurr‖ ^ 2 / (2 * eta)`
(with `h` convex and differentiable and `0 < eta`) coincides with `VariationalAnalysis.proximalOp`.
-/
theorem eq_proximalOp_of_isMinOn_add_norm_sq_div {h : H → ℝ} {eta : ℝ}
    (hh_conv : ConvexOn ℝ Set.univ h) (hh_diff : Differentiable ℝ h) (heta : 0 < eta)
    {wCurr wNext : H}
    (hmin : IsMinOn (fun w ↦ h w + ‖w - wCurr‖ ^ 2 / (2 * eta)) Set.univ wNext) :
    wNext = VariationalAnalysis.proximalOp (fun w ↦ (h w : EReal)) ⟨eta, heta.le⟩ wCurr := by
  obtain ⟨hφ, hconv, hlsc⟩ := proximal_coe_regularity hh_conv hh_diff wCurr
  have hτ : (0 : ℝ≥0) < ⟨eta, heta.le⟩ := NNReal.coe_pos.mp heta
  exact (VariationalAnalysis.eq_proximalOp_iff_mem_moreauYosidaResolvent hφ hconv hlsc hτ).mpr
    ((mem_moreauYosidaResolvent_coe_iff_isMinOn heta wCurr wNext).mpr hmin)

/-- Existence and uniqueness of the proximal step minimizer on an arbitrary real Hilbert space for
convex differentiable `h : H → ℝ` and `0 < eta`. -/
theorem isMinOn_add_norm_sq_div_existsUnique {h : H → ℝ} {eta : ℝ}
    (hh_conv : ConvexOn ℝ Set.univ h) (hh_diff : Differentiable ℝ h) (heta : 0 < eta)
    (wCurr : H) :
    ∃! wNext : H, IsMinOn (fun w ↦ h w + ‖w - wCurr‖ ^ 2 / (2 * eta)) Set.univ wNext :=
  ⟨VariationalAnalysis.proximalOp (fun w ↦ (h w : EReal)) ⟨eta, heta.le⟩ wCurr,
    isMinOn_proximalOp_add_norm_sq_div hh_conv hh_diff heta wCurr,
    fun _ hw ↦ eq_proximalOp_of_isMinOn_add_norm_sq_div hh_conv hh_diff heta hw⟩

/-- First-order optimality condition for the proximal subproblem: if `0 < eta`,
`HasFDerivAt h (innerSL ℝ (∇ h wNext)) wNext`, and `wNext` minimizes
`w ↦ h w + ‖w - wCurr‖ ^ 2 / (2 * eta)` on `Set.univ`, then `wNext = wCurr - eta • ∇ h wNext`. -/
theorem eq_sub_smul_grad_of_isMinOn_add_norm_sq_div {h : H → ℝ} {eta : ℝ} {wCurr wNext : H}
    (heta : 0 < eta) (hh_grad : HasFDerivAt h (innerSL ℝ (∇ h wNext)) wNext)
    (hmin : IsMinOn (fun w ↦ h w + ‖w - wCurr‖ ^ 2 / (2 * eta)) Set.univ wNext) :
    wNext = wCurr - eta • ∇ h wNext := by
  have hloc : IsLocalMin (fun w ↦ h w + ‖w - wCurr‖ ^ 2 / (2 * eta)) wNext :=
    Filter.Eventually.of_forall fun w ↦ hmin (Set.mem_univ w)
  have hnorm_sq : HasFDerivAt (fun w : H ↦ ‖w - wCurr‖ ^ 2)
      ((2 : ℕ) • innerSL ℝ (wNext - wCurr)) wNext := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id, id_eq] using
      (hasStrictFDerivAt_norm_sq (wNext - wCurr)).hasFDerivAt.comp wNext
        ((hasFDerivAt_id wNext).sub_const wCurr)
  have hpen : HasFDerivAt (fun w : H ↦ ‖w - wCurr‖ ^ 2 / (2 * eta))
      (innerSL ℝ (eta⁻¹ • (wNext - wCurr))) wNext := by
    have hmul := hnorm_sq.const_mul (2 * eta)⁻¹
    rw [show (fun w : H ↦ (2 * eta)⁻¹ * ‖w - wCurr‖ ^ 2) =
      fun w ↦ ‖w - wCurr‖ ^ 2 / (2 * eta) from funext fun w ↦ (div_eq_inv_mul _ _).symm] at hmul
    refine hmul.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [smul_apply, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply,
      real_inner_smul_left, smul_eq_mul]
    have heta_ne := heta.ne'; field_simp
  have hsum : HasFDerivAt (fun w : H ↦ h w + ‖w - wCurr‖ ^ 2 / (2 * eta))
      (innerSL ℝ (∇ h wNext + eta⁻¹ • (wNext - wCurr))) wNext :=
    (hh_grad.add hpen).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp)
  have hgrad0 : ∇ h wNext + eta⁻¹ • (wNext - wCurr) = 0 :=
    innerSL_inj.mp ((hloc.hasFDerivAt_eq_zero hsum).trans (map_zero (innerSL ℝ)).symm)
  have hsmul := congrArg (fun z : H ↦ eta • z) (eq_neg_of_add_eq_zero_right hgrad0)
  rw [smul_smul, mul_inv_cancel₀ heta.ne', one_smul, smul_neg] at hsmul
  exact (sub_eq_iff_eq_add'.mp hsmul).trans (sub_eq_add_neg wCurr (eta • ∇ h wNext)).symm

private lemma proximal_convex_step_bound {h : H → ℝ} {G eta : ℝ} {wCurr wNext wStar : H}
    (hh_conv : ConvexOn ℝ Set.univ h) (hh_diff : Differentiable ℝ h)
    (hG : 0 < G) (hh_lip : LipschitzWith (Real.toNNReal G) h) (heta : 0 < eta)
    (hmin : IsMinOn (fun z ↦ h z + ‖z - wCurr‖ ^ 2 / (2 * eta)) Set.univ wNext) :
    h wCurr - h wStar ≤ (‖wCurr - wStar‖ ^ 2 - ‖wNext - wStar‖ ^ 2) / (2 * eta) + eta * G ^ 2 := by
  have hh_fd := hasGradientAt_iff_hasFDerivAt_innerSL.mp (hh_diff wNext).hasGradientAt
  have hstep := eq_sub_smul_grad_of_isMinOn_add_norm_sq_div heta hh_fd hmin
  have hdist_step : ‖wCurr - wNext‖ ≤ eta * G := by
    rw [show wCurr - wNext = eta • ∇ h wNext by nth_rw 1 [hstep]; abel, norm_smul,
      Real.norm_of_nonneg heta.le]
    exact mul_le_mul_of_nonneg_left
      ((lipschitzWith_iff_norm_gradient_le hh_diff hG.le).mp hh_lip wNext) heta.le
  have hlip_val : |h wCurr - h wNext| ≤ G * ‖wCurr - wNext‖ := by
    simpa [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal G hG.le] using hh_lip.dist_le_mul _ _
  have hI : h wCurr - h wNext ≤ eta * G ^ 2 :=
    (le_abs_self _).trans (hlip_val.trans ((mul_le_mul_of_nonneg_left hdist_step hG.le).trans_eq
      (by ring)))
  have htan : h wNext - h wStar ≤ ⟪∇ h wNext, wNext - wStar⟫_ℝ := by
    have ht2 := hh_conv.add_inner_le_of_hasFDerivAt hh_fd wStar
    rw [show wStar - wNext = -(wNext - wStar) by abel, inner_neg_right] at ht2; linarith
  linarith [htan.trans (inner_sub_le_norm_sq_sub_div_of_eq_sub_prox heta hstep)]

end ProximalHelpers

/-! ### Explicit Soft Switching Proximal Point Method (SSPPM-E) -/

section SSPPME

/-- Surrogate objective `h_t(w) = σ_β(g(wCurr) - eps) * g w + (1 - σ_β(g(wCurr) - eps)) * f w`
for the explicit Soft Switching Proximal Point Method (SSPPM-E). -/
noncomputable def ssppmEObj {H : Type*} (β eps : ℝ) (f g : H → ℝ) (wCurr w : H) : ℝ :=
  trimmedHinge β (g wCurr - eps) * g w + (1 - trimmedHinge β (g wCurr - eps)) * f w

/-- Function-level definitional equation for `Papers.arxiv_2505_09146.ssppmEObj`. -/
theorem ssppmEObj_def {H : Type*} (β eps : ℝ) (f g : H → ℝ) (wCurr : H) :
    ssppmEObj β eps f g wCurr = fun w ↦
      trimmedHinge β (g wCurr - eps) * g w + (1 - trimmedHinge β (g wCurr - eps)) * f w := rfl

/-- Pointwise evaluation of `Papers.arxiv_2505_09146.ssppmEObj`. -/
@[simp, grind =]
theorem ssppmEObj_apply {H : Type*} (β eps : ℝ) (f g : H → ℝ) (wCurr w : H) :
    ssppmEObj β eps f g wCurr w =
      trimmedHinge β (g wCurr - eps) * g w + (1 - trimmedHinge β (g wCurr - eps)) * f w := rfl

/-- Single proximal step of SSPPM-E via `VariationalAnalysis.proximalOp` for `0 < eta` (and
identity fallback otherwise to guard against totalized division by zero). -/
noncomputable def ssppmEStep {H : Type*} [PseudoEMetricSpace H] (β eps eta : ℝ)
    (f g : H → ℝ) (wCurr : H) : H := by
  classical
  exact if h : 0 < eta then
    VariationalAnalysis.proximalOp (fun w ↦ (ssppmEObj β eps f g wCurr w : EReal)) ⟨eta, h.le⟩
      wCurr
  else wCurr

/-- Definitional equation for `Papers.arxiv_2505_09146.ssppmEStep`. -/
theorem ssppmEStep_def {H : Type*} [PseudoEMetricSpace H] (β eps eta : ℝ) (f g : H → ℝ)
    (wCurr : H) :
    ssppmEStep β eps eta f g wCurr = (by
      classical
      exact if h : 0 < eta then
        VariationalAnalysis.proximalOp (fun w ↦ (ssppmEObj β eps f g wCurr w : EReal))
          ⟨eta, h.le⟩ wCurr
      else wCurr) := rfl

/-- `1`-based iterate sequence of SSPPM-E starting from `w₁`. -/
noncomputable def ssppmEIter {H : Type*} [PseudoEMetricSpace H] (β eps eta : ℝ)
    (f g : H → ℝ) (w₁ : H) : ℕ → H :=
  iterFromOne (fun _ w ↦ ssppmEStep β eps eta f g w) w₁

/-- Definitional equation for `Papers.arxiv_2505_09146.ssppmEIter`. -/
theorem ssppmEIter_def {H : Type*} [PseudoEMetricSpace H] (β eps eta : ℝ) (f g : H → ℝ)
    (w₁ : H) :
    ssppmEIter β eps eta f g w₁ = iterFromOne (fun _ w ↦ ssppmEStep β eps eta f g w) w₁ := rfl

/-- Initial iterate `Papers.arxiv_2505_09146.ssppmEIter β eps eta f g w₁ 1 = w₁`. -/
@[simp, grind =]
theorem ssppmEIter_one {H : Type*} [PseudoEMetricSpace H] (β eps eta : ℝ) (f g : H → ℝ)
    (w₁ : H) : ssppmEIter β eps eta f g w₁ 1 = w₁ := by rw [ssppmEIter_def, iterFromOne_one]

/-- One-step recurrence of `Papers.arxiv_2505_09146.ssppmEIter` for every `1 ≤ t`. -/
theorem ssppmEIter_succ {H : Type*} [PseudoEMetricSpace H] (β eps eta : ℝ) (f g : H → ℝ)
    (w₁ : H) {t : ℕ} (ht : 1 ≤ t) :
    ssppmEIter β eps eta f g w₁ (t + 1) =
      ssppmEStep β eps eta f g (ssppmEIter β eps eta f g w₁ t) := by
  rw [ssppmEIter_def, iterFromOne_succ _ _ ht]

section SSPPMEAnalysis

private lemma convexOn_ssppmEObj {H : Type*} [AddCommGroup H] [Module ℝ H] {β eps : ℝ}
    {f g : H → ℝ} (hf_conv : ConvexOn ℝ Set.univ f) (hg_conv : ConvexOn ℝ Set.univ g)
    (wCurr : H) : ConvexOn ℝ Set.univ (ssppmEObj β eps f g wCurr) :=
  ssppmEObj_def β eps f g wCurr ▸
    (hg_conv.smul (trimmedHinge_nonneg β _)).add (hf_conv.smul (one_sub_trimmedHinge_nonneg β _))

private lemma lipschitzWith_ssppmEObj {H : Type*} [PseudoMetricSpace H] {β eps G : ℝ}
    {f g : H → ℝ} (hG : 0 ≤ G)
    (hf_lip : LipschitzWith (Real.toNNReal G) f) (hg_lip : LipschitzWith (Real.toNNReal G) g)
    (wCurr : H) : LipschitzWith (Real.toNNReal G) (ssppmEObj β eps f g wCurr) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, Real.coe_toNNReal G hG, ssppmEObj_apply, ssppmEObj_apply]
  have hσ0 := trimmedHinge_nonneg β (g wCurr - eps)
  have h1σ := one_sub_trimmedHinge_nonneg β (g wCurr - eps)
  have hfg : |f x - f y| ≤ G * dist x y := by
    simpa [Real.dist_eq, Real.coe_toNNReal G hG] using hf_lip.dist_le_mul x y
  have hgg : |g x - g y| ≤ G * dist x y := by
    simpa [Real.dist_eq, Real.coe_toNNReal G hG] using hg_lip.dist_le_mul x y
  calc |trimmedHinge β (g wCurr - eps) * g x + (1 - trimmedHinge β (g wCurr - eps)) * f x -
          (trimmedHinge β (g wCurr - eps) * g y + (1 - trimmedHinge β (g wCurr - eps)) * f y)|
      = |trimmedHinge β (g wCurr - eps) * (g x - g y) +
          (1 - trimmedHinge β (g wCurr - eps)) * (f x - f y)| := by ring_nf
    _ ≤ trimmedHinge β (g wCurr - eps) * (G * dist x y) +
          (1 - trimmedHinge β (g wCurr - eps)) * (G * dist x y) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hσ0, abs_of_nonneg h1σ]; gcongr
    _ = G * dist x y := by ring

private lemma differentiable_ssppmEObj {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {β eps : ℝ} {f g : H → ℝ} (hf_diff : Differentiable ℝ f) (hg_diff : Differentiable ℝ g)
    (wCurr : H) : Differentiable ℝ (ssppmEObj β eps f g wCurr) := fun w ↦
  ((hg_diff w).const_mul (trimmedHinge β (g wCurr - eps))).add
    ((hf_diff w).const_mul (1 - trimmedHinge β (g wCurr - eps)))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Minimality property of `Papers.arxiv_2505_09146.ssppmEStep` on any real Hilbert space
for `0 < eta`. -/
theorem isMinOn_ssppmEStep {β eps eta : ℝ} {f g : H → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hg_conv : ConvexOn ℝ Set.univ g)
    (hf_diff : Differentiable ℝ f) (hg_diff : Differentiable ℝ g)
    (heta : 0 < eta) (wCurr : H) :
    IsMinOn (fun w ↦ ssppmEObj β eps f g wCurr w + ‖w - wCurr‖ ^ 2 / (2 * eta)) Set.univ
      (ssppmEStep β eps eta f g wCurr) := by
  rw [ssppmEStep_def]; classical simp only [heta, ↓reduceDIte]
  exact isMinOn_proximalOp_add_norm_sq_div
    (convexOn_ssppmEObj hf_conv hg_conv wCurr)
    (differentiable_ssppmEObj hf_diff hg_diff wCurr) heta wCurr

/-- Uniqueness identification for `Papers.arxiv_2505_09146.ssppmEStep` from any proximal
minimizer `wNext`. -/
theorem ssppmEStep_eq_of_isMinOn {β eps eta : ℝ} {f g : H → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hg_conv : ConvexOn ℝ Set.univ g)
    (hf_diff : Differentiable ℝ f) (hg_diff : Differentiable ℝ g)
    (heta : 0 < eta) {wCurr wNext : H}
    (hmin : IsMinOn (fun w ↦ ssppmEObj β eps f g wCurr w + ‖w - wCurr‖ ^ 2 / (2 * eta))
      Set.univ wNext) :
    ssppmEStep β eps eta f g wCurr = wNext := by
  rw [ssppmEStep_def]; classical simp only [heta, ↓reduceDIte]
  exact (eq_proximalOp_of_isMinOn_add_norm_sq_div
    (convexOn_ssppmEObj hf_conv hg_conv wCurr)
    (differentiable_ssppmEObj hf_diff hg_diff wCurr) heta hmin).symm

/-- First-order gradient step identity for `Papers.arxiv_2505_09146.ssppmEStep`:
`wNext = wCurr - eta • ∇ (ssppmEObj β eps f g wCurr) wNext`. -/
theorem ssppmEStep_eq_sub_grad {β eps eta : ℝ} {f g : H → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hg_conv : ConvexOn ℝ Set.univ g)
    (hf_diff : Differentiable ℝ f) (hg_diff : Differentiable ℝ g)
    (heta : 0 < eta) (wCurr : H) :
    ssppmEStep β eps eta f g wCurr =
      wCurr - eta • ∇ (ssppmEObj β eps f g wCurr) (ssppmEStep β eps eta f g wCurr) :=
  eq_sub_smul_grad_of_isMinOn_add_norm_sq_div heta
    (hasGradientAt_iff_hasFDerivAt_innerSL.mp
      ((differentiable_ssppmEObj (β := β) (eps := eps) hf_diff hg_diff wCurr) _).hasGradientAt)
    (isMinOn_ssppmEStep (β := β) (eps := eps) hf_conv hg_conv hf_diff hg_diff heta wCurr)

/-- Iteration complexity of SSPPM-E (`isMinOn` trajectory form) for convex differentiable
`G`-Lipschitz objective and constraint functions on an arbitrary real Hilbert space. -/
theorem ssppmE_convex_lipschitz_complexity_of_isMinOn {f g : H → ℝ} {wStar w₁ : H} {G : ℝ} {T : ℕ}
    {w : ℕ → H}
    (hf_conv : ConvexOn ℝ Set.univ f) (hg_conv : ConvexOn ℝ Set.univ g)
    (hf_diff : Differentiable ℝ f) (hg_diff : Differentiable ℝ g)
    (hG : 0 < G) (hf_lip : LipschitzWith (Real.toNNReal G) f)
    (hg_lip : LipschitzWith (Real.toNNReal G) g)
    (hopt : IsConstrainedOpt f g wStar) (hT : 0 < T) (hw : w₁ ≠ wStar)
    (hw_one : w 1 = w₁)
    (hw_min : ∀ t : ℕ, 1 ≤ t →
      let D := ‖w₁ - wStar‖
      let eps := 2 * Real.sqrt 2 * D * G / Real.sqrt T
      let eta := D / (G * Real.sqrt (2 * T))
      let β := 2 / eps
      IsMinOn (fun z ↦ ssppmEObj β eps f g (w t) z + ‖z - w t‖ ^ 2 / (2 * eta)) Set.univ
        (w (t + 1))) :
    let D := ‖w₁ - wStar‖
    let eps := 2 * Real.sqrt 2 * D * G / Real.sqrt T
    let β := 2 / eps
    let A := ssgmActiveSet g eps w T
    let wBar := ssgmAvg β eps g w A
    A.Nonempty ∧
      0 < ∑ t ∈ A, (1 - trimmedHinge β (g (w t) - eps)) ∧
      IsEpsSolution f g wStar eps wBar := by
  intro D eps β A wBar
  let eta : ℝ := D / (G * Real.sqrt (2 * T))
  have hD : 0 < D := norm_pos_iff.mpr (sub_ne_zero.mpr hw)
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsqrt2T : 0 < Real.sqrt (2 * T) := Real.sqrt_pos.mpr (by positivity)
  have heps : 0 < eps := by dsimp only [eps]; positivity
  have heta : 0 < eta := by dsimp only [eta]; positivity
  have hterm : ∀ t ∈ Finset.Icc 1 T,
      trimmedHinge β (g (w t) - eps) * (g (w t) - g wStar) +
          (1 - trimmedHinge β (g (w t) - eps)) * (f (w t) - f wStar) ≤
        (‖w t - wStar‖ ^ 2 - ‖w (t + 1) - wStar‖ ^ 2) / (2 * eta) + eta * G ^ 2 := by
    intro t ht
    have hstep := proximal_convex_step_bound
      (convexOn_ssppmEObj hf_conv hg_conv (w t) (β := β) (eps := eps))
      (differentiable_ssppmEObj hf_diff hg_diff (w t)) hG
      (lipschitzWith_ssppmEObj hG.le hf_lip hg_lip (w t)) heta
      (hw_min t (Finset.mem_Icc.mp ht).1) (wStar := wStar)
    rw [ssppmEObj_apply, ssppmEObj_apply] at hstep
    have hrew : trimmedHinge β (g (w t) - eps) * (g (w t) - g wStar) +
          (1 - trimmedHinge β (g (w t) - eps)) * (f (w t) - f wStar) =
        (trimmedHinge β (g (w t) - eps) * g (w t) +
            (1 - trimmedHinge β (g (w t) - eps)) * f (w t)) -
          (trimmedHinge β (g (w t) - eps) * g wStar +
            (1 - trimmedHinge β (g (w t) - eps)) * f wStar) := by ring
    linarith
  have hsum_le : ∑ t ∈ Finset.Icc 1 T,
      (trimmedHinge β (g (w t) - eps) * (g (w t) - g wStar) +
        (1 - trimmedHinge β (g (w t) - eps)) * (f (w t) - f wStar)) ≤ (eps / 2) * T := by
    refine ((Finset.sum_le_sum hterm).trans
      (proximal_sum_telescoping_bound hw hG hT hw_one)).trans_eq ?_
    dsimp only [eps]; ring
  exact weighted_isEpsSolution_of_sum_le hf_conv hg_conv hopt.feasible hT heps rfl hsum_le

/-- Iteration complexity of SSPPM-E (`ssppmEIter` form) for convex differentiable `G`-Lipschitz
objective and constraint functions on an arbitrary real Hilbert space. -/
theorem ssppmE_convex_lipschitz_complexity {f g : H → ℝ} {wStar w₁ : H} {G : ℝ} {T : ℕ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hg_conv : ConvexOn ℝ Set.univ g)
    (hf_diff : Differentiable ℝ f) (hg_diff : Differentiable ℝ g)
    (hG : 0 < G) (hf_lip : LipschitzWith (Real.toNNReal G) f)
    (hg_lip : LipschitzWith (Real.toNNReal G) g)
    (hopt : IsConstrainedOpt f g wStar) (hT : 0 < T) (hw : w₁ ≠ wStar) :
    let D := ‖w₁ - wStar‖
    let eps := 2 * Real.sqrt 2 * D * G / Real.sqrt T
    let eta := D / (G * Real.sqrt (2 * T))
    let β := 2 / eps
    let w := ssppmEIter β eps eta f g w₁
    let A := ssgmActiveSet g eps w T
    let wBar := ssgmAvg β eps g w A
    A.Nonempty ∧
      0 < ∑ t ∈ A, (1 - trimmedHinge β (g (w t) - eps)) ∧
      IsEpsSolution f g wStar eps wBar := by
  intro D eps eta β w A wBar
  have hD := norm_pos_iff.mpr (sub_ne_zero.mpr hw); have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsqrt2T : 0 < Real.sqrt (2 * T) := Real.sqrt_pos.mpr (by positivity)
  have heta : 0 < eta := by dsimp only [eta]; positivity
  refine ssppmE_convex_lipschitz_complexity_of_isMinOn hf_conv hg_conv hf_diff hg_diff
    hG hf_lip hg_lip hopt hT hw (ssppmEIter_one β eps eta f g w₁) fun t ht ↦ ?_
  dsimp only [w]; rw [ssppmEIter_succ β eps eta f g w₁ ht]
  exact isMinOn_ssppmEStep hf_conv hg_conv hf_diff hg_diff heta _

end SSPPMEAnalysis

end SSPPME

/-! ### Hard Switching Proximal Point Method (SPPM) -/

section SPPM

/-- Surrogate objective `h_t(w)` for the hard Switching Proximal Point Method (SPPM): selects
`f w` when `g wCurr ≤ eps` and `g w` when `eps < g wCurr`. -/
noncomputable def sppmObj {H : Type*} (eps : ℝ) (f g : H → ℝ) (wCurr w : H) : ℝ :=
  if g wCurr ≤ eps then f w else g w

/-- Function-level definitional equation for `Papers.arxiv_2505_09146.sppmObj`. -/
theorem sppmObj_def {H : Type*} (eps : ℝ) (f g : H → ℝ) (wCurr : H) :
    sppmObj eps f g wCurr = fun w ↦ if g wCurr ≤ eps then f w else g w := rfl

/-- Evaluation of `Papers.arxiv_2505_09146.sppmObj` in the feasible-tolerance regime
`g wCurr ≤ eps`. -/
@[simp, grind =]
theorem sppmObj_of_le {H : Type*} {eps : ℝ} {f g : H → ℝ} {wCurr : H}
    (h : g wCurr ≤ eps) (w : H) : sppmObj eps f g wCurr w = f w := ite_eq_left h

/-- Evaluation of `Papers.arxiv_2505_09146.sppmObj` in the violated-constraint regime
`eps < g wCurr`. -/
@[simp, grind =]
theorem sppmObj_of_gt {H : Type*} {eps : ℝ} {f g : H → ℝ} {wCurr : H}
    (h : eps < g wCurr) (w : H) : sppmObj eps f g wCurr w = g w := ite_eq_right (not_le.mpr h)

/-- Single proximal step of SPPM via `VariationalAnalysis.proximalOp` for `0 < eta` (and
identity fallback otherwise to guard against totalized division by zero). -/
noncomputable def sppmStep {H : Type*} [PseudoEMetricSpace H] (eps eta : ℝ)
    (f g : H → ℝ) (wCurr : H) : H := by
  classical
  exact if h : 0 < eta then
    VariationalAnalysis.proximalOp (fun w ↦ (sppmObj eps f g wCurr w : EReal)) ⟨eta, h.le⟩ wCurr
  else wCurr

/-- Definitional equation for `Papers.arxiv_2505_09146.sppmStep`. -/
theorem sppmStep_def {H : Type*} [PseudoEMetricSpace H] (eps eta : ℝ) (f g : H → ℝ)
    (wCurr : H) :
    sppmStep eps eta f g wCurr = (by
      classical
      exact if h : 0 < eta then
        VariationalAnalysis.proximalOp (fun w ↦ (sppmObj eps f g wCurr w : EReal)) ⟨eta, h.le⟩
          wCurr
      else wCurr) := rfl

/-- `1`-based iterate sequence of SPPM starting from `w₁`. -/
noncomputable def sppmIter {H : Type*} [PseudoEMetricSpace H] (eps eta : ℝ)
    (f g : H → ℝ) (w₁ : H) : ℕ → H :=
  iterFromOne (fun _ w ↦ sppmStep eps eta f g w) w₁

/-- Definitional equation for `Papers.arxiv_2505_09146.sppmIter`. -/
theorem sppmIter_def {H : Type*} [PseudoEMetricSpace H] (eps eta : ℝ) (f g : H → ℝ) (w₁ : H) :
    sppmIter eps eta f g w₁ = iterFromOne (fun _ w ↦ sppmStep eps eta f g w) w₁ := rfl

/-- Initial iterate `Papers.arxiv_2505_09146.sppmIter eps eta f g w₁ 1 = w₁`. -/
@[simp, grind =]
theorem sppmIter_one {H : Type*} [PseudoEMetricSpace H] (eps eta : ℝ) (f g : H → ℝ) (w₁ : H) :
    sppmIter eps eta f g w₁ 1 = w₁ := by rw [sppmIter_def, iterFromOne_one]

/-- One-step recurrence of `Papers.arxiv_2505_09146.sppmIter` for every `1 ≤ t`. -/
theorem sppmIter_succ {H : Type*} [PseudoEMetricSpace H] (eps eta : ℝ) (f g : H → ℝ)
    (w₁ : H) {t : ℕ} (ht : 1 ≤ t) :
    sppmIter eps eta f g w₁ (t + 1) = sppmStep eps eta f g (sppmIter eps eta f g w₁ t) := by
  rw [sppmIter_def, iterFromOne_succ _ _ ht]

section SPPMAnalysis

private lemma sppmObj_eq_f_or_g {H : Type*} {eps : ℝ} {f g : H → ℝ} (wCurr : H) :
    sppmObj eps f g wCurr = f ∨ sppmObj eps f g wCurr = g :=
  (le_or_gt (g wCurr) eps).imp (fun h ↦ funext fun w ↦ sppmObj_of_le h w)
    (fun h ↦ funext fun w ↦ sppmObj_of_gt h w)

private lemma convexOn_sppmObj {H : Type*} [AddCommGroup H] [Module ℝ H] {eps : ℝ} {f g : H → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hg_conv : ConvexOn ℝ Set.univ g) (wCurr : H) :
    ConvexOn ℝ Set.univ (sppmObj eps f g wCurr) := by
  rcases sppmObj_eq_f_or_g (eps := eps) (f := f) (g := g) wCurr with h | h <;> rw [h] <;> assumption

private lemma differentiable_sppmObj {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {eps : ℝ} {f g : H → ℝ} (hf_diff : Differentiable ℝ f) (hg_diff : Differentiable ℝ g)
    (wCurr : H) : Differentiable ℝ (sppmObj eps f g wCurr) := by
  rcases sppmObj_eq_f_or_g (eps := eps) (f := f) (g := g) wCurr with h | h <;> rw [h] <;> assumption

private lemma lipschitzWith_sppmObj {H : Type*} [PseudoMetricSpace H] {eps G : ℝ} {f g : H → ℝ}
    (hf_lip : LipschitzWith (Real.toNNReal G) f) (hg_lip : LipschitzWith (Real.toNNReal G) g)
    (wCurr : H) : LipschitzWith (Real.toNNReal G) (sppmObj eps f g wCurr) := by
  rcases sppmObj_eq_f_or_g (eps := eps) (f := f) (g := g) wCurr with h | h <;> rw [h] <;> assumption

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Minimality property of `Papers.arxiv_2505_09146.sppmStep` on any real Hilbert space for
`0 < eta`. -/
theorem isMinOn_sppmStep {eps eta : ℝ} {f g : H → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hg_conv : ConvexOn ℝ Set.univ g)
    (hf_diff : Differentiable ℝ f) (hg_diff : Differentiable ℝ g)
    (heta : 0 < eta) (wCurr : H) :
    IsMinOn (fun w ↦ sppmObj eps f g wCurr w + ‖w - wCurr‖ ^ 2 / (2 * eta)) Set.univ
      (sppmStep eps eta f g wCurr) := by
  rw [sppmStep_def]; classical simp only [heta, ↓reduceDIte]
  exact isMinOn_proximalOp_add_norm_sq_div
    (convexOn_sppmObj hf_conv hg_conv wCurr) (differentiable_sppmObj hf_diff hg_diff wCurr) heta _

/-- Uniqueness identification for `Papers.arxiv_2505_09146.sppmStep` from any proximal
minimizer `wNext`. -/
theorem sppmStep_eq_of_isMinOn {eps eta : ℝ} {f g : H → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hg_conv : ConvexOn ℝ Set.univ g)
    (hf_diff : Differentiable ℝ f) (hg_diff : Differentiable ℝ g)
    (heta : 0 < eta) {wCurr wNext : H}
    (hmin : IsMinOn (fun w ↦ sppmObj eps f g wCurr w + ‖w - wCurr‖ ^ 2 / (2 * eta))
      Set.univ wNext) :
    sppmStep eps eta f g wCurr = wNext := by
  rw [sppmStep_def]; classical simp only [heta, ↓reduceDIte]
  exact (eq_proximalOp_of_isMinOn_add_norm_sq_div
    (convexOn_sppmObj hf_conv hg_conv wCurr)
    (differentiable_sppmObj hf_diff hg_diff wCurr) heta hmin).symm

/-- First-order gradient step identity for `Papers.arxiv_2505_09146.sppmStep`:
`wNext = wCurr - eta • ∇ (sppmObj eps f g wCurr) wNext`. -/
theorem sppmStep_eq_sub_grad {eps eta : ℝ} {f g : H → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hg_conv : ConvexOn ℝ Set.univ g)
    (hf_diff : Differentiable ℝ f) (hg_diff : Differentiable ℝ g)
    (heta : 0 < eta) (wCurr : H) :
    sppmStep eps eta f g wCurr =
      wCurr - eta • ∇ (sppmObj eps f g wCurr) (sppmStep eps eta f g wCurr) :=
  eq_sub_smul_grad_of_isMinOn_add_norm_sq_div heta
    (hasGradientAt_iff_hasFDerivAt_innerSL.mp
      ((differentiable_sppmObj (eps := eps) hf_diff hg_diff wCurr) _).hasGradientAt)
    (isMinOn_sppmStep (eps := eps) hf_conv hg_conv hf_diff hg_diff heta wCurr)

/-- Iteration complexity of SPPM (`isMinOn` trajectory form) for convex differentiable
`G`-Lipschitz objective and constraint functions on an arbitrary real Hilbert space (with
`w₁ ≠ wStar` guarding the `2 * eta` denominator in the proximal objective). -/
theorem sppm_convex_lipschitz_complexity_of_isMinOn {f g : H → ℝ} {wStar w₁ : H} {G : ℝ} {T : ℕ}
    {w : ℕ → H}
    (hf_conv : ConvexOn ℝ Set.univ f) (hg_conv : ConvexOn ℝ Set.univ g)
    (hf_diff : Differentiable ℝ f) (hg_diff : Differentiable ℝ g)
    (hG : 0 < G) (hf_lip : LipschitzWith (Real.toNNReal G) f)
    (hg_lip : LipschitzWith (Real.toNNReal G) g)
    (hopt : IsConstrainedOpt f g wStar) (hT : 0 < T) (hw : w₁ ≠ wStar)
    (hw_one : w 1 = w₁)
    (hw_min : ∀ t : ℕ, 1 ≤ t →
      let D := ‖w₁ - wStar‖
      let eps := Real.sqrt 2 * D * G / Real.sqrt T
      let eta := D / (G * Real.sqrt (2 * T))
      IsMinOn (fun z ↦ sppmObj eps f g (w t) z + ‖z - w t‖ ^ 2 / (2 * eta)) Set.univ
        (w (t + 1))) :
    let D := ‖w₁ - wStar‖
    let eps := Real.sqrt 2 * D * G / Real.sqrt T
    let A := sgmActiveSet g eps w T
    let wBar := uniformAvg A w
    A.Nonempty ∧ IsEpsSolution f g wStar eps wBar := by
  intro D eps A wBar
  let eta : ℝ := D / (G * Real.sqrt (2 * T))
  have hD := norm_pos_iff.mpr (sub_ne_zero.mpr hw); have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsqrt2T : 0 < Real.sqrt (2 * T) := Real.sqrt_pos.mpr (by positivity)
  have heta : 0 < eta := by dsimp only [eta]; positivity
  have hterm : ∀ t ∈ Finset.Icc 1 T,
      (if g (w t) ≤ eps then f (w t) - f wStar else g (w t) - g wStar) ≤
        (‖w t - wStar‖ ^ 2 - ‖w (t + 1) - wStar‖ ^ 2) / (2 * eta) + eta * G ^ 2 := fun t ht ↦ by
    have hstep := proximal_convex_step_bound
      (convexOn_sppmObj hf_conv hg_conv (w t) (eps := eps))
      (differentiable_sppmObj hf_diff hg_diff (w t)) hG
      (lipschitzWith_sppmObj hf_lip hg_lip (w t)) heta
      (hw_min t (Finset.mem_Icc.mp ht).1) (wStar := wStar)
    by_cases hle : g (w t) ≤ eps
    · simpa only [ite_eq_left hle, sppmObj_of_le hle] using hstep
    · simpa only [ite_eq_right hle, sppmObj_of_gt (lt_of_not_ge hle)] using hstep
  exact sgm_isEpsSolution_of_sum_le hf_conv hg_conv hopt.feasible hT
    ((Finset.sum_le_sum hterm).trans (proximal_sum_telescoping_bound hw hG hT hw_one))

/-- Iteration complexity of SPPM (`sppmIter` form) for convex differentiable `G`-Lipschitz
objective and constraint functions on an arbitrary real Hilbert space. -/
theorem sppm_convex_lipschitz_complexity {f g : H → ℝ} {wStar : H} {G : ℝ} {T : ℕ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hg_conv : ConvexOn ℝ Set.univ g)
    (hf_diff : Differentiable ℝ f) (hg_diff : Differentiable ℝ g)
    (hG : 0 < G) (hf_lip : LipschitzWith (Real.toNNReal G) f)
    (hg_lip : LipschitzWith (Real.toNNReal G) g)
    (hopt : IsConstrainedOpt f g wStar) (hT : 0 < T) (w₁ : H) :
    let D := ‖w₁ - wStar‖
    let eps := Real.sqrt 2 * D * G / Real.sqrt T
    let eta := D / (G * Real.sqrt (2 * T))
    let w := sppmIter eps eta f g w₁
    let A := sgmActiveSet g eps w T
    let wBar := uniformAvg A w
    A.Nonempty ∧ IsEpsSolution f g wStar eps wBar := by
  intro D eps eta w A wBar
  rcases (norm_nonneg (w₁ - wStar)).eq_or_lt with hD0 | hDpos
  · have hw₁ : w₁ = wStar := sub_eq_zero.mp (norm_eq_zero.mp hD0.symm)
    have heps0 : eps = 0 := by simp [eps, D, ← hD0]
    have heta0 : eta = 0 := by simp [eta, D, ← hD0]
    have hw_const : ∀ t : ℕ, 1 ≤ t → w t = wStar := fun t ht ↦ by
      induction t with
      | zero => exact absurd ht (by norm_num)
      | succ n ih => cases n with
        | zero => simpa only [w, hw₁] using sppmIter_one eps eta f g wStar
        | succ m =>
          have hsucc : w (m + 1 + 1) = sppmStep eps eta f g (w (m + 1)) := by
            dsimp only [w]; exact sppmIter_succ eps eta f g w₁ (Nat.succ_pos m)
          rw [hsucc, ih (Nat.succ_pos m), heta0, sppmStep_def]
          classical
          simp only [lt_irrefl (0 : ℝ), ↓reduceDIte]
    refine sgm_isEpsSolution_of_sum_le hf_conv hg_conv hopt.feasible hT ?_
    have hterm0 : ∀ t ∈ Finset.Icc 1 T,
        (if g (w t) ≤ eps then f (w t) - f wStar else g (w t) - g wStar) = 0 := fun t ht ↦ by
      rw [hw_const t (Finset.mem_Icc.mp ht).1, heps0, ite_eq_left hopt.feasible, sub_self]
    rw [Finset.sum_eq_zero hterm0, heps0, zero_mul]
  · have hw_ne : w₁ ≠ wStar := sub_ne_zero.mp (norm_ne_zero_iff.mp hDpos.ne')
    have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    have hsqrt2T : 0 < Real.sqrt (2 * T) := Real.sqrt_pos.mpr (by positivity)
    have heta : 0 < eta := by dsimp only [eta]; positivity
    refine sppm_convex_lipschitz_complexity_of_isMinOn hf_conv hg_conv hf_diff hg_diff
      hG hf_lip hg_lip hopt hT hw_ne (sppmIter_one eps eta f g w₁) fun t ht ↦ ?_
    dsimp only [w]; rw [sppmIter_succ eps eta f g w₁ ht]
    exact isMinOn_sppmStep hf_conv hg_conv hf_diff hg_diff heta _

end SPPMAnalysis

end SPPM

/-! ### Concrete `EuclideanSpace ℝ (Fin 2)` non-vacuity witness -/

section Witness

private lemma pseudoHuber_fin2_props :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ Real.sqrt (1 + ‖w‖ ^ 2)
    ConvexOn ℝ Set.univ f ∧ Differentiable ℝ f ∧
      LipschitzWith (Real.toNNReal 1) f ∧ TauCeti.HasLipschitzGrad 1 f (∇ f) := by
  intro f
  have hfd : ∀ w : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt f (innerSL ℝ ((Real.sqrt (1 + ‖w‖ ^ 2))⁻¹ • w)) w := fun w ↦ by
    have hpos : (0 : ℝ) < 1 + ‖w‖ ^ 2 := by positivity
    have hq : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ 1 + ‖x‖ ^ 2)
        ((2 : ℕ) • innerSL ℝ w) w := ((hasStrictFDerivAt_norm_sq w).hasFDerivAt).const_add 1
    refine ((Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt w hq).congr_fderiv ?_
    ext v; simp only [smul_apply, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply,
      real_inner_smul_left, smul_eq_mul]
    have hne : Real.sqrt (1 + ‖w‖ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'; field_simp [hne]
  have hgrad : ∀ w, ∇ f w = (Real.sqrt (1 + ‖w‖ ^ 2))⁻¹ • w := fun w ↦
    (hasGradientAt_iff_hasFDerivAt_innerSL.mpr (hfd w)).gradient
  have hdiff : Differentiable ℝ f := fun w ↦ (hfd w).differentiableAt
  have hcs_gen : ∀ x y : EuclideanSpace ℝ (Fin 2),
      1 + ⟪x, y⟫_ℝ ≤ Real.sqrt (1 + ‖x‖ ^ 2) * Real.sqrt (1 + ‖y‖ ^ 2) := fun x y ↦ by
    have h1 : 1 + ⟪x, y⟫_ℝ ≤ 1 + ‖x‖ * ‖y‖ := by linarith [real_inner_le_norm x y]
    have h2 : 1 + ‖x‖ * ‖y‖ ≤ Real.sqrt (1 + ‖x‖ ^ 2) * Real.sqrt (1 + ‖y‖ ^ 2) :=
      (sq_le_sq₀ (by positivity) (by positivity)).mp <| by
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
    exact h1.trans h2
  have hconv : ConvexOn ℝ Set.univ f := by
    rw [convexOn_iff_tangent_le_of_hasGradientAt convex_univ
      (fun w _ ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mpr (hfd w))]
    intro x _ y _
    set a := Real.sqrt (1 + ‖x‖ ^ 2)
    have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
    have htan : a + ⟪a⁻¹ • x, y - x⟫_ℝ = (1 + ⟪x, y⟫_ℝ) / a := by
      rw [real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq]
      have ha_sq : a ^ 2 = 1 + ‖x‖ ^ 2 := Real.sq_sqrt (by positivity)
      have ha_ne : a ≠ 0 := ha.ne'; field_simp; linarith
    dsimp only [f]; rw [htan, div_le_iff₀ ha, mul_comm]; exact hcs_gen x y
  have hlip : LipschitzWith (Real.toNNReal 1) f := by
    refine (lipschitzWith_iff_norm_gradient_le hdiff zero_le_one).mpr fun w ↦ ?_
    rw [hgrad w, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      inv_mul_le_iff₀ (Real.sqrt_pos.mpr (by positivity)), mul_one]
    exact Real.le_sqrt_of_sq_le (by linarith)
  have hsmooth : TauCeti.HasLipschitzGrad 1 f (∇ f) := by
    refine ⟨zero_le_one, fun w ↦ hgrad w ▸ hfd w, fun x y ↦ ?_⟩
    rw [hgrad x, hgrad y, one_mul]
    set a := Real.sqrt (1 + ‖x‖ ^ 2); set b := Real.sqrt (1 + ‖y‖ ^ 2)
    have ha_ge : 1 ≤ a := Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖x‖])
    have hb_ge : 1 ≤ b := Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖y‖])
    have ha_sq : a ^ 2 = 1 + ‖x‖ ^ 2 := Real.sq_sqrt (by positivity)
    have hb_sq : b ^ 2 = 1 + ‖y‖ ^ 2 := Real.sq_sqrt (by positivity)
    have hcs := hcs_gen x y
    have hid : ‖a⁻¹ • x - b⁻¹ • y‖ ^ 2 + (a⁻¹ - b⁻¹) ^ 2 =
        2 * (a * b - 1 - ⟪x, y⟫_ℝ) / (a * b) := by
      rw [norm_sub_sq_real, norm_smul, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)),
        Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)),
        real_inner_smul_left, real_inner_smul_right]
      have ha0 : a ≠ 0 := by linarith
      have hb0 : b ≠ 0 := by linarith
      field_simp; nlinarith [ha_sq, hb_sq]
    have hdiv : 2 * (a * b - 1 - ⟪x, y⟫_ℝ) / (a * b) ≤ 2 * (a * b - 1 - ⟪x, y⟫_ℝ) :=
      div_le_self (by linarith) (by nlinarith)
    have hxy : ‖x - y‖ ^ 2 = (a - b) ^ 2 + 2 * (a * b - 1 - ⟪x, y⟫_ℝ) := by
      rw [norm_sub_sq_real]; nlinarith [ha_sq, hb_sq]
    nlinarith [norm_nonneg (a⁻¹ • x - b⁻¹ • y), norm_nonneg (x - y),
      sq_nonneg (a⁻¹ - b⁻¹), sq_nonneg (a - b)]
  exact ⟨hconv, hdiff, hlip, hsmooth⟩

/-- Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` jointly instantiating
`lipschitzWith_two_mul_switchingField_trimmedHinge`, `ssppmStep_existsUnique_of_contraction`,
`ssppm_complexity_of_lipschitz_smooth`, `ssppmE_convex_lipschitz_complexity`, and
`sppm_convex_lipschitz_complexity` on a non-degenerate convex `1`-Lipschitz `1`-smooth problem
with active constraint `g wStar = 0` and `w₁ ≠ wStar`. -/
theorem optimistic_fin2_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦ if i = 0 then (1 : ℝ) else 0
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ Real.sqrt (1 + ‖w‖ ^ 2)
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ 1 - ⟪e₀, w⟫_ℝ
    let wStar : EuclideanSpace ℝ (Fin 2) := e₀
    let w₁ : EuclideanSpace ℝ (Fin 2) := 0
    let T : ℕ := 25
    let eta : ℝ := 1 / 16
    let D : ℝ := ‖w₁ - wStar‖
    let eps : ℝ := D ^ 2 / (eta * T)
    let β : ℝ := 2 / eps
    let GF : ℝ := 2 * (1 + 1 ^ 2 * β)
    let epsE : ℝ := 2 * Real.sqrt 2 * D * 1 / Real.sqrt T
    let etaE : ℝ := D / (1 * Real.sqrt (2 * T))
    let βE : ℝ := 2 / epsE
    let wE : ℕ → EuclideanSpace ℝ (Fin 2) := ssppmEIter βE epsE etaE f g w₁
    let AE : Finset ℕ := ssgmActiveSet g epsE wE T
    let epsS : ℝ := Real.sqrt 2 * D * 1 / Real.sqrt T
    let etaS : ℝ := D / (1 * Real.sqrt (2 * T))
    let wS : ℕ → EuclideanSpace ℝ (Fin 2) := sppmIter epsS etaS f g w₁
    let AS : Finset ℕ := sgmActiveSet g epsS wS T
    IsConstrainedOpt f g wStar ∧ g wStar = 0 ∧ w₁ ≠ wStar ∧
      LipschitzWith (Real.toNNReal GF) (switchingField (trimmedHinge β) eps f g) ∧
      (∀ wCurr : EuclideanSpace ℝ (Fin 2),
        ∃! wNext : EuclideanSpace ℝ (Fin 2),
          wNext = wCurr - eta • switchingField (trimmedHinge β) eps f g wNext) ∧
      (∃ w : ℕ → EuclideanSpace ℝ (Fin 2),
        w 0 = w₁ ∧ w 1 = w₁ ∧ IsSSPPMTraj β eps eta f g w ∧
          let v : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ w (t + 1)
          let A : Finset ℕ := ssgmActiveSet g eps v T
          A.Nonempty ∧ 0 < ∑ t ∈ A, (1 - trimmedHinge β (g (v t) - eps)) ∧
            IsEpsSolution f g wStar eps (ssgmAvg β eps g v A)) ∧
      (AE.Nonempty ∧ 0 < ∑ t ∈ AE, (1 - trimmedHinge βE (g (wE t) - epsE)) ∧
        IsEpsSolution f g wStar epsE (ssgmAvg βE epsE g wE AE)) ∧
      (AS.Nonempty ∧ IsEpsSolution f g wStar epsS (uniformAvg AS wS)) := by
  intro e₀ f g wStar w₁ T eta D eps β GF epsE etaE βE wE AE epsS etaS wS AS
  have he₀_sq : ‖e₀‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [e₀]
  have he₀_norm : ‖e₀‖ = 1 := by nlinarith [norm_nonneg e₀]
  obtain ⟨hf_conv, hf_diff, hf_lip, hf_smooth⟩ := pseudoHuber_fin2_props
  have hg_conv : ConvexOn ℝ Set.univ g := ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    simp only [g, inner_add_right, inner_smul_right, smul_eq_mul]; nlinarith⟩
  have hg_fd : ∀ w : EuclideanSpace ℝ (Fin 2), HasFDerivAt g (innerSL ℝ (-e₀)) w := fun w ↦
    ((hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) w).sub (innerSL ℝ e₀).hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp)
  have hg_grad : ∀ w, ∇ g w = -e₀ := fun w ↦
    (hasGradientAt_iff_hasFDerivAt_innerSL.mpr (hg_fd w)).gradient
  have hg_diff : Differentiable ℝ g := fun w ↦ (hg_fd w).differentiableAt
  have hg_lip : LipschitzWith (Real.toNNReal 1) g := by
    rw [lipschitzWith_iff_norm_gradient_le hg_diff zero_le_one]
    intro w; rw [hg_grad w, norm_neg, he₀_norm]
  have hg_smooth : TauCeti.HasLipschitzGrad 1 g (∇ g) :=
    ⟨zero_le_one, fun w ↦ hg_grad w ▸ hg_fd w, fun x y ↦ by
      rw [hg_grad x, hg_grad y, sub_self, norm_zero, one_mul]; exact norm_nonneg _⟩
  have hg_star : g wStar = 0 := by
    dsimp only [g, wStar]; rw [real_inner_self_eq_norm_sq, he₀_sq, sub_self]
  have hopt : IsConstrainedOpt f g wStar := by
    refine isConstrainedOpt_iff.mpr ⟨hg_star.le, fun w hw ↦ ?_⟩
    have hge : 1 ≤ ⟪e₀, w⟫_ℝ := by dsimp only [g] at hw; linarith
    have hnorm : 1 ≤ ‖w‖ := by
      have hcs := real_inner_le_norm e₀ w; rw [he₀_norm, one_mul] at hcs; exact hge.trans hcs
    dsimp only [f, wStar]; rw [he₀_sq]
    exact Real.sqrt_le_sqrt (by nlinarith [(sq_le_sq₀ zero_le_one (norm_nonneg w)).mpr hnorm])
  have hw_ne : w₁ ≠ wStar := fun h ↦ by
    have hn := congrArg norm h; dsimp only [w₁, wStar] at hn
    rw [norm_zero, he₀_norm] at hn; norm_num at hn
  have hD : D = 1 := by dsimp only [D, w₁, wStar]; rw [zero_sub, norm_neg, he₀_norm]
  have heps : eps = 16 / 25 := by dsimp only [eps, eta, T]; rw [hD]; norm_num
  have hβ_eq : β = 25 / 8 := by dsimp only [β]; rw [heps]; norm_num
  have hGF_eq : GF = 33 / 4 := by dsimp only [GF]; rw [hβ_eq]; norm_num
  have hGF_nn : 0 ≤ GF := by rw [hGF_eq]; norm_num
  have hlt : eta * GF < 1 := by rw [hGF_eq]; dsimp only [eta]; norm_num
  have hprop2 := lipschitzWith_two_mul_switchingField_trimmedHinge (β := β) (eps := eps)
    (by rw [hβ_eq]; norm_num) zero_le_one hf_lip hg_lip hf_smooth hg_smooth
  have hstep_le : eta * (2 * (1 + 1 ^ 2 * (2 / (‖w₁ - wStar‖ ^ 2 / (eta * ↑T))))) ≤ 1 := by
    rw [show ‖w₁ - wStar‖ ^ 2 / (eta * ↑T) = eps from rfl,
      show 2 * (1 + 1 ^ 2 * (2 / eps)) = GF from rfl]; exact hlt.le
  exact ⟨hopt, hg_star, hw_ne, hprop2,
    ssppmStep_existsUnique_of_contraction hGF_nn (by dsimp only [eta]; norm_num) hprop2 hlt,
    ssppm_complexity_of_lipschitz_smooth hf_conv hg_conv zero_le_one hf_lip hg_lip hf_smooth
      hg_smooth hopt (by decide) hw_ne (by dsimp only [eta]; norm_num) hstep_le,
    ssppmE_convex_lipschitz_complexity hf_conv hg_conv hf_diff hg_diff zero_lt_one
      hf_lip hg_lip hopt (by decide) hw_ne,
    sppm_convex_lipschitz_complexity hf_conv hg_conv hf_diff hg_diff zero_lt_one
      hf_lip hg_lip hopt (by decide) w₁⟩

end Witness

end Papers.arxiv_2505_09146

end
