module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dušan Oberta, "On the existence of
   solutions of fractional differential equations in Banach spaces", arXiv:2511.01944v1,
   https://arxiv.org/abs/2511.01944v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_01944.FractionalCalculus
public import Papers.arxiv_2511_01944.Kamke

import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Local Existence and Uniqueness for Caputo Fractional Differential Equations in Banach Spaces

Formalizes Section 3 of Dušan Oberta, *On the existence of solutions of fractional differential
equations in Banach spaces* (`arXiv:2511.01944v1`), under standard Lean axioms on a general real
Banach space $E$: explicit step-size formulas and fractional Gamma bounds; local existence of
solutions to the Caputo fractional initial value problem under uniform continuity, local
boundedness, and a Kamke comparison condition with respect to a sublinear measure of
non-compactness satisfying the singleton property; and local existence and unconditional uniqueness
under a local Lipschitz condition via Banach contraction and automatic closed-ball trapping.

## Main declarations

- `Papers.«arxiv-2511.01944».localExistenceStep`,
  `Papers.«arxiv-2511.01944».localExistenceStep_pos`,
  `Papers.«arxiv-2511.01944».localExistenceStep_le_left`,
  `Papers.«arxiv-2511.01944».mul_rpow_localExistenceStep_div_gamma_le`: local existence step size
  $\delta = \min\bigl\{\delta^*, (\frac{\beta}{M}\Gamma(\alpha + 1))^{1/\alpha}\bigr\}$ and its
  positivity and ball-radius bound.
- `Papers.«arxiv-2511.01944».contractionExistenceStep`,
  `Papers.«arxiv-2511.01944».contractionExistenceStep_pos`,
  `Papers.«arxiv-2511.01944».contractionExistenceStep_le_left`,
  `Papers.«arxiv-2511.01944».mul_rpow_contractionExistenceStep_div_gamma_le_beta`,
  `Papers.«arxiv-2511.01944».mul_rpow_contractionExistenceStep_div_gamma_le_const`: contraction
  step size and its ball-radius and contraction-factor bounds.
- `Papers.«arxiv-2511.01944».exists_local_caputoIVPSolution_of_kamke`,
  `Papers.«arxiv-2511.01944».exists_local_caputoIVPSolution_of_hausdorffNoncompactness`: main local
  existence theorem under Kamke measure-of-non-compactness bounds and its Hausdorff specialization.
- `Papers.«arxiv-2511.01944».mem_closedBall_of_isCaputoIVPSolution_local`,
  `Papers.«arxiv-2511.01944».mem_closedBall_of_isCaputoIVPSolution_contraction`,
  `Papers.«arxiv-2511.01944».existsUnique_local_caputoIVPSolution_of_lipschitz`: automatic
  closed-ball invariance of Caputo initial value problem solutions and local existence and
  uniqueness under a local Lipschitz condition.

## Source correspondence

* `main.tex` (`\label{sec_03}`, Section 3):
  - `\label{eq_03_01}`: `IsCaputoIVPSolution` on $[a, a + \delta]$.
  - `\label{eq_03_02}` & `\label{eq_03_03}`: `localExistenceStep`, `localExistenceStep_def`,
    `localExistenceStep_pos`, `localExistenceStep_le_left`,
    `mul_rpow_localExistenceStep_div_gamma_le`.
  - `\label{thm_14}`: `exists_local_caputoIVPSolution_of_kamke`,
    `exists_local_caputoIVPSolution_of_hausdorffNoncompactness`.
  - `\label{eq_03_26}` & `\label{eq_03_27}`: `contractionExistenceStep`,
    `contractionExistenceStep_def`, `contractionExistenceStep_pos`,
    `contractionExistenceStep_le_left`, `mul_rpow_contractionExistenceStep_div_gamma_le_beta`,
    `mul_rpow_contractionExistenceStep_div_gamma_le_const`,
    `mem_closedBall_of_isCaputoIVPSolution_contraction`,
    `existsUnique_local_caputoIVPSolution_of_lipschitz`.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set Topology Bornology
open scoped NNReal Pointwise

namespace Papers.arxiv_2511_01944

/-! ### Step-Size Definitions and Fractional Gamma Estimates -/

section StepSizes

/-- Local existence step size
$\delta = \min\bigl\{\delta^*, \bigl(\frac{\beta}{M}\Gamma(\alpha + 1)\bigr)^{1/\alpha}\bigr\}$
for the Caputo fractional initial value problem on a closed ball of radius $\beta$. -/
noncomputable def localExistenceStep (δ_star β M α : ℝ) : ℝ :=
  min δ_star ((β / M * Real.Gamma (α + 1)) ^ (1 / α))

/-- Definitional unfolding of `localExistenceStep`. -/
lemma localExistenceStep_def (δ_star β M α : ℝ) :
    localExistenceStep δ_star β M α =
      min δ_star ((β / M * Real.Gamma (α + 1)) ^ (1 / α)) := by
  rfl

/-- `localExistenceStep δ_star β M α` does not exceed the domain horizon `δ_star`. -/
theorem localExistenceStep_le_left (δ_star β M α : ℝ) :
    localExistenceStep δ_star β M α ≤ δ_star :=
  min_le_left _ _

/-- `localExistenceStep δ_star β M α` does not exceed
`((β / M * Real.Gamma (α + 1)) ^ (1 / α))`. -/
theorem localExistenceStep_le_right (δ_star β M α : ℝ) :
    localExistenceStep δ_star β M α ≤ (β / M * Real.Gamma (α + 1)) ^ (1 / α) :=
  min_le_right _ _

/-- Strict positivity of `localExistenceStep` when `δ_star`, `β`, `M`, and `α` are positive. -/
theorem localExistenceStep_pos {δ_star β M α : ℝ}
    (hδ_star : 0 < δ_star) (hβ : 0 < β) (hM : 0 < M) (hα : 0 < α) :
    0 < localExistenceStep δ_star β M α := by
  have hG : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  exact lt_min hδ_star (Real.rpow_pos_of_pos (mul_pos (div_pos hβ hM) hG) (1 / α))

/-- Ball-radius estimate `M * δ ^ α / Γ(α + 1) ≤ β` for `δ = localExistenceStep δ_star β M α`. -/
theorem mul_rpow_localExistenceStep_div_gamma_le {δ_star β M α : ℝ}
    (hδ_star : 0 < δ_star) (hβ : 0 < β) (hM : 0 < M) (hα : 0 < α) :
    M * (localExistenceStep δ_star β M α) ^ α / Real.Gamma (α + 1) ≤ β := by
  have hG : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hδ_pos := localExistenceStep_pos hδ_star hβ hM hα
  have hbase_nn : 0 ≤ β / M * Real.Gamma (α + 1) := mul_nonneg (div_nonneg hβ.le hM.le) hG.le
  have hrpow : (localExistenceStep δ_star β M α) ^ α ≤ β / M * Real.Gamma (α + 1) :=
    calc
      (localExistenceStep δ_star β M α) ^ α
        ≤ ((β / M * Real.Gamma (α + 1)) ^ (1 / α)) ^ α :=
          Real.rpow_le_rpow hδ_pos.le (localExistenceStep_le_right δ_star β M α) hα.le
      _ = (β / M * Real.Gamma (α + 1)) ^ (1 / α * α) :=
          (Real.rpow_mul hbase_nn (1 / α) α).symm
      _ = β / M * Real.Gamma (α + 1) := by rw [one_div_mul_cancel hα.ne', Real.rpow_one]
  calc
    M * (localExistenceStep δ_star β M α) ^ α / Real.Gamma (α + 1)
      ≤ M * (β / M * Real.Gamma (α + 1)) / Real.Gamma (α + 1) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow hM.le) hG.le
    _ = β := by field_simp [hM.ne', hG.ne']

/-- Contraction local existence and uniqueness step size
$\delta = \min\bigl\{\delta^*, \bigl(\frac{\beta}{M}\Gamma(\alpha + 1)\bigr)^{1/\alpha},
\bigl(\frac{C}{\kappa}\Gamma(\alpha + 1)\bigr)^{1/\alpha}\bigr\}$
for a Lipschitz right-hand side with constant $\kappa > 0$ and contraction factor $0 < C < 1$. -/
noncomputable def contractionExistenceStep (δ_star β M C κ α : ℝ) : ℝ :=
  min δ_star
    (min ((β / M * Real.Gamma (α + 1)) ^ (1 / α)) ((C / κ * Real.Gamma (α + 1)) ^ (1 / α)))

/-- Definitional unfolding of `contractionExistenceStep`. -/
lemma contractionExistenceStep_def (δ_star β M C κ α : ℝ) :
    contractionExistenceStep δ_star β M C κ α =
      min δ_star
        (min ((β / M * Real.Gamma (α + 1)) ^ (1 / α))
          ((C / κ * Real.Gamma (α + 1)) ^ (1 / α))) := by
  rfl

/-- `contractionExistenceStep δ_star β M C κ α` does not exceed the domain horizon `δ_star`. -/
theorem contractionExistenceStep_le_left (δ_star β M C κ α : ℝ) :
    contractionExistenceStep δ_star β M C κ α ≤ δ_star :=
  min_le_left _ _

/-- `contractionExistenceStep` is bounded above by `localExistenceStep`. -/
theorem contractionExistenceStep_le_localExistenceStep (δ_star β M C κ α : ℝ) :
    contractionExistenceStep δ_star β M C κ α ≤ localExistenceStep δ_star β M α :=
  min_le_min le_rfl (min_le_left _ _)

/-- Strict positivity of `contractionExistenceStep` when `δ_star`, `β`, `M`, `C`, `κ`, and `α`
are positive. -/
theorem contractionExistenceStep_pos {δ_star β M C κ α : ℝ}
    (hδ_star : 0 < δ_star) (hβ : 0 < β) (hM : 0 < M)
    (hC : 0 < C) (hκ : 0 < κ) (hα : 0 < α) :
    0 < contractionExistenceStep δ_star β M C κ α := by
  have hG : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  exact lt_min hδ_star
    (lt_min (Real.rpow_pos_of_pos (mul_pos (div_pos hβ hM) hG) (1 / α))
      (Real.rpow_pos_of_pos (mul_pos (div_pos hC hκ) hG) (1 / α)))

/-- Ball-radius estimate `M * δ ^ α / Γ(α + 1) ≤ β` for
`δ = contractionExistenceStep δ_star β M C κ α`. -/
theorem mul_rpow_contractionExistenceStep_div_gamma_le_beta {δ_star β M C κ α : ℝ}
    (hδ_star : 0 < δ_star) (hβ : 0 < β) (hM : 0 < M)
    (hC : 0 < C) (hκ : 0 < κ) (hα : 0 < α) :
    M * (contractionExistenceStep δ_star β M C κ α) ^ α / Real.Gamma (α + 1) ≤ β := by
  have hG : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hδ_pos := contractionExistenceStep_pos hδ_star hβ hM hC hκ hα
  have hrpow := Real.rpow_le_rpow hδ_pos.le
    (contractionExistenceStep_le_localExistenceStep δ_star β M C κ α) hα.le
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow hM.le) hG.le).trans
    (mul_rpow_localExistenceStep_div_gamma_le hδ_star hβ hM hα)

/-- Contraction-factor estimate `κ * δ ^ α / Γ(α + 1) ≤ C` for
`δ = contractionExistenceStep δ_star β M C κ α`. -/
theorem mul_rpow_contractionExistenceStep_div_gamma_le_const {δ_star β M C κ α : ℝ}
    (hδ_star : 0 < δ_star) (hβ : 0 < β) (hM : 0 < M)
    (hC : 0 < C) (hκ : 0 < κ) (hα : 0 < α) :
    κ * (contractionExistenceStep δ_star β M C κ α) ^ α / Real.Gamma (α + 1) ≤ C := by
  have hG : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hδ_pos := contractionExistenceStep_pos hδ_star hβ hM hC hκ hα
  have hle : contractionExistenceStep δ_star β M C κ α ≤ localExistenceStep δ_star C κ α :=
    min_le_min le_rfl (min_le_right _ _)
  have hrpow := Real.rpow_le_rpow hδ_pos.le hle hα.le
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow hκ.le) hG.le).trans
    (mul_rpow_localExistenceStep_div_gamma_le hδ_star hC hκ hα)

end StepSizes

/-! ### Private Singular-Kernel, Holder Set, and Volterra Operator Infrastructure -/

section VolterraOperator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma integrableOn_sub_rpow_Ioo_local {α a x : ℝ} (hα : 0 < α) (hax : a ≤ x) :
    IntegrableOn (fun s : ℝ ↦ (x - s) ^ (α - 1)) (Ioo a x) := by
  have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (α - 1)) volume 0 (x - a) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h1 : IntervalIntegrable (fun s : ℝ ↦ (x - s) ^ (α - 1)) volume a x := by
    simpa [sub_self] using (h0.comp_sub_left x).symm
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hax).mp h1

private lemma integral_sub_rpow_Ioo_local {α a x : ℝ} (hα : 0 < α) (hax : a ≤ x) :
    (∫ s in Ioo a x, (x - s) ^ (α - 1)) = (x - a) ^ α / α := by
  rcases eq_or_lt_of_le hax with rfl | hlt
  · simp [Real.zero_rpow hα.ne']
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hax,
      intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (α - 1)) x, sub_self,
      integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hα.ne', sub_zero]

private lemma integrableOn_sub_rpow_smul_of_continuousOn {α a t : ℝ} {g : ℝ → E}
    (hα : 0 < α) (hg : ContinuousOn g (Icc a t)) :
    IntegrableOn (fun s : ℝ ↦ (t - s) ^ (α - 1) • g s) (Ioo a t) := by
  have hrl : IntegrableOn (fun s ↦ ((t - s) ^ (α - 1) / Real.Gamma α) • g s) (Ioo a t) :=
    riemannLiouvilleIntegrable_iff.mp (ContinuousOn.riemannLiouvilleIntegrable hα hg)
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  exact IntegrableOn.congr_fun (hrl.smul (Real.Gamma α))
    (fun s _ ↦ by rw [Pi.smul_apply, smul_smul, mul_div_cancel₀ _ hG.ne']) measurableSet_Ioo

private lemma integrableOn_sub_rpow_mul_of_continuousOn {α a t : ℝ} {g : ℝ → ℝ}
    (hα : 0 < α) (hg : ContinuousOn g (Icc a t)) :
    IntegrableOn (fun s : ℝ ↦ (t - s) ^ (α - 1) * g s) (Ioo a t) :=
  integrableOn_sub_rpow_smul_of_continuousOn hα hg

private lemma rlIntegral_eq_inv_gamma_smul (α a : ℝ) (g : ℝ → E) (x : ℝ) :
    riemannLiouvilleIntegral α a g x =
      (Real.Gamma α)⁻¹ • ∫ τ in Ioo a x, (x - τ) ^ (α - 1) • g τ := by
  rw [riemannLiouvilleIntegral_def, ← integral_smul]
  exact setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ by rw [smul_smul, div_eq_inv_mul]

private lemma split_setIntegral_Ioo {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a t s : ℝ} (hat : a ≤ t) (hts : t ≤ s) {g : ℝ → F} (hg : IntegrableOn g (Ioo a s)) :
    (∫ τ in Ioo a s, g τ) = (∫ τ in Ioo a t, g τ) + ∫ τ in Ioo t s, g τ := by
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (hat.trans hts),
    ← intervalIntegral.integral_of_le hat, ← intervalIntegral.integral_of_le hts]
  exact (intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hat).mpr
      (hg.mono_set (Ioo_subset_Ioo_right hts)))
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hts).mpr
      (hg.mono_set (Ioo_subset_Ioo_left hat)))).symm

omit [NormedSpace ℝ E] in
private lemma continuousOn_comp_iccExtend {a b β : ℝ} (hab : a ≤ b)
    {f : ℝ × E → E} {u₀ : E} (hf_cont : ContinuousOn f (Icc a b ×ˢ closedBall u₀ β))
    {u : C(Icc a b, E)} (hu : ∀ t : Icc a b, u t ∈ closedBall u₀ β) :
    ContinuousOn (fun s ↦ f (s, IccExtend hab u s)) (Icc a b) :=
  hf_cont.comp
    (continuousOn_id.prodMk (continuous_IccExtend_iff.mpr u.continuous).continuousOn)
    fun s hs ↦ ⟨hs, by simpa only [IccExtend_of_mem hab u hs] using hu ⟨s, hs⟩⟩

private noncomputable def retractClosedBall (u₀ : E) (β : ℝ) (x : E) : E :=
  u₀ + (β / max β ‖x - u₀‖) • (x - u₀)

private lemma continuous_retractClosedBall (u₀ : E) {β : ℝ} (hβ : 0 < β) :
    Continuous (retractClosedBall u₀ β) :=
  continuous_const.add
    ((continuous_const.div (continuous_const.max (continuous_id.sub continuous_const).norm)
      fun x ↦ (lt_of_lt_of_le hβ (le_max_left β ‖x - u₀‖)).ne').smul
      (continuous_id.sub continuous_const))

private lemma retractClosedBall_mem (u₀ : E) {β : ℝ} (hβ : 0 < β) (x : E) :
    retractClosedBall u₀ β x ∈ closedBall u₀ β := by
  have hmax_pos : 0 < max β ‖x - u₀‖ := lt_of_lt_of_le hβ (le_max_left β ‖x - u₀‖)
  rw [mem_closedBall, dist_eq_norm, retractClosedBall, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs, abs_of_pos (div_pos hβ hmax_pos)]
  calc
    β / max β ‖x - u₀‖ * ‖x - u₀‖
      ≤ β / max β ‖x - u₀‖ * max β ‖x - u₀‖ :=
        mul_le_mul_of_nonneg_left (le_max_right β ‖x - u₀‖) (div_pos hβ hmax_pos).le
    _ = β := div_mul_cancel₀ β hmax_pos.ne'

private lemma retractClosedBall_of_mem {u₀ : E} {β : ℝ} (hβ : 0 < β) {x : E}
    (hx : x ∈ closedBall u₀ β) :
    retractClosedBall u₀ β x = x := by
  rw [mem_closedBall, dist_eq_norm] at hx
  rw [retractClosedBall, max_eq_left hx, div_self hβ.ne', one_smul, add_sub_cancel]

private noncomputable def nemytskiiOp {a b : ℝ} {f : ℝ × E → E} {u₀ : E} {β : ℝ}
    (hβ : 0 < β) (hf_cont : ContinuousOn f (Icc a b ×ˢ closedBall u₀ β))
    (u : C(Icc a b, E)) : C(Icc a b, E) where
  toFun t := f (t.1, retractClosedBall u₀ β (u t))
  continuous_toFun :=
    hf_cont.comp_continuous
      (continuous_subtype_val.prodMk ((continuous_retractClosedBall u₀ hβ).comp u.continuous))
      fun t ↦ ⟨t.2, retractClosedBall_mem u₀ hβ (u t)⟩

private lemma nemytskiiOp_apply_of_mem {a b : ℝ} {f : ℝ × E → E} {u₀ : E} {β : ℝ}
    (hβ : 0 < β) (hf_cont : ContinuousOn f (Icc a b ×ˢ closedBall u₀ β))
    {u : C(Icc a b, E)} (hu : ∀ t : Icc a b, u t ∈ closedBall u₀ β) (t : Icc a b) :
    nemytskiiOp hβ hf_cont u t = f (t.1, u t) := by
  change f (t.1, retractClosedBall u₀ β (u t)) = f (t.1, u t)
  rw [retractClosedBall_of_mem hβ (hu t)]

private lemma iccExtend_nemytskiiOp_of_mem {a b : ℝ} (hab : a ≤ b) {f : ℝ × E → E} {u₀ : E}
    {β : ℝ} (hβ : 0 < β) (hf_cont : ContinuousOn f (Icc a b ×ˢ closedBall u₀ β))
    {u : C(Icc a b, E)} (hu : ∀ t : Icc a b, u t ∈ closedBall u₀ β) {s : ℝ} (hs : s ∈ Icc a b) :
    IccExtend hab (nemytskiiOp hβ hf_cont u) s = f (s, IccExtend hab u s) := by
  rw [IccExtend_of_mem hab _ hs, IccExtend_of_mem hab u hs,
    nemytskiiOp_apply_of_mem hβ hf_cont hu ⟨s, hs⟩]

private noncomputable def volterraOp {α a b : ℝ} (hab : a ≤ b) (hα : 0 < α)
    {f : ℝ × E → E} {u₀ : E} {β : ℝ} (hβ : 0 < β)
    (hf_cont : ContinuousOn f (Icc a b ×ˢ closedBall u₀ β))
    (u : C(Icc a b, E)) : C(Icc a b, E) :=
  ContinuousMap.const (Icc a b) u₀ + rlIntegralMap α a b hab hα.le (nemytskiiOp hβ hf_cont u)

private lemma volterraOp_apply_of_mem_closedBall {α a b : ℝ} (hab : a ≤ b) (hα : 0 < α)
    {f : ℝ × E → E} {u₀ : E} {β : ℝ} (hβ : 0 < β)
    (hf_cont : ContinuousOn f (Icc a b ×ˢ closedBall u₀ β))
    {u : C(Icc a b, E)} (hu : ∀ t : Icc a b, u t ∈ closedBall u₀ β) (t : Icc a b) :
    volterraOp hab hα hβ hf_cont u t =
      u₀ + unitalRiemannLiouvilleIntegral α a (fun s ↦ f (s, IccExtend hab u s)) t.1 := by
  change u₀ + rlIntegralMap α a b hab hα.le (nemytskiiOp hβ hf_cont u) t = _
  rw [rlIntegralMap_apply]
  congr 1
  exact unitalRiemannLiouvilleIntegral_congr_Icc
    (fun s hs ↦ iccExtend_nemytskiiOp_of_mem hab hβ hf_cont hu hs) t.2

private lemma volterraOp_apply_rl_of_mem_closedBall {α a b : ℝ} (hab : a ≤ b) (hα : 0 < α)
    {f : ℝ × E → E} {u₀ : E} {β : ℝ} (hβ : 0 < β)
    (hf_cont : ContinuousOn f (Icc a b ×ˢ closedBall u₀ β))
    {u : C(Icc a b, E)} (hu : ∀ t : Icc a b, u t ∈ closedBall u₀ β) (t : Icc a b) :
    volterraOp hab hα hβ hf_cont u t =
      u₀ + riemannLiouvilleIntegral α a (fun s ↦ f (s, IccExtend hab u s)) t.1 := by
  rw [volterraOp_apply_of_mem_closedBall hab hα hβ hf_cont hu t,
    unitalRiemannLiouvilleIntegral_of_pos hα]

private lemma norm_volterraOp_sub_le {α a b M : ℝ} (hab : a ≤ b) (hα : 0 < α) (hM : 0 < M)
    {f : ℝ × E → E} {u₀ : E} {β : ℝ} (hβ : 0 < β)
    (hf_cont : ContinuousOn f (Icc a b ×ˢ closedBall u₀ β))
    (hf_bdd : ∀ s ∈ Icc a b, ∀ x ∈ closedBall u₀ β, ‖f (s, x)‖ ≤ M)
    {u : C(Icc a b, E)} (hu : ∀ t : Icc a b, u t ∈ closedBall u₀ β) (t : Icc a b) :
    ‖volterraOp hab hα hβ hf_cont u t - u₀‖ ≤
      M * (b - a) ^ α / Real.Gamma (α + 1) := by
  rw [volterraOp_apply_rl_of_mem_closedBall hab hα hβ hf_cont hu t, add_sub_cancel_left]
  have hrl := norm_riemannLiouvilleIntegral_le (f := fun s ↦ f (s, IccExtend hab u s)) (M := M)
    hα t.2.1 fun s hs ↦ by
      have hs_ab : s ∈ Icc a b := ⟨hs.1.le, hs.2.le.trans t.2.2⟩
      rw [IccExtend_of_mem hab u hs_ab]
      exact hf_bdd s hs_ab (u ⟨s, hs_ab⟩) (hu ⟨s, hs_ab⟩)
  have hG1 : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hrpow := Real.rpow_le_rpow (sub_nonneg.mpr t.2.1) (sub_le_sub_right t.2.2 a) hα.le
  exact hrl.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow hM.le) hG1.le)

private lemma dist_volterraOp_le_of_pointwise {α a b β D : ℝ} (hab : a ≤ b) (hα₀ : 0 < α)
    (hβ : 0 < β) (hD : 0 ≤ D) {f : ℝ × E → E} {u₀ : E}
    (hf_cont : ContinuousOn f (Icc a b ×ˢ closedBall u₀ β))
    {u v : C(Icc a b, E)}
    (hu : ∀ t : Icc a b, u t ∈ closedBall u₀ β) (hv : ∀ t : Icc a b, v t ∈ closedBall u₀ β)
    (hpt : ∀ s : Icc a b, ‖f (s.1, u s) - f (s.1, v s)‖ ≤ D) :
    dist (volterraOp hab hα₀ hβ hf_cont u) (volterraOp hab hα₀ hβ hf_cont v) ≤
      D * ((b - a) ^ α / Real.Gamma (α + 1)) := by
  have hG1 : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  refine (ContinuousMap.dist_le
    (mul_nonneg hD (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hab) α) hG1.le))).mpr fun t ↦ ?_
  rw [volterraOp_apply_rl_of_mem_closedBall hab hα₀ hβ hf_cont hu t,
    volterraOp_apply_rl_of_mem_closedBall hab hα₀ hβ hf_cont hv t,
    dist_eq_norm, add_sub_add_left_eq_sub]
  let g_u : ℝ → E := fun s ↦ f (s, IccExtend hab u s)
  let g_v : ℝ → E := fun s ↦ f (s, IccExtend hab v s)
  have hgu := (continuousOn_comp_iccExtend hab hf_cont hu).mono (Icc_subset_Icc_right t.2.2)
  have hgv := (continuousOn_comp_iccExtend hab hf_cont hv).mono (Icc_subset_Icc_right t.2.2)
  rw [← riemannLiouvilleIntegral_sub (ContinuousOn.riemannLiouvilleIntegrable hα₀ hgu)
    (ContinuousOn.riemannLiouvilleIntegrable hα₀ hgv)]
  have hrl := norm_riemannLiouvilleIntegral_le (f := g_u - g_v) (M := D) hα₀ t.2.1 fun s hs ↦ by
    have hs_ab : s ∈ Icc a b := ⟨hs.1.le, hs.2.le.trans t.2.2⟩
    change ‖f (s, IccExtend hab u s) - f (s, IccExtend hab v s)‖ ≤ D
    rw [IccExtend_of_mem hab u hs_ab, IccExtend_of_mem hab v hs_ab]
    exact hpt ⟨s, hs_ab⟩
  rw [mul_div_assoc] at hrl
  exact hrl.trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right
      (Real.rpow_le_rpow (sub_nonneg.mpr t.2.1) (sub_le_sub_right t.2.2 a) hα₀.le) hG1.le) hD)

private lemma norm_rlIntegral_sub_le_holder_of_le {α a b M : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hM : 0 < M) {g : ℝ → E}
    (hg_cont : ContinuousOn g (Icc a b)) (hg_bdd : ∀ τ ∈ Icc a b, ‖g τ‖ ≤ M)
    {t s : Icc a b} (hts : t.1 ≤ s.1) :
    ‖riemannLiouvilleIntegral α a g t.1 - riemannLiouvilleIntegral α a g s.1‖ ≤
      (2 * M / Real.Gamma (α + 1)) * (s.1 - t.1) ^ α := by
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα₀
  have hG1 : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  rcases eq_or_lt_of_le hts with h_eq | hlt_ts
  · rw [h_eq, sub_self, norm_zero, sub_self, Real.zero_rpow hα₀.ne', mul_zero]
  · rcases eq_or_lt_of_le t.2.1 with ha_eq | hat
    · rw [← ha_eq, riemannLiouvilleIntegral_same, zero_sub, norm_neg]
      have hrl := norm_riemannLiouvilleIntegral_le (f := g) (M := M) hα₀ s.2.1 fun τ hτ ↦
        hg_bdd τ ⟨hτ.1.le, hτ.2.le.trans s.2.2⟩
      have hr_nn : 0 ≤ (s.1 - a) ^ α := Real.rpow_nonneg (sub_nonneg.mpr s.2.1) α
      exact hrl.trans ((div_mul_eq_mul_div _ _ _).symm.trans_le
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hG1.le) hr_nn))
    · have hint_t := integrableOn_sub_rpow_smul_of_continuousOn hα₀
        (hg_cont.mono (Icc_subset_Icc_right t.2.2))
      have hint_s := integrableOn_sub_rpow_smul_of_continuousOn hα₀
        (hg_cont.mono (Icc_subset_Icc_right s.2.2))
      have hint_s_at := hint_s.mono_set (Ioo_subset_Ioo_right hts)
      rw [rlIntegral_eq_inv_gamma_smul, rlIntegral_eq_inv_gamma_smul, ← smul_sub, norm_smul,
        Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hG), split_setIntegral_Ioo t.2.1 hts hint_s]
      have hdiff_eq :
          (∫ τ in Ioo a t.1, (t.1 - τ) ^ (α - 1) • g τ) -
            ((∫ τ in Ioo a t.1, (s.1 - τ) ^ (α - 1) • g τ) +
              ∫ τ in Ioo t.1 s.1, (s.1 - τ) ^ (α - 1) • g τ) =
          (∫ τ in Ioo a t.1, ((t.1 - τ) ^ (α - 1) - (s.1 - τ) ^ (α - 1)) • g τ) -
            ∫ τ in Ioo t.1 s.1, (s.1 - τ) ^ (α - 1) • g τ := by
        rw [sub_add_eq_sub_sub, ← integral_sub hint_t hint_s_at]
        congr 1; exact setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ (sub_smul _ _ _).symm
      rw [hdiff_eq]
      have hker_t := integrableOn_sub_rpow_Ioo_local hα₀ t.2.1
      have hker_s := integrableOn_sub_rpow_Ioo_local hα₀ s.2.1
      have hker_s_at := hker_s.mono_set (Ioo_subset_Ioo_right hts)
      have hker_s_ts := integrableOn_sub_rpow_Ioo_local hα₀ hts
      have hbnd1 :
          ‖∫ τ in Ioo a t.1, ((t.1 - τ) ^ (α - 1) - (s.1 - τ) ^ (α - 1)) • g τ‖ ≤
            M * ((t.1 - a) ^ α / α - ((s.1 - a) ^ α / α - (s.1 - t.1) ^ α / α)) := by
        have hdom : IntegrableOn
            (fun τ : ℝ ↦ M * ((t.1 - τ) ^ (α - 1) - (s.1 - τ) ^ (α - 1))) (Ioo a t.1) :=
          (IntegrableOn.sub hker_t hker_s_at).const_mul M
        refine (norm_integral_le_of_norm_le hdom ?_).trans_eq ?_
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
          have hpow_ge : (s.1 - τ) ^ (α - 1) ≤ (t.1 - τ) ^ (α - 1) :=
            Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hτ.2) (by linarith) (by linarith)
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hpow_ge), mul_comm]
          exact mul_le_mul_of_nonneg_right
            (hg_bdd τ ⟨hτ.1.le, hτ.2.le.trans t.2.2⟩) (sub_nonneg.mpr hpow_ge)
        · have hs_split := split_setIntegral_Ioo t.2.1 hts hker_s
          rw [integral_sub_rpow_Ioo_local hα₀ s.2.1,
            integral_sub_rpow_Ioo_local hα₀ hts] at hs_split
          rw [integral_const_mul, integral_sub hker_t hker_s_at,
            integral_sub_rpow_Ioo_local hα₀ t.2.1]
          congr 1; linarith
      have hbnd2 :
          ‖∫ τ in Ioo t.1 s.1, (s.1 - τ) ^ (α - 1) • g τ‖ ≤ M * ((s.1 - t.1) ^ α / α) := by
        refine (norm_integral_le_of_norm_le (hker_s_ts.const_mul M) ?_).trans_eq ?_
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
          have hsτ : 0 < s.1 - τ := sub_pos.mpr hτ.2
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hsτ _), mul_comm]
          exact mul_le_mul_of_nonneg_right (hg_bdd τ ⟨t.2.1.trans hτ.1.le, hτ.2.le.trans s.2.2⟩)
            (Real.rpow_pos_of_pos hsτ _).le
        · rw [integral_const_mul, integral_sub_rpow_Ioo_local hα₀ hts]
      have hta_le_sa : (t.1 - a) ^ α ≤ (s.1 - a) ^ α :=
        Real.rpow_le_rpow (sub_nonneg.mpr t.2.1) (sub_le_sub_right hts a) hα₀.le
      have hsub_nonpos : (t.1 - a) ^ α / α - (s.1 - a) ^ α / α ≤ 0 :=
        sub_nonpos.mpr (div_le_div_of_nonneg_right hta_le_sa hα₀.le)
      have hsum_le :
          ‖(∫ τ in Ioo a t.1, ((t.1 - τ) ^ (α - 1) - (s.1 - τ) ^ (α - 1)) • g τ) -
              ∫ τ in Ioo t.1 s.1, (s.1 - τ) ^ (α - 1) • g τ‖ ≤
            2 * M * ((s.1 - t.1) ^ α / α) :=
        (norm_sub_le _ _).trans ((add_le_add hbnd1 hbnd2).trans (by nlinarith))
      calc
        (Real.Gamma α)⁻¹ *
            ‖(∫ τ in Ioo a t.1, ((t.1 - τ) ^ (α - 1) - (s.1 - τ) ^ (α - 1)) • g τ) -
              ∫ τ in Ioo t.1 s.1, (s.1 - τ) ^ (α - 1) • g τ‖
          ≤ (Real.Gamma α)⁻¹ * (2 * M * ((s.1 - t.1) ^ α / α)) :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hG.le)
        _ = (2 * M / Real.Gamma (α + 1)) * (s.1 - t.1) ^ α := by
            rw [Real.Gamma_add_one hα₀.ne']; field_simp [hα₀.ne', hG.ne']

private lemma volterraOp_holder_estimate {α a b M : ℝ} (hab : a ≤ b)
    (hα₀ : 0 < α) (hα₁ : α < 1) (hM : 0 < M)
    {f : ℝ × E → E} {u₀ : E} {β : ℝ} (hβ : 0 < β)
    (hf_cont : ContinuousOn f (Icc a b ×ˢ closedBall u₀ β))
    (hf_bdd : ∀ s ∈ Icc a b, ∀ x ∈ closedBall u₀ β, ‖f (s, x)‖ ≤ M)
    {u : C(Icc a b, E)} (hu : ∀ t : Icc a b, u t ∈ closedBall u₀ β)
    (t s : Icc a b) :
    ‖volterraOp hab hα₀ hβ hf_cont u t - volterraOp hab hα₀ hβ hf_cont u s‖ ≤
      (2 * M / Real.Gamma (α + 1)) * |t.1 - s.1| ^ α := by
  let g : ℝ → E := fun τ ↦ f (τ, IccExtend hab u τ)
  have hg_cont : ContinuousOn g (Icc a b) := continuousOn_comp_iccExtend hab hf_cont hu
  have hg_bdd : ∀ τ ∈ Icc a b, ‖g τ‖ ≤ M := fun τ hτ ↦ by
    dsimp only [g]; rw [IccExtend_of_mem hab u hτ]; exact hf_bdd τ hτ _ (hu ⟨τ, hτ⟩)
  rw [volterraOp_apply_rl_of_mem_closedBall hab hα₀ hβ hf_cont hu t,
    volterraOp_apply_rl_of_mem_closedBall hab hα₀ hβ hf_cont hu s, add_sub_add_left_eq_sub]
  rcases le_total t.1 s.1 with hts | hst
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hts)]
    exact norm_rlIntegral_sub_le_holder_of_le hα₀ hα₁ hM hg_cont hg_bdd hts
  · rw [norm_sub_rev, abs_of_nonneg (sub_nonneg.mpr hst)]
    exact norm_rlIntegral_sub_le_holder_of_le hα₀ hα₁ hM hg_cont hg_bdd hst

omit [NormedSpace ℝ E] in
private lemma isClosed_forall_mem_closedBall {a b β : ℝ} (u₀ : E) :
    IsClosed {u : C(Icc a b, E) | ∀ t : Icc a b, u t ∈ closedBall u₀ β} := by
  have heq : {u : C(Icc a b, E) | ∀ t : Icc a b, u t ∈ closedBall u₀ β} =
      ⋂ t : Icc a b, (fun u : C(Icc a b, E) ↦ u t) ⁻¹' closedBall u₀ β := by ext u; simp
  rw [heq]
  exact isClosed_iInter fun t ↦ isClosed_closedBall.preimage (continuous_eval_const t)

omit [NormedSpace ℝ E] in
private def initHolderSet (α a b : ℝ) (hab : a ≤ b) (M : ℝ) (u₀ : E) (β : ℝ) :
    Set C(Icc a b, E) :=
  {u : C(Icc a b, E) |
    (∀ t : Icc a b, u t ∈ closedBall u₀ β) ∧ u ⟨a, left_mem_Icc.mpr hab⟩ = u₀ ∧
    ∀ t s : Icc a b, ‖u t - u s‖ ≤ (2 * M / Real.Gamma (α + 1)) * |t.1 - s.1| ^ α}

omit [NormedSpace ℝ E] in
private lemma initHolderSet_nonemptyBounded {α a b M β : ℝ} (hab : a ≤ b)
    (hα₀ : 0 < α) (hβ : 0 < β) (hM : 0 < M) (u₀ : E) :
    IsNonemptyBounded (initHolderSet α a b hab M u₀ β) := by
  have hG1 : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  refine isNonemptyBounded_iff.mpr ⟨⟨ContinuousMap.const (Icc a b) u₀, ?_⟩, ?_⟩
  · refine ⟨fun _ ↦ mem_closedBall_self hβ.le, rfl, fun t s ↦ ?_⟩
    simp only [ContinuousMap.const_apply, sub_self, norm_zero]
    exact mul_nonneg (div_nonneg (by linarith) hG1.le) (Real.rpow_nonneg (abs_nonneg _) α)
  · refine isBounded_iff_forall_norm_le.mpr ⟨β + ‖u₀‖, fun u hu ↦ ?_⟩
    refine (u.norm_le (by positivity)).mpr fun t ↦ ?_
    have ht := mem_closedBall.mp (hu.1 t); rw [dist_eq_norm] at ht
    exact (norm_le_norm_add_norm_sub' (u t) u₀).trans (by linarith)

omit [NormedSpace ℝ E] in
private lemma isClosed_initHolderSet {α a b M β : ℝ} (hab : a ≤ b) (u₀ : E) :
    IsClosed (initHolderSet α a b hab M u₀ β) := by
  have h1 := isClosed_forall_mem_closedBall (a := a) (b := b) (β := β) u₀
  have h2 : IsClosed {u : C(Icc a b, E) | u ⟨a, left_mem_Icc.mpr hab⟩ = u₀} :=
    isClosed_eq (continuous_eval_const _) continuous_const
  have heq : {u : C(Icc a b, E) |
      ∀ t s : Icc a b, ‖u t - u s‖ ≤ (2 * M / Real.Gamma (α + 1)) * |t.1 - s.1| ^ α} =
      ⋂ (t : Icc a b) (s : Icc a b),
        {u : C(Icc a b, E) | ‖u t - u s‖ ≤ (2 * M / Real.Gamma (α + 1)) * |t.1 - s.1| ^ α} := by
    ext u; simp only [mem_iInter, mem_ofPred_eq]
  have h3 : IsClosed {u : C(Icc a b, E) |
      ∀ t s : Icc a b, ‖u t - u s‖ ≤ (2 * M / Real.Gamma (α + 1)) * |t.1 - s.1| ^ α} := by
    rw [heq]
    exact isClosed_iInter fun t ↦ isClosed_iInter fun s ↦
      isClosed_le ((continuous_eval_const t).sub (continuous_eval_const s)).norm continuous_const
  exact h1.inter (h2.inter h3)

private lemma convex_initHolderSet {α a b M β : ℝ} (hab : a ≤ b) (u₀ : E) :
    Convex ℝ (initHolderSet α a b hab M u₀ β) := by
  intro u hu v hv p q hp hq hpq
  refine ⟨fun t ↦ convex_closedBall u₀ β (hu.1 t) (hv.1 t) hp hq hpq, ?_, fun t s ↦ ?_⟩
  · change p • u ⟨a, left_mem_Icc.mpr hab⟩ + q • v ⟨a, left_mem_Icc.mpr hab⟩ = u₀
    rw [hu.2.1, hv.2.1, ← add_smul, hpq, one_smul]
  · have hsub : (p • u + q • v) t - (p • u + q • v) s = p • (u t - u s) + q • (v t - v s) := by
      simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply]; module
    rw [hsub]
    calc
      ‖p • (u t - u s) + q • (v t - v s)‖
        ≤ p * ‖u t - u s‖ + q * ‖v t - v s‖ := by
          refine (norm_add_le _ _).trans_eq ?_
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg hp, abs_of_nonneg hq]
      _ ≤ p * ((2 * M / Real.Gamma (α + 1)) * |t.1 - s.1| ^ α) +
            q * ((2 * M / Real.Gamma (α + 1)) * |t.1 - s.1| ^ α) :=
        add_le_add (mul_le_mul_of_nonneg_left (hu.2.2 t s) hp)
          (mul_le_mul_of_nonneg_left (hv.2.2 t s) hq)
      _ = (2 * M / Real.Gamma (α + 1)) * |t.1 - s.1| ^ α := by
        linear_combination ((2 * M / Real.Gamma (α + 1)) * |t.1 - s.1| ^ α) * hpq

omit [NormedSpace ℝ E] in
private lemma uniformEquicontinuous_of_subset_initHolderSet {α a b M β : ℝ} (hab : a ≤ b)
    (hα₀ : 0 < α) (hM : 0 < M) {u₀ : E} {Y : Set C(Icc a b, E)}
    (hY : Y ⊆ initHolderSet α a b hab M u₀ β) :
    UniformEquicontinuous (fun (u : Y) (t : Icc a b) ↦ u.1 t) := by
  rw [Metric.uniformEquicontinuous_iff]; intro ε hε
  have hG1 : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  set L : ℝ := 2 * M / Real.Gamma (α + 1)
  have hL_pos : 0 < L := div_pos (by linarith) hG1
  have hL1_pos : 0 < L + 1 := by linarith
  set η : ℝ := (ε / (L + 1)) ^ (1 / α)
  refine ⟨η, Real.rpow_pos_of_pos (div_pos hε hL1_pos) (1 / α), fun t s hts u ↦ ?_⟩
  rw [Subtype.dist_eq, Real.dist_eq] at hts; rw [dist_eq_norm]
  have hrpow : |t.1 - s.1| ^ α ≤ ε / (L + 1) :=
    calc
      |t.1 - s.1| ^ α ≤ η ^ α := Real.rpow_le_rpow (abs_nonneg _) hts.le hα₀.le
      _ = (ε / (L + 1)) ^ (1 / α * α) := (Real.rpow_mul (div_pos hε hL1_pos).le (1 / α) α).symm
      _ = ε / (L + 1) := by rw [one_div_mul_cancel hα₀.ne', Real.rpow_one]
  exact (((hY u.2).2.2 t s).trans (mul_le_mul_of_nonneg_left hrpow hL_pos.le)).trans_lt
    ((mul_lt_mul_of_pos_right (lt_add_one L) (div_pos hε hL1_pos)).trans_eq
      (mul_div_cancel₀ ε hL1_pos.ne'))

private lemma volterraOp_mapsTo_initHolderSet {α a b M β : ℝ} (hab : a ≤ b)
    (hα₀ : 0 < α) (hα₁ : α < 1) (hβ : 0 < β) (hM : 0 < M)
    (hM_step : M * (b - a) ^ α / Real.Gamma (α + 1) ≤ β)
    {f : ℝ × E → E} {u₀ : E}
    (hf_cont : ContinuousOn f (Icc a b ×ˢ closedBall u₀ β))
    (hf_bdd : ∀ s ∈ Icc a b, ∀ x ∈ closedBall u₀ β, ‖f (s, x)‖ ≤ M) :
    MapsTo (volterraOp hab hα₀ hβ hf_cont)
      (initHolderSet α a b hab M u₀ β) (initHolderSet α a b hab M u₀ β) := fun u hu ↦
  ⟨fun t ↦ mem_closedBall.mpr ((dist_eq_norm _ _).trans_le
      ((norm_volterraOp_sub_le hab hα₀ hM hβ hf_cont hf_bdd hu.1 t).trans hM_step)),
    by rw [volterraOp_apply_rl_of_mem_closedBall hab hα₀ hβ hf_cont hu.1
        ⟨a, left_mem_Icc.mpr hab⟩, riemannLiouvilleIntegral_same, add_zero],
    volterraOp_holder_estimate hab hα₀ hα₁ hM hβ hf_cont hf_bdd hu.1⟩

end VolterraOperator

/-! ### Local Existence under Kamke Non-Compactness Comparison -/

section KamkeExistence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private lemma exists_uniform_limit_slice_measure {a b : ℝ} (hab : a ≤ b)
    {μ : Set E → ℝ} (hμ : IsSublinearMNC μ)
    {X : ℕ → Set C(Icc a b, E)} (hX_anti : Antitone X)
    (hX_bdd : ∀ k, IsNonemptyBounded (X k))
    (hX_equi : ∀ k, UniformEquicontinuous (fun (u : X k) (t : Icc a b) ↦ u.1 t)) :
    ∃ (v : ℕ → C(Icc a b, ℝ)) (v_inf : C(Icc a b, ℝ)),
      (∀ k t, v k t = μ (evalSlice (X k) t)) ∧ (∀ t, 0 ≤ v_inf t) ∧
      (∀ k t, v_inf t ≤ v k t) ∧ Tendsto v atTop (𝓝 v_inf) := by
  let v : ℕ → C(Icc a b, ℝ) := fun k ↦
    ⟨fun t ↦ μ (evalSlice (X k) t), continuous_measure_evalSlice hμ hab (hX_bdd k) (hX_equi k)⟩
  have hv_nn : ∀ k (t : Icc a b), 0 ≤ v k t := fun k t ↦ hμ.nonneg ((hX_bdd k).evalSlice t)
  have hv_anti : ∀ {i j : ℕ}, i ≤ j → ∀ t : Icc a b, v j t ≤ v i t := fun hij t ↦
    hμ.mono ((hX_bdd _).evalSlice t) ((hX_bdd _).evalSlice t) (image_mono (hX_anti hij))
  have hv_bdd : IsBounded (range v) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨‖v 0‖, ?_⟩; rintro _ ⟨k, rfl⟩
    refine ((v k).norm_le (norm_nonneg (v 0))).mpr fun t ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hv_nn k t)]
    exact (hv_anti (Nat.zero_le k) t).trans
      ((Real.le_norm_self _).trans (ContinuousMap.norm_coe_le_norm (v 0) t))
  have hv_equi : UniformEquicontinuous (fun (g : range v) (t : Icc a b) ↦ g.1 t) := by
    rw [Metric.uniformEquicontinuous_iff]; intro ε hε
    have hmod0 := tendsto_modulusSup_zero_of_uniformEquicontinuous hab (hX_bdd 0) (hX_equi 0)
    rw [Metric.tendsto_nhdsWithin_nhds] at hmod0
    set C_ball : ℝ := μ (closedBall (0 : E) 1) + 1
    have hC_pos : 0 < C_ball := by
      have := hμ.nonneg (isNonemptyBounded_closedBall (0 : E) zero_le_one)
      dsimp only [C_ball]; linarith
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hmod0 (ε / C_ball) (div_pos hε hC_pos)
    refine ⟨δ₀, hδ₀_pos, fun t s hts g ↦ ?_⟩
    obtain ⟨k, hk⟩ := g.2; rw [← hk, Real.dist_eq]
    rcases eq_or_lt_of_le (abs_nonneg (t.1 - s.1)) with h0 | hpos
    · rw [Subtype.ext (sub_eq_zero.mp (abs_eq_zero.mp h0.symm)), sub_self, abs_zero]; exact hε
    · have hts_lt : |t.1 - s.1| < δ₀ := by rwa [Subtype.dist_eq, Real.dist_eq] at hts
      have hmod_lt : modulusSup (X 0) |t.1 - s.1| < ε / C_ball := by
        have h1 := hδ₀ hpos (by simpa only [Real.dist_eq, sub_zero, abs_of_pos hpos] using hts_lt)
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (modulusSup_nonneg _ _)] at h1
      have hmod_k_le : modulusSup (X k) |t.1 - s.1| ≤ modulusSup (X 0) |t.1 - s.1| :=
        modulusSup_mono_left hab (hX_bdd k).1 (hX_bdd 0).2 (hX_anti (Nat.zero_le k)) hpos.le
      calc
        |v k t - v k s|
          ≤ μ (closedBall (0 : E) 1) * modulusSup (X k) |t.1 - s.1| :=
            abs_sub_measure_evalSlice_le hμ (hX_bdd k) t s
        _ ≤ C_ball * modulusSup (X 0) |t.1 - s.1| :=
            mul_le_mul (by dsimp only [C_ball]; linarith) hmod_k_le
              (modulusSup_nonneg _ _) hC_pos.le
        _ < C_ball * (ε / C_ball) := mul_lt_mul_of_pos_left hmod_lt hC_pos
        _ = ε := mul_div_cancel₀ ε hC_pos.ne'
  have hcomp : IsCompact (closure (range v)) :=
    (isCompact_closure_iff_isBounded_and_uniformEquicontinuous (range v)).mpr ⟨hv_bdd, hv_equi⟩
  obtain ⟨v_inf, -, φ, hφ, hsubseq⟩ :=
    hcomp.tendsto_subseq fun k ↦ subset_closure (mem_range_self k)
  have hv_inf_le : ∀ k (t : Icc a b), v_inf t ≤ v k t := fun k t ↦ by
    refine le_of_tendsto (((continuous_eval_const t).tendsto v_inf).comp hsubseq) ?_
    filter_upwards [eventually_ge_atTop k] with m hm
    exact hv_anti (hm.trans (hφ.id_le m)) t
  have hv_inf_nn : ∀ t : Icc a b, 0 ≤ v_inf t := fun t ↦
    ge_of_tendsto' (((continuous_eval_const t).tendsto v_inf).comp hsubseq) fun m ↦ hv_nn (φ m) t
  have hv_lim : Tendsto v atTop (𝓝 v_inf) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨m₀, hm₀⟩ := Metric.tendsto_atTop.mp hsubseq (ε / 2) (half_pos hε)
    have hm₀_lt := hm₀ m₀ le_rfl; rw [Function.comp_apply, dist_eq_norm] at hm₀_lt
    refine ⟨φ m₀, fun k hk ↦ ?_⟩
    rw [dist_eq_norm]
    have hle_norm : ‖v k - v_inf‖ ≤ ‖v (φ m₀) - v_inf‖ := by
      refine ((v k - v_inf).norm_le (norm_nonneg _)).mpr fun t ↦ ?_
      have hlo : 0 ≤ v k t - v_inf t := sub_nonneg.mpr (hv_inf_le k t)
      have hhi : v k t - v_inf t ≤ v (φ m₀) t - v_inf t := sub_le_sub_right (hv_anti hk t) _
      rw [ContinuousMap.sub_apply, Real.norm_eq_abs, abs_of_nonneg hlo]
      exact hhi.trans
        ((Real.le_norm_self _).trans (ContinuousMap.norm_coe_le_norm (v (φ m₀) - v_inf) t))
    exact (hle_norm.trans_lt hm₀_lt).trans (half_lt_self hε)
  exact ⟨v, v_inf, fun _ _ ↦ rfl, hv_inf_nn, hv_inf_le, hv_lim⟩

omit [CompleteSpace E] in
private lemma uniformEquicontinuous_nemytskii_image {a b M β : ℝ} (hM : 0 < M) (hβ : 0 < β)
    {f : ℝ × E → E} {u₀ : E}
    (hf_uc : UniformContinuousOn f (Icc a b ×ˢ closedBall u₀ β))
    (hf_bdd : ∀ s ∈ Icc a b, ∀ x ∈ closedBall u₀ β, ‖f (s, x)‖ ≤ M)
    {Y : Set C(Icc a b, E)} (hY_bdd : IsNonemptyBounded Y)
    (hY_ball : ∀ u ∈ Y, ∀ t : Icc a b, u t ∈ closedBall u₀ β)
    (hY_equi : UniformEquicontinuous (fun (u : Y) (t : Icc a b) ↦ u.1 t)) :
    IsNonemptyBounded (nemytskiiOp hβ hf_uc.continuousOn '' Y) ∧
      UniformEquicontinuous
        (fun (g : nemytskiiOp hβ hf_uc.continuousOn '' Y) (t : Icc a b) ↦ g.1 t) := by
  refine ⟨isNonemptyBounded_iff.mpr ⟨hY_bdd.1.image _, ?_⟩, ?_⟩
  · refine isBounded_iff_forall_norm_le.mpr ⟨M, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    refine ((nemytskiiOp hβ hf_uc.continuousOn u).norm_le hM.le).mpr fun t ↦ ?_
    rw [nemytskiiOp_apply_of_mem hβ hf_uc.continuousOn (hY_ball u hu) t]
    exact hf_bdd t.1 t.2 (u t) (hY_ball u hu t)
  · rw [Metric.uniformEquicontinuous_iff]
    intro ε hε
    obtain ⟨η₁, hη₁_pos, hη₁⟩ := Metric.uniformContinuousOn_iff.mp hf_uc ε hε
    obtain ⟨η₂, hη₂_pos, hη₂⟩ := Metric.uniformEquicontinuous_iff.mp hY_equi η₁ hη₁_pos
    refine ⟨min η₁ η₂, lt_min hη₁_pos hη₂_pos, fun t s hts g ↦ ?_⟩
    obtain ⟨u, huY, hgu⟩ := g.2
    rw [← hgu, nemytskiiOp_apply_of_mem hβ hf_uc.continuousOn (hY_ball u huY) t,
      nemytskiiOp_apply_of_mem hβ hf_uc.continuousOn (hY_ball u huY) s]
    refine hη₁ (t.1, u t) ⟨t.2, hY_ball u huY t⟩ (s.1, u s) ⟨s.2, hY_ball u huY s⟩ ?_
    rw [Prod.dist_eq]
    exact max_lt (hts.trans_le (min_le_left _ _))
      (hη₂ t s (hts.trans_le (min_le_right _ _)) ⟨u, huY⟩)

private lemma kamke_volterra_ineq_step {α a b M β : ℝ} (hab : a ≤ b)
    (hα₀ : 0 < α) (hβ : 0 < β) (hM : 0 < M)
    {w : ℝ × ℝ → ℝ} (hw : IsKamkeFunction α a b w)
    {μ : Set E → ℝ} (hμ : IsSublinearMNC μ) (hsing : HasSingletonProperty μ)
    {f : ℝ × E → E} {u₀ : E}
    (hf_uc : UniformContinuousOn f (Icc a b ×ˢ closedBall u₀ β))
    (hf_bdd : ∀ s ∈ Icc a b, ∀ x ∈ closedBall u₀ β, ‖f (s, x)‖ ≤ M)
    (hf_mnc : ∀ s ∈ Icc a b, ∀ Z : Set E, Z.Nonempty →
      Z ⊆ closedBall u₀ β → μ ((fun x ↦ f (s, x)) '' Z) ≤ w (s, μ Z))
    {Y : Set C(Icc a b, E)} (hY_bdd : IsNonemptyBounded Y)
    (hY_ball : ∀ u ∈ Y, ∀ t : Icc a b, u t ∈ closedBall u₀ β)
    (hY_equi : UniformEquicontinuous (fun (u : Y) (t : Icc a b) ↦ u.1 t))
    (hFY_bdd : IsNonemptyBounded (volterraOp hab hα₀ hβ hf_uc.continuousOn '' Y))
    (t : Icc a b) :
    μ (evalSlice (closure (convexHull ℝ
        (volterraOp hab hα₀ hβ hf_uc.continuousOn '' Y))) t) ≤
      (Real.Gamma α)⁻¹ * ∫ s in Ioo a t.1, (t.1 - s) ^ (α - 1) *
        w (s, IccExtend hab (fun τ : Icc a b ↦ μ (evalSlice Y τ)) s) := by
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα₀
  set F_op := volterraOp hab hα₀ hβ hf_uc.continuousOn
  set N_op := nemytskiiOp hβ hf_uc.continuousOn
  set H : Set C(Icc a b, E) := N_op '' Y
  obtain ⟨hH_bdd, hH_equi⟩ :=
    uniformEquicontinuous_nemytskii_image hM hβ hf_uc hf_bdd hY_bdd hY_ball hY_equi
  let ev_lin : C(Icc a b, E) →ₗ[ℝ] E :=
    { toFun := fun u ↦ u t, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hsub_cl : evalSlice (closure (convexHull ℝ (F_op '' Y))) t ⊆
      closure (convexHull ℝ (evalSlice (F_op '' Y) t)) := by
    have h1 : evalSlice (closure (convexHull ℝ (F_op '' Y))) t ⊆
        closure (evalSlice (convexHull ℝ (F_op '' Y)) t) :=
      image_closure_subset_closure_image (continuous_eval_const t)
    rwa [show evalSlice (convexHull ℝ (F_op '' Y)) t = convexHull ℝ (evalSlice (F_op '' Y) t) from
      ev_lin.image_convexHull (F_op '' Y)] at h1
  have hstep1 : μ (evalSlice (closure (convexHull ℝ (F_op '' Y))) t) ≤
      μ (evalSlice (F_op '' Y) t) := by
    have h1 := hμ.mono ((hFY_bdd.convexHull.closure).evalSlice t)
      (hFY_bdd.evalSlice t).convexHull.closure hsub_cl
    rwa [hμ.map_closure (hFY_bdd.evalSlice t).convexHull,
      hμ.map_convexHull (hFY_bdd.evalSlice t)] at h1
  let T_int : C(Icc a b, E) → E := fun g ↦
    ∫ s in Ioo a t.1, (t.1 - s) ^ (α - 1) • IccExtend hab g s
  have hT_bdd : IsNonemptyBounded (T_int '' H) := by
    refine isNonemptyBounded_iff.mpr ⟨hH_bdd.1.image T_int, isBounded_iff_forall_norm_le.mpr
      ⟨Real.Gamma α * (M * (b - a) ^ α / Real.Gamma (α + 1)), ?_⟩⟩
    rintro _ ⟨g, ⟨u, huY, rfl⟩, rfl⟩
    have hEq : T_int (N_op u) =
        Real.Gamma α • riemannLiouvilleIntegral α a (IccExtend hab (N_op u)) t.1 := by
      rw [rlIntegral_eq_inv_gamma_smul, smul_smul, mul_inv_cancel₀ hG.ne', one_smul]
    rw [hEq, norm_smul, Real.norm_eq_abs, abs_of_pos hG]
    refine mul_le_mul_of_nonneg_left ?_ hG.le
    have hrl := norm_riemannLiouvilleIntegral_le (f := IccExtend hab (N_op u)) (M := M)
      hα₀ t.2.1 fun s hs ↦ by
        have hs_ab : s ∈ Icc a b := ⟨hs.1.le, hs.2.le.trans t.2.2⟩
        rw [iccExtend_nemytskiiOp_of_mem hab hβ hf_uc.continuousOn (hY_ball u huY) hs_ab,
          IccExtend_of_mem hab u hs_ab]
        exact hf_bdd s hs_ab (u ⟨s, hs_ab⟩) (hY_ball u huY ⟨s, hs_ab⟩)
    have hG1 : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
    exact hrl.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (sub_nonneg.mpr t.2.1) (sub_le_sub_right t.2.2 a) hα₀.le) hM.le)
      hG1.le)
  have hslice_eq : evalSlice (F_op '' Y) t = {u₀} + (Real.Gamma α)⁻¹ • (T_int '' H) := by
    ext y
    simp only [evalSlice_def, H, mem_image, Set.mem_add, mem_singleton_iff, exists_eq_left,
      Set.mem_smul_set]
    constructor
    · rintro ⟨_, ⟨u, huY, rfl⟩, rfl⟩
      refine ⟨(Real.Gamma α)⁻¹ • T_int (N_op u),
        ⟨T_int (N_op u), ⟨N_op u, ⟨u, huY, rfl⟩, rfl⟩, rfl⟩, ?_⟩
      change u₀ + (Real.Gamma α)⁻¹ • T_int (N_op u) = u₀ + rlIntegralMap α a b hab hα₀.le (N_op u) t
      rw [rlIntegralMap_apply, unitalRiemannLiouvilleIntegral_of_pos hα₀,
        rlIntegral_eq_inv_gamma_smul]
    · rintro ⟨_, ⟨_, ⟨_, ⟨u, huY, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      refine ⟨F_op u, ⟨u, huY, rfl⟩, ?_⟩
      change u₀ + rlIntegralMap α a b hab hα₀.le (N_op u) t = u₀ + (Real.Gamma α)⁻¹ • T_int (N_op u)
      rw [rlIntegralMap_apply, unitalRiemannLiouvilleIntegral_of_pos hα₀,
        rlIntegral_eq_inv_gamma_smul]
  have hstep2 : μ (evalSlice (F_op '' Y) t) ≤
      (Real.Gamma α)⁻¹ * ∫ s in Ioo a t.1, (t.1 - s) ^ (α - 1) *
        μ ((fun g : C(Icc a b, E) ↦ IccExtend hab g s) '' H) := by
    rw [hslice_eq, hμ.map_singleton_add hsing u₀ (hT_bdd.smul (Real.Gamma α)⁻¹),
      hμ.map_smul (Real.Gamma α)⁻¹ hT_bdd, abs_of_pos (inv_pos.mpr hG)]
    exact mul_le_mul_of_nonneg_left
      (measure_singularKernel_integral_le hμ hα₀ hab hH_bdd hH_equi t.2) (inv_nonneg.mpr hG.le)
  have hφ_cont : ContinuousOn
      (fun s : ℝ ↦ μ ((fun g : C(Icc a b, E) ↦ IccExtend hab g s) '' H)) (Icc a t.1) := by
    have hc : ContinuousOn
        (fun s : ℝ ↦ μ ((fun g : C(Icc a b, E) ↦ IccExtend hab g s) '' H)) (Icc a b) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (continuous_measure_evalSlice hμ hab hH_bdd hH_equi).congr fun s ↦ by
        simp [H, N_op, evalSlice_def, IccExtend_of_mem hab _ s.2]
    exact hc.mono (Icc_subset_Icc_right t.2.2)
  let vY : C(Icc a b, ℝ) :=
    ⟨fun τ ↦ μ (evalSlice Y τ), continuous_measure_evalSlice hμ hab hY_bdd hY_equi⟩
  have hw_cont : ContinuousOn
      (fun s : ℝ ↦ w (s, IccExtend hab (fun τ : Icc a b ↦ μ (evalSlice Y τ)) s)) (Icc a t.1) := by
    refine hw.continuousOn.comp
      (continuousOn_id.prodMk ((continuous_IccExtend_iff.mpr vY.continuous).continuousOn.mono
        (Icc_subset_Icc_right t.2.2))) fun s hs ↦ ?_
    have hs_ab : s ∈ Icc a b := ⟨hs.1, hs.2.trans t.2.2⟩
    refine ⟨hs_ab, ?_⟩
    change 0 ≤ IccExtend hab (fun τ : Icc a b ↦ μ (evalSlice Y τ)) s
    rw [IccExtend_of_mem hab _ hs_ab]; exact hμ.nonneg (hY_bdd.evalSlice ⟨s, hs_ab⟩)
  have hint_le :
      (∫ s in Ioo a t.1, (t.1 - s) ^ (α - 1) *
          μ ((fun g : C(Icc a b, E) ↦ IccExtend hab g s) '' H)) ≤
        ∫ s in Ioo a t.1, (t.1 - s) ^ (α - 1) *
          w (s, IccExtend hab (fun τ : Icc a b ↦ μ (evalSlice Y τ)) s) := by
    refine setIntegral_mono_on (integrableOn_sub_rpow_mul_of_continuousOn hα₀ hφ_cont)
      (integrableOn_sub_rpow_mul_of_continuousOn hα₀ hw_cont) measurableSet_Ioo fun s hs ↦ ?_
    have hs_ab : s ∈ Icc a b := ⟨hs.1.le, hs.2.le.trans t.2.2⟩
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _).le
    have himg_eq : ((fun g : C(Icc a b, E) ↦ IccExtend hab g s) '' H) =
        (fun x ↦ f (s, x)) '' evalSlice Y ⟨s, hs_ab⟩ := by
      ext z; simp only [H, evalSlice_def, mem_image]
      exact ⟨fun ⟨_, ⟨u, huY, rfl⟩, h⟩ ↦ ⟨u ⟨s, hs_ab⟩, ⟨u, huY, rfl⟩,
          (iccExtend_nemytskiiOp_of_mem hab hβ hf_uc.continuousOn (hY_ball u huY) hs_ab).symm.trans
            h |>.symm.trans (by rw [IccExtend_of_mem hab u hs_ab]) |>.symm⟩,
        fun ⟨_, ⟨u, huY, rfl⟩, h⟩ ↦ ⟨N_op u, ⟨u, huY, rfl⟩,
          (iccExtend_nemytskiiOp_of_mem hab hβ hf_uc.continuousOn (hY_ball u huY) hs_ab).trans
            (by rw [IccExtend_of_mem hab u hs_ab, h])⟩⟩
    rw [himg_eq, IccExtend_of_mem hab _ hs_ab]
    refine hf_mnc s hs_ab (evalSlice Y ⟨s, hs_ab⟩) (hY_bdd.evalSlice ⟨s, hs_ab⟩).1 ?_
    rintro _ ⟨u, huY, rfl⟩; exact hY_ball u huY ⟨s, hs_ab⟩
  exact hstep1.trans (hstep2.trans (mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hG.le)))

private lemma continuousOn_kamke_iccExtend {α a b t : ℝ} (hab : a ≤ b) (ht : t ∈ Icc a b)
    {w : ℝ × ℝ → ℝ} (hw : IsKamkeFunction α a b w)
    (u : C(Icc a b, ℝ)) (hu_nn : ∀ s : Icc a b, 0 ≤ u s) :
    ContinuousOn (fun s : ℝ ↦ w (s, IccExtend hab u s)) (Icc a t) := by
  refine hw.continuousOn.comp
    (continuousOn_id.prodMk ((continuous_IccExtend_iff.mpr u.continuous).continuousOn.mono
      (Icc_subset_Icc_right ht.2))) fun s hs ↦ ?_
  have hs_ab : s ∈ Icc a b := ⟨hs.1, hs.2.trans ht.2⟩
  exact ⟨hs_ab, by rw [mem_Ici, IccExtend_of_mem hab u hs_ab]; exact hu_nn ⟨s, hs_ab⟩⟩

private lemma kamke_volterra_ineq_limit {α a b : ℝ} (hab : a ≤ b) (hα₀ : 0 < α)
    {w : ℝ × ℝ → ℝ} (hw : IsKamkeFunction α a b w)
    {v : ℕ → C(Icc a b, ℝ)} {v_inf : C(Icc a b, ℝ)}
    (hv_nn : ∀ k (t : Icc a b), 0 ≤ v k t) (hv_le_zero : ∀ k (t : Icc a b), v k t ≤ v 0 t)
    (hv_inf_nn : ∀ t : Icc a b, 0 ≤ v_inf t) (hv_inf_le : ∀ k (t : Icc a b), v_inf t ≤ v k t)
    (hv_lim : Tendsto v atTop (𝓝 v_inf))
    (hstep : ∀ k (t : Icc a b), v (k + 1) t ≤ (Real.Gamma α)⁻¹ *
        ∫ s in Ioo a t.1, (t.1 - s) ^ (α - 1) * w (s, IccExtend hab (v k) s)) :
    ∀ t ∈ Icc a b, IccExtend hab v_inf t ≤ (Real.Gamma α)⁻¹ *
        ∫ s in Ioo a t, (t - s) ^ (α - 1) * w (s, IccExtend hab v_inf s) := by
  intro t ht
  rw [IccExtend_of_mem hab v_inf ht]
  let t₀ : Icc a b := ⟨t, ht⟩
  let rect : Set (ℝ × ℝ) := Icc a b ×ˢ Icc 0 ‖v 0‖
  have hw_uc : UniformContinuousOn w rect :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (hw.continuousOn.mono (Set.prod_mono Subset.rfl Icc_subset_Ici_self))
  have hlhs : Tendsto (fun k ↦ v (k + 1) t₀) atTop (𝓝 (v_inf t₀)) :=
    ((continuous_eval_const t₀).tendsto v_inf).comp (hv_lim.comp (tendsto_add_atTop_nat 1))
  have hrhs : Tendsto (fun k ↦ (Real.Gamma α)⁻¹ *
      ∫ s in Ioo a t, (t - s) ^ (α - 1) * w (s, IccExtend hab (v k) s)) atTop
      (𝓝 ((Real.Gamma α)⁻¹ *
        ∫ s in Ioo a t, (t - s) ^ (α - 1) * w (s, IccExtend hab v_inf s))) := by
    refine Tendsto.const_mul (Real.Gamma α)⁻¹ ?_
    rw [Metric.tendsto_atTop]
    intro ε hε
    set A : ℝ := (t - a) ^ α / α + 1
    have hA_pos : 0 < A := by
      have : 0 ≤ (t - a) ^ α / α := div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht.1) α) hα₀.le
      dsimp only [A]; linarith
    obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuousOn_iff.mp hw_uc (ε / A) (div_pos hε hA_pos)
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hv_lim η hη_pos
    refine ⟨K, fun k hk ↦ ?_⟩
    have hint_k := integrableOn_sub_rpow_mul_of_continuousOn hα₀
      (continuousOn_kamke_iccExtend hab ht hw (v k) (hv_nn k))
    have hint_inf := integrableOn_sub_rpow_mul_of_continuousOn hα₀
      (continuousOn_kamke_iccExtend hab ht hw v_inf hv_inf_nn)
    have hker := integrableOn_sub_rpow_Ioo_local hα₀ ht.1
    rw [Real.dist_eq, ← integral_sub hint_k hint_inf, ← Real.norm_eq_abs]
    have hbnd :
        ‖∫ s in Ioo a t, ((t - s) ^ (α - 1) * w (s, IccExtend hab (v k) s) -
            (t - s) ^ (α - 1) * w (s, IccExtend hab v_inf s))‖ ≤ ((t - a) ^ α / α) * (ε / A) := by
      refine (norm_integral_le_of_norm_le (hker.mul_const (ε / A)) ?_).trans_eq ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hs_ab : s ∈ Icc a b := ⟨hs.1.le, hs.2.le.trans ht.2⟩
        rw [← mul_sub, Real.norm_eq_abs, abs_mul,
          abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _),
          IccExtend_of_mem hab (v k) hs_ab, IccExtend_of_mem hab v_inf hs_ab]
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _).le
        have hbn : v 0 ⟨s, hs_ab⟩ ≤ ‖v 0‖ :=
          (Real.le_norm_self _).trans (ContinuousMap.norm_coe_le_norm (v 0) ⟨s, hs_ab⟩)
        have hmem_k : (s, v k ⟨s, hs_ab⟩) ∈ rect :=
          ⟨hs_ab, hv_nn k ⟨s, hs_ab⟩, (hv_le_zero k ⟨s, hs_ab⟩).trans hbn⟩
        have hmem_inf : (s, v_inf ⟨s, hs_ab⟩) ∈ rect :=
          ⟨hs_ab, hv_inf_nn ⟨s, hs_ab⟩, (hv_inf_le 0 ⟨s, hs_ab⟩).trans hbn⟩
        have hdist_p : dist (s, v k ⟨s, hs_ab⟩) (s, v_inf ⟨s, hs_ab⟩) < η := by
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
          exact (ContinuousMap.dist_apply_le_dist (⟨s, hs_ab⟩ : Icc a b)).trans_lt (hK k hk)
        have hw_lt := hη _ hmem_k _ hmem_inf hdist_p
        rw [Real.dist_eq] at hw_lt; exact hw_lt.le
      · rw [integral_mul_const, integral_sub_rpow_Ioo_local hα₀ ht.1]
    exact (hbnd.trans_lt
      (mul_lt_mul_of_pos_right (by dsimp only [A]; linarith) (div_pos hε hA_pos))).trans_eq
      (mul_div_cancel₀ ε hA_pos.ne')
  exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun k ↦ hstep k t₀)

private lemma tendsto_slice_measure_one_div_rpow {α a b M β : ℝ} (hab : a < b)
    (hα₀ : 0 < α) (hβ : 0 < β) (hM : 0 < M)
    {μ : Set E → ℝ} (hμ : IsSublinearMNC μ) (hsing : HasSingletonProperty μ)
    {f : ℝ × E → E} {u₀ : E}
    (hf_uc : UniformContinuousOn f (Icc a b ×ˢ closedBall u₀ β))
    (hFX₀_bdd : IsNonemptyBounded
      (volterraOp hab.le hα₀ hβ hf_uc.continuousOn '' initHolderSet α a b hab.le M u₀ β)) :
    Tendsto
      (fun t : ℝ ↦
        IccExtend hab.le
          (fun s : Icc a b ↦
            μ (evalSlice (closure (convexHull ℝ
              (volterraOp hab.le hα₀ hβ hf_uc.continuousOn ''
                initHolderSet α a b hab.le M u₀ β))) s)) t / (t - a) ^ α)
      (𝓝[Ioc a b] a) (𝓝 0) := by
  set X₀ := initHolderSet α a b hab.le M u₀ β
  set F_op := volterraOp hab.le hα₀ hβ hf_uc.continuousOn
  set X₁ := closure (convexHull ℝ (F_op '' X₀))
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα₀
  have hG1 : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hB1_bdd := isNonemptyBounded_closedBall (0 : E) zero_le_one
  set C_ball : ℝ := μ (closedBall (0 : E) 1) + 1
  have hC_pos : 0 < C_ball := by have := hμ.nonneg hB1_bdd; dsimp only [C_ball]; linarith
  set L_hold : ℝ := 2 * M / Real.Gamma (α + 1)
  have hL_pos : 0 < L_hold := div_pos (by linarith) hG1
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  set ε' : ℝ := ε * Real.Gamma (α + 1) / (2 * C_ball)
  have hε'_pos : 0 < ε' := div_pos (mul_pos hε hG1) (by positivity)
  obtain ⟨η₁, hη₁_pos, hη₁⟩ := Metric.uniformContinuousOn_iff.mp hf_uc ε' hε'_pos
  set δ₁ : ℝ := min η₁ ((η₁ / (L_hold + 1)) ^ (1 / α))
  refine ⟨δ₁, lt_min hη₁_pos (Real.rpow_pos_of_pos (div_pos hη₁_pos (by linarith)) (1 / α)),
    fun t ht_ioc ht_dist ↦ ?_⟩
  have hat : a < t := ht_ioc.1
  have ht_ab : t ∈ Icc a b := ⟨hat.le, ht_ioc.2⟩
  let t_sub : Icc a b := ⟨t, ht_ab⟩
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hat)] at ht_dist
  rw [IccExtend_of_mem hab.le _ ht_ab]
  have hv1_nn : 0 ≤ μ (evalSlice X₁ t_sub) :=
    hμ.nonneg ((hFX₀_bdd.convexHull.closure).evalSlice t_sub)
  have hta_rpow_pos : 0 < (t - a) ^ α := Real.rpow_pos_of_pos (sub_pos.mpr hat) α
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hv1_nn hta_rpow_pos.le)]
  set y_t : E := u₀ + ((t - a) ^ α / Real.Gamma (α + 1)) • f (a, u₀)
  set r_t : ℝ := ((t - a) ^ α / Real.Gamma (α + 1)) * ε'
  have hr_t_pos : 0 < r_t := mul_pos (div_pos hta_rpow_pos hG1) hε'_pos
  have hFX₀_in_ball : evalSlice (F_op '' X₀) t_sub ⊆ closedBall y_t r_t := by
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    dsimp only
    let g_u : ℝ → E := fun s ↦ f (s, IccExtend hab.le u s)
    have hg_u_cont : ContinuousOn g_u (Icc a b) :=
      continuousOn_comp_iccExtend hab.le hf_uc.continuousOn hu.1
    have hg_u_ball : g_u '' Icc a t ⊆ closedBall (f (a, u₀)) ε' := by
      rintro _ ⟨s, hs_at, rfl⟩
      have hs_ab : s ∈ Icc a b := ⟨hs_at.1, hs_at.2.trans ht_ioc.2⟩
      rw [mem_closedBall]
      refine (hη₁ (s, IccExtend hab.le u s)
        ⟨hs_ab, by simpa only [IccExtend_of_mem hab.le u hs_ab] using hu.1 ⟨s, hs_ab⟩⟩
        (a, u₀) ⟨left_mem_Icc.mpr hab.le, mem_closedBall_self hβ.le⟩ ?_).le
      rw [Prod.dist_eq]
      refine max_lt ?_ ?_
      · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs_at.1)]
        exact (sub_le_sub_right hs_at.2 a).trans_lt (ht_dist.trans_le (min_le_left _ _))
      · rw [IccExtend_of_mem hab.le u hs_ab, ← hu.2.1, dist_eq_norm]
        have hsa_le : |s - a| ≤ (η₁ / (L_hold + 1)) ^ (1 / α) := by
          rw [abs_of_nonneg (sub_nonneg.mpr hs_at.1)]
          exact (sub_le_sub_right hs_at.2 a).trans (ht_dist.le.trans (min_le_right _ _))
        have hrpow_le : |s - a| ^ α ≤ η₁ / (L_hold + 1) :=
          calc
            |s - a| ^ α ≤ ((η₁ / (L_hold + 1)) ^ (1 / α)) ^ α :=
              Real.rpow_le_rpow (abs_nonneg _) hsa_le hα₀.le
            _ = (η₁ / (L_hold + 1)) ^ (1 / α * α) :=
              (Real.rpow_mul (div_pos hη₁_pos (by linarith)).le (1 / α) α).symm
            _ = η₁ / (L_hold + 1) := by rw [one_div_mul_cancel hα₀.ne', Real.rpow_one]
        calc
          ‖u ⟨s, hs_ab⟩ - u ⟨a, left_mem_Icc.mpr hab.le⟩‖
            ≤ L_hold * |s - a| ^ α := hu.2.2 ⟨s, hs_ab⟩ ⟨a, left_mem_Icc.mpr hab.le⟩
          _ ≤ L_hold * (η₁ / (L_hold + 1)) := mul_le_mul_of_nonneg_left hrpow_le hL_pos.le
          _ < (L_hold + 1) * (η₁ / (L_hold + 1)) :=
            mul_lt_mul_of_pos_right (lt_add_one L_hold) (div_pos hη₁_pos (by linarith))
          _ = η₁ := mul_div_cancel₀ η₁ (by linarith)
    set z_u : E :=
      (∫ s in Ioo a t, (t - s) ^ (α - 1))⁻¹ • (∫ s in Ioo a t, (t - s) ^ (α - 1) • g_u s)
    have hz_ball : z_u ∈ closedBall (f (a, u₀)) ε' :=
      closure_minimal (convexHull_min hg_u_ball (convex_closedBall _ _)) isClosed_closedBall
        (singularKernel_average_mem_closure_convexHull_of_continuousOn hα₀ hg_u_cont ht_ioc)
    have hA_eq : (∫ s in Ioo a t, (t - s) ^ (α - 1)) = (t - a) ^ α / α :=
      integral_sub_rpow_Ioo_local hα₀ hat.le
    have hFu_eq : F_op u t_sub = u₀ + ((t - a) ^ α / Real.Gamma (α + 1)) • z_u := by
      rw [volterraOp_apply_rl_of_mem_closedBall hab.le hα₀ hβ hf_uc.continuousOn hu.1 t_sub,
        rlIntegral_eq_inv_gamma_smul]
      congr 1
      dsimp only [z_u, t_sub, g_u]
      rw [smul_smul, hA_eq, Real.Gamma_add_one hα₀.ne']
      congr 1
      field_simp [hα₀.ne', hG.ne', hta_rpow_pos.ne']
    rw [hFu_eq, mem_closedBall, dist_eq_norm]
    dsimp only [y_t, r_t]
    rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hta_rpow_pos hG1)]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [mem_closedBall, dist_eq_norm] using hz_ball) (div_pos hta_rpow_pos hG1).le
  let ev_t : C(Icc a b, E) →ₗ[ℝ] E :=
    { toFun := fun u ↦ u t_sub, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hX₁_in_ball : evalSlice X₁ t_sub ⊆ closedBall y_t r_t := by
    have h1 : evalSlice X₁ t_sub ⊆ closure (evalSlice (convexHull ℝ (F_op '' X₀)) t_sub) :=
      image_closure_subset_closure_image (continuous_eval_const t_sub)
    rw [show evalSlice (convexHull ℝ (F_op '' X₀)) t_sub =
      convexHull ℝ (evalSlice (F_op '' X₀) t_sub) from ev_t.image_convexHull _] at h1
    exact h1.trans (closure_minimal (convexHull_min hFX₀_in_ball (convex_closedBall _ _))
      isClosed_closedBall)
  have hball_decomp : closedBall y_t r_t ⊆ {y_t} + r_t • closedBall (0 : E) 1 := fun x hx ↦ by
    rw [mem_closedBall, dist_eq_norm] at hx
    refine ⟨y_t, rfl, r_t • (r_t⁻¹ • (x - y_t)), ⟨r_t⁻¹ • (x - y_t), ?_, rfl⟩, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_t_pos)]
      exact (inv_mul_le_iff₀ hr_t_pos).mpr (by simpa only [mul_one] using hx)
    · change y_t + r_t • (r_t⁻¹ • (x - y_t)) = x
      rw [smul_inv_smul₀ hr_t_pos.ne', add_sub_cancel]
  have hμ_le : μ (evalSlice X₁ t_sub) ≤ r_t * μ (closedBall (0 : E) 1) := by
    have h1 := hμ.mono ((hFX₀_bdd.convexHull.closure).evalSlice t_sub)
      ((isNonemptyBounded_singleton y_t).add (hB1_bdd.smul r_t))
      (hX₁_in_ball.trans hball_decomp)
    rwa [hμ.map_singleton_add hsing y_t (hB1_bdd.smul r_t),
      hμ.map_smul r_t hB1_bdd, abs_of_pos hr_t_pos] at h1
  calc
    μ (evalSlice X₁ t_sub) / (t - a) ^ α
      ≤ r_t * μ (closedBall (0 : E) 1) / (t - a) ^ α :=
        div_le_div_of_nonneg_right hμ_le hta_rpow_pos.le
    _ = ε * (μ (closedBall (0 : E) 1) / (2 * C_ball)) := by
        dsimp only [r_t, ε']; field_simp [hta_rpow_pos.ne', hG1.ne', hC_pos.ne']
    _ < ε * 1 := mul_lt_mul_of_pos_left
        (by rw [div_lt_one (by positivity)]; dsimp only [C_ball]; linarith [hμ.nonneg hB1_bdd]) hε
    _ = ε := mul_one ε

omit [CompleteSpace E] in
private lemma continuous_volterraOp_on_subset {α a b β : ℝ} (hab : a ≤ b)
    (hα₀ : 0 < α) (hβ : 0 < β) {f : ℝ × E → E} {u₀ : E}
    (hf_uc : UniformContinuousOn f (Icc a b ×ˢ closedBall u₀ β))
    {S : Set C(Icc a b, E)} (hS_ball : ∀ u ∈ S, ∀ t : Icc a b, u t ∈ closedBall u₀ β)
    (hmaps : MapsTo (volterraOp hab hα₀ hβ hf_uc.continuousOn) S S) :
    Continuous (hmaps.restrict (volterraOp hab hα₀ hβ hf_uc.continuousOn) S S) := by
  rw [Topology.IsInducing.subtypeVal.continuous_iff]
  change Continuous (fun x : S ↦ volterraOp hab hα₀ hβ hf_uc.continuousOn x.1)
  rw [Metric.continuous_iff]
  intro x₀ ε hε
  have hG1 : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  set C_ker : ℝ := (b - a) ^ α / Real.Gamma (α + 1) + 1
  have hC_pos : 0 < C_ker := by
    have : 0 ≤ (b - a) ^ α / Real.Gamma (α + 1) :=
      div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hab) α) hG1.le
    dsimp only [C_ker]; linarith
  obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuousOn_iff.mp hf_uc (ε / C_ker) (div_pos hε hC_pos)
  refine ⟨η, hη_pos, fun x hx ↦ ?_⟩
  have hle_dist := dist_volterraOp_le_of_pointwise hab hα₀ hβ (div_pos hε hC_pos).le
    hf_uc.continuousOn (hS_ball x.1 x.2) (hS_ball x₀.1 x₀.2) fun s ↦ by
      rw [← dist_eq_norm]
      refine (hη (s.1, x.1 s) ⟨s.2, hS_ball x.1 x.2 s⟩
        (s.1, x₀.1 s) ⟨s.2, hS_ball x₀.1 x₀.2 s⟩ ?_).le
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
      exact (ContinuousMap.dist_apply_le_dist s).trans_lt hx
  exact (hle_dist.trans_lt
    (mul_lt_mul_of_pos_left (by dsimp only [C_ker]; linarith) (div_pos hε hC_pos))).trans_eq
    (div_mul_cancel₀ ε hC_pos.ne')

end KamkeExistence

/-- **Local existence theorem for Caputo fractional differential equations in Banach spaces**:
let $E$ be a real Banach space, $0 < \alpha < 1$, $\delta^* > 0$, $\beta > 0$, $M > 0$, and
$u_0 \in E$. Suppose $w$ is a Kamke function of order $\alpha$ on $[a, a + \delta^*]$, $\mu$ is a
sublinear measure of non-compactness in $E$ satisfying the singleton property, and
$f : \mathbb{R} \times E \to E$ is uniformly continuous and bounded in norm by $M$ on
$[a, a + \delta^*] \times \overline{B}(u_0, \beta)$ and satisfies
$\mu(f(t, X)) \le w(t, \mu(X))$ for all $t \in [a, a + \delta^*]$ and nonempty
$X \subseteq \overline{B}(u_0, \beta)$. Then the Caputo initial value problem admits a continuous
solution $u$ on $[a, a + \delta]$ with values in $\overline{B}(u_0, \beta)$, where
$\delta = \min\{\delta^*, (\frac{\beta}{M}\Gamma(\alpha + 1))^{1/\alpha}\}$. -/
theorem exists_local_caputoIVPSolution_of_kamke
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {α δ_star a β M : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hδ_star : 0 < δ_star) (hβ : 0 < β) (hM : 0 < M)
    (u₀ : E)
    {w : ℝ × ℝ → ℝ} (hw : IsKamkeFunction α a (a + δ_star) w)
    {μ : Set E → ℝ} (hμ : IsSublinearMNC μ) (hsing : HasSingletonProperty μ)
    {f : ℝ × E → E}
    (hf_uc : UniformContinuousOn f (Icc a (a + δ_star) ×ˢ Metric.closedBall u₀ β))
    (hf_bdd : ∀ t ∈ Icc a (a + δ_star), ∀ x ∈ Metric.closedBall u₀ β, ‖f (t, x)‖ ≤ M)
    (hf_mnc : ∀ t ∈ Icc a (a + δ_star), ∀ X : Set E, X.Nonempty →
      X ⊆ Metric.closedBall u₀ β → μ ((fun x ↦ f (t, x)) '' X) ≤ w (t, μ X)) :
    ∃ u : C(Icc a (a + localExistenceStep δ_star β M α), E),
      (∀ t : Icc a (a + localExistenceStep δ_star β M α), u t ∈ Metric.closedBall u₀ β) ∧
        IsCaputoIVPSolution α a (a + localExistenceStep δ_star β M α)
          (le_add_of_nonneg_right (localExistenceStep_pos hδ_star hβ hM hα₀).le) f u₀ u := by
  set δ : ℝ := localExistenceStep δ_star β M α
  have hδ_pos : 0 < δ := localExistenceStep_pos hδ_star hβ hM hα₀
  have hδ_le : δ ≤ δ_star := localExistenceStep_le_left δ_star β M α
  set b : ℝ := a + δ
  have hab : a < b := lt_add_of_pos_right a hδ_pos
  have hab_le : a ≤ b := le_add_of_nonneg_right hδ_pos.le
  have hb_le : b ≤ a + δ_star := by dsimp only [b]; linarith
  have hI_sub : Icc a b ⊆ Icc a (a + δ_star) := Icc_subset_Icc_right hb_le
  have hM_step : M * (b - a) ^ α / Real.Gamma (α + 1) ≤ β := by
    simpa only [b, add_sub_cancel_left] using
      mul_rpow_localExistenceStep_div_gamma_le hδ_star hβ hM hα₀
  have hf_uc_I : UniformContinuousOn f (Icc a b ×ˢ closedBall u₀ β) :=
    hf_uc.mono (Set.prod_mono hI_sub Subset.rfl)
  have hf_bdd_I : ∀ s ∈ Icc a b, ∀ x ∈ closedBall u₀ β, ‖f (s, x)‖ ≤ M :=
    fun s hs x hx ↦ hf_bdd s (hI_sub hs) x hx
  have hf_mnc_I : ∀ s ∈ Icc a b, ∀ Z : Set E, Z.Nonempty →
      Z ⊆ closedBall u₀ β → μ ((fun x ↦ f (s, x)) '' Z) ≤ w (s, μ Z) :=
    fun s hs Z hZne hZsub ↦ hf_mnc s (hI_sub hs) Z hZne hZsub
  have hw_I : IsKamkeFunction α a b w := hw.mono_right hα₀ hab hb_le
  let X₀ : Set C(Icc a b, E) := initHolderSet α a b hab_le M u₀ β
  let F_op : C(Icc a b, E) → C(Icc a b, E) := volterraOp hab_le hα₀ hβ hf_uc_I.continuousOn
  have hX₀_bdd : IsNonemptyBounded X₀ := initHolderSet_nonemptyBounded hab_le hα₀ hβ hM u₀
  have hX₀_cl : IsClosed X₀ := isClosed_initHolderSet hab_le u₀
  have hX₀_conv : Convex ℝ X₀ := convex_initHolderSet hab_le u₀
  have hF_maps0 : MapsTo F_op X₀ X₀ :=
    volterraOp_mapsTo_initHolderSet hab_le hα₀ hα₁ hβ hM hM_step hf_uc_I.continuousOn hf_bdd_I
  let X : ℕ → Set C(Icc a b, E) := Nat.rec X₀ fun _ S ↦ closure (convexHull ℝ (F_op '' S))
  have hX_succ_sub : ∀ k : ℕ, X (k + 1) ⊆ X k := by
    intro k; induction k with
    | zero => exact closure_minimal (convexHull_min hF_maps0.image_subset hX₀_conv) hX₀_cl
    | succ _ ih => exact closure_mono (convexHull_mono (image_mono ih))
  have hX_anti : Antitone X := antitone_nat_of_succ_le hX_succ_sub
  have hX_sub0 : ∀ k, X k ⊆ X₀ := fun k ↦ hX_anti (Nat.zero_le k)
  have hX_ne : ∀ k, (X k).Nonempty := by
    intro k; induction k with
    | zero => exact hX₀_bdd.1
    | succ _ ih => exact ((ih.image F_op).convexHull).closure
  have hX_bdd : ∀ k, IsNonemptyBounded (X k) := fun k ↦
    ⟨hX_ne k, hX₀_bdd.2.subset (hX_sub0 k)⟩
  have hX_cl : ∀ k, IsClosed (X k) := by rintro (_ | _) <;> [exact hX₀_cl; exact isClosed_closure]
  have hX_conv : ∀ k, Convex ℝ (X k) := by
    rintro (_ | _) <;> [exact hX₀_conv; exact (convex_convexHull ℝ _).closure]
  have hX_equi : ∀ k, UniformEquicontinuous (fun (u : X k) (t : Icc a b) ↦ u.1 t) :=
    fun k ↦ uniformEquicontinuous_of_subset_initHolderSet hab_le hα₀ hM (hX_sub0 k)
  have hFX_bdd : ∀ k, IsNonemptyBounded (F_op '' X k) := fun k ↦
    ⟨(hX_ne k).image F_op,
      hX₀_bdd.2.subset ((image_mono (hX_sub0 k)).trans hF_maps0.image_subset)⟩
  obtain ⟨v, v_inf, hv_eq, hv_inf_nn, hv_inf_le, hv_lim⟩ :=
    exists_uniform_limit_slice_measure hab_le hμ hX_anti hX_bdd hX_equi
  have hv_step : ∀ k (t : Icc a b),
      v (k + 1) t ≤ (Real.Gamma α)⁻¹ *
        ∫ s in Ioo a t.1, (t.1 - s) ^ (α - 1) * w (s, IccExtend hab_le (v k) s) := by
    intro k t
    rw [hv_eq (k + 1) t]
    have hst := kamke_volterra_ineq_step hab_le hα₀ hβ hM hw_I hμ hsing hf_uc_I hf_bdd_I hf_mnc_I
      (hX_bdd k) (fun u hu τ ↦ (hX_sub0 k hu).1 τ) (hX_equi k) (hFX_bdd k) t
    have hvk_eq : (v k : Icc a b → ℝ) = fun τ ↦ μ (evalSlice (X k) τ) := funext (hv_eq k)
    rwa [← hvk_eq] at hst
  have hv_inf_sub : ∀ t ∈ Icc a b,
      IccExtend hab_le v_inf t ≤ (Real.Gamma α)⁻¹ *
        ∫ s in Ioo a t, (t - s) ^ (α - 1) * w (s, IccExtend hab_le v_inf s) :=
    kamke_volterra_ineq_limit hab_le hα₀ hw_I
      (fun k t ↦ by rw [hv_eq k t]; exact hμ.nonneg ((hX_bdd k).evalSlice t))
      (fun k t ↦ by
        rw [hv_eq k t, hv_eq 0 t]
        exact hμ.mono ((hX_bdd k).evalSlice t) ((hX_bdd 0).evalSlice t) (image_mono (hX_sub0 k)))
      hv_inf_nn hv_inf_le hv_lim hv_step
  have hv1_rate := tendsto_slice_measure_one_div_rpow hab hα₀ hβ hM hμ hsing hf_uc_I (hFX_bdd 0)
  have hv_inf_rate :
      Tendsto (fun t ↦ IccExtend hab_le v_inf t / (t - a) ^ α) (𝓝[Ioc a b] a) (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hv1_rate
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht_ab : t ∈ Icc a b := ⟨ht.1.le, ht.2⟩
      rw [IccExtend_of_mem hab_le v_inf ht_ab]
      exact div_nonneg (hv_inf_nn ⟨t, ht_ab⟩) (Real.rpow_pos_of_pos (sub_pos.mpr ht.1) α).le
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht_ab : t ∈ Icc a b := ⟨ht.1.le, ht.2⟩
      rw [IccExtend_of_mem hab_le v_inf ht_ab, IccExtend_of_mem hab_le _ ht_ab]
      exact div_le_div_of_nonneg_right
        ((hv_inf_le 1 ⟨t, ht_ab⟩).trans_eq (hv_eq 1 ⟨t, ht_ab⟩))
        (Real.rpow_pos_of_pos (sub_pos.mpr ht.1) α).le
  have hv_inf_zero_ext : ∀ t ∈ Icc a b, IccExtend hab_le v_inf t = 0 :=
    hw_I.eq_zero_of_subsolution (IccExtend hab_le v_inf)
      (continuous_IccExtend_iff.mpr v_inf.continuous).continuousOn
      (fun t ht ↦ by rw [IccExtend_of_mem hab_le v_inf ht]; exact hv_inf_nn ⟨t, ht⟩)
      hv_inf_sub hv_inf_rate
  have hv_inf_eq_zero : v_inf = 0 := by
    ext t; simpa only [IccExtend_val, ContinuousMap.zero_apply] using hv_inf_zero_ext t.1 t.2
  have hMC := isMeasureOfNoncompactness_continuousMapMNC hab_le hμ.toIsMeasureOfNoncompactness
  have hMC_lim : Tendsto (fun k ↦ continuousMapMNC a b μ (X k)) atTop (𝓝 0) := by
    have hnorm_lim : Tendsto (fun k ↦ ‖v k‖) atTop (𝓝 0) := by
      rw [hv_inf_eq_zero] at hv_lim; simpa only [norm_zero] using hv_lim.norm
    refine squeeze_zero (fun k ↦ hMC.nonneg (hX_bdd k)) (fun k ↦ ?_) hnorm_lim
    rw [continuousMapMNC_def]
    have hmod0 : (⨅ ε : {ε : ℝ // 0 < ε}, modulusSup (X k) ε.1) = 0 :=
      tendsto_nhds_unique
        (tendsto_modulusSup_nhdsGT_zero hab_le (hX_bdd k))
        (tendsto_modulusSup_zero_of_uniformEquicontinuous hab_le (hX_bdd k) (hX_equi k))
    rw [hmod0, zero_add]
    let _ : Nonempty (Icc a b) := ⟨⟨a, left_mem_Icc.mpr hab_le⟩⟩
    refine csSup_le (range_nonempty _) ?_
    rintro _ ⟨t, rfl⟩; dsimp only
    rw [← hv_eq k t]
    exact (Real.le_norm_self _).trans (ContinuousMap.norm_coe_le_norm (v k) t)
  obtain ⟨hXinf_ne, -, hXinf_comp⟩ :=
    hMC.cantor_iInter_nat X hX_anti (fun k ↦ ⟨hX_cl k, hX_bdd k⟩) hMC_lim
  set X_inf : Set C(Icc a b, E) := ⋂ k, X k
  have hXinf_cl : IsClosed X_inf := isClosed_iInter hX_cl
  have hXinf_conv : Convex ℝ X_inf := convex_iInter hX_conv
  have hXinf_sub0 : X_inf ⊆ X₀ := iInter_subset X 0
  have hmaps_inf : MapsTo F_op X_inf X_inf := fun u hu ↦
    mem_iInter.mpr fun k ↦
      hX_succ_sub k (subset_closure (subset_convexHull ℝ _ ⟨u, mem_iInter.mp hu k, rfl⟩))
  have hF_cont : Continuous (hmaps_inf.restrict F_op X_inf X_inf) :=
    continuous_volterraOp_on_subset hab_le hα₀ hβ hf_uc_I
      (fun u hu t ↦ (hXinf_sub0 hu).1 t) hmaps_inf
  have hF_comp :
      IsCompact (closure (range fun x : X_inf ↦
        ((hmaps_inf.restrict F_op X_inf X_inf x) : C(Icc a b, E)))) := by
    refine hXinf_comp.of_isClosed_subset isClosed_closure (closure_minimal ?_ hXinf_cl)
    rintro _ ⟨x, rfl⟩; exact (hmaps_inf.restrict F_op X_inf X_inf x).2
  obtain ⟨u_sub, hu_fix⟩ :=
    schauder_fixedPoint hXinf_ne hXinf_cl hXinf_conv hF_cont hF_comp
  have hu_ball : ∀ t : Icc a b, u_sub.1 t ∈ closedBall u₀ β := (hXinf_sub0 u_sub.2).1
  have hu_volt : IsVolterraSolution α a b hab_le f u₀ u_sub.1 := by
    rw [isVolterraSolution_iff]
    intro t
    have hfix_val : F_op u_sub.1 t = u_sub.1 t :=
      congr_arg (fun g : C(Icc a b, E) ↦ g t) (congr_arg Subtype.val hu_fix)
    rw [← hfix_val]
    exact volterraOp_apply_of_mem_closedBall hab_le hα₀ hβ hf_uc_I.continuousOn hu_ball t
  exact ⟨u_sub.1, hu_ball,
    (isCaputoIVPSolution_iff_volterra_of_continuousOn hab hα₀ hα₁ hf_uc_I.continuousOn
      hu_ball).mpr hu_volt⟩

/-- Specialization of `exists_local_caputoIVPSolution_of_kamke` to the Hausdorff measure of
non-compactness `Metric.hausdorffNoncompactness` on any real Banach space $E$. -/
theorem exists_local_caputoIVPSolution_of_hausdorffNoncompactness
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {α δ_star a β M : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hδ_star : 0 < δ_star) (hβ : 0 < β) (hM : 0 < M)
    (u₀ : E)
    {w : ℝ × ℝ → ℝ} (hw : IsKamkeFunction α a (a + δ_star) w)
    {f : ℝ × E → E}
    (hf_uc : UniformContinuousOn f (Icc a (a + δ_star) ×ˢ Metric.closedBall u₀ β))
    (hf_bdd : ∀ t ∈ Icc a (a + δ_star), ∀ x ∈ Metric.closedBall u₀ β, ‖f (t, x)‖ ≤ M)
    (hf_mnc : ∀ t ∈ Icc a (a + δ_star), ∀ X : Set E, X.Nonempty →
      X ⊆ Metric.closedBall u₀ β →
        hausdorffNoncompactness ((fun x ↦ f (t, x)) '' X) ≤ w (t, hausdorffNoncompactness X)) :
    ∃ u : C(Icc a (a + localExistenceStep δ_star β M α), E),
      (∀ t : Icc a (a + localExistenceStep δ_star β M α), u t ∈ Metric.closedBall u₀ β) ∧
        IsCaputoIVPSolution α a (a + localExistenceStep δ_star β M α)
          (le_add_of_nonneg_right (localExistenceStep_pos hδ_star hβ hM hα₀).le) f u₀ u :=
  exists_local_caputoIVPSolution_of_kamke hα₀ hα₁ hδ_star hβ hM u₀ hw
    isSublinearMNC_hausdorffNoncompactness hasSingletonProperty_hausdorffNoncompactness
    hf_uc hf_bdd hf_mnc

/-! ### Automatic Closed-Ball Trapping and Local Existence and Uniqueness under Lipschitz Bounds -/

section ContractionUniqueness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma mem_closedBall_of_isCaputoIVPSolution_aux
    {α a b δ_star β M : ℝ}
    (hab : a < b) (hb_le : b ≤ a + δ_star)
    (hα₀ : 0 < α) (hα₁ : α < 1) (hβ : 0 < β) (hM : 0 < M)
    (hM_step : M * (b - a) ^ α / Real.Gamma (α + 1) ≤ β)
    {u₀ : E} {f : ℝ × E → E}
    (hf_bdd : ∀ t ∈ Icc a (a + δ_star), ∀ x ∈ closedBall u₀ β, ‖f (t, x)‖ ≤ M)
    {v : C(Icc a b, E)}
    (hv : IsCaputoIVPSolution α a b hab.le f u₀ v) :
    ∀ t : Icc a b, v t ∈ closedBall u₀ β := by
  have hI_sub : Icc a b ⊆ Icc a (a + δ_star) := Icc_subset_Icc_right hb_le
  obtain ⟨-, hcap_cont, hcap_eq, hv_a⟩ := isCaputoIVPSolution_iff.mp hv
  have hfu_cont : ContinuousOn (fun s ↦ f (s, IccExtend hab.le v s)) (Icc a b) :=
    hcap_cont.congr fun s hs ↦ by
      rw [IccExtend_of_mem hab.le v hs, ← hcap_eq ⟨s, hs⟩]
  have hv_volt : IsVolterraSolution α a b hab.le f u₀ v :=
    (isCaputoIVPSolution_iff_isVolterraSolution hab hα₀ hα₁ hfu_cont).mp hv
  rw [isVolterraSolution_iff] at hv_volt
  let F_cl : Set ℝ := {s : ℝ | ‖IccExtend hab.le v s - u₀‖ ≤ β}
  have hF_cl : IsClosed F_cl :=
    isClosed_le ((continuous_IccExtend_iff.mpr v.continuous).sub continuous_const).norm
      continuous_const
  let S : Set ℝ := {t ∈ Icc a b | ∀ s ∈ Icc a t, s ∈ F_cl}
  have ha_mem : a ∈ S := by
    refine ⟨left_mem_Icc.mpr hab.le, fun s hs ↦ ?_⟩
    have hsa : s = a := le_antisymm hs.2 hs.1
    change ‖IccExtend hab.le v s - u₀‖ ≤ β
    rw [hsa, IccExtend_of_mem hab.le v (left_mem_Icc.mpr hab.le), hv_a, sub_self, norm_zero]
    exact hβ.le
  have hS_ne : S.Nonempty := ⟨a, ha_mem⟩
  have hS_bdd : BddAbove S := ⟨b, fun t ht ↦ ht.1.2⟩
  set t₂ : ℝ := sSup S
  have ht₂_ab : t₂ ∈ Icc a b := ⟨le_csSup hS_bdd ha_mem, csSup_le hS_ne fun t ht ↦ ht.1.2⟩
  have ht₂_mem : t₂ ∈ S := by
    rcases eq_or_lt_of_le ht₂_ab.1 with ha_eq | hat₂
    · rwa [← ha_eq]
    · refine ⟨ht₂_ab, ?_⟩
      have hIco_sub : Ico a t₂ ⊆ F_cl := fun s hs ↦ by
        obtain ⟨t', ht'_S, hst'⟩ := exists_lt_of_lt_csSup hS_ne hs.2
        exact ht'_S.2 s ⟨hs.1, hst'.le⟩
      have hcl := closure_minimal hIco_sub hF_cl; rwa [closure_Ico hat₂.ne] at hcl
  have ht₂_eq_b : t₂ = b := by
    by_contra hne
    have ht₂_lt : t₂ < b := lt_of_le_of_ne ht₂_ab.2 hne
    have hnorm_lt : ‖IccExtend hab.le v t₂ - u₀‖ < β := by
      rw [IccExtend_of_mem hab.le v ht₂_ab, hv_volt ⟨t₂, ht₂_ab⟩, add_sub_cancel_left,
        unitalRiemannLiouvilleIntegral_of_pos hα₀]
      have hrl := norm_riemannLiouvilleIntegral_le (f := fun s ↦ f (s, IccExtend hab.le v s))
        (M := M) hα₀ ht₂_ab.1 fun s hs ↦ by
          have hs_ab : s ∈ Icc a b := ⟨hs.1.le, hs.2.le.trans ht₂_ab.2⟩
          have hs_ball : IccExtend hab.le v s ∈ closedBall u₀ β := by
            rw [mem_closedBall, dist_eq_norm]; exact ht₂_mem.2 s ⟨hs.1.le, hs.2.le⟩
          exact hf_bdd s (hI_sub hs_ab) (IccExtend hab.le v s) hs_ball
      have hG1 : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
      have hrpow_lt : (t₂ - a) ^ α < (b - a) ^ α :=
        Real.rpow_lt_rpow (sub_nonneg.mpr ht₂_ab.1) (sub_lt_sub_right ht₂_lt a) hα₀
      exact (hrl.trans_lt
        (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hrpow_lt hM) hG1)).trans_le hM_step
    have hcont_norm : Continuous (fun s : ℝ ↦ ‖IccExtend hab.le v s - u₀‖) :=
      ((continuous_IccExtend_iff.mpr v.continuous).sub continuous_const).norm
    obtain ⟨η₀, hη₀_pos, hη₀⟩ :=
      Metric.continuousAt_iff.mp (hcont_norm.continuousAt (x := t₂))
        (β - ‖IccExtend hab.le v t₂ - u₀‖) (sub_pos.mpr hnorm_lt)
    set η : ℝ := min (η₀ / 2) (b - t₂)
    have hη_pos : 0 < η := lt_min (half_pos hη₀_pos) (sub_pos.mpr ht₂_lt)
    have ht₃_S : t₂ + η ∈ S := by
      refine ⟨⟨ht₂_ab.1.trans (le_add_of_nonneg_right hη_pos.le),
        by linarith [min_le_right (η₀ / 2) (b - t₂)]⟩, fun s hs ↦ ?_⟩
      rcases le_or_gt s t₂ with hst₂ | ht₂s
      · exact ht₂_mem.2 s ⟨hs.1, hst₂⟩
      · change ‖IccExtend hab.le v s - u₀‖ ≤ β
        have hdist_s : dist s t₂ < η₀ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht₂s)]
          linarith [hs.2, min_le_left (η₀ / 2) (b - t₂)]
        have hlt := hη₀ hdist_s; rw [Real.dist_eq] at hlt
        linarith [le_abs_self (‖IccExtend hab.le v s - u₀‖ - ‖IccExtend hab.le v t₂ - u₀‖)]
    linarith [le_csSup hS_bdd ht₃_S]
  rw [ht₂_eq_b] at ht₂_mem
  intro t
  have ht_cl : ‖IccExtend hab.le v t.1 - u₀‖ ≤ β := ht₂_mem.2 t.1 t.2
  rw [IccExtend_val] at ht_cl; rwa [mem_closedBall, dist_eq_norm]

end ContractionUniqueness

/-- Every solution of the Caputo fractional initial value problem on
`[a, a + localExistenceStep δ_star β M α]` automatically remains inside `Metric.closedBall u₀ β`. -/
theorem mem_closedBall_of_isCaputoIVPSolution_local
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {α δ_star a β M : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hδ_star : 0 < δ_star) (hβ : 0 < β) (hM : 0 < M)
    {u₀ : E} {f : ℝ × E → E}
    (hf_bdd : ∀ t ∈ Icc a (a + δ_star), ∀ x ∈ Metric.closedBall u₀ β, ‖f (t, x)‖ ≤ M)
    {u : C(Icc a (a + localExistenceStep δ_star β M α), E)}
    (hu : IsCaputoIVPSolution α a (a + localExistenceStep δ_star β M α)
      (le_add_of_nonneg_right (localExistenceStep_pos hδ_star hβ hM hα₀).le) f u₀ u) :
    ∀ t : Icc a (a + localExistenceStep δ_star β M α), u t ∈ Metric.closedBall u₀ β :=
  mem_closedBall_of_isCaputoIVPSolution_aux
    (lt_add_of_pos_right a (localExistenceStep_pos hδ_star hβ hM hα₀))
    (by linarith [localExistenceStep_le_left δ_star β M α]) hα₀ hα₁ hβ hM
    (by simpa only [add_sub_cancel_left] using
      mul_rpow_localExistenceStep_div_gamma_le hδ_star hβ hM hα₀) hf_bdd hu

/-- Every solution of the Caputo fractional initial value problem on
`[a, a + contractionExistenceStep δ_star β M C κ α]` automatically remains inside
`Metric.closedBall u₀ β`. -/
theorem mem_closedBall_of_isCaputoIVPSolution_contraction
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {α δ_star a β M κ C : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hδ_star : 0 < δ_star) (hβ : 0 < β) (hM : 0 < M)
    (hκ : 0 < κ) (hC₀ : 0 < C)
    {u₀ : E} {f : ℝ × E → E}
    (hf_bdd : ∀ t ∈ Icc a (a + δ_star), ∀ x ∈ Metric.closedBall u₀ β, ‖f (t, x)‖ ≤ M)
    {u : C(Icc a (a + contractionExistenceStep δ_star β M C κ α), E)}
    (hu : IsCaputoIVPSolution α a (a + contractionExistenceStep δ_star β M C κ α)
      (le_add_of_nonneg_right (contractionExistenceStep_pos hδ_star hβ hM hC₀ hκ hα₀).le)
      f u₀ u) :
    ∀ t : Icc a (a + contractionExistenceStep δ_star β M C κ α),
      u t ∈ Metric.closedBall u₀ β :=
  mem_closedBall_of_isCaputoIVPSolution_aux
    (lt_add_of_pos_right a (contractionExistenceStep_pos hδ_star hβ hM hC₀ hκ hα₀))
    (by linarith [contractionExistenceStep_le_left δ_star β M C κ α]) hα₀ hα₁ hβ hM
    (by simpa only [add_sub_cancel_left] using
      mul_rpow_contractionExistenceStep_div_gamma_le_beta hδ_star hβ hM hC₀ hκ hα₀) hf_bdd hu

/-- **Local existence and uniqueness theorem for Lipschitz Caputo fractional differential
equations in Banach spaces**: let $E$ be a real Banach space, $0 < \alpha < 1$, $\delta^* > 0$,
$\beta > 0$, $M > 0$, $\kappa > 0$, $0 < C < 1$, and $u_0 \in E$. If $f : \mathbb{R} \times E \to E$
is continuous and bounded in norm by $M$ on $[a, a + \delta^*] \times \overline{B}(u_0, \beta)$ and
satisfies $\|f(t, x) - f(t, y)\| \le \kappa \|x - y\|$ on that cylinder, then the Caputo initial
value problem admits a unique continuous solution on $[a, a + \delta]$, where
$\delta = \min\{\delta^*, (\frac{\beta}{M}\Gamma(\alpha + 1))^{1/\alpha},
(\frac{C}{\kappa}\Gamma(\alpha + 1))^{1/\alpha}\}$. -/
theorem existsUnique_local_caputoIVPSolution_of_lipschitz
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {α δ_star a β M κ C : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hδ_star : 0 < δ_star) (hβ : 0 < β) (hM : 0 < M)
    (hκ : 0 < κ) (hC₀ : 0 < C) (hC₁ : C < 1)
    (u₀ : E)
    {f : ℝ × E → E}
    (hf_cont : ContinuousOn f (Icc a (a + δ_star) ×ˢ Metric.closedBall u₀ β))
    (hf_bdd : ∀ t ∈ Icc a (a + δ_star), ∀ x ∈ Metric.closedBall u₀ β, ‖f (t, x)‖ ≤ M)
    (hf_lip : ∀ t ∈ Icc a (a + δ_star), ∀ x ∈ Metric.closedBall u₀ β,
      ∀ y ∈ Metric.closedBall u₀ β, ‖f (t, x) - f (t, y)‖ ≤ κ * ‖x - y‖) :
    ∃! u : C(Icc a (a + contractionExistenceStep δ_star β M C κ α), E),
      IsCaputoIVPSolution α a (a + contractionExistenceStep δ_star β M C κ α)
        (le_add_of_nonneg_right (contractionExistenceStep_pos hδ_star hβ hM hC₀ hκ hα₀).le)
        f u₀ u := by
  set δ : ℝ := contractionExistenceStep δ_star β M C κ α
  have hδ_pos : 0 < δ := contractionExistenceStep_pos hδ_star hβ hM hC₀ hκ hα₀
  have hδ_le : δ ≤ δ_star := contractionExistenceStep_le_left δ_star β M C κ α
  set b : ℝ := a + δ
  have hab : a < b := lt_add_of_pos_right a hδ_pos
  have hab_le : a ≤ b := le_add_of_nonneg_right hδ_pos.le
  have hb_le : b ≤ a + δ_star := by dsimp only [b]; linarith
  have hI_sub : Icc a b ⊆ Icc a (a + δ_star) := Icc_subset_Icc_right hb_le
  have hM_step : M * (b - a) ^ α / Real.Gamma (α + 1) ≤ β := by
    simpa only [b, add_sub_cancel_left] using
      mul_rpow_contractionExistenceStep_div_gamma_le_beta hδ_star hβ hM hC₀ hκ hα₀
  have hκ_step : κ * (b - a) ^ α / Real.Gamma (α + 1) ≤ C := by
    simpa only [b, add_sub_cancel_left] using
      mul_rpow_contractionExistenceStep_div_gamma_le_const hδ_star hβ hM hC₀ hκ hα₀
  have hf_cont_I : ContinuousOn f (Icc a b ×ˢ closedBall u₀ β) :=
    hf_cont.mono (Set.prod_mono hI_sub Subset.rfl)
  have hf_bdd_I : ∀ s ∈ Icc a b, ∀ x ∈ closedBall u₀ β, ‖f (s, x)‖ ≤ M :=
    fun s hs x hx ↦ hf_bdd s (hI_sub hs) x hx
  let B : Set C(Icc a b, E) := {u | ∀ t : Icc a b, u t ∈ closedBall u₀ β}
  have hB_cl : IsClosed B := isClosed_forall_mem_closedBall u₀
  let _ : CompleteSpace B := hB_cl.completeSpace_coe
  let _ : Nonempty B := ⟨⟨ContinuousMap.const (Icc a b) u₀, fun _ ↦ mem_closedBall_self hβ.le⟩⟩
  let F_op : C(Icc a b, E) → C(Icc a b, E) := volterraOp hab_le hα₀ hβ hf_cont_I
  have hmaps_B : MapsTo F_op B B := fun u hu t ↦ by
    rw [mem_closedBall, dist_eq_norm]
    exact (norm_volterraOp_sub_le hab_le hα₀ hM hβ hf_cont_I hf_bdd_I hu t).trans hM_step
  let F_B : B → B := hmaps_B.restrict F_op B B
  let K : ℝ≥0 := ⟨C, hC₀.le⟩
  have hcontract : ContractingWith K F_B := by
    refine ⟨Subtype.mk_lt_mk.mpr hC₁, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
    change dist (F_op u.1) (F_op v.1) ≤ C * dist u.1 v.1
    have hle := dist_volterraOp_le_of_pointwise hab_le hα₀ hβ
      (mul_nonneg hκ.le (dist_nonneg (x := u.1) (y := v.1))) hf_cont_I u.2 v.2 fun s ↦
        (hf_lip s.1 (hI_sub s.2) _ (u.2 s) _ (v.2 s)).trans
          (mul_le_mul_of_nonneg_left
            (by simpa only [dist_eq_norm] using
              ContinuousMap.dist_apply_le_dist (f := u.1) (g := v.1) s) hκ.le)
    calc
      dist (F_op u.1) (F_op v.1)
        ≤ (κ * dist u.1 v.1) * ((b - a) ^ α / Real.Gamma (α + 1)) := hle
      _ = (κ * (b - a) ^ α / Real.Gamma (α + 1)) * dist u.1 v.1 := by ring
      _ ≤ C * dist u.1 v.1 := mul_le_mul_of_nonneg_right hκ_step dist_nonneg
  let u_star : B := hcontract.fixedPoint F_B
  have hu_fix : IsFixedPt F_B u_star := hcontract.fixedPoint_isFixedPt
  have hu_sol : IsCaputoIVPSolution α a b hab_le f u₀ u_star.1 := by
    rw [isCaputoIVPSolution_iff_volterra_of_continuousOn hab hα₀ hα₁ hf_cont_I u_star.2,
      isVolterraSolution_iff]
    intro t
    have hval : F_op u_star.1 t = u_star.1 t :=
      congr_arg (fun g : C(Icc a b, E) ↦ g t) (congr_arg Subtype.val hu_fix)
    rw [← hval]
    exact volterraOp_apply_of_mem_closedBall hab_le hα₀ hβ hf_cont_I u_star.2 t
  refine ⟨u_star.1, hu_sol, fun v hv ↦ ?_⟩
  have hv_ball : v ∈ B :=
    mem_closedBall_of_isCaputoIVPSolution_contraction hα₀ hα₁ hδ_star hβ hM hκ hC₀ hf_bdd hv
  have hv_volt : IsVolterraSolution α a b hab_le f u₀ v :=
    (isCaputoIVPSolution_iff_volterra_of_continuousOn hab hα₀ hα₁ hf_cont_I hv_ball).mp hv
  rw [isVolterraSolution_iff] at hv_volt
  have hv_fix : IsFixedPt F_B ⟨v, hv_ball⟩ := by
    ext t; change F_op v t = v t
    rw [volterraOp_apply_of_mem_closedBall hab_le hα₀ hβ hf_cont_I hv_ball t, ← hv_volt t]
  exact congr_arg Subtype.val (hcontract.fixedPoint_unique hv_fix)

end Papers.arxiv_2511_01944
