module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junde Wu, Hao Xu, Yuehong Zhuang, "Analysis
   of a nonlinear free boundary problem modeling the radial growth of two-layer tumors",
   arXiv:2501.04212, https://arxiv.org/abs/2501.04212v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.NonautonomousFlow
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2501_04212.CriticalRadius

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.GlobalSolution
import TauCeti.Analysis.ODE.Gronwall.Interior
import TauCeti.Analysis.ODE.InitialCondition

/-!
# Unified Proliferating-Shell Radial Cauchy Solver

This module builds the positive-`ρ` nonautonomous flow `shellFlowVec` / `shellFlow` on `(0, +∞)`
using `ODE.nonautFlow`, unites it with `shellSolZero` into `shellIVP`, proves uniqueness against
`IsProliferatingIVP`, global existence on `[ρ, +∞)`, strict monotonicity, convexity
(`v''(r) > 0`), blowup to `+∞` as `r → +∞`, comparison theorems in `(ρ, S)`, and joint `C¹`
dependence on `(σHat, ρ, S, r)` for Junde Wu, Hao Xu, and Yuehong Zhuang, *Analysis of a nonlinear
free boundary problem modeling the radial growth of two-layer tumors* (`arXiv:2501.04212`).

## Main declarations

- `Papers.arxiv_2501_04212.shellVec`, `Papers.arxiv_2501_04212.shellFlowVec`,
  `Papers.arxiv_2501_04212.shellFlow`, `Papers.arxiv_2501_04212.shellIVP`: unified global
  radial solution on `[ρ, +∞)`.
- `Papers.arxiv_2501_04212.shellIVP_strictAnti_of_flux_gt`: general flux-comparison theorem.
- `Papers.arxiv_2501_04212.contDiffOn_shellFlowVec`,
  `Papers.arxiv_2501_04212.contDiffOn_shellFlow_params`: joint `C¹` regularity in parameters.

## Source correspondence

- `main.tex`, Section 2 and
  Section 4.
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped ContDiff NNReal Interval

namespace Papers.arxiv_2501_04212

/-! ### 1. Positive-`ρ` Flow and Unified Proliferating-Shell Solver -/

/-- First-order system vector field `F(r, (y₁, y₂)) = (y₂, fExt(y₁) - (2 / r) y₂)` on `ℝ × ℝ`. -/
noncomputable def shellVec (f : ℝ → ℝ) (σ₀ r : ℝ) (Y : ℝ × ℝ) : ℝ × ℝ :=
  (Y.2, fExt f σ₀ Y.1 - (2 / r) * Y.2)

theorem shellVec_def (f : ℝ → ℝ) (σ₀ r : ℝ) (Y : ℝ × ℝ) :
    shellVec f σ₀ r Y = (Y.2, fExt f σ₀ Y.1 - (2 / r) * Y.2) := rfl

private lemma continuousOn_shellVec {f : ℝ → ℝ} {σ₀ a b : ℝ} (hf : IsConsumptionRate f σ₀)
    (ha : 0 < a) :
    ContinuousOn (uncurry (shellVec f σ₀)) (Icc a b ×ˢ univ) := by
  have hf_cont : Continuous (fExt f σ₀) := (contDiff_fExt hf).continuous
  have hfst : ContinuousOn (fun p : ℝ × (ℝ × ℝ) ↦ p.1) (Icc a b ×ˢ univ) := continuousOn_fst
  have hy1 : ContinuousOn (fun p : ℝ × (ℝ × ℝ) ↦ p.2.1) (Icc a b ×ˢ univ) :=
    (continuous_fst.comp continuous_snd).continuousOn
  have hy2 : ContinuousOn (fun p : ℝ × (ℝ × ℝ) ↦ p.2.2) (Icc a b ×ˢ univ) :=
    (continuous_snd.comp continuous_snd).continuousOn
  refine hy2.prodMk ?_
  exact (hf_cont.comp_continuousOn hy1).sub
    ((continuousOn_const.div hfst fun p hp ↦ (ha.trans_le hp.1.1).ne').mul hy2)

private lemma lipschitz_shellVec {f : ℝ → ℝ} {σ₀ a b : ℝ} (hf : IsConsumptionRate f σ₀)
    (ha : 0 < a) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc a b, ∀ x y : ℝ × ℝ,
      ‖shellVec f σ₀ t x - shellVec f σ₀ t y‖ ≤ K * ‖x - y‖ := by
  obtain ⟨Mf, hMf0, hMf_lip, _⟩ := exists_lipschitz_fExt hf
  refine ⟨1 + Mf + 2 / a, by positivity, fun t ht x y ↦ ?_⟩
  rw [Prod.norm_def]; refine max_le ?_ ?_
  · calc ‖(shellVec f σ₀ t x - shellVec f σ₀ t y).1‖ = |x.2 - y.2| := rfl
      _ ≤ ‖x - y‖ := norm_snd_le (x - y)
      _ ≤ (1 + Mf + 2 / a) * ‖x - y‖ :=
          le_mul_of_one_le_left (norm_nonneg _) (by linarith [show 0 ≤ Mf + 2 / a by positivity])
  · have hsub : (shellVec f σ₀ t x - shellVec f σ₀ t y).2 =
        (fExt f σ₀ x.1 - fExt f σ₀ y.1) - (2 / t) * (x.2 - y.2) := by simp [shellVec]; ring
    have h1 : |fExt f σ₀ x.1 - fExt f σ₀ y.1| ≤ Mf * |x.1 - y.1| := by
      simpa [Real.dist_eq, Real.coe_toNNReal _ hMf0] using hMf_lip.dist_le_mul x.1 y.1
    have h2 : |(2 / t) * (x.2 - y.2)| ≤ (2 / a) * |x.2 - y.2| := by
      rw [abs_mul, abs_of_nonneg (div_nonneg zero_le_two (ha.trans_le ht.1).le)]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left zero_le_two ha ht.1) (abs_nonneg _)
    rw [Real.norm_eq_abs, hsub]
    calc |(fExt f σ₀ x.1 - fExt f σ₀ y.1) - (2 / t) * (x.2 - y.2)|
        ≤ Mf * |x.1 - y.1| + (2 / a) * |x.2 - y.2| := (abs_sub _ _).trans (add_le_add h1 h2)
      _ ≤ Mf * ‖x - y‖ + (2 / a) * ‖x - y‖ :=
          add_le_add (mul_le_mul_of_nonneg_left (norm_fst_le (x - y)) hMf0)
            (mul_le_mul_of_nonneg_left (norm_snd_le (x - y)) (by positivity))
      _ ≤ (1 + Mf + 2 / a) * ‖x - y‖ := by have := norm_nonneg (x - y); nlinarith

/-- Positive-`ρ` radial flow in phase space `(v(r), v'(r))` on `(0, +∞)`. -/
noncomputable def shellFlowVec (f : ℝ → ℝ) (σ₀ σHat ρ S r : ℝ) : ℝ × ℝ :=
  ODE.nonautFlow (shellVec f σ₀) (min ρ r / 2) (max ρ r + 1) ρ (σHat, S) r

theorem shellFlowVec_def (f : ℝ → ℝ) (σ₀ σHat ρ S r : ℝ) :
    shellFlowVec f σ₀ σHat ρ S r =
      ODE.nonautFlow (shellVec f σ₀) (min ρ r / 2) (max ρ r + 1) ρ (σHat, S) r := rfl

/-- Positive-`ρ` radial solution `v(r) = (shellFlowVec ...).1`. -/
noncomputable def shellFlow (f : ℝ → ℝ) (σ₀ σHat ρ S r : ℝ) : ℝ :=
  (shellFlowVec f σ₀ σHat ρ S r).1

theorem shellFlow_def (f : ℝ → ℝ) (σ₀ σHat ρ S r : ℝ) :
    shellFlow f σ₀ σHat ρ S r = (shellFlowVec f σ₀ σHat ρ S r).1 := rfl

/-- Unified global proliferating-shell radial Cauchy solution `shellIVP f σ₀ σHat ρ S r` on
`[ρ, +∞)`: equals `shellSolZero` when `ρ = 0` and `shellFlow` when `ρ > 0`. -/
noncomputable def shellIVP (f : ℝ → ℝ) (σ₀ σHat ρ S r : ℝ) : ℝ :=
  if ρ ≤ 0 then shellSolZero f σ₀ σHat r else shellFlow f σ₀ σHat ρ S r

theorem shellIVP_def (f : ℝ → ℝ) (σ₀ σHat ρ S r : ℝ) :
    shellIVP f σ₀ σHat ρ S r =
      if ρ ≤ 0 then shellSolZero f σ₀ σHat r else shellFlow f σ₀ σHat ρ S r := rfl

theorem shellIVP_of_pos (f : ℝ → ℝ) (σ₀ σHat : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (S r : ℝ) :
    shellIVP f σ₀ σHat ρ S r = shellFlow f σ₀ σHat ρ S r := ite_eq_right (not_le.mpr hρ)

theorem shellIVP_of_nonpos (f : ℝ → ℝ) (σ₀ σHat : ℝ) {ρ : ℝ} (hρ : ρ ≤ 0) (S r : ℝ) :
    shellIVP f σ₀ σHat ρ S r = shellSolZero f σ₀ σHat r := ite_eq_left hρ

private lemma nonautFlow_shellVec_subset {f : ℝ → ℝ} {σ₀ σHat a₀ b₀ a₁ b₁ ρ S r : ℝ}
    (hf : IsConsumptionRate f σ₀) (ha₀ : 0 < a₀) (ha₁ : 0 < a₁)
    (hsub : Icc a₁ b₁ ⊆ Icc a₀ b₀) (hρ : ρ ∈ Icc a₁ b₁) (hr : r ∈ Icc a₁ b₁) :
    ODE.nonautFlow (shellVec f σ₀) a₀ b₀ ρ (σHat, S) r =
      ODE.nonautFlow (shellVec f σ₀) a₁ b₁ ρ (σHat, S) r := by
  obtain ⟨K₀, _, hK₀⟩ := lipschitz_shellVec (a := a₀) (b := b₀) hf ha₀
  obtain ⟨K₁, _, hK₁⟩ := lipschitz_shellVec (a := a₁) (b := b₁) hf ha₁
  exact ODE.eq_nonautFlow_of_hasDerivAt hρ (continuousOn_shellVec hf ha₁) hK₁
    ((ODE.continuousOn_nonautFlow (hsub hρ) (continuousOn_shellVec hf ha₀) hK₀ (σHat, S)).mono
      hsub)
    (ODE.nonautFlow_init _ (hsub hρ) _) (fun t ht ↦
      (ODE.hasDerivWithinAt_nonautFlow (hsub hρ) (continuousOn_shellVec hf ha₀) hK₀ (σHat, S)
        (hsub (Ioo_subset_Icc_self ht))).hasDerivAt
        (Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) (Ioo_subset_Icc_self.trans hsub))) hr

theorem shellFlowVec_eq_nonautFlow {f : ℝ → ℝ} {σ₀ σHat a b ρ S r : ℝ}
    (hf : IsConsumptionRate f σ₀) (ha : 0 < a) (hρ : ρ ∈ Icc a b) (hr : r ∈ Icc a b) :
    shellFlowVec f σ₀ σHat ρ S r =
      ODE.nonautFlow (shellVec f σ₀) a b ρ (σHat, S) r := by
  have hm : 0 < min ρ r := lt_min (ha.trans_le hρ.1) (ha.trans_le hr.1)
  exact (nonautFlow_shellVec_subset hf (half_pos hm) hm
    (fun x hx ↦ ⟨(half_le_self hm.le).trans hx.1, hx.2.trans (by linarith)⟩)
    ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩).trans
    (nonautFlow_shellVec_subset hf ha hm
      (fun x hx ↦ ⟨(le_min hρ.1 hr.1).trans hx.1, hx.2.trans (max_le hρ.2 hr.2)⟩)
      ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩).symm

@[simp]
theorem shellFlowVec_at_rho (f : ℝ → ℝ) (σ₀ σHat : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (S : ℝ) :
    shellFlowVec f σ₀ σHat ρ S ρ = (σHat, S) := by
  simpa [shellFlowVec_def, min_self, max_self] using
    ODE.nonautFlow_init (shellVec f σ₀) ⟨half_le_self hρ.le, by linarith⟩ (σHat, S)

@[simp]
theorem shellFlow_at_rho (f : ℝ → ℝ) (σ₀ σHat : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (S : ℝ) :
    shellFlow f σ₀ σHat ρ S ρ = σHat := by
  rw [shellFlow_def, shellFlowVec_at_rho f σ₀ σHat hρ S]

theorem shellFlowVec_snd_at_rho (f : ℝ → ℝ) (σ₀ σHat : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (S : ℝ) :
    (shellFlowVec f σ₀ σHat ρ S ρ).2 = S := by
  rw [shellFlowVec_at_rho f σ₀ σHat hρ S]

private lemma shellFlowVec_box {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 < r) :
    0 < min ρ r / 2 ∧ ρ ∈ Icc (min ρ r / 2) (max ρ r + 1) ∧
      r ∈ Ioo (min ρ r / 2) (max ρ r + 1) :=
  ⟨half_pos (lt_min hρ hr),
   ⟨(half_le_self (lt_min hρ hr).le).trans (min_le_left _ _),
    (le_max_left ρ r).trans (by linarith)⟩,
   ⟨lt_of_lt_of_le (half_lt_self (lt_min hρ hr)) (min_le_right _ _),
    lt_of_le_of_lt (le_max_right ρ r) (by linarith)⟩⟩

theorem continuousOn_shellFlowVec_Ioi {f : ℝ → ℝ} {σ₀ : ℝ} (hf : IsConsumptionRate f σ₀)
    (σHat : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (S : ℝ) :
    ContinuousOn (shellFlowVec f σ₀ σHat ρ S) (Ioi 0) := fun r hr ↦ by
  obtain ⟨ha, hρ_mem, hr_mem⟩ := shellFlowVec_box hρ hr
  obtain ⟨K, _, hK_lip⟩ := lipschitz_shellVec (a := min ρ r / 2) (b := max ρ r + 1) hf ha
  exact (((ODE.continuousOn_nonautFlow hρ_mem (continuousOn_shellVec hf ha) hK_lip
    (σHat, S)).continuousAt (Icc_mem_nhds hr_mem.1 hr_mem.2)).congr
    (Filter.eventually_of_mem (Icc_mem_nhds hr_mem.1 hr_mem.2) fun x hx ↦
      (shellFlowVec_eq_nonautFlow hf ha hρ_mem hx).symm)).continuousWithinAt

theorem continuousOn_shellFlow_Ioi {f : ℝ → ℝ} {σ₀ : ℝ} (hf : IsConsumptionRate f σ₀)
    (σHat : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (S : ℝ) :
    ContinuousOn (shellFlow f σ₀ σHat ρ S) (Ioi 0) :=
  continuous_fst.comp_continuousOn (continuousOn_shellFlowVec_Ioi hf σHat hρ S)

theorem hasDerivAt_shellFlowVec {f : ℝ → ℝ} {σ₀ : ℝ} (hf : IsConsumptionRate f σ₀)
    (σHat : ℝ) {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 < r) (S : ℝ) :
    HasDerivAt (shellFlowVec f σ₀ σHat ρ S)
      (shellVec f σ₀ r (shellFlowVec f σ₀ σHat ρ S r)) r := by
  obtain ⟨ha, hρ_mem, hr_mem⟩ := shellFlowVec_box hρ hr
  obtain ⟨K, _, hK_lip⟩ := lipschitz_shellVec (a := min ρ r / 2) (b := max ρ r + 1) hf ha
  have hd := ODE.hasDerivAt_nonautFlow hρ_mem (continuousOn_shellVec hf ha) hK_lip (σHat, S) hr_mem
  rw [← shellFlowVec_eq_nonautFlow hf ha hρ_mem (Ioo_subset_Icc_self hr_mem)] at hd
  exact hd.congr_of_eventuallyEq (Filter.eventually_of_mem (Icc_mem_nhds hr_mem.1 hr_mem.2)
    fun x hx ↦ shellFlowVec_eq_nonautFlow hf ha hρ_mem hx)

theorem hasDerivAt_shellFlow {f : ℝ → ℝ} {σ₀ : ℝ} (hf : IsConsumptionRate f σ₀)
    (σHat : ℝ) {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 < r) (S : ℝ) :
    HasDerivAt (shellFlow f σ₀ σHat ρ S) (shellFlowVec f σ₀ σHat ρ S r).2 r :=
  (hasDerivAt_shellFlowVec hf σHat hρ hr S).fst

theorem shellFlowVec_snd_eq_deriv {f : ℝ → ℝ} {σ₀ : ℝ} (hf : IsConsumptionRate f σ₀)
    (σHat : ℝ) {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 < r) (S : ℝ) :
    (shellFlowVec f σ₀ σHat ρ S r).2 = deriv (shellFlow f σ₀ σHat ρ S) r :=
  (hasDerivAt_shellFlow hf σHat hρ hr S).deriv.symm

theorem hasDerivAt_shellFlow_deriv {f : ℝ → ℝ} {σ₀ : ℝ} (hf : IsConsumptionRate f σ₀)
    (σHat : ℝ) {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 < r) (S : ℝ) :
    HasDerivAt (deriv (shellFlow f σ₀ σHat ρ S))
      (fExt f σ₀ (shellFlow f σ₀ σHat ρ S r) - 2 / r * deriv (shellFlow f σ₀ σHat ρ S) r) r := by
  have hsnd := (hasDerivAt_shellFlowVec hf σHat hρ hr S).snd
  rw [shellVec_def, shellFlowVec_snd_eq_deriv hf σHat hρ hr S] at hsnd
  refine HasDerivAt.congr_of_eventuallyEq hsnd ?_
  filter_upwards [Ioi_mem_nhds hr] with x hx
  exact (shellFlowVec_snd_eq_deriv hf σHat hρ hx S).symm

theorem contDiffOn_shellFlow_Ioi {f : ℝ → ℝ} {σ₀ : ℝ} (hf : IsConsumptionRate f σ₀)
    (σHat : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (S : ℝ) :
    ContDiffOn ℝ 2 (shellFlow f σ₀ σHat ρ S) (Ioi 0) := by
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun r hr ↦ (hasDerivAt_shellFlow hf σHat hρ hr S).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  rw [contDiffOn_one_iff_derivWithin isOpen_Ioi.uniqueDiffOn]
  refine ⟨fun r hr ↦
    (hasDerivAt_shellFlow_deriv hf σHat hρ hr S).differentiableAt.differentiableWithinAt, ?_⟩
  have hderiv_eq : EqOn (derivWithin (deriv (shellFlow f σ₀ σHat ρ S)) (Ioi 0))
      (fun r ↦ fExt f σ₀ (shellFlow f σ₀ σHat ρ S r) -
        2 / r * deriv (shellFlow f σ₀ σHat ρ S) r) (Ioi 0) := fun r hr ↦ by
    rw [derivWithin_of_isOpen isOpen_Ioi hr, (hasDerivAt_shellFlow_deriv hf σHat hρ hr S).deriv]
  refine ContinuousOn.congr ?_ hderiv_eq
  exact ((contDiff_fExt hf).continuous.comp_continuousOn
    (continuousOn_shellFlow_Ioi hf σHat hρ S)).sub ((continuousOn_const.div continuousOn_id
      fun (r : ℝ) (hr : r ∈ Ioi 0) ↦ hr.ne').mul ((continuous_snd.comp_continuousOn
        (continuousOn_shellFlowVec_Ioi hf σHat hρ S)).congr fun r hr ↦
        (shellFlowVec_snd_eq_deriv hf σHat hρ hr S).symm))

theorem contDiffOn_shellIVP_Ici {f : ℝ → ℝ} {σ₀ : ℝ} (hf : IsConsumptionRate f σ₀)
    (σHat : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (S : ℝ) :
    ContDiffOn ℝ 2 (shellIVP f σ₀ σHat ρ S) (Ici ρ) := by
  rcases eq_or_lt_of_le hρ with rfl | hρ_pos
  · exact (contDiffOn_shellSolZero_Ici hf σHat).congr fun r _ ↦
      shellIVP_of_nonpos f σ₀ σHat le_rfl S r
  · exact ((contDiffOn_shellFlow_Ioi hf σHat hρ_pos S).mono (Ici_subset_Ioi.mpr hρ_pos)).congr
      fun r _ ↦ shellIVP_of_pos f σ₀ σHat hρ_pos S r

@[simp]
theorem shellIVP_at_rho {f : ℝ → ℝ} {σ₀ : ℝ} (hf : IsConsumptionRate f σ₀)
    (σHat : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (S : ℝ) :
    shellIVP f σ₀ σHat ρ S ρ = σHat := by
  rcases eq_or_lt_of_le hρ with rfl | hρ_pos
  · rw [shellIVP_of_nonpos f σ₀ σHat le_rfl S 0, shellSolZero_at_zero hf]
  · rw [shellIVP_of_pos f σ₀ σHat hρ_pos S ρ, shellFlow_at_rho f σ₀ σHat hρ_pos]

private lemma shellFlow_sq_deriv_eq_fExt {f : ℝ → ℝ} {σ₀ : ℝ} (hf : IsConsumptionRate f σ₀)
    (σHat : ℝ) {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 < r) (S : ℝ) :
    r ^ 2 * deriv (shellFlow f σ₀ σHat ρ S) r =
      ρ ^ 2 * S + ∫ s in ρ..r, s ^ 2 * fExt f σ₀ (shellFlow f σ₀ σHat ρ S s) := by
  set v := shellFlow f σ₀ σHat ρ S
  have hc_int : ContinuousOn (fun s ↦ s ^ 2 * fExt f σ₀ (v s)) (Ioi 0) :=
    (continuousOn_pow 2).mul
      ((contDiff_fExt hf).continuous.comp_continuousOn (continuousOn_shellFlow_Ioi hf σHat hρ S))
  have hderiv : ∀ s ∈ uIcc ρ r,
      HasDerivAt (fun x ↦ x ^ 2 * deriv v x) (s ^ 2 * fExt f σ₀ (v s)) s := fun s hs ↦ by
    have hs_pos : 0 < s := by
      rcases le_total ρ r with hle | hle
      · rw [uIcc_of_le hle] at hs; exact hρ.trans_le hs.1
      · rw [uIcc_of_ge hle] at hs; exact hr.trans_le hs.1
    have hd := hasDerivAt_sq_mul_deriv hs_pos.ne' (hasDerivAt_shellFlow_deriv hf σHat hρ hs_pos S)
    convert hd using 1; field_simp [hs_pos.ne']; ring
  have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((hc_int.mono fun s hs ↦ by
      rcases le_total ρ r with hle | hle
      · rw [uIcc_of_le hle] at hs; exact hρ.trans_le hs.1
      · rw [uIcc_of_ge hle] at hs; exact hr.trans_le hs.1).intervalIntegrable)
  have hρ_d : deriv v ρ = S := by
    rw [← shellFlowVec_snd_eq_deriv hf σHat hρ hρ S, shellFlowVec_snd_at_rho f σ₀ σHat hρ S]
  dsimp [v] at *; rw [hρ_d] at hint_eq; linarith

theorem shellIVP_ge_sigmaHat {f : ℝ → ℝ} {σ₀ σHat : ℝ} (hf : IsConsumptionRate f σ₀)
    (hHat : σ₀ ≤ σHat) {ρ S : ℝ} (hρ : 0 ≤ ρ) (hS : 0 ≤ S) :
    ∀ r ∈ Ici ρ, σHat ≤ shellIVP f σ₀ σHat ρ S r := by
  rcases eq_or_lt_of_le hρ with rfl | hρ_pos
  · intro r hr
    rw [shellIVP_of_nonpos f σ₀ σHat le_rfl S r]; exact shellSolZero_ge_sigmaHat hf hHat hr
  · intro r hr; rw [shellIVP_of_pos f σ₀ σHat hρ_pos S r]
    by_contra hlt; push Not at hlt
    set v := shellFlow f σ₀ σHat ρ S
    have hv_cont : ContinuousOn v (Icc ρ r) :=
      (continuousOn_shellFlow_Ioi hf σHat hρ_pos S).mono fun _ h ↦ hρ_pos.trans_le h.1
    obtain ⟨Mf, hMf0, hMf_lip, _⟩ := exists_lipschitz_fExt hf
    set T_set : Set ℝ := {t ∈ Icc ρ r | ∀ s ∈ Icc ρ t, σHat ≤ v s}
    have hρT : ρ ∈ T_set := ⟨left_mem_Icc.mpr hr, fun s hs ↦ by
      obtain rfl : s = ρ := le_antisymm hs.2 hs.1
      dsimp [v]; rw [shellFlow_at_rho f σ₀ σHat hρ_pos S]⟩
    have hT_bdd : BddAbove T_set := ⟨r, fun _ ht ↦ ht.1.2⟩
    set b : ℝ := sSup T_set
    have hb_ge : ρ ≤ b := le_csSup hT_bdd hρT
    have hb_le : b ≤ r := csSup_le ⟨ρ, hρT⟩ fun _ h ↦ h.1.2
    have hv_left : ∀ s ∈ Ico ρ b, σHat ≤ v s := fun s hs ↦ by
      obtain ⟨t, ht, hst⟩ := (lt_csSup_iff hT_bdd ⟨ρ, hρT⟩).mp hs.2; exact ht.2 s ⟨hs.1, hst.le⟩
    have hv_at_b : ContinuousAt v b := (continuousOn_shellFlow_Ioi hf σHat hρ_pos S).continuousAt
      (Ioi_mem_nhds (hρ_pos.trans_le hb_ge))
    have hvb_ge : σHat ≤ v b := by
      rcases eq_or_lt_of_le hb_ge with h_eq | hρb
      · rw [← h_eq]; dsimp [v]; rw [shellFlow_at_rho f σ₀ σHat hρ_pos S]
      · exact ge_of_tendsto (hv_at_b.tendsto.mono_left nhdsWithin_le_nhds)
          (Filter.eventually_of_mem (Ioo_mem_nhdsLT hρb) fun x hx ↦ hv_left x ⟨hx.1.le, hx.2⟩)
    have hb_lt_r : b < r := lt_of_le_of_ne hb_le fun h ↦ by linarith [h ▸ hvb_ge]
    have hvb_eq : v b = σHat := by
      refine le_antisymm ?_ hvb_ge; by_contra hgt; push Not at hgt
      obtain ⟨δ₀, hδ₀, hball⟩ := Metric.continuousAt_iff.mp hv_at_b (v b - σHat) (by linarith)
      set t₁ : ℝ := min r (b + δ₀ / 2)
      refine (le_csSup hT_bdd ⟨⟨hb_ge.trans (le_min hb_lt_r.le (by linarith)), min_le_left _ _⟩,
        fun s hs ↦ ?_⟩).not_gt (lt_min hb_lt_r (by linarith) : b < t₁)
      by_cases hsb : s < b
      · exact hv_left s ⟨hs.1, hsb⟩
      · have hle : s ≤ b + δ₀ / 2 := hs.2.trans (min_le_right _ _)
        have hd := hball (by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (not_lt.mp hsb))]; linarith)
        rw [Real.dist_eq] at hd; linarith [(abs_lt.mp hd).1]
    set δ : ℝ := 1 / (2 * (Mf + 1)); have hδ : 0 < δ := by positivity
    set T₁ : ℝ := min r (b + δ); have hb_lt_T₁ : b < T₁ := lt_min hb_lt_r (by linarith)
    have hT₁_le_r : T₁ ≤ r := min_le_left _ _
    obtain ⟨s₁, hs₁, hvs₁⟩ : ∃ s₁ ∈ Ioc b T₁, v s₁ < σHat := by
      by_contra hall; push Not at hall
      exact (le_csSup hT_bdd ⟨⟨hb_ge.trans hb_lt_T₁.le, hT₁_le_r⟩, fun s hs ↦ by
        rcases lt_trichotomy s b with hlt_b | heq_b | hgt_b
        exacts [hv_left s ⟨hs.1, hlt_b⟩, heq_b ▸ hvb_ge, hall s ⟨hgt_b, hs.2⟩]⟩).not_gt hb_lt_T₁
    obtain ⟨t₀, ht₀, ht₀_max⟩ := isCompact_Icc.exists_isMaxOn ⟨b, left_mem_Icc.mpr hb_lt_T₁.le⟩
      (ContinuousOn.sup (continuousOn_const.sub (hv_cont.mono (Icc_subset_Icc hb_ge hT₁_le_r)))
        continuousOn_const)
    set M : ℝ := max (σHat - v t₀) 0; have hM_nn : 0 ≤ M := le_max_right _ _
    have hM_pos : 0 < M :=
      lt_of_lt_of_le ((sub_pos.mpr hvs₁).trans_le (le_max_left _ _)) (ht₀_max ⟨hs₁.1.le, hs₁.2⟩)
    have hge_all : ∀ s ∈ Icc b T₁, -Mf * M ≤ fExt f σ₀ (v s) := fun s hs ↦ by
      by_cases hvs : σHat ≤ v s
      · exact (by nlinarith : -Mf * M ≤ 0).trans
          (by rw [fExt_eq_of_ge (hHat.trans hvs)]; exact hf.nonneg (hHat.trans hvs))
      · push Not at hvs
        have h1 : |fExt f σ₀ σHat - fExt f σ₀ (v s)| ≤ Mf * |σHat - v s| := by
          simpa [Real.dist_eq, Real.coe_toNNReal _ hMf0] using hMf_lip.dist_le_mul σHat (v s)
        rw [abs_of_pos (sub_pos.mpr hvs)] at h1
        have hdiff_le : fExt f σ₀ σHat - fExt f σ₀ (v s) ≤ Mf * M :=
          (le_abs_self _).trans (h1.trans (mul_le_mul_of_nonneg_left
            ((le_max_left _ _).trans (ht₀_max hs)) hMf0))
        have hfHat : 0 ≤ fExt f σ₀ σHat := by rw [fExt_eq_of_ge hHat]; exact hf.nonneg hHat
        linarith
    have hderiv_lb : ∀ s ∈ Icc b T₁, -(δ * Mf * M) ≤ deriv v s := fun s hs ↦ by
      have hs_pos : 0 < s := hρ_pos.trans_le (hb_ge.trans hs.1)
      have hc_f : ContinuousOn (fun x ↦ x ^ 2 * fExt f σ₀ (v x)) (Icc ρ s) :=
        (continuousOn_pow 2).mul ((contDiff_fExt hf).continuous.comp_continuousOn
          (hv_cont.mono (Icc_subset_Icc_right (hs.2.trans hT₁_le_r))))
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        ((hc_f.mono (Icc_subset_Icc_right hs.1)).intervalIntegrable_of_Icc (μ := volume) hb_ge)
        ((hc_f.mono (Icc_subset_Icc_left hb_ge)).intervalIntegrable_of_Icc (μ := volume) hs.1)
      have hnonneg1 : 0 ≤ ∫ x in ρ..b, x ^ 2 * fExt f σ₀ (v x) :=
        intervalIntegral.integral_nonneg hb_ge fun x hx ↦ by
          have hx_ge : σHat ≤ v x := by
            rcases eq_or_lt_of_le hx.2 with rfl | hxlt; exacts [hvb_ge, hv_left x ⟨hx.1, hxlt⟩]
          rw [fExt_eq_of_ge (hHat.trans hx_ge)]
          exact mul_nonneg (sq_nonneg x) (hf.nonneg (hHat.trans hx_ge))
      have hm := intervalIntegral.integral_mono_on hs.1
        (continuousOn_const.intervalIntegrable_of_Icc (μ := volume) hs.1)
        ((hc_f.mono (Icc_subset_Icc_left hb_ge)).intervalIntegrable_of_Icc (μ := volume) hs.1)
        fun x hx ↦ by
          have hx2 : x ^ 2 ≤ s ^ 2 := by nlinarith [hρ_pos.le.trans (hb_ge.trans hx.1), hx.2]
          calc s ^ 2 * (-Mf * M) ≤ x ^ 2 * (-Mf * M) :=
                mul_le_mul_of_nonpos_right hx2 (by nlinarith)
            _ ≤ x ^ 2 * fExt f σ₀ (v x) :=
                mul_le_mul_of_nonneg_left (hge_all x ⟨hx.1, hx.2.trans hs.2⟩) (sq_nonneg x)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hm
      have hsq := shellFlow_sq_deriv_eq_fExt hf σHat hρ_pos hs_pos S
      have hsb : s - b ≤ δ := by linarith [hs.2, min_le_right r (b + δ)]
      have hρS : 0 ≤ ρ ^ 2 * S := by positivity
      have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs_pos
      have : 0 ≤ s ^ 2 * Mf * M := by positivity
      have h1 : -(δ * Mf * M * s ^ 2) ≤ (s - b) * (s ^ 2 * (-Mf * M)) := by nlinarith
      nlinarith
    have hc_dv : ContinuousOn (deriv v) (Icc b t₀) :=
      (continuous_snd.comp_continuousOn ((continuousOn_shellFlowVec_Ioi hf σHat hρ_pos S).mono
        fun x (hx : x ∈ Icc b t₀) ↦ hρ_pos.trans_le (hb_ge.trans hx.1))).congr fun s hs ↦
          (shellFlowVec_snd_eq_deriv hf σHat hρ_pos (hρ_pos.trans_le (hb_ge.trans hs.1)) S).symm
    have hftc : v t₀ - v b = ∫ s in b..t₀, deriv v s :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ by
        rw [uIcc_of_le ht₀.1] at hs
        exact (hasDerivAt_shellFlow hf σHat hρ_pos
          (hρ_pos.trans_le (hb_ge.trans hs.1)) S).congr_deriv
          (shellFlowVec_snd_eq_deriv hf σHat hρ_pos (hρ_pos.trans_le (hb_ge.trans hs.1)) S))
        (hc_dv.intervalIntegrable_of_Icc ht₀.1)).symm
    have hm := intervalIntegral.integral_mono_on ht₀.1
      (continuousOn_const.intervalIntegrable_of_Icc (μ := volume) ht₀.1)
      (hc_dv.intervalIntegrable_of_Icc (μ := volume) ht₀.1)
      fun s hs ↦ hderiv_lb s ⟨hs.1, hs.2.trans ht₀.2⟩
    rw [intervalIntegral.integral_const, smul_eq_mul, ← hftc] at hm
    have htb : t₀ - b ≤ δ := by linarith [ht₀.2, min_le_right r (b + δ)]
    have h1 : δ * Mf ≤ 1 / 2 := by rw [show δ * Mf = Mf / (2 * (Mf + 1)) by dsimp [δ]; ring,
      div_le_iff₀ (by positivity)]; linarith
    have h2 : δ ≤ 1 / 2 := by
      dsimp [δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have : 0 ≤ δ * Mf * M := by positivity
    linarith [max_le (by nlinarith : σHat - v t₀ ≤ 1 / 4 * M) (by positivity : (0 : ℝ) ≤ 1 / 4 * M)]

theorem shellIVP_sq_derivWithin_eq {f : ℝ → ℝ} {σ₀ σHat ρ S r : ℝ}
    (hf : IsConsumptionRate f σ₀) (hHat : σ₀ ≤ σHat) (hρ : 0 ≤ ρ) (hS : 0 ≤ S)
    (hr : r ∈ Ici ρ) (hr0 : 0 < r) :
    r ^ 2 * derivWithin (shellIVP f σ₀ σHat ρ S) (Ici ρ) r =
      ρ ^ 2 * S + ∫ s in ρ..r, s ^ 2 * f (shellIVP f σ₀ σHat ρ S s) := by
  rcases eq_or_lt_of_le hρ with rfl | hρ_pos
  · have hcongr : EqOn (shellIVP f σ₀ σHat 0 S) (shellSolZero f σ₀ σHat) (Ici 0) :=
      fun x _ ↦ shellIVP_of_nonpos f σ₀ σHat le_rfl S x
    rw [derivWithin_congr hcongr (hcongr hr), derivWithin_of_mem_nhds (Ici_mem_nhds hr0),
      (hasDerivAt_shellSolZero_pos hf σHat hr0).deriv,
      shellSolZero_deriv_eq_div_sq hf σHat hr0, zero_pow two_ne_zero, zero_mul, zero_add]
    have hmul : r ^ 2 * ((1 / r ^ 2) * ∫ s in (0 : ℝ)..r,
        s ^ 2 * fExt f σ₀ (shellSolZero f σ₀ σHat s)) =
        ∫ s in (0 : ℝ)..r, s ^ 2 * fExt f σ₀ (shellSolZero f σ₀ σHat s) := by
      field_simp [hr0.ne']
    rw [hmul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hr0.le] at hs
    rw [shellIVP_of_nonpos f σ₀ σHat le_rfl S s,
      fExt_eq_of_ge (hHat.trans (shellSolZero_ge_sigmaHat hf hHat hs.1))]
  · have hcongr : EqOn (shellIVP f σ₀ σHat ρ S) (shellFlow f σ₀ σHat ρ S) (Ici ρ) :=
      fun x _ ↦ shellIVP_of_pos f σ₀ σHat hρ_pos S x
    have hd_eq : derivWithin (shellIVP f σ₀ σHat ρ S) (Ici ρ) r =
        deriv (shellFlow f σ₀ σHat ρ S) r := by
      rw [derivWithin_congr hcongr (hcongr hr)]
      exact ((hasDerivAt_shellFlow hf σHat hρ_pos hr0 S).differentiableAt.hasDerivAt
        ).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici ρ r hr)
    rw [hd_eq, shellFlow_sq_deriv_eq_fExt hf σHat hρ_pos hr0 S]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hr] at hs
    have hge : σHat ≤ shellIVP f σ₀ σHat ρ S s := shellIVP_ge_sigmaHat hf hHat hρ_pos.le hS s hs.1
    rw [shellIVP_of_pos f σ₀ σHat hρ_pos S s] at hge ⊢
    rw [fExt_eq_of_ge (hHat.trans hge)]

theorem shellIVP_sq_deriv_eq {f : ℝ → ℝ} {σ₀ σHat ρ S r : ℝ}
    (hf : IsConsumptionRate f σ₀) (hHat : σ₀ ≤ σHat) (hρ : 0 ≤ ρ) (hS : 0 ≤ S)
    (hr : r ∈ Ioi ρ) :
    r ^ 2 * deriv (shellIVP f σ₀ σHat ρ S) r =
      ρ ^ 2 * S + ∫ s in ρ..r, s ^ 2 * f (shellIVP f σ₀ σHat ρ S s) := by
  rw [← derivWithin_of_mem_nhds (Ici_mem_nhds hr)]
  exact shellIVP_sq_derivWithin_eq hf hHat hρ hS hr.le (hρ.trans_lt hr)

theorem shellIVP_isProliferatingIVP {f : ℝ → ℝ} {σ₀ σHat ρ S b : ℝ}
    (hf : IsConsumptionRate f σ₀) (hHat : σ₀ ≤ σHat) (hρ : 0 ≤ ρ) (hS : 0 ≤ S)
    (hρ0 : ρ = 0 → S = 0) (hb : ρ < b) :
    IsProliferatingIVP f σ₀ σHat ρ S b (shellIVP f σ₀ σHat ρ S) where
  rho_lt := hb
  continuousOn := (contDiffOn_shellIVP_Ici hf σHat hρ S).continuousOn.mono Ico_subset_Ici_self
  contDiffOn_Ioo := (contDiffOn_shellIVP_Ici hf σHat hρ S).mono fun _ h ↦ h.1.le
  ge_sigma0 r hr := hHat.trans (shellIVP_ge_sigmaHat hf hHat hρ hS r hr.1)
  at_rho := shellIVP_at_rho hf σHat hρ S
  derivWithin_rho := by
    rcases eq_or_lt_of_le hρ with rfl | hρ_pos
    · obtain rfl : S = 0 := hρ0 rfl
      exact (shellSolZero_isProliferatingIVP hf hHat hb).derivWithin_rho.congr
        (fun x _ ↦ shellIVP_of_nonpos f σ₀ σHat le_rfl 0 x)
        (shellIVP_of_nonpos f σ₀ σHat le_rfl 0 0)
    · have hd : HasDerivWithinAt (shellFlow f σ₀ σHat ρ S) S (Ico ρ b) ρ := by
        have h1 : HasDerivWithinAt (shellFlow f σ₀ σHat ρ S)
            (shellFlowVec f σ₀ σHat ρ S ρ).2 (Ico ρ b) ρ :=
          (hasDerivAt_shellFlow hf σHat hρ_pos hρ_pos S).hasDerivWithinAt
        rwa [shellFlowVec_snd_at_rho f σ₀ σHat hρ_pos S] at h1
      exact hd.congr
        (fun x _ ↦ shellIVP_of_pos f σ₀ σHat hρ_pos S x)
        (shellIVP_of_pos f σ₀ σHat hρ_pos S ρ)
  ode r hr := by
    have hr0 : 0 < r := hρ.trans_lt hr.1
    rcases eq_or_lt_of_le hρ with rfl | hρ_pos
    · have hfn : shellIVP f σ₀ σHat 0 S = shellSolZero f σ₀ σHat :=
        funext fun x ↦ shellIVP_of_nonpos f σ₀ σHat le_rfl S x
      rw [hfn]; exact (shellSolZero_isProliferatingIVP hf hHat hb).ode r hr
    · have hfn : shellIVP f σ₀ σHat ρ S = shellFlow f σ₀ σHat ρ S :=
        funext fun x ↦ shellIVP_of_pos f σ₀ σHat hρ_pos S x
      have hge := hHat.trans (shellIVP_ge_sigmaHat hf hHat hρ_pos.le hS r hr.1.le)
      rw [hfn, radialLaplacian_def, (hasDerivAt_shellFlow_deriv hf σHat hρ_pos hr0 S).deriv]
      rw [hfn] at hge; rw [fExt_eq_of_ge hge]; ring

theorem eqOn_shellIVP_of_isProliferatingIVP {f : ℝ → ℝ} {σ₀ σHat ρ S b : ℝ} {v : ℝ → ℝ}
    (hf : IsConsumptionRate f σ₀) (hρ : 0 ≤ ρ) (hρ0 : ρ = 0 → S = 0)
    (hv : IsProliferatingIVP f σ₀ σHat ρ S b v) :
    EqOn v (shellIVP f σ₀ σHat ρ S) (Ico ρ b) := by
  rcases eq_or_lt_of_le hρ with rfl | hρ_pos
  · obtain rfl : S = 0 := hρ0 rfl
    intro r hr; rw [shellIVP_of_nonpos f σ₀ σHat le_rfl 0 r]
    exact eq_shellSolZero_of_isProliferatingIVP hf hv hr
  · intro r hr; rw [shellIVP_of_pos f σ₀ σHat hρ_pos S r]
    rcases eq_or_lt_of_le hr.1 with rfl | hρr
    · rw [hv.at_rho, shellFlow_at_rho f σ₀ σHat hρ_pos S]
    · have hcont_v : ContinuousOn v (Icc ρ r) := hv.continuousOn.mono (Icc_subset_Ico_right hr.2)
      let g : ℝ → ℝ := fun s ↦ s ^ 2 * fExt f σ₀ (v s)
      have hg_cont : ContinuousOn g (Icc ρ r) :=
        (continuousOn_pow 2).mul ((contDiff_fExt hf).continuous.comp_continuousOn hcont_v)
      have h_int_pair : ∀ ε s : ℝ, ρ < ε → ε ≤ s → s ≤ r →
          s ^ 2 * deriv v s - ε ^ 2 * deriv v ε = ∫ t in ε..s, g t := fun ε s hρε hεs hsr ↦ by
        rcases eq_or_lt_of_le hεs with rfl | hεs_lt
        · simp
        · have hd : ∀ t ∈ uIcc ε s, HasDerivAt (fun x ↦ x ^ 2 * deriv v x) (g t) t := fun t ht ↦ by
            rw [uIcc_of_le hεs_lt.le] at ht
            have ht_mem : t ∈ Ioo ρ b := ⟨hρε.trans_le ht.1, (ht.2.trans hsr).trans_lt hr.2⟩
            have h1 := hasDerivAt_sq_mul_deriv_of_contDiffOn isOpen_Ioo ht_mem
              (hρ_pos.trans ht_mem.1).ne' hv.contDiffOn_Ioo
            rwa [hv.ode t ht_mem,
              ← fExt_eq_of_ge (f := f) (hv.ge_sigma0 t (Ioo_subset_Ico_self ht_mem))] at h1
          exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd
            ((hg_cont.mono (Icc_subset_Icc hρε.le hsr)).intervalIntegrable_of_Icc
              (μ := volume) hεs_lt.le)).symm
      set C : ℝ := r ^ 2 * deriv v r - ∫ t in ρ..r, g t
      have hC_eq : ∀ ε ∈ Ioc ρ r, ε ^ 2 * deriv v ε = C + ∫ t in ρ..ε, g t := fun ε hε ↦ by
        have hsum := intervalIntegral.integral_add_adjacent_intervals
          ((hg_cont.mono (Icc_subset_Icc_right hε.2)).intervalIntegrable_of_Icc
            (μ := volume) hε.1.le)
          ((hg_cont.mono (Icc_subset_Icc_left hε.1.le)).intervalIntegrable_of_Icc
            (μ := volume) hε.2)
        have hp := h_int_pair ε r hε.1 hε.2 le_rfl
        have hC_def : C = r ^ 2 * deriv v r - ∫ t in ρ..r, g t := rfl; linarith
      let G_int : ℝ → ℝ := fun x ↦ (C + ∫ t in ρ..x, g t) / x ^ 2
      have hprim_cont : ContinuousOn (fun x ↦ C + ∫ t in ρ..x, g t) (Icc ρ r) := by
        let g_ext : ℝ → ℝ := fun t ↦ g (projIcc ρ r hρr.le t)
        have hg_ext_c : Continuous g_ext := hg_cont.comp_continuous
          (continuous_subtype_val.comp continuous_projIcc) fun _ ↦ Subtype.prop _
        exact continuousOn_const.add ((intervalIntegral.continuous_primitive
          (fun a b ↦ hg_ext_c.intervalIntegrable a b) ρ).continuousOn.congr fun x hx ↦
            intervalIntegral.integral_congr fun s hs ↦ by
              rw [uIcc_of_le hx.1] at hs; dsimp [g_ext]
              rw [projIcc_of_mem hρr.le ⟨hs.1, hs.2.trans hx.2⟩])
      have hG_lim : Tendsto G_int (𝓝[>] ρ) (𝓝 (C / ρ ^ 2)) := by
        have hprim := ((hprim_cont ρ (left_mem_Icc.mpr hρr.le)).tendsto.div
          ((continuous_pow 2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (pow_ne_zero 2 hρ_pos.ne')).mono_left
          (nhdsWithin_mono ρ fun x (hx : x ∈ Ioo ρ r) ↦ ⟨hx.1.le, hx.2.le⟩)
        rw [intervalIntegral.integral_same, add_zero] at hprim
        exact hprim.mono_left (nhdsWithin_le_iff.mpr (Ioo_mem_nhdsGT hρr))
      have hC_val : C = ρ ^ 2 * S := by
        have hslope_lim : Tendsto (slope v ρ) (𝓝[>] ρ) (𝓝 S) :=
          (hasDerivWithinAt_iff_tendsto_slope.mp hv.derivWithin_rho).mono_left
            (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsGT hρr) fun x hx ↦
              ⟨⟨hx.1.le, hx.2.trans hr.2⟩, hx.1.ne'⟩))
        let x : ℕ → ℝ := fun n ↦ ρ + (r - ρ) / (n + 2)
        have hx_mem : ∀ n : ℕ, x n ∈ Ioo ρ r := fun n ↦
          ⟨by dsimp [x]; linarith [div_pos (sub_pos.mpr hρr) (by positivity : (0 : ℝ) < n + 2)],
           by dsimp [x]; linarith [div_le_self (sub_pos.mpr hρr).le (by linarith : (1 : ℝ) ≤ n + 2),
             div_lt_self (sub_pos.mpr hρr) (by linarith : (1 : ℝ) < n + 2)]⟩
        have hex : ∀ n : ℕ, ∃ c ∈ Ioo ρ (x n), deriv v c = slope v ρ (x n) := fun n ↦ by
          rw [slope_def_field]
          exact exists_deriv_eq_slope v (hx_mem n).1
            (hcont_v.mono (Icc_subset_Icc_right (hx_mem n).2.le))
            fun t ht ↦ ((hv.contDiffOn_Ioo.differentiableOn two_ne_zero t
              ⟨ht.1, (ht.2.trans_le (hx_mem n).2.le).trans hr.2⟩).differentiableAt
              (isOpen_Ioo.mem_nhds ⟨ht.1, (ht.2.trans_le (hx_mem n).2.le).trans hr.2⟩)
              ).differentiableWithinAt
        let c : ℕ → ℝ := fun n ↦ (hex n).choose
        have hc_mem : ∀ n, c n ∈ Ioo ρ (x n) := fun n ↦ (hex n).choose_spec.1
        have hx_lim : Tendsto x atTop (𝓝 ρ) := by
          simpa [x] using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
            (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop))
        have hc_tend : Tendsto c atTop (𝓝[>] ρ) := tendsto_nhdsWithin_iff.mpr
          ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hx_lim
            (fun n ↦ (hc_mem n).1.le) (fun n ↦ (hc_mem n).2.le),
           Eventually.of_forall fun n ↦ (hc_mem n).1⟩
        have hx_tend : Tendsto x atTop (𝓝[>] ρ) :=
          tendsto_nhdsWithin_iff.mpr ⟨hx_lim, Eventually.of_forall fun n ↦ (hx_mem n).1⟩
        have h_eq := tendsto_nhds_unique (hG_lim.comp hc_tend)
          ((hslope_lim.comp hx_tend).congr fun n ↦ by
            have hcv : deriv v (c n) = G_int (c n) := eq_div_of_mul_eq
              (sq_pos_of_pos (hρ_pos.trans (hc_mem n).1)).ne'
              (by linarith [hC_eq (c n) ⟨(hc_mem n).1, (hc_mem n).2.le.trans (hx_mem n).2.le⟩])
            dsimp [Function.comp_apply]; rw [← (hex n).choose_spec.2, hcv])
        rw [div_eq_iff (pow_ne_zero 2 hρ_pos.ne')] at h_eq; linarith
      let γ : ℝ → ℝ × ℝ := fun t ↦ if t = ρ then (σHat, S) else (v t, deriv v t)
      have hγ_cont : ContinuousOn γ (Icc ρ r) := fun t ht ↦ by
        rcases eq_or_lt_of_le ht.1 with rfl | hρt
        · have hv_t : Tendsto v (𝓝[Ioc ρ r] ρ) (𝓝 σHat) := by
            rw [← hv.at_rho]
            exact (hcont_v ρ ht).tendsto.mono_left (nhdsWithin_mono ρ Ioc_subset_Icc_self)
          have hg_t : Tendsto G_int (𝓝[Ioc ρ r] ρ) (𝓝 S) := by
            have h0 := hG_lim.mono_left (nhdsWithin_mono ρ fun x (hx : x ∈ Ioc ρ r) ↦ hx.1)
            rwa [hC_val, mul_div_cancel_left₀ _ (pow_ne_zero 2 hρ_pos.ne')] at h0
          have hγ_at : γ ρ = (σHat, S) := by simp [γ]
          rw [ContinuousWithinAt, hγ_at, ← insert_left_Ioc hρr.le, nhdsWithin_insert, tendsto_sup]
          refine ⟨by rw [Tendsto, Filter.map_pure, hγ_at]; exact pure_le_nhds _,
            (hv_t.prodMk_nhds hg_t).congr'
              (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx ↦ ?_)⟩
          have hdv_x : deriv v x = G_int x := eq_div_of_mul_eq
            (sq_pos_of_pos (hρ_pos.trans hx.1)).ne' (by linarith [hC_eq x hx])
          simp [γ, hx.1.ne', hdv_x]
        · have hnhds : Ioc ρ r ∈ 𝓝[Icc ρ r] t :=
            mem_nhdsWithin.mpr ⟨Ioi ρ, isOpen_Ioi, hρt, fun x hx ↦ ⟨hx.1, hx.2.2⟩⟩
          have hγ_ioc : ContinuousOn (fun x ↦ (v x, deriv v x)) (Ioc ρ r) :=
            (hcont_v.mono Ioc_subset_Icc_self).prodMk
              (((hprim_cont.mono Ioc_subset_Icc_self).div (continuousOn_pow 2)
                fun x hx ↦ pow_ne_zero 2 (hρ_pos.trans hx.1).ne').congr fun x hx ↦
                eq_div_of_mul_eq (sq_pos_of_pos (hρ_pos.trans hx.1)).ne'
                  (mul_comm (deriv v x) (x ^ 2) ▸ hC_eq x hx))
          exact ContinuousWithinAt.congr_of_eventuallyEq
            ((hγ_ioc t ⟨hρt, ht.2⟩).mono_left
              (le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr hnhds)))
            (Filter.eventually_of_mem hnhds fun x hx ↦ by simp [γ, hx.1.ne'])
            (by simp [γ, hρt.ne'])
      have hγ_deriv : ∀ t ∈ Ioo ρ r, HasDerivAt γ (shellVec f σ₀ t (γ t)) t := fun t ht ↦ by
        have ht_mem : t ∈ Ioo ρ b := ⟨ht.1, ht.2.trans hr.2⟩
        have h1 : HasDerivAt v (deriv v t) t :=
          ((hv.contDiffOn_Ioo.differentiableOn two_ne_zero t ht_mem).differentiableAt
            (isOpen_Ioo.mem_nhds ht_mem)).hasDerivAt
        have h2 : HasDerivAt (deriv v) (fExt f σ₀ (v t) - 2 / t * deriv v t) t := by
          have hd2 := ((hv.contDiffOn_Ioo.deriv_of_isOpen isOpen_Ioo (m := 1) le_rfl
            ).differentiableOn one_ne_zero t ht_mem).differentiableAt
            (isOpen_Ioo.mem_nhds ht_mem) |>.hasDerivAt
          have hode := hv.ode t ht_mem; rw [radialLaplacian_def] at hode
          rw [fExt_eq_of_ge (hv.ge_sigma0 t (Ioo_subset_Ico_self ht_mem))]
          convert hd2 using 1; linarith
        rw [show γ t = (v t, deriv v t) by simp [γ, ht.1.ne'], shellVec_def]
        exact HasDerivAt.congr_of_eventuallyEq (h1.prodMk h2)
          (Filter.eventually_of_mem (Ioi_mem_nhds ht.1) fun x hx ↦ by simp [γ, hx.ne'])
      obtain ⟨K, _, hK_lip⟩ := lipschitz_shellVec (a := ρ) (b := r) hf hρ_pos
      have heq_flow := ODE.eq_nonautFlow_of_hasDerivAt (F := shellVec f σ₀)
        (a := ρ) (b := r) (K := K) (t₀ := ρ) (left_mem_Icc.mpr hρr.le)
        (continuousOn_shellVec hf hρ_pos) hK_lip (x₀ := (σHat, S)) hγ_cont
        (by simp [γ]) hγ_deriv (right_mem_Icc.mpr hρr.le)
      have hr_γ : (γ r).1 = v r := by simp [γ, hρr.ne']
      rw [← hr_γ, heq_flow,
        ← shellFlowVec_eq_nonautFlow hf hρ_pos (left_mem_Icc.mpr hρr.le) (right_mem_Icc.mpr hρr.le),
        shellFlow_def]

theorem deriv_shellIVP_pos {f : ℝ → ℝ} {σ₀ σHat ρ S r : ℝ}
    (hf : IsConsumptionRate f σ₀) (hHat : σ₀ < σHat) (hρ : 0 ≤ ρ) (hS : 0 ≤ S)
    (hr : r ∈ Ioi ρ) :
    0 < deriv (shellIVP f σ₀ σHat ρ S) r := by
  have hρr : ρ < r := hr; have hr0 : 0 < r := hρ.trans_lt hρr
  have hsq := shellIVP_sq_deriv_eq hf hHat.le hρ hS hr
  have hc_int : ContinuousOn (fun s ↦ s ^ 2 * f (shellIVP f σ₀ σHat ρ S s)) (Icc ρ r) :=
    (continuousOn_pow 2).mul (hf.contDiffOn.continuousOn.comp
      ((contDiffOn_shellIVP_Ici hf σHat hρ S).continuousOn.mono Icc_subset_Ici_self)
      fun s hs ↦ hHat.le.trans (shellIVP_ge_sigmaHat hf hHat.le hρ hS s hs.1))
  have hint_pos : 0 < ∫ s in ρ..r, s ^ 2 * f (shellIVP f σ₀ σHat ρ S s) :=
    intervalIntegral.integral_pos hρr hc_int
      (fun s hs ↦ mul_nonneg (sq_nonneg s)
        (hf.nonneg (hHat.le.trans (shellIVP_ge_sigmaHat hf hHat.le hρ hS s hs.1.le))))
      ⟨(ρ + r) / 2, ⟨by linarith, by linarith⟩, by
        have hm : ρ ≤ (ρ + r) / 2 := by linarith
        exact mul_pos (sq_pos_of_pos (by linarith))
          (hf.pos (lt_of_lt_of_le hHat (shellIVP_ge_sigmaHat hf hHat.le hρ hS _ hm)))⟩
  have hρS : 0 ≤ ρ ^ 2 * S := by positivity
  exact (mul_pos_iff_of_pos_left (sq_pos_of_pos hr0)).mp (by linarith)

theorem strictMonoOn_shellIVP_r {f : ℝ → ℝ} {σ₀ σHat ρ S : ℝ}
    (hf : IsConsumptionRate f σ₀) (hHat : σ₀ < σHat) (hρ : 0 ≤ ρ) (hS : 0 ≤ S) :
    StrictMonoOn (shellIVP f σ₀ σHat ρ S) (Ici ρ) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici ρ)
    (contDiffOn_shellIVP_Ici hf σHat hρ S).continuousOn fun r hr ↦ ?_
  rw [interior_Ici] at hr; exact deriv_shellIVP_pos hf hHat hρ hS hr

theorem tendsto_shellIVP_atTop {f : ℝ → ℝ} {σ₀ σHat ρ S : ℝ}
    (hf : IsConsumptionRate f σ₀) (hHat : σ₀ < σHat) (hρ : 0 ≤ ρ) (hS : 0 ≤ S) :
    Tendsto (shellIVP f σ₀ σHat ρ S) atTop atTop := by
  set v := shellIVP f σ₀ σHat ρ S
  set R₀ : ℝ := 2 * ρ + 2; have hρR₀ : ρ < R₀ := by dsimp [R₀]; linarith
  set c : ℝ := f σHat / 4 * R₀; have hc : 0 < c := by have := hf.pos hHat; positivity
  refine tendsto_atTop_mono' atTop (f₁ := fun r ↦ v R₀ + c * (r - R₀)) ?_
    (tendsto_const_nhds.add_atTop (tendsto_const_nhds.pos_mul_atTop hc
      (tendsto_atTop_add_const_right atTop (-R₀) tendsto_id)))
  filter_upwards [eventually_ge_atTop R₀] with r hr
  have hcont_dv : ContinuousOn (deriv v) (Icc R₀ r) :=
    (((contDiffOn_shellIVP_Ici hf σHat hρ S).derivWithin (uniqueDiffOn_Ici ρ)
      (m := 1) le_rfl).continuousOn.mono fun x (hx : x ∈ Icc R₀ r) ↦ hρR₀.le.trans hx.1).congr
      fun s hs ↦ (derivWithin_of_mem_nhds (Ici_mem_nhds (hρR₀.trans_le hs.1))).symm
  have hftc : v r - v R₀ = ∫ s in R₀..r, deriv v s :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ by
      rw [uIcc_of_le hr] at hs; have hs_gt : ρ < s := hρR₀.trans_le hs.1
      exact ((contDiffOn_shellIVP_Ici hf σHat hρ S).differentiableOn two_ne_zero s
        hs_gt.le).differentiableAt (Ici_mem_nhds hs_gt) |>.hasDerivAt)
      (hcont_dv.intervalIntegrable_of_Icc hr)).symm
  have hlb : ∀ s ∈ Icc R₀ r, c ≤ deriv v s := fun s hs ↦ by
    have hsρ : ρ < s := hρR₀.trans_le hs.1; have hs0 : 0 < s := hρ.trans_lt hsρ
    have hsq := shellIVP_sq_deriv_eq hf hHat.le hρ hS hsρ
    have hc_int : ContinuousOn (fun x ↦ x ^ 2 * f (v x)) (Icc ρ s) :=
      (continuousOn_pow 2).mul (hf.contDiffOn.continuousOn.comp
        ((contDiffOn_shellIVP_Ici hf σHat hρ S).continuousOn.mono Icc_subset_Ici_self)
        fun x hx ↦ hHat.le.trans (shellIVP_ge_sigmaHat hf hHat.le hρ hS x hx.1))
    have hint_lb : (s ^ 3 - ρ ^ 3) / 3 * f σHat ≤ ∫ x in ρ..s, x ^ 2 * f (v x) := by
      have hm := intervalIntegral.integral_mono_on hsρ.le
        ((by fun_prop : ContinuousOn (fun x : ℝ ↦ x ^ 2 * f σHat) (Icc ρ s)
          ).intervalIntegrable_of_Icc (μ := volume) hsρ.le)
        (hc_int.intervalIntegrable_of_Icc (μ := volume) hsρ.le) fun x hx ↦
          mul_le_mul_of_nonneg_left (hf.strictMonoOn.monotoneOn hHat.le
            (hHat.le.trans (shellIVP_ge_sigmaHat hf hHat.le hρ hS x hx.1))
            (shellIVP_ge_sigmaHat hf hHat.le hρ hS x hx.1)) (sq_nonneg x)
      refine le_trans (le_of_eq ?_) hm; rw [intervalIntegral.integral_mul_const, integral_pow]; ring
    have hρS : 0 ≤ ρ ^ 2 * S := by positivity
    have h1 : ρ ^ 3 ≤ (s / 2) ^ 3 := pow_le_pow_left₀ hρ (by linarith [hs.1]) 3
    have hcube : 7 / 8 * s ^ 3 ≤ s ^ 3 - ρ ^ 3 := by linarith [show (s / 2) ^ 3 = s ^ 3 / 8 by ring]
    have hf_pos : 0 < f σHat := hf.pos hHat; have hs_ge_R₀ : R₀ ≤ s := hs.1
    have hcs2 : c * s ^ 2 ≤ s ^ 2 * deriv v s := by
      calc c * s ^ 2 ≤ (f σHat / 4 * s) * s ^ 2 := by dsimp [c]; gcongr
        _ ≤ (7 / 8 * s ^ 3) / 3 * f σHat := by nlinarith [pow_pos hs0 3]
        _ ≤ (s ^ 3 - ρ ^ 3) / 3 * f σHat := by gcongr
        _ ≤ ρ ^ 2 * S + ∫ x in ρ..s, x ^ 2 * f (v x) := by linarith
        _ = s ^ 2 * deriv v s := hsq.symm
    nlinarith [sq_pos_of_pos hs0]
  have hm := intervalIntegral.integral_mono_on hr
    (continuousOn_const.intervalIntegrable_of_Icc (μ := volume) hr)
    (hcont_dv.intervalIntegrable_of_Icc (μ := volume) hr) hlb
  rw [intervalIntegral.integral_const, smul_eq_mul, ← hftc] at hm; linarith

private lemma shellIVP_ode {f : ℝ → ℝ} {σ₀ σHat ρ S r : ℝ}
    (hf : IsConsumptionRate f σ₀) (hHat : σ₀ ≤ σHat) (hρ : 0 ≤ ρ) (hS : 0 ≤ S) (hr : ρ < r) :
    radialLaplacian (shellIVP f σ₀ σHat ρ S) r = f (shellIVP f σ₀ σHat ρ S r) := by
  rcases eq_or_lt_of_le hρ with rfl | hρ_pos
  · have hfn : shellIVP f σ₀ σHat 0 S = shellIVP f σ₀ σHat 0 0 := funext fun x ↦ by
      simp only [shellIVP_of_nonpos f σ₀ σHat le_rfl]
    rw [hfn]
    exact (shellIVP_isProliferatingIVP hf hHat le_rfl le_rfl (fun _ ↦ rfl) (by linarith)).ode
      r ⟨hr, lt_add_one r⟩
  · exact (shellIVP_isProliferatingIVP hf hHat hρ hS (fun h ↦ absurd h hρ_pos.ne')
      (by linarith)).ode r ⟨hr, lt_add_one r⟩

theorem shellIVP_deriv2_sub_div_gt {f : ℝ → ℝ} {σ₀ σHat ρ S r : ℝ}
    (hf : IsConsumptionRate f σ₀) (hHat : σ₀ < σHat) (hρ : 0 ≤ ρ) (hS : 0 ≤ S) (hr : ρ < r) :
    (ρ ^ 3 / r ^ 3) * (f σHat - 3 * S / ρ) <
      deriv (deriv (shellIVP f σ₀ σHat ρ S)) r - deriv (shellIVP f σ₀ σHat ρ S) r / r := by
  set v := shellIVP f σ₀ σHat ρ S; have hr0 : 0 < r := hρ.trans_lt hr
  have hode := shellIVP_ode hf hHat.le hρ hS hr; rw [radialLaplacian_def] at hode
  have hsq := shellIVP_sq_deriv_eq hf hHat.le hρ hS hr
  have hc1 : ContinuousOn (fun s ↦ s ^ 2 * f (v s)) (Icc ρ r) :=
    (continuousOn_pow 2).mul (hf.contDiffOn.continuousOn.comp
      ((contDiffOn_shellIVP_Ici hf σHat hρ S).continuousOn.mono Icc_subset_Ici_self)
      fun s hs ↦ hHat.le.trans (shellIVP_ge_sigmaHat hf hHat.le hρ hS s hs.1))
  have hc2 : ContinuousOn (fun s : ℝ ↦ s ^ 2 * f (v r)) (Icc ρ r) :=
    (continuousOn_pow 2).mul continuousOn_const
  have hlt_int : ∫ s in ρ..r, s ^ 2 * f (v s) < (r ^ 3 - ρ ^ 3) / 3 * f (v r) := by
    have hpos_diff := intervalIntegral.integral_pos hr (hc2.fun_sub hc1)
      (fun s hs ↦ sub_nonneg.mpr (mul_le_mul_of_nonneg_left (hf.strictMonoOn.monotoneOn
        (hHat.le.trans (shellIVP_ge_sigmaHat hf hHat.le hρ hS s hs.1.le))
        (hHat.le.trans (shellIVP_ge_sigmaHat hf hHat.le hρ hS r hr.le))
        ((strictMonoOn_shellIVP_r hf hHat hρ hS).monotoneOn hs.1.le hr.le hs.2)) (sq_nonneg s)))
      ⟨(ρ + r) / 2, ⟨by linarith, by linarith⟩, by
        have hm : ρ ≤ (ρ + r) / 2 := by linarith
        rw [← mul_sub]
        exact mul_pos (sq_pos_of_pos (by linarith)) (sub_pos.mpr (hf.strictMonoOn
          (hHat.le.trans (shellIVP_ge_sigmaHat hf hHat.le hρ hS _ hm))
          (hHat.le.trans (shellIVP_ge_sigmaHat hf hHat.le hρ hS r hr.le))
          (strictMonoOn_shellIVP_r hf hHat hρ hS hm hr.le (by linarith))))⟩
    rw [intervalIntegral.integral_sub (hc2.intervalIntegrable_of_Icc hr.le)
      (hc1.intervalIntegrable_of_Icc hr.le), intervalIntegral.integral_mul_const,
      integral_pow] at hpos_diff; linarith
  have hv_gt : σHat < v r := by
    simpa [shellIVP_at_rho hf σHat hρ S] using
      strictMonoOn_shellIVP_r hf hHat hρ hS self_mem_Ici hr.le hr
  have hf_gt : f σHat < f (v r) := hf.strictMonoOn hHat.le (hHat.le.trans hv_gt.le) hv_gt
  have heq : deriv (deriv v) r - deriv v r / r = f (v r) - 3 / r ^ 3 * (r ^ 2 * deriv v r) := by
    have : deriv (deriv v) r = f (v r) - 2 / r * deriv v r := by linarith
    rw [this]; field_simp [hr0.ne']; ring
  rw [heq, hsq]
  have h1 : f (v r) - 3 / r ^ 3 * (ρ ^ 2 * S + ∫ s in ρ..r, s ^ 2 * f (v s)) >
      (ρ ^ 3 / r ^ 3) * f (v r) - (3 / r ^ 3) * (ρ ^ 2 * S) := by
    have h3 : 3 / r ^ 3 * (ρ ^ 2 * S + ∫ s in ρ..r, s ^ 2 * f (v s)) <
        3 / r ^ 3 * (ρ ^ 2 * S + (r ^ 3 - ρ ^ 3) / 3 * f (v r)) := by gcongr
    have hcalc : f (v r) - 3 / r ^ 3 * (ρ ^ 2 * S + (r ^ 3 - ρ ^ 3) / 3 * f (v r)) =
        (ρ ^ 3 / r ^ 3) * f (v r) - (3 / r ^ 3) * (ρ ^ 2 * S) := by field_simp [hr0.ne']; ring
    linarith
  rcases eq_or_lt_of_le hρ with rfl | hρ_pos
  · simpa using h1
  · have h2 : (ρ ^ 3 / r ^ 3) * (f σHat - 3 * S / ρ) =
        (ρ ^ 3 / r ^ 3) * f σHat - (3 / r ^ 3) * (ρ ^ 2 * S) := by field_simp [hρ_pos.ne', hr0.ne']
    have h3 : (ρ ^ 3 / r ^ 3) * f σHat < (ρ ^ 3 / r ^ 3) * f (v r) :=
      mul_lt_mul_of_pos_left hf_gt (by positivity)
    linarith

theorem shellIVP_deriv2_sub_div_ge {f : ℝ → ℝ} {σ₀ σHat ρ S r : ℝ}
    (hf : IsConsumptionRate f σ₀) (hHat : σ₀ < σHat) (hρ : 0 ≤ ρ) (hS : 0 ≤ S) (hr : ρ < r) :
    (ρ ^ 3 / r ^ 3) * (f σHat - 3 * S / ρ) ≤
      deriv (deriv (shellIVP f σ₀ σHat ρ S)) r - deriv (shellIVP f σ₀ σHat ρ S) r / r :=
  (shellIVP_deriv2_sub_div_gt hf hHat hρ hS hr).le

theorem deriv2_shellIVP_pos_of_gt {f : ℝ → ℝ} {σ₀ σHat ρ S r : ℝ}
    (hf : IsConsumptionRate f σ₀) (hHat : σ₀ < σHat) (hρ : 0 ≤ ρ) (hS : 0 ≤ S)
    (hS_ub : S ≤ (1 / 3 : ℝ) * f σHat * ρ) (hr : ρ < r) :
    0 < deriv (deriv (shellIVP f σ₀ σHat ρ S)) r := by
  have hr0 : 0 < r := hρ.trans_lt hr
  have hgt := shellIVP_deriv2_sub_div_gt hf hHat hρ hS hr
  have hdv_pos := deriv_shellIVP_pos hf hHat hρ hS hr
  have hrhs_nn : 0 ≤ (ρ ^ 3 / r ^ 3) * (f σHat - 3 * S / ρ) := by
    rcases eq_or_lt_of_le hρ with rfl | hρ_pos
    · simp
    · exact mul_nonneg (by positivity) (by rw [sub_nonneg, div_le_iff₀ hρ_pos]; linarith)
  have : 0 < deriv (shellIVP f σ₀ σHat ρ S) r / r := div_pos hdv_pos hr0; linarith

theorem deriv2_shellIVP_pos {f : ℝ → ℝ} {σ₀ σHat ρ S r : ℝ}
    (hf : IsConsumptionRate f σ₀) (hHat : σ₀ < σHat) (hρ : 0 ≤ ρ) (hS : 0 ≤ S)
    (hS_lt : (ρ = 0 ∧ S = 0) ∨ (0 < ρ ∧ S < (1 / 3 : ℝ) * f σHat * ρ)) (hr : r ∈ Ici ρ) :
    0 < derivWithin (derivWithin (shellIVP f σ₀ σHat ρ S) (Ici ρ)) (Ici ρ) r := by
  rcases eq_or_lt_of_le hr with rfl | hr_gt
  · rcases hS_lt with ⟨rfl, rfl⟩ | ⟨hρ_pos, hS_ub⟩
    · have hfn : shellIVP f σ₀ σHat 0 0 = shellSolZero f σ₀ σHat :=
        funext fun x ↦ shellIVP_of_nonpos _ _ _ le_rfl _ x
      have h1 : EqOn (derivWithin (shellIVP f σ₀ σHat 0 0) (Ici 0))
          (derivWithin (shellSolZero f σ₀ σHat) (Ici 0)) (Ici 0) := fun x _ ↦ by rw [hfn]
      rw [derivWithin_congr h1 (h1 self_mem_Ici)]
      exact deriv2_shellSolZero_pos hf hHat self_mem_Ici
    · have hfn : shellIVP f σ₀ σHat ρ S = shellFlow f σ₀ σHat ρ S :=
        funext fun x ↦ shellIVP_of_pos _ _ _ hρ_pos _ x
      have h1 : EqOn (derivWithin (shellIVP f σ₀ σHat ρ S) (Ici ρ))
          (deriv (shellFlow f σ₀ σHat ρ S)) (Ici ρ) := fun x hx ↦ by
        rw [hfn]; exact ((hasDerivAt_shellFlow hf σHat hρ_pos (hρ_pos.trans_le hx) S
          ).differentiableAt.hasDerivAt).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici ρ x hx)
      rw [derivWithin_congr h1 (h1 self_mem_Ici),
        (hasDerivAt_shellFlow_deriv hf σHat hρ_pos hρ_pos S).hasDerivWithinAt.derivWithin
          (uniqueDiffOn_Ici ρ ρ self_mem_Ici),
        shellFlow_at_rho f σ₀ σHat hρ_pos S, fExt_eq_of_ge hHat.le,
        ← shellFlowVec_snd_eq_deriv hf σHat hρ_pos hρ_pos S,
        shellFlowVec_snd_at_rho f σ₀ σHat hρ_pos S]
      have h2S : 2 / ρ * S < 2 / 3 * f σHat := by
        calc 2 / ρ * S < 2 / ρ * ((1 / 3 : ℝ) * f σHat * ρ) :=
              mul_lt_mul_of_pos_left hS_ub (by positivity)
          _ = 2 / 3 * f σHat := by field_simp [hρ_pos.ne']
      have hf_pos : 0 < f σHat := hf.pos hHat; linarith
  · have hcongr : derivWithin (shellIVP f σ₀ σHat ρ S) (Ici ρ) =ᶠ[𝓝 r]
        deriv (shellIVP f σ₀ σHat ρ S) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hr_gt) fun x hx ↦
        derivWithin_of_mem_nhds (Ici_mem_nhds hx)
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds hr_gt), hcongr.deriv_eq]
    have hS_ub : S ≤ (1 / 3 : ℝ) * f σHat * ρ := by
      rcases hS_lt with ⟨rfl, rfl⟩ | ⟨_, h⟩; exacts [by simp, h.le]
    exact deriv2_shellIVP_pos_of_gt hf hHat hρ hS hS_ub hr_gt

theorem strictConvexOn_shellIVP {f : ℝ → ℝ} {σ₀ σHat ρ S : ℝ}
    (hf : IsConsumptionRate f σ₀) (hHat : σ₀ < σHat) (hρ : 0 ≤ ρ) (hS : 0 ≤ S)
    (hS_ub : S ≤ (1 / 3 : ℝ) * f σHat * ρ) :
    StrictConvexOn ℝ (Ici ρ) (shellIVP f σ₀ σHat ρ S) := by
  refine strictConvexOn_of_deriv2_pos (convex_Ici ρ)
    (contDiffOn_shellIVP_Ici hf σHat hρ S).continuousOn fun r hr ↦ ?_
  rw [interior_Ici] at hr
  simpa [Function.iterate_succ, Function.iterate_zero] using
    deriv2_shellIVP_pos_of_gt hf hHat hρ hS hS_ub hr

/-! ### 3. Comparison Theorems in `(ρ, S)` -/

private lemma shellIVP_gt_of_le_deriv_lt {f : ℝ → ℝ} {σ₀ σHat ρ₁ S₁ ρ₂ S₂ : ℝ}
    (hf : IsConsumptionRate f σ₀) (hHat : σ₀ ≤ σHat)
    (hρ₁ : 0 ≤ ρ₁) (hS₁ : 0 ≤ S₁) (hρ₂ : 0 < ρ₂) (hS₂ : 0 ≤ S₂) (hρ₁₂ : ρ₁ ≤ ρ₂)
    (h_val : shellIVP f σ₀ σHat ρ₂ S₂ ρ₂ ≤ shellIVP f σ₀ σHat ρ₁ S₁ ρ₂)
    (h_deriv : S₂ < deriv (shellIVP f σ₀ σHat ρ₁ S₁) ρ₂) :
    ∀ r ∈ Ioi ρ₂,
      shellIVP f σ₀ σHat ρ₂ S₂ r < shellIVP f σ₀ σHat ρ₁ S₁ r ∧
        deriv (shellIVP f σ₀ σHat ρ₂ S₂) r < deriv (shellIVP f σ₀ σHat ρ₁ S₁) r := by
  set v₁ := shellIVP f σ₀ σHat ρ₁ S₁; set v₂ := shellIVP f σ₀ σHat ρ₂ S₂
  have hv2_fn : v₂ = shellFlow f σ₀ σHat ρ₂ S₂ := funext fun x ↦ shellIVP_of_pos _ _ _ hρ₂ _ x
  have hd_v1 : ∀ t ∈ Ici ρ₂, HasDerivAt v₁ (deriv v₁ t) t := fun t ht ↦ by
    rcases eq_or_lt_of_le hρ₁ with rfl | hρ₁_pos
    · rw [show v₁ = shellSolZero f σ₀ σHat from funext fun x ↦ shellIVP_of_nonpos _ _ _ le_rfl _ x]
      exact (hasDerivAt_shellSolZero_pos hf σHat (hρ₂.trans_le ht)).differentiableAt.hasDerivAt
    · rw [show v₁ = shellFlow f σ₀ σHat ρ₁ S₁ from
        funext fun x ↦ shellIVP_of_pos _ _ _ hρ₁_pos _ x]
      exact (hasDerivAt_shellFlow hf σHat hρ₁_pos (hρ₂.trans_le ht) S₁).differentiableAt.hasDerivAt
  have hd_v2 : ∀ t ∈ Ici ρ₂, HasDerivAt v₂ (deriv v₂ t) t := fun t ht ↦ by
    rw [hv2_fn]
    exact (hasDerivAt_shellFlow hf σHat hρ₂ (hρ₂.trans_le ht) S₂).differentiableAt.hasDerivAt
  have hdv2_at : deriv v₂ ρ₂ = S₂ := by
    rw [hv2_fn, ← shellFlowVec_snd_eq_deriv hf σHat hρ₂ hρ₂ S₂,
      shellFlowVec_snd_at_rho f σ₀ σHat hρ₂ S₂]
  have hflux_diff : ∀ t ∈ Ioi ρ₂, t ^ 2 * (deriv v₁ t - deriv v₂ t) =
      ρ₂ ^ 2 * (deriv v₁ ρ₂ - S₂) + ∫ s in ρ₂..t, s ^ 2 * (f (v₁ s) - f (v₂ s)) := fun t ht ↦ by
    have hsq1 : t ^ 2 * deriv v₁ t - ρ₂ ^ 2 * deriv v₁ ρ₂ = ∫ s in ρ₂..t, s ^ 2 * f (v₁ s) := by
      rcases eq_or_lt_of_le hρ₁₂ with hρ_eq | hlt12
      · have hdv1_at : deriv v₁ ρ₂ = S₁ := by
          rw [show v₁ = shellFlow f σ₀ σHat ρ₂ S₁ from by
              rw [← hρ_eq]; exact funext fun x ↦ shellIVP_of_pos _ _ _ (hρ_eq ▸ hρ₂) _ x,
            ← shellFlowVec_snd_eq_deriv hf σHat hρ₂ hρ₂ S₁,
            shellFlowVec_snd_at_rho f σ₀ σHat hρ₂ S₁]
        rw [hdv1_at, ← hρ_eq]; linarith [shellIVP_sq_deriv_eq hf hHat hρ₁ hS₁ (hρ_eq ▸ ht)]
      · have hc1 : ContinuousOn (fun s ↦ s ^ 2 * f (v₁ s)) (Icc ρ₁ t) :=
          (continuousOn_pow 2).mul (hf.contDiffOn.continuousOn.comp
            ((contDiffOn_shellIVP_Ici hf σHat hρ₁ S₁).continuousOn.mono Icc_subset_Ici_self)
            fun s hs ↦ hHat.trans (shellIVP_ge_sigmaHat hf hHat hρ₁ hS₁ s hs.1))
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          ((hc1.mono (Icc_subset_Icc_right ht.le)).intervalIntegrable_of_Icc (μ := volume) hlt12.le)
          ((hc1.mono (Icc_subset_Icc_left hlt12.le)).intervalIntegrable_of_Icc (μ := volume) ht.le)
        linarith [shellIVP_sq_deriv_eq hf hHat hρ₁ hS₁ hlt12,
          shellIVP_sq_deriv_eq hf hHat hρ₁ hS₁ (hρ₁₂.trans_lt ht)]
    have hsq2 := shellIVP_sq_deriv_eq hf hHat hρ₂.le hS₂ ht
    have hsub_int : ∫ s in ρ₂..t, s ^ 2 * (f (v₁ s) - f (v₂ s)) =
        (∫ s in ρ₂..t, s ^ 2 * f (v₁ s)) - ∫ s in ρ₂..t, s ^ 2 * f (v₂ s) := by
      simp_rw [mul_sub]
      refine intervalIntegral.integral_sub
        (((continuousOn_pow 2).mul (hf.contDiffOn.continuousOn.comp
          ((contDiffOn_shellIVP_Ici hf σHat hρ₁ S₁).continuousOn.mono
            fun (x : ℝ) (hx : x ∈ Icc ρ₂ t) ↦ hρ₁₂.trans hx.1)
          fun s hs ↦ hHat.trans (shellIVP_ge_sigmaHat hf hHat hρ₁ hS₁ s (hρ₁₂.trans hs.1)))
          ).intervalIntegrable_of_Icc (μ := volume) ht.le)
        (((continuousOn_pow 2).mul (hf.contDiffOn.continuousOn.comp
          ((contDiffOn_shellIVP_Ici hf σHat hρ₂.le S₂).continuousOn.mono
            fun (x : ℝ) (hx : x ∈ Icc ρ₂ t) ↦ hx.1)
          fun s hs ↦ hHat.trans (shellIVP_ge_sigmaHat hf hHat hρ₂.le hS₂ s hs.1))
          ).intervalIntegrable_of_Icc (μ := volume) ht.le)
    linarith
  have hint_nn : ∀ t ∈ Ioi ρ₂, (∀ s ∈ Ioo ρ₂ t, v₂ s < v₁ s) →
      0 ≤ ∫ s in ρ₂..t, s ^ 2 * (f (v₁ s) - f (v₂ s)) := fun t ht h_lt ↦
    intervalIntegral.integral_nonneg ht.le fun s hs ↦ by
      have hle : v₂ s ≤ v₁ s := by
        rcases eq_or_lt_of_le hs.1 with hρ_eq | hρs
        · exact hρ_eq ▸ h_val
        · rcases eq_or_lt_of_le hs.2 with hst_eq | hst
          · rw [hst_eq]; exact sub_nonneg.mp (ge_of_tendsto
              (((hd_v1 t ht.le).continuousAt.sub (hd_v2 t ht.le).continuousAt).tendsto.mono_left
                nhdsWithin_le_nhds) (Filter.eventually_of_mem (Ioo_mem_nhdsLT ht) fun x hx ↦
                sub_nonneg.mpr (h_lt x hx).le))
          · exact (h_lt s ⟨hρs, hst⟩).le
      exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hf.strictMonoOn.monotoneOn
        (hHat.trans (shellIVP_ge_sigmaHat hf hHat hρ₂.le hS₂ s hs.1))
        (hHat.trans (shellIVP_ge_sigmaHat hf hHat hρ₁ hS₁ s (hρ₁₂.trans hs.1))) hle))
  set A : Set ℝ := {t ∈ Ioi ρ₂ | v₁ t ≤ v₂ t}
  have hA_bdd : BddBelow A := ⟨ρ₂, fun (_ : ℝ) h ↦ h.1.le⟩
  have hA_empty : A = ∅ := by
    by_contra hne; obtain ⟨r₀, hr₀⟩ := Set.nonempty_iff_ne_empty.mpr hne; set b : ℝ := sInf A
    have hsl : Tendsto (slope (v₁ - v₂) ρ₂) (𝓝[>] ρ₂) (𝓝 (deriv v₁ ρ₂ - S₂)) := by
      have h := hasDerivWithinAt_iff_tendsto_slope.mp
        (((hd_v1 ρ₂ self_mem_Ici).sub (hd_v2 ρ₂ self_mem_Ici)).hasDerivWithinAt (s := Ioi ρ₂))
      rw [sdiff_singleton_eq_self (notMem_Ioi.mpr le_rfl), hdv2_at] at h; exact h
    obtain ⟨δ, hδ, hB⟩ :=
      Metric.tendsto_nhdsWithin_nhds.mp hsl (deriv v₁ ρ₂ - S₂) (sub_pos.mpr h_deriv)
    have hb_ge : ρ₂ + δ ≤ b := le_csInf ⟨r₀, hr₀⟩ fun t ht ↦ by
      by_contra hlt; push Not at hlt
      have h1 := hB ht.1 (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]; linarith)
      rw [Real.dist_eq, slope_def_field] at h1; simp only [Pi.sub_apply] at h1
      have hpos := (div_pos_iff_of_pos_right (sub_pos.mpr ht.1)).mp (by
        linarith [(abs_lt.mp h1).1])
      linarith [ht.2]
    have hρb : ρ₂ < b := by linarith
    have h_left : ∀ s ∈ Ioo ρ₂ b, v₂ s < v₁ s := fun s hs ↦ by
      by_contra hle; push Not at hle; exact (csInf_le hA_bdd ⟨hs.1, hle⟩).not_gt hs.2
    have h_cont_diff := (hd_v1 b hρb.le).continuousAt.sub (hd_v2 b hρb.le).continuousAt
    have hdb_ge : 0 ≤ v₁ b - v₂ b :=
      ge_of_tendsto (h_cont_diff.tendsto.mono_left nhdsWithin_le_nhds)
        (Filter.eventually_of_mem (Ioo_mem_nhdsLT hρb) fun s hs ↦ sub_nonneg.mpr (h_left s hs).le)
    have hdb_le : v₁ b - v₂ b ≤ 0 := by
      by_contra hgt; push Not at hgt
      obtain ⟨η, hη, hball⟩ := Metric.continuousAt_iff.mp h_cont_diff (v₁ b - v₂ b) hgt
      obtain ⟨t, htA, htb⟩ := (csInf_lt_iff hA_bdd ⟨r₀, hr₀⟩).mp (lt_add_of_pos_right b hη)
      have hd := hball (x := t) (by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hA_bdd htA))]; linarith)
      rw [Real.dist_eq] at hd; simp only [Pi.sub_apply] at hd; linarith [(abs_lt.mp hd).1, htA.2]
    have hdb : v₁ b - v₂ b = 0 := le_antisymm hdb_le hdb_ge
    have hderiv_le : deriv v₁ b - deriv v₂ b ≤ 0 := by
      have h := hasDerivWithinAt_iff_tendsto_slope.mp
        (((hd_v1 b hρb.le).sub (hd_v2 b hρb.le)).hasDerivWithinAt (s := Iio b))
      rw [sdiff_singleton_eq_self (notMem_Iio.mpr le_rfl)] at h
      refine le_of_tendsto h (Filter.eventually_of_mem (Ioo_mem_nhdsLT hρb) fun s hs ↦ ?_)
      rw [slope_def_field]; simp only [Pi.sub_apply]; rw [hdb, sub_zero]
      exact (div_neg_of_pos_of_neg (sub_pos.mpr (h_left s hs)) (sub_neg.mpr hs.2)).le
    have h1 : 0 < ρ₂ ^ 2 * (deriv v₁ ρ₂ - S₂) := by positivity
    have h2 := hint_nn b hρb h_left
    have hpos_b : 0 < b ^ 2 * (deriv v₁ b - deriv v₂ b) := by rw [hflux_diff b hρb]; linarith
    linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg b) hderiv_le]
  intro r hr
  have hv_lt : v₂ r < v₁ r := by
    by_contra hle; push Not at hle; have : r ∈ A := ⟨hr, hle⟩; rw [hA_empty] at this; exact this
  have h1 : 0 < ρ₂ ^ 2 * (deriv v₁ ρ₂ - S₂) := by positivity
  have h2 := hint_nn r hr fun s hs ↦ by
    by_contra hle; push Not at hle; have : s ∈ A := ⟨hs.1, hle⟩; rw [hA_empty] at this; exact this
  have hpos_r : 0 < r ^ 2 * (deriv v₁ r - deriv v₂ r) := by rw [hflux_diff r hr]; linarith
  exact ⟨hv_lt, by nlinarith [sq_pos_of_pos (hρ₂.trans hr)]⟩

theorem shellIVP_strictMono_S {f : ℝ → ℝ} {σ₀ σHat ρ S₁ S₂ : ℝ}
    (hf : IsConsumptionRate f σ₀) (hHat : σ₀ ≤ σHat) (hρ : 0 < ρ)
    (hS₁ : 0 ≤ S₁) (hS₁₂ : S₁ < S₂) :
    ∀ r ∈ Ioi ρ,
      shellIVP f σ₀ σHat ρ S₁ r < shellIVP f σ₀ σHat ρ S₂ r ∧
        deriv (shellIVP f σ₀ σHat ρ S₁) r < deriv (shellIVP f σ₀ σHat ρ S₂) r :=
  shellIVP_gt_of_le_deriv_lt hf hHat hρ.le (hS₁.trans hS₁₂.le) hρ hS₁ le_rfl
    (by rw [shellIVP_at_rho hf σHat hρ.le S₁, shellIVP_at_rho hf σHat hρ.le S₂])
    (by rw [show shellIVP f σ₀ σHat ρ S₂ = shellFlow f σ₀ σHat ρ S₂ from
          funext fun x ↦ shellIVP_of_pos _ _ _ hρ _ x,
          ← shellFlowVec_snd_eq_deriv hf σHat hρ hρ S₂,
          shellFlowVec_snd_at_rho f σ₀ σHat hρ S₂]; exact hS₁₂)

theorem shellIVP_strictAnti_of_flux_gt {f : ℝ → ℝ} {σ₀ σHat ρ₁ S₁ ρ₂ S₂ : ℝ}
    (hf : IsConsumptionRate f σ₀) (hHat : σ₀ ≤ σHat)
    (hρ₁ : 0 ≤ ρ₁) (hS₁ : 0 ≤ S₁) (hρ₁₂ : ρ₁ < ρ₂) (hS₂ : 0 ≤ S₂)
    (hflux : ρ₂ ^ 2 * S₂ <
      ρ₁ ^ 2 * S₁ + ∫ s in ρ₁..ρ₂, s ^ 2 * f (shellIVP f σ₀ σHat ρ₁ S₁ s)) :
    ∀ r ∈ Ioi ρ₂,
      shellIVP f σ₀ σHat ρ₂ S₂ r < shellIVP f σ₀ σHat ρ₁ S₁ r ∧
        deriv (shellIVP f σ₀ σHat ρ₂ S₂) r < deriv (shellIVP f σ₀ σHat ρ₁ S₁) r := by
  have hρ₂ : 0 < ρ₂ := hρ₁.trans_lt hρ₁₂
  exact shellIVP_gt_of_le_deriv_lt hf hHat hρ₁ hS₁ hρ₂ hS₂ hρ₁₂.le
    (by rw [shellIVP_at_rho hf σHat hρ₂.le S₂]
        exact shellIVP_ge_sigmaHat hf hHat hρ₁ hS₁ ρ₂ hρ₁₂.le)
    (by have hsq := shellIVP_sq_deriv_eq hf hHat hρ₁ hS₁ hρ₁₂
        have : ρ₂ ^ 2 * S₂ < ρ₂ ^ 2 * deriv (shellIVP f σ₀ σHat ρ₁ S₁) ρ₂ := by linarith
        nlinarith [sq_pos_of_pos hρ₂])

theorem shellIVP_strictAnti_rho_constSlope {f : ℝ → ℝ} {σ₀ σHat ρ₁ ρ₂ S : ℝ}
    (hf : IsConsumptionRate f σ₀) (hHat : σ₀ < σHat)
    (hρ₁ : 0 ≤ ρ₁) (hρ₁₂ : ρ₁ < ρ₂) (hS : 0 ≤ S) (hS_ub : S ≤ (1 / 3 : ℝ) * f σHat * ρ₁) :
    ∀ r ∈ Ioi ρ₂,
      shellIVP f σ₀ σHat ρ₂ S r < shellIVP f σ₀ σHat ρ₁ S r ∧
        deriv (shellIVP f σ₀ σHat ρ₂ S) r < deriv (shellIVP f σ₀ σHat ρ₁ S) r := by
  refine shellIVP_strictAnti_of_flux_gt hf hHat.le hρ₁ hS hρ₁₂ hS ?_
  have hc_int : ContinuousOn (fun s ↦ s ^ 2 * f (shellIVP f σ₀ σHat ρ₁ S s)) (Icc ρ₁ ρ₂) :=
    (continuousOn_pow 2).mul (hf.contDiffOn.continuousOn.comp
      ((contDiffOn_shellIVP_Ici hf σHat hρ₁ S).continuousOn.mono Icc_subset_Ici_self)
      fun s hs ↦ hHat.le.trans (shellIVP_ge_sigmaHat hf hHat.le hρ₁ hS s hs.1))
  have hint_lb : (ρ₂ ^ 3 - ρ₁ ^ 3) / 3 * f σHat ≤
      ∫ s in ρ₁..ρ₂, s ^ 2 * f (shellIVP f σ₀ σHat ρ₁ S s) := by
    have hm := intervalIntegral.integral_mono_on hρ₁₂.le
      ((by fun_prop : ContinuousOn (fun s : ℝ ↦ s ^ 2 * f σHat) (Icc ρ₁ ρ₂)
        ).intervalIntegrable_of_Icc (μ := volume) hρ₁₂.le)
      (hc_int.intervalIntegrable_of_Icc (μ := volume) hρ₁₂.le) fun s hs ↦
        mul_le_mul_of_nonneg_left (hf.strictMonoOn.monotoneOn hHat.le
          (hHat.le.trans (shellIVP_ge_sigmaHat hf hHat.le hρ₁ hS s hs.1))
          (shellIVP_ge_sigmaHat hf hHat.le hρ₁ hS s hs.1)) (sq_nonneg s)
    refine le_trans (le_of_eq ?_) hm; rw [intervalIntegral.integral_mul_const, integral_pow]; ring
  have hdiff_ρ : (ρ₂ ^ 2 - ρ₁ ^ 2) * S ≤ (ρ₂ ^ 2 - ρ₁ ^ 2) * ((1 / 3 : ℝ) * f σHat * ρ₁) :=
    mul_le_mul_of_nonneg_left hS_ub (by nlinarith)
  have hpos_gap : 0 < ρ₂ ^ 2 * (ρ₂ - ρ₁) * f σHat := by
    have := hf.pos hHat; have := hρ₁.trans_lt hρ₁₂; positivity
  linarith

/-! ### 4. Joint `C^1` Parameter Dependence -/

theorem contDiffOn_shellFlowVec {f : ℝ → ℝ} {σ₀ : ℝ} (hf : IsConsumptionRate f σ₀) :
    ContDiffOn ℝ 1 (fun q : ℝ × ℝ × ℝ × ℝ ↦ shellFlowVec f σ₀ q.1 q.2.1 q.2.2.1 q.2.2.2)
      (univ ×ˢ Ioi 0 ×ˢ univ ×ˢ Ioi 0) :=
  fun q₀ ⟨_, hρ₀, _, hr₀⟩ ↦ ContDiffAt.contDiffWithinAt <| by
  set σHat₀ := q₀.1; set ρ₀ := q₀.2.1; set S₀ := q₀.2.2.1; set r₀ := q₀.2.2.2
  let a : ℝ := min ρ₀ r₀ / 2; let b : ℝ := max ρ₀ r₀ + 1
  obtain ⟨ha, hρ₀_mem, hr₀_mem⟩ : 0 < a ∧ ρ₀ ∈ Icc a b ∧ r₀ ∈ Ioo a b :=
    shellFlowVec_box hρ₀ hr₀
  have hρ₀_ioo : ρ₀ ∈ Ioo a b := ⟨lt_of_lt_of_le (half_lt_self (lt_min hρ₀ hr₀))
    (min_le_left _ _), lt_of_le_of_lt (le_max_left _ _) (by linarith)⟩
  set x₀ : ℝ × ℝ := (σHat₀, S₀)
  obtain ⟨K, hK0, hK_lip⟩ := lipschitz_shellVec (a := a) (b := b) hf ha
  have hF_cont := continuousOn_shellVec (a := a) (b := b) hf ha
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (ODE.continuousOn_nonautFlow hρ₀_mem hF_cont hK_lip x₀)
  set M : ℝ := max M₀ 0 + 2
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := fun τ ↦ shellVec f σ₀ τ x₀)
    (hF_cont.comp (continuousOn_id.prodMk (continuousOn_const (c := x₀)))
      fun τ hτ ↦ ⟨hτ, mem_univ _⟩)
  set E₀ : ℝ := Real.exp (K * (b - a)); set C₁ : ℝ := K + max C₀ 0
  have hE₀ : 1 ≤ E₀ := Real.one_le_exp (mul_nonneg hK0 (sub_nonneg.mpr (hρ₀_mem.1.trans hρ₀_mem.2)))
  set δ₁ : ℝ :=
    min (min (ρ₀ - a) (b - ρ₀)) (min (1 / (2 * E₀)) (1 / (2 * (C₁ * E₀ ^ 2 + 1))))
  have hδ₁ : 0 < δ₁ := by
    have h1 := sub_pos.mpr hρ₀_ioo.1; have h2 := sub_pos.mpr hρ₀_ioo.2
    have h3 : 0 < E₀ := by linarith
    have h4 : 0 ≤ C₁ := by positivity
    positivity
  let β_t : ℝ → ℝ := fun t ↦
    Real.smoothTransition (2 * (t - a / 2) / a) * Real.smoothTransition (b + 1 - t)
  let ψ : ℝ → ℝ := fun t ↦ a + β_t t * (t - a)
  let β_x : ℝ × ℝ → ℝ := fun x ↦ Real.smoothTransition (M + 1 - x.1) *
    Real.smoothTransition (M + 1 + x.1) * Real.smoothTransition (M + 1 - x.2) *
    Real.smoothTransition (M + 1 + x.2)
  let V : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p ↦ (1, (β_t p.1 * β_x p.2) • shellVec f σ₀ (ψ p.1) p.2)
  have hβt_c : ContDiff ℝ 1 β_t :=
    ((Real.smoothTransition.contDiff (n := 1)).comp (((contDiff_id.sub contDiff_const).const_smul
      (2 : ℝ)).div_const a)).mul
      ((Real.smoothTransition.contDiff (n := 1)).comp (contDiff_const.sub contDiff_id))
  have hψ_c : ContDiff ℝ 1 ψ := contDiff_const.add (hβt_c.mul (contDiff_id.sub contDiff_const))
  have hβt_mem : ∀ t, β_t t ∈ Icc (0 : ℝ) 1 := fun t ↦
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _), by
      have h1 := Real.smoothTransition.le_one (2 * (t - a / 2) / a)
      have h2 := Real.smoothTransition.le_one (b + 1 - t)
      have h3 := Real.smoothTransition.nonneg (b + 1 - t); nlinarith⟩
  have hψ_lb : ∀ t, a / 2 ≤ ψ t := fun t ↦ by
    have ha_pos : 0 < a := ha
    dsimp [ψ]; rcases le_total t (a / 2) with ht | ht
    · have ht0 : 2 * (t - a / 2) / a ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) ha_pos.le
      simp [β_t, Real.smoothTransition.zero_of_nonpos ht0]; linarith
    · rcases le_total t a with hta | hta
      · nlinarith [(hβt_mem t).1, (hβt_mem t).2]
      · nlinarith [(hβt_mem t).1]
  have hV_diff : ContDiff ℝ 1 V := by
    refine contDiff_const.prodMk (((hβt_c.comp contDiff_fst).mul (by
      have hst : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff (n := 1)
      exact (((hst.comp (contDiff_const.sub contDiff_fst)).mul
        (hst.comp (contDiff_const.add contDiff_fst))).mul
        (hst.comp (contDiff_const.sub contDiff_snd))).mul
        (hst.comp (contDiff_const.add contDiff_snd)) |>.comp contDiff_snd)).smul
      (contDiff_snd.snd.prodMk (((contDiff_fExt hf).of_le (by norm_num) |>.comp
        contDiff_snd.fst).sub (((contDiff_const.div (hψ_c.comp contDiff_fst)
        fun p ↦ ((half_pos ha).trans_le (hψ_lb p.1)).ne')).mul contDiff_snd.snd))))
  let B : Set (ℝ × ℝ × ℝ) := Icc (a / 2) (b + 1) ×ˢ
    (Icc (-(M + 1)) (M + 1) ×ˢ Icc (-(M + 1)) (M + 1))
  obtain ⟨KV, hKV⟩ :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).exists_bound_of_continuousOn
      (s := B) (f := fun p ↦ fderiv ℝ V p) ((hV_diff.continuous_fderiv one_ne_zero).continuousOn)
  have hB_closed : IsClosed B := isClosed_Icc.prod (isClosed_Icc.prod isClosed_Icc)
  have hV_lip : LipschitzWith (max KV 0).toNNReal V := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_eq_norm, Real.coe_toNNReal _ (le_max_right KV 0)]
    refine convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun p _ ↦ hV_diff.differentiable one_ne_zero p) (fun p _ ↦ ?_) (mem_univ y) (mem_univ x)
    by_cases hp : p ∈ B
    · exact (hKV p hp).trans (le_max_left KV 0)
    · have hV0 : ∀ q ∈ Bᶜ, V q = (1, (0 : ℝ × ℝ)) := fun q hq ↦ by
        simp only [B, mem_compl_iff, mem_prod, mem_Icc, not_and_or, not_le] at hq
        rcases hq with (h | h) | (h | h) | (h | h)
        · have h0 : 2 * (q.1 - a / 2) / a ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (by linarith) (show 0 ≤ a from ha.le)
          simp [β_t, V, Real.smoothTransition.zero_of_nonpos h0]
        · simp [β_t, V, Real.smoothTransition.zero_of_nonpos (by linarith : b + 1 - q.1 ≤ 0)]
        · simp [β_x, V, Real.smoothTransition.zero_of_nonpos (by linarith : M + 1 + q.2.1 ≤ 0)]
        · simp [β_x, V, Real.smoothTransition.zero_of_nonpos (by linarith : M + 1 - q.2.1 ≤ 0)]
        · simp [β_x, V, Real.smoothTransition.zero_of_nonpos (by linarith : M + 1 + q.2.2 ≤ 0)]
        · simp [β_x, V, Real.smoothTransition.zero_of_nonpos (by linarith : M + 1 - q.2.2 ≤ 0)]
      rw [((hasFDerivAt_const (1, (0 : ℝ × ℝ)) p).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hB_closed.isOpen_compl.mem_nhds hp) hV0)).fderiv, norm_zero]
      exact le_max_right KV 0
  let W : Set (ℝ × ℝ × ℝ × ℝ) :=
    ((fun q : ℝ × ℝ × ℝ × ℝ ↦ |q.2.1 - ρ₀|) ⁻¹' Iio δ₁) ∩
    ((fun q : ℝ × ℝ × ℝ × ℝ ↦ ‖(q.1, q.2.2.1) - x₀‖) ⁻¹' Iio δ₁) ∩
    ((fun q : ℝ × ℝ × ℝ × ℝ ↦ q.2.2.2) ⁻¹' Ioo a b)
  have hW_open : IsOpen W := ((isOpen_Iio.preimage (by fun_prop)).inter
    (isOpen_Iio.preimage (by fun_prop))).inter (isOpen_Ioo.preimage (by fun_prop))
  have hW_eq : ∀ q ∈ W, shellFlowVec f σ₀ q.1 q.2.1 q.2.2.1 q.2.2.2 =
      (ODE.globalSolution V hV_lip (q.2.1, (q.1, q.2.2.1)) (q.2.2.2 - q.2.1)).2 := by
    rintro ⟨σHat, ρ, S, r⟩ ⟨⟨hρ_d, hx_d⟩, hr_ioo⟩
    have hρ_ioo : ρ ∈ Ioo a b := by
      have := abs_lt.mp (hρ_d.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      have := abs_lt.mp (hρ_d.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
      exact ⟨by linarith, by linarith⟩
    have hρ_mem := Ioo_subset_Icc_self hρ_ioo
    have hx_le1 : ‖(σHat, S) - x₀‖ ≤ 1 := hx_d.le.trans ((min_le_right _ _).trans
      ((min_le_left _ _).trans (div_le_one_of_le₀ (by linarith) (by positivity))))
    have hgr_init : ‖ODE.nonautFlow (shellVec f σ₀) a b ρ (σHat, S) ρ₀ - (σHat, S)‖ ≤
        gronwallBound 0 K C₁ |ρ₀ - ρ| :=
      TauCeti.norm_le_gronwallBound_of_norm_deriv_le
        (f := fun t ↦ ODE.nonautFlow (shellVec f σ₀) a b ρ (σHat, S) t - (σHat, S))
        (f' := fun t ↦ shellVec f σ₀ t (ODE.nonautFlow (shellVec f σ₀) a b ρ (σHat, S) t))
        hρ_mem ((ODE.continuousOn_nonautFlow hρ_mem hF_cont hK_lip (σHat, S)).sub
          continuousOn_const)
        (fun t ht ↦ (ODE.hasDerivAt_nonautFlow hρ_mem hF_cont hK_lip (σHat, S) ht).sub_const _)
        (by simp [ODE.nonautFlow_init _ hρ_mem]) (fun t ht ↦ by
          have ht_m := Ioo_subset_Icc_self ht
          have h1 := hK_lip t ht_m (ODE.nonautFlow (shellVec f σ₀) a b ρ (σHat, S) t) (σHat, S)
          have h2 := (hK_lip t ht_m (σHat, S) x₀).trans (mul_le_mul_of_nonneg_left hx_le1 hK0)
          have h3 := (hC₀ t ht_m).trans (le_max_left C₀ 0)
          have hsum : shellVec f σ₀ t (ODE.nonautFlow (shellVec f σ₀) a b ρ (σHat, S) t) =
              (shellVec f σ₀ t (ODE.nonautFlow (shellVec f σ₀) a b ρ (σHat, S) t) -
                shellVec f σ₀ t (σHat, S)) +
              ((shellVec f σ₀ t (σHat, S) - shellVec f σ₀ t x₀) + shellVec f σ₀ t x₀) := by abel
          rw [hsum]
          exact ((norm_add_le _ _).trans (add_le_add h1 ((norm_add_le _ _).trans
            (add_le_add h2 h3)))).trans_eq (by dsimp [C₁]; ring)) ρ₀ hρ₀_mem
    have hgr_ub : gronwallBound 0 K C₁ |ρ₀ - ρ| < 1 / (2 * E₀) := by
      have hab_r : |ρ₀ - ρ| ≤ b - a :=
        abs_le.mpr ⟨by linarith [hρ_mem.2, hρ₀_mem.1], by linarith [hρ_mem.1, hρ₀_mem.2]⟩
      have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hab_r hK0)
      have hρ_bd : |ρ₀ - ρ| < 1 / (2 * (C₁ * E₀ ^ 2 + 1)) := by
        rw [abs_sub_comm]; exact hρ_d.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have hnn : 0 ≤ C₁ := by positivity
      have hrem : 0 < 1 / (2 * E₀) - (C₁ * E₀) / (2 * (C₁ * E₀ ^ 2 + 1)) := by
        rw [sub_pos, div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_nonneg E₀, hE₀]
      calc gronwallBound 0 K C₁ |ρ₀ - ρ| ≤ C₁ * |ρ₀ - ρ| * Real.exp (K * |ρ₀ - ρ|) :=
            TauCeti.gronwallBound_zero_le_mul_exp (x := |ρ₀ - ρ|) hK0 (by positivity)
        _ ≤ C₁ * |ρ₀ - ρ| * E₀ := mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = (C₁ * E₀) * |ρ₀ - ρ| := by ring
        _ ≤ (C₁ * E₀) * (1 / (2 * (C₁ * E₀ ^ 2 + 1))) :=
            mul_le_mul_of_nonneg_left hρ_bd.le (by positivity)
        _ < (C₁ * E₀) * (1 / (2 * (C₁ * E₀ ^ 2 + 1))) + (1 / (2 * E₀) -
            (C₁ * E₀) / (2 * (C₁ * E₀ ^ 2 + 1))) := lt_add_of_pos_right _ hrem
        _ = 1 / (2 * E₀) := by ring
    have h_bound : ∀ t ∈ Icc a b, ‖ODE.nonautFlow (shellVec f σ₀) a b ρ (σHat, S) t‖ ≤ M :=
      fun t ht ↦ by
      have hd_x₀ : dist (ODE.nonautFlow (shellVec f σ₀) a b ρ (σHat, S) ρ₀) x₀ < 1 / E₀ :=
        (dist_triangle _ (σHat, S) _).trans_lt (by
          rw [dist_eq_norm, dist_eq_norm, show 1 / E₀ = 1 / (2 * E₀) + 1 / (2 * E₀) by ring]
          exact add_lt_add_of_le_of_lt (hgr_init.trans hgr_ub.le)
            (hx_d.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
      have hd_flow := ODE.dist_nonautFlow_self_le hρ₀_mem ht hF_cont hK_lip
        (ODE.nonautFlow (shellVec f σ₀) a b ρ (σHat, S) ρ₀) x₀
      rw [ODE.nonautFlow_comp hρ_mem hρ₀_mem ht hF_cont hK_lip (σHat, S)] at hd_flow
      have hab_t : |t - ρ₀| ≤ b - a :=
        abs_le.mpr ⟨by linarith [ht.1, hρ₀_mem.2], by linarith [ht.2, hρ₀_mem.1]⟩
      have h1 : dist (ODE.nonautFlow (shellVec f σ₀) a b ρ (σHat, S) t)
          (ODE.nonautFlow (shellVec f σ₀) a b ρ₀ x₀ t) ≤ 1 :=
        hd_flow.trans ((mul_le_mul hd_x₀.le (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left hab_t hK0)) (Real.exp_pos _).le (by positivity)).trans_eq
          (by rw [show Real.exp (K * (b - a)) = E₀ from rfl]
              field_simp [(by linarith : (0 : ℝ) < E₀).ne']))
      rw [dist_eq_norm] at h1
      calc ‖ODE.nonautFlow (shellVec f σ₀) a b ρ (σHat, S) t‖
          = ‖ODE.nonautFlow (shellVec f σ₀) a b ρ₀ x₀ t +
              (ODE.nonautFlow (shellVec f σ₀) a b ρ (σHat, S) t -
                ODE.nonautFlow (shellVec f σ₀) a b ρ₀ x₀ t)‖ := by congr 1; abel
        _ ≤ ‖ODE.nonautFlow (shellVec f σ₀) a b ρ₀ x₀ t‖ +
              ‖ODE.nonautFlow (shellVec f σ₀) a b ρ (σHat, S) t -
                ODE.nonautFlow (shellVec f σ₀) a b ρ₀ x₀ t‖ := norm_add_le _ _
        _ ≤ M₀ + 1 := add_le_add (hM₀ t ht) h1
        _ ≤ M := by linarith [le_max_left M₀ 0]
    have hV_eq : ∀ t ∈ Icc a b, ∀ y : ℝ × ℝ, ‖y‖ ≤ M → V (t, y) = (1, shellVec f σ₀ t y) := by
      intro t ht y hy
      have hbt : β_t t = 1 := by
        simp [β_t, Real.smoothTransition.one_of_one_le
          (by rw [le_div_iff₀ ha]; linarith [ht.1] : 1 ≤ 2 * (t - a / 2) / a),
          Real.smoothTransition.one_of_one_le (by linarith [ht.2] : 1 ≤ b + 1 - t)]
      have hbx : β_x y = 1 := by
        rcases abs_le.mp ((norm_fst_le y).trans hy) with ⟨_, _⟩
        rcases abs_le.mp ((norm_snd_le y).trans hy) with ⟨_, _⟩
        simp [β_x, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ M + 1 - y.1),
          Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ M + 1 + y.1),
          Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ M + 1 - y.2),
          Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ M + 1 + y.2)]
      simp [V, ψ, hbt, hbx]
    have huniq := ODE_solution_unique_of_mem_Icc (K := (max KV 0).toNNReal)
      (v := fun _ z ↦ V z) (s := fun _ ↦ univ)
      (f := fun t ↦ (t, ODE.nonautFlow (shellVec f σ₀) a b ρ (σHat, S) t))
      (g := fun t ↦ ODE.globalSolution V hV_lip (ρ, (σHat, S)) (t - ρ))
      (fun _ _ ↦ hV_lip.lipschitzOnWith) hρ_ioo
      (continuousOn_id.prodMk (ODE.continuousOn_nonautFlow hρ_mem hF_cont hK_lip (σHat, S)))
      (fun t ht ↦ by
        rw [hV_eq t (Ioo_subset_Icc_self ht) _ (h_bound t (Ioo_subset_Icc_self ht))]
        exact (hasDerivAt_id t).prodMk
          (ODE.hasDerivAt_nonautFlow hρ_mem hF_cont hK_lip (σHat, S) ht))
      (fun _ _ ↦ trivial)
      ((ODE.continuous_globalSolution_apply V hV_lip (ρ, (σHat, S))).continuousOn.comp
        (continuousOn_id.sub continuousOn_const) fun _ _ ↦ mem_univ _)
      (fun t _ ↦ by
        have hs : HasDerivAt (fun s : ℝ ↦ s - ρ) 1 t := by
          simpa using (hasDerivAt_id t).sub_const ρ
        simpa only [Function.comp_def, one_smul] using
          (ODE.hasDerivAt_globalSolution V hV_lip (ρ, (σHat, S)) (t - ρ)).scomp t hs)
      (fun _ _ ↦ trivial) (by simp [ODE.nonautFlow_init _ hρ_mem])
    have hev := congr_arg Prod.snd (huniq (Ioo_subset_Icc_self hr_ioo))
    simpa [shellFlowVec_eq_nonautFlow hf ha hρ_mem (Ioo_subset_Icc_self hr_ioo)] using hev
  have hg_diff : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ × ℝ ↦
      (ODE.globalSolution V hV_lip (q.2.1, (q.1, q.2.2.1)) (q.2.2.2 - q.2.1)).2) :=
    contDiff_snd.comp (((ODE.contDiff_globalSolution (n := 0) V hV_lip
      (by simpa using hV_diff)).comp
      ((contDiff_snd.fst.prodMk (contDiff_fst.prodMk contDiff_snd.snd.fst)).prodMk
        (contDiff_snd.snd.snd.sub contDiff_snd.fst))).of_le (by simp))
  exact hg_diff.contDiffAt.congr_of_eventuallyEq (Filter.eventually_of_mem (hW_open.mem_nhds
    ⟨⟨by simp [ρ₀, hδ₁], by simp [x₀, σHat₀, S₀, hδ₁]⟩, hr₀_mem⟩) hW_eq)

theorem contDiffOn_shellFlow_params {f : ℝ → ℝ} {σ₀ : ℝ} (hf : IsConsumptionRate f σ₀) :
    ContDiffOn ℝ 1 (fun q : ℝ × ℝ × ℝ × ℝ ↦ shellFlow f σ₀ q.1 q.2.1 q.2.2.1 q.2.2.2)
      (univ ×ˢ Ioi 0 ×ˢ univ ×ˢ Ioi 0) :=
  contDiff_fst.comp_contDiffOn (contDiffOn_shellFlowVec hf)

end Papers.arxiv_2501_04212
