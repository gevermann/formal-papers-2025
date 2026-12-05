module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Andrews, Sophie Chen, "Modulus of
   continuity for solutions of non-local heat equations", arXiv:2507.19023 (v5),
   https://arxiv.org/abs/2507.19023. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.FractionalDirichlet
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Papers.arxiv_2507_19023.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Order.Compact
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Fractional Laplacian Barrier Function and Global Boundedness

Formalizes Appendix A of Andrews and Chen,
*Modulus of continuity for solutions of non-local heat equations* (`arXiv:2507.19023v5`) under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2507_19023.fracBarrier`: the smooth radial regularization barrier
  `Ψ(x) = (1 + ‖x‖ ^ 2) ^ (α / 2)`, together with smoothness,
  gradient norm bound `‖DΨ(x)‖ ≤ (α / 2) * Ψ(x)`, global growth bound, and second-difference
  bounds.
* `Papers.arxiv_2507_19023.fracBarrierOp`: the symmetric fractional Laplacian integral
  `L Ψ(x) = (C_{n+1, s} / 2) * ∫ r, (Ψ(x + r) + Ψ(x - r) - 2 Ψ(x)) / ‖r‖ ^ (n + 1 + 2s)`.
* `Papers.arxiv_2507_19023.integrableOn_fracBarrier_compl_closedBall`,
  `Papers.arxiv_2507_19023.integrable_fracBarrier_symmDiff`,
  `Papers.arxiv_2507_19023.hasPVNonlocalOp_fracBarrier`: absolute convergence of the truncated
  and symmetric integrals and principal-value convergence `L^δ Ψ(x) → L Ψ(x)` as `δ → 0⁺`.
* `Papers.arxiv_2507_19023.continuous_fracBarrierOp`,
  `Papers.arxiv_2507_19023.tendsto_fracBarrierOp_cocompact`,
  `Papers.arxiv_2507_19023.exists_bound_fracBarrierOp`,
  `Papers.arxiv_2507_19023.fracBarrierOp_zero_pos`,
  `Papers.arxiv_2507_19023.prop_frac_lap_reg_fn`: continuity, vanishing at infinity, global
  boundedness, and strict positivity of `sup_x L Ψ(x)`.

## Source correspondence

* `main.tex`:
  * `\label{fn_reg_frac_lap}` — `fracBarrier`.
  * `\label{frac_lap_psi}`, `\label{symm_form}` — `fracBarrierOp`,
    `hasPVNonlocalOp_fracBarrier`.
  * `\label{psi_global_growth}` — `fracBarrier_growth_le`.
  * `\label{prop_frac_lap_reg_fn}` — `continuous_fracBarrierOp`, `tendsto_fracBarrierOp_cocompact`,
    `exists_bound_fracBarrierOp`, `fracBarrierOp_zero_pos`, `prop_frac_lap_reg_fn`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_19023

open MeasureTheory Metric Set Filter
open scoped ENNReal Topology RealInnerProductSpace Pointwise

section BarrierProperties

variable {E : Type*} [NormedAddCommGroup E]

/-- Regularization barrier function $\Psi(x) = (1 + \|x\|^2)^{\alpha/2}$ for the fractional
Laplacian. -/
@[expose] def fracBarrier (α : ℝ) (x : E) : ℝ :=
  (1 + ‖x‖ ^ 2) ^ (α / 2)

/-- Definitional expansion of `fracBarrier`. -/
theorem fracBarrier_def (α : ℝ) (x : E) :
    fracBarrier α x = (1 + ‖x‖ ^ 2) ^ (α / 2) := rfl

theorem fracBarrier_pos (α : ℝ) (x : E) : 0 < fracBarrier α x := by
  rw [fracBarrier_def]
  exact Real.rpow_pos_of_pos (by positivity) _

theorem fracBarrier_ge_one {α : ℝ} (hα : 0 ≤ α) (x : E) : 1 ≤ fracBarrier α x := by
  rw [fracBarrier_def]
  exact Real.one_le_rpow (by linarith [sq_nonneg ‖x‖]) (by linarith)

@[simp]
theorem fracBarrier_zero (α : ℝ) : fracBarrier α (0 : E) = 1 := by
  simp [fracBarrier_def]

theorem fracBarrier_radial (α : ℝ) {x y : E} (h : ‖x‖ = ‖y‖) :
    fracBarrier α x = fracBarrier α y := by
  simp [fracBarrier_def, h]

theorem fracBarrier_neg (α : ℝ) (x : E) : fracBarrier α (-x) = fracBarrier α x :=
  fracBarrier_radial α (norm_neg x)

theorem fracBarrier_gt_one {α : ℝ} (hα : 0 < α) {x : E} (hx : x ≠ 0) :
    1 < fracBarrier α x := by
  rw [fracBarrier_def]
  have h1 : (1 : ℝ) < 1 + ‖x‖ ^ 2 := by
    have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
    nlinarith
  exact Real.one_lt_rpow h1 (by linarith)

theorem continuous_fracBarrier (α : ℝ) : Continuous (fracBarrier (E := E) α) := by
  unfold fracBarrier
  refine Continuous.rpow_const (continuous_const.add (continuous_norm.pow 2)) fun x ↦ ?_
  left
  positivity

private lemma tendsto_norm_cocompact_atTop_aux [ProperSpace E] :
    Tendsto (fun x : E ↦ ‖x‖) (cocompact E) atTop := by
  rw [Filter.tendsto_atTop]
  intro b
  refine Filter.mem_cocompact.mpr ⟨closedBall 0 b, isCompact_closedBall 0 b, fun x hx ↦ ?_⟩
  simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hx
  exact hx.le

theorem fracBarrier_tendsto_atTop [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {α : ℝ} (hα : 0 < α) :
    Tendsto (fracBarrier (E := E) α) (cocompact E) atTop := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have hnorm : Tendsto (fun x : E ↦ ‖x‖) (cocompact E) atTop :=
    tendsto_norm_cocompact_atTop_aux
  have hrpow : Tendsto (fun x : E ↦ ‖x‖ ^ α) (cocompact E) atTop :=
    (tendsto_rpow_atTop hα).comp hnorm
  refine tendsto_atTop_mono (fun x ↦ ?_) hrpow
  rw [fracBarrier_def]
  have hle : (‖x‖ ^ (2 : ℝ)) ^ (α / 2) ≤ (1 + ‖x‖ ^ 2) ^ (α / 2) := by
    refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
    rw [Real.rpow_two]
    linarith
  rwa [← Real.rpow_mul (norm_nonneg x), show (2 : ℝ) * (α / 2) = α by ring] at hle

theorem fracBarrier_growth_le {α : ℝ} (hα : 0 ≤ α) (y : E) :
    fracBarrier α y ≤ 2 ^ (α / 2) * (1 + ‖y‖ ^ α) := by
  rw [fracBarrier_def]
  have h2pos : 0 ≤ (2 : ℝ) ^ (α / 2) := Real.rpow_nonneg (by norm_num) _
  by_cases hy : ‖y‖ ≤ 1
  · have h1 : 1 + ‖y‖ ^ 2 ≤ 2 := by nlinarith [norm_nonneg y]
    have h2 : (1 + ‖y‖ ^ 2) ^ (α / 2) ≤ 2 ^ (α / 2) :=
      Real.rpow_le_rpow (by positivity) h1 (by linarith)
    have h3 : 1 ≤ 1 + ‖y‖ ^ α := by linarith [Real.rpow_nonneg (norm_nonneg y) α]
    nlinarith
  · push Not at hy
    have h1 : 1 + ‖y‖ ^ 2 ≤ 2 * ‖y‖ ^ 2 := by nlinarith
    have h2 : (1 + ‖y‖ ^ 2) ^ (α / 2) ≤ (2 * ‖y‖ ^ 2) ^ (α / 2) :=
      Real.rpow_le_rpow (by positivity) h1 (by linarith)
    have h3 : (2 * ‖y‖ ^ 2) ^ (α / 2) = 2 ^ (α / 2) * ‖y‖ ^ α := by
      rw [Real.mul_rpow (by norm_num) (sq_nonneg _)]
      congr 1
      rw [← Real.rpow_two ‖y‖, ← Real.rpow_mul (norm_nonneg y)]
      ring_nf
    have h4 : ‖y‖ ^ α ≤ 1 + ‖y‖ ^ α := by linarith
    nlinarith

private lemma rpow_add_le_two_rpow_mul {α a b : ℝ} (hα : 0 < α) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ α ≤ 2 ^ α * (a ^ α + b ^ α) := by
  have hm : a + b ≤ 2 * max a b := by
    have h1 : a ≤ max a b := le_max_left a b
    have h2 : b ≤ max a b := le_max_right a b
    linarith
  have hmax_nn : 0 ≤ max a b := le_trans ha (le_max_left a b)
  calc (a + b) ^ α
      ≤ (2 * max a b) ^ α := Real.rpow_le_rpow (add_nonneg ha hb) hm hα.le
    _ = 2 ^ α * (max a b) ^ α := Real.mul_rpow (by norm_num) hmax_nn
    _ ≤ 2 ^ α * (a ^ α + b ^ α) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by norm_num) _)
        rcases le_total a b with hab | hba
        · rw [max_eq_right hab]
          linarith [Real.rpow_nonneg ha α]
        · rw [max_eq_left hba]
          linarith [Real.rpow_nonneg hb α]

end BarrierProperties

section BarrierCalculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem contDiff_fracBarrier (α : ℝ) : ContDiff ℝ ⊤ (fracBarrier (E := E) α) := by
  unfold fracBarrier
  refine (contDiff_const.add (contDiff_norm_sq ℝ)).rpow_const_of_ne fun x ↦ ?_
  positivity

theorem hasFDerivAt_fracBarrier (α : ℝ) (x : E) :
    HasFDerivAt (fracBarrier (E := E) α)
      ((α * (1 + ‖x‖ ^ 2) ^ (α / 2 - 1)) • innerSL ℝ x) x := by
  have hsq : HasFDerivAt (fun y : E ↦ ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
    have hinner := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
    convert hinner using 1
    · ext y
      exact (real_inner_self_eq_norm_sq y).symm
    · ext v
      simp [two_smul, real_inner_comm]
  have hu : HasFDerivAt (fun y : E ↦ 1 + ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
    have h := (hasFDerivAt_const (1 : ℝ) x).add hsq
    rw [zero_add] at h
    exact h
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (α / 2))
      ((α / 2) * (1 + ‖x‖ ^ 2) ^ (α / 2 - 1)) (1 + ‖x‖ ^ 2) :=
    (Real.hasStrictDerivAt_rpow_const_of_ne (by positivity) (α / 2)).hasDerivAt
  have hcomp := hpow.comp_hasFDerivAt x hu
  have hsmul : ((α / 2) * (1 + ‖x‖ ^ 2) ^ (α / 2 - 1)) • ((2 : ℝ) • innerSL ℝ x) =
      (α * (1 + ‖x‖ ^ 2) ^ (α / 2 - 1)) • innerSL ℝ x := by
    rw [smul_smul]
    congr 1
    ring
  rw [hsmul] at hcomp
  exact hcomp

theorem fderiv_fracBarrier_norm_le {α : ℝ} (hα : 0 ≤ α) (x : E) :
    ‖fderiv ℝ (fracBarrier (E := E) α) x‖ ≤ (α / 2) * fracBarrier α x := by
  rw [(hasFDerivAt_fracBarrier α x).fderiv, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hα (Real.rpow_nonneg (by positivity) _)),
    innerSL_apply_norm]
  rw [fracBarrier_def]
  have hu : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have hsub : (1 + ‖x‖ ^ 2) ^ (α / 2 - 1) = (1 + ‖x‖ ^ 2) ^ (α / 2) / (1 + ‖x‖ ^ 2) := by
    rw [Real.rpow_sub hu, Real.rpow_one]
  rw [hsub]
  have h2x : 2 * ‖x‖ ≤ 1 + ‖x‖ ^ 2 := by nlinarith [sq_nonneg (1 - ‖x‖)]
  have hdiv : ‖x‖ / (1 + ‖x‖ ^ 2) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hu (by norm_num)]
    linarith
  have hpow_nn : 0 ≤ (1 + ‖x‖ ^ 2) ^ (α / 2) := Real.rpow_nonneg hu.le _
  calc α * ((1 + ‖x‖ ^ 2) ^ (α / 2) / (1 + ‖x‖ ^ 2)) * ‖x‖
      = α * (1 + ‖x‖ ^ 2) ^ (α / 2) * (‖x‖ / (1 + ‖x‖ ^ 2)) := by ring
    _ ≤ α * (1 + ‖x‖ ^ 2) ^ (α / 2) * (1 / 2) :=
        mul_le_mul_of_nonneg_left hdiv (mul_nonneg hα hpow_nn)
    _ = (α / 2) * (1 + ‖x‖ ^ 2) ^ (α / 2) := by ring

private lemma abs_symmDiff_le_of_second_deriv {g g' g'' : ℝ → ℝ} {M : ℝ}
    (hg' : ∀ t, HasDerivAt g (g' t) t)
    (hg'' : ∀ t, HasDerivAt g' (g'' t) t)
    (hbound : ∀ t ∈ Icc (-1 : ℝ) 1, |g'' t| ≤ M) :
    |g 1 + g (-1) - 2 * g 0| ≤ M := by
  have hg'_diff : ∀ t ∈ Icc (0 : ℝ) 1, |g' t - g' (-t)| ≤ 2 * M * t := by
    intro t ht
    have hsub : Icc (-t) t ⊆ Icc (-1 : ℝ) 1 := by
      intro u hu
      exact ⟨by linarith [hu.1, ht.2], by linarith [hu.2, ht.2]⟩
    have hlip : ‖g' t - g' (-t)‖ ≤ M * ‖t - (-t)‖ := by
      refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun u _ ↦ (hg'' u).hasDerivWithinAt) (fun u hu ↦ ?_) (convex_Icc (-t) t)
        ⟨by linarith [ht.1], by linarith [ht.1]⟩ ⟨by linarith [ht.1], le_rfl⟩
      simpa [Real.norm_eq_abs] using hbound u (hsub hu)
    have h2t : ‖t - (-t)‖ = 2 * t := by
      rw [Real.norm_eq_abs, show t - (-t) = 2 * t by ring, abs_of_nonneg (by linarith [ht.1])]
    rw [Real.norm_eq_abs, h2t] at hlip
    linarith
  let h : ℝ → ℝ := fun t ↦ g t + g (-t) - 2 * g 0
  have hh_deriv : ∀ t, HasDerivAt h (g' t - g' (-t)) t := by
    intro t
    have h1 := hg' t
    have h2 : HasDerivAt (fun u ↦ g (-u)) (g' (-t) * (-1)) t :=
      (hg' (-t)).comp t (hasDerivAt_neg t)
    have h3 := (h1.add h2).sub (hasDerivAt_const t (2 * g 0))
    convert h3 using 1
    ring
  have hh_cont : Continuous h := continuous_iff_continuousAt.mpr fun t ↦ (hh_deriv t).continuousAt
  have hφ_pos : MonotoneOn (fun t ↦ M * t ^ 2 - h t) (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
    · exact ((continuous_const.mul (continuous_pow 2)).sub hh_cont).continuousOn
    · intro t _
      have hd : HasDerivAt (fun u ↦ M * u ^ 2 - h u) (2 * M * t - (g' t - g' (-t))) t := by
        have hsq : HasDerivAt (fun u : ℝ ↦ M * u ^ 2) (M * (2 * t ^ (2 - 1))) t :=
          (hasDerivAt_pow 2 t).const_mul M
        convert hsq.sub (hh_deriv t) using 1
        ring
      exact hd.differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Icc (0 : ℝ) 1 := interior_subset ht
      have hd : HasDerivAt (fun u ↦ M * u ^ 2 - h u) (2 * M * t - (g' t - g' (-t))) t := by
        have hsq : HasDerivAt (fun u : ℝ ↦ M * u ^ 2) (M * (2 * t ^ (2 - 1))) t :=
          (hasDerivAt_pow 2 t).const_mul M
        convert hsq.sub (hh_deriv t) using 1
        ring
      rw [hd.deriv]
      linarith [(abs_le.mp (hg'_diff t ht')).2]
  have hφ_neg : MonotoneOn (fun t ↦ M * t ^ 2 + h t) (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
    · exact ((continuous_const.mul (continuous_pow 2)).add hh_cont).continuousOn
    · intro t _
      have hd : HasDerivAt (fun u ↦ M * u ^ 2 + h u) (2 * M * t + (g' t - g' (-t))) t := by
        have hsq : HasDerivAt (fun u : ℝ ↦ M * u ^ 2) (M * (2 * t ^ (2 - 1))) t :=
          (hasDerivAt_pow 2 t).const_mul M
        convert hsq.add (hh_deriv t) using 1
        ring
      exact hd.differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Icc (0 : ℝ) 1 := interior_subset ht
      have hd : HasDerivAt (fun u ↦ M * u ^ 2 + h u) (2 * M * t + (g' t - g' (-t))) t := by
        have hsq : HasDerivAt (fun u : ℝ ↦ M * u ^ 2) (M * (2 * t ^ (2 - 1))) t :=
          (hasDerivAt_pow 2 t).const_mul M
        convert hsq.add (hh_deriv t) using 1
        ring
      rw [hd.deriv]
      linarith [(abs_le.mp (hg'_diff t ht')).1]
  have h01_pos := hφ_pos ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have h01_neg := hφ_neg ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hh0 : h 0 = 0 := by simp [h]; ring
  have hh1 : h 1 = g 1 + g (-1) - 2 * g 0 := rfl
  rw [abs_le]
  constructor <;> linarith

private lemma fracBarrier_line_second_deriv (α : ℝ) (x r : E) :
    let u : ℝ → ℝ := fun t ↦ 1 + ‖x + t • r‖ ^ 2
    let g : ℝ → ℝ := fun t ↦ fracBarrier α (x + t • r)
    let g' : ℝ → ℝ := fun t ↦ α * (u t) ^ (α / 2 - 1) * ⟪x + t • r, r⟫
    let g'' : ℝ → ℝ := fun t ↦
      α * (u t) ^ (α / 2 - 1) * ‖r‖ ^ 2 +
        α * (α - 2) * (u t) ^ (α / 2 - 2) * ⟪x + t • r, r⟫ ^ 2
    (∀ t, HasDerivAt g (g' t) t) ∧ (∀ t, HasDerivAt g' (g'' t) t) := by
  intro u g g' g''
  have hu_eq : ∀ t, u t = (1 + ‖x‖ ^ 2) + 2 * ⟪x, r⟫ * t + ‖r‖ ^ 2 * t ^ 2 := by
    intro t
    change 1 + ‖x + t • r‖ ^ 2 = _
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hip_eq : ∀ t, ⟪x + t • r, r⟫ = ⟪x, r⟫ + ‖r‖ ^ 2 * t := by
    intro t
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    ring
  have hu_deriv : ∀ t, HasDerivAt u (2 * ⟪x + t • r, r⟫) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 + ‖x‖ ^ 2) + 2 * ⟪x, r⟫ * s + ‖r‖ ^ 2 * s ^ 2)
        (2 * ⟪x, r⟫ + ‖r‖ ^ 2 * (2 * t ^ (2 - 1))) t := by
      have ha : HasDerivAt (fun s : ℝ ↦ 2 * ⟪x, r⟫ * s) (2 * ⟪x, r⟫ * 1) t :=
        (hasDerivAt_id t).const_mul (2 * ⟪x, r⟫)
      have hb : HasDerivAt (fun s : ℝ ↦ ‖r‖ ^ 2 * s ^ 2) (‖r‖ ^ 2 * (2 * t ^ (2 - 1))) t :=
        (hasDerivAt_pow 2 t).const_mul (‖r‖ ^ 2)
      convert ((hasDerivAt_const t (1 + ‖x‖ ^ 2)).add ha).add hb using 1
      ring
    have hfun : u = fun s : ℝ ↦ (1 + ‖x‖ ^ 2) + 2 * ⟪x, r⟫ * s + ‖r‖ ^ 2 * s ^ 2 :=
      funext hu_eq
    rw [hfun]
    convert h1 using 1
    rw [hip_eq t]
    ring
  have hip_deriv : ∀ t, HasDerivAt (fun s : ℝ ↦ ⟪x + s • r, r⟫) (‖r‖ ^ 2) t := by
    intro t
    have hfun : (fun s : ℝ ↦ ⟪x + s • r, r⟫) = fun s : ℝ ↦ ⟪x, r⟫ + ‖r‖ ^ 2 * s :=
      funext hip_eq
    rw [hfun]
    have h1 : HasDerivAt (fun s : ℝ ↦ ⟪x, r⟫ + ‖r‖ ^ 2 * s) (0 + ‖r‖ ^ 2 * 1) t :=
      (hasDerivAt_const t ⟪x, r⟫).add ((hasDerivAt_id t).const_mul (‖r‖ ^ 2))
    simpa [zero_add, mul_one] using h1
  constructor
  · intro t
    have hpow : HasDerivAt (fun s : ℝ ↦ s ^ (α / 2))
        ((α / 2) * (u t) ^ (α / 2 - 1)) (u t) :=
      (Real.hasStrictDerivAt_rpow_const_of_ne (by positivity : u t ≠ 0) (α / 2)).hasDerivAt
    have hcomp : HasDerivAt g
        (((α / 2) * (u t) ^ (α / 2 - 1)) * (2 * ⟪x + t • r, r⟫)) t :=
      hpow.comp t (hu_deriv t)
    have hderiv_eq : ((α / 2) * (u t) ^ (α / 2 - 1)) * (2 * ⟪x + t • r, r⟫) = g' t := by
      dsimp only [g']
      ring
    rwa [hderiv_eq] at hcomp
  · intro t
    have hpow : HasDerivAt (fun s : ℝ ↦ s ^ (α / 2 - 1))
        ((α / 2 - 1) * (u t) ^ (α / 2 - 1 - 1)) (u t) :=
      (Real.hasStrictDerivAt_rpow_const_of_ne (by positivity : u t ≠ 0) (α / 2 - 1)).hasDerivAt
    have h1 : HasDerivAt (fun s : ℝ ↦ α * (u s) ^ (α / 2 - 1))
        (α * ((α / 2 - 1) * (u t) ^ (α / 2 - 1 - 1) * (2 * ⟪x + t • r, r⟫))) t :=
      (hpow.comp t (hu_deriv t)).const_mul α
    have hprod := h1.mul (hip_deriv t)
    convert hprod using 1
    have hexp : α / 2 - 1 - 1 = α / 2 - 2 := by ring
    rw [hexp]
    ring

private lemma abs_fracBarrier_line_second_deriv_le {α : ℝ} (hα : 0 ≤ α) (x r : E) (t : ℝ) :
    let u := 1 + ‖x + t • r‖ ^ 2
    |α * u ^ (α / 2 - 1) * ‖r‖ ^ 2 +
        α * (α - 2) * u ^ (α / 2 - 2) * ⟪x + t • r, r⟫ ^ 2| ≤
      (α + |α * (α - 2)|) * u ^ (α / 2 - 1) * ‖r‖ ^ 2 := by
  intro u
  have hu : 0 < u := by positivity
  have hcs : ⟪x + t • r, r⟫ ^ 2 ≤ u * ‖r‖ ^ 2 := by
    have h1 : |⟪x + t • r, r⟫| ≤ ‖x + t • r‖ * ‖r‖ := abs_real_inner_le_norm (x + t • r) r
    have h2 : ⟪x + t • r, r⟫ ^ 2 ≤ (‖x + t • r‖ * ‖r‖) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h3 : ‖x + t • r‖ ^ 2 ≤ u := by
      dsimp only [u]
      linarith
    calc ⟪x + t • r, r⟫ ^ 2
        ≤ ‖x + t • r‖ ^ 2 * ‖r‖ ^ 2 := by simpa [mul_pow] using h2
      _ ≤ u * ‖r‖ ^ 2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖r‖)
  have hrpow_mul : u ^ (α / 2 - 2) * u = u ^ (α / 2 - 1) := by
    conv_lhs => arg 2; rw [← Real.rpow_one u]
    rw [← Real.rpow_add hu]
    ring_nf
  have hterm1 : |α * u ^ (α / 2 - 1) * ‖r‖ ^ 2| = α * u ^ (α / 2 - 1) * ‖r‖ ^ 2 :=
    abs_of_nonneg (mul_nonneg (mul_nonneg hα (Real.rpow_nonneg hu.le _)) (sq_nonneg _))
  have hterm2 : |α * (α - 2) * u ^ (α / 2 - 2) * ⟪x + t • r, r⟫ ^ 2| ≤
      |α * (α - 2)| * u ^ (α / 2 - 1) * ‖r‖ ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hu.le (α / 2 - 2)),
      abs_of_nonneg (sq_nonneg ⟪x + t • r, r⟫)]
    calc |α * (α - 2)| * u ^ (α / 2 - 2) * ⟪x + t • r, r⟫ ^ 2
        ≤ |α * (α - 2)| * u ^ (α / 2 - 2) * (u * ‖r‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hu.le _))
      _ = |α * (α - 2)| * (u ^ (α / 2 - 2) * u) * ‖r‖ ^ 2 := by ring
      _ = |α * (α - 2)| * u ^ (α / 2 - 1) * ‖r‖ ^ 2 := by rw [hrpow_mul]
  calc |α * u ^ (α / 2 - 1) * ‖r‖ ^ 2 +
          α * (α - 2) * u ^ (α / 2 - 2) * ⟪x + t • r, r⟫ ^ 2|
      ≤ |α * u ^ (α / 2 - 1) * ‖r‖ ^ 2| +
          |α * (α - 2) * u ^ (α / 2 - 2) * ⟪x + t • r, r⟫ ^ 2| := abs_add_le _ _
    _ ≤ α * u ^ (α / 2 - 1) * ‖r‖ ^ 2 + |α * (α - 2)| * u ^ (α / 2 - 1) * ‖r‖ ^ 2 := by
        linarith [hterm1, hterm2]
    _ = (α + |α * (α - 2)|) * u ^ (α / 2 - 1) * ‖r‖ ^ 2 := by ring

/-- Uniform second-order difference bound for `fracBarrier α` when `0 < α < 2`. -/
theorem abs_fracBarrier_symmDiff_le {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (x r : E) :
    |fracBarrier α (x + r) + fracBarrier α (x - r) - 2 * fracBarrier α x| ≤
      (α + |α * (α - 2)|) * ‖r‖ ^ 2 := by
  obtain ⟨hg', hg''⟩ := fracBarrier_line_second_deriv α x r
  have h := abs_symmDiff_le_of_second_deriv (M :=
    (α + |α * (α - 2)|) * ‖r‖ ^ 2) hg' hg'' fun t _ ↦ by
    have h1 := abs_fracBarrier_line_second_deriv_le hα0.le x r t
    have hpow : (1 + ‖x + t • r‖ ^ 2) ^ (α / 2 - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖x + t • r‖]) (by linarith)
    have hmul : (α + |α * (α - 2)|) * (1 + ‖x + t • r‖ ^ 2) ^ (α / 2 - 1) * ‖r‖ ^ 2 ≤
        (α + |α * (α - 2)|) * 1 * ‖r‖ ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact mul_le_mul_of_nonneg_left hpow (add_nonneg hα0.le (abs_nonneg _))
    linarith
  simpa [sub_eq_add_neg] using h

/-- Near-field second-order difference bound for `fracBarrier α` when `‖r‖ ≤ ‖x‖ / 2`. -/
theorem abs_fracBarrier_symmDiff_le_of_norm_le {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {x r : E} (hx : 0 < ‖x‖) (hr : ‖r‖ ≤ ‖x‖ / 2) :
    |fracBarrier α (x + r) + fracBarrier α (x - r) - 2 * fracBarrier α x| ≤
      (α + |α * (α - 2)|) * (‖x‖ / 2) ^ (α - 2) * ‖r‖ ^ 2 := by
  obtain ⟨hg', hg''⟩ := fracBarrier_line_second_deriv α x r
  have hhalf : 0 < ‖x‖ / 2 := half_pos hx
  have h := abs_symmDiff_le_of_second_deriv
    (M := (α + |α * (α - 2)|) * (‖x‖ / 2) ^ (α - 2) * ‖r‖ ^ 2) hg' hg'' fun t ht ↦ by
    have h1 := abs_fracBarrier_line_second_deriv_le hα0.le x r t
    have htabs : |t| ≤ 1 := abs_le.mpr ht
    have htr : ‖t • r‖ ≤ ‖x‖ / 2 := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |t| * ‖r‖ ≤ 1 * ‖r‖ := mul_le_mul_of_nonneg_right htabs (norm_nonneg r)
        _ = ‖r‖ := one_mul _
        _ ≤ ‖x‖ / 2 := hr
    have hz : ‖x‖ / 2 ≤ ‖x + t • r‖ := by
      have hsub : ‖x‖ ≤ ‖x + t • r‖ + ‖t • r‖ := by
        simpa using norm_add_le (x + t • r) (-(t • r))
      linarith
    have hzsq : (‖x‖ / 2) ^ 2 ≤ 1 + ‖x + t • r‖ ^ 2 := by
      have hsq : (‖x‖ / 2) ^ 2 ≤ ‖x + t • r‖ ^ 2 :=
        pow_le_pow_left₀ hhalf.le hz 2
      linarith
    have hpow : (1 + ‖x + t • r‖ ^ 2) ^ (α / 2 - 1) ≤ (‖x‖ / 2) ^ (α - 2) := by
      have hle := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hhalf) hzsq
        (by linarith : α / 2 - 1 ≤ 0)
      have heq : ((‖x‖ / 2) ^ 2) ^ (α / 2 - 1) = (‖x‖ / 2) ^ (α - 2) := by
        rw [← Real.rpow_two (‖x‖ / 2), ← Real.rpow_mul hhalf.le]
        ring_nf
      linarith
    have hmul : (α + |α * (α - 2)|) * (1 + ‖x + t • r‖ ^ 2) ^ (α / 2 - 1) * ‖r‖ ^ 2 ≤
        (α + |α * (α - 2)|) * (‖x‖ / 2) ^ (α - 2) * ‖r‖ ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact mul_le_mul_of_nonneg_left hpow (add_nonneg hα0.le (abs_nonneg _))
    linarith
  simpa [sub_eq_add_neg] using h

end BarrierCalculus

section FractionalBarrierOperator

/-- Symmetric integral form of the fractional Laplacian applied to `fracBarrier α` on
$\mathbb{R}^{n+1}$:
$L \Psi(x) = \frac{C_{n+1,s}}{2} \int_{\mathbb{R}^{n+1}}
\frac{\Psi(x+r) + \Psi(x-r) - 2\Psi(x)}{\|r\|^{n+1+2s}}\, dr$. -/
@[expose] def fracBarrierOp (n : ℕ) (s α : ℝ) (x : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  (MeasureTheory.fractionalKernelConst (n + 1) (2 * s) / 2) *
    ∫ r : EuclideanSpace ℝ (Fin (n + 1)),
      (fracBarrier α (x + r) + fracBarrier α (x - r) - 2 * fracBarrier α x) /
        ‖r‖ ^ ((n + 1 : ℝ) + 2 * s)

/-- Definitional expansion of `fracBarrierOp`. -/
theorem fracBarrierOp_def (n : ℕ) (s α : ℝ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    fracBarrierOp n s α x =
      (MeasureTheory.fractionalKernelConst (n + 1) (2 * s) / 2) *
        ∫ r : EuclideanSpace ℝ (Fin (n + 1)),
          (fracBarrier α (x + r) + fracBarrier α (x - r) - 2 * fracBarrier α x) /
            ‖r‖ ^ ((n + 1 : ℝ) + 2 * s) := rfl

private lemma finrank_euclid (n : ℕ) :
    (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) : ℝ) = (n + 1 : ℝ) := by
  rw [finrank_euclideanSpace_fin]
  push_cast
  rfl

private lemma volume_sphere_zero (n : ℕ) (R : ℝ) :
    (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) (sphere 0 R) = 0 :=
  MeasureTheory.Measure.addHaar_sphere volume 0 R

private lemma restrict_compl_ball_eq_compl_closedBall (n : ℕ) (R : ℝ) :
    (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict (ball 0 R)ᶜ =
      volume.restrict (closedBall 0 R)ᶜ := by
  refine Measure.restrict_congr_set ?_
  rw [ae_eq_set]
  have h1 : (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R)ᶜ \ (closedBall 0 R)ᶜ ⊆ sphere 0 R := by
    intro x hx
    simp only [Set.mem_sdiff, mem_compl_iff, mem_ball, not_lt, mem_closedBall, not_not,
      mem_sphere] at hx ⊢
    exact le_antisymm hx.2 hx.1
  have h2 : (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R)ᶜ \ (ball 0 R)ᶜ = ∅ := by
    ext x
    simp only [Set.mem_sdiff, mem_compl_iff, mem_closedBall, not_le, mem_ball, not_not,
      mem_empty_iff_false, iff_false, not_and]
    intro hlt hgt
    linarith
  exact ⟨measure_mono_null h1 (volume_sphere_zero n R), by rw [h2, measure_empty]⟩

private lemma integral_norm_rpow_compl_closedBall_scale (n : ℕ) (p : ℝ) {R : ℝ} (hR : 0 < R) :
    ∫ r : EuclideanSpace ℝ (Fin (n + 1)) in (closedBall 0 R)ᶜ, ‖r‖ ^ p =
      R ^ ((n + 1 : ℝ) + p) *
        ∫ u : EuclideanSpace ℝ (Fin (n + 1)) in (closedBall 0 1)ᶜ, ‖u‖ ^ p := by
  have himg : R • (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)ᶜ = (closedBall 0 R)ᶜ := by
    ext y
    simp only [mem_smul_set, mem_compl_iff, mem_closedBall, dist_zero_right, not_le]
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [norm_smul, Real.norm_of_nonneg hR.le]
      nlinarith
    · intro hy
      refine ⟨R⁻¹ • y, ?_, smul_inv_smul₀ hR.ne' y⟩
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
      have : R⁻¹ * R < R⁻¹ * ‖y‖ := mul_lt_mul_of_pos_left hy (inv_pos.mpr hR)
      rwa [inv_mul_cancel₀ hR.ne'] at this
  have hscale := MeasureTheory.Measure.setIntegral_comp_smul_of_pos (μ := volume)
    (fun r : EuclideanSpace ℝ (Fin (n + 1)) ↦ ‖r‖ ^ p) (closedBall 0 1)ᶜ hR
  rw [himg, finrank_euclideanSpace_fin] at hscale
  have hlhs :
      ∫ u : EuclideanSpace ℝ (Fin (n + 1)) in (closedBall 0 1)ᶜ, ‖R • u‖ ^ p =
        R ^ p * ∫ u : EuclideanSpace ℝ (Fin (n + 1)) in (closedBall 0 1)ᶜ, ‖u‖ ^ p := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only
    rw [norm_smul, Real.norm_of_nonneg hR.le, Real.mul_rpow hR.le (norm_nonneg u)]
  rw [hlhs, smul_eq_mul] at hscale
  have hRpow : R ^ (n + 1) ≠ 0 := pow_ne_zero _ hR.ne'
  have hRpow_eq : R ^ (n + 1) = R ^ (n + 1 : ℝ) := by
    rw [← Real.rpow_natCast R (n + 1)]
    push_cast
    rfl
  have hmul : ∫ r : EuclideanSpace ℝ (Fin (n + 1)) in (closedBall 0 R)ᶜ, ‖r‖ ^ p =
      R ^ (n + 1) * (R ^ p *
        ∫ u : EuclideanSpace ℝ (Fin (n + 1)) in (closedBall 0 1)ᶜ, ‖u‖ ^ p) := by
    calc ∫ r : EuclideanSpace ℝ (Fin (n + 1)) in (closedBall 0 R)ᶜ, ‖r‖ ^ p
        = R ^ (n + 1) * ((R ^ (n + 1))⁻¹ *
            ∫ r : EuclideanSpace ℝ (Fin (n + 1)) in (closedBall 0 R)ᶜ, ‖r‖ ^ p) := by
          rw [← mul_assoc, mul_inv_cancel₀ hRpow, one_mul]
      _ = R ^ (n + 1) * (R ^ p *
            ∫ u : EuclideanSpace ℝ (Fin (n + 1)) in (closedBall 0 1)ᶜ, ‖u‖ ^ p) := by
          rw [← hscale]
  rw [hmul, hRpow_eq, ← mul_assoc, ← Real.rpow_add hR]

/-- For every `x` and `δ > 0`, the truncated fractional Laplacian integrand of `fracBarrier α`
is integrable outside `closedBall 0 δ`. -/
theorem integrableOn_fracBarrier_compl_closedBall {n : ℕ} {s α δ : ℝ}
    (hs0 : 0 < s) (hα0 : 0 < α) (hα2s : α < 2 * s) (hδ : 0 < δ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    IntegrableOn
      (fun r : EuclideanSpace ℝ (Fin (n + 1)) ↦
        MeasureTheory.fractionalKernelConst (n + 1) (2 * s) *
          ‖r‖ ^ (-((n + 1 : ℝ) + 2 * s)) * (fracBarrier α (x + r) - fracBarrier α x))
      (closedBall 0 δ)ᶜ := by
  set C := MeasureTheory.fractionalKernelConst (n + 1) (2 * s)
  set K₀ := |C| * (2 ^ (α / 2) * (1 + 2 ^ α * ‖x‖ ^ α) + fracBarrier α x)
  set K₁ := |C| * (2 ^ (α / 2) * 2 ^ α)
  have hint0 : IntegrableOn (fun r : EuclideanSpace ℝ (Fin (n + 1)) ↦
      ‖r‖ ^ (-((n + 1 : ℝ) + 2 * s))) (closedBall 0 δ)ᶜ := by
    rw [TauCeti.integrableOn_norm_rpow_compl_closedBall_iff hδ, finrank_euclid]
    linarith
  have hint1 : IntegrableOn (fun r : EuclideanSpace ℝ (Fin (n + 1)) ↦
      ‖r‖ ^ (α - ((n + 1 : ℝ) + 2 * s))) (closedBall 0 δ)ᶜ := by
    rw [TauCeti.integrableOn_norm_rpow_compl_closedBall_iff hδ, finrank_euclid]
    linarith
  have hdom : IntegrableOn (fun r : EuclideanSpace ℝ (Fin (n + 1)) ↦
      K₀ * ‖r‖ ^ (-((n + 1 : ℝ) + 2 * s)) + K₁ * ‖r‖ ^ (α - ((n + 1 : ℝ) + 2 * s)))
      (closedBall 0 δ)ᶜ :=
    (hint0.const_mul K₀).add (hint1.const_mul K₁)
  have hmeas : AEStronglyMeasurable
      (fun r : EuclideanSpace ℝ (Fin (n + 1)) ↦
        C * ‖r‖ ^ (-((n + 1 : ℝ) + 2 * s)) * (fracBarrier α (x + r) - fracBarrier α x))
      (volume.restrict (closedBall 0 δ)ᶜ) := by
    have h1 : ContinuousOn (fun r : EuclideanSpace ℝ (Fin (n + 1)) ↦
        ‖r‖ ^ (-((n + 1 : ℝ) + 2 * s))) (closedBall 0 δ)ᶜ := by
      refine ContinuousOn.rpow_const continuous_norm.continuousOn fun r hr ↦ ?_
      left
      simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hr
      linarith
    have h2 : Continuous (fun r : EuclideanSpace ℝ (Fin (n + 1)) ↦
        fracBarrier α (x + r) - fracBarrier α x) :=
      ((continuous_fracBarrier α).comp (continuous_const.add continuous_id)).sub continuous_const
    exact ((continuousOn_const.mul h1).mul h2.continuousOn).aestronglyMeasurable
      measurableSet_closedBall.compl
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with r hr
  have hrpos : 0 < ‖r‖ := by
    simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hr
    linarith
  have hdiff : |fracBarrier α (x + r) - fracBarrier α x| ≤
      2 ^ (α / 2) * (1 + 2 ^ α * ‖x‖ ^ α) + fracBarrier α x +
        (2 ^ (α / 2) * 2 ^ α) * ‖r‖ ^ α := by
    have h1 : fracBarrier α (x + r) ≤ 2 ^ (α / 2) * (1 + ‖x + r‖ ^ α) :=
      fracBarrier_growth_le hα0.le (x + r)
    have h2 : ‖x + r‖ ^ α ≤ 2 ^ α * (‖x‖ ^ α + ‖r‖ ^ α) :=
      (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le x r) hα0.le).trans
        (rpow_add_le_two_rpow_mul hα0 (norm_nonneg x) (norm_nonneg r))
    have h3 : 0 ≤ (2 : ℝ) ^ (α / 2) := Real.rpow_nonneg (by norm_num) _
    have h4 : |fracBarrier α (x + r) - fracBarrier α x| ≤
        fracBarrier α (x + r) + fracBarrier α x := by
      have ha := (fracBarrier_pos α (x + r)).le
      have hb := (fracBarrier_pos α x).le
      rw [abs_le]
      constructor <;> linarith
    nlinarith
  have hnorm_eq : ‖C * ‖r‖ ^ (-((n + 1 : ℝ) + 2 * s)) *
      (fracBarrier α (x + r) - fracBarrier α x)‖ =
      |C| * ‖r‖ ^ (-((n + 1 : ℝ) + 2 * s)) * |fracBarrier α (x + r) - fracBarrier α x| := by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hrpos.le _)]
  rw [hnorm_eq]
  have hrpow_mul : ‖r‖ ^ (-((n + 1 : ℝ) + 2 * s)) * ‖r‖ ^ α =
      ‖r‖ ^ (α - ((n + 1 : ℝ) + 2 * s)) := by
    rw [← Real.rpow_add hrpos]
    ring_nf
  have hmul : |C| * ‖r‖ ^ (-((n + 1 : ℝ) + 2 * s)) * |fracBarrier α (x + r) - fracBarrier α x| ≤
      |C| * ‖r‖ ^ (-((n + 1 : ℝ) + 2 * s)) *
        (2 ^ (α / 2) * (1 + 2 ^ α * ‖x‖ ^ α) + fracBarrier α x +
          (2 ^ (α / 2) * 2 ^ α) * ‖r‖ ^ α) :=
    mul_le_mul_of_nonneg_left hdiff
      (mul_nonneg (abs_nonneg C) (Real.rpow_nonneg hrpos.le (-((n + 1 : ℝ) + 2 * s))))
  calc |C| * ‖r‖ ^ (-((n + 1 : ℝ) + 2 * s)) * |fracBarrier α (x + r) - fracBarrier α x|
      ≤ |C| * ‖r‖ ^ (-((n + 1 : ℝ) + 2 * s)) *
          (2 ^ (α / 2) * (1 + 2 ^ α * ‖x‖ ^ α) + fracBarrier α x +
            2 ^ (α / 2) * 2 ^ α * ‖r‖ ^ α) := hmul
    _ = K₀ * ‖r‖ ^ (-((n + 1 : ℝ) + 2 * s)) +
          K₁ * (‖r‖ ^ (-((n + 1 : ℝ) + 2 * s)) * ‖r‖ ^ α) := by ring
    _ = K₀ * ‖r‖ ^ (-((n + 1 : ℝ) + 2 * s)) + K₁ * ‖r‖ ^ (α - ((n + 1 : ℝ) + 2 * s)) := by
        rw [hrpow_mul]

private lemma aestronglyMeasurable_fracBarrier_symmDiff (n : ℕ) (s α : ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    AEStronglyMeasurable
      (fun r : EuclideanSpace ℝ (Fin (n + 1)) ↦
        (fracBarrier α (x + r) + fracBarrier α (x - r) - 2 * fracBarrier α x) /
          ‖r‖ ^ ((n + 1 : ℝ) + 2 * s)) volume := by
  have hnum : Continuous (fun r : EuclideanSpace ℝ (Fin (n + 1)) ↦
      fracBarrier α (x + r) + fracBarrier α (x - r) - 2 * fracBarrier α x) :=
    (((continuous_fracBarrier α).comp (continuous_const.add continuous_id)).add
      ((continuous_fracBarrier α).comp (continuous_const.sub continuous_id))).sub continuous_const
  have hden : Measurable (fun r : EuclideanSpace ℝ (Fin (n + 1)) ↦
      ‖r‖ ^ ((n + 1 : ℝ) + 2 * s)) :=
    continuous_norm.measurable.pow_const _
  exact (hnum.measurable.div hden).aestronglyMeasurable

private lemma exists_uniform_dom_fracBarrier_symmDiff {n : ℕ} {s α : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hα0 : 0 < α) (hα2s : α < 2 * s) (D : ℝ) (hD : 0 ≤ D) :
    ∃ g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ, Integrable g volume ∧
      ∀ x : EuclideanSpace ℝ (Fin (n + 1)), ‖x‖ ≤ D →
        ∀ᵐ r : EuclideanSpace ℝ (Fin (n + 1)),
          ‖(fracBarrier α (x + r) + fracBarrier α (x - r) - 2 * fracBarrier α x) /
              ‖r‖ ^ ((n + 1 : ℝ) + 2 * s)‖ ≤ g r := by
  set M₁ := α + |α * (α - 2)|
  set H := 2 * (2 ^ (α / 2) * (1 + (D + 1) ^ α)) + 2 * (2 ^ (α / 2) * (1 + D ^ α))
  let g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun r ↦
    if ‖r‖ < 1 then M₁ * ‖r‖ ^ (2 - ((n + 1 : ℝ) + 2 * s))
    else H * ‖r‖ ^ (α - ((n + 1 : ℝ) + 2 * s))
  refine ⟨g, ?_, ?_⟩
  · have hg_ball : IntegrableOn g (ball 0 1) := by
      have hint : IntegrableOn (fun r : EuclideanSpace ℝ (Fin (n + 1)) ↦
          M₁ * ‖r‖ ^ (2 - ((n + 1 : ℝ) + 2 * s))) (ball 0 1) := by
        refine (TauCeti.integrableOn_norm_rpow_ball ?_).const_mul M₁
        rw [finrank_euclid]
        linarith
      refine hint.congr_fun (fun r hr ↦ ?_) measurableSet_ball
      simp only [g, mem_ball, dist_zero_right] at hr ⊢
      exact (ite_eq_left_iff.mpr fun h ↦ (h hr).elim).symm
    have hg_compl : IntegrableOn g (ball 0 1)ᶜ := by
      have hint : IntegrableOn (fun r : EuclideanSpace ℝ (Fin (n + 1)) ↦
          H * ‖r‖ ^ (α - ((n + 1 : ℝ) + 2 * s))) (ball 0 1)ᶜ := by
        rw [IntegrableOn, restrict_compl_ball_eq_compl_closedBall]
        refine ((TauCeti.integrableOn_norm_rpow_compl_closedBall_iff
          zero_lt_one).mpr ?_).const_mul H
        rw [finrank_euclid]
        linarith
      refine hint.congr_fun (fun r hr ↦ ?_) measurableSet_ball.compl
      simp only [g, mem_compl_iff, mem_ball, dist_zero_right] at hr ⊢
      exact (ite_eq_right_iff.mpr fun h ↦ (hr h).elim).symm
    have hunion := hg_ball.union hg_compl
    rw [union_compl_self] at hunion
    exact integrableOn_univ.mp hunion
  · intro x hx
    have hne0 : ∀ᵐ r : EuclideanSpace ℝ (Fin (n + 1)), r ≠ 0 := by
      rw [ae_iff]
      simp
    filter_upwards [hne0] with r hr0
    have hrpos : 0 < ‖r‖ := norm_pos_iff.mpr hr0
    have hden_pos : 0 < ‖r‖ ^ ((n + 1 : ℝ) + 2 * s) := Real.rpow_pos_of_pos hrpos _
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hden_pos]
    dsimp only [g]
    split_ifs with hr1
    · have hnum := abs_fracBarrier_symmDiff_le hα0 (by linarith) x r
      calc |fracBarrier α (x + r) + fracBarrier α (x - r) - 2 * fracBarrier α x| /
              ‖r‖ ^ ((n + 1 : ℝ) + 2 * s)
          ≤ (M₁ * ‖r‖ ^ 2) / ‖r‖ ^ ((n + 1 : ℝ) + 2 * s) :=
            div_le_div_of_nonneg_right hnum hden_pos.le
        _ = M₁ * (‖r‖ ^ (2 : ℝ) / ‖r‖ ^ ((n + 1 : ℝ) + 2 * s)) := by
            rw [Real.rpow_two]; ring
        _ = M₁ * ‖r‖ ^ (2 - ((n + 1 : ℝ) + 2 * s)) := by rw [← Real.rpow_sub hrpos]
    · push Not at hr1
      have hr_pow : 1 ≤ ‖r‖ ^ α := Real.one_le_rpow hr1 hα0.le
      have h2pos : 0 ≤ (2 : ℝ) ^ (α / 2) := Real.rpow_nonneg (by norm_num) _
      have hpm : ∀ y : EuclideanSpace ℝ (Fin (n + 1)), ‖y‖ ≤ (D + 1) * ‖r‖ →
          fracBarrier α y ≤ 2 ^ (α / 2) * (1 + (D + 1) ^ α) * ‖r‖ ^ α := by
        intro y hy
        have h1 := fracBarrier_growth_le hα0.le y
        have h2 : ‖y‖ ^ α ≤ ((D + 1) * ‖r‖) ^ α :=
          Real.rpow_le_rpow (norm_nonneg y) hy hα0.le
        rw [Real.mul_rpow (by linarith) hrpos.le] at h2
        have h3 : 1 + ‖y‖ ^ α ≤ (1 + (D + 1) ^ α) * ‖r‖ ^ α := by
          nlinarith [Real.rpow_nonneg (by linarith : 0 ≤ D + 1) α]
        calc fracBarrier α y
            ≤ 2 ^ (α / 2) * (1 + ‖y‖ ^ α) := h1
          _ ≤ 2 ^ (α / 2) * ((1 + (D + 1) ^ α) * ‖r‖ ^ α) :=
              mul_le_mul_of_nonneg_left h3 h2pos
          _ = 2 ^ (α / 2) * (1 + (D + 1) ^ α) * ‖r‖ ^ α := by ring
      have hadd_le : ‖x + r‖ ≤ (D + 1) * ‖r‖ := by
        have h1 : ‖x + r‖ ≤ ‖x‖ + ‖r‖ := norm_add_le x r
        nlinarith
      have hsub_le : ‖x - r‖ ≤ (D + 1) * ‖r‖ := by
        have h1 : ‖x - r‖ ≤ ‖x‖ + ‖r‖ := norm_sub_le x r
        nlinarith
      have hx_bound : fracBarrier α x ≤ 2 ^ (α / 2) * (1 + D ^ α) * ‖r‖ ^ α := by
        have h1 := fracBarrier_growth_le hα0.le x
        have h2 : ‖x‖ ^ α ≤ D ^ α := Real.rpow_le_rpow (norm_nonneg x) hx hα0.le
        have h3 : 1 + ‖x‖ ^ α ≤ (1 + D ^ α) * ‖r‖ ^ α := by
          nlinarith [Real.rpow_nonneg hD α]
        calc fracBarrier α x
            ≤ 2 ^ (α / 2) * (1 + ‖x‖ ^ α) := h1
          _ ≤ 2 ^ (α / 2) * ((1 + D ^ α) * ‖r‖ ^ α) :=
              mul_le_mul_of_nonneg_left h3 h2pos
          _ = 2 ^ (α / 2) * (1 + D ^ α) * ‖r‖ ^ α := by ring
      have hnum : |fracBarrier α (x + r) + fracBarrier α (x - r) - 2 * fracBarrier α x| ≤
          H * ‖r‖ ^ α := by
        have htri : |fracBarrier α (x + r) + fracBarrier α (x - r) - 2 * fracBarrier α x| ≤
            fracBarrier α (x + r) + fracBarrier α (x - r) + 2 * fracBarrier α x := by
          have ha := (fracBarrier_pos α (x + r)).le
          have hb := (fracBarrier_pos α (x - r)).le
          have hc := (fracBarrier_pos α x).le
          rw [abs_le]
          constructor <;> linarith
        have h1 := hpm (x + r) hadd_le
        have h2 := hpm (x - r) hsub_le
        dsimp only [H]
        linarith
      calc |fracBarrier α (x + r) + fracBarrier α (x - r) - 2 * fracBarrier α x| /
              ‖r‖ ^ ((n + 1 : ℝ) + 2 * s)
          ≤ (H * ‖r‖ ^ α) / ‖r‖ ^ ((n + 1 : ℝ) + 2 * s) :=
            div_le_div_of_nonneg_right hnum hden_pos.le
        _ = H * (‖r‖ ^ α / ‖r‖ ^ ((n + 1 : ℝ) + 2 * s)) := by ring
        _ = H * ‖r‖ ^ (α - ((n + 1 : ℝ) + 2 * s)) := by rw [← Real.rpow_sub hrpos]

/-- Absolute integrability of the symmetric fractional Laplacian integrand of `fracBarrier α`. -/
theorem integrable_fracBarrier_symmDiff {n : ℕ} {s α : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hα0 : 0 < α) (hα2s : α < 2 * s)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    Integrable
      (fun r : EuclideanSpace ℝ (Fin (n + 1)) ↦
        (fracBarrier α (x + r) + fracBarrier α (x - r) - 2 * fracBarrier α x) /
          ‖r‖ ^ ((n + 1 : ℝ) + 2 * s)) := by
  obtain ⟨g, hg_int, hdom⟩ :=
    exists_uniform_dom_fracBarrier_symmDiff (n := n) hs0 hs1 hα0 hα2s ‖x‖ (norm_nonneg x)
  exact hg_int.mono' (aestronglyMeasurable_fracBarrier_symmDiff n s α x) (hdom x le_rfl)

/-- Principal-value convergence of the fractional Laplacian on `fracBarrier α` to the symmetric
integral `fracBarrierOp n s α x`. -/
theorem hasPVNonlocalOp_fracBarrier {n : ℕ} {s α : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hα0 : 0 < α) (hα2s : α < 2 * s)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    HasPVNonlocalOp
      (fun r : EuclideanSpace ℝ (Fin (n + 1)) ↦
        MeasureTheory.fractionalKernelConst (n + 1) (2 * s) *
          ‖r‖ ^ (-((n + 1 : ℝ) + 2 * s)))
      (fracBarrier α) x (fracBarrierOp n s α x) := by
  set C := MeasureTheory.fractionalKernelConst (n + 1) (2 * s)
  let K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
    fun r ↦ C * ‖r‖ ^ (-((n + 1 : ℝ) + 2 * s))
  let h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun r ↦
    (fracBarrier α (x + r) + fracBarrier α (x - r) - 2 * fracBarrier α x) /
      ‖r‖ ^ ((n + 1 : ℝ) + 2 * s)
  have htrunc_eq : ∀ δ > 0,
      truncatedNonlocalOp K (fracBarrier α) x δ =
        (C / 2) * ∫ r in (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) δ)ᶜ, h r := by
    intro δ hδ
    have hint_pos : IntegrableOn (fun r ↦ K r * (fracBarrier α (x + r) - fracBarrier α x))
        (closedBall 0 δ)ᶜ :=
      integrableOn_fracBarrier_compl_closedBall hs0 hα0 hα2s hδ x
    have hneg_pre : (fun r : EuclideanSpace ℝ (Fin (n + 1)) ↦ -r) ⁻¹' (closedBall 0 δ)ᶜ =
        (closedBall 0 δ)ᶜ := by
      ext r
      simp [mem_closedBall, dist_zero_right]
    have hmp : MeasurePreserving (fun r : EuclideanSpace ℝ (Fin (n + 1)) ↦ -r)
        (volume.restrict (closedBall 0 δ)ᶜ) (volume.restrict (closedBall 0 δ)ᶜ) := by
      have hbase := Measure.measurePreserving_neg (volume : Measure (EuclideanSpace ℝ (Fin (n +
        1))))
      have hres := hbase.restrict_preimage
        (s := (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) δ)ᶜ) measurableSet_closedBall.compl
      rwa [hneg_pre] at hres
    have hint_neg : IntegrableOn (fun r ↦ K r * (fracBarrier α (x - r) - fracBarrier α x))
        (closedBall 0 δ)ᶜ := by
      have hmap : Integrable (fun r ↦ K r * (fracBarrier α (x + r) - fracBarrier α x))
          (Measure.map (fun r : EuclideanSpace ℝ (Fin (n + 1)) ↦ -r)
            (volume.restrict (closedBall 0 δ)ᶜ)) := by
        rwa [hmp.map_eq]
      have hcomp := hmap.comp_measurable measurable_neg
      refine hcomp.congr (Filter.Eventually.of_forall fun r ↦ ?_)
      simp only [Function.comp_apply, K, norm_neg, sub_eq_add_neg]
    have heq_neg :
        ∫ r in (closedBall 0 δ)ᶜ, K r * (fracBarrier α (x + r) - fracBarrier α x) =
          ∫ r in (closedBall 0 δ)ᶜ, K r * (fracBarrier α (x - r) - fracBarrier α x) := by
      have hme := (MeasurableEquiv.neg (EuclideanSpace ℝ (Fin (n + 1)))).measurableEmbedding
      rw [← hmp.integral_comp hme]
      refine integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
      simp only [K, norm_neg, sub_eq_add_neg]
    have hsum :
        2 * truncatedNonlocalOp K (fracBarrier α) x δ =
          C * ∫ r in (closedBall 0 δ)ᶜ, h r := by
      rw [truncatedNonlocalOp_def]
      calc 2 * ∫ r in (closedBall 0 δ)ᶜ, K r * (fracBarrier α (x + r) - fracBarrier α x)
          = (∫ r in (closedBall 0 δ)ᶜ, K r * (fracBarrier α (x + r) - fracBarrier α x)) +
              (∫ r in (closedBall 0 δ)ᶜ, K r * (fracBarrier α (x - r) - fracBarrier α x)) := by
            rw [← heq_neg]; ring
        _ = ∫ r in (closedBall 0 δ)ᶜ,
              (K r * (fracBarrier α (x + r) - fracBarrier α x) +
                K r * (fracBarrier α (x - r) - fracBarrier α x)) :=
            (integral_add hint_pos hint_neg).symm
        _ = ∫ r in (closedBall 0 δ)ᶜ, C * h r := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
            simp only [K, h, Real.rpow_neg (norm_nonneg r), div_eq_mul_inv]
            ring
        _ = C * ∫ r in (closedBall 0 δ)ᶜ, h r := integral_const_mul C _
    linarith
  have hint_h : Integrable h volume := integrable_fracBarrier_symmDiff hs0 hs1 hα0 hα2s x
  have htend_int : Tendsto
      (fun δ : ℝ ↦ ∫ r in (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) δ)ᶜ, h r)
      (𝓝[>] 0) (𝓝 (∫ r, h r)) := by
    have heq_ind : ∀ δ : ℝ,
        ∫ r in (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) δ)ᶜ, h r =
          ∫ r, ((closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) δ)ᶜ).indicator h r :=
      fun δ ↦ (integral_indicator measurableSet_closedBall.compl).symm
    simp_rw [heq_ind]
    refine tendsto_integral_filter_of_dominated_convergence (fun r ↦ ‖h r‖) ?_ ?_ hint_h.norm ?_
    · exact Filter.Eventually.of_forall fun δ ↦
        hint_h.aestronglyMeasurable.indicator measurableSet_closedBall.compl
    · exact Filter.Eventually.of_forall fun δ ↦ Filter.Eventually.of_forall fun r ↦
        norm_indicator_le_norm_self h r
    · have hne0 : ∀ᵐ r : EuclideanSpace ℝ (Fin (n + 1)), r ≠ 0 := by
        rw [ae_iff]
        simp
      filter_upwards [hne0] with r hr0
      have hrpos : 0 < ‖r‖ := norm_pos_iff.mpr hr0
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hrpos] with δ hδ
      have hmem : r ∈ (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) δ)ᶜ := by
        simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le]
        exact hδ.2
      exact (indicator_of_mem hmem h).symm
  rw [hasPVNonlocalOp_iff, fracBarrierOp_def]
  have hscaled := htend_int.const_mul (C / 2)
  refine hscaled.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact (htrunc_eq δ hδ).symm

/-- Value of the principal-value nonlocal operator on `fracBarrier α`. -/
theorem pvNonlocalOp_fracBarrier_eq {n : ℕ} {s α : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hα0 : 0 < α) (hα2s : α < 2 * s)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    pvNonlocalOp
      (fun r : EuclideanSpace ℝ (Fin (n + 1)) ↦
        MeasureTheory.fractionalKernelConst (n + 1) (2 * s) *
          ‖r‖ ^ (-((n + 1 : ℝ) + 2 * s)))
      (fracBarrier α) x = fracBarrierOp n s α x :=
  (hasPVNonlocalOp_fracBarrier hs0 hs1 hα0 hα2s x).pvNonlocalOp_eq

end FractionalBarrierOperator

section PropositionA1

/-- `fracBarrierOp n s α` is continuous on $\mathbb{R}^{n+1}$. -/
theorem continuous_fracBarrierOp {n : ℕ} {s α : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hα0 : 0 < α) (hα2s : α < 2 * s) :
    Continuous (fracBarrierOp n s α) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  unfold fracBarrierOp
  refine continuousAt_const.mul ?_
  obtain ⟨g, hg_int, hdom⟩ := exists_uniform_dom_fracBarrier_symmDiff (n := n) hs0 hs1 hα0 hα2s
    (‖x₀‖ + 1) (by positivity)
  refine continuousAt_of_dominated (bound := g) ?_ ?_ hg_int ?_
  · exact Filter.Eventually.of_forall fun x ↦
      aestronglyMeasurable_fracBarrier_symmDiff n s α x
  · filter_upwards [Metric.ball_mem_nhds x₀ zero_lt_one] with x hx
    have hnorm : ‖x‖ ≤ ‖x₀‖ + 1 := by
      have h1 : ‖x - x₀‖ < 1 := by simpa [dist_eq_norm] using hx
      have h2 : ‖x‖ ≤ ‖x - x₀‖ + ‖x₀‖ := by simpa using norm_add_le (x - x₀) x₀
      linarith
    exact hdom x hnorm
  · exact Filter.Eventually.of_forall fun r ↦ by
      have hnum : Continuous (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
          fracBarrier α (x + r) + fracBarrier α (x - r) - 2 * fracBarrier α x) :=
        (((continuous_fracBarrier α).comp (continuous_id.add continuous_const)).add
          ((continuous_fracBarrier α).comp (continuous_id.sub continuous_const))).sub
            (continuous_const.mul (continuous_fracBarrier α))
      exact (hnum.div_const _).continuousAt

private lemma norm_integral_near_fracBarrier_le {n : ℕ} {s α : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hα0 : 0 < α) (hα2s : α < 2 * s)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx0 : x ≠ 0) :
    ‖∫ r : EuclideanSpace ℝ (Fin (n + 1)) in ball 0 (‖x‖ / 2),
        (fracBarrier α (x + r) + fracBarrier α (x - r) - 2 * fracBarrier α x) /
          ‖r‖ ^ ((n + 1 : ℝ) + 2 * s)‖ ≤
      ((α + |α * (α - 2)|) * ((n + 1 : ℝ) *
        (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).real (ball 0 1) / (2 - 2 * s)) *
          (2 : ℝ) ^ (2 * s - α)) * ‖x‖ ^ (α - 2 * s) := by
  set R : ℝ := ‖x‖
  set M_α : ℝ := α + |α * (α - 2)|
  have hR : 0 < R := norm_pos_iff.mpr hx0
  have hρ : 0 < R / 2 := half_pos hR
  have hint_h := integrable_fracBarrier_symmDiff (n := n) hs0 hs1 hα0 hα2s x
  have hint_nr : IntegrableOn (fun r : EuclideanSpace ℝ (Fin (n + 1)) ↦
      M_α * (R / 2) ^ (α - 2) * ‖r‖ ^ (2 - ((n + 1 : ℝ) + 2 * s))) (ball 0 (R / 2)) := by
    refine (TauCeti.integrableOn_norm_rpow_ball ?_).const_mul _
    rw [finrank_euclid]
    linarith
  have hle_int :
      ‖∫ r : EuclideanSpace ℝ (Fin (n + 1)) in ball 0 (R / 2),
          (fracBarrier α (x + r) + fracBarrier α (x - r) - 2 * fracBarrier α x) /
            ‖r‖ ^ ((n + 1 : ℝ) + 2 * s)‖ ≤
        ∫ r : EuclideanSpace ℝ (Fin (n + 1)) in ball 0 (R / 2),
          M_α * (R / 2) ^ (α - 2) * ‖r‖ ^ (2 - ((n + 1 : ℝ) + 2 * s)) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono_ae hint_h.integrableOn.norm hint_nr ?_
    have hne0 : ∀ᵐ r : EuclideanSpace ℝ (Fin (n + 1)), r ≠ 0 := by
      rw [ae_iff]
      simp
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hne0] with r hr hr0
    have hrpos : 0 < ‖r‖ := norm_pos_iff.mpr hr0
    have hden_pos : 0 < ‖r‖ ^ ((n + 1 : ℝ) + 2 * s) := Real.rpow_pos_of_pos hrpos _
    have hrle : ‖r‖ ≤ R / 2 := by
      simp only [mem_ball, dist_zero_right] at hr
      exact hr.le
    have hnum := abs_fracBarrier_symmDiff_le_of_norm_le hα0 (by linarith) hR hrle
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hden_pos]
    calc |fracBarrier α (x + r) + fracBarrier α (x - r) - 2 * fracBarrier α x| /
            ‖r‖ ^ ((n + 1 : ℝ) + 2 * s)
        ≤ (M_α * (R / 2) ^ (α - 2) * ‖r‖ ^ 2) / ‖r‖ ^ ((n + 1 : ℝ) + 2 * s) :=
          div_le_div_of_nonneg_right hnum hden_pos.le
      _ = M_α * (R / 2) ^ (α - 2) * (‖r‖ ^ (2 : ℝ) / ‖r‖ ^ ((n + 1 : ℝ) + 2 * s)) := by
          rw [Real.rpow_two]; ring
      _ = M_α * (R / 2) ^ (α - 2) * ‖r‖ ^ (2 - ((n + 1 : ℝ) + 2 * s)) := by
          rw [← Real.rpow_sub hrpos]
  have heval : ∫ r : EuclideanSpace ℝ (Fin (n + 1)) in ball 0 (R / 2),
      ‖r‖ ^ (2 - ((n + 1 : ℝ) + 2 * s)) =
      (n + 1 : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).real (ball 0 1) *
        ((R / 2) ^ (2 - 2 * s) / (2 - 2 * s)) := by
    rw [TauCeti.integral_norm_rpow_ball (by rw [finrank_euclid]; linarith) hρ.le, finrank_euclid]
    have hexp : (n + 1 : ℝ) + (2 - ((n + 1 : ℝ) + 2 * s)) = 2 - 2 * s := by ring
    rw [hexp]
  have hrpow_half : (R / 2) ^ (α - 2 * s) = (2 : ℝ) ^ (2 * s - α) * R ^ (α - 2 * s) := by
    rw [Real.div_rpow hR.le (by norm_num), div_eq_mul_inv,
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), show -(α - 2 * s) = 2 * s - α by ring,
      mul_comm]
  calc ‖∫ r : EuclideanSpace ℝ (Fin (n + 1)) in ball 0 (R / 2),
          (fracBarrier α (x + r) + fracBarrier α (x - r) - 2 * fracBarrier α x) /
            ‖r‖ ^ ((n + 1 : ℝ) + 2 * s)‖
      ≤ M_α * (R / 2) ^ (α - 2) *
          ∫ r : EuclideanSpace ℝ (Fin (n + 1)) in ball 0 (R / 2),
            ‖r‖ ^ (2 - ((n + 1 : ℝ) + 2 * s)) := by
        rwa [integral_const_mul] at hle_int
    _ = M_α * ((n + 1 : ℝ) *
          (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).real (ball 0 1) / (2 - 2 * s)) *
          ((R / 2) ^ (α - 2) * (R / 2) ^ (2 - 2 * s)) := by
        rw [heval]; ring
    _ = M_α * ((n + 1 : ℝ) *
          (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).real (ball 0 1) / (2 - 2 * s)) *
          (R / 2) ^ (α - 2 * s) := by
        rw [← Real.rpow_add hρ]
        ring_nf
    _ = (M_α * ((n + 1 : ℝ) *
          (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).real (ball 0 1) / (2 - 2 * s)) *
            (2 : ℝ) ^ (2 * s - α)) * R ^ (α - 2 * s) := by
        rw [hrpow_half]; ring

private lemma norm_integral_far_fracBarrier_le {n : ℕ} {s α : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hα0 : 0 < α) (hα2s : α < 2 * s)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx0 : x ≠ 0) :
    let K₁ : ℝ := 4 * (2 : ℝ) ^ (α / 2) * (1 + (2 : ℝ) ^ α)
    let L₁ : ℝ := (2 : ℝ) ^ (2 * s) *
      ∫ u : EuclideanSpace ℝ (Fin (n + 1)) in (closedBall 0 1)ᶜ,
        ‖u‖ ^ (-((n + 1 : ℝ) + 2 * s))
    let L₂ : ℝ := (2 : ℝ) ^ (2 * s - α) *
      ∫ u : EuclideanSpace ℝ (Fin (n + 1)) in (closedBall 0 1)ᶜ,
        ‖u‖ ^ (α - ((n + 1 : ℝ) + 2 * s))
    ‖∫ r : EuclideanSpace ℝ (Fin (n + 1)) in (ball 0 (‖x‖ / 2))ᶜ,
        (fracBarrier α (x + r) + fracBarrier α (x - r) - 2 * fracBarrier α x) /
          ‖r‖ ^ ((n + 1 : ℝ) + 2 * s)‖ ≤
      (K₁ * L₁ + K₁ * L₂) * ‖x‖ ^ (α - 2 * s) + (K₁ * L₁) * ‖x‖ ^ (-2 * s) := by
  intro K₁ L₁ L₂
  set R : ℝ := ‖x‖
  have hR : 0 < R := norm_pos_iff.mpr hx0
  have hρ : 0 < R / 2 := half_pos hR
  have hint_h := integrable_fracBarrier_symmDiff (n := n) hs0 hs1 hα0 hα2s x
  have hint1 : IntegrableOn (fun r : EuclideanSpace ℝ (Fin (n + 1)) ↦
      ‖r‖ ^ (-((n + 1 : ℝ) + 2 * s))) (closedBall 0 (R / 2))ᶜ := by
    rw [TauCeti.integrableOn_norm_rpow_compl_closedBall_iff hρ, finrank_euclid]
    linarith
  have hint2 : IntegrableOn (fun r : EuclideanSpace ℝ (Fin (n + 1)) ↦
      ‖r‖ ^ (α - ((n + 1 : ℝ) + 2 * s))) (closedBall 0 (R / 2))ᶜ := by
    rw [TauCeti.integrableOn_norm_rpow_compl_closedBall_iff hρ, finrank_euclid]
    linarith
  have hdom_far : IntegrableOn (fun r : EuclideanSpace ℝ (Fin (n + 1)) ↦
      K₁ * (1 + R ^ α) * ‖r‖ ^ (-((n + 1 : ℝ) + 2 * s)) +
        K₁ * ‖r‖ ^ (α - ((n + 1 : ℝ) + 2 * s))) (closedBall 0 (R / 2))ᶜ :=
    (hint1.const_mul _).add (hint2.const_mul _)
  have hle_int :
      ‖∫ r : EuclideanSpace ℝ (Fin (n + 1)) in (closedBall 0 (R / 2))ᶜ,
          (fracBarrier α (x + r) + fracBarrier α (x - r) - 2 * fracBarrier α x) /
            ‖r‖ ^ ((n + 1 : ℝ) + 2 * s)‖ ≤
        ∫ r : EuclideanSpace ℝ (Fin (n + 1)) in (closedBall 0 (R / 2))ᶜ,
          (K₁ * (1 + R ^ α) * ‖r‖ ^ (-((n + 1 : ℝ) + 2 * s)) +
            K₁ * ‖r‖ ^ (α - ((n + 1 : ℝ) + 2 * s))) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono_ae hint_h.integrableOn.norm hdom_far ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with r hr
    have hrpos : 0 < ‖r‖ := by
      simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hr
      linarith
    have hden_pos : 0 < ‖r‖ ^ ((n + 1 : ℝ) + 2 * s) := Real.rpow_pos_of_pos hrpos _
    have h2pos : 0 ≤ (2 : ℝ) ^ (α / 2) := Real.rpow_nonneg (by norm_num) _
    have h2α : 0 ≤ (2 : ℝ) ^ α := Real.rpow_nonneg (by norm_num) _
    have hpm : ∀ y : EuclideanSpace ℝ (Fin (n + 1)), ‖y‖ ≤ R + ‖r‖ →
        fracBarrier α y ≤ 2 ^ (α / 2) * (1 + 2 ^ α) * (1 + R ^ α + ‖r‖ ^ α) := by
      intro y hy
      have h1 := fracBarrier_growth_le hα0.le y
      have h2 : ‖y‖ ^ α ≤ 2 ^ α * (R ^ α + ‖r‖ ^ α) :=
        (Real.rpow_le_rpow (norm_nonneg y) hy hα0.le).trans
          (rpow_add_le_two_rpow_mul hα0 hR.le hrpos.le)
      have h3 : 1 + ‖y‖ ^ α ≤ (1 + 2 ^ α) * (1 + R ^ α + ‖r‖ ^ α) := by
        nlinarith [Real.rpow_nonneg hR.le α, Real.rpow_nonneg hrpos.le α]
      calc fracBarrier α y
          ≤ 2 ^ (α / 2) * (1 + ‖y‖ ^ α) := h1
        _ ≤ 2 ^ (α / 2) * ((1 + 2 ^ α) * (1 + R ^ α + ‖r‖ ^ α)) :=
            mul_le_mul_of_nonneg_left h3 h2pos
        _ = 2 ^ (α / 2) * (1 + 2 ^ α) * (1 + R ^ α + ‖r‖ ^ α) := by ring
    have hx_le : fracBarrier α x ≤ 2 ^ (α / 2) * (1 + 2 ^ α) * (1 + R ^ α + ‖r‖ ^ α) :=
      hpm x (by linarith [norm_nonneg r])
    have hnum : |fracBarrier α (x + r) + fracBarrier α (x - r) - 2 * fracBarrier α x| ≤
        K₁ * (1 + R ^ α + ‖r‖ ^ α) := by
      have htri : |fracBarrier α (x + r) + fracBarrier α (x - r) - 2 * fracBarrier α x| ≤
          fracBarrier α (x + r) + fracBarrier α (x - r) + 2 * fracBarrier α x := by
        have ha := (fracBarrier_pos α (x + r)).le
        have hb := (fracBarrier_pos α (x - r)).le
        have hc := (fracBarrier_pos α x).le
        rw [abs_le]
        constructor <;> linarith
      have h1 := hpm (x + r) (norm_add_le x r)
      have h2 := hpm (x - r) (norm_sub_le x r)
      dsimp only [K₁]
      linarith
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hden_pos]
    have hr1 : 1 / ‖r‖ ^ ((n + 1 : ℝ) + 2 * s) = ‖r‖ ^ (-((n + 1 : ℝ) + 2 * s)) := by
      rw [one_div, ← Real.rpow_neg hrpos.le]
    have hr2 : ‖r‖ ^ α / ‖r‖ ^ ((n + 1 : ℝ) + 2 * s) = ‖r‖ ^ (α - ((n + 1 : ℝ) + 2 * s)) := by
      rw [← Real.rpow_sub hrpos]
    calc |fracBarrier α (x + r) + fracBarrier α (x - r) - 2 * fracBarrier α x| /
            ‖r‖ ^ ((n + 1 : ℝ) + 2 * s)
        ≤ (K₁ * (1 + R ^ α + ‖r‖ ^ α)) / ‖r‖ ^ ((n + 1 : ℝ) + 2 * s) :=
          div_le_div_of_nonneg_right hnum hden_pos.le
      _ = K₁ * (1 + R ^ α) * (1 / ‖r‖ ^ ((n + 1 : ℝ) + 2 * s)) +
            K₁ * (‖r‖ ^ α / ‖r‖ ^ ((n + 1 : ℝ) + 2 * s)) := by ring
      _ = K₁ * (1 + R ^ α) * ‖r‖ ^ (-((n + 1 : ℝ) + 2 * s)) +
            K₁ * ‖r‖ ^ (α - ((n + 1 : ℝ) + 2 * s)) := by rw [hr1, hr2]
  have hsc1 : ∫ r : EuclideanSpace ℝ (Fin (n + 1)) in (closedBall 0 (R / 2))ᶜ,
      ‖r‖ ^ (-((n + 1 : ℝ) + 2 * s)) = L₁ * R ^ (-2 * s) := by
    rw [integral_norm_rpow_compl_closedBall_scale n _ hρ,
      show (n + 1 : ℝ) + -((n + 1 : ℝ) + 2 * s) = -2 * s by ring,
      Real.div_rpow hR.le (by norm_num), div_eq_mul_inv,
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), show -(-2 * s) = 2 * s by ring]
    dsimp only [L₁]
    ring
  have hsc2 : ∫ r : EuclideanSpace ℝ (Fin (n + 1)) in (closedBall 0 (R / 2))ᶜ,
      ‖r‖ ^ (α - ((n + 1 : ℝ) + 2 * s)) = L₂ * R ^ (α - 2 * s) := by
    rw [integral_norm_rpow_compl_closedBall_scale n _ hρ,
      show (n + 1 : ℝ) + (α - ((n + 1 : ℝ) + 2 * s)) = α - 2 * s by ring,
      Real.div_rpow hR.le (by norm_num), div_eq_mul_inv,
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), show -(α - 2 * s) = 2 * s - α by ring]
    dsimp only [L₂]
    ring
  have hrpow_combine : R ^ α * R ^ (-2 * s) = R ^ (α - 2 * s) := by
    rw [← Real.rpow_add hR]
    ring_nf
  rw [restrict_compl_ball_eq_compl_closedBall]
  calc ‖∫ r : EuclideanSpace ℝ (Fin (n + 1)) in (closedBall 0 (R / 2))ᶜ,
          (fracBarrier α (x + r) + fracBarrier α (x - r) - 2 * fracBarrier α x) /
            ‖r‖ ^ ((n + 1 : ℝ) + 2 * s)‖
      ≤ ∫ r : EuclideanSpace ℝ (Fin (n + 1)) in (closedBall 0 (R / 2))ᶜ,
          (K₁ * (1 + R ^ α) * ‖r‖ ^ (-((n + 1 : ℝ) + 2 * s)) +
            K₁ * ‖r‖ ^ (α - ((n + 1 : ℝ) + 2 * s))) := hle_int
    _ = K₁ * (1 + R ^ α) * (L₁ * R ^ (-2 * s)) + K₁ * (L₂ * R ^ (α - 2 * s)) := by
        rw [integral_add (hint1.const_mul _) (hint2.const_mul _),
          integral_const_mul, integral_const_mul, hsc1, hsc2]
    _ = K₁ * L₁ * R ^ (-2 * s) + K₁ * L₁ * (R ^ α * R ^ (-2 * s)) +
          K₁ * L₂ * R ^ (α - 2 * s) := by ring
    _ = (K₁ * L₁ + K₁ * L₂) * R ^ (α - 2 * s) + (K₁ * L₁) * R ^ (-2 * s) := by
        rw [hrpow_combine]; ring

/-- `fracBarrierOp n s α` vanishes at infinity on $\mathbb{R}^{n+1}$. -/
theorem tendsto_fracBarrierOp_cocompact {n : ℕ} {s α : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hα0 : 0 < α) (hα2s : α < 2 * s) :
    Tendsto (fracBarrierOp n s α) (cocompact (EuclideanSpace ℝ (Fin (n + 1)))) (𝓝 0) := by
  set C : ℝ := MeasureTheory.fractionalKernelConst (n + 1) (2 * s)
  have hCpos : 0 < C := MeasureTheory.fractionalKernelConst_pos (n + 1) (by linarith) (by linarith)
  set c_N : ℝ := (α + |α * (α - 2)|) * ((n + 1 : ℝ) *
    (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).real (ball 0 1) / (2 - 2 * s)) *
      (2 : ℝ) ^ (2 * s - α)
  set K₁ : ℝ := 4 * (2 : ℝ) ^ (α / 2) * (1 + (2 : ℝ) ^ α)
  set L₁ : ℝ := (2 : ℝ) ^ (2 * s) *
    ∫ u : EuclideanSpace ℝ (Fin (n + 1)) in (closedBall 0 1)ᶜ,
      ‖u‖ ^ (-((n + 1 : ℝ) + 2 * s))
  set L₂ : ℝ := (2 : ℝ) ^ (2 * s - α) *
    ∫ u : EuclideanSpace ℝ (Fin (n + 1)) in (closedBall 0 1)ᶜ,
      ‖u‖ ^ (α - ((n + 1 : ℝ) + 2 * s))
  set A₁ : ℝ := (C / 2) * (c_N + K₁ * L₁ + K₁ * L₂)
  set A₂ : ℝ := (C / 2) * (K₁ * L₁)
  have hbound : ∀ x : EuclideanSpace ℝ (Fin (n + 1)), x ≠ 0 →
      ‖fracBarrierOp n s α x‖ ≤ A₁ * ‖x‖ ^ (α - 2 * s) + A₂ * ‖x‖ ^ (-2 * s) := by
    intro x hx0
    have hint_h := integrable_fracBarrier_symmDiff (n := n) hs0 hs1 hα0 hα2s x
    have hsplit := (integral_add_compl (s := ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (‖x‖ / 2))
      measurableSet_ball hint_h).symm
    have hnear := norm_integral_near_fracBarrier_le (n := n) hs0 hs1 hα0 hα2s hx0
    have hfar := norm_integral_far_fracBarrier_le (n := n) hs0 hs1 hα0 hα2s hx0
    rw [fracBarrierOp_def, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ C / 2)]
    have htri :
        ‖∫ r : EuclideanSpace ℝ (Fin (n + 1)),
            (fracBarrier α (x + r) + fracBarrier α (x - r) - 2 * fracBarrier α x) /
              ‖r‖ ^ ((n + 1 : ℝ) + 2 * s)‖ ≤
          (c_N + K₁ * L₁ + K₁ * L₂) * ‖x‖ ^ (α - 2 * s) + (K₁ * L₁) * ‖x‖ ^ (-2 * s) := by
      rw [hsplit]
      have := norm_add_le
        (∫ r : EuclideanSpace ℝ (Fin (n + 1)) in ball 0 (‖x‖ / 2),
          (fracBarrier α (x + r) + fracBarrier α (x - r) - 2 * fracBarrier α x) /
            ‖r‖ ^ ((n + 1 : ℝ) + 2 * s))
        (∫ r : EuclideanSpace ℝ (Fin (n + 1)) in (ball 0 (‖x‖ / 2))ᶜ,
          (fracBarrier α (x + r) + fracBarrier α (x - r) - 2 * fracBarrier α x) /
            ‖r‖ ^ ((n + 1 : ℝ) + 2 * s))
      linarith
    calc (C / 2) * ‖∫ r : EuclideanSpace ℝ (Fin (n + 1)),
            (fracBarrier α (x + r) + fracBarrier α (x - r) - 2 * fracBarrier α x) /
              ‖r‖ ^ ((n + 1 : ℝ) + 2 * s)‖
        ≤ (C / 2) * ((c_N + K₁ * L₁ + K₁ * L₂) * ‖x‖ ^ (α - 2 * s) +
            (K₁ * L₁) * ‖x‖ ^ (-2 * s)) := mul_le_mul_of_nonneg_left htri (by positivity)
      _ = A₁ * ‖x‖ ^ (α - 2 * s) + A₂ * ‖x‖ ^ (-2 * s) := by dsimp only [A₁, A₂]; ring
  have hnorm : Tendsto (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ ‖x‖) (cocompact _) atTop :=
    tendsto_norm_cocompact_atTop_aux
  have ht1 : Tendsto (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ A₁ * ‖x‖ ^ (α - 2 * s))
      (cocompact _) (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop (by linarith : 0 < 2 * s - α)).comp hnorm).const_mul A₁
    simpa [show -(2 * s - α) = α - 2 * s by ring] using h
  have ht2 : Tendsto (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ A₂ * ‖x‖ ^ (-2 * s))
      (cocompact _) (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by linarith : 0 < 2 * s)).comp hnorm).const_mul A₂
  have hsum : Tendsto (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
      A₁ * ‖x‖ ^ (α - 2 * s) + A₂ * ‖x‖ ^ (-2 * s)) (cocompact _) (𝓝 0) := by
    simpa using ht1.add ht2
  refine squeeze_zero_norm' ?_ hsum
  filter_upwards [hnorm.eventually_gt_atTop 0] with x hx
  exact hbound x (norm_pos_iff.mp hx)

/-- `fracBarrierOp n s α` is globally bounded on $\mathbb{R}^{n+1}$. -/
theorem exists_bound_fracBarrierOp {n : ℕ} {s α : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hα0 : 0 < α) (hα2s : α < 2 * s) :
    ∃ M : ℝ, ∀ x : EuclideanSpace ℝ (Fin (n + 1)), |fracBarrierOp n s α x| ≤ M := by
  have htend := tendsto_fracBarrierOp_cocompact (n := n) hs0 hs1 hα0 hα2s
  have hev : ∀ᶠ x : EuclideanSpace ℝ (Fin (n + 1)) in cocompact _,
      |fracBarrierOp n s α x| < 1 := by
    have hball : Metric.ball (0 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 zero_lt_one
    filter_upwards [htend hball] with x hx
    simpa [Real.dist_eq] using hx
  obtain ⟨K, hK_comp, hK_out⟩ := Filter.mem_cocompact.mp hev
  obtain ⟨M₀, hM₀⟩ := hK_comp.exists_bound_of_continuousOn
    (continuous_fracBarrierOp hs0 hs1 hα0 hα2s).continuousOn
  refine ⟨max M₀ 1, fun x ↦ ?_⟩
  by_cases hx : x ∈ K
  · have hle : |fracBarrierOp n s α x| ≤ M₀ := by
      simpa [Real.norm_eq_abs] using hM₀ x hx
    exact hle.trans (le_max_left M₀ 1)
  · exact (hK_out hx).le.trans (le_max_right M₀ 1)

theorem bddAbove_range_fracBarrierOp {n : ℕ} {s α : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hα0 : 0 < α) (hα2s : α < 2 * s) :
    BddAbove (Set.range (fracBarrierOp n s α)) := by
  obtain ⟨M, hM⟩ := exists_bound_fracBarrierOp (n := n) hs0 hs1 hα0 hα2s
  refine ⟨M, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact (le_abs_self _).trans (hM x)

/-- Positivity at the origin: `fracBarrierOp n s α 0 > 0`. -/
theorem fracBarrierOp_zero_pos {n : ℕ} {s α : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hα0 : 0 < α) (hα2s : α < 2 * s) :
    0 < fracBarrierOp n s α 0 := by
  rw [fracBarrierOp_def]
  have hCpos : 0 < MeasureTheory.fractionalKernelConst (n + 1) (2 * s) / 2 :=
    half_pos (MeasureTheory.fractionalKernelConst_pos (n + 1) (by linarith) (by linarith))
  refine mul_pos hCpos ?_
  let f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun r ↦
    (fracBarrier α ((0 : EuclideanSpace ℝ (Fin (n + 1))) + r) +
      fracBarrier α ((0 : EuclideanSpace ℝ (Fin (n + 1))) - r) -
        2 * fracBarrier α (0 : EuclideanSpace ℝ (Fin (n + 1)))) /
      ‖r‖ ^ ((n + 1 : ℝ) + 2 * s)
  have hf_eq : ∀ r : EuclideanSpace ℝ (Fin (n + 1)),
      f r = 2 * (fracBarrier α r - 1) / ‖r‖ ^ ((n + 1 : ℝ) + 2 * s) := by
    intro r
    dsimp only [f]
    rw [zero_add, zero_sub, fracBarrier_neg, fracBarrier_zero]
    ring
  have hf_nn : 0 ≤ f := by
    intro r
    rw [hf_eq r]
    refine div_nonneg ?_ (Real.rpow_nonneg (norm_nonneg r) _)
    linarith [fracBarrier_ge_one hα0.le r]
  have hf_int : Integrable f volume := integrable_fracBarrier_symmDiff hs0 hs1 hα0 hα2s 0
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg hf_nn hf_int]
  have hsub : (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) \ {0} ⊆ Function.support f := by
    intro r hr
    rw [Function.mem_support, hf_eq r]
    have hr0 : r ≠ 0 := hr.2
    have hnum : 0 < 2 * (fracBarrier α r - 1) := by linarith [fracBarrier_gt_one hα0 hr0]
    have hden : 0 < ‖r‖ ^ ((n + 1 : ℝ) + 2 * s) :=
      Real.rpow_pos_of_pos (norm_pos_iff.mpr hr0) _
    exact (div_pos hnum hden).ne'
  have hmeas_ball : (0 : ℝ≥0∞) < volume (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    Metric.measure_ball_pos volume 0 zero_lt_one
  have hmeas_diff : volume ((ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) \ {0}) =
      volume (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    measure_sdiff_null (measure_singleton (0 : EuclideanSpace ℝ (Fin (n + 1))))
  exact hmeas_ball.trans_le (hmeas_diff.symm.trans_le (measure_mono hsub))

/-- Global regularity and positivity: for `0 < s < 1` and
`0 < α < 2s`, `fracBarrierOp n s α` is continuous on $\mathbb{R}^{n+1}$, vanishes at infinity,
is globally bounded, and its supremum `K_Ψ = sup_x L Ψ(x)` is strictly positive (hence
nonnegative). -/
theorem prop_frac_lap_reg_fn {n : ℕ} {s α : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hα0 : 0 < α) (hα2s : α < 2 * s) :
    Continuous (fracBarrierOp n s α) ∧
      Tendsto (fracBarrierOp n s α) (cocompact (EuclideanSpace ℝ (Fin (n + 1)))) (𝓝 0) ∧
      (∃ M : ℝ, ∀ x : EuclideanSpace ℝ (Fin (n + 1)), |fracBarrierOp n s α x| ≤ M) ∧
      0 < sSup (Set.range (fracBarrierOp n s α)) ∧
      ∀ x : EuclideanSpace ℝ (Fin (n + 1)),
        fracBarrierOp n s α x ≤ sSup (Set.range (fracBarrierOp n s α)) := by
  have hcont := continuous_fracBarrierOp (n := n) hs0 hs1 hα0 hα2s
  have htend := tendsto_fracBarrierOp_cocompact (n := n) hs0 hs1 hα0 hα2s
  have hbd := exists_bound_fracBarrierOp (n := n) hs0 hs1 hα0 hα2s
  have hbdd := bddAbove_range_fracBarrierOp (n := n) hs0 hs1 hα0 hα2s
  have h0pos := fracBarrierOp_zero_pos (n := n) hs0 hs1 hα0 hα2s
  refine ⟨hcont, htend, hbd, ?_, ?_⟩
  · exact h0pos.trans_le (le_csSup hbdd ⟨0, rfl⟩)
  · intro x
    exact le_csSup hbdd ⟨x, rfl⟩

end PropositionA1

end Papers.arxiv_2507_19023
