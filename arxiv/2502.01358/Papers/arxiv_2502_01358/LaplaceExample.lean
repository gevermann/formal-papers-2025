/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Habring, Alexander Falk, Thomas
   Pock, "Diffusion at Absolute Zero: Langevin Sampling Using Successive Moreau Envelopes
   [conference paper]", arXiv:2502.01358, https://arxiv.org/abs/2502.01358. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_01358.Defs

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Closed-Form Huber Moreau Envelope and Joint Non-Vacuity Verification

This module formalizes the closed-form Moreau envelope formula for the 1D Laplace potential
(Section IV-A1 of Habring, Falk, and Pock, `arXiv:2502.01358`) and verifies that the standing
hypotheses of `DazAssumptions` are jointly satisfied by standard quadratic
potentials on $\mathbb{R}^d$.

## Main declarations

* `Papers.arxiv_2502_01358.laplace_moreauPotential_eq_huber` and
  `Papers.arxiv_2502_01358.laplace_moreauPotential_unit`: closed-form Huber formula for
  $G(x) = \lambda |x|$ on $\mathbb{R}$ (Section IV-A1, line 448).
* `Papers.arxiv_2502_01358.quadratic_satisfies_dazAssumptions`: joint non-vacuity verification
  showing that $F(x) = \frac{1}{2}\|x\|^2$, $G(x) = \frac{1}{2}\|x\|^2$ on $\mathbb{R}^d$
  satisfies all standing hypotheses of `DazAssumptions`.

## Source correspondence

Read against `main.tex` (`arXiv:2502.01358`):

* Section IV-A1 Laplace distribution (line 448):
  `laplace_moreauPotential_eq_huber`, `laplace_moreauPotential_unit`.
* Assumption 1 joint satisfiability check: `quadratic_satisfies_dazAssumptions`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace Gradient

namespace Papers.arxiv_2502_01358

section ExamplesAndNonVacuity

variable {d : ℕ}

private lemma integrable_exp_neg_mul_norm_sq_euc {b : ℝ} (hb : 0 < b) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-b * ‖y‖ ^ 2)) volume := by
  have hmeas : AEStronglyMeasurable
      (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-b * ‖y‖ ^ 2)) volume :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2))).aestronglyMeasurable
  have hdom : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      Real.exp b * Real.exp (-(b * ‖y‖))) volume :=
    (TauCeti.integrable_exp_neg_mul_norm volume hb).const_mul _
  refine hdom.mono' hmeas (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hsq : ‖y‖ ≤ ‖y‖ ^ 2 + 1 := by nlinarith [sq_nonneg (‖y‖ - 1 / 2)]
  nlinarith

/-- **Section IV-A1 (Laplace distribution, line 448)**: For the 1D Laplace potential
$G(x) = \lambda |x|$ ($\lambda > 0$), the Moreau envelope equals the Huber functional
$M_G^t(x) = \lambda |x| - \frac{t \lambda^2}{2}$ for $|x| > t \lambda$ and
$M_G^t(x) = \frac{x^2}{2 t}$ for $|x| \le t \lambda$. -/
theorem laplace_moreauPotential_eq_huber {lam t : ℝ} (hlam : 0 < lam) (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin 1)) :
    moreauPotential (fun y : EuclideanSpace ℝ (Fin 1) ↦ lam * |y 0|) t x =
      if t * lam < |x 0| then lam * |x 0| - t * lam ^ 2 / 2 else (x 0) ^ 2 / (2 * t) := by
  let ofReal1 : ℝ → EuclideanSpace ℝ (Fin 1) := fun r ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ r)
  have hnorm1 : ∀ u v : EuclideanSpace ℝ (Fin 1), ‖u - v‖ = ‖u 0 - v 0‖ := by
    intro u v
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp [Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
  have hbdd1 : BddBelow (Set.range fun y : EuclideanSpace ℝ (Fin 1) ↦ lam * |y 0|) := by
    refine ⟨0, ?_⟩; rintro _ ⟨y, rfl⟩; positivity
  have hbddR : BddBelow (Set.range fun r : ℝ ↦ lam * |r|) := by
    refine ⟨0, ?_⟩; rintro _ ⟨r, rfl⟩; positivity
  rw [moreauPotential_eq_sInf hbdd1 ht x]
  have hrange : (Set.range fun y : EuclideanSpace ℝ (Fin 1) ↦
      lam * |y 0| + ‖x - y‖ ^ 2 / (2 * t)) =
      (Set.range fun r : ℝ ↦ lam * |r| + ‖x 0 - r‖ ^ 2 / (2 * t)) := by
    ext z
    simp only [mem_range]
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨y 0, ?_⟩
      rw [hnorm1 x y]
    · rintro ⟨r, rfl⟩
      refine ⟨ofReal1 r, ?_⟩
      have h0 : (ofReal1 r) 0 = r := rfl
      rw [hnorm1 x (ofReal1 r), h0]
  have hR := Optimization.moreauEnvelope_coe_eq_sInf hbddR (Real.toNNReal_pos.2 ht) (x 0)
  rw [Real.coe_toNNReal _ ht.le] at hR
  rw [hrange, ← hR]
  exact Optimization.moreauEnvelope_abs_smul hlam ht (x 0)

/-- Specialization of `laplace_moreauPotential_eq_huber` to $\lambda = 1$ (Section IV-A1). -/
theorem laplace_moreauPotential_unit {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin 1)) :
    moreauPotential (fun y : EuclideanSpace ℝ (Fin 1) ↦ |y 0|) t x =
      if t < |x 0| then |x 0| - t / 2 else (x 0) ^ 2 / (2 * t) := by
  simpa using laplace_moreauPotential_eq_huber zero_lt_one ht x

/-- **Joint Non-Vacuity Verification**: For any dimension $d \ge 1$ and
$t_{\max} > 0$, the quadratic potentials $F(x) = \frac{1}{2}\|x\|^2$, $G(x) = \frac{1}{2}\|x\|^2$
on $\mathbb{R}^d$ satisfy every requirement of `DazAssumptions`. -/
theorem quadratic_satisfies_dazAssumptions (d : ℕ) {t_max : ℝ} (ht_max : 0 < t_max) :
    DazAssumptions
      (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2 / 2)
      (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2 / 2) t_max := by
  let G : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
  have hG_cont : Continuous G := (continuous_norm.pow 2).div_const 2
  have hG_bdd : BddBelow (Set.range G) := by
    refine ⟨0, ?_⟩; rintro _ ⟨x, rfl⟩; dsimp [G]; positivity
  have hG_coer : Tendsto G (cocompact (EuclideanSpace ℝ (Fin d))) atTop := by
    have hnorm_coer : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖)
        (cocompact (EuclideanSpace ℝ (Fin d))) atTop := tendsto_norm_cocompact_atTop
    have hsq : Tendsto (fun r : ℝ ↦ r ^ 2 / 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).atTop_div_const zero_lt_two
    exact hsq.comp hnorm_coer
  have hgrad_G : ∀ x : EuclideanSpace ℝ (Fin d), HasGradientAt G x x := by
    intro x
    rw [hasGradientAt_iff_isLittleO_nhds_zero]
    have hrem : (fun h : EuclideanSpace ℝ (Fin d) ↦ G (x + h) - G x - ⟪x, h⟫) =
        fun h ↦ (1 / 2 : ℝ) * ‖h‖ ^ 2 := by
      ext h
      dsimp [G]
      rw [norm_add_sq_real]
      ring
    rw [hrem]
    have ho : (fun h : EuclideanSpace ℝ (Fin d) ↦ ‖h‖ ^ 2) =o[𝓝 (0 : EuclideanSpace ℝ (Fin d))]
        fun h ↦ h := by
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin d)) hc] with h hh
      rw [Metric.mem_ball, dist_zero_right] at hh
      rw [Real.norm_of_nonneg (sq_nonneg _), sq]
      exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)
    exact ho.const_mul_left (1 / 2)
  have hsub_G : ∀ x : EuclideanSpace ℝ (Fin d), Optimization.regularSubdifferential G x = {x} :=
    fun x ↦ Optimization.regularSubdifferential_eq_singleton_of_hasGradientAt (hgrad_G x)
  have hmoreau_G : ∀ t : ℝ, 0 ≤ t → ∀ x : EuclideanSpace ℝ (Fin d),
      moreauPotential G t x = ‖x‖ ^ 2 / (2 * (1 + t)) := by
    intro t ht x
    rw [moreauPotential_def]
    have h := TauCeti.moreauEnvelope_half_norm_sq (Real.toNNReal t) x
    rwa [Real.coe_toNNReal _ ht] at h
  have hprox_G : ∀ t : ℝ, 0 ≤ t → ∀ x : EuclideanSpace ℝ (Fin d),
      proxPoint G t x = (1 + t)⁻¹ • x := by
    intro t ht x
    rw [proxPoint_def]
    have h := TauCeti.proximalMap_half_norm_sq (Real.toNNReal t) x
    rwa [Real.coe_toNNReal _ ht] at h
  refine
    { bddBelow_F := hG_bdd
      bddBelow_G := hG_bdd
      integrable_target := by
        have h1 : (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-(G x + G x))) =
            fun x ↦ Real.exp (-1 * ‖x‖ ^ 2) := by
          ext x
          dsimp [G]
          ring_nf
        rw [h1]
        exact integrable_exp_neg_mul_norm_sq_euc zero_lt_one
      continuous_G := hG_cont
      coercive_G := hG_coer
      ht_max := ht_max
      prox_subsingleton := by
        intro t _ x
        rw [proxSet_def, TauCeti.moreauYosidaResolvent_half_norm_sq]
        exact Set.subsingleton_singleton
      prox_radial_contraction := by
        refine ⟨1, zero_lt_one, fun t ht x _ ↦ ?_⟩
        rw [hprox_G t ht x, norm_smul, Real.norm_of_nonneg (by positivity)]
        have hinv_le : (1 + t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
        nlinarith [norm_nonneg x]
      lintegral_subgradGrowth_lt_top := by
        have hephi_eq : ∀ x : EuclideanSpace ℝ (Fin d),
            eSubgradGrowth G ‖x‖ = ENNReal.ofReal ‖x‖ := by
          intro x
          refine le_antisymm ?_ ?_
          · rw [eSubgradGrowth_def]
            refine iSup₂_le fun p ⟨z, hz, hp⟩ ↦ ?_
            rw [hsub_G z, mem_singleton_iff] at hp
            subst hp
            exact ENNReal.ofReal_le_ofReal hz
          · rw [eSubgradGrowth_def]
            have hx_mem : x ∈ Optimization.regularSubdifferential G x := by
              rw [hsub_G x]; exact mem_singleton x
            exact le_iSup₂_of_le x ⟨x, le_rfl, hx_mem⟩ le_rfl
        let c : ℝ := 1 / 2 + 1 / (2 * (1 + t_max))
        have hc_pos : 0 < c := by dsimp [c]; positivity
        have hmeas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦
            ‖x‖ ^ 2 * Real.exp (-c * ‖x‖ ^ 2)) volume :=
          ((continuous_norm.pow 2).mul (Real.continuous_exp.comp
            (continuous_const.mul (continuous_norm.pow 2)))).aestronglyMeasurable
        have hdom_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
            ‖x‖ ^ 2 * Real.exp (-c * ‖x‖ ^ 2)) volume := by
          have hdom2 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
              (2 / c) * Real.exp (-(c / 2) * ‖x‖ ^ 2)) volume :=
            (integrable_exp_neg_mul_norm_sq_euc (by positivity)).const_mul _
          refine hdom2.mono' hmeas (Eventually.of_forall fun x ↦ ?_)
          rw [Real.norm_of_nonneg (by positivity)]
          have hexp_bound : (c / 2) * ‖x‖ ^ 2 ≤ Real.exp ((c / 2) * ‖x‖ ^ 2) := by
            have := Real.add_one_le_exp ((c / 2) * ‖x‖ ^ 2)
            linarith
          have hmul1 : ‖x‖ ^ 2 ≤ (2 / c) * Real.exp ((c / 2) * ‖x‖ ^ 2) := by
            have := mul_le_mul_of_nonneg_left hexp_bound (by positivity : 0 ≤ 2 / c)
            have halg : (2 / c) * ((c / 2) * ‖x‖ ^ 2) = ‖x‖ ^ 2 := by field_simp
            linarith
          have hexp_split : Real.exp (-c * ‖x‖ ^ 2) =
              (Real.exp ((c / 2) * ‖x‖ ^ 2))⁻¹ * Real.exp (-(c / 2) * ‖x‖ ^ 2) := by
            rw [← Real.exp_neg, ← Real.exp_add]
            congr 1; ring
          have h1 : ‖x‖ ^ 2 * Real.exp (-c * ‖x‖ ^ 2) =
              (‖x‖ ^ 2 * (Real.exp ((c / 2) * ‖x‖ ^ 2))⁻¹) * Real.exp (-(c / 2) * ‖x‖ ^ 2) := by
            rw [hexp_split]; ring
          have h2 : ‖x‖ ^ 2 * (Real.exp ((c / 2) * ‖x‖ ^ 2))⁻¹ ≤ 2 / c := by
            rw [← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
            exact hmul1
          rw [h1]
          exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
        have heq_fn : (fun x : EuclideanSpace ℝ (Fin d) ↦
            eSubgradGrowth G ‖x‖ ^ 2 *
              ENNReal.ofReal (Real.exp (-perturbedPotential G G t_max x))) =
            (fun x : EuclideanSpace ℝ (Fin d) ↦
              ‖‖x‖ ^ 2 * Real.exp (-c * ‖x‖ ^ 2)‖ₑ) := by
          ext x
          rw [hephi_eq x, perturbedPotential_def, hmoreau_G t_max ht_max.le x]
          have hnn : 0 ≤ ‖x‖ ^ 2 * Real.exp (-c * ‖x‖ ^ 2) := by positivity
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hnn, ENNReal.ofReal_mul (sq_nonneg _),
            ENNReal.ofReal_pow (norm_nonneg _)]
          dsimp [G, c]
          congr 3
          ring
        have hfin := hdom_int.hasFiniteIntegral
        rw [hasFiniteIntegral_iff_eNorm] at hfin
        have hlint_eq : (∫⁻ x : EuclideanSpace ℝ (Fin d),
            eSubgradGrowth G ‖x‖ ^ 2 *
              ENNReal.ofReal (Real.exp (-perturbedPotential G G t_max x))) =
            ∫⁻ x : EuclideanSpace ℝ (Fin d),
              ‖‖x‖ ^ 2 * Real.exp (-c * ‖x‖ ^ 2)‖ₑ :=
          lintegral_congr (fun x ↦ congrFun heq_fn x)
        rw [hlint_eq]
        exact hfin }

end ExamplesAndNonVacuity

end Papers.arxiv_2502_01358
