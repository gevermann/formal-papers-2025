module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Jaure, Christopher Maulen, "Existence
   and uniqueness of Remotely Almost Periodic solutions of differential equations and
   applications", arXiv:2509.11069, https://arxiv.org/abs/2509.11069. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_11069.AveragingField

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Bogolyubov–Mitropolsky Averaging Transformation for Remotely Almost Periodic Systems

This module formalizes in Lean under standard Lean axioms the Bogolyubov–Mitropolsky averaging
coordinate transformation from Section 3 of Diego Jaure and Christopher Maulén, *Existence and
uniqueness of Remotely Almost Periodic solutions of differential equations and applications*
(`arXiv:2509.11069v1`), re-exporting `Papers.arxiv_2509_11069.AveragingField`.

## Main declarations

- `Papers.arxiv_2509_11069.averaging_transformation`: mollified exponential-filter
  construction `U(t, x, ν)`, global bi-Lipschitz coordinate inverse `Y_inv`, reduced perturbation
  field `F_red` satisfying `AveragingSetup r ν₀ F_red (fun _ ↦ 0)` with `F_red · · 0 = 0`,
  `RAP` equivalence, and bidirectional differential-equation equivalence.

## Source correspondence

- Section 3, lines 888–936: bi-Lipschitz coordinate inverse
  `x = y + ν U(t, y, ν)`, reduced perturbation field `F_red`, `RAP` preservation, and
  bidirectional differential-equation equivalence for `dy/dt = ν f_0(y) + ν F_ν(t, y)`.

## Formalization Notes

- In Section 3, line 635 of `arXiv:2509.11069v1`, the standing assumption is written with right
  hand side `0` (`f_ν(t, x) → 0` and `(∂f_ν/∂x)(t, x) → 0` as `ν → 0`), whereas lines 651–653
  and 910–911 require convergence of `f_ν` and `∂f_ν/∂x` to the unperturbed family `f_0` and
  `∂f_0/∂x` as `ν → 0⁺`, together with uniform ergodic convergence to `f_avg`; `AveragingSetup`
  encodes this repaired formulation (see `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2509_11069

open scoped ContDiff NNReal Topology

/-! ### Top-level definitions for the averaging coordinate change and reduced field -/

section AveragingTransformHelpers

private noncomputable def avgPhi {n : ℕ}
    (U : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) (ν : ℝ) : EuclideanSpace ℝ (Fin n) :=
  if ν = 0 then y else y + ν • U t y ν

private noncomputable def avgMOp {n : ℕ}
    (U : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) (ν : ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ν • fderiv ℝ (fun z ↦ U t z ν) y

private noncomputable def avgROp {n : ℕ}
    (U : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) (ν : ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  invOneAdd (avgMOp U t y ν)

private noncomputable def avgFTilde {n : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (f_avg : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) (ν : ℝ) : EuclideanSpace ℝ (Fin n) :=
  f t (avgPhi U t y ν) ν - deriv (fun s ↦ U s y ν) t - f_avg y

private noncomputable def avgFRed {n : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (f_avg : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) (ν : ℝ) : EuclideanSpace ℝ (Fin n) :=
  if ν ≤ 0 then 0 else
    (avgROp U t y ν - 1) (f_avg y) + avgROp U t y ν (avgFTilde f f_avg U t y ν)

private noncomputable def avgDMOp {n : ℕ}
    (U : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) (ν : ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
  ν • fderiv ℝ (fderiv ℝ (fun z ↦ U t z ν)) y

private noncomputable def avgDROp {n : ℕ}
    (U : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) (ν : ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
  (-ContinuousLinearMap.mulLeftRight ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (avgROp U t y ν) (avgROp U t y ν)).comp (avgDMOp U t y ν)

private noncomputable def avgDFTilde {n : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (G U : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) (ν : ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  -fderiv ℝ (fun z ↦ G t z ν) y +
    ((fderiv ℝ (fun w ↦ f t w ν) (avgPhi U t y ν)).comp
      (1 + avgMOp U t y ν) - fderiv ℝ (fun w ↦ f t w ν) y)

private noncomputable def avgDFRed {n : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (f_avg : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (G U : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) (ν : ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ((avgROp U t y ν - 1).comp (fderiv ℝ f_avg y) + (avgDROp U t y ν).flip (f_avg y)) +
    ((avgROp U t y ν).comp (avgDFTilde f G U t y ν) +
      (avgDROp U t y ν).flip (avgFTilde f f_avg U t y ν))

/-! ### Staged analysis of the coordinate change, inverse, and reduced vector field -/

section StagedAnalysis

variable {n : ℕ} {r_dom ν_max r r₁ r₂ ν₀ : ℝ}
  {f : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
  {f_avg : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {U G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
  {ξ a : ℝ → ℝ} {C₁ C₂ : ℝ}

private lemma stage5_choose_nu0 (hSetup : AveragingSetup r_dom ν_max f f_avg)
    (hr₁_gt : r < r₁) (hr₂_gt : r₁ < r₂)
    (hξ_lim : Filter.Tendsto ξ (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hξ_div_a : Filter.Tendsto (fun ν ↦ ξ ν / a ν) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    ∃ ν₀ ∈ Set.Ioc 0 ν_max, ∀ ν ∈ Set.Ioc 0 ν₀,
      ξ ν ≤ min ((r₁ - r) / 2) ((r₂ - r₁) / 2) ∧
      C₁ * (ξ ν / a ν) ≤ 1 / 2 ∧
      ν ∈ Set.Icc 0 ν_max := by
  have h1 := hξ_lim.eventually
    (ge_mem_nhds (by positivity : 0 < min ((r₁ - r) / 2) ((r₂ - r₁) / 2)))
  have hC1_lim : Filter.Tendsto (fun ν ↦ C₁ * (ξ ν / a ν))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa only [mul_zero] using hξ_div_a.const_mul C₁
  have h2 := hC1_lim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  rcases Metric.mem_nhdsWithin_iff.mp (h1.and h2) with ⟨δ_ν, hδ_ν, hball_ν⟩
  let ν₀ : ℝ := min ν_max (δ_ν / 2)
  refine ⟨ν₀, ⟨lt_min hSetup.ν_pos (half_pos hδ_ν), min_le_left _ _⟩, fun ν ⟨hν0, hν_le⟩ ↦ ?_⟩
  rcases hball_ν ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hν0]
                     exact (hν_le.trans (min_le_right _ _)).trans_lt (half_lt_self hδ_ν), hν0⟩ with
    ⟨hξ_r, hM_r⟩
  exact ⟨hξ_r, hM_r, hν0.le, hν_le.trans (min_le_left _ _)⟩

private lemma stage6a_phi_bilip_and_maps (hr₁_gt : r < r₁) (hr₂_gt : r₁ < r₂)
    (hξ_lim : Filter.Tendsto ξ (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hU_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) × ℝ ↦ U p.1 p.2.1 p.2.2)
      (Set.univ ×ˢ Set.univ ×ˢ Set.Ioi 0))
    (hU_smooth : ∀ t, ∀ ν > 0, ContDiff ℝ ∞ (fun x ↦ U t x ν))
    (hνU_le : ∀ ν > 0, ∀ t x, ‖ν • U t x ν‖ ≤ ξ ν)
    (hνDU_le : ∀ ν > 0, ∀ t x, ‖avgMOp U t x ν‖ ≤ C₁ * (ξ ν / a ν))
    (hν₀_spec : ∀ ν ∈ Set.Ioc 0 ν₀,
      ξ ν ≤ min ((r₁ - r) / 2) ((r₂ - r₁) / 2) ∧
      C₁ * (ξ ν / a ν) ≤ 1 / 2 ∧
      ν ∈ Set.Icc 0 ν_max) :
    (∀ ν ∈ Set.Ioc 0 ν₀, ∀ t y, ‖avgMOp U t y ν‖ ≤ 1 / 2) ∧
    (∀ ν ∈ Set.Ioc 0 ν₀, ∀ t y₁ y₂,
      ‖ν • U t y₁ ν - ν • U t y₂ ν‖ ≤ (1 / 2) * ‖y₁ - y₂‖) ∧
    (∀ t, ∀ ν ∈ Set.Icc 0 ν₀, ∀ y₁ y₂,
      (1 / 2) * ‖y₁ - y₂‖ ≤ ‖avgPhi U t y₁ ν - avgPhi U t y₂ ν‖ ∧
      ‖avgPhi U t y₁ ν - avgPhi U t y₂ ν‖ ≤ (3 / 2) * ‖y₁ - y₂‖) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ ν ∈ Set.Icc 0 ν₀, ν < δ → ∀ t y,
      ‖avgPhi U t y ν - y‖ ≤ ε) ∧
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) × ℝ ↦ avgPhi U p.1 p.2.1 p.2.2)
      (Set.univ ×ˢ Set.univ ×ˢ Set.Icc 0 ν₀) ∧
    (∀ t, ∀ y ∈ Metric.closedBall 0 r, ∀ ν ∈ Set.Icc 0 ν₀,
      avgPhi U t y ν ∈ Metric.ball 0 r₁) ∧
    (∀ t, ∀ y ∈ Metric.closedBall 0 r₁, ∀ ν ∈ Set.Icc 0 ν₀,
      avgPhi U t y ν ∈ Metric.closedBall 0 r₂) := by
  have hM_half : ∀ ν ∈ Set.Ioc 0 ν₀, ∀ t y, ‖avgMOp U t y ν‖ ≤ 1 / 2 :=
    fun ν hν t y ↦ (hνDU_le ν hν.1 t y).trans (hν₀_spec ν hν).2.1
  have hνU_lip : ∀ ν ∈ Set.Ioc 0 ν₀, ∀ t y₁ y₂,
      ‖ν • U t y₁ ν - ν • U t y₂ ν‖ ≤ (1 / 2) * ‖y₁ - y₂‖ :=
    fun ν hν t y₁ y₂ ↦ convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun z ↦ ν • U t z ν) (f' := fun z ↦ avgMOp U t z ν)
      (fun z _ ↦ (((hU_smooth t ν hν.1).differentiable
        (by simp)).differentiableAt.hasFDerivAt.const_smul ν).hasFDerivWithinAt)
      (fun z _ ↦ hM_half ν hν t z) trivial trivial
  have hΦ_bilip : ∀ t, ∀ ν ∈ Set.Icc 0 ν₀, ∀ y₁ y₂,
      (1 / 2) * ‖y₁ - y₂‖ ≤ ‖avgPhi U t y₁ ν - avgPhi U t y₂ ν‖ ∧
      ‖avgPhi U t y₁ ν - avgPhi U t y₂ ν‖ ≤ (3 / 2) * ‖y₁ - y₂‖ :=
    fun t ν hν y₁ y₂ ↦ by
      by_cases h0 : ν = 0
      · simp [avgPhi, h0]; constructor <;> linarith [norm_nonneg (y₁ - y₂)]
      · have hlip := hνU_lip ν ⟨lt_of_le_of_ne hν.1 (Ne.symm h0), hν.2⟩ t y₁ y₂
        dsimp [avgPhi]; rw [ite_eq_right h0, ite_eq_right h0]
        constructor
        · have hrev := norm_sub_le
            (y₁ + ν • U t y₁ ν - (y₂ + ν • U t y₂ ν))
            (ν • U t y₁ ν - ν • U t y₂ ν)
          rw [show y₁ + ν • U t y₁ ν - (y₂ + ν • U t y₂ ν) -
            (ν • U t y₁ ν - ν • U t y₂ ν) = y₁ - y₂ by abel] at hrev
          linarith
        · rw [show y₁ + ν • U t y₁ ν - (y₂ + ν • U t y₂ ν) =
            (y₁ - y₂) + (ν • U t y₁ ν - ν • U t y₂ ν) by abel]
          exact (norm_add_le _ _).trans (by linarith)
  have hΦ_sub_id : ∀ ε > 0, ∃ δ > 0, ∀ ν ∈ Set.Icc 0 ν₀, ν < δ → ∀ t y,
      ‖avgPhi U t y ν - y‖ ≤ ε := by
    intro ε hε
    rcases Metric.mem_nhdsWithin_iff.mp (hξ_lim.eventually (ge_mem_nhds hε)) with ⟨δ, hδ, hb⟩
    refine ⟨δ, hδ, fun ν hν hν_lt t y ↦ ?_⟩
    by_cases h0 : ν = 0
    · simp [avgPhi, h0, hε.le]
    · have hν_pos : 0 < ν := lt_of_le_of_ne hν.1 (Ne.symm h0)
      dsimp [avgPhi]; rw [ite_eq_right h0, add_sub_cancel_left]
      exact (hνU_le ν hν_pos t y).trans (hb ⟨by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hν_pos]; exact hν_lt, hν_pos⟩)
  have hΦ_cont : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) × ℝ ↦ avgPhi U p.1 p.2.1 p.2.2)
      (Set.univ ×ˢ Set.univ ×ˢ Set.Icc 0 ν₀) := by
    rintro ⟨t₀, y₀, ν_p⟩ ⟨-, -, hν_p⟩
    by_cases h0 : ν_p = 0
    · subst h0; rw [Metric.continuousWithinAt_iff]; intro ε hε
      rcases hΦ_sub_id (ε / 2) (half_pos hε) with ⟨δ₁, hδ₁, hsub⟩
      refine ⟨min δ₁ (ε / 2), lt_min hδ₁ (half_pos hε), fun p hp hp_dist ↦ ?_⟩
      rw [Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff] at hp_dist
      have hpν : p.2.2 < δ₁ := by
        have := hp_dist.2.2; rw [Real.dist_eq, sub_zero, abs_of_nonneg hp.2.2.1] at this
        exact this.trans_le (min_le_left _ _)
      have hpy : ‖p.2.1 - y₀‖ < ε / 2 := by
        simpa [dist_eq_norm] using hp_dist.2.1.trans_le (min_le_right _ _)
      have hy₀_eq : avgPhi U t₀ y₀ 0 = y₀ := by simp [avgPhi]
      rw [dist_eq_norm, hy₀_eq, show avgPhi U p.1 p.2.1 p.2.2 - y₀ =
        (avgPhi U p.1 p.2.1 p.2.2 - p.2.1) + (p.2.1 - y₀) by abel]
      exact ((norm_add_le _ _).trans_lt
        (add_lt_add_of_le_of_lt (hsub p.2.2 hp.2.2 hpν p.1 p.2.1) hpy)).trans_eq
        (add_halves ε)
    · have hν_pos : 0 < ν_p := lt_of_le_of_ne hν_p.1 (Ne.symm h0)
      have hc_pos : ContinuousOn
          (fun p : ℝ × EuclideanSpace ℝ (Fin n) × ℝ ↦ p.2.1 + p.2.2 • U p.1 p.2.1 p.2.2)
          (Set.univ ×ˢ Set.univ ×ˢ Set.Ioi 0) :=
        (continuous_fst.comp continuous_snd).continuousOn.add
          ((continuous_snd.comp continuous_snd).continuousOn.smul hU_cont)
      have hnhds : (Set.univ ×ˢ Set.univ ×ˢ Set.Ioi 0 :
          Set (ℝ × EuclideanSpace ℝ (Fin n) × ℝ)) ∈
          nhdsWithin (t₀, y₀, ν_p) (Set.univ ×ˢ Set.univ ×ˢ Set.Icc 0 ν₀) :=
        nhdsWithin_le_nhds ((isOpen_univ.prod (isOpen_univ.prod isOpen_Ioi)).mem_nhds
          ⟨trivial, trivial, hν_pos⟩)
      exact ((hc_pos (t₀, y₀, ν_p) ⟨trivial, trivial, hν_pos⟩).mono_of_mem_nhdsWithin
        hnhds).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem hnhds fun p hp ↦ by
          dsimp [avgPhi]; rw [ite_eq_right hp.2.2.ne']) (by dsimp [avgPhi]; rw [ite_eq_right h0])
  refine ⟨hM_half, hνU_lip, hΦ_bilip, hΦ_sub_id, hΦ_cont,
    fun t y hy ν hν ↦ ?_, fun t y hy ν hν ↦ ?_⟩
  · have hy_le : ‖y‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
    rw [Metric.mem_ball, dist_zero_right]
    by_cases h0 : ν = 0
    · simp [avgPhi, h0]; linarith
    · have hν_Ioc : ν ∈ Set.Ioc 0 ν₀ := ⟨lt_of_le_of_ne hν.1 (Ne.symm h0), hν.2⟩
      dsimp [avgPhi]; rw [ite_eq_right h0]
      have h1 := (hνU_le ν hν_Ioc.1 t y).trans ((hν₀_spec ν hν_Ioc).1.trans (min_le_left _ _))
      exact (norm_add_le _ _).trans_lt (by linarith)
  · have hy_le : ‖y‖ ≤ r₁ := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
    rw [Metric.mem_closedBall, dist_zero_right]
    by_cases h0 : ν = 0
    · simp [avgPhi, h0]; linarith
    · have hν_Ioc : ν ∈ Set.Ioc 0 ν₀ := ⟨lt_of_le_of_ne hν.1 (Ne.symm h0), hν.2⟩
      dsimp [avgPhi]; rw [ite_eq_right h0]
      have h1 := (hνU_le ν hν_Ioc.1 t y).trans ((hν₀_spec ν hν_Ioc).1.trans (min_le_right _ _))
      exact (norm_add_le _ _).trans (by linarith)

private lemma stage6b_inverse_and_rap
    (hU_rap : ∀ ν > 0, IsUniformlyRAPOn Set.univ (fun t x ↦ U t x ν))
    (hνU_le : ∀ ν > 0, ∀ t x, ‖ν • U t x ν‖ ≤ ξ ν)
    (hνU_lip : ∀ ν ∈ Set.Ioc 0 ν₀, ∀ t y₁ y₂,
      ‖ν • U t y₁ ν - ν • U t y₂ ν‖ ≤ (1 / 2) * ‖y₁ - y₂‖)
    (hΦ_bilip : ∀ t, ∀ ν ∈ Set.Icc 0 ν₀, ∀ y₁ y₂,
      (1 / 2) * ‖y₁ - y₂‖ ≤ ‖avgPhi U t y₁ ν - avgPhi U t y₂ ν‖ ∧
      ‖avgPhi U t y₁ ν - avgPhi U t y₂ ν‖ ≤ (3 / 2) * ‖y₁ - y₂‖)
    (hΦ_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) × ℝ ↦ avgPhi U p.1 p.2.1 p.2.2)
      (Set.univ ×ˢ Set.univ ×ˢ Set.Icc 0 ν₀)) :
    ∃ Y_inv : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n),
      (∀ t, ∀ ν ∈ Set.Icc 0 ν₀, ∀ x y,
        Y_inv t (avgPhi U t y ν) ν = y ∧ avgPhi U t (Y_inv t x ν) ν = x) ∧
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) × ℝ ↦ Y_inv p.1 p.2.1 p.2.2)
        (Set.univ ×ˢ Set.univ ×ˢ Set.Icc 0 ν₀) ∧
      (∀ ν ∈ Set.Icc 0 ν₀, ∀ y : ℝ → EuclideanSpace ℝ (Fin n),
        IsRemotelyAlmostPeriodic y ↔
        IsRemotelyAlmostPeriodic (fun t ↦ avgPhi U t (y t) ν)) := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  have hcontr : ∀ t x, ∀ ν ∈ Set.Ioc 0 ν₀,
      ContractingWith (1 / 2) (fun y : E ↦ x - ν • U t y ν) := fun t x ν hν ↦
    ⟨by norm_num, LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
      simpa [dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev] using hνU_lip ν hν t y₁ y₂⟩
  let Y_inv : ℝ → E → ℝ → E := fun t x ν ↦
    if hν : ν ∈ Set.Ioc 0 ν₀ then (hcontr t x ν hν).fixedPoint _ else x
  have hY_inv_id : ∀ t, ∀ ν ∈ Set.Icc 0 ν₀, ∀ x y,
      Y_inv t (avgPhi U t y ν) ν = y ∧ avgPhi U t (Y_inv t x ν) ν = x := fun t ν hν x y ↦ by
    have hright : ∀ z : E, avgPhi U t (Y_inv t z ν) ν = z := fun z ↦ by
      by_cases h0 : ν = 0
      · simp [avgPhi, Y_inv, h0]
      · have hν_Ioc : ν ∈ Set.Ioc 0 ν₀ := ⟨lt_of_le_of_ne hν.1 (Ne.symm h0), hν.2⟩
        have hfp : z - ν • U t (Y_inv t z ν) ν = Y_inv t z ν := by
          dsimp [Y_inv]; rw [dite_eq_left hν_Ioc]; exact (hcontr t z ν hν_Ioc).fixedPoint_isFixedPt
        calc avgPhi U t (Y_inv t z ν) ν
            = Y_inv t z ν + ν • U t (Y_inv t z ν) ν := by
              dsimp [avgPhi]; rw [ite_eq_right h0]
          _ = (z - ν • U t (Y_inv t z ν) ν) + ν • U t (Y_inv t z ν) ν := by rw [hfp]
          _ = z := sub_add_cancel _ _
    refine ⟨?_, hright x⟩
    have hanti := (hΦ_bilip t ν hν (Y_inv t (avgPhi U t y ν) ν) y).1
    rw [hright (avgPhi U t y ν), sub_self, norm_zero] at hanti
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith))
  refine ⟨Y_inv, hY_inv_id, ?_, ?_⟩
  · rintro ⟨t₀, x₀, ν_p⟩ hp₀; rw [Metric.continuousWithinAt_iff]; intro ε hε
    let y₀ : E := Y_inv t₀ x₀ ν_p
    have hΦ_y₀ : ContinuousWithinAt (fun q : ℝ × ℝ ↦ avgPhi U q.1 y₀ q.2)
        (Set.univ ×ˢ Set.Icc 0 ν₀) (t₀, ν_p) :=
      ContinuousWithinAt.comp
        (g := fun p : ℝ × E × ℝ ↦ avgPhi U p.1 p.2.1 p.2.2)
        (f := fun q : ℝ × ℝ ↦ (q.1, y₀, q.2))
        (hΦ_cont (t₀, y₀, ν_p) ⟨trivial, trivial, hp₀.2.2⟩)
        (Continuous.continuousWithinAt (continuous_fst.prodMk
          (continuous_const.prodMk continuous_snd)))
        (fun q hq ↦ ⟨trivial, trivial, hq.2⟩)
    rcases Metric.continuousWithinAt_iff.mp hΦ_y₀ (ε / 4) (by positivity) with ⟨δ, hδ, hδ_Φ⟩
    refine ⟨min δ (ε / 4), lt_min hδ (by positivity), fun p hp hp_dist ↦ ?_⟩
    have hanti := (hΦ_bilip p.1 p.2.2 hp.2.2 (Y_inv p.1 p.2.1 p.2.2) y₀).1
    rw [(hY_inv_id p.1 p.2.2 hp.2.2 p.2.1 y₀).2] at hanti
    have hx_lt : ‖p.2.1 - x₀‖ < ε / 4 := by
      rw [Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff, dist_eq_norm] at hp_dist
      exact hp_dist.2.1.trans_le (min_le_right _ _)
    have hΦ_lt : ‖avgPhi U t₀ y₀ ν_p - avgPhi U p.1 y₀ p.2.2‖ < ε / 4 := by
      have hlt := hδ_Φ (x := (p.1, p.2.2)) ⟨trivial, hp.2.2⟩ (by
        rw [Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff] at hp_dist
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨hp_dist.1.trans_le (min_le_left _ _), hp_dist.2.2.trans_le (min_le_left _ _)⟩)
      rwa [dist_comm, dist_eq_norm] at hlt
    have hsum : ‖p.2.1 - avgPhi U p.1 y₀ p.2.2‖ < ε / 2 := by
      rw [← (hY_inv_id t₀ ν_p hp₀.2.2 x₀ y₀).2] at hx_lt
      rw [show p.2.1 - avgPhi U p.1 y₀ p.2.2 =
        (p.2.1 - avgPhi U t₀ y₀ ν_p) + (avgPhi U t₀ y₀ ν_p - avgPhi U p.1 y₀ p.2.2) by abel]
      exact (norm_add_le _ _).trans_lt (by linarith)
    rw [dist_eq_norm]; linarith
  · intro ν hν y; by_cases h0 : ν = 0
    · simp [avgPhi, h0]
    · have hν_Ioc : ν ∈ Set.Ioc 0 ν₀ := ⟨lt_of_le_of_ne hν.1 (Ne.symm h0), hν.2⟩
      constructor
      · intro hy
        simpa [avgPhi, h0] using
          hy.add (((hU_rap ν hν_Ioc.1).comp_rap hy fun _ ↦ trivial).const_smul ν)
      · intro hx; rcases hx.1.2 with ⟨Cx, hCx⟩; let Rx : ℝ := max 1 Cx
        have hY_rap : IsUniformlyRAPOn (Metric.closedBall 0 Rx) (fun t x ↦ Y_inv t x ν) := by
          refine ⟨⟨2 * (Rx + ξ ν), fun t x hx_b ↦ ?_⟩,
            Metric.uniformContinuous_iff.mpr fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
          · have hanti := (hΦ_bilip t ν hν (Y_inv t x ν) 0).1
            rw [(hY_inv_id t ν hν x 0).2, sub_zero] at hanti
            have hx_n : ‖x‖ ≤ Rx := by simpa [Metric.mem_closedBall, dist_zero_right] using hx_b
            have h0_n : ‖avgPhi U t 0 ν‖ ≤ ξ ν := by
              dsimp [avgPhi]; rw [ite_eq_right h0, zero_add]; exact hνU_le ν hν_Ioc.1 t 0
            have := (norm_sub_le x (avgPhi U t 0 ν)).trans (add_le_add hx_n h0_n)
            linarith
          · have h4ν : 0 < 4 * ν := by linarith [hν_Ioc.1]
            rcases Metric.uniformContinuous_iff.mp (hU_rap ν hν_Ioc.1).2.1 (ε / (4 * ν))
              (div_pos hε h4ν) with ⟨δ_u, hδ_u, huc_u⟩
            refine ⟨min δ_u (ε / 4), lt_min hδ_u (by positivity), fun p q hpq ↦ ?_⟩
            have hanti := (hΦ_bilip p.1 ν hν (Y_inv p.1 p.2.1 ν) (Y_inv q.1 q.2.1 ν)).1
            rw [(hY_inv_id p.1 ν hν p.2.1 0).2] at hanti
            have hdiff_Φ : ‖p.2.1 - avgPhi U p.1 (Y_inv q.1 q.2.1 ν) ν‖ < ε / 2 := by
              have hq_id := (hY_inv_id q.1 ν hν q.2.1 (Y_inv q.1 q.2.1 ν)).2
              have hdiff_eq : p.2.1 - avgPhi U p.1 (Y_inv q.1 q.2.1 ν) ν = (p.2.1 - q.2.1) +
                  ν • (U q.1 (Y_inv q.1 q.2.1 ν) ν - U p.1 (Y_inv q.1 q.2.1 ν) ν) := by
                calc p.2.1 - avgPhi U p.1 (Y_inv q.1 q.2.1 ν) ν
                    = (p.2.1 - (Y_inv q.1 q.2.1 ν + ν • U q.1 (Y_inv q.1 q.2.1 ν) ν)) +
                        ν • (U q.1 (Y_inv q.1 q.2.1 ν) ν - U p.1 (Y_inv q.1 q.2.1 ν) ν) := by
                      dsimp [avgPhi]; rw [ite_eq_right h0, smul_sub]; abel
                  _ = (p.2.1 - q.2.1) +
                        ν • (U q.1 (Y_inv q.1 q.2.1 ν) ν - U p.1 (Y_inv q.1 q.2.1 ν) ν) := by
                      have hq_exp : Y_inv q.1 q.2.1 ν + ν • U q.1 (Y_inv q.1 q.2.1 ν) ν =
                          q.2.1 := by
                        have := hq_id; dsimp [avgPhi] at this; rwa [ite_eq_right h0] at this
                      rw [hq_exp]
              rw [hdiff_eq]
              have hx_lt : ‖p.2.1 - q.2.1‖ < ε / 4 := by
                rw [Prod.dist_eq, max_lt_iff, Subtype.dist_eq, dist_eq_norm] at hpq
                exact hpq.2.trans_le (min_le_right _ _)
              have hu_lt := huc_u (a := (q.1, ⟨Y_inv q.1 q.2.1 ν, trivial⟩))
                (b := (p.1, ⟨Y_inv q.1 q.2.1 ν, trivial⟩)) (by
                  rw [Prod.dist_eq, max_lt_iff] at hpq
                  rw [Prod.dist_eq, Subtype.dist_eq, dist_self, max_eq_left dist_nonneg, dist_comm]
                  exact hpq.1.trans_le (min_le_left _ _))
              rw [dist_eq_norm] at hu_lt
              have hνu : ‖ν • (U q.1 (Y_inv q.1 q.2.1 ν) ν - U p.1 (Y_inv q.1 q.2.1 ν) ν)‖ <
                  ε / 4 := by
                rw [norm_smul, Real.norm_of_nonneg hν_Ioc.1.le]
                exact (mul_lt_mul_of_pos_left hu_lt hν_Ioc.1).trans_eq
                  (by field_simp [hν_Ioc.1.ne'])
              exact (norm_add_le _ _).trans_lt (by linarith)
            rw [dist_eq_norm]; linarith
          · have h2ν : 0 < 2 * ν := by linarith [hν_Ioc.1]
            refine ((hU_rap ν hν_Ioc.1).2.2 (ε / (2 * ν)) (div_pos hε h2ν)).mono ?_
            rintro τ ⟨ε', hε', R, hR, hbound⟩
            refine ⟨2 * ν * max 0 ε', ?_, R, hR, fun t ht x _ ↦ ?_⟩
            · have := mul_lt_mul_of_pos_left (max_lt (div_pos hε h2ν) hε') h2ν
              rwa [mul_div_cancel₀ ε h2ν.ne'] at this
            · have hanti := (hΦ_bilip (t + τ) ν hν (Y_inv (t + τ) x ν) (Y_inv t x ν)).1
              rw [(hY_inv_id (t + τ) ν hν x 0).2] at hanti
              have hid_t : avgPhi U t (Y_inv t x ν) ν = x := (hY_inv_id t ν hν x 0).2
              have hdiff : x - avgPhi U (t + τ) (Y_inv t x ν) ν =
                  -(ν • (U (t + τ) (Y_inv t x ν) ν - U t (Y_inv t x ν) ν)) := by
                calc x - avgPhi U (t + τ) (Y_inv t x ν) ν
                    = avgPhi U t (Y_inv t x ν) ν -
                        avgPhi U (t + τ) (Y_inv t x ν) ν := by rw [hid_t]
                  _ = -(ν • (U (t + τ) (Y_inv t x ν) ν -
                        U t (Y_inv t x ν) ν)) := by
                      dsimp [avgPhi]; rw [ite_eq_right h0, ite_eq_right h0, smul_sub]; abel
              rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg hν_Ioc.1.le] at hanti
              have hb := (hbound t ht (Y_inv t x ν) trivial).trans (le_max_right 0 ε')
              nlinarith [hν_Ioc.1]
        have hy_eq : y = fun t ↦ Y_inv t (avgPhi U t (y t) ν) ν := by
          funext t; exact ((hY_inv_id t ν hν 0 (y t)).1).symm
        rw [hy_eq]
        exact hY_rap.comp_rap hx fun t ↦ by
          rw [Metric.mem_closedBall, dist_zero_right]; exact (hCx t).trans (le_max_right 1 Cx)

private lemma stage7a_redF_basic (hSetup : AveragingSetup r_dom ν_max f f_avg) {Bavg : ℝ}
    (hr_lt : r < r_dom) (hr₁_gt : r < r₁) (hr₂_gt : r₁ < r₂) (hr₂_lt : r₂ < r_dom)
    (hBavg0 : 0 ≤ Bavg) (hBavg : ∀ x ∈ Metric.closedBall 0 r_dom, ‖f_avg x‖ ≤ Bavg)
    (hξ_lim : Filter.Tendsto ξ (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hξ_div_a : Filter.Tendsto (fun ν ↦ ξ ν / a ν) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hU_rap : ∀ ν > 0, IsUniformlyRAPOn Set.univ (fun t x ↦ U t x ν))
    (hνU_le : ∀ ν > 0, ∀ t x, ‖ν • U t x ν‖ ≤ ξ ν)
    (hνDU_le : ∀ ν > 0, ∀ t x, ‖avgMOp U t x ν‖ ≤ C₁ * (ξ ν / a ν))
    (hDU_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) × ℝ ↦
      fderiv ℝ (fun y ↦ U p.1 y p.2.2) p.2.1) (Set.univ ×ˢ Set.univ ×ˢ Set.Ioi 0))
    (hDU_rap : ∀ ν > 0, IsUniformlyRAPOn Set.univ (fun t x ↦ fderiv ℝ (fun y ↦ U t y ν) x))
    (hUt_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) × ℝ ↦
      deriv (fun s ↦ U s p.2.1 p.2.2) p.1) (Set.univ ×ˢ Set.univ ×ˢ Set.Ioi 0))
    (hUt_rap : ∀ ν > 0, IsUniformlyRAPOn Set.univ (fun t x ↦ deriv (fun s ↦ U s x ν) t))
    (hG_def : ∀ t x, ∀ ν > 0, G t x ν = deriv (fun s ↦ U s x ν) t - f t x ν + f_avg x)
    (hG_vanish : ∀ ε > 0, ∃ δ > 0, ∀ ν > 0, ν ≤ ν_max → ν < δ → ∀ t, ∀ x ∈ Metric.ball 0 r₁,
      ‖G t x ν‖ ≤ ε ∧ ‖fderiv ℝ (fun y ↦ G t y ν) x‖ ≤ ε)
    (hM_half : ∀ ν ∈ Set.Ioc 0 ν₀, ∀ t y, ‖avgMOp U t y ν‖ ≤ 1 / 2)
    (hΦ_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) × ℝ ↦ avgPhi U p.1 p.2.1 p.2.2)
      (Set.univ ×ˢ Set.univ ×ˢ Set.Icc 0 ν₀))
    (hΦ_maps_K : ∀ t, ∀ y ∈ Metric.closedBall 0 r, ∀ ν ∈ Set.Icc 0 ν₀,
      avgPhi U t y ν ∈ Metric.ball 0 r₁)
    (hν₀_spec : ∀ ν ∈ Set.Ioc 0 ν₀,
      ξ ν ≤ min ((r₁ - r) / 2) ((r₂ - r₁) / 2) ∧
      C₁ * (ξ ν / a ν) ≤ 1 / 2 ∧
      ν ∈ Set.Icc 0 ν_max) :
    (∀ t y, avgFRed f f_avg U t y 0 = 0) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ ν ∈ Set.Icc 0 ν₀, ν < δ →
      ∀ t, ∀ y ∈ Metric.closedBall 0 r,
        ‖avgFRed f f_avg U t y ν - avgFRed f f_avg U t y 0‖ ≤ ε) ∧
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) × ℝ ↦ avgFRed f f_avg U p.1 p.2.1 p.2.2)
      (Set.univ ×ˢ Metric.closedBall 0 r ×ˢ Set.Icc 0 ν₀) ∧
    (∀ ν ∈ Set.Icc 0 ν₀,
      IsUniformlyRAPOn (Metric.closedBall 0 r) (fun t y ↦ avgFRed f f_avg U t y ν)) := by
  let E := EuclideanSpace ℝ (Fin n); let W : Set E := Metric.closedBall 0 r_dom
  let K : Set E := Metric.closedBall 0 r
  have hFred_zero : ∀ t y, avgFRed f f_avg U t y 0 = 0 := fun t y ↦ by simp [avgFRed]
  have hFred_tendsto : ∀ ε > 0, ∃ δ > 0, ∀ ν ∈ Set.Icc 0 ν₀, ν < δ → ∀ t, ∀ y ∈ K,
      ‖avgFRed f f_avg U t y ν - avgFRed f f_avg U t y 0‖ ≤ ε := by
    intro ε hε; have hBavg1 : 0 < Bavg + 1 := by linarith
    rcases hG_vanish (ε / 16) (by positivity) with ⟨δ₁, hδ₁, hGv⟩
    rcases hSetup.tendsto_f (ε / 16) (by positivity) with ⟨δ₂, hδ₂, htf⟩
    rcases Metric.uniformContinuous_iff.mp (hSetup.rap 0 hSetup.zero_mem_Icc).2.1 (ε / 16)
      (by positivity) with ⟨η_f0, hη_f0, huc_f0⟩
    have hC1_lim : Filter.Tendsto (fun ν ↦ C₁ * (ξ ν / a ν))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa only [mul_zero] using hξ_div_a.const_mul C₁
    have hM_ev : ∀ᶠ ν in nhdsWithin 0 (Set.Ioi 0),
        C₁ * (ξ ν / a ν) < ε / (4 * (Bavg + 1)) ∧ ξ ν < η_f0 :=
      (hC1_lim.eventually (gt_mem_nhds (by positivity))).and
        (hξ_lim.eventually (gt_mem_nhds hη_f0))
    rcases Metric.mem_nhdsWithin_iff.mp hM_ev with ⟨δ₃, hδ₃, hb_M⟩
    refine ⟨min δ₁ (min δ₂ δ₃), by positivity, fun ν hν hν_lt t y hy ↦ ?_⟩
    rw [hFred_zero, sub_zero]
    by_cases h0 : ν = 0
    · simp [avgFRed, h0, hε.le]
    · have hν_Ioc : ν ∈ Set.Ioc 0 ν₀ := ⟨lt_of_le_of_ne hν.1 (Ne.symm h0), hν.2⟩
      have hν_max : ν ∈ Set.Icc 0 ν_max := (hν₀_spec ν hν_Ioc).2.2
      rcases hb_M ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hν_Ioc.1]
                      exact hν_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _)),
                   hν_Ioc.1⟩ with ⟨hM_sm, hξ_sm⟩
      have hy_W : y ∈ W := Metric.closedBall_subset_closedBall hr_lt.le hy
      have hΦ_W : avgPhi U t y ν ∈ W := Metric.ball_subset_closedBall
        (Metric.ball_subset_ball (hr₂_gt.trans hr₂_lt).le (hΦ_maps_K t y hy ν hν))
      have hterm1 : ‖(avgROp U t y ν - 1) (f_avg y)‖ ≤ ε / 2 :=
        ((avgROp U t y ν - 1).le_opNorm _).trans <|
          (mul_le_mul ((norm_invOneAdd_sub_one_le (hM_half ν hν_Ioc t y)).trans
            (mul_le_mul_of_nonneg_left ((hνDU_le ν hν_Ioc.1 t y).trans hM_sm.le) zero_le_two))
            ((hBavg y hy_W).trans (le_add_of_nonneg_right zero_le_one))
            (norm_nonneg _) (by positivity)).trans_eq (by
              calc 2 * (ε / (4 * (Bavg + 1))) * (Bavg + 1)
                  = 2 * ε / 4 := by field_simp [hBavg1.ne']
                _ = ε / 2 := by ring)
      have hf_diff : ‖f t (avgPhi U t y ν) ν - f t y ν‖ ≤ 3 * ε / 16 := by
        have h1 := htf ν hν_max (hν_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
          t (avgPhi U t y ν) hΦ_W
        have h3 := htf ν hν_max (hν_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
          t y hy_W
        have h2 : ‖f t (avgPhi U t y ν) 0 - f t y 0‖ ≤ ε / 16 := by
          have hlt := huc_f0 (a := (t, ⟨avgPhi U t y ν, hΦ_W⟩)) (b := (t, ⟨y, hy_W⟩))
            (by rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg,
                  Subtype.dist_eq, dist_eq_norm]
                dsimp [avgPhi]; rw [ite_eq_right h0, add_sub_cancel_left]
                exact (hνU_le ν hν_Ioc.1 t y).trans_lt hξ_sm)
          rw [dist_eq_norm] at hlt; exact hlt.le
        rw [show f t (avgPhi U t y ν) ν - f t y ν =
          (f t (avgPhi U t y ν) ν - f t (avgPhi U t y ν) 0) +
          (f t (avgPhi U t y ν) 0 - f t y 0) - (f t y ν - f t y 0) by abel]
        exact ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add h1 h2)) h3)).trans (by linarith)
      have hft_le : ‖avgFTilde f f_avg U t y ν‖ ≤ ε / 4 := by
        rw [show avgFTilde f f_avg U t y ν = -G t y ν + (f t (avgPhi U t y ν) ν - f t y ν) by
          dsimp [avgFTilde]; rw [hG_def t y ν hν_Ioc.1]; abel]
        have hG_le := (hGv ν hν_Ioc.1 hν_max.2 (hν_lt.trans_le (min_le_left _ _)) t y
          (Metric.closedBall_subset_ball hr₁_gt hy)).1
        exact ((norm_add_le _ _).trans (add_le_add ((norm_neg _).trans_le hG_le) hf_diff)).trans
          (by linarith)
      have hterm2 : ‖avgROp U t y ν (avgFTilde f f_avg U t y ν)‖ ≤ ε / 2 :=
        ((avgROp U t y ν).le_opNorm _).trans ((mul_le_mul
          (norm_invOneAdd_le (hM_half ν hν_Ioc t y)) hft_le (norm_nonneg _) zero_le_two).trans_eq
          (by ring))
      dsimp [avgFRed]; rw [ite_eq_right (not_le.mpr hν_Ioc.1)]
      exact (norm_add_le _ _).trans (by linarith)
  refine ⟨hFred_zero, hFred_tendsto, ?_, ?_⟩
  · rintro ⟨t₀, y₀, ν_p⟩ ⟨-, hy₀, hν_p⟩
    by_cases h0 : ν_p = 0
    · subst h0; rw [Metric.continuousWithinAt_iff]; intro ε hε
      rcases hFred_tendsto (ε / 2) (half_pos hε) with ⟨δ, hδ, ht⟩
      refine ⟨δ, hδ, fun p hp hp_dist ↦ ?_⟩
      have hpν : p.2.2 < δ := by
        rw [Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff] at hp_dist
        have h3 : dist p.2.2 (0 : ℝ) < δ := hp_dist.2.2
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg hp.2.2.1] at h3
      have hle := ht p.2.2 hp.2.2 hpν p.1 p.2.1 hp.2.1
      rw [hFred_zero, dist_eq_norm, sub_zero]; rw [hFred_zero, sub_zero] at hle
      exact hle.trans_lt (half_lt_self hε)
    · have hν_pos : 0 < ν_p := lt_of_le_of_ne hν_p.1 (Ne.symm h0)
      let S_pos : Set (ℝ × E × ℝ) := Set.univ ×ˢ K ×ˢ Set.Ioc 0 ν₀
      have hM_c : ContinuousOn (fun p : ℝ × E × ℝ ↦ avgMOp U p.1 p.2.1 p.2.2) S_pos :=
        (continuous_snd.comp continuous_snd).continuousOn.smul
          (hDU_cont.mono fun p hp ↦ ⟨trivial, trivial, hp.2.2.1⟩)
      have hR_c : ContinuousOn (fun p : ℝ × E × ℝ ↦ avgROp U p.1 p.2.1 p.2.2) S_pos :=
        lipschitzOnWith_invOneAdd.continuousOn.comp hM_c fun p hp ↦ by
          rw [Metric.mem_closedBall, dist_zero_right]; exact hM_half p.2.2 hp.2.2 p.1 p.2.1
      have havg_c : ContinuousOn (fun p : ℝ × E × ℝ ↦ f_avg p.2.1) S_pos :=
        hSetup.continuousOn_avg.comp (continuous_fst.comp continuous_snd).continuousOn
          fun p hp ↦ Metric.closedBall_subset_closedBall hr_lt.le hp.2.1
      have hfΦ_c : ContinuousOn
          (fun p : ℝ × E × ℝ ↦ f p.1 (avgPhi U p.1 p.2.1 p.2.2) p.2.2) S_pos :=
        hSetup.cont.comp (continuousOn_fst.prodMk
          ((hΦ_cont.mono fun p (hp : p ∈ S_pos) ↦ ⟨trivial, trivial, hp.2.2.1.le, hp.2.2.2⟩).prodMk
            (continuous_snd.comp continuous_snd).continuousOn))
          fun p hp ↦ ⟨trivial, Metric.ball_subset_closedBall (Metric.ball_subset_ball
            (hr₂_gt.trans hr₂_lt).le (hΦ_maps_K p.1 p.2.1 hp.2.1 p.2.2
              ⟨hp.2.2.1.le, hp.2.2.2⟩)), (hν₀_spec p.2.2 hp.2.2).2.2⟩
      have hcomb_c := ((hR_c.sub (continuousOn_const (c := (1 : E →L[ℝ] E)))).clm_apply havg_c).add
        (hR_c.clm_apply ((hfΦ_c.sub (hUt_cont.mono fun p hp ↦ ⟨trivial, trivial, hp.2.2.1⟩)).sub
          havg_c))
      have hnhds : S_pos ∈ nhdsWithin (t₀, y₀, ν_p) (Set.univ ×ˢ K ×ˢ Set.Icc 0 ν₀) :=
        Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds
          ((isOpen_univ.prod (isOpen_univ.prod isOpen_Ioi)).mem_nhds ⟨trivial, trivial, hν_pos⟩)))
          fun p ⟨hp1, hp2⟩ ↦ ⟨trivial, hp1.2.1, hp2.2.2, hp1.2.2.2⟩
      exact ((hcomb_c (t₀, y₀, ν_p) ⟨trivial, hy₀, hν_pos, hν_p.2⟩).mono_of_mem_nhdsWithin
        hnhds).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem hnhds fun p hp ↦ by
          dsimp [avgFRed, avgFTilde]; rw [ite_eq_right (not_le.mpr hp.2.2.1)])
        (by dsimp [avgFRed, avgFTilde]; rw [ite_eq_right (not_le.mpr hν_pos)])
  · intro ν hν; by_cases h0 : ν ≤ 0
    · have h_eq : (fun _ : ℝ ↦ fun _ : E ↦ (0 : E)) =
          (fun t y ↦ avgFRed f f_avg U t y ν) := by
        funext t y; simp [avgFRed, h0]
      exact h_eq ▸ isUniformlyRAPOn_const_fst uniformContinuous_const.uniformContinuousOn
        ⟨0, fun _ _ ↦ by simp⟩
    · have hν_Ioc : ν ∈ Set.Ioc 0 ν₀ := ⟨not_le.mp h0, hν.2⟩
      have hν_max : ν ∈ Set.Icc 0 ν_max := (hν₀_spec ν hν_Ioc).2.2
      have hM_rap : IsUniformlyRAPOn Set.univ (fun t y ↦ avgMOp U t y ν) :=
        (hDU_rap ν hν_Ioc.1).const_smul ν
      have hR_K : IsUniformlyRAPOn K (fun t y ↦ avgROp U t y ν) :=
        (hM_rap.comp_lipschitzOnWith (S := Metric.closedBall 0 (1 / 2))
          (fun t y _ ↦ by rw [Metric.mem_closedBall, dist_zero_right]; exact hM_half ν hν_Ioc t y)
          lipschitzOnWith_invOneAdd ⟨2, fun T hT ↦
            norm_invOneAdd_le (by simpa [Metric.mem_closedBall, dist_zero_right] using hT)⟩).mono
          (Set.subset_univ K)
      have hR1_K := hR_K.sub (isUniformlyRAPOn_const_fst uniformContinuous_const.uniformContinuousOn
        ⟨‖(1 : E →L[ℝ] E)‖, fun _ _ ↦ le_rfl⟩)
      have hid_K : IsUniformlyRAPOn K (fun _ y ↦ y) := isUniformlyRAPOn_const_fst
        uniformContinuous_id.uniformContinuousOn
        ⟨r, fun y hy ↦ by dsimp [K] at hy; rwa [Metric.mem_closedBall, dist_zero_right] at hy⟩
      have hΦ_K : IsUniformlyRAPOn K (fun t y ↦ avgPhi U t y ν) := by
        have h_eq : (fun t y ↦ y + ν • U t y ν) = (fun t y ↦ avgPhi U t y ν) := by
          funext t y; dsimp [avgPhi]; rw [ite_eq_right hν_Ioc.1.ne']
        exact h_eq ▸ hid_K.add (((hU_rap ν hν_Ioc.1).mono (Set.subset_univ K)).const_smul ν)
      have havg_K : IsUniformlyRAPOn K (fun _ y ↦ f_avg y) := isUniformlyRAPOn_const_fst
        (hSetup.uniformContinuousOn_avg.mono (Metric.closedBall_subset_closedBall hr_lt.le))
        ⟨Bavg, fun y hy ↦ hBavg y (Metric.closedBall_subset_closedBall hr_lt.le hy)⟩
      have hft_K : IsUniformlyRAPOn K (fun t y ↦ avgFTilde f f_avg U t y ν) :=
        (((hSetup.rap ν hν_max).comp_family hΦ_K fun t y hy ↦ Metric.ball_subset_closedBall
          (Metric.ball_subset_ball (hr₂_gt.trans hr₂_lt).le (hΦ_maps_K t y hy ν hν))).sub
          ((hUt_rap ν hν_Ioc.1).mono (Set.subset_univ K))).sub havg_K
      have h_eq : (fun t y ↦ (avgROp U t y ν - 1) (f_avg y) +
          avgROp U t y ν (avgFTilde f f_avg U t y ν)) =
          (fun t y ↦ avgFRed f f_avg U t y ν) := by
        funext t y; dsimp [avgFRed]; rw [ite_eq_right h0]
      exact h_eq ▸ (hR1_K.clm_apply havg_K).add (hR_K.clm_apply hft_K)

private lemma stage7b_redF_hasFDeriv (hSetup : AveragingSetup r_dom ν_max f f_avg)
    (hr₂_gt : r₁ < r₂) (hr₂_lt : r₂ < r_dom)
    (hU_smooth : ∀ t, ∀ ν > 0, ContDiff ℝ ∞ (fun x ↦ U t x ν))
    (hG_def : ∀ t x, ∀ ν > 0, G t x ν = deriv (fun s ↦ U s x ν) t - f t x ν + f_avg x)
    (hG_hasFDeriv : ∀ ν ∈ Set.Ioc 0 ν_max, ∀ t, ∀ x ∈ Metric.ball 0 r₁,
      HasFDerivAt (fun y ↦ G t y ν) (fderiv ℝ (fun y ↦ G t y ν) x) x)
    (hM_half : ∀ ν ∈ Set.Ioc 0 ν₀, ∀ t y, ‖avgMOp U t y ν‖ ≤ 1 / 2)
    (hΦ_maps_K₁ : ∀ t, ∀ y ∈ Metric.closedBall 0 r₁, ∀ ν ∈ Set.Icc 0 ν₀,
      avgPhi U t y ν ∈ Metric.closedBall 0 r₂)
    (hν₀_spec : ∀ ν ∈ Set.Ioc 0 ν₀,
      ξ ν ≤ min ((r₁ - r) / 2) ((r₂ - r₁) / 2) ∧
      C₁ * (ξ ν / a ν) ≤ 1 / 2 ∧
      ν ∈ Set.Icc 0 ν_max) :
    ∀ ν ∈ Set.Ioc 0 ν₀, ∀ t, ∀ y ∈ Metric.ball 0 r₁,
      HasFDerivAt (fun z ↦ avgFRed f f_avg U t z ν) (avgDFRed f f_avg G U t y ν) y := by
  intro ν hν t y hy
  have hν_max : ν ∈ Set.Icc 0 ν_max := (hν₀_spec ν hν).2.2
  have hy_dom : y ∈ Metric.ball 0 r_dom := Metric.ball_subset_ball (hr₂_gt.trans hr₂_lt).le hy
  have hΦ_dom : avgPhi U t y ν ∈ Metric.ball 0 r_dom :=
    Metric.closedBall_subset_ball hr₂_lt
      (hΦ_maps_K₁ t y (Metric.ball_subset_closedBall hy) ν ⟨hν.1.le, hν.2⟩)
  have hdM : HasFDerivAt (fun z ↦ avgMOp U t z ν) (avgDMOp U t y ν) y :=
    (((hU_smooth t ν hν.1).fderiv_right (m := ∞) (by simp)).differentiable
      (by simp)).differentiableAt.hasFDerivAt.const_smul ν
  have hdR : HasFDerivAt (fun z ↦ avgROp U t z ν) (avgDROp U t y ν) y :=
    hasFDerivAt_invOneAdd_comp hdM (hM_half ν hν t y)
  have hdR1 : HasFDerivAt (fun z ↦ avgROp U t z ν - 1) (avgDROp U t y ν) y :=
    (hdR.sub_const 1).congr_fderiv (by simp)
  have hdG_y := hG_hasFDeriv ν ⟨hν.1, hν_max.2⟩ t y hy
  have hdΦ : HasFDerivAt (fun z ↦ avgPhi U t z ν) (1 + avgMOp U t y ν) y :=
    (((hasFDerivAt_id y).add (((hU_smooth t ν hν.1).differentiable
      (by simp)).differentiableAt.hasFDerivAt.const_smul ν)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ by
        dsimp [avgPhi]; rw [ite_eq_right hν.1.ne'])).congr_fderiv rfl
  have hd_ft : HasFDerivAt (fun z ↦ avgFTilde f f_avg U t z ν) (avgDFTilde f G U t y ν) y :=
    (hdG_y.neg.add (((hSetup.diff_on t ν hν_max _ hΦ_dom).hasFDerivAt.comp y hdΦ).sub
      (hSetup.diff_on t ν hν_max y hy_dom).hasFDerivAt)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ by
        dsimp [avgFTilde]; rw [hG_def t z ν hν.1]; abel)
  exact ((hdR1.clm_apply (hSetup.hasFDerivAt_and_ergodicMean_avg.2 y hy_dom).2).add
    (hdR.clm_apply hd_ft)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z ↦ by dsimp [avgFRed]; rw [ite_eq_right (not_le.mpr hν.1)])

private lemma stage7c_redF_tendsto_fderiv (hSetup : AveragingSetup r_dom ν_max f f_avg)
    {Bf₀ Bavg BDavg : ℝ} (hr₁_gt : r < r₁) (hr₂_gt : r₁ < r₂) (hr₂_lt : r₂ < r_dom)
    (hBf₀0 : 0 ≤ Bf₀) (hBavg0 : 0 ≤ Bavg)
    (hBf₀ : ∀ t, ∀ x ∈ Metric.closedBall 0 r_dom, ‖f t x 0‖ ≤ Bf₀)
    (hBavg : ∀ x ∈ Metric.closedBall 0 r_dom, ‖f_avg x‖ ≤ Bavg)
    (hξ_lim : Filter.Tendsto ξ (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hξ_div_a : Filter.Tendsto (fun ν ↦ ξ ν / a ν) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hξ_div_a2 : Filter.Tendsto (fun ν ↦ ξ ν / a ν ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hνU_le : ∀ ν > 0, ∀ t x, ‖ν • U t x ν‖ ≤ ξ ν)
    (hνDU_le : ∀ ν > 0, ∀ t x, ‖avgMOp U t x ν‖ ≤ C₁ * (ξ ν / a ν))
    (hνD2U_le : ∀ ν > 0, ∀ t x, ‖avgDMOp U t x ν‖ ≤ C₂ * (ξ ν / a ν ^ 2))
    (hBDavg : ∀ z ∈ Metric.closedBall 0 r₂, ‖fderiv ℝ f_avg z‖ ≤ BDavg)
    (hG_def : ∀ t x, ∀ ν > 0, G t x ν = deriv (fun s ↦ U s x ν) t - f t x ν + f_avg x)
    (hG_vanish : ∀ ε > 0, ∃ δ > 0, ∀ ν > 0, ν ≤ ν_max → ν < δ → ∀ t, ∀ x ∈ Metric.ball 0 r₁,
      ‖G t x ν‖ ≤ ε ∧ ‖fderiv ℝ (fun y ↦ G t y ν) x‖ ≤ ε)
    (hM_half : ∀ ν ∈ Set.Ioc 0 ν₀, ∀ t y, ‖avgMOp U t y ν‖ ≤ 1 / 2)
    (hΦ_maps_K₁ : ∀ t, ∀ y ∈ Metric.closedBall 0 r₁, ∀ ν ∈ Set.Icc 0 ν₀,
      avgPhi U t y ν ∈ Metric.closedBall 0 r₂)
    (hFred_hasFDeriv : ∀ ν ∈ Set.Ioc 0 ν₀, ∀ t, ∀ y ∈ Metric.ball 0 r₁,
      HasFDerivAt (fun z ↦ avgFRed f f_avg U t z ν) (avgDFRed f f_avg G U t y ν) y)
    (hν₀_spec : ∀ ν ∈ Set.Ioc 0 ν₀,
      ξ ν ≤ min ((r₁ - r) / 2) ((r₂ - r₁) / 2) ∧
      C₁ * (ξ ν / a ν) ≤ 1 / 2 ∧
      ν ∈ Set.Icc 0 ν_max) :
    ∀ ε > 0, ∃ δ > 0, ∀ ν ∈ Set.Icc 0 ν₀, ν < δ → ∀ t, ∀ y ∈ Metric.ball 0 r,
      ‖fderiv ℝ (fun z ↦ avgFRed f f_avg U t z ν) y -
        fderiv ℝ (fun z ↦ avgFRed f f_avg U t z 0) y‖ ≤ ε := by
  let E := EuclideanSpace ℝ (Fin n); let W : Set E := Metric.closedBall 0 r_dom
  let K₂ : Set E := Metric.closedBall 0 r₂
  intro ε hε
  rcases hSetup.exists_bound_fderiv_on_closedBall hSetup.zero_mem_Icc hr₂_lt with
    ⟨BDf₀, hBDf₀0, hBDf₀⟩
  let BDavg_pos : ℝ := max 0 BDavg + 1; let BDf_pos : ℝ := BDf₀ + 2
  have hBDavg_pos : 0 < BDavg_pos := by positivity
  have hBDf_pos : 0 < BDf_pos := by positivity
  have hBavg_pos : 0 < Bavg + 1 := by linarith
  have hden_ft : 0 < 2 * Bf₀ + 3 := by linarith
  rcases hG_vanish (min 1 (ε / 32)) (by positivity) with ⟨δ₁, hδ₁, hGv⟩
  rcases hSetup.tendsto_fderiv (min 1 (ε / 96)) (by positivity) with ⟨δ₂, hδ₂, htdf⟩
  rcases hSetup.fderiv_equi 0 hSetup.zero_mem_Icc (ε / 96) (by positivity) with
    ⟨η_df0, hη_df0, heq_df0⟩
  rcases hSetup.tendsto_f 1 zero_lt_one with ⟨δ_f1, hδ_f1, htf1⟩
  have p1_tend : Filter.Tendsto (fun ν ↦ C₁ * (ξ ν / a ν))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using hξ_div_a.const_mul C₁
  have p2_tend : Filter.Tendsto (fun ν ↦ C₂ * (ξ ν / a ν ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using hξ_div_a2.const_mul C₂
  have p1 := p1_tend.eventually
    (gt_mem_nhds (by positivity : 0 < min (ε / (8 * BDavg_pos)) (ε / (32 * BDf_pos))))
  have p2 := p2_tend.eventually
    (gt_mem_nhds (by positivity :
      0 < min (ε / (16 * (Bavg + 1))) (ε / (16 * (2 * Bf₀ + 3)))))
  have p3 := hξ_lim.eventually (gt_mem_nhds (by positivity : 0 < min 1 η_df0))
  rcases Metric.mem_nhdsWithin_iff.mp (p1.and (p2.and p3)) with ⟨δ₃, hδ₃, hb_lim⟩
  refine ⟨min (min δ₁ δ₂) (min δ₃ δ_f1), by positivity, fun ν hν hν_lt t y hy ↦ ?_⟩
  have hfderiv0 : fderiv ℝ (fun z ↦ avgFRed f f_avg U t z 0) y = 0 := by
    rw [show (fun z ↦ avgFRed f f_avg U t z 0) = fun _ ↦ (0 : E) by ext z; simp [avgFRed],
      fderiv_const_apply]
  rw [hfderiv0, sub_zero]
  by_cases h0 : ν = 0
  · rw [h0, hfderiv0, norm_zero]; exact hε.le
  · have hν_Ioc : ν ∈ Set.Ioc 0 ν₀ := ⟨lt_of_le_of_ne hν.1 (Ne.symm h0), hν.2⟩
    have hν_max : ν ∈ Set.Icc 0 ν_max := (hν₀_spec ν hν_Ioc).2.2
    have hy_K : y ∈ Metric.closedBall 0 r := Metric.ball_subset_closedBall hy
    have hy_b1 : y ∈ Metric.ball 0 r₁ := Metric.ball_subset_ball hr₁_gt.le hy
    have hy_K₂ : y ∈ K₂ := Metric.closedBall_subset_closedBall (hr₁_gt.trans hr₂_gt).le hy_K
    have hy_dom : y ∈ Metric.ball 0 r_dom := Metric.closedBall_subset_ball hr₂_lt hy_K₂
    have hΦ_K₂ : avgPhi U t y ν ∈ K₂ :=
      hΦ_maps_K₁ t y (Metric.closedBall_subset_closedBall hr₁_gt.le hy_K) ν hν
    have hΦ_dom : avgPhi U t y ν ∈ Metric.ball 0 r_dom :=
      Metric.closedBall_subset_ball hr₂_lt hΦ_K₂
    rcases hb_lim ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hν_Ioc.1]
                      exact hν_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _)),
                   hν_Ioc.1⟩ with ⟨hC1_sm, hC2_sm, hξ_sm⟩
    rw [(hFred_hasFDeriv ν hν_Ioc t y hy_b1).fderiv]
    have hDR_le : ‖avgDROp U t y ν‖ ≤ 4 * (C₂ * (ξ ν / a ν ^ 2)) :=
      (norm_invOneAdd_fderiv_le (hM_half ν hν_Ioc t y)).trans
        (mul_le_mul_of_nonneg_left (hνD2U_le ν hν_Ioc.1 t y) (by norm_num))
    have hflip_le : ∀ u : E, ‖(avgDROp U t y ν).flip u‖ ≤ ‖avgDROp U t y ν‖ * ‖u‖ := fun u ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
        simpa [mul_comm ‖u‖, mul_assoc] using (avgDROp U t y ν).le_opNorm₂ v u
    have hb1 : ‖(avgROp U t y ν - 1).comp (fderiv ℝ f_avg y)‖ ≤ ε / 4 :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
        (mul_le_mul ((norm_invOneAdd_sub_one_le (hM_half ν hν_Ioc t y)).trans
          (mul_le_mul_of_nonneg_left ((hνDU_le ν hν_Ioc.1 t y).trans
            (hC1_sm.le.trans (min_le_left _ _))) zero_le_two))
          ((hBDavg y hy_K₂).trans
            (le_trans (le_max_right 0 BDavg) (le_add_of_nonneg_right zero_le_one)))
          (norm_nonneg _) (by positivity)).trans_eq (by
            calc 2 * (ε / (8 * BDavg_pos)) * BDavg_pos
                = 2 * ε / 8 := by field_simp [hBDavg_pos.ne']
              _ = ε / 4 := by ring)
    have hb2 : ‖(avgDROp U t y ν).flip (f_avg y)‖ ≤ ε / 4 :=
      (hflip_le _).trans <| (mul_le_mul
        (hDR_le.trans (mul_le_mul_of_nonneg_left
          (hC2_sm.le.trans (min_le_left _ _)) (by norm_num)))
        ((hBavg y (Metric.closedBall_subset_closedBall hr₂_lt.le hy_K₂)).trans
          (le_add_of_nonneg_right zero_le_one))
        (norm_nonneg _) (by positivity)).trans_eq (by
          calc 4 * (ε / (16 * (Bavg + 1))) * (Bavg + 1)
              = 4 * ε / 16 := by field_simp [hBavg_pos.ne']
            _ = ε / 4 := by ring)
    have hDfν_Φ_bdd : ‖fderiv ℝ (fun w ↦ f t w ν) (avgPhi U t y ν)‖ ≤ BDf_pos := by
      have hd := htdf ν hν_max (hν_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
        t (avgPhi U t y ν) hΦ_dom
      have h0b := hBDf₀ t (avgPhi U t y ν) hΦ_K₂
      calc ‖fderiv ℝ (fun w ↦ f t w ν) (avgPhi U t y ν)‖
          = ‖fderiv ℝ (fun w ↦ f t w 0) (avgPhi U t y ν) +
              (fderiv ℝ (fun w ↦ f t w ν) (avgPhi U t y ν) -
                fderiv ℝ (fun w ↦ f t w 0) (avgPhi U t y ν))‖ := by rw [add_sub_cancel]
        _ ≤ ‖fderiv ℝ (fun w ↦ f t w 0) (avgPhi U t y ν)‖ +
              ‖fderiv ℝ (fun w ↦ f t w ν) (avgPhi U t y ν) -
                fderiv ℝ (fun w ↦ f t w 0) (avgPhi U t y ν)‖ := norm_add_le _ _
        _ ≤ BDf₀ + 1 := add_le_add h0b (hd.trans (min_le_left _ _))
        _ ≤ BDf_pos := by dsimp [BDf_pos]; linarith
    have hGv_y := hGv ν hν_Ioc.1 hν_max.2
      (hν_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))) t y hy_b1
    have hDft_le : ‖avgDFTilde f G U t y ν‖ ≤ ε / 8 := by
      have hDG_le : ‖fderiv ℝ (fun z ↦ G t z ν) y‖ ≤ ε / 32 :=
        hGv_y.2.trans (min_le_right _ _)
      have hDf_diff : ‖fderiv ℝ (fun w ↦ f t w ν) (avgPhi U t y ν) -
          fderiv ℝ (fun w ↦ f t w ν) y‖ ≤ 3 * ε / 96 := by
        have p1 := (htdf ν hν_max (hν_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
          t (avgPhi U t y ν) hΦ_dom).trans (min_le_right _ _)
        have p3 := (htdf ν hν_max (hν_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
          t y hy_dom).trans (min_le_right _ _)
        have p2 := heq_df0 t (avgPhi U t y ν) hΦ_dom y hy_dom (by
          dsimp [avgPhi]; rw [ite_eq_right h0, add_sub_cancel_left]
          exact (hνU_le ν hν_Ioc.1 t y).trans (hξ_sm.le.trans (min_le_right _ _)))
        rw [show fderiv ℝ (fun w ↦ f t w ν) (avgPhi U t y ν) -
            fderiv ℝ (fun w ↦ f t w ν) y =
          (fderiv ℝ (fun w ↦ f t w ν) (avgPhi U t y ν) -
            fderiv ℝ (fun w ↦ f t w 0) (avgPhi U t y ν)) +
          (fderiv ℝ (fun w ↦ f t w 0) (avgPhi U t y ν) -
            fderiv ℝ (fun w ↦ f t w 0) y) -
          (fderiv ℝ (fun w ↦ f t w ν) y - fderiv ℝ (fun w ↦ f t w 0) y) by abel]
        exact ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add p1 p2)) p3)).trans (by linarith)
      have hDfM_le : ‖(fderiv ℝ (fun w ↦ f t w ν) (avgPhi U t y ν)).comp
          (avgMOp U t y ν)‖ ≤ ε / 32 :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
          (mul_le_mul hDfν_Φ_bdd ((hνDU_le ν hν_Ioc.1 t y).trans
            (hC1_sm.le.trans (min_le_right _ _))) (norm_nonneg _) hBDf_pos.le).trans_eq
            (by field_simp [hBDf_pos.ne'])
      rw [show avgDFTilde f G U t y ν = -fderiv ℝ (fun z ↦ G t z ν) y +
          (fderiv ℝ (fun w ↦ f t w ν) (avgPhi U t y ν) -
            fderiv ℝ (fun w ↦ f t w ν) y) +
          (fderiv ℝ (fun w ↦ f t w ν) (avgPhi U t y ν)).comp
            (avgMOp U t y ν) by dsimp [avgDFTilde]; ext v; simp [add_apply]; abel]
      exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add ((norm_neg _).trans_le hDG_le) hDf_diff)) hDfM_le)).trans (by linarith)
    have hb3 : ‖(avgROp U t y ν).comp (avgDFTilde f G U t y ν)‖ ≤ ε / 4 :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul
        (norm_invOneAdd_le (hM_half ν hν_Ioc t y)) hDft_le (norm_nonneg _) zero_le_two).trans_eq
        (by ring))
    have hft_coarse : ‖avgFTilde f f_avg U t y ν‖ ≤ 2 * Bf₀ + 3 := by
      have hΦ_W : avgPhi U t y ν ∈ W := Metric.closedBall_subset_closedBall hr₂_lt.le hΦ_K₂
      have hy_W : y ∈ W := Metric.closedBall_subset_closedBall hr₂_lt.le hy_K₂
      have hfν_Φ : ‖f t (avgPhi U t y ν) ν‖ ≤ Bf₀ + 1 := by
        have hd := htf1 ν hν_max (hν_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
          t (avgPhi U t y ν) hΦ_W
        have h0b := hBf₀ t (avgPhi U t y ν) hΦ_W
        calc ‖f t (avgPhi U t y ν) ν‖
            = ‖f t (avgPhi U t y ν) 0 + (f t (avgPhi U t y ν) ν - f t (avgPhi U t y ν) 0)‖ := by
              rw [add_sub_cancel]
          _ ≤ ‖f t (avgPhi U t y ν) 0‖ + ‖f t (avgPhi U t y ν) ν - f t (avgPhi U t y ν) 0‖ :=
              norm_add_le _ _
          _ ≤ Bf₀ + 1 := add_le_add h0b hd
      have hfν_y : ‖f t y ν‖ ≤ Bf₀ + 1 := by
        have hd := htf1 ν hν_max (hν_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
          t y hy_W
        have h0b := hBf₀ t y hy_W
        calc ‖f t y ν‖
            = ‖f t y 0 + (f t y ν - f t y 0)‖ := by rw [add_sub_cancel]
          _ ≤ ‖f t y 0‖ + ‖f t y ν - f t y 0‖ := norm_add_le _ _
          _ ≤ Bf₀ + 1 := add_le_add h0b hd
      have hG_b : ‖G t y ν‖ ≤ 1 := hGv_y.1.trans (min_le_left _ _)
      rw [show avgFTilde f f_avg U t y ν = -G t y ν + f t (avgPhi U t y ν) ν - f t y ν by
        dsimp [avgFTilde]; rw [hG_def t y ν hν_Ioc.1]; abel]
      exact ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add ((norm_neg _).trans_le hG_b) hfν_Φ)) hfν_y)).trans (by linarith)
    have hb4 : ‖(avgDROp U t y ν).flip (avgFTilde f f_avg U t y ν)‖ ≤ ε / 4 :=
      (hflip_le _).trans <| (mul_le_mul (hDR_le.trans
        (mul_le_mul_of_nonneg_left (hC2_sm.le.trans (min_le_right _ _)) (by norm_num)))
        hft_coarse (norm_nonneg _) (by positivity)).trans_eq (by field_simp [hden_ft.ne']; ring)
    dsimp [avgDFRed]
    exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hb1 hb2))
      ((norm_add_le _ _).trans (add_le_add hb3 hb4)))).trans_eq (by ring)

private lemma stage7d_redF_fderiv_equi (hSetup : AveragingSetup r_dom ν_max f f_avg) {Bavg : ℝ}
    (hr₁_gt : r < r₁) (hr₂_gt : r₁ < r₂) (hr₂_lt : r₂ < r_dom)
    (hBavg : ∀ x ∈ Metric.closedBall 0 r_dom, ‖f_avg x‖ ≤ Bavg)
    (hU_rap : ∀ ν > 0, IsUniformlyRAPOn Set.univ (fun t x ↦ U t x ν))
    (hDU_rap : ∀ ν > 0, IsUniformlyRAPOn Set.univ (fun t x ↦ fderiv ℝ (fun y ↦ U t y ν) x))
    (hD2U_rap : ∀ ν > 0,
      IsUniformlyRAPOn Set.univ (fun t x ↦ fderiv ℝ (fderiv ℝ (fun y ↦ U t y ν)) x))
    (hUt_rap : ∀ ν > 0, IsUniformlyRAPOn Set.univ (fun t x ↦ deriv (fun s ↦ U s x ν) t))
    (hDavg_rap_K₂ : IsUniformlyRAPOn (Metric.closedBall 0 r₂) (fun _ z ↦ fderiv ℝ f_avg z))
    (hDG_rap : ∀ ν ∈ Set.Ioc 0 ν_max,
      IsUniformlyRAPOn (Metric.closedBall 0 r) (fun t x ↦ fderiv ℝ (fun y ↦ G t y ν) x))
    (hM_half : ∀ ν ∈ Set.Ioc 0 ν₀, ∀ t y, ‖avgMOp U t y ν‖ ≤ 1 / 2)
    (hΦ_maps_K : ∀ t, ∀ y ∈ Metric.closedBall 0 r, ∀ ν ∈ Set.Icc 0 ν₀,
      avgPhi U t y ν ∈ Metric.ball 0 r₁)
    (hΦ_maps_K₁ : ∀ t, ∀ y ∈ Metric.closedBall 0 r₁, ∀ ν ∈ Set.Icc 0 ν₀,
      avgPhi U t y ν ∈ Metric.closedBall 0 r₂)
    (hFred_hasFDeriv : ∀ ν ∈ Set.Ioc 0 ν₀, ∀ t, ∀ y ∈ Metric.ball 0 r₁,
      HasFDerivAt (fun z ↦ avgFRed f f_avg U t z ν) (avgDFRed f f_avg G U t y ν) y)
    (hν₀_spec : ∀ ν ∈ Set.Ioc 0 ν₀,
      ξ ν ≤ min ((r₁ - r) / 2) ((r₂ - r₁) / 2) ∧
      C₁ * (ξ ν / a ν) ≤ 1 / 2 ∧
      ν ∈ Set.Icc 0 ν_max) :
    ∀ ν ∈ Set.Icc 0 ν₀, ∀ ε > 0, ∃ δ > 0, ∀ t,
      ∀ x ∈ Metric.ball 0 r, ∀ y ∈ Metric.ball 0 r, ‖x - y‖ ≤ δ →
        ‖fderiv ℝ (fun z ↦ avgFRed f f_avg U t z ν) x -
          fderiv ℝ (fun z ↦ avgFRed f f_avg U t z ν) y‖ ≤ ε := by
  let E := EuclideanSpace ℝ (Fin n); let K : Set E := Metric.closedBall 0 r
  intro ν hν ε hε; by_cases h0 : ν ≤ 0
  · refine ⟨1, zero_lt_one, fun t x _ y _ _ ↦ ?_⟩
    have hf0 : (fun z ↦ avgFRed f f_avg U t z ν) = fun _ ↦ (0 : E) := by
      ext z; simp [avgFRed, h0]
    simp [hf0, hε.le]
  · have hν_Ioc : ν ∈ Set.Ioc 0 ν₀ := ⟨not_le.mp h0, hν.2⟩
    have hν_max : ν ∈ Set.Icc 0 ν_max := (hν₀_spec ν hν_Ioc).2.2
    have hM_rap : IsUniformlyRAPOn Set.univ (fun t y ↦ avgMOp U t y ν) :=
      (hDU_rap ν hν_Ioc.1).const_smul ν
    have hR_K : IsUniformlyRAPOn K (fun t y ↦ avgROp U t y ν) :=
      (hM_rap.comp_lipschitzOnWith (S := Metric.closedBall 0 (1 / 2))
        (fun t y _ ↦ by rw [Metric.mem_closedBall, dist_zero_right]; exact hM_half ν hν_Ioc t y)
        lipschitzOnWith_invOneAdd ⟨2, fun T hT ↦
          norm_invOneAdd_le (by simpa [Metric.mem_closedBall, dist_zero_right] using hT)⟩).mono
        (Set.subset_univ K)
    have hR1_K := hR_K.sub (isUniformlyRAPOn_const_fst uniformContinuous_const.uniformContinuousOn
      ⟨‖(1 : E →L[ℝ] E)‖, fun _ _ ↦ le_rfl⟩)
    have hDM_K : IsUniformlyRAPOn K (fun t y ↦ avgDMOp U t y ν) :=
      ((hD2U_rap ν hν_Ioc.1).const_smul ν).mono (Set.subset_univ K)
    let L_mul := ContinuousLinearMap.mul ℝ (E →L[ℝ] E)
    have hDR_eq : (fun t y ↦ avgDROp U t y ν) =
        fun t y ↦ (-L_mul (avgROp U t y ν) ∘SL L_mul.flip (avgROp U t y ν)).comp
          (avgDMOp U t y ν) := by
      funext t y; ext T v; simp [avgDROp, L_mul]
    have hDR_K : IsUniformlyRAPOn K (fun t y ↦ avgDROp U t y ν) :=
      hDR_eq ▸ ((hR_K.comp_clm L_mul).clm_comp (hR_K.comp_clm L_mul.flip)).neg.clm_comp hDM_K
    have hDfν_K₂ := hSetup.isUniformlyRAPOn_fderiv hν_max hr₂_lt
    have hDG_K := hDG_rap ν ⟨hν_Ioc.1, hν_max.2⟩
    have hid_K : IsUniformlyRAPOn K (fun _ y ↦ y) := isUniformlyRAPOn_const_fst
      uniformContinuous_id.uniformContinuousOn
      ⟨r, fun y hy ↦ by dsimp [K] at hy; rwa [Metric.mem_closedBall, dist_zero_right] at hy⟩
    have hΦ_eq : (fun t y ↦ avgPhi U t y ν) = fun t y ↦ y + ν • U t y ν := by
      funext t y; dsimp [avgPhi]; exact ite_eq_right hν_Ioc.1.ne'
    have hΦ_K : IsUniformlyRAPOn K (fun t y ↦ avgPhi U t y ν) :=
      hΦ_eq ▸ hid_K.add (((hU_rap ν hν_Ioc.1).mono (Set.subset_univ K)).const_smul ν)
    have hDft_K : IsUniformlyRAPOn K (fun t y ↦ avgDFTilde f G U t y ν) :=
      hDG_K.neg.add (((hDfν_K₂.comp_family hΦ_K fun t y hy ↦ hΦ_maps_K₁ t y
        (Metric.closedBall_subset_closedBall hr₁_gt.le hy) ν hν).clm_comp
        ((isUniformlyRAPOn_const_fst uniformContinuous_const.uniformContinuousOn
          ⟨‖(1 : E →L[ℝ] E)‖, fun _ _ ↦ le_rfl⟩).add (hM_rap.mono (Set.subset_univ K)))).sub
        (hDfν_K₂.mono (Metric.closedBall_subset_closedBall (hr₁_gt.trans hr₂_gt).le)))
    have havg_K : IsUniformlyRAPOn K (fun _ y ↦ f_avg y) := isUniformlyRAPOn_const_fst
      (hSetup.uniformContinuousOn_avg.mono (Metric.closedBall_subset_closedBall
        (hr₁_gt.trans (hr₂_gt.trans hr₂_lt)).le))
      ⟨Bavg, fun y hy ↦ hBavg y (Metric.closedBall_subset_closedBall
        (hr₁_gt.trans (hr₂_gt.trans hr₂_lt)).le hy)⟩
    have hft_K : IsUniformlyRAPOn K (fun t y ↦ avgFTilde f f_avg U t y ν) :=
      (((hSetup.rap ν hν_max).comp_family hΦ_K fun t y hy ↦ Metric.ball_subset_closedBall
        (Metric.ball_subset_ball (hr₂_gt.trans hr₂_lt).le (hΦ_maps_K t y hy ν hν))).sub
        ((hUt_rap ν hν_Ioc.1).mono (Set.subset_univ K))).sub havg_K
    have hDFred_K : IsUniformlyRAPOn K (fun t y ↦ avgDFRed f f_avg G U t y ν) :=
      ((hR1_K.clm_comp (hDavg_rap_K₂.mono
        (Metric.closedBall_subset_closedBall (hr₁_gt.trans hr₂_gt).le))).add
        (hDR_K.clm_flip_apply havg_K)).add
        ((hR_K.clm_comp hDft_K).add (hDR_K.clm_flip_apply hft_K))
    rcases hDFred_K.equi_space ε hε with ⟨δ, hδ, heq⟩
    refine ⟨δ, hδ, fun t x hx y hy hxy ↦ ?_⟩
    rw [(hFred_hasFDeriv ν hν_Ioc t x (Metric.ball_subset_ball hr₁_gt.le hx)).fderiv,
      (hFred_hasFDeriv ν hν_Ioc t y (Metric.ball_subset_ball hr₁_gt.le hy)).fderiv]
    exact heq t x (Metric.ball_subset_closedBall hx) y (Metric.ball_subset_closedBall hy) hxy

private lemma stage8_ode_iff
    (hU_smooth : ∀ t, ∀ ν > 0, ContDiff ℝ ∞ (fun x ↦ U t x ν))
    (hUt_hasDeriv : ∀ t x, ∀ ν > 0, HasDerivAt (fun s ↦ U s x ν) (deriv (fun s ↦ U s x ν) t) t)
    (hUt_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) × ℝ ↦
      deriv (fun s ↦ U s p.2.1 p.2.2) p.1) (Set.univ ×ˢ Set.univ ×ˢ Set.Ioi 0))
    (hM_half : ∀ ν ∈ Set.Ioc 0 ν₀, ∀ t y, ‖avgMOp U t y ν‖ ≤ 1 / 2)
    (hΦ_bilip : ∀ t, ∀ ν ∈ Set.Icc 0 ν₀, ∀ y₁ y₂,
      (1 / 2) * ‖y₁ - y₂‖ ≤ ‖avgPhi U t y₁ ν - avgPhi U t y₂ ν‖ ∧
      ‖avgPhi U t y₁ ν - avgPhi U t y₂ ν‖ ≤ (3 / 2) * ‖y₁ - y₂‖) :
    ∀ ν ∈ Set.Icc 0 ν₀, ∀ y : ℝ → EuclideanSpace ℝ (Fin n),
      (∀ t, y t ∈ Metric.closedBall 0 r) →
      ((∀ t, HasDerivAt y (ν • f_avg (y t) + ν • avgFRed f f_avg U t (y t) ν) t) ↔
        (∀ t, HasDerivAt (fun s ↦ avgPhi U s (y s) ν)
          (ν • f t (avgPhi U t (y t) ν) ν) t)) := by
  let E := EuclideanSpace ℝ (Fin n)
  intro ν hν y _; by_cases h0 : ν = 0
  · subst h0; simp [avgPhi]
  · have hν_Ioc : ν ∈ Set.Ioc 0 ν₀ := ⟨lt_of_le_of_ne hν.1 (Ne.symm h0), hν.2⟩
    have halg : ∀ t (z : E), avgROp U t z ν
        (ν • f t (avgPhi U t z ν) ν - ν • deriv (fun s ↦ U s z ν) t) =
        ν • f_avg z + ν • avgFRed f f_avg U t z ν := fun t z ↦ by
      dsimp [avgFRed, avgFTilde]
      rw [ite_eq_right (not_le.mpr hν_Ioc.1), ← smul_sub, map_smul, ← smul_add]
      congr 1
      rw [sub_apply, one_apply_eq_self, map_sub, map_sub, map_sub]
      abel
    have hU_joint : ∀ t (z : E), HasFDerivAt (fun p : ℝ × E ↦ U p.1 p.2 ν)
        ((ContinuousLinearMap.fst ℝ ℝ E).smulRight (deriv (fun s ↦ U s z ν) t) +
          (fderiv ℝ (fun w ↦ U t w ν) z).comp
            (ContinuousLinearMap.snd ℝ ℝ E)) (t, z) := fun t z ↦
      hasFDerivAt_joint_of_partials
        (fun s w ↦ hUt_hasDeriv s w ν hν_Ioc.1)
        ((hUt_cont.comp_continuous (continuous_fst.prodMk
          (continuous_snd.prodMk continuous_const))
          fun _ ↦ ⟨trivial, trivial, hν_Ioc.1⟩).continuousAt)
        (((hU_smooth t ν hν_Ioc.1).differentiable (by simp)).differentiableAt.hasFDerivAt)
    constructor
    · intro hy_deriv t
      have hd_comp := ((hU_joint t (y t)).comp t
        ((hasDerivAt_id t).hasFDerivAt.prodMk (hy_deriv t).hasFDerivAt)).hasDerivAt
      have hd_U : HasDerivAt (fun s ↦ U s (y s) ν)
          (deriv (fun s ↦ U s (y t) ν) t +
            fderiv ℝ (fun w ↦ U t w ν) (y t)
              (ν • f_avg (y t) + ν • avgFRed f f_avg U t (y t) ν)) t :=
        hd_comp.congr_deriv (by simp)
      have hd_Φ : HasDerivAt (fun s ↦ avgPhi U s (y s) ν)
          ((1 + avgMOp U t (y t) ν)
              (ν • f_avg (y t) + ν • avgFRed f f_avg U t (y t) ν) +
            ν • deriv (fun s ↦ U s (y t) ν) t) t := by
        refine (((hy_deriv t).add (hd_U.const_smul ν)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun s ↦ by
            dsimp [avgPhi]; rw [ite_eq_right h0])).congr_deriv ?_
        dsimp [avgMOp]
        rw [smul_add, add_apply, one_apply_eq_self, smul_apply]
        abel
      refine hd_Φ.congr_deriv ?_; rw [← halg t (y t)]
      have hinv_app : (1 + avgMOp U t (y t) ν) (avgROp U t (y t) ν
          (ν • f t (avgPhi U t (y t) ν) ν -
            ν • deriv (fun s ↦ U s (y t) ν) t)) =
          ν • f t (avgPhi U t (y t) ν) ν -
            ν • deriv (fun s ↦ U s (y t) ν) t := by
        dsimp [avgROp]
        have h1 := ContinuousLinearMap.ext_iff.mp
          (mul_invOneAdd (hM_half ν hν_Ioc t (y t)))
          (ν • f t (avgPhi U t (y t) ν) ν - ν • deriv (fun s ↦ U s (y t) ν) t)
        simpa [mul_apply_eq_comp] using h1
      rw [hinv_app]; abel
    · intro hx_deriv t
      let y₀ : E := y t; let w : E := ν • f t (avgPhi U t y₀ ν) ν
      let x_fn : ℝ → E := fun s ↦ avgPhi U s (y s) ν
      have hx_o : (fun h : ℝ ↦ x_fn (t + h) - x_fn t - h • w) =o[nhds 0] id :=
        hasDerivAt_iff_isLittleO_nhds_zero.mp (hx_deriv t)
      have hx_O : (fun h : ℝ ↦ x_fn (t + h) - x_fn t) =O[nhds 0] id := by
        simpa using hx_o.isBigO.add (Asymptotics.IsBigO.of_bound ‖w‖
          (f := fun h : ℝ ↦ h • w) (g := id)
          (Filter.Eventually.of_forall fun h ↦ by
            rw [norm_smul, Real.norm_eq_abs, mul_comm]; simp))
      have hU_O : (fun h : ℝ ↦ U (t + h) y₀ ν - U t y₀ ν) =O[nhds 0] id := by
        have hu_o : (fun h : ℝ ↦ U (t + h) y₀ ν - U t y₀ ν -
            h • deriv (fun s ↦ U s y₀ ν) t) =o[nhds 0] id :=
          hasDerivAt_iff_isLittleO_nhds_zero.mp (hUt_hasDeriv t y₀ ν hν_Ioc.1)
        simpa using hu_o.isBigO.add (Asymptotics.IsBigO.of_bound
          ‖deriv (fun s ↦ U s y₀ ν) t‖
          (f := fun h : ℝ ↦ h • deriv (fun s ↦ U s y₀ ν) t) (g := id)
          (Filter.Eventually.of_forall fun h ↦ by
            rw [norm_smul, Real.norm_eq_abs, mul_comm]; simp))
      have hy_O : (fun h : ℝ ↦ y (t + h) - y₀) =O[nhds 0] id := by
        refine (Asymptotics.IsBigO.of_norm_le fun h ↦ ?_).trans
          ((hx_O.norm_left.const_mul_left 2).add (hU_O.norm_left.const_mul_left (2 * ν)))
        have hanti := (hΦ_bilip (t + h) ν hν (y (t + h)) y₀).1
        rw [show avgPhi U (t + h) (y (t + h)) ν - avgPhi U (t + h) y₀ ν =
            (x_fn (t + h) - x_fn t) - ν • (U (t + h) y₀ ν - U t y₀ ν) by
            dsimp [x_fn, avgPhi, y₀]
            rw [ite_eq_right h0, ite_eq_right h0, ite_eq_right h0, smul_sub]; abel] at hanti
        have hle := norm_sub_le (x_fn (t + h) - x_fn t) (ν • (U (t + h) y₀ ν - U t y₀ ν))
        rw [norm_smul, Real.norm_of_nonneg hν_Ioc.1.le] at hle
        linarith
      let d_fn : ℝ → ℝ × E := fun h ↦ (h, y (t + h) - y₀)
      let p_fn : ℝ → ℝ × E := fun h ↦ (t + h, y (t + h))
      have hd_O : d_fn =O[nhds 0] id := (Asymptotics.isBigO_refl id (nhds 0)).prod_left hy_O
      have hp_O : (fun h : ℝ ↦ p_fn h - (t, y₀)) =O[nhds 0] id :=
        hd_O.congr' (Filter.Eventually.of_forall fun h ↦ by
          ext <;> simp [p_fn, d_fn])
          (Filter.Eventually.of_forall fun _ ↦ rfl)
      have hy0 : Filter.Tendsto (fun h : ℝ ↦ y (t + h) - y₀) (nhds 0) (nhds (0 : E)) := by
        rcases hy_O.bound with ⟨Cy, hCy⟩
        have hy_norm : Filter.Tendsto (fun h : ℝ ↦ Cy * ‖h‖) (nhds 0) (nhds (Cy * 0)) :=
          Filter.Tendsto.const_mul Cy (tendsto_norm_zero (E := ℝ))
        rw [mul_zero] at hy_norm
        exact squeeze_zero_norm' hCy hy_norm
      have hp_tend : Filter.Tendsto p_fn (nhds 0) (nhds (t, y₀)) := by
        have ht_tend : Filter.Tendsto (fun h : ℝ ↦ t + h) (nhds 0) (nhds t) :=
          (continuous_const.add continuous_id).tendsto' 0 t (add_zero t)
        have hy_tend : Filter.Tendsto (fun h : ℝ ↦ y (t + h)) (nhds 0) (nhds y₀) := by
          simpa using (tendsto_const_nhds (x := y₀)).add hy0
        exact ht_tend.prodMk_nhds hy_tend
      have hU_o : (fun h : ℝ ↦ U (t + h) (y (t + h)) ν - U t y₀ ν -
          (h • deriv (fun s ↦ U s y₀ ν) t +
            fderiv ℝ (fun z ↦ U t z ν) y₀ (y (t + h) - y₀))) =o[nhds 0] id :=
        (((hU_joint t y₀).isLittleO.comp_tendsto hp_tend).trans_isBigO hp_O).congr'
          (Filter.Eventually.of_forall fun h ↦ by
            dsimp [Function.comp_def, p_fn]; rw [add_sub_cancel_left]; simp)
          (Filter.Eventually.of_forall fun _ ↦ rfl)
      have hlin_o : (fun h : ℝ ↦ (1 + avgMOp U t y₀ ν) (y (t + h) - y₀) -
          h • (w - ν • deriv (fun s ↦ U s y₀ ν) t)) =o[nhds 0] id :=
        (hx_o.sub (hU_o.const_smul_left ν)).congr' (Filter.Eventually.of_forall fun h ↦ by
          dsimp only
          have hx_diff : x_fn (t + h) - x_fn t =
              (y (t + h) - y₀) + ν • (U (t + h) (y (t + h)) ν - U t y₀ ν) := by
            dsimp [x_fn, avgPhi, y₀]
            rw [ite_eq_right h0, ite_eq_right h0, smul_sub]; abel
          rw [hx_diff]
          dsimp [avgMOp, w]
          rw [add_apply, one_apply_eq_self, smul_apply]
          simp only [smul_add, smul_sub, smul_comm h ν]
          abel_nf)
          (Filter.Eventually.of_forall fun _ ↦ rfl)
      have hy_o : (fun h : ℝ ↦ y (t + h) - y₀ -
          h • avgROp U t y₀ ν (w - ν • deriv (fun s ↦ U s y₀ ν) t)) =o[nhds 0] id :=
        ((avgROp U t y₀ ν).isBigO_comp
          (f := fun h : ℝ ↦ (1 + avgMOp U t y₀ ν) (y (t + h) - y₀) -
            h • (w - ν • deriv (fun s ↦ U s y₀ ν) t))
          (l := nhds 0) |>.trans_isLittleO hlin_o).congr'
          (Filter.Eventually.of_forall fun h ↦ by
            have hinv_y : avgROp U t y₀ ν ((1 + avgMOp U t y₀ ν) (y (t + h) - y₀)) =
                y (t + h) - y₀ := by
              dsimp [avgROp]
              have h1 := ContinuousLinearMap.ext_iff.mp
                (invOneAdd_mul (hM_half ν hν_Ioc t y₀)) (y (t + h) - y₀)
              simpa [mul_apply_eq_comp] using h1
            dsimp only
            rw [map_sub, map_smul, hinv_y])
          (Filter.Eventually.of_forall fun _ ↦ rfl)
      rw [hasDerivAt_iff_isLittleO_nhds_zero, ← halg t y₀]; exact hy_o

end StagedAnalysis

end AveragingTransformHelpers

/-- **Bogolyubov–Mitropolsky averaging transformation for `RAP` differential systems**:
given `AveragingSetup r_dom ν_max f f_avg` and any `0 < r < r_dom`, constructs `ν₀ ∈ (0, ν_max]`,
the mollified exponential-filter transformation `U`, the global bi-Lipschitz inverse coordinate
map `Y_inv`, and the reduced perturbation field `F_red` satisfying `AveragingSetup r ν₀ F_red 0`,
`RAP` preservation, and bidirectional differential-equation equivalence. -/
theorem averaging_transformation {n : ℕ} {r_dom ν_max r : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    {f_avg : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hSetup : AveragingSetup r_dom ν_max f f_avg) (hr_pos : 0 < r) (hr_lt : r < r_dom) :
    ∃ ν₀ ∈ Set.Ioc 0 ν_max,
    ∃ (U Y_inv F_red : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)),
      let G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) :=
        fun t x ν ↦ deriv (fun s ↦ U s x ν) t - f t x ν + f_avg x
      let Φ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) :=
        fun t y ν ↦ if ν = 0 then y else y + ν • U t y ν
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) × ℝ ↦ U p.1 p.2.1 p.2.2)
        (Set.univ ×ˢ Set.univ ×ˢ Set.Ioi 0) ∧
      (∀ ν > 0, IsUniformlyRAPOn (Metric.closedBall 0 r) (fun t x ↦ U t x ν) ∧
        ∀ x ∈ Metric.closedBall 0 r,
          HasErgodicMean (fun t ↦ U t x ν) 0 ∧ IsErgodic (fun t ↦ U t x ν)) ∧
      (∀ t : ℝ, ∀ x : EuclideanSpace ℝ (Fin n), ∀ ν > 0,
        DifferentiableAt ℝ (fun s ↦ U s x ν) t) ∧
      ContinuousOn
        (fun p : ℝ × EuclideanSpace ℝ (Fin n) × ℝ ↦ deriv (fun s ↦ U s p.2.1 p.2.2) p.1)
        (Set.univ ×ˢ Set.univ ×ˢ Set.Ioi 0) ∧
      (∀ t : ℝ, ∀ ν > 0, ContDiff ℝ ∞ (fun x ↦ U t x ν)) ∧
      (∀ ν > 0,
        IsUniformlyRAPOn (Metric.closedBall 0 r) (fun t x ↦ deriv (fun s ↦ U s x ν) t) ∧
        (∀ x ∈ Metric.closedBall 0 r, IsErgodic (fun t ↦ deriv (fun s ↦ U s x ν) t)) ∧
        ∀ k : ℕ,
          IsUniformlyRAPOn (Metric.closedBall 0 r)
            (fun t x ↦ iteratedFDeriv ℝ k (fun y ↦ U t y ν) x) ∧
          ∀ x ∈ Metric.closedBall 0 r,
            IsErgodic (fun t ↦ iteratedFDeriv ℝ k (fun y ↦ U t y ν) x)) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ ν ∈ Set.Ioc 0 ν₀, ν < δ → ∀ t : ℝ,
        ∀ x ∈ Metric.closedBall 0 r,
          ‖ν • U t x ν‖ ≤ ε ∧
          ‖ν • fderiv ℝ (fun y ↦ U t y ν) x‖ ≤ ε ∧
          ‖G t x ν‖ ≤ ε ∧
          ‖fderiv ℝ (fun y ↦ G t y ν) x‖ ≤ ε) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ ν ∈ Set.Icc 0 ν₀, ν < δ → ∀ t : ℝ,
        ∀ y : EuclideanSpace ℝ (Fin n), ‖Φ t y ν - y‖ ≤ ε) ∧
      (∀ t : ℝ, ∀ y ∈ Metric.closedBall 0 r, ∀ ν ∈ Set.Icc 0 ν₀,
        Φ t y ν ∈ Metric.ball 0 r_dom) ∧
      (∀ t : ℝ, ∀ ν ∈ Set.Icc 0 ν₀, ∀ x y : EuclideanSpace ℝ (Fin n),
        Y_inv t (Φ t y ν) ν = y ∧ Φ t (Y_inv t x ν) ν = x) ∧
      (∀ t : ℝ, ∀ ν ∈ Set.Icc 0 ν₀, ∀ y₁ y₂ : EuclideanSpace ℝ (Fin n),
        (1 / 2) * ‖y₁ - y₂‖ ≤ ‖Φ t y₁ ν - Φ t y₂ ν‖ ∧
        ‖Φ t y₁ ν - Φ t y₂ ν‖ ≤ (3 / 2) * ‖y₁ - y₂‖) ∧
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) × ℝ ↦ Φ p.1 p.2.1 p.2.2)
        (Set.univ ×ˢ Set.univ ×ˢ Set.Icc 0 ν₀) ∧
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) × ℝ ↦ Y_inv p.1 p.2.1 p.2.2)
        (Set.univ ×ˢ Set.univ ×ˢ Set.Icc 0 ν₀) ∧
      (∀ ν ∈ Set.Icc 0 ν₀, ∀ y : ℝ → EuclideanSpace ℝ (Fin n),
        IsRemotelyAlmostPeriodic y ↔ IsRemotelyAlmostPeriodic (fun t ↦ Φ t (y t) ν)) ∧
      AveragingSetup r ν₀ F_red (fun _ ↦ 0) ∧
      (∀ t : ℝ, ∀ y ∈ Metric.closedBall 0 r, F_red t y 0 = 0) ∧
      (∀ ν ∈ Set.Icc 0 ν₀, ∀ y : ℝ → EuclideanSpace ℝ (Fin n),
        (∀ t : ℝ, y t ∈ Metric.closedBall 0 r) →
        ((∀ t : ℝ, HasDerivAt y (ν • f_avg (y t) + ν • F_red t (y t) ν) t) ↔
          (∀ t : ℝ, HasDerivAt (fun s ↦ Φ s (y s) ν) (ν • f t (Φ t (y t) ν) ν) t))) := by
  let K : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 r
  let r₁ : ℝ := (r + r_dom) / 2; let r₂ : ℝ := (r₁ + r_dom) / 2
  have hr₁_gt : r < r₁ := by dsimp [r₁]; linarith
  have hr₂_gt : r₁ < r₂ := by dsimp [r₁, r₂]; linarith
  have hr₂_lt : r₂ < r_dom := by dsimp [r₁, r₂]; linarith
  rcases hSetup.exists_nonneg_bound hSetup.zero_mem_Icc with ⟨Bf₀, hBf₀0, hBf₀⟩
  rcases hSetup.exists_nonneg_bound_avg with ⟨Bavg, hBavg0, hBavg⟩
  have hDavg_cont_K₂ : ContinuousOn (fderiv ℝ f_avg) (Metric.closedBall 0 r₂) :=
    hSetup.hasFDerivAt_and_ergodicMean_avg.1.mono (Metric.closedBall_subset_ball hr₂_lt)
  rcases (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) r₂).exists_bound_of_continuousOn
    hDavg_cont_K₂ with ⟨BDavg, hBDavg⟩
  have hDavg_rap_K₂ : IsUniformlyRAPOn (Metric.closedBall 0 r₂) (fun _ z ↦ fderiv ℝ f_avg z) :=
    isUniformlyRAPOn_const_fst
      ((isCompact_closedBall 0 r₂).uniformContinuousOn_of_continuous hDavg_cont_K₂) ⟨BDavg, hBDavg⟩
  rcases averaging_field_exists hSetup hr_pos hr_lt with
    ⟨U, G, ξ, a, C₁, C₂, _, _, _, _, hξ_lim, _, _, _, hξ_div_a, hξ_div_a2,
      hU_cont, hU_smooth, hU_iter, hU_rap, hU_erg, hνU_le, hνDU_le, hνD2U_le,
      hDU_cont, hDU_rap, hD2U_rap, hUt_hasDeriv, hUt_cont, hUt_rap_erg,
      hG_def, hG_hasFDeriv, hDG_rap, hG_vanish⟩
  rcases stage5_choose_nu0 (C₁ := C₁) hSetup hr₁_gt hr₂_gt hξ_lim hξ_div_a with
    ⟨ν₀, hν₀_mem, hν₀_spec⟩
  rcases stage6a_phi_bilip_and_maps hr₁_gt hr₂_gt hξ_lim hU_cont hU_smooth hνU_le hνDU_le
      hν₀_spec with
    ⟨hM_half, hνU_lip, hΦ_bilip, hΦ_sub_id, hΦ_cont, hΦ_maps_K, hΦ_maps_K₁⟩
  rcases stage6b_inverse_and_rap hU_rap hνU_le hνU_lip hΦ_bilip hΦ_cont with
    ⟨Y_inv, hY_inv_id, hY_inv_cont, hΦ_rap_iff⟩
  rcases stage7a_redF_basic hSetup hr_lt hr₁_gt hr₂_gt hr₂_lt hBavg0 hBavg hξ_lim hξ_div_a
      hU_rap hνU_le hνDU_le hDU_cont hDU_rap hUt_cont (fun ν hν ↦ (hUt_rap_erg ν hν).1)
      hG_def hG_vanish hM_half hΦ_cont hΦ_maps_K hν₀_spec with
    ⟨hFred_zero, hFred_tendsto, hFred_cont, hFred_rap⟩
  have hFred_hasFDeriv := stage7b_redF_hasFDeriv hSetup hr₂_gt hr₂_lt hU_smooth
    hG_def hG_hasFDeriv hM_half hΦ_maps_K₁ hν₀_spec
  have hFred_diff_on : ∀ t, ∀ ν ∈ Set.Icc 0 ν₀, ∀ y ∈ Metric.ball 0 r,
      DifferentiableAt ℝ (fun z ↦ avgFRed f f_avg U t z ν) y := fun t ν hν y hy ↦ by
    by_cases h0 : ν ≤ 0
    · exact (differentiableAt_const (0 : EuclideanSpace ℝ (Fin n))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z ↦ by simp [avgFRed, h0])
    · exact (hFred_hasFDeriv ν ⟨not_le.mp h0, hν.2⟩ t y
        (Metric.ball_subset_ball hr₁_gt.le hy)).differentiableAt
  have hFred_tendsto_fderiv := stage7c_redF_tendsto_fderiv hSetup hr₁_gt hr₂_gt hr₂_lt hBf₀0 hBavg0
    hBf₀ hBavg hξ_lim hξ_div_a hξ_div_a2 hνU_le hνDU_le hνD2U_le hBDavg
    hG_def hG_vanish hM_half hΦ_maps_K₁ hFred_hasFDeriv hν₀_spec
  have hFred_equi := stage7d_redF_fderiv_equi hSetup hr₁_gt hr₂_gt hr₂_lt hBavg hU_rap
    hDU_rap hD2U_rap (fun ν hν ↦ (hUt_rap_erg ν hν).1) hDavg_rap_K₂ hDG_rap
    hM_half hΦ_maps_K hΦ_maps_K₁ hFred_hasFDeriv hν₀_spec
  have hFred_setup : AveragingSetup r ν₀ (avgFRed f f_avg U) (fun _ ↦ 0) :=
    { r_pos := hr_pos, ν_pos := hν₀_mem.1, cont := hFred_cont, rap := hFred_rap,
      diff_on := hFred_diff_on, fderiv_equi := hFred_equi, tendsto_f := hFred_tendsto,
      tendsto_fderiv := hFred_tendsto_fderiv,
      mean := fun ε hε ↦ ⟨1, zero_lt_one, fun T _ s y _ ↦ by simp [hFred_zero, hε.le]⟩ }
  have hball_sub : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₁ ⊆ Metric.ball 0 r_dom :=
    Metric.ball_subset_ball (hr₂_gt.trans hr₂_lt).le
  refine ⟨ν₀, hν₀_mem, U, Y_inv, avgFRed f f_avg U, hU_cont, ?_,
    fun t x ν hν ↦ (hUt_hasDeriv t x ν hν).differentiableAt, hUt_cont, hU_smooth, ?_, ?_,
    hΦ_sub_id, fun t y hy ν hν ↦ hball_sub (hΦ_maps_K t y hy ν hν),
    hY_inv_id, hΦ_bilip, hΦ_cont, hY_inv_cont, hΦ_rap_iff, hFred_setup,
    fun t y _ ↦ hFred_zero t y,
    stage8_ode_iff hU_smooth hUt_hasDeriv hUt_cont hM_half hΦ_bilip⟩
  · intro ν hν
    exact ⟨(hU_rap ν hν).mono (Set.subset_univ K),
      fun x _ ↦ ⟨hU_erg ν hν x, ⟨0, hU_erg ν hν x⟩⟩⟩
  · intro ν hν
    refine ⟨(hUt_rap_erg ν hν).1.mono (Set.subset_univ K),
      fun x _ ↦ ⟨0, (hUt_rap_erg ν hν).2 x⟩, fun k ↦ ?_⟩
    exact ⟨(hU_iter ν hν k).1.mono (Set.subset_univ K),
      fun x _ ↦ ⟨0, (hU_iter ν hν k).2 x⟩⟩
  · intro ε hε
    rcases hG_vanish ε hε with ⟨δ₁, hδ₁, hGv⟩
    have hC1_tend : Filter.Tendsto (fun ν ↦ C₁ * (ξ ν / a ν))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using hξ_div_a.const_mul C₁
    have hξ_ev := (hξ_lim.eventually (gt_mem_nhds hε)).and
      (hC1_tend.eventually (gt_mem_nhds hε))
    rcases Metric.mem_nhdsWithin_iff.mp hξ_ev with ⟨δ₂, hδ₂, hb⟩
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ν hν hν_lt t x hx ↦ ?_⟩
    rcases hb ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hν.1]
                  exact hν_lt.trans_le (min_le_right _ _), hν.1⟩ with ⟨h1, h2⟩
    rcases hGv ν hν.1 (hν.2.trans hν₀_mem.2) (hν_lt.trans_le (min_le_left _ _)) t x
      (Metric.closedBall_subset_ball hr₁_gt hx) with ⟨h3, h4⟩
    have hG_eq : (fun y ↦ deriv (fun s ↦ U s y ν) t - f t y ν + f_avg y) = fun y ↦ G t y ν := by
      funext y; exact (hG_def t y ν hν.1).symm
    dsimp only; rw [← hG_def t x ν hν.1, hG_eq]
    exact ⟨(hνU_le ν hν.1 t x).trans h1.le, (hνDU_le ν hν.1 t x).trans h2.le, h3, h4⟩

end Papers.arxiv_2509_11069
