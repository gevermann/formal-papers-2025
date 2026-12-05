/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Young-Pil Choi, Chiara Cicolani, Cristina
   Pignotti, "Time-delayed opinion dynamics with leader-follower interactions: consensus,
   stability, and mean-field limits", arXiv:2508.08157, https://arxiv.org/abs/2508.08157, DOI:
   https://doi.org/10.4310/CMS.260326190826. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_08157.MeanFieldSolver

import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Complete

/-!
# Global Existence and Uniqueness for the Time-Delayed Mean-Field Models

Establishes global-in-time existence, uniqueness, uniform compact support, `W_∞`-continuity,
characteristic pushforward representations, and empirical particle solutions for both mean-field
regimes of arXiv:2508.08157 on `EuclideanSpace ℝ (Fin d)` (Section 1, `\eqref{pde1}`,
`\eqref{pde2}`, Theorem `\ref{1.7}` / `\eqref{pushf}`), built on
`Papers.«arxiv-2508.08157».MeanFieldSolver`.

## Main declarations

* `exists_global_caseOneSol`, `exists_caseOneSol`,
  `eqOn_of_isCaseOneSol`.
* `exists_global_caseTwoSol`, `exists_caseTwoSol`,
  `eqOn_of_isCaseTwoSol`.
* `isCaseOneSol_empiricalMeasureOfFintype`,
  `isCaseTwoSol_empiricalMeasureOfFintype`.
* Re-exported via `public import Papers.«arxiv-2508.08157».MeanFieldSolver`:
  `caseOneVel_lipschitz_and_bounded`, `exists_caseOneVel_lipschitz_and_bounded`,
  `caseTwoVel_lipschitz_and_bounded`, `exists_caseTwoVel_lipschitz_and_bounded`.

## Source correspondence

* Section 1 (`\label{sec1}`): `\eqref{pde1}`, `\eqref{flux1}`, `\eqref{pde2}`, `\eqref{init2}`,
  `\eqref{flux2}`, `\eqref{flux3}`, Definition `\ref{solution}`, Theorem `\ref{1.7}`
  (`\eqref{pushf}`).
* Section 3 (`\label{sec3}`): Lemma `\ref{lip}`, Lemma `\ref{lip2}`, Case (i) and Case (ii)
  well-posedness proofs.

## Formalization Notes

None in this module.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2508_08157

open Filter Function MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal
open TauCeti.Probability (empiricalMeasureOfFintype)

private abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev Prob (d : ℕ) := ProbabilityMeasure (Vec d)

/-! ### 1. Global and Finite-Horizon Existence and Uniqueness (Theorem `\ref{1.7}`) -/

section WellPosedness

/-- Global-in-time existence for the hybrid mean-field system: constructs global trajectories
`(y, ν)` and a characteristic flow `X` preserving `closedBall 0 R₀` with
`R₀ = max (supportWindowRadius g [-τ₂, 0]) (leaderInitRadius τ₁ y₀)`. -/
theorem exists_global_caseOneSol {d m : ℕ}
    {ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Lψ Lφ Lρ : ℝ≥0}
    {τ₁ τ₂ : ℝ} {y₀ : Fin m → ℝ → EuclideanSpace ℝ (Fin d)}
    {g : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hψ : IsLipWeightKernel ψ Lψ) (hφ : IsLipWeightKernel φ Lφ) (hρ : IsLipWeightKernel ρ Lρ)
    (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂)
    (hy₀ : ∀ i, ContinuousOn (y₀ i) (Icc (-τ₁) 0))
    (hg : IsNarrowBoundedContOn g (Icc (-τ₂) 0)) :
    let R₀ : ℝ :=
      max (supportWindowRadius (fun s ↦ (g s : Measure (EuclideanSpace ℝ (Fin d)))) (Icc (-τ₂) 0))
        (leaderInitRadius τ₁ y₀)
    ∃ (y : Fin m → ℝ → EuclideanSpace ℝ (Fin d))
      (ν : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
      (X : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      (∀ t ≥ 0, (ν t : Measure (EuclideanSpace ℝ (Fin d)))
        (closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀)ᶜ = 0) ∧
      ∀ T > 0,
        IsCaseOneSol ψ φ ρ τ₁ τ₂ y₀ g T y ν ∧ (∀ i, ContDiffOn ℝ 1 (y i) (Ico 0 T)) ∧
        IsWInftyContinuousOn ν (Ico 0 T) ∧ IsUniformCompactSupport ν (Ico (-τ₂) T) ∧
        IsCharacteristicFlow (caseOneVel φ ρ τ₁ τ₂ y fun s ↦ (ν s : Measure _)) T X ∧
        ∀ t ∈ Ico 0 T, (ν t : Measure (EuclideanSpace ℝ (Fin d))) =
          (ν 0 : Measure (EuclideanSpace ℝ (Fin d))).map (X t) := by
  dsimp only
  let R₀ : ℝ := max (supportWindowRadius (fun s ↦ (g s : Measure (Vec d))) (Icc (-τ₂) 0))
    (leaderInitRadius τ₁ y₀)
  have hR₀ : 0 ≤ R₀ := le_max_of_le_left (supportWindowRadius_nonneg _ _)
  obtain ⟨y, hy_all⟩ := exists_global_isLeaderSolOn hψ hτ₁ hy₀
  have hy_cont : ∀ j, ContinuousOn (y j) (Ici (-τ₁)) := fun j t ht ↦ by
    refine ((hy_all (max t 0 + 1) (by linarith [le_max_right t 0])).1 j t
      ⟨ht, by linarith [le_max_left t 0]⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (show t < max t 0 + 1 by
      linarith [le_max_left t 0])), self_mem_nhdsWithin] with s h1 h2; exact ⟨h2, h1⟩
  have hy_bd : ∀ j, ∀ t ≥ -τ₁, ‖y j t‖ ≤ R₀ := fun j t ht ↦
    (norm_le_leaderInitRadius_of_isLeaderSolOn hψ.isWeightKernel hτ₁ hy₀
      (hy_all (max t 0 + 1) (by linarith [le_max_right t 0])) j t
      ⟨ht, by linarith [le_max_left t 0]⟩).trans (le_max_right _ _)
  let F (t : ℝ) (x : Vec d) : Vec d :=
    ((m : ℝ)⁻¹) • ∑ j : Fin m, ρ x (y j (t - τ₁)) • (y j (t - τ₁) - x)
  obtain ⟨ν, X, hν_init, _, hν_ball, hν_Winf, hν_sol⟩ := exists_global_delayedContinuitySol hφ
    hτ₂ hR₀ hg.continuousOn (fun s hs ↦ measure_mono_null
      (compl_subset_compl.2 (closedBall_subset_closedBall (le_max_left _ _)))
      (compl_closedBall_supportWindowRadius hg.isUniformCompactSupport hs)) (F := F)
    (continuousOn_avg_kernel hρ.isWeightKernel.continuous fun j ↦ (hy_cont j).comp
      (continuous_fst.sub continuous_const).continuousOn
      fun _ hq ↦ by simp only [mem_Ici]; linarith [mem_Ici.1 hq.1])
    (fun M hM ↦ ⟨kernelLipNN ρ Lρ (hR₀.trans hM) hR₀, fun t ht x hx _ _ ↦
      norm_avg_kernel_sub_le hρ (hR₀.trans hM) hR₀ (fun j ↦ hy_bd j (t - τ₁) (by linarith))
        (mem_closedBall_zero_iff.1 hx)⟩)
    (fun M hM ↦ ⟨kernelInfNorm ρ * (R₀ + M), fun t ht x hx ↦
      norm_avg_le_of_forall (mul_nonneg (kernelInfNorm_nonneg ρ) (add_nonneg hR₀ (hR₀.trans hM)))
        fun j ↦ norm_kernelInteraction_le hρ.isWeightKernel (mem_closedBall_zero_iff.1 hx)
          (hy_bd j (t - τ₁) (by linarith))⟩)
    (fun M hM t ht x hx ↦ by
      dsimp only [F]; rw [real_inner_smul_left, sum_inner]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (Nat.cast_nonneg _))
        (Finset.sum_nonpos fun j _ ↦ by
          rw [real_inner_smul_left]
          exact mul_nonpos_of_nonneg_of_nonpos (hρ.isWeightKernel.pos _ _).le
            (inner_sub_radialRetract_nonpos (hR₀.trans hM) hx
              ((hy_bd j (t - τ₁) (by linarith)).trans hM))))
  refine ⟨y, ν, X, fun t ht ↦ hν_ball t ((neg_nonpos.2 hτ₂).trans ht), fun T hT ↦ ?_⟩
  obtain ⟨hmeas, hchar, hpush⟩ := hν_sol T hT
  rw [show (fun t x ↦ (∫ z, φ x z • (z - x) ∂(ν (t - τ₂) : Measure _)) + F t x) =
      caseOneVel φ ρ τ₁ τ₂ y fun s ↦ (ν s : Measure _) from
    funext fun t ↦ funext fun x ↦
      (caseOneVel_def φ ρ τ₁ τ₂ y (fun s ↦ (ν s : Measure _)) t x).symm] at hmeas hchar
  exact ⟨(isCaseOneSol_iff ..).2 ⟨hy_all T hT.le, hmeas, hν_init⟩,
    contDiffOn_of_isLeaderSolOn hψ.isWeightKernel.continuous hτ₁ (hy_all T hT.le),
    hν_Winf.mono Ico_subset_Ici_self, ⟨R₀, hR₀, fun t ht ↦ hν_ball t ht.1⟩, hchar, hpush⟩

/-- Finite-horizon `[0, T)` existence and characteristic pushforward representation for the hybrid
mean-field system from `W_∞`-continuous follower initial history on `[-τ₂, 0]`. -/
theorem exists_caseOneSol {d m : ℕ}
    {ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Lψ Lφ Lρ : ℝ≥0}
    {τ₁ τ₂ T : ℝ} {y₀ : Fin m → ℝ → EuclideanSpace ℝ (Fin d)}
    {g : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hψ : IsLipWeightKernel ψ Lψ) (hφ : IsLipWeightKernel φ Lφ) (hρ : IsLipWeightKernel ρ Lρ)
    (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) (hT : 0 < T)
    (hy₀ : ∀ i, ContinuousOn (y₀ i) (Icc (-τ₁) 0))
    (hg : IsWInftyContinuousOn g (Icc (-τ₂) 0)) :
    ∃ (y : Fin m → ℝ → EuclideanSpace ℝ (Fin d))
      (ν : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
      (X : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      IsCaseOneSol ψ φ ρ τ₁ τ₂ y₀ g T y ν ∧ (∀ i, ContDiffOn ℝ 1 (y i) (Ico 0 T)) ∧
      IsWInftyContinuousOn ν (Ico 0 T) ∧ IsUniformCompactSupport ν (Ico (-τ₂) T) ∧
      IsCharacteristicFlow (caseOneVel φ ρ τ₁ τ₂ y fun s ↦ (ν s : Measure _)) T X ∧
      ∀ t ∈ Ico 0 T, (ν t : Measure (EuclideanSpace ℝ (Fin d))) =
        (ν 0 : Measure (EuclideanSpace ℝ (Fin d))).map (X t) := by
  obtain ⟨y, ν, X, _, hall⟩ := exists_global_caseOneSol hψ hφ hρ hτ₁ hτ₂ hy₀
    (hg.isNarrowBoundedContOn_of_isCompact isCompact_Icc)
  exact ⟨y, ν, X, hall T hT⟩

/-- Uniqueness for the hybrid mean-field system: any two uniformly compactly supported solutions
with continuous follower history `g` agree on `[-τ₁, T)` and `[-τ₂, T)`. -/
theorem eqOn_of_isCaseOneSol {d m : ℕ}
    {ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Lψ Lφ Lρ : ℝ≥0}
    {τ₁ τ₂ T : ℝ} {y₀ y₁ y₂ : Fin m → ℝ → EuclideanSpace ℝ (Fin d)}
    {g ν₁ ν₂ : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hψ : IsLipWeightKernel ψ Lψ) (hφ : IsLipWeightKernel φ Lφ) (hρ : IsLipWeightKernel ρ Lρ)
    (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) (hg : ContinuousOn g (Icc (-τ₂) 0))
    (hsol₁ : IsCaseOneSol ψ φ ρ τ₁ τ₂ y₀ g T y₁ ν₁)
    (hsol₂ : IsCaseOneSol ψ φ ρ τ₁ τ₂ y₀ g T y₂ ν₂)
    (hsupp₁ : IsUniformCompactSupport ν₁ (Ico (-τ₂) T))
    (hsupp₂ : IsUniformCompactSupport ν₂ (Ico (-τ₂) T)) :
    (∀ i, EqOn (y₁ i) (y₂ i) (Ico (-τ₁) T)) ∧ EqOn ν₁ ν₂ (Ico (-τ₂) T) := by
  have hy_eq := eqOn_of_isLeaderSolOn hψ hτ₁ hsol₁.1 hsol₂.1; refine ⟨hy_eq, ?_⟩
  rcases le_or_gt T 0 with hT | hT
  · exact fun t ht ↦ (hsol₁.2.2 t ⟨ht.1, ht.2.le.trans hT⟩).trans
      (hsol₂.2.2 t ⟨ht.1, ht.2.le.trans hT⟩).symm
  have hy₁_bd := norm_le_leaderInitRadius_of_isLeaderSolOn hψ.isWeightKernel hτ₁ (fun j ↦
    ((hsol₁.1.1 j).mono (Icc_subset_Ico_right hT)).congr fun s hs ↦ (hsol₁.1.2.2 j s hs).symm)
    hsol₁.1
  let C₀ : ℝ := leaderInitRadius τ₁ y₀; have hC₀ : 0 ≤ C₀ := leaderInitRadius_nonneg τ₁ y₀
  exact eqOn_delayedContinuitySol hφ hτ₂ hg
    (isMeasureContinuitySol_congr_vel hsol₁.2.1 fun t _ x ↦ caseOneVel_def φ ρ τ₁ τ₂ y₁ _ t x)
    (isMeasureContinuitySol_congr_vel hsol₂.2.1 fun t ht x ↦ by
      rw [caseOneVel_def]; congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hy_eq j ⟨by linarith [ht.1], by linarith [ht.2]⟩])
    hsol₁.2.2 hsol₂.2.2 hsupp₁ hsupp₂
    (continuousOn_avg_kernel hρ.isWeightKernel.continuous fun j ↦ (hsol₁.1.1 j).comp
      (continuous_fst.sub continuous_const).continuousOn
      fun _ hq ↦ ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩)
    (fun R hR b hb ↦ ⟨kernelLipNN ρ Lρ hR hC₀, fun t ht x hx _ _ ↦
      norm_avg_kernel_sub_le hρ hR hC₀
        (fun j ↦ hy₁_bd j (t - τ₁) ⟨by linarith [ht.1], by linarith [ht.2, hb.2]⟩)
        (mem_closedBall_zero_iff.1 hx)⟩)
    (fun R hR b hb ↦ ⟨kernelInfNorm ρ * (C₀ + R), fun t ht x hx ↦
      norm_avg_le_of_forall (mul_nonneg (kernelInfNorm_nonneg ρ) (add_nonneg hC₀ hR)) fun j ↦
        norm_kernelInteraction_le hρ.isWeightKernel (mem_closedBall_zero_iff.1 hx)
          (hy₁_bd j (t - τ₁) ⟨by linarith [ht.1], by linarith [ht.2, hb.2]⟩)⟩)

/-- Global-in-time existence for the macroscopic mean-field system: constructs global measure
curves `(μ, ν)` and characteristic flows `(X, Z)` preserving `closedBall 0 R₁` and
`closedBall 0 R₂`. -/
theorem exists_global_caseTwoSol {d : ℕ}
    {ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Lψ Lφ Lρ : ℝ≥0}
    {τ₁ τ₂ : ℝ} {f g : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hψ : IsLipWeightKernel ψ Lψ) (hφ : IsLipWeightKernel φ Lφ) (hρ : IsLipWeightKernel ρ Lρ)
    (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂)
    (hf : IsNarrowBoundedContOn f (Icc (-τ₁) 0))
    (hg : IsNarrowBoundedContOn g (Icc (-τ₂) 0)) :
    let R₁ : ℝ :=
      supportWindowRadius (fun s ↦ (f s : Measure (EuclideanSpace ℝ (Fin d)))) (Icc (-τ₁) 0)
    let R₂ : ℝ :=
      max R₁ (supportWindowRadius (fun s ↦ (g s : Measure (EuclideanSpace ℝ (Fin d))))
        (Icc (-τ₂) 0))
    ∃ (μ ν : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
      (X Z : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      (∀ t ≥ -τ₁, (μ t : Measure (EuclideanSpace ℝ (Fin d)))
        (closedBall (0 : EuclideanSpace ℝ (Fin d)) R₁)ᶜ = 0) ∧
      (∀ t ≥ -τ₂, (ν t : Measure (EuclideanSpace ℝ (Fin d)))
        (closedBall (0 : EuclideanSpace ℝ (Fin d)) R₂)ᶜ = 0) ∧
      ∀ T > 0,
        IsCaseTwoSol ψ φ ρ τ₁ τ₂ f g T μ ν ∧
        IsWInftyContinuousOn μ (Ico 0 T) ∧ IsWInftyContinuousOn ν (Ico 0 T) ∧
        IsUniformCompactSupport μ (Ico (-τ₁) T) ∧ IsUniformCompactSupport ν (Ico (-τ₂) T) ∧
        IsCharacteristicFlow (caseTwoLeaderVel ψ τ₁ fun s ↦ (μ s : Measure _)) T X ∧
        IsCharacteristicFlow
          (caseTwoFollowerVel φ ρ τ₁ τ₂ (fun s ↦ (μ s : Measure _)) fun s ↦ (ν s : Measure _))
          T Z ∧
        (∀ t ∈ Ico 0 T, (μ t : Measure (EuclideanSpace ℝ (Fin d))) =
          (μ 0 : Measure (EuclideanSpace ℝ (Fin d))).map (X t)) ∧
        ∀ t ∈ Ico 0 T, (ν t : Measure (EuclideanSpace ℝ (Fin d))) =
          (ν 0 : Measure (EuclideanSpace ℝ (Fin d))).map (Z t) := by
  dsimp only
  let R₁ : ℝ := supportWindowRadius (fun s ↦ (f s : Measure (Vec d))) (Icc (-τ₁) 0)
  let R₂ : ℝ := max R₁ (supportWindowRadius (fun s ↦ (g s : Measure (Vec d))) (Icc (-τ₂) 0))
  have hR₁ : 0 ≤ R₁ := supportWindowRadius_nonneg _ _
  have hR₁₂ : R₁ ≤ R₂ := le_max_left _ _; have hR₂ : 0 ≤ R₂ := hR₁.trans hR₁₂
  obtain ⟨μ, X, hμ_init, hμ_cont, hμ_ball, hμ_Winf, hμ_sol⟩ := exists_global_delayedContinuitySol
    hψ hτ₁ hR₁ hf.continuousOn
    (fun s hs ↦ compl_closedBall_supportWindowRadius hf.isUniformCompactSupport hs)
    (F := fun _ _ ↦ 0) continuousOn_const
    (fun _ _ ↦ ⟨0, fun _ _ _ _ _ _ ↦ by simp⟩) (fun _ _ ↦ ⟨0, fun _ _ _ _ ↦ by simp⟩)
    (fun _ _ _ _ _ _ ↦ by simp)
  let F₂ (t : ℝ) (x : Vec d) : Vec d := ∫ z, ρ x z • (z - x) ∂(μ (t - τ₁) : Measure _)
  obtain ⟨ν, Z, hν_init, _, hν_ball, hν_Winf, hν_sol⟩ := exists_global_delayedContinuitySol
    hφ hτ₂ hR₂ hg.continuousOn (fun s hs ↦ measure_mono_null
      (compl_subset_compl.2 (closedBall_subset_closedBall (le_max_right _ _)))
      (compl_closedBall_supportWindowRadius hg.isUniformCompactSupport hs)) (F := F₂)
    (continuousOn_kernelIntegral hρ ⟨hμ_cont.comp (continuous_id.sub continuous_const).continuousOn
        fun t ht ↦ by simp only [mem_Ici]; linarith [mem_Ici.1 ht],
      R₁, hR₁, fun t ht ↦ hμ_ball (t - τ₁) (by linarith [mem_Ici.1 ht])⟩)
    (fun M hM ↦ ⟨kernelLipNN ρ Lρ (hR₂.trans hM) hR₁, fun t ht x hx x' hx' ↦
      norm_kernelIntegral_sub_le hρ (hμ_ball (t - τ₁) (by linarith))
        (mem_closedBall_zero_iff.1 hx) (mem_closedBall_zero_iff.1 hx')⟩)
    (fun M hM ↦ ⟨kernelInfNorm ρ * (R₁ + M), fun t ht x hx ↦
      norm_kernelIntegral_le hρ.isWeightKernel (hμ_ball (t - τ₁) (by linarith))
        (mem_closedBall_zero_iff.1 hx)⟩)
    (fun M hM t ht x hx ↦ by
      dsimp only [F₂]; rw [← integral_retractKernel_eq (hμ_ball (t - τ₁) (by linarith))]
      exact inner_retractKernelIntegral_nonpos hρ.isWeightKernel (hR₂.trans hM) hR₁
        (hR₁₂.trans hM) hx _)
  refine ⟨μ, ν, X, Z, hμ_ball, hν_ball, fun T hT ↦ ?_⟩
  obtain ⟨hμ_m, hμ_c, hμ_p⟩ := hμ_sol T hT; obtain ⟨hν_m, hν_c, hν_p⟩ := hν_sol T hT
  rw [show (fun t x ↦ (∫ z, ψ x z • (z - x) ∂(μ (t - τ₁) : Measure _)) + 0) =
      caseTwoLeaderVel ψ τ₁ fun s ↦ (μ s : Measure _) from
    funext fun t ↦ funext fun x ↦ by rw [add_zero, caseTwoLeaderVel_def]] at hμ_m hμ_c
  rw [show (fun t x ↦ (∫ z, φ x z • (z - x) ∂(ν (t - τ₂) : Measure _)) + F₂ t x) =
      caseTwoFollowerVel φ ρ τ₁ τ₂ (fun s ↦ (μ s : Measure _)) fun s ↦ (ν s : Measure _) from
    funext fun t ↦ funext fun x ↦
      (caseTwoFollowerVel_def φ ρ τ₁ τ₂ (fun s ↦ (μ s : Measure _)) (fun s ↦ (ν s : Measure _))
        t x).symm] at hν_m hν_c
  exact ⟨(isCaseTwoSol_iff ..).2 ⟨hμ_m, hν_m, hμ_init, hν_init⟩,
    hμ_Winf.mono Ico_subset_Ici_self, hν_Winf.mono Ico_subset_Ici_self,
    ⟨R₁, hR₁, fun t ht ↦ hμ_ball t ht.1⟩, ⟨R₂, hR₂, fun t ht ↦ hν_ball t ht.1⟩,
    hμ_c, hν_c, hμ_p, hν_p⟩

/-- Finite-horizon `[0, T)` existence and characteristic pushforward representation for the
macroscopic mean-field system from `W_∞`-continuous initial histories on `[-τ₁, 0]` and
`[-τ₂, 0]`. -/
theorem exists_caseTwoSol {d : ℕ}
    {ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Lψ Lφ Lρ : ℝ≥0}
    {τ₁ τ₂ T : ℝ} {f g : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hψ : IsLipWeightKernel ψ Lψ) (hφ : IsLipWeightKernel φ Lφ) (hρ : IsLipWeightKernel ρ Lρ)
    (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) (hT : 0 < T)
    (hf : IsWInftyContinuousOn f (Icc (-τ₁) 0)) (hg : IsWInftyContinuousOn g (Icc (-τ₂) 0)) :
    ∃ (μ ν : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
      (X Z : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      IsCaseTwoSol ψ φ ρ τ₁ τ₂ f g T μ ν ∧
      IsWInftyContinuousOn μ (Ico 0 T) ∧ IsWInftyContinuousOn ν (Ico 0 T) ∧
      IsUniformCompactSupport μ (Ico (-τ₁) T) ∧ IsUniformCompactSupport ν (Ico (-τ₂) T) ∧
      IsCharacteristicFlow (caseTwoLeaderVel ψ τ₁ fun s ↦ (μ s : Measure _)) T X ∧
      IsCharacteristicFlow
        (caseTwoFollowerVel φ ρ τ₁ τ₂ (fun s ↦ (μ s : Measure _)) fun s ↦ (ν s : Measure _)) T Z ∧
      (∀ t ∈ Ico 0 T, (μ t : Measure (EuclideanSpace ℝ (Fin d))) =
        (μ 0 : Measure (EuclideanSpace ℝ (Fin d))).map (X t)) ∧
      ∀ t ∈ Ico 0 T, (ν t : Measure (EuclideanSpace ℝ (Fin d))) =
        (ν 0 : Measure (EuclideanSpace ℝ (Fin d))).map (Z t) := by
  obtain ⟨μ, ν, X, Z, _, _, hall⟩ := exists_global_caseTwoSol hψ hφ hρ hτ₁ hτ₂
    (hf.isNarrowBoundedContOn_of_isCompact isCompact_Icc)
    (hg.isNarrowBoundedContOn_of_isCompact isCompact_Icc)
  exact ⟨μ, ν, X, Z, hall T hT⟩

/-- Uniqueness for the macroscopic mean-field system: any two uniformly compactly supported
solutions with continuous initial histories `f, g` agree on `[-τ₁, T)` and `[-τ₂, T)`. -/
theorem eqOn_of_isCaseTwoSol {d : ℕ}
    {ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Lψ Lφ Lρ : ℝ≥0}
    {τ₁ τ₂ T : ℝ} {f g μ₁ μ₂ ν₁ ν₂ : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hψ : IsLipWeightKernel ψ Lψ) (hφ : IsLipWeightKernel φ Lφ) (hρ : IsLipWeightKernel ρ Lρ)
    (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂)
    (hf : ContinuousOn f (Icc (-τ₁) 0)) (hg : ContinuousOn g (Icc (-τ₂) 0))
    (hsol₁ : IsCaseTwoSol ψ φ ρ τ₁ τ₂ f g T μ₁ ν₁)
    (hsol₂ : IsCaseTwoSol ψ φ ρ τ₁ τ₂ f g T μ₂ ν₂)
    (hsuppμ₁ : IsUniformCompactSupport μ₁ (Ico (-τ₁) T))
    (hsuppμ₂ : IsUniformCompactSupport μ₂ (Ico (-τ₁) T))
    (hsuppν₁ : IsUniformCompactSupport ν₁ (Ico (-τ₂) T))
    (hsuppν₂ : IsUniformCompactSupport ν₂ (Ico (-τ₂) T)) :
    EqOn μ₁ μ₂ (Ico (-τ₁) T) ∧ EqOn ν₁ ν₂ (Ico (-τ₂) T) := by
  have hμ_eq : EqOn μ₁ μ₂ (Ico (-τ₁) T) := eqOn_delayedContinuitySol hψ hτ₁ hf
    (isMeasureContinuitySol_congr_vel hsol₁.1 fun _ _ _ ↦ by rw [caseTwoLeaderVel_def, add_zero])
    (isMeasureContinuitySol_congr_vel hsol₂.1 fun _ _ _ ↦ by rw [caseTwoLeaderVel_def, add_zero])
    hsol₁.2.2.1 hsol₂.2.2.1 hsuppμ₁ hsuppμ₂ continuousOn_const
    (fun _ _ _ _ ↦ ⟨0, fun _ _ _ _ _ _ ↦ by simp⟩) (fun _ _ _ _ ↦ ⟨0, fun _ _ _ _ ↦ by simp⟩)
  refine ⟨hμ_eq, ?_⟩
  rcases le_or_gt T 0 with hT | hT
  · exact fun t ht ↦ (hsol₁.2.2.2 t ⟨ht.1, ht.2.le.trans hT⟩).trans
      (hsol₂.2.2.2 t ⟨ht.1, ht.2.le.trans hT⟩).symm
  obtain ⟨Rμ, hRμ, hRμs⟩ := hsuppμ₁
  have hμ₁_cont := continuousOn_glue_Icc_Ico hτ₁ hT (hf.congr fun s hs ↦ hsol₁.2.2.1 s hs) hsol₁.1.1
  exact eqOn_delayedContinuitySol hφ hτ₂ hg
    (isMeasureContinuitySol_congr_vel hsol₁.2.1
      fun t _ x ↦ caseTwoFollowerVel_def φ ρ τ₁ τ₂ _ _ t x)
    (isMeasureContinuitySol_congr_vel hsol₂.2.1 fun t ht x ↦ by
      rw [caseTwoFollowerVel_def]; congr 2
      exact congrArg ProbabilityMeasure.toMeasure
        (hμ_eq ⟨by linarith [ht.1], by linarith [ht.2]⟩).symm)
    hsol₁.2.2.2 hsol₂.2.2.2 hsuppν₁ hsuppν₂
    (continuousOn_kernelIntegral hρ ⟨hμ₁_cont.comp (continuous_id.sub continuous_const).continuousOn
        fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      Rμ, hRμ, fun t ht ↦ hRμs (t - τ₁) ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩)
    (fun R hR b hb ↦ ⟨kernelLipNN ρ Lρ hR hRμ, fun t ht x hx x' hx' ↦
      norm_kernelIntegral_sub_le hρ
        (hRμs (t - τ₁) ⟨by linarith [ht.1], by linarith [ht.2, hb.2]⟩)
        (mem_closedBall_zero_iff.1 hx) (mem_closedBall_zero_iff.1 hx')⟩)
    (fun R _ b hb ↦ ⟨kernelInfNorm ρ * (Rμ + R), fun t ht x hx ↦
      norm_kernelIntegral_le hρ.isWeightKernel
        (hRμs (t - τ₁) ⟨by linarith [ht.1], by linarith [ht.2, hb.2]⟩)
        (mem_closedBall_zero_iff.1 hx)⟩)

end WellPosedness

/-! ### 2. Empirical Particle Measure Solutions -/

section EmpiricalSolutions

private lemma integral_empirical_kernel {d K : ℕ} [NeZero K] {w : Vec d → Vec d → ℝ}
    (hw : Continuous (uncurry w)) (y : Fin K → Vec d) (z : Vec d) :
    ∫ u, w z u • (u - z) ∂(empiricalMeasureOfFintype y : Measure _) =
      ((K : ℝ)⁻¹) • ∑ j : Fin K, w z (y j) • (y j - z) := by
  have hsm : StronglyMeasurable fun u ↦ w z u • (u - z) :=
    ((hw.comp (continuous_const.prodMk continuous_id)).smul
      (continuous_id.sub continuous_const)).stronglyMeasurable
  rw [TauCeti.Probability.integral_empiricalMeasureOfFintype hsm, Fintype.card_fin]

private lemma isMeasureContinuitySol_empirical_of_deriv {d K : ℕ} [NeZero K] {τ T R Mv : ℝ}
    (hτ : 0 ≤ τ) (hT : 0 < T) (hMv : 0 ≤ Mv) {x : Fin K → ℝ → Vec d} {v : ℝ → Vec d → Vec d}
    (hx_cont : ∀ j, ContinuousOn (x j) (Ici (-τ)))
    (hx_deriv : ∀ j, ∀ t > 0, HasDerivAt (x j) (v t (x j t)) t)
    (hx_ball : ∀ j, ∀ t ≥ -τ, ‖x j t‖ ≤ R)
    (hv_cont : ContinuousOn (uncurry v) (Ico 0 T ×ˢ univ))
    (hv_bdd : ∀ t ∈ Ico 0 T, ∀ z ∈ closedBall (0 : Vec d) R, ‖v t z‖ ≤ Mv) :
    IsMeasureContinuitySol (fun t ↦ empiricalMeasureOfFintype fun j : Fin K ↦ x j t) v T := by
  let _ : MeasurableSpace (Fin K) := ⊤; have : MeasurableSingletonClass (Fin K) := ⟨fun _ ↦ trivial⟩
  refine isMeasureContinuitySol_of_map_curves (ProbabilityTheory.uniformOn (Set.univ : Set (Fin K)))
    hT (continuousOn_empiricalMeasureOfFintype fun j ↦
      (hx_cont j).mono fun t ht ↦ (neg_nonpos.2 hτ).trans ht.1) hv_cont fun b hb ↦ ?_
  let γ (j : Fin K) (t : ℝ) := x j (projIcc 0 b hb.1.le t)
  have hp_c : Continuous fun t ↦ (projIcc 0 b hb.1.le t : ℝ) :=
    continuous_subtype_val.comp continuous_projIcc
  have hγ_c (j : Fin K) : Continuous (γ j) :=
    (hx_cont j).comp_continuous hp_c fun t ↦ (neg_nonpos.2 hτ).trans (projIcc 0 b hb.1.le t).2.1
  have hγ_d (j : Fin K) (t : ℝ) (ht : t ∈ Ioo 0 b) : HasDerivAt (γ j) (v t (γ j t)) t := by
    have hp : (projIcc 0 b hb.1.le t : ℝ) = t :=
      congrArg Subtype.val (projIcc_of_mem hb.1.le ⟨ht.1.le, ht.2.le⟩)
    have hev : γ j =ᶠ[𝓝 t] x j := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      dsimp only [γ]; rw [projIcc_of_mem hb.1.le ⟨hs.1.le, hs.2.le⟩]
    simpa only [γ, hp] using (hx_deriv j t ht.1).congr_of_eventuallyEq hev
  refine ⟨γ, Mv, measurable_from_prod_countable_right fun j ↦ (hγ_c j).measurable,
    .of_forall fun j ↦ ?_, .of_forall hγ_d, fun t ht ↦ by
      rw [← TauCeti.Probability.empiricalMeasureOfFintype_eq_map_uniformOn]
      exact congrArg (fun f : Fin K → Vec d ↦ (empiricalMeasureOfFintype f : Measure (Vec d)))
        (funext fun j ↦ by dsimp only [γ]; rw [projIcc_of_mem hb.1.le ⟨ht.1.le, ht.2.le⟩]),
    .of_forall fun j t ht ↦ by
      dsimp only [γ]; rw [projIcc_of_mem hb.1.le ⟨ht.1.le, ht.2.le⟩]
      exact hv_bdd t ⟨ht.1.le, ht.2.trans hb.2⟩ _
        (mem_closedBall_zero_iff.2 (hx_ball j t ((neg_nonpos.2 hτ).trans ht.1.le)))⟩
  let MvNN : ℝ≥0 := ⟨Mv, hMv⟩
  have hlip : LipschitzOnWith MvNN (γ j) (uIcc 0 b) := by
    rw [uIcc_of_le hb.1.le]; refine LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_
    wlog hst : s ≤ t generalizing s t
    · rw [dist_comm, dist_comm s t]; exact this t ht s hs (le_of_not_ge hst)
    have hvc : Continuous fun r ↦ v (projIcc 0 b hb.1.le r) (γ j r) :=
      hv_cont.comp_continuous (hp_c.prodMk (hγ_c j)) fun r ↦
        ⟨Icc_subset_Ico_right hb.2 (projIcc 0 b hb.1.le r).2, mem_univ _⟩
    rw [dist_eq_norm, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst), norm_sub_rev,
      show (MvNN : ℝ) = Mv from rfl,
      ← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst (hγ_c j).continuousOn
        (fun r hr ↦ by
          have hr' : r ∈ Ioo 0 b := ⟨hs.1.trans_lt hr.1, hr.2.trans_le ht.2⟩
          simpa only [projIcc_of_mem hb.1.le ⟨hr'.1.le, hr'.2.le⟩] using hγ_d j r hr')
        (hvc.intervalIntegrable s t)]
    simpa only [abs_of_nonneg (sub_nonneg.2 hst)] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t) (C := Mv) fun r hr ↦ by
        rw [uIoc_of_le hst] at hr; have hm : r ∈ Icc 0 b := ⟨hs.1.trans hr.1.le, hr.2.trans ht.2⟩
        dsimp only [γ]; rw [projIcc_of_mem hb.1.le hm]
        exact hv_bdd r ⟨hm.1, hm.2.trans_lt hb.2⟩ _
          (mem_closedBall_zero_iff.2 (hx_ball j r ((neg_nonpos.2 hτ).trans hm.1)))
  exact hlip.absolutelyContinuousOnInterval

private lemma isMeasureContinuitySol_empirical_follower {d m N : ℕ} [NeZero N]
    {ψ φ ρ : Vec d → Vec d → ℝ} {τ₁ τ₂ T : ℝ} {y₀ y : Fin m → ℝ → Vec d}
    {x₀ x : Fin N → ℝ → Vec d} (hψ : IsWeightKernel ψ) (hφ : IsWeightKernel φ)
    (hρ : IsWeightKernel ρ) (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) (hT : 0 < T)
    (hsol : IsParticleSol ψ φ ρ τ₁ τ₂ y₀ x₀ y x) {v : ℝ → Vec d → Vec d}
    (hv_eq : ∀ t z, v t z = ((N : ℝ)⁻¹) • ∑ j : Fin N, φ z (x j (t - τ₂)) • (x j (t - τ₂) - z) +
      ((m : ℝ)⁻¹) • ∑ i : Fin m, ρ z (y i (t - τ₁)) • (y i (t - τ₁) - z)) :
    IsMeasureContinuitySol (fun t ↦ empiricalMeasureOfFintype fun j : Fin N ↦ x j t) v T := by
  let R : ℝ := particleInitRadius (max τ₁ τ₂) y₀ x₀
  have hR : 0 ≤ R := particleInitRadius_nonneg _ _ _
  have hball := norm_le_particleInitRadius_of_isParticleSol hψ hφ hρ hτ₁ hτ₂ hsol
  refine isMeasureContinuitySol_empirical_of_deriv (le_max_of_le_left hτ₁) hT
    (add_nonneg (mul_nonneg (kernelInfNorm_nonneg φ) (add_nonneg hR hR))
      (mul_nonneg (kernelInfNorm_nonneg ρ) (add_nonneg hR hR))) hsol.2.1
    (fun j t ht ↦ by rw [hv_eq, ← particleFollowerRHS_def]; exact hsol.2.2.2.1 j t ht)
    (fun j t ht ↦ (hball t ht).2 j)
    (((continuousOn_avg_kernel hφ.continuous fun j ↦ (hsol.2.1 j).comp
        (continuous_fst.sub continuous_const).continuousOn fun _ hq ↦ by
          simp only [mem_Ici]; linarith [hq.1.1, le_max_right τ₁ τ₂]).add
      (continuousOn_avg_kernel hρ.continuous fun i ↦ (hsol.1 i).comp
        (continuous_fst.sub continuous_const).continuousOn fun _ hq ↦ by
          simp only [mem_Ici]; linarith [hq.1.1, le_max_left τ₁ τ₂])).congr
      fun q _ ↦ hv_eq q.1 q.2)
    (fun t ht z hz ↦ by
      rw [mem_closedBall_zero_iff] at hz; rw [hv_eq]
      exact (norm_add_le _ _).trans (add_le_add
        (norm_avg_le_of_forall (mul_nonneg (kernelInfNorm_nonneg φ) (add_nonneg hR hR)) fun j ↦
          norm_kernelInteraction_le hφ hz
            ((hball (t - τ₂) (by linarith [ht.1, le_max_right τ₁ τ₂])).2 j))
        (norm_avg_le_of_forall (mul_nonneg (kernelInfNorm_nonneg ρ) (add_nonneg hR hR)) fun i ↦
          norm_kernelInteraction_le hρ hz
            ((hball (t - τ₁) (by linarith [ht.1, le_max_left τ₁ τ₂])).1 i))))

/-- Given a coupled particle solution `(y, x)` with `N > 0`, the follower empirical measure curve
solves the hybrid mean-field system on `[0, T)` with uniform compact support. -/
theorem isCaseOneSol_empiricalMeasureOfFintype {d m N : ℕ} [NeZero N]
    {ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {τ₁ τ₂ T : ℝ}
    {y₀ y : Fin m → ℝ → EuclideanSpace ℝ (Fin d)} {x₀ x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hψ : IsWeightKernel ψ) (hφ : IsWeightKernel φ) (hρ : IsWeightKernel ρ)
    (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) (hT : 0 < T)
    (hsol : IsParticleSol ψ φ ρ τ₁ τ₂ y₀ x₀ y x) :
    IsCaseOneSol ψ φ ρ τ₁ τ₂ y₀
      (fun s ↦ TauCeti.Probability.empiricalMeasureOfFintype fun j : Fin N ↦ x₀ j s) T y
      (fun t ↦ TauCeti.Probability.empiricalMeasureOfFintype fun j : Fin N ↦ x j t) ∧
    IsUniformCompactSupport
      (fun t ↦ TauCeti.Probability.empiricalMeasureOfFintype fun j : Fin N ↦ x j t)
      (Ico (-τ₂) T) := by
  have hball := norm_le_particleInitRadius_of_isParticleSol hψ hφ hρ hτ₁ hτ₂ hsol
  refine ⟨(isCaseOneSol_iff ..).2 ⟨isParticleSol_leader_toIsLeaderSolOn hψ hτ₁ hsol T,
      isMeasureContinuitySol_empirical_follower hψ hφ hρ hτ₁ hτ₂ hT hsol fun t z ↦ by
        rw [caseOneVel_def, integral_empirical_kernel hφ.continuous],
      fun t ht ↦ by
        congr 1; funext j
        exact hsol.2.2.2.2.2 j t ⟨(neg_le_neg (le_max_right τ₁ τ₂)).trans ht.1, ht.2⟩⟩,
    particleInitRadius (max τ₁ τ₂) y₀ x₀, particleInitRadius_nonneg _ _ _, fun t ht ↦
      empiricalMeasureOfFintype_compl_closedBall_eq_zero fun j ↦
        (hball t ((neg_le_neg (le_max_right τ₁ τ₂)).trans ht.1)).2 j⟩

/-- Given a coupled particle solution `(y, x)` with `m > 0` and `N > 0`, the leader and follower
empirical measure curves solve the macroscopic mean-field system on `[0, T)` with uniform compact
support. -/
theorem isCaseTwoSol_empiricalMeasureOfFintype {d m N : ℕ} [NeZero m] [NeZero N]
    {ψ φ ρ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {τ₁ τ₂ T : ℝ}
    {y₀ y : Fin m → ℝ → EuclideanSpace ℝ (Fin d)} {x₀ x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hψ : IsWeightKernel ψ) (hφ : IsWeightKernel φ) (hρ : IsWeightKernel ρ)
    (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) (hT : 0 < T)
    (hsol : IsParticleSol ψ φ ρ τ₁ τ₂ y₀ x₀ y x) :
    IsCaseTwoSol ψ φ ρ τ₁ τ₂
      (fun s ↦ TauCeti.Probability.empiricalMeasureOfFintype fun i : Fin m ↦ y₀ i s)
      (fun s ↦ TauCeti.Probability.empiricalMeasureOfFintype fun j : Fin N ↦ x₀ j s) T
      (fun t ↦ TauCeti.Probability.empiricalMeasureOfFintype fun i : Fin m ↦ y i t)
      (fun t ↦ TauCeti.Probability.empiricalMeasureOfFintype fun j : Fin N ↦ x j t) ∧
    IsUniformCompactSupport
      (fun t ↦ TauCeti.Probability.empiricalMeasureOfFintype fun i : Fin m ↦ y i t)
      (Ico (-τ₁) T) ∧
    IsUniformCompactSupport
      (fun t ↦ TauCeti.Probability.empiricalMeasureOfFintype fun j : Fin N ↦ x j t)
      (Ico (-τ₂) T) := by
  let R : ℝ := particleInitRadius (max τ₁ τ₂) y₀ x₀
  have hR : 0 ≤ R := particleInitRadius_nonneg _ _ _
  have hball := norm_le_particleInitRadius_of_isParticleSol hψ hφ hρ hτ₁ hτ₂ hsol
  have hu_eq (t : ℝ) (z : Vec d) :
      caseTwoLeaderVel ψ τ₁
          (fun s ↦ (empiricalMeasureOfFintype fun i ↦ y i s : Measure _)) t z =
        ((m : ℝ)⁻¹) • ∑ i : Fin m, ψ z (y i (t - τ₁)) • (y i (t - τ₁) - z) := by
    rw [caseTwoLeaderVel_def, integral_empirical_kernel hψ.continuous]
  refine ⟨(isCaseTwoSol_iff ..).2 ⟨isMeasureContinuitySol_empirical_of_deriv (le_max_of_le_left hτ₁)
      hT (mul_nonneg (kernelInfNorm_nonneg ψ) (add_nonneg hR hR)) hsol.1
      (fun i t ht ↦ by rw [hu_eq, ← particleLeaderRHS_def]; exact hsol.2.2.1 i t ht)
      (fun i t ht ↦ (hball t ht).1 i)
      ((continuousOn_avg_kernel hψ.continuous fun i ↦ (hsol.1 i).comp
          (continuous_fst.sub continuous_const).continuousOn fun _ hq ↦ by
            simp only [mem_Ici]; linarith [hq.1.1, le_max_left τ₁ τ₂]).congr
        fun q _ ↦ hu_eq q.1 q.2)
      (fun t ht z hz ↦ by
        rw [mem_closedBall_zero_iff] at hz; rw [hu_eq]
        exact norm_avg_le_of_forall (mul_nonneg (kernelInfNorm_nonneg ψ) (add_nonneg hR hR)) fun i ↦
          norm_kernelInteraction_le hψ hz
            ((hball (t - τ₁) (by linarith [ht.1, le_max_left τ₁ τ₂])).1 i)),
      isMeasureContinuitySol_empirical_follower hψ hφ hρ hτ₁ hτ₂ hT hsol fun t z ↦ by
        rw [caseTwoFollowerVel_def, integral_empirical_kernel hφ.continuous,
          integral_empirical_kernel hρ.continuous],
      fun t ht ↦ by
        congr 1; funext i
        exact hsol.2.2.2.2.1 i t ⟨(neg_le_neg (le_max_left τ₁ τ₂)).trans ht.1, ht.2⟩,
      fun t ht ↦ by
        congr 1; funext j
        exact hsol.2.2.2.2.2 j t ⟨(neg_le_neg (le_max_right τ₁ τ₂)).trans ht.1, ht.2⟩⟩,
    ⟨R, hR, fun t ht ↦ empiricalMeasureOfFintype_compl_closedBall_eq_zero fun i ↦
      (hball t ((neg_le_neg (le_max_left τ₁ τ₂)).trans ht.1)).1 i⟩,
    ⟨R, hR, fun t ht ↦ empiricalMeasureOfFintype_compl_closedBall_eq_zero fun j ↦
      (hball t ((neg_le_neg (le_max_right τ₁ τ₂)).trans ht.1)).2 j⟩⟩

end EmpiricalSolutions

end Papers.arxiv_2508_08157
