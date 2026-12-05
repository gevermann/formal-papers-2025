module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nico Tauchnitz, "Optimal control problems
   with free right end point", arXiv:2503.07134, https://arxiv.org/abs/2503.07134. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2503.07134/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Papers.arxiv_2503_07134.MultiprocessDefs
public import Papers.arxiv_2503_07134.Partitions
public import Papers.arxiv_2503_07134.PiecewiseSpaces

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On

/-!
# Hybrid Investment Multiprocess: Setup, Hamiltonian, and Errata

This module formalizes the problem setup, canonical switching partitions, Lipschitz regularity,
supremum Hamiltonian formula, concavity characterization, and `2-2-PMP.tex:100,103` switching
errata for the hybrid linear–concave investment multiprocess example (`AbschnittBeispielhybrid`,
`2-2-PMP.tex:70-116`, and `AbschnittBeispielhybrid1`, `2-4-Arrow.tex:50-62`) of Nico Tauchnitz's
monograph *Optimal control problems with free right end point* (`arXiv:2503.07134v1`) under
standard Lean axioms.

## Main declarations

* `hybridInvestmentProblem`, `hybridTau1`, `hybridTau2`, `hybridSigma`, `hybridW`, `hybridTCrit`:
  two-mode `MultiprocessProblem ℝ 2 (fun _ ↦ ℝ)` combining the linear (`x`) and Cobb–Douglas
  (`x ^ α`) investment models on `[0, T]` with control set `[0, 1]`, negated for minimization.
* `constMode0Partition`, `constMode1Partition`, `switch10Partition`: canonical 2-mode partitions.
* `hybridHamiltonian_eq`, `hybridMaxState_eq_ite`, `hybridControl_switching_erratum_2_2_pmp`:
  exact supremum Hamiltonian `max p 1 * max x (x ^ α)` (`2-4-Arrow.tex:56`) and explicit refutation
  of the dropped `+ 1` (`2-2-PMP.tex:100`) and `< 1` / `> 1` transposition (`2-2-PMP.tex:103`).
* `hybridHamiltonian_not_concaveOn_at_one`, `hybridHamiltonian_concaveOn_ball_gt_one`,
  `hybridHamiltonian_concaveOn_ball_Ioo`: complete Arrow concavity characterization `x_*(t) ≠ 1`.

## Source correspondence

* `2-2-PMP.tex` (`AbschnittBeispielhybrid`, lines 70–116).
* `2-4-Arrow.tex` (`AbschnittBeispielhybrid1`, lines 50–62).

## Formalization notes

* `2-2-PMP.tex:100`: dropping `+ 1` shifts the Hamiltonian expression by `max x (x ^ α) > 0`.
* `2-2-PMP.tex:103`: the inequalities `p(t) < 1` and `p(t) > 1` for `u_*(t) = 1` vs `u_*(t) = 0`
  are transposed relative to `1-1-PMP.tex:93,160` and all formulas `(a)`–`(d)` in `2-2-PMP.tex`.
-/

public section

namespace Papers.arxiv_2503_07134

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped RealInnerProductSpace

section HybridHelpers

lemma hybridIsPiecewiseC1On_splice2 {g₁ g₂ : ℝ → ℝ} {τ T : ℝ} (h0τ : 0 < τ) (hτT : τ < T)
    (hcont₁ : ContinuousOn g₁ (Icc 0 τ)) (hcont₂ : ContinuousOn g₂ (Icc τ T))
    (hc1₁ : ContDiffOn ℝ 1 g₁ (Icc 0 τ)) (hc1₂ : ContDiffOn ℝ 1 g₂ (Icc τ T))
    (hmatch : g₁ τ = g₂ τ) :
    TauCeti.IsPiecewiseC1On (fun t ↦ if t < τ then g₁ t else g₂ t) 0 T := by
  have hT : (0 : ℝ) ≤ T := (h0τ.trans hτT).le
  have hcont : ContinuousOn (fun t ↦ if t < τ then g₁ t else g₂ t) (Icc 0 T) := by
    intro t ht
    rcases lt_trichotomy t τ with hlt | rfl | hgt
    · refine ((hcont₁ t ⟨ht.1, hlt.le⟩).mono_of_mem_nhdsWithin ?_).congr_of_eventuallyEq ?_
        (ite_eq_left hlt)
      · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt), self_mem_nhdsWithin] with u hu h
        exact ⟨h.1, hu.le⟩
      · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with u hu
        exact ite_eq_left hu
    · have hL : ContinuousWithinAt (fun u ↦ if u < t then g₁ u else g₂ u) (Icc 0 t) t :=
        (hcont₁ t ⟨h0τ.le, le_rfl⟩).congr (fun u hu ↦ by
          rcases hu.2.eq_or_lt with rfl | h; · simp [hmatch]
          · exact ite_eq_left h) (by simp [hmatch])
      have hR : ContinuousWithinAt (fun u ↦ if u < t then g₁ u else g₂ u) (Icc t T) t :=
        (hcont₂ t ⟨le_rfl, hτT.le⟩).congr (fun u hu ↦ ite_eq_right (not_lt.mpr hu.1)) (by simp)
      rw [ContinuousWithinAt, ← Icc_union_Icc_eq_Icc h0τ.le hτT.le, nhdsWithin_union, tendsto_sup]
      exact ⟨hL, hR⟩
    · refine ((hcont₂ t ⟨hgt.le, ht.2⟩).mono_of_mem_nhdsWithin ?_).congr_of_eventuallyEq ?_
        (ite_eq_right hgt.not_gt)
      · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hgt), self_mem_nhdsWithin] with u hu h
        exact ⟨hu.le, h.2⟩
      · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hgt)] with u hu
        exact ite_eq_right (not_lt.mpr hu.le)
  refine TauCeti.IsPiecewiseC1On.of_breakpoints (uIcc_of_le hT ▸ hcont) {τ}
    (by simp [min_eq_left hT, max_eq_right hT, h0τ, hτT]) fun c d hcd hdisj ↦ ?_
  rw [uIcc_of_le hT] at hcd
  rcases le_or_gt d c with hdc | _
  · intro x hx
    have hpt : Icc c d = {x} := le_antisymm
      (fun y hy ↦ le_antisymm (hy.2.trans (hdc.trans hx.1)) (hx.2.trans (hdc.trans hy.1)))
      (singleton_subset_iff.mpr hx)
    rw [hpt]; exact contDiffWithinAt_singleton
  · have hnot : τ ∉ Ioo c d := Set.disjoint_left.mp hdisj (Finset.mem_coe.mpr (by simp))
    rcases le_or_gt d τ with hdτ | hτd
    · have hsub : Icc c d ⊆ Icc 0 τ := fun t ht ↦ ⟨(hcd ht).1, ht.2.trans hdτ⟩
      refine (hc1₁.mono hsub).congr fun t ht ↦ ?_
      rcases (ht.2.trans hdτ).eq_or_lt with rfl | hlt
      · simp [hmatch]
      · exact ite_eq_left hlt
    · have hcτ : τ ≤ c := by by_contra! hlt; exact hnot ⟨hlt, hτd⟩
      have hsub : Icc c d ⊆ Icc τ T := fun t ht ↦ ⟨hcτ.trans ht.1, (hcd ht).2⟩
      exact (hc1₂.mono hsub).congr fun t ht ↦ ite_eq_right (not_lt.mpr (hcτ.trans ht.1))

lemma hybridPwDeriv_splice2 {g₁ g₂ g₁' g₂' : ℝ → ℝ} {τ T : ℝ} (h0τ : 0 < τ) (hτT : τ < T)
    (hd₁ : ∀ t ∈ Icc 0 τ, HasDerivAt g₁ (g₁' t) t)
    (hd₂ : ∀ t ∈ Icc τ T, HasDerivAt g₂ (g₂' t) t)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    pwDeriv (fun u ↦ if u < τ then g₁ u else g₂ u) T t =
      if t < τ then g₁' t else g₂' t := by
  let f : ℝ → ℝ := fun u ↦ if u < τ then g₁ u else g₂ u
  rcases lt_trichotomy t τ with hlt | rfl | hgt
  · have h_ev : f =ᶠ[𝓝 t] g₁ := by
      filter_upwards [Iio_mem_nhds hlt] with u hu; exact ite_eq_left hu
    have hdf : HasDerivAt f (g₁' t) t := (hd₁ t ⟨ht.1, hlt.le⟩).congr_of_eventuallyEq h_ev
    rw [ite_eq_left hlt, pwDeriv_eq_deriv_of_differentiableAt hdf.differentiableAt ht.2, hdf.deriv]
  · have h_ev : f =ᶠ[𝓝[Ici t] t] g₂ := by
      filter_upwards [self_mem_nhdsWithin] with u hu; exact ite_eq_right (not_lt.mpr hu)
    have hdf : HasDerivWithinAt f (g₂' t) (Ici t) t :=
      ((hd₂ t ⟨le_rfl, hτT.le⟩).hasDerivWithinAt).congr_of_eventuallyEq h_ev
        (ite_eq_right (lt_irrefl t))
    rw [ite_eq_right (lt_irrefl t), pwDeriv_of_lt hτT, hdf.derivWithin (uniqueDiffWithinAt_Ici t)]
  · have h_ev : f =ᶠ[𝓝 t] g₂ := by
      filter_upwards [Ioi_mem_nhds hgt] with u hu; exact ite_eq_right (not_lt.mpr hu.le)
    have hdf : HasDerivAt f (g₂' t) t := (hd₂ t ⟨hgt.le, ht.2⟩).congr_of_eventuallyEq h_ev
    rw [ite_eq_right hgt.not_gt, pwDeriv_eq_deriv_of_differentiableAt hdf.differentiableAt ht.2,
      hdf.deriv]

lemma hybridIsPiecewiseC1On_splice3 {g₁ g₂ g₃ : ℝ → ℝ} {τ₁ τ₂ T : ℝ}
    (h0τ₁ : 0 < τ₁) (hτ₁₂ : τ₁ < τ₂) (hτ₂T : τ₂ < T)
    (hcont₁ : ContinuousOn g₁ (Icc 0 τ₁)) (hcont₂ : ContinuousOn g₂ (Icc τ₁ τ₂))
    (hcont₃ : ContinuousOn g₃ (Icc τ₂ T))
    (hc1₁ : ContDiffOn ℝ 1 g₁ (Icc 0 τ₁)) (hc1₂ : ContDiffOn ℝ 1 g₂ (Icc τ₁ τ₂))
    (hc1₃ : ContDiffOn ℝ 1 g₃ (Icc τ₂ T))
    (hm₁ : g₁ τ₁ = g₂ τ₁) (hm₂ : g₂ τ₂ = g₃ τ₂) :
    TauCeti.IsPiecewiseC1On
      (fun t ↦ if t < τ₁ then g₁ t else if t < τ₂ then g₂ t else g₃ t) 0 T := by
  have hT : (0 : ℝ) ≤ T := (h0τ₁.trans (hτ₁₂.trans hτ₂T)).le
  let f : ℝ → ℝ := fun t ↦ if t < τ₁ then g₁ t else if t < τ₂ then g₂ t else g₃ t
  have hcont : ContinuousOn f (Icc 0 T) := by
    intro t ht
    rcases lt_trichotomy t τ₁ with ht₁ | rfl | ht₁
    · refine ((hcont₁ t ⟨ht.1, ht₁.le⟩).mono_of_mem_nhdsWithin ?_).congr_of_eventuallyEq ?_
        (ite_eq_left ht₁)
      · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ht₁), self_mem_nhdsWithin] with u hu h
        exact ⟨h.1, hu.le⟩
      · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ht₁)] with u hu
        exact ite_eq_left hu
    · have hL : ContinuousWithinAt f (Icc 0 t) t :=
        (hcont₁ t ⟨h0τ₁.le, le_rfl⟩).congr (fun u hu ↦ by
          rcases hu.2.eq_or_lt with rfl | h
          · dsimp only [f]; rw [ite_eq_right (lt_irrefl u), ite_eq_left hτ₁₂, hm₁]
          · exact ite_eq_left h) (by dsimp only [f]; rw [ite_eq_right (lt_irrefl t),
            ite_eq_left hτ₁₂, hm₁])
      have hR : ContinuousWithinAt f (Icc t T) t :=
        ((hcont₂ t ⟨le_rfl, hτ₁₂.le⟩).mono_of_mem_nhdsWithin
          (by filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hτ₁₂), self_mem_nhdsWithin]
              with u hu h; exact ⟨h.1, hu.le⟩)).congr_of_eventuallyEq
          (by filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hτ₁₂), self_mem_nhdsWithin]
              with u hu h
              dsimp only [f]
              rw [ite_eq_right (not_lt.mpr (mem_Icc.mp h).1), ite_eq_left (mem_Iio.mp hu)])
          (by dsimp only [f]; rw [ite_eq_right (lt_irrefl t), ite_eq_left hτ₁₂])
      rw [ContinuousWithinAt, ← Icc_union_Icc_eq_Icc h0τ₁.le (hτ₁₂.trans hτ₂T).le,
        nhdsWithin_union, tendsto_sup]
      exact ⟨hL, hR⟩
    · rcases lt_trichotomy t τ₂ with ht₂ | rfl | ht₂
      · refine ((hcont₂ t ⟨ht₁.le, ht₂.le⟩).mono_of_mem_nhdsWithin ?_).congr_of_eventuallyEq ?_
          (by dsimp only [f]; rw [ite_eq_right ht₁.not_gt, ite_eq_left ht₂])
        · filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds ht₁ ht₂)] with u hu
          exact ⟨hu.1.le, hu.2.le⟩
        · filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds ht₁ ht₂)] with u hu
          dsimp only [f]; rw [ite_eq_right hu.1.not_gt, ite_eq_left hu.2]
      · have hL : ContinuousWithinAt f (Icc 0 t) t :=
          ((hcont₂ t ⟨hτ₁₂.le, le_rfl⟩).mono_of_mem_nhdsWithin
            (by filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hτ₁₂), self_mem_nhdsWithin]
                with u hu h; exact ⟨hu.le, h.2⟩)).congr_of_eventuallyEq
            (by filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hτ₁₂), self_mem_nhdsWithin]
                with u hu h
                dsimp only [f]
                rcases h.2.eq_or_lt with rfl | hlt
                · rw [ite_eq_right hτ₁₂.not_gt, ite_eq_right (lt_irrefl u), hm₂]
                · rw [ite_eq_right hu.not_gt, ite_eq_left hlt])
            (by dsimp only [f]; rw [ite_eq_right hτ₁₂.not_gt, ite_eq_right (lt_irrefl t), hm₂])
        have hR : ContinuousWithinAt f (Icc t T) t :=
          (hcont₃ t ⟨le_rfl, hτ₂T.le⟩).congr (fun u hu ↦ by
            dsimp only [f]
            rw [ite_eq_right (not_lt.mpr (hτ₁₂.le.trans hu.1)), ite_eq_right (not_lt.mpr hu.1)])
            (by dsimp only [f]; rw [ite_eq_right hτ₁₂.not_gt, ite_eq_right (lt_irrefl t)])
        rw [ContinuousWithinAt, ← Icc_union_Icc_eq_Icc (h0τ₁.trans hτ₁₂).le hτ₂T.le,
          nhdsWithin_union, tendsto_sup]
        exact ⟨hL, hR⟩
      · refine ((hcont₃ t ⟨ht₂.le, ht.2⟩).mono_of_mem_nhdsWithin ?_).congr_of_eventuallyEq ?_
          (by dsimp only [f]; rw [ite_eq_right (hτ₁₂.trans ht₂).not_gt, ite_eq_right ht₂.not_gt])
        · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht₂), self_mem_nhdsWithin] with u hu h
          exact ⟨hu.le, h.2⟩
        · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht₂)] with u hu
          dsimp only [f]; rw [ite_eq_right (hτ₁₂.trans hu).not_gt, ite_eq_right hu.not_gt]
  refine TauCeti.IsPiecewiseC1On.of_breakpoints (uIcc_of_le hT ▸ hcont) {τ₁, τ₂} (by
    intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hx
    rw [min_eq_left hT, max_eq_right hT]
    rcases hx with rfl | rfl
    · exact ⟨h0τ₁, hτ₁₂.trans hτ₂T⟩
    · exact ⟨h0τ₁.trans hτ₁₂, hτ₂T⟩) fun c d hcd hdisj ↦ ?_
  rw [uIcc_of_le hT] at hcd
  rcases le_or_gt d c with hdc | _
  · intro x hx
    have hpt : Icc c d = {x} := le_antisymm
      (fun y hy ↦ le_antisymm (hy.2.trans (hdc.trans hx.1)) (hx.2.trans (hdc.trans hy.1)))
      (singleton_subset_iff.mpr hx)
    rw [hpt]; exact contDiffWithinAt_singleton
  · have hnot₁ : τ₁ ∉ Ioo c d := Set.disjoint_left.mp hdisj (by simp)
    have hnot₂ : τ₂ ∉ Ioo c d := Set.disjoint_left.mp hdisj (by simp)
    rcases le_or_gt d τ₁ with hdτ₁ | hτ₁d
    · have hsub : Icc c d ⊆ Icc 0 τ₁ := fun t ht ↦ ⟨(hcd ht).1, ht.2.trans hdτ₁⟩
      refine (hc1₁.mono hsub).congr fun t ht ↦ ?_
      rcases (ht.2.trans hdτ₁).eq_or_lt with rfl | hlt
      · rw [ite_eq_right (lt_irrefl t), ite_eq_left hτ₁₂, hm₁]
      · exact ite_eq_left hlt
    · have hcτ₁ : τ₁ ≤ c := by by_contra! hlt; exact hnot₁ ⟨hlt, hτ₁d⟩
      rcases le_or_gt d τ₂ with hdτ₂ | hτ₂d
      · have hsub : Icc c d ⊆ Icc τ₁ τ₂ := fun t ht ↦ ⟨hcτ₁.trans ht.1, ht.2.trans hdτ₂⟩
        refine (hc1₂.mono hsub).congr fun t ht ↦ ?_
        rcases (ht.2.trans hdτ₂).eq_or_lt with rfl | hlt
        · rw [ite_eq_right hτ₁₂.not_gt, ite_eq_right (lt_irrefl t), hm₂]
        · rw [ite_eq_right (not_lt.mpr (hcτ₁.trans ht.1)), ite_eq_left hlt]
      · have hcτ₂ : τ₂ ≤ c := by by_contra! hlt; exact hnot₂ ⟨hlt, hτ₂d⟩
        have hsub : Icc c d ⊆ Icc τ₂ T := fun t ht ↦ ⟨hcτ₂.trans ht.1, (hcd ht).2⟩
        refine (hc1₃.mono hsub).congr fun t ht ↦ ?_
        rw [ite_eq_right (not_lt.mpr (hτ₁₂.le.trans (hcτ₂.trans ht.1))),
          ite_eq_right (not_lt.mpr (hcτ₂.trans ht.1))]

lemma hybridPwDeriv_splice3 {g₁ g₂ g₃ g₁' g₂' g₃' : ℝ → ℝ} {τ₁ τ₂ T : ℝ}
    (h0τ₁ : 0 < τ₁) (hτ₁₂ : τ₁ < τ₂) (hτ₂T : τ₂ < T)
    (hd₁ : ∀ t ∈ Icc 0 τ₁, HasDerivAt g₁ (g₁' t) t)
    (hd₂ : ∀ t ∈ Icc τ₁ τ₂, HasDerivAt g₂ (g₂' t) t)
    (hd₃ : ∀ t ∈ Icc τ₂ T, HasDerivAt g₃ (g₃' t) t)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    pwDeriv (fun u ↦ if u < τ₁ then g₁ u else if u < τ₂ then g₂ u else g₃ u) T t =
      if t < τ₁ then g₁' t else if t < τ₂ then g₂' t else g₃' t := by
  let f : ℝ → ℝ := fun u ↦ if u < τ₁ then g₁ u else if u < τ₂ then g₂ u else g₃ u
  rcases lt_trichotomy t τ₁ with ht₁ | rfl | ht₁
  · have h_ev : f =ᶠ[𝓝 t] g₁ := by
      filter_upwards [Iio_mem_nhds ht₁] with u hu; exact ite_eq_left hu
    have hdf : HasDerivAt f (g₁' t) t := (hd₁ t ⟨ht.1, ht₁.le⟩).congr_of_eventuallyEq h_ev
    rw [ite_eq_left ht₁, pwDeriv_eq_deriv_of_differentiableAt hdf.differentiableAt ht.2, hdf.deriv]
  · have h_ev : f =ᶠ[𝓝[Ici t] t] g₂ := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hτ₁₂), self_mem_nhdsWithin] with u hu h
      dsimp only [f]; rw [ite_eq_right (not_lt.mpr (mem_Ici.mp h)), ite_eq_left (mem_Iio.mp hu)]
    have hdf : HasDerivWithinAt f (g₂' t) (Ici t) t :=
      ((hd₂ t ⟨le_rfl, hτ₁₂.le⟩).hasDerivWithinAt).congr_of_eventuallyEq h_ev
        (by dsimp only [f]; rw [ite_eq_right (lt_irrefl t), ite_eq_left hτ₁₂])
    rw [ite_eq_right (lt_irrefl t), ite_eq_left hτ₁₂, pwDeriv_of_lt (hτ₁₂.trans hτ₂T),
      hdf.derivWithin (uniqueDiffWithinAt_Ici t)]
  · rcases lt_trichotomy t τ₂ with ht₂ | rfl | ht₂
    · have h_ev : f =ᶠ[𝓝 t] g₂ := by
        filter_upwards [Ioo_mem_nhds ht₁ ht₂] with u hu
        dsimp only [f]; rw [ite_eq_right hu.1.not_gt, ite_eq_left hu.2]
      have hdf : HasDerivAt f (g₂' t) t := (hd₂ t ⟨ht₁.le, ht₂.le⟩).congr_of_eventuallyEq h_ev
      rw [ite_eq_right ht₁.not_gt, ite_eq_left ht₂,
        pwDeriv_eq_deriv_of_differentiableAt hdf.differentiableAt ht.2, hdf.deriv]
    · have h_ev : f =ᶠ[𝓝[Ici t] t] g₃ := by
        filter_upwards [self_mem_nhdsWithin] with u hu
        dsimp only [f]
        rw [ite_eq_right (not_lt.mpr (hτ₁₂.le.trans hu)), ite_eq_right (not_lt.mpr hu)]
      have hdf : HasDerivWithinAt f (g₃' t) (Ici t) t :=
        ((hd₃ t ⟨le_rfl, hτ₂T.le⟩).hasDerivWithinAt).congr_of_eventuallyEq h_ev
          (by dsimp only [f]; rw [ite_eq_right hτ₁₂.not_gt, ite_eq_right (lt_irrefl t)])
      rw [ite_eq_right hτ₁₂.not_gt, ite_eq_right (lt_irrefl t), pwDeriv_of_lt hτ₂T,
        hdf.derivWithin (uniqueDiffWithinAt_Ici t)]
    · have h_ev : f =ᶠ[𝓝 t] g₃ := by
        filter_upwards [Ioi_mem_nhds ht₂] with u hu
        dsimp only [f]; rw [ite_eq_right (hτ₁₂.trans hu).not_gt, ite_eq_right hu.not_gt]
      have hdf : HasDerivAt f (g₃' t) t := (hd₃ t ⟨ht₂.le, ht.2⟩).congr_of_eventuallyEq h_ev
      rw [ite_eq_right ht₁.not_gt, ite_eq_right ht₂.not_gt,
        pwDeriv_eq_deriv_of_differentiableAt hdf.differentiableAt ht.2, hdf.deriv]

lemma hybridContDiffOn_rpow_linear_pos {c d p a b : ℝ}
    (hpos : ∀ t ∈ Icc a b, 0 < c * t + d) :
    ContDiffOn ℝ 1 (fun t ↦ (c * t + d) ^ p) (Icc a b) := by
  let g : ℝ → ℝ := fun t ↦ (c * t + d) ^ p
  let g' : ℝ → ℝ := fun t ↦ p * c * (c * t + d) ^ (p - 1)
  let J : ℕ → ℝ → ℝ := fun j ↦ match j with | 0 => g | 1 => g' | _ => fun _ ↦ 0
  have hd : ∀ t ∈ Icc a b, HasDerivAt g (g' t) t := fun t ht ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ c * s + d) c t := by
      simpa using ((hasDerivAt_id t).const_mul c).add_const d
    have hpow := (Real.hasDerivAt_rpow_const (x := c * t + d) (p := p)
      (Or.inl (hpos t ht).ne')).comp t hlin
    exact hpow.congr_deriv (by dsimp [g']; ring)
  have hg_cont : ContinuousOn g (Icc a b) :=
    ((continuous_const.mul continuous_id).add continuous_const).continuousOn.rpow_const
      fun t ht ↦ Or.inl (hpos t ht).ne'
  have hg'_cont : ContinuousOn g' (Icc a b) :=
    continuousOn_const.mul
      (((continuous_const.mul continuous_id).add continuous_const).continuousOn.rpow_const
        fun t ht ↦ Or.inl (hpos t ht).ne')
  refine TauCeti.contDiffOn_Icc_of_continuous_jet (J := J) (eqOn_refl _ _) ?_ ?_
  · intro j hj
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl <;> assumption
  · intro j hj t ht
    have hj0 : j = 0 := Nat.lt_one_iff.mp hj
    subst hj0
    exact hd t (Ioo_subset_Icc_self ht)

lemma hybridHasDerivAt_const_mul_rpow_linear {A c d p t : ℝ} (hpos : 0 < c * t + d) :
    HasDerivAt (fun s ↦ A * (c * s + d) ^ p) (A * p * c * (c * t + d) ^ (p - 1)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ c * s + d) c t := by
    simpa using ((hasDerivAt_id t).const_mul c).add_const d
  have hpow := ((Real.hasDerivAt_rpow_const (x := c * t + d) (p := p)
    (Or.inl hpos.ne')).comp t hlin).const_mul A
  exact hpow.congr_deriv (by ring)

lemma hybridIsPiecewiseContinuousOn_step2 {τ T v₁ v₂ : ℝ} (h0τ : 0 < τ) (hτT : τ < T) :
    IsPiecewiseContinuousOn (fun t ↦ if t < τ then v₁ else v₂) 0 T :=
  (isPiecewiseContinuousOn_of_continuousOn continuousOn_const).piecewise_lt
    (isPiecewiseContinuousOn_of_continuousOn continuousOn_const) ⟨h0τ, hτT⟩

private lemma deriv_eq_gradient_real {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    gradient f x = f' := by
  have hg : HasGradientAt f f' x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hf.hasFDerivAt using 1
    ext; simp [RCLike.inner_apply, mul_comm]
  exact hg.gradient

lemma hybridGradient_mul_const_id {c x : ℝ} :
    gradient (fun y : ℝ ↦ c * y) x = c :=
  deriv_eq_gradient_real (by simpa using (hasDerivAt_id x).const_mul c)

lemma hybridGradient_mul_rpow {c α x : ℝ} (hx : 0 < x) :
    gradient (fun y : ℝ ↦ c * (y ^ α)) x = c * (α * x ^ (α - 1)) :=
  deriv_eq_gradient_real ((Real.hasDerivAt_rpow_const (p := α) (Or.inl hx.ne')).const_mul c)

end HybridHelpers

/-! ### Hybrid Investment Problem Setup and Hamiltonian Analysis -/

section ProblemAndHamiltonian

/-- Hybrid two-mode investment multiprocess problem (`AbschnittBeispielhybrid`,
`2-2-PMP.tex:73-89`) combining the linear (`x`) and Cobb–Douglas (`x ^ α`) investment models on
`[0, T]` with control space `U₀ = U₁ = [0, 1]`, negated for minimization. -/
@[expose]
noncomputable def hybridInvestmentProblem (α T x₀ : ℝ) : MultiprocessProblem ℝ 2 (fun _ ↦ ℝ) where
  t₀ := 0
  t₁ := T
  x₀ := x₀
  U _ := Icc 0 1
  f s _ x u := if s = 0 then -(1 - u) * x else -(1 - u) * (x ^ α)
  φ s _ x u := if s = 0 then u * x else u * (x ^ α)

/-- Linear-regime optimal switching time `τ₁ = T - 1` (`2-2-PMP.tex:115`). -/
noncomputable def hybridTau1 (T : ℝ) : ℝ := T - 1

/-- Concave-regime optimal switching time `τ₂ = α T - x₀ ^ (1 - α)` (`2-2-PMP.tex:115`). -/
noncomputable def hybridTau2 (α T x₀ : ℝ) : ℝ := α * T - x₀ ^ (1 - α)

/-- Crossing time `σ = (1 - x₀ ^ (1 - α)) / (1 - α)` where `x(σ) = 1` along `x' = x ^ α`
(`2-2-PMP.tex:113,115`). -/
noncomputable def hybridSigma (α x₀ : ℝ) : ℝ := (1 - x₀ ^ (1 - α)) / (1 - α)

/-- Auxiliary affine function `W(t) = (1 - α) t + x₀ ^ (1 - α)` appearing in `x(t) = W(t)^{1/(1-α)}`
for the Cobb–Douglas mode. -/
noncomputable def hybridW (α x₀ t : ℝ) : ℝ := (1 - α) * t + x₀ ^ (1 - α)

/-- Critical horizon `T_crit = (1 - α x₀ ^ (1 - α)) / (α (1 - α))` separating Cases `(b)`, `(c)`,
and `(d)` (`2-2-PMP.tex:126,139,152`). -/
noncomputable def hybridTCrit (α x₀ : ℝ) : ℝ := (1 - α * x₀ ^ (1 - α)) / (α * (1 - α))

/-- Constant mode-`0` (linear regime) partition `(Icc 0 T, ∅)` on `[0, T]`. -/
@[expose]
noncomputable def constMode0Partition (T : ℝ) (hT : 0 < T) : PartitionK 2 (Icc 0 T) where
  part s := if s = 0 then Icc 0 T else ∅
  piecewise s := by
    fin_cases s
    · exact ⟨{(0, T, true)}, by simp [hT], by simp⟩
    · exact ⟨∅, by simp, by simp⟩
  iUnion_eq := by
    ext t; simp
  pairwise_disjoint := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢

/-- Constant mode-`1` (concave Cobb–Douglas regime) partition `(∅, Icc 0 T)` on `[0, T]`. -/
@[expose]
noncomputable def constMode1Partition (T : ℝ) (hT : 0 < T) : PartitionK 2 (Icc 0 T) where
  part s := if s = 1 then Icc 0 T else ∅
  piecewise s := by
    fin_cases s
    · exact ⟨∅, by simp, by simp⟩
    · exact ⟨{(0, T, true)}, by simp [hT], by simp⟩
  iUnion_eq := by
    ext t; simp
  pairwise_disjoint := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢

/-- Switching partition `(Icc σ T, Ico 0 σ)` on `[0, T]` activating mode `1` on `[0, σ)` and
mode `0` on `[σ, T]`. -/
@[expose]
noncomputable def switch10Partition (σ T : ℝ) (h0σ : 0 < σ) (hσT : σ < T) :
    PartitionK 2 (Icc 0 T) where
  part s := if s = 0 then Icc σ T else Ico 0 σ
  piecewise s := by
    fin_cases s
    · exact ⟨{(σ, T, true)}, by simp [hσT], by simp⟩
    · exact ⟨{(0, σ, false)}, by simp [h0σ], by simp⟩
  iUnion_eq := by
    ext t
    simp only [mem_iUnion, Fin.exists_fin_two, Fin.isValue, ↓reduceIte, Fin.reduceEq, mem_Icc,
      mem_Ico]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h0σ.le.trans h1, h2⟩
      · exact ⟨h1, h2.le.trans hσT.le⟩
    · rintro ⟨h1, h2⟩
      rcases lt_or_ge t σ with hlt | hge
      · exact Or.inr ⟨h1, hlt⟩
      · exact Or.inl ⟨hge, h2⟩
  pairwise_disjoint := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2.not_ge h1.1
    · exact Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_ge h2.1
    · exact (hij rfl).elim

lemma hybridParameters_pos {α T x₀ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hx₀ : 0 < x₀)
    (hT : max 1 (x₀ ^ (1 - α) / α) < T) :
    0 < hybridTau1 T ∧ hybridTau1 T < T ∧
      0 < hybridTau2 α T x₀ ∧ hybridTau2 α T x₀ < T := by
  have hT1 : 1 < T := (le_max_left _ _).trans_lt hT
  have hT2 : x₀ ^ (1 - α) / α < T := (le_max_right _ _).trans_lt hT
  have hαT : x₀ ^ (1 - α) < α * T := by linarith [(div_lt_iff₀ hα₀).mp hT2]
  have hxpow : 0 < x₀ ^ (1 - α) := Real.rpow_pos_of_pos hx₀ _
  refine ⟨by dsimp [hybridTau1]; linarith, by dsimp [hybridTau1]; linarith,
    by dsimp [hybridTau2]; linarith, ?_⟩
  dsimp [hybridTau2]
  have hlt : α * T < T := mul_lt_of_lt_one_left (zero_lt_one.trans hT1) hα₁
  linarith

lemma hybridW_pos {α x₀ : ℝ} (hα₁ : α < 1) (hx₀ : 0 < x₀) {t : ℝ} (ht : 0 ≤ t) :
    0 < hybridW α x₀ t := by
  dsimp [hybridW]
  have h1 : 0 ≤ (1 - α) * t := mul_nonneg (sub_pos.mpr hα₁).le ht
  have h2 : 0 < x₀ ^ (1 - α) := Real.rpow_pos_of_pos hx₀ _
  linarith

lemma hybridSigma_pos {α x₀ : ℝ} (hα₁ : α < 1) (hx₀ : 0 < x₀) (hx₁ : x₀ < 1) :
    0 < hybridSigma α x₀ := by
  dsimp [hybridSigma]
  have hxp : x₀ ^ (1 - α) < 1 := Real.rpow_lt_one hx₀.le hx₁ (sub_pos.mpr hα₁)
  exact div_pos (sub_pos.mpr hxp) (sub_pos.mpr hα₁)

lemma hybridW_sigma {α x₀ : ℝ} (hα₁ : α < 1) :
    hybridW α x₀ (hybridSigma α x₀) = 1 := by
  dsimp [hybridW, hybridSigma]
  have hne : 1 - α ≠ 0 := (sub_pos.mpr hα₁).ne'
  rw [mul_div_cancel₀ _ hne]
  ring

lemma hybridW_tau2 {α T x₀ : ℝ} :
    hybridW α x₀ (hybridTau2 α T x₀) = α * (T - hybridTau2 α T x₀) := by
  dsimp [hybridW, hybridTau2]; ring

lemma hybridW_T_eq_T_sub_tau2 {α T x₀ : ℝ} :
    hybridW α x₀ T = T - hybridTau2 α T x₀ := by
  dsimp [hybridW, hybridTau2]; ring

lemma hybridTau2_lt_sigma_iff {α T x₀ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    hybridTau2 α T x₀ < hybridSigma α x₀ ↔ T < hybridTCrit α x₀ := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  have hα1α : 0 < α * (1 - α) := mul_pos hα₀ h1α
  dsimp [hybridTau2, hybridSigma, hybridTCrit]
  rw [lt_div_iff₀ h1α, lt_div_iff₀ hα1α]
  constructor <;> intro h <;> nlinarith

lemma hybridTau2_eq_sigma_iff {α T x₀ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    hybridTau2 α T x₀ = hybridSigma α x₀ ↔ T = hybridTCrit α x₀ := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  have hα1α : 0 < α * (1 - α) := mul_pos hα₀ h1α
  dsimp [hybridTau2, hybridSigma, hybridTCrit]
  rw [eq_div_iff h1α.ne', eq_div_iff hα1α.ne']
  constructor <;> intro h <;> nlinarith

lemma hybridSigma_lt_tau1_of_tCrit_le {α T x₀ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hT : hybridTCrit α x₀ ≤ T) :
    hybridSigma α x₀ < hybridTau1 T := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  have hα1α : 0 < α * (1 - α) := mul_pos hα₀ h1α
  have hle : (1 - α * x₀ ^ (1 - α)) / (α * (1 - α)) ≤ T := hT
  have hdiff : (1 - α) / α =
      (1 - α * x₀ ^ (1 - α)) / (α * (1 - α)) - 1 - (1 - x₀ ^ (1 - α)) / (1 - α) := by
    field_simp [hα₀.ne', h1α.ne']; ring
  have hpos : 0 < (1 - α) / α := div_pos h1α hα₀
  dsimp [hybridTau1, hybridSigma]
  linarith

lemma hybridTCrit_gt_bounds {α x₀ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hx₀ : 0 < x₀)
    (hx₁ : x₀ < 1) :
    max 1 (x₀ ^ (1 - α) / α) < hybridTCrit α x₀ := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  have hxp1 : x₀ ^ (1 - α) < 1 := Real.rpow_lt_one hx₀.le hx₁ h1α
  have hα1α : 0 < α * (1 - α) := mul_pos hα₀ h1α
  dsimp [hybridTCrit]
  refine max_lt ?_ ?_
  · rw [one_lt_div hα1α]
    have h1 : α * (1 - α) < 1 - α := mul_lt_of_lt_one_left h1α hα₁
    nlinarith
  · rw [div_lt_div_iff₀ hα₀ hα1α]
    nlinarith

lemma hybridIsLipRegularWith_of_pos {α T x₀ : ℝ} {x_star : ℝ → ℝ} {γ : ℝ} (_hT : 0 < T)
    (hγ : 0 < γ) (hpos : ∀ t ∈ Icc 0 T, γ < x_star t) :
    (hybridInvestmentProblem α T x₀).IsLipRegularWith x_star γ := by
  rw [MultiprocessProblem.isLipRegularWith_iff]
  refine ⟨hγ, fun s ↦ ?_⟩
  let D : Set (ℝ × ℝ × ℝ) := {q | q.1 ∈ Icc 0 T ∧ ‖q.2.1 - x_star q.1‖ < γ}
  have hq_pos : ∀ q ∈ D, 0 < q.2.1 := fun q hq ↦ by
    have ⟨hq1, hq2⟩ := hq
    have h1 := hpos q.1 hq1
    rw [Real.norm_eq_abs, abs_sub_lt_iff] at hq2
    linarith
  have hq_ne : ∀ q ∈ D, q.2.1 ≠ 0 := fun q hq ↦ (hq_pos q hq).ne'
  have hcont_q1 : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ q.2.1) D :=
    (continuous_fst.comp continuous_snd).continuousOn
  have hcont_q2 : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ q.2.2) D :=
    (continuous_snd.comp continuous_snd).continuousOn
  fin_cases s
  · change ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ -(1 - q.2.2) * q.2.1) D ∧
      ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ q.2.2 * q.2.1) D ∧ _ ∧
      ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ fderiv ℝ
        (fun y ↦ -(1 - q.2.2) * y) q.2.1) D ∧
      ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ fderiv ℝ
        (fun y ↦ q.2.2 * y) q.2.1) D
    refine ⟨((continuousOn_const.sub hcont_q2).neg).mul hcont_q1, hcont_q2.mul hcont_q1, ?_, ?_, ?_⟩
    · intro t _ x _ v
      exact ⟨((hasDerivAt_id x).const_mul (-(1 - v))).differentiableAt,
        ((hasDerivAt_id x).const_mul v).differentiableAt⟩
    · have heq : EqOn (fun q : ℝ × ℝ × ℝ ↦ fderiv ℝ (fun y ↦ -(1 - q.2.2) * y) q.2.1)
          (fun q : ℝ × ℝ × ℝ ↦ (-(1 - q.2.2)) • ContinuousLinearMap.id ℝ ℝ) D := fun q _ ↦ by
        dsimp only
        have hd : HasDerivAt (fun y : ℝ ↦ -(1 - q.2.2) * y) (-(1 - q.2.2)) q.2.1 := by
          simpa using (hasDerivAt_id q.2.1).const_mul (-(1 - q.2.2))
        rw [hd.hasFDerivAt.fderiv]
        ext; simp
      exact (ContinuousOn.smul (continuousOn_const.sub hcont_q2).neg
        continuousOn_const).congr heq
    · have heq : EqOn (fun q : ℝ × ℝ × ℝ ↦ fderiv ℝ (fun y ↦ q.2.2 * y) q.2.1)
          (fun q : ℝ × ℝ × ℝ ↦ q.2.2 • ContinuousLinearMap.id ℝ ℝ) D := fun q _ ↦ by
        dsimp only
        have hd : HasDerivAt (fun y : ℝ ↦ q.2.2 * y) q.2.2 q.2.1 := by
          simpa using (hasDerivAt_id q.2.1).const_mul q.2.2
        rw [hd.hasFDerivAt.fderiv]
        ext; simp
      exact (ContinuousOn.smul hcont_q2 continuousOn_const).congr heq
  · change ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ -(1 - q.2.2) * (q.2.1 ^ α)) D ∧
      ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ q.2.2 * (q.2.1 ^ α)) D ∧ _ ∧
      ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ fderiv ℝ
        (fun y ↦ -(1 - q.2.2) * (y ^ α)) q.2.1) D ∧
      ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ fderiv ℝ
        (fun y ↦ q.2.2 * (y ^ α)) q.2.1) D
    refine ⟨((continuousOn_const.sub hcont_q2).neg).mul
        (hcont_q1.rpow_const fun q hq ↦ Or.inl (hq_ne q hq)),
      hcont_q2.mul (hcont_q1.rpow_const fun q hq ↦ Or.inl (hq_ne q hq)), ?_, ?_, ?_⟩
    · intro t ht x hx v
      have hx_ne : x ≠ 0 := hq_ne (t, x, v) ⟨ht, hx⟩
      exact ⟨((Real.hasDerivAt_rpow_const (p := α) (Or.inl hx_ne)).const_mul
          (-(1 - v))).differentiableAt,
        ((Real.hasDerivAt_rpow_const (p := α) (Or.inl hx_ne)).const_mul v).differentiableAt⟩
    · have heq : EqOn (fun q : ℝ × ℝ × ℝ ↦ fderiv ℝ
          (fun y ↦ -(1 - q.2.2) * (y ^ α)) q.2.1)
          (fun q : ℝ × ℝ × ℝ ↦ (-(1 - q.2.2) * (α * q.2.1 ^ (α - 1))) •
            ContinuousLinearMap.id ℝ ℝ) D := fun q hq ↦ by
        dsimp only
        rw [((Real.hasDerivAt_rpow_const (p := α) (Or.inl (hq_ne q hq))).const_mul
          (-(1 - q.2.2))).hasFDerivAt.fderiv]
        ext; simp
      have hcont_c : ContinuousOn
          (fun q : ℝ × ℝ × ℝ ↦ -(1 - q.2.2) * (α * q.2.1 ^ (α - 1))) D :=
        ((continuousOn_const.sub hcont_q2).neg).mul
          (continuousOn_const.mul (hcont_q1.rpow_const fun q hq ↦ Or.inl (hq_ne q hq)))
      exact (ContinuousOn.smul hcont_c continuousOn_const).congr heq
    · have heq : EqOn (fun q : ℝ × ℝ × ℝ ↦ fderiv ℝ (fun y ↦ q.2.2 * (y ^ α)) q.2.1)
          (fun q : ℝ × ℝ × ℝ ↦ (q.2.2 * (α * q.2.1 ^ (α - 1))) •
            ContinuousLinearMap.id ℝ ℝ) D := fun q hq ↦ by
        dsimp only
        rw [((Real.hasDerivAt_rpow_const (p := α) (Or.inl (hq_ne q hq))).const_mul
          q.2.2).hasFDerivAt.fderiv]
        ext; simp
      have hcont_c : ContinuousOn
          (fun q : ℝ × ℝ × ℝ ↦ q.2.2 * (α * q.2.1 ^ (α - 1))) D :=
        hcont_q2.mul
          (continuousOn_const.mul (hcont_q1.rpow_const fun q hq ↦ Or.inl (hq_ne q hq)))
      exact (ContinuousOn.smul hcont_c continuousOn_const).congr heq

lemma hybridModePontryagin_zero (α T x₀ t x u p : ℝ) :
    multiprocessModePontryagin (hybridInvestmentProblem α T x₀) 0 t x u p =
      ((p - 1) * u + 1) * x := by
  simp only [multiprocessModePontryagin_apply, hybridInvestmentProblem, RCLike.inner_apply,
    conj_trivial, ↓reduceIte]
  ring

lemma hybridModePontryagin_one (α T x₀ t x u p : ℝ) :
    multiprocessModePontryagin (hybridInvestmentProblem α T x₀) 1 t x u p =
      ((p - 1) * u + 1) * (x ^ α) := by
  simp only [multiprocessModePontryagin_apply, hybridInvestmentProblem, RCLike.inner_apply,
    conj_trivial, Fin.reduceEq, ↓reduceIte]
  ring

lemma hybridPontryagin_le_max_mul {α T x₀ t x u p : ℝ} (hx : 0 < x) (hu : u ∈ Icc (0 : ℝ) 1)
    (s : Fin 2) :
    multiprocessModePontryagin (hybridInvestmentProblem α T x₀) s t x u p ≤
      max p 1 * max x (x ^ α) := by
  have hpu : (p - 1) * u + 1 ≤ max p 1 := by
    rcases le_total p 1 with hp | hp
    · rw [max_eq_right hp]
      have : (p - 1) * u ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hp) hu.1
      linarith
    · rw [max_eq_left hp]
      have : (p - 1) * u ≤ (p - 1) * 1 := mul_le_mul_of_nonneg_left hu.2 (sub_nonneg.mpr hp)
      linarith
  fin_cases s <;> dsimp
  · rw [hybridModePontryagin_zero]
    exact (mul_le_mul_of_nonneg_right hpu hx.le).trans
      (mul_le_mul_of_nonneg_left (le_max_left x (x ^ α)) (le_max_of_le_right zero_le_one))
  · rw [hybridModePontryagin_one]
    exact (mul_le_mul_of_nonneg_right hpu (Real.rpow_pos_of_pos hx α).le).trans
      (mul_le_mul_of_nonneg_left (le_max_right x (x ^ α)) (le_max_of_le_right zero_le_one))

lemma hybridHamiltonian_bddAbove (α T x₀ t x p : ℝ) (hx : 0 < x) :
    BddAbove {r : ℝ | ∃ s : Fin 2, ∃ v ∈ (hybridInvestmentProblem α T x₀).U s,
      r = multiprocessModePontryagin (hybridInvestmentProblem α T x₀) s t x v p} := by
  refine ⟨max p 1 * max x (x ^ α), ?_⟩
  rintro _ ⟨s, v, hv, rfl⟩
  exact hybridPontryagin_le_max_mul hx hv s

/-- Exact supremum Hamiltonian formula (`2-4-Arrow.tex:56`):
`ℋ^M(t, x, p) = max p 1 * max x (x ^ α)` for all `x > 0`. -/
theorem hybridHamiltonian_eq (α T x₀ t x p : ℝ) (hx : 0 < x) :
    multiprocessHamiltonian (hybridInvestmentProblem α T x₀) t x p =
      max p 1 * max x (x ^ α) := by
  rw [multiprocessHamiltonian_apply]
  refine le_antisymm (csSup_le ⟨_, ⟨0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩ fun r hr ↦ ?_) ?_
  · rcases hr with ⟨s, v, hv, rfl⟩
    exact hybridPontryagin_le_max_mul hx hv s
  · rcases le_total p 1 with hp | hp <;> rcases le_total x (x ^ α) with hxα | hxα
    · refine le_csSup (hybridHamiltonian_bddAbove α T x₀ t x p hx)
        ⟨1, 0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      rw [hybridModePontryagin_one, max_eq_right hp, max_eq_right hxα]; ring
    · refine le_csSup (hybridHamiltonian_bddAbove α T x₀ t x p hx)
        ⟨0, 0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      rw [hybridModePontryagin_zero, max_eq_right hp, max_eq_left hxα]; ring
    · refine le_csSup (hybridHamiltonian_bddAbove α T x₀ t x p hx)
        ⟨1, 1, ⟨zero_le_one, le_rfl⟩, ?_⟩
      rw [hybridModePontryagin_one, max_eq_left hp, max_eq_right hxα]; ring
    · refine le_csSup (hybridHamiltonian_bddAbove α T x₀ t x p hx)
        ⟨0, 1, ⟨zero_le_one, le_rfl⟩, ?_⟩
      rw [hybridModePontryagin_zero, max_eq_left hp, max_eq_left hxα]; ring

/-- Branching formula `max x (x ^ α) = if x < 1 then x ^ α else x` (`2-4-Arrow.tex:58`). -/
theorem hybridMaxState_eq_ite {α x : ℝ} (_hα₀ : 0 < α) (hα₁ : α < 1) (hx : 0 < x) :
    max x (x ^ α) = if x < 1 then x ^ α else x := by
  split_ifs with hlt
  · have hxα : x < x ^ α := by
      simpa using Real.rpow_lt_rpow_of_exponent_gt hx hlt hα₁
    exact max_eq_right hxα.le
  · have hge : 1 ≤ x := not_lt.mp hlt
    rcases hge.eq_or_lt with rfl | hgt
    · simp
    · have hxα : x ^ α < x := by
        simpa using Real.rpow_lt_rpow_of_exponent_lt hgt hα₁
      exact max_eq_left hxα.le

/-- Control switching characterization and refutation of the two typographical errors in
`2-2-PMP.tex:100,103`:
1. `2-2-PMP.tex:103` swaps `p < 1` and `p > 1`: maximizing `u ↦ ((p - 1) * u + 1) * c` (`c > 0`) on
   `[0, 1]` selects `u = 1` iff `p > 1` (not `p < 1`) and `u = 0` iff `p < 1` (not `p > 1`).
2. `2-2-PMP.tex:100` omits `+ 1`: `sup_{u ∈ [0, 1]} ((p - 1) * u) * max x (x ^ α)` equals
   `max (p - 1) 0 * max x (x ^ α)`, which is strictly smaller than the true Hamiltonian
   `ℋ^M(t, x, p)` by `max x (x ^ α) > 0` whenever `p ≥ 1` and `x > 0`. -/
theorem hybridControl_switching_erratum_2_2_pmp :
    (∀ p c : ℝ, 0 < c →
      (1 < p → ((p - 1) * 0 + 1) * c < ((p - 1) * 1 + 1) * c) ∧
      (p < 1 → ((p - 1) * 1 + 1) * c < ((p - 1) * 0 + 1) * c)) ∧
    (∀ α T x₀ t x p : ℝ, 0 < x → 1 ≤ p →
      multiprocessHamiltonian (hybridInvestmentProblem α T x₀) t x p -
        (sSup {r : ℝ | ∃ u ∈ Icc (0 : ℝ) 1, r = ((p - 1) * u) * max x (x ^ α)}) =
          max x (x ^ α)) := by
  refine ⟨fun p c hc ↦ ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩, fun α T x₀ t x p hx hp ↦ ?_⟩
  · nlinarith
  · nlinarith
  · rw [hybridHamiltonian_eq α T x₀ t x p hx, max_eq_left hp]
    have hsup : sSup {r : ℝ | ∃ u ∈ Icc (0 : ℝ) 1, r = ((p - 1) * u) * max x (x ^ α)} =
        (p - 1) * max x (x ^ α) := by
      refine le_antisymm (csSup_le ⟨0, ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩⟩ ?_) ?_
      · rintro _ ⟨u, hu, rfl⟩
        have hm := le_max_left x (x ^ α)
        exact mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right (sub_nonneg.mpr hp) hu.2) (hx.le.trans hm)
      · exact le_csSup ⟨(p - 1) * max x (x ^ α), by
          rintro _ ⟨u, hu, rfl⟩
          exact mul_le_mul_of_nonneg_right
            (mul_le_of_le_one_right (sub_nonneg.mpr hp) hu.2)
            (hx.le.trans (le_max_left _ _))⟩ ⟨1, ⟨zero_le_one, le_rfl⟩, by ring⟩
    rw [hsup]; ring

/-- Non-concavity of the supremum Hamiltonian `ℋ^M(t, ·, p)` at `x = 1` (`2-4-Arrow.tex:59`):
for `0 < α < 1` and every `γ > 0`, `ℋ^M(t, ·, p)` fails to be concave on `ball 1 γ`. -/
theorem hybridHamiltonian_not_concaveOn_at_one {α T x₀ t p γ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hγ : 0 < γ) :
    ¬ ConcaveOn ℝ (Metric.ball (1 : ℝ) γ)
      (fun x ↦ multiprocessHamiltonian (hybridInvestmentProblem α T x₀) t x p) := by
  intro hconc
  let δ : ℝ := min (1 / 2) (γ / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (half_pos hγ)
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_γ : δ < γ := (min_le_right _ _).trans_lt (half_lt_self hγ)
  have hmem_L : 1 - δ ∈ Metric.ball (1 : ℝ) γ := by
    rw [Metric.mem_ball, Real.dist_eq, show 1 - δ - 1 = -δ by ring, abs_neg, abs_of_pos hδ_pos]
    exact hδ_γ
  have hmem_R : 1 + δ ∈ Metric.ball (1 : ℝ) γ := by
    rw [Metric.mem_ball, Real.dist_eq, show 1 + δ - 1 = δ by ring, abs_of_pos hδ_pos]
    exact hδ_γ
  have hL_pos : 0 < 1 - δ := by linarith
  have hR_pos : 0 < 1 + δ := by linarith
  have hineq := hconc.2 hmem_L hmem_R (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hineq
  rw [show (1 / 2 : ℝ) * (1 - δ) + (1 / 2) * (1 + δ) = 1 by ring,
    hybridHamiltonian_eq α T x₀ t (1 - δ) p hL_pos,
    hybridHamiltonian_eq α T x₀ t (1 + δ) p hR_pos,
    hybridHamiltonian_eq α T x₀ t 1 p zero_lt_one,
    hybridMaxState_eq_ite hα₀ hα₁ hL_pos, ite_eq_left (by linarith),
    hybridMaxState_eq_ite hα₀ hα₁ hR_pos, ite_eq_right (by linarith),
    hybridMaxState_eq_ite hα₀ hα₁ zero_lt_one, ite_eq_right (lt_irrefl 1)] at hineq
  have hpow_gt : 1 - δ < (1 - δ) ^ α := by
    simpa using Real.rpow_lt_rpow_of_exponent_gt hL_pos (by linarith) hα₁
  have hp1 : 0 < max p 1 := lt_of_lt_of_le zero_lt_one (le_max_right p 1)
  have hLHS : 1 < (1 / 2 : ℝ) * ((1 - δ) ^ α) + (1 / 2) * (1 + δ) := by linarith
  have hRHS : max p 1 * 1 < (1 / 2 : ℝ) * (max p 1 * ((1 - δ) ^ α)) +
      (1 / 2) * (max p 1 * (1 + δ)) := by nlinarith
  linarith

lemma hybridHamiltonian_concaveOn_ball_gt_one {α T x₀ t p c γ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (_hγ : 0 < γ) (hgt : 1 + γ ≤ c) :
    ConcaveOn ℝ (Metric.ball c γ)
      (fun x ↦ multiprocessHamiltonian (hybridInvestmentProblem α T x₀) t x p) := by
  have heq : EqOn (fun x ↦ multiprocessHamiltonian (hybridInvestmentProblem α T x₀) t x p)
      (fun x ↦ max p 1 * x) (Metric.ball c γ) := fun x hx ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hx
    have hx1 : 1 < x := by linarith
    dsimp only
    rw [hybridHamiltonian_eq α T x₀ t x p (zero_lt_one.trans hx1),
      hybridMaxState_eq_ite hα₀ hα₁ (zero_lt_one.trans hx1), ite_eq_right (not_lt.mpr hx1.le)]
  have hconc : ConcaveOn ℝ (Metric.ball c γ) (fun x ↦ max p 1 * x) := by
    refine ⟨convex_ball c γ, fun x _ y _ a b _ _ hab ↦ ?_⟩
    simp only [smul_eq_mul]
    linarith [show max p 1 * (a * x + b * y) = a * (max p 1 * x) + b * (max p 1 * y) by ring]
  exact hconc.congr heq.symm

lemma hybridHamiltonian_concaveOn_ball_Ioo {α T x₀ t p c γ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (_hγ : 0 < γ) (hpos : γ ≤ c) (hlt : c + γ ≤ 1) :
    ConcaveOn ℝ (Metric.ball c γ)
      (fun x ↦ multiprocessHamiltonian (hybridInvestmentProblem α T x₀) t x p) := by
  have heq : EqOn (fun x ↦ multiprocessHamiltonian (hybridInvestmentProblem α T x₀) t x p)
      (fun x ↦ max p 1 * (x ^ α)) (Metric.ball c γ) := fun x hx ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hx
    have hx0 : 0 < x := by linarith
    have hx1 : x < 1 := by linarith
    dsimp only
    rw [hybridHamiltonian_eq α T x₀ t x p hx0, hybridMaxState_eq_ite hα₀ hα₁ hx0, ite_eq_left hx1]
  have hconc_rpow : ConcaveOn ℝ (Metric.ball c γ) (fun x : ℝ ↦ x ^ α) :=
    (Real.concaveOn_rpow hα₀.le hα₁.le).subset (fun x hx ↦ by
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hx
      change 0 ≤ x; linarith) (convex_ball c γ)
  exact (hconc_rpow.smul (le_max_of_le_right zero_le_one)).congr heq.symm

lemma hybridInvestmentProblem_t₀ (α T x₀ : ℝ) :
    (hybridInvestmentProblem α T x₀).t₀ = 0 := by rfl

lemma hybridInvestmentProblem_t₁ (α T x₀ : ℝ) :
    (hybridInvestmentProblem α T x₀).t₁ = T := by rfl

lemma hybridInvestmentProblem_x₀ (α T x₀ : ℝ) :
    (hybridInvestmentProblem α T x₀).x₀ = x₀ := by rfl

lemma hybridInvestmentProblem_U (α T x₀ : ℝ) (s : Fin 2) :
    (hybridInvestmentProblem α T x₀).U s = Icc 0 1 := by rfl

lemma hybridInvestmentProblem_f (α T x₀ : ℝ) (s : Fin 2) (t x u : ℝ) :
    (hybridInvestmentProblem α T x₀).f s t x u =
      if s = 0 then -(1 - u) * x else -(1 - u) * (x ^ α) := by rfl

lemma hybridInvestmentProblem_φ (α T x₀ : ℝ) (s : Fin 2) (t x u : ℝ) :
    (hybridInvestmentProblem α T x₀).φ s t x u =
      if s = 0 then u * x else u * (x ^ α) := by rfl

lemma hybridTau1_apply (T : ℝ) : hybridTau1 T = T - 1 := by rfl

lemma hybridTau1_lt (T : ℝ) : hybridTau1 T < T := by rw [hybridTau1_apply]; linarith

lemma hybridTau2_apply (α T x₀ : ℝ) : hybridTau2 α T x₀ = α * T - x₀ ^ (1 - α) := by rfl

lemma hybridSigma_apply (α x₀ : ℝ) :
    hybridSigma α x₀ = (1 - x₀ ^ (1 - α)) / (1 - α) := by rfl

lemma hybridW_apply (α x₀ t : ℝ) :
    hybridW α x₀ t = (1 - α) * t + x₀ ^ (1 - α) := by rfl

lemma hybridTCrit_apply (α x₀ : ℝ) :
    hybridTCrit α x₀ = (1 - α * x₀ ^ (1 - α)) / (α * (1 - α)) := by rfl

end ProblemAndHamiltonian

end Papers.arxiv_2503_07134
