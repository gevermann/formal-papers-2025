module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenyi Li, Zichen Wang, Yifan Bai, Yunxi
   Duan, Yuqing Gao, Pengfei Hao, Zaiwen Wen, "Formalization of Algorithms for Optimization with
   Block Structures", arXiv:2503.18806, https://arxiv.org/abs/2503.18806. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_18806.Subdifferential
public import PaperLib.Analysis.GradientFlow.KurdykaLojasiewicz.Basic
public import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff

import PaperLib.Optimization.VariationalAnalysis.LojasiewiczExponent
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Kurdyka–Łojasiewicz Property and KL Functions

This module formalizes Section 3 of *Formalization of Algorithms for Optimization with Block
Structures* (`arXiv:2503.18806`), defining the family of concave desingularizing functions, the
pointwise Kurdyka–Łojasiewicz (KL) property, and KL functions on real inner product spaces, and
establishing the Hilbert-space equivalence bridges, the automatic KL property at noncritical
points, and the uniformized KL property on compact level sets under standard Lean axioms.

## Main Definitions

- `Papers.arxiv_2503_18806.desingularizingSet`: the set `Φ_η` of concave desingularizing
  functions on `[0, η)`, realized directly on `TauCeti.IsDesingularizingOn`.
- `Papers.arxiv_2503_18806.KLPoint`: pointwise Kurdyka–Łojasiewicz property at `u : E`.
- `Papers.arxiv_2503_18806.KLFunction`: KL property at every point of `activeDomain f`.

## Main Results

- `isDesingularizingOn_iff_contDiffOn`: equivalence between `TauCeti.IsDesingularizingOn` and the
  `C¹` characterization on `(0, η)`.
- `isDesingularizingOn_nonneg`: nonnegativity of desingularizing functions on `[0, η)`.
- `klPoint_iff_hasLocalSubdiffKLAt`, `klFunction_iff_isSubdiffKLFun`: exact bridges to
  `VariationalAnalysis.HasLocalSubdiffKLAt` and `VariationalAnalysis.IsSubdiffKLFun`.
- `klPoint_of_zero_notMem_limitingSubdiff`: KL property at noncritical points without
  lower semicontinuity assumptions.
- `uniformized_kl_property`: Bolte–Sabach–Teboulle uniformized KL property on compact
  constant-level sets.
-/

public section

namespace Papers.arxiv_2503_18806

open Filter Set
open scoped ENNReal Topology

/-! ### Desingularizing Functions -/

section Desingularizing

/-- The set `Φ_η` of concave desingularizing functions on `[0, η)`, realized directly on
`TauCeti.IsDesingularizingOn`. -/
def desingularizingSet (η : ℝ) : Set (ℝ → ℝ) :=
  {φ | TauCeti.IsDesingularizingOn η φ}

/-- Definitional unfolding of `desingularizingSet`. -/
theorem desingularizingSet_def (η : ℝ) :
    desingularizingSet η = {φ | TauCeti.IsDesingularizingOn η φ} := by
  rfl

/-- Membership characterization of `desingularizingSet`. -/
@[simp]
theorem mem_desingularizingSet_iff {η : ℝ} {φ : ℝ → ℝ} :
    φ ∈ desingularizingSet η ↔ TauCeti.IsDesingularizingOn η φ := by
  exact Iff.rfl

/-- Equivalence between `TauCeti.IsDesingularizingOn` and the `C¹` characterization on
`(0, η)`. -/
theorem isDesingularizingOn_iff_contDiffOn {η : ℝ} {φ : ℝ → ℝ} :
    TauCeti.IsDesingularizingOn η φ ↔
      0 < η ∧ φ 0 = 0 ∧ ContinuousOn φ (Set.Ico 0 η) ∧
        ConcaveOn ℝ (Set.Ico 0 η) φ ∧ ContDiffOn ℝ 1 φ (Set.Ioo 0 η) ∧
        ∀ r ∈ Set.Ioo 0 η, 0 < deriv φ r := by
  constructor
  · intro h
    exact ⟨h.eta_pos, h.map_zero, h.continuousOn, h.concaveOn,
      VariationalAnalysis.contDiffOn_one_of_isDesingularizingOn h, fun r hr ↦ h.deriv_pos hr⟩
  · rintro ⟨hη, h0, hcont, hconc, hc1, hpos⟩
    refine ⟨hη, h0, hcont, hconc, fun r hr ↦ ?_⟩
    have hdiff : DifferentiableAt ℝ φ r :=
      (hc1.differentiableOn (by simp)).differentiableAt (isOpen_Ioo.mem_nhds hr)
    exact ⟨hdiff, hpos r hr⟩

/-- Every desingularizing function on `[0, η)` is nonnegative on `[0, η)`. -/
theorem isDesingularizingOn_nonneg {η : ℝ} {φ : ℝ → ℝ}
    (h : TauCeti.IsDesingularizingOn η φ) :
    ∀ r ∈ Set.Ico 0 η, 0 ≤ φ r :=
  fun _ hr ↦ h.nonneg hr

end Desingularizing

/-! ### Kurdyka–Łojasiewicz Point and KL Function -/

section KL

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A function `f : E → ℝ` satisfies the Kurdyka–Łojasiewicz (KL) property at `u : E` if there
exist `η > 0`, a neighborhood `s ∈ 𝓝 u`, and a desingularizing function `φ ∈ desingularizingSet η`
such that
`1 ≤ ENNReal.ofReal (deriv φ (f x - f u)) * Metric.infEDist (0 : E) (limitingSubdiff f x)`
holds for all `x ∈ s` with `f u < f x < f u + η`. -/
def KLPoint (f : E → ℝ) (u : E) : Prop :=
  ∃ η > (0 : ℝ), ∃ s ∈ 𝓝 u, ∃ φ ∈ desingularizingSet η,
    ∀ x ∈ s ∩ {y | f u < f y ∧ f y < f u + η},
      1 ≤ ENNReal.ofReal (deriv φ (f x - f u)) *
        Metric.infEDist (0 : E) (limitingSubdiff f x)

/-- Definitional unfolding of `KLPoint`. -/
theorem klPoint_def (f : E → ℝ) (u : E) :
    KLPoint f u =
      (∃ η > (0 : ℝ), ∃ s ∈ 𝓝 u, ∃ φ ∈ desingularizingSet η,
        ∀ x ∈ s ∩ {y | f u < f y ∧ f y < f u + η},
          1 ≤ ENNReal.ofReal (deriv φ (f x - f u)) *
            Metric.infEDist (0 : E) (limitingSubdiff f x)) := by
  rfl

/-- Membership characterization of `KLPoint`. -/
theorem klPoint_iff {f : E → ℝ} {u : E} :
    KLPoint f u ↔
      ∃ η > (0 : ℝ), ∃ s ∈ 𝓝 u, ∃ φ ∈ desingularizingSet η,
        ∀ x ∈ s ∩ {y | f u < f y ∧ f y < f u + η},
          1 ≤ ENNReal.ofReal (deriv φ (f x - f u)) *
            Metric.infEDist (0 : E) (limitingSubdiff f x) := by
  exact Iff.rfl

/-- A function `f : E → ℝ` is a KL function if it satisfies `KLPoint f u` at every point `u` in
its active domain `activeDomain f`. -/
def KLFunction (f : E → ℝ) : Prop :=
  ∀ u ∈ activeDomain f, KLPoint f u

/-- Definitional unfolding of `KLFunction`. -/
theorem klFunction_def (f : E → ℝ) :
    KLFunction f = (∀ u ∈ activeDomain f, KLPoint f u) := by
  rfl

/-- Characterization of `KLFunction`. -/
theorem klFunction_iff {f : E → ℝ} :
    KLFunction f ↔ ∀ u ∈ activeDomain f, KLPoint f u := by
  exact Iff.rfl

end KL

/-! ### Hilbert-Space Bridges, Noncritical Points, and Uniformized KL Property -/

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma one_le_ofReal_mul_infEDist_iff {f : E → ℝ} {x : E} {c : ℝ} (hc : 0 < c) :
    1 ≤ ENNReal.ofReal c * Metric.infEDist (0 : E) (limitingSubdiff f x) ↔
      ∀ ξ ∈ VariationalAnalysis.limitingSubdiff (fun y ↦ (f y : EReal)) x,
        1 ≤ c * ‖ξ‖ := by
  by_cases hne : (limitingSubdiff f x).Nonempty
  · have hne' : (VariationalAnalysis.limitingSubdiff (fun y ↦ (f y : EReal)) x).Nonempty := by
      rw [← toDual_image_limitingSubdiff f x]
      exact hne.image _
    have hlt_top : Metric.infEDist (0 : E) (limitingSubdiff f x) ≠ ⊤ :=
      Metric.infEDist_ne_top hne
    have hinf :
        Metric.infEDist (0 : E) (limitingSubdiff f x) =
          ENNReal.ofReal (Metric.infDist (0 : E) (limitingSubdiff f x)) :=
      (ENNReal.ofReal_toReal hlt_top).symm
    rw [hinf, ← ENNReal.ofReal_mul hc.le, ← ENNReal.ofReal_one,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc.le Metric.infDist_nonneg),
      ← VariationalAnalysis.infDist_zero_image_toDual, toDual_image_limitingSubdiff,
      VariationalAnalysis.infDist_zero_limitingSubdiff_iff_forall_le hne' hc.le]
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hne' : VariationalAnalysis.limitingSubdiff (fun y ↦ (f y : EReal)) x = ∅ := by
      rw [← toDual_image_limitingSubdiff f x, hne, Set.image_empty]
    rw [hne, hne', Metric.infEDist_empty, ENNReal.mul_top (ENNReal.ofReal_pos.2 hc).ne']
    simp

/-- Exact bridge between `KLPoint` and `VariationalAnalysis.HasLocalSubdiffKLAt` on complete
real Hilbert spaces. -/
theorem klPoint_iff_hasLocalSubdiffKLAt {f : E → ℝ} {u : E} :
    KLPoint f u ↔ VariationalAnalysis.HasLocalSubdiffKLAt (fun y ↦ (f y : EReal)) u := by
  rw [klPoint_iff, VariationalAnalysis.hasLocalSubdiffKLAt_iff]
  constructor
  · rintro ⟨η, hη, s, hs, φ, hφ, hkl⟩
    rw [mem_desingularizingSet_iff] at hφ
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, s, hs, η, φ,
      VariationalAnalysis.satisfiesSubdiffKLOn_iff.2 ⟨hφ, fun x hx _ _ hval ξ hξ ↦ ?_⟩⟩
    simp only [EReal.toReal_coe] at hval ⊢
    have hmem : x ∈ s ∩ {y | f u < f y ∧ f y < f u + η} := ⟨hx, hval.1, hval.2⟩
    have hderiv_pos : 0 < deriv φ (f x - f u) :=
      hφ.deriv_pos ⟨sub_pos.2 hval.1, by linarith [hval.2]⟩
    exact (one_le_ofReal_mul_infEDist_iff hderiv_pos).1 (hkl x hmem) ξ hξ
  · rintro ⟨_, _, s, hs, η, φ, hsat⟩
    rw [VariationalAnalysis.satisfiesSubdiffKLOn_iff, EReal.toReal_coe] at hsat
    rcases hsat with ⟨hφ, hkl⟩
    refine ⟨η, hφ.eta_pos, s, hs, φ, mem_desingularizingSet_iff.2 hφ, fun x hx ↦ ?_⟩
    have hderiv_pos : 0 < deriv φ (f x - f u) :=
      hφ.deriv_pos ⟨sub_pos.2 hx.2.1, by linarith [hx.2.2]⟩
    refine (one_le_ofReal_mul_infEDist_iff hderiv_pos).2 fun ξ hξ ↦ ?_
    exact hkl x hx.1 (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
      (by simp [EReal.toReal_coe, hx.2.1, hx.2.2]) ξ hξ

/-- Exact bridge between `KLFunction` and `VariationalAnalysis.IsSubdiffKLFun` on complete real
Hilbert spaces. -/
theorem klFunction_iff_isSubdiffKLFun {f : E → ℝ} :
    KLFunction f ↔ VariationalAnalysis.IsSubdiffKLFun (fun y ↦ (f y : EReal)) := by
  rw [klFunction_iff, VariationalAnalysis.isSubdiffKLFun_iff]
  refine forall_congr' fun u ↦ ?_
  rw [mem_activeDomain_iff, ← toDual_image_limitingSubdiff f u, Set.image_nonempty,
    klPoint_iff_hasLocalSubdiffKLAt]

/-- The KL property holds automatically at every noncritical point `0 ∉ limitingSubdiff f x`,
without requiring lower semicontinuity of `f`. -/
theorem klPoint_of_zero_notMem_limitingSubdiff {f : E → ℝ} {x : E}
    (h : (0 : E) ∉ limitingSubdiff f x) : KLPoint f x := by
  rw [klPoint_iff_hasLocalSubdiffKLAt]
  refine VariationalAnalysis.hasLocalSubdiffKLAt_of_zero_notMem_limitingSubdiff
    (φ := fun y ↦ (f y : EReal)) (EReal.coe_ne_bot _) (EReal.coe_ne_top _) ?_
  intro h0
  apply h
  rw [mem_limitingSubdiff_iff_toDual, map_zero]
  exact h0

/-- **Uniformized Kurdyka–Łojasiewicz property**: if `Ω` is compact, `f` is constant on `Ω`, and
`f` satisfies the KL property at every point of `Ω`, then a single `ε > 0`, `η > 0`, and
desingularizing function `φ ∈ desingularizingSet η` work uniformly on the `ε`-neighborhood of `Ω`.
-/
theorem uniformized_kl_property {f : E → ℝ} {Ω : Set E}
    (hcomp : IsCompact Ω) (hkl : ∀ x ∈ Ω, KLPoint f x)
    (hconst : ∃ c : ℝ, ∀ x ∈ Ω, f x = c) :
    ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∃ φ ∈ desingularizingSet η,
      ∀ u ∈ Ω, ∀ x ∈ {y : E | (Metric.infEDist y Ω).toReal < ε} ∩
        {y | f u < f y ∧ f y < f u + η},
        1 ≤ ENNReal.ofReal (deriv φ (f x - f u)) *
          Metric.infEDist (0 : E) (limitingSubdiff f x) := by
  by_cases hΩ : Ω.Nonempty
  · obtain ⟨c, hc⟩ := hconst
    obtain ⟨ε, hε, η, φ, hsat⟩ :=
      VariationalAnalysis.exists_uniform_subdiffKL_of_isCompact
        (φ := fun y ↦ (f y : EReal)) (c_star := c) hcomp hΩ
        (fun x hx ↦ by rw [hc x hx])
        (fun x hx ↦ klPoint_iff_hasLocalSubdiffKLAt.1 (hkl x hx))
    rw [VariationalAnalysis.satisfiesSubdiffKLOn_iff] at hsat
    rcases hsat with ⟨hdes, hbound⟩
    refine ⟨ε, hε, η, hdes.eta_pos, φ, mem_desingularizingSet_iff.2 hdes, fun u hu x hx ↦ ?_⟩
    have hdist : Metric.infDist x Ω < ε := hx.1
    have hval : ((f x : EReal)).toReal ∈ Set.Ioo c (c + η) := by
      rw [EReal.toReal_coe, ← hc u hu]
      exact hx.2
    have hderiv_pos : 0 < deriv φ (f x - f u) :=
      hdes.deriv_pos ⟨sub_pos.2 hx.2.1, by linarith [hx.2.2]⟩
    refine (one_le_ofReal_mul_infEDist_iff hderiv_pos).2 fun ξ hξ ↦ ?_
    have h1 := hbound x hdist (EReal.coe_ne_bot _) (EReal.coe_ne_top _) hval ξ hξ
    rwa [EReal.toReal_coe, ← hc u hu] at h1
  · refine ⟨1, one_pos, 1, one_pos, TauCeti.lojasiewiczProfile 1 0,
      mem_desingularizingSet_iff.2
        (TauCeti.isDesingularizingOn_lojasiewiczProfile one_pos one_pos
          ⟨le_rfl, zero_lt_one⟩),
      fun u hu ↦ absurd ⟨u, hu⟩ hΩ⟩

end Hilbert

end Papers.arxiv_2503_18806
