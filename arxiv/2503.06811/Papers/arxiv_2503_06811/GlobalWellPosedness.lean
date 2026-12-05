module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Messoud Efendiev, Vitali Vougalter, "On the
   well-posedness of a certain model with the bi-Laplacian appearing in the Mathematical
   Biology", arXiv:2503.06811, https://arxiv.org/abs/2503.06811. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2503.06811/README.md.
-/

public import Papers.arxiv_2503_06811.ParabolicGluing
public import Papers.arxiv_2503_06811.WitnessesAndErrata

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Coherent Global Parabolic Space `W^{1,(4,2)}_{loc}`, Corollary 1.4, and Joint Witness

This module formalizes the projective local-in-time parabolic Sobolev space
`W^{1,(4,2)}_{loc}(ℝ × [0, ∞))`, proves the Fourier-support nontriviality theorem and **Corollary
1.4** (global well-posedness and nontriviality) for Efendiev and Vougalter (`arXiv:2503.06811`,
Section 1–2), and provides a joint intended-domain instantiation witnessing both **Theorem 1.3** and
**Corollary 1.4**:

1. **Coherent local-in-time space `ParabolicW142Loc` (`W^{1,(4,2)}_{loc}(ℝ × [0, ∞))`)**:
   * `ParabolicW142Loc`: projective system of finite-horizon functions `part S hS : ParabolicW142 S`
     compatible under `restrictParabolicW142`, together with `Zero` instance, `globalTrace`, and
     global trace continuity `continuousOn_globalTrace : ContinuousOn (globalTrace u) (Set.Ici 0)`.
2. **Global solution predicate and nontriviality**:
   * `IsGlobalBiLaplacianSolution` and `globalTrace_zero_of_isGlobalBiLaplacianSolution`.
   * `nontrivial_of_isBiLaplacianSolution_of_support_overlap`: if
     `volume (supp F̂(0, ·) ∩ supp Ĝ) ≠ 0`, any solution `w` on `[0, S]` (`S > 0`) satisfies
     `w.val ≠ 0` and `∃ t ∈ Set.Ioo 0 S, parabolicTrace S hS w t ≠ 0`.
3. **Corollary 1.4 (`corollary_1_4_global_wellPosedness`) and joint witness**:
   * Existence and uniqueness of `w : ParabolicW142Loc` solving `(1.1)`–`(1.2)` under the
     hypotheses of Theorem 1.3, plus global nontriviality under Fourier-support overlap.
   * `intended_domain_global_witness`: non-vacuous joint instantiation on `gaussianH4`,
     `gaussianKernel`, and `witnessReaction errataLipschitzConst` (`a = 0, b = 0, T = 1`).

## Main declarations

* `Papers.«arxiv-2503.06811».ParabolicW142Loc`
* `Papers.«arxiv-2503.06811».globalTrace`, `Papers.«arxiv-2503.06811».continuousOn_globalTrace`
* `Papers.«arxiv-2503.06811».IsGlobalBiLaplacianSolution`
* `Papers.«arxiv-2503.06811».nontrivial_of_isBiLaplacianSolution_of_support_overlap`
* `Papers.«arxiv-2503.06811».corollary_1_4_global_wellPosedness`
* `Papers.«arxiv-2503.06811».intended_domain_global_witness`

## Source correspondence

* `main.tex` (Corollary 1.4 and proof, lines 394–401, 1061–1070).

## Formalization notes

* Corollary 1.4 (`main.tex:397-398`, `1065-1066`) states global
  well-posedness in `W^{1,(4,2)}(ℝ × ℝ⁺)`. Because literal global-`L²(ℝ × (0, ∞))` membership fails
  under the theorem's hypotheses whenever `G * F(0, ·) ≠ 0` (witnessed by
  `errata_no_globalParabolicW142_solution` in `WitnessesAndErrata.lean`),
  `corollary_1_4_global_wellPosedness` formalizes the sharp time-stepping well-posedness in
  `ParabolicW142Loc` (`W^{1,(4,2)}_{loc}`).
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2503_06811

/-! ### Section 1: Coherent local-in-time space `ParabolicW142Loc` and global `L²` trace -/

/-- Local-in-time parabolic Sobolev space `W^{1,(4,2)}_{loc}(ℝ × [0, ∞))`, realized as the
projective limit of coherent finite-horizon restrictions `part S hS : ParabolicW142 S` for all
`S > 0`. -/
@[ext]
structure ParabolicW142Loc : Type where
  /-- Restriction of the global element to `ℝ × [0, S]` for every `S > 0`. -/
  part : ∀ S : ℝ, 0 < S → ParabolicW142 S
  /-- Restriction coherence: for `0 < S₁ ≤ S₂`, restricting `part S₂` to `[0, S₁]` yields
  `part S₁`. -/
  coherent : ∀ {S₁ S₂ : ℝ} (hS₁ : 0 < S₁) (hS₁₂ : S₁ ≤ S₂),
    restrictParabolicW142 hS₁ hS₁₂ (part S₂ (lt_of_lt_of_le hS₁ hS₁₂)) = part S₁ hS₁

instance : Zero ParabolicW142Loc where
  zero :=
    { part := fun _ _ ↦ 0
      coherent := fun hS₁ hS₁₂ ↦ restrictParabolicW142_zero hS₁ hS₁₂ }

/-- Horizon projection of `(0 : ParabolicW142Loc)` equals `0 : ParabolicW142 S`. -/
@[simp]
theorem zero_part (S : ℝ) (hS : 0 < S) : (0 : ParabolicW142Loc).part S hS = 0 :=
  rfl

/-- Canonical global `L²(ℝ)` trace of `u : ParabolicW142Loc` at `t ≥ 0` (extended by `0` for
`t < 0`). -/
def globalTrace (u : ParabolicW142Loc) (t : ℝ) : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ) :=
  if _ht : 0 ≤ t then
    parabolicTrace (t + 1) (by linarith) (u.part (t + 1) (by linarith)) t
  else
    0

/-- For every horizon `S > 0` and `t ∈ [0, S]`, `globalTrace u t` agrees with the finite-horizon
trace `parabolicTrace S hS (u.part S hS) t`. -/
theorem globalTrace_eq (u : ParabolicW142Loc) {S : ℝ} (hS : 0 < S) {t : ℝ}
    (ht : t ∈ Set.Icc 0 S) :
    globalTrace u t = parabolicTrace S hS (u.part S hS) t := by
  have ht1 : 0 < t + 1 := by linarith [ht.1]
  let T : ℝ := max (t + 1) S
  have hT : 0 < T := lt_of_lt_of_le hS (le_max_right _ _)
  have h1 : t + 1 ≤ T := le_max_left _ _
  have h2 : S ≤ T := le_max_right _ _
  have hc1 : parabolicTrace (t + 1) ht1 (u.part (t + 1) ht1) t =
      parabolicTrace T hT (u.part T hT) t := by
    rw [← u.coherent ht1 h1]
    exact parabolicTrace_restrictParabolicW142 ht1 h1 (u.part T hT) ⟨ht.1, by linarith⟩
  have hc2 : parabolicTrace S hS (u.part S hS) t =
      parabolicTrace T hT (u.part T hT) t := by
    rw [← u.coherent hS h2]
    exact parabolicTrace_restrictParabolicW142 hS h2 (u.part T hT) ht
  unfold globalTrace
  split_ifs
  · exact hc1.trans hc2.symm
  · exact absurd ht.1 ‹_›

/-- For every `u : ParabolicW142Loc`, `globalTrace u` is continuous on `[0, ∞)` with values in
`L²(ℝ)`. -/
theorem continuousOn_globalTrace (u : ParabolicW142Loc) :
    ContinuousOn (globalTrace u) (Set.Ici 0) := by
  intro t ht
  have hS : 0 < t + 1 := by linarith [Set.mem_Ici.mp ht]
  have hcont_loc : ContinuousWithinAt
      (parabolicTrace (t + 1) hS (u.part (t + 1) hS)) (Set.Icc 0 (t + 1)) t :=
    (continuousOn_parabolicTrace hS (u.part (t + 1) hS)).continuousWithinAt
      ⟨Set.mem_Ici.mp ht, by linarith⟩
  have hmem_nhds : Set.Icc 0 (t + 1) ∈ 𝓝[Set.Ici 0] t := by
    rw [show Set.Icc (0 : ℝ) (t + 1) = Set.Ici 0 ∩ Set.Iic (t + 1) by
      ext r; simp only [Set.mem_Icc, Set.mem_inter_iff, Set.mem_Ici, Set.mem_Iic]]
    exact inter_mem_nhdsWithin (Set.Ici 0) (Iic_mem_nhds (by linarith : t < t + 1))
  have hcont_ici : ContinuousWithinAt
      (parabolicTrace (t + 1) hS (u.part (t + 1) hS)) (Set.Ici 0) t :=
    hcont_loc.mono_of_mem_nhdsWithin hmem_nhds
  have hev : parabolicTrace (t + 1) hS (u.part (t + 1) hS) =ᶠ[𝓝[Set.Ici 0] t]
      globalTrace u := by
    filter_upwards [hmem_nhds] with r hr
    exact (globalTrace_eq u hS hr).symm
  exact hcont_ici.congr_of_eventuallyEq hev.symm
    (globalTrace_eq u hS ⟨Set.mem_Ici.mp ht, by linarith⟩)

/-! ### Section 2: Global solution predicate and Fourier-support nontriviality -/

/-- Global-in-time solution predicate in `W^{1,(4,2)}_{loc}(ℝ × [0, ∞))`: every finite-horizon
projection `w.part S hS` solves `(1.1)`–`(1.2)` on `[0, S]`. -/
def IsGlobalBiLaplacianSolution (a b : ℝ) (G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4)
    {F : ℝ → ℝ → ℝ} {k l : ℝ} {h : ℝ → ℝ} (hF : ReactionAssumptions F k l h)
    (u₀ : SpaceH4) (w : ParabolicW142Loc) : Prop :=
  ∀ {S : ℝ} (hS : 0 < S), IsBiLaplacianSolution hS a b G hF u₀ (w.part S hS)

/-- Definitional unfolding of `IsGlobalBiLaplacianSolution`. -/
theorem isGlobalBiLaplacianSolution_def (a b : ℝ)
    (G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4)
    {F : ℝ → ℝ → ℝ} {k l : ℝ} {h : ℝ → ℝ} (hF : ReactionAssumptions F k l h)
    (u₀ : SpaceH4) (w : ParabolicW142Loc) :
    IsGlobalBiLaplacianSolution a b G hF u₀ w =
      ∀ {S : ℝ} (hS : 0 < S), IsBiLaplacianSolution hS a b G hF u₀ (w.part S hS) := by
  unfold IsGlobalBiLaplacianSolution; rfl

/-- Characterization of `IsGlobalBiLaplacianSolution`. -/
theorem isGlobalBiLaplacianSolution_iff (a b : ℝ)
    (G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4)
    {F : ℝ → ℝ → ℝ} {k l : ℝ} {h : ℝ → ℝ} (hF : ReactionAssumptions F k l h)
    (u₀ : SpaceH4) (w : ParabolicW142Loc) :
    IsGlobalBiLaplacianSolution a b G hF u₀ w ↔
      ∀ {S : ℝ} (hS : 0 < S), IsBiLaplacianSolution hS a b G hF u₀ (w.part S hS) :=
  Iff.rfl

/-- Every global solution satisfies the initial condition `globalTrace w 0 = h4ValueLp u₀`. -/
theorem globalTrace_zero_of_isGlobalBiLaplacianSolution {a b : ℝ}
    {G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4}
    {F : ℝ → ℝ → ℝ} {k l : ℝ} {h : ℝ → ℝ} {hF : ReactionAssumptions F k l h}
    {u₀ : SpaceH4} {w : ParabolicW142Loc}
    (hsol : IsGlobalBiLaplacianSolution a b G hF u₀ w) :
    globalTrace w 0 = h4ValueLp u₀ := by
  rw [globalTrace_eq w zero_lt_one ⟨le_rfl, zero_le_one⟩]
  exact (hasInitialCondition_def zero_lt_one (w.part 1 zero_lt_one) (h4ValueLp u₀)).mp
    (hsol zero_lt_one).init_eq

private lemma timeMeasure_eq_Ioc_loc (T : ℝ) :
    timeMeasure T = (volume : Measure ℝ).restrict (Set.Ioc 0 T) :=
  (timeMeasure_eq_restrict_Ioo T).trans (Measure.restrict_congr_set Ioo_ae_eq_Ioc)

/-- **Nontriviality under Fourier-support overlap** (`main.tex:397-401`, `1066-1070`): if
`volume (supp F̂(0, ·) ∩ supp Ĝ) ≠ 0`, any solution `w` of `(1.1)`–`(1.2)` on `[0, S]` (`S > 0`)
is nontrivial: `w.val ≠ 0` and there exists `t ∈ (0, S)` with `parabolicTrace S hS w t ≠ 0`. -/
theorem nontrivial_of_isBiLaplacianSolution_of_support_overlap {S a : ℝ} (hS : 0 < S) (ha : 0 ≤ a)
    (b : ℝ) {G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4}
    {F : ℝ → ℝ → ℝ} {k l : ℝ} {h : ℝ → ℝ} {hF : ReactionAssumptions F k l h}
    {u₀ : SpaceH4} {w : ParabolicW142 S}
    (hsol : IsBiLaplacianSolution hS a b G hF u₀ w)
    (hsupp : volume
      (Function.support (realFourierLp (reactionSuperpositionLp hF 0)) ∩
        Function.support (paperFourierReal (kernelVal G))) ≠ 0) :
    w.val ≠ 0 ∧ ∃ t ∈ Set.Ioo 0 S, parabolicTrace S hS w t ≠ 0 := by
  have htrace_ne : ∃ t ∈ Set.Ioo 0 S, parabolicTrace S hS w t ≠ 0 := by
    by_contra htr
    push Not at htr
    have hslice0 : parabolicValSlice S w = 0 := by
      apply MeasureTheory.Lp.ext
      have hae_zero : (parabolicTrace S hS w) =ᵐ[timeMeasure S]
          fun _ : ℝ ↦ (0 : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ)) := by
        rw [timeMeasure_eq_restrict_Ioo S, Filter.EventuallyEq,
          ae_restrict_iff' measurableSet_Ioo]
        exact .of_forall fun t ht ↦ htr t ht
      exact (ae_eq_parabolicTrace hS w).trans
        (hae_zero.trans (MeasureTheory.Lp.coeFn_zero _ 2 (timeMeasure S)).symm)
    have htrace_all : ∀ t ∈ Set.Icc 0 S, parabolicTrace S hS w t = 0 := by
      refine fun t ht ↦ parabolicTrace_eqOn_of_continuousOn hS w continuousOn_const ?_ ht
      rw [hslice0]
      exact MeasureTheory.Lp.coeFn_zero _ 2 (timeMeasure S)
    have hu₀ : h4ValueLp u₀ = 0 := by
      have hi := (hasInitialCondition_def hS w (h4ValueLp u₀)).mp hsol.init_eq
      exact hi.symm.trans (htrace_all 0 ⟨le_rfl, hS.le⟩)
    let r₀ : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ) := nonlocalReactionLp G hF 0
    have hr₀_ne : r₀ ≠ 0 := by
      intro hr₀
      have hfour0 : (realFourierLp r₀ : ℝ → ℂ) =ᵐ[volume] 0 := by
        rw [hr₀, map_zero]
        exact MeasureTheory.Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)
      have hprod0 : ∀ᵐ p ∂(volume : Measure ℝ),
          (Real.sqrt (2 * Real.pi) : ℂ) * paperFourierReal (kernelVal G) p *
            realFourierLp (reactionSuperpositionLp hF 0) p = 0 := by
        filter_upwards [realFourierLp_nonlocalReactionLp_ae G hF 0, hfour0] with p hp1 hp2
        exact hp1.symm.trans hp2
      have hsub : Function.support (realFourierLp (reactionSuperpositionLp hF 0)) ∩
          Function.support (paperFourierReal (kernelVal G)) ⊆
          {p : ℝ | ¬ ((Real.sqrt (2 * Real.pi) : ℂ) * paperFourierReal (kernelVal G) p *
            realFourierLp (reactionSuperpositionLp hF 0) p = 0)} := by
        rintro p ⟨hp1, hp2⟩ heq
        rw [Function.mem_support] at hp1 hp2
        have hsqrt_ne : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
        exact mul_ne_zero (mul_ne_zero hsqrt_ne hp2) hp1 heq
      exact hsupp (measure_mono_null hsub (ae_iff.mp hprod0))
    have hfix : tauMap hS ha b G hF u₀ w = w :=
      (isBiLaplacianSolution_iff_fixedPoint hS ha b G hF u₀ w).mp hsol
    have hint_zero : ∀ t ∈ Set.Icc 0 S,
        ∫ s in (0 : ℝ)..t, semigroupCLM a b ha (t - s) r₀ = 0 := by
      intro t ht
      have hcur : tauValCurve ha b G hF u₀ w t = 0 := by
        have htr_tau := parabolicTrace_tauMap_eq hS ha b G hF u₀ w ht
        rw [hfix] at htr_tau
        exact htr_tau.symm.trans (htrace_all t ht)
      rw [tauValCurve_def, hu₀, map_zero, zero_add] at hcur
      have hle_m : (volume : Measure ℝ).restrict (Set.Ioc 0 t) ≤ timeMeasure S := by
        rw [timeMeasure_eq_Ioc_loc S]
        exact Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht.2) le_rfl
      have hslice_sub : (parabolicValSlice S w : ℝ → MeasureTheory.Lp ℝ 2 volume) =ᵐ[
          (volume : Measure ℝ).restrict (Set.Ioc 0 t)] 0 := by
        have hz : (parabolicValSlice S w : ℝ → MeasureTheory.Lp ℝ 2 volume) =ᵐ[
            timeMeasure S] 0 := by
          rw [hslice0]
          exact MeasureTheory.Lp.coeFn_zero _ 2 (timeMeasure S)
        exact hz.filter_mono (ae_mono hle_m)
      have hint_eq : ∫ s in (0 : ℝ)..t,
            semigroupCLM a b ha (t - s) (nonlocalReactionLp G hF (parabolicValSlice S w s)) =
          ∫ s in (0 : ℝ)..t, semigroupCLM a b ha (t - s) r₀ := by
        rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
        refine integral_congr_ae ?_
        filter_upwards [hslice_sub] with s hs
        rw [hs, Pi.zero_apply]
      exact hint_eq.symm.trans hcur
    have hr₀_pos : 0 < ‖r₀‖ := norm_pos_iff.mpr hr₀_ne
    have hcont_at : ContinuousAt (fun τ : ℝ ↦ semigroupCLM a b ha τ r₀) 0 :=
      (continuous_semigroupCLM_apply a b ha r₀).continuousAt
    rw [Metric.continuousAt_iff] at hcont_at
    obtain ⟨δ, hδ_pos, hδ⟩ := hcont_at (‖r₀‖ / 2) (half_pos hr₀_pos)
    let t : ℝ := min (S / 2) (δ / 2)
    have ht_pos : 0 < t := lt_min (half_pos hS) (half_pos hδ_pos)
    have ht_lt_S : t < S := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hS)
    have ht_lt_δ : t < δ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_pos)
    have ht_mem : t ∈ Set.Icc 0 S := ⟨ht_pos.le, ht_lt_S.le⟩
    have hconst_int : IntervalIntegrable (fun _ : ℝ ↦ r₀) volume 0 t := intervalIntegrable_const
    have hsemi_cont : Continuous (fun s : ℝ ↦ semigroupCLM a b ha (t - s) r₀) :=
      (continuous_semigroupCLM_apply a b ha r₀).comp (continuous_const.sub continuous_id)
    have hsemi_int : IntervalIntegrable (fun s : ℝ ↦ semigroupCLM a b ha (t - s) r₀) volume 0 t :=
      hsemi_cont.intervalIntegrable 0 t
    have hsub_eq : ∫ s in (0 : ℝ)..t, (r₀ - semigroupCLM a b ha (t - s) r₀) = t • r₀ := by
      rw [intervalIntegral.integral_sub hconst_int hsemi_int, intervalIntegral.integral_const,
        sub_zero, hint_zero t ht_mem, sub_zero]
    have hbound : ‖t • r₀‖ ≤ ∫ s in (0 : ℝ)..t, (‖r₀‖ / 2) := by
      rw [← hsub_eq]
      refine (intervalIntegral.norm_integral_le_integral_norm ht_pos.le).trans
        (intervalIntegral.integral_mono_on ht_pos.le
          ((continuous_const.sub hsemi_cont).norm.intervalIntegrable 0 t)
          intervalIntegrable_const fun s hs ↦ ?_)
      have hdist : dist (t - s) 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr hs.2)]
        linarith [hs.1]
      have hsmall := hδ hdist
      rw [semigroupCLM_zero a b ha le_rfl r₀, dist_eq_norm, norm_sub_rev] at hsmall
      exact hsmall.le
    rw [norm_smul, Real.norm_of_nonneg ht_pos.le, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul] at hbound
    nlinarith
  refine ⟨fun hval0 ↦ ?_, htrace_ne⟩
  have hslice0 : parabolicValSlice S w = 0 := by
    rw [parabolicValSlice_def, hval0, map_zero]
  have htrace0 : ∀ t ∈ Set.Icc 0 S, parabolicTrace S hS w t = 0 := by
    refine fun t ht ↦ parabolicTrace_eqOn_of_continuousOn hS w continuousOn_const ?_ ht
    rw [hslice0]
    exact MeasureTheory.Lp.coeFn_zero _ 2 (timeMeasure S)
  obtain ⟨t, ht, hne⟩ := htrace_ne
  exact hne (htrace0 t ⟨ht.1.le, ht.2.le⟩)

/-! ### Section 3: Corollary 1.4 (`W^{1,(4,2)}_{loc}`) and joint intended-domain witness -/

/-- **Corollary 1.4** (`arXiv:2503.06811`, `main.tex:394-401`, `1061-1070`): under the hypotheses
of Theorem 1.3 (`KernelAssumptions G`, `ReactionAssumptions F k l h`, and
`contractionConst G l T a b < 1`), problem `(1.1)`–`(1.2)` admits a unique global-in-time solution
`w : ParabolicW142Loc` in `W^{1,(4,2)}_{loc}(ℝ × [0, ∞))`. Whenever
`supp F̂(0, ·) ∩ supp Ĝ` has nonzero Lebesgue measure, `w` is nontrivial on every `[0, S]`. -/
theorem corollary_1_4_global_wellPosedness {T a : ℝ} (hT : 0 < T) (ha : 0 ≤ a) (b : ℝ)
    {G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4} (hG : KernelAssumptions G)
    {F : ℝ → ℝ → ℝ} {k l : ℝ} {h : ℝ → ℝ} (hF : ReactionAssumptions F k l h)
    (u₀ : SpaceH4) (hqlt : contractionConst G l T a b < 1) :
    (∃! w : ParabolicW142Loc, IsGlobalBiLaplacianSolution a b G hF u₀ w) ∧
      (∀ w : ParabolicW142Loc, IsGlobalBiLaplacianSolution a b G hF u₀ w →
        volume
          (Function.support (realFourierLp (reactionSuperpositionLp hF 0)) ∩
            Function.support (paperFourierReal (kernelVal G))) ≠ 0 →
          w ≠ 0 ∧ ∀ {S : ℝ} (hS : 0 < S),
            (w.part S hS).val ≠ 0 ∧ ∃ t ∈ Set.Ioo 0 S, globalTrace w t ≠ 0) := by
  have hex : ∀ {S : ℝ} (hS : 0 < S),
      ∃! v : ParabolicW142 S, IsBiLaplacianSolution hS a b G hF u₀ v :=
    fun hS ↦ exists_unique_isBiLaplacianSolution_of_pos hT ha b hG hF u₀ hqlt hS
  let w : ParabolicW142Loc :=
    { part := fun S hS ↦ Classical.choose (hex hS).exists
      coherent := fun hS₁ hS₁₂ ↦ by
        have hS₂ := lt_of_lt_of_le hS₁ hS₁₂
        have hsol₂ := Classical.choose_spec (hex hS₂).exists
        exact (hex hS₁).unique (hsol₂.restrict hS₁ hS₁₂) (Classical.choose_spec (hex hS₁).exists) }
  have hw_sol : IsGlobalBiLaplacianSolution a b G hF u₀ w := fun hS ↦
    Classical.choose_spec (hex hS).exists
  refine ⟨⟨w, hw_sol, fun v hv ↦ ?_⟩, fun v hv hsupp ↦ ?_⟩
  · apply ParabolicW142Loc.ext
    funext S hS
    exact (hex hS).unique (hv hS) (hw_sol hS)
  · have hS_nt : ∀ {S : ℝ} (hS : 0 < S),
        (v.part S hS).val ≠ 0 ∧ ∃ t ∈ Set.Ioo 0 S, globalTrace v t ≠ 0 := fun hS ↦ by
      obtain ⟨hval, t, ht, htr⟩ :=
        nontrivial_of_isBiLaplacianSolution_of_support_overlap hS ha b (hv hS) hsupp
      refine ⟨hval, t, ht, ?_⟩
      rwa [globalTrace_eq v hS ⟨ht.1.le, ht.2.le⟩]
    refine ⟨fun hv0 ↦ ?_, hS_nt⟩
    obtain ⟨hval, _⟩ := hS_nt zero_lt_one
    apply hval
    rw [hv0, zero_part, ParabolicW142.val_zero]

/-- Joint non-vacuous domain witness for **Theorem 1.3** and **Corollary 1.4**: at `a = 0`, `b = 0`,
`T = 1`, `u₀ = gaussianH4`, `G = gaussianKernel`, and `F = witnessReaction errataLipschitzConst`,
all kernel, reaction, contraction, and Fourier-overlap hypotheses hold simultaneously, yielding both
the unique local contraction fixed point on `[0, 1]` and the unique nontrivial coherent global
solution in `W^{1,(4,2)}_{loc}(ℝ × [0, ∞))`. -/
theorem intended_domain_global_witness :
    let hF := reactionAssumptions_witnessReaction errataLipschitzConst_pos
    gaussianH4 ≠ 0 ∧
      KernelAssumptions gaussianKernel ∧
      contractionConst gaussianKernel errataLipschitzConst 1 0 0 < 1 ∧
      (∃! w₁ : ParabolicW142 1,
        IsBiLaplacianSolution zero_lt_one 0 0 gaussianKernel hF gaussianH4 w₁ ∧
          w₁.val ≠ 0) ∧
      (∃! w : ParabolicW142Loc,
        IsGlobalBiLaplacianSolution 0 0 gaussianKernel hF gaussianH4 w ∧
          w ≠ 0 ∧
          globalTrace w 0 = h4ValueLp gaussianH4 ∧
          ContinuousOn (globalTrace w) (Set.Ici 0) ∧
          ∀ {S : ℝ} (hS : 0 < S),
            (w.part S hS).val ≠ 0 ∧ ∃ t ∈ Set.Ioo 0 S, globalTrace w t ≠ 0) := by
  dsimp only
  obtain ⟨hu0, hG, hF, hqlt, hsupp⟩ := intended_domain_witness_check
  have hqlt' : contractionConst gaussianKernel errataLipschitzConst 1 0 0 < 1 := by
    rwa [contractionConst_def]
  have ht13 := theorem_1_3_contraction_and_wellPosedness zero_lt_one le_rfl 0 hG hF gaussianH4 hqlt'
  obtain ⟨w₁, hw₁, hw₁_uniq⟩ := ht13.2.1
  have hw₁_val : w₁.val ≠ 0 :=
    (nontrivial_of_isBiLaplacianSolution_of_support_overlap zero_lt_one le_rfl 0 hw₁ hsupp).1
  obtain ⟨⟨w, hw_sol, hw_uniq⟩, hw_nt⟩ :=
    corollary_1_4_global_wellPosedness zero_lt_one le_rfl 0 hG hF gaussianH4 hqlt'
  obtain ⟨hw_ne, hw_part⟩ := hw_nt w hw_sol hsupp
  refine ⟨hu0, hG, hqlt', ⟨w₁, ⟨hw₁, hw₁_val⟩, fun v hv ↦ hw₁_uniq v hv.1⟩,
    ⟨w, ⟨hw_sol, hw_ne, globalTrace_zero_of_isGlobalBiLaplacianSolution hw_sol,
      continuousOn_globalTrace w, hw_part⟩, fun v hv ↦ hw_uniq v hv.1⟩⟩

end Papers.arxiv_2503_06811
