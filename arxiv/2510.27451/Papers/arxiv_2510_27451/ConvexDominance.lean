module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karol Bołbotowski, "Bi-martingale optimal
   transport and its applications", arXiv:2510.27451, https://arxiv.org/abs/2510.27451v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_27451.ConvexDominance1D
public import Papers.arxiv_2510_27451.ThreePlans

import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.StrictConvexSpace
import TauCeti.MeasureTheory.OptimalTransport.Gluing

/-!
# Optimal Convex Dominance via Bi-Martingale Optimal Transport

This module formalizes Section 4.2 of Karol Bołbotowski, *"Bi-martingale optimal transport and
its applications"* (`arXiv:2510.27451v1`), linking the multidimensional optimal convex dominance
problem with the bi-martingale optimal transport formulation
`\eqref{eq:conv_dom_gammaq}` (`prop:rhozetagamma`, `cor:existence_dominant`), and establishes the
convolution dominance bound (`rem:conv_dom(e)`) and the strict-convexity necessity witness
(`rem:conv_dom(f)`).

## Main declarations

* `Papers.arxiv_2510_27451.isCommonConvexDominant`,
  `Papers.arxiv_2510_27451.convexDominanceInf`: common convex dominance and the linear
  programming infimum `\eqref{eq:conv_dom}`.
* `Papers.arxiv_2510_27451.convexOrder_map_vecRnDeriv_of_mem_bimartingalePairs`: pushforward
  `\rho = \zeta \# \gamma` of any bi-martingale pair `(\gamma, \zeta \gamma) \in \Gamma Q(\mu, \nu)`
  dominates both `\mu` and `\nu` in convex order (`\eqref{eq:rhozetagamma_first}`).
* `Papers.arxiv_2510_27451.isAdmissibleCostOn_snd_snd_of_convex_lsc_superlinear`: admissibility
  `(H1)`--`(H3)` of `(x, y, z) ↦ f(z)` for any proper LSC convex superlinear `f : E → EReal`.
* `Papers.arxiv_2510_27451.convexDominanceInf_eq_m2otInf`,
  `Papers.arxiv_2510_27451.isMinOn_m2otPairCost_iff_isMinOn_convexDominance`,
  `Papers.arxiv_2510_27451.exists_mem_bimartingalePairs_map_eq_of_isMinOn_strictConvexEReal`:
  Proposition `\ref{prop:rhozetagamma}`.
* `Papers.arxiv_2510_27451.exists_isMinOn_convexDominance`: Corollary
  `\ref{cor:existence_dominant}`.
* `Papers.arxiv_2510_27451.convexOrder_convolution_of_measureMean_zero`,
  `Papers.arxiv_2510_27451.convexDominanceInf_lt_top_of_doubling`,
  `Papers.arxiv_2510_27451.convexDominanceInf_rpow_lt_top_iff`: Remark `\ref{rem:conv_dom}(e)`.
* `Papers.arxiv_2510_27451.exists_strictConvex_counterexample_convexDominance`: Remark
  `\ref{rem:conv_dom}(f)`.

## Source correspondence

* Section `\label{sec:conv_dom}` (`\eqref{eq:conv_dom}`, `\eqref{eq:rhozetagamma_first}`,
  `\eqref{eq:conv_dom_gammaq}`, `prop:rhozetagamma`, `cor:existence_dominant`,
  `rem:conv_dom(e),(f)`).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2510_27451

section ConvexDominanceDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- Predicate expressing that `ρ` dominates both `μ` and `ν` in convex order. -/
@[expose] def isCommonConvexDominant (μ ν ρ : Measure E) : Prop :=
  ConvexOrder μ ρ ∧ ConvexOrder ν ρ

/-- Definitional unfolding of `isCommonConvexDominant`. -/
lemma isCommonConvexDominant_def (μ ν ρ : Measure E) :
    isCommonConvexDominant μ ν ρ = (ConvexOrder μ ρ ∧ ConvexOrder ν ρ) :=
  rfl

/-- Definitional unfolding of `isCommonConvexDominant` as an iff. -/
@[simp, grind =] lemma isCommonConvexDominant_iff {μ ν ρ : Measure E} :
    isCommonConvexDominant μ ν ρ ↔ ConvexOrder μ ρ ∧ ConvexOrder ν ρ :=
  Iff.rfl

/-- Membership characterization for `isCommonConvexDominant`. -/
lemma mem_setOf_isCommonConvexDominant_iff {μ ν ρ : Measure E} :
    ρ ∈ {η : Measure E | isCommonConvexDominant μ ν η} ↔
      ConvexOrder μ ρ ∧ ConvexOrder ν ρ :=
  Iff.rfl

/-- Infimal value of `ρ ↦ ∫ f dρ` over common convex dominants of
`μ` and `ν`. -/
@[expose] noncomputable def convexDominanceInf (f : E → EReal) (μ ν : Measure E) : EReal :=
  ⨅ (ρ : Measure E) (_ : isCommonConvexDominant μ ν ρ), erealIntegral ρ f

/-- Definitional unfolding of `convexDominanceInf`. -/
lemma convexDominanceInf_def (f : E → EReal) (μ ν : Measure E) :
    convexDominanceInf f μ ν =
      ⨅ (ρ : Measure E) (_ : isCommonConvexDominant μ ν ρ), erealIntegral ρ f :=
  rfl

/-- Every common convex dominant `ρ` upper-bounds `convexDominanceInf f μ ν`. -/
lemma convexDominanceInf_le_erealIntegral {f : E → EReal} {μ ν ρ : Measure E}
    (hρ : isCommonConvexDominant μ ν ρ) :
    convexDominanceInf f μ ν ≤ erealIntegral ρ f := by
  rw [convexDominanceInf_def]
  exact iInf₂_le ρ hρ

end ConvexDominanceDefs

section AdmissibilityFromSuperlinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma lowerSemicontinuous_exists_coe_le {f : E → EReal}
    (hf_lsc : LowerSemicontinuous f) (hf_bot : ∀ z : E, f z ≠ ⊥) (hf_sup : IsSuperlinear f) :
    ∃ C₀ : ℝ, C₀ ≤ 0 ∧ ∀ z : E, (C₀ : EReal) ≤ f z := by
  rw [isSuperlinear_def] at hf_sup
  obtain ⟨R₀, hR₀_pos, hR₀_tail⟩ := hf_sup 1
  have hne : (Metric.closedBall (0 : E) R₀).Nonempty :=
    ⟨0, Metric.mem_closedBall_self hR₀_pos.le⟩
  obtain ⟨z₀, _, hz₀_min⟩ :=
    (hf_lsc.lowerSemicontinuousOn _).exists_isMinOn hne (isCompact_closedBall (0 : E) R₀)
  let C₀ : ℝ := min 0 (f z₀).toReal
  refine ⟨C₀, min_le_left _ _, fun z ↦ ?_⟩
  by_cases hz : z ∈ Metric.closedBall (0 : E) R₀
  · have hmin : f z₀ ≤ f z := hz₀_min hz
    by_cases htop : f z₀ = ⊤
    · rw [htop] at hmin
      have hfz : f z = ⊤ := top_le_iff.mp hmin
      simp [hfz]
    · have hcoe : ((f z₀).toReal : EReal) = f z₀ := EReal.coe_toReal htop (hf_bot z₀)
      calc (C₀ : EReal) ≤ ((f z₀).toReal : EReal) :=
            EReal.coe_le_coe_iff.mpr (min_le_right _ _)
        _ = f z₀ := hcoe
        _ ≤ f z := hmin
  · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz
    have htail := hR₀_tail z hz.le
    have h0 : C₀ ≤ 1 * ‖z‖ := (min_le_left _ _).trans (by positivity)
    exact (EReal.coe_le_coe_iff.mpr h0).trans htail

/-- Any proper lower semicontinuous convex superlinear function `f : E → EReal` induces an
admissible `(H1)`--`(H3)` cost `(x, y, z) ↦ f z` on `Set.univ ×ˢ Set.univ ×ˢ Set.univ`. -/
theorem isAdmissibleCostOn_snd_snd_of_convex_lsc_superlinear {f : E → EReal}
    (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hf_lsc : LowerSemicontinuous f) (hf_bot : ∀ z : E, f z ≠ ⊥) (hf_sup : IsSuperlinear f) :
    IsAdmissibleCostOn (Set.univ : Set E) (Set.univ : Set E)
      (fun q : E × E × E ↦ f q.2.2) := by
  obtain ⟨C₀, hC₀_nonpos, hC₀_le⟩ := lowerSemicontinuous_exists_coe_le hf_lsc hf_bot hf_sup
  refine ⟨⟨?_, fun q ↦ hf_bot q.2.2, ⟨C₀, fun _ _ _ _ z ↦ hC₀_le z⟩⟩,
    fun _ _ _ _ ↦ hf_conv, ?_⟩
  · exact (hf_lsc.comp continuous_snd).lowerSemicontinuousOn _
  · rw [isSuperlinear_def] at hf_sup
    choose R hR_pos hR_tail using fun k : ℕ ↦ hf_sup (k : ℝ)
    let M : ℕ → ℝ := fun k ↦ max (R k) ((k : ℝ) + 1)
    let φ : ℕ → E → ℝ := fun k z ↦ C₀ + (k : ℝ) * max (‖z‖ - M k) 0
    have hM_nonneg : ∀ k, 0 ≤ M k := fun k ↦
      le_max_of_le_right (by positivity)
    have hφ_le_f : ∀ k z, (φ k z : EReal) ≤ f z := fun k z ↦ by
      dsimp only [φ]
      rcases le_total ‖z‖ (M k) with hz | hz
      · rw [max_eq_right (sub_nonpos.mpr hz), mul_zero, add_zero]
        exact hC₀_le z
      · have hRk : R k ≤ ‖z‖ := (le_max_left (R k) ((k : ℝ) + 1)).trans hz
        have h_real : C₀ + (k : ℝ) * max (‖z‖ - M k) 0 ≤ (k : ℝ) * ‖z‖ := by
          rw [max_eq_left (sub_nonneg.mpr hz)]
          nlinarith [hM_nonneg k]
        exact (EReal.coe_le_coe_iff.mpr h_real).trans (hR_tail k z hRk)
    have hφ_const_of_ge : ∀ (z : E) {k : ℕ}, ‖z‖ ≤ (k : ℝ) → φ k z = C₀ := fun z k hk ↦ by
      have hzM : ‖z‖ ≤ M k := hk.trans ((lt_add_one (k : ℝ)).le.trans (le_max_right _ _))
      simp [φ, max_eq_right (sub_nonpos.mpr hzM)]
    have hφ_zero : ∀ z : E, φ 0 z = C₀ := fun z ↦ by simp [φ]
    have h_bdd : ∀ z : E, BddAbove (Set.range fun k : ℕ ↦ φ k z) := fun z ↦ by
      let N : ℕ := Nat.ceil ‖z‖
      have hN : ‖z‖ ≤ (N : ℝ) := Nat.le_ceil ‖z‖
      let S : Finset ℕ := Finset.range (N + 1)
      have hSne : S.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
      refine ⟨S.sup' hSne (fun k ↦ φ k z), ?_⟩
      rintro _ ⟨k, rfl⟩
      by_cases hk : k ≤ N
      · exact Finset.le_sup' (fun k ↦ φ k z) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
      · have hzk : ‖z‖ ≤ (k : ℝ) :=
          hN.trans (Nat.cast_le.mpr (le_of_not_ge hk))
        change φ k z ≤ S.sup' hSne (fun k ↦ φ k z)
        rw [hφ_const_of_ge z hzk, ← hφ_zero z]
        exact Finset.le_sup' (fun k ↦ φ k z) (Finset.mem_range.mpr (Nat.zero_lt_succ N))
    have h_eq_sup' : ∀ (z : E) (N : ℕ), ‖z‖ ≤ (N : ℝ) →
        (⨆ k : ℕ, φ k z) =
          (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
            (fun k ↦ φ k z) := fun z N hN ↦ by
      refine le_antisymm ?_ ?_
      · refine ciSup_le fun k ↦ ?_
        by_cases hk : k ≤ N
        · exact Finset.le_sup' (fun k ↦ φ k z) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
        · have hzk : ‖z‖ ≤ (k : ℝ) := hN.trans (Nat.cast_le.mpr (le_of_not_ge hk))
          change φ k z ≤ _
          rw [hφ_const_of_ge z hzk, ← hφ_zero z]
          exact Finset.le_sup' (fun k ↦ φ k z) (Finset.mem_range.mpr (Nat.zero_lt_succ N))
      · refine Finset.sup'_le _ _ fun k _ ↦ le_ciSup (h_bdd z) k
    have hφ_conv : ∀ k : ℕ, ConvexOn ℝ Set.univ (φ k) := fun k ↦ by
      have h1 : ConvexOn ℝ Set.univ (fun z : E ↦ ‖z‖ - M k) :=
        (convexOn_norm convex_univ).sub (concaveOn_const (M k) convex_univ)
      have h2 : ConvexOn ℝ Set.univ (fun z : E ↦ max (‖z‖ - M k) 0) := by
        change ConvexOn ℝ Set.univ ((fun z : E ↦ ‖z‖ - M k) ⊔ (fun _ : E ↦ (0 : ℝ)))
        exact h1.sup (convexOn_const 0 convex_univ)
      have h3 : ConvexOn ℝ Set.univ (fun z : E ↦ (k : ℝ) * max (‖z‖ - M k) 0) :=
        h2.smul (Nat.cast_nonneg k)
      exact (convexOn_const C₀ convex_univ).add h3
    let h : E → ℝ := fun z ↦ ⨆ k : ℕ, φ k z
    refine ⟨h, ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩,
      (isSuperlinearReal_def h).mpr fun S ↦ ?_, fun _ _ _ _ z ↦ ?_⟩
    · let N : ℕ := Nat.ceil (max (max ‖x‖ ‖y‖) ‖a • x + b • y‖)
      have hNx : ‖x‖ ≤ (N : ℝ) :=
        (le_max_left _ _).trans ((le_max_left _ _).trans (Nat.le_ceil _))
      have hNy : ‖y‖ ≤ (N : ℝ) :=
        (le_max_right _ _).trans ((le_max_left _ _).trans (Nat.le_ceil _))
      have hNxy : ‖a • x + b • y‖ ≤ (N : ℝ) :=
        (le_max_right _ _).trans (Nat.le_ceil _)
      have hne : (Finset.range (N + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
      dsimp only [h]
      rw [h_eq_sup' (a • x + b • y) N hNxy]
      refine Finset.sup'_le hne _ fun k hk ↦ ?_
      have hk_conv : φ k (a • x + b • y) ≤ a * φ k x + b * φ k y :=
        (hφ_conv k).2 trivial trivial ha hb hab
      have hkx : φ k x ≤ ⨆ j : ℕ, φ j x := le_ciSup (h_bdd x) k
      have hky : φ k y ≤ ⨆ j : ℕ, φ j y := le_ciSup (h_bdd y) k
      exact hk_conv.trans (add_le_add (mul_le_mul_of_nonneg_left hkx ha)
        (mul_le_mul_of_nonneg_left hky hb))
    · obtain ⟨k, hkS⟩ := exists_nat_ge (S + 1)
      let R_S : ℝ := max 1 (|C₀| + (k : ℝ) * M k + M k)
      refine ⟨R_S, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun z hz ↦ ?_⟩
      have hz_ge1 : 1 ≤ ‖z‖ := (le_max_left _ _).trans hz
      have hz_ge2 : |C₀| + (k : ℝ) * M k + M k ≤ ‖z‖ := (le_max_right _ _).trans hz
      have hMz : M k ≤ ‖z‖ := by
        have : 0 ≤ |C₀| + (k : ℝ) * M k := by positivity
        linarith
      have h_lin : φ k z = C₀ + (k : ℝ) * (‖z‖ - M k) := by
        simp [φ, max_eq_left (sub_nonneg.mpr hMz)]
      have h_step : S * ‖z‖ ≤ φ k z := by
        rw [h_lin]
        have hC0_bd : -|C₀| ≤ C₀ := neg_abs_le C₀
        have h1 : ((k : ℝ) - 1) * ‖z‖ ≤ C₀ + (k : ℝ) * (‖z‖ - M k) := by
          have hkM : 0 ≤ (k : ℝ) * M k := mul_nonneg (Nat.cast_nonneg k) (hM_nonneg k)
          nlinarith [hM_nonneg k]
        exact (mul_le_mul_of_nonneg_right (by linarith : S ≤ (k : ℝ) - 1) (norm_nonneg z)).trans h1
      exact h_step.trans (le_ciSup (h_bdd z) k)
    · let N : ℕ := Nat.ceil ‖z‖
      have hN : ‖z‖ ≤ (N : ℝ) := Nat.le_ceil ‖z‖
      have hne : (Finset.range (N + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
      dsimp only [h]
      rw [h_eq_sup' z N hN]
      obtain ⟨k, _, hk_max⟩ := Finset.exists_mem_eq_sup' hne (fun k ↦ φ k z)
      rw [hk_max]
      exact hφ_le_f k z

end AdmissibilityFromSuperlinear

section RhoZetaGamma

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma erealIntegral_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {η : Measure α} {T : α → β} (hT : Measurable T) {f : β → EReal} (hf : Measurable f) :
    erealIntegral (η.map T) f = erealIntegral η (fun a ↦ f (T a)) := by
  have hp : ∫⁻ b, (f b).toENNReal ∂(η.map T) = ∫⁻ a, (f (T a)).toENNReal ∂η :=
    lintegral_map hf.ereal_toENNReal hT
  have hn : ∫⁻ b, (-f b).toENNReal ∂(η.map T) = ∫⁻ a, (-f (T a)).toENNReal ∂η :=
    lintegral_map hf.neg.ereal_toENNReal hT
  rw [erealIntegral_def, erealIntegral_def, hp, hn]

/-- Pushforward `\rho = (\mathrm{d}q/\mathrm{d}\gamma) \# \gamma`
of any bi-martingale pair `(\gamma, q) \in \Gamma Q(\mu, \nu)` has finite first moment and
dominates both `\mu` and `\nu` in convex order. -/
theorem convexOrder_map_vecRnDeriv_of_mem_bimartingalePairs {μ ν : Measure E}
    (hμ : HasFiniteFirstMoment μ) (hν : HasFiniteFirstMoment ν)
    {p : Measure (E × E) × VectorMeasure (E × E) E} (hp : p ∈ bimartingalePairs μ ν) :
    HasFiniteFirstMoment (p.1.map (vecRnDeriv p.2 p.1)) ∧
      isCommonConvexDominant μ ν (p.1.map (vecRnDeriv p.2 p.1)) := by
  have hϖ := threePlanOfPair_mem_threePlanSet hμ hν hp
  rw [mem_threePlanSet_iff] at hϖ
  have hprob : IsProbabilityMeasure (threePlanOfPair p) := hϖ.1
  have hmap_proj : (threePlanOfPair p).map (fun r : E × E × E ↦ r.2.2) =
      p.1.map (vecRnDeriv p.2 p.1) := by
    rw [threePlanOfPair_def,
      Measure.map_map (g := fun r : E × E × E ↦ r.2.2) (by fun_prop)
        (measurable_fst.prodMk (measurable_snd.prodMk (measurable_vecRnDeriv p.2 p.1)))]
    rfl
  have hm1 : IsMartingaleCouplingMeasure
      ((threePlanOfPair p).map fun r : E × E × E ↦ (r.1, r.2.2)) μ
      (p.1.map (vecRnDeriv p.2 p.1)) := by
    simpa only [hmap_proj] using hϖ.2.2.1
  have hm2 : IsMartingaleCouplingMeasure
      ((threePlanOfPair p).map fun r : E × E × E ↦ (r.2.1, r.2.2)) ν
      (p.1.map (vecRnDeriv p.2 p.1)) := by
    simpa only [hmap_proj] using hϖ.2.2.2
  have hprob1 : IsProbabilityMeasure
      ((threePlanOfPair p).map fun r : E × E × E ↦ (r.1, r.2.2)) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd)).aemeasurable).mpr hprob
  have hprob2 : IsProbabilityMeasure
      ((threePlanOfPair p).map fun r : E × E × E ↦ (r.2.1, r.2.2)) :=
    (Measure.isProbabilityMeasure_map_iff
      ((measurable_fst.comp measurable_snd).prodMk
        (measurable_snd.comp measurable_snd)).aemeasurable).mpr hprob
  have hcx1 : ConvexOrder μ (p.1.map (vecRnDeriv p.2 p.1)) :=
    hm1.convexOrder_of_isProbabilityMeasure
  have hcx2 : ConvexOrder ν (p.1.map (vecRnDeriv p.2 p.1)) :=
    hm2.convexOrder_of_isProbabilityMeasure
  exact ⟨hcx1.hasFiniteFirstMoment_right, hcx1, hcx2⟩

/-- Gluing construction from the proof of `prop:rhozetagamma`: any common convex dominant `\rho` of
`\mu` and `\nu` is realized as `\pi_3 \# \varpi` for an admissible 3-plan
`\varpi \in \Sigma(\mu, \nu)`. -/
theorem exists_threePlan_map_third_eq_of_isCommonConvexDominant {μ ν ρ : Measure E}
    (hρ : isCommonConvexDominant μ ν ρ) :
    ∃ ϖ : Measure (E × E × E),
      ϖ ∈ threePlanSet μ ν ∧ ϖ.map (fun r : E × E × E ↦ r.2.2) = ρ := by
  have := hρ.1.hasFiniteFirstMoment_left.isProbabilityMeasure
  have := hρ.2.hasFiniteFirstMoment_left.isProbabilityMeasure
  have := hρ.1.hasFiniteFirstMoment_right.isProbabilityMeasure
  obtain ⟨γ₁, hγ₁⟩ := exists_isMartingaleCouplingMeasure_of_convexOrder hρ.1
  obtain ⟨γ₂, hγ₂⟩ := exists_isMartingaleCouplingMeasure_of_convexOrder hρ.2
  have := hγ₁.isFiniteMeasure
  have := hγ₂.isFiniteMeasure
  let π₁ : Measure (E × E) := γ₁.map Prod.swap
  let π₂ : Measure (E × E) := γ₂.map Prod.swap
  have hπ₁_prob : IsProbabilityMeasure π₁ :=
    (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).mpr
      ⟨by rw [← Measure.fst_univ, hγ₁.fst_eq, measure_univ]⟩
  have hπ₂_prob : IsProbabilityMeasure π₂ :=
    (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).mpr
      ⟨by rw [← Measure.fst_univ, hγ₂.fst_eq, measure_univ]⟩
  have hfst_eq : π₁.fst = π₂.fst := by
    dsimp only [π₁, π₂]
    rw [Measure.fst_map_swap, Measure.fst_map_swap, hγ₁.snd_eq, hγ₂.snd_eq]
  obtain ⟨ω, hω₁, hω₂⟩ := Measure.exists_glue_of_fst_eq (π := π₁) (ρ := π₂) hfst_eq
  let T : E × E × E → E × E × E := fun r ↦ (r.2.1, r.2.2, r.1)
  have hT_meas : Measurable T :=
    (measurable_fst.comp measurable_snd).prodMk
      ((measurable_snd.comp measurable_snd).prodMk measurable_fst)
  let ϖ : Measure (E × E × E) := ω.map T
  have hω_prob : IsProbabilityMeasure ω := by
    have h1 := congrArg (fun η : Measure (E × E) ↦ η Set.univ) hω₁
    rw [Measure.map_apply (measurable_id.prodMap measurable_fst) MeasurableSet.univ,
      Set.preimage_univ] at h1
    exact ⟨h1.trans measure_univ⟩
  have hϖ_prob : IsProbabilityMeasure ϖ :=
    (Measure.isProbabilityMeasure_map_iff hT_meas.aemeasurable).mpr hω_prob
  have hmap13 : ϖ.map (fun r : E × E × E ↦ (r.1, r.2.2)) = γ₁ := by
    have hcomp1 : (fun r : E × E × E ↦ (r.1, r.2.2)) ∘ T =
        Prod.swap ∘ Prod.map id Prod.fst := rfl
    rw [Measure.map_map (g := fun r : E × E × E ↦ (r.1, r.2.2)) (by fun_prop) hT_meas,
      hcomp1, ← Measure.map_map measurable_swap (measurable_id.prodMap measurable_fst), hω₁,
      Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq, Measure.map_id]
  have hmap23 : ϖ.map (fun r : E × E × E ↦ (r.2.1, r.2.2)) = γ₂ := by
    have hcomp2 : (fun r : E × E × E ↦ (r.2.1, r.2.2)) ∘ T =
        Prod.swap ∘ Prod.map id Prod.snd := rfl
    rw [Measure.map_map (g := fun r : E × E × E ↦ (r.2.1, r.2.2)) (by fun_prop) hT_meas,
      hcomp2, ← Measure.map_map measurable_swap (measurable_id.prodMap measurable_snd), hω₂,
      Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq, Measure.map_id]
  have hmap3 : ϖ.map (fun r : E × E × E ↦ r.2.2) = ρ := by
    have hcomp3 : (fun r : E × E × E ↦ r.2.2) =
        Prod.snd ∘ (fun r : E × E × E ↦ (r.1, r.2.2)) := rfl
    rw [hcomp3, ← Measure.map_map (g := Prod.snd) measurable_snd
        (by fun_prop : Measurable fun r : E × E × E ↦ (r.1, r.2.2)),
      hmap13, ← Measure.snd, hγ₁.snd_eq]
  have hcoup12 : TauCeti.IsCoupling (ϖ.map fun r : E × E × E ↦ (r.1, r.2.1)) μ ν := by
    refine ⟨?_, ?_⟩
    · rw [Measure.fst, Measure.map_map (g := Prod.fst) measurable_fst
          (by fun_prop : Measurable fun r : E × E × E ↦ (r.1, r.2.1))]
      have hf1 : (Prod.fst ∘ fun r : E × E × E ↦ (r.1, r.2.1)) =
          Prod.fst ∘ (fun r : E × E × E ↦ (r.1, r.2.2)) := rfl
      rw [hf1, ← Measure.map_map (g := Prod.fst) measurable_fst
          (by fun_prop : Measurable fun r : E × E × E ↦ (r.1, r.2.2)),
        hmap13, ← Measure.fst, hγ₁.fst_eq]
    · rw [Measure.snd, Measure.map_map (g := Prod.snd) measurable_snd
          (by fun_prop : Measurable fun r : E × E × E ↦ (r.1, r.2.1))]
      have hf2 : (Prod.snd ∘ fun r : E × E × E ↦ (r.1, r.2.1)) =
          Prod.fst ∘ (fun r : E × E × E ↦ (r.2.1, r.2.2)) := rfl
      rw [hf2, ← Measure.map_map (g := Prod.fst) measurable_fst
          (by fun_prop : Measurable fun r : E × E × E ↦ (r.2.1, r.2.2)),
        hmap23, ← Measure.fst, hγ₂.fst_eq]
  refine ⟨ϖ, mem_threePlanSet_iff.mpr ⟨hϖ_prob, hcoup12, ?_, ?_⟩, hmap3⟩
  · rwa [hmap13, hmap3]
  · rwa [hmap23, hmap3]

/-- Cost identity `m2otPairCost (fun q ↦ f q.2.2) p = erealIntegral (p.1.map (vecRnDeriv p.2 p.1))
f` (pushforward cost identity). -/
lemma m2otPairCost_snd_snd_eq_erealIntegral_map {f : E → EReal} (hf : Measurable f)
    (p : Measure (E × E) × VectorMeasure (E × E) E) :
    m2otPairCost (fun q : E × E × E ↦ f q.2.2) p =
      erealIntegral (p.1.map (vecRnDeriv p.2 p.1)) f := by
  rw [m2otPairCost_def, erealIntegral_map (measurable_vecRnDeriv p.2 p.1) hf]

/-- **Optimal convex dominance via `(M²OT)` (equality of infima)**:
the optimal convex-dominance infimum equals the `(M²OT)` infimum for every proper lower
semicontinuous convex superlinear `f : E → EReal`. -/
theorem convexDominanceInf_eq_m2otInf {μ ν : Measure E}
    (hμ : HasFiniteFirstMoment μ) (hν : HasFiniteFirstMoment ν)
    {f : E → EReal} (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hf_lsc : LowerSemicontinuous f) (hf_bot : ∀ z : E, f z ≠ ⊥) (hf_sup : IsSuperlinear f) :
    convexDominanceInf f μ ν =
      m2otInf Set.univ Set.univ (fun q : E × E × E ↦ f q.2.2) μ ν := by
  have := hμ.isProbabilityMeasure
  let c : E × E × E → EReal := fun q ↦ f q.2.2
  have hc : IsAdmissibleCostOn Set.univ Set.univ c :=
    isAdmissibleCostOn_snd_snd_of_convex_lsc_superlinear hf_conv hf_lsc hf_bot hf_sup
  refine le_antisymm ?_ ?_
  · rw [m2otInf_eq_iInf_bimartingalePairs isClosed_univ isClosed_univ (by simp) (by simp) c]
    refine le_iInf fun p ↦ le_iInf fun hp ↦ ?_
    have hdom := (convexOrder_map_vecRnDeriv_of_mem_bimartingalePairs hμ hν hp).2
    calc convexDominanceInf f μ ν
        ≤ erealIntegral (p.1.map (vecRnDeriv p.2 p.1)) f :=
          convexDominanceInf_le_erealIntegral hdom
      _ = m2otPairCost c p :=
          (m2otPairCost_snd_snd_eq_erealIntegral_map hf_lsc.measurable p).symm
  · rw [m2otInf_eq_threePlanInf isClosed_univ isClosed_univ hμ hν (by simp) (by simp) hc,
      convexDominanceInf_def]
    refine le_iInf fun ρ ↦ le_iInf fun hρ ↦ ?_
    obtain ⟨ϖ, hϖ, hmap3⟩ := exists_threePlan_map_third_eq_of_isCommonConvexDominant hρ
    calc threePlanInf c μ ν
        ≤ threePlanCost c ϖ := threePlanInf_le_threePlanCost c hϖ
      _ = erealIntegral ϖ (fun r : E × E × E ↦ f r.2.2) := rfl
      _ = erealIntegral (ϖ.map fun r : E × E × E ↦ r.2.2) f :=
          (erealIntegral_map (measurable_snd.comp measurable_snd) hf_lsc.measurable).symm
      _ = erealIntegral ρ f := by rw [hmap3]

/-- **Optimal convex dominance via `(M²OT)` (equivalence of minimizers)**: `p ∈ ΓQ(μ, ν)` solves
`(M²OT)` for `c(x, y, z) = f(z)` iff `ρ = (dq/dγ) # γ` solves the optimal convex dominance
problem. -/
theorem isMinOn_m2otPairCost_iff_isMinOn_convexDominance {μ ν : Measure E}
    (hμ : HasFiniteFirstMoment μ) (hν : HasFiniteFirstMoment ν)
    {f : E → EReal} (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hf_lsc : LowerSemicontinuous f) (hf_bot : ∀ z : E, f z ≠ ⊥) (hf_sup : IsSuperlinear f)
    {p : Measure (E × E) × VectorMeasure (E × E) E} (hp : p ∈ bimartingalePairs μ ν) :
    IsMinOn (m2otPairCost fun q : E × E × E ↦ f q.2.2) (bimartingalePairs μ ν) p ↔
      IsMinOn (fun ρ : Measure E ↦ erealIntegral ρ f)
        {ρ : Measure E | isCommonConvexDominant μ ν ρ}
        (p.1.map (vecRnDeriv p.2 p.1)) := by
  have := hμ.isProbabilityMeasure
  let c : E × E × E → EReal := fun q ↦ f q.2.2
  have hinf_eq : convexDominanceInf f μ ν =
      ⨅ (q : Measure (E × E) × VectorMeasure (E × E) E) (_ : q ∈ bimartingalePairs μ ν),
        m2otPairCost c q := by
    rw [convexDominanceInf_eq_m2otInf hμ hν hf_conv hf_lsc hf_bot hf_sup,
      m2otInf_eq_iInf_bimartingalePairs isClosed_univ isClosed_univ (by simp) (by simp) c]
  have hcost_p : m2otPairCost c p = erealIntegral (p.1.map (vecRnDeriv p.2 p.1)) f :=
    m2otPairCost_snd_snd_eq_erealIntegral_map hf_lsc.measurable p
  constructor
  · intro hp_min ρ hρ
    change erealIntegral (p.1.map (vecRnDeriv p.2 p.1)) f ≤ erealIntegral ρ f
    rw [← hcost_p]
    have hinf_le : ⨅ (q : Measure (E × E) × VectorMeasure (E × E) E)
        (_ : q ∈ bimartingalePairs μ ν), m2otPairCost c q ≤ erealIntegral ρ f := by
      rw [← hinf_eq]
      exact convexDominanceInf_le_erealIntegral hρ
    have hp_eq_inf : m2otPairCost c p = ⨅ (q : Measure (E × E) × VectorMeasure (E × E) E)
        (_ : q ∈ bimartingalePairs μ ν), m2otPairCost c q :=
      le_antisymm (le_iInf fun q ↦ le_iInf fun hq ↦ hp_min hq) (iInf₂_le p hp)
    exact hp_eq_inf.trans_le hinf_le
  · intro hρ_min q hq
    change m2otPairCost c p ≤ m2otPairCost c q
    rw [hcost_p, m2otPairCost_snd_snd_eq_erealIntegral_map hf_lsc.measurable q]
    exact hρ_min (convexOrder_map_vecRnDeriv_of_mem_bimartingalePairs hμ hν hq).2

/-- **Optimal convex dominance via `(M²OT)` (strict-convexity realization)**:
when `f` is strictly convex on its effective domain and `ρ` solves with
finite cost `erealIntegral ρ f < ⊤`, there exists an optimal bi-martingale pair
`(γ, q) ∈ ΓQ(μ, ν)` such that `ρ = (dq/dγ) # γ`. -/
theorem exists_mem_bimartingalePairs_map_eq_of_isMinOn_strictConvexEReal {μ ν ρ : Measure E}
    (hμ : HasFiniteFirstMoment μ) (hν : HasFiniteFirstMoment ν)
    {f : E → EReal} (hf_strict : StrictConvexEReal f)
    (hf_lsc : LowerSemicontinuous f) (hf_sup : IsSuperlinear f)
    (hρ_dom : isCommonConvexDominant μ ν ρ)
    (hρ_min : IsMinOn (fun η : Measure E ↦ erealIntegral η f)
      {η : Measure E | isCommonConvexDominant μ ν η} ρ)
    (hfin : erealIntegral ρ f < ⊤) :
    ∃ p ∈ bimartingalePairs μ ν,
      IsMinOn (m2otPairCost fun q : E × E × E ↦ f q.2.2) (bimartingalePairs μ ν) p ∧
        ρ = p.1.map (vecRnDeriv p.2 p.1) := by
  have := hμ.isProbabilityMeasure
  let c : E × E × E → EReal := fun q ↦ f q.2.2
  have hf_strict' := (strictConvexEReal_def f).mp hf_strict
  have hc : IsAdmissibleCostOn Set.univ Set.univ c :=
    isAdmissibleCostOn_snd_snd_of_convex_lsc_superlinear hf_strict'.1 hf_lsc hf_strict'.2.1 hf_sup
  obtain ⟨ϖ, hϖ, hmap3⟩ := exists_threePlan_map_third_eq_of_isCommonConvexDominant hρ_dom
  have hϖ_cost : threePlanCost c ϖ = erealIntegral ρ f := by
    rw [threePlanCost_def, ← hmap3,
      erealIntegral_map (T := fun r : E × E × E ↦ r.2.2) (by fun_prop) hf_lsc.measurable]
  have hϖ_min : IsMinOn (threePlanCost c) (threePlanSet μ ν) ϖ := fun ϖ' hϖ' ↦ by
    change threePlanCost c ϖ ≤ threePlanCost c ϖ'
    rw [hϖ_cost]
    have hp'_mem := pairOfThreePlan_mem_bimartingalePairs hμ hν hϖ'
    have hdom' := (convexOrder_map_vecRnDeriv_of_mem_bimartingalePairs hμ hν hp'_mem).2
    calc erealIntegral ρ f
        ≤ erealIntegral ((pairOfThreePlan ϖ').1.map
            (vecRnDeriv (pairOfThreePlan ϖ').2 (pairOfThreePlan ϖ').1)) f := hρ_min hdom'
      _ = m2otPairCost c (pairOfThreePlan ϖ') :=
          (m2otPairCost_snd_snd_eq_erealIntegral_map hf_lsc.measurable _).symm
      _ ≤ threePlanCost c ϖ' :=
          m2otPairCost_pairOfThreePlan_le isClosed_univ isClosed_univ hμ hν (by simp) (by simp)
            hc hϖ'
  have hϖ_fin : threePlanCost c ϖ < ⊤ := hϖ_cost.symm ▸ hfin
  have hϖ_eq : ϖ = threePlanOfPair (pairOfThreePlan ϖ) :=
    eq_threePlanOfPair_of_isMinOn_strictConvexEReal isClosed_univ isClosed_univ hμ hν
      (by simp) (by simp) hc (fun _ _ _ _ ↦ hf_strict) hϖ hϖ_min hϖ_fin
  obtain ⟨hp_mem, hp_min⟩ :=
    pairOfThreePlan_isMinOn_of_isMinOn isClosed_univ isClosed_univ hμ hν (by simp) (by simp) hc
      hϖ hϖ_min
  refine ⟨pairOfThreePlan ϖ, hp_mem, hp_min, ?_⟩
  rw [← hmap3]
  conv_lhs => rw [hϖ_eq, threePlanOfPair_def]
  rw [Measure.map_map (g := fun r : E × E × E ↦ r.2.2) (by fun_prop)
    (measurable_fst.prodMk (measurable_snd.prodMk
      (measurable_vecRnDeriv (pairOfThreePlan ϖ).2 (pairOfThreePlan ϖ).1)))]
  rfl

/-- **Existence of an optimal common convex dominant**: for any proper LSC convex superlinear cost
`f : E → EReal` and equal-mean `μ, ν` with finite first moments, if
`convexDominanceInf f μ ν < ⊤`, then attains its minimum. -/
theorem exists_isMinOn_convexDominance {μ ν : Measure E}
    (hμ : HasFiniteFirstMoment μ) (hν : HasFiniteFirstMoment ν)
    {f : E → EReal} (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hf_lsc : LowerSemicontinuous f) (hf_bot : ∀ z : E, f z ≠ ⊥) (hf_sup : IsSuperlinear f)
    (hfin : convexDominanceInf f μ ν < ⊤) :
    ∃ ρ : Measure E, isCommonConvexDominant μ ν ρ ∧
      erealIntegral ρ f = convexDominanceInf f μ ν ∧
      IsMinOn (fun η : Measure E ↦ erealIntegral η f)
        {η : Measure E | isCommonConvexDominant μ ν η} ρ := by
  have := hμ.isProbabilityMeasure
  let c : E × E × E → EReal := fun q ↦ f q.2.2
  have hc : IsAdmissibleCostOn Set.univ Set.univ c :=
    isAdmissibleCostOn_snd_snd_of_convex_lsc_superlinear hf_conv hf_lsc hf_bot hf_sup
  have hm2ot_fin : m2otInf Set.univ Set.univ c μ ν < ⊤ :=
    (convexDominanceInf_eq_m2otInf hμ hν hf_conv hf_lsc hf_bot hf_sup).symm ▸ hfin
  obtain ⟨p, hp_mem, hp_eq, hp_min⟩ :=
    exists_isMinOn_bimartingalePairs isClosed_univ isClosed_univ hμ hν (by simp) (by simp)
      hc hm2ot_fin
  let ρ : Measure E := p.1.map (vecRnDeriv p.2 p.1)
  refine ⟨ρ, (convexOrder_map_vecRnDeriv_of_mem_bimartingalePairs hμ hν hp_mem).2, ?_,
    (isMinOn_m2otPairCost_iff_isMinOn_convexDominance hμ hν hf_conv hf_lsc hf_bot hf_sup
      hp_mem).mp hp_min⟩
  rw [← m2otPairCost_snd_snd_eq_erealIntegral_map hf_lsc.measurable p, hp_eq,
    convexDominanceInf_eq_m2otInf hμ hν hf_conv hf_lsc hf_bot hf_sup]

end RhoZetaGamma

section Remarks

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Convolution dominance for centered marginals**:
for centered probability measures `μ, ν` with finite first moments, their convolution
`(μ.prod ν).map (fun p ↦ p.1 + p.2)` has finite first moment and dominates both `μ` and `ν` in
convex order. -/
theorem convexOrder_convolution_of_measureMean_zero {μ ν : Measure E}
    (hμ : HasFiniteFirstMoment μ) (hν : HasFiniteFirstMoment ν)
    (hmean_μ : measureMean μ = 0) (hmean_ν : measureMean ν = 0) :
    HasFiniteFirstMoment ((μ.prod ν).map fun p : E × E ↦ p.1 + p.2) ∧
      isCommonConvexDominant μ ν ((μ.prod ν).map fun p : E × E ↦ p.1 + p.2) := by
  have := hμ.isProbabilityMeasure
  have := hν.isProbabilityMeasure
  have hmean : measureMean μ = measureMean ν := hmean_μ.trans hmean_ν.symm
  have hmem := universalBimartingalePair_mem hμ hν hmean
  have hres := convexOrder_map_vecRnDeriv_of_mem_bimartingalePairs hμ hν hmem
  let p := universalBimartingalePair μ ν
  have hcoup : TauCeti.IsCoupling (μ.prod ν) μ ν := ⟨Measure.fst_prod, Measure.snd_prod⟩
  have hζ_int : Integrable (fun xy : E × E ↦ xy.1 + xy.2 - measureMean μ) (μ.prod ν) :=
    ((hcoup.integrable_comp_fst hμ.integrable_id).add
      (hcoup.integrable_comp_snd hν.integrable_id)).sub (integrable_const _)
  have hae : vecRnDeriv p.2 p.1 =ᵐ[p.1] fun xy : E × E ↦ xy.1 + xy.2 := by
    have hae0 := (ae_eq_vecRnDeriv_of_withDensityᵥ_eq hζ_int rfl).symm
    rw [← universalBimartingalePair_snd μ ν] at hae0
    rw [universalBimartingalePair_fst μ ν]
    filter_upwards [hae0] with xy hxy
    simpa only [hmean_μ, sub_zero] using hxy
  have hmap : p.1.map (vecRnDeriv p.2 p.1) = (μ.prod ν).map fun xy : E × E ↦ xy.1 + xy.2 := by
    calc p.1.map (vecRnDeriv p.2 p.1)
        = p.1.map (fun xy : E × E ↦ xy.1 + xy.2) := Measure.map_congr hae
      _ = (μ.prod ν).map (fun xy : E × E ↦ xy.1 + xy.2) := by rw [universalBimartingalePair_fst]
  simpa only [p, hmap] using hres

/-- **Necessity of finite marginal cost integrals**:
if `convexDominanceInf f μ ν < ⊤`, then both `erealIntegral μ f < ⊤` and `erealIntegral ν f < ⊤`.
-/
theorem erealIntegral_lt_top_of_convexDominanceInf_lt_top {μ ν : Measure E}
    {f : E → EReal} (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hf_lsc : LowerSemicontinuous f) (hf_bot : ∀ z : E, f z ≠ ⊥)
    (hfin : convexDominanceInf f μ ν < ⊤) :
    erealIntegral μ f < ⊤ ∧ erealIntegral ν f < ⊤ := by
  by_contra hnot
  have htop_inf : convexDominanceInf f μ ν = ⊤ := by
    rw [convexDominanceInf_def]
    refine eq_top_iff.mpr (le_iInf fun ρ ↦ le_iInf fun hρ ↦ ?_)
    rcases not_and_or.mp hnot with hμ_top | hν_top
    · have htop_μ : erealIntegral μ f = ⊤ := top_le_iff.mp (not_lt.mp hμ_top)
      have hle := erealIntegral_convexOrder_le hρ.1 hf_conv hf_lsc hf_bot
      rwa [htop_μ] at hle
    · have htop_ν : erealIntegral ν f = ⊤ := top_le_iff.mp (not_lt.mp hν_top)
      have hle := erealIntegral_convexOrder_le hρ.2 hf_conv hf_lsc hf_bot
      rwa [htop_ν] at hle
  exact hfin.ne htop_inf

/-- **Doubling-condition sufficiency for finite optimal convex-dominance cost**:
under `[\mu] = [\nu] = 0`, nonnegativity `0 ≤ f`, and the doubling condition
`f(2z) ≤ C f(z)`, finiteness of `∫ f dμ` and `∫ f dν` implies `convexDominanceInf f μ ν < ⊤`. -/
theorem convexDominanceInf_lt_top_of_doubling {μ ν : Measure E}
    (hμ : HasFiniteFirstMoment μ) (hν : HasFiniteFirstMoment ν)
    (hmean_μ : measureMean μ = 0) (hmean_ν : measureMean ν = 0)
    {f : E → EReal} (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hf_lsc : LowerSemicontinuous f) (hf_nn : ∀ z : E, 0 ≤ f z)
    {C : ℝ} (hC : 0 < C) (hdoub : ∀ z : E, f ((2 : ℝ) • z) ≤ (C : EReal) * f z)
    (hμf : erealIntegral μ f < ⊤) (hνf : erealIntegral ν f < ⊤) :
    convexDominanceInf f μ ν < ⊤ := by
  have := hμ.isProbabilityMeasure
  have := hν.isProbabilityMeasure
  let ρ : Measure E := (μ.prod ν).map fun p : E × E ↦ p.1 + p.2
  let half : ℝ := (2 : ℝ)⁻¹
  have hhalf_pos : (0 : ℝ) < half := by norm_num [half]
  have hdom : isCommonConvexDominant μ ν ρ :=
    (convexOrder_convolution_of_measureMean_zero hμ hν hmean_μ hmean_ν).2
  have hhalf_conv : ∀ u v : E,
      f (half • u + half • v) ≤ (half : EReal) * f u + (half : EReal) * f v := fun u v ↦ by
    by_cases hu : f u = ⊤
    · have hpos : ((0 : ℝ) : EReal) < (half : EReal) := EReal.coe_lt_coe_iff.mpr hhalf_pos
      have hnn_v : (0 : EReal) ≤ (half : EReal) * f v :=
        mul_nonneg (EReal.coe_nonneg.mpr hhalf_pos.le) (hf_nn v)
      rw [hu, EReal.mul_top_of_pos hpos,
        EReal.top_add_of_ne_bot (ne_bot_of_gt ((EReal.bot_lt_coe 0).trans_le hnn_v))]
      exact le_top
    · by_cases hv : f v = ⊤
      · have hpos : ((0 : ℝ) : EReal) < (half : EReal) := EReal.coe_lt_coe_iff.mpr hhalf_pos
        have hnn_u : (0 : EReal) ≤ (half : EReal) * f u :=
          mul_nonneg (EReal.coe_nonneg.mpr hhalf_pos.le) (hf_nn u)
        rw [hv, EReal.mul_top_of_pos hpos,
          EReal.add_top_of_ne_bot (ne_bot_of_gt ((EReal.bot_lt_coe 0).trans_le hnn_u))]
        exact le_top
      · have hu_bot : f u ≠ ⊥ := ne_bot_of_gt ((EReal.bot_lt_coe 0).trans_le (hf_nn u))
        have hv_bot : f v ≠ ⊥ := ne_bot_of_gt ((EReal.bot_lt_coe 0).trans_le (hf_nn v))
        have hcomb := TauCeti.le_coe_of_convex_epigraph hf_conv hu hv hhalf_pos.le
          hhalf_pos.le (by norm_num [half])
        rw [EReal.coe_add, EReal.coe_mul, EReal.coe_mul, EReal.coe_toReal hu hu_bot,
          EReal.coe_toReal hv hv_bot] at hcomb
        exact hcomb
  have hpt : ∀ x y : E,
      (f (x + y)).toENNReal ≤
        ENNReal.ofReal (C / 2) * ((f x).toENNReal + (f y).toENNReal) := fun x y ↦ by
    have hxy : x + y = half • ((2 : ℝ) • x) + half • ((2 : ℝ) • y) := by
      simp only [half, smul_smul]
      norm_num
    have hle : f (x + y) ≤ ((C / 2 : ℝ) : EReal) * (f x + f y) := by
      calc f (x + y) = f (half • ((2 : ℝ) • x) + half • ((2 : ℝ) • y)) := by rw [hxy]
        _ ≤ (half : EReal) * f ((2 : ℝ) • x) + (half : EReal) * f ((2 : ℝ) • y) :=
            hhalf_conv _ _
        _ ≤ (half : EReal) * ((C : EReal) * f x) + (half : EReal) * ((C : EReal) * f y) := by
            refine add_le_add ?_ ?_
            · exact mul_le_mul_of_nonneg_left (hdoub x) (EReal.coe_nonneg.mpr hhalf_pos.le)
            · exact mul_le_mul_of_nonneg_left (hdoub y) (EReal.coe_nonneg.mpr hhalf_pos.le)
        _ = ((C / 2 : ℝ) : EReal) * (f x + f y) := by
            have hC2 : ((C / 2 : ℝ) : EReal) = (half : EReal) * (C : EReal) := by
              rw [← EReal.coe_mul]
              congr 1
              dsimp only [half]
              ring
            rw [hC2, EReal.left_distrib_of_nonneg (hf_nn x) (hf_nn y), mul_assoc, mul_assoc]
    have h1 := EReal.toENNReal_le_toENNReal hle
    rw [EReal.toENNReal_mul (EReal.coe_nonneg.mpr (div_nonneg hC.le zero_le_two)),
      EReal.real_coe_toENNReal, EReal.toENNReal_add (hf_nn x) (hf_nn y)] at h1
    exact h1
  have hμ_lint : ∫⁻ x, (f x).toENNReal ∂μ < ⊤ := by
    rw [erealIntegral_eq_lintegral_of_nonneg hf_nn] at hμf
    exact lt_top_iff_ne_top.mpr fun ht ↦ by simp [ht] at hμf
  have hν_lint : ∫⁻ y, (f y).toENNReal ∂ν < ⊤ := by
    rw [erealIntegral_eq_lintegral_of_nonneg hf_nn] at hνf
    exact lt_top_iff_ne_top.mpr fun ht ↦ by simp [ht] at hνf
  have hf_meas : Measurable f := hf_lsc.measurable
  have hρ_lint : ∫⁻ z, (f z).toENNReal ∂ρ < ⊤ := by
    dsimp only [ρ]
    rw [lintegral_map hf_meas.ereal_toENNReal
      (by fun_prop : Measurable fun p : E × E ↦ p.1 + p.2)]
    have hmono : ∫⁻ p : E × E, (f (p.1 + p.2)).toENNReal ∂(μ.prod ν) ≤
        ENNReal.ofReal (C / 2) *
          (∫⁻ x, (f x).toENNReal ∂μ + ∫⁻ y, (f y).toENNReal ∂ν) := by
      calc ∫⁻ p : E × E, (f (p.1 + p.2)).toENNReal ∂(μ.prod ν)
          ≤ ∫⁻ p : E × E,
              ENNReal.ofReal (C / 2) * ((f p.1).toENNReal + (f p.2).toENNReal) ∂(μ.prod ν) :=
            lintegral_mono fun p ↦ hpt p.1 p.2
        _ = ENNReal.ofReal (C / 2) *
              ∫⁻ p : E × E, ((f p.1).toENNReal + (f p.2).toENNReal) ∂(μ.prod ν) :=
            lintegral_const_mul _
              ((hf_meas.comp measurable_fst).ereal_toENNReal.add
                ((hf_meas.comp measurable_snd).ereal_toENNReal))
        _ = ENNReal.ofReal (C / 2) *
              (∫⁻ x, (f x).toENNReal ∂μ + ∫⁻ y, (f y).toENNReal ∂ν) := by
            have hm1 : Measurable fun p : E × E ↦ (f p.1).toENNReal :=
              hf_meas.ereal_toENNReal.comp measurable_fst
            have hf1 : ∫⁻ p : E × E, (f p.1).toENNReal ∂(μ.prod ν) =
                ∫⁻ x, (f x).toENNReal ∂μ := by
              calc ∫⁻ p : E × E, (f p.1).toENNReal ∂(μ.prod ν)
                  = ∫⁻ x, (f x).toENNReal ∂((μ.prod ν).map Prod.fst) :=
                    (lintegral_map hf_meas.ereal_toENNReal measurable_fst).symm
                _ = ∫⁻ x, (f x).toENNReal ∂μ := by rw [← Measure.fst, Measure.fst_prod]
            have hf2 : ∫⁻ p : E × E, (f p.2).toENNReal ∂(μ.prod ν) =
                ∫⁻ y, (f y).toENNReal ∂ν := by
              calc ∫⁻ p : E × E, (f p.2).toENNReal ∂(μ.prod ν)
                  = ∫⁻ y, (f y).toENNReal ∂((μ.prod ν).map Prod.snd) :=
                    (lintegral_map hf_meas.ereal_toENNReal measurable_snd).symm
                _ = ∫⁻ y, (f y).toENNReal ∂ν := by rw [← Measure.snd, Measure.snd_prod]
            rw [lintegral_add_left hm1, hf1, hf2]
    exact hmono.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr
      ⟨hμ_lint, hν_lint⟩))
  have hρ_fin : erealIntegral ρ f < ⊤ := by
    rw [erealIntegral_eq_lintegral_of_nonneg hf_nn, ← EReal.coe_ennreal_top,
      EReal.coe_ennreal_lt_coe_ennreal_iff]
    exact hρ_lint
  exact (convexDominanceInf_le_erealIntegral hdom).trans_lt hρ_fin

/-- **Power-cost finiteness and attainment characterization (`p > 1`)**:
for `f(z) = ‖z‖^p` (`1 < p`) and equal-mean `μ, ν` with finite first moments, existence of a
finite-cost solution to is equivalent to `‖·‖^p` being `μ`- and
`ν`-integrable. -/
theorem convexDominanceInf_rpow_lt_top_iff {μ ν : Measure E}
    (hμ : HasFiniteFirstMoment μ) (hν : HasFiniteFirstMoment ν)
    (hmean : measureMean μ = measureMean ν) {p : ℝ} (hp : 1 < p) :
    (∃ ρ : Measure E, isCommonConvexDominant μ ν ρ ∧
      erealIntegral ρ (fun z : E ↦ ((‖z‖ ^ p : ℝ) : EReal)) =
        convexDominanceInf (fun z : E ↦ ((‖z‖ ^ p : ℝ) : EReal)) μ ν ∧
      convexDominanceInf (fun z : E ↦ ((‖z‖ ^ p : ℝ) : EReal)) μ ν < ⊤) ↔
      Integrable (fun x : E ↦ ‖x‖ ^ p) μ ∧ Integrable (fun y : E ↦ ‖y‖ ^ p) ν := by
  have := hμ.isProbabilityMeasure
  have := hν.isProbabilityMeasure
  let f : E → EReal := fun z ↦ ((‖z‖ ^ p : ℝ) : EReal)
  have hf_cont : Continuous (fun z : E ↦ ‖z‖ ^ p) :=
    continuous_norm.rpow_const fun _ ↦ Or.inr (zero_le_one.trans hp.le)
  have hf_lsc : LowerSemicontinuous f :=
    (continuous_coe_real_ereal.comp hf_cont).lowerSemicontinuous
  have hf_conv : Convex ℝ {q : E × ℝ | f q.1 ≤ (q.2 : EReal)} := by
    simpa only [f, EReal.coe_le_coe_iff, Set.mem_univ, true_and] using
      (TauCeti.convexOn_norm_rpow (E := E) hp.le).convex_epigraph
  have hf_bot : ∀ z : E, f z ≠ ⊥ := fun z ↦ EReal.coe_ne_bot _
  have hf_sup : IsSuperlinear f := by
    rw [isSuperlinear_def]
    intro M
    obtain ⟨R₀, hR₀⟩ := (tendsto_rpow_atTop (sub_pos.mpr hp) |>.eventually
      (Filter.eventually_ge_atTop (max M 1))).exists_forall_of_atTop
    let R : ℝ := max 1 R₀
    refine ⟨R, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun z hz ↦ ?_⟩
    have hR₀z : R₀ ≤ ‖z‖ := (le_max_right _ _).trans hz
    have h1z : 0 ≤ ‖z‖ := norm_nonneg z
    have hpow : M ≤ ‖z‖ ^ (p - 1) := (le_max_left M 1).trans (hR₀ ‖z‖ hR₀z)
    have hmul : M * ‖z‖ ≤ ‖z‖ ^ (p - 1) * ‖z‖ := mul_le_mul_of_nonneg_right hpow h1z
    have hrpow : ‖z‖ ^ (p - 1) * ‖z‖ = ‖z‖ ^ p := by
      have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hz)
      conv_lhs => rhs; rw [← Real.rpow_one ‖z‖]
      rw [← Real.rpow_add hz_pos, sub_add_cancel]
    exact EReal.coe_le_coe_iff.mpr (hmul.trans_eq hrpow)
  have h_fin_iff : ∀ (η : Measure E) [IsFiniteMeasure η],
      erealIntegral η f < ⊤ ↔ Integrable (fun z : E ↦ ‖z‖ ^ p) η := fun η _ ↦ by
    have hnn : ∀ z : E, 0 ≤ f z := fun z ↦ EReal.coe_nonneg.mpr (Real.rpow_nonneg (norm_nonneg z) p)
    constructor
    · intro hlt
      rw [erealIntegral_eq_lintegral_of_nonneg hnn] at hlt
      refine ⟨hf_cont.aestronglyMeasurable, ?_⟩
      have hlint : ∫⁻ z, (f z).toENNReal ∂η < ⊤ := by
        by_contra htop
        rw [top_le_iff.mp (not_lt.mp htop)] at hlt
        exact (lt_irrefl ⊤) hlt
      rw [HasFiniteIntegral]
      refine hlint.trans_eq' (lintegral_congr fun z ↦ ?_)
      rw [EReal.real_coe_toENNReal, Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) p)]
    · intro hint
      rw [erealIntegral_coe_of_integrable hint]
      exact EReal.coe_lt_top _
  constructor
  · rintro ⟨_, _, _, hfin⟩
    have hboth := erealIntegral_lt_top_of_convexDominanceInf_lt_top hf_conv hf_lsc hf_bot hfin
    exact ⟨(h_fin_iff μ).mp hboth.1, (h_fin_iff ν).mp hboth.2⟩
  · rintro ⟨hμp, hνp⟩
    have hmem := universalBimartingalePair_mem hμ hν hmean
    let q_pair := universalBimartingalePair μ ν
    let ρ₀ : Measure E := q_pair.1.map (vecRnDeriv q_pair.2 q_pair.1)
    have hdom₀ := (convexOrder_map_vecRnDeriv_of_mem_bimartingalePairs hμ hν hmem).2
    have hζ_int : Integrable (fun xy : E × E ↦ xy.1 + xy.2 - measureMean μ) (μ.prod ν) := by
      have hcoup : TauCeti.IsCoupling (μ.prod ν) μ ν := ⟨Measure.fst_prod, Measure.snd_prod⟩
      exact ((hcoup.integrable_comp_fst hμ.integrable_id).add
        (hcoup.integrable_comp_snd hν.integrable_id)).sub (integrable_const _)
    have hae : vecRnDeriv q_pair.2 q_pair.1 =ᵐ[q_pair.1]
        fun xy : E × E ↦ xy.1 + xy.2 - measureMean μ := by
      have hae0 := (ae_eq_vecRnDeriv_of_withDensityᵥ_eq hζ_int rfl).symm
      rw [← universalBimartingalePair_snd μ ν] at hae0
      rwa [universalBimartingalePair_fst μ ν]
    have hmap : ρ₀ = (μ.prod ν).map fun xy : E × E ↦ xy.1 + xy.2 - measureMean μ := by
      calc ρ₀ = q_pair.1.map (fun xy : E × E ↦ xy.1 + xy.2 - measureMean μ) :=
            Measure.map_congr hae
        _ = (μ.prod ν).map (fun xy : E × E ↦ xy.1 + xy.2 - measureMean μ) := by
            rw [universalBimartingalePair_fst]
    have h_bd : ∀ x y : E,
        ‖x + y - measureMean μ‖ ^ p ≤
          (3 : ℝ) ^ p * (‖x‖ ^ p + ‖y‖ ^ p + ‖measureMean μ‖ ^ p) := fun x y ↦ by
      let m : ℝ := max (max ‖x‖ ‖y‖) ‖measureMean μ‖
      have hm_nn : 0 ≤ m := le_trans (norm_nonneg _) (le_max_right _ _)
      have h1 : ‖x‖ ≤ m := (le_max_left _ _).trans (le_max_left _ _)
      have h2 : ‖y‖ ≤ m := (le_max_right _ _).trans (le_max_left _ _)
      have h3 : ‖measureMean μ‖ ≤ m := le_max_right _ _
      have hn : ‖x + y - measureMean μ‖ ≤ 3 * m := by
        linarith [norm_sub_le (x + y) (measureMean μ), norm_add_le x y]
      have hp0 : 0 ≤ p := zero_le_one.trans hp.le
      have hm_le : m ^ p ≤ ‖x‖ ^ p + ‖y‖ ^ p + ‖measureMean μ‖ ^ p := by
        rcases le_total (max ‖x‖ ‖y‖) ‖measureMean μ‖ with hle_m | hle_m
        · have hm : m = ‖measureMean μ‖ := max_eq_right hle_m
          rw [hm]
          linarith [Real.rpow_nonneg (norm_nonneg x) p, Real.rpow_nonneg (norm_nonneg y) p]
        · have hm1 : m = max ‖x‖ ‖y‖ := max_eq_left hle_m
          rcases le_total ‖x‖ ‖y‖ with hxy | hxy
          · have hm : m = ‖y‖ := hm1.trans (max_eq_right hxy)
            rw [hm]
            linarith [Real.rpow_nonneg (norm_nonneg x) p,
              Real.rpow_nonneg (norm_nonneg (measureMean μ)) p]
          · have hm : m = ‖x‖ := hm1.trans (max_eq_left hxy)
            rw [hm]
            linarith [Real.rpow_nonneg (norm_nonneg y) p,
              Real.rpow_nonneg (norm_nonneg (measureMean μ)) p]
      calc ‖x + y - measureMean μ‖ ^ p ≤ (3 * m) ^ p :=
            Real.rpow_le_rpow (norm_nonneg _) hn hp0
        _ = (3 : ℝ) ^ p * m ^ p := Real.mul_rpow (by norm_num) hm_nn
        _ ≤ (3 : ℝ) ^ p * (‖x‖ ^ p + ‖y‖ ^ p + ‖measureMean μ‖ ^ p) :=
            mul_le_mul_of_nonneg_left hm_le (Real.rpow_nonneg (by norm_num) p)
    have h_dom_int : Integrable (fun xy : E × E ↦ ‖xy.1 + xy.2 - measureMean μ‖ ^ p)
        (μ.prod ν) := by
      have h1 : Integrable (fun xy : E × E ↦ ‖xy.1‖ ^ p) (μ.prod ν) := hμp.comp_fst ν
      have h2 : Integrable (fun xy : E × E ↦ ‖xy.2‖ ^ p) (μ.prod ν) := hνp.comp_snd μ
      have h3 : Integrable (fun _ : E × E ↦ ‖measureMean μ‖ ^ p) (μ.prod ν) := integrable_const _
      refine (((h1.add h2).add h3).const_mul ((3 : ℝ) ^ p)).mono'
        (hf_cont.comp
          ((continuous_fst.add continuous_snd).sub continuous_const)).aestronglyMeasurable
        (ae_of_all _ fun xy ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
      exact h_bd xy.1 xy.2
    have hρ₀_int : Integrable (fun z : E ↦ ‖z‖ ^ p) ρ₀ := by
      rw [hmap]
      exact (integrable_map_measure hf_cont.aestronglyMeasurable
        ((measurable_fst.add measurable_snd).sub measurable_const).aemeasurable).mpr h_dom_int
    have hfin : convexDominanceInf f μ ν < ⊤ :=
      (convexDominanceInf_le_erealIntegral hdom₀).trans_lt (by
        rw [erealIntegral_coe_of_integrable hρ₀_int]; exact EReal.coe_lt_top _)
    obtain ⟨ρ, hdom, heq, _⟩ :=
      exists_isMinOn_convexDominance hμ hν hf_conv hf_lsc hf_bot hf_sup hfin
    exact ⟨ρ, hdom, heq, hfin⟩

/-- **Sharpness of strict convexity for bi-martingale realization**: strict convexity is
essential for realizing every solution of via `(\mathrm{M}^2\mathrm{OT})`. For `\mu = \nu =
\delta_0` on `\mathbb{R}` and the proper LSC convex superlinear cost `f(z) = \max(0, |z| -
1)^2`, `\rho = \frac{1}{2}\delta_{-1} + \frac{1}{2}\delta_1` solves yet does not arise as
`(dq/d\gamma) \# \gamma` for any `(\gamma, q) \in \Gamma Q(\delta_0, \delta_0)`. -/
theorem exists_strictConvex_counterexample_convexDominance :
    ∃ (μ ν : Measure ℝ) (f : ℝ → EReal) (ρ : Measure ℝ),
      HasFiniteFirstMoment μ ∧ HasFiniteFirstMoment ν ∧ measureMean μ = measureMean ν ∧
      Convex ℝ {p : ℝ × ℝ | f p.1 ≤ (p.2 : EReal)} ∧
      LowerSemicontinuous f ∧ (∀ z : ℝ, f z ≠ ⊥) ∧ IsSuperlinear f ∧
      isCommonConvexDominant μ ν ρ ∧
      IsMinOn (fun η : Measure ℝ ↦ erealIntegral η f)
        {η : Measure ℝ | isCommonConvexDominant μ ν η} ρ ∧
      erealIntegral ρ f < ⊤ ∧
      ∀ p ∈ bimartingalePairs μ ν, ρ ≠ p.1.map (vecRnDeriv p.2 p.1) := by
  let μ : Measure ℝ := Measure.dirac 0
  let f : ℝ → EReal := fun z ↦ (((max (0 : ℝ) (|z| - 1)) ^ 2 : ℝ) : EReal)
  let ρ : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • Measure.dirac (-1) + (2 : ℝ≥0∞)⁻¹ • Measure.dirac 1
  have hμ_ffm : HasFiniteFirstMoment μ :=
    hasFiniteFirstMoment_iff.mpr ⟨inferInstance, integrable_dirac (by simp)⟩
  have hρ_prob : IsProbabilityMeasure ρ := ⟨by
    simp only [ρ, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.inv_two_add_inv_two⟩
  have hρ_int : Integrable (id : ℝ → ℝ) ρ := by
    have h1 : Integrable (id : ℝ → ℝ) ((2 : ℝ≥0∞)⁻¹ • Measure.dirac (-1)) :=
      (integrable_dirac (by simp)).smul_measure (by simp)
    have h2 : Integrable (id : ℝ → ℝ) ((2 : ℝ≥0∞)⁻¹ • Measure.dirac 1) :=
      (integrable_dirac (by simp)).smul_measure (by simp)
    exact h1.add_measure h2
  have hρ_mean : ∫ x : ℝ, x ∂ρ = 0 := by
    have h1 : Integrable (id : ℝ → ℝ) ((2 : ℝ≥0∞)⁻¹ • Measure.dirac (-1)) :=
      (integrable_dirac (by simp)).smul_measure (by simp)
    have h2 : Integrable (id : ℝ → ℝ) ((2 : ℝ≥0∞)⁻¹ • Measure.dirac 1) :=
      (integrable_dirac (by simp)).smul_measure (by simp)
    change ∫ x : ℝ, (id x) ∂ρ = 0
    rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    simp
  have hcx_ρ : ConvexOrder μ ρ :=
    convexOrder_dirac_of_integral_id_eq (hasFiniteFirstMoment_iff.mpr ⟨hρ_prob, hρ_int⟩) hρ_mean
  have hf_cont : Continuous fun z : ℝ ↦ (max (0 : ℝ) (|z| - 1)) ^ 2 := by fun_prop
  have hf_lsc : LowerSemicontinuous f :=
    (continuous_coe_real_ereal.comp hf_cont).lowerSemicontinuous
  have hf_conv_real : ConvexOn ℝ Set.univ (fun z : ℝ ↦ (max (0 : ℝ) (|z| - 1)) ^ 2) := by
    have h_abs : ConvexOn ℝ Set.univ (fun z : ℝ ↦ |z| - 1) := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      simp only [smul_eq_mul]
      have h1 : |a * x + b * y| ≤ a * |x| + b * |y| := by
        calc |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
          _ = a * |x| + b * |y| := by
              rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      linarith
    have h_hinge : ConvexOn ℝ Set.univ (fun z : ℝ ↦ max (0 : ℝ) (|z| - 1)) := by
      change ConvexOn ℝ Set.univ ((fun _ : ℝ ↦ (0 : ℝ)) ⊔ (fun z : ℝ ↦ |z| - 1))
      exact (convexOn_const 0 convex_univ).sup h_abs
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hle := h_hinge.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    have hl_nn : 0 ≤ max (0 : ℝ) (|a • x + b • y| - 1) := le_max_left _ _
    have hx_nn : 0 ≤ max (0 : ℝ) (|x| - 1) := le_max_left _ _
    have hy_nn : 0 ≤ max (0 : ℝ) (|y| - 1) := le_max_left _ _
    have hsq_le : (max (0 : ℝ) (|a • x + b • y| - 1)) ^ 2 ≤
        (a * max (0 : ℝ) (|x| - 1) + b * max (0 : ℝ) (|y| - 1)) ^ 2 :=
      pow_le_pow_left₀ hl_nn hle 2
    have hsq_conv : (a * max (0 : ℝ) (|x| - 1) + b * max (0 : ℝ) (|y| - 1)) ^ 2 ≤
        a * (max (0 : ℝ) (|x| - 1)) ^ 2 + b * (max (0 : ℝ) (|y| - 1)) ^ 2 := by
      have hconv := (convexOn_pow 2).2 (Set.mem_Ici.mpr hx_nn) (Set.mem_Ici.mpr hy_nn) ha hb hab
      simpa only [smul_eq_mul] using hconv
    exact hsq_le.trans hsq_conv
  have hf_conv : Convex ℝ {p : ℝ × ℝ | f p.1 ≤ (p.2 : EReal)} := by
    simpa only [f, EReal.coe_le_coe_iff, Set.mem_univ, true_and] using hf_conv_real.convex_epigraph
  have hf_sup : IsSuperlinear f := by
    rw [isSuperlinear_def]
    intro M
    let R : ℝ := max 2 (4 * max M 0 + 2)
    refine ⟨R, lt_of_lt_of_le (by norm_num) (le_max_left _ _), fun z hz ↦ ?_⟩
    have hz2 : 2 ≤ ‖z‖ := (le_max_left _ _).trans hz
    have h4M : 4 * max M 0 ≤ ‖z‖ := by linarith [(le_max_right _ _).trans hz]
    have hz_abs : 1 ≤ |z| - 1 := by
      rw [← Real.norm_eq_abs]; linarith
    have h1 : ‖z‖ / 2 ≤ max (0 : ℝ) (|z| - 1) := by
      rw [max_eq_right (by linarith), Real.norm_eq_abs]
      linarith
    have h2 : M * ‖z‖ ≤ (max (0 : ℝ) (|z| - 1)) ^ 2 := by
      calc M * ‖z‖ ≤ max M 0 * ‖z‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg z)
        _ ≤ (‖z‖ / 4) * ‖z‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg z)
        _ = (‖z‖ / 2) ^ 2 := by ring
        _ ≤ (max (0 : ℝ) (|z| - 1)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    exact EReal.coe_le_coe_iff.mpr h2
  have hf_nn : ∀ z : ℝ, 0 ≤ f z := fun z ↦ EReal.coe_nonneg.mpr (sq_nonneg _)
  have hρ_int_f : Integrable (fun z : ℝ ↦ (max (0 : ℝ) (|z| - 1)) ^ 2) ρ := by
    have h1 : Integrable (fun z : ℝ ↦ (max (0 : ℝ) (|z| - 1)) ^ 2)
        ((2 : ℝ≥0∞)⁻¹ • Measure.dirac (-1)) := (integrable_dirac (by simp)).smul_measure (by simp)
    have h2 : Integrable (fun z : ℝ ↦ (max (0 : ℝ) (|z| - 1)) ^ 2)
        ((2 : ℝ≥0∞)⁻¹ • Measure.dirac 1) := (integrable_dirac (by simp)).smul_measure (by simp)
    exact h1.add_measure h2
  have hρ_val : erealIntegral ρ f = 0 := by
    rw [erealIntegral_coe_of_integrable hρ_int_f]
    have h1 : Integrable (fun z : ℝ ↦ (max (0 : ℝ) (|z| - 1)) ^ 2)
        ((2 : ℝ≥0∞)⁻¹ • Measure.dirac (-1)) := (integrable_dirac (by simp)).smul_measure (by simp)
    have h2 : Integrable (fun z : ℝ ↦ (max (0 : ℝ) (|z| - 1)) ^ 2)
        ((2 : ℝ≥0∞)⁻¹ • Measure.dirac 1) := (integrable_dirac (by simp)).smul_measure (by simp)
    rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    norm_num
  have hρ_min : IsMinOn (fun η : Measure ℝ ↦ erealIntegral η f)
      {η : Measure ℝ | isCommonConvexDominant μ μ η} ρ := fun η _ ↦ by
    change erealIntegral ρ f ≤ erealIntegral η f
    rw [hρ_val, erealIntegral_eq_lintegral_of_nonneg hf_nn]
    exact EReal.coe_ennreal_nonneg _
  refine ⟨μ, μ, f, ρ, hμ_ffm, hμ_ffm, rfl, hf_conv, hf_lsc, fun z ↦ EReal.coe_ne_bot _, hf_sup,
    ⟨hcx_ρ, hcx_ρ⟩, hρ_min, hρ_val ▸ EReal.coe_lt_top 0, fun p hp heq ↦ ?_⟩
  rw [mem_bimartingalePairs_iff] at hp
  have hsupp : p.1 ({((0 : ℝ), (0 : ℝ))} : Set (ℝ × ℝ))ᶜ = 0 := by
    have hcoup : TauCeti.IsCoupling p.1 μ μ := hp.1
    have hsub : ({((0 : ℝ), (0 : ℝ))} : Set (ℝ × ℝ))ᶜ ⊆
        Prod.fst ⁻¹' ({0} : Set ℝ)ᶜ ∪ Prod.snd ⁻¹' ({0} : Set ℝ)ᶜ := by
      rintro ⟨x, y⟩ hxy
      by_contra hnot
      simp only [mem_union, mem_preimage, mem_compl_iff, mem_singleton_iff, not_or, not_not]
        at hnot
      exact hxy (Prod.ext hnot.1 hnot.2)
    have h1 : p.1 (Prod.fst ⁻¹' ({0} : Set ℝ)ᶜ) = 0 := by
      rw [← Measure.fst_apply (measurableSet_singleton 0).compl, hcoup.fst_eq]
      simp [μ]
    have h2 : p.1 (Prod.snd ⁻¹' ({0} : Set ℝ)ᶜ) = 0 := by
      rw [← Measure.snd_apply (measurableSet_singleton 0).compl, hcoup.snd_eq]
      simp [μ]
    exact measure_mono_null hsub (measure_union_null h1 h2)
  have hp1_eq : p.1 = Measure.dirac ((0 : ℝ), (0 : ℝ)) := by
    have := hp.1.isProbabilityMeasure
    ext s hs
    have hinter : p.1 (s ∩ {((0 : ℝ), (0 : ℝ))}) = p.1 s := by
      have hsum := MeasureTheory.measure_inter_add_sdiff
        s (measurableSet_singleton ((0 : ℝ), (0 : ℝ))) (μ := p.1)
      have hdiff0 : p.1 (s \ {((0 : ℝ), (0 : ℝ))}) = 0 :=
        measure_mono_null (Set.sdiff_subset_compl s {((0 : ℝ), (0 : ℝ))}) hsupp
      rw [hdiff0, add_zero] at hsum
      exact hsum
    by_cases h0 : ((0 : ℝ), (0 : ℝ)) ∈ s
    · have hinter' : s ∩ {((0 : ℝ), (0 : ℝ))} = {((0 : ℝ), (0 : ℝ))} :=
        inter_eq_right.mpr (singleton_subset_iff.mpr h0)
      have hsing : p.1 {((0 : ℝ), (0 : ℝ))} = 1 := by
        have hsum :=
          measure_add_measure_compl (measurableSet_singleton ((0 : ℝ), (0 : ℝ))) (μ := p.1)
        rw [hsupp, add_zero, measure_univ] at hsum
        exact hsum
      rw [← hinter, hinter', hsing, Measure.dirac_apply' _ hs, Set.indicator_of_mem h0,
        Pi.one_apply]
    · have hinter' : s ∩ {((0 : ℝ), (0 : ℝ))} = ∅ :=
        inter_singleton_eq_empty.mpr h0
      rw [← hinter, hinter', measure_empty, Measure.dirac_apply' _ hs,
        Set.indicator_of_notMem h0]
  let c₀ : ℝ := vecRnDeriv p.2 p.1 ((0 : ℝ), (0 : ℝ))
  have hmap_dirac : p.1.map (vecRnDeriv p.2 p.1) = Measure.dirac c₀ := by
    calc p.1.map (vecRnDeriv p.2 p.1)
        = (Measure.dirac ((0 : ℝ), (0 : ℝ))).map (vecRnDeriv p.2 p.1) := by rw [hp1_eq]
      _ = Measure.dirac c₀ := Measure.map_dirac' (measurable_vecRnDeriv p.2 p.1) _
  have hmean_eq : ∫ z : ℝ, z ∂ρ = c₀ := by
    rw [heq, hmap_dirac, integral_dirac]
  have hc₀_zero : c₀ = 0 := hmean_eq.symm.trans hρ_mean
  have heval := congrArg (fun η : Measure ℝ ↦ η ({1} : Set ℝ)) heq
  rw [hmap_dirac, hc₀_zero, Measure.dirac_apply' _ (measurableSet_singleton 1),
    Set.indicator_of_notMem (by norm_num : (0 : ℝ) ∉ ({(1 : ℝ)} : Set ℝ))] at heval
  simp [ρ, Measure.dirac_apply'] at heval

end Remarks

end Papers.arxiv_2510_27451
