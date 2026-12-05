module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Friedemann Krannich, "A Benamou-Brenier
   formulation for the multi-marginal optimal transport problem with infimal convolution cost",
   arXiv:2512.12555, https://arxiv.org/abs/2512.12555. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_12555.BarycenterEquiv
public import Mathlib.MeasureTheory.Group.Measure
import TauCeti.MeasureTheory.OptimalTransport.MultiMarginal.Barycenter
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Barycenter.Euclidean
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.FrechetMean

/-!
# Existence and Quadratic Uniqueness of Wasserstein Barycenters

This module formalizes Proposition 1.2 (existence and uniqueness of unweighted `p`-Wasserstein
barycenters, citing Agueh–Carlier 2011) from Section 1 of Friedemann Krannich, *A Benamou-Brenier
formulation for the multi-marginal optimal transport problem with infimal convolution cost*
(`arXiv:2512.12555`):

* `exists_wassersteinBarycenter`: for `N ≥ 1`, `1 ≤ p < ∞`, and probability measures
  `μ₁, ..., μ_N` with finite `p`-th moment, there exists a `p`-Wasserstein barycenter `ν̄` with
  finite `p`-th moment attaining both `wassersteinBarycenterCost` and
  `wassersteinBarycenterCostFiniteMoment`.
* `existsUnique_wassersteinBarycenter_sq`: for `p = 2` on a finite-dimensional real inner product
  space `E`, when at least one marginal `μ j` is absolutely continuous with respect to an additive
  Haar measure `ρ`, the `2`-Wasserstein barycenter `ν̄` is unique.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2512_12555

section BarycenterExistence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [ProperSpace E]

omit [NormedSpace ℝ E] in
/-- **Existence of a `p`-Wasserstein barycenter** (Section 1, Equation `(5)`):
for `N ≥ 1`, `1 ≤ p < ∞`, and probability measures `μ₁, ..., μ_N` with finite `p`-th moment,
there exists a probability measure `ν̄` with finite `p`-th moment minimizing
`ν ↦ ∑_{i=1}^N W_p(ν, μ_i)^p` and attaining both `wassersteinBarycenterCost` and
`wassersteinBarycenterCostFiniteMoment`. -/
theorem exists_wassersteinBarycenter {N : ℕ} [NeZero N] {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) (μ : Fin N → Measure E)
    [∀ i, IsProbabilityMeasure (μ i)] (hmom : ∀ i, TauCeti.HasFiniteMoment p (μ i)) :
    ∃ νbar : Measure E,
      IsProbabilityMeasure νbar ∧
      TauCeti.HasFiniteMoment p νbar ∧
      IsMinOn (fun ν ↦ ∑ i : Fin N, TauCeti.wassersteinEDist p ν (μ i) ^ p.toReal)
        {ν | IsProbabilityMeasure ν} νbar ∧
      (∑ i : Fin N, TauCeti.wassersteinEDist p νbar (μ i) ^ p.toReal) =
        wassersteinBarycenterCost p μ ∧
      (∑ i : Fin N, TauCeti.wassersteinEDist p νbar (μ i) ^ p.toReal) =
        wassersteinBarycenterCostFiniteMoment p μ := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  let w : Fin N → ℝ≥0 := fun _ ↦ (1 : ℝ≥0) / (N : ℝ≥0)
  have hN_ne : (N : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hw : ∑ i : Fin N, w i = 1 := by
    simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_one_div_cancel hN_ne
  let μW : Fin N → TauCeti.WassersteinSpace p E :=
    fun i ↦ TauCeti.WassersteinSpace.mk ⟨μ i, inferInstance⟩ (hmom i)
  have hcoe (i : Fin N) : ((μW i : ProbabilityMeasure E) : Measure E) = μ i :=
    congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)
  obtain ⟨νW, hνW⟩ :=
    TauCeti.WassersteinSpace.exists_isFrechetBarycenter_sum_smul_dirac hp_top hw μW
  let νbar : Measure E := ((νW : ProbabilityMeasure E) : Measure E)
  have hνbar_prob : IsProbabilityMeasure νbar := inferInstance
  have hνbar_mom : TauCeti.HasFiniteMoment p νbar := νW.hasFiniteMoment
  have hminW : IsMinOn
      (fun ν' ↦ ∑ i : Fin N, (w i : ℝ≥0∞) * TauCeti.wassersteinEDist p ν' (μ i) ^ p.toReal)
      {ν' | IsProbabilityMeasure ν'} νbar := by
    simpa only [hcoe] using
      TauCeti.WassersteinSpace.isMinOn_sum_mul_wassersteinEDist_rpow_of_isFrechetBarycenter
        hp_top hνW
  let c : ℝ≥0∞ := (N : ℝ≥0)
  have hmul_w (i : Fin N) : c * (w i : ℝ≥0∞) = 1 := by
    rw [← ENNReal.coe_mul]
    simp only [w, mul_one_div_cancel hN_ne, ENNReal.coe_one]
  have hscale (ν : Measure E) :
      c * ∑ i : Fin N, (w i : ℝ≥0∞) * TauCeti.wassersteinEDist p ν (μ i) ^ p.toReal =
        ∑ i : Fin N, TauCeti.wassersteinEDist p ν (μ i) ^ p.toReal := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_assoc, hmul_w i, one_mul]
  have hmin : IsMinOn (fun ν ↦ ∑ i : Fin N, TauCeti.wassersteinEDist p ν (μ i) ^ p.toReal)
      {ν | IsProbabilityMeasure ν} νbar := by
    refine isMinOn_iff.2 fun ν hν ↦ ?_
    rw [← hscale νbar, ← hscale ν]
    exact mul_le_mul_right (isMinOn_iff.1 hminW ν hν) c
  have hcost : (∑ i : Fin N, TauCeti.wassersteinEDist p νbar (μ i) ^ p.toReal) =
      wassersteinBarycenterCost p μ := by
    rw [wassersteinBarycenterCost_def]
    exact le_antisymm (le_iInf₂ fun ν hν ↦ isMinOn_iff.1 hmin ν hν) (iInf₂_le νbar hνbar_prob)
  have hcost_fm : (∑ i : Fin N, TauCeti.wassersteinEDist p νbar (μ i) ^ p.toReal) =
      wassersteinBarycenterCostFiniteMoment p μ :=
    hcost.trans (wassersteinBarycenterCostFiniteMoment_eq_wassersteinBarycenterCost
      hp hp_top μ hmom).symm
  exact ⟨νbar, hνbar_prob, hνbar_mom, hmin, hcost, hcost_fm⟩

end BarycenterExistence

section QuadraticBarycenterUniqueness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Existence and uniqueness of the quadratic Wasserstein barycenter** (Section 1, citing
Agueh–Carlier, Proposition 3.5): on a finite-dimensional real inner product space `E`, if
`μ₁, ..., μ_N` have finite second moment and at least one marginal `μ j` is absolutely continuous
with respect to an additive Haar measure `ρ`, then there is a unique probability measure `ν̄`
minimizing `ν ↦ ∑_{i=1}^N W₂(ν, μ_i)²`. -/
theorem existsUnique_wassersteinBarycenter_sq {N : ℕ} {ρ : Measure E} [ρ.IsAddHaarMeasure]
    (μ : Fin N → Measure E) [∀ i, IsProbabilityMeasure (μ i)]
    (hmom : ∀ i, TauCeti.HasFiniteMoment 2 (μ i)) {j : Fin N} (hμj : μ j ≪ ρ) :
    ∃! νbar : Measure E,
      IsProbabilityMeasure νbar ∧
      IsMinOn (fun ν ↦ ∑ i : Fin N, TauCeti.wassersteinEDist 2 ν (μ i) ^ (2 : ℝ≥0∞).toReal)
        {ν | IsProbabilityMeasure ν} νbar := by
  have hN_ne : (N : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 ((Nat.zero_le _).trans_lt j.isLt).ne'
  let w : Fin N → ℝ≥0 := fun _ ↦ (1 : ℝ≥0) / (N : ℝ≥0)
  have hw : ∑ i : Fin N, w i = 1 := by
    simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_one_div_cancel hN_ne
  have hj : w j ≠ 0 := by simp [w, hN_ne]
  obtain ⟨ν₀, hν₀_min, hν₀_uniq⟩ :=
    TauCeti.existsUnique_isMinOn_sum_mul_wassersteinEDist_sq_of_absolutelyContinuous
      w hw μ hmom hj hμj
  let c : ℝ≥0∞ := (N : ℝ≥0)
  have hc_ne0 : c ≠ 0 := ENNReal.coe_ne_zero.2 hN_ne
  have hc_netop : c ≠ ∞ := ENNReal.coe_ne_top
  have hmul_w (i : Fin N) : c * (w i : ℝ≥0∞) = 1 := by
    rw [← ENNReal.coe_mul]
    simp only [w, mul_one_div_cancel hN_ne, ENNReal.coe_one]
  have hscale (ν : Measure E) :
      c * ∑ i : Fin N, (w i : ℝ≥0∞) * TauCeti.wassersteinEDist 2 ν (μ i) ^ 2 =
        ∑ i : Fin N, TauCeti.wassersteinEDist 2 ν (μ i) ^ (2 : ℝ≥0∞).toReal := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_assoc, hmul_w i, one_mul, ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
  refine ⟨(ν₀ : Measure E), ⟨ν₀.prop, isMinOn_iff.2 fun ν hν ↦ ?_⟩,
    fun ν' ⟨hν'_prob, hν'_min⟩ ↦ ?_⟩
  · rw [← hscale (ν₀ : Measure E), ← hscale ν]
    exact mul_le_mul_right (isMinOn_iff.1 hν₀_min ⟨ν, hν⟩ (mem_univ _)) c
  · let P' : ProbabilityMeasure E := ⟨ν', hν'_prob⟩
    have hP'_min : IsMinOn
        (fun ν : ProbabilityMeasure E ↦
          ∑ i : Fin N, (w i : ℝ≥0∞) * TauCeti.wassersteinEDist 2 (ν : Measure E) (μ i) ^ 2)
        univ P' := by
      refine isMinOn_iff.2 fun Q _ ↦ ?_
      have hle := isMinOn_iff.1 hν'_min (Q : Measure E) Q.prop
      rw [← hscale ν', ← hscale (Q : Measure E)] at hle
      calc ∑ i : Fin N, (w i : ℝ≥0∞) * TauCeti.wassersteinEDist 2 (P' : Measure E) (μ i) ^ 2
          = c⁻¹ * (c * ∑ i : Fin N,
              (w i : ℝ≥0∞) * TauCeti.wassersteinEDist 2 ν' (μ i) ^ 2) := by
            dsimp only [P', ProbabilityMeasure.coe_mk]
            rw [← mul_assoc, ENNReal.inv_mul_cancel hc_ne0 hc_netop, one_mul]
        _ ≤ c⁻¹ * (c * ∑ i : Fin N,
              (w i : ℝ≥0∞) * TauCeti.wassersteinEDist 2 (Q : Measure E) (μ i) ^ 2) :=
            mul_le_mul_right hle c⁻¹
        _ = ∑ i : Fin N,
              (w i : ℝ≥0∞) * TauCeti.wassersteinEDist 2 (Q : Measure E) (μ i) ^ 2 := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hc_ne0 hc_netop, one_mul]
    have hP'_eq : P' = ν₀ := hν₀_uniq P' hP'_min
    exact congrArg ProbabilityMeasure.toMeasure hP'_eq

end QuadraticBarycenterUniqueness

end Papers.arxiv_2512_12555
