module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meijie Zhao, Xiao Wen, "Topological and
   Metric Pressure for Singular Flows", arXiv:2510.27216, https://arxiv.org/abs/2510.27216.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Basic
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Papers.arxiv_2510_27216.HammingAndDiscretization
public import TauCeti.Order.Partition.Finpartition

import PaperLib.Dynamics.Birkhoff.FlowErgodic.ErgodicTheorem
import PaperLib.Dynamics.Ergodic.KolmogorovSinai.ShannonMcMillan
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Function.Egorov
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.Compact

/-!
# Katok Lower Pressure Bounds (Claims 1–2 and Lemma 4.6)

This module proves the Katok-type lower bounds on classical and rescaled metric pressure for
ergodic invariant probability measures of Meijie Zhao and Xiao Wen, *Topological and Metric
Pressure for Singular Flows* (`arXiv:2510.27216`).

## Main declarations

- `Papers.arxiv_2510_27216.isFamilyErgodic_of_ergodic_time`: ergodicity of a flow from
  ergodicity of a time-`τ` map.
- `Papers.arxiv_2510_27216.goodVisitSet`, `Papers.arxiv_2510_27216.claim_1_bad_visit_measure`:
  Claim 1, Markov measure lower bound on the set `B_{n, ε}` of orbits with small visit frequency
  to a neighborhood of the partition boundary.
- `Papers.arxiv_2510_27216.exists_open_frontier_nhd_and_scale`: small-measure open neighborhood
  of the partition boundary together with a uniform oscillation and separation scale `γ₀ > 0`.
- `Papers.arxiv_2510_27216.orbitCode`,
  `Papers.arxiv_2510_27216.claim_2_hamming_ball_card_bound`: Claim 2, Hamming-ball cardinality
  upper bound on dynamical-refinement atoms meeting a Bowen ball.
- `Papers.arxiv_2510_27216.classical_katok_lower_bound_partition`,
  `Papers.arxiv_2510_27216.classical_katok_lower_bound_partition_lim`: classical Katok lower
  pressure bound for a finite zero-boundary partition.
- `Papers.arxiv_2510_27216.exists_norm_vectorField_bound`,
  `Papers.arxiv_2510_27216.classicalMetricSumInf_le_rescaledMetricSumInf`: comparison between
  classical and Type-1 rescaled Bowen-ball partition sum infima.
- `Papers.arxiv_2510_27216.lemma_4_6_rescaled_lower_bound`,
  `Papers.arxiv_2510_27216.lemma_4_6_rescaled_lower_bound_lim`: Lemma 4.6 (with the corrected
  normalization `1 / (n * τ)` matching the proof in the source).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2510.27216`), Section 4:
Lemma 4.6, Claim 1, and Claim 2 (lines 1062–1265), together with the classical Bowen-ball
counterpart used in Appendix A.

## Formalization Notes

In `main.tex` (`arXiv:2510.27216`), Lemma 4.6 (line 1065) prints
the factor `1 / n` instead of `1 / (n * τ)` in its statement, while the proof (lines 1239–1257)
uses and establishes `1 / (n * τ)`. In Claim 2 (lines 1174–1178), the indicator is written at
`ϕ_{iτ}(x)` rather than `ϕ_{iτ}(y)`; since `y ∈ B_{n, ε}` and both `ϕ_{iτ}(x), ϕ_{iτ}(y) ∈ U`
whenever their partition symbols differ, evaluating the indicator at `ϕ_{iτ}(y)` yields the
claimed bound cleanly.
-/

public section

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace Papers.arxiv_2510_27216

/-! ### Flow Ergodicity from Time-`τ` Ergodicity and Claim 1 -/

section FlowErgodicityAndClaim1

/-- If a flow `ϕ` preserves a measure `μ` at all times and the time-`τ` map `ϕ τ` is ergodic,
then the flow family `t ↦ ϕ t` is ergodic (`MeasureTheory.IsFamilyErgodic`). -/
theorem isFamilyErgodic_of_ergodic_time {M : Type*} [TopologicalSpace M] [MeasurableSpace M]
    {ϕ : Flow ℝ M} {μ : Measure M} {τ : ℝ}
    (hmp : IsFamilyMeasurePreserving (fun t : ℝ ↦ ϕ t) μ)
    (hErg : Ergodic (ϕ τ) μ) :
    IsFamilyErgodic (fun t : ℝ ↦ ϕ t) μ := by
  rw [isFamilyErgodic_iff]
  refine ⟨hmp, fun s hs hinv ↦ ?_⟩
  rcases eventuallyEmptyOrUniv_iff.mp
      (hErg.quasiErgodic.aeconst_set hs.nullMeasurableSet (hinv τ)) with h1 | h0
  · exact Or.inr (ae_iff.mp h1)
  · exact Or.inl (by simpa using ae_iff.mp h0)

/-- The set `B_{n, ε}` of points whose first `n` iterates under `T` spend a fraction strictly
less than `ε / 2` in `U` (Section 4, Claim 1). -/
def goodVisitSet {M : Type*} (T : M → M) (U : Set M) (n : ℕ) (ε : ℝ) : Set M :=
  {x : M | (1 / (n : ℝ)) *
    ∑ i ∈ Finset.range n, U.indicator (fun _ ↦ (1 : ℝ)) (T^[i] x) < ε / 2}

/-- Definitional expansion of `goodVisitSet`. -/
lemma goodVisitSet_def {M : Type*} (T : M → M) (U : Set M) (n : ℕ) (ε : ℝ) :
    goodVisitSet T U n ε =
      {x : M | (1 / (n : ℝ)) *
        ∑ i ∈ Finset.range n, U.indicator (fun _ ↦ (1 : ℝ)) (T^[i] x) < ε / 2} := by rfl

/-- Membership characterization for `goodVisitSet`. -/
@[simp]
lemma mem_goodVisitSet_iff {M : Type*} {T : M → M} {U : Set M} {n : ℕ} {ε : ℝ} {x : M} :
    x ∈ goodVisitSet T U n ε ↔
      (1 / (n : ℝ)) *
        ∑ i ∈ Finset.range n, U.indicator (fun _ ↦ (1 : ℝ)) (T^[i] x) < ε / 2 := by rfl

/-- Measurability of `goodVisitSet T U n ε` when `T` and `U` are measurable. -/
lemma measurableSet_goodVisitSet {M : Type*} [MeasurableSpace M] {T : M → M} (hT : Measurable T)
    {U : Set M} (hU : MeasurableSet U) (n : ℕ) (ε : ℝ) :
    MeasurableSet (goodVisitSet T U n ε) := by
  rw [goodVisitSet_def]
  have hsum : Measurable (fun x : M ↦
      ∑ i ∈ Finset.range n, U.indicator (fun _ ↦ (1 : ℝ)) (T^[i] x)) :=
    Finset.measurable_sum (Finset.range n) fun i _ ↦
      (measurable_const.indicator hU).comp (hT.iterate i)
  exact (measurable_const.mul hsum) measurableSet_Iio

/-- **Claim 1** (Section 4): for a measure-preserving map `T` on a probability space `(M, μ)` and
a measurable set `U` with `μ.real U < ε ^ 2 / 8` (`ε > 0`), for every `n > 0` the set
`B_{n, ε} = goodVisitSet T U n ε` satisfies `1 - ε / 4 < μ.real B_{n, ε}`. -/
theorem claim_1_bad_visit_measure {M : Type*} [MeasurableSpace M] {μ : Measure M}
    [IsProbabilityMeasure μ] {T : M → M} (hT : MeasurePreserving T μ μ)
    {U : Set M} (hU : MeasurableSet U) {ε : ℝ} (hε : 0 < ε) (hUμ : μ.real U < ε ^ 2 / 8)
    {n : ℕ} (hn : 0 < n) :
    1 - ε / 4 < μ.real (goodVisitSet T U n ε) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let g : M → ℝ := fun x ↦ ∑ i ∈ Finset.range n, U.indicator (fun _ ↦ (1 : ℝ)) (T^[i] x)
  have hterm_eq : ∀ i : ℕ, (fun x : M ↦ U.indicator (fun _ ↦ (1 : ℝ)) (T^[i] x)) =
      (T^[i] ⁻¹' U).indicator (fun _ ↦ (1 : ℝ)) := fun i ↦ by
    funext x
    by_cases hx : T^[i] x ∈ U
    · simp [Set.indicator_of_mem, hx]
    · simp [Set.indicator_of_notMem, hx]
  have hterm_int : ∀ i ∈ Finset.range n,
      Integrable (fun x : M ↦ U.indicator (fun _ ↦ (1 : ℝ)) (T^[i] x)) μ := fun i _ ↦ by
    rw [hterm_eq i]
    exact (integrable_const (1 : ℝ)).indicator (hT.measurable.iterate i hU)
  have hg_int : Integrable g μ := integrable_finsetSum (Finset.range n) hterm_int
  have hg_nn : ∀ x : M, 0 ≤ g x := fun x ↦
    Finset.sum_nonneg fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hint_g : ∫ x, g x ∂μ = (n : ℝ) * μ.real U := by
    change ∫ x, ∑ i ∈ Finset.range n, U.indicator (fun _ ↦ (1 : ℝ)) (T^[i] x) ∂μ = _
    rw [integral_finsetSum (Finset.range n) hterm_int]
    have hterm_val : ∀ i ∈ Finset.range n,
        ∫ x, U.indicator (fun _ ↦ (1 : ℝ)) (T^[i] x) ∂μ = μ.real U := fun i _ ↦ by
      rw [hterm_eq i, integral_indicator_const _ (hT.measurable.iterate i hU), smul_eq_mul, mul_one,
        (hT.iterate i).measureReal_preimage hU.nullMeasurableSet]
    rw [Finset.sum_congr rfl hterm_val, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hint_lt : ∫ x, g x ∂μ < (n : ℝ) * (ε ^ 2 / 8) := by
    rw [hint_g]
    exact mul_lt_mul_of_pos_left hUμ hn_pos
  set B : Set M := goodVisitSet T U n ε
  have hB_meas : MeasurableSet B := measurableSet_goodVisitSet hT.measurable hU n ε
  have hconst_le : ((n : ℝ) * (ε / 2)) * μ.real Bᶜ ≤ ∫ x, g x ∂μ := by
    have h1 : ((n : ℝ) * (ε / 2)) * μ.real Bᶜ = ∫ _x in Bᶜ, ((n : ℝ) * (ε / 2)) ∂μ := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    have h2 : ∫ _x in Bᶜ, ((n : ℝ) * (ε / 2)) ∂μ ≤ ∫ x in Bᶜ, g x ∂μ := by
      refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ _))
        hg_int.integrableOn hB_meas.compl fun x hx ↦ ?_
      rw [Set.mem_compl_iff, mem_goodVisitSet_iff, not_lt] at hx
      have hmul := mul_le_mul_of_nonneg_left hx hn_pos.le
      have hcancel : (n : ℝ) * ((1 / (n : ℝ)) * g x) = g x := by
        field_simp [hn_pos.ne']
      linarith
    have h3 : ∫ x in Bᶜ, g x ∂μ ≤ ∫ x, g x ∂μ :=
      setIntegral_le_integral hg_int (Eventually.of_forall hg_nn)
    exact h1.le.trans (h2.trans h3)
  have hcompl_lt : μ.real Bᶜ < ε / 4 := by
    have hpos : 0 < (n : ℝ) * (ε / 2) := mul_pos hn_pos (half_pos hε)
    have hstrict : ((n : ℝ) * (ε / 2)) * μ.real Bᶜ < ((n : ℝ) * (ε / 2)) * (ε / 4) := by
      calc ((n : ℝ) * (ε / 2)) * μ.real Bᶜ
          ≤ ∫ x, g x ∂μ := hconst_le
        _ < (n : ℝ) * (ε ^ 2 / 8) := hint_lt
        _ = ((n : ℝ) * (ε / 2)) * (ε / 4) := by ring
    exact lt_of_mul_lt_mul_left hstrict hpos.le
  rw [probReal_compl_eq_one_sub hB_meas] at hcompl_lt
  linarith

end FlowErgodicityAndClaim1

/-! ### Zero-Boundary Neighborhood, Uniform Scale, and Claim 2 -/

section ZeroBoundaryAndClaim2

/-- Given a finite partition `ξ` of a compact metric probability space `(M, μ)` whose part
frontiers have measure `0`, a continuous observable `f : C(M, ℝ)`, and `ε > 0`, there exist an
open neighborhood `U` of `⋃ C ∈ ξ.parts, frontier C` with `μ.real U < ε ^ 2 / 8` and a scale
`γ₀ > 0` such that `dist x y < γ₀` implies both `|f x - f y| < ε` and that `x, y` either both
belong to `U` or both belong to the same part of `ξ`. -/
theorem exists_open_frontier_nhd_and_scale {M : Type*} [MetricSpace M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [IsProbabilityMeasure μ]
    (ξ : Finpartition (Set.univ : Set M)) (hξbd : ∀ C ∈ ξ.parts, μ (frontier C) = 0)
    (f : C(M, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (U : Set M) (γ₀ : ℝ),
      IsOpen U ∧
      (⋃ C ∈ ξ.parts, frontier C) ⊆ U ∧
      μ.real U < ε ^ 2 / 8 ∧
      0 < γ₀ ∧
      ∀ x y : M, dist x y < γ₀ →
        |f x - f y| < ε ∧ ((x ∈ U ∧ y ∈ U) ∨ ∃ C ∈ ξ.parts, x ∈ C ∧ y ∈ C) := by
  let bd : Set M := ⋃ C ∈ ξ.parts, frontier C
  have hbd_closed : IsClosed bd :=
    isClosed_biUnion_finset fun _ _ ↦ isClosed_frontier
  have hbd_zero : μ bd = 0 :=
    nonpos_iff_eq_zero.1
      ((measure_biUnion_finset_le ξ.parts frontier).trans_eq (Finset.sum_eq_zero hξbd))
  let W : ℕ → Set M := fun k ↦ Metric.thickening (1 / ((k : ℝ) + 1)) bd
  have hW_open : ∀ k : ℕ, IsOpen (W k) := fun _ ↦ Metric.isOpen_thickening
  have hW_anti : Antitone W := fun j k hjk ↦ by
    refine Metric.thickening_mono ?_ bd
    have hjk' : (j : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hjk 1
    exact one_div_le_one_div_of_le (by positivity) hjk'
  have hW_inter : (⋂ k : ℕ, W k) = bd := by
    apply Set.Subset.antisymm
    · intro x hx
      rw [← hbd_closed.closure_eq, Metric.mem_closure_iff]
      intro δ hδ
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
      have hxk : x ∈ W k := Set.mem_iInter.1 hx k
      obtain ⟨z, hzbd, hxz⟩ := Metric.mem_thickening_iff.1 hxk
      exact ⟨z, hzbd, hxz.trans hk⟩
    · intro x hx
      exact Set.mem_iInter.2 fun k ↦ Metric.self_subset_thickening (by positivity) bd hx
  have hW_lim : Tendsto (fun k : ℕ ↦ μ (W k)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := μ)
      (fun k ↦ (hW_open k).measurableSet.nullMeasurableSet) hW_anti ⟨0, measure_ne_top μ _⟩
    rwa [hW_inter, hbd_zero] at h
  have hW_real_lim : Tendsto (fun k : ℕ ↦ μ.real (W k)) atTop (𝓝 0) := by
    simpa [Measure.real, ENNReal.toReal_zero, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hW_lim
  have hev_U : ∀ᶠ k : ℕ in atTop, μ.real (W k) < ε ^ 2 / 8 :=
    hW_real_lim.eventually (gt_mem_nhds (by positivity))
  obtain ⟨k₀, hk₀⟩ := hev_U.exists
  let U : Set M := W k₀
  have hU_open : IsOpen U := hW_open k₀
  have hU_sub : bd ⊆ U := Metric.self_subset_thickening (by positivity) bd
  have huc : UniformContinuous f := CompactSpace.uniformContinuous_of_continuous f.continuous
  obtain ⟨γ₁, hγ₁pos, hγ₁⟩ := Metric.uniformContinuous_iff.1 huc ε hε
  have hsep_exists : ∃ γ₂ : ℝ, 0 < γ₂ ∧
      ∀ x y : M, dist x y < γ₂ → (x ∈ U ∧ y ∈ U) ∨ ∃ C ∈ ξ.parts, x ∈ C ∧ y ∈ C := by
    by_contra hall
    push Not at hall
    have hseq : ∀ k : ℕ, ∃ x y : M, dist x y < 1 / ((k : ℝ) + 1) ∧
        (x ∈ U → y ∉ U) ∧ ∀ C ∈ ξ.parts, x ∈ C → y ∉ C := fun k ↦
      hall (1 / ((k : ℝ) + 1)) (by positivity)
    choose x y hdist hnotU hnotC using hseq
    obtain ⟨z, -, ψ, hψmono, hx_lim⟩ := isCompact_univ.tendsto_subseq (x := x) (fun _ ↦ trivial)
    have hdist_zero : Tendsto (fun k ↦ dist (x (ψ k)) (y (ψ k))) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (hdist (ψ k)).le) ?_
      exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hψmono.tendsto_atTop
    have hy_lim : Tendsto (fun k ↦ y (ψ k)) atTop (𝓝 z) := by
      rw [Metric.tendsto_nhds]
      intro r hr
      filter_upwards [(Metric.tendsto_nhds.1 hx_lim) (r / 2) (half_pos hr),
        (Metric.tendsto_nhds.1 hdist_zero) (r / 2) (half_pos hr)] with k hxk hdk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hdk
      calc dist (y (ψ k)) z
          ≤ dist (y (ψ k)) (x (ψ k)) + dist (x (ψ k)) z := dist_triangle _ _ _
        _ = dist (x (ψ k)) (y (ψ k)) + dist (x (ψ k)) z := by rw [dist_comm]
        _ < r / 2 + r / 2 := add_lt_add hdk hxk
        _ = r := add_halves r
    have hsup : (⋃ C ∈ ξ.parts, C) = Set.univ := by
      simpa [Finset.sup_id_set_eq_sUnion] using ξ.sup_parts
    obtain ⟨C₀, hC₀, hzC₀⟩ := Set.mem_iUnion₂.1 (hsup.symm ▸ Set.mem_univ z)
    have hz_cl_compl : z ∈ closure C₀ᶜ := by
      rw [Metric.mem_closure_iff]
      intro r hr
      have hev : ∀ᶠ k : ℕ in atTop, dist (x (ψ k)) z < r ∧ dist (y (ψ k)) z < r :=
        ((Metric.tendsto_nhds.1 hx_lim) r hr).and ((Metric.tendsto_nhds.1 hy_lim) r hr)
      obtain ⟨k, hxk, hyk⟩ := hev.exists
      by_cases hxC : x (ψ k) ∈ C₀
      · have hyC : y (ψ k) ∉ C₀ := hnotC (ψ k) C₀ hC₀ hxC
        exact ⟨y (ψ k), hyC, by rwa [dist_comm]⟩
      · exact ⟨x (ψ k), hxC, by rwa [dist_comm]⟩
    have hz_fr : z ∈ frontier C₀ := by
      rw [frontier_eq_closure_inter_closure]
      exact ⟨subset_closure hzC₀, hz_cl_compl⟩
    have hzU : z ∈ U := hU_sub (Set.mem_biUnion hC₀ hz_fr)
    have hU_nhds : U ∈ 𝓝 z := hU_open.mem_nhds hzU
    have hev_inU : ∀ᶠ k : ℕ in atTop, x (ψ k) ∈ U ∧ y (ψ k) ∈ U :=
      (hx_lim.eventually hU_nhds).and (hy_lim.eventually hU_nhds)
    obtain ⟨k, hxk, hyk⟩ := hev_inU.exists
    exact hnotU (ψ k) hxk hyk
  obtain ⟨γ₂, hγ₂pos, hγ₂⟩ := hsep_exists
  refine ⟨U, min γ₁ γ₂, hU_open, hU_sub, hk₀, lt_min hγ₁pos hγ₂pos, fun x y hxy ↦ ?_⟩
  refine ⟨?_, hγ₂ x y (hxy.trans_le (min_le_right _ _))⟩
  simpa [Real.dist_eq] using hγ₁ (hxy.trans_le (min_le_left _ _))

/-- Symbolic itinerary code `ω_x : Fin n → Fin ξ.parts.card` of `x` under `n` iterates of `T`
relative to a finite partition `ξ` and enumeration `e : ξ.parts ≃ Fin ξ.parts.card`. -/
def orbitCode {M : Type*} (ξ : Finpartition (Set.univ : Set M))
    (e : ξ.parts ≃ Fin ξ.parts.card) (T : M → M) (n : ℕ) (x : M) :
    Fin n → Fin ξ.parts.card :=
  fun i ↦ e (ξ.indexedPartition.index (T^[i.1] x))

/-- Definitional expansion of `orbitCode`. -/
lemma orbitCode_def {M : Type*} (ξ : Finpartition (Set.univ : Set M))
    (e : ξ.parts ≃ Fin ξ.parts.card) (T : M → M) (n : ℕ) (x : M) :
    orbitCode ξ e T n x = fun i ↦ e (ξ.indexedPartition.index (T^[i.1] x)) := by rfl

/-- Evaluation of `orbitCode` at coordinate `i`. -/
@[simp]
lemma orbitCode_apply {M : Type*} (ξ : Finpartition (Set.univ : Set M))
    (e : ξ.parts ≃ Fin ξ.parts.card) (T : M → M) (n : ℕ) (x : M) (i : Fin n) :
    orbitCode ξ e T n x i = e (ξ.indexedPartition.index (T^[i.1] x)) := by rfl

private lemma flow_iterate_eq {M : Type*} [TopologicalSpace M] (ϕ : Flow ℝ M) (τ : ℝ) (i : ℕ)
    (x : M) : (ϕ τ)^[i] x = ϕ ((i : ℝ) * τ) x := by
  induction i with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, ← ϕ.map_add]
    congr 1; push_cast; ring

private lemma mem_part_dynamicalRefinement_iff {M : Type*} (ξ : Finpartition (Set.univ : Set M))
    (T : M → M) :
    ∀ (n : ℕ) {A : Set M} (_ : A ∈ (ξ.dynamicalRefinement T n).parts) {x : M} (_ : x ∈ A)
      (y : M),
      y ∈ A ↔ ∀ i : Fin n, ξ.indexedPartition.index (T^[i.1] y) =
        ξ.indexedPartition.index (T^[i.1] x)
  | 0, A, hA, _, _, y => by
    rw [Finpartition.dynamicalRefinement_zero] at hA
    have hA_eq : A = Set.univ := Finset.mem_singleton.1 (Finpartition.parts_top_subset _ hA)
    subst hA_eq
    simp
  | n + 1, A, hA, x, hxA, y => by
    rw [Finpartition.dynamicalRefinement_succ, Finpartition.parts_inf, Finset.mem_erase,
      Finset.mem_image] at hA
    rcases hA with ⟨_, ⟨C, B⟩, hCB, rfl⟩
    rcases Finset.mem_product.1 hCB with ⟨hC, hB⟩
    rcases Finpartition.mem_parts_preimage_iff.1 hB with ⟨_, D, hD, rfl⟩
    rcases hxA with ⟨hxC, hxD⟩
    have hidxC : ξ.indexedPartition.index x = ⟨C, hC⟩ :=
      (ξ.indexedPartition.mem_iff_index_eq (i := ⟨C, hC⟩)).1 hxC
    have hC_iff : y ∈ C ↔ ξ.indexedPartition.index y = ξ.indexedPartition.index x := by
      rw [hidxC]
      exact ξ.indexedPartition.mem_iff_index_eq (i := ⟨C, hC⟩)
    have hD_iff : T y ∈ D ↔
        ∀ j : Fin n, ξ.indexedPartition.index (T^[j.1] (T y)) =
          ξ.indexedPartition.index (T^[j.1] (T x)) :=
      mem_part_dynamicalRefinement_iff ξ T n hD hxD (T y)
    rw [Set.mem_inter_iff, Set.mem_preimage, hC_iff, hD_iff, Fin.forall_fin_succ]
    simp only [Fin.val_zero, Function.iterate_zero_apply, Fin.val_succ, Function.iterate_succ_apply]

/-- **Claim 2** (Section 4): for any point `x`, any subset `S ⊆ M` whose elements lie in
`goodVisitSet (ϕ τ) U n ε` and stay within `γ₀` of the orbit of `x` at times `0, τ, …, (n-1)τ`,
any finset `ℰ` of parts of `ξ.dynamicalRefinement (ϕ τ) n` meeting `S` has cardinality at most
`(normHammingBall (orbitCode ξ e (ϕ τ) n x) (ε / 2)).card`. -/
theorem claim_2_hamming_ball_card_bound {M : Type*} [MetricSpace M]
    (ϕ : Flow ℝ M) (τ : ℝ) (ξ : Finpartition (Set.univ : Set M))
    (e : ξ.parts ≃ Fin ξ.parts.card) {U : Set M} {γ₀ ε : ℝ}
    (hsep : ∀ a b : M, dist a b < γ₀ → (a ∈ U ∧ b ∈ U) ∨ ∃ C ∈ ξ.parts, a ∈ C ∧ b ∈ C)
    {n : ℕ} (hn : 0 < n) {x : M} {S : Set M}
    (hS_visit : ∀ y ∈ S, y ∈ goodVisitSet (ϕ τ) U n ε)
    (hS_dist : ∀ y ∈ S, ∀ i < n, dist (ϕ ((i : ℝ) * τ) y) (ϕ ((i : ℝ) * τ) x) < γ₀)
    {ℰ : Finset (Set M)} (hℰ_sub : ℰ ⊆ (ξ.dynamicalRefinement (ϕ τ) n).parts)
    (hℰ_meet : ∀ A ∈ ℰ, (A ∩ S).Nonempty) :
    ℰ.card ≤ (normHammingBall (orbitCode ξ e (ϕ τ) n x) (ε / 2)).card := by
  classical
  have hchoose : ∀ A : Set M, A ∈ ℰ → ∃ y : M, y ∈ A ∧ y ∈ S := fun A hA ↦
    let ⟨y, hyA, hyS⟩ := hℰ_meet A hA
    ⟨y, hyA, hyS⟩
  let pick : Set M → M := fun A ↦
    if h : A ∈ ℰ then (hchoose A h).choose else x
  let codeOf : Set M → Fin n → Fin ξ.parts.card := fun A ↦ orbitCode ξ e (ϕ τ) n (pick A)
  have hpick_spec : ∀ A ∈ ℰ, pick A ∈ A ∧ pick A ∈ S := fun A hA ↦ by
    simp only [pick, hA, ↓reduceDIte]
    exact (hchoose A hA).choose_spec
  refine Finset.card_le_card_of_injOn codeOf ?_ ?_
  · intro A hA
    rw [Finset.mem_coe, mem_normHammingBall_iff, normHammingDist_def]
    set y : M := pick A
    have hyS : y ∈ S := (hpick_spec A hA).2
    have hvisit : (1 / (n : ℝ)) *
        ∑ i ∈ Finset.range n, U.indicator (fun _ ↦ (1 : ℝ)) ((ϕ τ)^[i] y) < ε / 2 :=
      mem_goodVisitSet_iff.1 (hS_visit y hyS)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hham_le : (hammingDist (orbitCode ξ e (ϕ τ) n y) (orbitCode ξ e (ϕ τ) n x) : ℝ) ≤
        ∑ i ∈ Finset.range n, U.indicator (fun _ ↦ (1 : ℝ)) ((ϕ τ)^[i] y) := by
      have hcard_eq :
          (hammingDist (orbitCode ξ e (ϕ τ) n y) (orbitCode ξ e (ϕ τ) n x) : ℝ) =
          ∑ i : Fin n,
            if orbitCode ξ e (ϕ τ) n y i ≠ orbitCode ξ e (ϕ τ) n x i then (1 : ℝ) else 0 := by
        rw [hammingDist, Finset.card_filter]
        simp
      have hrange_eq :
          ∑ i ∈ Finset.range n, U.indicator (fun _ ↦ (1 : ℝ)) ((ϕ τ)^[i] y) =
          ∑ i : Fin n, U.indicator (fun _ ↦ (1 : ℝ)) ((ϕ τ)^[i.1] y) :=
        (Fin.sum_univ_eq_sum_range
          (fun i ↦ U.indicator (fun _ ↦ (1 : ℝ)) ((ϕ τ)^[i] y)) n).symm
      rw [hcard_eq, hrange_eq]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      split_ifs with hne
      · have hidx_ne : ξ.indexedPartition.index ((ϕ τ)^[i.1] y) ≠
            ξ.indexedPartition.index ((ϕ τ)^[i.1] x) := fun heq ↦ by
          apply hne
          simp only [orbitCode_apply, heq]
        have hd : dist ((ϕ τ)^[i.1] y) ((ϕ τ)^[i.1] x) < γ₀ := by
          rw [flow_iterate_eq, flow_iterate_eq]
          exact hS_dist y hyS i.1 i.2
        rcases hsep _ _ hd with ⟨hyU, _⟩ | ⟨C, hC, hyC, hxC⟩
        · rw [Set.indicator_of_mem hyU]
        · exfalso
          apply hidx_ne
          rw [(ξ.indexedPartition.mem_iff_index_eq (i := ⟨C, hC⟩)).1 hyC,
            (ξ.indexedPartition.mem_iff_index_eq (i := ⟨C, hC⟩)).1 hxC]
      · exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have hdiv : (hammingDist (orbitCode ξ e (ϕ τ) n y) (orbitCode ξ e (ϕ τ) n x) : ℝ) / (n : ℝ) ≤
        (1 / (n : ℝ)) *
          ∑ i ∈ Finset.range n, U.indicator (fun _ ↦ (1 : ℝ)) ((ϕ τ)^[i] y) := by
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right hham_le hn_pos.le
    exact (hdiv.trans_lt hvisit).le
  · intro A₁ hA₁ A₂ hA₂ hcode
    have hA₁' : A₁ ∈ ℰ := Finset.mem_coe.1 hA₁
    have hA₂' : A₂ ∈ ℰ := Finset.mem_coe.1 hA₂
    have h1 : pick A₁ ∈ A₁ := (hpick_spec A₁ hA₁').1
    have h2 : pick A₂ ∈ A₂ := (hpick_spec A₂ hA₂').1
    have hidx : ∀ i : Fin n, ξ.indexedPartition.index ((ϕ τ)^[i.1] (pick A₁)) =
        ξ.indexedPartition.index ((ϕ τ)^[i.1] (pick A₂)) := fun i ↦ by
      have hi := congrFun hcode i
      simp only [codeOf, orbitCode_apply] at hi
      exact e.injective hi
    have hmem : pick A₁ ∈ A₂ :=
      (mem_part_dynamicalRefinement_iff ξ (ϕ τ) n (hℰ_sub hA₂') h2 (pick A₁)).2 hidx
    by_contra hne
    exact Set.disjoint_left.1
      ((ξ.dynamicalRefinement (ϕ τ) n).disjoint (hℰ_sub hA₁') (hℰ_sub hA₂') hne) h1 hmem

/-- **Claim 2 (explicit Hamming volume form)**: under the hypotheses of
`claim_2_hamming_ball_card_bound` with `0 ≤ ε`, the cardinality of `ℰ` is bounded by
`TauCeti.hammingBallVolume ξ.parts.card n ⌊n * (ε / 2)⌋₊`. -/
theorem claim_2_hamming_ball_volume_bound {M : Type*} [MetricSpace M]
    (ϕ : Flow ℝ M) (τ : ℝ) (ξ : Finpartition (Set.univ : Set M))
    {U : Set M} {γ₀ ε : ℝ} (hε : 0 ≤ ε)
    (hsep : ∀ a b : M, dist a b < γ₀ → (a ∈ U ∧ b ∈ U) ∨ ∃ C ∈ ξ.parts, a ∈ C ∧ b ∈ C)
    {n : ℕ} (hn : 0 < n) {x : M} {S : Set M}
    (hS_visit : ∀ y ∈ S, y ∈ goodVisitSet (ϕ τ) U n ε)
    (hS_dist : ∀ y ∈ S, ∀ i < n, dist (ϕ ((i : ℝ) * τ) y) (ϕ ((i : ℝ) * τ) x) < γ₀)
    {ℰ : Finset (Set M)} (hℰ_sub : ℰ ⊆ (ξ.dynamicalRefinement (ϕ τ) n).parts)
    (hℰ_meet : ∀ A ∈ ℰ, (A ∩ S).Nonempty) :
    ℰ.card ≤ TauCeti.hammingBallVolume ξ.parts.card n (Nat.floor ((n : ℝ) * (ε / 2))) := by
  let e : ξ.parts ≃ Fin ξ.parts.card := ξ.parts.equivFin
  have hcard := claim_2_hamming_ball_card_bound ϕ τ ξ e hsep hn hS_visit hS_dist hℰ_sub hℰ_meet
  rwa [lemma_4_5_hamming_ball_card hn _ (div_nonneg hε zero_le_two),
    ← TauCeti.hammingBallVolume_def] at hcard

end ZeroBoundaryAndClaim2

/-! ### Classical Katok Lower Bound (Section 4 & Appendix A) -/

section ClassicalKatokLower

private lemma measureReal_inter4_gt {M : Type*} [MeasurableSpace M] {μ : Measure M}
    [IsProbabilityMeasure μ] {S₁ S₂ S₃ S₄ : Set M} {a₁ a₂ a₃ a₄ : ℝ}
    (h₁ : MeasurableSet S₁) (h₂ : MeasurableSet S₂) (h₃ : MeasurableSet S₃)
    (h₄ : MeasurableSet S₄) (hm₁ : 1 - a₁ < μ.real S₁) (hm₂ : 1 - a₂ < μ.real S₂)
    (hm₃ : 1 - a₃ < μ.real S₃) (hm₄ : 1 - a₄ < μ.real S₄) :
    1 - a₁ - a₂ - a₃ - a₄ < μ.real (S₁ ∩ S₂ ∩ S₃ ∩ S₄) := by
  have hm : MeasurableSet (S₁ ∩ S₂ ∩ S₃ ∩ S₄) := ((h₁.inter h₂).inter h₃).inter h₄
  have hc1 : μ.real S₁ᶜ < a₁ := by rw [probReal_compl_eq_one_sub h₁]; linarith
  have hc2 : μ.real S₂ᶜ < a₂ := by rw [probReal_compl_eq_one_sub h₂]; linarith
  have hc3 : μ.real S₃ᶜ < a₃ := by rw [probReal_compl_eq_one_sub h₃]; linarith
  have hc4 : μ.real S₄ᶜ < a₄ := by rw [probReal_compl_eq_one_sub h₄]; linarith
  have hcompl : (S₁ ∩ S₂ ∩ S₃ ∩ S₄)ᶜ = ((S₁ᶜ ∪ S₂ᶜ) ∪ S₃ᶜ) ∪ S₄ᶜ := by
    simp only [Set.compl_inter]
  have hle : μ.real (S₁ ∩ S₂ ∩ S₃ ∩ S₄)ᶜ ≤
      μ.real S₁ᶜ + μ.real S₂ᶜ + μ.real S₃ᶜ + μ.real S₄ᶜ := by
    rw [hcompl]
    calc μ.real (((S₁ᶜ ∪ S₂ᶜ) ∪ S₃ᶜ) ∪ S₄ᶜ)
        ≤ μ.real ((S₁ᶜ ∪ S₂ᶜ) ∪ S₃ᶜ) + μ.real S₄ᶜ := measureReal_union_le _ _
      _ ≤ (μ.real (S₁ᶜ ∪ S₂ᶜ) + μ.real S₃ᶜ) + μ.real S₄ᶜ := by
          gcongr; exact measureReal_union_le _ _
      _ ≤ ((μ.real S₁ᶜ + μ.real S₂ᶜ) + μ.real S₃ᶜ) + μ.real S₄ᶜ := by
          gcongr; exact measureReal_union_le _ _
      _ = μ.real S₁ᶜ + μ.real S₂ᶜ + μ.real S₃ᶜ + μ.real S₄ᶜ := by ring
  rw [probReal_compl_eq_one_sub hm] at hle
  linarith

private lemma hammingBallVolume_pos (N n r : ℕ) :
    0 < TauCeti.hammingBallVolume N n r := by
  rw [TauCeti.hammingBallVolume_def]
  have h1 : 1 ≤ ∑ k ∈ Finset.range (r + 1), n.choose k * (N - 1) ^ k := by
    calc (1 : ℕ) = n.choose 0 * (N - 1) ^ 0 := by simp
      _ ≤ ∑ k ∈ Finset.range (r + 1), n.choose k * (N - 1) ^ k :=
        Finset.single_le_sum (f := fun k ↦ n.choose k * (N - 1) ^ k)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.2 (Nat.zero_lt_succ r))
  omega

/-- **Classical Katok Lower Bound for a finite zero-boundary partition**:
for any continuous flow `ϕ` on a compact metric Borel probability space `(M, μ)` preserving `μ`,
any `τ > 0` such that `ϕ τ` is ergodic, any finite measurable partition `ξ` with
`μ (frontier C) = 0` for all `C ∈ ξ.parts` and `3 ≤ ξ.parts.card`, any `δ ∈ (0, 1)`, and any
`f : C(M, ℝ)`:
`(1 / τ) h_μ(ϕ_τ, ξ) + ∫ f dμ ≤ ⨆ γ > 0, liminf_{n → ∞} (1 / (n τ)) log N^μ(δ, nτ, γ, f)`. -/
theorem classical_katok_lower_bound_partition {M : Type*} [MetricSpace M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] (ϕ : Flow ℝ M) (μ : Measure M) [IsProbabilityMeasure μ]
    (hmp : IsFamilyMeasurePreserving (fun t : ℝ ↦ ϕ t) μ) {τ : ℝ} (hτ : 0 < τ)
    (hErg : Ergodic (ϕ τ) μ) (ξ : Finpartition (Set.univ : Set M))
    (hξm : ∀ C ∈ ξ.parts, MeasurableSet C) (hξbd : ∀ C ∈ ξ.parts, μ (frontier C) = 0)
    (hξcard : 3 ≤ ξ.parts.card) {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) (f : C(M, ℝ)) :
    ((1 / τ * dynamicalPartitionEntropy (ϕ τ) μ ξ + ∫ x, f x ∂μ : ℝ) : EReal) ≤
      ⨆ (γ : ℝ) (_ : γ ∈ Ioi (0 : ℝ)),
        liminf (fun n : ℕ ↦
          (((1 / ((n : ℝ) * τ)) *
            Real.log (classicalMetricSumInf ϕ μ δ ((n : ℝ) * τ) γ f) : ℝ) : EReal)) atTop := by
  classical
  set N : ℕ := ξ.parts.card
  set hξ : ℝ := dynamicalPartitionEntropy (ϕ τ) μ ξ
  set If : ℝ := ∫ x, f x ∂μ
  set RHS : EReal := ⨆ (γ : ℝ) (_ : γ ∈ Ioi (0 : ℝ)),
    liminf (fun n : ℕ ↦
      (((1 / ((n : ℝ) * τ)) *
        Real.log (classicalMetricSumInf ϕ μ δ ((n : ℝ) * τ) γ f) : ℝ) : EReal)) atTop
  let err : ℝ → ℝ := fun ε ↦
    ε / τ + 2 * ε +
      (1 / τ) * ((ε / 2) * Real.log ((N : ℝ) - 1) - (ε / 2) * Real.log (ε / 2) -
        (1 - ε / 2) * Real.log (1 - ε / 2))
  have hfixed_eps : ∀ ε : ℝ, 0 < ε → ε < (1 - δ) / 2 → ε < 2 / 3 →
      ((1 / τ * hξ + If - err ε : ℝ) : EReal) ≤ RHS := by
    intro ε hε0 hεδ hε23
    obtain ⟨U, γ₀, hU_open, _, hU_meas, hγ₀_pos, hγ₀⟩ :=
      exists_open_frontier_nhd_and_scale μ ξ hξbd f hε0
    have hU_measSet : MeasurableSet U := hU_open.measurableSet
    have hFamErg : IsFamilyErgodic (fun t : ℝ ↦ ϕ t) μ :=
      isFamilyErgodic_of_ergodic_time hmp hErg
    have hSemiErg : IsErgodicSemiflow (fun t : ℝ ↦ ϕ t) μ :=
      isErgodicSemiflow_of_isFamilyErgodic hFamErg
    have hφ_cont : Continuous (Function.uncurry fun t : ℝ ↦ ϕ t) :=
      ϕ.continuous continuous_fst continuous_snd
    have hφ_meas : Measurable (Function.uncurry fun t : ℝ ↦ ϕ t) := hφ_cont.measurable
    have hf_int : Integrable f μ :=
      Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖
        (Eventually.of_forall fun x ↦ ContinuousMap.norm_coe_le_norm f x)
    have hBirk_cont : ∀ᵐ x ∂μ,
        Tendsto (fun T : ℝ ↦ flowBirkhoffAverage (fun t : ℝ ↦ ϕ t) f T x) atTop (𝓝 If) :=
      hSemiErg.ae_tendsto_flowBirkhoffAverage_integral ϕ.map_zero_apply
        (fun s t _ _ x ↦ by rw [add_comm, ϕ.map_add]) hφ_meas (fun t _ ↦ hmp t) hf_int
    have hseq_top : Tendsto (fun n : ℕ ↦ (n : ℝ) * τ) atTop atTop :=
      Tendsto.atTop_mul_const hτ tendsto_natCast_atTop_atTop
    let gBirk : ℕ → M → ℝ := fun n x ↦ flowBirkhoffAverage (fun t : ℝ ↦ ϕ t) f ((n : ℝ) * τ) x
    have hgBirk_ae : ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ gBirk n x) atTop (𝓝 If) :=
      hBirk_cont.mono fun _ hx ↦ hx.comp hseq_top
    have hgBirk_meas : ∀ n : ℕ, AEStronglyMeasurable (gBirk n) μ := fun n ↦ by
      have hcont_int : Continuous (fun x : M ↦ ∫ s in (0 : ℝ)..((n : ℝ) * τ), f (ϕ s x)) := by
        have hF : Continuous (Function.uncurry fun (x : M) (s : ℝ) ↦ f (ϕ s x)) :=
          f.continuous.comp (ϕ.continuous continuous_snd continuous_fst)
        exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          hF (0 : ℝ) ((n : ℝ) * τ)
      have hcont : Continuous (gBirk n) := by
        have heq : gBirk n = fun x : M ↦
            ((n : ℝ) * τ)⁻¹ * ∫ s in (0 : ℝ)..((n : ℝ) * τ), f (ϕ s x) := by
          funext x
          simp only [gBirk, flowBirkhoffAverage_def, flowOrbitalIntegral_def, smul_eq_mul]
        rw [heq]
        exact continuous_const.mul hcont_int
      exact hcont.aestronglyMeasurable
    obtain ⟨t₁, ht₁_meas, ht₁_le, ht₁_unif⟩ :=
      tendstoUniformlyOn_of_ae_tendsto' hgBirk_meas hgBirk_ae
        (ENNReal.ofReal_pos.2 (by positivity : (0 : ℝ) < ε / 8))
    let B : Set M := t₁ᶜ
    have hB_meas : MeasurableSet B := ht₁_meas.compl
    have hB_gt : 1 - ε / 4 < μ.real B := by
      have ht₁_real : μ.real t₁ ≤ ε / 8 := by
        rw [measureReal_def]
        calc (μ t₁).toReal
            ≤ (ENNReal.ofReal (ε / 8)).toReal :=
              ENNReal.toReal_mono ENNReal.ofReal_ne_top ht₁_le
          _ = ε / 8 := ENNReal.toReal_ofReal (by positivity)
      rw [show B = t₁ᶜ from rfl, probReal_compl_eq_one_sub ht₁_meas]
      linarith
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 ((Metric.tendstoUniformlyOn_iff.1 ht₁_unif) ε hε0)
    let gSMB : ℕ → M → ℝ := fun n x ↦
      (1 / (n : ℝ)) * infoFun μ (ξ.dynamicalRefinement (ϕ τ) n) x
    have hgSMB_ae : ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ gSMB n x) atTop (𝓝 hξ) :=
      hErg.ae_tendsto_infoFun_dynamicalRefinement_div hξm
    have hgSMB_meas : ∀ n : ℕ, AEStronglyMeasurable (gSMB n) μ := fun n ↦
      (measurable_const.mul (measurable_infoFun μ fun _ hC ↦
        ξ.measurableSet_of_mem_dynamicalRefinement hξm hErg.measurable n hC)).aestronglyMeasurable
    obtain ⟨t₂, ht₂_meas, ht₂_le, ht₂_unif⟩ :=
      tendstoUniformlyOn_of_ae_tendsto' hgSMB_meas hgSMB_ae
        (ENNReal.ofReal_pos.2 (by positivity : (0 : ℝ) < ε / 8))
    let B₂ : Set M := t₂ᶜ
    have hB₂_gt : 1 - ε / 4 < μ.real B₂ := by
      have ht₂_real : μ.real t₂ ≤ ε / 8 := by
        rw [measureReal_def]
        calc (μ t₂).toReal
            ≤ (ENNReal.ofReal (ε / 8)).toReal :=
              ENNReal.toReal_mono ENNReal.ofReal_ne_top ht₂_le
          _ = ε / 8 := ENNReal.toReal_ofReal (by positivity)
      rw [show B₂ = t₂ᶜ from rfl, probReal_compl_eq_one_sub ht₂_meas]
      linarith
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 ((Metric.tendstoUniformlyOn_iff.1 ht₂_unif) ε hε0)
    let A_minus : ℕ → Finset (Set M) := fun n ↦
      (ξ.dynamicalRefinement (ϕ τ) n).parts.filter fun A ↦
        μ.real A < Real.exp (-(n : ℝ) * (hξ - ε))
    have hAminus_meas : ∀ n : ℕ, MeasurableSet (⋃ A ∈ A_minus n, A) := fun n ↦
      Finset.measurableSet_biUnion (A_minus n) fun A hA ↦
        ξ.measurableSet_of_mem_dynamicalRefinement hξm hErg.measurable n
          (Finset.mem_filter.1 hA).1
    have hAminus_gt : ∀ n : ℕ, max N₂ 1 ≤ n → 1 - ε / 4 < μ.real (⋃ A ∈ A_minus n, A) := by
      intro n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by
        have : 1 ≤ n := (le_max_right N₂ 1).trans hn
        exact_mod_cast (Nat.pos_of_ne_zero (by omega))
      have hsub : B₂ ⊆ ⋃ A ∈ A_minus n, A := by
        intro x hx
        have hsup : (⋃ A ∈ (ξ.dynamicalRefinement (ϕ τ) n).parts, A) = Set.univ := by
          simpa [Finset.sup_id_set_eq_sUnion] using (ξ.dynamicalRefinement (ϕ τ) n).sup_parts
        obtain ⟨A, hA, hxA⟩ := Set.mem_iUnion₂.1 (hsup.symm ▸ Set.mem_univ x)
        refine Set.mem_biUnion (Finset.mem_filter.2 ⟨hA, ?_⟩) hxA
        rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ) (s := A)) with hA0 | hApos
        · rw [← hA0]
          exact Real.exp_pos _
        · have hclose := hN₂ n ((le_max_left N₂ 1).trans hn) x hx
          rw [Real.dist_eq] at hclose
          have hgt : hξ - ε < gSMB n x := by linarith [(abs_lt.1 hclose).2]
          simp only [gSMB] at hgt
          rw [infoFun_apply_of_mem μ hA hxA] at hgt
          have hlog : Real.log (μ.real A) < -(n : ℝ) * (hξ - ε) := by
            have hmul := mul_lt_mul_of_pos_left hgt hn_pos
            have hcancel : (n : ℝ) * ((1 / (n : ℝ)) * -Real.log (μ.real A)) =
                -Real.log (μ.real A) := by
              field_simp [hn_pos.ne']
            linarith
          exact (Real.log_lt_iff_lt_exp hApos).1 hlog
      exact hB₂_gt.trans_le (measureReal_mono hsub (measure_ne_top μ _))
    set γ : ℝ := γ₀ / 2
    have hγ_pos : 0 < γ := half_pos hγ₀_pos
    have hγ_lt : γ < γ₀ := half_lt_self hγ₀_pos
    let P_vol : ℕ → ℕ := fun n ↦ TauCeti.hammingBallVolume N n (Nat.floor ((n : ℝ) * (ε / 2)))
    have hstep_n : ∀ n : ℕ, max (max N₁ N₂) 1 ≤ n →
        ((1 - δ) / 4) * Real.exp ((n : ℝ) * (hξ - ε)) / (P_vol n : ℝ) *
          Real.exp (((n : ℝ) * τ) * (If - 2 * ε)) ≤
          classicalMetricSumInf ϕ μ δ ((n : ℝ) * τ) γ f := by
      intro n hn
      have hn1 : N₁ ≤ n := ((le_max_left N₁ N₂).trans (le_max_left _ _)).trans hn
      have hn2 : max N₂ 1 ≤ n :=
        max_le (((le_max_right N₁ N₂).trans (le_max_left _ _)).trans hn)
          ((le_max_right _ _).trans hn)
      have hn_pos_nat : 0 < n := Nat.pos_of_ne_zero (by
        have : 1 ≤ n := (le_max_right _ _).trans hn; omega)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos_nat
      have hnt_pos : 0 < (n : ℝ) * τ := mul_pos hn_pos hτ
      have hP_pos : (0 : ℝ) < (P_vol n : ℝ) := by
        exact_mod_cast hammingBallVolume_pos N n (Nat.floor ((n : ℝ) * (ε / 2)))
      rw [classicalMetricSumInf_def]
      refine le_csInf
        ((classicalMetricCoverFamily_nonempty ϕ μ hδ.1 ((n : ℝ) * τ) hγ_pos).image _) ?_
      rintro _ ⟨F, hF, rfl⟩
      rw [mem_metricCoverFamily_iff] at hF
      let CF : Set M := ⋃ x ∈ F, classicalBowenBall ϕ x ((n : ℝ) * τ) γ
      have hCF_meas : MeasurableSet CF :=
        Finset.measurableSet_biUnion F fun x _ ↦
          (isOpen_classicalBowenBall ϕ x ((n : ℝ) * τ) γ).measurableSet
      have hCF_gt : 1 - δ < μ.real CF := by
        rw [measureReal_def]
        exact (ENNReal.ofReal_lt_iff_lt_toReal (by linarith [hδ.2]) (measure_ne_top μ _)).1 hF
      let G₁ : Set M := ⋃ A ∈ A_minus n, A
      let G₂ : Set M := goodVisitSet (ϕ τ) U n ε
      have hG₁_gt : 1 - ε / 4 < μ.real G₁ := hAminus_gt n hn2
      have hG₂_meas : MeasurableSet G₂ :=
        measurableSet_goodVisitSet (hmp τ).measurable hU_measSet n ε
      have hG₂_gt : 1 - ε / 4 < μ.real G₂ :=
        claim_1_bad_visit_measure (hmp τ) hU_measSet hε0 hU_meas hn_pos_nat
      let Q : Set M := CF ∩ G₁ ∩ G₂ ∩ B
      have hQ_gt : (1 - δ) / 4 < μ.real Q := by
        have h4 := measureReal_inter4_gt hCF_meas (hAminus_meas n) hG₂_meas hB_meas
          hCF_gt hG₁_gt hG₂_gt hB_gt
        linarith
      let ℰ : Finset (Set M) := (A_minus n).filter fun A ↦ (A ∩ Q).Nonempty
      have hQ_sub : Q ⊆ ⋃ A ∈ ℰ, A := by
        intro y hy
        have hyG₁ : y ∈ G₁ := hy.1.1.2
        obtain ⟨A, hA, hyA⟩ := Set.mem_iUnion₂.1 hyG₁
        exact Set.mem_biUnion (Finset.mem_filter.2 ⟨hA, ⟨y, hyA, hy⟩⟩) hyA
      have hℰ_card_gt : ((1 - δ) / 4) * Real.exp ((n : ℝ) * (hξ - ε)) < (ℰ.card : ℝ) := by
        have hQ_le : μ.real Q ≤ (ℰ.card : ℝ) * Real.exp (-(n : ℝ) * (hξ - ε)) := by
          calc μ.real Q
              ≤ μ.real (⋃ A ∈ ℰ, A) := measureReal_mono hQ_sub (measure_ne_top μ _)
            _ ≤ ∑ A ∈ ℰ, μ.real A := measureReal_biUnion_finset_le ℰ id
            _ ≤ ∑ _A ∈ ℰ, Real.exp (-(n : ℝ) * (hξ - ε)) := Finset.sum_le_sum fun A hA ↦
                (Finset.mem_filter.1 (Finset.mem_filter.1 hA).1).2.le
            _ = (ℰ.card : ℝ) * Real.exp (-(n : ℝ) * (hξ - ε)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
        have hstrict : (1 - δ) / 4 < (ℰ.card : ℝ) * Real.exp (-(n : ℝ) * (hξ - ε)) :=
          hQ_gt.trans_le hQ_le
        have hmul := mul_lt_mul_of_pos_right hstrict (Real.exp_pos ((n : ℝ) * (hξ - ε)))
        have hcancel : (ℰ.card : ℝ) * Real.exp (-(n : ℝ) * (hξ - ε)) *
            Real.exp ((n : ℝ) * (hξ - ε)) = (ℰ.card : ℝ) := by
          rw [mul_assoc, ← Real.exp_add]
          have hzero : -(n : ℝ) * (hξ - ε) + (n : ℝ) * (hξ - ε) = 0 := by ring
          rw [hzero, Real.exp_zero, mul_one]
        linarith
      let F' : Finset M := F.filter fun x ↦
        (classicalBowenBall ϕ x ((n : ℝ) * τ) γ ∩ G₂ ∩ B).Nonempty
      let ℰx : M → Finset (Set M) := fun x ↦
        (A_minus n).filter fun A ↦
          (A ∩ (classicalBowenBall ϕ x ((n : ℝ) * τ) γ ∩ G₂ ∩ B)).Nonempty
      have hℰ_sub_biUnion : ℰ ⊆ F'.biUnion ℰx := by
        intro A hA
        rcases Finset.mem_filter.1 hA with ⟨hA_min, y, hyA, hyQ⟩
        obtain ⟨x, hxF, hyx⟩ := Set.mem_iUnion₂.1 hyQ.1.1.1
        have hyS : y ∈ classicalBowenBall ϕ x ((n : ℝ) * τ) γ ∩ G₂ ∩ B :=
          ⟨⟨hyx, hyQ.1.2⟩, hyQ.2⟩
        exact Finset.mem_biUnion.2
          ⟨x, Finset.mem_filter.2 ⟨hxF, ⟨y, hyS⟩⟩, Finset.mem_filter.2 ⟨hA_min, ⟨y, hyA, hyS⟩⟩⟩
      have hℰx_le : ∀ x ∈ F', (ℰx x).card ≤ P_vol n := fun x _ ↦ by
        refine claim_2_hamming_ball_volume_bound ϕ τ ξ hε0.le
          (fun a b hab ↦ (hγ₀ a b hab).2) hn_pos_nat (x := x)
          (S := classicalBowenBall ϕ x ((n : ℝ) * τ) γ ∩ G₂ ∩ B)
          (fun y hy ↦ hy.1.2)
          (fun y hy i hi ↦ ?_)
          (fun A hA ↦ (Finset.mem_filter.1 (Finset.mem_filter.1 hA).1).1)
          (fun A hA ↦ (Finset.mem_filter.1 hA).2)
        have hit_mem : (i : ℝ) * τ ∈ Icc 0 ((n : ℝ) * τ) := by
          refine ⟨mul_nonneg (Nat.cast_nonneg i) hτ.le, ?_⟩
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi.le) hτ.le
        rw [dist_comm]
        exact (mem_classicalBowenBall_iff.1 hy.1.1 ((i : ℝ) * τ) hit_mem).trans hγ_lt
      have hℰ_le_F' : ℰ.card ≤ F'.card * P_vol n := by
        calc ℰ.card
            ≤ (F'.biUnion ℰx).card := Finset.card_le_card hℰ_sub_biUnion
          _ ≤ ∑ x ∈ F', (ℰx x).card := Finset.card_biUnion_le
          _ ≤ ∑ _x ∈ F', P_vol n := Finset.sum_le_sum hℰx_le
          _ = F'.card * P_vol n := by rw [Finset.sum_const, smul_eq_mul]
      have hF'_card_ge : ((1 - δ) / 4) * Real.exp ((n : ℝ) * (hξ - ε)) / (P_vol n : ℝ) ≤
          (F'.card : ℝ) := by
        rw [div_le_iff₀ hP_pos]
        have hℰ_le_F'_real : (ℰ.card : ℝ) ≤ (F'.card : ℝ) * (P_vol n : ℝ) := by
          exact_mod_cast hℰ_le_F'
        exact hℰ_card_gt.le.trans hℰ_le_F'_real
      have hInt_ge : ∀ x ∈ F',
          ((n : ℝ) * τ) * (If - 2 * ε) ≤ ∫ s in (0 : ℝ)..((n : ℝ) * τ), f (ϕ s x) := by
        intro x hx
        rcases (Finset.mem_filter.1 hx).2 with ⟨y, ⟨hy_ball, _⟩, hyB⟩
        have hdiff_le : |(∫ s in (0 : ℝ)..((n : ℝ) * τ), f (ϕ s x)) -
            (∫ s in (0 : ℝ)..((n : ℝ) * τ), f (ϕ s y))| ≤ ((n : ℝ) * τ) * ε := by
          rw [← intervalIntegral.integral_sub (intervalIntegrable_comp_flow ϕ f x 0 _)
            (intervalIntegrable_comp_flow ϕ f y 0 _)]
          have hpt : ∀ s ∈ uIoc 0 ((n : ℝ) * τ), ‖f (ϕ s x) - f (ϕ s y)‖ ≤ ε := fun s hs ↦ by
            rw [uIoc_of_le hnt_pos.le] at hs
            have hds : dist (ϕ s x) (ϕ s y) < γ₀ :=
              (mem_classicalBowenBall_iff.1 hy_ball s ⟨hs.1.le, hs.2⟩).trans hγ_lt
            simpa [Real.norm_eq_abs] using (hγ₀ _ _ hds).1.le
          have hb := intervalIntegral.norm_integral_le_of_norm_le_const hpt
          rw [Real.norm_eq_abs, sub_zero, abs_of_pos hnt_pos] at hb
          linarith
        have hy_close := hN₁ n hn1 y hyB
        rw [Real.dist_eq] at hy_close
        have hy_avg : If - ε < gBirk n y := by linarith [(abs_lt.1 hy_close).2]
        have hy_int_gt : ((n : ℝ) * τ) * (If - ε) <
            ∫ s in (0 : ℝ)..((n : ℝ) * τ), f (ϕ s y) := by
          simp only [gBirk, flowBirkhoffAverage_def, flowOrbitalIntegral_def, smul_eq_mul] at hy_avg
          have hmul := mul_lt_mul_of_pos_left hy_avg hnt_pos
          have hcancel : ((n : ℝ) * τ) * (((n : ℝ) * τ)⁻¹ *
              ∫ s in (0 : ℝ)..((n : ℝ) * τ), f (ϕ s y)) =
              ∫ s in (0 : ℝ)..((n : ℝ) * τ), f (ϕ s y) := by
            field_simp [hnt_pos.ne']
          linarith
        linarith [(abs_le.1 hdiff_le).1]
      calc ((1 - δ) / 4) * Real.exp ((n : ℝ) * (hξ - ε)) / (P_vol n : ℝ) *
              Real.exp (((n : ℝ) * τ) * (If - 2 * ε))
          ≤ (F'.card : ℝ) * Real.exp (((n : ℝ) * τ) * (If - 2 * ε)) :=
            mul_le_mul_of_nonneg_right hF'_card_ge (Real.exp_pos _).le
        _ = ∑ _x ∈ F', Real.exp (((n : ℝ) * τ) * (If - 2 * ε)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ F', Real.exp (∫ s in (0 : ℝ)..((n : ℝ) * τ), f (ϕ s x)) :=
            Finset.sum_le_sum fun x hx ↦ Real.exp_le_exp.2 (hInt_ge x hx)
        _ ≤ ∑ x ∈ F, Real.exp (∫ s in (0 : ℝ)..((n : ℝ) * τ), f (ϕ s x)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ F)
              fun _ _ _ ↦ (Real.exp_pos _).le
    let a : ℕ → ℝ := fun n ↦
      (1 / τ) * (hξ - ε) + (If - 2 * ε) +
        (1 / ((n : ℝ) * τ)) * Real.log ((1 - δ) / 4) -
        (1 / τ) * (Real.log (P_vol n : ℝ) / (n : ℝ))
    have ha_le : ∀ᶠ n : ℕ in atTop,
        ((a n : ℝ) : EReal) ≤
          (((1 / ((n : ℝ) * τ)) *
            Real.log (classicalMetricSumInf ϕ μ δ ((n : ℝ) * τ) γ f) : ℝ) : EReal) := by
      filter_upwards [eventually_ge_atTop (max (max N₁ N₂) 1)] with n hn
      have hn_pos_nat : 0 < n := Nat.pos_of_ne_zero (by
        have : 1 ≤ n := (le_max_right _ _).trans hn; omega)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos_nat
      have hnt_pos : 0 < (n : ℝ) * τ := mul_pos hn_pos hτ
      have hP_pos : (0 : ℝ) < (P_vol n : ℝ) := by
        exact_mod_cast hammingBallVolume_pos N n (Nat.floor ((n : ℝ) * (ε / 2)))
      have hc_pos : 0 < (1 - δ) / 4 := by linarith [hδ.2]
      have hL_pos : 0 < ((1 - δ) / 4) * Real.exp ((n : ℝ) * (hξ - ε)) / (P_vol n : ℝ) *
          Real.exp (((n : ℝ) * τ) * (If - 2 * ε)) := by positivity
      have hlog := Real.log_le_log hL_pos (hstep_n n hn)
      have hlog_eq : Real.log (((1 - δ) / 4) * Real.exp ((n : ℝ) * (hξ - ε)) / (P_vol n : ℝ) *
          Real.exp (((n : ℝ) * τ) * (If - 2 * ε))) =
          Real.log ((1 - δ) / 4) + (n : ℝ) * (hξ - ε) - Real.log (P_vol n : ℝ) +
            ((n : ℝ) * τ) * (If - 2 * ε) := by
        rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
          Real.log_div (by positivity) hP_pos.ne',
          Real.log_mul hc_pos.ne' (Real.exp_pos _).ne',
          Real.log_exp, Real.log_exp]
      rw [hlog_eq] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (one_div_pos.2 hnt_pos).le
      have halg : (1 / ((n : ℝ) * τ)) * (Real.log ((1 - δ) / 4) + (n : ℝ) * (hξ - ε) -
          Real.log (P_vol n : ℝ) + ((n : ℝ) * τ) * (If - 2 * ε)) = a n := by
        simp only [a]
        field_simp [hn_pos.ne', hτ.ne']
        ring
      rw [halg] at hmul
      exact_mod_cast hmul
    have hr_lt : ε / 2 < ((N : ℝ) - 2) / (N : ℝ) := by
      have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hξcard
      have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
      have hthird : (1 : ℝ) / 3 ≤ ((N : ℝ) - 2) / (N : ℝ) := by
        rw [div_le_div_iff₀ (by norm_num) hNpos]
        linarith
      linarith
    have hP_lim : Tendsto (fun n : ℕ ↦ Real.log (P_vol n : ℝ) / (n : ℝ)) atTop
        (𝓝 ((ε / 2) * Real.log ((N : ℝ) - 1) - (ε / 2) * Real.log (ε / 2) -
          (1 - ε / 2) * Real.log (1 - ε / 2))) :=
      lemma_4_5_hamming_ball_growth hξcard (half_pos hε0).le hr_lt
    have hconst_lim : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) * τ)) * Real.log ((1 - δ) / 4))
        atTop (𝓝 0) := by
      have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) * τ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hseq_top
      simpa [zero_mul] using hinv.mul (tendsto_const_nhds (x := Real.log ((1 - δ) / 4)))
    have ha_lim : Tendsto a atTop (𝓝 (1 / τ * hξ + If - err ε)) := by
      have h1 : Tendsto a atTop
          (𝓝 ((1 / τ) * (hξ - ε) + (If - 2 * ε) + 0 -
            (1 / τ) * ((ε / 2) * Real.log ((N : ℝ) - 1) - (ε / 2) * Real.log (ε / 2) -
              (1 - ε / 2) * Real.log (1 - ε / 2)))) :=
        ((tendsto_const_nhds.add hconst_lim).sub (hP_lim.const_mul (1 / τ)))
      have heq : (1 / τ) * (hξ - ε) + (If - 2 * ε) + 0 -
          (1 / τ) * ((ε / 2) * Real.log ((N : ℝ) - 1) - (ε / 2) * Real.log (ε / 2) -
            (1 - ε / 2) * Real.log (1 - ε / 2)) = 1 / τ * hξ + If - err ε := by
        simp only [err]
        ring
      rwa [heq] at h1
    have ha_ereal : Tendsto (fun n : ℕ ↦ ((a n : ℝ) : EReal)) atTop
        (𝓝 ((1 / τ * hξ + If - err ε : ℝ) : EReal)) :=
      (continuous_coe_real_ereal.continuousAt.tendsto).comp ha_lim
    calc ((1 / τ * hξ + If - err ε : ℝ) : EReal)
        = liminf (fun n : ℕ ↦ ((a n : ℝ) : EReal)) atTop := ha_ereal.liminf_eq.symm
      _ ≤ liminf (fun n : ℕ ↦
            (((1 / ((n : ℝ) * τ)) *
              Real.log (classicalMetricSumInf ϕ μ δ ((n : ℝ) * τ) γ f) : ℝ) : EReal)) atTop :=
          Filter.liminf_le_liminf ha_le
      _ ≤ RHS := le_biSup (fun γ' ↦ liminf (fun n : ℕ ↦
            (((1 / ((n : ℝ) * τ)) *
              Real.log (classicalMetricSumInf ϕ μ δ ((n : ℝ) * τ) γ' f) : ℝ) : EReal)) atTop)
          (show γ ∈ Ioi (0 : ℝ) from hγ_pos)
  have herr_cont : Continuous err := by
    have h1 : Continuous (fun ε : ℝ ↦ ε / τ + 2 * ε) :=
      (continuous_id.div_const τ).add (continuous_const.mul continuous_id)
    have h2 : Continuous (fun ε : ℝ ↦ (ε / 2) * Real.log ((N : ℝ) - 1)) :=
      (continuous_id.div_const 2).mul continuous_const
    have h3 : Continuous (fun ε : ℝ ↦ (ε / 2) * Real.log (ε / 2)) :=
      Real.continuous_mul_log.comp (continuous_id.div_const 2)
    have h4 : Continuous (fun ε : ℝ ↦ (1 - ε / 2) * Real.log (1 - ε / 2)) :=
      Real.continuous_mul_log.comp (continuous_const.sub (continuous_id.div_const 2))
    exact h1.add (continuous_const.mul ((h2.sub h3).sub h4))
  have herr_zero : err 0 = 0 := by
    simp [err]
  refine ereal_le_of_forall_pos_add fun c hc ↦ ?_
  have herr_ev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), err ε < c := by
    have ht : Tendsto err (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h0 : Tendsto err (𝓝 (0 : ℝ)) (𝓝 0) := by
        simpa [herr_zero] using (herr_cont.continuousAt (x := (0 : ℝ))).tendsto
      exact h0.mono_left nhdsWithin_le_nhds
    exact ht.eventually (gt_mem_nhds hc)
  have hsmall_ev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε < min ((1 - δ) / 2) (2 / 3) := by
    have hmin : 0 < min ((1 - δ) / 2) (2 / 3) := lt_min (by linarith [hδ.2]) (by norm_num)
    exact Ioo_mem_nhdsGT hmin
  obtain ⟨ε, hε_err, hε0, hεmin⟩ := (herr_ev.and hsmall_ev).exists
  have hle := hfixed_eps ε hε0 (hεmin.trans_le (min_le_left _ _))
    (hεmin.trans_le (min_le_right _ _))
  have hadd := add_le_add hle (le_refl (err ε : EReal))
  rw [← EReal.coe_add, sub_add_cancel] at hadd
  exact hadd.trans (add_le_add le_rfl (EReal.coe_le_coe_iff.2 hε_err.le))

/-- Continuous-time `lowerPressureLim` corollary of `classical_katok_lower_bound_partition` via
`classical_time_discretization`. -/
theorem classical_katok_lower_bound_partition_lim {M : Type*} [MetricSpace M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] (ϕ : Flow ℝ M) (μ : Measure M) [IsProbabilityMeasure μ]
    (hmp : IsFamilyMeasurePreserving (fun t : ℝ ↦ ϕ t) μ) {τ : ℝ} (hτ : 0 < τ)
    (hErg : Ergodic (ϕ τ) μ) (ξ : Finpartition (Set.univ : Set M))
    (hξm : ∀ C ∈ ξ.parts, MeasurableSet C) (hξbd : ∀ C ∈ ξ.parts, μ (frontier C) = 0)
    (hξcard : 3 ≤ ξ.parts.card) {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) (f : C(M, ℝ)) :
    ((1 / τ * dynamicalPartitionEntropy (ϕ τ) μ ξ + ∫ x, f x ∂μ : ℝ) : EReal) ≤
      lowerPressureLim (fun t γ ↦ classicalMetricSumInf ϕ μ δ t γ f) := by
  rw [lowerPressureLim_def]
  refine (classical_katok_lower_bound_partition ϕ μ hmp hτ hErg ξ hξm hξbd hξcard hδ f).trans ?_
  refine iSup₂_mono fun γ hγ ↦ ?_
  rw [(classical_time_discretization ϕ μ f hδ.1 hτ hγ).2]

end ClassicalKatokLower

/-! ### Classical-to-Rescaled Comparison and Repaired Lemma 4.6 -/

section RescaledComparisonAndLemma46

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- A `C¹` vector field on a compact Riemannian manifold has uniformly bounded norm. -/
theorem exists_norm_vectorField_bound [CompactSpace M] [IsManifold I 1 M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {X : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) :
    ∃ M_X : ℝ, 0 ≤ M_X ∧ ∀ x : M, ‖X x‖ ≤ M_X := by
  rcases isEmpty_or_nonempty M with hE | hNE
  · exact ⟨0, le_rfl, fun x ↦ hE.elim x⟩
  · obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      (continuous_norm_vectorField hX).continuousOn
    exact ⟨‖X x₀‖, norm_nonneg _, fun x ↦ hx₀ trivial⟩

/-- Every Type-1 rescaled Bowen ball `B_1^*(x, t, γ, X)` is contained in the classical Bowen ball
`B(x, t, γ * (M_X + 1))` whenever `∀ z, ‖X z‖ ≤ M_X` and `0 < γ`. -/
lemma rescaledBall1_subset_classicalBowenBall {X : (x : M) → TangentSpace I x}
    (ϕ : Flow ℝ M) {M_X : ℝ} (hMX : ∀ z : M, ‖X z‖ ≤ M_X)
    (x : M) (t : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    rescaledBall1 X ϕ x t γ ⊆ classicalBowenBall ϕ x t (γ * (M_X + 1)) := by
  intro y hy
  rw [mem_classicalBowenBall_iff]
  intro s hs
  have h1 : dist (ϕ s x) (ϕ s y) < γ * ‖X (ϕ s x)‖ := mem_rescaledBall1_iff.1 hy s hs
  have h2 : γ * ‖X (ϕ s x)‖ ≤ γ * (M_X + 1) :=
    mul_le_mul_of_nonneg_left ((hMX (ϕ s x)).trans (by linarith)) hγ.le
  exact h1.trans_le h2

variable [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [IsManifold I 1 M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Comparison between classical and Type-1 rescaled metric partition sum infima:
`N^μ(δ, t, γ (M_X + 1), f) ≤ N_1^μ(δ, t, γ, X, f)`. -/
theorem classicalMetricSumInf_le_rescaledMetricSumInf [MeasurableSpace M] [BorelSpace M]
    {X : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    {μ : Measure M} [IsProbabilityMeasure μ] (hμsing : μ (singSet X) = 0)
    {M_X : ℝ} (hMX : ∀ x : M, ‖X x‖ ≤ M_X)
    {δ t γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) (f : C(M, ℝ)) :
    classicalMetricSumInf (vectorFieldFlow I X hX) μ δ t (γ * (M_X + 1)) f ≤
      rescaledMetricSumInf X (vectorFieldFlow I X hX)
        (rescaledBall1 X (vectorFieldFlow I X hX)) μ δ t γ f := by
  set ϕ : Flow ℝ M := vectorFieldFlow I X hX
  rw [classicalMetricSumInf_def, rescaledMetricSumInf_def]
  refine csInf_le_csInf ⟨0, ?_⟩
    ((rescaledCoverFamily_ball1_nonempty hX hμsing hδ t hγ).image _)
    (Set.image_mono fun F hF ↦ ?_)
  · rintro _ ⟨F, _, rfl⟩
    exact Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
  · rw [mem_rescaledCoverFamily_iff] at hF
    rw [mem_metricCoverFamily_iff]
    exact hF.2.trans_le (measure_mono (iUnion₂_mono fun x _ ↦
      rescaledBall1_subset_classicalBowenBall ϕ hMX x t hγ))

/-- **Repaired Lemma 4.6** (Section 4): for a `C¹` vector field `X` on a compact boundaryless
Riemannian manifold `M`, an invariant Borel probability measure `μ` with `μ (singSet X) = 0` such
that `ϕ_τ` is ergodic (`τ > 0`), a finite measurable zero-boundary partition `ξ` with
`3 ≤ ξ.parts.card`, `δ ∈ (0, 1)`, and `f : C(M, ℝ)`:
`(1 / τ) h_μ(ϕ_τ, ξ) + ∫ f dμ ≤ ⨆ γ > 0, liminf_{n → ∞} (1 / (n τ)) log N_1^μ(δ, nτ, γ, X, f)`. -/
theorem lemma_4_6_rescaled_lower_bound [MeasurableSpace M] [BorelSpace M]
    {X : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    {μ : Measure M} [IsProbabilityMeasure μ]
    (hmp : IsFamilyMeasurePreserving (fun t : ℝ ↦ vectorFieldFlow I X hX t) μ)
    {τ : ℝ} (hτ : 0 < τ) (hErg : Ergodic (vectorFieldFlow I X hX τ) μ)
    (hμsing : μ (singSet X) = 0) (ξ : Finpartition (Set.univ : Set M))
    (hξm : ∀ C ∈ ξ.parts, MeasurableSet C) (hξbd : ∀ C ∈ ξ.parts, μ (frontier C) = 0)
    (hξcard : 3 ≤ ξ.parts.card) {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) (f : C(M, ℝ)) :
    ((1 / τ * dynamicalPartitionEntropy (vectorFieldFlow I X hX τ) μ ξ + ∫ x, f x ∂μ : ℝ) :
        EReal) ≤
      ⨆ (γ : ℝ) (_ : γ ∈ Ioi (0 : ℝ)),
        liminf (fun n : ℕ ↦
          (((1 / ((n : ℝ) * τ)) *
            Real.log (rescaledMetricSumInf X (vectorFieldFlow I X hX)
              (rescaledBall1 X (vectorFieldFlow I X hX)) μ δ ((n : ℝ) * τ) γ f) : ℝ) : EReal))
          atTop := by
  set ϕ : Flow ℝ M := vectorFieldFlow I X hX
  obtain ⟨M_X, hMX_nn, hMX⟩ := exists_norm_vectorField_bound hX
  have hM1_pos : 0 < M_X + 1 := by linarith
  refine (classical_katok_lower_bound_partition ϕ μ hmp hτ hErg ξ hξm hξbd hξcard hδ f).trans ?_
  refine iSup₂_le fun γ' hγ' ↦ ?_
  have hγ'_pos : 0 < γ' := hγ'
  set γ : ℝ := γ' / (M_X + 1)
  have hγ_pos : 0 < γ := div_pos hγ'_pos hM1_pos
  have hγ_eq : γ * (M_X + 1) = γ' := div_mul_cancel₀ γ' hM1_pos.ne'
  refine le_trans ?_ (le_biSup (fun r ↦ liminf (fun n : ℕ ↦
      (((1 / ((n : ℝ) * τ)) *
        Real.log (rescaledMetricSumInf X ϕ (rescaledBall1 X ϕ) μ δ ((n : ℝ) * τ) r f) : ℝ) :
        EReal)) atTop) (show γ ∈ Ioi (0 : ℝ) from hγ_pos))
  refine Filter.liminf_le_liminf ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hnt_pos : 0 < (n : ℝ) * τ := mul_pos (by exact_mod_cast (Nat.pos_of_ne_zero (by omega))) hτ
  have hcl_pos : 0 < classicalMetricSumInf ϕ μ δ ((n : ℝ) * τ) γ' f :=
    (Real.exp_pos _).trans_le
      (exp_neg_norm_le_classicalMetricSumInf ϕ μ hδ.1 hnt_pos.le hγ'_pos f)
  have hcmp : classicalMetricSumInf ϕ μ δ ((n : ℝ) * τ) γ' f ≤
      rescaledMetricSumInf X ϕ (rescaledBall1 X ϕ) μ δ ((n : ℝ) * τ) γ f := by
    rw [← hγ_eq]
    exact classicalMetricSumInf_le_rescaledMetricSumInf hX hμsing hMX hδ.1 hγ_pos f
  exact_mod_cast mul_le_mul_of_nonneg_left (Real.log_le_log hcl_pos hcmp)
    (one_div_pos.2 hnt_pos).le

/-- Continuous-time `lowerPressureLim` corollary of `lemma_4_6_rescaled_lower_bound` via
`lemma_4_3_time_discretization`. -/
theorem lemma_4_6_rescaled_lower_bound_lim [MeasurableSpace M] [BorelSpace M]
    {X : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    {μ : Measure M} [IsProbabilityMeasure μ]
    (hmp : IsFamilyMeasurePreserving (fun t : ℝ ↦ vectorFieldFlow I X hX t) μ)
    {τ : ℝ} (hτ : 0 < τ) (hErg : Ergodic (vectorFieldFlow I X hX τ) μ)
    (hμsing : μ (singSet X) = 0) (ξ : Finpartition (Set.univ : Set M))
    (hξm : ∀ C ∈ ξ.parts, MeasurableSet C) (hξbd : ∀ C ∈ ξ.parts, μ (frontier C) = 0)
    (hξcard : 3 ≤ ξ.parts.card) {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) (f : C(M, ℝ)) :
    ((1 / τ * dynamicalPartitionEntropy (vectorFieldFlow I X hX τ) μ ξ + ∫ x, f x ∂μ : ℝ) :
        EReal) ≤
      lowerPressureLim (fun t γ ↦
        rescaledMetricSumInf X (vectorFieldFlow I X hX)
          (rescaledBall1 X (vectorFieldFlow I X hX)) μ δ t γ f) := by
  rw [lowerPressureLim_def]
  refine (lemma_4_6_rescaled_lower_bound hX hmp hτ hErg hμsing ξ hξm hξbd hξcard hδ f).trans ?_
  refine iSup₂_mono fun γ hγ ↦ ?_
  rw [(lemma_4_3_time_discretization hX hμsing f hδ.1 hτ hγ).2]

end RescaledComparisonAndLemma46

end Papers.arxiv_2510_27216
