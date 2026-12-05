/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chiara Amorino, Arnaud Gloter,
   "Factorization by extremal privacy mechanisms: new insights into efficiency",
   arXiv:2507.21769 (v2), https://arxiv.org/abs/2507.21769v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_21769.Defs
public import PaperLib.Analysis.Convex.ChoquetRepresentation
public import PaperLib.MeasureTheory.Integral.GelfandIntegral
public import Mathlib.Analysis.Normed.Module.WeakDual

import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import TauCeti.Analysis.Normed.Module.WeakDual.Metric
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

/-!
# Weak-* Topology, Metrizability, Extremal Points, and Choquet Representation

Functional-analytic infrastructure for continuous-domain `α`-LDP mechanisms from Section 6.1–6.2
of Amorino and Gloter, *Factorization by extremal privacy mechanisms: new insights into efficiency*
(`arXiv:2507.21769v2`).

## Main declarations

- `Papers.arxiv_2507_21769.secondCountableTopology_lp_domainMeasure`,
  `Papers.arxiv_2507_21769.separableSpace_lp_domainMeasure`,
  `Papers.arxiv_2507_21769.instSeparableSpaceLpDomainMeasure`: separability of `L¹(𝒳)`.
- `Papers.arxiv_2507_21769.tendsto_weakStar_iff`,
  `Papers.arxiv_2507_21769.bddAbove_norm_of_tendsto_weakStar`,
  `Papers.arxiv_2507_21769.isCompact_closedBallSet`,
  `Papers.arxiv_2507_21769.exists_subseq_tendsto_closedBallSet`: weak-* convergence,
  Banach–Steinhaus boundedness, Banach–Alaoglu compactness, and sequential compactness.
- `Papers.arxiv_2507_21769.closedBallSeriesDist`,
  `Papers.arxiv_2507_21769.closedBallMetricSpace`,
  `Papers.arxiv_2507_21769.closedBallSeriesMetricSpace`,
  `Papers.arxiv_2507_21769.metrizableSpace_closedBallSet`,
  `Papers.arxiv_2507_21769.metrizableSpace_hyperrectSet`: metrizability of `B̂` and `C` via a
  dense sequence in the closed unit ball of `L¹(𝒳)`.
- `Papers.arxiv_2507_21769.convex_hyperrectSet`,
  `Papers.arxiv_2507_21769.isClosed_hyperrectSet`,
  `Papers.arxiv_2507_21769.isCompact_hyperrectSet`,
  `Papers.arxiv_2507_21769.polishSpace_closedBallSet`,
  `Papers.arxiv_2507_21769.polishSpace_hyperrectSet`,
  `Papers.arxiv_2507_21769.separableSpace_hyperrectSet`: convexity, weak-* closedness,
  compactness, and Polishness of `C`.
- `Papers.arxiv_2507_21769.unitDomainIoo`, `Papers.arxiv_2507_21769.oscMechanism`,
  `Papers.arxiv_2507_21769.midMechanism`,
  `Papers.arxiv_2507_21769.not_isClosed_extremalSet`: explicit counterexample showing `ℰ` is
  not weak-* closed on `(0, 1)` for `α > 0`.
- `Papers.arxiv_2507_21769.extremePoints_hyperrectSet`,
  `Papers.arxiv_2507_21769.isGδ_subtype_extremalSet`,
  `Papers.arxiv_2507_21769.measurableSet_extremalSet`,
  `Papers.arxiv_2507_21769.exists_choquet_measure_subtype_hyperrectSet`,
  `Papers.arxiv_2507_21769.exists_choquet_measure_hyperrectSet`: characterization of extreme
  points `ext(C) = ℰ`, `Gδ`/Borel measurability, and Choquet integral representation on `C`.

## Source correspondence

Corresponds to `FactorizationFisher.tex`, Section 6
(`L1921–2074`) and Subsection 7.2 (`L2442–2463`) / Appendix C.1 (`L3639–3671`):
- Definition `\ref{def: weakstar top}` (`L1942–1949`): `tendsto_weakStar_iff`,
  `tendsto_toWeakDual_of_tendsto_strongDual`, `bddAbove_norm_of_tendsto_weakStar`.
- Theorem `\ref{th: BanAla}` (`L1961–1963`): `isCompact_weakDual_closedBall`,
  `isCompact_closedBallSet`.
- Lemma `\ref{l: B metrizable}` (`L2016–2028`) & `\eqref{eq: d ball}` (`L1968–1973`):
  `closedBallSeriesDist`, `closedBallSeriesMetricSpace`, `metrizableSpace_closedBallSet`,
  `metrizableSpace_hyperrectSet`, `exists_subseq_tendsto_closedBallSet`.
- Lemma `\ref{l: B closed}` (`L2032–2034`, `L3643–3671`): `convex_hyperrectSet`,
  `isClosed_hyperrectSet`, `isCompact_hyperrectSet`, `polishSpace_hyperrectSet`,
  `separableSpace_hyperrectSet`.
- Remark `\ref{rem : E not closed}` (`L2036–2043`): `not_isClosed_extremalSet`.
- Lemma `\ref{lem : extremal points}` (`L2056–2069`): `extremePoints_hyperrectSet`.
- Theorem `\ref{th: Choquet}` (`L1991–2001`): `isGδ_subtype_extremalSet`,
  `measurableSet_extremalSet`, `exists_choquet_measure_hyperrectSet`.

## Implementation notes

In the proof of Lemma `\ref{l: B metrizable}` (`FactorizationFisher.tex:2020`), the paper writes
`(x_n)` for a countable dense sequence in `L¹(𝒳)` rather than in its closed unit ball as in
`\eqref{eq: d ball}` (`L1971`); `closedBallSeriesDist` takes a sequence in the closed unit ball so
that the weighted series converges uniformly on `closedBallSet 𝒳 α`.
-/

public section

open Filter MeasureTheory Metric Set Topology TopologicalSpace
open scoped ENNReal NNReal Topology Papers.arxiv_2507_21769

namespace Papers.arxiv_2507_21769

/-! ### Separability of `L¹(𝒳)` -/

section Separability

/-- `Lp ℝ 1 (domainMeasure 𝒳)` is second-countable for every `𝒳 ⊆ ℝ^d`. -/
theorem secondCountableTopology_lp_domainMeasure {d : ℕ}
    (𝒳 : Set (EuclideanSpace ℝ (Fin d))) :
    SecondCountableTopology (Lp ℝ 1 (domainMeasure 𝒳)) := by
  have h1 : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  infer_instance

/-- `Lp ℝ 1 (domainMeasure 𝒳)` is separable for every `𝒳 ⊆ ℝ^d`. -/
theorem separableSpace_lp_domainMeasure {d : ℕ}
    (𝒳 : Set (EuclideanSpace ℝ (Fin d))) :
    SeparableSpace (Lp ℝ 1 (domainMeasure 𝒳)) := by
  have : SecondCountableTopology (Lp ℝ 1 (domainMeasure 𝒳)) :=
    secondCountableTopology_lp_domainMeasure 𝒳
  infer_instance

/-- Scoped `SeparableSpace` instance for `Lp ℝ 1 (domainMeasure 𝒳)`. -/
scoped instance instSeparableSpaceLpDomainMeasure {d : ℕ}
    (𝒳 : Set (EuclideanSpace ℝ (Fin d))) :
    SeparableSpace (Lp ℝ 1 (domainMeasure 𝒳)) :=
  separableSpace_lp_domainMeasure 𝒳

end Separability

/-! ### Weak-* Topology and Banach–Alaoglu (`def: weakstar top`, `th: BanAla`) -/

section WeakStarAndBanachAlaoglu

/-- Weak-* convergence in `WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))` is pointwise convergence against
every test function `φ ∈ L¹(𝒳)`. -/
theorem tendsto_weakStar_iff {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {ι : Type*}
    {l : Filter ι} {r : ι → WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))}
    {r₀ : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))} :
    Tendsto r l (𝓝 r₀) ↔
      ∀ φ : Lp ℝ 1 (domainMeasure 𝒳), Tendsto (fun i ↦ r i φ) l (𝓝 (r₀ φ)) := by
  have hemb : Topology.IsEmbedding
      (DFunLike.coe : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)) →
        Lp ℝ 1 (domainMeasure 𝒳) → ℝ) :=
    DFunLike.coe_injective.isEmbedding_induced
  exact hemb.tendsto_nhds_iff.trans tendsto_pi_nhds

/-- Strong (norm) convergence in `StrongDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))` implies weak-*
convergence. -/
theorem tendsto_toWeakDual_of_tendsto_strongDual {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {ι : Type*} {l : Filter ι}
    {r : ι → StrongDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))}
    {r₀ : StrongDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))}
    (hr : Tendsto r l (𝓝 r₀)) :
    Tendsto (fun i ↦ StrongDual.toWeakDual (r i)) l (𝓝 (StrongDual.toWeakDual r₀)) :=
  (NormedSpace.Dual.toWeakDual_continuous.tendsto r₀).comp hr

/-- Any weak-* convergent sequence in `WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))` is norm-bounded
by the Banach–Steinhaus theorem. -/
theorem bddAbove_norm_of_tendsto_weakStar {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    {r : ℕ → WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))}
    {r₀ : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))}
    (hr : Tendsto r atTop (𝓝 r₀)) :
    BddAbove (Set.range fun n ↦ ‖WeakDual.toStrongDual (r n)‖) := by
  have hpt : ∀ φ : Lp ℝ 1 (domainMeasure 𝒳),
      ∃ C : ℝ, ∀ n : ℕ, ‖WeakDual.toStrongDual (r n) φ‖ ≤ C := fun φ ↦ by
    obtain ⟨C, hC⟩ := (tendsto_weakStar_iff.mp hr φ).norm.bddAbove_range
    exact ⟨C, fun n ↦ hC ⟨n, rfl⟩⟩
  obtain ⟨C, hC⟩ := banach_steinhaus (g := fun n ↦ WeakDual.toStrongDual (r n)) hpt
  exact ⟨C, fun _ ⟨n, hn⟩ ↦ hn ▸ hC n⟩

/-- **Banach–Alaoglu Theorem**: any closed dual ball in
`WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))` is weak-* compact. -/
theorem isCompact_weakDual_closedBall {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d)))
    (f : StrongDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) (R : ℝ) :
    IsCompact (WeakDual.toStrongDual ⁻¹' Metric.closedBall f R :
      Set (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))) :=
  WeakDual.isCompact_closedBall f R

/-- The closed ball `closedBallSet 𝒳 α = B_{‖·‖_∞}(0, exp α)` is weak-* compact. -/
theorem isCompact_closedBallSet {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ) :
    IsCompact (closedBallSet 𝒳 α) := by
  rw [closedBallSet_def]
  exact WeakDual.isCompact_closedBall 0 (Real.exp α)

end WeakStarAndBanachAlaoglu

/-! ### Metrizability of `closedBallSet` and `hyperrectSet` (`l: B metrizable`) -/

section Metrizability

/-- Explicit weighted series distance `d_*(f, g) = ∑' n, 2^{-(n+1)} |⟨f - g, u_n⟩|` on
`closedBallSet 𝒳 α` for a sequence `u` in the closed unit ball of `L¹(𝒳)`. -/
@[expose] noncomputable def closedBallSeriesDist {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    (u : ℕ → Metric.closedBall (0 : Lp ℝ 1 (domainMeasure 𝒳)) 1)
    (r₁ r₂ : closedBallSet 𝒳 α) : ℝ :=
  ∑' n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1) * |(r₁ : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) (u n) -
    (r₂ : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) (u n)|

private lemma summable_two_inv_succ_mul (C : ℝ) :
    Summable fun n : ℕ ↦ C * ((2 : ℝ)⁻¹ ^ (n + 1)) := by
  have h : (fun n : ℕ ↦ C * ((2 : ℝ)⁻¹ ^ (n + 1))) =
      fun n : ℕ ↦ (C * 2⁻¹) * ((1 / 2 : ℝ) ^ n) := by
    ext n; rw [pow_succ, one_div]; ring
  rw [h]
  exact summable_geometric_two.mul_left _

private lemma closedBall_eval_abs_le {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    (r : closedBallSet 𝒳 α) (φ : Metric.closedBall (0 : Lp ℝ 1 (domainMeasure 𝒳)) 1) :
    |(r : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) φ| ≤ Real.exp α := by
  have hφ : ‖(φ : Lp ℝ 1 (domainMeasure 𝒳))‖ ≤ 1 := mem_closedBall_zero_iff.mp φ.2
  have hr : ‖WeakDual.toStrongDual (r : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))‖ ≤
      Real.exp α := by
    have hmem : WeakDual.toStrongDual r.1 ∈
        Metric.closedBall (0 : StrongDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) (Real.exp α) := by
      simpa [closedBallSet_def] using r.2
    simpa [mem_closedBall, dist_zero_right] using hmem
  rw [← Real.norm_eq_abs]
  calc ‖WeakDual.toStrongDual r.1 φ.1‖
      ≤ ‖WeakDual.toStrongDual r.1‖ * ‖φ.1‖ := (WeakDual.toStrongDual r.1).le_opNorm _
    _ ≤ Real.exp α * 1 := mul_le_mul hr hφ (norm_nonneg _) (Real.exp_pos α).le
    _ = Real.exp α := mul_one _

private lemma summable_closedBallSeriesDist {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    (u : ℕ → Metric.closedBall (0 : Lp ℝ 1 (domainMeasure 𝒳)) 1)
    (r₁ r₂ : closedBallSet 𝒳 α) :
    Summable fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1) *
      |(r₁ : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) (u n) -
        (r₂ : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) (u n)| := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    (summable_two_inv_succ_mul (2 * Real.exp α))
  have hdiff : |(r₁ : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) (u n) -
      (r₂ : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) (u n)| ≤ 2 * Real.exp α :=
    (abs_sub _ _).trans (by linarith [closedBall_eval_abs_le r₁ (u n),
      closedBall_eval_abs_le r₂ (u n)])
  rw [mul_comm (2 * Real.exp α)]
  exact mul_le_mul_of_nonneg_left hdiff (by positivity)

private lemma closedBallSeriesDist_self {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    (u : ℕ → Metric.closedBall (0 : Lp ℝ 1 (domainMeasure 𝒳)) 1)
    (r : closedBallSet 𝒳 α) : closedBallSeriesDist u r r = 0 := by
  simp [closedBallSeriesDist]

private lemma closedBallSeriesDist_comm {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    (u : ℕ → Metric.closedBall (0 : Lp ℝ 1 (domainMeasure 𝒳)) 1)
    (r₁ r₂ : closedBallSet 𝒳 α) :
    closedBallSeriesDist u r₁ r₂ = closedBallSeriesDist u r₂ r₁ :=
  tsum_congr fun n ↦ by rw [abs_sub_comm]

private lemma closedBallSeriesDist_triangle {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    {α : ℝ} (u : ℕ → Metric.closedBall (0 : Lp ℝ 1 (domainMeasure 𝒳)) 1)
    (r₁ r₂ r₃ : closedBallSet 𝒳 α) :
    closedBallSeriesDist u r₁ r₃ ≤
      closedBallSeriesDist u r₁ r₂ + closedBallSeriesDist u r₂ r₃ := by
  have h12 := summable_closedBallSeriesDist u r₁ r₂
  have h23 := summable_closedBallSeriesDist u r₂ r₃
  have h13 := summable_closedBallSeriesDist u r₁ r₃
  calc closedBallSeriesDist u r₁ r₃
      ≤ ∑' n : ℕ, ((2 : ℝ)⁻¹ ^ (n + 1) * |(r₁.1 (u n) - r₂.1 (u n))| +
          (2 : ℝ)⁻¹ ^ (n + 1) * |(r₂.1 (u n) - r₃.1 (u n))|) := by
        refine h13.tsum_le_tsum (fun n ↦ ?_) (h12.add h23)
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (by positivity)
    _ = closedBallSeriesDist u r₁ r₂ + closedBallSeriesDist u r₂ r₃ := h12.tsum_add h23

private lemma closedBallSeriesDist_eq_zero {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    {α : ℝ} (u : ℕ → Metric.closedBall (0 : Lp ℝ 1 (domainMeasure 𝒳)) 1) (hu : DenseRange u)
    {r₁ r₂ : closedBallSet 𝒳 α} (h0 : closedBallSeriesDist u r₁ r₂ = 0) : r₁ = r₂ := by
  have hsum := summable_closedBallSeriesDist u r₁ r₂
  have hpt : ∀ n : ℕ, r₁.1 (u n) = r₂.1 (u n) := fun n ↦ by
    by_contra hne
    have hpos : 0 < (2 : ℝ)⁻¹ ^ (n + 1) * |(r₁.1 (u n) - r₂.1 (u n))| :=
      mul_pos (by positivity) (abs_pos.mpr (sub_ne_zero.mpr hne))
    exact (hsum.tsum_pos (fun _ ↦ by positivity) n hpos).ne' h0
  exact Subtype.ext (WeakDual.ext_of_denseRange_unitBall hu hpt)

private lemma continuous_closedBallSeriesDist_left {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    (u : ℕ → Metric.closedBall (0 : Lp ℝ 1 (domainMeasure 𝒳)) 1)
    (r₀ : closedBallSet 𝒳 α) :
    Continuous (fun r ↦ closedBallSeriesDist u r₀ r) := by
  refine continuous_tsum (fun n ↦ ?_) (summable_two_inv_succ_mul (2 * Real.exp α)) fun n r ↦ ?_
  · exact continuous_const.mul (continuous_abs.comp (continuous_const.sub
      ((WeakDual.eval_continuous (u n : Lp ℝ 1 (domainMeasure 𝒳))).comp
        continuous_subtype_val)))
  · rw [Real.norm_of_nonneg (by positivity), mul_comm (2 * Real.exp α)]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
      (by linarith [closedBall_eval_abs_le r₀ (u n), closedBall_eval_abs_le r (u n)]))
      (by positivity)

private lemma continuous_id_of_dist_continuous {X : Type*} (t0 : TopologicalSpace X)
    (M : MetricSpace X)
    (hcont : ∀ x : X, @Continuous X ℝ t0 _ fun y ↦ @dist X M.toDist x y) :
    @Continuous X X t0 M.toUniformSpace.toTopologicalSpace id := by
  rw [@continuous_def X X t0 M.toUniformSpace.toTopologicalSpace]
  intro U hU
  rw [@Metric.isOpen_iff X M.toPseudoMetricSpace] at hU
  refine (@isOpen_iff_forall_mem_open X t0 U).mpr fun x hx ↦ ?_
  obtain ⟨ε, hε, hsub⟩ := hU x hx
  refine ⟨{ y : X | @dist X M.toDist x y < ε }, ?_, ?_, ?_⟩
  · intro y hy
    exact hsub (by simpa [Metric.mem_ball, M.dist_comm] using hy)
  · exact @Continuous.isOpen_preimage X ℝ t0 _ (fun y : X ↦ @dist X M.toDist x y)
      (hcont x) (Set.Iio ε) isOpen_Iio
  · simp only [mem_ofPred_eq]
    simpa [M.dist_self] using hε

private lemma topology_eq_of_compact_metric_dist {X : Type*} (t0 : TopologicalSpace X)
    (ht0 : @CompactSpace X t0) (M : MetricSpace X)
    (hcont : ∀ x : X, @Continuous X ℝ t0 _ fun y ↦ @dist X M.toDist x y) :
    t0 = M.toUniformSpace.toTopologicalSpace := by
  have ht2 : @T2Space X M.toUniformSpace.toTopologicalSpace := by
    let : MetricSpace X := M
    infer_instance
  have hid := continuous_id_of_dist_continuous t0 M hcont
  let heq := @Continuous.homeoOfEquivCompactToT2 X X t0 M.toUniformSpace.toTopologicalSpace
    ht0 ht2 (Equiv.refl X) hid
  refine TopologicalSpace.ext (funext fun s ↦ propext ?_)
  exact @Homeomorph.isOpen_preimage X X t0 M.toUniformSpace.toTopologicalSpace heq s

private lemma metric_isOpen_iff_dist {X : Type*} (M : MetricSpace X) (s : Set X) :
    @IsOpen X M.toUniformSpace.toTopologicalSpace s ↔
      ∀ x ∈ s, ∃ ε > 0, ∀ y, @dist X M.toDist x y < ε → y ∈ s := by
  let : MetricSpace X := M
  refine Metric.isOpen_iff.trans ?_
  simp only [Set.subset_def, Metric.mem_ball, dist_comm]

private lemma closedBallSeriesDist_isOpen_iff {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    (u : ℕ → Metric.closedBall (0 : Lp ℝ 1 (domainMeasure 𝒳)) 1) (hu : DenseRange u)
    (s : Set (closedBallSet 𝒳 α)) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, closedBallSeriesDist u x y < ε → y ∈ s := by
  let M : MetricSpace (closedBallSet 𝒳 α) :=
    { dist := closedBallSeriesDist u
      dist_self := closedBallSeriesDist_self u
      dist_comm := closedBallSeriesDist_comm u
      dist_triangle := closedBallSeriesDist_triangle u
      eq_of_dist_eq_zero := closedBallSeriesDist_eq_zero u hu }
  have hcomp : CompactSpace (closedBallSet 𝒳 α) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBallSet 𝒳 α)
  have htop : (inferInstance : TopologicalSpace (closedBallSet 𝒳 α)) =
      M.toUniformSpace.toTopologicalSpace :=
    topology_eq_of_compact_metric_dist inferInstance hcomp M
      (continuous_closedBallSeriesDist_left u)
  exact (congrArg (fun T ↦ @IsOpen _ T s) htop).to_iff.trans (metric_isOpen_iff_dist M s)

/-- Compatible metric on `closedBallSet 𝒳 α` built from `TauCeti`'s
`StrongDual.weakStarClosedBallMetricSpace`. -/
@[instance_reducible]
noncomputable def closedBallMetricSpace {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d)))
    (α : ℝ) : MetricSpace (closedBallSet 𝒳 α) := by
  have : SeparableSpace (Lp ℝ 1 (domainMeasure 𝒳)) := separableSpace_lp_domainMeasure 𝒳
  exact StrongDual.weakStarClosedBallMetricSpace 0 (Real.exp α)

/-- `closedBallSet 𝒳 α` is weak-* metrizable. -/
theorem metrizableSpace_closedBallSet {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d)))
    (α : ℝ) : MetrizableSpace (closedBallSet 𝒳 α) := by
  have : SeparableSpace (Lp ℝ 1 (domainMeasure 𝒳)) := separableSpace_lp_domainMeasure 𝒳
  let : Nonempty (Metric.closedBall (0 : Lp ℝ 1 (domainMeasure 𝒳)) 1) := ⟨⟨0, by simp⟩⟩
  have hemb := WeakDual.isEmbedding_eval_denseSeq (isCompact_closedBallSet 𝒳 α)
    (denseRange_denseSeq (Metric.closedBall (0 : Lp ℝ 1 (domainMeasure 𝒳)) 1))
  exact hemb.metrizableSpace

/-- Explicit `MetricSpace (closedBallSet 𝒳 α)` with distance equal to the weighted series
`closedBallSeriesDist u`, inducing the exact weak-* subspace topology. -/
@[instance_reducible]
noncomputable def closedBallSeriesMetricSpace {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d)))
    (α : ℝ) (u : ℕ → Metric.closedBall (0 : Lp ℝ 1 (domainMeasure 𝒳)) 1) (hu : DenseRange u) :
    MetricSpace (closedBallSet 𝒳 α) :=
  MetricSpace.ofDistTopology (closedBallSeriesDist u)
    (closedBallSeriesDist_self u) (closedBallSeriesDist_comm u)
    (closedBallSeriesDist_triangle u) (closedBallSeriesDist_isOpen_iff u hu)
    (fun _ _ h ↦ closedBallSeriesDist_eq_zero u hu h)

/-- The distance function of `closedBallSeriesMetricSpace` agrees with `closedBallSeriesDist u`. -/
theorem closedBallSeriesMetricSpace_dist {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d)))
    (α : ℝ) (u : ℕ → Metric.closedBall (0 : Lp ℝ 1 (domainMeasure 𝒳)) 1) (hu : DenseRange u)
    (r₁ r₂ : closedBallSet 𝒳 α) :
    @dist (closedBallSet 𝒳 α) (closedBallSeriesMetricSpace 𝒳 α u hu).toDist r₁ r₂ =
      closedBallSeriesDist u r₁ r₂ := by
  rfl

/-- On `closedBallSet 𝒳 α`, weak-* convergence along any filter is equivalent to pointwise
convergence on a dense sequence in the closed unit ball of `L¹(𝒳)`. -/
theorem tendsto_closedBallSet_iff_forall_eval_denseSeq {d : ℕ}
    (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    {u : ℕ → Metric.closedBall (0 : Lp ℝ 1 (domainMeasure 𝒳)) 1} (hu : DenseRange u)
    {ι : Type*} {l : Filter ι} {r : ι → closedBallSet 𝒳 α} {r₀ : closedBallSet 𝒳 α} :
    Tendsto r l (𝓝 r₀) ↔
      ∀ n : ℕ, Tendsto (fun i ↦ (r i : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) (u n))
        l (𝓝 ((r₀ : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) (u n))) :=
  WeakDual.tendsto_iff_forall_eval_denseSeq (isCompact_closedBallSet 𝒳 α) hu

/-- Sequential compactness of `closedBallSet 𝒳 α`: every sequence in `closedBallSet 𝒳 α` admits
a weak-* convergent subsequence. -/
theorem exists_subseq_tendsto_closedBallSet {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d)))
    (α : ℝ) (r : ℕ → closedBallSet 𝒳 α) :
    ∃ r₀ ∈ closedBallSet 𝒳 α, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k ↦ (r (φ k) : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))) atTop (𝓝 r₀) := by
  have hmet : MetrizableSpace (closedBallSet 𝒳 α) := metrizableSpace_closedBallSet 𝒳 α
  have hcomp : CompactSpace (closedBallSet 𝒳 α) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBallSet 𝒳 α)
  obtain ⟨r₀, -, φ, hφ, hlim⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set (closedBallSet 𝒳 α))).isSeqCompact
      fun n ↦ Set.mem_univ (r n)
  exact ⟨r₀.1, r₀.2, φ, hφ, (continuous_subtype_val.continuousAt.tendsto).comp hlim⟩

end Metrizability

/-! ### Convexity, Closedness, Compactness, and Polishness of `C` (`l: B closed`) -/

section HyperrectProperties

/-- `hyperrectSet 𝒳 α` is convex in `WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))`. -/
theorem convex_hyperrectSet {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ) :
    Convex ℝ (hyperrectSet 𝒳 α) := by
  intro r₁ hr₁ r₂ hr₂ a b ha hb hab
  rw [mem_hyperrectSet_iff]
  have hlin : ofLpWeakDual 𝒳 (a • r₁ + b • r₂) =
      a • ofLpWeakDual 𝒳 r₁ + b • ofLpWeakDual 𝒳 r₂ := by
    rw [map_add, map_smul, map_smul]
  filter_upwards [hr₁, hr₂, Lp.coeFn_add (a • ofLpWeakDual 𝒳 r₁) (b • ofLpWeakDual 𝒳 r₂),
    Lp.coeFn_smul a (ofLpWeakDual 𝒳 r₁), Lp.coeFn_smul b (ofLpWeakDual 𝒳 r₂)]
    with x hx₁ hx₂ hadd hsmul₁ hsmul₂
  have hval : ofLpWeakDual 𝒳 (a • r₁ + b • r₂) x =
      a * ofLpWeakDual 𝒳 r₁ x + b * ofLpWeakDual 𝒳 r₂ x := by
    rw [hlin, hadd, Pi.add_apply, hsmul₁, hsmul₂, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul]
  rw [hval]
  exact ⟨by nlinarith, by nlinarith⟩

/-- `hyperrectSet 𝒳 α` embeds into `closedBallSet 𝒳 (max α 0)` for every `α : ℝ`. -/
theorem hyperrectSet_subset_closedBallSet_max {d : ℕ}
    (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ) :
    hyperrectSet 𝒳 α ⊆ closedBallSet 𝒳 (max α 0) := by
  intro r hr
  rw [mem_closedBallSet_iff]
  have hexp1 : 1 ≤ Real.exp (max α 0) := Real.one_le_exp (le_max_right α 0)
  have hexp2 : Real.exp α ≤ Real.exp (max α 0) := Real.exp_le_exp.mpr (le_max_left α 0)
  filter_upwards [hr] with x hx
  exact abs_le.mpr ⟨by linarith, hx.2.trans hexp2⟩

/-- `hyperrectSet 𝒳 α` is weak-* metrizable for every `α : ℝ`. -/
theorem metrizableSpace_hyperrectSet {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ) :
    MetrizableSpace (hyperrectSet 𝒳 α) := by
  have : MetrizableSpace (closedBallSet 𝒳 (max α 0)) :=
    metrizableSpace_closedBallSet 𝒳 (max α 0)
  let emb : hyperrectSet 𝒳 α → closedBallSet 𝒳 (max α 0) :=
    fun r ↦ ⟨r.1, hyperrectSet_subset_closedBallSet_max 𝒳 α r.2⟩
  have hemb : Topology.IsEmbedding emb :=
    IsEmbedding.subtypeVal.codRestrict _ _
  exact hemb.metrizableSpace

/-- Pairing `r` against the indicator `1_S` of a finite-measure set equals the set integral of
`ofLpWeakDual 𝒳 r` over `S`. -/
private lemma weakDual_indicatorConstLp_eq_setIntegral {d : ℕ}
    (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (r : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S)
    (hS_top : domainMeasure 𝒳 S ≠ ∞) :
    r (indicatorConstLp 1 hS hS_top (1 : ℝ)) =
      ∫ x in S, ofLpWeakDual 𝒳 r x ∂(domainMeasure 𝒳) := by
  rw [weakDual_apply_eq_integral]
  have hae : (fun x ↦ ofLpWeakDual 𝒳 r x *
      (indicatorConstLp 1 hS hS_top (1 : ℝ) : EuclideanSpace ℝ (Fin d) → ℝ) x) =ᵐ[domainMeasure 𝒳]
      S.indicator (fun x ↦ ofLpWeakDual 𝒳 r x) := by
    have hcoe : (indicatorConstLp (p := (1 : ℝ≥0∞)) (μ := domainMeasure 𝒳) hS hS_top (1 : ℝ) :
        EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[domainMeasure 𝒳] S.indicator (fun _ ↦ (1 : ℝ)) :=
      indicatorConstLp_coeFn
    filter_upwards [hcoe] with x hx
    rw [hx]
    by_cases hxS : x ∈ S <;> simp [Set.indicator, hxS]
  rw [integral_congr_ae hae, integral_indicator hS]

/-- `ofLpWeakDual 𝒳 r` is integrable on every finite-measure measurable set `S`. -/
private lemma integrableOn_ofLpWeakDual {d : ℕ}
    (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (r : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS_top : domainMeasure 𝒳 S < ∞) :
    IntegrableOn (ofLpWeakDual 𝒳 r) S (domainMeasure 𝒳) := by
  have hmem : MemLp (ofLpWeakDual 𝒳 r) ∞ (domainMeasure 𝒳) := Lp.memLp _
  have hfin : IsFiniteMeasure ((domainMeasure 𝒳).restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hS_top⟩
  exact ((hmem.restrict S).mono_exponent (by simp : (1 : ℝ≥0∞) ≤ ∞)).integrable (by simp)

/-- `hyperrectSet 𝒳 α` is closed in the weak-* topology on
`WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))`. -/
theorem isClosed_hyperrectSet {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ) :
    IsClosed (hyperrectSet 𝒳 α) := by
  let μ := domainMeasure 𝒳
  let ι := { S : Set (EuclideanSpace ℝ (Fin d)) // MeasurableSet S ∧ μ S < ∞ }
  have heq : hyperrectSet 𝒳 α =
      ⋂ S : ι, (fun r : WeakDual ℝ (Lp ℝ 1 μ) ↦
        r (indicatorConstLp 1 S.2.1 S.2.2.ne (1 : ℝ))) ⁻¹'
          Set.Icc (μ.real S.1) (Real.exp α * μ.real S.1) := by
    ext r
    simp only [mem_hyperrectSet_iff, mem_iInter, mem_preimage, mem_Icc]
    constructor
    · intro hr S
      rw [weakDual_indicatorConstLp_eq_setIntegral 𝒳 r S.2.1 S.2.2.ne]
      have hint_r : IntegrableOn (ofLpWeakDual 𝒳 r) S.1 μ :=
        integrableOn_ofLpWeakDual 𝒳 r S.2.2
      have hfin : IsFiniteMeasure (μ.restrict S.1) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact S.2.2⟩
      have h1 : μ.real S.1 ≤ ∫ x in S.1, ofLpWeakDual 𝒳 r x ∂μ := by
        calc μ.real S.1
            = ∫ _ in S.1, (1 : ℝ) ∂μ := by simp
          _ ≤ ∫ x in S.1, ofLpWeakDual 𝒳 r x ∂μ :=
              integral_mono_ae (integrable_const _) hint_r
                (ae_restrict_of_ae (hr.mono fun _ hx ↦ hx.1))
      have h2 : ∫ x in S.1, ofLpWeakDual 𝒳 r x ∂μ ≤ Real.exp α * μ.real S.1 := by
        calc ∫ x in S.1, ofLpWeakDual 𝒳 r x ∂μ
            ≤ ∫ _ in S.1, Real.exp α ∂μ :=
              integral_mono_ae hint_r (integrable_const _)
                (ae_restrict_of_ae (hr.mono fun _ hx ↦ hx.2))
          _ = Real.exp α * μ.real S.1 := by simp [mul_comm]
      exact ⟨h1, h2⟩
    · intro hS
      have hlow : ∀ᵐ x ∂μ, 1 ≤ ofLpWeakDual 𝒳 r x := by
        by_contra hnot
        let E : Set (EuclideanSpace ℝ (Fin d)) := { x | ofLpWeakDual 𝒳 r x < 1 }
        have hE_meas : MeasurableSet E :=
          (Lp.stronglyMeasurable (ofLpWeakDual 𝒳 r)).measurable measurableSet_Iio
        have hE_ne : μ E ≠ 0 := by
          intro hz
          apply hnot
          refine ae_iff.mpr ?_
          simpa only [not_le] using hz
        have hEx : ∃ n : ℕ, μ (E ∩ spanningSets μ n) ≠ 0 := by
          by_contra hall
          push Not at hall
          have hsub : E ⊆ ⋃ n : ℕ, E ∩ spanningSets μ n := by
            rw [← inter_iUnion, iUnion_spanningSets, inter_univ]
          exact hE_ne (measure_mono_null hsub (measure_iUnion_null hall))
        obtain ⟨n, hn⟩ := hEx
        let S : Set (EuclideanSpace ℝ (Fin d)) := E ∩ spanningSets μ n
        have hSm : MeasurableSet S := hE_meas.inter (measurableSet_spanningSets μ n)
        have hStop : μ S < ∞ :=
          (measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top μ n)
        have hSpos : 0 < μ S := pos_iff_ne_zero.mpr hn
        have hfin : IsFiniteMeasure (μ.restrict S) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact hStop⟩
        have hnn : 0 ≤ᵐ[μ.restrict S] fun x ↦ 1 - ofLpWeakDual 𝒳 r x := by
          refine ae_restrict_of_forall_mem hSm fun x hx ↦ ?_
          exact sub_nonneg.mpr hx.1.le
        have hint_diff : IntegrableOn (fun x ↦ 1 - ofLpWeakDual 𝒳 r x) S μ :=
          (integrable_const _).sub (integrableOn_ofLpWeakDual 𝒳 r hStop)
        have hsupp : Function.support (fun x ↦ 1 - ofLpWeakDual 𝒳 r x) ∩ S = S := by
          ext x
          simp only [mem_inter_iff, Function.mem_support, ne_eq, sub_eq_zero,
            and_iff_right_iff_imp]
          intro hx h1
          exact (hx.1.ne (id h1.symm)).elim
        have hpos_int : 0 < ∫ x in S, (1 - ofLpWeakDual 𝒳 r x) ∂μ := by
          rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hint_diff, hsupp]
          exact hSpos
        rw [integral_sub (integrable_const _) (integrableOn_ofLpWeakDual 𝒳 r hStop),
          setIntegral_const, smul_eq_mul, mul_one,
          ← weakDual_indicatorConstLp_eq_setIntegral 𝒳 r hSm hStop.ne] at hpos_int
        linarith [(hS ⟨S, hSm, hStop⟩).1]
      have hhigh : ∀ᵐ x ∂μ, ofLpWeakDual 𝒳 r x ≤ Real.exp α := by
        by_contra hnot
        let E : Set (EuclideanSpace ℝ (Fin d)) := { x | Real.exp α < ofLpWeakDual 𝒳 r x }
        have hE_meas : MeasurableSet E :=
          (Lp.stronglyMeasurable (ofLpWeakDual 𝒳 r)).measurable measurableSet_Ioi
        have hE_ne : μ E ≠ 0 := by
          intro hz
          apply hnot
          refine ae_iff.mpr ?_
          simpa only [not_le] using hz
        have hEx : ∃ n : ℕ, μ (E ∩ spanningSets μ n) ≠ 0 := by
          by_contra hall
          push Not at hall
          have hsub : E ⊆ ⋃ n : ℕ, E ∩ spanningSets μ n := by
            rw [← inter_iUnion, iUnion_spanningSets, inter_univ]
          exact hE_ne (measure_mono_null hsub (measure_iUnion_null hall))
        obtain ⟨n, hn⟩ := hEx
        let S : Set (EuclideanSpace ℝ (Fin d)) := E ∩ spanningSets μ n
        have hSm : MeasurableSet S := hE_meas.inter (measurableSet_spanningSets μ n)
        have hStop : μ S < ∞ :=
          (measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top μ n)
        have hSpos : 0 < μ S := pos_iff_ne_zero.mpr hn
        have hfin : IsFiniteMeasure (μ.restrict S) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact hStop⟩
        have hnn : 0 ≤ᵐ[μ.restrict S] fun x ↦ ofLpWeakDual 𝒳 r x - Real.exp α := by
          refine ae_restrict_of_forall_mem hSm fun x hx ↦ ?_
          exact sub_nonneg.mpr hx.1.le
        have hint_diff : IntegrableOn (fun x ↦ ofLpWeakDual 𝒳 r x - Real.exp α) S μ :=
          (integrableOn_ofLpWeakDual 𝒳 r hStop).sub (integrable_const _)
        have hsupp : Function.support (fun x ↦ ofLpWeakDual 𝒳 r x - Real.exp α) ∩ S = S := by
          ext x
          simp only [mem_inter_iff, Function.mem_support, ne_eq, sub_eq_zero,
            and_iff_right_iff_imp]
          intro hx heq
          exact (hx.1.ne heq.symm).elim
        have hpos_int : 0 < ∫ x in S, (ofLpWeakDual 𝒳 r x - Real.exp α) ∂μ := by
          rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hint_diff, hsupp]
          exact hSpos
        rw [integral_sub (integrableOn_ofLpWeakDual 𝒳 r hStop) (integrable_const _),
          setIntegral_const, smul_eq_mul, mul_comm (μ.real S),
          ← weakDual_indicatorConstLp_eq_setIntegral 𝒳 r hSm hStop.ne] at hpos_int
        linarith [(hS ⟨S, hSm, hStop⟩).2]
      exact hlow.and hhigh
  rw [heq]
  exact isClosed_iInter fun S ↦ isClosed_Icc.preimage
    (WeakDual.eval_continuous (indicatorConstLp 1 S.2.1 S.2.2.ne (1 : ℝ)))

/-- `hyperrectSet 𝒳 α` is weak-* compact. -/
theorem isCompact_hyperrectSet {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ) :
    IsCompact (hyperrectSet 𝒳 α) :=
  (isCompact_closedBallSet 𝒳 (max α 0)).of_isClosed_subset
    (isClosed_hyperrectSet 𝒳 α) (hyperrectSet_subset_closedBallSet_max 𝒳 α)

/-- `hyperrectSet 𝒳 α` is a `CompactSpace` in the weak-* subspace topology. -/
theorem compactSpace_hyperrectSet {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ) :
    CompactSpace (hyperrectSet 𝒳 α) :=
  isCompact_iff_compactSpace.mp (isCompact_hyperrectSet 𝒳 α)

/-- `closedBallSet 𝒳 α` is a `PolishSpace` in the weak-* subspace topology. -/
theorem polishSpace_closedBallSet {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ) :
    PolishSpace (closedBallSet 𝒳 α) := by
  have : SeparableSpace (Lp ℝ 1 (domainMeasure 𝒳)) := separableSpace_lp_domainMeasure 𝒳
  exact WeakDual.polishSpace_closedBall (E := Lp ℝ 1 (domainMeasure 𝒳)) (Real.exp α)

/-- `hyperrectSet 𝒳 α` is a `PolishSpace` in the weak-* subspace topology. -/
theorem polishSpace_hyperrectSet {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ) :
    PolishSpace (hyperrectSet 𝒳 α) := by
  have : PolishSpace (closedBallSet 𝒳 (max α 0)) := polishSpace_closedBallSet 𝒳 (max α 0)
  let emb : hyperrectSet 𝒳 α → closedBallSet 𝒳 (max α 0) :=
    fun r ↦ ⟨r.1, hyperrectSet_subset_closedBallSet_max 𝒳 α r.2⟩
  have hemb : Topology.IsClosedEmbedding emb := by
    refine ⟨IsEmbedding.subtypeVal.codRestrict _ _, ?_⟩
    have hrange : Set.range emb =
        (Subtype.val : closedBallSet 𝒳 (max α 0) →
          WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) ⁻¹' hyperrectSet 𝒳 α := by
      ext r
      simp only [mem_range, mem_preimage, emb]
      constructor
      · rintro ⟨⟨y, hy⟩, hyr⟩
        have hy_eq : y = r.1 := congrArg Subtype.val hyr
        rwa [← hy_eq]
      · intro hr
        exact ⟨⟨r.1, hr⟩, rfl⟩
    rw [hrange]
    exact (isClosed_hyperrectSet 𝒳 α).preimage continuous_subtype_val
  exact hemb.polishSpace

/-- `hyperrectSet 𝒳 α` is second-countable in the weak-* subspace topology. -/
theorem secondCountableTopology_hyperrectSet {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d)))
    (α : ℝ) : SecondCountableTopology (hyperrectSet 𝒳 α) := by
  have : PolishSpace (hyperrectSet 𝒳 α) := polishSpace_hyperrectSet 𝒳 α
  infer_instance

/-- `hyperrectSet 𝒳 α` is separable in the weak-* subspace topology. -/
theorem separableSpace_hyperrectSet {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ) :
    SeparableSpace (hyperrectSet 𝒳 α) := by
  have : PolishSpace (hyperrectSet 𝒳 α) := polishSpace_hyperrectSet 𝒳 α
  infer_instance

end HyperrectProperties

/-! ### Non-Closedness of the Extremal Set `ℰ` (`rem : E not closed`) -/

section ExtremalNotClosed

/-- The 1-dimensional open interval domain `𝒳 = { x ∈ ℝ¹ | x₀ ∈ (0, 1) }`. -/
@[expose] def unitDomainIoo : Set (EuclideanSpace ℝ (Fin 1)) :=
  { x | x 0 ∈ Set.Ioo (0 : ℝ) 1 }

/-- 1D oscillatory profile alternating between `1` and `exp α` on subintervals of length
`1 / (2n)`. -/
@[expose] noncomputable def oscFun1D (α : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  if ⌊2 * (n : ℝ) * t⌋ % 2 = 0 then 1 else Real.exp α

private lemma measurable_oscFun1D (α : ℝ) (n : ℕ) : Measurable (oscFun1D α n) := by
  unfold oscFun1D
  refine Measurable.ite ?_ measurable_const measurable_const
  exact (MeasurableSet.of_discrete (s := { k : ℤ | k % 2 = 0 })).preimage
    (Int.measurable_floor.comp ((measurable_const (a := 2 * (n : ℝ))).mul measurable_id))

private lemma memLp_oscFun1D (α : ℝ) (n : ℕ) :
    MemLp (fun x : EuclideanSpace ℝ (Fin 1) ↦ oscFun1D α n (x 0)) ∞
      (domainMeasure unitDomainIoo) := by
  refine memLp_top_of_bound
    (((measurable_oscFun1D α n).comp
      (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable).aestronglyMeasurable)
    (max 1 (Real.exp α)) (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  unfold oscFun1D
  split_ifs <;> simp [abs_of_nonneg, (Real.exp_pos α).le]

/-- Oscillatory sequence `(r_n)` in `WeakDual ℝ (Lp ℝ 1 (domainMeasure unitDomainIoo))`
taking values `1` and `exp α` on `2n` equal subintervals of `(0, 1)`. -/
noncomputable def oscMechanism (α : ℝ) (n : ℕ) :
    WeakDual ℝ (Lp ℝ 1 (domainMeasure unitDomainIoo)) :=
  toLpWeakDual unitDomainIoo (memLp_oscFun1D α n).toLp

private lemma memLp_midFun1D (α : ℝ) :
    MemLp (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (1 + Real.exp α) / 2) ∞
      (domainMeasure unitDomainIoo) :=
  memLp_top_of_bound aestronglyMeasurable_const |(1 + Real.exp α) / 2|
    (.of_forall fun _ ↦ by rw [Real.norm_eq_abs])

/-- Constant midpoint functional `v(x) = (1 + exp α) / 2` in
`WeakDual ℝ (Lp ℝ 1 (domainMeasure unitDomainIoo))`. -/
noncomputable def midMechanism (α : ℝ) :
    WeakDual ℝ (Lp ℝ 1 (domainMeasure unitDomainIoo)) :=
  toLpWeakDual unitDomainIoo (memLp_midFun1D α).toLp

private lemma oscFun1D_eq_one_on_even_half {α : ℝ} {n k : ℕ} (hn : 1 ≤ n)
    {t : ℝ} (ht1 : (k : ℝ) / n ≤ t) (ht2 : t < (k : ℝ) / n + 1 / (2 * (n : ℝ))) :
    oscFun1D α n t = 1 := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hfl : ⌊2 * (n : ℝ) * t⌋ = 2 * (k : ℤ) := by
    rw [Int.floor_eq_iff]
    constructor
    · push_cast
      calc (2 : ℝ) * k = (2 * n) * ((k : ℝ) / n) := by field_simp
        _ ≤ 2 * n * t := mul_le_mul_of_nonneg_left ht1 (by positivity)
    · push_cast
      calc 2 * (n : ℝ) * t
          < 2 * n * ((k : ℝ) / n + 1 / (2 * (n : ℝ))) :=
            mul_lt_mul_of_pos_left ht2 (by positivity)
        _ = 2 * (k : ℝ) + 1 := by field_simp
  simp [oscFun1D, hfl]

private lemma oscFun1D_eq_exp_on_odd_half {α : ℝ} {n k : ℕ} (hn : 1 ≤ n)
    {t : ℝ} (ht1 : (k : ℝ) / n + 1 / (2 * (n : ℝ)) ≤ t) (ht2 : t < ((k : ℝ) + 1) / n) :
    oscFun1D α n t = Real.exp α := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hfl : ⌊2 * (n : ℝ) * t⌋ = 2 * (k : ℤ) + 1 := by
    rw [Int.floor_eq_iff]
    constructor
    · push_cast
      calc (2 : ℝ) * k + 1 = 2 * n * ((k : ℝ) / n + 1 / (2 * (n : ℝ))) := by field_simp
        _ ≤ 2 * n * t := mul_le_mul_of_nonneg_left ht1 (by positivity)
    · push_cast
      calc 2 * (n : ℝ) * t
          < 2 * n * (((k : ℝ) + 1) / n) := mul_lt_mul_of_pos_left ht2 (by positivity)
        _ = 2 * (k : ℝ) + 1 + 1 := by field_simp; ring
  simp [oscFun1D, hfl]

/-- Every `oscMechanism α n` belongs to `extremalSet unitDomainIoo α` when `0 ≤ α`. -/
theorem oscMechanism_mem_extremalSet {α : ℝ} (hα : 0 ≤ α) (n : ℕ) :
    oscMechanism α n ∈ extremalSet unitDomainIoo α := by
  have hcoe : (ofLpWeakDual unitDomainIoo (oscMechanism α n) :
      EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[domainMeasure unitDomainIoo]
      fun x ↦ oscFun1D α n (x 0) := by
    rw [oscMechanism, ofLpWeakDual_toLpWeakDual]
    exact (memLp_oscFun1D α n).coeFn_toLp
  refine ⟨?_, ?_⟩
  · filter_upwards [hcoe] with x hx
    rw [hx]
    unfold oscFun1D
    split_ifs
    · exact ⟨le_rfl, Real.one_le_exp hα⟩
    · exact ⟨Real.one_le_exp hα, le_rfl⟩
  · filter_upwards [hcoe] with x hx
    rw [hx]
    unfold oscFun1D
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- When `0 < α`, `midMechanism α` is not in `extremalSet unitDomainIoo α`. -/
theorem midMechanism_notMem_extremalSet {α : ℝ} (hα : 0 < α) :
    midMechanism α ∉ extremalSet unitDomainIoo α := by
  intro hmem
  have hcoe : (ofLpWeakDual unitDomainIoo (midMechanism α) :
      EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[domainMeasure unitDomainIoo]
      fun _ ↦ (1 + Real.exp α) / 2 := by
    rw [midMechanism, ofLpWeakDual_toLpWeakDual]
    exact (memLp_midFun1D α).coeFn_toLp
  have hfalse : ∀ᵐ (_ : EuclideanSpace ℝ (Fin 1)) ∂(domainMeasure unitDomainIoo), False := by
    filter_upwards [hmem.2, hcoe] with x hx hval
    rw [hval] at hx
    have hexp : 1 < Real.exp α := Real.one_lt_exp_iff.mpr hα
    rcases hx with h1 | h2 <;> linarith
  have hzero : domainMeasure unitDomainIoo Set.univ = 0 := by
    simpa only [not_false_eq_true, Set.ofPred_true] using ae_iff.mp hfalse
  have hvol : domainMeasure unitDomainIoo Set.univ = 1 := by
    rw [domainMeasure_def, Measure.restrict_apply_univ]
    have hpre : unitDomainIoo =
        EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) ⁻¹' Set.Ioo (0 : ℝ) 1 := rfl
    rw [hpre, (TauCeti.volume_preserving_euclideanSpace_proj (0 : Fin 1)).measure_preimage
      measurableSet_Ioo.nullMeasurableSet, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]
  rw [hvol] at hzero
  exact one_ne_zero hzero

/-- The oscillatory sequence `oscMechanism α n` converges weak-* to `midMechanism α`. -/
theorem tendsto_oscMechanism_weakStar (α : ℝ) :
    Tendsto (oscMechanism α) atTop (𝓝 (midMechanism α)) := by
  rw [tendsto_weakStar_iff]
  intro φ
  let e : ℝ → EuclideanSpace ℝ (Fin 1) :=
    (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm
  have he_proj : ∀ x : EuclideanSpace ℝ (Fin 1),
      e (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) x) = x := fun x ↦ by
    ext i
    rw [Subsingleton.elim i 0]
    simp [e]
  have hcoe_φ' : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ (φ : _ → ℝ) x)
      (domainMeasure unitDomainIoo) := L1.integrable_coeFn φ
  have hcoe_φ : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 1) ↦ (φ : _ → ℝ) x)
      unitDomainIoo volume := by
    simpa [IntegrableOn, domainMeasure_def] using hcoe_φ'
  let ψ : ℝ → ℝ := fun t ↦ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) (e t)
  have hψ_int : IntegrableOn ψ (Set.Ioo (0 : ℝ) 1) volume := by
    have hmp := TauCeti.volume_preserving_euclideanSpace_proj (0 : Fin 1)
    have hemb := TauCeti.measurableEmbedding_euclideanSpace_proj (0 : Fin 1)
    refine (hmp.integrableOn_comp_preimage hemb).mp ?_
    have hpre_meas : MeasurableSet
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) ⁻¹' Set.Ioo (0 : ℝ) 1) :=
      measurableSet_Ioo.preimage
        (TauCeti.measurableEmbedding_euclideanSpace_proj (0 : Fin 1)).measurable
    refine hcoe_φ.congr_fun (fun x _ ↦ ?_) hpre_meas
    exact (congrArg (φ : _ → ℝ) (he_proj x)).symm
  have h_eq : ∀ n : ℕ, oscMechanism α n φ - midMechanism α φ =
      ∫ t in Set.Ioo (0 : ℝ) 1, (oscFun1D α n t - (1 + Real.exp α) / 2) * ψ t := by
    intro n
    rw [weakDual_apply_eq_integral, weakDual_apply_eq_integral]
    have h1 : (fun x ↦ ofLpWeakDual unitDomainIoo (oscMechanism α n) x * φ x) =ᵐ[
        domainMeasure unitDomainIoo] fun x ↦ oscFun1D α n (x 0) * φ x := by
      rw [oscMechanism, ofLpWeakDual_toLpWeakDual]
      filter_upwards [(memLp_oscFun1D α n).coeFn_toLp] with x hx
      rw [hx]
    have h2 : (fun x ↦ ofLpWeakDual unitDomainIoo (midMechanism α) x * φ x) =ᵐ[
        domainMeasure unitDomainIoo] fun x ↦ ((1 + Real.exp α) / 2) * φ x := by
      rw [midMechanism, ofLpWeakDual_toLpWeakDual]
      filter_upwards [(memLp_midFun1D α).coeFn_toLp] with x hx
      rw [hx]
    have hi1 : Integrable (fun x ↦ oscFun1D α n (x 0) * φ x) (domainMeasure unitDomainIoo) := by
      refine hcoe_φ'.bdd_mul (c := max 1 (Real.exp α)) ?_ (.of_forall fun x ↦ ?_)
      · exact ((measurable_oscFun1D α n).comp
          (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable).aestronglyMeasurable
      · rw [Real.norm_eq_abs]; unfold oscFun1D
        split_ifs <;> simp [abs_of_nonneg, (Real.exp_pos α).le]
    have hi2 : Integrable (fun x ↦ ((1 + Real.exp α) / 2) * φ x)
        (domainMeasure unitDomainIoo) := hcoe_φ'.const_mul _
    rw [integral_congr_ae h1, integral_congr_ae h2, ← integral_sub hi1 hi2]
    change (∫ x in unitDomainIoo, oscFun1D α n (x 0) * φ x - (1 + Real.exp α) / 2 * φ x) =
      ∫ t in Set.Ioo (0 : ℝ) 1, (oscFun1D α n t - (1 + Real.exp α) / 2) * ψ t
    have hsub_eq : (fun x : EuclideanSpace ℝ (Fin 1) ↦
        oscFun1D α n (x 0) * φ x - (1 + Real.exp α) / 2 * φ x) =
        fun x ↦ (oscFun1D α n (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) x) -
          (1 + Real.exp α) / 2) * ψ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) x) := by
      ext x
      have hx0 : EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) x = x 0 := rfl
      have hφ_eq : ψ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) x) = φ x :=
        congrArg (φ : _ → ℝ) (he_proj x)
      rw [hφ_eq, hx0]
      ring
    rw [hsub_eq]
    exact TauCeti.setIntegral_comp_euclideanSpace_proj_preimage
      (fun t ↦ (oscFun1D α n t - (1 + Real.exp α) / 2) * ψ t) (Set.Ioo 0 1) (0 : Fin 1)
  rw [Metric.tendsto_atTop]
  intro ε hε
  let M : ℝ := |1 - Real.exp α| / 2 + 1
  have hM_pos : 0 < M := by positivity
  have hosc_bd : ∀ n t, |oscFun1D α n t - (1 + Real.exp α) / 2| ≤ M := fun n t ↦ by
    dsimp only [M]
    unfold oscFun1D
    split_ifs
    · have : (1 : ℝ) - (1 + Real.exp α) / 2 = (1 - Real.exp α) / 2 := by ring
      rw [this, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    · have : Real.exp α - (1 + Real.exp α) / 2 = -(1 - Real.exp α) / 2 := by ring
      rw [this, neg_div, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
  have hfinIoo : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; norm_num⟩
  obtain ⟨g, hg_int, -⟩ := hψ_int.exists_boundedContinuous_integral_sub_le
    (ε := ε / (2 * M)) (by positivity)
  have huc : UniformContinuousOn g (Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous g.continuous.continuousOn
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (4 * M)) (by positivity)
  obtain ⟨N, hN_gt⟩ := exists_nat_one_div_lt hδ_pos
  refine ⟨N + 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by positivity
  rw [Real.dist_eq, h_eq n]
  have h_err1 : |∫ t in Set.Ioo (0 : ℝ) 1,
      (oscFun1D α n t - (1 + Real.exp α) / 2) * (ψ t - g t)| ≤ ε / 2 := by
    have hint_diff : IntegrableOn
        (fun t ↦ (oscFun1D α n t - (1 + Real.exp α) / 2) * (ψ t - g t))
        (Set.Ioo 0 1) volume := by
      refine (hψ_int.sub (g.continuous.integrableOn_Icc.mono_set Ioo_subset_Icc_self)).bdd_mul
        (((measurable_oscFun1D α n).sub measurable_const).aestronglyMeasurable)
        (.of_forall fun t ↦ by rw [Real.norm_eq_abs]; exact hosc_bd n t)
    calc |∫ t in Set.Ioo (0 : ℝ) 1,
            (oscFun1D α n t - (1 + Real.exp α) / 2) * (ψ t - g t)|
        ≤ ∫ t in Set.Ioo (0 : ℝ) 1,
            |(oscFun1D α n t - (1 + Real.exp α) / 2) * (ψ t - g t)| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ t in Set.Ioo (0 : ℝ) 1, M * |ψ t - g t| := by
          refine integral_mono hint_diff.abs
            ((hψ_int.sub (g.continuous.integrableOn_Icc.mono_set
              Ioo_subset_Icc_self)).abs.const_mul M) fun t ↦ ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hosc_bd n t) (abs_nonneg _)
      _ = M * ∫ t in Set.Ioo (0 : ℝ) 1, |ψ t - g t| := integral_const_mul M _
      _ ≤ M * (ε / (2 * M)) := by
          refine mul_le_mul_of_nonneg_left ?_ hM_pos.le
          simpa [Real.norm_eq_abs] using hg_int
      _ = ε / 2 := by field_simp
  have h_err2 : |∫ t in Set.Ioo (0 : ℝ) 1,
      (oscFun1D α n t - (1 + Real.exp α) / 2) * g t| < ε / 2 := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ico]
    let J (k : ℕ) : Set ℝ := Set.Ico ((k : ℝ) / n) (((k : ℝ) + 1) / n)
    have hJ_meas : ∀ k ∈ Finset.range n, MeasurableSet (J k) := fun _ _ ↦ measurableSet_Ico
    have hJ_disj : (Finset.range n : Set ℕ).PairwiseDisjoint J := by
      intro i _ j _ hij
      rw [Function.onFun, Set.disjoint_iff]
      intro t ⟨hti, htj⟩
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hle : ((i : ℝ) + 1) ≤ j := by exact_mod_cast hlt
        have hdiv : ((i : ℝ) + 1) / n ≤ (j : ℝ) / n := div_le_div_of_nonneg_right hle hn_pos.le
        linarith [hti.2, htj.1]
      · have hle : ((j : ℝ) + 1) ≤ i := by exact_mod_cast hgt
        have hdiv : ((j : ℝ) + 1) / n ≤ (i : ℝ) / n := div_le_div_of_nonneg_right hle hn_pos.le
        linarith [htj.2, hti.1]
    have hIco_eq : Set.Ico (0 : ℝ) 1 = ⋃ k ∈ Finset.range n, J k := by
      ext t
      simp only [mem_Ico, mem_iUnion, Finset.mem_range, exists_prop, J]
      constructor
      · intro ⟨ht0, ht1⟩
        have hnt_nn : 0 ≤ (n : ℝ) * t := mul_nonneg hn_pos.le ht0
        have hnt_lt : (n : ℝ) * t < n := mul_lt_of_lt_one_right hn_pos ht1
        refine ⟨⌊(n : ℝ) * t⌋₊, ?_, ?_, ?_⟩
        · exact_mod_cast (Nat.floor_lt hnt_nn).mpr hnt_lt
        · rw [div_le_iff₀ hn_pos]
          exact Nat.floor_le hnt_nn |>.trans_eq (mul_comm _ _)
        · rw [lt_div_iff₀ hn_pos, mul_comm]
          exact Nat.lt_floor_add_one ((n : ℝ) * t)
      · rintro ⟨k, hkn, htk1, htk2⟩
        have hk0 : (0 : ℝ) ≤ (k : ℝ) / n := by positivity
        have hk1 : ((k : ℝ) + 1) / n ≤ 1 := by
          rw [div_le_one hn_pos]
          exact_mod_cast hkn
        exact ⟨hk0.trans htk1, htk2.trans_le hk1⟩
    have hg_int_J : ∀ k ∈ Finset.range n,
        IntegrableOn (fun t ↦ (oscFun1D α n t - (1 + Real.exp α) / 2) * g t) (J k) volume := by
      intro k hk
      have hsub : J k ⊆ Set.Icc (0 : ℝ) 1 := by
        intro t ⟨ht1, ht2⟩
        have hkn : k < n := Finset.mem_range.mp hk
        exact ⟨le_trans (by positivity) ht1,
          ht2.le.trans ((div_le_one hn_pos).mpr (by exact_mod_cast hkn))⟩
      refine (g.continuous.integrableOn_Icc.mono_set hsub).bdd_mul
        (((measurable_oscFun1D α n).sub measurable_const).aestronglyMeasurable)
        (.of_forall fun t ↦ by rw [Real.norm_eq_abs]; exact hosc_bd n t)
    rw [hIco_eq, integral_biUnion_finset (Finset.range n) hJ_meas hJ_disj hg_int_J]
    have hterm : ∀ k ∈ Finset.range n,
        |∫ t in J k, (oscFun1D α n t - (1 + Real.exp α) / 2) * g t| ≤ (ε / 4) / n := by
      intro k hk
      have hkn : k < n := Finset.mem_range.mp hk
      let mk : ℝ := (k : ℝ) / n + 1 / (2 * (n : ℝ))
      let J₁ : Set ℝ := Set.Ico ((k : ℝ) / n) mk
      let J₂ : Set ℝ := Set.Ico mk (((k : ℝ) + 1) / n)
      have hJ_split : J k = J₁ ∪ J₂ := by
        ext t
        simp only [J, J₁, J₂, mk, mem_Ico, mem_union]
        constructor
        · intro ⟨h1, h2⟩
          by_cases hm : t < (k : ℝ) / n + 1 / (2 * (n : ℝ))
          · exact Or.inl ⟨h1, hm⟩
          · exact Or.inr ⟨not_lt.mp hm, h2⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨h1, h2.trans (by
              have hlt : (1 : ℝ) / (2 * (n : ℝ)) < 1 / (n : ℝ) :=
                one_div_lt_one_div_of_lt hn_pos (by linarith)
              rw [add_div]
              linarith)⟩
          · exact ⟨(le_add_of_nonneg_right (by positivity)).trans h1, h2⟩
      have hJ₁₂_disj : Disjoint J₁ J₂ := by
        rw [Set.disjoint_iff]
        intro t ⟨h1, h2⟩
        linarith [h1.2, h2.1]
      have hJk_lt : volume (J k) < ∞ := by
        rw [show J k = Set.Ico ((k : ℝ) / n) (((k : ℝ) + 1) / n) from rfl, Real.volume_Ico]
        exact ENNReal.ofReal_lt_top
      have hint_const : IntegrableOn
          (fun t ↦ (oscFun1D α n t - (1 + Real.exp α) / 2) * g ((k : ℝ) / n))
          (J k) volume := by
        refine (integrableOn_const hJk_lt.ne).bdd_mul
          (((measurable_oscFun1D α n).sub measurable_const).aestronglyMeasurable)
          (.of_forall fun t ↦ by rw [Real.norm_eq_abs]; exact hosc_bd n t)
      have hcancel :
          ∫ t in J k, (oscFun1D α n t - (1 + Real.exp α) / 2) * g ((k : ℝ) / n) = 0 := by
        rw [hJ_split, setIntegral_union hJ₁₂_disj measurableSet_Ico
          (hint_const.mono_set (hJ_split ▸ subset_union_left))
          (hint_const.mono_set (hJ_split ▸ subset_union_right))]
        have hI1 : ∫ t in J₁, (oscFun1D α n t - (1 + Real.exp α) / 2) * g ((k : ℝ) / n) =
            (1 / (2 * (n : ℝ))) * ((1 - (1 + Real.exp α) / 2) * g ((k : ℝ) / n)) := by
          have hae : ∀ t ∈ J₁, (oscFun1D α n t - (1 + Real.exp α) / 2) * g ((k : ℝ) / n) =
              (1 - (1 + Real.exp α) / 2) * g ((k : ℝ) / n) := fun t ht ↦ by
            rw [oscFun1D_eq_one_on_even_half hn1 ht.1 ht.2]
          rw [setIntegral_congr_fun measurableSet_Ico hae, setIntegral_const, smul_eq_mul,
            measureReal_def, Real.volume_Ico]
          have hsub : mk - (k : ℝ) / n = 1 / (2 * (n : ℝ)) := by simp [mk]
          rw [hsub, ENNReal.toReal_ofReal (by positivity)]
        have hI2 : ∫ t in J₂, (oscFun1D α n t - (1 + Real.exp α) / 2) * g ((k : ℝ) / n) =
            (1 / (2 * (n : ℝ))) *
              ((Real.exp α - (1 + Real.exp α) / 2) * g ((k : ℝ) / n)) := by
          have hae : ∀ t ∈ J₂, (oscFun1D α n t - (1 + Real.exp α) / 2) * g ((k : ℝ) / n) =
              (Real.exp α - (1 + Real.exp α) / 2) * g ((k : ℝ) / n) := fun t ht ↦ by
            rw [oscFun1D_eq_exp_on_odd_half hn1 ht.1 ht.2]
          rw [setIntegral_congr_fun measurableSet_Ico hae, setIntegral_const, smul_eq_mul,
            measureReal_def, Real.volume_Ico]
          have hsub : ((k : ℝ) + 1) / n - mk = 1 / (2 * (n : ℝ)) := by
            simp only [mk]; field_simp; ring
          rw [hsub, ENNReal.toReal_ofReal (by positivity)]
        rw [hI1, hI2]
        ring
      have hdiff_eq : ∫ t in J k, (oscFun1D α n t - (1 + Real.exp α) / 2) * g t =
          ∫ t in J k, (oscFun1D α n t - (1 + Real.exp α) / 2) * (g t - g ((k : ℝ) / n)) := by
        have := integral_sub (hg_int_J k hk) hint_const
        rw [hcancel, sub_zero] at this
        rw [← this]
        refine setIntegral_congr_fun measurableSet_Ico fun t _ ↦ ?_
        ring
      rw [hdiff_eq]
      have hvolJ : (volume.real (J k)) = 1 / (n : ℝ) := by
        rw [measureReal_def, Real.volume_Ico]
        have hsub : ((k : ℝ) + 1) / n - (k : ℝ) / n = 1 / (n : ℝ) := by field_simp; ring
        rw [hsub, ENNReal.toReal_ofReal (by positivity)]
      have hlt_bd : ∀ t ∈ J k,
          |(oscFun1D α n t - (1 + Real.exp α) / 2) * (g t - g ((k : ℝ) / n))| ≤
            ε / 4 := fun t ht ↦ by
        have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨le_trans (by positivity) ht.1,
            ht.2.le.trans ((div_le_one hn_pos).mpr (by exact_mod_cast hkn))⟩
        have hk_Icc : (k : ℝ) / n ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨by positivity, (div_le_one hn_pos).mpr (by exact_mod_cast (le_of_lt hkn))⟩
        have hdist_lt : dist t ((k : ℝ) / n) < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
          have h1 : t - (k : ℝ) / n < 1 / (n : ℝ) := by
            have : ((k : ℝ) + 1) / n - (k : ℝ) / n = 1 / (n : ℝ) := by field_simp; ring
            linarith [ht.2]
          have h2 : (1 : ℝ) / n ≤ 1 / ((N : ℝ) + 1) := by
            refine one_div_le_one_div_of_le (by positivity) ?_
            exact_mod_cast hn
          exact h1.trans_le (h2.trans hN_gt.le)
        have hg_lt : |g t - g ((k : ℝ) / n)| < ε / (4 * M) := by
          simpa [Real.dist_eq] using hδ t ht_Icc ((k : ℝ) / n) hk_Icc hdist_lt
        have hm_lt : |(oscFun1D α n t - (1 + Real.exp α) / 2) * (g t - g ((k : ℝ) / n))| ≤
            M * |g t - g ((k : ℝ) / n)| := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hosc_bd n t) (abs_nonneg _)
        calc |(oscFun1D α n t - (1 + Real.exp α) / 2) * (g t - g ((k : ℝ) / n))|
            ≤ M * |g t - g ((k : ℝ) / n)| := hm_lt
          _ ≤ M * (ε / (4 * M)) := mul_le_mul_of_nonneg_left hg_lt.le hM_pos.le
          _ = ε / 4 := by field_simp
      calc |∫ t in J k, (oscFun1D α n t - (1 + Real.exp α) / 2) * (g t - g ((k : ℝ) / n))|
          = ‖∫ t in J k, (oscFun1D α n t - (1 + Real.exp α) / 2) * (g t - g ((k : ℝ) / n))‖ :=
            (Real.norm_eq_abs _).symm
        _ ≤ (ε / 4) * volume.real (J k) :=
            norm_setIntegral_le_of_norm_le_const hJk_lt fun t ht ↦ by
              rw [Real.norm_eq_abs]; exact hlt_bd t ht
        _ = (ε / 4) / n := by rw [hvolJ]; ring
    calc |∑ k ∈ Finset.range n, ∫ t in J k, (oscFun1D α n t - (1 + Real.exp α) / 2) * g t|
        ≤ ∑ k ∈ Finset.range n,
            |∫ t in J k, (oscFun1D α n t - (1 + Real.exp α) / 2) * g t| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range n, ((ε / 4) / n) := Finset.sum_le_sum hterm
      _ = ε / 4 := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp
      _ < ε / 2 := by linarith
  have hsplit : ∫ t in Set.Ioo (0 : ℝ) 1, (oscFun1D α n t - (1 + Real.exp α) / 2) * ψ t =
      (∫ t in Set.Ioo (0 : ℝ) 1, (oscFun1D α n t - (1 + Real.exp α) / 2) * (ψ t - g t)) +
      (∫ t in Set.Ioo (0 : ℝ) 1, (oscFun1D α n t - (1 + Real.exp α) / 2) * g t) := by
    have hg_Ioo : IntegrableOn (fun t ↦ (oscFun1D α n t - (1 + Real.exp α) / 2) * g t)
        (Set.Ioo 0 1) volume := by
      refine (g.continuous.integrableOn_Icc.mono_set Ioo_subset_Icc_self).bdd_mul
        (((measurable_oscFun1D α n).sub measurable_const).aestronglyMeasurable)
        (.of_forall fun t ↦ by rw [Real.norm_eq_abs]; exact hosc_bd n t)
    have hdiff_Ioo : IntegrableOn
        (fun t ↦ (oscFun1D α n t - (1 + Real.exp α) / 2) * (ψ t - g t))
        (Set.Ioo 0 1) volume := by
      refine (hψ_int.sub (g.continuous.integrableOn_Icc.mono_set Ioo_subset_Icc_self)).bdd_mul
        (((measurable_oscFun1D α n).sub measurable_const).aestronglyMeasurable)
        (.of_forall fun t ↦ by rw [Real.norm_eq_abs]; exact hosc_bd n t)
    rw [← integral_add hdiff_Ioo hg_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    ring
  rw [hsplit]
  exact (abs_add_le _ _).trans_lt (by linarith)

/-- For `0 < α` and `𝒳 = { x ∈ ℝ¹ | x₀ ∈ (0, 1) }`, the extremal locus `extremalSet 𝒳 α` is not
closed in the weak-* topology. -/
theorem not_isClosed_extremalSet {α : ℝ} (hα : 0 < α) :
    ¬ IsClosed (extremalSet unitDomainIoo α) := by
  intro hclosed
  have hmem : ∀ n : ℕ, oscMechanism α n ∈ extremalSet unitDomainIoo α :=
    oscMechanism_mem_extremalSet hα.le
  have hlim : midMechanism α ∈ extremalSet unitDomainIoo α :=
    hclosed.mem_of_tendsto (tendsto_oscMechanism_weakStar α) (.of_forall hmem)
  exact midMechanism_notMem_extremalSet hα hlim

end ExtremalNotClosed

/-! ### Extreme Points of `C` and Choquet Representation (`lem : extremal points`, `th: Choquet`) -/

section ExtremePointsAndChoquet

private lemma eq_of_convex_comb_endpoints {a b v v₁ v₂ lo hi : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hv : v = lo ∨ v = hi) (h₁ : lo ≤ v₁ ∧ v₁ ≤ hi) (h₂ : lo ≤ v₂ ∧ v₂ ≤ hi)
    (hmix : a * v₁ + b * v₂ = v) : v₁ = v ∧ v₂ = v := by
  rcases hv with rfl | rfl
  · have hsum : a * (v₁ - v) + b * (v₂ - v) = 0 := by
      calc a * (v₁ - v) + b * (v₂ - v)
          = (a * v₁ + b * v₂) - (a + b) * v := by ring
        _ = 0 := by rw [hmix, hab, one_mul, sub_self]
    have ha_nonneg : 0 ≤ a * (v₁ - v) := mul_nonneg ha.le (sub_nonneg.mpr h₁.1)
    have hb_nonneg : 0 ≤ b * (v₂ - v) := mul_nonneg hb.le (sub_nonneg.mpr h₂.1)
    have ha0 : a * (v₁ - v) = 0 := by linarith
    have hb0 : b * (v₂ - v) = 0 := by linarith
    exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp ha0).resolve_left ha.ne'),
      sub_eq_zero.mp ((mul_eq_zero.mp hb0).resolve_left hb.ne')⟩
  · have hsum : a * (v - v₁) + b * (v - v₂) = 0 := by
      calc a * (v - v₁) + b * (v - v₂)
          = (a + b) * v - (a * v₁ + b * v₂) := by ring
        _ = 0 := by rw [hmix, hab, one_mul, sub_self]
    have ha_nonneg : 0 ≤ a * (v - v₁) := mul_nonneg ha.le (sub_nonneg.mpr h₁.2)
    have hb_nonneg : 0 ≤ b * (v - v₂) := mul_nonneg hb.le (sub_nonneg.mpr h₂.2)
    have ha0 : a * (v - v₁) = 0 := by linarith
    have hb0 : b * (v - v₂) = 0 := by linarith
    exact ⟨(sub_eq_zero.mp ((mul_eq_zero.mp ha0).resolve_left ha.ne')).symm,
      (sub_eq_zero.mp ((mul_eq_zero.mp hb0).resolve_left hb.ne')).symm⟩

/-- The extreme points of `hyperrectSet 𝒳 α` coincide with `extremalSet 𝒳 α`. -/
theorem extremePoints_hyperrectSet {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ) :
    (hyperrectSet 𝒳 α).extremePoints ℝ = extremalSet 𝒳 α := by
  let μ := domainMeasure 𝒳
  have hof_inj : Function.Injective (ofLpWeakDual 𝒳) := fun x y h ↦ by
    have := congrArg (toLpWeakDual 𝒳) h
    simpa using this
  ext r
  constructor
  · intro hr
    refine ⟨hr.1, ?_⟩
    by_contra hnot
    let v : EuclideanSpace ℝ (Fin d) → ℝ := ofLpWeakDual 𝒳 r
    let S₀ : Set (EuclideanSpace ℝ (Fin d)) := { x | 1 < v x ∧ v x < Real.exp α }
    have hS₀_ne : μ S₀ ≠ 0 := by
      intro hz
      apply hnot
      have hbad : ∀ᵐ x ∂μ, x ∉ S₀ := ae_iff.mpr (by simpa [S₀] using hz)
      filter_upwards [hr.1, hbad] with x hC hxS₀
      by_cases h1 : v x = 1
      · exact Or.inl h1
      · by_cases h2 : v x = Real.exp α
        · exact Or.inr h2
        · exfalso
          exact hxS₀ ⟨lt_of_le_of_ne hC.1 (Ne.symm h1), lt_of_le_of_ne hC.2 h2⟩
    let 𝒩 (n : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
      { x | 1 + 1 / ((n : ℝ) + 1) ≤ v x ∧ v x ≤ Real.exp α - 1 / ((n : ℝ) + 1) }
    have hS₀_sub : S₀ ⊆ ⋃ n : ℕ, 𝒩 n := by
      intro x hx
      have hmin : 0 < min (v x - 1) (Real.exp α - v x) :=
        lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hmin
      refine mem_iUnion.mpr ⟨n, ?_, ?_⟩
      · have := lt_of_lt_of_le hn (min_le_left _ _)
        linarith
      · have := lt_of_lt_of_le hn (min_le_right _ _)
        linarith
    have hex_n : ∃ n : ℕ, μ (𝒩 n) ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hS₀_ne (measure_mono_null hS₀_sub (measure_iUnion_null hall))
    obtain ⟨n, hn⟩ := hex_n
    let ε : ℝ := 1 / ((n : ℝ) + 1)
    have hε_pos : 0 < ε := by positivity
    have h𝒩_meas : MeasurableSet (𝒩 n) :=
      ((Lp.stronglyMeasurable (ofLpWeakDual 𝒳 r)).measurable measurableSet_Ici).inter
        ((Lp.stronglyMeasurable (ofLpWeakDual 𝒳 r)).measurable measurableSet_Iic)
    let v₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ if x ∈ 𝒩 n then v x + ε else v x
    let v₂ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ if x ∈ 𝒩 n then v x - ε else v x
    have hv₁_meas : AEStronglyMeasurable v₁ μ :=
      (StronglyMeasurable.ite h𝒩_meas
        ((Lp.stronglyMeasurable (ofLpWeakDual 𝒳 r)).add stronglyMeasurable_const)
        (Lp.stronglyMeasurable (ofLpWeakDual 𝒳 r))).aestronglyMeasurable
    have hv₂_meas : AEStronglyMeasurable v₂ μ :=
      (StronglyMeasurable.ite h𝒩_meas
        ((Lp.stronglyMeasurable (ofLpWeakDual 𝒳 r)).sub stronglyMeasurable_const)
        (Lp.stronglyMeasurable (ofLpWeakDual 𝒳 r))).aestronglyMeasurable
    have hv₁_bounds : ∀ᵐ x ∂μ, 1 ≤ v₁ x ∧ v₁ x ≤ Real.exp α := by
      filter_upwards [hr.1] with x hx
      by_cases hxn : x ∈ 𝒩 n
      · simp only [v₁, hxn, ↓reduceIte]
        exact ⟨by linarith [hx.1, hε_pos], by linarith [hxn.2]⟩
      · simp only [v₁, hxn, ↓reduceIte]
        exact hx
    have hv₂_bounds : ∀ᵐ x ∂μ, 1 ≤ v₂ x ∧ v₂ x ≤ Real.exp α := by
      filter_upwards [hr.1] with x hx
      by_cases hxn : x ∈ 𝒩 n
      · simp only [v₂, hxn, ↓reduceIte]
        exact ⟨by linarith [hxn.1], by linarith [hx.2, hε_pos]⟩
      · simp only [v₂, hxn, ↓reduceIte]
        exact hx
    have hv₁_memLp : MemLp v₁ ∞ μ := by
      refine memLp_top_of_bound hv₁_meas (Real.exp (max α 0)) ?_
      have hexp1 : 1 ≤ Real.exp (max α 0) := Real.one_le_exp (le_max_right α 0)
      have hexp2 : Real.exp α ≤ Real.exp (max α 0) := Real.exp_le_exp.mpr (le_max_left α 0)
      filter_upwards [hv₁_bounds] with x hx
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith, hx.2.trans hexp2⟩
    have hv₂_memLp : MemLp v₂ ∞ μ := by
      refine memLp_top_of_bound hv₂_meas (Real.exp (max α 0)) ?_
      have hexp1 : 1 ≤ Real.exp (max α 0) := Real.one_le_exp (le_max_right α 0)
      have hexp2 : Real.exp α ≤ Real.exp (max α 0) := Real.exp_le_exp.mpr (le_max_left α 0)
      filter_upwards [hv₂_bounds] with x hx
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith, hx.2.trans hexp2⟩
    let r₁ : WeakDual ℝ (Lp ℝ 1 μ) := toLpWeakDual 𝒳 hv₁_memLp.toLp
    let r₂ : WeakDual ℝ (Lp ℝ 1 μ) := toLpWeakDual 𝒳 hv₂_memLp.toLp
    have hr₁_C : r₁ ∈ hyperrectSet 𝒳 α := by
      rw [mem_hyperrectSet_iff]
      filter_upwards [hv₁_bounds, hv₁_memLp.coeFn_toLp] with x hbx hcoe
      rwa [ofLpWeakDual_toLpWeakDual, hcoe]
    have hr₂_C : r₂ ∈ hyperrectSet 𝒳 α := by
      rw [mem_hyperrectSet_iff]
      filter_upwards [hv₂_bounds, hv₂_memLp.coeFn_toLp] with x hbx hcoe
      rwa [ofLpWeakDual_toLpWeakDual, hcoe]
    have hseg : r ∈ openSegment ℝ r₁ r₂ := by
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, hof_inj ?_⟩
      rw [map_add, map_smul, map_smul]
      apply Lp.ext
      filter_upwards [Lp.coeFn_add ((1 / 2 : ℝ) • ofLpWeakDual 𝒳 r₁)
          ((1 / 2 : ℝ) • ofLpWeakDual 𝒳 r₂),
        Lp.coeFn_smul (1 / 2 : ℝ) (ofLpWeakDual 𝒳 r₁),
        Lp.coeFn_smul (1 / 2 : ℝ) (ofLpWeakDual 𝒳 r₂),
        hv₁_memLp.coeFn_toLp, hv₂_memLp.coeFn_toLp] with x hadd hs1 hs2 hc1 hc2
      rw [hadd, Pi.add_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        ofLpWeakDual_toLpWeakDual, ofLpWeakDual_toLpWeakDual, hc1, hc2]
      by_cases hxn : x ∈ 𝒩 n <;> simp [v₁, v₂, v, hxn] <;> ring
    have heq_r : r₁ = r := ((mem_extremePoints.mp hr).2 r₁ hr₁_C r₂ hr₂_C hseg).1
    have hae_eq : v₁ =ᵐ[μ] v := by
      have h1 : ofLpWeakDual 𝒳 r₁ = ofLpWeakDual 𝒳 r := congrArg (ofLpWeakDual 𝒳) heq_r
      have hcoe1 : (hv₁_memLp.toLp : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[μ] v₁ :=
        hv₁_memLp.coeFn_toLp
      filter_upwards [hcoe1] with x hcoe
      have hval : (hv₁_memLp.toLp : EuclideanSpace ℝ (Fin d) → ℝ) x =
          ofLpWeakDual 𝒳 r x := by
        rw [← ofLpWeakDual_toLpWeakDual 𝒳 hv₁_memLp.toLp,
          show toLpWeakDual 𝒳 hv₁_memLp.toLp = r₁ from rfl, h1]
      exact hcoe.symm.trans hval
    have hsub : 𝒩 n ⊆ { x | v₁ x ≠ v x } := fun x hxn heq ↦ by
      simp only [v₁, hxn, ↓reduceIte] at heq
      linarith
    exact hn (measure_mono_null hsub (ae_iff.mp hae_eq))
  · rintro ⟨hrC, hrE⟩
    refine mem_extremePoints.mpr ⟨hrC, fun r₁ hr₁ r₂ hr₂ hseg ↦ ?_⟩
    rcases hseg with ⟨a, b, ha, hb, hab, hmix⟩
    have hv_eq : ofLpWeakDual 𝒳 r = a • ofLpWeakDual 𝒳 r₁ + b • ofLpWeakDual 𝒳 r₂ := by
      rw [← hmix, map_add, map_smul, map_smul]
    have hae_pair : ∀ᵐ x ∂μ,
        ofLpWeakDual 𝒳 r₁ x = ofLpWeakDual 𝒳 r x ∧
        ofLpWeakDual 𝒳 r₂ x = ofLpWeakDual 𝒳 r x := by
      filter_upwards [hrE, hr₁, hr₂,
        Lp.coeFn_add (a • ofLpWeakDual 𝒳 r₁) (b • ofLpWeakDual 𝒳 r₂),
        Lp.coeFn_smul a (ofLpWeakDual 𝒳 r₁), Lp.coeFn_smul b (ofLpWeakDual 𝒳 r₂)]
        with x hx hx₁ hx₂ hadd hs1 hs2
      have hpt : a * ofLpWeakDual 𝒳 r₁ x + b * ofLpWeakDual 𝒳 r₂ x = ofLpWeakDual 𝒳 r x := by
        rw [hv_eq, hadd, Pi.add_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
          smul_eq_mul]
      exact eq_of_convex_comb_endpoints ha hb hab hx hx₁ hx₂ hpt
    exact ⟨hof_inj (Lp.ext (hae_pair.mono fun _ h ↦ h.1)),
      hof_inj (Lp.ext (hae_pair.mono fun _ h ↦ h.2))⟩

/-- `Subtype.val ⁻¹' extremalSet 𝒳 α` is a `Gδ` subset of `hyperrectSet 𝒳 α`. -/
theorem isGδ_subtype_extremalSet {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ) :
    IsGδ ((Subtype.val : hyperrectSet 𝒳 α →
      WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) ⁻¹' extremalSet 𝒳 α) := by
  have : SecondCountableTopology (hyperrectSet 𝒳 α) :=
    secondCountableTopology_hyperrectSet 𝒳 α
  rw [← extremePoints_hyperrectSet 𝒳 α]
  exact (convex_hyperrectSet 𝒳 α).isGδ_preimage_extremePoints (isCompact_hyperrectSet 𝒳 α)

/-- `extremalSet 𝒳 α` is Borel measurable in `WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))`. -/
theorem measurableSet_extremalSet {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))] :
    MeasurableSet (extremalSet 𝒳 α) := by
  have : SecondCountableTopology (hyperrectSet 𝒳 α) :=
    secondCountableTopology_hyperrectSet 𝒳 α
  rw [← extremePoints_hyperrectSet 𝒳 α]
  exact (convex_hyperrectSet 𝒳 α).measurableSet_extremePoints (isCompact_hyperrectSet 𝒳 α)

/-- **Choquet Theorem on `hyperrectSet 𝒳 α` (subtype measure form)**: every `b ∈ hyperrectSet 𝒳 α`
is the weak-* barycenter of a Borel probability measure `ν` on `hyperrectSet 𝒳 α` giving full
measure `1` to `extremalSet 𝒳 α`. -/
theorem exists_choquet_measure_subtype_hyperrectSet {d : ℕ}
    (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {b : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))} (hb : b ∈ hyperrectSet 𝒳 α) :
    ∃ ν : Measure (hyperrectSet 𝒳 α),
      IsProbabilityMeasure ν ∧
      ν ((Subtype.val : hyperrectSet 𝒳 α →
        WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) ⁻¹' extremalSet 𝒳 α) = 1 ∧
      ∀ φ : Lp ℝ 1 (domainMeasure 𝒳),
        Integrable (fun r : hyperrectSet 𝒳 α ↦ r.1 φ) ν ∧
        ∫ r : hyperrectSet 𝒳 α, r.1 φ ∂ν = b φ := by
  have : SecondCountableTopology (hyperrectSet 𝒳 α) :=
    secondCountableTopology_hyperrectSet 𝒳 α
  obtain ⟨ν, hν_prob, -, hν_ext, hν_bary⟩ :=
    (convex_hyperrectSet 𝒳 α).exists_measure_subtype_extremePoints_barycenter
      (isCompact_hyperrectSet 𝒳 α) hb
  rw [extremePoints_hyperrectSet 𝒳 α] at hν_ext
  refine ⟨ν, hν_prob, hν_ext, fun φ ↦ ?_⟩
  obtain ⟨hint, hval⟩ := hν_bary (WeakDual.eval φ)
  exact ⟨hint, hval.symm⟩

/-- **Choquet Theorem on `hyperrectSet 𝒳 α` (ambient Borel probability measure form)**: every
`b ∈ hyperrectSet 𝒳 α` is the weak-* / Gelfand barycenter `b = ∫ r, r ∂μ` of a Borel probability
measure `μ` on `WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))` concentrated on `extremalSet 𝒳 α`. -/
theorem exists_choquet_measure_hyperrectSet {d : ℕ}
    (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {b : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))} (hb : b ∈ hyperrectSet 𝒳 α) :
    ∃ μ : Measure (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))),
      IsProbabilityMeasure μ ∧
      μ (extremalSet 𝒳 α) = 1 ∧
      μ (extremalSet 𝒳 α)ᶜ = 0 ∧
      μ (hyperrectSet 𝒳 α)ᶜ = 0 ∧
      MeasureTheory.IsWeakStarScalarlyIntegrable id μ ∧
      MeasureTheory.gelfandIntegral μ id = b ∧
      ∀ φ : Lp ℝ 1 (domainMeasure 𝒳),
        Integrable (fun r ↦ r φ) μ ∧ ∫ r, r φ ∂μ = b φ := by
  have : SecondCountableTopology (hyperrectSet 𝒳 α) :=
    secondCountableTopology_hyperrectSet 𝒳 α
  obtain ⟨μ, hμ_prob, h_meas, hμ_ext, hμ_compl, hμ_bary⟩ :=
    (convex_hyperrectSet 𝒳 α).exists_measure_extremePoints_barycenter
      (isCompact_hyperrectSet 𝒳 α) hb
  rw [extremePoints_hyperrectSet 𝒳 α] at h_meas hμ_ext
  have hμ_ext_compl : μ (extremalSet 𝒳 α)ᶜ = 0 :=
    (prob_compl_eq_zero_iff h_meas).mpr hμ_ext
  have h_scalar : MeasureTheory.IsWeakStarScalarlyIntegrable
      (id : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)) → _) μ :=
    fun φ ↦ (hμ_bary (WeakDual.eval φ)).1
  have h_eval : ∀ φ : Lp ℝ 1 (domainMeasure 𝒳),
      Integrable (fun r ↦ r φ) μ ∧ ∫ r, r φ ∂μ = b φ := fun φ ↦ by
    obtain ⟨hint, hval⟩ := hμ_bary (WeakDual.eval φ)
    exact ⟨hint, hval.symm⟩
  have h_gelfand : MeasureTheory.gelfandIntegral μ id = b := by
    apply WeakDual.ext
    intro φ
    rw [MeasureTheory.gelfandIntegral_apply h_scalar φ]
    exact (h_eval φ).2
  exact ⟨μ, hμ_prob, hμ_ext, hμ_ext_compl, hμ_compl, h_scalar, h_gelfand, h_eval⟩

end ExtremePointsAndChoquet

end Papers.arxiv_2507_21769
