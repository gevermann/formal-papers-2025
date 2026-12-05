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

public import Papers.arxiv_2507_21769.WeakStarTools
public import PaperLib.MeasureTheory.Measure.MeasureTheory.PreciseRepresentative

import PaperLib.MeasureTheory.Covering.ClosedBallAverage
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Normed.Module.WeakDual.Metric
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Point Evaluation Operator and Weak-* Bochner Integration

Formalization of Section 6.3 (`\ref{ss:point eval}`) and its proofs from Amorino and Gloter,
*Factorization by extremal privacy mechanisms: new insights into efficiency* (`arXiv:2507.21769v2`):
1. **Separability (`l: B separable`)**: `closedBallSet 𝒳 α` and `extremalSet 𝒳 α` are
   second-countable and separable in the weak-* subspace topology.
2. **Weak-* Bochner integration (`def: Bocnher`, `l: Bochner`, `rk: Cauchy`)**: metric
   contractivity of `closedBallSeriesDist` under `gelfandIntegral`, compact-partition simple
   approximations `weakStarSimpleApprox` with `2 / M` Cauchy bound, and equivalence between
   `HasWeakStarBochnerIntegral` and `gelfandIntegral`.
3. **Point evaluation and Proposition 6 (`eq : def evaluation operator`, `p: evaluation`)**:
   essential boundedness, agreement with `preciseRep`, a.e. equality `evalOp 𝒳 r =ᵐ ofLpWeakDual
   𝒳 r`, joint continuity of `evalApprox`, Borel measurability (Part 1), Fubini barycenter
   identity (Part 2), and full product measure of `evalOpConvergenceLocus` (Part 3).

All declarations in this module are proved under standard Lean axioms.

## Main declarations

- Separability: `compactSpace_closedBallSet`, `secondCountableTopology_closedBallSet`,
  `separableSpace_closedBallSet`, `secondCountableTopology_extremalSet`,
  `separableSpace_extremalSet`.
- Weak-* Bochner: `gelfandIntegral_mem_closedBallSet`, `gelfandIntegral_simpleFunc_eq_sum`,
  `closedBallSeriesDist_gelfandIntegral_le_integral`, `HasWeakStarBochnerIntegral`,
  `weakStarSimpleApprox`, `closedBallSeriesDist_gelfandIntegral_weakStarSimpleApprox_cauchy`,
  `hasWeakStarBochnerIntegral_of_subprobability`, `hasWeakStarBochnerIntegral_id`.
- Point evaluation & Prop. 6: `evalOp`, `abs_evalOp_le_exp`, `evalOp_mem_Icc_of_mem_hyperrectSet`,
  `evalOp_ae_eq_ofLpWeakDual`, `evalApprox`, `continuous_evalApprox`, `measurable_evalOp`,
  `measurable_evalOp_subtype`, `evalOp_gelfandIntegral_ae_eq`,
  `hasWeakStarBochnerIntegral_evalOp_ae_eq`, `evalOp_gelfandIntegral_ambient_ae_eq`,
  `evalOpConvergenceLocus`, `ae_tendsto_evalOp_prod`,
  `measure_prod_compl_evalOpConvergenceLocus_eq_zero`, `proposition_evaluation`.

## Source correspondence (`FactorizationFisher.tex`)

- `\ref{l: B separable}` (`L2161–2163`, `L3672–3699`): `separableSpace_closedBallSet`.
- `\ref{def: Bocnher}` (`L2088–2101`), `\eqref{eq: prop Bochner}` (`L2123–2125`):
  `HasWeakStarBochnerIntegral`, `eq_gelfandIntegral`, `map_continuousLinear`.
- `\ref{l: Bochner}` (`L2170–2174`, `L3700–3743`), `\eqref{eq: Id f}`, `\eqref{eq: int Id f}`:
  `weakStarSimpleApprox`, `gelfandIntegral_simpleFunc_eq_sum`, `hasWeakStarBochnerIntegral_id`.
- `\ref{rk: Cauchy}` (`L3744–3756`), `\eqref{eq : approx Bochner d star}`:
  `closedBallSeriesDist_gelfandIntegral_weakStarSimpleApprox_cauchy`,
  `closedBallSeriesDist_gelfandIntegral_weakStarSimpleApprox_le`.
- `\eqref{eq : def evaluation operator}` (`L2139–2145`): `evalOp`, `evalOp_ae_eq_ofLpWeakDual`.
- `\ref{p: evaluation}` (`L2182–2202`, `L3757–4182`): `continuous_evalApprox`, `measurable_evalOp`,
  `evalOp_gelfandIntegral_ae_eq`, `evalOpConvergenceLocus`, `proposition_evaluation`.
-/

public section

open Filter MeasureTheory Metric Set Topology TopologicalSpace
open PaperLib.MeasureTheory (IsLebesguePoint ae_isLebesguePoint preciseRep preciseRep_ae_eq
  preciseRep_eq_of_tendsto)
open scoped ENNReal NNReal BigOperators Topology Papers.arxiv_2507_21769

namespace Papers.arxiv_2507_21769

/-! ### 1. Separability of `B̂` and `ℰ` (`l: B separable`) -/

section Separability

/-- `closedBallSet 𝒳 α` is compact in the weak-* subspace topology. -/
theorem compactSpace_closedBallSet {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ) :
    CompactSpace (closedBallSet 𝒳 α) :=
  isCompact_iff_compactSpace.mp (isCompact_closedBallSet 𝒳 α)

/-- `closedBallSet 𝒳 α` is second-countable in the weak-* subspace topology. -/
theorem secondCountableTopology_closedBallSet {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d)))
    (α : ℝ) : SecondCountableTopology (closedBallSet 𝒳 α) := by
  have := polishSpace_closedBallSet 𝒳 α; infer_instance

/-- `closedBallSet 𝒳 α` is separable in the weak-* subspace topology. -/
theorem separableSpace_closedBallSet {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ) :
    SeparableSpace (closedBallSet 𝒳 α) := by
  have := polishSpace_closedBallSet 𝒳 α; infer_instance

/-- `extremalSet 𝒳 α` is second-countable in the weak-* subspace topology. -/
theorem secondCountableTopology_extremalSet {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d)))
    (α : ℝ) : SecondCountableTopology (extremalSet 𝒳 α) := by
  have := secondCountableTopology_hyperrectSet 𝒳 α
  let emb : extremalSet 𝒳 α → hyperrectSet 𝒳 α :=
    fun r ↦ ⟨r.1, extremalSet_subset_hyperrectSet 𝒳 α r.2⟩
  exact (IsEmbedding.subtypeVal.codRestrict _ _ : Topology.IsEmbedding emb).secondCountableTopology

/-- `extremalSet 𝒳 α` is separable in the weak-* subspace topology. -/
theorem separableSpace_extremalSet {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ) :
    SeparableSpace (extremalSet 𝒳 α) := by
  have := secondCountableTopology_extremalSet 𝒳 α; infer_instance

end Separability

/-! ### 2. Weak-* Bochner Integrability and Cauchy Simple Approximations -/

section WeakStarBochner

private lemma isFiniteMeasure_of_le_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (hμ : μ Set.univ ≤ 1) : IsFiniteMeasure μ := ⟨hμ.trans_lt (by norm_num : (1 : ℝ≥0∞) < ∞)⟩

private lemma integral_const_le_of_le_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (hμ : μ Set.univ ≤ 1) {f : Ω → ℝ} (hf : Integrable f μ) {C : ℝ} (hC0 : 0 ≤ C)
    (hbd : ∀ ω, f ω ≤ C) : ∫ ω, f ω ∂μ ≤ C := by
  have := isFiniteMeasure_of_le_one hμ
  have h1 : μ.real Set.univ ≤ 1 := by
    simpa [measureReal_def] using ENNReal.toReal_mono ENNReal.one_ne_top hμ
  exact (integral_mono hf (integrable_const _) hbd).trans <|
    (by simp [mul_comm] : ∫ _ : Ω, C ∂μ = C * μ.real Set.univ).trans_le
      ((mul_le_mul_of_nonneg_left h1 hC0).trans_eq (mul_one _))

private lemma closedBall_toStrongDual_norm_le {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    {α : ℝ} (r : closedBallSet 𝒳 α) :
    ‖WeakDual.toStrongDual (r : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))‖ ≤ Real.exp α := by
  simpa [closedBallSet_def, Metric.mem_closedBall, dist_zero_right] using r.2

private lemma closedBall_eval_unitBall_abs_le {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    {α : ℝ} (r : closedBallSet 𝒳 α) (φ : Metric.closedBall (0 : Lp ℝ 1 (domainMeasure 𝒳)) 1) :
    |(r : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) φ| ≤ Real.exp α := by
  rw [← Real.norm_eq_abs]
  exact ((WeakDual.toStrongDual r.1).le_opNorm _).trans <|
    (mul_le_mul (closedBall_toStrongDual_norm_le r) (mem_closedBall_zero_iff.mp φ.2)
      (norm_nonneg _) (Real.exp_pos α).le).trans_eq (mul_one _)

private lemma closedBall_eval_sub_abs_le {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    (r₁ r₂ : closedBallSet 𝒳 α) (φ : Metric.closedBall (0 : Lp ℝ 1 (domainMeasure 𝒳)) 1) :
    |(r₁ : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) φ -
      (r₂ : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) φ| ≤ 2 * Real.exp α :=
  (abs_sub _ _).trans (by linarith [closedBall_eval_unitBall_abs_le r₁ φ,
    closedBall_eval_unitBall_abs_le r₂ φ])

private lemma summable_two_inv_succ_mul' (C : ℝ) :
    Summable fun n : ℕ ↦ C * ((2 : ℝ)⁻¹ ^ (n + 1)) := by
  rw [show (fun n : ℕ ↦ C * ((2 : ℝ)⁻¹ ^ (n + 1))) = fun n : ℕ ↦ (C * 2⁻¹) * (1 / 2 : ℝ) ^ n by
    ext n; rw [pow_succ, one_div]; ring]
  exact summable_geometric_two.mul_left _

private lemma summable_closedBallSeriesDist' {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    {α : ℝ} (u : ℕ → Metric.closedBall (0 : Lp ℝ 1 (domainMeasure 𝒳)) 1)
    (r₁ r₂ : closedBallSet 𝒳 α) :
    Summable fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1) *
      |(r₁ : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) (u n) -
        (r₂ : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) (u n)| := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    (summable_two_inv_succ_mul' (2 * Real.exp α))
  rw [mul_comm (2 * Real.exp α)]
  exact mul_le_mul_of_nonneg_left (closedBall_eval_sub_abs_le r₁ r₂ (u n)) (by positivity)

private lemma closedBallSeriesDist_self' {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    (u : ℕ → Metric.closedBall (0 : Lp ℝ 1 (domainMeasure 𝒳)) 1) (r : closedBallSet 𝒳 α) :
    closedBallSeriesDist u r r = 0 := (tsum_congr fun _ ↦ by simp).trans tsum_zero

/-- Nonnegativity of `closedBallSeriesDist`. -/
theorem closedBallSeriesDist_nonneg {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    (u : ℕ → Metric.closedBall (0 : Lp ℝ 1 (domainMeasure 𝒳)) 1) (r₁ r₂ : closedBallSet 𝒳 α) :
    0 ≤ closedBallSeriesDist u r₁ r₂ := tsum_nonneg fun _ ↦ by positivity

/-- Symmetry of `closedBallSeriesDist`. -/
theorem closedBallSeriesDist_comm {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    (u : ℕ → Metric.closedBall (0 : Lp ℝ 1 (domainMeasure 𝒳)) 1) (r₁ r₂ : closedBallSet 𝒳 α) :
    closedBallSeriesDist u r₁ r₂ = closedBallSeriesDist u r₂ r₁ :=
  tsum_congr fun _ ↦ by rw [abs_sub_comm]

/-- Triangle inequality for `closedBallSeriesDist`. -/
theorem closedBallSeriesDist_triangle {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    (u : ℕ → Metric.closedBall (0 : Lp ℝ 1 (domainMeasure 𝒳)) 1)
    (r₁ r₂ r₃ : closedBallSet 𝒳 α) :
    closedBallSeriesDist u r₁ r₃ ≤ closedBallSeriesDist u r₁ r₂ + closedBallSeriesDist u r₂ r₃ := by
  have h12 := summable_closedBallSeriesDist' u r₁ r₂
  have h23 := summable_closedBallSeriesDist' u r₂ r₃
  refine ((summable_closedBallSeriesDist' u r₁ r₃).tsum_le_tsum (fun n ↦ ?_)
    (h12.add h23)).trans_eq (h12.tsum_add h23)
  rw [← mul_add]; exact mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (by positivity)

/-- Uniform diameter bound `closedBallSeriesDist u r₁ r₂ ≤ 2 * exp α` on `closedBallSet 𝒳 α`. -/
theorem closedBallSeriesDist_le_two_mul_exp {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    (u : ℕ → Metric.closedBall (0 : Lp ℝ 1 (domainMeasure 𝒳)) 1)
    (r₁ r₂ : closedBallSet 𝒳 α) :
    closedBallSeriesDist u r₁ r₂ ≤ 2 * Real.exp α := by
  have hpow : (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1)) = fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
    ext n; rw [pow_succ, one_div]; ring
  have hsum1 : ∑' n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1) = 1 := by
    rw [hpow, tsum_mul_left, tsum_geometric_two]; ring
  have hmaj : Summable fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1) * (2 * Real.exp α) := by
    simpa [mul_comm] using summable_two_inv_succ_mul' (2 * Real.exp α)
  refine ((summable_closedBallSeriesDist' u r₁ r₂).tsum_le_tsum (fun n ↦
    mul_le_mul_of_nonneg_left (closedBall_eval_sub_abs_le r₁ r₂ (u n)) (by positivity))
    hmaj).trans_eq (by rw [tsum_mul_right, hsum1, one_mul])

/-- Joint continuity of `(r₁, r₂) ↦ closedBallSeriesDist u r₁ r₂`. -/
theorem continuous_closedBallSeriesDist {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    (u : ℕ → Metric.closedBall (0 : Lp ℝ 1 (domainMeasure 𝒳)) 1) :
    Continuous (fun p : closedBallSet 𝒳 α × closedBallSet 𝒳 α ↦
      closedBallSeriesDist u p.1 p.2) := by
  refine continuous_tsum (fun n ↦ ?_) (summable_two_inv_succ_mul' (2 * Real.exp α)) fun n p ↦ ?_
  · have heval : Continuous (fun r : closedBallSet 𝒳 α ↦
        (r : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) (u n)) :=
      (WeakDual.eval_continuous (u n : Lp ℝ 1 (domainMeasure 𝒳))).comp continuous_subtype_val
    exact continuous_const.mul
      (continuous_abs.comp ((heval.comp continuous_fst).sub (heval.comp continuous_snd)))
  · rw [Real.norm_of_nonneg (by positivity), mul_comm (2 * Real.exp α)]
    exact mul_le_mul_of_nonneg_left (closedBall_eval_sub_abs_le p.1 p.2 (u n)) (by positivity)

/-- Weak-* convergence on `closedBallSet 𝒳 α` is equivalent to `closedBallSeriesDist u → 0`. -/
theorem tendsto_iff_tendsto_closedBallSeriesDist {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    (u : ℕ → Metric.closedBall (0 : Lp ℝ 1 (domainMeasure 𝒳)) 1) (hu : DenseRange u)
    {ι : Type*} {l : Filter ι} {r : ι → closedBallSet 𝒳 α} {r₀ : closedBallSet 𝒳 α} :
    Tendsto r l (𝓝 r₀) ↔ Tendsto (fun i ↦ closedBallSeriesDist u (r i) r₀) l (𝓝 0) := by
  constructor
  · intro hr
    have hc := ((continuous_closedBallSeriesDist u).tendsto (r₀, r₀)).comp
      (by rw [nhds_prod_eq]; exact hr.prodMk tendsto_const_nhds)
    have h0 : closedBallSeriesDist u r₀ r₀ = 0 := closedBallSeriesDist_self' u r₀
    rwa [h0] at hc
  · intro hdist; rw [tendsto_closedBallSet_iff_forall_eval_denseSeq 𝒳 α hu]
    intro n; rw [tendsto_iff_dist_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hdist.const_mul ((2 : ℝ) ^ (n + 1))) (fun _ ↦ dist_nonneg) fun i ↦ ?_
    have hterm := (summable_closedBallSeriesDist' u (r i) r₀).le_tsum n (fun _ _ ↦ by positivity)
    rw [Real.dist_eq, show |(r i).1 (u n) - r₀.1 (u n)| =
      (2 : ℝ) ^ (n + 1) * ((2 : ℝ)⁻¹ ^ (n + 1) * |(r i).1 (u n) - r₀.1 (u n)|) by
        rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow, one_mul]]
    exact mul_le_mul_of_nonneg_left hterm (by positivity)

private lemma integrable_norm_toStrongDual_of_closedBallSet {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {f : Ω → closedBallSet 𝒳 α} (hf : Measurable f) :
    IsWeakStarScalarlyMeasurable (fun ω ↦ (f ω : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))) ∧
    Integrable (fun ω ↦ ‖WeakDual.toStrongDual (f ω).1‖) μ := by
  have := separableSpace_lp_domainMeasure 𝒳
  have hf_meas : IsWeakStarScalarlyMeasurable
      (fun ω ↦ (f ω : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))) :=
    measurable_iff_isWeakStarScalarlyMeasurable.mp (continuous_subtype_val.measurable.comp hf)
  exact ⟨hf_meas, Integrable.of_bound hf_meas.measurable_norm_toStrongDual.aestronglyMeasurable
    (Real.exp α) (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]; exact closedBall_toStrongDual_norm_le (f ω))⟩

/-- Any Borel measurable map `f : Ω → closedBallSet 𝒳 α` on a finite measure space is weak-*
scalarly integrable. -/
theorem isWeakStarScalarlyIntegrable_of_closedBallSet {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {f : Ω → closedBallSet 𝒳 α} (hf : Measurable f) :
    IsWeakStarScalarlyIntegrable (fun ω ↦ (f ω : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))) μ :=
  let h := integrable_norm_toStrongDual_of_closedBallSet μ hf
  h.1.isWeakStarScalarlyIntegrable_of_integrable_norm h.2

/-- For sub-probability `μ` and measurable `f : Ω → closedBallSet 𝒳 α`,
`gelfandIntegral μ (Subtype.val ∘ f)` belongs to `closedBallSet 𝒳 α`. -/
theorem gelfandIntegral_mem_closedBallSet {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (hμ : μ Set.univ ≤ 1)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {f : Ω → closedBallSet 𝒳 α} (hf : Measurable f) :
    gelfandIntegral μ (fun ω ↦ (f ω : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))) ∈
      closedBallSet 𝒳 α := by
  have := isFiniteMeasure_of_le_one hμ
  have hnorm_int := (integrable_norm_toStrongDual_of_closedBallSet μ hf).2
  change WeakDual.toStrongDual (gelfandIntegral μ fun ω ↦ (f ω).1) ∈
    Metric.closedBall (0 : StrongDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) (Real.exp α)
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_toStrongDual_gelfandIntegral_le_integral_norm hnorm_int).trans
    (integral_const_le_of_le_one hμ hnorm_int (Real.exp_pos α).le
      fun ω ↦ closedBall_toStrongDual_norm_le (f ω))

/-- Exact finite-sum formula for `gelfandIntegral` of a `SimpleFunc` (`eq: int Id f`). -/
theorem gelfandIntegral_simpleFunc_eq_sum {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (s : SimpleFunc Ω (closedBallSet 𝒳 α)) :
    gelfandIntegral μ (fun ω ↦ (s ω : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))) =
      ∑ c ∈ s.range, (μ.real (s ⁻¹' {c})) • (c : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) := by
  have hs_int : IsWeakStarScalarlyIntegrable (fun ω ↦ (s ω).1) μ := fun φ ↦ by
    simpa only [SimpleFunc.coe_map, Function.comp_def] using
      (s.map fun c : closedBallSet 𝒳 α ↦
        (c : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) φ).integrable_of_isFiniteMeasure (μ := μ)
  apply WeakDual.ext; intro φ; rw [gelfandIntegral_apply hs_int φ]
  have hpt : (fun ω ↦ (s ω).1 φ) =
      fun ω ↦ ∑ c ∈ s.range, (s ⁻¹' {c}).indicator (fun _ ↦ c.1 φ) ω := by
    ext ω; rw [Finset.sum_eq_single (s ω)]
    · simp
    · exact fun c _ hcs ↦ Set.indicator_of_notMem
        (fun h ↦ hcs (Set.mem_singleton_iff.mp h).symm) (fun _ ↦ c.1 φ)
    · exact fun hnot ↦ absurd (s.mem_range_self ω) hnot
  rw [hpt, integral_finsetSum _ fun c _ ↦
    (integrableOn_const (measure_ne_top μ _)).integrable_indicator (s.measurableSet_fiber c)]
  simp only [← WeakDual.eval_apply, map_sum, map_smul]
  exact Finset.sum_congr rfl fun c _ ↦ by
    rw [integral_indicator (s.measurableSet_fiber c), setIntegral_const, smul_eq_mul,
      WeakDual.eval_apply]

/-- Integral contractivity of `closedBallSeriesDist` under Gelfand integration:
`d_*(∫ f₁ dμ, ∫ f₂ dμ) ≤ ∫ d_*(f₁ ω, f₂ ω) dμ(ω)`. -/
theorem closedBallSeriesDist_gelfandIntegral_le_integral {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (hμ : μ Set.univ ≤ 1)
    (u : ℕ → Metric.closedBall (0 : Lp ℝ 1 (domainMeasure 𝒳)) 1)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {f₁ f₂ : Ω → closedBallSet 𝒳 α} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) :
    Integrable (fun ω ↦ closedBallSeriesDist u (f₁ ω) (f₂ ω)) μ ∧
    closedBallSeriesDist u
      ⟨gelfandIntegral μ (fun ω ↦ (f₁ ω).1), gelfandIntegral_mem_closedBallSet hμ hf₁⟩
      ⟨gelfandIntegral μ (fun ω ↦ (f₂ ω).1), gelfandIntegral_mem_closedBallSet hμ hf₂⟩ ≤
      ∫ ω, closedBallSeriesDist u (f₁ ω) (f₂ ω) ∂μ := by
  have := isFiniteMeasure_of_le_one hμ
  have h1 := isWeakStarScalarlyIntegrable_of_closedBallSet μ hf₁
  have h2 := isWeakStarScalarlyIntegrable_of_closedBallSet μ hf₂
  let F : ℕ → Ω → ℝ := fun n ω ↦ (2 : ℝ)⁻¹ ^ (n + 1) * |(f₁ ω).1 (u n) - (f₂ ω).1 (u n)|
  have hF_meas : ∀ n : ℕ, Measurable (F n) := fun n ↦ measurable_const.mul
    (continuous_abs.measurable.comp ((measurable_iff_isWeakStarScalarlyMeasurable.mp
      (continuous_subtype_val.measurable.comp hf₁) (u n)).sub
      (measurable_iff_isWeakStarScalarlyMeasurable.mp
        (continuous_subtype_val.measurable.comp hf₂) (u n))))
  have hF_bd : ∀ (n : ℕ) (ω : Ω), ‖F n ω‖ ≤ (2 : ℝ)⁻¹ ^ (n + 1) * (2 * Real.exp α) := fun n ω ↦ by
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (closedBall_eval_sub_abs_le (f₁ ω) (f₂ ω) (u n)) (by positivity)
  have hF_int : ∀ n : ℕ, Integrable (F n) μ := fun n ↦ Integrable.of_bound
    (hF_meas n).aestronglyMeasurable ((2 : ℝ)⁻¹ ^ (n + 1) * (2 * Real.exp α)) (.of_forall (hF_bd n))
  have hF_sum : Summable fun n : ℕ ↦ ∫ ω, ‖F n ω‖ ∂μ :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ (integral_mono (hF_int n).norm (integrable_const _) (hF_bd n)).trans_eq
        (by simp only [integral_const, smul_eq_mul]; ring))
      (summable_two_inv_succ_mul' ((2 * Real.exp α) * μ.real Set.univ))
  refine ⟨Integrable.of_bound (Measurable.tsum hF_meas).aestronglyMeasurable (2 * Real.exp α)
    (.of_forall fun ω ↦ by
      change ‖closedBallSeriesDist u (f₁ ω) (f₂ ω)‖ ≤ 2 * Real.exp α
      rw [Real.norm_of_nonneg (closedBallSeriesDist_nonneg u (f₁ ω) (f₂ ω))]
      exact closedBallSeriesDist_le_two_mul_exp u (f₁ ω) (f₂ ω)), ?_⟩
  change _ ≤ ∫ ω, ∑' n : ℕ, F n ω ∂μ
  rw [← (hasSum_integral_of_summable_integral_norm hF_int hF_sum).tsum_eq]
  refine (summable_closedBallSeriesDist' u _ _).tsum_le_tsum (fun n ↦ ?_) (hF_sum.congr fun n ↦
    integral_congr_ae (.of_forall fun ω ↦ Real.norm_of_nonneg (by positivity)))
  dsimp only [F]
  rw [gelfandIntegral_apply h1 (u n : Lp ℝ 1 (domainMeasure 𝒳)),
    gelfandIntegral_apply h2 (u n : Lp ℝ 1 (domainMeasure 𝒳)), ← integral_sub (h1 _) (h2 _)]
  exact (mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (by positivity)).trans_eq
    (integral_const_mul _ _).symm

/-- Weak-* Bochner integrability (`def: Bocnher`) for measurable `f : Ω → closedBallSet 𝒳 α`
with respect to a sub-probability measure `μ` (`μ Set.univ ≤ 1`), a dense sequence `u` in the
closed unit ball of `L¹(𝒳)`, and the Borel σ-algebra on `WeakDual`. -/
@[expose] def HasWeakStarBochnerIntegral {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (u : ℕ → Metric.closedBall (0 : Lp ℝ 1 (domainMeasure 𝒳)) 1)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    (f : Ω → closedBallSet 𝒳 α) (b : closedBallSet 𝒳 α) : Prop :=
  μ Set.univ ≤ 1 ∧ Measurable f ∧ DenseRange u ∧
  BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) ∧
  ∃ (s : ℕ → SimpleFunc Ω (closedBallSet 𝒳 α))
    (hb : ∀ n : ℕ, gelfandIntegral μ (fun ω ↦ (s n ω).1) ∈ closedBallSet 𝒳 α),
    (∀ n : ℕ, Integrable (fun ω ↦ closedBallSeriesDist u (f ω) (s n ω)) μ) ∧
    Tendsto (fun n ↦ ∫ ω, closedBallSeriesDist u (f ω) (s n ω) ∂μ) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ closedBallSeriesDist u ⟨gelfandIntegral μ (fun ω ↦ (s n ω).1), hb n⟩ b)
      atTop (𝓝 0)

/-- Definitional unfolding of `HasWeakStarBochnerIntegral`. -/
lemma hasWeakStarBochnerIntegral_def {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (u : ℕ → Metric.closedBall (0 : Lp ℝ 1 (domainMeasure 𝒳)) 1)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    (f : Ω → closedBallSet 𝒳 α) (b : closedBallSet 𝒳 α) :
    HasWeakStarBochnerIntegral μ u f b = (μ Set.univ ≤ 1 ∧ Measurable f ∧ DenseRange u ∧
      BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) ∧
      ∃ (s : ℕ → SimpleFunc Ω (closedBallSet 𝒳 α))
        (hb : ∀ n : ℕ, gelfandIntegral μ (fun ω ↦ (s n ω).1) ∈ closedBallSet 𝒳 α),
        (∀ n : ℕ, Integrable (fun ω ↦ closedBallSeriesDist u (f ω) (s n ω)) μ) ∧
        Tendsto (fun n ↦ ∫ ω, closedBallSeriesDist u (f ω) (s n ω) ∂μ) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ closedBallSeriesDist u ⟨gelfandIntegral μ (fun ω ↦ (s n ω).1), hb n⟩ b)
          atTop (𝓝 0)) := rfl

/-- Characterization of `HasWeakStarBochnerIntegral`. -/
lemma hasWeakStarBochnerIntegral_iff {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {u : ℕ → Metric.closedBall (0 : Lp ℝ 1 (domainMeasure 𝒳)) 1}
    {f : Ω → closedBallSet 𝒳 α} {b : closedBallSet 𝒳 α} :
    HasWeakStarBochnerIntegral μ u f b ↔ μ Set.univ ≤ 1 ∧ Measurable f ∧ DenseRange u ∧
      BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) ∧
      ∃ (s : ℕ → SimpleFunc Ω (closedBallSet 𝒳 α))
        (hb : ∀ n : ℕ, gelfandIntegral μ (fun ω ↦ (s n ω).1) ∈ closedBallSet 𝒳 α),
        (∀ n : ℕ, Integrable (fun ω ↦ closedBallSeriesDist u (f ω) (s n ω)) μ) ∧
        Tendsto (fun n ↦ ∫ ω, closedBallSeriesDist u (f ω) (s n ω) ∂μ) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ closedBallSeriesDist u ⟨gelfandIntegral μ (fun ω ↦ (s n ω).1), hb n⟩ b)
          atTop (𝓝 0) := Iff.rfl

/-- Well-definedness of the weak-* Bochner integral: whenever `HasWeakStarBochnerIntegral μ u f b`,
`b` equals `gelfandIntegral μ (Subtype.val ∘ f)`. -/
theorem HasWeakStarBochnerIntegral.eq_gelfandIntegral {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u : ℕ → Metric.closedBall (0 : Lp ℝ 1 (domainMeasure 𝒳)) 1}
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {f : Ω → closedBallSet 𝒳 α} {b : closedBallSet 𝒳 α}
    (h : HasWeakStarBochnerIntegral μ u f b) :
    (b : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) =
      gelfandIntegral μ (fun ω ↦ (f ω : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))) := by
  rcases h with ⟨hμ, hf, hu, hB, s, hb, _, hs_int, hs_lim⟩
  let g : closedBallSet 𝒳 α :=
    ⟨gelfandIntegral μ (fun ω ↦ (f ω).1), gelfandIntegral_mem_closedBallSet hμ hf⟩
  have hdist_lim : Tendsto (fun n ↦ closedBallSeriesDist u
      ⟨gelfandIntegral μ (fun ω ↦ (s n ω).1), hb n⟩ g) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs_int
      (fun _ ↦ closedBallSeriesDist_nonneg u _ g) fun n ↦ by
        rw [closedBallSeriesDist_comm]
        exact (closedBallSeriesDist_gelfandIntegral_le_integral hμ u hf (s n).measurable).2
  exact congrArg Subtype.val (tendsto_nhds_unique
    ((tendsto_iff_tendsto_closedBallSeriesDist u hu).mpr hs_lim)
    ((tendsto_iff_tendsto_closedBallSeriesDist u hu).mpr hdist_lim))

/-- Interchange with continuous linear functionals (`\eqref{eq: prop Bochner}`). -/
theorem HasWeakStarBochnerIntegral.map_continuousLinear {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u : ℕ → Metric.closedBall (0 : Lp ℝ 1 (domainMeasure 𝒳)) 1}
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {f : Ω → closedBallSet 𝒳 α} {b : closedBallSet 𝒳 α}
    (h : HasWeakStarBochnerIntegral μ u f b)
    (T : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)) →L[ℝ] ℝ) :
    T (b : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) = ∫ ω, T (f ω).1 ∂μ := by
  have := isFiniteMeasure_of_le_one h.1
  obtain ⟨φ, rfl⟩ := WeakDual.exists_eq_eval T
  rw [h.eq_gelfandIntegral, WeakDual.eval_apply,
    gelfandIntegral_apply (isWeakStarScalarlyIntegrable_of_closedBallSet μ h.2.1) φ]; rfl

/-- Disjoint cell `B_n` of radius `r > 0` around `f₀ n` in `closedBallSet 𝒳 α` (`L3706-3711`). -/
@[expose] def weakStarSimpleApproxCell {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    (u : ℕ → Metric.closedBall (0 : Lp ℝ 1 (domainMeasure 𝒳)) 1)
    (f₀ : ℕ → closedBallSet 𝒳 α) (r : ℝ) (n : ℕ) : Set (closedBallSet 𝒳 α) :=
  { g | closedBallSeriesDist u g (f₀ n) < r } \
    ⋃ j ∈ Finset.range n, { g | closedBallSeriesDist u g (f₀ j) < r }

private lemma isOpen_ball_closedBallSeriesDist {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    {α : ℝ} (u : ℕ → Metric.closedBall (0 : Lp ℝ 1 (domainMeasure 𝒳)) 1)
    (c : closedBallSet 𝒳 α) (r : ℝ) :
    IsOpen { g : closedBallSet 𝒳 α | closedBallSeriesDist u g c < r } :=
  isOpen_Iio.preimage
    ((continuous_closedBallSeriesDist u).comp (continuous_id.prodMk continuous_const))

/-- Each partition cell `weakStarSimpleApproxCell u f₀ r n` is Borel measurable. -/
theorem measurableSet_weakStarSimpleApproxCell {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    {α : ℝ} (u : ℕ → Metric.closedBall (0 : Lp ℝ 1 (domainMeasure 𝒳)) 1)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    (f₀ : ℕ → closedBallSet 𝒳 α) (r : ℝ) (n : ℕ) :
    MeasurableSet (weakStarSimpleApproxCell u f₀ r n) :=
  (isOpen_ball_closedBallSeriesDist u (f₀ n) r).measurableSet.diff
    (MeasurableSet.biUnion (Finset.range n).countable_toSet fun j _ ↦
      (isOpen_ball_closedBallSeriesDist u (f₀ j) r).measurableSet)

/-- The partition cells `weakStarSimpleApproxCell u f₀ r n` are pairwise disjoint. -/
theorem pairwiseDisjoint_weakStarSimpleApproxCell {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    {α : ℝ} (u : ℕ → Metric.closedBall (0 : Lp ℝ 1 (domainMeasure 𝒳)) 1)
    (f₀ : ℕ → closedBallSet 𝒳 α) (r : ℝ) :
    Pairwise (Function.onFun Disjoint (weakStarSimpleApproxCell u f₀ r)) := by
  intro i j hij; wlog hlt : i < j
  · exact (this u f₀ r hij.symm (hij.lt_or_gt.resolve_left hlt)).symm
  rw [Function.onFun, Set.disjoint_left]
  exact fun _ hgi hgj ↦ hgj.2 (Set.mem_biUnion (Finset.mem_range.mpr hlt) hgi.1)

private lemma exists_index_closedBallSeriesDist_lt {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    {α : ℝ} (u : ℕ → Metric.closedBall (0 : Lp ℝ 1 (domainMeasure 𝒳)) 1)
    (f₀ : ℕ → closedBallSet 𝒳 α) (hf₀ : DenseRange f₀) {r : ℝ} (hr : 0 < r)
    (g : closedBallSet 𝒳 α) : ∃ n : ℕ, closedBallSeriesDist u g (f₀ n) < r := by
  obtain ⟨n, hn⟩ := hf₀.exists_mem_open (isOpen_ball_closedBallSeriesDist u g r)
    ⟨g, by change closedBallSeriesDist u g g < r; rw [closedBallSeriesDist_self' u g]; exact hr⟩
  exact ⟨n, by rw [closedBallSeriesDist_comm]; exact hn⟩

/-- For dense `f₀` and `r > 0`, cells vanish beyond a finite threshold `N` (`L3714-3715`). -/
theorem exists_nat_weakStarSimpleApproxCell_eq_empty {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    (u : ℕ → Metric.closedBall (0 : Lp ℝ 1 (domainMeasure 𝒳)) 1)
    (f₀ : ℕ → closedBallSet 𝒳 α) (hf₀ : DenseRange f₀) {r : ℝ} (hr : 0 < r) :
    ∃ N : ℕ, ∀ n ≥ N, weakStarSimpleApproxCell u f₀ r n = ∅ := by
  obtain ⟨S, hS⟩ := (compactSpace_closedBallSet 𝒳 α).isCompact_univ.elim_finite_subcover
    (fun n : ℕ ↦ { g : closedBallSet 𝒳 α | closedBallSeriesDist u g (f₀ n) < r })
    (fun n ↦ isOpen_ball_closedBallSeriesDist u (f₀ n) r)
    fun g _ ↦ Set.mem_iUnion.mpr (exists_index_closedBallSeriesDist_lt u f₀ hf₀ hr g)
  refine ⟨S.sup id + 1, fun n hn ↦ Set.eq_empty_iff_forall_notMem.mpr fun g hg ↦ ?_⟩
  obtain ⟨j, hjS, hgj⟩ := Set.mem_iUnion₂.mp (hS (Set.mem_univ g))
  exact hg.2 (Set.mem_biUnion (Finset.mem_range.mpr
    (Nat.lt_of_le_of_lt (Finset.le_sup (f := id) hjS) (by omega))) hgj)

/-- Compact-partition simple function approximation `I_d(r)` on `closedBallSet 𝒳 α` (`eq: Id f`). -/
noncomputable def weakStarSimpleApprox {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    (u : ℕ → Metric.closedBall (0 : Lp ℝ 1 (domainMeasure 𝒳)) 1)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    (f₀ : ℕ → closedBallSet 𝒳 α) (hf₀ : DenseRange f₀) {r : ℝ} (hr : 0 < r) :
    SimpleFunc (closedBallSet 𝒳 α) (closedBallSet 𝒳 α) := by
  classical
  let idx : closedBallSet 𝒳 α → ℕ :=
    fun g ↦ Nat.find (exists_index_closedBallSeriesDist_lt u f₀ hf₀ hr g)
  have hidx_mem : ∀ g n, idx g = n ↔ g ∈ weakStarSimpleApproxCell u f₀ r n := fun g n ↦ by
    dsimp only [idx, weakStarSimpleApproxCell]
    rw [Nat.find_eq_iff]; simp only [Set.mem_sdiff, Set.mem_iUnion, Finset.mem_range, not_exists]
    rfl
  have hidx_meas : ∀ n : ℕ, MeasurableSet (idx ⁻¹' {n}) := fun n ↦ by
    rw [show idx ⁻¹' {n} = weakStarSimpleApproxCell u f₀ r n from Set.ext (hidx_mem · n)]
    exact measurableSet_weakStarSimpleApproxCell u f₀ r n
  have hidx_fin : (Set.range idx).Finite := by
    obtain ⟨N, hN⟩ := exists_nat_weakStarSimpleApproxCell_eq_empty u f₀ hf₀ hr
    refine (Finset.range N).finite_toSet.subset ?_
    rintro n ⟨g, rfl⟩; rw [Finset.mem_coe, Finset.mem_range]; by_contra hge
    have hmem := (hidx_mem g (idx g)).mp rfl
    rw [hN (idx g) (Nat.le_of_not_lt hge)] at hmem; exact hmem
  exact (SimpleFunc.mk idx hidx_meas hidx_fin).map f₀

/-- On the `n`-th partition cell `B_n`, `weakStarSimpleApprox` takes the value `f₀ n`. -/
theorem weakStarSimpleApprox_apply_of_mem_cell {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    {α : ℝ} (u : ℕ → Metric.closedBall (0 : Lp ℝ 1 (domainMeasure 𝒳)) 1)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    (f₀ : ℕ → closedBallSet 𝒳 α) (hf₀ : DenseRange f₀) {r : ℝ} (hr : 0 < r)
    {g : closedBallSet 𝒳 α} {n : ℕ} (hg : g ∈ weakStarSimpleApproxCell u f₀ r n) :
    weakStarSimpleApprox u f₀ hf₀ hr g = f₀ n := by
  classical
  change f₀ (Nat.find (exists_index_closedBallSeriesDist_lt u f₀ hf₀ hr g)) = f₀ n
  rw [(Nat.find_eq_iff _).mpr
    ⟨hg.1, fun j hj hlt ↦ hg.2 (Set.mem_biUnion (Finset.mem_range.mpr hj) hlt)⟩]

/-- Pointwise metric error bound `d_*(I_d(r)(g), g) < r` (`L3724`). -/
theorem closedBallSeriesDist_weakStarSimpleApprox_lt {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    (u : ℕ → Metric.closedBall (0 : Lp ℝ 1 (domainMeasure 𝒳)) 1)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    (f₀ : ℕ → closedBallSet 𝒳 α) (hf₀ : DenseRange f₀) {r : ℝ} (hr : 0 < r)
    (g : closedBallSet 𝒳 α) :
    closedBallSeriesDist u (weakStarSimpleApprox u f₀ hf₀ hr g) g < r := by
  classical
  change closedBallSeriesDist u
    (f₀ (Nat.find (exists_index_closedBallSeriesDist_lt u f₀ hf₀ hr g))) g < r
  rw [closedBallSeriesDist_comm]
  exact Nat.find_spec (exists_index_closedBallSeriesDist_lt u f₀ hf₀ hr g)

/-- Remark `rk: Cauchy` pointwise bound (`L3745`): `d_*(I_d^{(M)}(g), I_d^{(M+H)}(g)) ≤ 2 / M`. -/
theorem closedBallSeriesDist_weakStarSimpleApprox_cauchy {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    (u : ℕ → Metric.closedBall (0 : Lp ℝ 1 (domainMeasure 𝒳)) 1)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    (f₀ : ℕ → closedBallSet 𝒳 α) (hf₀ : DenseRange f₀) {M : ℕ} (hM : 1 ≤ M) (H : ℕ)
    (g : closedBallSet 𝒳 α) :
    closedBallSeriesDist u
      (weakStarSimpleApprox u f₀ hf₀ (by positivity : (0 : ℝ) < 1 / (M : ℝ)) g)
      (weakStarSimpleApprox u f₀ hf₀ (by positivity : (0 : ℝ) < 1 / ((M + H : ℕ) : ℝ)) g) ≤
      2 / (M : ℝ) := by
  have h1 := closedBallSeriesDist_weakStarSimpleApprox_lt u f₀ hf₀
    (by positivity : (0 : ℝ) < 1 / (M : ℝ)) g
  have h2 := closedBallSeriesDist_weakStarSimpleApprox_lt u f₀ hf₀
    (by positivity : (0 : ℝ) < 1 / ((M + H : ℕ) : ℝ)) g
  rw [closedBallSeriesDist_comm] at h2
  have hMH : (1 : ℝ) / ((M + H : ℕ) : ℝ) ≤ 1 / (M : ℝ) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.le_add_right M H)
  exact (closedBallSeriesDist_triangle u _ g _).trans
    ((add_le_add h1.le (h2.le.trans hMH)).trans_eq (by ring))

/-- `rk: Cauchy` integral bound (`L3749`): `d_*(∫ I_d^{(M)}(f) dμ, ∫ I_d^{(M+H)}(f) dμ) ≤ 2/M`. -/
theorem closedBallSeriesDist_gelfandIntegral_weakStarSimpleApprox_cauchy {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (hμ : μ Set.univ ≤ 1)
    (u : ℕ → Metric.closedBall (0 : Lp ℝ 1 (domainMeasure 𝒳)) 1)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    (f₀ : ℕ → closedBallSet 𝒳 α) (hf₀ : DenseRange f₀) {f : Ω → closedBallSet 𝒳 α}
    (hf : Measurable f) {M : ℕ} (hM : 1 ≤ M) (H : ℕ) :
    let s₁ := (weakStarSimpleApprox u f₀ hf₀ (by positivity : (0 : ℝ) < 1 / (M : ℝ))).comp f hf
    let s₂ := (weakStarSimpleApprox u f₀ hf₀
      (by positivity : (0 : ℝ) < 1 / ((M + H : ℕ) : ℝ))).comp f hf
    closedBallSeriesDist u
      ⟨gelfandIntegral μ (fun ω ↦ (s₁ ω).1), gelfandIntegral_mem_closedBallSet hμ s₁.measurable⟩
      ⟨gelfandIntegral μ (fun ω ↦ (s₂ ω).1), gelfandIntegral_mem_closedBallSet hμ s₂.measurable⟩ ≤
      2 / (M : ℝ) := by
  intro s₁ s₂
  have hle := closedBallSeriesDist_gelfandIntegral_le_integral hμ u s₁.measurable s₂.measurable
  exact hle.2.trans (integral_const_le_of_le_one hμ hle.1 (by positivity) fun ω ↦
    closedBallSeriesDist_weakStarSimpleApprox_cauchy u f₀ hf₀ hM H (f ω))

/-- Eq. `\eqref{eq : approx Bochner d star}` (`L3753`): `d_*(∫ I_d^{(M)}(f) dμ, ∫ f dμ) ≤ 2/M`. -/
theorem closedBallSeriesDist_gelfandIntegral_weakStarSimpleApprox_le {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (hμ : μ Set.univ ≤ 1)
    (u : ℕ → Metric.closedBall (0 : Lp ℝ 1 (domainMeasure 𝒳)) 1)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    (f₀ : ℕ → closedBallSet 𝒳 α) (hf₀ : DenseRange f₀) {f : Ω → closedBallSet 𝒳 α}
    (hf : Measurable f) {M : ℕ} (hM : 1 ≤ M) :
    let s := (weakStarSimpleApprox u f₀ hf₀ (by positivity : (0 : ℝ) < 1 / (M : ℝ))).comp f hf
    closedBallSeriesDist u
      ⟨gelfandIntegral μ (fun ω ↦ (s ω).1), gelfandIntegral_mem_closedBallSet hμ s.measurable⟩
      ⟨gelfandIntegral μ (fun ω ↦ (f ω).1), gelfandIntegral_mem_closedBallSet hμ hf⟩ ≤
      2 / (M : ℝ) := by
  intro s
  have hle := closedBallSeriesDist_gelfandIntegral_le_integral hμ u s.measurable hf
  exact hle.2.trans (integral_const_le_of_le_one hμ hle.1 (by positivity) fun ω ↦
    (closedBallSeriesDist_weakStarSimpleApprox_lt u f₀ hf₀
      (by positivity : (0 : ℝ) < 1 / (M : ℝ)) (f ω)).le.trans (by gcongr; norm_num))

/-- Sub-probability measurable `f : Ω → closedBallSet 𝒳 α` has weak-* Bochner integral. -/
theorem hasWeakStarBochnerIntegral_of_subprobability {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (hμ : μ Set.univ ≤ 1)
    (u : ℕ → Metric.closedBall (0 : Lp ℝ 1 (domainMeasure 𝒳)) 1) (hu : DenseRange u)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {f : Ω → closedBallSet 𝒳 α} (hf : Measurable f) :
    HasWeakStarBochnerIntegral μ u f
      ⟨gelfandIntegral μ (fun ω ↦ (f ω).1), gelfandIntegral_mem_closedBallSet hμ hf⟩ := by
  have := separableSpace_closedBallSet 𝒳 α
  have : Nonempty (closedBallSet 𝒳 α) := ⟨⟨0, by simp [closedBallSet_def, (Real.exp_pos α).le]⟩⟩
  let f₀ := denseSeq (closedBallSet 𝒳 α)
  have hf₀ : DenseRange f₀ := denseRange_denseSeq (closedBallSet 𝒳 α)
  let s : ℕ → SimpleFunc Ω (closedBallSet 𝒳 α) := fun n ↦
    (weakStarSimpleApprox u f₀ hf₀ (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))).comp f hf
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h2 : Tendsto (fun n : ℕ ↦ (2 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  have hs_int : ∀ n : ℕ, Integrable (fun ω ↦ closedBallSeriesDist u (f ω) (s n ω)) μ := fun n ↦
    (closedBallSeriesDist_gelfandIntegral_le_integral hμ u (s n).measurable hf).1.congr
      (.of_forall fun _ ↦ closedBallSeriesDist_comm u _ _)
  refine ⟨hμ, hf, hu, inferInstance, s,
    fun n ↦ gelfandIntegral_mem_closedBallSet hμ (s n).measurable,
    hs_int, ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
      (fun _ ↦ integral_nonneg fun _ ↦ closedBallSeriesDist_nonneg u _ _) fun n ↦ ?_
    rw [show (fun ω ↦ closedBallSeriesDist u (f ω) (s n ω)) =
      fun ω ↦ closedBallSeriesDist u (s n ω) (f ω) from
        funext fun _ ↦ closedBallSeriesDist_comm u _ _]
    exact integral_const_le_of_le_one hμ (hs_int n |>.congr (.of_forall fun _ ↦
      closedBallSeriesDist_comm u _ _)) (by positivity) fun ω ↦
      (closedBallSeriesDist_weakStarSimpleApprox_lt u f₀ hf₀
        (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)) (f ω)).le
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
      (fun _ ↦ closedBallSeriesDist_nonneg u _ _) fun n ↦ ?_
    simpa [s] using closedBallSeriesDist_gelfandIntegral_weakStarSimpleApprox_le
      hμ u f₀ hf₀ hf (M := n + 1) (by omega)

/-- Lemma `l: Bochner`: on `closedBallSet 𝒳 α`, `id` is weak-* Bochner integrable. -/
theorem hasWeakStarBochnerIntegral_id {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {μ : Measure (closedBallSet 𝒳 α)} (hμ : μ Set.univ ≤ 1)
    {u : ℕ → Metric.closedBall (0 : Lp ℝ 1 (domainMeasure 𝒳)) 1} (hu : DenseRange u) :
    HasWeakStarBochnerIntegral μ u id
      ⟨gelfandIntegral μ (fun r : closedBallSet 𝒳 α ↦ r.1),
        gelfandIntegral_mem_closedBallSet hμ measurable_id⟩ :=
  hasWeakStarBochnerIntegral_of_subprobability hμ u hu measurable_id

/-- Equivalence between `HasWeakStarBochnerIntegral` and `gelfandIntegral` equality. -/
theorem hasWeakStarBochnerIntegral_iff_eq_gelfandIntegral {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (hμ : μ Set.univ ≤ 1)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {u : ℕ → Metric.closedBall (0 : Lp ℝ 1 (domainMeasure 𝒳)) 1} (hu : DenseRange u)
    {f : Ω → closedBallSet 𝒳 α} (hf : Measurable f) (b : closedBallSet 𝒳 α) :
    HasWeakStarBochnerIntegral μ u f b ↔
      (b : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) =
        gelfandIntegral μ (fun ω ↦ (f ω : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))) := by
  refine ⟨fun h ↦ h.eq_gelfandIntegral, fun h ↦ ?_⟩
  rw [show b = ⟨gelfandIntegral μ (fun ω ↦ (f ω).1), gelfandIntegral_mem_closedBallSet hμ hf⟩ from
    Subtype.ext h]
  exact hasWeakStarBochnerIntegral_of_subprobability hμ u hu hf

/-- Non-collapse guard: a constant zero sequence `u ≡ 0` cannot witness
`HasWeakStarBochnerIntegral` on any nontrivial `L¹(𝒳)`. -/
theorem not_hasWeakStarBochnerIntegral_zero {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    {α : ℝ} [Nontrivial (Lp ℝ 1 (domainMeasure 𝒳))] {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    (f : Ω → closedBallSet 𝒳 α) (b : closedBallSet 𝒳 α) :
    ¬ HasWeakStarBochnerIntegral μ (fun _ ↦ ⟨0, by simp⟩) f b := by
  rintro ⟨_, _, hu, _, _⟩
  obtain ⟨r, hr0⟩ := exists_ne (0 : Lp ℝ 1 (domainMeasure 𝒳))
  have hrpos : 0 < ‖r‖ := norm_pos_iff.mpr hr0
  have hnorm : ‖(1 / (2 * ‖r‖)) • r‖ = 1 / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp [hrpos.ne']
  obtain ⟨_, hn⟩ := Metric.denseRange_iff.mp hu ⟨(1 / (2 * ‖r‖)) • r, by
    rw [mem_closedBall_zero_iff, hnorm]; norm_num⟩ (1 / 4) (by norm_num)
  have hlt : dist ((1 / (2 * ‖r‖)) • r) 0 < 1 / 4 := by simpa [Subtype.dist_eq] using hn
  rw [dist_zero_right, hnorm] at hlt; norm_num at hlt

end WeakStarBochner

/-! ### 3. Point Evaluation Operator `evalOp` and Proposition 6 (`p: evaluation`) -/

section PointEvaluation

/-- Point evaluation operator `e_x(r)` (`eq : def evaluation operator`). -/
@[expose] noncomputable def evalOp {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d)))
    (r : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Filter.limsup (fun ε : ℝ ↦ (volume.real (Metric.ball x ε))⁻¹ *
    ∫ y in Metric.ball x ε ∩ 𝒳, ofLpWeakDual 𝒳 r y ∂volume) (𝓝[>] 0)

/-- Function-level definitional unfolding of `evalOp`. -/
lemma evalOp_def {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d)))
    (r : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) :
    evalOp 𝒳 r = fun x ↦ Filter.limsup (fun ε : ℝ ↦ (volume.real (Metric.ball x ε))⁻¹ *
      ∫ y in Metric.ball x ε ∩ 𝒳, ofLpWeakDual 𝒳 r y ∂volume) (𝓝[>] 0) := rfl

/-- Pointwise definitional unfolding of `evalOp`. -/
lemma evalOp_apply {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d)))
    (r : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) (x : EuclideanSpace ℝ (Fin d)) :
    evalOp 𝒳 r x = Filter.limsup (fun ε : ℝ ↦ (volume.real (Metric.ball x ε))⁻¹ *
      ∫ y in Metric.ball x ε ∩ 𝒳, ofLpWeakDual 𝒳 r y ∂volume) (𝓝[>] 0) := rfl

/-- Sequence approximation `u_n(r, x)` (`eq : def approx of evaluation`) at scale `1 / (n + 1)`. -/
@[expose] noncomputable def evalApprox {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d)))
    (r : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (volume.real (Metric.ball x (1 / ((n : ℝ) + 1))))⁻¹ *
    ∫ y in Metric.ball x (1 / ((n : ℝ) + 1)) ∩ 𝒳, ofLpWeakDual 𝒳 r y ∂volume

/-- Definitional unfolding of `evalApprox`. -/
lemma evalApprox_def {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d)))
    (r : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    evalApprox 𝒳 r n x = (volume.real (Metric.ball x (1 / ((n : ℝ) + 1))))⁻¹ *
      ∫ y in Metric.ball x (1 / ((n : ℝ) + 1)) ∩ 𝒳, ofLpWeakDual 𝒳 r y ∂volume := rfl

private lemma ae_abs_ofLpWeakDual_le_norm {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d)))
    (r : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) :
    ∀ᵐ y ∂(domainMeasure 𝒳), |ofLpWeakDual 𝒳 r y| ≤ ‖ofLpWeakDual 𝒳 r‖ :=
  (Lp.ae_norm_le_norm_top (ofLpWeakDual 𝒳 r)).mono fun _ hy ↦ by simpa [Real.norm_eq_abs] using hy

private lemma integrableOn_ofLpWeakDual_inter {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d)))
    (r : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) (x : EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    IntegrableOn (ofLpWeakDual 𝒳 r) (Metric.ball x ε ∩ 𝒳) volume := by
  have : IsFiniteMeasure (volume.restrict (Metric.ball x ε ∩ 𝒳)) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact (measure_mono inter_subset_left).trans_lt measure_ball_lt_top⟩
  exact (((Lp.memLp (ofLpWeakDual 𝒳 r)).mono_measure (Measure.restrict_mono inter_subset_right
    le_rfl)).mono_exponent (by simp : (1 : ℝ≥0∞) ≤ ∞)).integrable (by simp)

private lemma setIntegral_abs_le_of_ae_bound {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    (r : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) {C : ℝ}
    (hbdd : ∀ᵐ y ∂(domainMeasure 𝒳), |ofLpWeakDual 𝒳 r y| ≤ C)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : S ⊆ 𝒳) (hfin : volume S < ∞)
    (hint : IntegrableOn (ofLpWeakDual 𝒳 r) S volume) :
    |∫ y in S, ofLpWeakDual 𝒳 r y ∂volume| ≤ C * volume.real S :=
  abs_integral_le_integral_abs.trans ((integral_mono_ae hint.abs (integrableOn_const hfin.ne)
    (ae_mono (Measure.restrict_mono hS le_rfl) hbdd)).trans_eq (by simp [mul_comm]))

private lemma ballAvg_abs_le_norm {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d)))
    (r : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) (x : EuclideanSpace ℝ (Fin d))
    {ε : ℝ} (hε : 0 < ε) :
    |(volume.real (Metric.ball x ε))⁻¹ *
      ∫ y in Metric.ball x ε ∩ 𝒳, ofLpWeakDual 𝒳 r y ∂volume| ≤ ‖ofLpWeakDual 𝒳 r‖ := by
  have hpos : 0 < volume.real (Metric.ball x ε) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume x hε).ne' measure_ball_lt_top.ne
  have hle_int := (setIntegral_abs_le_of_ae_bound r (ae_abs_ofLpWeakDual_le_norm 𝒳 r)
    inter_subset_right ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top)
    (integrableOn_ofLpWeakDual_inter 𝒳 r x ε)).trans (mul_le_mul_of_nonneg_left
      (measureReal_mono inter_subset_left measure_ball_lt_top.ne) (norm_nonneg _))
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hpos.le)]
  exact (mul_le_mul_of_nonneg_left hle_int (inv_nonneg.mpr hpos.le)).trans_eq
    (by field_simp [hpos.ne'])

private lemma isBoundedUnder_le_ballAvg {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d)))
    (r : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) (x : EuclideanSpace ℝ (Fin d)) :
    IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ)) (fun ε : ℝ ↦ (volume.real (Metric.ball x ε))⁻¹ *
      ∫ y in Metric.ball x ε ∩ 𝒳, ofLpWeakDual 𝒳 r y ∂volume) :=
  ⟨‖ofLpWeakDual 𝒳 r‖, eventually_nhdsWithin_iff.mpr (.of_forall fun _ hε ↦
    (le_abs_self _).trans (ballAvg_abs_le_norm 𝒳 r x hε))⟩

private lemma isCoboundedUnder_le_ballAvg {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d)))
    (r : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) (x : EuclideanSpace ℝ (Fin d)) :
    IsCoboundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ)) (fun ε : ℝ ↦ (volume.real (Metric.ball x ε))⁻¹ *
      ∫ y in Metric.ball x ε ∩ 𝒳, ofLpWeakDual 𝒳 r y ∂volume) :=
  IsBoundedUnder.isCoboundedUnder_le ⟨-‖ofLpWeakDual 𝒳 r‖, eventually_nhdsWithin_iff.mpr
    (.of_forall fun _ hε ↦ (abs_le.mp (ballAvg_abs_le_norm 𝒳 r x hε)).1)⟩

private lemma isBoundedUnder_le_evalApprox {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d)))
    (r : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) (x : EuclideanSpace ℝ (Fin d)) :
    IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ evalApprox 𝒳 r n x) :=
  isBoundedUnder_of ⟨‖ofLpWeakDual 𝒳 r‖, fun _ ↦
    (le_abs_self _).trans (ballAvg_abs_le_norm 𝒳 r x (by positivity))⟩

private lemma isBoundedUnder_ge_evalApprox {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d)))
    (r : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) (x : EuclideanSpace ℝ (Fin d)) :
    IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ ↦ evalApprox 𝒳 r n x) :=
  isBoundedUnder_of ⟨-‖ofLpWeakDual 𝒳 r‖, fun _ ↦
    (abs_le.mp (ballAvg_abs_le_norm 𝒳 r x (by positivity))).1⟩

/-- Pointwise bound `|evalOp 𝒳 r x| ≤ ‖ofLpWeakDual 𝒳 r‖` everywhere on `ℝ^d`. -/
theorem abs_evalOp_le_norm {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d)))
    (r : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) (x : EuclideanSpace ℝ (Fin d)) :
    |evalOp 𝒳 r x| ≤ ‖ofLpWeakDual 𝒳 r‖ := by
  have : NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  exact abs_le.mpr
    ⟨le_limsup_of_frequently_le (eventually_nhdsWithin_iff.mpr (.of_forall fun _ hε ↦
      (abs_le.mp (ballAvg_abs_le_norm 𝒳 r x hε)).1)).frequently (isBoundedUnder_le_ballAvg 𝒳 r x),
     limsup_le_of_le (isCoboundedUnder_le_ballAvg 𝒳 r x) (eventually_nhdsWithin_iff.mpr
      (.of_forall fun _ hε ↦ (abs_le.mp (ballAvg_abs_le_norm 𝒳 r x hε)).2))⟩

/-- Uniform essential bound `|evalOp 𝒳 r x| ≤ exp α` whenever `r ∈ closedBallSet 𝒳 α`. -/
theorem abs_evalOp_le_exp {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    {r : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))} (hr : r ∈ closedBallSet 𝒳 α)
    (x : EuclideanSpace ℝ (Fin d)) : |evalOp 𝒳 r x| ≤ Real.exp α :=
  (abs_evalOp_le_norm 𝒳 r x).trans (Lp.norm_top_le_of_ae_bound (Real.exp_pos α).le
    (by filter_upwards [mem_closedBallSet_iff.mp hr] with y hy; rwa [Real.norm_eq_abs]))

/-- On an open domain `𝒳`, if `r ∈ hyperrectSet 𝒳 α`, then `evalOp 𝒳 r x ∈ [1, exp α]` for
every `x ∈ 𝒳`. -/
theorem evalOp_mem_Icc_of_mem_hyperrectSet {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    (h𝒳 : IsOpen 𝒳) {α : ℝ} {r : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))}
    (hr : r ∈ hyperrectSet 𝒳 α) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ 𝒳) :
    1 ≤ evalOp 𝒳 r x ∧ evalOp 𝒳 r x ≤ Real.exp α := by
  have : NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp h𝒳 x hx
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      1 ≤ (volume.real (Metric.ball x ε))⁻¹ *
        ∫ y in Metric.ball x ε ∩ 𝒳, ofLpWeakDual 𝒳 r y ∂volume ∧
      (volume.real (Metric.ball x ε))⁻¹ *
        ∫ y in Metric.ball x ε ∩ 𝒳, ofLpWeakDual 𝒳 r y ∂volume ≤ Real.exp α := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε ⟨hε_pos, hε_lt⟩
    have hball_sub : Metric.ball x ε ⊆ 𝒳 := (Metric.ball_subset_ball hε_lt.le).trans hsub
    have hpos : 0 < volume.real (Metric.ball x ε) :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume x hε_pos).ne' measure_ball_lt_top.ne
    have hint : IntegrableOn (ofLpWeakDual 𝒳 r) (Metric.ball x ε) volume := by
      simpa [inter_eq_left.mpr hball_sub] using integrableOn_ofLpWeakDual_inter 𝒳 r x ε
    have hae : ∀ᵐ y ∂(volume.restrict (Metric.ball x ε)),
        1 ≤ ofLpWeakDual 𝒳 r y ∧ ofLpWeakDual 𝒳 r y ≤ Real.exp α :=
      ae_mono (Measure.restrict_mono hball_sub le_rfl) hr
    have h1 : volume.real (Metric.ball x ε) ≤ ∫ y in Metric.ball x ε, ofLpWeakDual 𝒳 r y ∂volume :=
      (by simp : volume.real (Metric.ball x ε) = ∫ _ in Metric.ball x ε, (1 : ℝ) ∂volume).trans_le
        (integral_mono_ae (integrableOn_const measure_ball_lt_top.ne) hint (hae.mono fun _ h ↦ h.1))
    have h2 : ∫ y in Metric.ball x ε, ofLpWeakDual 𝒳 r y ∂volume ≤
        Real.exp α * volume.real (Metric.ball x ε) :=
      (integral_mono_ae hint (integrableOn_const measure_ball_lt_top.ne)
        (hae.mono fun _ h ↦ h.2)).trans_eq (by simp [mul_comm])
    rw [inter_eq_left.mpr hball_sub]
    refine ⟨(by field_simp [hpos.ne'] : (1 : ℝ) = (volume.real (Metric.ball x ε))⁻¹ *
        volume.real (Metric.ball x ε)).trans_le (mul_le_mul_of_nonneg_left h1 (by positivity)),
      (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by field_simp [hpos.ne'])⟩
  exact ⟨le_limsup_of_frequently_le (hev.mono fun _ h ↦ h.1).frequently
      (isBoundedUnder_le_ballAvg 𝒳 r x),
    limsup_le_of_le (isCoboundedUnder_le_ballAvg 𝒳 r x) (hev.mono fun _ h ↦ h.2)⟩

private lemma ballAvg_eq_setAverage_indicator {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    (h𝒳 : MeasurableSet 𝒳) (r : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))
    (x : EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    (volume.real (Metric.ball x ε))⁻¹ *
      ∫ y in Metric.ball x ε ∩ 𝒳, ofLpWeakDual 𝒳 r y ∂volume =
      ⨍ y in Metric.ball x ε, 𝒳.indicator (ofLpWeakDual 𝒳 r) y ∂volume := by
  rw [setAverage_eq, smul_eq_mul, setIntegral_indicator h𝒳]

private lemma locallyIntegrable_indicator_ofLpWeakDual {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} (h𝒳 : MeasurableSet 𝒳)
    (r : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) :
    LocallyIntegrable (𝒳.indicator (ofLpWeakDual 𝒳 r)) volume := by
  have hind_ae : 𝒳.indicator (ofLpWeakDual 𝒳 r) =ᵐ[volume]
      𝒳.indicator ((Lp.aestronglyMeasurable (ofLpWeakDual 𝒳 r)).mk (ofLpWeakDual 𝒳 r)) := by
    filter_upwards [(ae_restrict_iff' h𝒳).mp
      (Lp.aestronglyMeasurable (ofLpWeakDual 𝒳 r)).ae_eq_mk] with y hy
    by_cases hy𝒳 : y ∈ 𝒳
    · simp only [Set.indicator_of_mem hy𝒳]; exact hy hy𝒳
    · simp [Set.indicator_of_notMem hy𝒳]
  have hmeas := ((Lp.aestronglyMeasurable (ofLpWeakDual 𝒳 r)).stronglyMeasurable_mk.indicator
    h𝒳).aestronglyMeasurable.congr hind_ae.symm
  have hbdd : ∀ᵐ y ∂volume, ‖𝒳.indicator (ofLpWeakDual 𝒳 r) y‖ ≤ ‖ofLpWeakDual 𝒳 r‖ := by
    filter_upwards [(ae_restrict_iff' h𝒳).mp (ae_abs_ofLpWeakDual_le_norm 𝒳 r)] with y hy
    rw [Real.norm_eq_abs]
    by_cases hy𝒳 : y ∈ 𝒳
    · simpa [Set.indicator_of_mem hy𝒳] using hy hy𝒳
    · simp [Set.indicator_of_notMem hy𝒳, norm_nonneg]
  intro x; refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x zero_lt_one, ?_⟩
  have : IsFiniteMeasure (volume.restrict (Metric.ball x 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  exact Integrable.of_bound hmeas.restrict ‖ofLpWeakDual 𝒳 r‖ (ae_restrict_of_ae hbdd)

/-- Agreement of `evalOp` and `MeasureTheory.preciseRep` whenever open-ball averages converge. -/
theorem evalOp_eq_preciseRep_of_tendsto {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    (h𝒳 : MeasurableSet 𝒳) {r : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))}
    {x : EuclideanSpace ℝ (Fin d)} {l : ℝ}
    (hl : Tendsto (fun ε : ℝ ↦ (volume.real (Metric.ball x ε))⁻¹ *
      ∫ y in Metric.ball x ε ∩ 𝒳, ofLpWeakDual 𝒳 r y ∂volume) (𝓝[>] 0) (𝓝 l)) :
    evalOp 𝒳 r x = l ∧ preciseRep volume (𝒳.indicator (ofLpWeakDual 𝒳 r)) x = l := by
  have : NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  exact ⟨hl.limsup_eq, preciseRep_eq_of_tendsto
    (by simpa only [ballAvg_eq_setAverage_indicator h𝒳 r x] using hl)⟩

/-- At every Lebesgue point `x` of `1_𝒳 · r`, open-ball averages converge to `evalOp 𝒳 r x`
and `evalOp 𝒳 r x = preciseRep volume (𝒳.indicator (ofLpWeakDual 𝒳 r)) x`. -/
theorem evalOp_eq_preciseRep_of_isLebesguePoint {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    (h𝒳 : MeasurableSet 𝒳) {r : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))}
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : IsLebesguePoint volume (𝒳.indicator (ofLpWeakDual 𝒳 r)) x) :
    Tendsto (fun ε : ℝ ↦ (volume.real (Metric.ball x ε))⁻¹ *
      ∫ y in Metric.ball x ε ∩ 𝒳, ofLpWeakDual 𝒳 r y ∂volume) (𝓝[>] 0) (𝓝 (evalOp 𝒳 r x)) ∧
    evalOp 𝒳 r x = preciseRep volume (𝒳.indicator (ofLpWeakDual 𝒳 r)) x := by
  have htend : Tendsto (fun ε : ℝ ↦ (volume.real (Metric.ball x ε))⁻¹ *
      ∫ y in Metric.ball x ε ∩ 𝒳, ofLpWeakDual 𝒳 r y ∂volume) (𝓝[>] 0)
      (𝓝 (preciseRep volume (𝒳.indicator (ofLpWeakDual 𝒳 r)) x)) := by
    simpa only [ballAvg_eq_setAverage_indicator h𝒳 r x] using
      hx.tendsto_setAverage ((locallyIntegrable_indicator_ofLpWeakDual h𝒳 r) x)
  have heq := (evalOp_eq_preciseRep_of_tendsto h𝒳 htend).1
  exact ⟨heq.symm ▸ htend, heq⟩

/-- Open-ball averages converge to `evalOp 𝒳 r x` for `volume`-almost every `x`. -/
theorem ae_tendsto_evalOp {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))} (h𝒳 : MeasurableSet 𝒳)
    (r : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) :
    ∀ᵐ x ∂volume, Tendsto (fun ε : ℝ ↦ (volume.real (Metric.ball x ε))⁻¹ *
      ∫ y in Metric.ball x ε ∩ 𝒳, ofLpWeakDual 𝒳 r y ∂volume) (𝓝[>] 0) (𝓝 (evalOp 𝒳 r x)) :=
  (ae_isLebesguePoint volume (locallyIntegrable_indicator_ofLpWeakDual h𝒳 r)).mono
    fun _ hx ↦ (evalOp_eq_preciseRep_of_isLebesguePoint h𝒳 hx).1

/-- Almost-everywhere identification `evalOp 𝒳 r =ᵐ[domainMeasure 𝒳] ofLpWeakDual 𝒳 r`
(`L2141`). -/
theorem evalOp_ae_eq_ofLpWeakDual {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    (h𝒳 : MeasurableSet 𝒳) (r : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) :
    evalOp 𝒳 r =ᵐ[domainMeasure 𝒳] ofLpWeakDual 𝒳 r := by
  filter_upwards
    [ae_restrict_of_ae (ae_isLebesguePoint volume (locallyIntegrable_indicator_ofLpWeakDual h𝒳 r)),
     ae_restrict_of_ae (preciseRep_ae_eq volume (locallyIntegrable_indicator_ofLpWeakDual h𝒳 r)),
     ae_restrict_mem h𝒳] with x hx_leb hx_rep hx𝒳
  rw [(evalOp_eq_preciseRep_of_isLebesguePoint h𝒳 hx_leb).2, hx_rep, Set.indicator_of_mem hx𝒳]

/-- If `r ∈ hyperrectSet 𝒳 α`, then `evalOp 𝒳 r x ∈ [1, exp α]` for `domainMeasure 𝒳`-a.e. `x`. -/
theorem evalOp_mem_Icc_ae_of_mem_hyperrectSet {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    (h𝒳 : MeasurableSet 𝒳) {α : ℝ} {r : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))}
    (hr : r ∈ hyperrectSet 𝒳 α) :
    ∀ᵐ x ∂(domainMeasure 𝒳), 1 ≤ evalOp 𝒳 r x ∧ evalOp 𝒳 r x ≤ Real.exp α := by
  filter_upwards [evalOp_ae_eq_ofLpWeakDual h𝒳 r, hr] with x h1 h2; rwa [h1]

/-- If `r ∈ extremalSet 𝒳 α`, then `evalOp 𝒳 r x ∈ {1, exp α}` for `domainMeasure 𝒳`-a.e. `x`. -/
theorem evalOp_mem_pair_ae_of_mem_extremalSet {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    (h𝒳 : MeasurableSet 𝒳) {α : ℝ} {r : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))}
    (hr : r ∈ extremalSet 𝒳 α) :
    ∀ᵐ x ∂(domainMeasure 𝒳), evalOp 𝒳 r x = 1 ∨ evalOp 𝒳 r x = Real.exp α := by
  filter_upwards [evalOp_ae_eq_ofLpWeakDual h𝒳 r, hr.2] with x h1 h2; rwa [h1]

private lemma ballAvg_sub_evalApprox_le {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    (h𝒳 : MeasurableSet 𝒳) (r : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))
    (x : EuclideanSpace ℝ (Fin d)) {n : ℕ} {ε : ℝ}
    (hε_lo : 1 / ((n : ℝ) + 2) ≤ ε) (hε_hi : ε ≤ 1 / ((n : ℝ) + 1)) :
    |(volume.real (Metric.ball x ε))⁻¹ *
      ∫ y in Metric.ball x ε ∩ 𝒳, ofLpWeakDual 𝒳 r y ∂volume - evalApprox 𝒳 r n x| ≤
      2 * ‖ofLpWeakDual 𝒳 r‖ * (1 - (((n : ℝ) + 1) / ((n : ℝ) + 2)) ^ d) := by
  set rn : ℝ := 1 / ((n : ℝ) + 1)
  have hε_pos : 0 < ε := lt_of_lt_of_le (by positivity) hε_lo
  have hrn_pos : 0 < rn := by positivity
  let Sε := Metric.ball x ε ∩ 𝒳; let Sn := Metric.ball x rn ∩ 𝒳
  have hint_ε := integrableOn_ofLpWeakDual_inter 𝒳 r x ε
  have hint_diff : IntegrableOn (ofLpWeakDual 𝒳 r) (Sn \ Sε) volume :=
    (integrableOn_ofLpWeakDual_inter 𝒳 r x rn).mono_set Set.sdiff_subset
  have hsplit_int : ∫ y in Sn, ofLpWeakDual 𝒳 r y ∂volume =
      (∫ y in Sε, ofLpWeakDual 𝒳 r y ∂volume) + ∫ y in Sn \ Sε, ofLpWeakDual 𝒳 r y ∂volume := by
    have h := setIntegral_union disjoint_sdiff_self_right
      ((measurableSet_ball.inter h𝒳).diff (measurableSet_ball.inter h𝒳)) hint_ε hint_diff
    rwa [Set.union_sdiff_cancel (inter_subset_inter_left 𝒳 (Metric.ball_subset_ball hε_hi))] at h
  set Vε : ℝ := volume.real (Metric.ball x ε); set Vn : ℝ := volume.real (Metric.ball x rn)
  have hVε_pos : 0 < Vε :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume x hε_pos).ne' measure_ball_lt_top.ne
  have hVn_pos : 0 < Vn :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume x hrn_pos).ne' measure_ball_lt_top.ne
  have hae := ae_abs_ofLpWeakDual_le_norm 𝒳 r
  have hI1 : |∫ y in Sε, ofLpWeakDual 𝒳 r y ∂volume| ≤ ‖ofLpWeakDual 𝒳 r‖ * Vε :=
    (setIntegral_abs_le_of_ae_bound r hae inter_subset_right
      ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top) hint_ε).trans
      (mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_left measure_ball_lt_top.ne)
        (norm_nonneg _))
  have hvol_diff : volume.real (Sn \ Sε) ≤ Vn - Vε :=
    (measureReal_mono (fun _ ⟨⟨hyr, hy𝒳⟩, hno⟩ ↦ ⟨hyr, fun hyε ↦ hno ⟨hyε, hy𝒳⟩⟩ :
      Sn \ Sε ⊆ Metric.ball x rn \ Metric.ball x ε) (measure_ne_top_of_subset Set.sdiff_subset
        measure_ball_lt_top.ne)).trans_eq (measureReal_sdiff (Metric.ball_subset_ball hε_hi)
      measurableSet_ball measure_ball_lt_top.ne)
  have hI2 : |∫ y in Sn \ Sε, ofLpWeakDual 𝒳 r y ∂volume| ≤ ‖ofLpWeakDual 𝒳 r‖ * (Vn - Vε) :=
    (setIntegral_abs_le_of_ae_bound r hae (Set.sdiff_subset.trans inter_subset_right)
      ((measure_mono (Set.sdiff_subset.trans inter_subset_left)).trans_lt measure_ball_lt_top)
      hint_diff).trans (mul_le_mul_of_nonneg_left hvol_diff (norm_nonneg _))
  have hinv_nn : 0 ≤ Vε⁻¹ - Vn⁻¹ := sub_nonneg.mpr (inv_anti₀ hVε_pos
    (measureReal_mono (Metric.ball_subset_ball hε_hi) measure_ball_lt_top.ne))
  have hV_ratio : Vε / Vn = (ε / rn) ^ d := by
    have hω : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
    simp only [Vε, Vn]
    rw [volume.addHaar_real_ball_of_pos x hε_pos, volume.addHaar_real_ball_of_pos x hrn_pos,
      finrank_euclideanSpace_fin, mul_div_mul_right _ _ hω.ne', ← div_pow]
  have hpow_le : (((n : ℝ) + 1) / ((n : ℝ) + 2)) ^ d ≤ (ε / rn) ^ d := pow_le_pow_left₀
    (by positivity) ((show ((n : ℝ) + 1) / ((n : ℝ) + 2) = 1 / ((n : ℝ) + 2) * ((n : ℝ) + 1) by
      ring).trans_le ((mul_le_mul_of_nonneg_right hε_lo (by positivity)).trans_eq
        (by simp [rn]))) d
  have hbd1 : |(Vε⁻¹ - Vn⁻¹) * ∫ y in Sε, ofLpWeakDual 𝒳 r y ∂volume -
      Vn⁻¹ * ∫ y in Sn \ Sε, ofLpWeakDual 𝒳 r y ∂volume| ≤
      2 * ‖ofLpWeakDual 𝒳 r‖ * (1 - Vε / Vn) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hinv_nn, abs_of_nonneg (inv_nonneg.mpr hVn_pos.le)]
    refine (add_le_add (mul_le_mul_of_nonneg_left hI1 hinv_nn)
      (mul_le_mul_of_nonneg_left hI2 (inv_nonneg.mpr hVn_pos.le))).trans_eq ?_
    field_simp [hVε_pos.ne', hVn_pos.ne']; ring
  calc |Vε⁻¹ * ∫ y in Sε, ofLpWeakDual 𝒳 r y ∂volume - evalApprox 𝒳 r n x|
      = |(Vε⁻¹ - Vn⁻¹) * ∫ y in Sε, ofLpWeakDual 𝒳 r y ∂volume -
          Vn⁻¹ * ∫ y in Sn \ Sε, ofLpWeakDual 𝒳 r y ∂volume| := by
        rw [evalApprox_def]; change |Vε⁻¹ * _ - Vn⁻¹ * ∫ y in Sn, _ ∂volume| = _
        rw [hsplit_int]; congr 1; ring
    _ ≤ 2 * ‖ofLpWeakDual 𝒳 r‖ * (1 - (((n : ℝ) + 1) / ((n : ℝ) + 2)) ^ d) :=
        hbd1.trans (by rw [hV_ratio]; gcongr)

private lemma tendsto_ballAvg_diff_bound (d : ℕ) (C : ℝ) :
    Tendsto (fun n : ℕ ↦ 2 * C * (1 - (((n : ℝ) + 1) / ((n : ℝ) + 2)) ^ d)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
      fun n ↦ by simp [one_div]; ring
  have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  rw [sub_zero] at hsub
  have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / ((n : ℝ) + 2)) atTop (𝓝 1) := hsub.congr fun n ↦ by
    have : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    field_simp; ring
  rw [show (0 : ℝ) = 2 * C * (1 - 1) by ring]
  exact (tendsto_const_nhds.sub (by simpa only [one_pow] using h1.pow d)).const_mul (2 * C)

private lemma tendsto_one_div_succ_nhdsGT :
    Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    (.of_forall fun _ ↦ mem_Ioi.mpr (by positivity))

private lemma exists_nat_mem_Icc_inv (N : ℕ) {ε : ℝ} (hε : ε ∈ Ioo 0 (1 / ((N : ℝ) + 1))) :
    ∃ n : ℕ, N ≤ n ∧ 1 / ((n : ℝ) + 2) ≤ ε ∧ ε ≤ 1 / ((n : ℝ) + 1) := by
  let m : ℕ := Nat.floor ε⁻¹
  have hm_ge : N + 1 ≤ m :=
    Nat.le_floor ((le_inv_comm₀ hε.1 (by positivity)).mp (by simpa [one_div] using hε.2.le))
  let n : ℕ := m - 1; have hm_eq : m = n + 1 := by omega
  refine ⟨n, by omega, ?_, ?_⟩
  · have hlt : ε⁻¹ < (m : ℝ) + 1 := Nat.lt_floor_add_one ε⁻¹
    rw [hm_eq] at hlt; push_cast at hlt
    simpa [one_div] using (one_div_lt_one_div_of_lt (inv_pos.mpr hε.1) (by linarith)).le
  · have hle : (m : ℝ) ≤ ε⁻¹ := Nat.floor_le (inv_nonneg.mpr hε.1.le)
    rw [hm_eq] at hle; push_cast at hle
    simpa [one_div] using one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (n : ℝ) + 1) hle

/-- Sequential `limsup` form of `evalOp` (`L3800`): `evalOp 𝒳 r x = limsup_n evalApprox 𝒳 r n x`. -/
theorem evalOp_eq_limsup_evalApprox {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    (h𝒳 : MeasurableSet 𝒳) (r : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))
    (x : EuclideanSpace ℝ (Fin d)) :
    evalOp 𝒳 r x = Filter.limsup (fun n : ℕ ↦ evalApprox 𝒳 r n x) atTop := by
  change Filter.limsup (fun ε ↦ (volume.real (Metric.ball x ε))⁻¹ *
      ∫ y in Metric.ball x ε ∩ 𝒳, ofLpWeakDual 𝒳 r y ∂volume) (𝓝[>] 0) =
    Filter.limsup (fun n : ℕ ↦ evalApprox 𝒳 r n x) atTop
  refine le_antisymm ?_ (tendsto_one_div_succ_nhdsGT.limsup_comp_le_limsup
    (isBoundedUnder_ge_evalApprox 𝒳 r x).isCoboundedUnder_le (isBoundedUnder_le_ballAvg 𝒳 r x))
  set L : ℝ := Filter.limsup (fun n : ℕ ↦ evalApprox 𝒳 r n x) atTop
  refine le_of_forall_pos_le_add fun δ hδ ↦ limsup_le_of_le (isCoboundedUnder_le_ballAvg 𝒳 r x) ?_
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (Filter.eventually_lt_of_limsup_lt
    (by change L < L + δ / 2; linarith) (isBoundedUnder_le_evalApprox 𝒳 r x))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    ((tendsto_ballAvg_diff_bound d ‖ofLpWeakDual 𝒳 r‖).eventually (Iio_mem_nhds (half_pos hδ)))
  filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / ((max N₁ N₂ : ℕ) + 1))] with ε hε
  obtain ⟨n, hn, hlo, hhi⟩ := exists_nat_mem_Icc_inv (max N₁ N₂) hε
  linarith [(le_abs_self _).trans (ballAvg_sub_evalApprox_le h𝒳 r x hlo hhi),
    hN₁ n (le_trans (le_max_left N₁ N₂) hn), hN₂ n (le_trans (le_max_right N₁ N₂) hn)]

/-- Equivalence between open-ball average convergence and `liminf = limsup` for `evalApprox`. -/
theorem tendsto_ballAvg_iff_liminf_eq_limsup_evalApprox {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} (h𝒳 : MeasurableSet 𝒳)
    (r : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) (x : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun ε : ℝ ↦ (volume.real (Metric.ball x ε))⁻¹ *
      ∫ y in Metric.ball x ε ∩ 𝒳, ofLpWeakDual 𝒳 r y ∂volume) (𝓝[>] 0) (𝓝 (evalOp 𝒳 r x)) ↔
    Filter.liminf (fun n : ℕ ↦ evalApprox 𝒳 r n x) atTop =
      Filter.limsup (fun n : ℕ ↦ evalApprox 𝒳 r n x) atTop := by
  constructor
  · intro ht
    have ht_seq : Tendsto (fun n : ℕ ↦ evalApprox 𝒳 r n x) atTop (𝓝 (evalOp 𝒳 r x)) :=
      (ht.comp tendsto_one_div_succ_nhdsGT).congr fun n ↦ (evalApprox_def 𝒳 r n x).symm
    rw [ht_seq.liminf_eq, ht_seq.limsup_eq]
  · intro heq
    have ht_seq : Tendsto (fun n : ℕ ↦ evalApprox 𝒳 r n x) atTop (𝓝 (evalOp 𝒳 r x)) := by
      rw [evalOp_eq_limsup_evalApprox h𝒳 r x]
      exact tendsto_of_liminf_eq_limsup heq rfl (isBoundedUnder_le_evalApprox 𝒳 r x)
        (isBoundedUnder_ge_evalApprox 𝒳 r x)
    rw [Metric.tendsto_nhds]; intro η hη
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp ht_seq (η / 2) (half_pos hη)
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
      ((tendsto_ballAvg_diff_bound d ‖ofLpWeakDual 𝒳 r‖).eventually (Iio_mem_nhds (half_pos hη)))
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / ((max N₁ N₂ : ℕ) + 1))] with ε hε
    obtain ⟨n, hn, hlo, hhi⟩ := exists_nat_mem_Icc_inv (max N₁ N₂) hε
    have h1 := hN₁ n (le_trans (le_max_left N₁ N₂) hn)
    rw [Real.dist_eq] at h1 ⊢
    exact (abs_sub_le _ (evalApprox 𝒳 r n x) (evalOp 𝒳 r x)).trans_lt ((add_lt_add
      ((ballAvg_sub_evalApprox_le h𝒳 r x hlo hhi).trans_lt (hN₂ n (le_trans (le_max_right N₁ N₂)
        hn))) h1).trans_eq (add_halves η))

private lemma weakDual_indicatorConstLp_ball_eq_inter {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} (r : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))
    (x : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    let hfin : domainMeasure 𝒳 (Metric.ball x s) ≠ ∞ :=
      ((Measure.restrict_apply_le _ _).trans_lt measure_ball_lt_top).ne
    r (indicatorConstLp 1 measurableSet_ball hfin (1 : ℝ)) =
      ∫ y in Metric.ball x s ∩ 𝒳, ofLpWeakDual 𝒳 r y ∂volume := by
  intro hfin; rw [weakDual_apply_eq_integral]
  have hae : (fun y ↦ ofLpWeakDual 𝒳 r y *
      (indicatorConstLp (p := (1 : ℝ≥0∞)) (μ := domainMeasure 𝒳)
        measurableSet_ball hfin (1 : ℝ) : EuclideanSpace ℝ (Fin d) → ℝ) y) =ᵐ[domainMeasure 𝒳]
      (Metric.ball x s).indicator (fun y ↦ ofLpWeakDual 𝒳 r y) := by
    filter_upwards [indicatorConstLp_coeFn (p := (1 : ℝ≥0∞)) (μ := domainMeasure 𝒳)
      (hs := measurableSet_ball) (hμs := hfin) (c := (1 : ℝ))] with y hy
    rw [hy]; by_cases hyb : y ∈ Metric.ball x s <;> simp [Set.indicator, hyb]
  have hres : (domainMeasure 𝒳).restrict (Metric.ball x s) =
      volume.restrict (Metric.ball x s ∩ 𝒳) := by
    rw [domainMeasure_def, Measure.restrict_restrict measurableSet_ball, inter_comm]
  rw [integral_congr_ae hae, integral_indicator measurableSet_ball, hres]

private lemma ball_inter_integral_sub_le {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    (h𝒳 : MeasurableSet 𝒳) {α : ℝ} (r : closedBallSet 𝒳 α)
    (x x₀ : EuclideanSpace ℝ (Fin d)) {s : ℝ} (hs : 0 < s) :
    |∫ y in Metric.ball x s ∩ 𝒳, ofLpWeakDual 𝒳 r.1 y ∂volume -
      ∫ y in Metric.ball x₀ s ∩ 𝒳, ofLpWeakDual 𝒳 r.1 y ∂volume| ≤
      2 * Real.exp α * ((s + dist x x₀) ^ d - s ^ d) *
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ := 𝒳.indicator (ofLpWeakDual 𝒳 r.1)
  have hg_bdd : ∀ᵐ y ∂volume, |g y| ≤ Real.exp α := by
    filter_upwards [(ae_restrict_iff' h𝒳).mp (mem_closedBallSet_iff.mp r.2)] with y hy
    by_cases hy𝒳 : y ∈ 𝒳
    · simpa [g, Set.indicator_of_mem hy𝒳] using hy hy𝒳
    · simp [g, Set.indicator_of_notMem hy𝒳, (Real.exp_pos α).le]
  have hint_ind : ∀ z : EuclideanSpace ℝ (Fin d),
      Integrable ((Metric.ball z s).indicator g) volume ∧
      ∫ y in Metric.ball z s ∩ 𝒳, ofLpWeakDual 𝒳 r.1 y ∂volume =
        ∫ y, (Metric.ball z s).indicator g y ∂volume := fun z ↦ by
    have hint1 := integrableOn_ofLpWeakDual_inter 𝒳 r.1 z s
    rw [IntegrableOn, inter_comm, ← Measure.restrict_restrict h𝒳] at hint1
    exact ⟨(integrable_indicator_iff measurableSet_ball).mpr
        (IntegrableOn.integrable_indicator hint1 h𝒳),
      by rw [integral_indicator measurableSet_ball, setIntegral_indicator h𝒳]⟩
  have hi1 := hint_ind x; have hi0 := hint_ind x₀
  let S₁ := Metric.ball x s \ Metric.ball x₀ s; let S₂ := Metric.ball x₀ s \ Metric.ball x s
  have hS_int : ∀ z₁ z₂ : EuclideanSpace ℝ (Fin d),
      Integrable ((Metric.ball z₁ s \ Metric.ball z₂ s).indicator fun _ ↦ Real.exp α) volume :=
    fun z₁ z₂ ↦ (integrableOn_const (lt_of_le_of_lt (measure_mono Set.sdiff_subset)
      measure_ball_lt_top).ne).integrable_indicator (measurableSet_ball.diff measurableSet_ball)
  have hS_bd : ∀ z₁ z₂ : EuclideanSpace ℝ (Fin d),
      volume.real (Metric.ball z₁ s \ Metric.ball z₂ s) ≤ ((s + dist z₁ z₂) ^ d - s ^ d) *
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := fun z₁ z₂ ↦ by
    simpa [finrank_euclideanSpace_fin] using volume.addHaar_real_ball_sdiff_ball_le z₁ z₂ hs
  have hpt_bd : ∀ᵐ y ∂volume, |(Metric.ball x s).indicator g y - (Metric.ball x₀ s).indicator g y| ≤
      S₁.indicator (fun _ ↦ Real.exp α) y + S₂.indicator (fun _ ↦ Real.exp α) y := by
    filter_upwards [hg_bdd] with y hy
    by_cases h1 : y ∈ Metric.ball x s <;> by_cases h2 : y ∈ Metric.ball x₀ s <;>
      simp [S₁, S₂, Set.indicator, h1, h2, hy]
  calc |∫ y in Metric.ball x s ∩ 𝒳, ofLpWeakDual 𝒳 r.1 y ∂volume -
        ∫ y in Metric.ball x₀ s ∩ 𝒳, ofLpWeakDual 𝒳 r.1 y ∂volume|
      = |∫ y, ((Metric.ball x s).indicator g y - (Metric.ball x₀ s).indicator g y) ∂volume| := by
        rw [hi1.2, hi0.2, integral_sub hi1.1 hi0.1]
    _ ≤ ∫ y, (S₁.indicator (fun _ ↦ Real.exp α) y + S₂.indicator (fun _ ↦ Real.exp α) y) ∂volume :=
        abs_integral_le_integral_abs.trans
          (integral_mono_ae (hi1.1.sub hi0.1).abs ((hS_int x x₀).add (hS_int x₀ x)) hpt_bd)
    _ = Real.exp α * volume.real S₁ + Real.exp α * volume.real S₂ := by
        rw [integral_add (hS_int x x₀) (hS_int x₀ x),
          integral_indicator (measurableSet_ball.diff measurableSet_ball),
          integral_indicator (measurableSet_ball.diff measurableSet_ball),
          setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul]; ring
    _ ≤ 2 * Real.exp α * ((s + dist x x₀) ^ d - s ^ d) *
          volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
        have hexp := (Real.exp_pos α).le
        linarith [mul_le_mul_of_nonneg_left (hS_bd x x₀) hexp,
          mul_le_mul_of_nonneg_left (by simpa [dist_comm] using hS_bd x₀ x) hexp]

/-- Joint continuity of `(r, x) ↦ evalApprox 𝒳 r n x` on
`closedBallSet 𝒳 α × EuclideanSpace ℝ (Fin d)` (`Step 1` of `p: evaluation`, L3805–3850). -/
theorem continuous_evalApprox {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    (h𝒳 : MeasurableSet 𝒳) (α : ℝ) (n : ℕ) :
    Continuous (fun p : closedBallSet 𝒳 α × EuclideanSpace ℝ (Fin d) ↦
      evalApprox 𝒳 p.1.1 n p.2) := by
  set s : ℝ := 1 / ((n : ℝ) + 1); have hs_pos : 0 < s := by positivity
  have hnum_cont : Continuous (fun p : closedBallSet 𝒳 α × EuclideanSpace ℝ (Fin d) ↦
      ∫ y in Metric.ball p.2 s ∩ 𝒳, ofLpWeakDual 𝒳 p.1.1 y ∂volume) := by
    rw [continuous_iff_continuousAt]; intro ⟨r₀, x₀⟩; rw [Metric.continuousAt_iff']; intro ε hε
    have hfin : domainMeasure 𝒳 (Metric.ball x₀ s) ≠ ∞ :=
      ((Measure.restrict_apply_le _ _).trans_lt measure_ball_lt_top).ne
    let φ : Lp ℝ 1 (domainMeasure 𝒳) := indicatorConstLp 1 measurableSet_ball hfin (1 : ℝ)
    have hr_nhds : ∀ᶠ r : closedBallSet 𝒳 α in 𝓝 r₀, |r.1 φ - r₀.1 φ| < ε / 2 := by
      simpa [Real.dist_eq] using (((WeakDual.eval_continuous φ).comp
        continuous_subtype_val).continuousAt (x := r₀)).eventually
        (Metric.ball_mem_nhds (r₀.1 φ) (half_pos hε))
    have hshell_tend : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦
        2 * Real.exp α * ((s + dist x x₀) ^ d - s ^ d) *
          volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) (𝓝 x₀) (𝓝 0) := by
      have hdist : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦ dist x x₀) (𝓝 x₀) (𝓝 0) :=
        (continuousAt_id.dist continuousAt_const).trans_eq (by simp)
      have hpow : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦ (s + dist x x₀) ^ d - s ^ d)
          (𝓝 x₀) (𝓝 0) := by
        simpa only [add_zero, sub_self] using
          (((tendsto_const_nhds (x := s)).add hdist).pow d).sub (tendsto_const_nhds (x := s ^ d))
      simpa using (hpow.const_mul (2 * Real.exp α)).mul_const
        (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))
    have hprod_nhds : ∀ᶠ p : closedBallSet 𝒳 α × EuclideanSpace ℝ (Fin d) in 𝓝 (r₀, x₀),
        |p.1.1 φ - r₀.1 φ| < ε / 2 ∧ 2 * Real.exp α * ((s + dist p.2 x₀) ^ d - s ^ d) *
          volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) < ε / 2 := by
      rw [nhds_prod_eq]; exact hr_nhds.prod_mk (hshell_tend.eventually (Iio_mem_nhds (half_pos hε)))
    filter_upwards [hprod_nhds] with ⟨r, x⟩ ⟨hr_lt, hx_lt⟩
    rw [Real.dist_eq]
    calc |∫ y in Metric.ball x s ∩ 𝒳, ofLpWeakDual 𝒳 r.1 y ∂volume -
          ∫ y in Metric.ball x₀ s ∩ 𝒳, ofLpWeakDual 𝒳 r₀.1 y ∂volume|
        ≤ |∫ y in Metric.ball x s ∩ 𝒳, ofLpWeakDual 𝒳 r.1 y ∂volume -
            ∫ y in Metric.ball x₀ s ∩ 𝒳, ofLpWeakDual 𝒳 r.1 y ∂volume| +
          |∫ y in Metric.ball x₀ s ∩ 𝒳, ofLpWeakDual 𝒳 r.1 y ∂volume -
            ∫ y in Metric.ball x₀ s ∩ 𝒳, ofLpWeakDual 𝒳 r₀.1 y ∂volume| :=
          abs_sub_le _ _ _
      _ = |∫ y in Metric.ball x s ∩ 𝒳, ofLpWeakDual 𝒳 r.1 y ∂volume -
            ∫ y in Metric.ball x₀ s ∩ 𝒳, ofLpWeakDual 𝒳 r.1 y ∂volume| +
          |r.1 φ - r₀.1 φ| := by
          rw [← weakDual_indicatorConstLp_ball_eq_inter r.1 x₀ s,
            ← weakDual_indicatorConstLp_ball_eq_inter r₀.1 x₀ s]
      _ < ε / 2 + ε / 2 := add_lt_add
          ((ball_inter_integral_sub_le h𝒳 r x x₀ hs_pos).trans_lt hx_lt) hr_lt
      _ = ε := add_halves ε
  rw [show (fun p : closedBallSet 𝒳 α × EuclideanSpace ℝ (Fin d) ↦ evalApprox 𝒳 p.1.1 n p.2) =
      fun p ↦ (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s))⁻¹ *
        ∫ y in Metric.ball p.2 s ∩ 𝒳, ofLpWeakDual 𝒳 p.1.1 y ∂volume from
    funext fun p ↦ by rw [evalApprox_def, volume.addHaar_real_ball_center p.2 s]]
  exact continuous_const.mul hnum_cont

/-- **Proposition 6, Part 1 (`p: evaluation`)**: when `MeasurableSet 𝒳`, `(r, x) ↦ evalOp 𝒳 r.1 x`
is Borel measurable on `closedBallSet 𝒳 α × EuclideanSpace ℝ (Fin d)`. -/
theorem measurable_evalOp {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))} (h𝒳 : MeasurableSet 𝒳)
    (α : ℝ) [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))] :
    Measurable (fun p : closedBallSet 𝒳 α × EuclideanSpace ℝ (Fin d) ↦ evalOp 𝒳 p.1.1 p.2) := by
  have := secondCountableTopology_closedBallSet 𝒳 α
  rw [show (fun p : closedBallSet 𝒳 α × EuclideanSpace ℝ (Fin d) ↦ evalOp 𝒳 p.1.1 p.2) =
      fun p ↦ Filter.limsup (fun n : ℕ ↦ evalApprox 𝒳 p.1.1 n p.2) atTop from
    funext fun p ↦ evalOp_eq_limsup_evalApprox h𝒳 p.1.1 p.2]
  exact Measurable.limsup fun n ↦ (continuous_evalApprox h𝒳 α n).measurable

/-- **Proposition 6, Part 1 (restricted to `𝒳`)**: when `MeasurableSet 𝒳`,
`(r, x) ↦ evalOp 𝒳 r.1 x.1` is Borel measurable on `closedBallSet 𝒳 α × 𝒳`. -/
theorem measurable_evalOp_subtype {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    (h𝒳 : MeasurableSet 𝒳) (α : ℝ)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))] :
    Measurable (fun p : closedBallSet 𝒳 α × 𝒳 ↦ evalOp 𝒳 p.1.1 p.2.1) := by
  have := secondCountableTopology_closedBallSet 𝒳 α
  rw [show (fun p : closedBallSet 𝒳 α × 𝒳 ↦ evalOp 𝒳 p.1.1 p.2.1) =
      fun p ↦ Filter.limsup (fun n : ℕ ↦ evalApprox 𝒳 p.1.1 n p.2.1) atTop from
    funext fun p ↦ evalOp_eq_limsup_evalApprox h𝒳 p.1.1 p.2.1]
  exact Measurable.limsup fun n ↦ ((continuous_evalApprox h𝒳 α n).comp
    (continuous_fst.prodMk continuous_snd.subtype_val)).measurable

/-- Fubini pairing identity: for `h ∈ L¹(domainMeasure 𝒳)` and finite `μ` on `closedBallSet 𝒳 α`,
`∫ x, h x * gelfandIntegral_b x = ∫ x, h x * (∫ r, evalOp 𝒳 r.1 x ∂μ)`. -/
theorem integral_mul_evalOp_eq_gelfandIntegral {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    (h𝒳 : MeasurableSet 𝒳) {α : ℝ}
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    (μ : Measure (closedBallSet 𝒳 α)) [IsFiniteMeasure μ]
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : Integrable h (domainMeasure 𝒳)) :
    ∫ x, h x * ofLpWeakDual 𝒳 (gelfandIntegral μ Subtype.val) x ∂(domainMeasure 𝒳) =
      ∫ x, h x * (∫ r, evalOp 𝒳 r.1 x ∂μ) ∂(domainMeasure 𝒳) := by
  let h_mk := hh.aestronglyMeasurable.mk h
  have hh_ae : h =ᵐ[domainMeasure 𝒳] h_mk := hh.aestronglyMeasurable.ae_eq_mk
  let F : closedBallSet 𝒳 α → EuclideanSpace ℝ (Fin d) → ℝ := fun r x ↦ h_mk x * evalOp 𝒳 r.1 x
  have hF_meas : Measurable (Function.uncurry F) :=
    (hh.aestronglyMeasurable.stronglyMeasurable_mk.measurable.comp measurable_snd).mul
      (measurable_evalOp h𝒳 α)
  have hF_int : Integrable (Function.uncurry F) (μ.prod (domainMeasure 𝒳)) := by
    refine ((hh.congr hh_ae).abs.comp_snd μ |>.const_mul (Real.exp α)).mono'
      hF_meas.aestronglyMeasurable (.of_forall fun ⟨r, x⟩ ↦ ?_)
    rw [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul, mul_comm (Real.exp α)]
    exact mul_le_mul_of_nonneg_left (abs_evalOp_le_exp r.2 x) (abs_nonneg _)
  have hL : ∫ x, ∫ r, F r x ∂μ ∂(domainMeasure 𝒳) =
      ∫ x, h x * (∫ r, evalOp 𝒳 r.1 x ∂μ) ∂(domainMeasure 𝒳) :=
    integral_congr_ae (hh_ae.mono fun x hx ↦ by simp only [F]; rw [integral_const_mul, ← hx])
  have hsc : IsWeakStarScalarlyIntegrable (Subtype.val : closedBallSet 𝒳 α → _) μ :=
    isWeakStarScalarlyIntegrable_of_closedBallSet μ measurable_id
  let φ : Lp ℝ 1 (domainMeasure 𝒳) := (memLp_one_iff_integrable.mpr hh).toLp h
  have hφ_ae : (φ : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[domainMeasure 𝒳] h :=
    (memLp_one_iff_integrable.mpr hh).coeFn_toLp
  have hR_eval : ∀ r : closedBallSet 𝒳 α, ∫ x, F r x ∂(domainMeasure 𝒳) = r.1 φ := fun r ↦ by
    have hae : (fun x ↦ F r x) =ᵐ[domainMeasure 𝒳] fun x ↦ ofLpWeakDual 𝒳 r.1 x * φ x := by
      filter_upwards [hh_ae, hφ_ae, evalOp_ae_eq_ofLpWeakDual h𝒳 r.1] with x hx1 hx2 hx3
      simp only [F]; rw [← hx1, hx2, hx3, mul_comm]
    rw [integral_congr_ae hae, ← weakDual_apply_eq_integral]
  have hR : ∫ r, ∫ x, F r x ∂(domainMeasure 𝒳) ∂μ =
      ∫ x, h x * ofLpWeakDual 𝒳 (gelfandIntegral μ Subtype.val) x ∂(domainMeasure 𝒳) := by
    simp_rw [hR_eval]; rw [← gelfandIntegral_apply hsc φ, weakDual_apply_eq_integral]
    exact integral_congr_ae (hφ_ae.mono fun x hx ↦ by dsimp only; rw [hx, mul_comm])
  exact hR.symm.trans ((integral_integral_swap hF_int).trans hL)

/-- **Proposition 6, Part 2 (`\eqref{eq : evalutation rigorous}`)**: for sub-probability `μ` on
`closedBallSet 𝒳 α` and `b = gelfandIntegral μ Subtype.val`, `(domainMeasure 𝒳)`-a.e. we have
`ofLpWeakDual 𝒳 b x = evalOp 𝒳 b x = ∫ r, evalOp 𝒳 r.1 x ∂μ`. -/
theorem evalOp_gelfandIntegral_ae_eq {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    (h𝒳 : MeasurableSet 𝒳) {α : ℝ}
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    (μ : Measure (closedBallSet 𝒳 α)) (hμ : μ Set.univ ≤ 1) :
    let b := gelfandIntegral μ (fun r : closedBallSet 𝒳 α ↦ r.1)
    ∀ᵐ x ∂(domainMeasure 𝒳),
      ofLpWeakDual 𝒳 b x = evalOp 𝒳 b x ∧ evalOp 𝒳 b x = ∫ r, evalOp 𝒳 r.1 x ∂μ := by
  intro b; have := isFiniteMeasure_of_le_one hμ
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∫ r, evalOp 𝒳 r.1 x ∂μ
  have hg_meas : StronglyMeasurable g :=
    (measurable_evalOp h𝒳 α).stronglyMeasurable.integral_prod_left
  have hg_bd : ∀ x : EuclideanSpace ℝ (Fin d), |g x| ≤ Real.exp α := fun x ↦
    abs_integral_le_integral_abs.trans (integral_const_le_of_le_one hμ
      (Integrable.of_bound ((measurable_evalOp h𝒳 α).of_uncurry_right).aestronglyMeasurable
        (Real.exp α) (.of_forall fun r ↦ by
          rw [Real.norm_eq_abs]; exact abs_evalOp_le_exp r.2 x)).abs
      (Real.exp_pos α).le fun r ↦ abs_evalOp_le_exp r.2 x)
  have hb_ae : (ofLpWeakDual 𝒳 b : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[domainMeasure 𝒳] g := by
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (μ := domainMeasure 𝒳)
      (fun S _ hStop ↦ ?_) (fun S _ hStop ↦ ?_) (fun S hS hStop ↦ ?_)
    · have : IsFiniteMeasure ((domainMeasure 𝒳).restrict S) :=
        ⟨by rwa [Measure.restrict_apply_univ]⟩
      exact (((Lp.memLp (ofLpWeakDual 𝒳 b)).restrict S).mono_exponent
        (by simp : (1 : ℝ≥0∞) ≤ ∞)).integrable (by simp)
    · have : IsFiniteMeasure ((domainMeasure 𝒳).restrict S) :=
        ⟨by rwa [Measure.restrict_apply_univ]⟩
      exact Integrable.of_bound hg_meas.aestronglyMeasurable.restrict (Real.exp α)
        (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hg_bd x)
    · have hind_int : Integrable (S.indicator (fun _ ↦ (1 : ℝ))) (domainMeasure 𝒳) :=
        (integrableOn_const hStop.ne).integrable_indicator hS
      have hmul : ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ),
          ∫ x, S.indicator (fun _ ↦ (1 : ℝ)) x * f x ∂(domainMeasure 𝒳) =
            ∫ x in S, f x ∂(domainMeasure 𝒳) := fun f ↦ by
        rw [← integral_indicator hS]
        exact integral_congr_ae (.of_forall fun x ↦ by by_cases hx : x ∈ S <;> simp [hx])
      rw [← hmul (fun x ↦ ofLpWeakDual 𝒳 b x), ← hmul g]
      exact integral_mul_evalOp_eq_gelfandIntegral h𝒳 μ hind_int
  filter_upwards [evalOp_ae_eq_ofLpWeakDual h𝒳 b, hb_ae] with x hx1 hx2
  exact ⟨hx1.symm, hx1.trans hx2⟩

/-- **Proposition 6, Part 2** formulated directly in terms of `HasWeakStarBochnerIntegral`. -/
theorem hasWeakStarBochnerIntegral_evalOp_ae_eq {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    (h𝒳 : MeasurableSet 𝒳) {α : ℝ}
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {μ : Measure (closedBallSet 𝒳 α)}
    {u : ℕ → Metric.closedBall (0 : Lp ℝ 1 (domainMeasure 𝒳)) 1}
    {b : closedBallSet 𝒳 α} (hb : HasWeakStarBochnerIntegral μ u id b) :
    ∀ᵐ x ∂(domainMeasure 𝒳),
      ofLpWeakDual 𝒳 b.1 x = evalOp 𝒳 b.1 x ∧ evalOp 𝒳 b.1 x = ∫ r, evalOp 𝒳 r.1 x ∂μ := by
  have hbeq : b.1 = gelfandIntegral μ (fun r : closedBallSet 𝒳 α ↦ r.1) := hb.eq_gelfandIntegral
  simpa only [← hbeq] using evalOp_gelfandIntegral_ae_eq h𝒳 μ hb.1

/-- **Proposition 6, Part 2 (ambient form)**: for sub-probability `μ` concentrated on
`closedBallSet 𝒳 α`, `ofLpWeakDual 𝒳 b x = evalOp 𝒳 b x = ∫ r, evalOp 𝒳 r x ∂μ` a.e. -/
theorem evalOp_gelfandIntegral_ambient_ae_eq {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    (h𝒳 : MeasurableSet 𝒳) {α : ℝ}
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    (μ : Measure (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))) (hμ : μ Set.univ ≤ 1)
    (hsupp : μ (closedBallSet 𝒳 α)ᶜ = 0) :
    let b := gelfandIntegral μ id
    ∀ᵐ x ∂(domainMeasure 𝒳),
      ofLpWeakDual 𝒳 b x = evalOp 𝒳 b x ∧ evalOp 𝒳 b x = ∫ r, evalOp 𝒳 r x ∂μ := by
  intro b
  have hmB : MeasurableSet (closedBallSet 𝒳 α) :=
    (isCompact_closedBallSet 𝒳 α).isClosed.measurableSet
  let ν : Measure (closedBallSet 𝒳 α) := μ.comap Subtype.val
  have hν_le : ν Set.univ ≤ 1 := by
    rw [Measure.comap_apply Subtype.val Subtype.coe_injective
      (fun _ hs ↦ (MeasurableEmbedding.subtype_coe hmB).measurableSet_image.mpr hs)
      μ MeasurableSet.univ, Subtype.coe_image_univ]
    exact (measure_mono (Set.subset_univ _)).trans hμ
  have hres : μ.restrict (closedBallSet 𝒳 α) = μ :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hsupp)
  have hb_eq : gelfandIntegral ν Subtype.val = b := by
    have := isFiniteMeasure_of_le_one hν_le; have := isFiniteMeasure_of_le_one hμ
    have : SeparableSpace (Lp ℝ 1 (domainMeasure 𝒳)) := separableSpace_lp_domainMeasure 𝒳
    have hsc_ν : IsWeakStarScalarlyIntegrable (Subtype.val : closedBallSet 𝒳 α → _) ν :=
      isWeakStarScalarlyIntegrable_of_closedBallSet ν measurable_id
    have hsm : IsWeakStarScalarlyMeasurable (id : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)) → _) :=
      measurable_iff_isWeakStarScalarlyMeasurable.mp measurable_id
    have hsc_μ : IsWeakStarScalarlyIntegrable
        (id : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)) → _) μ :=
      hsm.isWeakStarScalarlyIntegrable_of_integrable_norm
        (Integrable.of_bound hsm.measurable_norm_toStrongDual.aestronglyMeasurable (Real.exp α)
          ((ae_iff.mpr hsupp).mono fun r hr ↦ by
            rw [Real.norm_of_nonneg (norm_nonneg _)]
            exact closedBall_toStrongDual_norm_le ⟨r, hr⟩))
    apply WeakDual.ext; intro φ; rw [gelfandIntegral_apply hsc_ν φ, gelfandIntegral_apply hsc_μ φ]
    change ∫ r : closedBallSet 𝒳 α, r.1 φ ∂(μ.comap Subtype.val) = ∫ r, r φ ∂μ
    rw [integral_subtype_comap hmB (fun r ↦ r φ), hres]
  have hint_eq : ∀ x : EuclideanSpace ℝ (Fin d),
      ∫ r : closedBallSet 𝒳 α, evalOp 𝒳 r.1 x ∂ν = ∫ r, evalOp 𝒳 r x ∂μ := fun x ↦ by
    change ∫ r : closedBallSet 𝒳 α, evalOp 𝒳 r.1 x ∂(μ.comap Subtype.val) = ∫ r, evalOp 𝒳 r x ∂μ
    rw [integral_subtype_comap hmB (fun r ↦ evalOp 𝒳 r x), hres]
  filter_upwards [evalOp_gelfandIntegral_ae_eq h𝒳 ν hν_le] with x ⟨hx1, hx2⟩
  rw [hb_eq] at hx1 hx2; exact ⟨hx1, hx2.trans (hint_eq x)⟩

/-- Full-measure convergence locus (`\eqref{eq : neg by Fubini}`) in `closedBallSet 𝒳 α × ℝ^d`. -/
@[expose] noncomputable def evalOpConvergenceLocus {d : ℕ}
    (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ) :
    Set (closedBallSet 𝒳 α × EuclideanSpace ℝ (Fin d)) :=
  { p | Tendsto (fun ε : ℝ ↦ (volume.real (Metric.ball p.2 ε))⁻¹ *
      ∫ y in Metric.ball p.2 ε ∩ 𝒳, ofLpWeakDual 𝒳 p.1.1 y ∂volume)
    (𝓝[>] 0) (𝓝 (evalOp 𝒳 p.1.1 p.2)) }

/-- Definitional unfolding of `evalOpConvergenceLocus`. -/
lemma evalOpConvergenceLocus_def {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ) :
    evalOpConvergenceLocus 𝒳 α = { p | Tendsto (fun ε : ℝ ↦ (volume.real (Metric.ball p.2 ε))⁻¹ *
        ∫ y in Metric.ball p.2 ε ∩ 𝒳, ofLpWeakDual 𝒳 p.1.1 y ∂volume)
      (𝓝[>] 0) (𝓝 (evalOp 𝒳 p.1.1 p.2)) } := rfl

/-- Membership characterization for `evalOpConvergenceLocus`. -/
lemma mem_evalOpConvergenceLocus_iff {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    {p : closedBallSet 𝒳 α × EuclideanSpace ℝ (Fin d)} :
    p ∈ evalOpConvergenceLocus 𝒳 α ↔ Tendsto (fun ε : ℝ ↦ (volume.real (Metric.ball p.2 ε))⁻¹ *
        ∫ y in Metric.ball p.2 ε ∩ 𝒳, ofLpWeakDual 𝒳 p.1.1 y ∂volume)
      (𝓝[>] 0) (𝓝 (evalOp 𝒳 p.1.1 p.2)) := Iff.rfl

/-- **Proposition 6, Part 3**: `evalOpConvergenceLocus 𝒳 α` is Borel measurable. -/
theorem measurableSet_evalOpConvergenceLocus {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    (h𝒳 : MeasurableSet 𝒳) (α : ℝ)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))] :
    MeasurableSet (evalOpConvergenceLocus 𝒳 α) := by
  have := secondCountableTopology_closedBallSet 𝒳 α
  have heq : evalOpConvergenceLocus 𝒳 α = { p |
      Filter.liminf (fun n : ℕ ↦ evalApprox 𝒳 p.1.1 n p.2) atTop =
        Filter.limsup (fun n : ℕ ↦ evalApprox 𝒳 p.1.1 n p.2) atTop } := by
    ext p; exact tendsto_ballAvg_iff_liminf_eq_limsup_evalApprox h𝒳 p.1.1 p.2
  rw [heq]
  exact measurableSet_eq_fun (Measurable.liminf fun n ↦ (continuous_evalApprox h𝒳 α n).measurable)
    (Measurable.limsup fun n ↦ (continuous_evalApprox h𝒳 α n).measurable)

/-- **Prop. 6, Part 3 (`\eqref{eq : neg by Fubini}`)**: `(evalOpConvergenceLocus 𝒳 α)ᶜ` is null. -/
theorem measure_prod_compl_evalOpConvergenceLocus_eq_zero {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} (h𝒳 : MeasurableSet 𝒳) (α : ℝ)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    (μ : Measure (closedBallSet 𝒳 α)) :
    (μ.prod (domainMeasure 𝒳)) (evalOpConvergenceLocus 𝒳 α)ᶜ = 0 := by
  rw [Measure.prod_apply (measurableSet_evalOpConvergenceLocus h𝒳 α).compl]
  have hzero : ∀ r : closedBallSet 𝒳 α,
      (domainMeasure 𝒳) (Prod.mk r ⁻¹' (evalOpConvergenceLocus 𝒳 α)ᶜ) = 0 := fun r ↦ by
    refine ae_iff.mp ?_
    filter_upwards [ae_restrict_of_ae (ae_tendsto_evalOp h𝒳 r.1)] with x hx
    simpa [mem_evalOpConvergenceLocus_iff] using hx
  simp only [hzero, lintegral_zero]

/-- **Prop. 6, Part 3 (a.e.)**: `(μ.prod (domainMeasure 𝒳))`-a.e. `(r, x)` converges. -/
theorem ae_tendsto_evalOp_prod {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    (h𝒳 : MeasurableSet 𝒳) (α : ℝ)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    (μ : Measure (closedBallSet 𝒳 α)) :
    ∀ᵐ p ∂(μ.prod (domainMeasure 𝒳)),
      Tendsto (fun ε : ℝ ↦ (volume.real (Metric.ball p.2 ε))⁻¹ *
        ∫ y in Metric.ball p.2 ε ∩ 𝒳, ofLpWeakDual 𝒳 p.1.1 y ∂volume)
        (𝓝[>] 0) (𝓝 (evalOp 𝒳 p.1.1 p.2)) :=
  ae_iff.mpr (measure_prod_compl_evalOpConvergenceLocus_eq_zero h𝒳 α μ)

/-- Full **Proposition 6 (`p: evaluation`)** combining Parts 1, 2, and 3. -/
theorem proposition_evaluation {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    (h𝒳 : MeasurableSet 𝒳) (α : ℝ)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    (μ : Measure (closedBallSet 𝒳 α)) (hμ : μ Set.univ ≤ 1) :
    Measurable (fun p : closedBallSet 𝒳 α × EuclideanSpace ℝ (Fin d) ↦ evalOp 𝒳 p.1.1 p.2) ∧
    Measurable (fun p : closedBallSet 𝒳 α × 𝒳 ↦ evalOp 𝒳 p.1.1 p.2.1) ∧
    (let b := gelfandIntegral μ (fun r : closedBallSet 𝒳 α ↦ r.1)
      ∀ᵐ x ∂(domainMeasure 𝒳),
        ofLpWeakDual 𝒳 b x = evalOp 𝒳 b x ∧ evalOp 𝒳 b x = ∫ r, evalOp 𝒳 r.1 x ∂μ) ∧
    MeasurableSet (evalOpConvergenceLocus 𝒳 α) ∧
    (μ.prod (domainMeasure 𝒳)) (evalOpConvergenceLocus 𝒳 α)ᶜ = 0 :=
  ⟨measurable_evalOp h𝒳 α, measurable_evalOp_subtype h𝒳 α, evalOp_gelfandIntegral_ae_eq h𝒳 μ hμ,
    measurableSet_evalOpConvergenceLocus h𝒳 α,
    measure_prod_compl_evalOpConvergenceLocus_eq_zero h𝒳 α μ⟩

end PointEvaluation

end Papers.arxiv_2507_21769
