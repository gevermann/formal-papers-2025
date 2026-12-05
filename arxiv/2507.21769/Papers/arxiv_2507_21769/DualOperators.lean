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

public import Papers.arxiv_2507_21769.LoewnerOptimization

import Mathlib.MeasureTheory.Integral.Bochner.L1
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Dual Operators, Saddle Function, and Weak Duality (Lemma 12)

Formalization of the primal/dual operator duality, Lagrangian saddle formulation, and Lemma 12
(`lem : I great Itilde`, `FactorizationFisher.tex:3203–3303`) from Amorino and Gloter
(`arXiv:2507.21769v2`):

1. **Primal/dual linear operators and Fubini duality**:
   `unitWeakDual`, `dualOpA`, `dualOpA_continuous`, `dualOpA_continuousMap`, `dualOpAStar`, and
   `dualOpA_integral_eq_dualOpAStar`.
2. **Lagrangian saddle function, primal/dual programs, and non-negativity**:
   `dualSaddleG`, `dualSaddleG_eq_adjoint`, `IsDualFeasible`, `primalFisherSup`, `dualFisherInf`,
   nonemptiness, boundedness, and non-negativity.
3. **Lemma 12 (`lem : I great Itilde`, `dual_weak_duality`)**:
   `dual_eq_sInf_sSup_saddle`, `primal_eq_sSup_sInf_saddle`, and `dual_weak_duality`.

All declarations in this module are proved under standard Lean axioms.
-/

public section

open Filter MeasureTheory ProbabilityTheory InformationTheory Topology TopologicalSpace
open scoped ENNReal NNReal BigOperators Topology Papers.arxiv_2507_21769

namespace Papers.arxiv_2507_21769

/-! ### 1. Operators `A` and `A*` and Fubini Duality -/

section OperatorsAndDuality

/-- Constant unit functional `1_𝒳` in `WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))`. -/
noncomputable def unitWeakDual {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d))) :
    WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)) :=
  toLpWeakDual 𝒳 (memLp_top_const (μ := domainMeasure 𝒳) (1 : ℝ)).toLp

lemma ofLpWeakDual_unitWeakDual_ae {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d))) :
    (ofLpWeakDual 𝒳 (unitWeakDual 𝒳) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[domainMeasure 𝒳]
      fun _ ↦ (1 : ℝ) := by
  rw [unitWeakDual, ofLpWeakDual_toLpWeakDual]
  exact (memLp_top_const (μ := domainMeasure 𝒳) (1 : ℝ)).coeFn_toLp

lemma unitWeakDual_mem_hyperrectSet {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d)))
    {α : ℝ} (hα : 0 ≤ α) : unitWeakDual 𝒳 ∈ hyperrectSet 𝒳 α := by
  rw [mem_hyperrectSet_iff]
  filter_upwards [ofLpWeakDual_unitWeakDual_ae 𝒳] with x hx
  rw [hx]
  exact ⟨le_rfl, Real.one_le_exp hα⟩

lemma unitWeakDual_mem_closedBallSet {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d)))
    {α : ℝ} (hα : 0 ≤ α) : unitWeakDual 𝒳 ∈ closedBallSet 𝒳 α :=
  hyperrectSet_subset_closedBallSet 𝒳 hα (unitWeakDual_mem_hyperrectSet 𝒳 hα)

/-- Linear evaluation operator `A(f)(r) = ∫_𝒳 r(x) f(x) dx = r f`
(`FactorizationFisher.tex:3253`). -/
noncomputable def dualOpA {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d)))
    (f : Lp ℝ 1 (domainMeasure 𝒳))
    (r : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) : ℝ :=
  r f

lemma dualOpA_def {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d)))
    (f : Lp ℝ 1 (domainMeasure 𝒳)) :
    dualOpA 𝒳 f = fun r ↦ r f := by rfl

@[simp]
lemma dualOpA_apply {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d)))
    (f : Lp ℝ 1 (domainMeasure 𝒳)) (r : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) :
    dualOpA 𝒳 f r = r f := by rfl

lemma dualOpA_eq_integral {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d)))
    (f : Lp ℝ 1 (domainMeasure 𝒳)) (r : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) :
    dualOpA 𝒳 f r = ∫ x, ofLpWeakDual 𝒳 r x * f x ∂(domainMeasure 𝒳) :=
  weakDual_apply_eq_integral 𝒳 r f

lemma dualOpA_add {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d)))
    (f g : Lp ℝ 1 (domainMeasure 𝒳)) (r : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) :
    dualOpA 𝒳 (f + g) r = dualOpA 𝒳 f r + dualOpA 𝒳 g r :=
  map_add r f g

lemma dualOpA_smul {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d)))
    (c : ℝ) (f : Lp ℝ 1 (domainMeasure 𝒳)) (r : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) :
    dualOpA 𝒳 (c • f) r = c * dualOpA 𝒳 f r := by
  simp only [dualOpA_apply, map_smul, smul_eq_mul]

lemma dualOpA_unitWeakDual {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d)))
    (f : Lp ℝ 1 (domainMeasure 𝒳)) :
    dualOpA 𝒳 f (unitWeakDual 𝒳) = ∫ x, f x ∂(domainMeasure 𝒳) := by
  rw [dualOpA_eq_integral]
  refine integral_congr_ae ((ofLpWeakDual_unitWeakDual_ae 𝒳).mono fun x hx ↦ ?_)
  dsimp only
  rw [hx, one_mul]

lemma dualOpA_continuous {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d)))
    (f : Lp ℝ 1 (domainMeasure 𝒳)) :
    Continuous (dualOpA 𝒳 f) := by
  rw [dualOpA_def]
  exact WeakDual.eval_continuous f

/-- Continuous-map restriction of `dualOpA 𝒳 f` to `hyperrectSet 𝒳 α`. -/
noncomputable def dualOpA_continuousMap {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    (f : Lp ℝ 1 (domainMeasure 𝒳)) : C(hyperrectSet 𝒳 α, ℝ) :=
  ⟨fun r ↦ dualOpA 𝒳 f r.1, (dualOpA_continuous 𝒳 f).comp continuous_subtype_val⟩

lemma dualOpA_continuousMap_def {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    (f : Lp ℝ 1 (domainMeasure 𝒳)) :
    dualOpA_continuousMap 𝒳 α f =
      ⟨fun r ↦ dualOpA 𝒳 f r.1, (dualOpA_continuous 𝒳 f).comp continuous_subtype_val⟩ := by rfl

@[simp]
lemma dualOpA_continuousMap_apply {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    (f : Lp ℝ 1 (domainMeasure 𝒳)) (r : hyperrectSet 𝒳 α) :
    dualOpA_continuousMap 𝒳 α f r = r.1 f := by rfl

/-- Adjoint operator `A*(μ)(x) = ∫_B̂ e_x(r) μ(dr)` (`FactorizationFisher.tex:3263`). -/
noncomputable def dualOpAStar {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    (μ : Measure (closedBallSet 𝒳 α)) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ r : closedBallSet 𝒳 α, evalOp 𝒳 r.1 x ∂μ

lemma dualOpAStar_def {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    (μ : Measure (closedBallSet 𝒳 α)) :
    dualOpAStar 𝒳 α μ = fun x ↦ ∫ r : closedBallSet 𝒳 α, evalOp 𝒳 r.1 x ∂μ := by rfl

@[simp]
lemma dualOpAStar_apply {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    (μ : Measure (closedBallSet 𝒳 α)) (x : EuclideanSpace ℝ (Fin d)) :
    dualOpAStar 𝒳 α μ x = ∫ r : closedBallSet 𝒳 α, evalOp 𝒳 r.1 x ∂μ := by rfl

lemma stronglyMeasurable_dualOpAStar {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} (h𝒳 : MeasurableSet 𝒳) (α : ℝ)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    (μ : Measure (closedBallSet 𝒳 α)) [SFinite μ] :
    StronglyMeasurable (dualOpAStar 𝒳 α μ) := by
  rw [dualOpAStar_def]
  exact (measurable_evalOp h𝒳 α).stronglyMeasurable.integral_prod_left

lemma abs_dualOpAStar_le {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} (h𝒳 : MeasurableSet 𝒳) {α : ℝ}
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    (μ : Measure (closedBallSet 𝒳 α)) [IsFiniteMeasure μ]
    (x : EuclideanSpace ℝ (Fin d)) :
    |dualOpAStar 𝒳 α μ x| ≤ Real.exp α * μ.real Set.univ := by
  have hm : AEStronglyMeasurable (fun r : closedBallSet 𝒳 α ↦ evalOp 𝒳 r.1 x) μ :=
    ((measurable_evalOp h𝒳 α).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  have hint : Integrable (fun r : closedBallSet 𝒳 α ↦ |evalOp 𝒳 r.1 x|) μ :=
    Integrable.of_bound (continuous_abs.comp_aestronglyMeasurable hm) (Real.exp α)
      (.of_forall fun r ↦ by
        rw [Real.norm_of_nonneg (abs_nonneg _)]
        exact abs_evalOp_le_exp r.2 x)
  rw [dualOpAStar_apply]
  exact abs_integral_le_integral_abs.trans
    ((integral_mono hint (integrable_const (Real.exp α)) fun r ↦
      abs_evalOp_le_exp r.2 x).trans_eq (by simp [mul_comm]))

lemma integrable_dualOpA {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    (f : Lp ℝ 1 (domainMeasure 𝒳)) (μ : Measure (closedBallSet 𝒳 α)) [IsFiniteMeasure μ] :
    Integrable (fun r : closedBallSet 𝒳 α ↦ dualOpA 𝒳 f r.1) μ := by
  have : CompactSpace (closedBallSet 𝒳 α) := compactSpace_closedBallSet 𝒳 α
  exact ((dualOpA_continuous 𝒳 f).comp continuous_subtype_val).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

lemma integrable_mul_dualOpAStar {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} (h𝒳 : MeasurableSet 𝒳) {α : ℝ}
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    (f : Lp ℝ 1 (domainMeasure 𝒳)) (μ : Measure (closedBallSet 𝒳 α)) [IsFiniteMeasure μ] :
    Integrable (fun x ↦ f x * dualOpAStar 𝒳 α μ x) (domainMeasure 𝒳) := by
  refine (memLp_one_iff_integrable.mp (Lp.memLp f)).norm.const_mul
      (Real.exp α * μ.real Set.univ) |>.mono'
    ((Lp.aestronglyMeasurable f).mul
      (stronglyMeasurable_dualOpAStar h𝒳 α μ).aestronglyMeasurable)
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, mul_comm (Real.exp α * μ.real Set.univ)]
  exact mul_le_mul_of_nonneg_left (abs_dualOpAStar_le h𝒳 μ x) (abs_nonneg _)

/-- Fubini duality relation `∫_B̂ A(f)(r) μ(dr) = ∫_𝒳 f(x) A*(μ)(x) dx`
(`FactorizationFisher.tex:3268–3273`). -/
theorem dualOpA_integral_eq_dualOpAStar {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} (h𝒳 : MeasurableSet 𝒳) {α : ℝ}
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    (f : Lp ℝ 1 (domainMeasure 𝒳)) (μ : Measure (closedBallSet 𝒳 α)) [IsFiniteMeasure μ] :
    ∫ r : closedBallSet 𝒳 α, dualOpA 𝒳 f r.1 ∂μ =
      ∫ x, f x * dualOpAStar 𝒳 α μ x ∂(domainMeasure 𝒳) := by
  have hsc : IsWeakStarScalarlyIntegrable (Subtype.val : closedBallSet 𝒳 α → _) μ :=
    isWeakStarScalarlyIntegrable_of_closedBallSet μ measurable_id
  have hgi := gelfandIntegral_apply hsc f
  have hpair := weakDual_apply_eq_integral 𝒳 (gelfandIntegral μ Subtype.val) f
  have hfub :=
    integral_mul_evalOp_eq_gelfandIntegral h𝒳 μ (memLp_one_iff_integrable.mp (Lp.memLp f))
  have hswap : ∫ x, f x * ofLpWeakDual 𝒳 (gelfandIntegral μ Subtype.val) x ∂(domainMeasure 𝒳) =
      ∫ x, ofLpWeakDual 𝒳 (gelfandIntegral μ Subtype.val) x * f x ∂(domainMeasure 𝒳) :=
    integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)
  calc ∫ r : closedBallSet 𝒳 α, dualOpA 𝒳 f r.1 ∂μ
      = gelfandIntegral μ Subtype.val f := hgi.symm
    _ = ∫ x, ofLpWeakDual 𝒳 (gelfandIntegral μ Subtype.val) x * f x ∂(domainMeasure 𝒳) := hpair
    _ = ∫ x, f x * ofLpWeakDual 𝒳 (gelfandIntegral μ Subtype.val) x ∂(domainMeasure 𝒳) :=
        hswap.symm
    _ = ∫ x, f x * dualOpAStar 𝒳 α μ x ∂(domainMeasure 𝒳) := hfub

lemma extremalContNormalized_iff_dualOpAStar {d : ℕ}
    (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    (μ : Measure (closedBallSet 𝒳 α)) :
    extremalContNormalized 𝒳 α μ ↔
      ∀ᵐ x ∂(domainMeasure 𝒳), dualOpAStar 𝒳 α μ x = 1 :=
  extremalContNormalized_iff 𝒳 α

end OperatorsAndDuality

/-! ### 2. Saddle Function, Primal and Dual Problems, Non-Negativity -/

section PrimalDualDefinitions

/-- Lagrangian saddle function `G(f, μ) = ∫_𝒳 f dx - ∫_B̂ (A(f)(r) - i(r)) μ(dr)`
(`FactorizationFisher.tex:3278`). -/
noncomputable def dualSaddleG {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    (p₀ s : EuclideanSpace ℝ (Fin d) → ℝ)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    (f : Lp ℝ 1 (domainMeasure 𝒳)) (μ : Measure (closedBallSet 𝒳 α)) : ℝ :=
  (∫ x, f x ∂(domainMeasure 𝒳)) -
    ∫ r : closedBallSet 𝒳 α, (dualOpA 𝒳 f r.1 - contFisherObj 𝒳 p₀ s r.1) ∂μ

lemma dualSaddleG_def {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    (p₀ s : EuclideanSpace ℝ (Fin d) → ℝ)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    (f : Lp ℝ 1 (domainMeasure 𝒳)) (μ : Measure (closedBallSet 𝒳 α)) :
    dualSaddleG 𝒳 α p₀ s f μ =
      (∫ x, f x ∂(domainMeasure 𝒳)) -
        ∫ r : closedBallSet 𝒳 α, (dualOpA 𝒳 f r.1 - contFisherObj 𝒳 p₀ s r.1) ∂μ := by rfl

lemma integrable_contFisherObj_of_ae_mem_hyperrectSet {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {p₀ s : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp₀_int : Integrable p₀ (domainMeasure 𝒳))
    (hp₀_nn : ∀ᵐ x ∂(domainMeasure 𝒳), 0 ≤ p₀ x)
    (hp₀_one : ∫ x, p₀ x ∂(domainMeasure 𝒳) = 1)
    (hsp_int : Integrable (fun x ↦ s x * p₀ x) (domainMeasure 𝒳))
    {μ : Measure (closedBallSet 𝒳 α)} [IsFiniteMeasure μ]
    (hsupp : ∀ᵐ r ∂μ, r.1 ∈ hyperrectSet 𝒳 α) :
    Integrable (fun r : closedBallSet 𝒳 α ↦ contFisherObj 𝒳 p₀ s r.1) μ := by
  let S : Set (closedBallSet 𝒳 α) := { r : closedBallSet 𝒳 α | r.1 ∈ hyperrectSet 𝒳 α }
  have hcont : ContinuousOn (fun r : closedBallSet 𝒳 α ↦ contFisherObj 𝒳 p₀ s r.1) S :=
    (continuousOn_contFisherObj_hyperrectSet hp₀_int hp₀_nn hp₀_one hsp_int).comp
      continuous_subtype_val.continuousOn fun _ hr ↦ hr
  have haesm : AEStronglyMeasurable (fun r : closedBallSet 𝒳 α ↦ contFisherObj 𝒳 p₀ s r.1) μ := by
    have h1 := hcont.aestronglyMeasurable
      ((isClosed_hyperrectSet 𝒳 α).preimage continuous_subtype_val).measurableSet (μ := μ)
    rwa [Measure.restrict_eq_self_of_ae_mem hsupp] at h1
  let B : ℝ := Real.exp (2 * α) * (∫ x, |s x| * p₀ x ∂(domainMeasure 𝒳)) ^ 2
  refine Integrable.of_bound haesm B (hsupp.mono fun r hr ↦ ?_)
  rw [Real.norm_of_nonneg (contFisherObj_nonneg hp₀_int hp₀_nn hp₀_one hr)]
  exact contFisherObj_le hp₀_int hp₀_nn hp₀_one hsp_int hr

/-- Adjoint representation of `dualSaddleG` (`\eqref{eq : def G saddle function Astar}`,
`FactorizationFisher.tex:3281`). -/
theorem dualSaddleG_eq_adjoint {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} (h𝒳 : MeasurableSet 𝒳) {α : ℝ}
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {p₀ s : EuclideanSpace ℝ (Fin d) → ℝ}
    (f : Lp ℝ 1 (domainMeasure 𝒳)) {μ : Measure (closedBallSet 𝒳 α)} [IsFiniteMeasure μ]
    (hint_i : Integrable (fun r : closedBallSet 𝒳 α ↦ contFisherObj 𝒳 p₀ s r.1) μ) :
    dualSaddleG 𝒳 α p₀ s f μ =
      (∫ x, f x * (1 - dualOpAStar 𝒳 α μ x) ∂(domainMeasure 𝒳)) +
        ∫ r : closedBallSet 𝒳 α, contFisherObj 𝒳 p₀ s r.1 ∂μ := by
  have hf_int : Integrable (f : EuclideanSpace ℝ (Fin d) → ℝ) (domainMeasure 𝒳) :=
    memLp_one_iff_integrable.mp (Lp.memLp f)
  have hfA_int := integrable_mul_dualOpAStar h𝒳 f μ
  have hA_int := integrable_dualOpA 𝒳 α f μ
  have heq_x : (∫ x, f x * (1 - dualOpAStar 𝒳 α μ x) ∂(domainMeasure 𝒳)) =
      (∫ x, f x ∂(domainMeasure 𝒳)) - ∫ x, f x * dualOpAStar 𝒳 α μ x ∂(domainMeasure 𝒳) := by
    rw [show (fun x ↦ f x * (1 - dualOpAStar 𝒳 α μ x)) =
        fun x ↦ f x - f x * dualOpAStar 𝒳 α μ x from funext fun x ↦ by ring,
      integral_sub hf_int hfA_int]
  rw [dualSaddleG_def, integral_sub hA_int hint_i, dualOpA_integral_eq_dualOpAStar h𝒳 f μ, heq_x]
  ring

/-- Dual feasibility predicate `A(f)(r) ≥ i(r)` for all `r ∈ C = hyperrectSet 𝒳 α`
(`\eqref{eq : dual nos notations}`, `FactorizationFisher.tex:1537, 3216`). -/
def IsDualFeasible {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    (p₀ s : EuclideanSpace ℝ (Fin d) → ℝ) (f : Lp ℝ 1 (domainMeasure 𝒳)) : Prop :=
  ∀ r ∈ hyperrectSet 𝒳 α, contFisherObj 𝒳 p₀ s r ≤ dualOpA 𝒳 f r

lemma isDualFeasible_def {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    (p₀ s : EuclideanSpace ℝ (Fin d) → ℝ) (f : Lp ℝ 1 (domainMeasure 𝒳)) :
    IsDualFeasible 𝒳 α p₀ s f =
      (∀ r ∈ hyperrectSet 𝒳 α, contFisherObj 𝒳 p₀ s r ≤ dualOpA 𝒳 f r) := by rfl

lemma isDualFeasible_iff {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    (p₀ s : EuclideanSpace ℝ (Fin d) → ℝ) {f : Lp ℝ 1 (domainMeasure 𝒳)} :
    IsDualFeasible 𝒳 α p₀ s f ↔
      ∀ r ∈ hyperrectSet 𝒳 α, contFisherObj 𝒳 p₀ s r ≤ dualOpA 𝒳 f r := Iff.rfl

/-- Primal optimization value `I*` over `IsAdmissibleHyperrectMeasure 𝒳 α`
(`\eqref{eq : primal nos notations}`). -/
noncomputable def primalFisherSup {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    (p₀ s : EuclideanSpace ℝ (Fin d) → ℝ)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))] : ℝ :=
  sSup { v : ℝ | ∃ μ : Measure (closedBallSet 𝒳 α),
    IsAdmissibleHyperrectMeasure 𝒳 α μ ∧ v = ∫ r : closedBallSet 𝒳 α, contFisherObj 𝒳 p₀ s r.1 ∂μ }

lemma primalFisherSup_def {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    (p₀ s : EuclideanSpace ℝ (Fin d) → ℝ)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))] :
    primalFisherSup 𝒳 α p₀ s =
      sSup { v : ℝ | ∃ μ : Measure (closedBallSet 𝒳 α),
        IsAdmissibleHyperrectMeasure 𝒳 α μ ∧
          v = ∫ r : closedBallSet 𝒳 α, contFisherObj 𝒳 p₀ s r.1 ∂μ } := by rfl

/-- Dual optimization value `Ĩ*` (`\eqref{eq : dual nos notations}`). -/
noncomputable def dualFisherInf {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    (p₀ s : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  sInf { v : ℝ | ∃ f : Lp ℝ 1 (domainMeasure 𝒳),
    IsDualFeasible 𝒳 α p₀ s f ∧ v = ∫ x, f x ∂(domainMeasure 𝒳) }

lemma dualFisherInf_def {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    (p₀ s : EuclideanSpace ℝ (Fin d) → ℝ) :
    dualFisherInf 𝒳 α p₀ s =
      sInf { v : ℝ | ∃ f : Lp ℝ 1 (domainMeasure 𝒳),
        IsDualFeasible 𝒳 α p₀ s f ∧ v = ∫ x, f x ∂(domainMeasure 𝒳) } := by rfl

lemma contFisherObj_unitWeakDual_of_integral_eq_zero {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {p₀ s : EuclideanSpace ℝ (Fin d) → ℝ}
    (hsp_zero : ∫ x, s x * p₀ x ∂(domainMeasure 𝒳) = 0) :
    contFisherObj 𝒳 p₀ s (unitWeakDual 𝒳) = 0 := by
  have hnum : ∫ x, s x * ofLpWeakDual 𝒳 (unitWeakDual 𝒳) x * p₀ x ∂(domainMeasure 𝒳) = 0 := by
    refine (integral_congr_ae ((ofLpWeakDual_unitWeakDual_ae 𝒳).mono fun x hx ↦ ?_)).trans
      hsp_zero
    rw [hx, mul_one]
  rw [contFisherObj_apply, hnum, zero_pow (by norm_num), zero_div]

lemma diracOne_isAdmissibleHyperrectMeasure {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} (h𝒳 : MeasurableSet 𝒳) {α : ℝ} (hα : 0 ≤ α)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))] :
    IsAdmissibleHyperrectMeasure 𝒳 α
      (Measure.dirac ⟨unitWeakDual 𝒳, unitWeakDual_mem_closedBallSet 𝒳 hα⟩) := by
  refine ⟨by simp, by simp [unitWeakDual_mem_hyperrectSet 𝒳 hα],
    (extremalContNormalized_iff 𝒳 α).mpr ?_⟩
  filter_upwards [evalOp_ae_eq_ofLpWeakDual h𝒳 (unitWeakDual 𝒳),
    ofLpWeakDual_unitWeakDual_ae 𝒳] with x hx1 hx2
  have hm : StronglyMeasurable fun r : closedBallSet 𝒳 α ↦ evalOp 𝒳 r.1 x :=
    ((measurable_evalOp h𝒳 α).comp (measurable_id.prodMk measurable_const)).stronglyMeasurable
  rw [integral_dirac' _ _ hm, hx1, hx2]

lemma nonempty_primalFisherSup {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} (h𝒳 : MeasurableSet 𝒳) {α : ℝ} (hα : 0 ≤ α)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    (p₀ s : EuclideanSpace ℝ (Fin d) → ℝ) :
    { v : ℝ | ∃ μ : Measure (closedBallSet 𝒳 α),
      IsAdmissibleHyperrectMeasure 𝒳 α μ ∧
        v = ∫ r : closedBallSet 𝒳 α, contFisherObj 𝒳 p₀ s r.1 ∂μ }.Nonempty :=
  ⟨_, Measure.dirac ⟨unitWeakDual 𝒳, unitWeakDual_mem_closedBallSet 𝒳 hα⟩,
    diracOne_isAdmissibleHyperrectMeasure h𝒳 hα, rfl⟩

lemma bddAbove_primalFisherSup {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {p₀ s : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp₀_int : Integrable p₀ (domainMeasure 𝒳))
    (hp₀_nn : ∀ᵐ x ∂(domainMeasure 𝒳), 0 ≤ p₀ x)
    (hp₀_one : ∫ x, p₀ x ∂(domainMeasure 𝒳) = 1)
    (hsp_int : Integrable (fun x ↦ s x * p₀ x) (domainMeasure 𝒳)) :
    BddAbove { v : ℝ | ∃ μ : Measure (closedBallSet 𝒳 α),
      IsAdmissibleHyperrectMeasure 𝒳 α μ ∧
        v = ∫ r : closedBallSet 𝒳 α, contFisherObj 𝒳 p₀ s r.1 ∂μ } := by
  let B : ℝ := Real.exp (2 * α) * (∫ x, |s x| * p₀ x ∂(domainMeasure 𝒳)) ^ 2
  refine ⟨B, ?_⟩
  rintro _ ⟨μ, ⟨hμ_le, hμ_hyp, _⟩, rfl⟩
  have : IsFiniteMeasure μ := ⟨hμ_le.trans_lt (by norm_num)⟩
  have hint := integrable_contFisherObj_of_ae_mem_hyperrectSet hp₀_int hp₀_nn hp₀_one hsp_int hμ_hyp
  have hreal_le : μ.real Set.univ ≤ 1 := by
    simpa [measureReal_def] using ENNReal.toReal_mono ENNReal.one_ne_top hμ_le
  exact (integral_mono_ae hint (integrable_const B)
    (hμ_hyp.mono fun r hr ↦ contFisherObj_le hp₀_int hp₀_nn hp₀_one hsp_int hr)).trans
    (by simpa [mul_comm] using mul_le_mul_of_nonneg_left hreal_le (by positivity : 0 ≤ B))

lemma primalFisherSup_nonneg {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} (h𝒳 : MeasurableSet 𝒳) {α : ℝ} (hα : 0 ≤ α)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {p₀ s : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp₀_int : Integrable p₀ (domainMeasure 𝒳))
    (hp₀_nn : ∀ᵐ x ∂(domainMeasure 𝒳), 0 ≤ p₀ x)
    (hp₀_one : ∫ x, p₀ x ∂(domainMeasure 𝒳) = 1)
    (hsp_int : Integrable (fun x ↦ s x * p₀ x) (domainMeasure 𝒳)) :
    0 ≤ primalFisherSup 𝒳 α p₀ s := by
  let μ₀ : Measure (closedBallSet 𝒳 α) :=
    Measure.dirac ⟨unitWeakDual 𝒳, unitWeakDual_mem_closedBallSet 𝒳 hα⟩
  have hμ₀ := diracOne_isAdmissibleHyperrectMeasure h𝒳 hα
  exact (integral_nonneg_of_ae (hμ₀.2.1.mono fun r hr ↦
    contFisherObj_nonneg hp₀_int hp₀_nn hp₀_one hr)).trans
    (le_csSup (bddAbove_primalFisherSup hp₀_int hp₀_nn hp₀_one hsp_int) ⟨μ₀, hμ₀, rfl⟩)

lemma zero_le_integral_of_isDualFeasible {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ} (hα : 0 ≤ α)
    {p₀ s : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp₀_int : Integrable p₀ (domainMeasure 𝒳))
    (hp₀_nn : ∀ᵐ x ∂(domainMeasure 𝒳), 0 ≤ p₀ x)
    (hp₀_one : ∫ x, p₀ x ∂(domainMeasure 𝒳) = 1)
    {f : Lp ℝ 1 (domainMeasure 𝒳)} (hf : IsDualFeasible 𝒳 α p₀ s f) :
    0 ≤ ∫ x, f x ∂(domainMeasure 𝒳) := by
  have hr₀ := unitWeakDual_mem_hyperrectSet 𝒳 hα
  calc (0 : ℝ) ≤ contFisherObj 𝒳 p₀ s (unitWeakDual 𝒳) :=
          contFisherObj_nonneg hp₀_int hp₀_nn hp₀_one hr₀
    _ ≤ dualOpA 𝒳 f (unitWeakDual 𝒳) := hf (unitWeakDual 𝒳) hr₀
    _ = ∫ x, f x ∂(domainMeasure 𝒳) := dualOpA_unitWeakDual 𝒳 f

lemma bddBelow_dualFisherInf {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ} (hα : 0 ≤ α)
    {p₀ s : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp₀_int : Integrable p₀ (domainMeasure 𝒳))
    (hp₀_nn : ∀ᵐ x ∂(domainMeasure 𝒳), 0 ≤ p₀ x)
    (hp₀_one : ∫ x, p₀ x ∂(domainMeasure 𝒳) = 1) :
    BddBelow { v : ℝ | ∃ f : Lp ℝ 1 (domainMeasure 𝒳),
      IsDualFeasible 𝒳 α p₀ s f ∧ v = ∫ x, f x ∂(domainMeasure 𝒳) } :=
  ⟨0, by rintro _ ⟨f, hf,
    rfl⟩; exact zero_le_integral_of_isDualFeasible hα hp₀_int hp₀_nn hp₀_one hf⟩

lemma exists_dualFeasible {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    {p₀ s : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp₀_int : Integrable p₀ (domainMeasure 𝒳))
    (hp₀_nn : ∀ᵐ x ∂(domainMeasure 𝒳), 0 ≤ p₀ x)
    (hp₀_one : ∫ x, p₀ x ∂(domainMeasure 𝒳) = 1)
    (hsp_int : Integrable (fun x ↦ s x * p₀ x) (domainMeasure 𝒳)) :
    ∃ f : Lp ℝ 1 (domainMeasure 𝒳), IsDualFeasible 𝒳 α p₀ s f := by
  let B : ℝ := Real.exp (2 * α) * (∫ x, |s x| * p₀ x ∂(domainMeasure 𝒳)) ^ 2
  let φ : Lp ℝ 1 (domainMeasure 𝒳) := (memLp_one_iff_integrable.mpr hp₀_int).toLp p₀
  refine ⟨B • φ, fun r hr ↦ ?_⟩
  have htp := (tildeP_mem_Icc_of_mem_hyperrectSet hp₀_int hp₀_nn hp₀_one hr).1
  rw [dualOpA_smul, dualOpA_apply, ← tildeP_eq_weakDual_apply hp₀_int r]
  exact (contFisherObj_le hp₀_int hp₀_nn hp₀_one hsp_int hr).trans
    (le_mul_of_one_le_right (by positivity) htp)

lemma nonempty_dualFisherInf {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    {p₀ s : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp₀_int : Integrable p₀ (domainMeasure 𝒳))
    (hp₀_nn : ∀ᵐ x ∂(domainMeasure 𝒳), 0 ≤ p₀ x)
    (hp₀_one : ∫ x, p₀ x ∂(domainMeasure 𝒳) = 1)
    (hsp_int : Integrable (fun x ↦ s x * p₀ x) (domainMeasure 𝒳)) :
    { v : ℝ | ∃ f : Lp ℝ 1 (domainMeasure 𝒳),
      IsDualFeasible 𝒳 α p₀ s f ∧ v = ∫ x, f x ∂(domainMeasure 𝒳) }.Nonempty :=
  let ⟨f, hf⟩ := exists_dualFeasible (α := α) hp₀_int hp₀_nn hp₀_one hsp_int
  ⟨_, f, hf, rfl⟩

lemma dualFisherInf_nonneg {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ} (hα : 0 ≤ α)
    {p₀ s : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp₀_int : Integrable p₀ (domainMeasure 𝒳))
    (hp₀_nn : ∀ᵐ x ∂(domainMeasure 𝒳), 0 ≤ p₀ x)
    (hp₀_one : ∫ x, p₀ x ∂(domainMeasure 𝒳) = 1)
    (hsp_int : Integrable (fun x ↦ s x * p₀ x) (domainMeasure 𝒳)) :
    0 ≤ dualFisherInf 𝒳 α p₀ s :=
  le_csInf (nonempty_dualFisherInf hp₀_int hp₀_nn hp₀_one hsp_int)
    (by rintro _ ⟨f, hf,
      rfl⟩; exact zero_le_integral_of_isDualFeasible hα hp₀_int hp₀_nn hp₀_one hf)

end PrimalDualDefinitions

/-! ### 3. Saddle Characterizations and Lemma 12 (`dual_weak_duality`) -/

section WeakDuality

private def hyperrectMeasures {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))] :
    Set (Measure (closedBallSet 𝒳 α)) :=
  { μ | IsFiniteMeasure μ ∧ ∀ᵐ r ∂μ, r.1 ∈ hyperrectSet 𝒳 α }

private lemma iSup_dualSaddleG_of_isDualFeasible {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {p₀ s : EuclideanSpace ℝ (Fin d) → ℝ}
    {f : Lp ℝ 1 (domainMeasure 𝒳)} (hf : IsDualFeasible 𝒳 α p₀ s f) :
    (⨆ μ ∈ hyperrectMeasures 𝒳 α, (dualSaddleG 𝒳 α p₀ s f μ : EReal)) =
      ((∫ x, f x ∂(domainMeasure 𝒳) : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun μ ⟨hfin, hsupp⟩ ↦ EReal.coe_le_coe_iff.mpr ?_
    have hnn : 0 ≤ ∫ r : closedBallSet 𝒳 α, (dualOpA 𝒳 f r.1 - contFisherObj 𝒳 p₀ s r.1) ∂μ :=
      integral_nonneg_of_ae (hsupp.mono fun r hr ↦ sub_nonneg.mpr (hf r.1 hr))
    rw [dualSaddleG_def]; linarith
  · refine le_iSup₂_of_le (0 : Measure (closedBallSet 𝒳 α)) ⟨inferInstance, by simp⟩
      (EReal.coe_le_coe_iff.mpr (by simp [dualSaddleG_def]))

private lemma iSup_dualSaddleG_of_not_isDualFeasible {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ} (hα : 0 ≤ α)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {p₀ s : EuclideanSpace ℝ (Fin d) → ℝ}
    {f : Lp ℝ 1 (domainMeasure 𝒳)} (hf : ¬ IsDualFeasible 𝒳 α p₀ s f) :
    (⨆ μ ∈ hyperrectMeasures 𝒳 α, (dualSaddleG 𝒳 α p₀ s f μ : EReal)) = ⊤ := by
  rw [IsDualFeasible] at hf; push Not at hf
  obtain ⟨r₀, hr₀, hr₀_lt⟩ := hf
  let r₀B : closedBallSet 𝒳 α := ⟨r₀, hyperrectSet_subset_closedBallSet 𝒳 hα hr₀⟩
  let δ : ℝ := contFisherObj 𝒳 p₀ s r₀ - dualOpA 𝒳 f r₀
  have hδ : 0 < δ := sub_pos.mpr hr₀_lt
  rw [iSup₂_eq_top]
  intro b hb
  induction b using EReal.rec with
  | bot => exact ⟨0, ⟨inferInstance, by simp⟩, by simp [dualSaddleG_def]⟩
  | top => exact absurd hb (lt_irrefl _)
  | coe r =>
    let t : ℝ := max 0 ((r - (∫ x, f x ∂(domainMeasure 𝒳)) + 1) / δ)
    have ht : 0 ≤ t := le_max_left 0 _
    let μt : Measure (closedBallSet 𝒳 α) := ENNReal.ofReal t • Measure.dirac r₀B
    have hμt_hyp : ∀ᵐ r ∂μt, r.1 ∈ hyperrectSet 𝒳 α := by
      rw [ae_iff]
      change (ENNReal.ofReal t • Measure.dirac r₀B) (Subtype.val ⁻¹' hyperrectSet 𝒳 α)ᶜ = 0
      rw [smul_apply, Measure.dirac_apply' _
        ((isClosed_hyperrectSet 𝒳 α).preimage continuous_subtype_val).measurableSet.compl]
      simp [r₀B, hr₀]
    have hval : dualSaddleG 𝒳 α p₀ s f μt = (∫ x, f x ∂(domainMeasure 𝒳)) + t * δ := by
      rw [dualSaddleG_def, integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal ht,
        smul_eq_mul]
      dsimp only [r₀B, δ]; ring
    have hgt : r < dualSaddleG 𝒳 α p₀ s f μt := by
      rw [hval]
      have h2 : ((r - (∫ x, f x ∂(domainMeasure 𝒳)) + 1) / δ) * δ ≤ t * δ :=
        mul_le_mul_of_nonneg_right (le_max_right 0 _) hδ.le
      rw [div_mul_cancel₀ _ hδ.ne'] at h2; linarith
    exact ⟨μt, ⟨⟨by simp [μt]⟩, hμt_hyp⟩, EReal.coe_lt_coe_iff.mpr hgt⟩

/-- Saddle-function characterization of `dualFisherInf` (`\eqref{Eq : tilde I as inf sup}`,
`FactorizationFisher.tex:3294`). -/
theorem dual_eq_sInf_sSup_saddle {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ} (hα : 0 ≤ α)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {p₀ s : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp₀_int : Integrable p₀ (domainMeasure 𝒳))
    (hp₀_nn : ∀ᵐ x ∂(domainMeasure 𝒳), 0 ≤ p₀ x)
    (hp₀_one : ∫ x, p₀ x ∂(domainMeasure 𝒳) = 1)
    (hsp_int : Integrable (fun x ↦ s x * p₀ x) (domainMeasure 𝒳)) :
    ((dualFisherInf 𝒳 α p₀ s : ℝ) : EReal) =
      ⨅ f : Lp ℝ 1 (domainMeasure 𝒳),
        ⨆ μ ∈ { μ : Measure (closedBallSet 𝒳 α) |
          IsFiniteMeasure μ ∧ ∀ᵐ r ∂μ, r.1 ∈ hyperrectSet 𝒳 α },
          (dualSaddleG 𝒳 α p₀ s f μ : EReal) := by
  have hbdd := bddBelow_dualFisherInf (p₀ := p₀) (s := s) hα hp₀_int hp₀_nn hp₀_one
  change _ = ⨅ f : Lp ℝ 1 (domainMeasure 𝒳),
    ⨆ μ ∈ hyperrectMeasures 𝒳 α, (dualSaddleG 𝒳 α p₀ s f μ : EReal)
  refine le_antisymm ?_ ?_
  · refine le_iInf fun f ↦ ?_
    by_cases hf : IsDualFeasible 𝒳 α p₀ s f
    · rw [iSup_dualSaddleG_of_isDualFeasible hf]
      exact EReal.coe_le_coe_iff.mpr (csInf_le hbdd ⟨f, hf, rfl⟩)
    · rw [iSup_dualSaddleG_of_not_isDualFeasible hα hf]; exact le_top
  · by_contra hlt; rw [not_le] at hlt
    obtain ⟨c, hc1, hc2⟩ := EReal.exists_between_coe_real hlt
    obtain ⟨_, ⟨f, hf, rfl⟩, hf_lt⟩ := exists_lt_of_csInf_lt
      (nonempty_dualFisherInf hp₀_int hp₀_nn hp₀_one hsp_int) (EReal.coe_lt_coe_iff.mp hc1)
    have hle : (⨅ f : Lp ℝ 1 (domainMeasure 𝒳),
        ⨆ μ ∈ hyperrectMeasures 𝒳 α, (dualSaddleG 𝒳 α p₀ s f μ : EReal)) ≤
        ((∫ x, f x ∂(domainMeasure 𝒳) : ℝ) : EReal) :=
      iInf_le_of_le f (by rw [iSup_dualSaddleG_of_isDualFeasible hf])
    exact lt_irrefl (c : EReal) (hc2.trans_le (hle.trans (EReal.coe_le_coe_iff.mpr hf_lt.le)))

private lemma exists_finite_pos_measure_subset_of_pos {Ω : Type*} [MeasurableSpace Ω]
    (dm : Measure Ω) [SigmaFinite dm] {E : Set Ω} (hE_meas : MeasurableSet E)
    (hE_ne : dm E ≠ 0) :
    ∃ n : ℕ, MeasurableSet (E ∩ spanningSets dm n) ∧
      dm (E ∩ spanningSets dm n) < ∞ ∧ 0 < dm (E ∩ spanningSets dm n) := by
  have hEx : ∃ n : ℕ, dm (E ∩ spanningSets dm n) ≠ 0 := by
    by_contra hall; push Not at hall
    have hsub : E ⊆ ⋃ n : ℕ, E ∩ spanningSets dm n := by
      rw [← Set.inter_iUnion, iUnion_spanningSets, Set.inter_univ]
    exact hE_ne (measure_mono_null hsub (measure_iUnion_null hall))
  obtain ⟨n, hn⟩ := hEx
  exact ⟨n, hE_meas.inter (measurableSet_spanningSets dm n),
    (measure_mono Set.inter_subset_right).trans_lt (measure_spanningSets_lt_top dm n),
    pos_iff_ne_zero.mpr hn⟩

private lemma exists_setIntegral_neg_of_not_normalized {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} (h𝒳 : MeasurableSet 𝒳) {α : ℝ}
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {μ : Measure (closedBallSet 𝒳 α)} [IsFiniteMeasure μ]
    (hnot : ¬ extremalContNormalized 𝒳 α μ) :
    ∃ (S : Set (EuclideanSpace ℝ (Fin d))) (c : ℝ),
      MeasurableSet S ∧ domainMeasure 𝒳 S < ∞ ∧
        ∫ x in S, c * (1 - dualOpAStar 𝒳 α μ x) ∂(domainMeasure 𝒳) < 0 := by
  let dm := domainMeasure 𝒳
  let h : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ 1 - dualOpAStar 𝒳 α μ x
  have hm_h : Measurable h :=
    measurable_const.sub (stronglyMeasurable_dualOpAStar h𝒳 α μ).measurable
  have h_bd : ∀ x, |h x| ≤ 1 + Real.exp α * μ.real Set.univ := fun x ↦
    (abs_sub _ _).trans (by simpa [abs_one] using add_le_add_left (abs_dualOpAStar_le h𝒳 μ x) 1)
  have hE_ne : dm { x | h x ≠ 0 } ≠ 0 := fun h0 ↦ hnot
    ((extremalContNormalized_iff_dualOpAStar 𝒳 α μ).mpr
      ((ae_iff.mpr h0).mono fun x hx ↦ by dsimp only [h] at hx; linarith))
  have hE_eq : { x | h x ≠ 0 } = h ⁻¹' Set.Ioi 0 ∪ h ⁻¹' Set.Iio 0 := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_preimage, Set.mem_Ioi,
      Set.mem_Iio, ne_iff_lt_or_gt]; tauto
  have h_or : dm (h ⁻¹' Set.Ioi 0) ≠ 0 ∨ dm (h ⁻¹' Set.Iio 0) ≠ 0 := by
    by_contra hboth; push Not at hboth
    exact hE_ne (measure_mono_null (by rw [hE_eq]) (measure_union_null hboth.1 hboth.2))
  rcases h_or with hpos | hneg
  · obtain ⟨n, hSm, hStop, hSpos⟩ :=
      exists_finite_pos_measure_subset_of_pos dm (hm_h measurableSet_Ioi) hpos
    let S := h ⁻¹' Set.Ioi 0 ∩ spanningSets dm n
    have : IsFiniteMeasure (dm.restrict S) := ⟨by rwa [Measure.restrict_apply_univ]⟩
    have hint_S : IntegrableOn h S dm := Integrable.of_bound hm_h.aestronglyMeasurable.restrict
      (1 + Real.exp α * μ.real Set.univ) (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact h_bd x)
    have hsupp : Function.support h ∩ S = S := by
      ext x; simp only [Set.mem_inter_iff, Function.mem_support, ne_eq, and_iff_right_iff_imp]
      intro hx h0; exact (hx.1 : 0 < h x).ne' h0
    have hpos_int : 0 < ∫ x in S, h x ∂dm := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        (ae_restrict_of_forall_mem hSm fun _ hx ↦ (hx.1 : 0 < h _).le) hint_S, hsupp]
      exact hSpos
    refine ⟨S, -1, hSm, hStop, ?_⟩
    rw [integral_congr_ae (.of_forall fun x ↦ show (-1 : ℝ) * h x = -h x by ring), integral_neg]
    linarith
  · obtain ⟨n, hSm, hStop, hSpos⟩ :=
      exists_finite_pos_measure_subset_of_pos dm (hm_h measurableSet_Iio) hneg
    let S := h ⁻¹' Set.Iio 0 ∩ spanningSets dm n
    have : IsFiniteMeasure (dm.restrict S) := ⟨by rwa [Measure.restrict_apply_univ]⟩
    have hint_S : IntegrableOn (fun x ↦ -h x) S dm := Integrable.of_bound
      hm_h.neg.aestronglyMeasurable.restrict (1 + Real.exp α * μ.real Set.univ)
      (.of_forall fun x ↦ by rw [Real.norm_eq_abs, abs_neg]; exact h_bd x)
    have hsupp : Function.support (fun x ↦ -h x) ∩ S = S := by
      ext x; simp only [Set.mem_inter_iff, Function.mem_support, ne_eq, neg_eq_zero,
        and_iff_right_iff_imp]
      intro hx h0; exact (hx.1 : h x < 0).ne h0
    have hpos_int : 0 < ∫ x in S, -h x ∂dm := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        (ae_restrict_of_forall_mem hSm fun _ hx ↦ neg_nonneg.mpr (hx.1 : h _ < 0).le)
        hint_S, hsupp]
      exact hSpos
    refine ⟨S, 1, hSm, hStop, ?_⟩
    rw [integral_neg] at hpos_int
    rw [integral_congr_ae (.of_forall fun x ↦ one_mul (h x))]
    linarith

private lemma iInf_dualSaddleG_of_not_normalized {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} (h𝒳 : MeasurableSet 𝒳) {α : ℝ}
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {p₀ s : EuclideanSpace ℝ (Fin d) → ℝ}
    {μ : Measure (closedBallSet 𝒳 α)} [IsFiniteMeasure μ]
    (hint_i : Integrable (fun r : closedBallSet 𝒳 α ↦ contFisherObj 𝒳 p₀ s r.1) μ)
    (hnot : ¬ extremalContNormalized 𝒳 α μ) :
    (⨅ f : Lp ℝ 1 (domainMeasure 𝒳), (dualSaddleG 𝒳 α p₀ s f μ : EReal)) = ⊥ := by
  let dm := domainMeasure 𝒳
  obtain ⟨S, c, hSm, hStop, hneg_int⟩ := exists_setIntegral_neg_of_not_normalized h𝒳 hnot
  let g₀ : Lp ℝ 1 dm := indicatorConstLp 1 hSm hStop.ne c
  have hg₀_eq : ∫ x, g₀ x * (1 - dualOpAStar 𝒳 α μ x) ∂dm =
      ∫ x in S, c * (1 - dualOpAStar 𝒳 α μ x) ∂dm := by
    have hae : (fun x ↦ g₀ x * (1 - dualOpAStar 𝒳 α μ x)) =ᵐ[dm]
        S.indicator (fun x ↦ c * (1 - dualOpAStar 𝒳 α μ x)) := by
      filter_upwards [indicatorConstLp_coeFn (p := (1 : ℝ≥0∞)) (μ := dm)
        (hs := hSm) (hμs := hStop.ne) (c := c)] with x hx
      dsimp only [g₀]; rw [hx]; by_cases hxS : x ∈ S <;> simp [Set.indicator, hxS]
    rw [integral_congr_ae hae, integral_indicator hSm]
  let slope : ℝ := ∫ x, g₀ x * (1 - dualOpAStar 𝒳 α μ x) ∂dm
  have hslope : slope < 0 := by dsimp only [slope]; rw [hg₀_eq]; exact hneg_int
  let I_r : ℝ := ∫ r : closedBallSet 𝒳 α, contFisherObj 𝒳 p₀ s r.1 ∂μ
  rw [iInf_eq_bot]
  intro b hb
  induction b using EReal.rec with
  | bot => exact absurd hb (lt_irrefl _)
  | top => exact ⟨0, EReal.coe_lt_top _⟩
  | coe r =>
    let t : ℝ := max 0 ((I_r - r + 1) / (-slope))
    have hG : dualSaddleG 𝒳 α p₀ s (t • g₀) μ = t * slope + I_r := by
      rw [dualSaddleG_eq_adjoint h𝒳 (t • g₀) hint_i]
      have hae_smul : (fun x ↦ (t • g₀) x * (1 - dualOpAStar 𝒳 α μ x)) =ᵐ[dm]
          fun x ↦ t * (g₀ x * (1 - dualOpAStar 𝒳 α μ x)) :=
        (Lp.coeFn_smul t g₀).mono fun x hx ↦ by
          dsimp only; rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]
      rw [integral_congr_ae hae_smul, integral_const_mul]
    have hlt : dualSaddleG 𝒳 α p₀ s (t • g₀) μ < r := by
      rw [hG]
      have h2 : ((I_r - r + 1) / (-slope)) * (-slope) ≤ t * (-slope) :=
        mul_le_mul_of_nonneg_right (le_max_right 0 _) (neg_pos.mpr hslope).le
      rw [div_mul_cancel₀ _ (neg_pos.mpr hslope).ne'] at h2; linarith
    exact ⟨t • g₀, EReal.coe_lt_coe_iff.mpr hlt⟩

lemma iSup_iInf_dualSaddleG_le_primal {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} (h𝒳 : MeasurableSet 𝒳) {α : ℝ}
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {p₀ s : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp₀_int : Integrable p₀ (domainMeasure 𝒳))
    (hp₀_nn : ∀ᵐ x ∂(domainMeasure 𝒳), 0 ≤ p₀ x)
    (hp₀_one : ∫ x, p₀ x ∂(domainMeasure 𝒳) = 1)
    (hsp_int : Integrable (fun x ↦ s x * p₀ x) (domainMeasure 𝒳))
    {P_set : Set (Measure (closedBallSet 𝒳 α))}
    (hP_sub : ∀ μ ∈ P_set, IsFiniteMeasure μ ∧ ∀ᵐ r ∂μ, r.1 ∈ hyperrectSet 𝒳 α) :
    (⨆ μ ∈ P_set, ⨅ f : Lp ℝ 1 (domainMeasure 𝒳), (dualSaddleG 𝒳 α p₀ s f μ : EReal)) ≤
      ((primalFisherSup 𝒳 α p₀ s : ℝ) : EReal) := by
  have h𝒳_pos : domainMeasure 𝒳 ≠ 0 := fun h0 ↦
    zero_ne_one (by rwa [h0, integral_zero_measure] at hp₀_one)
  have hbdd := bddAbove_primalFisherSup (α := α) hp₀_int hp₀_nn hp₀_one hsp_int
  refine iSup₂_le fun μ hμ ↦ ?_
  obtain ⟨_, hsupp⟩ := hP_sub μ hμ
  have hint_i :=
    integrable_contFisherObj_of_ae_mem_hyperrectSet hp₀_int hp₀_nn hp₀_one hsp_int hsupp
  by_cases hnorm : extremalContNormalized 𝒳 α μ
  · have hmass := mass_bounds_of_extremalContNormalized h𝒳 h𝒳_pos hsupp hnorm
    have hμ_le : μ Set.univ ≤ 1 := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ Set.univ), ← measureReal_def]
      exact (ENNReal.ofReal_le_ofReal hmass.2).trans_eq ENNReal.ofReal_one
    have hG0 : dualSaddleG 𝒳 α p₀ s 0 μ =
        ∫ r : closedBallSet 𝒳 α, contFisherObj 𝒳 p₀ s r.1 ∂μ := by
      rw [dualSaddleG_eq_adjoint h𝒳 0 hint_i]
      have hae0 : (fun x ↦ (0 : Lp ℝ 1 (domainMeasure 𝒳)) x * (1 - dualOpAStar 𝒳 α μ x)) =ᵐ[
          domainMeasure 𝒳] fun _ ↦ (0 : ℝ) :=
        (Lp.coeFn_zero (E := ℝ) 1 (domainMeasure 𝒳)).mono fun x hx ↦ by
          dsimp only; rw [hx, Pi.zero_apply, zero_mul]
      rw [integral_congr_ae hae0, integral_zero, zero_add]
    exact (iInf_le _ 0).trans (by
      rw [hG0]; exact EReal.coe_le_coe_iff.mpr (le_csSup hbdd ⟨μ, ⟨hμ_le, hsupp, hnorm⟩, rfl⟩))
  · rw [iInf_dualSaddleG_of_not_normalized h𝒳 hint_i hnorm]; exact bot_le

lemma primal_le_iSup_iInf_dualSaddleG {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} (h𝒳 : MeasurableSet 𝒳) {α : ℝ} (hα : 0 ≤ α)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {p₀ s : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp₀_int : Integrable p₀ (domainMeasure 𝒳))
    (hp₀_nn : ∀ᵐ x ∂(domainMeasure 𝒳), 0 ≤ p₀ x)
    (hp₀_one : ∫ x, p₀ x ∂(domainMeasure 𝒳) = 1)
    (hsp_int : Integrable (fun x ↦ s x * p₀ x) (domainMeasure 𝒳))
    {P_set : Set (Measure (closedBallSet 𝒳 α))}
    (hP_adm : ∀ μ : Measure (closedBallSet 𝒳 α), IsAdmissibleHyperrectMeasure 𝒳 α μ → μ ∈ P_set) :
    ((primalFisherSup 𝒳 α p₀ s : ℝ) : EReal) ≤
      ⨆ μ ∈ P_set, ⨅ f : Lp ℝ 1 (domainMeasure 𝒳), (dualSaddleG 𝒳 α p₀ s f μ : EReal) := by
  have hne := nonempty_primalFisherSup h𝒳 hα p₀ s
  have h_each : ∀ μ : Measure (closedBallSet 𝒳 α), IsAdmissibleHyperrectMeasure 𝒳 α μ →
      ((∫ r : closedBallSet 𝒳 α, contFisherObj 𝒳 p₀ s r.1 ∂μ : ℝ) : EReal) ≤
        ⨆ ν ∈ P_set, ⨅ f : Lp ℝ 1 (domainMeasure 𝒳), (dualSaddleG 𝒳 α p₀ s f ν : EReal) := by
    intro μ hμ
    have : IsFiniteMeasure μ := ⟨hμ.1.trans_lt (by norm_num)⟩
    have hint_i := integrable_contFisherObj_of_ae_mem_hyperrectSet hp₀_int hp₀_nn hp₀_one hsp_int
      hμ.2.1
    have hconst : ∀ f : Lp ℝ 1 (domainMeasure 𝒳),
        dualSaddleG 𝒳 α p₀ s f μ = ∫ r : closedBallSet 𝒳 α, contFisherObj 𝒳 p₀ s r.1 ∂μ := by
      intro f
      rw [dualSaddleG_eq_adjoint h𝒳 f hint_i]
      have hae : (fun x ↦ f x * (1 - dualOpAStar 𝒳 α μ x)) =ᵐ[domainMeasure 𝒳]
          fun _ ↦ (0 : ℝ) :=
        ((extremalContNormalized_iff_dualOpAStar 𝒳 α μ).mp hμ.2.2).mono fun x hx ↦ by
          dsimp only; rw [hx, sub_self, mul_zero]
      rw [integral_congr_ae hae, integral_zero, zero_add]
    exact le_iSup₂_of_le μ (hP_adm μ hμ) (le_iInf fun f ↦ by rw [hconst f])
  by_contra hlt; rw [not_le] at hlt
  obtain ⟨c, hc1, hc2⟩ := EReal.exists_between_coe_real hlt
  obtain ⟨_, ⟨μ, hμ, rfl⟩, hv⟩ := exists_lt_of_lt_csSup hne (EReal.coe_lt_coe_iff.mp hc2)
  exact lt_irrefl (c : EReal) (((EReal.coe_lt_coe_iff.mpr hv).trans_le (h_each μ hμ)).trans hc1)

/-- Saddle-function characterization of `primalFisherSup` (`FactorizationFisher.tex:3300`). -/
theorem primal_eq_sSup_sInf_saddle {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} (h𝒳 : MeasurableSet 𝒳) {α : ℝ} (hα : 0 ≤ α)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {p₀ s : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp₀_int : Integrable p₀ (domainMeasure 𝒳))
    (hp₀_nn : ∀ᵐ x ∂(domainMeasure 𝒳), 0 ≤ p₀ x)
    (hp₀_one : ∫ x, p₀ x ∂(domainMeasure 𝒳) = 1)
    (hsp_int : Integrable (fun x ↦ s x * p₀ x) (domainMeasure 𝒳)) :
    ((primalFisherSup 𝒳 α p₀ s : ℝ) : EReal) =
      ⨆ μ ∈ { μ : Measure (closedBallSet 𝒳 α) |
        IsFiniteMeasure μ ∧ ∀ᵐ r ∂μ, r.1 ∈ hyperrectSet 𝒳 α },
        ⨅ f : Lp ℝ 1 (domainMeasure 𝒳), (dualSaddleG 𝒳 α p₀ s f μ : EReal) :=
  le_antisymm
    (primal_le_iSup_iInf_dualSaddleG (P_set := hyperrectMeasures 𝒳 α)
      h𝒳 hα hp₀_int hp₀_nn hp₀_one hsp_int
      fun _ hμ ↦ ⟨⟨hμ.1.trans_lt (by norm_num)⟩, hμ.2.1⟩)
    (iSup_iInf_dualSaddleG_le_primal (P_set := hyperrectMeasures 𝒳 α)
      h𝒳 hp₀_int hp₀_nn hp₀_one hsp_int fun _ h ↦ h)

/-- **Lemma 12 (`lem : I great Itilde`, `FactorizationFisher.tex:3287–3303`)**:
weak duality `I* ≤ Ĩ*`. -/
theorem dual_weak_duality {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} (h𝒳 : MeasurableSet 𝒳) {α : ℝ} (hα : 0 ≤ α)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {p₀ s : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp₀_int : Integrable p₀ (domainMeasure 𝒳))
    (hp₀_nn : ∀ᵐ x ∂(domainMeasure 𝒳), 0 ≤ p₀ x)
    (hp₀_one : ∫ x, p₀ x ∂(domainMeasure 𝒳) = 1)
    (hsp_int : Integrable (fun x ↦ s x * p₀ x) (domainMeasure 𝒳)) :
    primalFisherSup 𝒳 α p₀ s ≤ dualFisherInf 𝒳 α p₀ s := by
  rw [← EReal.coe_le_coe_iff,
    primal_eq_sSup_sInf_saddle h𝒳 hα hp₀_int hp₀_nn hp₀_one hsp_int,
    dual_eq_sInf_sSup_saddle hα hp₀_int hp₀_nn hp₀_one hsp_int]
  refine iSup₂_le fun μ hμ ↦ le_iInf fun f ↦ ?_
  exact iInf_le_of_le f (le_iSup₂_of_le μ hμ le_rfl)

end WeakDuality

end Papers.arxiv_2507_21769
