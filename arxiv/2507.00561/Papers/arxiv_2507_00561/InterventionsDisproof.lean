module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eyal Neuman, Sturmius Tuschmann,
   "Stochastic Graphon Games with Interventions", arXiv:2507.00561,
   https://arxiv.org/abs/2507.00561. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00561.UnderlyingGame

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Refutation of Theorem 3.2 (`thm:intervention-existence`)

This module proves, entirely under standard Lean axioms without `sorry`, that Theorem 3.2
(`thm:intervention-existence`) in Neuman and Tuschmann, *Stochastic Graphon Games with
Interventions* (`arXiv:2507.00561`), is irreparably false in both its uniqueness and existence
conclusions under all standing and local hypotheses of the theorem (including the strict
contraction inequality):

1. `witness_thm_intervention_existence_hypotheses`: non-vacuity witness showing that all standing
   and local hypotheses of Theorem 3.2 (including strict contraction `< 1` and `0 < C_B`) hold on
   the nontrivial progressive action space `ActionSpace boolConstFiltration boolUniformMeasure 1`.
2. `disproof_thm_intervention_existence_uniqueness`: explicit counterexample on
   `ActionSpace boolConstFiltration boolUniformMeasure 1` with homogeneous unit-ball actions,
   constant-`1` graphon, `θ = 0`, `C_B = 1`, and strict contraction `1 / 2 < 1`, exhibiting two
   distinct optimal graphon interventions `θ₁ ≠ θ₂` attaining the maximum welfare `17 / 8`.
3. `disproof_thm_intervention_existence_existence_of_orthonormal` and
   `disproof_thm_intervention_existence_existence`: explicit counterexample on any real Hilbert
   space admitting an orthonormal sequence (instantiated on
   `ActionSpace boolConstFiltration boolUniformMeasure 1`) satisfying every standing and local
   hypothesis of Theorem 3.2 (including strict contraction `1 / 2 < 1`), for which every
   budget-feasible intervention achieves welfare strictly less than `17 / 8` while a feasible
   sequence approaches `17 / 8`, so no optimal graphon intervention exists.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_00561

open MeasureTheory ProbabilityTheory TauCeti.DenseGraphLimits TauCeti.unitInterval
open InnerProductSpace Set
open scoped ENNReal NNReal InnerProductSpace unitInterval

/-! ### 1. Shared quadratic counterexample family on the constant-`1` graphon -/

section QuadCounterexample

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private def quadCounterUtility (Q : H → ℝ) (a z θ' : H) : ℝ :=
  -(1 / 2 : ℝ) * ‖a‖ ^ 2 + (1 / 2 : ℝ) * ⟪a, θ'⟫_ℝ - (1 / 2 : ℝ) * ‖θ'‖ ^ 2 + Q z

private theorem assumptionU_quadCounterUtility (Q : H → ℝ) :
    AssumptionU (quadCounterUtility Q) 1 0 (1 / 2) := by
  rw [assumptionU_iff]
  refine ⟨by norm_num, le_rfl, by norm_num, fun a _ θ' ↦ -a + (1 / 2 : ℝ) • θ',
    ?_, ?_, ?_, ?_, ?_⟩
  · intro z θ'
    rw [strongConcaveOn_iff_convex]
    have hfun : (fun a : H ↦ quadCounterUtility Q a z θ' + (1 / 2 : ℝ) * ‖a‖ ^ 2) =
        fun a ↦ (innerSL ℝ ((1 / 2 : ℝ) • θ')) a + (-(1 / 2 : ℝ) * ‖θ'‖ ^ 2 + Q z) := by
      ext a
      simp only [quadCounterUtility, innerSL_apply_apply]
      rw [real_inner_smul_left, real_inner_comm θ' a]
      ring
    rw [hfun]
    exact ((innerSL ℝ ((1 / 2 : ℝ) • θ')).toLinearMap.concaveOn convex_univ).add
      (concaveOn_const _ convex_univ)
  · intro a z θ'
    have hsq : HasFDerivAt (fun b : H ↦ -(1 / 2 : ℝ) * ‖b‖ ^ 2) (innerSL ℝ (-a)) a := by
      have h0 : HasFDerivAt (fun b : H ↦ ‖b‖ ^ 2) ((2 : ℕ) • innerSL ℝ a) a :=
        (hasStrictFDerivAt_norm_sq a).hasFDerivAt
      have h1 := h0.const_mul (-(1 / 2 : ℝ))
      have heq : (-(1 / 2 : ℝ)) • ((2 : ℕ) • innerSL ℝ a) = innerSL ℝ (-a) := by
        ext v
        simp only [smul_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul,
          inner_neg_left]
        ring
      rwa [heq] at h1
    have hlin : HasFDerivAt (fun b : H ↦ (1 / 2 : ℝ) * ⟪b, θ'⟫_ℝ)
        (innerSL ℝ ((1 / 2 : ℝ) • θ')) a := by
      have hEq : (fun b : H ↦ (1 / 2 : ℝ) * ⟪b, θ'⟫_ℝ) =
          fun b ↦ (innerSL ℝ ((1 / 2 : ℝ) • θ')) b := by
        ext b
        simp only [innerSL_apply_apply]
        rw [real_inner_smul_left, real_inner_comm θ' b]
      rw [hEq]
      exact (innerSL ℝ ((1 / 2 : ℝ) • θ')).hasFDerivAt
    have htot : HasFDerivAt (fun b : H ↦ quadCounterUtility Q b z θ')
        (innerSL ℝ (-a) + innerSL ℝ ((1 / 2 : ℝ) • θ') - 0 + 0) a :=
      ((hsq.add hlin).sub (hasFDerivAt_const _ a)).add (hasFDerivAt_const _ a)
    have heq : innerSL ℝ (-a) + innerSL ℝ ((1 / 2 : ℝ) • θ') - 0 + 0 =
        innerSL ℝ (-a + (1 / 2 : ℝ) • θ') := by
      ext v
      simp
    rw [heq] at htot
    exact htot.hasGateauxDerivAt
  · intro _ _
    exact continuous_neg.add continuous_const
  · intro a _ _ θ'
    simp
  · intro a _ θ₁ θ₂
    have hsub : (-a + (1 / 2 : ℝ) • θ₁) - (-a + (1 / 2 : ℝ) • θ₂) =
        (1 / 2 : ℝ) • (θ₁ - θ₂) := by
      rw [smul_sub]; abel
    rw [hsub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]

private theorem assumptionU2_quadCounterUtility (Q : H → ℝ)
    (hQ_bdd : ∀ z ∈ boundedActionBall (H := H) 1, Q z ≤ 10) :
    AssumptionU2 (quadCounterUtility Q) (Graphon.const (volume : Measure unitInterval) 1)
      1 1 0 (1 / 2) 1 1 (1 / 2) 0 := by
  rw [assumptionU2_iff]
  refine ⟨?_, by norm_num, ?_, by norm_num, by norm_num, le_rfl,
    ⟨fun a _ θ' ↦ (1 / 2 : ℝ) • a - θ', ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · refine ⟨11, fun a ha z hz θ' ↦ ?_⟩
    rw [mem_boundedActionBall_iff] at ha
    have hQz : Q z ≤ 10 := hQ_bdd z hz
    have hcs : ⟪a, θ'⟫_ℝ ≤ ‖a‖ * ‖θ'‖ := real_inner_le_norm a θ'
    have h1 : ‖a‖ * ‖θ'‖ ≤ ‖θ'‖ := by nlinarith [norm_nonneg θ']
    dsimp only [quadCounterUtility]
    nlinarith [sq_nonneg ‖a‖, sq_nonneg (‖θ'‖ - 1 / 2)]
  · intro M' hM' a ha z _ θ₁ hθ₁ θ₂ hθ₂
    rw [mem_boundedActionBall_iff] at ha hθ₁ hθ₂
    have hdiff : quadCounterUtility Q a z θ₁ - quadCounterUtility Q a z θ₂ =
        (1 / 2 : ℝ) * ⟪a, θ₁ - θ₂⟫_ℝ - (1 / 2 : ℝ) * ((‖θ₁‖ - ‖θ₂‖) * (‖θ₁‖ + ‖θ₂‖)) := by
      dsimp only [quadCounterUtility]
      rw [inner_sub_right]
      ring
    rw [hdiff]
    have htri := abs_sub ((1 / 2 : ℝ) * ⟪a, θ₁ - θ₂⟫_ℝ)
      ((1 / 2 : ℝ) * ((‖θ₁‖ - ‖θ₂‖) * (‖θ₁‖ + ‖θ₂‖)))
    have hterm1 : |(1 / 2 : ℝ) * ⟪a, θ₁ - θ₂⟫_ℝ| ≤ (1 / 2 : ℝ) * ‖θ₁ - θ₂‖ := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have hcs := abs_real_inner_le_norm a (θ₁ - θ₂)
      nlinarith [norm_nonneg (θ₁ - θ₂)]
    have hterm2 : |(1 / 2 : ℝ) * ((‖θ₁‖ - ‖θ₂‖) * (‖θ₁‖ + ‖θ₂‖))| ≤ M' * ‖θ₁ - θ₂‖ := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_mul,
        abs_of_nonneg (add_nonneg (norm_nonneg θ₁) (norm_nonneg θ₂))]
      have habs : |‖θ₁‖ - ‖θ₂‖| ≤ ‖θ₁ - θ₂‖ := abs_norm_sub_norm_le θ₁ θ₂
      have hsum : ‖θ₁‖ + ‖θ₂‖ ≤ 2 * M' := by linarith
      have hmul : |‖θ₁‖ - ‖θ₂‖| * (‖θ₁‖ + ‖θ₂‖) ≤ ‖θ₁ - θ₂‖ * (2 * M') :=
        mul_le_mul habs hsum (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
      linarith
    nlinarith [norm_nonneg (θ₁ - θ₂)]
  · intro a _ z _
    rw [strongConcaveOn_iff_convex]
    have hfun : (fun θ' : H ↦ quadCounterUtility Q a z θ' + (1 / 2 : ℝ) * ‖θ'‖ ^ 2) =
        fun θ' ↦ (innerSL ℝ ((1 / 2 : ℝ) • a)) θ' + (-(1 / 2 : ℝ) * ‖a‖ ^ 2 + Q z) := by
      ext θ'
      simp only [quadCounterUtility, innerSL_apply_apply, real_inner_smul_left]
      ring
    rw [hfun]
    exact ((innerSL ℝ ((1 / 2 : ℝ) • a)).toLinearMap.concaveOn convex_univ).add
      (concaveOn_const _ convex_univ)
  · intro a _ z _ θ'
    have hlin : HasFDerivAt (fun θ'' : H ↦ (1 / 2 : ℝ) * ⟪a, θ''⟫_ℝ)
        (innerSL ℝ ((1 / 2 : ℝ) • a)) θ' := by
      have hEq : (fun θ'' : H ↦ (1 / 2 : ℝ) * ⟪a, θ''⟫_ℝ) =
          fun θ'' ↦ (innerSL ℝ ((1 / 2 : ℝ) • a)) θ'' := by
        ext θ''
        simp only [innerSL_apply_apply, real_inner_smul_left]
      rw [hEq]
      exact (innerSL ℝ ((1 / 2 : ℝ) • a)).hasFDerivAt
    have hsq : HasFDerivAt (fun θ'' : H ↦ (1 / 2 : ℝ) * ‖θ''‖ ^ 2) (innerSL ℝ θ') θ' := by
      have h0 : HasFDerivAt (fun θ'' : H ↦ ‖θ''‖ ^ 2) ((2 : ℕ) • innerSL ℝ θ') θ' :=
        (hasStrictFDerivAt_norm_sq θ').hasFDerivAt
      have h1 := h0.const_mul (1 / 2 : ℝ)
      have heq : (1 / 2 : ℝ) • ((2 : ℕ) • innerSL ℝ θ') = innerSL ℝ θ' := by
        ext v
        simp only [smul_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
        ring
      rwa [heq] at h1
    have htot : HasFDerivAt (fun θ'' : H ↦ quadCounterUtility Q a z θ'')
        ((0 : H →L[ℝ] ℝ) + innerSL ℝ ((1 / 2 : ℝ) • a) - innerSL ℝ θ' + 0) θ' :=
      (((hasFDerivAt_const _ θ').add hlin).sub hsq).add (hasFDerivAt_const _ θ')
    have heq : (0 : H →L[ℝ] ℝ) + innerSL ℝ ((1 / 2 : ℝ) • a) - innerSL ℝ θ' + 0 =
        innerSL ℝ ((1 / 2 : ℝ) • a - θ') := by
      ext v
      simp
    rw [heq] at htot
    exact htot.hasGateauxDerivAt
  · intro _ _ _ _
    exact continuous_const.sub continuous_id
  · intro a₁ _ a₂ _ _ _ θ'
    have hsub : ((1 / 2 : ℝ) • a₁ - θ') - ((1 / 2 : ℝ) • a₂ - θ') =
        (1 / 2 : ℝ) • (a₁ - a₂) := by
      rw [smul_sub]; abel
    rw [hsub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  · intro _ _ _ _ _ _ _
    simp
  · norm_num

private theorem norm_le_half_of_isMaxOn_quadCounterUtility (Q : H → ℝ) {z v a : H}
    (ha : a ∈ boundedActionBall 1)
    (hmax : IsMaxOn (fun b ↦ quadCounterUtility Q b z v) (boundedActionBall 1) a) :
    ‖a‖ ≤ (1 / 2 : ℝ) * ‖v‖ := by
  rw [mem_boundedActionBall_iff] at ha
  by_cases hv : ‖v‖ ≤ 2
  · have hmem : (1 / 2 : ℝ) • v ∈ boundedActionBall 1 := by
      rw [mem_boundedActionBall_iff, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      linarith
    have hle : quadCounterUtility Q ((1 / 2 : ℝ) • v) z v ≤ quadCounterUtility Q a z v :=
      hmax hmem
    have hsq : ‖a - (1 / 2 : ℝ) • v‖ ^ 2 =
        ‖a‖ ^ 2 - ⟪a, v⟫_ℝ + (1 / 4 : ℝ) * ‖v‖ ^ 2 := by
      rw [norm_sub_sq_real, inner_smul_right, norm_smul,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      ring
    have hval : quadCounterUtility Q ((1 / 2 : ℝ) • v) z v =
        (1 / 8 : ℝ) * ‖v‖ ^ 2 - (1 / 2 : ℝ) * ‖v‖ ^ 2 + Q z := by
      simp only [quadCounterUtility, norm_smul,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), inner_smul_left,
        RCLike.conj_to_real, real_inner_self_eq_norm_sq]
      ring
    have hzero : ‖a - (1 / 2 : ℝ) • v‖ ^ 2 ≤ 0 := by
      rw [hval] at hle
      dsimp only [quadCounterUtility] at hle
      linarith
    have haeq : a = (1 / 2 : ℝ) • v :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hzero (sq_nonneg _))))
    rw [haeq, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  · linarith

private theorem quad_part_le_eighth_sq (a v : H) :
    -(1 / 2 : ℝ) * ‖a‖ ^ 2 + (1 / 2 : ℝ) * ⟪a, v⟫_ℝ ≤ (1 / 8 : ℝ) * ‖v‖ ^ 2 := by
  have hsq : 0 ≤ ‖a - (1 / 2 : ℝ) • v‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, inner_smul_right, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hsq
  linarith

private theorem graphonActionOp_const_one_eq_const
    (a : Lp H 2 (volume : Measure unitInterval)) :
    graphonActionOp (Graphon.const (volume : Measure unitInterval) 1).toSymmKernel a =
      Lp.const 2 (volume : Measure unitInterval) (∫ y : unitInterval, a y ∂volume) := by
  rw [graphonActionOp_def]
  apply Lp.ext
  filter_upwards [coeFn_kernelVectorL2CLM
      (Graphon.const (volume : Measure unitInterval) 1).toSymmKernel a,
    Lp.coeFn_const 2 (volume : Measure unitInterval) (∫ y : unitInterval, a y ∂volume)]
    with x hx hc
  rw [hx, hc, Function.const_apply]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp [Graphon.const_apply]

omit [InnerProductSpace ℝ H] in
private theorem norm_lp_const_unitInterval (v : H) :
    ‖Lp.const 2 (volume : Measure unitInterval) v‖ = ‖v‖ := by
  rw [Lp.norm_const' 2 (volume : Measure unitInterval) v two_ne_zero ENNReal.ofNat_ne_top]
  simp [Measure.real]

private theorem quadCounterUtility_ne_welfare_le [CompleteSpace H] (Q : H → ℝ)
    {θHat aHat : Lp H 2 (volume : Measure unitInterval)}
    (hne : IsGraphonNashEquilibrium (fun _ ↦ boundedActionBall 1) (quadCounterUtility Q)
      (0 + θHat) (Graphon.const (volume : Measure unitInterval) 1).toSymmKernel aHat) :
    let z₀ : H := ∫ y : unitInterval, aHat y ∂volume
    ‖z₀‖ ^ 2 ≤ (1 / 4 : ℝ) * ‖θHat‖ ^ 2 ∧
      graphonWelfare (quadCounterUtility Q)
        (Graphon.const (volume : Measure unitInterval) 1).toSymmKernel (0 + θHat) aHat ≤
        -(3 / 8 : ℝ) * ‖θHat‖ ^ 2 + Q z₀ := by
  intro z₀
  rw [isGraphonNashEquilibrium_iff, zero_add] at hne
  have ha_sq_int : Integrable (fun x : unitInterval ↦ ‖aHat x‖ ^ 2) volume :=
    ((Lp.memLp aHat).norm.integrable_mul (Lp.memLp aHat).norm).congr
      (.of_forall fun x ↦ by dsimp only [Pi.mul_apply]; ring)
  have hθ_sq_int : Integrable (fun x : unitInterval ↦ ‖θHat x‖ ^ 2) volume :=
    ((Lp.memLp θHat).norm.integrable_mul (Lp.memLp θHat).norm).congr
      (.of_forall fun x ↦ by dsimp only [Pi.mul_apply]; ring)
  have ha_norm_le : ‖aHat‖ ≤ (1 / 2 : ℝ) * ‖θHat‖ := by
    have hae : ∀ᵐ x ∂(volume : Measure unitInterval),
        ‖aHat x‖ ≤ (1 / 2 : ℝ) * ‖θHat x‖ := by
      filter_upwards [hne.1, hne.2] with x hmem hmax
      exact norm_le_half_of_isMaxOn_quadCounterUtility Q hmem hmax
    have hsq_int : ∫ x : unitInterval, ‖aHat x‖ ^ 2 ∂volume ≤
        ∫ x : unitInterval, ((1 / 2 : ℝ) * ‖θHat x‖) ^ 2 ∂volume := by
      refine integral_mono_ae ha_sq_int
        ((hθ_sq_int.const_mul (1 / 4 : ℝ)).congr (.of_forall fun x ↦ by ring)) ?_
      filter_upwards [hae] with x hx
      exact pow_le_pow_left₀ (norm_nonneg _) hx 2
    have hlhs : ∫ x : unitInterval, ‖aHat x‖ ^ 2 ∂volume = ‖aHat‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (.of_forall fun x ↦ (real_inner_self_eq_norm_sq (aHat x)).symm)
    have hrhs : ∫ x : unitInterval, ((1 / 2 : ℝ) * ‖θHat x‖) ^ 2 ∂volume =
        ((1 / 2 : ℝ) * ‖θHat‖) ^ 2 := by
      have h1 : ∫ x : unitInterval, ((1 / 2 : ℝ) * ‖θHat x‖) ^ 2 ∂volume =
          (1 / 4 : ℝ) * ∫ x : unitInterval, ‖θHat x‖ ^ 2 ∂volume := by
        rw [← integral_const_mul]
        exact integral_congr_ae (.of_forall fun x ↦ by ring)
      have h2 : ∫ x : unitInterval, ‖θHat x‖ ^ 2 ∂volume = ‖θHat‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        exact integral_congr_ae (.of_forall fun x ↦ (real_inner_self_eq_norm_sq (θHat x)).symm)
      rw [h1, h2]; ring
    rw [hlhs, hrhs] at hsq_int
    exact le_of_sq_le_sq hsq_int (by positivity)
  have hz₀_norm : ‖z₀‖ ≤ ‖aHat‖ := by
    have hconst := graphonActionOp_const_one_eq_const aHat
    rw [← norm_lp_const_unitInterval z₀, ← hconst, graphonActionOp_def]
    calc ‖kernelVectorL2CLM H (Graphon.const (volume : Measure unitInterval) 1).toSymmKernel aHat‖
        ≤ ‖kernelIntegralCLM (Graphon.const (volume : Measure unitInterval) 1).toSymmKernel‖ *
            ‖aHat‖ := norm_kernelVectorL2CLM_apply_le _ aHat
      _ ≤ 1 * ‖aHat‖ := mul_le_mul_of_nonneg_right (norm_kernelIntegralCLM_graphon_le_one _)
            (norm_nonneg _)
      _ = ‖aHat‖ := one_mul _
  have hz₀_sq : ‖z₀‖ ^ 2 ≤ (1 / 4 : ℝ) * ‖θHat‖ ^ 2 := by
    have hle : ‖z₀‖ ≤ (1 / 2 : ℝ) * ‖θHat‖ := hz₀_norm.trans ha_norm_le
    nlinarith [norm_nonneg z₀, norm_nonneg θHat]
  refine ⟨hz₀_sq, ?_⟩
  rw [graphonWelfare_def, zero_add]
  have hconst := graphonActionOp_const_one_eq_const aHat
  rw [graphonActionOp_def] at hconst
  have hcongr : (fun x : unitInterval ↦
      quadCounterUtility Q (aHat x)
        (kernelVectorL2CLM H (Graphon.const (volume : Measure unitInterval) 1).toSymmKernel aHat x)
        (θHat x)) =ᵐ[volume]
      fun x ↦ quadCounterUtility Q (aHat x) z₀ (θHat x) := by
    filter_upwards [show (kernelVectorL2CLM H
          (Graphon.const (volume : Measure unitInterval) 1).toSymmKernel aHat : unitInterval → H)
          =ᵐ[volume] fun _ ↦ z₀ from hconst ▸ Lp.coeFn_const 2 _ z₀] with x hx
    rw [hx]
  rw [integral_congr_ae hcongr]
  have hint_lhs : Integrable (fun x : unitInterval ↦
      quadCounterUtility Q (aHat x) z₀ (θHat x)) volume :=
    (((ha_sq_int.const_mul (-(1 / 2 : ℝ))).add ((L2.integrable_inner aHat θHat).const_mul _)).sub
      (hθ_sq_int.const_mul (1 / 2 : ℝ))).add (integrable_const (Q z₀))
  have hint_rhs : Integrable (fun x : unitInterval ↦
      -(3 / 8 : ℝ) * ‖θHat x‖ ^ 2 + Q z₀) volume :=
    (hθ_sq_int.const_mul (-(3 / 8 : ℝ))).add (integrable_const (Q z₀))
  calc ∫ x : unitInterval, quadCounterUtility Q (aHat x) z₀ (θHat x) ∂volume
      ≤ ∫ x : unitInterval, (-(3 / 8 : ℝ) * ‖θHat x‖ ^ 2 + Q z₀) ∂volume := by
        refine integral_mono_ae hint_lhs hint_rhs (.of_forall fun x ↦ ?_)
        dsimp only [quadCounterUtility]
        linarith [quad_part_le_eighth_sq (aHat x) (θHat x)]
    _ = (∫ x : unitInterval, -(3 / 8 : ℝ) * ‖θHat x‖ ^ 2 ∂volume) +
          ∫ _ : unitInterval, Q z₀ ∂volume :=
        integral_add (hθ_sq_int.const_mul (-(3 / 8 : ℝ))) (integrable_const _)
    _ = -(3 / 8 : ℝ) * ‖θHat‖ ^ 2 + Q z₀ := by
        rw [integral_const_mul, integral_const, probReal_univ, one_smul]
        congr 2
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        exact integral_congr_ae (.of_forall fun x ↦ (real_inner_self_eq_norm_sq (θHat x)).symm)

private theorem quadCounterUtility_const_ne_and_welfare [CompleteSpace H] (Q : H → ℝ)
    {u : H} (hu : ‖u‖ = 1) :
    let θu : Lp H 2 (volume : Measure unitInterval) := Lp.const 2 volume u
    let au : Lp H 2 (volume : Measure unitInterval) := Lp.const 2 volume ((1 / 2 : ℝ) • u)
    ‖θu‖ ^ 2 ≤ 1 ∧
      IsGraphonNashEquilibrium (fun _ ↦ boundedActionBall 1) (quadCounterUtility Q)
        (0 + θu) (Graphon.const (volume : Measure unitInterval) 1).toSymmKernel au ∧
      graphonWelfare (quadCounterUtility Q)
        (Graphon.const (volume : Measure unitInterval) 1).toSymmKernel (0 + θu) au =
        -(3 / 8 : ℝ) + Q ((1 / 2 : ℝ) • u) := by
  intro θu au
  have hnorm_θu : ‖θu‖ = 1 := by rw [norm_lp_const_unitInterval, hu]
  have hau_int : (∫ y : unitInterval, au y ∂volume) = (1 / 2 : ℝ) • u := by
    rw [integral_congr_ae (Lp.coeFn_const 2 _ ((1 / 2 : ℝ) • u))]
    change (∫ _ : unitInterval, (1 / 2 : ℝ) • u ∂volume) = (1 / 2 : ℝ) • u
    rw [integral_const, probReal_univ, one_smul]
  have hWau : kernelVectorL2CLM H (Graphon.const (volume : Measure unitInterval) 1).toSymmKernel au
      = au := by
    rw [← graphonActionOp_def, graphonActionOp_const_one_eq_const, hau_int]
  refine ⟨by rw [hnorm_θu]; norm_num, ?_, ?_⟩
  · rw [isGraphonNashEquilibrium_iff, zero_add, hWau]
    refine ⟨?_, ?_⟩
    · filter_upwards [Lp.coeFn_const 2 (volume : Measure unitInterval) ((1 / 2 : ℝ) • u)] with x hx
      rw [hx, Function.const_apply, mem_boundedActionBall_iff, norm_smul,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), hu]
      norm_num
    · filter_upwards [Lp.coeFn_const 2 (volume : Measure unitInterval) ((1 / 2 : ℝ) • u),
        Lp.coeFn_const 2 (volume : Measure unitInterval) u] with x hax hθx
      rw [hax, hθx, Function.const_apply, Function.const_apply]
      intro b _
      change quadCounterUtility Q b ((1 / 2 : ℝ) • u) u ≤
        quadCounterUtility Q ((1 / 2 : ℝ) • u) ((1 / 2 : ℝ) • u) u
      have hval : quadCounterUtility Q ((1 / 2 : ℝ) • u) ((1 / 2 : ℝ) • u) u =
          (1 / 8 : ℝ) * ‖u‖ ^ 2 - (1 / 2 : ℝ) * ‖u‖ ^ 2 + Q ((1 / 2 : ℝ) • u) := by
        simp only [quadCounterUtility, norm_smul,
          Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), inner_smul_left,
          RCLike.conj_to_real, real_inner_self_eq_norm_sq]
        ring
      rw [hval]
      dsimp only [quadCounterUtility]
      linarith [quad_part_le_eighth_sq b u]
  · rw [graphonWelfare_def, zero_add, hWau]
    have hcongr : (fun x : unitInterval ↦ quadCounterUtility Q (au x) (au x) (θu x)) =ᵐ[volume]
        fun _ ↦ -(3 / 8 : ℝ) + Q ((1 / 2 : ℝ) • u) := by
      filter_upwards [Lp.coeFn_const 2 (volume : Measure unitInterval) ((1 / 2 : ℝ) • u),
        Lp.coeFn_const 2 (volume : Measure unitInterval) u] with x hax hθx
      rw [hax, hθx, Function.const_apply, Function.const_apply]
      simp only [quadCounterUtility, norm_smul,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), inner_smul_left,
        RCLike.conj_to_real, real_inner_self_eq_norm_sq, hu]
      ring
    rw [integral_congr_ae hcongr, integral_const, probReal_univ, one_smul]

end QuadCounterexample

/-! ### 2. Unit vector and explicit orthonormal sequence in `ActionSpace` -/

private theorem progDomainMeasure_bool_real_univ :
    (progDomainMeasure boolConstFiltration boolUniformMeasure 1).real Set.univ = 1 := by
  have hmap : progDomainMeasure boolConstFiltration boolUniformMeasure 1 Set.univ =
      progMeasure boolConstFiltration boolUniformMeasure 1 Set.univ := by
    rw [progDomainMeasure_def]
    exact @Measure.map_apply (Set.Iic (1 : ℝ≥0) × Bool)
      (ProgDomain Bool boolConstFiltration 1)
      (progMeasurableSpace boolConstFiltration 1)
      (instMeasurableSpaceProgDomain boolConstFiltration 1)
      (progMeasure boolConstFiltration boolUniformMeasure 1)
      ProgDomain.mk (measurable_progDomain_mk boolConstFiltration 1) Set.univ
      (@MeasurableSet.univ _ (instMeasurableSpaceProgDomain boolConstFiltration 1))
  rw [Measure.real, hmap]
  let : MeasurableSpace (Set.Iic (1 : ℝ≥0) × Bool) := progMeasurableSpace boolConstFiltration 1
  have : IsFiniteMeasure (progMeasure boolConstFiltration boolUniformMeasure 1) :=
    isFiniteMeasure_progMeasure boolConstFiltration boolUniformMeasure 1
  have hint : ∫ _p : Set.Iic (1 : ℝ≥0) × Bool, (1 : ℝ)
      ∂(progMeasure boolConstFiltration boolUniformMeasure 1) =
      ∫ _ω : Bool, (∫ _s in Set.Icc (0 : ℝ) (1 : ℝ≥0), (1 : ℝ)) ∂boolUniformMeasure :=
    integral_progMeasure_eq_iterated stronglyMeasurable_const (integrable_const (1 : ℝ))
  have hconst : ∫ _p : Set.Iic (1 : ℝ≥0) × Bool, (1 : ℝ)
      ∂(progMeasure boolConstFiltration boolUniformMeasure 1) =
      (progMeasure boolConstFiltration boolUniformMeasure 1).real Set.univ := by
    rw [integral_const, smul_eq_mul, mul_one]
  have hinner : (∫ _s in Set.Icc (0 : ℝ) (1 : ℝ≥0), (1 : ℝ)) = 1 := by
    rw [integral_const, smul_eq_mul, mul_one, Measure.real,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, NNReal.coe_one,
      Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal zero_le_one]
  rw [← Measure.real, ← hconst, hint, hinner, integral_const, smul_eq_mul, mul_one,
    probReal_univ]

private def dyadicTimeSlice (n : ℕ) : Set (Set.Iic (1 : ℝ≥0) × Bool) :=
  {q | ((q.1 : ℝ≥0) : ℝ) ∈ Set.Ioc ((2 : ℝ) ^ (-(n + 1 : ℤ))) ((2 : ℝ) ^ (-(n : ℤ)))}

private def dyadicProgSlice (n : ℕ) : Set (ProgDomain Bool boolConstFiltration 1) :=
  {p | ((p.toProd.1 : ℝ≥0) : ℝ) ∈ Set.Ioc ((2 : ℝ) ^ (-(n + 1 : ℤ))) ((2 : ℝ) ^ (-(n : ℤ)))}

private theorem measurableSet_dyadicTimeSlice (n : ℕ) :
    MeasurableSet[progMeasurableSpace boolConstFiltration 1] (dyadicTimeSlice n) := by
  rw [measurableSet_progMeasurableSpace_iff]
  intro t ht
  have hpre : ((fun p : Set.Iic t × Bool ↦ ((⟨p.1.1, p.1.2.trans ht⟩ : Set.Iic (1 : ℝ≥0)), p.2)) ⁻¹'
      dyadicTimeSlice n) =
      (fun p : Set.Iic t × Bool ↦ ((p.1.1 : ℝ≥0) : ℝ)) ⁻¹'
        Set.Ioc ((2 : ℝ) ^ (-(n + 1 : ℤ))) ((2 : ℝ) ^ (-(n : ℤ))) := by
    rfl
  rw [hpre]
  have hmeas : @Measurable (Set.Iic t × Bool) ℝ
      (Subtype.instMeasurableSpace.prod (boolConstFiltration t)) inferInstance
      (fun p : Set.Iic t × Bool ↦ ((p.1.1 : ℝ≥0) : ℝ)) :=
    NNReal.continuous_coe.measurable.comp
      (continuous_subtype_val.measurable.comp (@measurable_fst _ _ _ (boolConstFiltration t)))
  exact hmeas measurableSet_Ioc

private theorem measurableSet_dyadicProgSlice (n : ℕ) :
    MeasurableSet (dyadicProgSlice n) :=
  measurable_progDomain_toProd boolConstFiltration 1 (measurableSet_dyadicTimeSlice n)

private theorem disjoint_dyadicProgSlice {m n : ℕ} (hmn : m ≠ n) :
    Disjoint (dyadicProgSlice m) (dyadicProgSlice n) := by
  rw [Set.disjoint_left]
  intro p hm hn
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · have hle : (2 : ℝ) ^ (-(n : ℤ)) ≤ (2 : ℝ) ^ (-(m + 1 : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    linarith [hm.1, hn.2]
  · have hle : (2 : ℝ) ^ (-(m : ℤ)) ≤ (2 : ℝ) ^ (-(n + 1 : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    linarith [hn.1, hm.2]

private theorem progDomainMeasure_real_dyadicProgSlice (n : ℕ) :
    (progDomainMeasure boolConstFiltration boolUniformMeasure 1).real (dyadicProgSlice n) =
      (2 : ℝ) ^ (-(n + 1 : ℤ)) := by
  have ha_pos : (0 : ℝ) < (2 : ℝ) ^ (-(n + 1 : ℤ)) := by positivity
  have hab : (2 : ℝ) ^ (-(n + 1 : ℤ)) ≤ (2 : ℝ) ^ (-(n : ℤ)) :=
    zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
  have hb_le : (2 : ℝ) ^ (-(n : ℤ)) ≤ 1 := by
    calc (2 : ℝ) ^ (-(n : ℤ)) ≤ (2 : ℝ) ^ (0 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      _ = 1 := by norm_num
  have hmap : progDomainMeasure boolConstFiltration boolUniformMeasure 1 (dyadicProgSlice n) =
      progMeasure boolConstFiltration boolUniformMeasure 1 (dyadicTimeSlice n) := by
    rw [progDomainMeasure_def]
    exact @Measure.map_apply (Set.Iic (1 : ℝ≥0) × Bool)
      (ProgDomain Bool boolConstFiltration 1)
      (progMeasurableSpace boolConstFiltration 1)
      (instMeasurableSpaceProgDomain boolConstFiltration 1)
      (progMeasure boolConstFiltration boolUniformMeasure 1)
      ProgDomain.mk (measurable_progDomain_mk boolConstFiltration 1) (dyadicProgSlice n)
      (measurableSet_dyadicProgSlice n)
  rw [Measure.real, hmap]
  let : MeasurableSpace (Set.Iic (1 : ℝ≥0) × Bool) := progMeasurableSpace boolConstFiltration 1
  have : IsFiniteMeasure (progMeasure boolConstFiltration boolUniformMeasure 1) :=
    isFiniteMeasure_progMeasure boolConstFiltration boolUniformMeasure 1
  let f : Set.Iic (1 : ℝ≥0) × Bool → ℝ := (dyadicTimeSlice n).indicator (fun _ ↦ (1 : ℝ))
  have hf_sm : StronglyMeasurable[progMeasurableSpace boolConstFiltration 1] f :=
    stronglyMeasurable_const.indicator (measurableSet_dyadicTimeSlice n)
  have hf_int : Integrable[progMeasurableSpace boolConstFiltration 1] f
      (progMeasure boolConstFiltration boolUniformMeasure 1) :=
    (integrable_const (1 : ℝ)).indicator (measurableSet_dyadicTimeSlice n)
  have hind : ∫ p : Set.Iic (1 : ℝ≥0) × Bool, f p
      ∂(progMeasure boolConstFiltration boolUniformMeasure 1) =
      (progMeasure boolConstFiltration boolUniformMeasure 1).real (dyadicTimeSlice n) := by
    rw [integral_indicator_const (1 : ℝ) (measurableSet_dyadicTimeSlice n), smul_eq_mul, mul_one]
  have hint := integral_progMeasure_eq_iterated hf_sm hf_int
  have hsub : Set.Ioc ((2 : ℝ) ^ (-(n + 1 : ℤ))) ((2 : ℝ) ^ (-(n : ℤ))) ⊆
      Set.Icc (0 : ℝ) (1 : ℝ≥0) := fun s hs ↦ ⟨ha_pos.le.trans hs.1.le, hs.2.trans hb_le⟩
  have hinner : ∀ ω : Bool,
      (∫ s in Set.Icc (0 : ℝ) (1 : ℝ≥0), f (toIic 1 s, ω)) = (2 : ℝ) ^ (-(n + 1 : ℤ)) := by
    intro ω
    let J : Set ℝ := Set.Ioc ((2 : ℝ) ^ (-(n + 1 : ℤ))) ((2 : ℝ) ^ (-(n : ℤ)))
    have hcongr : Set.EqOn (fun s : ℝ ↦ f (toIic 1 s, ω))
        (J.indicator (fun _ ↦ (1 : ℝ)))
        (Set.Icc (0 : ℝ) (1 : ℝ≥0)) := fun s hs ↦ by
      dsimp only [f]
      by_cases hmem : s ∈ J
      · have hmem' : (toIic 1 s, ω) ∈ dyadicTimeSlice n := by
          change ((toIic 1 s).1 : ℝ) ∈ J
          rwa [toIic_coe_of_mem hs]
        rw [Set.indicator_of_mem hmem', Set.indicator_of_mem hmem]
      · have hmem' : (toIic 1 s, ω) ∉ dyadicTimeSlice n := by
          change ((toIic 1 s).1 : ℝ) ∉ J
          rwa [toIic_coe_of_mem hs]
        rw [Set.indicator_of_notMem hmem', Set.indicator_of_notMem hmem]
    rw [setIntegral_congr_fun measurableSet_Icc hcongr,
      integral_indicator_const (1 : ℝ) measurableSet_Ioc, smul_eq_mul, mul_one, Measure.real,
      Measure.restrict_apply measurableSet_Ioc, Set.inter_eq_left.mpr hsub,
      Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
    have hpow : (2 : ℝ) ^ (-(n : ℤ)) = 2 * (2 : ℝ) ^ (-(n + 1 : ℤ)) := by
      rw [show -(n : ℤ) = 1 + -(n + 1 : ℤ) by ring, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
        zpow_one]
    linarith
  rw [← Measure.real, ← hind, hint]
  simp_rw [hinner]
  rw [integral_const, smul_eq_mul, probReal_univ, one_mul]

private def dyadicProgOrthonormal (n : ℕ) :
    ActionSpace boolConstFiltration boolUniformMeasure 1 :=
  indicatorConstLp (2 : ℝ≥0∞) (measurableSet_dyadicProgSlice n)
    (measure_ne_top (progDomainMeasure boolConstFiltration boolUniformMeasure 1)
      (dyadicProgSlice n))
    (Real.sqrt ((2 : ℝ) ^ (n + 1 : ℕ)))

private theorem orthonormal_dyadicProgOrthonormal : Orthonormal ℝ dyadicProgOrthonormal := by
  rw [orthonormal_iff_ite]
  intro m n
  by_cases hmn : m = n
  · subst hmn
    simp only [↓reduceIte]
    rw [real_inner_self_eq_norm_sq, dyadicProgOrthonormal,
      norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_ofNat, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    rw [progDomainMeasure_real_dyadicProgSlice m, mul_pow,
      Real.sq_sqrt (by positivity), ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity),
      show (-(m + 1 : ℤ)) = -((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
    exact mul_inv_cancel₀ (by positivity)
  · simp only [hmn, ↓reduceIte]
    rw [L2.inner_def]
    have hzero : (fun p ↦ ⟪dyadicProgOrthonormal m p, dyadicProgOrthonormal n p⟫_ℝ) =ᵐ[
        progDomainMeasure boolConstFiltration boolUniformMeasure 1] fun _ ↦ (0 : ℝ) := by
      filter_upwards [indicatorConstLp_coeFn (p := (2 : ℝ≥0∞))
          (hs := measurableSet_dyadicProgSlice m) (hμs := measure_ne_top _ _)
          (c := Real.sqrt ((2 : ℝ) ^ (m + 1 : ℕ))),
        indicatorConstLp_coeFn (p := (2 : ℝ≥0∞))
          (hs := measurableSet_dyadicProgSlice n) (hμs := measure_ne_top _ _)
          (c := Real.sqrt ((2 : ℝ) ^ (n + 1 : ℕ)))] with p hm hn
      dsimp only [dyadicProgOrthonormal]
      rw [hm, hn]
      by_cases hpm : p ∈ dyadicProgSlice m
      · have hpn : p ∉ dyadicProgSlice n := Set.disjoint_left.mp (disjoint_dyadicProgSlice hmn) hpm
        simp [Set.indicator_of_mem hpm, Set.indicator_of_notMem hpn]
      · simp [Set.indicator_of_notMem hpm]
    rw [integral_congr_ae hzero, integral_zero]

/-! ### 3. Standing-hypothesis witness and refutations of Theorem 3.2 -/

/-- Joint standing and local hypotheses of Theorem 3.2 (`thm:intervention-existence`) on the
homogeneous unit-ball action space with constant-`1` graphon, `C_B = 1`, and strict contraction
constant `1 / 2 < 1`. -/
def ThmInterventionExistenceHyps {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (U : H → H → H → ℝ) : Prop :=
  let S₀ : Set H := boundedActionBall 1
  let W : GraphonSpace := Graphon.const (volume : Measure unitInterval) 1
  Nontrivial H ∧
    (0 : ℝ) < 1 ∧
    AssumptionU U 1 0 (1 / 2) ∧
    AssumptionGraphon (fun _ ↦ S₀) U ∧
    AssumptionAx (fun _ ↦ S₀) 1 ∧
    0 * graphonLargestEigenvalue W.toSymmKernel < 1 ∧
    AssumptionU2 U W 1 1 0 (1 / 2) 1 1 (1 / 2) 0 ∧
    max ((1 / 2 + 0 * graphonLargestEigenvalue W.toSymmKernel) / 1)
      ((1 / 2) / (1 - 0 * graphonLargestEigenvalue W.toSymmKernel)) < 1

/-- Definitional formula for `ThmInterventionExistenceHyps`. -/
theorem thmInterventionExistenceHyps_def {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (U : H → H → H → ℝ) :
    ThmInterventionExistenceHyps U =
      (let S₀ : Set H := boundedActionBall 1
       let W : GraphonSpace := Graphon.const (volume : Measure unitInterval) 1
       Nontrivial H ∧
         (0 : ℝ) < 1 ∧
         AssumptionU U 1 0 (1 / 2) ∧
         AssumptionGraphon (fun _ ↦ S₀) U ∧
         AssumptionAx (fun _ ↦ S₀) 1 ∧
         0 * graphonLargestEigenvalue W.toSymmKernel < 1 ∧
         AssumptionU2 U W 1 1 0 (1 / 2) 1 1 (1 / 2) 0 ∧
         max ((1 / 2 + 0 * graphonLargestEigenvalue W.toSymmKernel) / 1)
           ((1 / 2) / (1 - 0 * graphonLargestEigenvalue W.toSymmKernel)) < 1) := by
  rfl

private theorem thmInterventionExistenceHyps_quadCounterUtility {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (hnt : Nontrivial H)
    (Q : H → ℝ) (hQ_bdd : ∀ z ∈ boundedActionBall (H := H) 1, Q z ≤ 10) :
    ThmInterventionExistenceHyps (quadCounterUtility Q) := by
  have hU : AssumptionU (quadCounterUtility Q) 1 0 (1 / 2) := assumptionU_quadCounterUtility Q
  exact ⟨hnt, zero_lt_one, hU,
    assumptionGraphon_const (nonempty_boundedActionBall zero_le_one)
      (isClosed_boundedActionBall 1) (convex_boundedActionBall 1) hU,
    (assumptionAx_iff _ _).mpr fun _ ↦ Subset.rfl, by norm_num,
    assumptionU2_quadCounterUtility Q hQ_bdd, by norm_num⟩

/-- Non-vacuity witness showing that all standing and local hypotheses of Theorem 3.2
(`thm:intervention-existence`), including the strict contraction inequality `< 1` and `0 < C_B`,
are jointly satisfied on the nontrivial progressive action space
`ActionSpace boolConstFiltration boolUniformMeasure 1`. -/
theorem witness_thm_intervention_existence_hypotheses :
    let H := ActionSpace boolConstFiltration boolUniformMeasure 1
    let S₀ : Set H := boundedActionBall 1
    let W : GraphonSpace := Graphon.const (volume : Measure unitInterval) 1
    let U : H → H → H → ℝ := fun a z θ' ↦
      -(1 / 2 : ℝ) * ‖a‖ ^ 2 + (1 / 2 : ℝ) * ⟪a, θ'⟫_ℝ - (1 / 2 : ℝ) * ‖θ'‖ ^ 2 + 10 * ‖z‖ ^ 2
    Nontrivial H ∧
      (0 : ℝ) < 1 ∧
      AssumptionU U 1 0 (1 / 2) ∧
      AssumptionGraphon (fun _ ↦ S₀) U ∧
      AssumptionAx (fun _ ↦ S₀) 1 ∧
      0 * graphonLargestEigenvalue W.toSymmKernel < 1 ∧
      AssumptionU2 U W 1 1 0 (1 / 2) 1 1 (1 / 2) 0 ∧
      max ((1 / 2 + 0 * graphonLargestEigenvalue W.toSymmKernel) / 1)
        ((1 / 2) / (1 - 0 * graphonLargestEigenvalue W.toSymmKernel)) < 1 := by
  let H := ActionSpace boolConstFiltration boolUniformMeasure 1
  let Q : H → ℝ := fun z ↦ 10 * ‖z‖ ^ 2
  exact thmInterventionExistenceHyps_quadCounterUtility nontrivial_actionSpace_bool Q fun z hz ↦ by
    rw [mem_boundedActionBall_iff] at hz
    dsimp only [Q]
    nlinarith [norm_nonneg z]

/-- **Refutation of Theorem 3.2 (`thm:intervention-existence`, uniqueness)**:
under all standing and local hypotheses of Theorem 3.2 (including homogeneous unit-ball actions,
`0 < C_B`, and the strict contraction inequality `1 / 2 < 1`), on the nontrivial progressive action
space `ActionSpace boolConstFiltration boolUniformMeasure 1` with constant-`1` graphon and `θ = 0`,
there exist two distinct optimal graphon interventions `θ₁ ≠ θ₂`. -/
theorem disproof_thm_intervention_existence_uniqueness :
    let H := ActionSpace boolConstFiltration boolUniformMeasure 1
    let S₀ : Set H := boundedActionBall 1
    let W : GraphonSpace := Graphon.const (volume : Measure unitInterval) 1
    let U : H → H → H → ℝ := fun a z θ' ↦
      -(1 / 2 : ℝ) * ‖a‖ ^ 2 + (1 / 2 : ℝ) * ⟪a, θ'⟫_ℝ - (1 / 2 : ℝ) * ‖θ'‖ ^ 2 + 10 * ‖z‖ ^ 2
    ThmInterventionExistenceHyps U ∧
      ∃ θ₁ θ₂ : ActionProfileSpace boolConstFiltration boolUniformMeasure 1,
        θ₁ ≠ θ₂ ∧
        IsOptimalGraphonIntervention (fun _ ↦ S₀) U 0 W.toSymmKernel 1 θ₁ ∧
        IsOptimalGraphonIntervention (fun _ ↦ S₀) U 0 W.toSymmKernel 1 θ₂ := by
  dsimp only
  refine ⟨witness_thm_intervention_existence_hypotheses, ?_⟩
  let H := ActionSpace boolConstFiltration boolUniformMeasure 1
  let Q : H → ℝ := fun z ↦ 10 * ‖z‖ ^ 2
  let u : H := Lp.const 2 (progDomainMeasure boolConstFiltration boolUniformMeasure 1) (1 : ℝ)
  have hu : ‖u‖ = 1 := by
    dsimp only [u]
    rw [Lp.norm_const' 2 (progDomainMeasure boolConstFiltration boolUniformMeasure 1) (1 : ℝ)
      two_ne_zero ENNReal.ofNat_ne_top, progDomainMeasure_bool_real_univ]
    simp
  have hnegu : ‖-u‖ = 1 := by rw [norm_neg, hu]
  let θ₁ : ActionProfileSpace boolConstFiltration boolUniformMeasure 1 := Lp.const 2 volume u
  let θ₂ : ActionProfileSpace boolConstFiltration boolUniformMeasure 1 := Lp.const 2 volume (-u)
  have hQ_eval : ∀ v : H, ‖v‖ = 1 → -(3 / 8 : ℝ) + Q ((1 / 2 : ℝ) • v) = 17 / 8 := fun v hv ↦ by
    simp only [Q, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), hv]
    norm_num
  have hbound : ∀ θHat : ActionProfileSpace boolConstFiltration boolUniformMeasure 1,
      ‖θHat‖ ^ 2 ≤ 1 →
      ∀ aHat, IsGraphonNashEquilibrium (fun _ ↦ boundedActionBall 1) (quadCounterUtility Q)
        (0 + θHat) (Graphon.const (volume : Measure unitInterval) 1).toSymmKernel aHat →
        graphonWelfare (quadCounterUtility Q)
          (Graphon.const (volume : Measure unitInterval) 1).toSymmKernel (0 + θHat) aHat ≤
          17 / 8 := by
    intro θHat hθHat aHat haHat
    obtain ⟨hz₀, hw⟩ := quadCounterUtility_ne_welfare_le Q haHat
    dsimp only [Q] at hw
    linarith
  have hθ₁_ne : θ₁ ≠ θ₂ := by
    intro heq
    have hnorm : ‖θ₁ - θ₂‖ = 2 := by
      have hsub : θ₁ - θ₂ = Lp.const 2 (volume : Measure unitInterval) ((2 : ℝ) • u) := by
        apply Lp.ext
        filter_upwards [Lp.coeFn_sub θ₁ θ₂, Lp.coeFn_const 2 (volume : Measure unitInterval) u,
          Lp.coeFn_const 2 (volume : Measure unitInterval) (-u),
          Lp.coeFn_const 2 (volume : Measure unitInterval) ((2 : ℝ) • u)] with x hs h1 h2 h3
        rw [hs, Pi.sub_apply, h1, h2, h3, Function.const_apply, Function.const_apply,
          Function.const_apply, sub_neg_eq_add, two_smul]
      rw [hsub, norm_lp_const_unitInterval, norm_smul,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hu, mul_one]
    rw [heq, sub_self, norm_zero] at hnorm
    norm_num at hnorm
  have h1 := quadCounterUtility_const_ne_and_welfare Q hu
  have h2 := quadCounterUtility_const_ne_and_welfare Q hnegu
  refine ⟨θ₁, θ₂, hθ₁_ne, ?_, ?_⟩
  · rw [isOptimalGraphonIntervention_iff]
    refine ⟨h1.1, Lp.const 2 volume ((1 / 2 : ℝ) • u), h1.2.1, fun θHat hθHat aHat haHat ↦ ?_⟩
    exact (hbound θHat hθHat aHat haHat).trans_eq (h1.2.2.trans (hQ_eval u hu)).symm
  · rw [isOptimalGraphonIntervention_iff]
    refine ⟨h2.1, Lp.const 2 volume ((1 / 2 : ℝ) • (-u)), h2.2.1, fun θHat hθHat aHat haHat ↦ ?_⟩
    exact (hbound θHat hθHat aHat haHat).trans_eq (h2.2.2.trans (hQ_eval (-u) hnegu)).symm

/-- **Refutation of Theorem 3.2 (`thm:intervention-existence`, existence, general Hilbert
space)**: on any real Hilbert space `H` admitting an orthonormal sequence `e : ℕ → H`, there exists
a utility functional `U` satisfying every standing and local hypothesis of Theorem 3.2 (including
homogeneous unit-ball actions, `0 < C_B`, and strict contraction `1 / 2 < 1`) with constant-`1`
graphon and `θ = 0` for which no optimal graphon intervention exists. -/
theorem disproof_thm_intervention_existence_existence_of_orthonormal
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : ℕ → H) (he : Orthonormal ℝ e) :
    let S₀ : Set H := boundedActionBall 1
    let W : GraphonSpace := Graphon.const (volume : Measure unitInterval) 1
    let U : H → H → H → ℝ := fun a z θ' ↦
      -(1 / 2 : ℝ) * ‖a‖ ^ 2 + (1 / 2 : ℝ) * ⟪a, θ'⟫_ℝ - (1 / 2 : ℝ) * ‖θ'‖ ^ 2 +
        ∑' n : ℕ, 10 * (1 - ((n : ℝ) + 2)⁻¹) * ⟪z, e n⟫_ℝ ^ 2
    ThmInterventionExistenceHyps U ∧
      ¬ ∃ θBar : Lp H 2 (volume : Measure unitInterval),
        IsOptimalGraphonIntervention (fun _ ↦ S₀) U 0 W.toSymmKernel 1 θBar := by
  dsimp only
  let Q : H → ℝ := fun z ↦
    ∑' n : ℕ, 10 * (1 - ((n : ℝ) + 2)⁻¹) * ⟪z, e n⟫_ℝ ^ 2
  have hnt : Nontrivial H := ⟨⟨0, e 0, fun h ↦ by
    have h0 := he.1 0
    rw [← h, norm_zero] at h0
    norm_num at h0⟩⟩
  have hcoeff_nn : ∀ n : ℕ, 0 ≤ 10 * (1 - ((n : ℝ) + 2)⁻¹) := fun n ↦ by
    have h2 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hinv : ((n : ℝ) + 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h2
    linarith
  have hcoeff_lt : ∀ n : ℕ, 10 * (1 - ((n : ℝ) + 2)⁻¹) < 10 := fun n ↦ by
    have hpos : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
    linarith
  have hsum_bessel : ∀ z : H, Summable (fun n : ℕ ↦ ⟪z, e n⟫_ℝ ^ 2) := fun z ↦ by
    refine summable_of_sum_le (c := ‖z‖ ^ 2) (fun n ↦ sq_nonneg _) (fun s ↦ ?_)
    have hb := he.sum_inner_products_le (s := s) z
    refine le_trans ?_ hb
    refine Finset.sum_le_sum fun n _ ↦ ?_
    rw [real_inner_comm, Real.norm_eq_abs, sq_abs]
  have htsum_bessel_le : ∀ z : H, ∑' n : ℕ, ⟪z, e n⟫_ℝ ^ 2 ≤ ‖z‖ ^ 2 := fun z ↦ by
    refine (hsum_bessel z).tsum_le_of_sum_le fun s ↦ ?_
    have hb := he.sum_inner_products_le (s := s) z
    refine le_trans ?_ hb
    refine Finset.sum_le_sum fun n _ ↦ ?_
    rw [real_inner_comm, Real.norm_eq_abs, sq_abs]
  have hsum_Q : ∀ z : H,
      Summable (fun n : ℕ ↦ 10 * (1 - ((n : ℝ) + 2)⁻¹) * ⟪z, e n⟫_ℝ ^ 2) :=
    fun z ↦ Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (hcoeff_nn n) (sq_nonneg _))
      (fun n ↦ mul_le_mul_of_nonneg_right (hcoeff_lt n).le (sq_nonneg _))
      ((hsum_bessel z).mul_left 10)
  have hQ_le : ∀ z : H, Q z ≤ 10 * ‖z‖ ^ 2 := fun z ↦ by
    calc Q z ≤ ∑' n : ℕ, 10 * ⟪z, e n⟫_ℝ ^ 2 :=
          (hsum_Q z).tsum_le_tsum
            (fun n ↦ mul_le_mul_of_nonneg_right (hcoeff_lt n).le (sq_nonneg _))
            ((hsum_bessel z).mul_left 10)
      _ = 10 * ∑' n : ℕ, ⟪z, e n⟫_ℝ ^ 2 := tsum_mul_left
      _ ≤ 10 * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_left (htsum_bessel_le z) (by norm_num)
  have hQ_lt_of_ne_zero : ∀ z : H, z ≠ 0 → Q z < 10 * ‖z‖ ^ 2 := fun z hz ↦ by
    by_cases hall : ∀ n : ℕ, ⟪z, e n⟫_ℝ = 0
    · have hQ0 : Q z = 0 := by simp [Q, hall]
      rw [hQ0]
      have hpos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
      linarith
    · push Not at hall
      obtain ⟨m, hm⟩ := hall
      have hm_lt : 10 * (1 - ((m : ℝ) + 2)⁻¹) * ⟪z, e m⟫_ℝ ^ 2 < 10 * ⟪z, e m⟫_ℝ ^ 2 :=
        mul_lt_mul_of_pos_right (hcoeff_lt m) (sq_pos_of_ne_zero hm)
      calc Q z < ∑' n : ℕ, 10 * ⟪z, e n⟫_ℝ ^ 2 :=
            (hsum_Q z).tsum_lt_tsum (i := m)
              (fun n ↦ mul_le_mul_of_nonneg_right (hcoeff_lt n).le (sq_nonneg _))
              hm_lt ((hsum_bessel z).mul_left 10)
        _ = 10 * ∑' n : ℕ, ⟪z, e n⟫_ℝ ^ 2 := tsum_mul_left
        _ ≤ 10 * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_left (htsum_bessel_le z) (by norm_num)
  have hQ_bdd : ∀ z ∈ boundedActionBall (H := H) 1, Q z ≤ 10 := fun z hz ↦ by
    rw [mem_boundedActionBall_iff] at hz
    have h1 := hQ_le z
    nlinarith [norm_nonneg z]
  refine ⟨thmInterventionExistenceHyps_quadCounterUtility hnt Q hQ_bdd, ?_⟩
  rintro ⟨θBar, hopt⟩
  rw [isOptimalGraphonIntervention_iff] at hopt
  rcases hopt with ⟨hθBar_bud, aBar, haBar, hmax⟩
  obtain ⟨hz₀_sq, hw_le⟩ := quadCounterUtility_ne_welfare_le Q haBar
  set z₀ : H := ∫ y : unitInterval, aBar y ∂volume
  have hw_lt : graphonWelfare (quadCounterUtility Q)
      (Graphon.const (volume : Measure unitInterval) 1).toSymmKernel (0 + θBar) aBar < 17 / 8 := by
    by_cases hz₀ : z₀ = 0
    · have hQ0 : Q z₀ = 0 := by simp [Q, hz₀]
      rw [hQ0, add_zero] at hw_le
      nlinarith [sq_nonneg ‖θBar‖]
    · have hlt := hQ_lt_of_ne_zero z₀ hz₀
      linarith
  set δ : ℝ := 17 / 8 - graphonWelfare (quadCounterUtility Q)
      (Graphon.const (volume : Measure unitInterval) 1).toSymmKernel (0 + θBar) aBar
  have hδ : 0 < δ := sub_pos.mpr hw_lt
  obtain ⟨n, hn⟩ := exists_nat_gt (5 / (2 * δ))
  have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hinv_lt : (5 / 2 : ℝ) * ((n : ℝ) + 2)⁻¹ < δ := by
    rw [mul_comm, inv_mul_lt_iff₀ hn_pos]
    have hmul : 5 < (n : ℝ) * (2 * δ) := (div_lt_iff₀ (by positivity)).mp hn
    nlinarith
  have hQ_en : Q ((1 / 2 : ℝ) • e n) = (5 / 2 : ℝ) * (1 - ((n : ℝ) + 2)⁻¹) := by
    dsimp only [Q]
    rw [tsum_eq_single n]
    · rw [inner_smul_left, RCLike.conj_to_real, orthonormal_iff_ite.mp he n n]
      simp only [↓reduceIte]
      ring
    · intro k hkn
      rw [inner_smul_left, RCLike.conj_to_real, orthonormal_iff_ite.mp he n k]
      simp only [Ne.symm hkn, ↓reduceIte]
      ring
  have hseq := quadCounterUtility_const_ne_and_welfare Q (he.1 n)
  have hge : graphonWelfare (quadCounterUtility Q)
      (Graphon.const (volume : Measure unitInterval) 1).toSymmKernel
      (0 + Lp.const 2 volume (e n)) (Lp.const 2 volume ((1 / 2 : ℝ) • e n)) ≤
      graphonWelfare (quadCounterUtility Q)
      (Graphon.const (volume : Measure unitInterval) 1).toSymmKernel (0 + θBar) aBar :=
    hmax (Lp.const 2 volume (e n)) hseq.1 (Lp.const 2 volume ((1 / 2 : ℝ) • e n)) hseq.2.1
  rw [hseq.2.2, hQ_en] at hge
  dsimp only [δ] at hinv_lt
  linarith

/-- **Refutation of Theorem 3.2 (`thm:intervention-existence`, existence)**:
on the infinite-dimensional progressive action space
`ActionSpace boolConstFiltration boolUniformMeasure 1`, there exists a utility functional `U`
satisfying every standing and local hypothesis of Theorem 3.2 (including homogeneous unit-ball
actions, `0 < C_B`, and the strict contraction inequality `1 / 2 < 1`) with constant-`1` graphon
and `θ = 0` for which no optimal graphon intervention exists. -/
theorem disproof_thm_intervention_existence_existence :
    let H := ActionSpace boolConstFiltration boolUniformMeasure 1
    let S₀ : Set H := boundedActionBall 1
    let W : GraphonSpace := Graphon.const (volume : Measure unitInterval) 1
    ∃ U : H → H → H → ℝ,
      ThmInterventionExistenceHyps U ∧
      ¬ ∃ θBar : ActionProfileSpace boolConstFiltration boolUniformMeasure 1,
        IsOptimalGraphonIntervention (fun _ ↦ S₀) U 0 W.toSymmKernel 1 θBar :=
  ⟨_, disproof_thm_intervention_existence_existence_of_orthonormal
    dyadicProgOrthonormal orthonormal_dyadicProgOrthonormal⟩

end Papers.arxiv_2507_00561

end
