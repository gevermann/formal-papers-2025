module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shibshankar Dey, Sanjay Mehrotra, Anirudh
   Subramanyam, "On Solving Chance-Constrained Models with Gaussian Mixture Distribution",
   arXiv:2511.16960, https://arxiv.org/abs/2511.16960v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_16960.Optimality

import PaperLib.Probability.GaussianTail.SzarekWerner
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Non-Degenerate Joint Non-Vacuity Witness for Theorem 2

This module constructs an explicit `n = 2`, `K = 2` Gaussian mixture chance-constrained program
over the compact square `[1, 2] × [1, 2]` with distinct means, distinct diagonal positive-definite
covariances, and `b = 10 > 0`, and verifies that all hypotheses of Theorem 2
(`theorem2_convergence_and_complexity`) hold simultaneously without vacuity.

## Main declarations

- `Papers.arxiv_2511_16960.nonvacuousWitnessDomain`: polyhedral specification of
  `[1, 2] × [1, 2]` in `PolyhedralDomain 2 0 4`.
- `Papers.arxiv_2511_16960.nonvacuousWitnessProblem`: 2-component, 2-dimensional GMM
  chance-constrained problem with distinct means and distinct positive-definite covariances.
- `Papers.arxiv_2511_16960.theorem2_joint_hypotheses_nonvacuous`: proof that all hypotheses of
  Theorem 2 hold jointly on this problem at `θ = 1 / 2`, `ρ = 1 / 4`, yielding concrete
  `1 / 10`-optimal PWL-O and PWL-I solutions.
-/

public section

noncomputable section

open Convexity MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal InnerProductSpace RealInnerProductSpace Matrix

namespace Papers.arxiv_2511_16960

private def nonvacuousWitnessA : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of ![![1, 0], ![0, 1], ![-1, 0], ![0, -1]]

private def nonvacuousWitnessDVec : Fin 4 → ℝ := ![1, 1, -2, -2]

/-- Polyhedral domain `[1, 2] × [1, 2] ⊆ ℝ²` represented in `PolyhedralDomain 2 0 4`. -/
def nonvacuousWitnessDomain : PolyhedralDomain 2 0 4 where
  H := 0
  h := 0
  A := nonvacuousWitnessA
  d := nonvacuousWitnessDVec

private def nonvacuousWitnessWeights : StdSimplex ℝ≥0 (Fin 2) where
  weights := Finsupp.equivFunOnFinite.symm fun _ ↦ (1 / 2 : ℝ≥0)
  nonneg := fun _ ↦ bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl, Fin.sum_univ_two]
    change (1 / 2 : ℝ≥0) + 1 / 2 = 1
    norm_num

private def vec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![a, b]

private lemma vec2_zero (a b : ℝ) : vec2 a b 0 = a := rfl

private lemma vec2_one (a b : ℝ) : vec2 a b 1 = b := rfl

/-- Non-degenerate 2-component, 2-dimensional GMM chance-constrained problem over `[1, 2] × [1, 2]`
with distinct means, distinct diagonal positive-definite covariances, and `b = 10`. -/
def nonvacuousWitnessProblem : GmmChanceConstrainedProblem 2 2 where
  X := nonvacuousWitnessDomain.toSet
  c := vec2 1 1
  b := 10
  weights := nonvacuousWitnessWeights
  mu := ![vec2 0 0, vec2 1 0]
  Sigma := ![Matrix.diagonal ![1, 2], Matrix.diagonal ![2, 1]]

private lemma matrixRow_toEuclideanLin {n m : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    M.toEuclideanLin x j = ∑ k : Fin n, M j k * x k := by
  change (M.toLpLin 2 2 x).ofLp j = _
  rw [Matrix.ofLp_toLpLin, Matrix.toLin'_apply]
  rfl

private lemma nonvacuousWitnessA_eval (x : EuclideanSpace ℝ (Fin 2)) :
    nonvacuousWitnessDomain.A.toEuclideanLin x 0 = x 0 ∧
      nonvacuousWitnessDomain.A.toEuclideanLin x 1 = x 1 ∧
      nonvacuousWitnessDomain.A.toEuclideanLin x 2 = -x 0 ∧
      nonvacuousWitnessDomain.A.toEuclideanLin x 3 = -x 1 := by
  have hrow : ∀ j : Fin 4, nonvacuousWitnessDomain.A.toEuclideanLin x j =
      nonvacuousWitnessA j 0 * x 0 + nonvacuousWitnessA j 1 * x 1 := fun j ↦ by
    rw [nonvacuousWitnessDomain, matrixRow_toEuclideanLin, Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hrow 0]; simp [nonvacuousWitnessA]
  · rw [hrow 1]; simp [nonvacuousWitnessA]
  · rw [hrow 2]; simp [nonvacuousWitnessA]
  · rw [hrow 3]; simp [nonvacuousWitnessA]

private lemma mem_nonvacuousWitnessDomain_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ nonvacuousWitnessDomain.toSet ↔
      1 ≤ x 0 ∧ x 0 ≤ 2 ∧ 1 ≤ x 1 ∧ x 1 ≤ 2 := by
  rw [PolyhedralDomain.mem_toSet_iff, PolyhedralDomain.mem_iff]
  obtain ⟨hA0, hA1, hA2, hA3⟩ := nonvacuousWitnessA_eval x
  have hd0 : nonvacuousWitnessDomain.d 0 = 1 := rfl
  have hd1 : nonvacuousWitnessDomain.d 1 = 1 := rfl
  have hd2 : nonvacuousWitnessDomain.d 2 = -2 := rfl
  have hd3 : nonvacuousWitnessDomain.d 3 = -2 := rfl
  constructor
  · rintro ⟨_, hIneq⟩
    have i0 := hIneq 0
    have i1 := hIneq 1
    have i2 := hIneq 2
    have i3 := hIneq 3
    rw [hA0, hd0] at i0
    rw [hA1, hd1] at i1
    rw [hA2, hd2] at i2
    rw [hA3, hd3] at i3
    exact ⟨i0, by linarith, i1, by linarith⟩
  · rintro ⟨h00, h01, h10, h11⟩
    refine ⟨fun i ↦ Fin.elim0 i, fun j ↦ match j with
      | 0 => by rw [hA0, hd0]; exact h00
      | 1 => by rw [hA1, hd1]; exact h10
      | 2 => by rw [hA2, hd2]; linarith
      | 3 => by rw [hA3, hd3]; linarith⟩

private lemma fderiv_matrixRowSub_apply {n m : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin m → ℝ) (j : Fin m) (x u : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun y ↦ M.toEuclideanLin y j - v j) x u = M.toEuclideanLin u j := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    ({ toFun := fun y ↦ M.toEuclideanLin y j
       map_add' := fun y z ↦ by simp
       map_smul' := fun c y ↦ by simp } : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ).toContinuousLinearMap
  have hfun : (fun y ↦ M.toEuclideanLin y j - v j) = ⇑L - fun _ ↦ v j := rfl
  have hfd : HasFDerivAt (⇑L - fun _ ↦ v j) L x := by
    have h0 := L.hasFDerivAt.sub (hasFDerivAt_const (v j) x)
    rwa [sub_zero] at h0
  rw [hfun, hfd.fderiv]
  rfl

private lemma cdf_two_gt_seven_eighths : (7 / 8 : ℝ) < cdf (gaussianReal 0 1) 2 := by
  have hq := gaussianQ_lt_half_mul_exp_neg_sq_div_two (show (0 : ℝ) < 2 by norm_num)
  have hexp_ge : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp2 : (4 : ℝ) ≤ Real.exp 2 := by
    have h := mul_self_le_mul_self (by positivity) hexp_ge
    rw [← Real.exp_add, one_add_one_eq_two] at h
    linarith
  have hexp_neg2 : Real.exp (-(2 : ℝ) ^ 2 / 2) ≤ 1 / 4 := by
    rw [show -(2 : ℝ) ^ 2 / 2 = -(2 : ℝ) by norm_num, Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) hexp2
  have hq_lt : gaussianQ 2 < 1 / 8 := hq.trans_le (by linarith)
  rw [gaussianQ_eq_one_sub_cdf] at hq_lt
  linarith

private lemma quadForm_diagonal {n : ℕ} (d : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    quadForm (Matrix.diagonal d) x = ∑ i : Fin n, d i * (x i) ^ 2 := by
  rw [quadForm_def, EuclideanSpace.inner_eq_star_dotProduct]
  change ((Matrix.diagonal d).toLpLin 2 2 x).ofLp ⬝ᵥ star (x.ofLp) = _
  rw [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec_diagonal]
  simp only [star_trivial]
  ring

private lemma gmmProb_nonvacuousWitness_gt {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ nonvacuousWitnessDomain.toSet) :
    (7 / 8 : ℝ) < gmmProb nonvacuousWitnessProblem x := by
  obtain ⟨hx0_ge, hx0_le, hx1_ge, hx1_le⟩ := (mem_nonvacuousWitnessDomain_iff x).mp hx
  have hx_ne : x ≠ 0 := fun h ↦ by
    have h0 : x 0 = 0 := by simp [h]
    linarith
  have hcomp_gt : ∀ k : Fin 2, (7 / 8 : ℝ) <
      compProb nonvacuousWitnessProblem.b (nonvacuousWitnessProblem.mu k)
        (nonvacuousWitnessProblem.Sigma k) x := by
    intro k
    rw [compProb_of_ne_zero _ _ _ hx_ne]
    have hS_pos : (nonvacuousWitnessProblem.Sigma k).PosDef := by
      fin_cases k <;> exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
    have hstd_pos : 0 < quadStd (nonvacuousWitnessProblem.Sigma k) x :=
      quadStd_pos_of_posDef hS_pos hx_ne
    have hquad_le : quadForm (nonvacuousWitnessProblem.Sigma k) x ≤ 16 := by
      fin_cases k
      · change quadForm (Matrix.diagonal ![1, 2]) x ≤ 16
        rw [quadForm_diagonal, Fin.sum_univ_two]
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
        nlinarith
      · change quadForm (Matrix.diagonal ![2, 1]) x ≤ 16
        rw [quadForm_diagonal, Fin.sum_univ_two]
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
        nlinarith
    have hstd_le : quadStd (nonvacuousWitnessProblem.Sigma k) x ≤ 4 := by
      rw [quadStd_def]
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    have hnum_ge : (8 : ℝ) ≤
        nonvacuousWitnessProblem.b - ⟪nonvacuousWitnessProblem.mu k, x⟫_ℝ := by
      fin_cases k
      · change (8 : ℝ) ≤ 10 - ⟪vec2 0 0, x⟫_ℝ
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
        simp only [star_trivial, Fin.isValue, vec2_zero, vec2_one, mul_zero, add_zero]
        norm_num
      · change (8 : ℝ) ≤ 10 - ⟪vec2 1 0, x⟫_ℝ
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
        simp only [star_trivial, Fin.isValue, vec2_zero, vec2_one, mul_one, mul_zero, add_zero]
        linarith
    have hscore_ge : (2 : ℝ) ≤ (nonvacuousWitnessProblem.b -
        ⟪nonvacuousWitnessProblem.mu k, x⟫_ℝ) / quadStd (nonvacuousWitnessProblem.Sigma k) x :=
      (le_div_iff₀ hstd_pos).mpr (by nlinarith)
    exact cdf_two_gt_seven_eighths.trans_le
      ((TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone hscore_ge)
  rw [gmmProb_def]
  have hw0 : (nonvacuousWitnessProblem.weights.weights 0 : ℝ) = 1 / 2 := by
    simp [nonvacuousWitnessProblem, nonvacuousWitnessWeights]
  have hw1 : (nonvacuousWitnessProblem.weights.weights 1 : ℝ) = 1 / 2 := by
    simp [nonvacuousWitnessProblem, nonvacuousWitnessWeights]
  rw [Fin.sum_univ_two, hw0, hw1]
  linarith [hcomp_gt 0, hcomp_gt 1]

/-- Joint non-vacuity verification: `nonvacuousWitnessProblem` and `nonvacuousWitnessDomain`
simultaneously satisfy every hypothesis of `theorem2_convergence_and_complexity` at `θ = 1 / 2`,
`ρ = 1 / 4` (with distinct means, distinct non-scalar PD covariances, and `0 < P.b`), and produce
concrete `1 / 10`-optimal PWL-O and PWL-I solutions. -/
theorem theorem2_joint_hypotheses_nonvacuous :
    nonvacuousWitnessProblem.mu 0 ≠ nonvacuousWitnessProblem.mu 1 ∧
      nonvacuousWitnessProblem.Sigma 0 ≠ nonvacuousWitnessProblem.Sigma 1 ∧
      0 < nonvacuousWitnessProblem.b ∧
      nonvacuousWitnessProblem.X = nonvacuousWitnessDomain.toSet ∧
      IsCompact nonvacuousWitnessProblem.X ∧
      (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧
      AssumptionPosDef nonvacuousWitnessProblem ∧
      AssumptionNonemptyInterior nonvacuousWitnessProblem (1 / 2) (1 / 4) ∧
      AssumptionZeroInfeasible nonvacuousWitnessProblem (1 / 2) ∧
      AssumptionLICQ nonvacuousWitnessProblem nonvacuousWitnessDomain (1 / 2) ∧
      ∃ (τ : ℝ) (Lo Ro : ℕ) (Bo : ValidBreakpoints Lo Ro)
        (Li Ri : ℕ) (Bi : ValidBreakpoints Li Ri)
        (zLo zHi : ℝ) (xOA xIA : EuclideanSpace ℝ (Fin 2)),
        0 < τ ∧ τ ≤ 1 / 10 ∧
        xOA ∈ pwlOuterFeasibleSet nonvacuousWitnessProblem Bo zLo zHi (1 / 2) ∧
        xIA ∈ pwlInnerFeasibleSet nonvacuousWitnessProblem Bi zLo zHi (1 / 2) ∧
        IsTauOptimal nonvacuousWitnessProblem (1 / 2) (1 / 10) xOA ∧
        IsTauOptimal nonvacuousWitnessProblem (1 / 2) (1 / 10) xIA := by
  have hmu_ne : nonvacuousWitnessProblem.mu 0 ≠ nonvacuousWitnessProblem.mu 1 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    change vec2 0 0 0 = vec2 1 0 0 at h0
    rw [vec2_zero, vec2_zero] at h0
    norm_num at h0
  have hSig_ne : nonvacuousWitnessProblem.Sigma 0 ≠ nonvacuousWitnessProblem.Sigma 1 := by
    intro h
    have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    simp [nonvacuousWitnessProblem] at h0
  have hb_pos : 0 < nonvacuousWitnessProblem.b := by norm_num [nonvacuousWitnessProblem]
  have hX_eq : nonvacuousWitnessProblem.X = nonvacuousWitnessDomain.toSet := rfl
  have hX_comp : IsCompact nonvacuousWitnessProblem.X := by
    have hclosed_dom : IsClosed nonvacuousWitnessDomain.toSet := by
      have heq : nonvacuousWitnessDomain.toSet =
          (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) ⁻¹' Set.Icc 1 2 ∩
          (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) ⁻¹' Set.Icc 1 2 := by
        ext x
        rw [mem_nonvacuousWitnessDomain_iff]
        simp [Set.mem_Icc, and_assoc]
      rw [heq]
      exact (isClosed_Icc.preimage (EuclideanSpace.proj 0).continuous).inter
        (isClosed_Icc.preimage (EuclideanSpace.proj 1).continuous)
    have hsub : nonvacuousWitnessDomain.toSet ⊆
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 4 := by
      intro x hx
      obtain ⟨h00, h01, h10, h11⟩ := (mem_nonvacuousWitnessDomain_iff x).mp hx
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖x‖ ^ 2 ≤ (4 : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs]
        nlinarith
      nlinarith [norm_nonneg x]
    rw [hX_eq]
    exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 4).of_isClosed_subset
      hclosed_dom hsub
  have hpos : AssumptionPosDef nonvacuousWitnessProblem := by
    rw [assumptionPosDef_iff]
    intro k
    fin_cases k <;> exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hni : AssumptionNonemptyInterior nonvacuousWitnessProblem (1 / 2) (1 / 4) := by
    rw [assumptionNonemptyInterior_iff]
    refine ⟨by norm_num, fun θ' hθ' ↦ ⟨vec2 1 1, ?_⟩⟩
    have hx_dom : vec2 1 1 ∈ nonvacuousWitnessDomain.toSet := by
      rw [mem_nonvacuousWitnessDomain_iff, vec2_zero, vec2_one]
      norm_num
    have hp := gmmProb_nonvacuousWitness_gt hx_dom
    rw [mem_feasibleSet_iff]
    exact ⟨hx_dom, by linarith [hθ'.2]⟩
  have hz : AssumptionZeroInfeasible nonvacuousWitnessProblem (1 / 2) := by
    rw [assumptionZeroInfeasible_iff]
    intro hb0
    linarith [hb_pos]
  have hlicq : AssumptionLICQ nonvacuousWitnessProblem nonvacuousWitnessDomain (1 / 2) := by
    rw [assumptionLICQ_def]
    refine ⟨rfl, fun x hx _ ↦ ?_⟩
    have hx_dom : x ∈ nonvacuousWitnessDomain.toSet := ((mem_feasibleSet_iff _ _ _).mp hx).1
    have hp_gt := gmmProb_nonvacuousWitness_gt hx_dom
    have hunit_empty : IsEmpty {_u : Unit // gmmProb nonvacuousWitnessProblem x - 1 / 2 = 0} :=
      ⟨fun ⟨_, hu⟩ ↦ by linarith⟩
    rw [hasPolyhedralChanceLICQ_def, Fintype.linearIndependent_iff]
    intro s hs
    have hev : ∀ u : EuclideanSpace ℝ (Fin 2),
        (∑ k : Fin 0 ⊕ ({j : Fin 4 // nonvacuousWitnessDomain.A.toEuclideanLin x j -
            nonvacuousWitnessDomain.d j = 0} ⊕
            {_u : Unit // gmmProb nonvacuousWitnessProblem x - 1 / 2 = 0}),
          s k • Sum.elim (fun i ↦ fderiv ℝ (fun y ↦ nonvacuousWitnessDomain.H.toEuclideanLin y i -
            nonvacuousWitnessDomain.h i) x)
            (Sum.elim (fun j : {j : Fin 4 // nonvacuousWitnessDomain.A.toEuclideanLin x j -
                nonvacuousWitnessDomain.d j = 0} ↦
              fderiv ℝ (fun y ↦ nonvacuousWitnessDomain.A.toEuclideanLin y j.1 -
                nonvacuousWitnessDomain.d j.1) x)
              (fun _ ↦ fderiv ℝ (fun y ↦ gmmProb nonvacuousWitnessProblem y - 1 / 2) x)) k) u =
        0 := fun u ↦ by rw [hs]; rfl
    have hev_simp : ∀ u : EuclideanSpace ℝ (Fin 2),
        ∑ j : {j : Fin 4 // nonvacuousWitnessDomain.A.toEuclideanLin x j -
            nonvacuousWitnessDomain.d j = 0},
          s (Sum.inr (Sum.inl j)) * nonvacuousWitnessDomain.A.toEuclideanLin u j.1 = 0 := by
      intro u
      have h0 := hev u
      have huniv_empty : (Finset.univ : Finset {_u : Unit //
          gmmProb nonvacuousWitnessProblem x - 1 / 2 = 0}) = ∅ :=
        Finset.eq_empty_of_forall_notMem fun ⟨_, hu⟩ _ ↦ by linarith
      rw [Fintype.sum_sum_type, Finset.univ_eq_empty, Finset.sum_empty, zero_add,
        Fintype.sum_sum_type, huniv_empty, Finset.sum_empty, add_zero] at h0
      simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        Sum.elim_inr, Sum.elim_inl, fderiv_matrixRowSub_apply] at h0
      exact h0
    obtain ⟨hxA0, hxA1, hxA2, hxA3⟩ := nonvacuousWitnessA_eval x
    have hneq02 : ¬ (nonvacuousWitnessDomain.A.toEuclideanLin x 0 -
        nonvacuousWitnessDomain.d 0 = 0 ∧
        nonvacuousWitnessDomain.A.toEuclideanLin x 2 -
          nonvacuousWitnessDomain.d 2 = 0) := by
      rintro ⟨ha, hb⟩
      have hd0 : nonvacuousWitnessDomain.d 0 = 1 := rfl
      have hd2 : nonvacuousWitnessDomain.d 2 = -2 := rfl
      rw [hxA0, hd0] at ha
      rw [hxA2, hd2] at hb
      linarith
    have hneq13 : ¬ (nonvacuousWitnessDomain.A.toEuclideanLin x 1 -
        nonvacuousWitnessDomain.d 1 = 0 ∧
        nonvacuousWitnessDomain.A.toEuclideanLin x 3 -
          nonvacuousWitnessDomain.d 3 = 0) := by
      rintro ⟨ha, hb⟩
      have hd1 : nonvacuousWitnessDomain.d 1 = 1 := rfl
      have hd3 : nonvacuousWitnessDomain.d 3 = -2 := rfl
      rw [hxA1, hd1] at ha
      rw [hxA3, hd3] at hb
      linarith
    obtain ⟨he0_0, he0_1, he0_2, he0_3⟩ := nonvacuousWitnessA_eval (vec2 1 0)
    rw [vec2_zero] at he0_0 he0_2
    rw [vec2_one] at he0_1 he0_3
    obtain ⟨he1_0, he1_1, he1_2, he1_3⟩ := nonvacuousWitnessA_eval (vec2 0 1)
    rw [vec2_zero] at he1_0 he1_2
    rw [vec2_one] at he1_1 he1_3
    have hfin4 : ∀ a : Fin 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := fun a ↦ by fin_cases a <;> simp
    rintro (i | (⟨j, hj⟩ | ⟨u, hu⟩))
    · exact Fin.elim0 i
    · rcases hfin4 j with rfl | rfl | rfl | rfl
      · have hv := hev_simp (vec2 1 0)
        rw [Finset.sum_eq_single ⟨0, hj⟩] at hv
        · rw [he0_0, mul_one] at hv
          exact hv
        · rintro ⟨k, hk⟩ _ hne
          rcases hfin4 k with rfl | rfl | rfl | rfl
          · exact absurd rfl hne
          · rw [he0_1, mul_zero]
          · exact absurd ⟨hj, hk⟩ hneq02
          · rw [he0_3, neg_zero, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hv := hev_simp (vec2 0 1)
        rw [Finset.sum_eq_single ⟨1, hj⟩] at hv
        · rw [he1_1, mul_one] at hv
          exact hv
        · rintro ⟨k, hk⟩ _ hne
          rcases hfin4 k with rfl | rfl | rfl | rfl
          · rw [he1_0, mul_zero]
          · exact absurd rfl hne
          · rw [he1_2, neg_zero, mul_zero]
          · exact absurd ⟨hj, hk⟩ hneq13
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hv := hev_simp (vec2 1 0)
        rw [Finset.sum_eq_single ⟨2, hj⟩] at hv
        · rw [he0_2] at hv; linarith
        · rintro ⟨k, hk⟩ _ hne
          rcases hfin4 k with rfl | rfl | rfl | rfl
          · exact absurd ⟨hk, hj⟩ hneq02
          · rw [he0_1, mul_zero]
          · exact absurd rfl hne
          · rw [he0_3, neg_zero, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hv := hev_simp (vec2 0 1)
        rw [Finset.sum_eq_single ⟨3, hj⟩] at hv
        · rw [he1_3] at hv; linarith
        · rintro ⟨k, hk⟩ _ hne
          rcases hfin4 k with rfl | rfl | rfl | rfl
          · rw [he1_0, mul_zero]
          · exact absurd ⟨hk, hj⟩ hneq13
          · rw [he1_2, neg_zero, mul_zero]
          · exact absurd rfl hne
        · intro h; exact absurd (Finset.mem_univ _) h
    · exact (hunit_empty.false ⟨u, hu⟩).elim
  obtain ⟨τ, Lo, Ro, Bo, Li, Ri, Bi, zLo, zHi, xOA, xIA,
    hτ_pos, hτ_le, _, _, hxOA_mem, hxIA_mem, _, hOA_tau, hIA_tau, _⟩ :=
    corollary_tau_optimal_approx nonvacuousWitnessProblem nonvacuousWitnessDomain
      hX_comp (by norm_num) (by norm_num) hpos hni hz hlicq (show (0 : ℝ) < 1 / 10 by norm_num)
  exact ⟨hmu_ne, hSig_ne, hb_pos, hX_eq, hX_comp, by norm_num, by norm_num, hpos, hni, hz, hlicq,
    τ, Lo, Ro, Bo, Li, Ri, Bi, zLo, zHi, xOA, xIA, hτ_pos, hτ_le,
    hxOA_mem, hxIA_mem, hOA_tau, hIA_tau⟩

end Papers.arxiv_2511_16960
