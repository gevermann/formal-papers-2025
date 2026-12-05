module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jens Göbel, Dario Dennstädt, Lukas Lanza,
   Karl Worthmann, Thomas Berger, Tobias Damm, "On Model Predictive Funnel Control with
   Equilibrium Endpoint Constraints", arXiv:2505.20090, https://arxiv.org/abs/2505.20090.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_20090.ErrataBase

/-!
# Counterexample 1 for Theorem 5 (`lemma:FMPCAlgRecFeasible`)

Formalizes the genuine-carrier counterexample showing why `UniqueZeroContinuation` cannot be
omitted from Theorem 5: `sqrtControlSystem (y, u) = 2 √|y| - u` lies in class `𝒮`
(`InSystemClassS`), and Algorithm 4 admits a valid closed-loop sequence with `yPred ≡ 0` and
`ψ ≡ 1`, yet the closed-loop IVP on `[2, 4]` from `y(2) = 0` has the escaping Carathéodory
solution `y_escape(t) = max(0, t - 5/2)²` satisfying `‖y_escape 4‖ = 9/4 > 1 = ψ(4)` and
`feasibleSet ψ 4 4 (y_escape 4) = ∅`.
-/

namespace Papers.arxiv_2505_20090

open Filter Function intervalIntegral MeasureTheory Metric Set
open scoped InnerProductSpace Topology

public section

section Counterexample1

/-- Counterexample vector field `f(y, u) = 2 √|y| - u` on `ℝ¹`, belonging to class `𝒮` while
failing forward uniqueness at the origin under zero input (`u ≡ 0`). -/
noncomputable def sqrtControlSystem (zu : StateVec 1 × StateVec 1) : StateVec 1 :=
  vec1 (2 * Real.sqrt |zu.1 0| - zu.2 0)

/-- Coordinate evaluation of `sqrtControlSystem`. -/
@[simp]
theorem sqrtControlSystem_apply (zu : StateVec 1 × StateVec 1) (i : Fin 1) :
    sqrtControlSystem zu i = 2 * Real.sqrt |zu.1 0| - zu.2 0 := by
  simp [sqrtControlSystem, vec1_apply]

/-- `sqrtControlSystem` satisfies `InSystemClassS` (with `ν = 1 / 2`). -/
theorem inSystemClassS_sqrtControlSystem : InSystemClassS sqrtControlSystem := by
  rw [inSystemClassS_iff, highGainProperty_iff]; refine ⟨⟨?_, ?_⟩, ?_⟩
  · have hc1 : Continuous (fun p : StateVec 1 × StateVec 1 ↦ p.1 0) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).continuous.comp
        ((EuclideanSpace.equiv (Fin 1) ℝ).continuous.comp continuous_fst)
    have hc2 : Continuous (fun p : StateVec 1 × StateVec 1 ↦ p.2 0) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).continuous.comp
        ((EuclideanSpace.equiv (Fin 1) ℝ).continuous.comp continuous_snd)
    have heq : sqrtControlSystem = fun p ↦ vec1 (2 * Real.sqrt |p.1 0| - p.2 0) := rfl
    rw [heq]; exact continuous_vec1.comp ((continuous_const.mul hc1.abs.sqrt).sub hc2)
  · refine ⟨1 / 2, by norm_num, by norm_num, fun K hK M ↦ ?_⟩
    obtain ⟨C₀, hC₀⟩ := (hK.image continuous_norm).bddAbove
    let C := max C₀ 0; let s := max (4 * (M + 2 * Real.sqrt C)) 0
    refine ⟨s, fun z hz v hv_lo hv_hi ↦ ?_⟩
    have hz_abs : |z 0| ≤ C := by
      have hzb : ‖z‖ ≤ C := (hC₀ ⟨z, hz, rfl⟩).trans (le_max_left C₀ 0)
      conv_lhs at hzb => rw [vec1_eq_self z, norm_vec1]
      exact hzb
    have hv_norm : ‖v‖ = |v 0| := by conv_lhs => rw [vec1_eq_self v, norm_vec1]
    have hv_sq : (1 / 4 : ℝ) ≤ (v 0) ^ 2 := by
      have : (1 / 2 : ℝ) ≤ |v 0| := by rwa [← hv_norm]
      nlinarith [sq_abs (v 0)]
    have hv_le1 : |v 0| ≤ 1 := by rwa [← hv_norm]
    have hsqrt_le : Real.sqrt |z 0| ≤ Real.sqrt C := Real.sqrt_le_sqrt hz_abs
    have hcross : -2 * Real.sqrt C ≤ 2 * v 0 * Real.sqrt |z 0| := by
      have habs : |2 * v 0 * (Real.sqrt |z 0|)| ≤ 2 * Real.sqrt C := by
        rw [abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_nonneg (Real.sqrt_nonneg _)]
        nlinarith [Real.sqrt_nonneg |z 0|]
      linarith [(abs_le.mp habs).1]
    have hinner : inner ℝ v (sqrtControlSystem (z, -(s • v))) =
        2 * v 0 * Real.sqrt |z 0| + s * (v 0) ^ 2 := by
      nth_rw 1 [vec1_eq_self v]
      have hf_eq : sqrtControlSystem (z, -(s • v)) = vec1 (2 * Real.sqrt |z 0| + s * v 0) := by
        ext i; fin_cases i; simp [sqrtControlSystem_apply, vec1_apply, sub_neg_eq_add]
      rw [hf_eq, inner_vec1]; ring
    have hs_nn : 0 ≤ s := le_max_right _ _
    have hs_ge : M + 2 * Real.sqrt C ≤ s / 4 := by
      linarith [le_max_left (4 * (M + 2 * Real.sqrt C)) 0]
    have hs_term : M + 2 * Real.sqrt C ≤ s * (v 0) ^ 2 :=
      (by linarith : M + 2 * Real.sqrt C ≤ s * (1 / 4)).trans
        (mul_le_mul_of_nonneg_left hv_sq hs_nn)
    rw [hinner]; linarith
  · ext i; fin_cases i; simp [sqrtControlSystem_apply]

private lemma isValidOuterFunnel_const_one :
    IsValidOuterFunnel (some (fun _ : ℝ ↦ (1 : ℝ))) := by
  rw [isValidOuterFunnel_some_iff]
  refine ⟨fun _ _ ↦ differentiableWithinAt_const 1, ?_, fun _ _ ↦ zero_lt_one⟩
  rw [show (fun _ : ℝ ↦ (1 : ℝ)) = Function.const ℝ (1 : ℝ) from rfl, derivWithin_const]
  exact continuousOn_const

/-- Cost upper-bound oracle `V_hat_sqrt t y = V_4(t, y) + 1`, satisfying `V_4 < V_hat_sqrt`
everywhere and `V_hat_sqrt t 0 = 1` for `t ≥ 0`. -/
noncomputable def V_hat_sqrt (t : ℝ) (y : StateVec 1) : ℝ :=
  mpfcValueFunction (some (fun _ ↦ 1)) 1 0 sqrtControlSystem
    (fun c s ↦ 2 * c / (1 - s)) (fun s ↦ s * Real.cos s) 4 t y + 1

/-- Evaluation formula for `V_hat_sqrt`. -/
@[simp]
theorem V_hat_sqrt_apply (t : ℝ) (y : StateVec 1) :
    V_hat_sqrt t y =
      mpfcValueFunction (some (fun _ ↦ 1)) 1 0 sqrtControlSystem
        (fun c s ↦ 2 * c / (1 - s)) (fun s ↦ s * Real.cos s) 4 t y + 1 := by
  rfl

private lemma V_hat_sqrt_zero {t : ℝ} (ht : 0 ≤ t) : V_hat_sqrt t 0 = 1 := by
  have hf0 : sqrtControlSystem (0, 0) = 0 :=
    (inSystemClassS_iff.mp inSystemClassS_sqrtControlSystem).2
  rw [V_hat_sqrt, mpfcValueFunction_zero_eq_zero isValidOuterFunnel_const_one
    posDef_one_fin1.posSemidef Matrix.PosSemidef.zero hf0 _ _ (by norm_num) ht, zero_add]

/-- Closed-loop MPFC witness for `sqrtControlSystem` with `ψ ≡ 1`, `h = 2`, `H = 4`, `Q = 1`,
`R = 0`, `y₀ = 0`, `V_hat_sqrt = V_4 + 1`, `cStar ≡ 1 / 2`, `TStar ≡ 1 / 2`, and `yPred ≡ 0`. -/
theorem isMPFCClosedLoop_sqrtControlSystem :
    IsMPFCClosedLoop sqrtControlSystem (some (fun _ ↦ 1)) 1 0
      (fun c s ↦ 2 * c / (1 - s)) (fun s ↦ s * Real.cos s)
      2 4 0 V_hat_sqrt (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 2) (fun _ _ ↦ 0) := by
  have hf0 : sqrtControlSystem (0, 0) = 0 :=
    (inSystemClassS_iff.mp inSystemClassS_sqrtControlSystem).2
  have hzero_sol : ∀ t : ℝ,
      funnelFeedback (fun s ↦ s * Real.cos s) (fun s ↦ 2 * (1 / 2 : ℝ) / (1 - s))
        (1 / 2) (1 / 2) t (0 : StateVec 1) = 0 := fun t ↦ by
    rcases lt_or_ge t (1 / 2) with ht | ht
    · rw [funnelFeedback_apply_of_lt _ _ ht, smul_zero]
    · rw [funnelFeedback_apply_of_ge _ _ ht]
  rw [isMPFCClosedLoop_iff]
  refine ⟨rfl, fun _ ↦ rfl, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, ?_, fun i ↦ ?_⟩
  · rw [mem_feasibleSet_iff]
    refine ⟨by norm_num, by norm_num, by norm_num, ?_, fun τ hτ ↦ ?_⟩
    · rw [norm_zero, funnelBoundary_zero]; norm_num
    · rw [OuterFunnel.le_some, funnelBoundary_apply]; nlinarith [hτ.1, hτ.2]
  · rw [isPredictedFunnelSol_iff]
    refine ⟨?_, rfl, fun τ hτ ↦ ?_, fun _ _ ↦ rfl⟩
    · rw [isCaratheodorySolOn_iff]
      refine ⟨continuousOn_const, fun t _ ↦ ?_, fun t _ ↦ ?_⟩
      · simp_rw [hzero_sol, hf0]; exact intervalIntegrable_const
      · simp_rw [hzero_sol, hf0, intervalIntegral.integral_zero, add_zero]
    · rw [norm_zero, funnelBoundary_apply]; nlinarith [hτ.2]
  · rw [V_hat_sqrt]; exact lt_add_one _
  · rw [V_hat_sqrt_zero le_rfl, mpfcCost_of_pos _ _ _ _ _ _ (by norm_num)]
    simp_rw [hzero_sol, stageCost_zero, intervalIntegral.integral_zero, zero_add]; norm_num
  · have htail_cost : mpfcCost (1 : Matrix (Fin 1) (Fin 1) ℝ) 0
        (fun τ ↦ if τ ≤ 4 - 2 then (0 : StateVec 1) else 0)
        (fun τ ↦ funnelFeedback (fun s ↦ s * Real.cos s) (fun s ↦ 2 * (1 / 2 : ℝ) / (1 - s))
          (1 / 2) (1 / 2 - 2) τ (if τ ≤ 4 - 2 then 0 else 0)) 4 (1 / 2) (1 / 2 - 2) = 1 / 2 :=
      mpfcCost_of_le_zero _ _ _ _ _ _ (by norm_num)
    rw [V_hat_sqrt_zero (samplingTime_nonneg (by norm_num) (i + 1)),
      mpfcCost_of_pos _ _ _ _ _ _ (by norm_num), htail_cost]
    simp_rw [hzero_sol, stageCost_zero, intervalIntegral.integral_zero, zero_add]; norm_num

/-- Non-zero escaping solution `y_escape(t) = max(0, t - 5/2)²` on `[2, 4]`. -/
noncomputable def y_escape (t : ℝ) : StateVec 1 :=
  vec1 ((max 0 (t - 5 / 2)) ^ 2)

/-- Coordinate evaluation of `y_escape`. -/
@[simp]
theorem y_escape_apply (t : ℝ) (i : Fin 1) : y_escape t i = (max 0 (t - 5 / 2)) ^ 2 := by
  simp [y_escape, vec1_apply]

/-- `y_escape` is a genuine Carathéodory solution of the `i = 1` closed-loop MPFC IVP on `[2, 4]`
with `y_escape 2 = 0`. -/
theorem y_escape_isCaratheodorySolOn :
    IsCaratheodorySolOn sqrtControlSystem
      (fun t ↦ funnelFeedback (fun s ↦ s * Real.cos s) (fun s ↦ 2 * (1 / 2 : ℝ) / (1 - s))
        (1 / 2) (1 / 2) (t - samplingTime 2 1) (y_escape t))
      2 4 y_escape := by
  let g : ℝ → StateVec 1 := fun s ↦ vec1 (2 * max 0 (s - 5 / 2))
  have hg_cont : Continuous g := continuous_vec1.comp
    (continuous_const.mul (continuous_const.max (continuous_id.sub continuous_const)))
  have hderiv : ∀ s : ℝ, HasDerivAt y_escape (g s) s :=
    fun s ↦ hasDerivAt_vec1 (hasDerivAt_max_zero_sq (5 / 2) s)
  have hmatch : ∀ s : ℝ, sqrtControlSystem (y_escape s,
      funnelFeedback (fun r ↦ r * Real.cos r) (fun r ↦ 2 * (1 / 2 : ℝ) / (1 - r))
        (1 / 2) (1 / 2) (s - samplingTime 2 1) (y_escape s)) = g s := fun s ↦ by
    have hsamp : samplingTime 2 1 = 2 := by simp [samplingTime_apply]
    have hu0 : funnelFeedback (fun r ↦ r * Real.cos r) (fun r ↦ 2 * (1 / 2 : ℝ) / (1 - r))
        (1 / 2) (1 / 2) (s - samplingTime 2 1) (y_escape s) = 0 := by
      rcases le_or_gt s (5 / 2) with hs | hs
      · have hy0 : y_escape s = 0 := by
          ext i; fin_cases i; simp [y_escape_apply, max_eq_left (sub_nonpos.mpr hs)]
        rw [hy0]; rcases lt_or_ge (s - samplingTime 2 1) (1 / 2) with hlt | hge
        · rw [funnelFeedback_apply_of_lt _ _ hlt, smul_zero]
        · rw [funnelFeedback_apply_of_ge _ _ hge]
      · rw [funnelFeedback_apply_of_ge _ _ (by linarith [hsamp])]
    rw [hu0]; ext i; fin_cases i
    simp only [sqrtControlSystem_apply, y_escape_apply, g, vec1_apply, PiLp.zero_apply, sub_zero]
    rw [abs_of_nonneg (sq_nonneg _), Real.sqrt_sq (le_max_left _ _)]
  rw [isCaratheodorySolOn_iff]
  refine ⟨continuous_vec1.continuousOn.comp
    (((continuous_const.max (continuous_id.sub continuous_const)).pow 2).continuousOn)
    (fun _ _ ↦ mem_univ _), fun t _ ↦ ?_, fun t _ ↦ ?_⟩
  · simp_rw [hmatch]; exact hg_cont.intervalIntegrable _ _
  · simp_rw [hmatch]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
      (hg_cont.intervalIntegrable _ _)]
    abel

/-- **Counterexample 1 (Theorem 5, `lemma:FMPCAlgRecFeasible`)**:
Without `UniqueZeroContinuation`, a closed-loop MPFC sequence exists for `sqrtControlSystem ∈ 𝒮`
with `ψ ≡ 1`, `h = 2`, `H = 4`, `y₀ = 0`, `yPred ≡ 0`, yet the non-zero Carathéodory solution
`y_escape` on `[2, 4]` starting at `y_escape 2 = yPred 1 0 = 0` violates both the predicted funnel
bound and the outer funnel `ψ(4) = 1` at `t = 4`, leaving `feasibleSet ψ 4 4 (y_escape 4) = ∅`. -/
theorem theorem5_counterexample_nonunique_escape :
    InSystemClassS sqrtControlSystem ∧
    IsValidOuterFunnel (some (fun _ ↦ 1)) ∧
    (1 : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef ∧
    (0 : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef ∧
    IsAdmissibleNussbaum (fun s ↦ s * Real.cos s) ∧
    (∀ c > 0, IsAdmissibleAlpha c (fun s ↦ 2 * c / (1 - s))) ∧
    OuterFunnel.Lt (some (fun _ ↦ 1)) ‖(0 : StateVec 1)‖ 0 ∧
    (∀ (t : ℝ) (y : StateVec 1),
      mpfcValueFunction (some (fun _ ↦ 1)) 1 0 sqrtControlSystem
        (fun c s ↦ 2 * c / (1 - s)) (fun s ↦ s * Real.cos s) 4 t y < V_hat_sqrt t y) ∧
    IsMPFCClosedLoop sqrtControlSystem (some (fun _ ↦ 1)) 1 0
      (fun c s ↦ 2 * c / (1 - s)) (fun s ↦ s * Real.cos s)
      2 4 0 V_hat_sqrt (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 2) (fun _ _ ↦ 0) ∧
    y_escape (samplingTime 2 1) = 0 ∧
    IsCaratheodorySolOn sqrtControlSystem
      (fun t ↦ funnelFeedback (fun s ↦ s * Real.cos s) (fun s ↦ 2 * (1 / 2 : ℝ) / (1 - s))
        (1 / 2) (1 / 2) (t - samplingTime 2 1) (y_escape t))
      (samplingTime 2 1) (samplingTime 2 2) y_escape ∧
    ‖y_escape 4‖ = 9 / 4 ∧
    max 0 (funnelBoundary (1 / 2) (1 / 2) (4 - samplingTime 2 1)) < ‖y_escape 4‖ ∧
    ¬ OuterFunnel.Le (some (fun _ ↦ 1)) ‖y_escape 4‖ 4 ∧
    feasibleSet (some (fun _ ↦ 1)) 4 4 (y_escape 4) = ∅ := by
  have hy2 : y_escape (samplingTime 2 1) = 0 := by
    ext i; fin_cases i; simp [samplingTime_apply, y_escape_apply]; norm_num
  have hnorm4 : ‖y_escape 4‖ = 9 / 4 := by
    have heq : y_escape 4 = vec1 (9 / 4) := by
      ext i; fin_cases i; simp only [y_escape_apply, vec1_apply]; norm_num
    rw [heq, norm_vec1]; norm_num
  have hmax_lt : max 0 (funnelBoundary (1 / 2) (1 / 2) (4 - samplingTime 2 1)) < ‖y_escape 4‖ := by
    rw [hnorm4, samplingTime_apply, funnelBoundary_apply]; norm_num
  have hnot_le : ¬ OuterFunnel.Le (some (fun _ ↦ 1)) ‖y_escape 4‖ 4 := by
    rw [OuterFunnel.le_some, hnorm4]; norm_num
  have hempty : feasibleSet (some (fun _ ↦ 1)) 4 4 (y_escape 4) = ∅ := by
    ext ⟨c, T⟩; simp only [mem_empty_iff_false, iff_false, mem_feasibleSet_iff]
    rintro ⟨_, hT, _, _, hle⟩
    have h0 := hle 0 ⟨le_rfl, hT⟩; rw [OuterFunnel.le_some] at h0; linarith
  have hs1 : samplingTime 2 1 = 2 := by simp [samplingTime_apply]
  have hs2 : samplingTime 2 2 = 4 := by simp [samplingTime_apply]; norm_num
  have hlt0 : OuterFunnel.Lt (some (fun _ ↦ 1)) ‖(0 : StateVec 1)‖ 0 := by
    rw [OuterFunnel.lt_some, norm_zero]; exact zero_lt_one
  refine ⟨inSystemClassS_sqrtControlSystem, isValidOuterFunnel_const_one,
    posDef_one_fin1.posSemidef, Matrix.PosSemidef.zero, isAdmissibleNussbaum_mul_cos,
    fun _ hc ↦ isAdmissibleAlpha_standard hc, hlt0, fun _ _ ↦ lt_add_one _,
    isMPFCClosedLoop_sqrtControlSystem, hy2, ?_, hnorm4, hmax_lt, hnot_le, hempty⟩
  conv => arg 3; rw [hs1]
  conv => arg 4; rw [hs2]
  exact y_escape_isCaratheodorySolOn

end Counterexample1

end

end Papers.arxiv_2505_20090
