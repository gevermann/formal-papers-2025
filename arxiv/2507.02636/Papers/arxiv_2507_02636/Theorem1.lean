module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ning Qi, Yousuf Baker, Bolun Xu, "Online
   Convex Optimization for Coordinated Long-Term and Short-Term Isolated Microgrid Dispatch",
   arXiv:2507.02636 (v2), https://arxiv.org/abs/2507.02636, DOI:
   https://doi.org/10.1016/j.apenergy.2026.127725. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_02636.Regret

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Standing Non-Vacuity and Schedule Refutation of Literal Theorem 1

Formalization of the standing non-vacuity and dynamic schedule refutation of literal Theorem 1
(`\label{tm}`, `OCO.tex:294, 315–332`) of Ning Qi, Yousuf Baker, and Bolun Xu, *"Online Convex
Optimization for Coordinated Long-Term and Short-Term Isolated Microgrid Dispatch"*
(`arXiv:2507.02636v2`), using standard Lean axioms.

## Main Results

- `theorem1_literal_standing_nonvacuity`: verifies that permitting `T`-dependent `J(T)` and
  `γ₀(T)` while keeping Algorithm 1's unrescaled primal stepsizes `α₀ = 2` satisfies all standing
  TED, convexity, subdifferential, Lipschitz, kernel-MSE, and secant-error hypotheses for `T ≥ 1`.
- `theorem1_literal_schedule_refutation`: proves under that exact setup that every expert iterate
  equals `(-1 : ℝ) ^ t`, giving `dynamicRegret = T` and `ocoRegret = T * (1 + T ^ c)` and
  refuting the claimed sublinear regret bound of literal Theorem 1.
-/

public section

namespace Papers.arxiv_2507_02636

open Filter
open scoped BigOperators InnerProductSpace

/-! ### Private Rollout and Asymptotic Helpers -/

private theorem errCurve_abs_le {M : ℕ} (hM : 2 ≤ M) :
    let fCurve : ℝ → ℝ := fun t ↦ t ^ 2
    let err : ℝ := fCurve (1 / 2) - (IntervalSubdivision.uniform (by norm_num : (0 : ℝ) ≤ 2)
      (M - 1) (Nat.sub_pos_of_lt hM)).piecewiseLinear fCurve (1 / 2)
    |err| ≤ 1 * 2 * (2 - 0 : ℝ) ^ 2 / ((M : ℝ) - 1) ^ 2 := by
  intro fCurve _
  have hf_cont : ContinuousOn fCurve (Set.Icc 0 2) := by dsimp only [fCurve]; fun_prop
  have hf' : ∀ x ∈ Set.Ioo (0 : ℝ) 2, HasDerivAt fCurve (2 * x) x := fun x _ ↦ by
    have hmul : HasDerivAt (fun t : ℝ ↦ t * t) (1 * x + x * 1) x :=
      (hasDerivAt_id' x).mul (hasDerivAt_id' x)
    rw [show (fun t : ℝ ↦ t * t) = fCurve from funext fun t ↦ (sq t).symm] at hmul
    convert hmul using 1; ring
  have hsec := approxError_per_period_le_of_c2_secant (by norm_num : (0 : ℝ) ≤ 2) hM hf_cont hf'
    (fun x _ ↦ by simpa only [mul_one] using (hasDerivAt_id' x).const_mul 2)
    (fun _ _ ↦ by norm_num : ∀ x ∈ Set.Ioo (0 : ℝ) 2, |(2 : ℝ)| ≤ 2)
    (p := 1 / 2) ⟨by norm_num, by norm_num⟩
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hM_sub : (0 : ℝ) < (M : ℝ) - 1 := by linarith only [hM2]
  have hM1 : 0 < ((M : ℝ) - 1) ^ 2 := by positivity
  have hcalc : (2 / 8 : ℝ) * ((2 - 0 : ℝ) / ((M : ℝ) - 1)) ^ 2 = 1 / ((M : ℝ) - 1) ^ 2 := by
    field_simp [hM_sub.ne']; ring
  exact hsec.trans
    (hcalc ▸ div_le_div_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 1 * 2 * (2 - 0 : ℝ) ^ 2) hM1.le)

private theorem sum_toReal_vqbOcoWeights_eq_one {M : ℕ} (hM : 0 < M) (γ : ℝ)
    (cumLoss : Fin M → ℝ) :
    ∑ j : Fin M, (Optimization.vqbOcoWeights M hM γ cumLoss j).toReal = 1 := by
  simp_rw [Optimization.toReal_vqbOcoWeights_apply, ← Finset.sum_div]
  let j₀ : Fin M := ⟨0, hM⟩
  have hpos : 0 < ∑ j : Fin M,
      (Optimization.telescopingPriorPMF M hM j).toReal * Real.exp (-γ * cumLoss j) :=
    Finset.sum_pos' (fun j _ ↦ mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)
      ⟨j₀, Finset.mem_univ j₀, mul_pos (Optimization.toReal_telescopingPriorPMF_pos hM j₀)
        (Real.exp_pos _)⟩
  exact div_self hpos.ne'

private theorem lit_rollout_expert_eq {c κ : ℝ} (hc0 : 0 < c) (T : ℕ) :
    let θ := (T : ℝ) ^ c
    let γ₀ := 1 / (2 * (2 * (1 + θ)))
    let dp : DispatchParams :=
      { α₀ := 2, β₀ := 1, γ₀ := γ₀, M₀ := 1, θ₀ := 1, S₀ := 1, c := c, κ := κ }
    let X : Set ℝ := Set.Icc (-1 : ℝ) 1
    let subgrad : ℕ → ℝ → ℝ := fun _ x ↦ 2 * (1 + θ) * x
    let g : ℕ → ℝ → Fin 1 → ℝ := fun _ x _ ↦ x - 1
    let xInit : Fin (scheduleNumExperts dp T) → ℝ := fun _ ↦ 1
    let rollout := coordinatedDispatchRollout X dp T subgrad g xInit
    (∀ t ≤ T, ∀ i, (rollout t).expert i = (-1 : ℝ) ^ t) ∧
      (∀ t < T, coordinatedDispatchDecision X dp T subgrad g xInit t = (-1 : ℝ) ^ t) := by
  intro θ γ₀ dp X subgrad g xInit rollout
  have hX_conv : Convex ℝ X := convex_Icc (-1) 1
  have hg_conv : ∀ t, ∀ k : Fin 1, ConvexOn ℝ X (fun x ↦ g t x k) := fun _ _ ↦
    (convexOn_id hX_conv).sub (concaveOn_const 1 hX_conv)
  have hq₀ : ∀ i k, 0 ≤ (coordinatedDispatchInitState 1 dp T xInit).queue i k :=
    fun _ _ ↦ by simp only [coordinatedDispatchInitState_queue, le_rfl]
  have hagg_const : ∀ t, (∀ j, (rollout t).expert j = (-1 : ℝ) ^ t) →
      Optimization.vqbOcoAggregate (scheduleNumExperts dp T) (scheduleNumExperts_pos dp T)
        (scheduleGamma dp T) (rollout t) = (-1 : ℝ) ^ t := fun t hj ↦ by
    rw [Optimization.vqbOcoAggregate_def]
    calc
      ∑ j : Fin (scheduleNumExperts dp T), (Optimization.vqbOcoWeights (scheduleNumExperts dp T)
          (scheduleNumExperts_pos dp T) (scheduleGamma dp T) (rollout t).cumLoss j).toReal •
          (rollout t).expert j
        = (∑ j : Fin (scheduleNumExperts dp T),
          (Optimization.vqbOcoWeights (scheduleNumExperts dp T)
            (scheduleNumExperts_pos dp T) (scheduleGamma dp T) (rollout t).cumLoss j).toReal) *
            (-1 : ℝ) ^ t := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hj j, smul_eq_mul]
      _ = (-1 : ℝ) ^ t := by
          rw [sum_toReal_vqbOcoWeights_eq_one (scheduleNumExperts_pos dp T), one_mul]
  have hexp : ∀ t ≤ T, ∀ i, (rollout t).expert i = (-1 : ℝ) ^ t := by
    intro t ht
    induction t with
    | zero =>
      intro i
      dsimp only [rollout]
      rw [coordinatedDispatchRollout_zero, coordinatedDispatchInitState_expert]
      simp only [xInit, pow_zero]
    | succ t ih =>
      have iht := ih (Nat.le_of_lt ht)
      intro i
      dsimp only [rollout]
      rw [coordinatedDispatchRollout_succ, Optimization.vqbOcoNextState_expert]
      have hagg := hagg_const t iht
      have hα_nn := Optimization.vqbStepAlpha_nonneg (by norm_num : (0 : ℝ) ≤ dp.α₀) dp.c i t
      have hβ_nn := Optimization.vqbStepBeta_nonneg (by norm_num : (0 : ℝ) ≤ dp.β₀) dp.α₀ dp.c i t
      have hq_t : ∀ k : Fin 1, 0 ≤ (rollout t).queue i k := fun k ↦ by
        dsimp only [rollout]
        rw [coordinatedDispatchRollout_apply]
        exact Optimization.vqbOcoRollout_queue_nonneg X
          (scheduleNumExperts_pos dp T) subgrad g (by norm_num) hq₀ t i k
      have hq_nn : ∀ k : Fin 1, 0 ≤ (rollout t).queue i k +
          Optimization.vqbStepBeta dp.α₀ dp.β₀ dp.c i t * max (g t (Optimization.vqbOcoAggregate
            (scheduleNumExperts dp T) (scheduleNumExperts_pos dp T) (scheduleGamma dp T)
            (rollout t)) k) 0 := fun k ↦ add_nonneg (hq_t k)
        (mul_nonneg hβ_nn (le_max_right _ _))
      have hu_mem : -((-1 : ℝ) ^ t) ∈ X := by
        rcases neg_one_pow_eq_or ℝ t with h1 | h1 <;> rw [h1] <;> constructor <;> norm_num
      have hmin : IsMinOn (Optimization.vqbStepObj (subgrad t (Optimization.vqbOcoAggregate
          (scheduleNumExperts dp T) (scheduleNumExperts_pos dp T) (scheduleGamma dp T) (rollout t)))
          (g t) (Optimization.vqbStepAlpha dp.α₀ dp.c i t)
          (Optimization.vqbStepBeta dp.α₀ dp.β₀ dp.c i t) (fun k ↦ (rollout t).queue i k +
            Optimization.vqbStepBeta dp.α₀ dp.β₀ dp.c i t * max (g t (Optimization.vqbOcoAggregate
              (scheduleNumExperts dp T) (scheduleNumExperts_pos dp T) (scheduleGamma dp T)
              (rollout t)) k) 0) ((rollout t).expert i)) X (-((-1 : ℝ) ^ t)) := by
        intro y hy
        set α := Optimization.vqbStepAlpha dp.α₀ dp.c i t
        set u := (-1 : ℝ) ^ t
        have hα_ge : 2 ≤ α * (1 + θ) := by
          have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
          have hrpow_le : ((t : ℝ) + 1) ^ c ≤ θ :=
            Real.rpow_le_rpow ht1_pos.le (by exact_mod_cast ht : (t : ℝ) + 1 ≤ T) hc0.le
          have hpow2 : (1 : ℝ) ≤ (2 : ℝ) ^ (i : ℕ) := by exact_mod_cast Nat.one_le_two_pow
          have hdiv : 1 ≤ (1 + θ) / ((t : ℝ) + 1) ^ c :=
            (one_le_div (Real.rpow_pos_of_pos ht1_pos c)).mpr (by linarith only [hrpow_le])
          rw [show α * (1 + θ) = 2 * (2 : ℝ) ^ (i : ℕ) * ((1 + θ) / ((t : ℝ) + 1) ^ c) by
            simp only [α, Optimization.vqbStepAlpha_def, dp]; ring]
          nlinarith only [hpow2, hdiv]
        have hgy : ∀ z ∈ X, max (g t z 0) 0 = 0 :=
          fun z hz ↦ max_eq_right (by simp only [g]; linarith only [hz.2])
        set obj := Optimization.vqbStepObj (subgrad t (Optimization.vqbOcoAggregate
            (scheduleNumExperts dp T) (scheduleNumExperts_pos dp T) (scheduleGamma dp T)
            (rollout t))) (g t) α (Optimization.vqbStepBeta dp.α₀ dp.β₀ dp.c i t)
          (fun k ↦ (rollout t).queue i k + Optimization.vqbStepBeta dp.α₀ dp.β₀ dp.c i t *
            max (g t (Optimization.vqbOcoAggregate (scheduleNumExperts dp T)
              (scheduleNumExperts_pos dp T) (scheduleGamma dp T) (rollout t)) k) 0)
          ((rollout t).expert i)
        have hsub : obj y - obj (-u) = (y + u) * (y + (2 * α * (1 + θ) - 3) * u) := by
          simp only [obj, Optimization.vqbStepObj_apply, hagg, iht i, Fin.sum_univ_one,
            hgy y hy, hgy (-u) hu_mem, mul_zero, add_zero, RCLike.inner_apply, conj_trivial,
            Real.norm_eq_abs, sq_abs, subgrad]
          dsimp only [u]; ring
        have hnonneg : 0 ≤ (y + u) * (y + (2 * α * (1 + θ) - 3) * u) := by
          rcases neg_one_pow_eq_or ℝ t with h1 | h1
          · rw [show u = 1 from h1]
            exact mul_nonneg (by linarith only [hy.1]) (by linarith only [hy.1, hα_ge])
          · rw [show u = -1 from h1]
            exact mul_nonneg_of_nonpos_of_nonpos
              (by linarith only [hy.2]) (by linarith only [hy.2, hα_ge])
        change obj (-u) ≤ obj y
        linarith only [hsub, hnonneg]
      have hstep := Optimization.vqbStep_eq_of_isMinOn hX_conv hα_nn hβ_nn hq_nn (hg_conv t)
        hu_mem hmin
      dsimp only [rollout] at hstep ⊢; rw [hstep, pow_succ, mul_neg_one]
  exact ⟨hexp, fun t ht ↦ by
    rw [coordinatedDispatchDecision_apply]; exact hagg_const t (hexp t ht.le)⟩

private theorem tendsto_rpow_atTop_local {y : ℝ} (hy : 0 < y) :
    Tendsto (fun x : ℝ ↦ x ^ y) atTop atTop := by
  rw [(atTop_basis' (0 : ℝ)).tendsto_right_iff]
  intro b hb
  filter_upwards [eventually_ge_atTop (0 : ℝ), eventually_ge_atTop (b ^ y⁻¹)] with x hx₀ hx
  exact (Real.rpow_inv_le_iff_of_pos hb hx₀ hy).mp hx

/-! ### Standing Non-Vacuity and Schedule Refutation -/

/-- Standing non-vacuity witness for literal Algorithm 1: permitting `T`-dependent
`J(T) = 2 * (1 + T ^ c)` and `γ₀(T) = 1 / (2 * J(T)) < 1 / √(2 * J(T))` while keeping
Algorithm 1's unrescaled primal stepsizes `α₀ = 2` satisfies every standing TED, convexity,
subdifferential, Lipschitz, kernel-MSE, and secant-error hypothesis jointly for all `T ≥ 1`. -/
theorem theorem1_literal_standing_nonvacuity {c κ : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hκ : κ ∈ Set.Icc (0 : ℝ) c) :
    ∀ T : ℕ, 1 ≤ T →
      let θ : ℝ := (T : ℝ) ^ c
      let J : ℝ := 2 * (1 + θ)
      let γ₀ : ℝ := 1 / (2 * J)
      let F : ℝ := 2 * (1 + θ)
      let S : ℝ := (T : ℝ) ^ c
      let M : ℕ := Nat.ceil ((T : ℝ) ^ c) + 2
      let dp : DispatchParams :=
        { α₀ := 2, β₀ := 1, γ₀ := γ₀, M₀ := 1, θ₀ := 1, S₀ := 1, c := c, κ := κ }
      let X : Set ℝ := Set.Icc (-1 : ℝ) 1
      let fCurve : ℝ → ℝ := fun t ↦ t ^ 2
      let errCurve : ℕ → ℝ := fun M' ↦ if hM' : 2 ≤ M' then fCurve (1 / 2) -
        (IntervalSubdivision.uniform (by norm_num : (0 : ℝ) ≤ 2) (M' - 1)
          (Nat.sub_pos_of_lt hM')).piecewiseLinear fCurve (1 / 2) else 0
      let fReform : ℕ → ℝ → ℝ := fun _ x ↦ x ^ 2
      let fOED : ℕ → ℝ → ℝ := fun _ x ↦ x ^ 2 + errCurve M
      let fTED : ℕ → ℝ → ℝ := fun _ x ↦ x ^ 2 + θ * x ^ 2
      let subgrad : ℕ → ℝ → ℝ := fun _ x ↦ 2 * (1 + θ) * x
      let g : ℕ → ℝ → Fin 1 → ℝ := fun _ x _ ↦ x - 1
      let h : ℝ → ℝ := id
      let hRef : ℕ → ℝ := fun _ ↦ 0
      let hTilde : ℕ → ℝ := fun _ ↦ 0
      let zDag : ℕ → ℝ := fun _ ↦ 0
      let zStar : ℕ → ℝ := fun _ ↦ 0
      let xInit : Fin (scheduleNumExperts dp T) → ℝ := fun _ ↦ 1
      let xAgg := coordinatedDispatchDecision X dp T subgrad g xInit
      0 < dp.α₀ ∧ 0 < dp.β₀ ∧ 0 < dp.γ₀ ∧ dp.γ₀ < 1 / Real.sqrt (2 * J) ∧
      0 < dp.M₀ ∧ 0 < dp.θ₀ ∧ 0 < dp.S₀ ∧ dp.κ ∈ Set.Icc 0 dp.c ∧
      0 < θ ∧ 0 < J ∧ 0 < F ∧ 0 < S ∧ 2 ≤ M ∧
      schedulePenalty dp T = θ ∧ scheduleScenarios dp T = S ∧ scheduleSamples dp T ≤ (M : ℝ) ∧
      IsCompact X ∧ X.Nonempty ∧ Convex ℝ X ∧ (∀ u ∈ X, ∀ v ∈ X, ‖u - v‖ ≤ 2) ∧
      (∀ t < T, ∀ u : ℝ, fTED t u = fReform t u + θ * (h u - hRef t) ^ 2) ∧
      (∀ t < T, ConvexOn ℝ X (fTED t)) ∧
      (∀ t < T, ∀ x ∈ X, subgrad t x ∈ Optimization.hilbertSubdiff (fTED t) x) ∧
      (∀ t < T, ∀ x ∈ X, ‖subgrad t x‖ ≤ J) ∧
      (∀ t < T, ∀ u ∈ X, ∀ v ∈ X, |fTED t u - fTED t v| ≤ F) ∧
      (∀ t < T, ∀ u ∈ X, ∀ v ∈ X, |fTED t u - fTED t v| ≤ F * |u - v|) ∧
      (∀ t < T, ∀ u ∈ X, ∀ v ∈ X, |fReform t u - fReform t v| ≤ 2 * |u - v|) ∧
      (∀ t < T, ∀ k : Fin 1, ConvexOn ℝ X (fun x ↦ g t x k)) ∧
      (∀ t < T, ∀ k : Fin 1, ContinuousOn (fun x ↦ g t x k) X) ∧
      (∀ t < T, ∀ x ∈ X, |g t x 0| ≤ F) ∧
      (∀ t < T, ∀ x ∈ X,
        (1 : ℝ) ∈ Optimization.hilbertSubdiff (fun z ↦ g t z 0) x ∧ ‖(1 : ℝ)‖ ≤ J) ∧
      (∀ i, xInit i ∈ X) ∧ (∀ t < T, zDag t ∈ X) ∧ (∀ t < T, ∀ k : Fin 1, g t (zDag t) k ≤ 0) ∧
      (∀ t < T, zStar t ∈ X) ∧ (∀ t < T, ∀ k : Fin 1, g t (zStar t) k ≤ 0) ∧
      (∀ t < T, |h (zDag t) - hRef t| ≤ 1 / (2 * θ)) ∧
      (∀ t < T, |hRef t - hTilde t| ≤
        Real.sqrt (ProbabilityTheory.kernelRegressionMSE 1 1 1 1 1 S 1
          (ProbabilityTheory.optimalKernelBandwidth 1 1 1 1 1 S 1))) ∧
      (∀ t < T, |hTilde t - h (zStar t)| ≤ 1 / ((M : ℝ) - 1) ^ 2) ∧
      (∀ t < T, |fOED t (zStar t) - fReform t (zStar t)| ≤
        1 * 2 * (2 - 0 : ℝ) ^ 2 / ((M : ℝ) - 1) ^ 2) ∧
      (∀ t < T, |fOED t (xAgg t) - fReform t (xAgg t)| ≤
        1 * 2 * (2 - 0 : ℝ) ^ 2 / ((M : ℝ) - 1) ^ 2) := by
  intro T hT θ J γ₀ F S M dp X fCurve errCurve fReform fOED fTED subgrad g h hRef hTilde zDag
    zStar xInit xAgg
  have hθ_ge1 : 1 ≤ θ := Real.one_le_rpow (by exact_mod_cast hT : (1 : ℝ) ≤ T) hc.1.le
  have hθ_pos : 0 < θ := by linarith only [hθ_ge1]
  have hJ_pos : 0 < J := by dsimp only [J]; linarith only [hθ_pos]
  have hγ₀_lt : γ₀ < 1 / Real.sqrt (2 * J) := by
    have h1_lt : 1 < Real.sqrt (2 * J) :=
      Real.lt_sqrt_of_sq_lt (by dsimp only [J]; linarith only [hθ_ge1] : (1 : ℝ) ^ 2 < 2 * J)
    have hsqrt_lt : Real.sqrt (2 * J) < 2 * J := by
      have hlt : Real.sqrt (2 * J) < (Real.sqrt (2 * J)) ^ 2 :=
        lt_self_pow₀ h1_lt (by norm_num : 1 < 2)
      rwa [Real.sq_sqrt (by positivity)] at hlt
    exact one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr (by positivity)) hsqrt_lt
  have hM_ge2 : 2 ≤ M := Nat.le_add_left 2 _
  have hM_sched : scheduleSamples dp T ≤ (M : ℝ) := by
    rw [scheduleSamples_apply]
    dsimp only [dp]
    rw [one_mul]
    have hM_cast : (M : ℝ) = (Nat.ceil ((T : ℝ) ^ c) : ℝ) + 2 := by
      simp only [M, Nat.cast_add, Nat.cast_ofNat]
    linarith only [Nat.le_ceil ((T : ℝ) ^ c), hM_cast]
  have hX_conv : Convex ℝ X := convex_Icc (-1) 1
  have herr_m : |errCurve M| ≤ 1 * 2 * (2 - 0 : ℝ) ^ 2 / ((M : ℝ) - 1) ^ 2 := by
    dsimp only [errCurve]; simp only [hM_ge2, ↓reduceDIte]; exact errCurve_abs_le hM_ge2
  refine ⟨by norm_num, by norm_num, one_div_pos.mpr (by linarith only [hJ_pos]), hγ₀_lt,
    by norm_num, by norm_num, by norm_num, hκ, hθ_pos, hJ_pos, hJ_pos, hθ_pos, hM_ge2,
    by simp only [schedulePenalty_apply, dp, θ, one_mul],
    by simp only [scheduleScenarios_apply, dp, S, one_mul], hM_sched, isCompact_Icc,
    ⟨0, by norm_num, by norm_num⟩, hX_conv,
    fun u hu v hv ↦ by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith only [hu.1, hv.2], by linarith only [hu.2, hv.1]⟩,
    fun _ _ u ↦ by simp only [fTED, fReform, h, id_eq, hRef, sub_zero],
    fun _ _ ↦ ⟨hX_conv, fun x _ y _ a b ha hb hab ↦ by
      simp only [fTED, smul_eq_mul]
      have hsq : (a * x + b * y) ^ 2 ≤ a * x ^ 2 + b * y ^ 2 := by
        have hm : 0 ≤ a * b * (x - y) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))
        have hid : (a + b) * (a * x ^ 2 + b * y ^ 2) - (a * x + b * y) ^ 2 =
            a * b * (x - y) ^ 2 := by
          ring
        rw [hab, one_mul] at hid; linarith only [hm, hid]
      nlinarith only [hsq, hθ_pos]⟩,
    fun _ _ x _ ↦ Optimization.mem_hilbertSubdiff_iff.mpr fun y ↦ by
      simp only [fTED, subgrad, RCLike.inner_apply, conj_trivial]
      nlinarith only [sq_nonneg (y - x), hθ_pos],
    fun _ _ x hx ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by linarith only [hθ_pos])]
      exact (mul_le_mul_of_nonneg_left (abs_le.mpr hx) (by linarith only [hθ_pos])).trans_eq
        (by dsimp only [J]; ring),
    fun _ _ u hu v hv ↦ by
      dsimp only [fTED, F]
      rw [show u ^ 2 + θ * u ^ 2 - (v ^ 2 + θ * v ^ 2) = (1 + θ) * (u ^ 2 - v ^ 2) by ring,
        abs_mul, abs_of_pos (by linarith only [hθ_pos])]
      have hu2 : u ^ 2 ≤ 1 := by nlinarith only [hu.1, hu.2]
      have hv2 : v ^ 2 ≤ 1 := by nlinarith only [hv.1, hv.2]
      have huv2 : |u ^ 2 - v ^ 2| ≤ 1 :=
        abs_le.mpr ⟨by linarith only [hv2, sq_nonneg u], by linarith only [hu2, sq_nonneg v]⟩
      nlinarith only [huv2, hθ_pos],
    fun _ _ u hu v hv ↦ by
      dsimp only [fTED]
      rw [show u ^ 2 + θ * u ^ 2 - (v ^ 2 + θ * v ^ 2) = (1 + θ) * (u + v) * (u - v) by ring,
        abs_mul, abs_mul, abs_of_pos (by linarith only [hθ_pos])]
      have huv : |u + v| ≤ 2 :=
        abs_le.mpr ⟨by linarith only [hu.1, hv.1], by linarith only [hu.2, hv.2]⟩
      exact mul_le_mul_of_nonneg_right (by dsimp only [F]; nlinarith only [huv, hθ_pos])
        (abs_nonneg _),
    fun _ _ u hu v hv ↦ by
      dsimp only [fReform]
      rw [show u ^ 2 - v ^ 2 = (u + v) * (u - v) by ring, abs_mul]
      exact mul_le_mul_of_nonneg_right
        (abs_le.mpr ⟨by linarith only [hu.1, hv.1], by linarith only [hu.2, hv.2]⟩)
        (abs_nonneg _),
    fun _ _ _ ↦ (convexOn_id hX_conv).sub (concaveOn_const 1 hX_conv),
    fun _ _ _ ↦ continuousOn_id.sub continuousOn_const,
    fun _ _ x hx ↦ by
      dsimp only [g, F]
      rw [abs_le]
      exact ⟨by linarith only [hx.1, hθ_pos], by linarith only [hx.2, hθ_pos]⟩,
    fun _ _ x _ ↦ ⟨Optimization.mem_hilbertSubdiff_iff.mpr fun y ↦ by
      simp only [g, RCLike.inner_apply, conj_trivial]; linarith,
      by rw [norm_one]; dsimp only [J]; linarith only [hθ_pos]⟩,
    fun _ ↦ ⟨by norm_num, by norm_num⟩, fun _ _ ↦ ⟨by norm_num, by norm_num⟩,
    fun _ _ _ ↦ by dsimp only [g, zDag]; norm_num,
    fun _ _ ↦ ⟨by norm_num, by norm_num⟩, fun _ _ _ ↦ by dsimp only [g, zStar]; norm_num,
    fun _ _ ↦ by simp only [h, id_eq, zDag, hRef, sub_zero, abs_zero]; positivity,
    fun _ _ ↦ by simp only [hRef, hTilde, sub_self, abs_zero]; exact Real.sqrt_nonneg _,
    fun _ _ ↦ by simp only [hTilde, h, id_eq, zStar, sub_self, abs_zero]; positivity,
    fun _ _ ↦ by dsimp only [fOED, fReform]; rwa [add_sub_cancel_left],
    fun _ _ ↦ by dsimp only [fOED, fReform]; rwa [add_sub_cancel_left]⟩

/-- Dynamic refutation of literal Algorithm 1: under the exact standing setup of
`theorem1_literal_standing_nonvacuity`, every expert iterate equals `(-1 : ℝ) ^ t`, so
`xAgg t = (-1 : ℝ) ^ t`, yielding `dynamicRegret = T` and `ocoRegret = T * (1 + T ^ c)`—both
exceeding `C * (T^c (1 + P_x)^(1-κ) + T^(1-c) (1 + P_x)^κ + T^(1 - c/2) + T^(1-c) + T^(1-2c))`
for every `C : ℝ` and all sufficiently large `T`. -/
theorem theorem1_literal_schedule_refutation {c κ : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hκ : κ ∈ Set.Icc (0 : ℝ) c) :
    let X : Set ℝ := Set.Icc (-1 : ℝ) 1
    let fCurve : ℝ → ℝ := fun t ↦ t ^ 2
    let errCurve : ℕ → ℝ := fun M' ↦ if hM' : 2 ≤ M' then fCurve (1 / 2) -
      (IntervalSubdivision.uniform (by norm_num : (0 : ℝ) ≤ 2) (M' - 1)
        (Nat.sub_pos_of_lt hM')).piecewiseLinear fCurve (1 / 2) else 0
    let M : ℕ → ℕ := fun T ↦ Nat.ceil ((T : ℝ) ^ c) + 2
    let fOED : ℕ → ℕ → ℝ → ℝ := fun T _ x ↦ x ^ 2 + errCurve (M T)
    let fTED : ℕ → ℕ → ℝ → ℝ := fun T _ x ↦ x ^ 2 + (T : ℝ) ^ c * x ^ 2
    let subgrad : ℕ → ℕ → ℝ → ℝ := fun T _ x ↦ 2 * (1 + (T : ℝ) ^ c) * x
    let g : ℕ → ℝ → Fin 1 → ℝ := fun _ x _ ↦ x - 1
    let dp : ℕ → DispatchParams := fun T ↦
      { α₀ := 2, β₀ := 1, γ₀ := 1 / (2 * (2 * (1 + (T : ℝ) ^ c))),
        M₀ := 1, θ₀ := 1, S₀ := 1, c := c, κ := κ }
    let xInit : (T : ℕ) → Fin (scheduleNumExperts (dp T) T) → ℝ := fun _ _ ↦ 1
    let zDag : ℕ → ℝ := fun _ ↦ 0
    let zStar : ℕ → ℝ := fun _ ↦ 0
    (∀ {T : ℕ}, 1 ≤ T →
      (dp T).κ ∈ Set.Icc 0 (dp T).c ∧
      (∀ t ≤ T, ∀ i, (coordinatedDispatchRollout X (dp T) T (subgrad T) g (xInit T) t).expert i =
        (-1 : ℝ) ^ t) ∧
      (∀ t < T, coordinatedDispatchDecision X (dp T) T (subgrad T) g (xInit T) t = (-1 : ℝ) ^ t) ∧
      dynamicRegret (fOED T) (coordinatedDispatchDecision X (dp T) T (subgrad T) g (xInit T))
        zStar T = (T : ℝ) ∧
      ocoRegret (fTED T) (coordinatedDispatchDecision X (dp T) T (subgrad T) g (xInit T))
        zDag T = (T : ℝ) * (1 + (T : ℝ) ^ c)) ∧
    (∀ C : ℝ, ∃ T₀ : ℕ, ∀ T ≥ T₀,
      C * ((T : ℝ) ^ c * (1 + Optimization.pathLength zDag T) ^ (1 - κ) +
        (T : ℝ) ^ (1 - c) * (1 + Optimization.pathLength zDag T) ^ κ +
        (T : ℝ) ^ (1 - c / 2) + (T : ℝ) ^ (1 - c) + (T : ℝ) ^ (1 - 2 * c)) <
        dynamicRegret (fOED T)
          (coordinatedDispatchDecision X (dp T) T (subgrad T) g (xInit T)) zStar T ∧
      C * ((T : ℝ) ^ c * (1 + Optimization.pathLength zDag T) ^ (1 - κ) +
        (T : ℝ) ^ (1 - c) * (1 + Optimization.pathLength zDag T) ^ κ +
        (T : ℝ) ^ (1 - c / 2) + (T : ℝ) ^ (1 - c) + (T : ℝ) ^ (1 - 2 * c)) <
        ocoRegret (fTED T)
          (coordinatedDispatchDecision X (dp T) T (subgrad T) g (xInit T)) zDag T) := by
  intro X fCurve errCurve M fOED fTED subgrad g dp xInit zDag zStar
  have hmain : ∀ {T : ℕ}, 1 ≤ T →
      (dp T).κ ∈ Set.Icc 0 (dp T).c ∧
      (∀ t ≤ T, ∀ i, (coordinatedDispatchRollout X (dp T) T (subgrad T) g (xInit T) t).expert i =
        (-1 : ℝ) ^ t) ∧
      (∀ t < T, coordinatedDispatchDecision X (dp T) T (subgrad T) g (xInit T) t = (-1 : ℝ) ^ t) ∧
      dynamicRegret (fOED T) (coordinatedDispatchDecision X (dp T) T (subgrad T) g (xInit T))
        zStar T = (T : ℝ) ∧
      ocoRegret (fTED T) (coordinatedDispatchDecision X (dp T) T (subgrad T) g (xInit T))
        zDag T = (T : ℝ) * (1 + (T : ℝ) ^ c) := by
    intro T _
    obtain ⟨hexp, hagg⟩ := lit_rollout_expert_eq (κ := κ) hc.1 T
    refine ⟨hκ, hexp, hagg, ?_, ?_⟩
    · rw [dynamicRegret_apply]
      calc
        ∑ t ∈ Finset.range T, (fOED T t (coordinatedDispatchDecision X (dp T) T (subgrad T) g
            (xInit T) t) - fOED T t (zStar t))
          = ∑ _t ∈ Finset.range T, (1 : ℝ) := Finset.sum_congr rfl fun t ht ↦ by
              have hsq : ((-1 : ℝ) ^ t) ^ 2 = 1 := by
                rw [← pow_mul, mul_comm, pow_mul]; norm_num
              dsimp only [fOED, zStar]; rw [hagg t (Finset.mem_range.mp ht), hsq]; ring
        _ = (T : ℝ) := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    · rw [ocoRegret_apply]
      calc
        ∑ t ∈ Finset.range T, (fTED T t (coordinatedDispatchDecision X (dp T) T (subgrad T) g
            (xInit T) t) - fTED T t (zDag t))
          = ∑ _t ∈ Finset.range T, (1 + (T : ℝ) ^ c) := Finset.sum_congr rfl fun t ht ↦ by
              have hsq : ((-1 : ℝ) ^ t) ^ 2 = 1 := by
                rw [← pow_mul, mul_comm, pow_mul]; norm_num
              dsimp only [fTED, zDag]; rw [hagg t (Finset.mem_range.mp ht), hsq]; ring
        _ = (T : ℝ) * (1 + (T : ℝ) ^ c) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  refine ⟨hmain, fun C ↦ ?_⟩
  have hP0 : ∀ T : ℕ, Optimization.pathLength zDag T = 0 := fun T ↦ by
    rw [Optimization.pathLength_def]; simp only [zDag, sub_self, norm_zero, Finset.sum_const_zero]
  let p : ℝ := max c (max (1 - c) (max (1 - c / 2) (1 - 2 * c)))
  have hp_lt : p < 1 := max_lt hc.2 (max_lt (by linarith only [hc.1])
    (max_lt (by linarith only [hc.1]) (by linarith only [hc.1])))
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (tendsto_atTop.mp
    ((tendsto_rpow_atTop_local (sub_pos.mpr hp_lt)).comp tendsto_natCast_atTop_atTop)
    (max 1 (5 * |C| + 1)))
  refine ⟨max 1 T₁, fun T hT ↦ ?_⟩
  have hT_ge1 : 1 ≤ T := le_trans (le_max_left _ _) hT
  have hT_real1 : (1 : ℝ) ≤ T := by exact_mod_cast hT_ge1
  have hT_pos : (0 : ℝ) < T := by linarith only [hT_real1]
  have hT_big : 5 * |C| + 1 ≤ (T : ℝ) ^ (1 - p) :=
    (le_max_right 1 _).trans (hT₁ T (le_trans (le_max_right _ _) hT))
  have hpow : ∀ {a : ℝ}, a ≤ p → (T : ℝ) ^ a ≤ (T : ℝ) ^ p :=
    fun ha ↦ Real.rpow_le_rpow_of_exponent_le hT_real1 ha
  have hsum_le : (T : ℝ) ^ c * (1 + Optimization.pathLength zDag T) ^ (1 - κ) +
        (T : ℝ) ^ (1 - c) * (1 + Optimization.pathLength zDag T) ^ κ +
        (T : ℝ) ^ (1 - c / 2) + (T : ℝ) ^ (1 - c) + (T : ℝ) ^ (1 - 2 * c) ≤ 5 * (T : ℝ) ^ p := by
    rw [hP0 T, add_zero, Real.one_rpow, Real.one_rpow, mul_one, mul_one]
    linarith only [hpow (le_max_left _ _), hpow ((le_max_left _ _).trans (le_max_right _ _)),
      hpow (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)),
      hpow (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))]
  have hsum_nn : 0 ≤ (T : ℝ) ^ c * (1 + Optimization.pathLength zDag T) ^ (1 - κ) +
      (T : ℝ) ^ (1 - c) * (1 + Optimization.pathLength zDag T) ^ κ +
      (T : ℝ) ^ (1 - c / 2) + (T : ℝ) ^ (1 - c) + (T : ℝ) ^ (1 - 2 * c) := by
    rw [hP0 T, add_zero]; positivity
  have hp_pos : 0 < (T : ℝ) ^ p := Real.rpow_pos_of_pos hT_pos p
  have h5C_lt : 5 * |C| * (T : ℝ) ^ p < (T : ℝ) := by
    have hsplit : (T : ℝ) ^ (1 - p) * (T : ℝ) ^ p = (T : ℝ) := by
      rw [← Real.rpow_add hT_pos, sub_add_cancel, Real.rpow_one]
    linarith only [hsplit, mul_lt_mul_of_pos_right (by linarith only [hT_big] :
      5 * |C| < (T : ℝ) ^ (1 - p)) hp_pos]
  have hC_lt_T : C * ((T : ℝ) ^ c * (1 + Optimization.pathLength zDag T) ^ (1 - κ) +
      (T : ℝ) ^ (1 - c) * (1 + Optimization.pathLength zDag T) ^ κ +
      (T : ℝ) ^ (1 - c / 2) + (T : ℝ) ^ (1 - c) + (T : ℝ) ^ (1 - 2 * c)) < (T : ℝ) :=
    ((mul_le_mul_of_nonneg_right (le_abs_self C) hsum_nn).trans
      ((mul_le_mul_of_nonneg_left hsum_le (abs_nonneg C)).trans_eq (by ring))).trans_lt h5C_lt
  obtain ⟨_, _, _, hdreg, horeg⟩ := hmain hT_ge1
  have hTc_pos : 0 < (T : ℝ) ^ c := Real.rpow_pos_of_pos hT_pos c
  exact ⟨hdreg ▸ hC_lt_T,
    horeg ▸ hC_lt_T.trans (lt_mul_of_one_lt_right hT_pos (by linarith only [hTc_pos]))⟩

end Papers.arxiv_2507_02636

end
