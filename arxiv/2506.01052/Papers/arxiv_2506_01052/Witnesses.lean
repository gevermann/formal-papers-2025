module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei-Cheng Lee, Francesco Orabona, "A Robust
   $\widetilde{\mathcal{O}}(1/\sqrt{T})$ Rate for Unprojected TD Learning with Linear Function
   Approximation", arXiv:2506.01052 (v3), https://arxiv.org/abs/2506.01052v3. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_01052.MainResults

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Non-Vacuity Witnesses and Pointwise Counterexample for `arXiv:2506.01052v3`

Constructs non-vacuity and discrepancy witnesses for Lee and Orabona (`arXiv:2506.01052v3`,
`arxiv.tex`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

* `exists_valid_projectionFreeTD_instance`: a symmetric 2-state ergodic discounted MDP witness
  ($\gamma = 1/2$, uniform transition probabilities $1/2$, constant reward $1$, orthonormal
  features in $\mathbb{R}^2$, $\theta^* = (2, 2) \neq 0$, $C = 2$, $\alpha = 1/2$, $c = 45$,
  $T = 1024$) jointly satisfying all standing and horizon hypotheses of
  `integral_tdIterate_sq_le` and `integral_tdPotential_tdAvgIterate_le`.
* `cor_rate_pointwise_counterexample`: witnesses the omitted expectation in `\label{cor:rate}`
  (`arxiv.tex:479`, contrasted with the abstract `arxiv.tex:221` and proofs `arxiv.tex:869,915`
  for $\mathbb{E}[f(\bar{\theta}_T) - f(\theta^*)]$ formalized in
  `integral_tdPotential_tdAvgIterate_le` and `integral_tdPotential_tdAvgIterate_le_rhoSq`).
  On the same valid witness MDP starting at $s_0 = 0$, the all-zero trajectory
  $\omega_0 \equiv 0$ yields $f(\bar{\theta}_T(\omega_0)) - f(\theta^*) \ge 1$ for every
  $T \ge 1$ (so convergence to $0$ fails pointwise), and for every $T \ge 1$ the event
  $\{\omega \mid f(\bar{\theta}_T(\omega)) - f(\theta^*) \ge 1\}$ has strictly positive
  trajectory measure at least $(1/2)^T > 0$.
* `exists_valid_comparison_instance`: instantiates the two-state small-curvature comparison
  family of §4.1 (`\label{sec:comparison}`, `arxiv.tex:554-574`) with $\alpha = 3/4$,
  $\varepsilon = 1/10$, and $\lambda_{\min}(\Phi^\top D \Phi) = 1/100$.
-/

public section

namespace Papers.arxiv_2506_01052

open scoped BigOperators Matrix InnerProductSpace Topology
open Finset ProbabilityTheory

section Witnesses

private lemma fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [left; right] <;> rfl

private lemma euclideanSingle_apply {d : ℕ} (i j : Fin d) (a : ℝ) :
    (EuclideanSpace.single (𝕜 := ℝ) i a).ofLp j = if i = j then a else 0 := by
  simp [EuclideanSpace.single, eq_comm]

private noncomputable def symMDP : DiscountedMDP (Fin 2) (Fin 1) where
  trans _ _ _ := 1 / 2
  reward _ _ _ := 1
  gamma := 1 / 2

private def symPolicy : StationaryPolicy (Fin 2) (Fin 1) := fun _ _ ↦ 1

private noncomputable def symStatDist : Fin 2 → ℝ := fun _ ↦ 1 / 2

private noncomputable def symFeatures : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  fun s ↦ EuclideanSpace.single (𝕜 := ℝ) s 1

private noncomputable def symThetaStar : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun _ : Fin 2 ↦ (2 : ℝ))

private lemma symMDP_valid : IsValidMDP symMDP := by
  rw [isValidMDP_def]
  exact ⟨by norm_num [symMDP], by norm_num [symMDP],
    fun _ _ _ ↦ by norm_num [symMDP], fun _ _ ↦ by simp [symMDP]⟩

private lemma symPolicy_valid : IsValidPolicy symPolicy := by
  rw [isValidPolicy_def]
  exact ⟨fun _ _ ↦ zero_le_one, fun _ ↦ by simp [symPolicy]⟩

private lemma symP_apply (s s' : Fin 2) :
    inducedMatrix symMDP symPolicy s s' = 1 / 2 := by
  simp [inducedMatrix_apply, symMDP, symPolicy]

private lemma symP_pow_succ (m : ℕ) (s s' : Fin 2) :
    (inducedMatrix symMDP symPolicy ^ (m + 1)) s s' = 1 / 2 := by
  induction m generalizing s s' with
  | zero => rw [zero_add, pow_one, symP_apply]
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, ih, ih, symP_apply, symP_apply]
    norm_num

private lemma sym_ergodic : IsErgodicChain (inducedMatrix symMDP symPolicy) := by
  let P := inducedMatrix symMDP symPolicy
  have hP := isStochasticMatrix_inducedMatrix symMDP_valid symPolicy_valid
  have hpow_pos : ∀ k : ℕ, 1 ≤ k → ∀ i j : Fin 2, 0 < (P ^ k) i j := by
    intro k hk i j
    cases k with
    | zero => omega
    | succ m =>
      dsimp [P]
      rw [symP_pow_succ]
      norm_num
  have hprim : P.IsPrimitive := by
    refine ⟨hP.1, 1, by omega, ?_⟩
    simpa [pow_one] using hpow_pos 1 le_rfl
  exact (isErgodicChain_iff P).mpr
    ⟨hprim.isIrreducible, fun x ↦ ⟨1, fun k hk ↦ hpow_pos k hk x x⟩⟩

private lemma symStatDist_prob : IsProbDist symStatDist :=
  ⟨fun _ ↦ by dsimp [symStatDist]; norm_num, by simp [symStatDist]⟩

private lemma symStatDist_stat :
    IsStationaryMeasure (inducedMatrix symMDP symPolicy) symStatDist := by
  rw [isStationaryMeasure_iff]
  ext s
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, symP_apply, symStatDist]
  norm_num

private lemma sym_rewardBounded : IsRewardBounded symMDP symPolicy 1 := by
  rw [isRewardBounded_def]
  exact ⟨zero_le_one, fun _ _ ↦ by simp [inducedReward_apply, symMDP, symPolicy]⟩

private lemma symFeatures_indep : HasIndependentFeatures symFeatures 1 := by
  rw [hasIndependentFeatures_def]
  refine ⟨zero_lt_one, fun v₁ v₂ hv ↦ ?_, fun s ↦ ?_⟩
  · ext s
    have hs := congrFun hv s
    rcases fin2_cases s with rfl | rfl <;>
      simpa [Matrix.mulVec, dotProduct, featureMatrix_apply, symFeatures, Fin.sum_univ_two,
        euclideanSingle_apply] using hs
  · simp [symFeatures, PiLp.norm_single]

private lemma sym_linearValue_thetaStar (s : Fin 2) :
    linearValue symFeatures symThetaStar s = 2 := by
  rw [linearValue_apply, symFeatures, EuclideanSpace.inner_single_right, conj_trivial, one_mul]
  rfl

private lemma symThetaStar_fixedPoint :
    IsProjectedBellmanFixedPoint symMDP symPolicy symStatDist symFeatures symThetaStar := by
  rw [isProjectedBellmanFixedPoint_def]
  intro θ
  have hbell : ∀ s : Fin 2,
      bellmanOp symMDP symPolicy (linearValue symFeatures symThetaStar) s -
        linearValue symFeatures symThetaStar s = 0 := fun s ↦ by
    rw [bellmanOp_apply, Fin.sum_univ_two, symP_apply, symP_apply,
      sym_linearValue_thetaStar 0, sym_linearValue_thetaStar 1, sym_linearValue_thetaStar s]
    simp [inducedReward_apply, symMDP, symPolicy]
    norm_num
  simp only [dInner_apply, hbell, mul_zero, sum_const_zero]

private lemma symThetaStar_ne_zero : symThetaStar ≠ 0 := fun h0 ↦ by
  have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h0
  simp [symThetaStar] at h

private lemma sym_mixing (s₀' : Fin 2) (m' : ℕ) :
    (1 / 2 : ℝ) * ∑ s : Fin 2,
      |((inducedMatrix symMDP symPolicy ^ m') s₀' s) - symStatDist s| ≤
      (2 : ℝ) * (1 / 2) ^ m' := by
  cases m' with
  | zero =>
    rw [pow_zero, pow_zero, mul_one, Fin.sum_univ_two]
    rcases fin2_cases s₀' with rfl | rfl <;>
      simp [symStatDist] <;> norm_num
  | succ m =>
    rw [Fin.sum_univ_two, symP_pow_succ, symP_pow_succ]
    simp only [symStatDist, sub_self, abs_zero, add_zero, mul_zero]
    positivity

private lemma sym_c_gt : 15 + 18 * Real.sqrt 2 < (45 : ℝ) := by
  have hrt : 18 * Real.sqrt 2 < (30 : ℝ) := by
    have hsq : (18 * Real.sqrt 2) ^ 2 < (30 : ℝ) ^ 2 := by
      calc (18 * Real.sqrt 2) ^ 2 = 324 * Real.sqrt 2 ^ 2 := by ring
        _ = 324 * 2 := by rw [Real.sq_sqrt (by norm_num)]
        _ < 30 ^ 2 := by norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
  linarith

private lemma sym_isValidHorizon : IsValidHorizon 1024 (1 / 2) := by
  rw [isValidHorizon_def]
  refine ⟨by norm_num, ?_⟩
  have hlog2_gt : (69 / 100 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hinv : Real.log (1 / (1 / 2 : ℝ)) = Real.log 2 := by norm_num
  have h1024 : Real.log ((1024 : ℕ) : ℝ) = 10 * Real.log 2 := by
    rw [show ((1024 : ℕ) : ℝ) = (2 : ℝ) ^ (10 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]
  rw [hinv, h1024, div_le_iff₀ (pow_pos hlog2_pos 3)]
  have hpow4 : (1 / 5 : ℝ) ≤ Real.log 2 ^ 4 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 69 / 100) hlog2_gt.le 4
    norm_num at h
    linarith
  nlinarith

private lemma sym_tdIterate_linearValue_one_eq_zero {c ϕInf : ℝ} {T : ℕ}
    {ω : ℕ → Fin 2} (hω : ∀ i < T, ω i = 0) {k : ℕ} (hk : k ≤ T) :
    linearValue symFeatures (tdIterate symMDP symPolicy symFeatures c ϕInf T ω k) 1 = 0 := by
  induction k with
  | zero =>
    rw [tdIterate_zero, linearValue_apply, inner_zero_left]
  | succ k ih =>
    rw [tdIterate_succ, linearValue_apply, inner_add_left, inner_smul_left, tdSemiGrad_apply,
      inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real]
    have hprev : inner ℝ (tdIterate symMDP symPolicy symFeatures c ϕInf T ω k)
        (symFeatures 1) = 0 := by
      rw [← linearValue_apply]
      exact ih (by omega)
    have hfeat : inner ℝ (symFeatures (ω k)) (symFeatures 1) = 0 := by
      rw [hω k (by omega), symFeatures, symFeatures, EuclideanSpace.inner_single_left,
        euclideanSingle_apply]
      simp
    rw [hprev, hfeat]
    ring

private lemma sym_tdAvgIterate_linearValue_one_eq_zero {c ϕInf : ℝ} {T : ℕ}
    {ω : ℕ → Fin 2} (hω : ∀ i < T, ω i = 0) :
    linearValue symFeatures
      (tdAvgIterate c ϕInf T (tdIterate symMDP symPolicy symFeatures c ϕInf T ω)) 1 = 0 := by
  rw [tdAvgIterate_def, linearValue_apply, inner_smul_left, RCLike.conj_to_real, sum_inner]
  have hzero : ∀ k ∈ range T,
      inner ℝ (tdStepsize c ϕInf T k • tdIterate symMDP symPolicy symFeatures c ϕInf T ω k)
        (symFeatures 1) = 0 := by
    intro k hk
    rw [inner_smul_left, RCLike.conj_to_real, ← linearValue_apply,
      sym_tdIterate_linearValue_one_eq_zero hω (mem_range.mp hk).le, mul_zero]
  rw [sum_eq_zero hzero, mul_zero]

private lemma sym_tdPotential_ge_one_of_linearValue_one_zero {θ : EuclideanSpace ℝ (Fin 2)}
    (hθ1 : linearValue symFeatures θ 1 = 0) :
    1 ≤ tdPotential symMDP symPolicy symStatDist symFeatures symThetaStar θ -
      tdPotential symMDP symPolicy symStatDist symFeatures symThetaStar symThetaStar := by
  rw [tdPotential_self, sub_zero, tdPotential_apply]
  have hP := isStochasticMatrix_inducedMatrix symMDP_valid symPolicy_valid
  have hdir : 0 ≤ symMDP.gamma * dirichletNormSq symStatDist (inducedMatrix symMDP symPolicy)
      (fun s ↦ linearValue symFeatures θ s - linearValue symFeatures symThetaStar s) :=
    mul_nonneg (by norm_num [symMDP]) (dirichletNormSq_nonneg symStatDist_prob.nonneg hP.1 _)
  have hd : 1 ≤ (1 - symMDP.gamma) * dNormSq symStatDist
      (fun s ↦ linearValue symFeatures θ s - linearValue symFeatures symThetaStar s) := by
    rw [dNormSq_apply, Fin.sum_univ_two, hθ1, sym_linearValue_thetaStar 1]
    have h0 : 0 ≤ symStatDist 0 *
        (linearValue symFeatures θ 0 - linearValue symFeatures symThetaStar 0) ^ 2 :=
      mul_nonneg (symStatDist_prob.nonneg 0) (sq_nonneg _)
    dsimp [symMDP, symStatDist] at h0 ⊢
    linarith
  linarith

/-- Non-vacuity witness: a concrete symmetric 2-state ergodic discounted MDP with $\theta^* \neq 0$
and $r_\infty = 1 > 0$ jointly satisfying all standing, mixing, and burn-in horizon hypotheses of
`integral_tdIterate_sq_le`, `integral_tdPotential_tdAvgIterate_le`, and
`integral_tdPotential_tdAvgIterate_le_rhoSq`. -/
theorem exists_valid_projectionFreeTD_instance :
    ∃ (mdp : DiscountedMDP (Fin 2) (Fin 1)) (μ : StationaryPolicy (Fin 2) (Fin 1))
      (π : Fin 2 → ℝ) (ϕ : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (θStar : EuclideanSpace ℝ (Fin 2)) (rInf ϕInf C α c : ℝ) (T : ℕ),
      IsValidMDP mdp ∧ IsValidPolicy μ ∧ IsErgodicChain (inducedMatrix mdp μ) ∧
      IsProbDist π ∧ IsStationaryMeasure (inducedMatrix mdp μ) π ∧
      IsRewardBounded mdp μ rInf ∧ 0 < rInf ∧ HasIndependentFeatures ϕ ϕInf ∧
      IsProjectedBellmanFixedPoint mdp μ π ϕ θStar ∧ θStar ≠ 0 ∧
      (1 < C ∧ C ≤ 2) ∧ (1 / 2 ≤ α ∧ α < 1) ∧ 15 + 18 * Real.sqrt 2 < c ∧
      (∀ (s₀' : Fin 2) (m' : ℕ),
        (1 / 2 : ℝ) * ∑ s : Fin 2, |((inducedMatrix mdp μ ^ m') s₀' s) - π s| ≤ C * α ^ m') ∧
      IsValidHorizon T α :=
  ⟨symMDP, symPolicy, symStatDist, symFeatures, symThetaStar, 1, 1, 2, 1 / 2, 45, 1024,
    symMDP_valid, symPolicy_valid, sym_ergodic, symStatDist_prob, symStatDist_stat,
    sym_rewardBounded, zero_lt_one, symFeatures_indep, symThetaStar_fixedPoint,
    symThetaStar_ne_zero, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    sym_c_gt, sym_mixing, sym_isValidHorizon⟩

/-- Discrepancy witness for `\label{cor:rate}` (`arxiv.tex:479`): the corollary statement omits
the expectation operator on the left-hand side $f(\bar{\theta}_T) - f(\theta^*)$, whereas the
abstract (`arxiv.tex:221`) and proofs (`arxiv.tex:869,915`) establish the bound on
$\mathbb{E}[f(\bar{\theta}_T) - f(\theta^*)]$ (`integral_tdPotential_tdAvgIterate_le` and
`integral_tdPotential_tdAvgIterate_le_rhoSq`).

On the valid 2-state ergodic witness MDP starting at $s_0 = 0$:
1. Along the trajectory $\omega_0 \equiv 0$, $f(\bar{\theta}_T(\omega_0)) - f(\theta^*) \ge 1$
   for every $T \ge 1$, so the pointwise potential suboptimality does not converge to $0$.
2. For every $T \ge 1$ (in particular every valid horizon $T$ with `IsValidHorizon T α`), the
   event $\{ \omega \mid f(\bar{\theta}_T(\omega)) - f(\theta^*) \ge 1 \}$ has strictly positive
   probability at least $(1/2)^T > 0$ under `trajMeasure`. -/
theorem cor_rate_pointwise_counterexample :
    ∃ (mdp : DiscountedMDP (Fin 2) (Fin 1)) (μ : StationaryPolicy (Fin 2) (Fin 1))
      (π : Fin 2 → ℝ) (ϕ : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (θStar : EuclideanSpace ℝ (Fin 2)) (rInf ϕInf C α c : ℝ),
      IsValidMDP mdp ∧ IsValidPolicy μ ∧ IsErgodicChain (inducedMatrix mdp μ) ∧
      IsProbDist π ∧ IsStationaryMeasure (inducedMatrix mdp μ) π ∧
      IsRewardBounded mdp μ rInf ∧ 0 < rInf ∧ HasIndependentFeatures ϕ ϕInf ∧
      IsProjectedBellmanFixedPoint mdp μ π ϕ θStar ∧ θStar ≠ 0 ∧
      (1 < C ∧ C ≤ 2) ∧ (1 / 2 ≤ α ∧ α < 1) ∧ 15 + 18 * Real.sqrt 2 < c ∧
      (∀ (s₀' : Fin 2) (m' : ℕ),
        (1 / 2 : ℝ) * ∑ s : Fin 2, |((inducedMatrix mdp μ ^ m') s₀' s) - π s| ≤ C * α ^ m') ∧
      (∃ T₀ : ℕ, IsValidHorizon T₀ α) ∧
      let ω₀ : ℕ → Fin 2 := fun _ ↦ 0
      (∀ T : ℕ, 1 ≤ T →
        1 ≤ tdPotential mdp μ π ϕ θStar
          (tdAvgIterate c ϕInf T (tdIterate mdp μ ϕ c ϕInf T ω₀)) -
          tdPotential mdp μ π ϕ θStar θStar) ∧
      ¬ Filter.Tendsto
          (fun T : ℕ ↦
            tdPotential mdp μ π ϕ θStar
              (tdAvgIterate c ϕInf T (tdIterate mdp μ ϕ c ϕInf T ω₀)) -
              tdPotential mdp μ π ϕ θStar θStar)
          Filter.atTop (𝓝 0) ∧
      (∀ (hP : IsStochasticMatrix (inducedMatrix mdp μ)) (T : ℕ), 1 ≤ T →
        ENNReal.ofReal ((1 / 2 : ℝ) ^ T) ≤
          trajMeasure (inducedMatrix mdp μ) hP (0 : Fin 2)
            {ω : ℕ → Fin 2 | (1 : ℝ) ≤
              tdPotential mdp μ π ϕ θStar
                (tdAvgIterate c ϕInf T (tdIterate mdp μ ϕ c ϕInf T ω)) -
                tdPotential mdp μ π ϕ θStar θStar} ∧
        0 < trajMeasure (inducedMatrix mdp μ) hP (0 : Fin 2)
          {ω : ℕ → Fin 2 | (1 : ℝ) ≤
            tdPotential mdp μ π ϕ θStar
              (tdAvgIterate c ϕInf T (tdIterate mdp μ ϕ c ϕInf T ω)) -
              tdPotential mdp μ π ϕ θStar θStar}) := by
  refine ⟨symMDP, symPolicy, symStatDist, symFeatures, symThetaStar, 1, 1, 2, 1 / 2, 45,
    symMDP_valid, symPolicy_valid, sym_ergodic, symStatDist_prob, symStatDist_stat,
    sym_rewardBounded, zero_lt_one, symFeatures_indep, symThetaStar_fixedPoint,
    symThetaStar_ne_zero, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    sym_c_gt, sym_mixing, ⟨1024, sym_isValidHorizon⟩, ?_⟩
  intro ω₀
  have hge_one : ∀ T : ℕ, 1 ≤ T →
      1 ≤ tdPotential symMDP symPolicy symStatDist symFeatures symThetaStar
        (tdAvgIterate 45 1 T (tdIterate symMDP symPolicy symFeatures 45 1 T ω₀)) -
        tdPotential symMDP symPolicy symStatDist symFeatures symThetaStar symThetaStar :=
    fun T _ ↦ sym_tdPotential_ge_one_of_linearValue_one_zero
      (sym_tdAvgIterate_linearValue_one_eq_zero fun _ _ ↦ rfl)
  refine ⟨hge_one, ?_, ?_⟩
  · intro hlim
    have hev : ∀ᶠ T : ℕ in Filter.atTop,
        tdPotential symMDP symPolicy symStatDist symFeatures symThetaStar
          (tdAvgIterate 45 1 T (tdIterate symMDP symPolicy symFeatures 45 1 T ω₀)) -
          tdPotential symMDP symPolicy symStatDist symFeatures symThetaStar symThetaStar < 1 :=
      hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
    obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp hev
    linarith [hge_one (max T 1) (le_max_right T 1), hT (max T 1) (le_max_left T 1)]
  · intro hP T _
    let w₀ : Fin (T + 1) → Fin 2 := fun _ ↦ 0
    have hsub : {ω : ℕ → Fin 2 | trajPrefix T ω = w₀} ⊆
        {ω : ℕ → Fin 2 | (1 : ℝ) ≤
          tdPotential symMDP symPolicy symStatDist symFeatures symThetaStar
            (tdAvgIterate 45 1 T (tdIterate symMDP symPolicy symFeatures 45 1 T ω)) -
            tdPotential symMDP symPolicy symStatDist symFeatures symThetaStar symThetaStar} := by
      intro ω hω
      have hpref : ∀ i < T, ω i = 0 := fun i hi ↦ by
        have hi_eq := congrFun hω ⟨i, by omega⟩
        simpa [trajPrefix_apply, w₀] using hi_eq
      exact sym_tdPotential_ge_one_of_linearValue_one_zero
        (sym_tdAvgIterate_linearValue_one_eq_zero hpref)
    have hpw : prefixWeight (inducedMatrix symMDP symPolicy) (0 : Fin 2) T w₀ =
        (1 / 2 : ℝ) ^ T := by
      rw [prefixWeight_def, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul]
      simp only [w₀, symP_apply, prod_const, card_univ, Fintype.card_fin]
    have hmeas_eq : trajMeasure (inducedMatrix symMDP symPolicy) hP (0 : Fin 2)
        {ω : ℕ → Fin 2 | trajPrefix T ω = w₀} = ENNReal.ofReal ((1 / 2 : ℝ) ^ T) := by
      rw [trajMeasure_setOf_trajPrefix_eq, hpw]
    have hpos : (0 : ENNReal) < ENNReal.ofReal ((1 / 2 : ℝ) ^ T) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    have hle : ENNReal.ofReal ((1 / 2 : ℝ) ^ T) ≤
        trajMeasure (inducedMatrix symMDP symPolicy) hP (0 : Fin 2)
          {ω : ℕ → Fin 2 | (1 : ℝ) ≤
            tdPotential symMDP symPolicy symStatDist symFeatures symThetaStar
              (tdAvgIterate 45 1 T (tdIterate symMDP symPolicy symFeatures 45 1 T ω)) -
              tdPotential symMDP symPolicy symStatDist symFeatures symThetaStar symThetaStar} := by
      simpa [hmeas_eq] using MeasureTheory.measure_mono
        (μ := trajMeasure (inducedMatrix symMDP symPolicy) hP (0 : Fin 2)) hsub
    exact ⟨hle, lt_of_lt_of_le hpos hle⟩

/-- Non-vacuity witness for the two-state small-curvature comparison family of §4.1
(`\label{sec:comparison}`, `arxiv.tex:554-574`) with $\alpha = 3/4$, $\varepsilon = 1/10$, and
$\lambda_{\min}(\Phi^\top D \Phi) = 1/100$. -/
theorem exists_valid_comparison_instance :
    ∃ (α ε : ℝ), (1 / 2 < α ∧ α < 1) ∧ (0 < ε ∧ ε < 1) ∧
      IsStochasticMatrix (comparisonChain α) ∧
      IsErgodicChain (comparisonChain α) ∧
      IsProbDist (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ∧
      IsStationaryMeasure (comparisonChain α) (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ∧
      HasIndependentFeatures (comparisonFeatures ε) (Real.sqrt 2) ∧
      featureCovMatrix (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (comparisonFeatures ε) =
        Matrix.diagonal ![ε ^ 2, 1] ∧
      (featureCovMatrix_isHermitian (fun _ : Fin 2 ↦ (1 / 2 : ℝ))
        (comparisonFeatures ε)).minEigenvalue = 1 / 100 := by
  have hα : (1 / 2 : ℝ) < 3 / 4 ∧ (3 / 4 : ℝ) < 1 := ⟨by norm_num, by norm_num⟩
  have hε : (0 : ℝ) < 1 / 10 ∧ (1 / 10 : ℝ) < 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨3 / 4, 1 / 10, hα, hε,
    isStochasticMatrix_comparisonChain hα,
    isErgodicChain_comparisonChain hα,
    isProbDist_uniform_fin_two,
    isStationaryMeasure_comparisonChain (3 / 4),
    hasIndependentFeatures_comparisonFeatures hε,
    featureCovMatrix_comparisonFeatures (1 / 10), ?_⟩
  rw [minEigenvalue_featureCovMatrix_comparisonFeatures hε]
  norm_num

end Witnesses

end Papers.arxiv_2506_01052
