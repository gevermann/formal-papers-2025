module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fang Chen, Xianping Guo, Xin Guo, Junyu
   Zhang, "Algorithms for zero-sum stochastic games with the risk-sensitive average criterion",
   arXiv:2505.04546, https://arxiv.org/abs/2505.04546. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_04546.ShapleyOperator
public import Papers.arxiv_2505_04546.Irreducibility

/-!
# Game Value Existence, Saddle Verification, Spectral Bounds, and Algorithm 1

This module establishes the strictly positive Perron-Shapley eigenpair under Assumption 3.1,
the approximate eigenvector saddle verification principle (Proposition 4.1) and exact game value
and stationary saddle-point existence (Proposition 3.1(c)), monotone two-sided spectral
approximations $\lambda_n$ and $\zeta_n$ converging to the game value $\rho^* = \theta^{-1}
\ln \lambda_*$ (Theorem 3.1), and the finite-time $\varepsilon$-value approximation guarantee of
Algorithm 1.

## Main declarations

* `Papers.arxiv_2505_04546.exists_shapley_eigenpair_of_isIrreducibleGame`: strictly positive
  Perron-Shapley eigenpair $h^* \in \mathcal{M}_+^o$ under `IsIrreducibleGame` (Proposition 3.1(b)).
* `Papers.arxiv_2505_04546.isEpsSaddlePoint_of_approx_shapleyEigenvec`: approximate eigenvector
  $\varepsilon$-saddle verification (Proposition 4.1).
* `Papers.arxiv_2505_04546.pro_value_gameValue_and_saddle`: existence and characterization of
  the game value $J^*(i) = \theta^{-1}\ln \lambda_*$ and stationary saddle points
  (Proposition 3.1(c)).
* `Papers.arxiv_2505_04546.upperSeq`, `Papers.arxiv_2505_04546.lowerSeq`,
  `Papers.arxiv_2505_04546.antitone_upperValueApprox`,
  `Papers.arxiv_2505_04546.tendsto_upperValueApprox`,
  `Papers.arxiv_2505_04546.monotone_lowerValueApprox`,
  `Papers.arxiv_2505_04546.tendsto_lowerValueApprox`,
  `Papers.arxiv_2505_04546.exists_upperSeq_div_lowerSeq_le`,
  `Papers.arxiv_2505_04546.isEpsValueApprox_of_upperSeq_div_lowerSeq_le`: monotone two-sided
  sequences $\lambda_n, \zeta_n$ and convergence to the game value (Theorem 3.1).
* `Papers.arxiv_2505_04546.algo1Iter`, `Papers.arxiv_2505_04546.algo1StopStep`,
  `Papers.arxiv_2505_04546.algo1Value`, `Papers.arxiv_2505_04546.algo1Value_spec`:
  iterative $\varepsilon$-approximation algorithm and finite termination guarantee (Algorithm 1).

## Source correspondence

* Proposition `\label{pro-value}` parts (b)--(c) (Section 3):
  `exists_shapley_eigenpair_of_isIrreducibleGame`, `pro_value_gameValue_and_saddle`.
* Equation `\label{lambda_n}` and Theorem `\label{al-value}` (Section 3):
  `upperSeq`, `lowerSeq`, `antitone_upperValueApprox`, `tendsto_upperValueApprox`,
  `monotone_lowerValueApprox`, `tendsto_lowerValueApprox`, `exists_upperSeq_div_lowerSeq_le`,
  `isEpsValueApprox_of_upperSeq_div_lowerSeq_le`.
* Algorithm `\label{algo1}` (Section 3): `algo1Iter`, `algo1StopStep`, `algo1Value`,
  `algo1Value_spec`.
* Proposition `\label{var-sd}` (Section 4): `isEpsSaddlePoint_of_approx_shapleyEigenvec`.

## Formalization Notes

None.
-/

public section

open Filter Finset Function MeasureTheory Preorder ProbabilityTheory
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2505_04546

/-! ### Proposition 3.1(b) under Assumption 3.1 -/

section IrreducibleEigenpair

variable {E A B : Type*} [Fintype E]

/-- **Proposition 3.1(b)** under `IsIrreducibleGame G`: there exists a strictly positive
eigenvector $h^* \in \mathcal{M}_+^o$ satisfying $\lambda_* h^* = \mathcal{L} h^*$. -/
theorem exists_shapley_eigenpair_of_isIrreducibleGame [Nonempty E]
    {G : RiskSensitiveGame E A B} (hirr : IsIrreducibleGame G) (hc : IsNonnegCost G) :
    ∃ h_star ∈ posFuncs E, IsShapleySolution G (perronRoot G) h_star := by
  classical
  refine exists_pos_shapley_eigenpair hc fun φ ψ i j ↦ ?_
  obtain ⟨N, _, hpos⟩ :=
    (Matrix.isIrreducible_iff_exists_pow_pos (stationaryTransMatrix_nonneg G φ ψ)).mp
      (hirr.stationaryTransMatrix_isIrreducible φ ψ) i j
  exact ⟨N, hpos⟩

end IrreducibleEigenpair

/-! ### Dynamic programming helpers and Proposition 4.1 / Proposition 3.1(c) -/

section SaddleVerification

variable {E A B : Type*} [Fintype E]

private noncomputable def cumCostHist (G : RiskSensitiveGame E A B) (n : ℕ)
    (y : History E A B n) : ℝ :=
  ∑ k : Fin n, G.cost (y.1 k).1 (y.1 k).2.1 (y.1 k).2.2

private lemma cumCostHist_historyAt (G : RiskSensitiveGame E A B) (n : ℕ)
    (ω : Trajectory E A B) :
    cumCostHist G n (historyAt n ω) = cumCost G n ω := by
  simpa only [cumCostHist, cumCost_def, historyAt_fst_apply, stateAt_apply, action1At_apply,
    action2At_apply] using
    Fin.sum_univ_eq_sum_range (fun k ↦ G.cost (stateAt k ω) (action1At k ω) (action2At k ω)) n

private lemma norm_eq_sup'_of_nonneg [Nonempty E] {f : E → ℝ} (hf : f ∈ nonnegFuncs E) :
    ‖f‖ = Finset.univ.sup' Finset.univ_nonempty f := by
  rw [norm_eq_sup'_abs]
  refine le_antisymm ?_ ?_
  · exact Finset.sup'_le _ _ fun i _ ↦ (abs_of_nonneg (hf i)).le.trans
      (Finset.le_sup' (fun j ↦ f j) (Finset.mem_univ i))
  · exact Finset.sup'_le _ _ fun i _ ↦
      (abs_of_nonneg (hf i)).symm.trans_le (Finset.le_sup' (fun j ↦ |f j|) (Finset.mem_univ i))

private lemma div_sup'_inf'_pos [Nonempty E] {h : E → ℝ} (hh : h ∈ posFuncs E) :
    0 < (Finset.univ.sup' Finset.univ_nonempty h) / (Finset.univ.inf' Finset.univ_nonempty h) := by
  obtain ⟨i₁, _, hi₁⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty h
  obtain ⟨i₂, _, hi₂⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty h
  exact div_pos (by rw [hi₂]; exact hh i₂) (by rw [hi₁]; exact hh i₁)

private lemma div_inf'_sup'_pos [Nonempty E] {h : E → ℝ} (hh : h ∈ posFuncs E) :
    0 < (Finset.univ.inf' Finset.univ_nonempty h) / (Finset.univ.sup' Finset.univ_nonempty h) := by
  obtain ⟨i₁, _, hi₁⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty h
  obtain ⟨i₂, _, hi₂⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty h
  exact div_pos (by rw [hi₁]; exact hh i₁) (by rw [hi₂]; exact hh i₂)

private lemma shapleyStageOp_eq_triple_sum (G : RiskSensitiveGame E A B) (μ : A → ℝ) (ν : B → ℝ)
    (u : E → ℝ) (s : E) :
    shapleyStageOp G μ ν u s =
      ∑ a ∈ G.admA s, ∑ b ∈ G.admB s, ∑ j : E,
        Real.exp (G.theta * G.cost s a b) * u j * G.transProb s a b j * μ a * ν b := by
  rw [shapleyStageOp_apply]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [shapleyStageKernel_apply, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma step_approx_lower_ineq {G : RiskSensitiveGame E A B}
    {ε lam : ℝ} (hlam : 0 < lam)
    {h_star h : E → ℝ} (heig : IsShapleySolution G lam h_star)
    (hbound : ∀ i : E, h i ≤ h_star i ∧ h_star i ≤ Real.exp (G.theta * ε) * h i)
    {φ : StationaryPolicy1 G} {ψ : StationaryPolicy2 G}
    (hsel : IsMinimaxSelector G h φ ψ)
    (s : E) {μ : A → ℝ} (hμ : μ ∈ probDistSet (G.admA s)) :
    h_star s ≤ (Real.exp (G.theta * ε) / lam) * shapleyStageOp G μ (ψ.kernel s) h_star s := by
  have hexp_nonneg : 0 ≤ Real.exp (G.theta * ε) := (Real.exp_pos _).le
  have h1 : lam * h_star s ≤ Real.exp (G.theta * ε) * shapleyStageOp G μ (ψ.kernel s) h_star s := by
    calc lam * h_star s = shapleyOp G h_star s := heig s
      _ ≤ shapleyOp G (Real.exp (G.theta * ε) • h) s := shapleyOp_mono G (fun j ↦ (hbound j).2) s
      _ = Real.exp (G.theta * ε) * shapleyOp G h s := by
          rw [shapleyOp_smul G hexp_nonneg, Pi.smul_apply, smul_eq_mul]
      _ ≤ Real.exp (G.theta * ε) * shapleyStageOp G μ (ψ.kernel s) h s :=
          mul_le_mul_of_nonneg_left (hsel.le_shapleyStageOp_right s hμ) hexp_nonneg
      _ ≤ Real.exp (G.theta * ε) * shapleyStageOp G μ (ψ.kernel s) h_star s := by
          refine mul_le_mul_of_nonneg_left ?_ hexp_nonneg
          rw [shapleyStageOp_apply, shapleyStageOp_apply]
          refine Finset.sum_le_sum fun a ha ↦ Finset.sum_le_sum fun b hb ↦ ?_
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
            (hμ.nonneg a)) ((ψ.isProbDistOn s).nonneg b)
          rw [shapleyStageKernel_apply, shapleyStageKernel_apply]
          exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hbound j).1
              (G.transProb_nonneg s a ha b hb j)) (Real.exp_pos _).le
  rw [div_mul_eq_mul_div, le_div_iff₀ hlam]; linarith

private lemma step_approx_upper_ineq {G : RiskSensitiveGame E A B}
    {ε lam : ℝ} (hlam : 0 < lam)
    {h_star h : E → ℝ} (heig : IsShapleySolution G lam h_star)
    (hbound : ∀ i : E, h i ≤ h_star i ∧ h_star i ≤ Real.exp (G.theta * ε) * h i)
    {φ : StationaryPolicy1 G} {ψ : StationaryPolicy2 G}
    (hsel : IsMinimaxSelector G h φ ψ)
    (s : E) {ν : B → ℝ} (hν : ν ∈ probDistSet (G.admB s)) :
    shapleyStageOp G (φ.kernel s) ν h s ≤ lam * Real.exp (G.theta * ε) * h s := by
  calc shapleyStageOp G (φ.kernel s) ν h s
      ≤ shapleyOp G h s := hsel.shapleyStageOp_le_left s hν
    _ ≤ shapleyOp G h_star s := shapleyOp_mono G (fun j ↦ (hbound j).1) s
    _ = lam * h_star s := (heig s).symm
    _ ≤ lam * (Real.exp (G.theta * ε) * h s) := mul_le_mul_of_nonneg_left (hbound s).2 hlam.le
    _ = lam * Real.exp (G.theta * ε) * h s := by ring

section MeasureVerification

variable [Finite A] [Finite B]
  [MeasurableSpace E] [MeasurableSingletonClass E]
  [MeasurableSpace A] [MeasurableSingletonClass A]
  [MeasurableSpace B] [MeasurableSingletonClass B]

private lemma integral_stateAt_zero (G : RiskSensitiveGame E A B) (i : E)
    (π : Policy1 G) (σ : Policy2 G) (f : E → ℝ) :
    ∫ ω, f (stateAt 0 ω) ∂(pathLaw G i π σ) = f i := by
  have hae : (fun ω : Trajectory E A B ↦ f (stateAt 0 ω)) =ᵐ[pathLaw G i π σ] fun _ ↦ f i := by
    filter_upwards [ae_admissible_pathLaw G i π σ] with ω hω
    rw [hω.1]
  rw [integral_congr_ae hae]; simp

private lemma integrable_exp_cumCost_mul_state (G : RiskSensitiveGame E A B) (i : E)
    (π : Policy1 G) (σ : Policy2 G) (k : ℕ) (f : E → ℝ) :
    Integrable (fun ω ↦ Real.exp (G.theta * cumCost G k ω) * f (stateAt k ω))
      (pathLaw G i π σ) := by
  have heq : (fun ω : Trajectory E A B ↦ Real.exp (G.theta * cumCost G k ω) * f (stateAt k ω)) =
      fun ω ↦ Real.exp (G.theta * cumCostHist G k (historyAt k ω)) * f (stateAt k ω) := by
    funext ω; rw [cumCostHist_historyAt]
  rw [heq]
  exact integrable_historyAt_action_nextState k (fun y _ _ _ ↦
    Real.exp (G.theta * cumCostHist G k y) * f y.2)

private lemma integrable_exp_cumCost_mul_stageOp (G : RiskSensitiveGame E A B) (i : E)
    (π : Policy1 G) (σ : Policy2 G) (k : ℕ) (u : E → ℝ) :
    Integrable
      (fun ω ↦ Real.exp (G.theta * cumCost G k ω) *
        shapleyStageOp G (π.kernel k (historyAt k ω)) (σ.kernel k (historyAt k ω))
          u (stateAt k ω)) (pathLaw G i π σ) := by
  have heq :
      (fun ω : Trajectory E A B ↦
          Real.exp (G.theta * cumCost G k ω) *
            shapleyStageOp G (π.kernel k (historyAt k ω)) (σ.kernel k (historyAt k ω))
              u (stateAt k ω)) =
        fun ω ↦ Real.exp (G.theta * cumCostHist G k (historyAt k ω)) *
          shapleyStageOp G (π.kernel k (historyAt k ω)) (σ.kernel k (historyAt k ω))
            u (stateAt k ω) := by
    funext ω; rw [cumCostHist_historyAt]
  rw [heq]
  exact integrable_historyAt_action_nextState k (fun y _ _ _ ↦
    Real.exp (G.theta * cumCostHist G k y) *
      shapleyStageOp G (π.kernel k y) (σ.kernel k y) u y.2)

private lemma integral_exp_cumCost_succ_mul_state (G : RiskSensitiveGame E A B) (i : E)
    (π : Policy1 G) (σ : Policy2 G) (k : ℕ) (u : E → ℝ) :
    ∫ ω, Real.exp (G.theta * cumCost G (k + 1) ω) * u (stateAt (k + 1) ω)
        ∂(pathLaw G i π σ) =
      ∫ ω, Real.exp (G.theta * cumCost G k ω) *
        shapleyStageOp G (π.kernel k (historyAt k ω)) (σ.kernel k (historyAt k ω))
          u (stateAt k ω) ∂(pathLaw G i π σ) := by
  let g : History E A B k → ℝ := fun y ↦ Real.exp (G.theta * cumCostHist G k y)
  have heq1 :
      (fun ω : Trajectory E A B ↦
          Real.exp (G.theta * cumCost G (k + 1) ω) * u (stateAt (k + 1) ω)) =
        fun ω ↦ g (historyAt k ω) *
          Real.exp (G.theta * G.cost (stateAt k ω) (action1At k ω) (action2At k ω)) *
          u (stateAt (k + 1) ω) := by
    funext ω; simp only [g, cumCost_succ, cumCostHist_historyAt, mul_add, Real.exp_add]
  rw [heq1, integral_historyAt_mul_exp_cost_mul_nextState (g := g)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp only [g, cumCostHist_historyAt]
  rw [shapleyStageOp_eq_triple_sum, Finset.mul_sum]

private lemma approx_lower_expectation_bound [Nonempty E] {G : RiskSensitiveGame E A B}
    {ε lam : ℝ} (hlam : 0 < lam)
    {h_star h : E → ℝ} (hh_star_pos : h_star ∈ posFuncs E)
    (heig : IsShapleySolution G lam h_star)
    (hbound : ∀ i : E, h i ≤ h_star i ∧ h_star i ≤ Real.exp (G.theta * ε) * h i)
    {φ : StationaryPolicy1 G} {ψ : StationaryPolicy2 G}
    (hsel : IsMinimaxSelector G h φ ψ)
    (i : E) (π : Policy1 G) (n : ℕ) :
    ((Finset.univ.inf' Finset.univ_nonempty h_star) /
        (Finset.univ.sup' Finset.univ_nonempty h_star)) *
      Real.exp ((n : ℝ) * G.theta * (G.theta⁻¹ * Real.log lam - ε)) ≤
        expCumCostExpectation G i π ψ.toPolicy2 n := by
  let μ := pathLaw G i π ψ.toPolicy2
  let I : ℕ → ℝ := fun k ↦ ∫ ω, Real.exp (G.theta * cumCost G k ω) * h_star (stateAt k ω) ∂μ
  let r : ℝ := Real.exp (G.theta * ε) / lam
  have hr_pos : 0 < r := div_pos (Real.exp_pos _) hlam
  have hstep : ∀ k : ℕ, I k ≤ r * I (k + 1) := by
    intro k
    have hpt : I k ≤ ∫ ω, r * (Real.exp (G.theta * cumCost G k ω) *
        shapleyStageOp G (π.kernel k (historyAt k ω)) (ψ.kernel (stateAt k ω))
          h_star (stateAt k ω)) ∂μ := by
      refine integral_mono (integrable_exp_cumCost_mul_state G i π ψ.toPolicy2 k h_star)
        ((integrable_exp_cumCost_mul_stageOp G i π ψ.toPolicy2 k h_star).const_mul r) fun ω ↦ ?_
      calc Real.exp (G.theta * cumCost G k ω) * h_star (stateAt k ω)
          ≤ Real.exp (G.theta * cumCost G k ω) * (r * shapleyStageOp G
              (π.kernel k (historyAt k ω)) (ψ.kernel (stateAt k ω)) h_star (stateAt k ω)) :=
            mul_le_mul_of_nonneg_left (step_approx_lower_ineq hlam heig hbound hsel
              (stateAt k ω) (π.isProbDistOn k (historyAt k ω))) (Real.exp_pos _).le
        _ = r * (Real.exp (G.theta * cumCost G k ω) * shapleyStageOp G
              (π.kernel k (historyAt k ω)) (ψ.kernel (stateAt k ω)) h_star (stateAt k ω)) := by ring
    rw [integral_const_mul] at hpt
    have hsucc : I (k + 1) = ∫ ω, Real.exp (G.theta * cumCost G k ω) * shapleyStageOp G
        (π.kernel k (historyAt k ω)) (ψ.kernel (stateAt k ω)) h_star (stateAt k ω) ∂μ := by
      simpa only [I, StationaryPolicy2.toPolicy2_kernel, historyAt_snd] using
        integral_exp_cumCost_succ_mul_state G i π ψ.toPolicy2 k h_star
    exact hpt.trans_eq (congrArg (r * ·) hsucc.symm)
  have hind : ∀ k : ℕ, I 0 ≤ r ^ k * I k := by
    intro k; induction k with
    | zero => simp
    | succ k ih => exact ih.trans ((mul_le_mul_of_nonneg_left (hstep k)
        (pow_nonneg hr_pos.le k)).trans_eq (by rw [pow_succ]; ring))
  let cmin := Finset.univ.inf' Finset.univ_nonempty h_star
  let cmax := Finset.univ.sup' Finset.univ_nonempty h_star
  obtain ⟨i₂, _, hi₂⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty h_star
  have hcmax_pos : 0 < cmax := by dsimp [cmax]; rw [hi₂]; exact hh_star_pos i₂
  have hI0 : cmin ≤ I 0 := by
    have h0 : I 0 = h_star i := by
      simpa only [I, cumCost_zero, mul_zero, Real.exp_zero, one_mul] using
        integral_stateAt_zero G i π ψ.toPolicy2 h_star
    rw [h0]; exact Finset.inf'_le h_star (Finset.mem_univ i)
  have hIn : I n ≤ cmax * expCumCostExpectation G i π ψ.toPolicy2 n := by
    refine (integral_mono (integrable_exp_cumCost_mul_state G i π ψ.toPolicy2 n h_star)
      ((integrable_exp_theta_mul_cumCost G n).const_mul cmax) fun ω ↦ ?_).trans_eq
      (integral_const_mul _ _)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (Finset.le_sup' h_star (Finset.mem_univ _))
      (Real.exp_pos _).le
  have hpow_eq : r ^ n * Real.exp ((n : ℝ) * G.theta * (G.theta⁻¹ * Real.log lam - ε)) = 1 := by
    have hr_exp : r = Real.exp (G.theta * ε - Real.log lam) := by
      rw [Real.exp_sub, Real.exp_log hlam]
    rw [hr_exp, ← Real.exp_nat_mul, ← Real.exp_add]
    have hzero : (n : ℝ) * (G.theta * ε - Real.log lam) +
        (n : ℝ) * G.theta * (G.theta⁻¹ * Real.log lam - ε) = 0 := by
      have hne : G.theta ≠ 0 := G.theta_ne_zero; field_simp [hne]; ring
    rw [hzero, Real.exp_zero]
  have hchain : cmin ≤ r ^ n * (cmax * expCumCostExpectation G i π ψ.toPolicy2 n) :=
    hI0.trans ((hind n).trans (mul_le_mul_of_nonneg_left hIn (pow_nonneg hr_pos.le n)))
  rw [div_mul_eq_mul_div, div_le_iff₀ hcmax_pos]
  calc cmin * Real.exp ((n : ℝ) * G.theta * (G.theta⁻¹ * Real.log lam - ε))
      ≤ (r ^ n * (cmax * expCumCostExpectation G i π ψ.toPolicy2 n)) *
          Real.exp ((n : ℝ) * G.theta * (G.theta⁻¹ * Real.log lam - ε)) :=
        mul_le_mul_of_nonneg_right hchain (Real.exp_pos _).le
    _ = (r ^ n * Real.exp ((n : ℝ) * G.theta * (G.theta⁻¹ * Real.log lam - ε))) *
          (cmax * expCumCostExpectation G i π ψ.toPolicy2 n) := by ring
    _ = expCumCostExpectation G i π ψ.toPolicy2 n * cmax := by rw [hpow_eq, one_mul, mul_comm]

private lemma approx_upper_expectation_bound [Nonempty E] {G : RiskSensitiveGame E A B}
    {ε lam : ℝ} (hlam : 0 < lam)
    {h_star h : E → ℝ} (hh_pos : h ∈ posFuncs E)
    (heig : IsShapleySolution G lam h_star)
    (hbound : ∀ i : E, h i ≤ h_star i ∧ h_star i ≤ Real.exp (G.theta * ε) * h i)
    {φ : StationaryPolicy1 G} {ψ : StationaryPolicy2 G}
    (hsel : IsMinimaxSelector G h φ ψ)
    (i : E) (σ : Policy2 G) (n : ℕ) :
    expCumCostExpectation G i φ.toPolicy1 σ n ≤
      ((Finset.univ.sup' Finset.univ_nonempty h) /
        (Finset.univ.inf' Finset.univ_nonempty h)) *
      Real.exp ((n : ℝ) * G.theta * (G.theta⁻¹ * Real.log lam + ε)) := by
  let μ := pathLaw G i φ.toPolicy1 σ
  let J : ℕ → ℝ := fun k ↦ ∫ ω, Real.exp (G.theta * cumCost G k ω) * h (stateAt k ω) ∂μ
  let R : ℝ := lam * Real.exp (G.theta * ε)
  have hR_pos : 0 < R := mul_pos hlam (Real.exp_pos _)
  have hstep : ∀ k : ℕ, J (k + 1) ≤ R * J k := by
    intro k
    have hrec : J (k + 1) = ∫ ω, Real.exp (G.theta * cumCost G k ω) *
        shapleyStageOp G (φ.kernel (stateAt k ω)) (σ.kernel k (historyAt k ω))
          h (stateAt k ω) ∂μ := by
      simpa only [J, StationaryPolicy1.toPolicy1_kernel, historyAt_snd] using
        integral_exp_cumCost_succ_mul_state G i φ.toPolicy1 σ k h
    rw [hrec]
    refine (integral_mono (integrable_exp_cumCost_mul_stageOp G i φ.toPolicy1 σ k h)
      ((integrable_exp_cumCost_mul_state G i φ.toPolicy1 σ k h).const_mul R) fun ω ↦ ?_).trans_eq
      (integral_const_mul _ _)
    calc Real.exp (G.theta * cumCost G k ω) * shapleyStageOp G
            (φ.kernel (stateAt k ω)) (σ.kernel k (historyAt k ω)) h (stateAt k ω)
        ≤ Real.exp (G.theta * cumCost G k ω) * (R * h (stateAt k ω)) :=
          mul_le_mul_of_nonneg_left (step_approx_upper_ineq hlam heig hbound hsel
            (stateAt k ω) (σ.isProbDistOn k (historyAt k ω))) (Real.exp_pos _).le
      _ = R * (Real.exp (G.theta * cumCost G k ω) * h (stateAt k ω)) := by ring
  have hind : ∀ k : ℕ, J k ≤ R ^ k * J 0 := by
    intro k; induction k with
    | zero => simp
    | succ k ih => exact (hstep k).trans ((mul_le_mul_of_nonneg_left ih hR_pos.le).trans_eq
        (by rw [pow_succ]; ring))
  let hmin := Finset.univ.inf' Finset.univ_nonempty h
  let hmax := Finset.univ.sup' Finset.univ_nonempty h
  obtain ⟨i₁, _, hi₁⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty h
  have hhmin_pos : 0 < hmin := by dsimp [hmin]; rw [hi₁]; exact hh_pos i₁
  have hJ0 : J 0 ≤ hmax := by
    have h0 : J 0 = h i := by
      simpa only [J, cumCost_zero, mul_zero, Real.exp_zero, one_mul] using
        integral_stateAt_zero G i φ.toPolicy1 σ h
    rw [h0]; exact Finset.le_sup' h (Finset.mem_univ i)
  have hJn : hmin * expCumCostExpectation G i φ.toPolicy1 σ n ≤ J n := by
    calc hmin * expCumCostExpectation G i φ.toPolicy1 σ n
        = ∫ ω, hmin * Real.exp (G.theta * cumCost G n ω) ∂μ := (integral_const_mul _ _).symm
      _ ≤ J n := by
          refine integral_mono ((integrable_exp_theta_mul_cumCost G n).const_mul hmin)
            (integrable_exp_cumCost_mul_state G i φ.toPolicy1 σ n h) fun ω ↦ ?_
          rw [mul_comm (Real.exp _)]
          exact mul_le_mul_of_nonneg_right (Finset.inf'_le h (Finset.mem_univ _))
            (Real.exp_pos _).le
  have hR_eq : R ^ n = Real.exp ((n : ℝ) * G.theta * (G.theta⁻¹ * Real.log lam + ε)) := by
    have hR_exp : R = Real.exp (Real.log lam + G.theta * ε) := by
      rw [Real.exp_add, Real.exp_log hlam]
    rw [hR_exp, ← Real.exp_nat_mul]; congr 1
    have hne : G.theta ≠ 0 := G.theta_ne_zero; field_simp [hne]
  rw [div_mul_eq_mul_div, le_div_iff₀ hhmin_pos]
  calc expCumCostExpectation G i φ.toPolicy1 σ n * hmin
      = hmin * expCumCostExpectation G i φ.toPolicy1 σ n := mul_comm _ _
    _ ≤ J n := hJn
    _ ≤ R ^ n * J 0 := hind n
    _ ≤ R ^ n * hmax := mul_le_mul_of_nonneg_left hJ0 (pow_nonneg hR_pos.le n)
    _ = hmax * Real.exp ((n : ℝ) * G.theta * (G.theta⁻¹ * Real.log lam + ε)) := by
        rw [hR_eq, mul_comm]

/-- **Proposition 4.1**: if $h \in \mathcal{M}_+^o$ satisfies
$h \le h^* \le e^{\theta \varepsilon} h$ for a strictly positive Perron-Shapley eigenvector $h^*$,
then every minimax selector $(\varphi, \psi)$ of $h$ is an $\varepsilon$-saddle point, and the
game value equals $\theta^{-1}\ln \lambda_*$ everywhere. -/
theorem isEpsSaddlePoint_of_approx_shapleyEigenvec [Nonempty E]
    {G : RiskSensitiveGame E A B} (hc : IsNonnegCost G)
    {ε : ℝ} (hε : 0 ≤ ε)
    {h_star : E → ℝ} (hh_star_pos : h_star ∈ posFuncs E)
    (heig : IsShapleySolution G (perronRoot G) h_star)
    {h : E → ℝ} (hh_pos : h ∈ posFuncs E)
    (hbound : ∀ i : E, h i ≤ h_star i ∧ h_star i ≤ Real.exp (G.theta * ε) * h i)
    {φ : StationaryPolicy1 G} {ψ : StationaryPolicy2 G}
    (hsel : IsMinimaxSelector G h φ ψ) :
    HasGameValue G ∧
      (∀ i : E, gameValue G i = G.theta⁻¹ * Real.log (perronRoot G)) ∧
      IsEpsSaddlePoint G ε φ.toPolicy1 ψ.toPolicy2 := by
  have _ := hε
  have hlam : 0 < perronRoot G := zero_lt_one.trans_le (one_le_perronRoot hc)
  obtain ⟨φ_star, ψ_star, hsel_star⟩ := exists_isMinimaxSelector G h_star
  have hbound0 : ∀ i : E, h_star i ≤ h_star i ∧ h_star i ≤ Real.exp (G.theta * 0) * h_star i :=
    fun i ↦ ⟨le_rfl, by simp⟩
  have hstar_upper : ∀ (i : E) (σ : Policy2 G),
      riskSensitiveAvgCost G i φ_star.toPolicy1 σ ≤ G.theta⁻¹ * Real.log (perronRoot G) := by
    intro i σ
    refine riskSensitiveAvgCost_le_of_eventually_le G i φ_star.toPolicy1 σ
      (div_sup'_inf'_pos hh_star_pos) (Filter.Eventually.of_forall fun n ↦ ?_)
    simpa only [add_zero] using
      approx_upper_expectation_bound hlam hh_star_pos heig hbound0 hsel_star i σ n
  have hstar_lower : ∀ (i : E) (π : Policy1 G),
      G.theta⁻¹ * Real.log (perronRoot G) ≤ riskSensitiveAvgCost G i π ψ_star.toPolicy2 := by
    intro i π
    refine le_riskSensitiveAvgCost_of_eventually_ge G i π ψ_star.toPolicy2
      (div_inf'_sup'_pos hh_star_pos) (Filter.Eventually.of_forall fun n ↦ ?_)
    simpa only [sub_zero] using
      approx_lower_expectation_bound hlam hh_star_pos heig hbound0 hsel_star i π n
  obtain ⟨hval, hgv, _⟩ := hasGameValue_and_isSaddlePoint_of_saddleBounds hstar_upper hstar_lower
  have hgv_apply : ∀ i : E, gameValue G i = G.theta⁻¹ * Real.log (perronRoot G) :=
    fun i ↦ congrFun hgv i
  have heps1 : IsEpsOptimal1 G ε φ.toPolicy1 := fun i σ ↦ by
    rw [hgv_apply i]
    exact riskSensitiveAvgCost_le_of_eventually_le G i φ.toPolicy1 σ (div_sup'_inf'_pos hh_pos)
      (Filter.Eventually.of_forall fun n ↦
        approx_upper_expectation_bound hlam hh_pos heig hbound hsel i σ n)
  have heps2 : IsEpsOptimal2 G ε ψ.toPolicy2 := fun i π ↦ by
    rw [hgv_apply i]
    exact le_riskSensitiveAvgCost_of_eventually_ge G i π ψ.toPolicy2
      (div_inf'_sup'_pos hh_star_pos) (Filter.Eventually.of_forall fun n ↦
        approx_lower_expectation_bound hlam hh_star_pos heig hbound hsel i π n)
  exact ⟨hval, hgv_apply, heps1, heps2⟩

/-- **Proposition 3.1(c)**: under Assumption 3.1 and nonnegative costs, the
game value exists, satisfies $J^*(i) = \theta^{-1}\ln \lambda_*$ for all $i \in E$, and the game
admits a stationary saddle point $(\varphi^*, \psi^*) \in \Pi_1^s \times \Pi_2^s$. -/
theorem pro_value_gameValue_and_saddle [Nonempty E]
    {G : RiskSensitiveGame E A B} (hirr : IsIrreducibleGame G) (hc : IsNonnegCost G) :
    HasGameValue G ∧
      (∀ i : E, gameValue G i = G.theta⁻¹ * Real.log (perronRoot G)) ∧
      ∃ (φ_star : StationaryPolicy1 G) (ψ_star : StationaryPolicy2 G),
        IsSaddlePoint G φ_star.toPolicy1 ψ_star.toPolicy2 := by
  obtain ⟨h_star, hh_star_pos, heig⟩ := exists_shapley_eigenpair_of_isIrreducibleGame hirr hc
  obtain ⟨φ_star, ψ_star, hsel⟩ := exists_isMinimaxSelector G h_star
  obtain ⟨hval, hgv, hsaddle⟩ := isEpsSaddlePoint_of_approx_shapleyEigenvec hc le_rfl hh_star_pos
    heig hh_star_pos (fun i ↦ ⟨le_rfl, by simp⟩) hsel
  exact ⟨hval, hgv, φ_star, ψ_star, hsaddle⟩

end MeasureVerification

/-! ### Theorem 3.1: Two-sided spectral approximation sequences $\lambda_n$ and $\zeta_n$ -/

section Theorem31

/-- Upper spectral approximation sequence
$\lambda_n := (\max_{i \in E} \mathcal{L}^{2^n}\mathbf{1}(i))^{1/2^n}$
(Equation `\label{lambda_n}`). -/
noncomputable def upperSeq [Nonempty E] (G : RiskSensitiveGame E A B) (n : ℕ) : ℝ :=
  (Finset.univ.sup' Finset.univ_nonempty (fun i : E ↦ shapleyOpIter G (2 ^ n) (oneVec E) i)) ^
    ((1 : ℝ) / (2 ^ n : ℝ))

/-- Lower spectral approximation sequence
$\zeta_n := (\min_{i \in E} \mathcal{L}^{2^n}\mathbf{1}(i))^{1/2^n}$
(Equation `\label{lambda_n}`). -/
noncomputable def lowerSeq [Nonempty E] (G : RiskSensitiveGame E A B) (n : ℕ) : ℝ :=
  (Finset.univ.inf' Finset.univ_nonempty (fun i : E ↦ shapleyOpIter G (2 ^ n) (oneVec E) i)) ^
    ((1 : ℝ) / (2 ^ n : ℝ))

lemma upperSeq_def [Nonempty E] (G : RiskSensitiveGame E A B) (n : ℕ) :
    upperSeq G n =
      (Finset.univ.sup' Finset.univ_nonempty (fun i : E ↦ shapleyOpIter G (2 ^ n) (oneVec E) i)) ^
        ((1 : ℝ) / (2 ^ n : ℝ)) := by
  unfold upperSeq; rfl

lemma lowerSeq_def [Nonempty E] (G : RiskSensitiveGame E A B) (n : ℕ) :
    lowerSeq G n =
      (Finset.univ.inf' Finset.univ_nonempty (fun i : E ↦ shapleyOpIter G (2 ^ n) (oneVec E) i)) ^
        ((1 : ℝ) / (2 ^ n : ℝ)) := by
  unfold lowerSeq; rfl

lemma upperSeq_eq_norm_rpow [Nonempty E] (G : RiskSensitiveGame E A B) (n : ℕ) :
    upperSeq G n = ‖shapleyOpIter G (2 ^ n) (oneVec E)‖ ^ ((1 : ℝ) / (2 ^ n : ℝ)) := by
  rw [upperSeq_def,
    norm_eq_sup'_of_nonneg (shapleyOpIter_mem_nonnegFuncs G (2 ^ n) (oneVec_mem_nonnegFuncs E))]

lemma one_le_lowerSeq [Nonempty E] {G : RiskSensitiveGame E A B} (hc : IsNonnegCost G) (n : ℕ) :
    1 ≤ lowerSeq G n := by
  rw [lowerSeq_def]
  exact Real.one_le_rpow
    (Finset.le_inf' _ _ fun i _ ↦ oneVec_le_shapleyOpIter_oneVec hc (2 ^ n) i) (by positivity)

lemma lowerSeq_le_upperSeq [Nonempty E] (G : RiskSensitiveGame E A B) (n : ℕ) :
    lowerSeq G n ≤ upperSeq G n := by
  obtain ⟨i₀⟩ := ‹Nonempty E›
  rw [lowerSeq_def, upperSeq_def]
  have hnonneg : 0 ≤ Finset.univ.inf' Finset.univ_nonempty
      (fun i : E ↦ shapleyOpIter G (2 ^ n) (oneVec E) i) :=
    Finset.le_inf' _ _ fun i _ ↦
      shapleyOpIter_mem_nonnegFuncs G (2 ^ n) (oneVec_mem_nonnegFuncs E) i
  exact Real.rpow_le_rpow hnonneg
    ((Finset.inf'_le _ (Finset.mem_univ i₀)).trans (Finset.le_sup' _ (Finset.mem_univ i₀)))
    (by positivity)

lemma upperSeq_antitone [Nonempty E] (G : RiskSensitiveGame E A B) : Antitone (upperSeq G) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun i : E ↦ shapleyOpIter G (2 ^ n) (oneVec E) i)
  obtain ⟨i₀⟩ := ‹Nonempty E›
  have hM_nonneg : 0 ≤ M :=
    (shapleyOpIter_mem_nonnegFuncs G (2 ^ n) (oneVec_mem_nonnegFuncs E) i₀).trans
      (Finset.le_sup' _ (Finset.mem_univ i₀))
  have hsup_sq : Finset.univ.sup' Finset.univ_nonempty
      (fun i : E ↦ shapleyOpIter G (2 ^ (n + 1)) (oneVec E) i) ≤ M ^ 2 := by
    rw [Finset.sup'_le_iff]; intro i _
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    rw [hpow, shapleyOpIter_add]
    calc shapleyOpIter G (2 ^ n) (shapleyOpIter G (2 ^ n) (oneVec E)) i
        ≤ shapleyOpIter G (2 ^ n) (M • oneVec E) i := shapleyOpIter_mono G (2 ^ n) (fun j ↦ by
            simpa only [Pi.smul_apply, oneVec_apply, smul_eq_mul, mul_one] using
              Finset.le_sup' (fun k : E ↦ shapleyOpIter G (2 ^ n) (oneVec E) k)
                (Finset.mem_univ j)) i
      _ = M * shapleyOpIter G (2 ^ n) (oneVec E) i := by
          rw [shapleyOpIter_smul G (2 ^ n) hM_nonneg, Pi.smul_apply, smul_eq_mul]
      _ ≤ M * M := mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun k : E ↦ shapleyOpIter G (2 ^ n) (oneVec E) k) (Finset.mem_univ i))
          hM_nonneg
      _ = M ^ 2 := (sq M).symm
  have hexp_eq : (2 : ℝ) * ((1 : ℝ) / ((2 : ℝ) ^ (n + 1))) = (1 : ℝ) / ((2 : ℝ) ^ n) := by
    rw [pow_succ]; field_simp
  rw [upperSeq_def, upperSeq_def]
  calc (Finset.univ.sup' Finset.univ_nonempty
          (fun i : E ↦ shapleyOpIter G (2 ^ (n + 1)) (oneVec E) i)) ^
          ((1 : ℝ) / ((2 : ℝ) ^ (n + 1)))
      ≤ (M ^ 2) ^ ((1 : ℝ) / ((2 : ℝ) ^ (n + 1))) :=
        Real.rpow_le_rpow
          ((shapleyOpIter_mem_nonnegFuncs G (2 ^ (n + 1)) (oneVec_mem_nonnegFuncs E) i₀).trans
            (Finset.le_sup' _ (Finset.mem_univ i₀))) hsup_sq (by positivity)
    _ = M ^ ((2 : ℝ) * ((1 : ℝ) / ((2 : ℝ) ^ (n + 1)))) := by
        rw [← Real.rpow_natCast M 2, ← Real.rpow_mul hM_nonneg]; norm_num
    _ = M ^ ((1 : ℝ) / ((2 : ℝ) ^ n)) := by rw [hexp_eq]

lemma tendsto_upperSeq [Nonempty E] (G : RiskSensitiveGame E A B) :
    Tendsto (upperSeq G) atTop (𝓝 (perronRoot G)) := by
  have hsub : StrictMono (fun n : ℕ ↦ 2 ^ n) :=
    strictMono_nat_of_lt_succ fun n ↦ Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self n)
  refine ((tendsto_norm_shapleyOpIter_oneVec_rpow G).comp hsub.tendsto_atTop).congr fun n ↦ ?_
  simp only [Function.comp_def, upperSeq_eq_norm_rpow, Nat.cast_pow, Nat.cast_ofNat]

lemma perronRoot_le_upperSeq [Nonempty E] (G : RiskSensitiveGame E A B) (n : ℕ) :
    perronRoot G ≤ upperSeq G n :=
  le_of_tendsto (tendsto_upperSeq G) (eventually_atTop.mpr ⟨n, fun _ hnm ↦ upperSeq_antitone G hnm⟩)

/-- **Theorem 3.1(a)** (monotonicity): the upper sequence
$n \mapsto \theta^{-1}\ln \lambda_n$ is decreasing. -/
theorem antitone_upperValueApprox [Nonempty E] {G : RiskSensitiveGame E A B} (hc : IsNonnegCost G) :
    Antitone (fun n ↦ G.theta⁻¹ * Real.log (upperSeq G n)) := by
  intro m n hmn
  have hm_pos : 0 < upperSeq G m :=
    (zero_lt_one.trans_le (one_le_lowerSeq hc m)).trans_le (lowerSeq_le_upperSeq G m)
  have hn_pos : 0 < upperSeq G n :=
    (zero_lt_one.trans_le (one_le_lowerSeq hc n)).trans_le (lowerSeq_le_upperSeq G n)
  exact mul_le_mul_of_nonneg_left
    ((Real.log_le_log_iff hn_pos hm_pos).mpr (upperSeq_antitone G hmn))
    (inv_nonneg.mpr G.theta_pos.le)

/-- **Theorem 3.1(a)** (convergence): $\lim_{n \to \infty} \theta^{-1}\ln \lambda_n =
\theta^{-1}\ln \lambda_*$. -/
theorem tendsto_upperValueApprox [Nonempty E] {G : RiskSensitiveGame E A B} (hc : IsNonnegCost G) :
    Tendsto (fun n ↦ G.theta⁻¹ * Real.log (upperSeq G n)) atTop
      (𝓝 (G.theta⁻¹ * Real.log (perronRoot G))) := by
  have hperron_ne : perronRoot G ≠ 0 := (zero_lt_one.trans_le (one_le_perronRoot hc)).ne'
  exact ((Real.continuousAt_log hperron_ne).tendsto.comp (tendsto_upperSeq G)).const_mul G.theta⁻¹

lemma lowerSeq_monotone [Nonempty E] (G : RiskSensitiveGame E A B) : Monotone (lowerSeq G) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty
    (fun i : E ↦ shapleyOpIter G (2 ^ n) (oneVec E) i)
  have hm_nonneg : 0 ≤ m := Finset.le_inf' _ _ fun i _ ↦
    shapleyOpIter_mem_nonnegFuncs G (2 ^ n) (oneVec_mem_nonnegFuncs E) i
  have hsq_le : m ^ 2 ≤ Finset.univ.inf' Finset.univ_nonempty
      (fun i : E ↦ shapleyOpIter G (2 ^ (n + 1)) (oneVec E) i) := by
    rw [Finset.le_inf'_iff]; intro i _
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    rw [hpow, shapleyOpIter_add]
    calc m ^ 2 = m * m := sq m
      _ ≤ m * shapleyOpIter G (2 ^ n) (oneVec E) i := mul_le_mul_of_nonneg_left
          (Finset.inf'_le (fun k : E ↦ shapleyOpIter G (2 ^ n) (oneVec E) k) (Finset.mem_univ i))
          hm_nonneg
      _ = shapleyOpIter G (2 ^ n) (m • oneVec E) i := by
          rw [shapleyOpIter_smul G (2 ^ n) hm_nonneg, Pi.smul_apply, smul_eq_mul]
      _ ≤ shapleyOpIter G (2 ^ n) (shapleyOpIter G (2 ^ n) (oneVec E)) i :=
          shapleyOpIter_mono G (2 ^ n) (fun j ↦ by
            simpa only [Pi.smul_apply, oneVec_apply, smul_eq_mul, mul_one] using
              Finset.inf'_le (fun k : E ↦ shapleyOpIter G (2 ^ n) (oneVec E) k)
                (Finset.mem_univ j)) i
  have hexp_eq : (2 : ℝ) * ((1 : ℝ) / ((2 : ℝ) ^ (n + 1))) = (1 : ℝ) / ((2 : ℝ) ^ n) := by
    rw [pow_succ]; field_simp
  rw [lowerSeq_def, lowerSeq_def]
  calc m ^ ((1 : ℝ) / ((2 : ℝ) ^ n))
      = m ^ ((2 : ℝ) * ((1 : ℝ) / ((2 : ℝ) ^ (n + 1)))) := by rw [hexp_eq]
    _ = (m ^ 2) ^ ((1 : ℝ) / ((2 : ℝ) ^ (n + 1))) := by
        rw [← Real.rpow_natCast m 2, ← Real.rpow_mul hm_nonneg]; norm_num
    _ ≤ (Finset.univ.inf' Finset.univ_nonempty
          (fun i : E ↦ shapleyOpIter G (2 ^ (n + 1)) (oneVec E) i)) ^
          ((1 : ℝ) / ((2 : ℝ) ^ (n + 1))) :=
        Real.rpow_le_rpow (sq_nonneg m) hsq_le (by positivity)

lemma lowerSeq_le_perronRoot [Nonempty E] (G : RiskSensitiveGame E A B) (n : ℕ) :
    lowerSeq G n ≤ perronRoot G :=
  le_of_tendsto_of_tendsto tendsto_const_nhds (tendsto_upperSeq G)
    (eventually_atTop.mpr
      ⟨n, fun m hnm ↦ (lowerSeq_monotone G hnm).trans (lowerSeq_le_upperSeq G m)⟩)

/-- **Theorem 3.1(b)** (monotonicity): the lower sequence
$n \mapsto \theta^{-1}\ln \zeta_n$ is increasing. -/
theorem monotone_lowerValueApprox [Nonempty E] {G : RiskSensitiveGame E A B} (hc : IsNonnegCost G) :
    Monotone (fun n ↦ G.theta⁻¹ * Real.log (lowerSeq G n)) := by
  intro m n hmn
  have hm_pos : 0 < lowerSeq G m := zero_lt_one.trans_le (one_le_lowerSeq hc m)
  have hn_pos : 0 < lowerSeq G n := zero_lt_one.trans_le (one_le_lowerSeq hc n)
  exact mul_le_mul_of_nonneg_left
    ((Real.log_le_log_iff hm_pos hn_pos).mpr (lowerSeq_monotone G hmn))
    (inv_nonneg.mpr G.theta_pos.le)

private lemma shapleyOpIter_oneVec_le_of_le (G : RiskSensitiveGame E A B) (hc : IsNonnegCost G) :
    ∀ {k m : ℕ}, k ≤ m → ∀ i : E,
      shapleyOpIter G k (oneVec E) i ≤ shapleyOpIter G m (oneVec E) i := by
  intro k m hkm i
  induction hkm with
  | refl => exact le_rfl
  | step h ih => exact ih.trans (shapleyOpIter_oneVec_mono hc _ i)

section Theorem31Convergence

variable [Finite A] [Finite B]
  [MeasurableSpace E] [MeasurableSingletonClass E]
  [MeasurableSpace A] [MeasurableSingletonClass A]
  [MeasurableSpace B] [MeasurableSingletonClass B]

private lemma exists_backward_markov_bellman_eq (G : RiskSensitiveGame E A B) (m : ℕ) :
    ∃ (π_hat : MarkovPolicy1 G) (σ_hat : MarkovPolicy2 G),
      ∀ (n : ℕ), n ≤ 2 ^ m → ∀ (i : E),
        shapleyOpIter G (2 ^ m) (oneVec E) i =
          ∫ ω, Real.exp (G.theta * cumCost G n ω) *
            shapleyOpIter G (2 ^ m - n) (oneVec E) (stateAt n ω)
            ∂(pathLaw G i π_hat.toPolicy1 σ_hat.toPolicy2) := by
  let target : ℕ → (E → ℝ) := fun t ↦
    if t < 2 ^ m then shapleyOpIter G (2 ^ m - 1 - t) (oneVec E) else oneVec E
  choose φ_t ψ_t hsel_t using fun t : ℕ ↦ exists_isMinimaxSelector G (target t)
  let π_hat : MarkovPolicy1 G :=
    { kernel := fun t ↦ (φ_t t).kernel, isProbDistOn := fun t ↦ (φ_t t).isProbDistOn }
  let σ_hat : MarkovPolicy2 G :=
    { kernel := fun t ↦ (ψ_t t).kernel, isProbDistOn := fun t ↦ (ψ_t t).isProbDistOn }
  refine ⟨π_hat, σ_hat, fun n hn i ↦ ?_⟩
  induction n with
  | zero =>
    simpa only [cumCost_zero, mul_zero, Real.exp_zero, one_mul, Nat.sub_zero] using
      (integral_stateAt_zero G i π_hat.toPolicy1 σ_hat.toPolicy2
        (shapleyOpIter G (2 ^ m) (oneVec E))).symm
  | succ k ih =>
    have hk_lt : k < 2 ^ m := Nat.lt_of_succ_le hn
    have hsub_eq : 2 ^ m - k = (2 ^ m - 1 - k) + 1 := by omega
    have htarget : target k = shapleyOpIter G (2 ^ m - (k + 1)) (oneVec E) := by
      have heq_idx : 2 ^ m - 1 - k = 2 ^ m - (k + 1) := by omega
      simp [target, hk_lt, heq_idx]
    have hstage : ∀ s : E, shapleyStageOp G (π_hat.kernel k s) (σ_hat.kernel k s)
        (shapleyOpIter G (2 ^ m - (k + 1)) (oneVec E)) s =
        shapleyOpIter G (2 ^ m - k) (oneVec E) s := fun s ↦ by
      have heq_idx : 2 ^ m - 1 - k = 2 ^ m - (k + 1) := by omega
      calc shapleyStageOp G (π_hat.kernel k s) (σ_hat.kernel k s)
              (shapleyOpIter G (2 ^ m - (k + 1)) (oneVec E)) s
          = shapleyStageOp G ((φ_t k).kernel s) ((ψ_t k).kernel s) (target k) s := by rw [htarget]
        _ = shapleyOp G (target k) s := (hsel_t k).shapleyStageOp_eq s
        _ = shapleyOpIter G ((2 ^ m - 1 - k) + 1) (oneVec E) s := by
              rw [htarget, heq_idx, shapleyOpIter_succ]
        _ = shapleyOpIter G (2 ^ m - k) (oneVec E) s := by rw [← hsub_eq]
    rw [ih (Nat.le_of_succ_le hn), integral_exp_cumCost_succ_mul_state]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [MarkovPolicy1.toPolicy1_kernel, MarkovPolicy2.toPolicy2_kernel, historyAt_snd,
      hstage]

lemma tendsto_lowerSeq [Nonempty E] {G : RiskSensitiveGame E A B}
    (hirr : IsIrreducibleGame G) (hc : IsNonnegCost G) :
    Tendsto (lowerSeq G) atTop (𝓝 (perronRoot G)) := by
  have hbdd : BddAbove (Set.range (lowerSeq G)) := ⟨upperSeq G 0, by
    rintro _ ⟨n, rfl⟩; exact (lowerSeq_le_perronRoot G n).trans (perronRoot_le_upperSeq G 0)⟩
  let zetaStar : ℝ := ⨆ n : ℕ, lowerSeq G n
  have hzeta_tend : Tendsto (lowerSeq G) atTop (𝓝 zetaStar) :=
    tendsto_atTop_ciSup (lowerSeq_monotone G) hbdd
  have hzeta_pos : 0 < zetaStar :=
    zero_lt_one.trans_le ((one_le_lowerSeq hc 0).trans (le_ciSup hbdd 0))
  have hzeta_le : zetaStar ≤ perronRoot G := le_of_tendsto_of_tendsto hzeta_tend
    (tendsto_upperSeq G) (Filter.Eventually.of_forall (lowerSeq_le_upperSeq G))
  suffices hge : perronRoot G ≤ zetaStar from (le_antisymm hzeta_le hge) ▸ hzeta_tend
  by_contra hlt; push Not at hlt
  let q : ℝ := (perronRoot G + zetaStar) / (2 * zetaStar)
  have hq_gt_one : 1 < q := by rw [one_lt_div (by linarith)]; linarith
  have hmid_lt : q * zetaStar < perronRoot G := by
    have hq_eq : q * zetaStar = (perronRoot G + zetaStar) / 2 := by
      dsimp [q]; field_simp [hzeta_pos.ne']
    linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_norm_shapleyOpIter_oneVec_rpow G).eventually (Ici_mem_nhds hmid_lt))
  have hγ_pos : 0 < irreducibilityCoeff G :=
    (isIrreducibleGame_iff_irreducibilityCoeff_pos G).mp hirr
  let cardE : ℕ := Fintype.card E
  have hcardE_pos : 0 < cardE := Fintype.card_pos
  have hcardE_real_pos : (0 : ℝ) < cardE := Nat.cast_pos.mpr hcardE_pos
  let Bnd : ℝ := 2 * (irreducibilityCoeff G)⁻¹ * (cardE : ℝ) * zetaStar ^ cardE
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt hq_gt_one).eventually (eventually_ge_atTop Bnd))
  let m : ℕ := cardE + max N (max R 1)
  let Nm : ℕ := 2 ^ m - cardE
  have hm_ge : m ≤ 2 ^ m := Nat.lt_two_pow_self.le
  have hNm_ge_N : N ≤ Nm := by omega
  have hNm_ge_R : R ≤ Nm := by omega
  have hNm_ge_one : 1 ≤ Nm := by omega
  have hNm_add : cardE + Nm = 2 ^ m := by omega
  obtain ⟨j_star, _, hj_star⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun j : E ↦ shapleyOpIter G Nm (oneVec E) j)
  have hL_Nm_ge : 2 * (irreducibilityCoeff G)⁻¹ * (cardE : ℝ) * zetaStar ^ (2 ^ m) ≤
      shapleyOpIter G Nm (oneVec E) j_star := by
    have hnorm_eq : ‖shapleyOpIter G Nm (oneVec E)‖ = shapleyOpIter G Nm (oneVec E) j_star := by
      rw [norm_eq_sup'_of_nonneg (shapleyOpIter_mem_nonnegFuncs G Nm (oneVec_mem_nonnegFuncs E)),
        hj_star]
    have hpow_ge : (q * zetaStar) ^ Nm ≤ shapleyOpIter G Nm (oneVec E) j_star := by
      have hNm_pos : (0 : ℝ) < Nm := Nat.cast_pos.mpr hNm_ge_one
      have h1 : (q * zetaStar) ^ ((Nm : ℕ) : ℝ) ≤
          (‖shapleyOpIter G Nm (oneVec E)‖ ^ ((1 : ℝ) / (Nm : ℝ))) ^ ((Nm : ℕ) : ℝ) :=
        Real.rpow_le_rpow (mul_nonneg (zero_le_one.trans hq_gt_one.le) hzeta_pos.le)
          (hN Nm hNm_ge_N) (Nat.cast_nonneg Nm)
      rw [Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
        one_div_mul_cancel hNm_pos.ne', Real.rpow_one, hnorm_eq] at h1
      exact h1
    calc 2 * (irreducibilityCoeff G)⁻¹ * (cardE : ℝ) * zetaStar ^ (2 ^ m)
        = Bnd * zetaStar ^ Nm := by dsimp [Bnd]; rw [← hNm_add, pow_add]; ring
      _ ≤ q ^ Nm * zetaStar ^ Nm :=
          mul_le_mul_of_nonneg_right (hR Nm hNm_ge_R) (pow_nonneg hzeta_pos.le Nm)
      _ = (q * zetaStar) ^ Nm := (mul_pow q zetaStar Nm).symm
      _ ≤ shapleyOpIter G Nm (oneVec E) j_star := hpow_ge
  obtain ⟨π_hat, σ_hat, hbellman⟩ := exists_backward_markov_bellman_eq G m
  have hpoint_ge : ∀ i : E, 2 * zetaStar ^ (2 ^ m) ≤ shapleyOpIter G (2 ^ m) (oneVec E) i := by
    intro i
    let μ := pathLaw G i π_hat.toPolicy1 σ_hat.toPolicy2
    have hret_ge : irreducibilityCoeff G ≤
        μ.real {ω | firstReturnTime j_star ω ≤ (cardE : ℕ∞)} :=
      irreducibilityCoeff_le_prob G i j_star π_hat.toPolicy1 σ_hat.toPolicy2
    have hunion : {ω : Trajectory E A B | firstReturnTime j_star ω ≤ (cardE : ℕ∞)} =
        ⋃ k ∈ Finset.Icc 1 cardE, {ω | stateAt k ω = j_star} := by
      ext ω; simp only [Set.mem_ofPred_eq, firstReturnTime_le_natCast_iff, Set.mem_iUnion,
        Finset.mem_Icc, exists_prop, and_assoc]
    rw [hunion] at hret_ge
    have hsum_ge : irreducibilityCoeff G ≤
        ∑ k ∈ Finset.Icc 1 cardE, μ.real {ω | stateAt k ω = j_star} :=
      hret_ge.trans (measureReal_biUnion_finset_le _ _)
    obtain ⟨k_i, hk_mem, hk_prob⟩ : ∃ k_i ∈ Finset.Icc 1 cardE,
        irreducibilityCoeff G / (cardE : ℝ) ≤ μ.real {ω | stateAt k_i ω = j_star} := by
      by_contra hno; push Not at hno
      have hlt_sum : ∑ k ∈ Finset.Icc 1 cardE, μ.real {ω | stateAt k ω = j_star} <
          ∑ _k ∈ Finset.Icc 1 cardE, irreducibilityCoeff G / (cardE : ℝ) :=
        Finset.sum_lt_sum_of_nonempty ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hcardE_pos⟩⟩ hno
      have hcard_icc : (Finset.Icc 1 cardE).card = cardE := by simp
      rw [Finset.sum_const, hcard_icc, nsmul_eq_mul,
        mul_div_cancel₀ _ hcardE_real_pos.ne'] at hlt_sum
      linarith
    obtain ⟨hk1, hk_card⟩ := Finset.mem_Icc.mp hk_mem
    have hk_le_pow : k_i ≤ 2 ^ m := hk_card.trans (by omega)
    let S : Set (Trajectory E A B) := {ω | stateAt k_i ω = j_star}
    let val_j : ℝ := shapleyOpIter G (2 ^ m - k_i) (oneVec E) j_star
    have hae_le : S.indicator (fun _ ↦ val_j) ≤ᵐ[μ] fun ω ↦ Real.exp (G.theta * cumCost G k_i ω) *
        shapleyOpIter G (2 ^ m - k_i) (oneVec E) (stateAt k_i ω) := by
      filter_upwards [ae_cumCost_bounds G i π_hat.toPolicy1 σ_hat.toPolicy2 k_i] with ω hω
      by_cases hS : ω ∈ S
      · simp only [S, Set.mem_ofPred_eq] at hS
        rw [Set.indicator_of_mem hS]
        have hexp_ge : 1 ≤ Real.exp (G.theta * cumCost G k_i ω) := Real.one_le_exp (mul_nonneg
          G.theta_pos.le ((mul_nonneg (Nat.cast_nonneg k_i)
            (minCost_nonneg_of_isNonnegCost hc)).trans hω.1))
        dsimp only [val_j]; rw [hS]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hexp_ge
          (shapleyOpIter_mem_nonnegFuncs G (2 ^ m - k_i) (oneVec_mem_nonnegFuncs E) j_star)
      · rw [Set.indicator_of_notMem hS]
        exact mul_nonneg (Real.exp_pos _).le
          (shapleyOpIter_mem_nonnegFuncs G (2 ^ m - k_i) (oneVec_mem_nonnegFuncs E) _)
    have hint_le : μ.real S * val_j ≤ shapleyOpIter G (2 ^ m) (oneVec E) i := by
      rw [hbellman k_i hk_le_pow i]
      calc μ.real S * val_j = ∫ ω, S.indicator (fun _ ↦ val_j) ω ∂μ := by
            rw [integral_indicator_const _ (measurableSet_stateAt_eq k_i j_star), smul_eq_mul]
        _ ≤ ∫ ω, Real.exp (G.theta * cumCost G k_i ω) *
              shapleyOpIter G (2 ^ m - k_i) (oneVec E) (stateAt k_i ω) ∂μ :=
            integral_mono_ae
              ((integrable_const val_j).indicator (measurableSet_stateAt_eq k_i j_star))
              (integrable_exp_cumCost_mul_state G i π_hat.toPolicy1 σ_hat.toPolicy2 k_i _) hae_le
    calc 2 * zetaStar ^ (2 ^ m)
        = (irreducibilityCoeff G / (cardE : ℝ)) *
            (2 * (irreducibilityCoeff G)⁻¹ * (cardE : ℝ) * zetaStar ^ (2 ^ m)) := by
          field_simp [hγ_pos.ne', hcardE_real_pos.ne']
      _ ≤ μ.real S * val_j := mul_le_mul hk_prob
          (hL_Nm_ge.trans (shapleyOpIter_oneVec_le_of_le G hc (by omega) j_star))
          (by positivity) measureReal_nonneg
      _ ≤ shapleyOpIter G (2 ^ m) (oneVec E) i := hint_le
  have hinf_ge : 2 * zetaStar ^ (2 ^ m) ≤
      Finset.univ.inf' Finset.univ_nonempty (fun i : E ↦ shapleyOpIter G (2 ^ m) (oneVec E) i) :=
    Finset.le_inf' _ _ fun i _ ↦ hpoint_ge i
  have hpow2_pos : (0 : ℝ) < (2 ^ m : ℕ) := by positivity
  have hzeta_m_gt : zetaStar < lowerSeq G m := by
    have h2_gt : 1 < (2 : ℝ) ^ ((1 : ℝ) / ((2 ^ m : ℕ) : ℝ)) :=
      Real.one_lt_rpow one_lt_two (by positivity)
    calc zetaStar = 1 * zetaStar := (one_mul _).symm
      _ < (2 : ℝ) ^ ((1 : ℝ) / ((2 ^ m : ℕ) : ℝ)) * zetaStar :=
          mul_lt_mul_of_pos_right h2_gt hzeta_pos
      _ = (2 : ℝ) ^ ((1 : ℝ) / ((2 ^ m : ℕ) : ℝ)) *
            (zetaStar ^ ((2 ^ m : ℕ) : ℝ)) ^ ((1 : ℝ) / ((2 ^ m : ℕ) : ℝ)) := by
          rw [← Real.rpow_mul hzeta_pos.le, mul_one_div_cancel hpow2_pos.ne', Real.rpow_one]
      _ = (2 * zetaStar ^ (2 ^ m)) ^ ((1 : ℝ) / ((2 ^ m : ℕ) : ℝ)) := by
          rw [← Real.mul_rpow zero_le_two (Real.rpow_nonneg hzeta_pos.le _), Real.rpow_natCast]
      _ ≤ lowerSeq G m := by
          rw [lowerSeq_def]; simpa only [Nat.cast_pow, Nat.cast_ofNat] using
            Real.rpow_le_rpow (by positivity) hinf_ge (by positivity)
  exact not_lt_of_ge (le_ciSup hbdd m) hzeta_m_gt

/-- **Theorem 3.1(b)** (convergence): $\lim_{n \to \infty} \theta^{-1}\ln \zeta_n =
\theta^{-1}\ln \lambda_*$. -/
theorem tendsto_lowerValueApprox [Nonempty E] {G : RiskSensitiveGame E A B}
    (hirr : IsIrreducibleGame G) (hc : IsNonnegCost G) :
    Tendsto (fun n ↦ G.theta⁻¹ * Real.log (lowerSeq G n)) atTop
      (𝓝 (G.theta⁻¹ * Real.log (perronRoot G))) := by
  have hperron_ne : perronRoot G ≠ 0 := (zero_lt_one.trans_le (one_le_perronRoot hc)).ne'
  exact ((Real.continuousAt_log hperron_ne).tendsto.comp
    (tendsto_lowerSeq hirr hc)).const_mul G.theta⁻¹

/-- **Theorem 3.1(c)** (ratio stopping criterion): for any $\varepsilon > 0$, there exists
$n \ge 1$ such that $\lambda_n / \zeta_n \le e^{\theta \varepsilon}$. -/
theorem exists_upperSeq_div_lowerSeq_le [Nonempty E] {G : RiskSensitiveGame E A B}
    (hirr : IsIrreducibleGame G) (hc : IsNonnegCost G) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 1 ≤ n ∧ upperSeq G n / lowerSeq G n ≤ Real.exp (G.theta * ε) := by
  have hperron_ne : perronRoot G ≠ 0 := (zero_lt_one.trans_le (one_le_perronRoot hc)).ne'
  have hratio_tend : Tendsto (fun n : ℕ ↦ upperSeq G n / lowerSeq G n) atTop (𝓝 1) := by
    have h := (tendsto_upperSeq G).div (tendsto_lowerSeq hirr hc) hperron_ne
    rw [div_self hperron_ne] at h; exact h
  have hexp_gt : 1 < Real.exp (G.theta * ε) := Real.one_lt_exp_iff.mpr (mul_pos G.theta_pos hε)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hratio_tend.eventually (Iic_mem_nhds hexp_gt))
  exact ⟨max N 1, le_max_right N 1, hN (max N 1) (le_max_left N 1)⟩

/-- **Theorem 3.1(c)** ($\varepsilon$-value approximation): whenever
$\lambda_n / \zeta_n \le e^{\theta \varepsilon}$, $\theta^{-1}\ln \lambda_n$ approximates the
game value $J^*(i) = \theta^{-1}\ln \lambda_*$ within $[0, \varepsilon]$ at every state. -/
theorem isEpsValueApprox_of_upperSeq_div_lowerSeq_le [Nonempty E]
    {G : RiskSensitiveGame E A B} (hirr : IsIrreducibleGame G) (hc : IsNonnegCost G)
    {ε : ℝ} (hε : 0 ≤ ε) {n : ℕ}
    (hratio : upperSeq G n / lowerSeq G n ≤ Real.exp (G.theta * ε)) :
    0 ≤ G.theta⁻¹ * Real.log (upperSeq G n) - (G.theta⁻¹ * Real.log (perronRoot G)) ∧
    G.theta⁻¹ * Real.log (upperSeq G n) - (G.theta⁻¹ * Real.log (perronRoot G)) ≤ ε ∧
    IsEpsValueApprox G ε (G.theta⁻¹ * Real.log (upperSeq G n)) := by
  have _ := hε
  obtain ⟨_, hgv, _⟩ := pro_value_gameValue_and_saddle hirr hc
  have hlow_pos : 0 < lowerSeq G n := zero_lt_one.trans_le (one_le_lowerSeq hc n)
  have hperron_pos : 0 < perronRoot G := zero_lt_one.trans_le (one_le_perronRoot hc)
  have hup_pos : 0 < upperSeq G n := hperron_pos.trans_le (perronRoot_le_upperSeq G n)
  have hlog_perron_le_up : Real.log (perronRoot G) ≤ Real.log (upperSeq G n) :=
    (Real.log_le_log_iff hperron_pos hup_pos).mpr (perronRoot_le_upperSeq G n)
  have hlog_low_le_perron : Real.log (lowerSeq G n) ≤ Real.log (perronRoot G) :=
    (Real.log_le_log_iff hlow_pos hperron_pos).mpr (lowerSeq_le_perronRoot G n)
  have hdiff_nonneg :
      0 ≤ G.theta⁻¹ * Real.log (upperSeq G n) - (G.theta⁻¹ * Real.log (perronRoot G)) := by
    rw [← mul_sub]
    exact mul_nonneg (inv_nonneg.mpr G.theta_pos.le) (sub_nonneg.mpr hlog_perron_le_up)
  have hlog_ratio : Real.log (upperSeq G n) - Real.log (lowerSeq G n) ≤ G.theta * ε := by
    rw [← Real.log_div hup_pos.ne' hlow_pos.ne']
    exact (Real.log_le_log (div_pos hup_pos hlow_pos) hratio).trans_eq (Real.log_exp _)
  have hdiff_le :
      G.theta⁻¹ * Real.log (upperSeq G n) - (G.theta⁻¹ * Real.log (perronRoot G)) ≤ ε := by
    rw [← mul_sub]
    calc G.theta⁻¹ * (Real.log (upperSeq G n) - Real.log (perronRoot G))
        ≤ G.theta⁻¹ * (Real.log (upperSeq G n) - Real.log (lowerSeq G n)) :=
          mul_le_mul_of_nonneg_left (sub_le_sub_left hlog_low_le_perron _)
            (inv_nonneg.mpr G.theta_pos.le)
      _ ≤ G.theta⁻¹ * (G.theta * ε) :=
          mul_le_mul_of_nonneg_left hlog_ratio (inv_nonneg.mpr G.theta_pos.le)
      _ = ε := inv_mul_cancel_left₀ G.theta_ne_zero ε
  refine ⟨hdiff_nonneg, hdiff_le, ?_⟩
  rw [isEpsValueApprox_iff_forall]; intro i
  rw [hgv i, abs_sub_comm, abs_of_nonneg hdiff_nonneg]; exact hdiff_le

end Theorem31Convergence

end Theorem31

/-! ### Algorithm 1: Iterative $\varepsilon$-approximation of the game value -/

section Algorithm1

/-- Sequence of iterates $h_n$ generated by Algorithm 1:
$h_0 = \mathcal{L}\mathbf{1}$ and $h_n = \mathcal{L}^{2^{n-1}} h_{n-1}$ for $n \ge 1$. -/
noncomputable def algo1Iter (G : RiskSensitiveGame E A B) : ℕ → (E → ℝ)
  | 0 => shapleyOp G (oneVec E)
  | n + 1 => shapleyOpIter G (2 ^ n) (algo1Iter G n)

lemma algo1Iter_zero (G : RiskSensitiveGame E A B) :
    algo1Iter G 0 = shapleyOp G (oneVec E) := by
  unfold algo1Iter; rfl

lemma algo1Iter_succ (G : RiskSensitiveGame E A B) (n : ℕ) :
    algo1Iter G (n + 1) = shapleyOpIter G (2 ^ n) (algo1Iter G n) := by
  rw [algo1Iter.eq_2]

/-- Closed-form power representation $h_n = \mathcal{L}^{2^n}\mathbf{1}$ of the Algorithm 1
iterates. -/
theorem algo1Iter_eq (G : RiskSensitiveGame E A B) (n : ℕ) :
    algo1Iter G n = shapleyOpIter G (2 ^ n) (oneVec E) := by
  induction n with
  | zero =>
    change algo1Iter G 0 = shapleyOpIter G (0 + 1) (oneVec E)
    rw [algo1Iter_zero, shapleyOpIter_succ, shapleyOpIter_zero]
  | succ n ih =>
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    rw [algo1Iter_succ, ih, ← shapleyOpIter_add, ← hpow]

/-- Stopping iteration $n_\varepsilon \ge 1$ selected by Step 3 of Algorithm 1. -/
noncomputable def algo1StopStep [Nonempty E] (G : RiskSensitiveGame E A B) (ε : ℝ) : ℕ := by
  classical
  exact if h : ∃ n : ℕ, 1 ≤ n ∧ upperSeq G n / lowerSeq G n ≤ Real.exp (G.theta * ε) then
    Nat.find h
  else 1

lemma algo1StopStep_def [Nonempty E] (G : RiskSensitiveGame E A B) (ε : ℝ) :
    algo1StopStep G ε = by
      classical
      exact if h : ∃ n : ℕ, 1 ≤ n ∧ upperSeq G n / lowerSeq G n ≤ Real.exp (G.theta * ε) then
        Nat.find h
      else 1 := by
  unfold algo1StopStep; rfl

/-- Approximate game value $\widetilde{\rho} = \theta^{-1}\ln \lambda_{n_\varepsilon}$ output
by Step 4 of Algorithm 1. -/
noncomputable def algo1Value [Nonempty E] (G : RiskSensitiveGame E A B) (ε : ℝ) : ℝ :=
  G.theta⁻¹ * Real.log (upperSeq G (algo1StopStep G ε))

lemma algo1Value_def [Nonempty E] (G : RiskSensitiveGame E A B) (ε : ℝ) :
    algo1Value G ε = G.theta⁻¹ * Real.log (upperSeq G (algo1StopStep G ε)) := by
  unfold algo1Value; rfl

section Algorithm1Verification

variable [Finite A] [Finite B]
  [MeasurableSpace E] [MeasurableSingletonClass E]
  [MeasurableSpace A] [MeasurableSingletonClass A]
  [MeasurableSpace B] [MeasurableSingletonClass B]

/-- Finite termination and $\varepsilon$-approximation guarantee for Algorithm 1. -/
theorem algo1Value_spec [Nonempty E] {G : RiskSensitiveGame E A B}
    (hirr : IsIrreducibleGame G) (hc : IsNonnegCost G) {ε : ℝ} (hε : 0 < ε) :
    1 ≤ algo1StopStep G ε ∧
    (∀ i : E, 0 ≤ algo1Value G ε - gameValue G i ∧ algo1Value G ε - gameValue G i ≤ ε) ∧
    IsEpsValueApprox G ε (algo1Value G ε) := by
  classical
  have hex := exists_upperSeq_div_lowerSeq_le hirr hc hε
  have hstop_eq : algo1StopStep G ε = Nat.find hex := by
    rw [algo1StopStep_def]; split_ifs; rfl
  obtain ⟨h1, hratio⟩ := hstop_eq ▸ Nat.find_spec hex
  obtain ⟨_, hgv, _⟩ := pro_value_gameValue_and_saddle hirr hc
  obtain ⟨hdiff_nonneg, hdiff_le, happrox⟩ :=
    isEpsValueApprox_of_upperSeq_div_lowerSeq_le hirr hc hε.le hratio
  refine ⟨h1, fun i ↦ ?_, happrox⟩
  rw [algo1Value_def, hgv i]; exact ⟨hdiff_nonneg, hdiff_le⟩

end Algorithm1Verification

end Algorithm1

end SaddleVerification

end Papers.arxiv_2505_04546
