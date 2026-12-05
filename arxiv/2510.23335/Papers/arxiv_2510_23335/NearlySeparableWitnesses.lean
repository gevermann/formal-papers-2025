module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhairya Kantawala, "Epsilon-Optimal
   Policies for Average-Cost Separable MDPs with Perturbations", arXiv:2510.23335 (v1),
   https://arxiv.org/abs/2510.23335v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_23335.NearlySeparable

/-!
# Witness, Coupled Benchmark, and Sharpness for Nearly Separable MDPs

This module provides concrete MDP instantiations for the nearly separable perturbation theory in
`NearlySeparable`, proved under standard Lean axioms:

1. **MDP sign-discrepancy witness**: lifting the two-state transition perturbation witness from
   `MarkovPerturbation` to a genuine `Fin 2 × Fin 2` nearly separable MDP (`errataMDP_P_A`,
   `errataMDP_Q`) satisfying all standing model assumptions, verifying both the positive
   first-order expansion `stationary_errataMDP_perturbed_eq` and the failure of an
   $\mathcal{O}(\varepsilon^2)$ bound for the negated linear term
   (`not_exists_sq_bound_neg_errataMDP`).
2. **Coupled `Fin 3 × Fin 2` benchmark**: instantiating `nearlySeparable_epsilon_optimal` on a
   genuinely coupled 3-state, 2-action nearly separable MDP (`coupledBenchR_S`, `coupledBenchR_A`,
   `coupledBenchP_A`, `coupledBenchR_pert`, `coupledBenchQ`, `coupledBench_epsilon_optimal`).
3. **Sharpness of uniform reward boundedness**: proving necessity of uniform boundedness of
   `r_ε` in `nearlySeparable_epsilon_optimal_family`
   (`not_nearlySeparable_epsilon_optimal_family_without_bounded_reward`).

## Main declarations

* `Papers.arxiv_2510_23335.errataMDP_P_A`, `Papers.arxiv_2510_23335.errataMDP_Q`,
  `Papers.arxiv_2510_23335.isUnichainMDP_errataMDP`,
  `Papers.arxiv_2510_23335.stationary_errataMDP_perturbed_eq`,
  `Papers.arxiv_2510_23335.not_exists_sq_bound_neg_errataMDP`
* `Papers.arxiv_2510_23335.coupledBenchR_S`, `Papers.arxiv_2510_23335.coupledBenchR_A`,
  `Papers.arxiv_2510_23335.coupledBenchP_A`, `Papers.arxiv_2510_23335.coupledBenchR_pert`,
  `Papers.arxiv_2510_23335.coupledBenchQ`,
  `Papers.arxiv_2510_23335.coupledBench_epsilon_optimal`
* `Papers.arxiv_2510_23335.not_nearlySeparable_epsilon_optimal_family_without_bounded_reward`
-/

@[expose] public section

namespace Papers.arxiv_2510_23335

private lemma stationary_congr_matrix {S : Type*} [Fintype S] [DecidableEq S]
    {P₁ P₂ : Matrix S S ℝ} (heq : P₁ = P₂) (h₁ : P₁.IsUnichain) (h₂ : P₂.IsUnichain) :
    h₁.stationary = h₂.stationary := by cases heq; rfl

private lemma stationaryFirstOrderCorrection_congr_matrix {S : Type*} [Fintype S] [DecidableEq S]
    {P₁ P₂ Q₁ Q₂ : Matrix S S ℝ} (hP : P₁ = P₂) (hQ : Q₁ = Q₂)
    (h₁ : P₁.IsUnichain) (h₂ : P₂.IsUnichain) :
    stationaryFirstOrderCorrection h₁ Q₁ = stationaryFirstOrderCorrection h₂ Q₂ := by
  cases hP; cases hQ; rfl

section SignDiscrepancyMDP

/-- Two-state, two-action baseline distribution `errataMDP_P_A a s' = 1 / 2`. -/
noncomputable def errataMDP_P_A : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ (1 / 2 : ℝ)

/-- Definitional formula for `errataMDP_P_A`. -/
lemma errataMDP_P_A_def : errataMDP_P_A = fun _ _ : Fin 2 ↦ (1 / 2 : ℝ) := rfl

/-- Pointwise evaluation of `errataMDP_P_A`. -/
@[simp, grind =]
lemma errataMDP_P_A_apply (a s' : Fin 2) : errataMDP_P_A a s' = (1 / 2 : ℝ) := rfl

/-- Zero-sum two-state, two-action perturbation `errataMDP_Q s a = (-1, 1)`. -/
def errataMDP_Q : Fin 2 → Fin 2 → Fin 2 → ℝ :=
  fun _ _ s' ↦ if s' = 0 then (-1 : ℝ) else 1

/-- Definitional formula for `errataMDP_Q`. -/
lemma errataMDP_Q_def :
    errataMDP_Q = fun _ _ (s' : Fin 2) ↦ if s' = 0 then (-1 : ℝ) else 1 := rfl

/-- Pointwise evaluation of `errataMDP_Q`. -/
@[simp, grind =]
lemma errataMDP_Q_apply (s a s' : Fin 2) :
    errataMDP_Q s a s' = if s' = 0 then (-1 : ℝ) else 1 := rfl

/-- Every action slice of `errataMDP_P_A` is a probability distribution on `Fin 2`. -/
theorem isProbDist_errataMDP_P_A (a : Fin 2) :
    ProbabilityTheory.IsProbDist (errataMDP_P_A a) :=
  ProbabilityTheory.isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, by norm_num [Fin.sum_univ_two]⟩

/-- Each action matrix `separableActionMatrix errataMDP_P_A a` equals `errataBaseMatrix`. -/
theorem separableActionMatrix_errataMDP_P_A (a : Fin 2) :
    separableActionMatrix errataMDP_P_A a = errataBaseMatrix := by ext i j; simp

/-- Every action matrix induced by `errataMDP_P_A` is irreducible. -/
theorem isIrreducible_errataMDP_P_A (a : Fin 2) :
    (separableActionMatrix errataMDP_P_A a).IsIrreducible := by
  rw [separableActionMatrix_errataMDP_P_A]; exact isIrreducible_errataBaseMatrix

/-- Every `(s, a)` slice of `errataMDP_Q` sums to zero. -/
theorem rowSum_errataMDP_Q (s a : Fin 2) :
    ∑ s' : Fin 2, errataMDP_Q s a s' = 0 := by norm_num [Fin.sum_univ_two]

/-- Under `separableKernel errataMDP_P_A`, every deterministic policy induces
`errataBaseMatrix`. -/
theorem policyTransitionMatrix_separable_errataMDP (d : Fin 2 → Fin 2) :
    policyTransitionMatrix (separableKernel errataMDP_P_A) d = errataBaseMatrix := by
  ext i j; simp

/-- Under `errataMDP_Q`, every deterministic policy induces `errataPerturbMatrix`. -/
theorem policyPerturbMatrix_errataMDP (d : Fin 2 → Fin 2) :
    policyPerturbMatrix errataMDP_Q d = errataPerturbMatrix := by ext i j; simp

/-- Under `perturbedKernel errataMDP_P_A errataMDP_Q ε`, every deterministic policy induces
`errataBaseMatrix + ε • errataPerturbMatrix`. -/
theorem policyTransitionMatrix_perturbed_errataMDP (ε : ℝ) (d : Fin 2 → Fin 2) :
    policyTransitionMatrix (perturbedKernel errataMDP_P_A errataMDP_Q ε) d =
      errataBaseMatrix + ε • errataPerturbMatrix := by
  rw [policyTransitionMatrix_perturbedKernel, policyTransitionMatrix_separable_errataMDP,
    policyPerturbMatrix_errataMDP]

/-- For every $\varepsilon \in [0, 1 / 2)$, `perturbedKernel errataMDP_P_A errataMDP_Q ε` is a
valid unichain MDP kernel and every deterministic policy induces an irreducible chain. -/
theorem isUnichainMDP_errataMDP {ε : ℝ} (hε : ε ∈ Set.Ico (0 : ℝ) (1 / 2)) :
    ProbabilityTheory.IsUnichainMDP (perturbedKernel errataMDP_P_A errataMDP_Q ε) ∧
      ∀ d : Fin 2 → Fin 2,
        (policyTransitionMatrix (perturbedKernel errataMDP_P_A errataMDP_Q ε) d).IsIrreducible := by
  have hchain := errataPerturbed_pos_stochastic_irreducible_unichain hε
  have hK : ProbabilityTheory.IsMDPTransitionKernel
      (perturbedKernel errataMDP_P_A errataMDP_Q ε) := by
    rw [ProbabilityTheory.isMDPTransitionKernel_iff]
    refine fun a ↦ ⟨fun s s' ↦ ?_, fun s ↦ ?_⟩
    · have hp := hchain.1 s s'
      simpa [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using hp.le
    · norm_num [Fin.sum_univ_two]; ring
  refine ⟨⟨hK, fun d ↦ ?_⟩, fun d ↦ ?_⟩
  · change (policyTransitionMatrix (perturbedKernel errataMDP_P_A errataMDP_Q ε) d).IsUnichain
    rw [policyTransitionMatrix_perturbed_errataMDP]; exact hchain.2.2.2.2
  · rw [policyTransitionMatrix_perturbed_errataMDP]; exact hchain.2.2.2.1

/-- Positive first-order stationary expansion on `(errataMDP_P_A, errataMDP_Q)`. -/
theorem stationary_errataMDP_perturbed_eq (d : Fin 2 → Fin 2) {ε : ℝ}
    (hε : ε ∈ Set.Ico (0 : ℝ) (1 / 2)) :
    let hU₀ := isUnichainMDP_separableKernel isProbDist_errataMDP_P_A isIrreducible_errataMDP_P_A
    let hUε := (isUnichainMDP_errataMDP hε).1
    let hPd₀ := hU₀.isUnichain_deterministic d
    let hPdε := hUε.isUnichain_deterministic d
    hPdε.stationary =
      hPd₀.stationary +
        ε • stationaryFirstOrderCorrection hPd₀ (policyPerturbMatrix errataMDP_Q d) := by
  dsimp only
  let hU₀ := isUnichainMDP_separableKernel isProbDist_errataMDP_P_A isIrreducible_errataMDP_P_A
  let hUε := (isUnichainMDP_errataMDP hε).1
  let hPd₀ : (policyTransitionMatrix (separableKernel errataMDP_P_A) d).IsUnichain :=
    hU₀.isUnichain_deterministic d
  let hPdε : (policyTransitionMatrix (perturbedKernel errataMDP_P_A errataMDP_Q ε) d).IsUnichain :=
    hUε.isUnichain_deterministic d
  have hstε := stationary_congr_matrix (policyTransitionMatrix_perturbed_errataMDP ε d) hPdε
    (errataPerturbed_pos_stochastic_irreducible_unichain hε).2.2.2.2
  have hst₀ := stationary_congr_matrix (policyTransitionMatrix_separable_errataMDP d) hPd₀
    isUnichain_errataBaseMatrix
  have hcorr := stationaryFirstOrderCorrection_congr_matrix
    (policyTransitionMatrix_separable_errataMDP d) (policyPerturbMatrix_errataMDP d)
    hPd₀ isUnichain_errataBaseMatrix
  change hPdε.stationary =
    hPd₀.stationary + ε • stationaryFirstOrderCorrection hPd₀ (policyPerturbMatrix errataMDP_Q d)
  rw [hstε, hst₀, hcorr]; exact stationary_errataPerturbed_eq hε

/-- MDP-level verification that the negated first-order vector
$-\pi_d^0 Q_d (I - P_d^0)^\#$ cannot satisfy an $\mathcal{O}(\varepsilon^2)$ remainder bound on
`(errataMDP_P_A, errataMDP_Q)`. -/
theorem not_exists_sq_bound_neg_errataMDP (d : Fin 2 → Fin 2) :
    let hU₀ := isUnichainMDP_separableKernel isProbDist_errataMDP_P_A isIrreducible_errataMDP_P_A
    let hPd₀ := hU₀.isUnichain_deterministic d
    let negPi1 := -stationaryFirstOrderCorrection hPd₀ (policyPerturbMatrix errataMDP_Q d)
    ¬ ∃ (K : ℝ) (δ : ℝ), 0 < δ ∧
      ∀ (ε : ℝ) (hε : ε ∈ Set.Ioo (0 : ℝ) (min δ (1 / 2))),
        let hUε := (isUnichainMDP_errataMDP
          ⟨hε.1.le, hε.2.trans_le (min_le_right δ (1 / 2))⟩).1
        Matrix.l1VecNorm
          ((hUε.isUnichain_deterministic d).stationary - (hPd₀.stationary + ε • negPi1)) ≤
          K * ε ^ 2 := by
  dsimp only
  let hU₀ := isUnichainMDP_separableKernel isProbDist_errataMDP_P_A isIrreducible_errataMDP_P_A
  let hPd₀ : (policyTransitionMatrix (separableKernel errataMDP_P_A) d).IsUnichain :=
    hU₀.isUnichain_deterministic d
  rintro ⟨K, δ, hδ, hbound⟩
  refine not_exists_sq_bound_neg_stationaryFirstOrderCorrection ⟨K, δ, hδ, fun ε hε ↦ ?_⟩
  dsimp only
  have hε_ico : ε ∈ Set.Ico (0 : ℝ) (1 / 2) :=
    ⟨hε.1.le, hε.2.trans_le (min_le_right δ (1 / 2))⟩
  let hPdε : (policyTransitionMatrix (perturbedKernel errataMDP_P_A errataMDP_Q ε) d).IsUnichain :=
    (isUnichainMDP_errataMDP hε_ico).1.isUnichain_deterministic d
  have hstε := stationary_congr_matrix (policyTransitionMatrix_perturbed_errataMDP ε d) hPdε
    (errataPerturbed_pos_stochastic_irreducible_unichain hε_ico).2.2.2.2
  have hst₀ := stationary_congr_matrix (policyTransitionMatrix_separable_errataMDP d) hPd₀
    isUnichain_errataBaseMatrix
  have hcorr := stationaryFirstOrderCorrection_congr_matrix
    (policyTransitionMatrix_separable_errataMDP d) (policyPerturbMatrix_errataMDP d)
    hPd₀ isUnichain_errataBaseMatrix
  have hle : Matrix.l1VecNorm (hPdε.stationary - (hPd₀.stationary +
      ε • -stationaryFirstOrderCorrection hPd₀ (policyPerturbMatrix errataMDP_Q d))) ≤
      K * ε ^ 2 := hbound ε hε
  rwa [hstε, hst₀, hcorr] at hle

end SignDiscrepancyMDP

section CoupledBenchmarkAndSharpness

/-- Baseline state reward $(2, 5, -1)$ on `Fin 3` for the coupled `Fin 3 × Fin 2` benchmark. -/
def coupledBenchR_S : Fin 3 → ℝ := benchmarkStateReward

/-- Baseline action reward $(1, 0)$ on `Fin 2` for the coupled `Fin 3 × Fin 2` benchmark. -/
def coupledBenchR_A : Fin 2 → ℝ := benchmarkActionReward

/-- Baseline action transition distributions on `Fin 2 → Fin 3 → ℝ` for the coupled benchmark. -/
noncomputable def coupledBenchP_A : Fin 2 → Fin 3 → ℝ := benchmarkActionDist

/-- Coupled non-additive reward perturbation on `Fin 3 × Fin 2`. -/
def coupledBenchR_pert : Fin 3 → Fin 2 → ℝ
  | 0, 0 => 1  | 0, 1 => -1
  | 1, 0 => -2 | 1, 1 => 3
  | 2, 0 => 0  | 2, 1 => 2

/-- Coupled zero-row-sum transition perturbation on `Fin 3 × Fin 2 × Fin 3` exhibiting genuine
dependence on both current state and chosen action. -/
def coupledBenchQ : Fin 3 → Fin 2 → Fin 3 → ℝ
  | 0, 0, 0 => -1 | 0, 0, 1 => 1  | 0, 0, 2 => 0
  | 0, 1, 0 => 1  | 0, 1, 1 => -2 | 0, 1, 2 => 1
  | 1, 0, 0 => 0  | 1, 0, 1 => -1 | 1, 0, 2 => 1
  | 1, 1, 0 => -1 | 1, 1, 1 => 0  | 1, 1, 2 => 1
  | 2, 0, 0 => 1  | 2, 0, 1 => 0  | 2, 0, 2 => -1
  | 2, 1, 0 => 0  | 2, 1, 1 => 1  | 2, 1, 2 => -1

/-- `coupledBenchP_A` assigns a probability distribution on `Fin 3` to every action in `Fin 2`. -/
theorem isProbDist_coupledBenchP_A (a : Fin 2) :
    ProbabilityTheory.IsProbDist (coupledBenchP_A a) := isProbDist_benchmarkActionDist a

/-- Every action matrix induced by `coupledBenchP_A` is irreducible on `Fin 3`. -/
theorem isIrreducible_coupledBenchP_A (a : Fin 2) :
    (separableActionMatrix coupledBenchP_A a).IsIrreducible := isIrreducible_benchmarkActionDist a

/-- Every `(s, a)` slice of `coupledBenchQ` sums to zero across next states in `Fin 3`. -/
theorem rowSum_coupledBenchQ (s : Fin 3) (a : Fin 2) :
    ∑ s' : Fin 3, coupledBenchQ s a s' = 0 := by
  fin_cases s <;> fin_cases a <;> norm_num [Fin.sum_univ_three, coupledBenchQ]

/-- `coupledBenchQ` depends nontrivially on both the state $s$ and the action $a$, and
`coupledBenchR_pert` has nonzero non-additive state-action interaction. -/
theorem coupledBench_nontrivial_coupling :
    (∃ (s₁ s₂ : Fin 3) (a : Fin 2) (s' : Fin 3), coupledBenchQ s₁ a s' ≠ coupledBenchQ s₂ a s') ∧
      (∃ (s : Fin 3) (a₁ a₂ : Fin 2) (s' : Fin 3), coupledBenchQ s a₁ s' ≠ coupledBenchQ s a₂ s') ∧
      coupledBenchR_pert 0 0 + coupledBenchR_pert 1 1 ≠
        coupledBenchR_pert 0 1 + coupledBenchR_pert 1 0 :=
  ⟨⟨0, 1, 0, 0, by norm_num [coupledBenchQ]⟩, ⟨0, 0, 1, 0, by norm_num [coupledBenchQ]⟩,
    by norm_num [coupledBenchR_pert]⟩

/-- Joint intended-domain instantiation on the coupled `Fin 3 × Fin 2` nearly separable MDP. -/
theorem coupledBench_epsilon_optimal :
    let π_star := separableOptimalPolicy coupledBenchR_S coupledBenchR_A coupledBenchP_A
    (∀ s : Fin 3, π_star s = 1) ∧
      ∃ C > 0, ∃ ε₀ > 0, ∀ ε : ℝ, 0 ≤ ε → ε < ε₀ →
        ∃ hUε : ProbabilityTheory.IsUnichainMDP
            (perturbedKernel coupledBenchP_A coupledBenchQ ε),
          (∀ d : Fin 3 → Fin 2,
            (policyTransitionMatrix
              (perturbedKernel coupledBenchP_A coupledBenchQ ε) d).IsIrreducible) ∧
          0 ≤ optimalAverageReward hUε
              (perturbedReward coupledBenchR_S coupledBenchR_A coupledBenchR_pert ε) -
            detPolicyAverageReward
              (perturbedReward coupledBenchR_S coupledBenchR_A coupledBenchR_pert ε)
              (hUε.isUnichain_deterministic π_star) ∧
          optimalAverageReward hUε
              (perturbedReward coupledBenchR_S coupledBenchR_A coupledBenchR_pert ε) -
            detPolicyAverageReward
              (perturbedReward coupledBenchR_S coupledBenchR_A coupledBenchR_pert ε)
              (hUε.isUnichain_deterministic π_star) ≤ C * ε :=
  ⟨fun s ↦
      (separableOptimalPolicy_apply _ _ _ s).trans benchmark_totallySeparable_verification.2.2.1,
    nearlySeparable_epsilon_optimal coupledBenchR_S coupledBenchR_A coupledBenchR_pert
      isProbDist_coupledBenchP_A isIrreducible_coupledBenchP_A rowSum_coupledBenchQ⟩

/-- Sharpness of uniform reward boundedness in `nearlySeparable_epsilon_optimal_family`. -/
theorem not_nearlySeparable_epsilon_optimal_family_without_bounded_reward :
    ∃ (r_S : Fin 2 → ℝ) (r_A : Fin 2 → ℝ) (P_A : Fin 2 → Fin 2 → ℝ)
      (r_ε : ℝ → Fin 2 → Fin 2 → ℝ) (Q_ε : ℝ → Fin 2 → Fin 2 → Fin 2 → ℝ),
      (∀ a, ProbabilityTheory.IsProbDist (P_A a)) ∧
      (∀ a, (separableActionMatrix P_A a).IsIrreducible) ∧
      (∀ ε, 0 ≤ ε → ∀ s a, ∑ s' : Fin 2, Q_ε ε s a s' = 0) ∧
      (∃ B_Q : ℝ, ∀ ε, 0 ≤ ε → ∀ s a s', |Q_ε ε s a s'| ≤ B_Q) ∧
      ¬ (let π_star := separableOptimalPolicy r_S r_A P_A
        ∃ C > 0, ∃ ε₀ > 0, ∀ ε : ℝ, 0 ≤ ε → ε < ε₀ →
          ∃ hUε : ProbabilityTheory.IsUnichainMDP (perturbedKernelFamily P_A Q_ε ε),
            0 ≤ optimalAverageReward hUε (perturbedRewardFamily r_S r_A r_ε ε) -
              detPolicyAverageReward (perturbedRewardFamily r_S r_A r_ε ε)
                (hUε.isUnichain_deterministic π_star) ∧
            optimalAverageReward hUε (perturbedRewardFamily r_S r_A r_ε ε) -
              detPolicyAverageReward (perturbedRewardFamily r_S r_A r_ε ε)
                (hUε.isUnichain_deterministic π_star) ≤ C * ε) := by
  let r_S : Fin 2 → ℝ := fun _ ↦ 0
  let r_A : Fin 2 → ℝ := fun a ↦ if a = 0 then 0 else 1
  let P_A : Fin 2 → Fin 2 → ℝ := errataMDP_P_A
  let r_ε : ℝ → Fin 2 → Fin 2 → ℝ := fun ε _ a ↦ if a = 0 then (if ε = 0 then 0 else 2 / ε) else 0
  let Q_ε : ℝ → Fin 2 → Fin 2 → Fin 2 → ℝ := fun _ _ _ _ ↦ 0
  refine ⟨r_S, r_A, P_A, r_ε, Q_ε, isProbDist_errataMDP_P_A, isIrreducible_errataMDP_P_A,
    fun _ _ _ _ ↦ by simp [Q_ε], ⟨0, fun _ _ _ _ _ ↦ by simp [Q_ε]⟩, ?_⟩
  dsimp only; rintro ⟨C, hC, ε₀, hε₀, hbound⟩
  have ha_star : separableOptimalAction r_S r_A P_A = 1 := by
    have hle := separableOptimalAction_le r_S r_A P_A 1
    rcases Fin.exists_fin_two.mp ⟨separableOptimalAction r_S r_A P_A, rfl⟩ with ha | ha
    · exfalso; rw [ha] at hle
      norm_num [separableActionObjective_apply, dotProduct, Fin.sum_univ_two, r_S, r_A] at hle
    · exact ha
  let ε : ℝ := min (ε₀ / 2) (1 / (2 * C))
  have hε_pos : 0 < ε := lt_min (half_pos hε₀) (div_pos zero_lt_one (mul_pos zero_lt_two hC))
  have hε_lt : ε < ε₀ := (min_le_left _ _).trans_lt (half_lt_self hε₀)
  obtain ⟨hUε, _, hgap⟩ := hbound ε hε_pos.le hε_lt
  have hker : perturbedKernelFamily P_A Q_ε ε = separableKernel P_A := by ext s a s'; simp [Q_ε]
  let π_star := separableOptimalPolicy r_S r_A P_A
  have hπ_eq : π_star = fun _ : Fin 2 ↦ (1 : Fin 2) := by ext s; simp [π_star, ha_star]
  let hPdπ : (policyTransitionMatrix (perturbedKernelFamily P_A Q_ε ε) π_star).IsUnichain :=
    hUε.isUnichain_deterministic π_star
  have hstat_one : hPdπ.stationary = P_A 1 := by
    have h0 := isUnichain_const_separableKernel isProbDist_errataMDP_P_A (1 : Fin 2)
    have hmat : policyTransitionMatrix (perturbedKernelFamily P_A Q_ε ε) π_star =
        policyTransitionMatrix (separableKernel P_A) (fun _ ↦ 1) := by rw [hker, hπ_eq]
    exact (stationary_congr_matrix hmat hPdπ h0).trans
      (stationary_const_separableKernel_eq isProbDist_errataMDP_P_A 1 h0)
  have hg_star : detPolicyAverageReward (perturbedRewardFamily r_S r_A r_ε ε) hPdπ = 1 := by
    rw [detPolicyAverageReward_eq_sum, hstat_one]; simp [π_star, ha_star, r_S, r_A, r_ε, P_A]
  let d₀ : Fin 2 → Fin 2 := fun _ ↦ 0
  let hPd₀ : (policyTransitionMatrix (perturbedKernelFamily P_A Q_ε ε) d₀).IsUnichain :=
    hUε.isUnichain_deterministic d₀
  have hstat_zero : hPd₀.stationary = P_A 0 := by
    have h0 := isUnichain_const_separableKernel isProbDist_errataMDP_P_A (0 : Fin 2)
    have hmat : policyTransitionMatrix (perturbedKernelFamily P_A Q_ε ε) d₀ =
        policyTransitionMatrix (separableKernel P_A) (fun _ ↦ 0) := by rw [hker]
    exact (stationary_congr_matrix hmat hPd₀ h0).trans
      (stationary_const_separableKernel_eq isProbDist_errataMDP_P_A 0 h0)
  have hg_zero : detPolicyAverageReward (perturbedRewardFamily r_S r_A r_ε ε) hPd₀ = 2 := by
    rw [detPolicyAverageReward_eq_sum, hstat_zero]
    have hmul : ε * (2 / ε) = 2 := mul_div_cancel₀ 2 hε_pos.ne'
    simp [d₀, r_S, r_A, r_ε, P_A, hε_pos.ne', hmul]
  have hopt_ge : 2 ≤ optimalAverageReward hUε (perturbedRewardFamily r_S r_A r_ε ε) :=
    hg_zero ▸ detPolicyAverageReward_le_optimalAverageReward hUε
      (perturbedRewardFamily r_S r_A r_ε ε) d₀
  have hCε_le : C * ε ≤ 1 / 2 := by
    have hle : ε ≤ 1 / (2 * C) := min_le_right _ _
    calc C * ε ≤ C * (1 / (2 * C)) := mul_le_mul_of_nonneg_left hle hC.le
      _ = 1 / 2 := by field_simp [hC.ne']
  change optimalAverageReward hUε (perturbedRewardFamily r_S r_A r_ε ε) -
    detPolicyAverageReward (perturbedRewardFamily r_S r_A r_ε ε) hPdπ ≤ C * ε at hgap
  linarith

end CoupledBenchmarkAndSharpness

end Papers.arxiv_2510_23335
