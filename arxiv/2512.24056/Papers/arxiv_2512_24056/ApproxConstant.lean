module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenye Li, Hongxu Chen, Jiacai Liu, Ke Wei,
   "Policy Mirror Descent with Temporal Difference Learning: Sample Complexity under Online Markov
   Data", arXiv:2512.24056 (v1), https://arxiv.org/abs/2512.24056v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2512_24056/README.md.
-/

public import Papers.arxiv_2512_24056.ApproxBias

/-!
# Approximate TD-PMD with Constant Step Size

Formalizes the stationary-distribution perturbation bounds, bias bounds on $E_j^{(k)}$ and
$F_j^{(k)}$, and the constant-step-size convergence theorem in Sections 4.1, 5.8, and 5.9 of
*Policy Mirror Descent with Temporal Difference Learning: Sample Complexity under Online Markov
Data* (`arXiv:2512.24056v1`), proved under standard Lean axioms:

- **Clamped Mitrophanov sensitivity constant $L$**: `approxPerturbConst`,
  `approxPerturbConst_nonneg`, `approxPerturbConst_eq_of_one_le`.
- **Composed-chain and contraction-matrix perturbation bounds** (`manuscript.tex` lines
  1625–1650): `matInfNorm_compStateTransitionMatrix_sub_le`, `norm_compStateActionDist_sub_le`,
  `matInfNorm_approxWeightedBellmanMatrix_sub_le`.
- **Drift and Markov noise bias bounds**: `sum_abs_approxBiasE_le`,
  `sum_abs_approxBiasE_le_of_one_le`, `approxBiasE_raw_counterexample`,
  `sum_abs_expVal_approxBiasF_le`.
- **Constant-step-size convergence theorem**:
  `approx_td_pmd_constant_step_size`, `approx_td_pmd_constant_step_size_of_one_le`.

## Source correspondence

- `manuscript.tex`:
  - Lemma `\label{lem:approximated-Ejk-bound}`:
    `approxPerturbConst`, `matInfNorm_compStateTransitionMatrix_sub_le`,
    `norm_compStateActionDist_sub_le`, `matInfNorm_approxWeightedBellmanMatrix_sub_le`,
    `sum_abs_approxBiasE_le`, `sum_abs_approxBiasE_le_of_one_le`.
  - Lemma `\label{lem:approximated-Fjk-bound}`:
    `sum_abs_expVal_approxBiasF_le`.
  - Theorem `\label{thm:Approximated-TD-AC-PMD:constant-step-size}`:
    `approx_td_pmd_constant_step_size`, `approx_td_pmd_constant_step_size_of_one_le`.

## Formalization Notes

In Lemma `\label{lem:approximated-Ejk-bound}` (`manuscript.tex` line 1199) and Theorem
`\label{thm:Approximated-TD-AC-PMD:constant-step-size}` (`manuscript.tex` line 1224), the
uncurtailed formula $L_{\mathrm{raw}} := |\mathcal{A}| (\lceil \log_\kappa m^{-1} \rceil +
(1 - \kappa)^{-1})$ inherited from `\label{lem:perturbated-chain-stationary-diff}` can satisfy
$2 L_{\mathrm{raw}} + 1 < 0$ when $m < 1$, making the stated bound on $\sum_{j=1}^k |E_j^{(k)}|$
strictly negative and invalidating $6 + 4 L$ in $\eta$; see `approxBiasE_raw_counterexample` and
`README.md#formalization-notes`. Clamping $\max(0, \lceil \log_\kappa m^{-1} \rceil)$ in
`approxPerturbConst` repairs all statements for $m > 0$ and agrees with $L_{\mathrm{raw}}$ for
$m \ge 1$ (`approxPerturbConst_eq_of_one_le`).
-/

public section

namespace Papers.arxiv_2512_24056

open scoped BigOperators ENNReal Matrix NNReal Topology
open Finset ProbabilityTheory Set

/-! ### 1. Clamped Mitrophanov Sensitivity Constant $L$ -/

section PerturbConst

/-- Clamped Mitrophanov stationary-distribution sensitivity constant
$L := |\mathcal{A}| \bigl(\max(0, \lceil \log_\kappa m^{-1} \rceil) + (1 - \kappa)^{-1}\bigr)$
(repaired `\label{lem:approximated-Ejk-bound}`, `manuscript.tex` line 1199). -/
noncomputable def approxPerturbConst (A : Type*) [Fintype A] (m κ : ℝ) : ℝ :=
  (Fintype.card A : ℝ) * (max (0 : ℝ) (Int.ceil (Real.log m⁻¹ / Real.log κ) : ℝ) + (1 - κ)⁻¹)

lemma approxPerturbConst_def (A : Type*) [Fintype A] (m κ : ℝ) :
    approxPerturbConst A m κ =
      (Fintype.card A : ℝ) *
        (max (0 : ℝ) (Int.ceil (Real.log m⁻¹ / Real.log κ) : ℝ) + (1 - κ)⁻¹) := by rfl

lemma approxPerturbConst_nonneg (A : Type*) [Fintype A] (m : ℝ) {κ : ℝ}
    (hκ : κ ∈ Set.Ioo (0 : ℝ) 1) : 0 ≤ approxPerturbConst A m κ := by
  rw [approxPerturbConst_def]
  exact mul_nonneg (Nat.cast_nonneg _)
    (add_nonneg (le_max_left 0 _) (inv_nonneg.mpr (sub_pos.mpr hκ.2).le))

lemma approxPerturbConst_eq_of_one_le (A : Type*) [Fintype A] {m κ : ℝ}
    (hm : 1 ≤ m) (hκ : κ ∈ Set.Ioo (0 : ℝ) 1) :
    approxPerturbConst A m κ =
      (Fintype.card A : ℝ) * ((Int.ceil (Real.log m⁻¹ / Real.log κ) : ℝ) + (1 - κ)⁻¹) := by
  rw [approxPerturbConst_def]
  have hlogm : Real.log m⁻¹ ≤ 0 := by rw [Real.log_inv]; linarith [Real.log_nonneg hm]
  have hdiv : 0 ≤ Real.log m⁻¹ / Real.log κ :=
    div_nonneg_of_nonpos hlogm (Real.log_neg hκ.1 hκ.2).le
  rw [max_eq_right (hdiv.trans (Int.le_ceil _))]

end PerturbConst

/-! ### 2. Stationary-Distribution and Bellman-Matrix Perturbation Bounds -/

section PerturbationLemmas

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
variable [DecidableEq S] [DecidableEq A]

omit [Nonempty A] [DecidableEq S] [DecidableEq A] in
private lemma matInfNorm_stateTransitionMatrix_sub_le (M : FiniteMDP S A) (π π' : S → PMF A) :
    matInfNorm (stateTransitionMatrix M π - stateTransitionMatrix M π') ≤
      (Fintype.card A : ℝ) * ‖policyProb π - policyProb π'‖ := by
  rw [matInfNorm_le_iff]; intro s; simp only [Matrix.sub_apply, stateTransitionMatrix_apply]
  calc ∑ s' : S, |∑ a : A, (π s a).toReal * (M.P s a s').toReal -
          ∑ a : A, (π' s a).toReal * (M.P s a s').toReal|
      = ∑ s' : S, |∑ a : A, ((π s a).toReal - (π' s a).toReal) * (M.P s a s').toReal| := by
        refine Finset.sum_congr rfl fun s' _ ↦ ?_
        rw [← Finset.sum_sub_distrib]; congr 1
        exact Finset.sum_congr rfl fun a _ ↦ (sub_mul ..).symm
    _ ≤ ∑ s' : S, ∑ a : A, |(π s a).toReal - (π' s a).toReal| * (M.P s a s').toReal := by
        refine Finset.sum_le_sum fun s' _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
        exact Finset.sum_congr rfl fun a _ ↦ by rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ = ∑ a : A, |(π s a).toReal - (π' s a).toReal| := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
    _ ≤ ∑ _a : A, ‖policyProb π - policyProb π'‖ := Finset.sum_le_sum fun a _ ↦ by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (policyProb π - policyProb π') (s, a)
    _ = (Fintype.card A : ℝ) * ‖policyProb π - policyProb π'‖ := by
        simp [Finset.sum_const, nsmul_eq_mul]

omit [Nonempty A] [DecidableEq S] [DecidableEq A] in
/-- Perturbation bound for the composed state transition matrix (`manuscript.tex` lines
1625–1630): $\|P^{\pi_b \circ \pi}_{\mathcal{S}} - P^{\pi_b \circ \pi'}_{\mathcal{S}}\|_\infty
\le |\mathcal{A}| \|\pi - \pi'\|_\infty$. -/
lemma matInfNorm_compStateTransitionMatrix_sub_le (M : FiniteMDP S A) (πb π π' : S → PMF A) :
    matInfNorm (compStateTransitionMatrix M πb π - compStateTransitionMatrix M πb π') ≤
      (Fintype.card A : ℝ) * ‖policyProb π - policyProb π'‖ := by
  rw [compStateTransitionMatrix_def, compStateTransitionMatrix_def, ← mul_sub]
  refine (matInfNorm_mul_le _ _).trans ?_
  rw [matInfNorm_of_isStochasticMatrix (isStochasticMatrix_stateTransitionMatrix M πb), one_mul]
  exact matInfNorm_stateTransitionMatrix_sub_le M π π'

omit [Nonempty A] [DecidableEq A] in
/-- Stationary state-action distribution perturbation bound via Mitrophanov's inequality
(`manuscript.tex` lines 1632–1637): $\|\sigma^{\pi_b \circ \pi} -
\sigma^{\pi_b \circ \pi'}\|_\infty \le L \|\pi - \pi'\|_\infty$. -/
lemma norm_compStateActionDist_sub_le (M : FiniteMDP S A) (πb : S → PMF A)
    (hErg : ∀ π'' : S → PMF A, (compStateTransitionMatrix M πb π'').IsPrimitive)
    {m κ : ℝ} (hm : 0 < m) (hκ : κ ∈ Set.Ioo (0 : ℝ) 1)
    (hmix : ∀ π'' : S → PMF A, ∀ s : S, ∀ t : ℕ,
      tvDistVec (((compStateTransitionMatrix M πb π'') ^ t) s)
        (stationaryCompDist M πb hErg π'') ≤ m * κ ^ t)
    (π π' : S → PMF A) :
    ‖compStateActionDist M πb hErg π - compStateActionDist M πb hErg π'‖ ≤
      approxPerturbConst A m κ * ‖policyProb π - policyProb π'‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (approxPerturbConst_nonneg A m hκ) (norm_nonneg _))]
  rintro ⟨s, a⟩
  rw [Pi.sub_apply, Real.norm_eq_abs, compStateActionDist_apply, compStateActionDist_apply,
    ← sub_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  have hν_prob := isProbDist_stationaryCompDist M πb hErg π
  have hν'_prob := isProbDist_stationaryCompDist M πb hErg π'
  have htv_entry := abs_entry_le_tvDistVec (hν_prob.sum_eq_one.trans hν'_prob.sum_eq_one.symm) s
  have hmit := mitrophanov_stationary_tv_le
    (isStochasticMatrix_compStateTransitionMatrix M πb π)
    (isStochasticMatrix_compStateTransitionMatrix M πb π') hν_prob hν'_prob
    (isStationaryMeasure_stationaryCompDist M πb hErg π)
    (isStationaryMeasure_stationaryCompDist M πb hErg π') hm hκ (hmix π)
  have hmat := matInfNorm_compStateTransitionMatrix_sub_le M πb π π'
  have hfac_nn : 0 ≤ max (0 : ℝ) (Int.ceil (Real.log m⁻¹ / Real.log κ) : ℝ) + (1 - κ)⁻¹ :=
    add_nonneg (le_max_left 0 _) (inv_nonneg.mpr (sub_pos.mpr hκ.2).le)
  calc |stationaryCompDist M πb hErg π s - stationaryCompDist M πb hErg π' s| * (πb s a).toReal
      ≤ |stationaryCompDist M πb hErg π s - stationaryCompDist M πb hErg π' s| * 1 :=
        mul_le_mul_of_nonneg_left (pmf_toReal_le_one (πb s) a) (abs_nonneg _)
    _ ≤ tvDistVec (stationaryCompDist M πb hErg π) (stationaryCompDist M πb hErg π') := by
        simpa using htv_entry
    _ ≤ (max (0 : ℝ) (Int.ceil (Real.log m⁻¹ / Real.log κ) : ℝ) + (1 - κ)⁻¹) *
          ((Fintype.card A : ℝ) * ‖policyProb π - policyProb π'‖) :=
        hmit.trans (mul_le_mul_of_nonneg_left hmat hfac_nn)
    _ = approxPerturbConst A m κ * ‖policyProb π - policyProb π'‖ := by
        rw [approxPerturbConst_def]; ring

/-- Perturbation bound for the Approximate TD-PMD contraction matrix (`manuscript.tex` lines
1640–1643): $\|A^{\pi_b \circ \pi} - A^{\pi_b \circ \pi'}\|_\infty \le \alpha ((1 + \gamma) L +
\gamma |\mathcal{A}|) \|\pi - \pi'\|_\infty$. -/
lemma matInfNorm_approxWeightedBellmanMatrix_sub_le (M : FiniteMDP S A) (πb : S → PMF A)
    (hErg : ∀ π'' : S → PMF A, (compStateTransitionMatrix M πb π'').IsPrimitive)
    {m κ : ℝ} (hm : 0 < m) (hκ : κ ∈ Set.Ioo (0 : ℝ) 1)
    (hmix : ∀ π'' : S → PMF A, ∀ s : S, ∀ t : ℕ,
      tvDistVec (((compStateTransitionMatrix M πb π'') ^ t) s)
        (stationaryCompDist M πb hErg π'') ≤ m * κ ^ t)
    {α : ℝ} (hα0 : 0 ≤ α) (π π' : S → PMF A) :
    matInfNorm (weightedBellmanMatrix M (compStateActionDist M πb hErg π) α π -
        weightedBellmanMatrix M (compStateActionDist M πb hErg π') α π') ≤
      α * ((1 + M.γ) * approxPerturbConst A m κ + M.γ * (Fintype.card A : ℝ)) *
        ‖policyProb π - policyProb π'‖ := by
  let σ := compStateActionDist M πb hErg π
  let σ' := compStateActionDist M πb hErg π'
  rw [weightedBellmanMatrix_sub_weightedBellmanMatrix M σ σ' α π π', matInfNorm_smul,
    abs_of_nonneg hα0]
  have hdiag_diff : matInfNorm (Matrix.diagonal (σ' - σ)) ≤
      approxPerturbConst A m κ * ‖policyProb π - policyProb π'‖ :=
    (matInfNorm_diagonal_le (σ' - σ)).trans ((norm_sub_rev σ' σ).trans_le
      (norm_compStateActionDist_sub_le M πb hErg hm hκ hmix π π'))
  have hdiag_le1 : matInfNorm (Matrix.diagonal σ') ≤ 1 := by
    refine (matInfNorm_diagonal_le σ').trans
      ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun sa ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg ((isProbDist_compStateActionDist M πb hErg π').nonneg sa)]
    exact compStateActionDist_le_one M πb hErg π' sa
  have h1 : matInfNorm (Matrix.diagonal (σ' - σ) * (1 - M.γ • stateActionTransitionMatrix M π)) ≤
      (approxPerturbConst A m κ * ‖policyProb π - policyProb π'‖) * (1 + M.γ) :=
    (matInfNorm_mul_le _ _).trans (mul_le_mul hdiag_diff
      (matInfNorm_one_sub_gamma_mul_transition_le M π) (matInfNorm_nonneg _)
      (mul_nonneg (approxPerturbConst_nonneg A m hκ) (norm_nonneg _)))
  have h2 : matInfNorm (Matrix.diagonal σ' *
        (M.γ • (stateActionTransitionMatrix M π - stateActionTransitionMatrix M π'))) ≤
      1 * (M.γ * ((Fintype.card A : ℝ) * ‖policyProb π - policyProb π'‖)) := by
    refine (matInfNorm_mul_le _ _).trans ?_
    rw [matInfNorm_smul, abs_of_nonneg M.gamma_nonneg]
    exact mul_le_mul hdiag_le1
      (mul_le_mul_of_nonneg_left (matInfNorm_stateActionTransitionMatrix_sub_le M π π')
        M.gamma_nonneg)
      (mul_nonneg M.gamma_nonneg (matInfNorm_nonneg _)) zero_le_one
  calc α * matInfNorm (Matrix.diagonal (σ' - σ) * (1 - M.γ • stateActionTransitionMatrix M π) +
          Matrix.diagonal σ' *
            (M.γ • (stateActionTransitionMatrix M π - stateActionTransitionMatrix M π')))
      ≤ α * ((approxPerturbConst A m κ * ‖policyProb π - policyProb π'‖) * (1 + M.γ) +
          1 * (M.γ * ((Fintype.card A : ℝ) * ‖policyProb π - policyProb π'‖))) :=
        mul_le_mul_of_nonneg_left ((matInfNorm_add_le _ _).trans (add_le_add h1 h2)) hα0
    _ = α * ((1 + M.γ) * approxPerturbConst A m κ + M.γ * (Fintype.card A : ℝ)) *
          ‖policyProb π - policyProb π'‖ := by ring

end PerturbationLemmas

/-! ### 3. Bounds on $E_j^{(k)}$, Errata Counterexample,
and $F_j^{(k)}$ -/

section BiasEFAndMainTheorem

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
variable [DecidableEq S] [DecidableEq A]

omit [DecidableEq A] in
private lemma approxConstContraction_bounds (M : FiniteMDP S A) {πb : S → PMF A}
    (hExp : HasBehaviorExploration πb)
    (hErg : ∀ π' : S → PMF A, (compStateTransitionMatrix M πb π').IsPrimitive)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    let σ_min := minCompSAProb M πb hErg
    let q := 1 - α * (1 - M.γ) * σ_min
    0 < 1 - M.γ ∧ 0 < σ_min ∧ σ_min ≤ 1 ∧ 0 ≤ q ∧ q < 1 := by
  intro σ_min q
  have h1γ : 0 < 1 - M.γ := sub_pos.mpr M.gamma_lt_one
  have hσ_pos : 0 < σ_min := minCompSAProb_pos M hExp hErg
  have hσ_le1 : σ_min ≤ 1 := minCompSAProb_le_one M πb hErg
  have h1 : α * (1 - M.γ) ≤ 1 := by nlinarith [M.gamma_nonneg]
  have h2 : α * (1 - M.γ) * σ_min ≤ 1 * 1 := mul_le_mul h1 hσ_le1 hσ_pos.le zero_le_one
  have h3 : 0 < α * (1 - M.γ) * σ_min := mul_pos (mul_pos hα0 h1γ) hσ_pos
  exact ⟨h1γ, hσ_pos, hσ_le1, by dsimp [q]; linarith, by dsimp [q]; linarith⟩

/-- **Lemma `\label{lem:approximated-Ejk-bound}` (repaired for all $m > 0$)**:
$\sum_{j=0}^{k-1} |E_{j+1}^{(k)}| \le \frac{2 |\mathcal{A}|^2 (2 L + 1) \eta}
{\alpha \lambda \tilde\sigma^2 (1 - \gamma)^4}$ with clamped sensitivity constant
$L = \mathrm{approxPerturbConst}\ A\ m\ \kappa$. -/
theorem sum_abs_approxBiasE_le (M : FiniteMDP S A) {mir : MirrorMap A} {p : ℝ≥0∞} {lam : ℝ}
    (hMir : IsStronglyConvexMirrorMap mir p lam) {πb : S → PMF A} (π₀ : S → PMF A)
    (hπ₀ : ∀ s, pmfToVec (π₀ s) ∈ mir.rintDom) (hExp : HasBehaviorExploration πb)
    (hErg : ∀ π' : S → PMF A, (compStateTransitionMatrix M πb π').IsPrimitive)
    {m κ : ℝ} (hm : 0 < m) (hκ : κ ∈ Set.Ioo (0 : ℝ) 1)
    (hmix : ∀ π'' : S → PMF A, ∀ s : S, ∀ t : ℕ,
      tvDistVec (((compStateTransitionMatrix M πb π'') ^ t) s)
        (stationaryCompDist M πb hErg π'') ≤ m * κ ^ t)
    (s₀ : S) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {η : ℝ} (hη : 0 ≤ η)
    (B : ℕ → ℕ) (c : ∀ n, Fin (B n) → ℝ) (hc0 : ∀ n t, 0 ≤ c n t) (hc1 : ∀ n, ∑ t, c n t = 1)
    (π_star : S → PMF A) (s : S) (k : ℕ) (t : ApproxTrace S A B k) :
    ∑ j : Fin k, |approxBiasE M mir πb π₀ hErg s₀ α η B c π_star s j t| ≤
      2 * (Fintype.card A : ℝ) ^ 2 * (2 * approxPerturbConst A m κ + 1) * η /
        (α * lam * minCompSAProb M πb hErg ^ 2 * (1 - M.γ) ^ 4) := by
  let L := approxPerturbConst A m κ
  let σ_min := minCompSAProb M πb hErg
  let q : ℝ := 1 - α * (1 - M.γ) * σ_min
  let M_const : ℝ := (1 + M.γ) * L + M.γ * (Fintype.card A : ℝ)
  have hL_nn : 0 ≤ L := approxPerturbConst_nonneg A m hκ
  have hlam0 : 0 < lam := hMir.lam_pos
  have hγ0 : 0 ≤ M.γ := M.gamma_nonneg
  have hM_nn : 0 ≤ M_const := by dsimp [M_const]; positivity
  obtain ⟨h1γ, hσ_pos, _, hq0, hq1⟩ := approxConstContraction_bounds M hExp hErg hα0 hα1
  have hterm : ∀ j : Fin k,
      |approxBiasE M mir πb π₀ hErg s₀ α η B c π_star s j t| ≤
        (2 * α * (Fintype.card A : ℝ) * M_const * η / (lam * (1 - M.γ) ^ 2)) *
          ((↑(k - 1 - j.1) + 1 : ℝ) * q ^ (k - 1 - j.1)) := by
    intro j
    let t_prev := t.truncate (Nat.le_of_lt j.2)
    let t_curr := t.truncate (Nat.succ_le_of_lt j.2)
    let π_prev := approxPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c t_prev
    let Q_prev := approxQ M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c t_prev
    let π_curr := approxPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c t_curr
    let A_prev := weightedBellmanMatrix M (compStateActionDist M πb hErg π_prev) α π_prev
    let A_curr := weightedBellmanMatrix M (compStateActionDist M πb hErg π_curr) α π_curr
    have hA_prev : matInfNorm A_prev ≤ q :=
      matInfNorm_approxWeightedBellmanMatrix_le M πb hErg hα0.le hα1 hσ_pos.le π_prev
        (minCompSAProb_le M πb hErg π_prev)
    have hA_curr : matInfNorm A_curr ≤ q :=
      matInfNorm_approxWeightedBellmanMatrix_le M πb hErg hα0.le hα1 hσ_pos.le π_curr
        (minCompSAProb_le M πb hErg π_curr)
    have hpow_diff := matInfNorm_pow_sub_pow_le hq0 hA_curr hA_prev (k - j.1) (by omega)
    have hshift := norm_policyProb_approxPi_succ_sub_le M hMir π₀ hπ₀ s₀ hα0.le hα1 hη B c
      hc0 hc1 j t
    have hAdiff : matInfNorm (A_curr - A_prev) ≤
        α * (Fintype.card A : ℝ) * M_const * η / (lam * (1 - M.γ)) := by
      calc matInfNorm (A_curr - A_prev)
          ≤ α * M_const * ((Fintype.card A : ℝ) / (lam * (1 - M.γ)) * η) :=
            (matInfNorm_approxWeightedBellmanMatrix_sub_le M πb hErg hm hκ hmix hα0.le
              π_curr π_prev).trans (mul_le_mul_of_nonneg_left hshift (mul_nonneg hα0.le hM_nn))
        _ = α * (Fintype.card A : ℝ) * M_const * η / (lam * (1 - M.γ)) := by ring
    have hcast : ((k - j.1 : ℕ) : ℝ) = (↑(k - 1 - j.1) + 1 : ℝ) := by
      rw [show k - j.1 = k - 1 - j.1 + 1 by omega, Nat.cast_add, Nat.cast_one]
    have hexp1 : k - j.1 - 1 = k - 1 - j.1 := by omega
    have hQdiff := norm_policyQ_sub_approxQ_le M mir π₀ s₀ hα0.le hα1 η B c hc0 hc1 t_prev
    rw [approxBiasE_def]
    calc |dotProduct (((A_curr ^ (k - j.1) - A_prev ^ (k - j.1)))ᵀ *ᵥ
            (stateSliceIdemMat s *ᵥ (policyProb π_star - policyProb π_prev)))
            (policyQ M π_prev - Q_prev)|
        ≤ (matInfNorm (A_curr ^ (k - j.1) - A_prev ^ (k - j.1)) *
            vecL1Norm (stateSliceIdemMat s *ᵥ (policyProb π_star - policyProb π_prev))) *
            ‖policyQ M π_prev - Q_prev‖ :=
          (abs_dotProduct_le_vecL1Norm_mul_norm _ _).trans
            (mul_le_mul_of_nonneg_right (vecL1Norm_transpose_mulVec_le _ _) (norm_nonneg _))
      _ ≤ (((↑(k - 1 - j.1) + 1 : ℝ) * q ^ (k - 1 - j.1) *
              (α * (Fintype.card A : ℝ) * M_const * η / (lam * (1 - M.γ)))) * 2) *
            (1 - M.γ)⁻¹ := by
          refine mul_le_mul (mul_le_mul ?_
            (vecL1Norm_stateSliceIdemMat_mulVec_sub_le_two s π_star π_prev)
            (vecL1Norm_nonneg _) (by positivity)) hQdiff (norm_nonneg _) (by positivity)
          rw [← hcast, ← hexp1]
          exact hpow_diff.trans (mul_le_mul_of_nonneg_left hAdiff
            (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 _)))
      _ = (2 * α * (Fintype.card A : ℝ) * M_const * η / (lam * (1 - M.γ) ^ 2)) *
            ((↑(k - 1 - j.1) + 1 : ℝ) * q ^ (k - 1 - j.1)) := by field_simp [h1γ.ne', hlam0.ne']
  have hgeom : ∑ j : Fin k, ((↑(k - 1 - j.1) + 1 : ℝ) * q ^ (k - 1 - j.1)) ≤
      (α * (1 - M.γ) * σ_min)⁻¹ ^ 2 :=
    sum_fin_succ_mul_pow_reflect_le hq0 hq1 (by dsimp [q]; ring)
  have hcard1 : (1 : ℝ) ≤ Fintype.card A := Nat.one_le_cast.mpr Fintype.card_pos
  have hM_le : M_const ≤ (Fintype.card A : ℝ) * (2 * L + 1) := by
    have h1 : (1 + M.γ) * L ≤ 2 * L :=
      mul_le_mul_of_nonneg_right (by linarith [M.gamma_lt_one]) hL_nn
    dsimp [M_const]; nlinarith [M.gamma_lt_one]
  calc ∑ j : Fin k, |approxBiasE M mir πb π₀ hErg s₀ α η B c π_star s j t|
      ≤ (2 * α * (Fintype.card A : ℝ) * M_const * η / (lam * (1 - M.γ) ^ 2)) *
          (α * (1 - M.γ) * σ_min)⁻¹ ^ 2 := by
        refine ((Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq (Finset.mul_sum ..).symm).trans
          (mul_le_mul_of_nonneg_left hgeom (by positivity))
    _ = 2 * (Fintype.card A : ℝ) * M_const * η / (α * lam * σ_min ^ 2 * (1 - M.γ) ^ 4) := by
        field_simp [hα0.ne', hlam0.ne', hσ_pos.ne', h1γ.ne']
    _ ≤ 2 * (Fintype.card A : ℝ) ^ 2 * (2 * L + 1) * η /
          (α * lam * σ_min ^ 2 * (1 - M.γ) ^ 4) := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have hmul := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hM_le (by positivity : 0 ≤ 2 * (Fintype.card A : ℝ))) hη
        linarith only [hmul]

/-- **Lemma `\label{lem:approximated-Ejk-bound}` for $m \ge 1$**: when $m \ge 1$, the repaired
bound coincides verbatim with the uncurtailed formula
$L = |\mathcal{A}| (\lceil \log_\kappa m^{-1} \rceil + (1 - \kappa)^{-1})$. -/
theorem sum_abs_approxBiasE_le_of_one_le (M : FiniteMDP S A) {mir : MirrorMap A} {p : ℝ≥0∞}
    {lam : ℝ} (hMir : IsStronglyConvexMirrorMap mir p lam) {πb : S → PMF A} (π₀ : S → PMF A)
    (hπ₀ : ∀ s, pmfToVec (π₀ s) ∈ mir.rintDom) (hExp : HasBehaviorExploration πb)
    (hErg : ∀ π' : S → PMF A, (compStateTransitionMatrix M πb π').IsPrimitive)
    {m κ : ℝ} (hm : 1 ≤ m) (hκ : κ ∈ Set.Ioo (0 : ℝ) 1)
    (hmix : ∀ π'' : S → PMF A, ∀ s : S, ∀ t : ℕ,
      tvDistVec (((compStateTransitionMatrix M πb π'') ^ t) s)
        (stationaryCompDist M πb hErg π'') ≤ m * κ ^ t)
    (s₀ : S) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {η : ℝ} (hη : 0 ≤ η)
    (B : ℕ → ℕ) (c : ∀ n, Fin (B n) → ℝ) (hc0 : ∀ n t, 0 ≤ c n t) (hc1 : ∀ n, ∑ t, c n t = 1)
    (π_star : S → PMF A) (s : S) (k : ℕ) (t : ApproxTrace S A B k) :
    let L := (Fintype.card A : ℝ) * ((Int.ceil (Real.log m⁻¹ / Real.log κ) : ℝ) + (1 - κ)⁻¹)
    ∑ j : Fin k, |approxBiasE M mir πb π₀ hErg s₀ α η B c π_star s j t| ≤
      2 * (Fintype.card A : ℝ) ^ 2 * (2 * L + 1) * η /
        (α * lam * minCompSAProb M πb hErg ^ 2 * (1 - M.γ) ^ 4) := by
  intro L
  rw [show L = approxPerturbConst A m κ from (approxPerturbConst_eq_of_one_le A hm hκ).symm]
  exact sum_abs_approxBiasE_le M hMir π₀ hπ₀ hExp hErg (zero_lt_one.trans_le hm) hκ hmix s₀
    hα0 hα1 hη B c hc0 hc1 π_star s k t

/-- Concrete counterexample on a 1-state, 2-action `FiniteMDP` demonstrating that under all
assumptions of `\label{lem:approximated-Ejk-bound}` (`manuscript.tex` line 1199), the uncurtailed
formula $L_{\mathrm{raw}} := |\mathcal{A}| (\lceil \log_\kappa m^{-1} \rceil + (1 - \kappa)^{-1})$
with $m = 1/16$ and $\kappa = 1/2$ gives $L_{\mathrm{raw}} = -4$, $2 L_{\mathrm{raw}} + 1 = -7 <
0$, and a strictly negative upper bound below $\sum_{j=1}^k |E_j^{(k)}| \ge 0$. -/
theorem approxBiasE_raw_counterexample :
    ∃ (M : FiniteMDP (Fin 1) (Fin 2)) (mir : MirrorMap (Fin 2)) (p : ℝ≥0∞) (lam : ℝ)
      (πb π₀ : Fin 1 → PMF (Fin 2))
      (hErg : ∀ π' : Fin 1 → PMF (Fin 2), (compStateTransitionMatrix M πb π').IsPrimitive)
      (m κ : ℝ) (s₀ : Fin 1) (α η : ℝ) (B : ℕ → ℕ) (c : ∀ n, Fin (B n) → ℝ)
      (π_star : Fin 1 → PMF (Fin 2)) (s : Fin 1) (k : ℕ)
      (t : ApproxTrace (Fin 1) (Fin 2) B k),
      IsStronglyConvexMirrorMap mir p lam ∧ HasBehaviorExploration πb ∧
      (∀ x, pmfToVec (π₀ x) ∈ mir.rintDom) ∧ 0 < m ∧ κ ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ π'' : Fin 1 → PMF (Fin 2), ∀ x : Fin 1, ∀ n : ℕ,
        tvDistVec (((compStateTransitionMatrix M πb π'') ^ n) x)
          (stationaryCompDist M πb hErg π'') ≤ m * κ ^ n) ∧
      0 < α ∧ α ≤ 1 ∧ 0 < η ∧ (∀ n, 0 < B n) ∧ (∀ n i, 0 ≤ c n i) ∧ (∀ n, ∑ i, c n i = 1) ∧
      IsOptimalPolicy M π_star ∧
      let L_raw : ℝ := (Fintype.card (Fin 2) : ℝ) *
        ((Int.ceil (Real.log m⁻¹ / Real.log κ) : ℝ) + (1 - κ)⁻¹)
      2 * L_raw + 1 < 0 ∧
      2 * (Fintype.card (Fin 2) : ℝ) ^ 2 * (2 * L_raw + 1) * η /
          (α * lam * minCompSAProb M πb hErg ^ 2 * (1 - M.γ) ^ 4) <
        ∑ j : Fin k, |approxBiasE M mir πb π₀ hErg s₀ α η B c π_star s j t| := by
  let M : FiniteMDP (Fin 1) (Fin 2) :=
    { P := fun _ _ ↦ PMF.pure 0, r := fun _ _ ↦ 0, γ := 1 / 2
      r_nonneg := fun _ _ ↦ le_rfl, r_le_one := fun _ _ ↦ zero_le_one
      gamma_nonneg := by norm_num, gamma_lt_one := by norm_num }
  let mir := euclideanMirrorMap (Fin 2)
  let πb : Fin 1 → PMF (Fin 2) := fun _ ↦
    PMF.ofFintype (fun _ ↦ (2 : ENNReal)⁻¹) (by rw [Fin.sum_univ_two, ENNReal.inv_two_add_inv_two])
  have hExp : HasBehaviorExploration πb := fun _ _ ↦ by
    dsimp only [πb]; rw [PMF.ofFintype_apply, ENNReal.toReal_inv]; norm_num
  have hErg : ∀ π' : Fin 1 → PMF (Fin 2), (compStateTransitionMatrix M πb π').IsPrimitive :=
    fun π' ↦ by
      have hP := isStochasticMatrix_compStateTransitionMatrix M πb π'
      refine ⟨hP.nonneg, ⟨1, Nat.one_pos, fun i j ↦ ?_⟩⟩
      have hrow := hP.row_sum 0; rw [Fin.sum_univ_one] at hrow
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0, pow_one, hrow]; exact zero_lt_one
  have hmix : ∀ π'' : Fin 1 → PMF (Fin 2), ∀ x : Fin 1, ∀ n : ℕ,
      tvDistVec (((compStateTransitionMatrix M πb π'') ^ n) x)
        (stationaryCompDist M πb hErg π'') ≤ (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ n := fun π'' x n ↦ by
    have hPn : ∀ t : ℕ, IsStochasticMatrix ((compStateTransitionMatrix M πb π'') ^ t) := fun t ↦ by
      induction t with
      | zero =>
        exact ⟨fun i j ↦ by rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp,
          fun i ↦ by rw [Subsingleton.elim i 0]; simp⟩
      | succ t ih =>
        rw [pow_succ]; exact ih.mul (isStochasticMatrix_compStateTransitionMatrix M πb π'')
    have h1 : ((compStateTransitionMatrix M πb π'') ^ n) x 0 = 1 := by
      have hr := (hPn n).row_sum x; rwa [Fin.sum_univ_one] at hr
    have h2 : stationaryCompDist M πb hErg π'' 0 = 1 := by
      have hs := (isProbDist_stationaryCompDist M πb hErg π'').sum_eq_one
      rwa [Fin.sum_univ_one] at hs
    rw [tvDistVec_apply, Fin.sum_univ_one, h1, h2, sub_self, abs_zero, mul_zero]; positivity
  obtain ⟨π_star, hπ_star⟩ := exists_isOptimalPolicy M
  let B : ℕ → ℕ := fun _ ↦ 1
  let c : ∀ n, Fin (B n) → ℝ := fun _ _ ↦ 1
  let t : ApproxTrace (Fin 1) (Fin 2) B 1 := .step .init (fun _ ↦ (0, 0, 0, 0, 0)) 0
  refine ⟨M, mir, 2, 1, πb, πb, hErg, 1 / 16, 1 / 2, 0, 1, 1 / 2, B, c, π_star, 0, 1, t,
    isStronglyConvex_euclideanMirrorMap (Fin 2), hExp, fun _ ↦ trivial, by norm_num,
    ⟨by norm_num, by norm_num⟩, hmix, zero_lt_one, le_rfl, by norm_num, fun _ ↦ Nat.one_pos,
    fun _ _ ↦ zero_le_one, fun _ ↦ by simp [c], hπ_star, ?_⟩
  have hlog_div : Real.log (1 / 16 : ℝ)⁻¹ / Real.log (1 / 2 : ℝ) = (-4 : ℤ) := by
    have h16 : (1 / 16 : ℝ)⁻¹ = (2 : ℝ) ^ (4 : ℕ) := by norm_num
    have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos one_lt_two).ne'
    rw [h16, Real.log_pow, one_div, Real.log_inv]; push_cast; field_simp [hlog2]
  have hceil : (Int.ceil (Real.log (1 / 16 : ℝ)⁻¹ / Real.log (1 / 2 : ℝ)) : ℝ) = -4 := by
    rw [hlog_div, Int.ceil_intCast]; norm_num
  dsimp only
  have hL_eq : (Fintype.card (Fin 2) : ℝ) *
      ((Int.ceil (Real.log (1 / 16 : ℝ)⁻¹ / Real.log (1 / 2 : ℝ)) : ℝ) + (1 - (1 / 2 : ℝ))⁻¹) =
      -4 := by rw [hceil]; norm_num
  refine ⟨by linarith [hL_eq], ?_⟩
  have hσ_pos : 0 < minCompSAProb M πb hErg := minCompSAProb_pos M hExp hErg
  have h1γ : 0 < 1 - M.γ := sub_pos.mpr M.gamma_lt_one
  have hrhs_neg : 2 * (Fintype.card (Fin 2) : ℝ) ^ 2 *
      (2 * ((Fintype.card (Fin 2) : ℝ) *
        ((Int.ceil (Real.log (1 / 16 : ℝ)⁻¹ / Real.log (1 / 2 : ℝ)) : ℝ) +
          (1 - (1 / 2 : ℝ))⁻¹)) + 1) * (1 / 2 : ℝ) /
      (1 * 1 * minCompSAProb M πb hErg ^ 2 * (1 - M.γ) ^ 4) < 0 :=
    div_neg_of_neg_of_pos (by rw [hL_eq]; norm_num) (by positivity)
  exact hrhs_neg.trans_le (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- **Lemma `\label{lem:approximated-Fjk-bound}`**:
with $B_k = B > 0$ and weights $c_t^k = \mathrm{avgWeight}\ B\ \vartheta\ t$,
$\sum_{j=0}^{k-1} |\mathbb{E}[F_{j+1}^{(k)}]| \le \frac{2}{(1-\gamma)\tilde\sigma}
\Psi(B, \vartheta, m, \kappa)$. -/
theorem sum_abs_expVal_approxBiasF_le (M : FiniteMDP S A) (mir : MirrorMap A)
    {πb : S → PMF A} (π₀ : S → PMF A) (hExp : HasBehaviorExploration πb)
    (hErg : ∀ π' : S → PMF A, (compStateTransitionMatrix M πb π').IsPrimitive)
    {m κ : ℝ} (hm : 0 < m) (hκ : κ ∈ Set.Ioo (0 : ℝ) 1)
    (hmix : ∀ π'' : S → PMF A, ∀ s' : S, ∀ t : ℕ,
      tvDistVec (((compStateTransitionMatrix M πb π'') ^ t) s')
        (stationaryCompDist M πb hErg π'') ≤ m * κ ^ t)
    (s₀ : S) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (η : ℝ)
    {B : ℕ} (hB : 0 < B) {ϑ : ℝ} (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ ≤ 1)
    (π_star : S → PMF A) (s : S) (k : ℕ) :
    ∑ j : Fin k, |expVal (approxTracePMF M mir πb π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) (fun _ ↦ B)
        (fun _ ↦ avgWeight B ϑ) k)
      (fun t ↦ approxBiasF M mir πb π₀ hErg s₀ α η (fun _ ↦ B) (fun _ ↦ avgWeight B ϑ)
        π_star s j t)| ≤
      2 / ((1 - M.γ) * minCompSAProb M πb hErg) * errorControlPsi M.γ B ϑ m κ := by
  let Bfn : ℕ → ℕ := fun _ ↦ B
  let cfn : ∀ n : ℕ, Fin (Bfn n) → ℝ := fun _ ↦ avgWeight B ϑ
  let σ_min := minCompSAProb M πb hErg
  let q : ℝ := 1 - α * (1 - M.γ) * σ_min
  obtain ⟨h1γ, hσ_pos, _, hq0, hq1⟩ := approxConstContraction_bounds M hExp hErg hα0 hα1
  have hc0 : ∀ n t, 0 ≤ cfn n t := fun _ t ↦ avgWeight_nonneg hϑ0 t
  have hc1 : ∀ n, ∑ t, cfn n t = 1 := fun _ ↦ sum_avgWeight_eq_one hB hϑ0
  have hterm : ∀ j : Fin k,
      |expVal (approxTracePMF M mir πb π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) Bfn cfn k)
          (fun t ↦ approxBiasF M mir πb π₀ hErg s₀ α η Bfn cfn π_star s j t)| ≤
        2 * α * errorControlPsi M.γ B ϑ m κ * q ^ (k - 1 - j.1) := by
    intro j
    let f_j : ApproxTrace S A Bfn (j.1 + 1) → ℝ := fun
      | .step prev traj _ =>
        let π_next := policyMirrorStep mir η
          (approxQ M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) Bfn cfn prev)
          (approxPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) Bfn cfn prev)
        let Q_prev := approxQ M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) Bfn cfn prev
        let σ_next := compStateActionDist M πb hErg π_next
        let A_next := weightedBellmanMatrix M σ_next α π_next
        dotProduct ((A_next ^ (k - (j.1 + 1)))ᵀ *ᵥ
          (stateSliceIdemMat s *ᵥ (policyProb π_star - policyProb π_next)))
          (α • approxStochNoise M σ_next π_next Q_prev (avgWeight B ϑ) traj)
    have h_eq_trunc : (fun t : ApproxTrace S A Bfn k ↦
          approxBiasF M mir πb π₀ hErg s₀ α η Bfn cfn π_star s j t) =
        fun t ↦ f_j (t.truncate (Nat.succ_le_of_lt j.2)) := by
      ext t; rw [approxBiasF_def]
      cases ht : t.truncate (Nat.succ_le_of_lt j.2) with
      | step prev traj sEnd =>
        have hprev : t.truncate (Nat.le_of_lt j.2) = prev := by
          rw [← ApproxTrace.truncate_trans (Nat.le_succ j.1) (Nat.succ_le_of_lt j.2) t, ht,
            ApproxTrace.truncate_step_le (le_refl j.1), ApproxTrace.truncate_refl]
        have hπ := approxPi_step_eq M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) Bfn cfn prev traj sEnd
        rw [hprev, approxLastTraj_step, hπ]; rfl
    rw [h_eq_trunc, expVal_approxTracePMF_truncate M mir πb π₀ s₀ (fun _ ↦ α) (fun _ ↦ η)
      Bfn cfn (Nat.succ_le_of_lt j.2) f_j]
    have htr := finite_support_approxTracePMF M mir πb π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) Bfn cfn j.1
    rw [approxTracePMF_succ, expVal_bind htr (fun prev _ ↦
      finite_support_bind (finite_support_of_finite _) fun _ _ ↦ finite_support_pure _)]
    have hinner : ∀ prev : ApproxTrace S A Bfn j.1,
        |expVal ((approxRollout M πb
            (policyMirrorStep mir η
              (approxQ M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) Bfn cfn prev)
              (approxPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) Bfn cfn prev))
            (approxCurState M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) Bfn cfn prev) B).bind
            fun r ↦ PMF.pure (ApproxTrace.step prev r.1 r.2)) f_j| ≤
          2 * α * errorControlPsi M.γ B ϑ m κ * q ^ (k - 1 - j.1) := by
      intro prev
      rw [expVal_bind (finite_support_of_finite _) (fun _ _ ↦ finite_support_pure _)]
      simp only [expVal_pure, f_j]
      let π_next := policyMirrorStep mir η
        (approxQ M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) Bfn cfn prev)
        (approxPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) Bfn cfn prev)
      let Q_prev := approxQ M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) Bfn cfn prev
      let σ_next := compStateActionDist M πb hErg π_next
      let A_next := weightedBellmanMatrix M σ_next α π_next
      let v := (A_next ^ (k - (j.1 + 1)))ᵀ *ᵥ
        (stateSliceIdemMat s *ᵥ (policyProb π_star - policyProb π_next))
      let s_cur := approxCurState M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) Bfn cfn prev
      let roll := approxRollout M πb π_next s_cur B
      have hroll : roll.support.Finite := finite_support_of_finite roll
      have hexp_eq : expVal roll (fun r ↦
            dotProduct v (α • approxStochNoise M σ_next π_next Q_prev (avgWeight B ϑ) r.1)) =
          α * dotProduct v (fun sa ↦ expVal roll (fun r ↦
            approxStochNoise M σ_next π_next Q_prev (avgWeight B ϑ) r.1 sa)) := by
        have hdot : ∀ r : (Fin B → S × A × S × A × S) × S,
            dotProduct v (α • approxStochNoise M σ_next π_next Q_prev (avgWeight B ϑ) r.1) =
              α * ∑ sa : S × A, v sa *
                approxStochNoise M σ_next π_next Q_prev (avgWeight B ϑ) r.1 sa := fun r ↦ by
          simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun sa _ ↦ by ring
        simp_rw [hdot]; rw [expVal_mul_left hroll, expVal_sum hroll]; congr 1
        simp only [dotProduct]; exact Finset.sum_congr rfl fun sa _ ↦ expVal_mul_left hroll (v sa) _
      rw [hexp_eq, abs_mul, abs_of_pos hα0]
      have hQ_mem := approxTrace_Q_mem_Icc M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) Bfn cfn
        (fun _ ↦ ⟨hα0.le, hα1⟩) hc0 hc1 prev
      have hnoise := approxStochNoise_conditional_norm_le M πb hErg hm hκ hmix hB hϑ0 hϑ1
        π_next hQ_mem s_cur
      have hA : matInfNorm A_next ≤ q :=
        matInfNorm_approxWeightedBellmanMatrix_le M πb hErg hα0.le hα1 hσ_pos.le π_next
          (minCompSAProb_le M πb hErg π_next)
      have hpow : matInfNorm (A_next ^ (k - (j.1 + 1))) ≤ q ^ (k - 1 - j.1) := by
        rw [show k - (j.1 + 1) = k - 1 - j.1 by omega]
        exact (matInfNorm_pow_le A_next _).trans
          (pow_le_pow_left₀ (matInfNorm_nonneg A_next) hA _)
      have hv_le : vecL1Norm v ≤ 2 * q ^ (k - 1 - j.1) := by
        refine ((vecL1Norm_transpose_mulVec_le _ _).trans (mul_le_mul hpow
          (vecL1Norm_stateSliceIdemMat_mulVec_sub_le_two s π_star π_next) (vecL1Norm_nonneg _)
          (pow_nonneg hq0 _))).trans_eq (by ring)
      calc α * |dotProduct v (fun sa ↦ expVal roll (fun r ↦
                approxStochNoise M σ_next π_next Q_prev (avgWeight B ϑ) r.1 sa))|
          ≤ α * ((2 * q ^ (k - 1 - j.1)) * errorControlPsi M.γ B ϑ m κ) :=
            mul_le_mul_of_nonneg_left ((abs_dotProduct_le_vecL1Norm_mul_norm _ _).trans
              (mul_le_mul hv_le hnoise (norm_nonneg _)
                (mul_nonneg zero_le_two (pow_nonneg hq0 _)))) hα0.le
        _ = 2 * α * errorControlPsi M.γ B ϑ m κ * q ^ (k - 1 - j.1) := by ring
    exact (abs_expVal_le htr _).trans
      ((expVal_mono_of_le htr fun prev ↦ hinner prev).trans_eq (expVal_const htr _))
  have hgeom : ∑ j : Fin k, q ^ (k - 1 - j.1) ≤ (α * (1 - M.γ) * σ_min)⁻¹ :=
    sum_fin_pow_reflect_le hq0 hq1 (by dsimp [q]; ring)
  have hpsi_nn : 0 ≤ errorControlPsi M.γ B ϑ m κ :=
    errorControlPsi_nonneg M.gamma_lt_one B hϑ0 hm hκ
  calc ∑ j : Fin k, |expVal (approxTracePMF M mir πb π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) Bfn cfn k)
          (fun t ↦ approxBiasF M mir πb π₀ hErg s₀ α η Bfn cfn π_star s j t)|
      ≤ (2 * α * errorControlPsi M.γ B ϑ m κ) * (α * (1 - M.γ) * σ_min)⁻¹ := by
        refine ((Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq (Finset.mul_sum ..).symm).trans
          (mul_le_mul_of_nonneg_left hgeom (by positivity))
    _ = 2 / ((1 - M.γ) * σ_min) * errorControlPsi M.γ B ϑ m κ := by
        field_simp [hα0.ne', h1γ.ne', hσ_pos.ne']

omit [Fintype S] [Nonempty S] in
private lemma approxPi_zero_step_eq_init (M : FiniteMDP S A) (mir : MirrorMap A)
    (π₀ : S → PMF A) (hπ₀ : ∀ s, pmfToVec (π₀ s) ∈ mir.rintDom) (s₀ : S) (α : ℕ → ℝ)
    (B : ℕ → ℕ) (c : ∀ n, Fin (B n) → ℝ) :
    ∀ {k : ℕ} (t : ApproxTrace S A B k), approxPi M mir π₀ s₀ α (fun _ ↦ 0) B c t = π₀
  | _, .init => rfl
  | _, .step _ _ _ => by
    rw [approxPi_step_eq, approxPi_zero_step_eq_init M mir π₀ hπ₀ s₀ α B c]
    ext s a
    rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
      ← policyProb_apply, policyProb_policyMirrorStep,
      pmdUpdate_zero_eq_self mir ⟨hπ₀ s, pmfToVec_mem_simplex (π₀ s)⟩, pmfToVec_apply]

/-- **Theorem `\label{thm:Approximated-TD-AC-PMD:constant-step-size}` (repaired for all $m > 0$)**:
sample-complexity error bound for Approximate TD-PMD with
constant step size $\eta = \sqrt{\frac{\alpha\lambda\tilde\sigma^2(1-\gamma)^4
\|D^{\pi^*}_{\pi_0}\|_\infty}{(6 + 4 L)|\mathcal{A}|^2(K+1)}}$, $\alpha \in (0, 1]$, $B_k = B >
0$, and weights $c_t^k = \mathrm{avgWeight}\ B\ \vartheta\ t$ ($\vartheta \in [0, 1]$), where
$L = \mathrm{approxPerturbConst}\ A\ m\ \kappa$. -/
theorem approx_td_pmd_constant_step_size (M : FiniteMDP S A) {mir : MirrorMap A} {p : ℝ≥0∞}
    {lam : ℝ} (hMir : IsStronglyConvexMirrorMap mir p lam)
    {πb : S → PMF A} (π₀ : S → PMF A) (hπ₀ : ∀ s, pmfToVec (π₀ s) ∈ mir.rintDom)
    (hExp : HasBehaviorExploration πb)
    (hErg : ∀ π' : S → PMF A, (compStateTransitionMatrix M πb π').IsPrimitive)
    {m κ : ℝ} (hm : 0 < m) (hκ : κ ∈ Set.Ioo (0 : ℝ) 1)
    (hmix : ∀ π'' : S → PMF A, ∀ s : S, ∀ t : ℕ,
      tvDistVec (((compStateTransitionMatrix M πb π'') ^ t) s)
        (stationaryCompDist M πb hErg π'') ≤ m * κ ^ t)
    (s₀ : S) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {B : ℕ} (hB : 0 < B) {ϑ : ℝ} (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ ≤ 1)
    (π_star : S → PMF A) (hπ_star : IsOptimalPolicy M π_star)
    {μ : S → ℝ} (hμ : IsProbDist μ) (K : ℕ) :
    let σ_min := minCompSAProb M πb hErg
    let L := approxPerturbConst A m κ
    let D₀ := maxBregmanDiv mir π_star π₀
    let η := Real.sqrt (α * lam * σ_min ^ 2 * (1 - M.γ) ^ 4 * D₀ /
      ((6 + 4 * L) * (Fintype.card A : ℝ) ^ 2 * ((K : ℝ) + 1)))
    expVal (approxTracePMF M mir πb π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) (fun _ ↦ B)
        (fun _ ↦ avgWeight B ϑ) K) (fun t ↦
      expVal (uniformPMF (Fin (K + 1))) (fun k ↦
        dotProduct μ (optV M -
          policyV M (approxPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) (fun _ ↦ B)
            (fun _ ↦ avgWeight B ϑ) (t.truncate (Nat.le_of_lt_succ k.2)))))) ≤
      ((K : ℝ) + 1)⁻¹ * (3 / (α * σ_min * (1 - M.γ) ^ 3)) +
      2 / Real.sqrt ((K : ℝ) + 1) *
        Real.sqrt ((6 + 4 * L) * (Fintype.card A : ℝ) ^ 2 * D₀ /
          (α * lam * σ_min ^ 2 * (1 - M.γ) ^ 6)) +
      2 / (σ_min * (1 - M.γ) ^ 2) * errorControlPsi M.γ B ϑ m κ := by
  intro σ_min L D₀ η
  let Bfn : ℕ → ℕ := fun _ ↦ B
  let cfn : ∀ n : ℕ, Fin (Bfn n) → ℝ := fun _ ↦ avgWeight B ϑ
  let tr : (k : ℕ) → PMF (ApproxTrace S A Bfn k) :=
    approxTracePMF M mir πb π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) Bfn cfn
  let piOf : ∀ {k : ℕ}, ApproxTrace S A Bfn k → S → PMF A :=
    approxPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) Bfn cfn
  let QOf : ∀ {k : ℕ}, ApproxTrace S A Bfn k → S × A → ℝ :=
    approxQ M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) Bfn cfn
  let d_star := stateVisitation M π_star μ
  have hd_star : IsProbDist d_star := isProbDist_stateVisitation M π_star hμ
  have h1γ : 0 < 1 - M.γ := sub_pos.mpr M.gamma_lt_one
  have hγ0 : 0 ≤ M.γ := M.gamma_nonneg
  have hlam0 : 0 < lam := hMir.lam_pos
  have hσ_pos : 0 < σ_min := minCompSAProb_pos M hExp hErg
  have hσ_le1 : σ_min ≤ 1 := minCompSAProb_le_one M πb hErg
  have hL_nn : 0 ≤ L := approxPerturbConst_nonneg A m hκ
  have h64L : 0 < 6 + 4 * L := by linarith
  have hcard : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hD₀_nn : 0 ≤ D₀ := maxBregmanDiv_nonneg mir π_star π₀ hπ₀
  have hpsi_nn : 0 ≤ errorControlPsi M.γ B ϑ m κ :=
    errorControlPsi_nonneg M.gamma_lt_one B hϑ0 hm hκ
  have hc0 : ∀ n t, 0 ≤ cfn n t := fun _ t ↦ avgWeight_nonneg hϑ0 t
  have hc1 : ∀ n, ∑ t, cfn n t = 1 := fun _ ↦ sum_avgWeight_eq_one hB hϑ0
  by_cases hD₀_zero : D₀ = 0
  · have hη_eq : η = 0 := by simp [η, hD₀_zero]
    have hπ_eq : ∀ s, pmfToVec (π_star s) = pmfToVec (π₀ s) := fun s ↦ by
      by_contra hne
      linarith [bregmanDiv_pos_of_ne mir (pmfToVec_mem_simplex _)
        ⟨hπ₀ s, pmfToVec_mem_simplex _⟩ hne, le_maxBregmanDiv mir π_star π₀ s]
    have hπ_fun : π₀ = π_star := by
      ext s a; have h := congrFun (hπ_eq s) a; simp only [pmfToVec_apply] at h
      exact ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _) |>.mp h.symm
    have hcon : ∀ t : ApproxTrace S A Bfn K, expVal (uniformPMF (Fin (K + 1))) (fun k ↦
        dotProduct μ (optV M - policyV M (piOf (t.truncate (Nat.le_of_lt_succ k.2))))) = 0 := by
      intro t; rw [expVal_uniformPMF]
      have hzero_k : ∀ k : Fin (K + 1),
          dotProduct μ (optV M - policyV M (piOf (t.truncate (Nat.le_of_lt_succ k.2)))) = 0 :=
        fun k ↦ by
          dsimp only [piOf]
          rw [hη_eq, approxPi_zero_step_eq_init M mir π₀ hπ₀ s₀ (fun _ ↦ α) Bfn cfn,
            ← hπ_star.policyV_eq, hπ_fun, sub_self, dotProduct_zero]
      simp [hzero_k]
    have hlhs0 : expVal (tr K) (fun t ↦ expVal (uniformPMF (Fin (K + 1))) (fun k ↦
        dotProduct μ (optV M - policyV M (piOf (t.truncate (Nat.le_of_lt_succ k.2)))))) = 0 := by
      simp_rw [hcon]
      exact expVal_const (finite_support_approxTracePMF M mir πb π₀ s₀ _ _ Bfn cfn K) 0
    change expVal (tr K) _ ≤ _; rw [hlhs0]; positivity
  · have hD₀_pos : 0 < D₀ := lt_of_le_of_ne hD₀_nn (Ne.symm hD₀_zero)
    have hη_pos : 0 < η := Real.sqrt_pos.mpr (by positivity)
    have hLX := approx_lan_xiao_bound M hMir πb π₀ hπ₀ s₀ hη_pos (fun _ ↦ α) Bfn cfn π_star hμ K
    simp_rw [hπ_star.policyV_eq] at hLX
    have hvar : ∀ k : ℕ,
        expVal (tr k) (fun tk ↦ ‖QOf tk - policyQ M (piOf tk)‖ ^ 2) ≤ (1 - M.γ)⁻¹ ^ 2 := fun k ↦ by
      have hfk := finite_support_approxTracePMF M mir πb π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) Bfn cfn k
      refine (expVal_mono_of_le hfk fun tk ↦ ?_).trans_eq (expVal_const hfk _)
      have hn := norm_policyQ_sub_approxQ_le M mir π₀ s₀ hα0.le hα1 η Bfn cfn hc0 hc1 tk
      rw [norm_sub_rev] at hn; exact pow_le_pow_left₀ (norm_nonneg _) hn 2
    have hvar_sum :
        ((K : ℝ) + 1)⁻¹ * (η * (Fintype.card A : ℝ) ^ 2 / (2 * (1 - M.γ) ^ 2 * lam)) *
          ∑ k ∈ Finset.range (K + 1), expVal (tr k) (fun tk ↦ ‖QOf tk - policyQ M (piOf tk)‖ ^ 2) ≤
          (Fintype.card A : ℝ) ^ 2 * η / (α * σ_min ^ 2 * lam * (1 - M.γ) ^ 5) := by
      have hsum_le : ∑ k ∈ Finset.range (K + 1),
          expVal (tr k) (fun tk ↦ ‖QOf tk - policyQ M (piOf tk)‖ ^ 2) ≤
          ((K : ℝ) + 1) * (1 - M.γ)⁻¹ ^ 2 :=
        (Finset.sum_le_sum fun k _ ↦ hvar k).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
      have h1 := mul_le_mul_of_nonneg_left hsum_le (by positivity :
        0 ≤ ((K : ℝ) + 1)⁻¹ * (η * (Fintype.card A : ℝ) ^ 2 / (2 * (1 - M.γ) ^ 2 * lam)))
      have hid : ((K : ℝ) + 1)⁻¹ * (η * (Fintype.card A : ℝ) ^ 2 / (2 * (1 - M.γ) ^ 2 * lam)) *
            (((K : ℝ) + 1) * (1 - M.γ)⁻¹ ^ 2) =
          (Fintype.card A : ℝ) ^ 2 * η / (2 * lam * (1 - M.γ) ^ 4) := by
        field_simp [hK1.ne', h1γ.ne', hlam0.ne']
      have hden_le : α * σ_min ^ 2 * lam * (1 - M.γ) ^ 5 ≤ 2 * lam * (1 - M.γ) ^ 4 := by
        have h_a : α * σ_min ^ 2 ≤ 1 * 1 ^ 2 :=
          mul_le_mul hα1 (pow_le_pow_left₀ hσ_pos.le hσ_le1 2) (sq_nonneg _) zero_le_one
        have hsmall : α * σ_min ^ 2 * (1 - M.γ) ≤ 1 := by nlinarith [M.gamma_nonneg]
        have hstep := mul_le_mul_of_nonneg_right hsmall (by positivity : 0 ≤ lam * (1 - M.γ) ^ 4)
        linarith [show α * σ_min ^ 2 * lam * (1 - M.γ) ^ 5 =
          (α * σ_min ^ 2 * (1 - M.γ)) * (lam * (1 - M.γ) ^ 4) by ring,
          show 0 ≤ lam * (1 - M.γ) ^ 4 by positivity]
      exact h1.trans (hid.le.trans (div_le_div_of_nonneg_left
        (by positivity) (by positivity) hden_le))
    have hbias_k : ∀ k : ℕ, ∀ s : S,
        |expVal (tr k) (fun tk ↦ ∑ a : A, ((π_star s a).toReal - (piOf tk s a).toReal) *
            (policyQ M (piOf tk) (s, a) - QOf tk (s, a)))| ≤
          2 * (1 - M.γ)⁻¹ * (1 - α * (1 - M.γ) * σ_min) ^ k +
            (5 + 4 * L) * (Fintype.card A : ℝ) ^ 2 * η / (α * lam * σ_min ^ 2 * (1 - M.γ) ^ 4) +
            2 / ((1 - M.γ) * σ_min) * errorControlPsi M.γ B ϑ m κ := fun k s ↦ by
      have hfk := finite_support_approxTracePMF M mir πb π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) Bfn cfn k
      have hdec := approx_bias_decomposition M mir πb π₀ hErg s₀ α η Bfn cfn π_star s k
      have hB0 : |expVal (tr k) (fun t ↦
            approxBiasB M mir πb π₀ hErg s₀ α η Bfn cfn π_star s (Nat.zero_le k) t)| ≤
          2 * (1 - M.γ)⁻¹ * (1 - α * (1 - M.γ) * σ_min) ^ k :=
        (abs_expVal_le hfk _).trans ((expVal_mono_of_le hfk fun t ↦
          abs_approxBiasB_zero_le M mir π₀ hExp hErg s₀ hα0.le hα1 η Bfn cfn π_star s k t
            ).trans_eq (expVal_const hfk _))
      have hCDE : ∑ j : Fin k, expVal (tr k) (fun t ↦
              |approxBiasC M mir πb π₀ hErg s₀ α η Bfn cfn π_star s j t| +
              |approxBiasD M mir πb π₀ hErg s₀ α η Bfn cfn s j t| +
              |approxBiasE M mir πb π₀ hErg s₀ α η Bfn cfn π_star s j t|) ≤
          (5 + 4 * L) * (Fintype.card A : ℝ) ^ 2 * η / (α * lam * σ_min ^ 2 * (1 - M.γ) ^ 4) := by
        have hswap : ∑ j : Fin k, expVal (tr k) (fun t ↦
              |approxBiasC M mir πb π₀ hErg s₀ α η Bfn cfn π_star s j t| +
              |approxBiasD M mir πb π₀ hErg s₀ α η Bfn cfn s j t| +
              |approxBiasE M mir πb π₀ hErg s₀ α η Bfn cfn π_star s j t|) =
            expVal (tr k) (fun t ↦
              ∑ j : Fin k, |approxBiasC M mir πb π₀ hErg s₀ α η Bfn cfn π_star s j t| +
              ∑ j : Fin k, |approxBiasD M mir πb π₀ hErg s₀ α η Bfn cfn s j t| +
              ∑ j : Fin k, |approxBiasE M mir πb π₀ hErg s₀ α η Bfn cfn π_star s j t|) := by
          rw [← expVal_sum hfk]; congr 1; ext t; simp only [Finset.sum_add_distrib]
        rw [hswap]; refine (expVal_mono_of_le hfk fun t ↦ ?_).trans_eq (expVal_const hfk _)
        have hC := sum_abs_approxBiasC_le M hMir π₀ hπ₀ hExp hErg s₀ hα0 hα1 hη_pos.le
          Bfn cfn hc0 hc1 π_star s k t
        have hD := sum_abs_approxBiasD_le M hMir π₀ hπ₀ hExp hErg s₀ hα0 hα1 hη_pos.le
          Bfn cfn hc0 hc1 s k t
        have hE := sum_abs_approxBiasE_le M hMir π₀ hπ₀ hExp hErg hm hκ hmix s₀ hα0 hα1
          hη_pos.le Bfn cfn hc0 hc1 π_star s k t
        have hC_le : 2 * M.γ * (Fintype.card A : ℝ) ^ 2 * η / (α * lam * σ_min * (1 - M.γ) ^ 4) ≤
            2 * (Fintype.card A : ℝ) ^ 2 * η / (α * lam * σ_min ^ 2 * (1 - M.γ) ^ 4) := by
          have hnum := mul_le_mul_of_nonneg_right (by linarith [M.gamma_lt_one] : 2 * M.γ ≤ 2)
            (by positivity : 0 ≤ (Fintype.card A : ℝ) ^ 2 * η)
          have hden : α * lam * σ_min ^ 2 * (1 - M.γ) ^ 4 ≤ α * lam * σ_min * (1 - M.γ) ^ 4 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (by nlinarith : σ_min ^ 2 ≤ σ_min) (by positivity))
              (by positivity)
          exact div_le_div₀ (by positivity) (by linarith only [hnum]) (by positivity) hden
        have hD_le : (Fintype.card A : ℝ) ^ 2 * η / (α * lam * σ_min * (1 - M.γ) ^ 3) ≤
            (Fintype.card A : ℝ) ^ 2 * η / (α * lam * σ_min ^ 2 * (1 - M.γ) ^ 4) := by
          have h1 : σ_min * (1 - M.γ) ≤ 1 := by nlinarith [M.gamma_nonneg]
          have hden : α * lam * σ_min ^ 2 * (1 - M.γ) ^ 4 ≤ α * lam * σ_min * (1 - M.γ) ^ 3 := by
            have hm1 := mul_le_mul_of_nonneg_left h1
              (by positivity : 0 ≤ α * lam * σ_min * (1 - M.γ) ^ 3)
            linarith [show α * lam * σ_min ^ 2 * (1 - M.γ) ^ 4 =
              (α * lam * σ_min * (1 - M.γ) ^ 3) * (σ_min * (1 - M.γ)) by ring]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        have hsum54 :
            2 * (Fintype.card A : ℝ) ^ 2 * η / (α * lam * σ_min ^ 2 * (1 - M.γ) ^ 4) +
            (Fintype.card A : ℝ) ^ 2 * η / (α * lam * σ_min ^ 2 * (1 - M.γ) ^ 4) +
            2 * (Fintype.card A : ℝ) ^ 2 * (2 * L + 1) * η /
              (α * lam * σ_min ^ 2 * (1 - M.γ) ^ 4) =
            (5 + 4 * L) * (Fintype.card A : ℝ) ^ 2 * η /
              (α * lam * σ_min ^ 2 * (1 - M.γ) ^ 4) := by ring
        linarith only [hC, hD, hE, hC_le, hD_le, hsum54]
      have hF := sum_abs_expVal_approxBiasF_le M mir π₀ hExp hErg hm hκ hmix s₀ hα0 hα1 η
        hB hϑ0 hϑ1 π_star s k
      linarith only [hdec, hB0, hCDE, hF]
    have hbias_sum :
        ((K : ℝ) + 1)⁻¹ * (1 - M.γ)⁻¹ *
          ∑ k ∈ Finset.range (K + 1), expVal (tr k) (fun tk ↦ dotProduct d_star (fun s ↦
            ∑ a : A, ((π_star s a).toReal - (piOf tk s a).toReal) *
              (policyQ M (piOf tk) (s, a) - QOf tk (s, a)))) ≤
          ((K : ℝ) + 1)⁻¹ * (2 / (α * σ_min * (1 - M.γ) ^ 3)) +
            (5 + 4 * L) * (Fintype.card A : ℝ) ^ 2 * η / (α * lam * σ_min ^ 2 * (1 - M.γ) ^ 5) +
            2 / (σ_min * (1 - M.γ) ^ 2) * errorControlPsi M.γ B ϑ m κ := by
      have hterm_k : ∀ k : ℕ,
          expVal (tr k) (fun tk ↦ dotProduct d_star (fun s ↦
            ∑ a : A, ((π_star s a).toReal - (piOf tk s a).toReal) *
              (policyQ M (piOf tk) (s, a) - QOf tk (s, a)))) ≤
          2 * (1 - M.γ)⁻¹ * (1 - α * (1 - M.γ) * σ_min) ^ k +
            (5 + 4 * L) * (Fintype.card A : ℝ) ^ 2 * η / (α * lam * σ_min ^ 2 * (1 - M.γ) ^ 4) +
            2 / ((1 - M.γ) * σ_min) * errorControlPsi M.γ B ϑ m κ := fun k ↦ by
        have hfk := finite_support_approxTracePMF M mir πb π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) Bfn cfn k
        have hdot_eq : expVal (tr k) (fun tk ↦ dotProduct d_star (fun s ↦
            ∑ a : A, ((π_star s a).toReal - (piOf tk s a).toReal) *
              (policyQ M (piOf tk) (s, a) - QOf tk (s, a)))) =
            ∑ s : S, d_star s * expVal (tr k) (fun tk ↦
              ∑ a : A, ((π_star s a).toReal - (piOf tk s a).toReal) *
                (policyQ M (piOf tk) (s, a) - QOf tk (s, a))) := by
          simp only [dotProduct]; rw [expVal_sum hfk]
          exact Finset.sum_congr rfl fun s _ ↦ expVal_mul_left hfk (d_star s) _
        rw [hdot_eq]
        refine (Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
          ((le_abs_self _).trans (hbias_k k s)) (hd_star.nonneg s)).trans_eq ?_
        rw [← Finset.sum_mul, hd_star.sum_eq_one, one_mul]
      obtain ⟨_, _, _, hq0, hq1⟩ := approxConstContraction_bounds M hExp hErg hα0 hα1
      let q : ℝ := 1 - α * (1 - M.γ) * σ_min
      have hgeom : ∑ k ∈ Finset.range (K + 1), q ^ k ≤ (α * (1 - M.γ) * σ_min)⁻¹ := by
        simpa [show 1 - q = α * (1 - M.γ) * σ_min by dsimp [q]; ring] using
          sum_range_pow_le_inv_one_sub hq0 hq1 (K + 1)
      have hsum_range : ∑ k ∈ Finset.range (K + 1), expVal (tr k) (fun tk ↦
            dotProduct d_star (fun s ↦ ∑ a : A, ((π_star s a).toReal - (piOf tk s a).toReal) *
              (policyQ M (piOf tk) (s, a) - QOf tk (s, a)))) ≤
          2 * (1 - M.γ)⁻¹ * (α * (1 - M.γ) * σ_min)⁻¹ +
            ((K : ℝ) + 1) * ((5 + 4 * L) * (Fintype.card A : ℝ) ^ 2 * η /
              (α * lam * σ_min ^ 2 * (1 - M.γ) ^ 4) +
              2 / ((1 - M.γ) * σ_min) * errorControlPsi M.γ B ϑ m κ) := by
        calc ∑ k ∈ Finset.range (K + 1), _
            ≤ ∑ k ∈ Finset.range (K + 1), (2 * (1 - M.γ)⁻¹ * q ^ k +
                ((5 + 4 * L) * (Fintype.card A : ℝ) ^ 2 * η /
                  (α * lam * σ_min ^ 2 * (1 - M.γ) ^ 4) +
                 2 / ((1 - M.γ) * σ_min) * errorControlPsi M.γ B ϑ m κ)) :=
              Finset.sum_le_sum fun k _ ↦ by have htk := hterm_k k; dsimp only [q]; linarith
          _ = 2 * (1 - M.γ)⁻¹ * ∑ k ∈ Finset.range (K + 1), q ^ k +
                ((K : ℝ) + 1) * ((5 + 4 * L) * (Fintype.card A : ℝ) ^ 2 * η /
                  (α * lam * σ_min ^ 2 * (1 - M.γ) ^ 4) +
                 2 / ((1 - M.γ) * σ_min) * errorControlPsi M.γ B ϑ m κ) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
                nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
          _ ≤ _ := by gcongr
      refine (mul_le_mul_of_nonneg_left hsum_range (by positivity :
        0 ≤ ((K : ℝ) + 1)⁻¹ * (1 - M.γ)⁻¹)).trans_eq ?_
      field_simp [hK1.ne', h1γ.ne', hα0.ne', hσ_pos.ne', hlam0.ne']; ring
    have hinv_le : ((K : ℝ) + 1)⁻¹ * (1 - M.γ)⁻¹ ^ 2 ≤
        ((K : ℝ) + 1)⁻¹ * (1 / (α * σ_min * (1 - M.γ) ^ 3)) := by
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hK1.le)
      have h1 : α * σ_min ≤ 1 * 1 := mul_le_mul hα1 hσ_le1 hσ_pos.le zero_le_one
      have h2 : α * σ_min * (1 - M.γ) ≤ 1 := by nlinarith [M.gamma_nonneg]
      rw [inv_pow, one_div]; refine inv_anti₀ (by positivity) ?_
      have hm2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (1 - M.γ))
      linarith [show α * σ_min * (1 - M.γ) ^ 3 = (α * σ_min * (1 - M.γ)) * (1 - M.γ) ^ 2 by ring]
    have hopt_id :
        ((K : ℝ) + 1)⁻¹ * (D₀ / (η * (1 - M.γ))) +
          (6 + 4 * L) * (Fintype.card A : ℝ) ^ 2 * η / (α * lam * σ_min ^ 2 * (1 - M.γ) ^ 5) =
        2 / Real.sqrt ((K : ℝ) + 1) *
          Real.sqrt ((6 + 4 * L) * (Fintype.card A : ℝ) ^ 2 * D₀ /
            (α * lam * σ_min ^ 2 * (1 - M.γ) ^ 6)) := by
      let C₁ : ℝ := D₀ / ((1 - M.γ) * ((K : ℝ) + 1))
      let C₂ : ℝ := (6 + 4 * L) * (Fintype.card A : ℝ) ^ 2 / (α * lam * σ_min ^ 2 * (1 - M.γ) ^ 5)
      have hC₁ : 0 < C₁ := by positivity
      have hC₂ : 0 < C₂ := by positivity
      have hη_sq : η ^ 2 = C₁ / C₂ := by
        rw [Real.sq_sqrt (by positivity)]; dsimp [C₁, C₂]
        field_simp [hK1.ne', h1γ.ne', hα0.ne', hlam0.ne', hσ_pos.ne', hcard.ne', h64L.ne']
      have hC₁C₂ : C₁ / η + C₂ * η = 2 * Real.sqrt (C₁ * C₂) := by
        have h1 : C₁ = η ^ 2 * C₂ := by rw [hη_sq]; field_simp [hC₂.ne']
        rw [show C₁ * C₂ = (η * C₂) ^ 2 by rw [h1]; ring,
          Real.sqrt_sq (mul_nonneg hη_pos.le hC₂.le), h1]; field_simp [hη_pos.ne']; ring
      have hL_eq : ((K : ℝ) + 1)⁻¹ * (D₀ / (η * (1 - M.γ))) +
            (6 + 4 * L) * (Fintype.card A : ℝ) ^ 2 * η /
              (α * lam * σ_min ^ 2 * (1 - M.γ) ^ 5) = C₁ / η + C₂ * η := by
        dsimp [C₁, C₂]; field_simp [hK1.ne', h1γ.ne', hη_pos.ne', hα0.ne', hlam0.ne', hσ_pos.ne']
      have hR_eq : 2 / Real.sqrt ((K : ℝ) + 1) *
            Real.sqrt ((6 + 4 * L) * (Fintype.card A : ℝ) ^ 2 * D₀ /
              (α * lam * σ_min ^ 2 * (1 - M.γ) ^ 6)) = 2 * Real.sqrt (C₁ * C₂) := by
        have hprod : (6 + 4 * L) * (Fintype.card A : ℝ) ^ 2 * D₀ /
              (α * lam * σ_min ^ 2 * (1 - M.γ) ^ 6) = ((K : ℝ) + 1) * (C₁ * C₂) := by
          dsimp [C₁, C₂]; field_simp [hK1.ne', h1γ.ne', hα0.ne', hlam0.ne', hσ_pos.ne']
        rw [hprod, Real.sqrt_mul hK1.le, mul_div_assoc', ← mul_assoc,
          div_mul_cancel₀ 2 (Real.sqrt_pos.mpr hK1).ne']
      rw [hL_eq, hR_eq, hC₁C₂]
    have hcomb := hLX.trans (add_le_add (add_le_add le_rfl hvar_sum) hbias_sum)
    have h3 : ((K : ℝ) + 1)⁻¹ * (1 - M.γ)⁻¹ ^ 2 +
          ((K : ℝ) + 1)⁻¹ * (2 / (α * σ_min * (1 - M.γ) ^ 3)) ≤
        ((K : ℝ) + 1)⁻¹ * (3 / (α * σ_min * (1 - M.γ) ^ 3)) := by
      linarith [hinv_le, show ((K : ℝ) + 1)⁻¹ * (1 / (α * σ_min * (1 - M.γ) ^ 3)) +
        ((K : ℝ) + 1)⁻¹ * (2 / (α * σ_min * (1 - M.γ) ^ 3)) =
        ((K : ℝ) + 1)⁻¹ * (3 / (α * σ_min * (1 - M.γ) ^ 3)) by ring]
    have h64 : (Fintype.card A : ℝ) ^ 2 * η / (α * σ_min ^ 2 * lam * (1 - M.γ) ^ 5) +
          (5 + 4 * L) * (Fintype.card A : ℝ) ^ 2 * η / (α * lam * σ_min ^ 2 * (1 - M.γ) ^ 5) =
        (6 + 4 * L) * (Fintype.card A : ℝ) ^ 2 * η / (α * lam * σ_min ^ 2 * (1 - M.γ) ^ 5) := by
      ring
    have hsplit_d : ((K : ℝ) + 1)⁻¹ * (maxBregmanDiv mir π_star π₀ / (η * (1 - M.γ)) +
          (1 - M.γ)⁻¹ ^ 2) =
        ((K : ℝ) + 1)⁻¹ * (D₀ / (η * (1 - M.γ))) + ((K : ℝ) + 1)⁻¹ * (1 - M.γ)⁻¹ ^ 2 := by
      dsimp only [D₀]; ring
    linarith only [hcomb, h3, h64, hsplit_d, hopt_id]

/-- **Theorem `\label{thm:Approximated-TD-AC-PMD:constant-step-size}` for $m \ge 1$**: when
$m \ge 1$, the convergence theorem holds verbatim with the uncurtailed sensitivity constant
$L = |\mathcal{A}| (\lceil \log_\kappa m^{-1} \rceil + (1 - \kappa)^{-1})$. -/
theorem approx_td_pmd_constant_step_size_of_one_le (M : FiniteMDP S A) {mir : MirrorMap A}
    {p : ℝ≥0∞} {lam : ℝ} (hMir : IsStronglyConvexMirrorMap mir p lam)
    {πb : S → PMF A} (π₀ : S → PMF A) (hπ₀ : ∀ s, pmfToVec (π₀ s) ∈ mir.rintDom)
    (hExp : HasBehaviorExploration πb)
    (hErg : ∀ π' : S → PMF A, (compStateTransitionMatrix M πb π').IsPrimitive)
    {m κ : ℝ} (hm : 1 ≤ m) (hκ : κ ∈ Set.Ioo (0 : ℝ) 1)
    (hmix : ∀ π'' : S → PMF A, ∀ s : S, ∀ t : ℕ,
      tvDistVec (((compStateTransitionMatrix M πb π'') ^ t) s)
        (stationaryCompDist M πb hErg π'') ≤ m * κ ^ t)
    (s₀ : S) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {B : ℕ} (hB : 0 < B) {ϑ : ℝ} (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ ≤ 1)
    (π_star : S → PMF A) (hπ_star : IsOptimalPolicy M π_star)
    {μ : S → ℝ} (hμ : IsProbDist μ) (K : ℕ) :
    let σ_min := minCompSAProb M πb hErg
    let L := (Fintype.card A : ℝ) * ((Int.ceil (Real.log m⁻¹ / Real.log κ) : ℝ) + (1 - κ)⁻¹)
    let D₀ := maxBregmanDiv mir π_star π₀
    let η := Real.sqrt (α * lam * σ_min ^ 2 * (1 - M.γ) ^ 4 * D₀ /
      ((6 + 4 * L) * (Fintype.card A : ℝ) ^ 2 * ((K : ℝ) + 1)))
    expVal (approxTracePMF M mir πb π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) (fun _ ↦ B)
        (fun _ ↦ avgWeight B ϑ) K) (fun t ↦
      expVal (uniformPMF (Fin (K + 1))) (fun k ↦
        dotProduct μ (optV M -
          policyV M (approxPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) (fun _ ↦ B)
            (fun _ ↦ avgWeight B ϑ) (t.truncate (Nat.le_of_lt_succ k.2)))))) ≤
      ((K : ℝ) + 1)⁻¹ * (3 / (α * σ_min * (1 - M.γ) ^ 3)) +
      2 / Real.sqrt ((K : ℝ) + 1) *
        Real.sqrt ((6 + 4 * L) * (Fintype.card A : ℝ) ^ 2 * D₀ /
          (α * lam * σ_min ^ 2 * (1 - M.γ) ^ 6)) +
      2 / (σ_min * (1 - M.γ) ^ 2) * errorControlPsi M.γ B ϑ m κ := by
  dsimp only
  rw [show (Fintype.card A : ℝ) * ((Int.ceil (Real.log m⁻¹ / Real.log κ) : ℝ) + (1 - κ)⁻¹) =
    approxPerturbConst A m κ from (approxPerturbConst_eq_of_one_le A hm hκ).symm]
  exact approx_td_pmd_constant_step_size M hMir π₀ hπ₀ hExp hErg (zero_lt_one.trans_le hm)
    hκ hmix s₀ hα0 hα1 hB hϑ0 hϑ1 π_star hπ_star hμ K

end BiasEFAndMainTheorem

end Papers.arxiv_2512_24056
