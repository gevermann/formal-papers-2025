module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dawid Tarłowski, "Sleeping Beauty and Markov
   chains", arXiv:2504.09728, https://arxiv.org/abs/2504.09728. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_09728.FiniteErgodic
public import Papers.arxiv_2504_09728.SleepingBeautyChain

import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Markov Property, Ergodicity, and Exact Marginals of the Sleeping Beauty Chain

This module formalizes the Markov-property identities, irreducibility/aperiodicity/ergodicity
verification, stationary distribution $\pi = [1/3, 1/3, 1/3]$, almost-sure Heads-awakening
frequency via `MC-LLN`, and exact closed-form marginal distribution exercise from Section 2 of
Dawid Tarłowski, *Sleeping Beauty and Markov chains* (`arXiv:2504.09728`):

- **Markov property and $n$-step transition identities (lines 228–266)**:
  `prefix_processShift_sbProcess`, `cond_sbProcess_history_eq`,
  `cond_sbProcess_eq_sbTransitionMatrix`, `cond_sbProcess_nstep_eq`, `cond_sbProcess1_nstep_eq`,
  `sbProcess_prob_eq_vecMul_pow`, and `sbProcess1_dist_eq_vecMul_pow` ($\mathbb{P}_{X_n} =
  \mathbb{P}_{X_1} P^{n-1}$).
- **Irreducibility, aperiodicity, and ergodicity (lines 281–288)**:
  `sbTransitionMatrix_sq_apply`, `isIrreducible_sbTransitionMatrix`,
  `isAperiodic_sbTransitionMatrix`, and `isErgodic_sbTransitionMatrix`.
- **Stationary distribution $\pi = [1/3, 1/3, 1/3]$ and `MC-LLN` (lines 301–308)**:
  `sbStationaryDist`, `isStationaryMeasure_sbStationaryDist`,
  `unique_stationary_sbTransitionMatrix`, `tendsto_sbProcess1_prob_mh_eq_third`
  ($\mathbb{P}[X_t = M_H] \to 1/3$), and `ae_tendsto_sbProcess1_heads_freq`
  ($\frac{1}{n} \sum_{i = 1}^n \mathbf{1}_{\{M_H\}}(X_i) \to \frac{1}{3}$ $\mathbb{P}$-a.s.).
- **Exact closed-form distribution exercise (lines 320–323)**:
  `sbInitDist_vecMul_pow_eq`, `sbProcess_prob_eq_closed_form`,
  `sbProcess1_prob_eq_closed_form`, and `tendsto_sbProcess1_dist_of_closed_form`.

## Main declarations

- `Papers.arxiv_2504_09728.cond_sbProcess_history_eq`,
  `Papers.arxiv_2504_09728.cond_sbProcess_eq_sbTransitionMatrix`,
  `Papers.arxiv_2504_09728.cond_sbProcess_nstep_eq`,
  `Papers.arxiv_2504_09728.sbProcess1_dist_eq_vecMul_pow`: Markov property, $n$-step
  transitions, and initial distribution propagation.
- `Papers.arxiv_2504_09728.isIrreducible_sbTransitionMatrix`,
  `Papers.arxiv_2504_09728.isAperiodic_sbTransitionMatrix`,
  `Papers.arxiv_2504_09728.isErgodic_sbTransitionMatrix`: irreducibility, aperiodicity, and
  ergodicity of the Sleeping Beauty transition matrix.
- `Papers.arxiv_2504_09728.sbStationaryDist`,
  `Papers.arxiv_2504_09728.unique_stationary_sbTransitionMatrix`,
  `Papers.arxiv_2504_09728.tendsto_sbProcess1_prob_mh_eq_third`,
  `Papers.arxiv_2504_09728.ae_tendsto_sbProcess1_heads_freq`: unique stationary measure
  `[1/3, 1/3, 1/3]`, asymptotic Heads-awakening probability `1/3`, and almost-sure Cesàro
  limit `1/3`.
- `Papers.arxiv_2504_09728.sbProcess1_prob_eq_closed_form`,
  `Papers.arxiv_2504_09728.tendsto_sbProcess1_dist_of_closed_form`: exact closed-form marginal
  probabilities and direct convergence to `[1/3, 1/3, 1/3]`.

## Source correspondence

Corresponds to `Sleeping.Tarlowski.tex`, Section 2
(`\\label{Markov}`, lines 228–325):
- Markov property and transition formulas (`\\eqref{M}`, lines 228–266):
  `Papers.arxiv_2504_09728.cond_sbProcess_history_eq`,
  `Papers.arxiv_2504_09728.cond_sbProcess_eq_sbTransitionMatrix`,
  `Papers.arxiv_2504_09728.cond_sbProcess_nstep_eq`,
  `Papers.arxiv_2504_09728.sbProcess1_dist_eq_vecMul_pow`.
- Irreducibility, aperiodicity, and ergodicity of `P` (lines 281–288):
  `Papers.arxiv_2504_09728.isIrreducible_sbTransitionMatrix`,
  `Papers.arxiv_2504_09728.isAperiodic_sbTransitionMatrix`,
  `Papers.arxiv_2504_09728.isErgodic_sbTransitionMatrix`.
- Stationary distribution `\\eqref{Pi}` and `MC-LLN` (lines 301–308):
  `Papers.arxiv_2504_09728.sbStationaryDist`,
  `Papers.arxiv_2504_09728.unique_stationary_sbTransitionMatrix`,
  `Papers.arxiv_2504_09728.tendsto_sbProcess1_prob_mh_eq_third`,
  `Papers.arxiv_2504_09728.ae_tendsto_sbProcess1_heads_freq`.
- Closed-form marginal distribution exercise (lines 320–323):
  `Papers.arxiv_2504_09728.sbProcess1_prob_eq_closed_form`,
  `Papers.arxiv_2504_09728.tendsto_sbProcess1_dist_of_closed_form`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_09728

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Topology

section MarkovAndMarginalFormulas

/-- **Markov property (history vs future path)**: for every `n : ℕ`, the history prefix
`(sbProcess 0, ..., sbProcess n)` and the future awakening process `processShift sbProcess n` have
joint law `prefixLaw ⊗ₘ (u ↦ ℙ_{u n})`. -/
theorem prefix_processShift_sbProcess (n : ℕ) :
    HasLaw (fun ω ↦ ((fun i : Fin (n + 1) ↦ sbProcess i.1 ω), processShift sbProcess n ω))
      (prefixLaw fairCoinProductMeasure sbProcess (n + 1) ⊗ₘ
        sbKernel.markovChainKernel.comap (fun w : Fin (n + 1) → SBState ↦ w (Fin.last n))
          (measurable_pi_apply _))
      fairCoinProductMeasure :=
  hasLaw_sbProcess.prefix_processShift_markovChainLaw n

/-- **One-step Markov property with full history conditioning**: for every finite history
`w : Fin (n + 1) → SBState` occurring with positive probability (`ℙ[X_0 = w_0, ..., X_n = w_n] ≠ 0`)
and any target state `y : SBState`,
`ℙ[X_{n + 1} = y | X_0 = w_0, ..., X_n = w_n] = P[w_n, y]`. -/
theorem cond_sbProcess_history_eq (n : ℕ) (w : Fin (n + 1) → SBState) (y : SBState)
    (hw : fairCoinProductMeasure {ω | ∀ i : Fin (n + 1), sbProcess i.1 ω = w i} ≠ 0) :
    fairCoinProductMeasure[
        {ω | sbProcess (n + 1) ω = y} |
        {ω | ∀ i : Fin (n + 1), sbProcess i.1 ω = w i}] =
      ENNReal.ofReal (sbTransitionMatrix (w (Fin.last n)) y) := by
  let hpath : Measurable (fun ω (m : ℕ) ↦ sbProcess m ω) := Measurable.of_eval measurable_sbProcess
  let B : Set (ℕ → SBState) := (fun x (i : Fin (n + 1)) ↦ x i.1) ⁻¹' {w}
  have hB_le : MeasurableSet[Filtration.piLE n] B := by
    rw [Filtration.piLE_eq_comap_prefix]
    exact ⟨{w}, measurableSet_singleton w, rfl⟩
  have hB_meas : MeasurableSet B :=
    (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _) (measurableSet_singleton w)
  have hB_pre : {ω | ∀ i : Fin (n + 1), sbProcess i.1 ω = w i} =
      (fun ω m ↦ sbProcess m ω) ⁻¹' B := by
    ext ω
    simp [B, funext_iff]
  have hy_pre : {ω | sbProcess (n + 1) ω = y} =
      (fun ω m ↦ sbProcess m ω) ⁻¹' ((fun x : ℕ → SBState ↦ x (n + 1)) ⁻¹' {y}) := rfl
  have hinter : fairCoinProductMeasure
        ({ω | ∀ i : Fin (n + 1), sbProcess i.1 ω = w i} ∩ {ω | sbProcess (n + 1) ω = y}) =
      fairCoinProductMeasure {ω | ∀ i : Fin (n + 1), sbProcess i.1 ω = w i} *
        ENNReal.ofReal (sbTransitionMatrix (w (Fin.last n)) y) := by
    rw [hB_pre, hy_pre, ← Set.preimage_inter,
      ← Measure.map_apply hpath
        (hB_meas.inter ((measurableSet_singleton y).preimage (measurable_pi_apply (n + 1)))),
      hasLaw_sbProcess.map_eq,
      Measure.markovChainLaw_inter_preimage_eval_succ sbInitMeasure sbKernel n hB_le
        (measurableSet_singleton y)]
    have hconst : ∀ x ∈ B, sbKernel (x n) {y} =
        ENNReal.ofReal (sbTransitionMatrix (w (Fin.last n)) y) := by
      intro x hx
      have hxn : x n = w (Fin.last n) := congrFun hx (Fin.last n)
      rw [hxn, sbKernel_apply_singleton]
    rw [setLIntegral_congr_fun hB_meas hconst,
      setLIntegral_const, ← Measure.map_apply hpath hB_meas,
      hasLaw_sbProcess.map_eq, mul_comm]
  have hA_meas : MeasurableSet {ω | ∀ i : Fin (n + 1), sbProcess i.1 ω = w i} := by
    rw [hB_pre]
    exact hB_meas.preimage hpath
  rw [ProbabilityTheory.cond_apply hA_meas, hinter,
    ← mul_assoc, ENNReal.inv_mul_cancel hw (measure_ne_top _ _), one_mul]

/-- **One-step transition probability formula (`\\eqref{M}`)**: for every `n : ℕ` and states
`x, y : SBState` with `ℙ[X_n = x] ≠ 0`, `ℙ[X_{n + 1} = y | X_n = x] = P[x, y]`. -/
theorem cond_sbProcess_eq_sbTransitionMatrix (n : ℕ) (x y : SBState)
    (hx : fairCoinProductMeasure {ω | sbProcess n ω = x} ≠ 0) :
    fairCoinProductMeasure[{ω | sbProcess (n + 1) ω = y} | {ω | sbProcess n ω = x}] =
      ENNReal.ofReal (sbTransitionMatrix x y) := by
  let hpath : Measurable (fun ω (m : ℕ) ↦ sbProcess m ω) := Measurable.of_eval measurable_sbProcess
  let B : Set (ℕ → SBState) := (fun z : ℕ → SBState ↦ z n) ⁻¹' {x}
  have hB_le : MeasurableSet[Filtration.piLE n] B := by
    rw [Filtration.piLE_eq_comap_prefix]
    exact ⟨(fun w : Fin (n + 1) → SBState ↦ w (Fin.last n)) ⁻¹' {x},
      (measurableSet_singleton x).preimage (measurable_pi_apply (Fin.last n)), rfl⟩
  have hB_meas : MeasurableSet B := (measurable_pi_apply n) (measurableSet_singleton x)
  have hB_pre : {ω | sbProcess n ω = x} = (fun ω m ↦ sbProcess m ω) ⁻¹' B := rfl
  have hy_pre : {ω | sbProcess (n + 1) ω = y} =
      (fun ω m ↦ sbProcess m ω) ⁻¹' ((fun z : ℕ → SBState ↦ z (n + 1)) ⁻¹' {y}) := rfl
  have hinter : fairCoinProductMeasure ({ω | sbProcess n ω = x} ∩ {ω | sbProcess (n + 1) ω = y}) =
      fairCoinProductMeasure {ω | sbProcess n ω = x} * ENNReal.ofReal (sbTransitionMatrix x y) := by
    rw [hB_pre, hy_pre, ← Set.preimage_inter,
      ← Measure.map_apply hpath
        (hB_meas.inter ((measurableSet_singleton y).preimage (measurable_pi_apply (n + 1)))),
      hasLaw_sbProcess.map_eq,
      Measure.markovChainLaw_inter_preimage_eval_succ sbInitMeasure sbKernel n hB_le
        (measurableSet_singleton y)]
    have hconst : ∀ z ∈ B, sbKernel (z n) {y} = ENNReal.ofReal (sbTransitionMatrix x y) := by
      intro z hz
      have hzn : z n = x := hz
      rw [hzn, sbKernel_apply_singleton]
    rw [setLIntegral_congr_fun hB_meas hconst,
      setLIntegral_const, ← Measure.map_apply hpath hB_meas,
      hasLaw_sbProcess.map_eq, mul_comm]
  have hA_meas : MeasurableSet {ω | sbProcess n ω = x} :=
    (measurable_sbProcess n) (measurableSet_singleton x)
  rw [ProbabilityTheory.cond_apply hA_meas, hinter,
    ← mul_assoc, ENNReal.inv_mul_cancel hx (measure_ne_top _ _), one_mul]

/-- **Chapman–Kolmogorov `$n$-step transition probability identity`**: for any `k, n : ℕ` and
states `x, y : SBState` with `ℙ[X_k = x] ≠ 0`, `ℙ[X_{k + n} = y | X_k = x] = (P ^ n) x y`. -/
theorem cond_sbProcess_nstep_eq (k n : ℕ) (x y : SBState)
    (hx : fairCoinProductMeasure {ω | sbProcess k ω = x} ≠ 0) :
    fairCoinProductMeasure[{ω | sbProcess (k + n) ω = y} | {ω | sbProcess k ω = x}] =
      ENNReal.ofReal ((sbTransitionMatrix ^ n) x y) := by
  let A : Set (ℕ → Bool) := {ω | sbProcess k ω = x}
  have hAm : MeasurableSet[MeasurableSpace.comap (fun ω (i : Fin (k + 1)) ↦ sbProcess i.1 ω)
      inferInstance] A :=
    ⟨(fun w : Fin (k + 1) → SBState ↦ w (Fin.last k)) ⁻¹' {x},
      (measurableSet_singleton x).preimage (measurable_pi_apply (Fin.last k)), rfl⟩
  have hshift :=
    hasLaw_sbProcess.markovChainLaw_restrict_map_processShift measurable_sbProcess k hAm
  have heval := congrArg (fun μ : Measure (ℕ → SBState) ↦ μ {z : ℕ → SBState | z n = y}) hshift
  have hpre1 : processShift sbProcess k ⁻¹' {z : ℕ → SBState | z n = y} =
      {ω | sbProcess (k + n) ω = y} := by
    ext ω
    simp [processShift_apply]
  have hshift_meas : Measurable (processShift sbProcess k) :=
    measurable_processShift fun m ↦ measurable_sbProcess (k + m)
  have hmeas_kn : MeasurableSet {ω | sbProcess (k + n) ω = y} :=
    (measurable_sbProcess (k + n)) (measurableSet_singleton y)
  have heval_lhs : (Measure.map (processShift sbProcess k) (fairCoinProductMeasure.restrict A))
      {z : ℕ → SBState | z n = y} = (fairCoinProductMeasure.restrict A)
      {ω | sbProcess (k + n) ω = y} := by
    rw [← hpre1]
    exact Measure.map_apply hshift_meas
      ((measurableSet_singleton y).preimage (measurable_pi_apply n))
  rw [heval_lhs, Measure.restrict_apply hmeas_kn,
    Measure.markovChainLaw_setOf_apply_eq_comp,
    Measure.bind_apply (measurableSet_singleton y) (sbKernel ^ n).aemeasurable,
    lintegral_fintype] at heval
  have hmap_dirac : (fairCoinProductMeasure.restrict A).map (sbProcess k) =
      fairCoinProductMeasure A • Measure.dirac x := by
    ext s hs
    rw [Measure.map_apply (measurable_sbProcess k) hs,
      Measure.restrict_apply ((measurable_sbProcess k) hs), smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hs]
    by_cases hxs : x ∈ s
    · have hinter : sbProcess k ⁻¹' s ∩ A = A :=
        Set.inter_eq_right.mpr fun ω hω ↦ by simp only [A, Set.mem_ofPred_eq] at hω; simp [hω, hxs]
      simp [hinter, hxs]
    · have hinter : sbProcess k ⁻¹' s ∩ A = ∅ := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, A,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro h1 h2
        exact hxs (h2 ▸ h1)
      simp [hinter, hxs]
  rw [hmap_dirac] at heval
  have hsing_dirac : ∀ a : SBState,
      (fairCoinProductMeasure A • Measure.dirac x) {a} =
        if a = x then fairCoinProductMeasure A else 0 := by
    intro a
    by_cases hax : a = x
    · subst hax; simp
    · simp [hax, Measure.dirac_apply' _ (measurableSet_singleton a)]
  simp_rw [hsing_dirac] at heval
  rw [Finset.sum_eq_single x (fun b _ hbx ↦ by simp [hbx])
    (fun hx_univ ↦ absurd (Finset.mem_univ x) hx_univ)] at heval
  simp only [↓reduceIte] at heval
  have hA_meas : MeasurableSet {ω | sbProcess k ω = x} :=
    (measurable_sbProcess k) (measurableSet_singleton x)
  rw [ProbabilityTheory.cond_apply hA_meas,
    Set.inter_comm, heval, mul_comm ((sbKernel ^ n) x {y}),
    ← mul_assoc, ENNReal.inv_mul_cancel hx (measure_ne_top _ _), one_mul]
  rw [sbKernel_def, ← Matrix.rowStochastic.toKernel_pow,
    Matrix.rowStochastic.toKernel_apply_singleton,
    SubmonoidClass.coe_pow, ← ENNReal.ofReal_coe_nnreal,
    IsStochasticMatrix.coe_toRowStochastic_pow_apply isStochasticMatrix_sbTransitionMatrix]

/-- **`1`-based `$n$-step` transition probability identity**: for any `k ≥ 1`, `n : ℕ`, and states
`x, y : SBState` with `ℙ[X_k = x] ≠ 0`, `ℙ[X_{k + n} = y | X_k = x] = (P ^ n) x y`. -/
theorem cond_sbProcess1_nstep_eq {k : ℕ} (hk : 1 ≤ k) (n : ℕ) (x y : SBState)
    (hx : fairCoinProductMeasure {ω | sbProcess1 k ω = x} ≠ 0) :
    fairCoinProductMeasure[{ω | sbProcess1 (k + n) ω = y} | {ω | sbProcess1 k ω = x}] =
      ENNReal.ofReal ((sbTransitionMatrix ^ n) x y) := by
  have h1 : k - 1 + n = k + n - 1 := by omega
  simpa [sbProcess1_def, h1] using cond_sbProcess_nstep_eq (k - 1) n x y hx

/-- **Time-`n` state distribution propagation (`0`-based)**: for every `n : ℕ` and state
`s : SBState`, $\mathbb{P}[X_n = s] = (\mathbb{P}_{X_0} P^n)_s$. -/
theorem sbProcess_prob_eq_vecMul_pow (n : ℕ) (s : SBState) :
    fairCoinProductMeasure.real {ω | sbProcess n ω = s} =
      (sbInitDist ᵥ* sbTransitionMatrix ^ n) s := by
  have heval := (hasLaw_sbProcess.eval_markovChainLaw sbInitMeasure sbKernel n).map_eq
  have hreal : fairCoinProductMeasure.real {ω | sbProcess n ω = s} =
      (((sbKernel ^ n) ∘ₘ sbInitMeasure).real {s}) := by
    rw [Measure.real_def, Measure.real_def]
    congr 1
    rw [← heval, Measure.map_apply (measurable_sbProcess n) (measurableSet_singleton s)]
    rfl
  rw [hreal, Measure.real_def,
    Measure.bind_apply (measurableSet_singleton s) (sbKernel ^ n).aemeasurable,
    lintegral_fintype, ENNReal.toReal_sum (fun a _ ↦ ENNReal.mul_ne_top
      (measure_ne_top ((sbKernel ^ n) a) {s}) (measure_ne_top sbInitMeasure {a}))]
  simp only [Matrix.vecMul, dotProduct]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [ENNReal.toReal_mul, sbInitMeasure_singleton a,
    ENNReal.toReal_ofReal (isProbDist_sbInitDist.nonneg a), sbKernel_def,
    ← Matrix.rowStochastic.toKernel_pow, Matrix.rowStochastic.toKernel_apply_singleton,
    SubmonoidClass.coe_pow, ENNReal.coe_toReal,
    IsStochasticMatrix.coe_toRowStochastic_pow_apply isStochasticMatrix_sbTransitionMatrix,
    mul_comm]

/-- Vector form of time-`n` distribution propagation (`1`-based indexing, lines 260–266):
for every `n : ℕ`, $\mathbb{P}_{X_n} = \mathbb{P}_{X_1} P^{n - 1}$. -/
theorem sbProcess1_dist_eq_vecMul_pow (n : ℕ) :
    (fun s : SBState ↦ fairCoinProductMeasure.real {ω | sbProcess1 n ω = s}) =
      sbInitDist ᵥ* sbTransitionMatrix ^ (n - 1) := by
  ext s
  exact sbProcess_prob_eq_vecMul_pow (n - 1) s

end MarkovAndMarginalFormulas

section ErgodicityAndStationaryMeasure

/-- Explicit entries of the two-step transition matrix $P^2$ of the Sleeping Beauty chain. -/
theorem sbTransitionMatrix_sq_apply (i j : SBState) :
    (sbTransitionMatrix ^ 2) i j = match i, j with
      | .MH, .MH => 1 / 4
      | .MH, .MT => 1 / 4
      | .MH, .Tu => 1 / 2
      | .MT, .MH => 1 / 2
      | .MT, .MT => 1 / 2
      | .MT, .Tu => 0
      | .Tu, .MH => 1 / 4
      | .Tu, .MT => 1 / 4
      | .Tu, .Tu => 1 / 2 := by
  rw [pow_two, Matrix.mul_apply]
  simp only [univ_sbState_eq]
  cases i <;> cases j <;> norm_num

/-- **Irreducibility of `sbTransitionMatrix`** (Section 2, line 281): every state communicates
with every other state in at most two steps. -/
theorem isIrreducible_sbTransitionMatrix : sbTransitionMatrix.IsIrreducible := by
  rw [Matrix.isIrreducible_iff_exists_pow_pos isStochasticMatrix_sbTransitionMatrix.nonneg]
  intro i j
  cases i <;> cases j
  · exact ⟨1, Nat.zero_lt_one, by norm_num⟩
  · exact ⟨1, Nat.zero_lt_one, by norm_num⟩
  · exact ⟨2, by norm_num, by rw [sbTransitionMatrix_sq_apply]; norm_num⟩
  · exact ⟨2, by norm_num, by rw [sbTransitionMatrix_sq_apply]; norm_num⟩
  · exact ⟨2, by norm_num, by rw [sbTransitionMatrix_sq_apply]; norm_num⟩
  · exact ⟨1, Nat.zero_lt_one, by norm_num⟩
  · exact ⟨1, Nat.zero_lt_one, by norm_num⟩
  · exact ⟨1, Nat.zero_lt_one, by norm_num⟩
  · exact ⟨2, by norm_num, by rw [sbTransitionMatrix_sq_apply]; norm_num⟩

/-- **Aperiodicity of `sbTransitionMatrix`** (Section 2, lines 281–284): since $P$ is irreducible
and $P^1[M_H, M_H] = 1/2 > 0$, the return-length GCD at $M_H$ (and hence at every state) equals
`1`. -/
theorem isAperiodic_sbTransitionMatrix : sbTransitionMatrix.IsAperiodic :=
  isAperiodic_of_isIrreducible_of_pos_diag isIrreducible_sbTransitionMatrix .MH (by norm_num)

/-- **Ergodicity of `sbTransitionMatrix`**: $P$ is row-stochastic, irreducible, and aperiodic. -/
theorem isErgodic_sbTransitionMatrix : IsErgodic sbTransitionMatrix :=
  ⟨isStochasticMatrix_sbTransitionMatrix, isIrreducible_sbTransitionMatrix,
    isAperiodic_sbTransitionMatrix⟩

/-- Uniform stationary distribution $\pi = [1/3, 1/3, 1/3]$ (`\\eqref{Pi}`) on `{MH, MT, Tu}`. -/
noncomputable def sbStationaryDist : SBState → ℝ := fun _ ↦ 1 / 3

/-- Defining formula for `sbStationaryDist`. -/
theorem sbStationaryDist_def : sbStationaryDist = fun _ : SBState ↦ (1 / 3 : ℝ) := rfl

@[simp, grind =]
theorem sbStationaryDist_apply (s : SBState) : sbStationaryDist s = 1 / 3 := rfl

/-- `sbStationaryDist` is a probability distribution (`IsProbDist`). -/
theorem isProbDist_sbStationaryDist : IsProbDist sbStationaryDist := by
  refine isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, ?_⟩
  simp [univ_sbState_eq]

/-- `sbStationaryDist` solves $\pi P = \pi$ (`IsStationaryMeasure`). -/
theorem isStationaryMeasure_sbStationaryDist :
    IsStationaryMeasure sbTransitionMatrix sbStationaryDist := by
  ext s
  simp only [Matrix.vecMul, dotProduct, univ_sbState_eq]
  cases s <;> norm_num

/-- **Uniqueness of the stationary distribution (`\\eqref{Pi}`, lines 301–305)**:
$\pi = [1/3, 1/3, 1/3]$ is the unique stationary probability distribution of
`sbTransitionMatrix`. -/
theorem unique_stationary_sbTransitionMatrix {π : SBState → ℝ}
    (hπ_prob : IsProbDist π) (hπ_stat : IsStationaryMeasure sbTransitionMatrix π) :
    π = sbStationaryDist := by
  obtain ⟨_, _, huniq⟩ := isErgodic_sbTransitionMatrix.existsUnique_stationary
  exact (huniq π ⟨hπ_prob, hπ_stat⟩).trans
    (huniq sbStationaryDist
      ⟨isProbDist_sbStationaryDist, isStationaryMeasure_sbStationaryDist⟩).symm

/-- Asymptotic distribution convergence for arbitrary initial distribution $\nu$:
$\nu P^n \to [1/3, 1/3, 1/3]$ as $n \to \infty$. -/
theorem tendsto_sbProcess_vecMul_pow_eq_stationary {ν : SBState → ℝ} (hν : IsProbDist ν) :
    Tendsto (fun n : ℕ ↦ ν ᵥ* sbTransitionMatrix ^ n) atTop (𝓝 sbStationaryDist) :=
  tendsto_vecMul_pow_of_isAperiodic isStochasticMatrix_sbTransitionMatrix
    isIrreducible_sbTransitionMatrix isAperiodic_sbTransitionMatrix
    isProbDist_sbStationaryDist isStationaryMeasure_sbStationaryDist hν

/-- Asymptotic marginal probability (`0`-based): $\mathbb{P}[X_t = s] \to 1/3$ as
$t \to \infty$. -/
theorem tendsto_sbProcess_prob_eq_third (s : SBState) :
    Tendsto (fun t : ℕ ↦ fairCoinProductMeasure.real {ω | sbProcess t ω = s})
      atTop (𝓝 (1 / 3 : ℝ)) :=
  tendsto_prob_eq_of_isAperiodic isStochasticMatrix_sbTransitionMatrix
    isIrreducible_sbTransitionMatrix isAperiodic_sbTransitionMatrix
    isProbDist_sbStationaryDist isStationaryMeasure_sbStationaryDist hasLaw_sbProcess s

/-- Asymptotic marginal probability (`1`-based): $\mathbb{P}[X_t = s] \to 1/3$ as
$t \to \infty$. -/
theorem tendsto_sbProcess1_prob_eq_third (s : SBState) :
    Tendsto (fun t : ℕ ↦ fairCoinProductMeasure.real {ω | sbProcess1 t ω = s})
      atTop (𝓝 (1 / 3 : ℝ)) := by
  have hcomp : (fun t : ℕ ↦ fairCoinProductMeasure.real {ω | sbProcess1 t ω = s}) =
      (fun m : ℕ ↦ fairCoinProductMeasure.real {ω | sbProcess m ω = s}) ∘
        fun t ↦ t - 1 := rfl
  rw [hcomp]
  exact (tendsto_sbProcess_prob_eq_third s).comp (tendsto_sub_atTop_nat 1)

/-- Specialization to $s = M_H$ (line 307): $\mathbb{P}[X_t = M_H] \to 1/3$ as $t \to \infty$. -/
theorem tendsto_sbProcess1_prob_mh_eq_third :
    Tendsto (fun t : ℕ ↦ fairCoinProductMeasure.real {ω | sbProcess1 t ω = .MH})
      atTop (𝓝 (1 / 3 : ℝ)) :=
  tendsto_sbProcess1_prob_eq_third .MH

/-- **Asymptotic Heads-awakening frequency (`MC-LLN`, lines 305–307)**: applying `MC-LLN` to the
indicator $f(x) = \mathbf{1}_{\{M_H\}}(x)$, the empirical fraction of Heads-awakenings
$\frac{1}{n} \sum_{i = 1}^n \mathbf{1}_{\{M_H\}}(X_i)$ converges $\mathbb{P}$-almost surely to
$\frac{1}{3}$ (while each coin toss $\omega_k$ has probability $\frac{1}{2}$ of Heads). -/
theorem ae_tendsto_sbProcess1_heads_freq :
    ∀ᵐ ω ∂fairCoinProductMeasure,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
        ∑ i ∈ Finset.range n, if sbProcess1 (i + 1) ω = .MH then (1 : ℝ) else 0)
        atTop (𝓝 (1 / 3 : ℝ)) := by
  have hlln := ae_tendsto_cesaro_of_isIrreducible isStochasticMatrix_sbTransitionMatrix
    isIrreducible_sbTransitionMatrix isProbDist_sbStationaryDist
    isStationaryMeasure_sbStationaryDist hasLaw_sbProcess
    (fun s : SBState ↦ if s = .MH then (1 : ℝ) else 0)
  refine hlln.mono fun ω hω ↦ ?_
  have hsum : (∑ x : SBState, (if x = .MH then (1 : ℝ) else 0) * sbStationaryDist x) = 1 / 3 := by
    simp [univ_sbState_eq]
  rw [hsum] at hω
  exact hω

end ErgodicityAndStationaryMeasure

section ClosedFormExercise

/-- **Exercise (lines 320–323), vector power formula**: by mathematical induction on `n`,
`(sbInitDist ᵥ* sbTransitionMatrix ^ n)` has exact coordinates
`[1/3 + (-1)^n / (3 * 2^(n + 1)), 1/3 + (-1)^n / (3 * 2^(n + 1)), 1/3 - (-1)^n / (3 * 2^n)]`. -/
theorem sbInitDist_vecMul_pow_eq (n : ℕ) (s : SBState) :
    (sbInitDist ᵥ* sbTransitionMatrix ^ n) s = match s with
      | .MH => 1 / 3 + (-1 : ℝ) ^ n / (3 * (2 : ℝ) ^ (n + 1))
      | .MT => 1 / 3 + (-1 : ℝ) ^ n / (3 * (2 : ℝ) ^ (n + 1))
      | .Tu => 1 / 3 - (-1 : ℝ) ^ n / (3 * (2 : ℝ) ^ n) := by
  induction n generalizing s with
  | zero =>
    simp only [pow_zero, Matrix.vecMul_one]
    cases s <;> norm_num
  | succ n ih =>
    rw [pow_succ, ← Matrix.vecMul_vecMul]
    have hexpand : ((sbInitDist ᵥ* sbTransitionMatrix ^ n) ᵥ* sbTransitionMatrix) s =
        (sbInitDist ᵥ* sbTransitionMatrix ^ n) .MH * sbTransitionMatrix .MH s +
          (sbInitDist ᵥ* sbTransitionMatrix ^ n) .MT * sbTransitionMatrix .MT s +
          (sbInitDist ᵥ* sbTransitionMatrix ^ n) .Tu * sbTransitionMatrix .Tu s := by
      simp only [Matrix.vecMul, dotProduct, univ_sbState_eq, Finset.sum_insert, Finset.mem_insert,
        reduceCtorEq, Finset.mem_singleton, or_self, not_false_eq_true, Finset.sum_singleton]
      ring
    rw [hexpand, ih .MH, ih .MT, ih .Tu]
    cases s <;> simp only [sbTransitionMatrix_apply]
    · have hpow : (2 : ℝ) ^ (n + 1 + 1) = 2 * (2 : ℝ) ^ (n + 1) := by ring
      have hpow2 : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by ring
      have hneg : (-1 : ℝ) ^ (n + 1) = -((-1 : ℝ) ^ n) := by ring
      rw [hpow, hpow2, hneg]
      ring
    · have hpow : (2 : ℝ) ^ (n + 1 + 1) = 2 * (2 : ℝ) ^ (n + 1) := by ring
      have hpow2 : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by ring
      have hneg : (-1 : ℝ) ^ (n + 1) = -((-1 : ℝ) ^ n) := by ring
      rw [hpow, hpow2, hneg]
      ring
    · have hneg : (-1 : ℝ) ^ (n + 1) = -((-1 : ℝ) ^ n) := by ring
      rw [hneg]
      ring

/-- Exact closed-form marginal distribution (`0`-based indexing) for every `n : ℕ`. -/
theorem sbProcess_prob_eq_closed_form (n : ℕ) (s : SBState) :
    fairCoinProductMeasure.real {ω | sbProcess n ω = s} = match s with
      | .MH => 1 / 3 + (-1 : ℝ) ^ n / (3 * (2 : ℝ) ^ (n + 1))
      | .MT => 1 / 3 + (-1 : ℝ) ^ n / (3 * (2 : ℝ) ^ (n + 1))
      | .Tu => 1 / 3 - (-1 : ℝ) ^ n / (3 * (2 : ℝ) ^ n) :=
  (sbProcess_prob_eq_vecMul_pow n s).trans (sbInitDist_vecMul_pow_eq n s)

/-- **Exercise (line 321, exact `1`-based formula)**: for every $n \ge 1$,
$\mathbb{P}_{X_n} = \left[\frac{1}{3} + (-1)^{n+1} \cdot \frac{1}{3 \cdot 2^n},\,
\frac{1}{3} + (-1)^{n+1} \cdot \frac{1}{3 \cdot 2^n},\,
\frac{1}{3} - (-1)^{n+1} \cdot \frac{1}{3 \cdot 2^{n-1}}\right]$. -/
theorem sbProcess1_prob_eq_closed_form {n : ℕ} (hn : 1 ≤ n) (s : SBState) :
    fairCoinProductMeasure.real {ω | sbProcess1 n ω = s} = match s with
      | .MH => 1 / 3 + (-1 : ℝ) ^ (n + 1) * (1 / (3 * (2 : ℝ) ^ n))
      | .MT => 1 / 3 + (-1 : ℝ) ^ (n + 1) * (1 / (3 * (2 : ℝ) ^ n))
      | .Tu => 1 / 3 - (-1 : ℝ) ^ (n + 1) * (1 / (3 * (2 : ℝ) ^ (n - 1))) := by
  have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have hpow : (-1 : ℝ) ^ (n - 1) = (-1 : ℝ) ^ (n + 1) := by
    have heq : n + 1 = (n - 1) + 2 := by omega
    rw [heq, pow_add]
    norm_num
  have h0 := sbProcess_prob_eq_closed_form (n - 1) s
  change fairCoinProductMeasure.real {ω | sbProcess (n - 1) ω = s} = _
  rw [h0, hsub, hpow]
  cases s <;> ring

/-- Direct limit corollary from the closed-form formula (line 323):
$\lim_{n \to \infty} \mathbb{P}_{X_n} = [1/3, 1/3, 1/3]$. -/
theorem tendsto_sbProcess1_dist_of_closed_form :
    Tendsto (fun n : ℕ ↦ fun s : SBState ↦ fairCoinProductMeasure.real {ω | sbProcess1 n ω = s})
      atTop (𝓝 sbStationaryDist) :=
  tendsto_pi_nhds.mpr tendsto_sbProcess1_prob_eq_third

end ClosedFormExercise

end Papers.arxiv_2504_09728
