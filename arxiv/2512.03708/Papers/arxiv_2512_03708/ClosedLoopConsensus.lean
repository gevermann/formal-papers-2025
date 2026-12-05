module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Loaie Solyman, Aamir Ahmad, Ayman
   El-Badawy, "A Lyapunov-based MPC for Distributed Multi Agent Systems with Time Delays and
   Packet Dropouts using Hidden Markov Models", arXiv:2512.03708 (arXiv:2512.03708v1),
   https://arxiv.org/abs/2512.03708. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_03708.LMPC
public import Papers.arxiv_2512_03708.SemiContinuousHMM

import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Closed-Loop SCHMM-LMPC Global Consensus and Section V.B Benchmarks

This module formalizes (inside `namespace Papers.«arxiv-2512.03708»`) the end-to-end closed-loop
SCHMM-LMPC convergence guarantees and Section V.B numerical design verification from
`arXiv:2512.03708` (`arXiv:2512.03708v1`):

1. **Disagreement-error to global consensus bridge**: on any connected undirected network `G` with
   orthonormal disagreement basis `R`, convergence of the reduced disagreement error to `0` implies
   pairwise state consensus `x k r - x k s → 0` (`tendsto_sub_zero_of_tendsto_reducedCompactError`)
   and, combined with vanishing neighbor prediction errors, drives every local consensus error
   `e_i(k) → 0` and global spread `δ_max(k) → 0`.
2. **Integrated closed-loop SCHMM-LMPC consensus**: connecting `repairedLMPC_theoremOne`,
   `estimatePrevDelay_eq_true_delay_of_unique_match`,
   `predictNeighborState_eq_controlTrajectory_of_eq_delay`, and `superposedError`
   (`closedLoop_consensus_of_repairedStabilityLMI`,
   `closedLoop_consensus_of_eventually_exact_delay_prediction`).
3. **Section V.B parameter analysis and Example 2 non-vacuity witness**: necessary block condition
   `(-(Ω - 1) * Ω).PosDef` (`neg_repairedStabilityLMI_requires_omega_lt_one`), proof that the
   Section V.B initial guess `sectionFiveInitOmega = (1 + 10⁻⁶) I` is strictly positive definite
   yet infeasible as a solved LMI (`not_neg_repairedStabilityLMI_sectionFiveInitOmega`), and an
   explicit joint non-vacuity witness on the 7-agent, 6-state, 4-input distributed graph
   `exampleTwoDistributedGraph` stabilizing an open-loop unstable plant
   (`exists_joint_witness_exampleTwoDistributedGraph`).

## Main declarations

* `tendsto_sub_zero_of_tendsto_reducedCompactError`,
  `tendsto_localConsensusError_and_maxConsensusPointDiff_zero_of_tendsto_reducedCompactError`,
  `closedLoop_consensus_of_repairedStabilityLMI`,
  `closedLoop_consensus_of_eventually_exact_delay_prediction`.
* `sectionFiveInitOmega`, `sectionFiveInitAlpha`, `sectionFiveInitPi`,
  `neg_repairedStabilityLMI_requires_omega_lt_one`,
  `not_neg_repairedStabilityLMI_sectionFiveInitOmega`,
  `exists_joint_witness_exampleTwoDistributedGraph`.

## Source correspondence

Corresponds to `arXiv:2512.03708` (`arXiv:2512.03708v1`, `bare_jrnl_new_sample4.tex`):
* Section III.A–C & IV.A–B (`\eqref{eq1002}`, `\eqref{eq1003}`, Theorem 1):
  `closedLoop_consensus_of_repairedStabilityLMI`,
  `closedLoop_consensus_of_eventually_exact_delay_prediction`.
* Section V.B (`\label{sec4}`, `\label{q2}`): `sectionFiveInitOmega`, `sectionFiveInitAlpha`,
  `sectionFiveInitPi`, `not_neg_repairedStabilityLMI_sectionFiveInitOmega`,
  `exists_joint_witness_exampleTwoDistributedGraph`.
-/

namespace Papers.arxiv_2512_03708

open Filter
open scoped Topology Kronecker Matrix

/-! ### Private Helpers -/

section Helpers

private lemma isSymm_of_posDef {d : Type*} {M : Matrix d d ℝ} (hM : M.PosDef) : M.IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp hM.isHermitian

private lemma matrix_inv_one {d : Type*} [Fintype d] [DecidableEq d] :
    (1 : Matrix d d ℝ)⁻¹ = 1 :=
  Matrix.inv_eq_right_inv (Matrix.mul_one 1)

private lemma inv_smul_eq_of_isUnit {d : Type*} [Fintype d] [DecidableEq d] {M : Matrix d d ℝ}
    (hM : IsUnit M) {c : ℝ} (hc : c ≠ 0) : (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
    Matrix.mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp hM)]

private lemma kron_mul_kron_inv_cancel_left {κ n : Type*} [Fintype κ] [DecidableEq κ] [Fintype n]
    [DecidableEq n] {M : Matrix κ κ ℝ} (hM : IsUnit M) (A_loc : Matrix n n ℝ) :
    (M ⊗ₖ (1 : Matrix n n ℝ)) * ((1 : Matrix κ κ ℝ) ⊗ₖ A_loc) *
        ((M ⊗ₖ (1 : Matrix n n ℝ))⁻¹) =
      (1 : Matrix κ κ ℝ) ⊗ₖ A_loc := by
  have hinv : (M ⊗ₖ (1 : Matrix n n ℝ))⁻¹ = M⁻¹ ⊗ₖ (1 : Matrix n n ℝ) := by
    rw [Matrix.inv_kronecker, matrix_inv_one]
  rw [hinv, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp hM)]

private lemma kron_inv_mul_kron_cancel {κ n m q : Type*} [Fintype κ] [DecidableEq κ] [Fintype n]
    [DecidableEq n] [Fintype m] {M : Matrix κ κ ℝ} (hM : IsUnit M) (B : Matrix n m ℝ)
    (K : Matrix m q ℝ) :
    (M ⊗ₖ (1 : Matrix n n ℝ)) * ((1 : Matrix κ κ ℝ) ⊗ₖ B) * (M⁻¹ ⊗ₖ K) =
      (1 : Matrix κ κ ℝ) ⊗ₖ (B * K) := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    Matrix.mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp hM), Matrix.one_mul]

private lemma tendsto_sum_zero {α : Type*} (s : Finset α) {f : α → ℕ → ℝ}
    (hf : ∀ a ∈ s, Filter.Tendsto (f a) Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun k ↦ ∑ a ∈ s, f a k) Filter.atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma kronecker_one_mulVec_apply {α β γ : Type*} [Fintype β] [Fintype γ] [DecidableEq γ]
    (M : Matrix α β ℝ) (X : β × γ → ℝ) (a : α) (c : γ) :
    ((M ⊗ₖ (1 : Matrix γ γ ℝ)) *ᵥ X) (a, c) = (M *ᵥ fun b ↦ X (b, c)) a := by
  simp only [Matrix.mulVec, dotProduct, Matrix.kronecker_apply, Matrix.one_apply,
    ← Finset.univ_product_univ, Finset.sum_product, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma consensusProj_kronecker_sub {V n : Type*} [Fintype V] [DecidableEq V] [Fintype n]
    [DecidableEq n] (x : V → n → ℝ) (r s : V) (c : n) :
    ((Matrix.consensusProjMatrix V ⊗ₖ (1 : Matrix n n ℝ)) *ᵥ stackStates x) (r, c) -
      ((Matrix.consensusProjMatrix V ⊗ₖ (1 : Matrix n n ℝ)) *ᵥ stackStates x) (s, c) =
    x r c - x s c := by
  rw [kronecker_one_mulVec_apply, kronecker_one_mulVec_apply]
  simp only [stackStates_apply, Matrix.consensusProjMatrix_mulVec_apply]
  ring

private lemma localConsensusError_eq_inv_card_mul_sum {V n : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (x : V → n → ℝ) (xHat : V → V → n → ℝ)
    (i : V) (c : n) :
    localConsensusError G x xHat i c =
      ((closedNeighborhood G i).card : ℝ)⁻¹ *
        ∑ j ∈ G.neighborFinset i,
          ((x i c - x j c) + networkPredictionError (x j) (xHat i j) c) := by
  have hcard_ne : ((closedNeighborhood G i).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_closedNeighborhood_pos G i).ne'
  have hcard_eq : ((closedNeighborhood G i).card : ℝ) = (G.neighborFinset i).card + 1 := by
    rw [card_closedNeighborhood_eq_degree_add_one, ← G.card_neighborFinset_eq_degree]
    push_cast; rfl
  rw [localConsensusError_apply, localConsensusPoint_apply]
  have hsum : ∑ j ∈ G.neighborFinset i,
      ((x i c - x j c) + networkPredictionError (x j) (xHat i j) c) =
      ((G.neighborFinset i).card : ℝ) * x i c - ∑ j ∈ G.neighborFinset i, xHat i j c := by
    simp only [networkPredictionError_apply, sub_add_sub_cancel, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul]
  rw [hsum]
  field_simp [hcard_ne]
  rw [hcard_eq]
  ring

end Helpers

/-! ### 1. End-to-End Closed-Loop Consensus -/

section ClosedLoopConsensus

public section

/-- On a connected undirected network `G`, if the reduced disagreement error
`((Rᵀ * normalizedLaplacianMatrix G * R) ⊗ₖ I_n) *ᵥ ((Rᵀ ⊗ₖ I_n) *ᵥ stackStates (x k))`
converges to `0` as `k → ∞`, then all pairwise agent state differences `x k r - x k s` converge to
`0`. -/
theorem tendsto_sub_zero_of_tendsto_reducedCompactError {V κ n : Type*}
    [Fintype V] [Nonempty V] [DecidableEq V] [Fintype κ] [DecidableEq κ]
    [Fintype n] [DecidableEq n] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {R : Matrix V κ ℝ} (hR : Matrix.IsDisagreementBasis R)
    {x : ℕ → V → n → ℝ}
    (hErr : Filter.Tendsto
      (fun k : ℕ ↦ ((Rᵀ * normalizedLaplacianMatrix G * R) ⊗ₖ (1 : Matrix n n ℝ)) *ᵥ
        ((Rᵀ ⊗ₖ (1 : Matrix n n ℝ)) *ᵥ stackStates (x k)))
      Filter.atTop (𝓝 0)) :
    ∀ r s : V, Filter.Tendsto (fun k : ℕ ↦ x k r - x k s) Filter.atTop (𝓝 0) := by
  let A_e : Matrix (κ × n) (κ × n) ℝ :=
    (Rᵀ * normalizedLaplacianMatrix G * R) ⊗ₖ (1 : Matrix n n ℝ)
  have hContInv : Continuous (fun v : κ × n → ℝ ↦ A_e⁻¹ *ᵥ v) := by fun_prop
  have hz : Filter.Tendsto (fun k : ℕ ↦ (Rᵀ ⊗ₖ (1 : Matrix n n ℝ)) *ᵥ stackStates (x k))
      Filter.atTop (𝓝 0) := by
    have hinv := (hContInv.tendsto 0).comp hErr
    rw [Matrix.mulVec_zero] at hinv
    exact hinv.congr fun k ↦
      disagreementCoords_eq_inv_mulVec_reducedCompactError hG hR
        ((Rᵀ ⊗ₖ (1 : Matrix n n ℝ)) *ᵥ stackStates (x k))
  have hContProj : Continuous (fun v : κ × n → ℝ ↦ (R ⊗ₖ (1 : Matrix n n ℝ)) *ᵥ v) := by
    fun_prop
  have hproj : Filter.Tendsto
      (fun k : ℕ ↦ (Matrix.consensusProjMatrix V ⊗ₖ (1 : Matrix n n ℝ)) *ᵥ stackStates (x k))
      Filter.atTop (𝓝 0) := by
    have hp := (hContProj.tendsto 0).comp hz
    rw [Matrix.mulVec_zero] at hp
    refine hp.congr fun k ↦ ?_
    dsimp only [Function.comp_def]
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, hR.mul_transpose, Matrix.mul_one]
  intro r s
  refine tendsto_pi_nhds.mpr fun c ↦ ?_
  rw [Pi.zero_apply]
  have hr : Filter.Tendsto
      (fun k : ℕ ↦ ((Matrix.consensusProjMatrix V ⊗ₖ (1 : Matrix n n ℝ)) *ᵥ stackStates (x k))
        (r, c))
      Filter.atTop (𝓝 0) := by
    simpa only [Pi.zero_apply] using (tendsto_pi_nhds.mp hproj) (r, c)
  have hs : Filter.Tendsto
      (fun k : ℕ ↦ ((Matrix.consensusProjMatrix V ⊗ₖ (1 : Matrix n n ℝ)) *ᵥ stackStates (x k))
        (s, c))
      Filter.atTop (𝓝 0) := by
    simpa only [Pi.zero_apply] using (tendsto_pi_nhds.mp hproj) (s, c)
  have hdiff := hr.sub hs
  rw [sub_zero] at hdiff
  exact hdiff.congr fun k ↦
    (consensusProj_kronecker_sub (x k) r s c).trans (Pi.sub_apply (x k r) (x k s) c).symm

/-- Combined topological and prediction-error convergence: if the reduced disagreement error
converges to `0` on a connected graph `G` and every edge prediction error
`networkPredictionError (x k j) (xHat k i j)` converges to `0`, then every local consensus error
`e_i(k)` and the global spread `δ_max(k)` converge to `0`. -/
theorem tendsto_localConsensusError_and_maxConsensusPointDiff_zero_of_tendsto_reducedCompactError
    {V κ n : Type*} [Fintype V] [Nonempty V] [DecidableEq V] [Fintype κ] [DecidableEq κ]
    [Fintype n] [DecidableEq n] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {R : Matrix V κ ℝ} (hR : Matrix.IsDisagreementBasis R)
    {x : ℕ → V → n → ℝ} {xHat : ℕ → V → V → n → ℝ}
    (hErr : Filter.Tendsto
      (fun k : ℕ ↦ ((Rᵀ * normalizedLaplacianMatrix G * R) ⊗ₖ (1 : Matrix n n ℝ)) *ᵥ
        ((Rᵀ ⊗ₖ (1 : Matrix n n ℝ)) *ᵥ stackStates (x k)))
      Filter.atTop (𝓝 0))
    (hPred : ∀ i : V, ∀ j ∈ G.neighborFinset i,
      Filter.Tendsto (fun k : ℕ ↦ networkPredictionError (x k j) (xHat k i j))
        Filter.atTop (𝓝 0)) :
    (∀ r s : V, Filter.Tendsto (fun k : ℕ ↦ x k r - x k s) Filter.atTop (𝓝 0)) ∧
      (∀ i : V, Filter.Tendsto (fun k : ℕ ↦ localConsensusError G (x k) (xHat k) i)
        Filter.atTop (𝓝 0)) ∧
      Filter.Tendsto (fun k : ℕ ↦ maxConsensusPointDiff G (x k) (xHat k)) Filter.atTop (𝓝 0) := by
  have hx := tendsto_sub_zero_of_tendsto_reducedCompactError hG hR hErr
  have he : ∀ i : V, Filter.Tendsto (fun k : ℕ ↦ localConsensusError G (x k) (xHat k) i)
      Filter.atTop (𝓝 0) := by
    intro i
    refine tendsto_pi_nhds.mpr fun c ↦ ?_
    rw [Pi.zero_apply]
    have hsum : Filter.Tendsto
        (fun k ↦ ∑ j ∈ G.neighborFinset i,
          ((x k i c - x k j c) + networkPredictionError (x k j) (xHat k i j) c))
        Filter.atTop (𝓝 0) :=
      tendsto_sum_zero (G.neighborFinset i) fun j hj ↦ by
        have h1 : Filter.Tendsto (fun k ↦ x k i c - x k j c) Filter.atTop (𝓝 0) := by
          simpa only [Pi.sub_apply, Pi.zero_apply] using (tendsto_pi_nhds.mp (hx i j)) c
        have h2 : Filter.Tendsto (fun k ↦ networkPredictionError (x k j) (xHat k i j) c)
            Filter.atTop (𝓝 0) := by
          simpa only [Pi.zero_apply] using (tendsto_pi_nhds.mp (hPred i j hj)) c
        simpa using h1.add h2
    have hscaled : Filter.Tendsto
        (fun k ↦ ((closedNeighborhood G i).card : ℝ)⁻¹ *
          ∑ j ∈ G.neighborFinset i,
            ((x k i c - x k j c) + networkPredictionError (x k j) (xHat k i j) c))
        Filter.atTop (𝓝 0) := by
      simpa using hsum.const_mul ((closedNeighborhood G i).card : ℝ)⁻¹
    exact hscaled.congr fun k ↦ (localConsensusError_eq_inv_card_mul_sum G (x k) (xHat k) i c).symm
  have hcons := tendsto_sub_zero_and_maxConsensusPointDiff_zero_of_tendsto_localConsensusError
    G hG x xHat he hPred
  exact ⟨hcons.1, he, hcons.2⟩

/-- **End-to-End Closed-Loop SCHMM-LMPC Global Consensus Theorem**: on any connected undirected
network `G` with disagreement basis `R`, if the reduced disagreement error system evolves under
the closed-loop feedback gain `K = Π Ω⁻¹` satisfying the repaired LMPC LMIs and neighbor delay
prediction errors `networkPredictionError (x k j) (xHat k i j)` vanish asymptotically, then:
1. all agents achieve asymptotic global state consensus (`x k r - x k s → 0`);
2. every local consensus error vanishes (`e_i(k) → 0`);
3. the local-consensus-point spread vanishes (`δ_max(k) → 0`);
4. the closed-loop Lyapunov candidate obeys `V(e_red(k)) ≤ α` for all `k`. -/
theorem closedLoop_consensus_of_repairedStabilityLMI {V κ n m : Type*}
    [Fintype V] [Nonempty V] [DecidableEq V] [Fintype κ] [DecidableEq κ]
    [Fintype n] [DecidableEq n] [Fintype m] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {R : Matrix V κ ℝ} (hR : Matrix.IsDisagreementBasis R)
    {α : ℝ} (hα : 0 < α) (A_c : Matrix (κ × n) (κ × n) ℝ) (B_c : Matrix (κ × n) (κ × m) ℝ)
    {Ω : Matrix (κ × n) (κ × n) ℝ} (hΩ : Ω.PosDef) (PiMat : Matrix (κ × m) (κ × n) ℝ)
    {x : ℕ → V → n → ℝ} {xHat : ℕ → V → V → n → ℝ}
    (hDyn : ∀ k : ℕ,
      let A_e := (Rᵀ * normalizedLaplacianMatrix G * R) ⊗ₖ (1 : Matrix n n ℝ)
      let e_red := fun t ↦ A_e *ᵥ ((Rᵀ ⊗ₖ (1 : Matrix n n ℝ)) *ᵥ stackStates (x t))
      e_red (k + 1) =
        (A_e * A_c * A_e⁻¹) *ᵥ e_red k + (A_e * B_c) *ᵥ (feedbackGain PiMat Ω *ᵥ e_red k))
    (hBound : (repairedBoundLMI α Ω
      (((Rᵀ * normalizedLaplacianMatrix G * R) ⊗ₖ (1 : Matrix n n ℝ)) *ᵥ
        ((Rᵀ ⊗ₖ (1 : Matrix n n ℝ)) *ᵥ stackStates (x 0)))).PosSemidef)
    (hStab : (-repairedStabilityLMI
      ((Rᵀ * normalizedLaplacianMatrix G * R) ⊗ₖ (1 : Matrix n n ℝ)) A_c B_c Ω PiMat).PosDef)
    (hPred : ∀ i : V, ∀ j ∈ G.neighborFinset i,
      Filter.Tendsto (fun k : ℕ ↦ networkPredictionError (x k j) (xHat k i j))
        Filter.atTop (𝓝 0)) :
    let A_e := (Rᵀ * normalizedLaplacianMatrix G * R) ⊗ₖ (1 : Matrix n n ℝ)
    let e_red := fun t ↦ A_e *ᵥ ((Rᵀ ⊗ₖ (1 : Matrix n n ℝ)) *ᵥ stackStates (x t))
    (∀ r s : V, Filter.Tendsto (fun k : ℕ ↦ x k r - x k s) Filter.atTop (𝓝 0)) ∧
      (∀ i : V, Filter.Tendsto (fun k : ℕ ↦ localConsensusError G (x k) (xHat k) i)
        Filter.atTop (𝓝 0)) ∧
      Filter.Tendsto (fun k : ℕ ↦ maxConsensusPointDiff G (x k) (xHat k)) Filter.atTop (𝓝 0) ∧
      (∀ k : ℕ, lyapunovCandidate Ω⁻¹ (e_red k) ≤ α) := by
  intro A_e e_red
  let A_cl := closedLoopErrorMatrix A_e A_c B_c (feedbackGain PiMat Ω)
  have he_pow : ∀ k : ℕ, e_red k = (A_cl ^ k) *ᵥ e_red 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk : e_red (k + 1) =
          (A_e * A_c * A_e⁻¹) *ᵥ e_red k + (A_e * B_c) *ᵥ (feedbackGain PiMat Ω *ᵥ e_red k) :=
        hDyn k
      rw [hk, ← closedLoopErrorMatrix_mulVec, ih, Matrix.mulVec_mulVec, ← pow_succ']
  have hT1 := repairedLMPC_theoremOne hα A_e A_c B_c hΩ PiMat (e_red 0) hBound hStab
  have hErr : Filter.Tendsto e_red Filter.atTop (𝓝 0) :=
    hT1.2.2.2.2.1.congr fun k ↦ (he_pow k).symm
  have hCons :=
    tendsto_localConsensusError_and_maxConsensusPointDiff_zero_of_tendsto_reducedCompactError
      hG hR hErr hPred
  refine ⟨hCons.1, hCons.2.1, hCons.2.2, fun k ↦ ?_⟩
  rw [he_pow k]
  exact hT1.2.2.2.2.2.2.1 k

/-- **Closed-Loop Consensus with Delay Recovery and Superposed Error Vanishing**: when each agent
tracks neighbor dynamics via open-loop packet rollout `predictNeighborState` and the online delay
predictor `τ_hat` eventually matches the true packet delay `τ_true k i j ≤ k` on every
communication edge, both the superposed error (`SemiContinuousHMM.superposedError`) and all
global/local consensus errors converge to `0`. -/
theorem closedLoop_consensus_of_eventually_exact_delay_prediction {V κ n m : Type*}
    [Fintype V] [Nonempty V] [DecidableEq V] [Fintype κ] [DecidableEq κ]
    [Fintype n] [DecidableEq n] [Fintype m] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {R : Matrix V κ ℝ} (hR : Matrix.IsDisagreementBasis R)
    {α : ℝ} (hα : 0 < α) (A_c : Matrix (κ × n) (κ × n) ℝ) (B_c : Matrix (κ × n) (κ × m) ℝ)
    {Ω : Matrix (κ × n) (κ × n) ℝ} (hΩ : Ω.PosDef) (PiMat : Matrix (κ × m) (κ × n) ℝ)
    (A : V → Matrix n n ℝ) (B : V → Matrix n m ℝ) (x₀ : V → n → ℝ) (u_act : V → ℕ → m → ℝ)
    {x : ℕ → V → n → ℝ}
    (hx : ∀ j : V, (fun k ↦ x k j) = Matrix.controlTrajectory (A j) (B j) (x₀ j) (u_act j))
    (τ_true : ℕ → V → V → ℕ) (τ_hat : ℕ → V → V → ℕ)
    (hτ_le : ∀ k i j, τ_true k i j ≤ k)
    (hτ_match : ∀ i : V, ∀ j ∈ G.neighborFinset i,
      ∃ K₀ : ℕ, ∀ k ≥ K₀, τ_hat k i j = τ_true k i j)
    (xHat : ℕ → V → V → n → ℝ)
    (hxHat : ∀ k i j, xHat k i j =
      predictNeighborState (A j) (B j) (x (k - τ_true k i j) j)
        (fun s ↦ u_act j (k - τ_true k i j + s)) (τ_hat k i j))
    (hDyn : ∀ k : ℕ,
      let A_e := (Rᵀ * normalizedLaplacianMatrix G * R) ⊗ₖ (1 : Matrix n n ℝ)
      let e_red := fun t ↦ A_e *ᵥ ((Rᵀ ⊗ₖ (1 : Matrix n n ℝ)) *ᵥ stackStates (x t))
      e_red (k + 1) =
        (A_e * A_c * A_e⁻¹) *ᵥ e_red k + (A_e * B_c) *ᵥ (feedbackGain PiMat Ω *ᵥ e_red k))
    (hBound : (repairedBoundLMI α Ω
      (((Rᵀ * normalizedLaplacianMatrix G * R) ⊗ₖ (1 : Matrix n n ℝ)) *ᵥ
        ((Rᵀ ⊗ₖ (1 : Matrix n n ℝ)) *ᵥ stackStates (x 0)))).PosSemidef)
    (hStab : (-repairedStabilityLMI
      ((Rᵀ * normalizedLaplacianMatrix G * R) ⊗ₖ (1 : Matrix n n ℝ)) A_c B_c Ω PiMat).PosDef) :
    (∀ r s : V, Filter.Tendsto (fun k : ℕ ↦ x k r - x k s) Filter.atTop (𝓝 0)) ∧
      (∀ i : V, Filter.Tendsto (fun k : ℕ ↦ localConsensusError G (x k) (xHat k) i)
        Filter.atTop (𝓝 0)) ∧
      (∀ i : V, ∀ j ∈ G.neighborFinset i,
        Filter.Tendsto (fun k : ℕ ↦
          SemiContinuousHMM.superposedError (localConsensusError G (x k) (xHat k) i)
            (networkPredictionError (x k j) (xHat k i j)))
          Filter.atTop (𝓝 0)) ∧
      Filter.Tendsto (fun k : ℕ ↦ maxConsensusPointDiff G (x k) (xHat k)) Filter.atTop (𝓝 0) := by
  have hPred : ∀ i : V, ∀ j ∈ G.neighborFinset i,
      Filter.Tendsto (fun k : ℕ ↦ networkPredictionError (x k j) (xHat k i j))
        Filter.atTop (𝓝 0) := by
    intro i j hj
    obtain ⟨K₀, hK₀⟩ := hτ_match i j hj
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop K₀] with k hk
    rw [hxHat k i j]
    exact (networkPredictionError_eq_zero_of_eq_delay (hx j) (hτ_le k i j) rfl rfl
      (hK₀ k hk)).symm
  have hMain := closedLoop_consensus_of_repairedStabilityLMI hG hR hα A_c B_c hΩ PiMat
    hDyn hBound hStab hPred
  refine ⟨hMain.1, hMain.2.1, fun i j hj ↦ ?_, hMain.2.2.1⟩
  exact SemiContinuousHMM.tendsto_superposedError_zero (hMain.2.1 i) (hPred i j hj)

end

end ClosedLoopConsensus

/-! ### 2. Section V.B Parameter Analysis and Distributed Example 2 Joint Witness -/

section SectionFiveBenchmarks

public section

/-- Section V.B initial guess matrix $\Omega_0 = (1 + 10^{-6}) I$. -/
noncomputable def sectionFiveInitOmega (d : Type*) [DecidableEq d] : Matrix d d ℝ :=
  ((1 : ℝ) + (1 : ℝ) / 10 ^ 6) • (1 : Matrix d d ℝ)

/-- Unfolding identity for `sectionFiveInitOmega`. -/
theorem sectionFiveInitOmega_def (d : Type*) [DecidableEq d] :
    sectionFiveInitOmega d = ((1 : ℝ) + (1 : ℝ) / 10 ^ 6) • (1 : Matrix d d ℝ) := by rfl

/-- Section V.B Lyapunov level parameter $\alpha_0 = 10^{-3}$. -/
noncomputable def sectionFiveInitAlpha : ℝ := (1 : ℝ) / 10 ^ 3

/-- Unfolding identity for `sectionFiveInitAlpha`. -/
theorem sectionFiveInitAlpha_def : sectionFiveInitAlpha = (1 : ℝ) / 10 ^ 3 := by rfl

/-- Section V.B initial guess matrix $\Pi_0 = 1_{u \times d}$. -/
def sectionFiveInitPi (u d : Type*) : Matrix u d ℝ :=
  Matrix.of fun _ _ ↦ 1

/-- Entrywise evaluation of `sectionFiveInitPi`. -/
@[simp]
theorem sectionFiveInitPi_apply {u d : Type*} (i : u) (j : d) :
    sectionFiveInitPi u d i j = 1 := by rfl

/-- Any feasible solution to `(-repairedStabilityLMI A_e A_c B_c Ω PiMat).PosDef` must satisfy
`(-((Ω - 1) * Ω)).PosDef` (from the $(1,1)$ diagonal block) and `(Ω⁻¹ - 1).PosDef` (from
$P_v - A_{\mathrm{cl}}^\top P_v A_{\mathrm{cl}} - I > 0$). -/
theorem neg_repairedStabilityLMI_requires_omega_lt_one {d u : Type*} [Fintype d] [DecidableEq d]
    [Fintype u] (A_e A_c : Matrix d d ℝ) (B_c : Matrix d u ℝ) {Ω : Matrix d d ℝ} (hΩ : Ω.PosDef)
    (PiMat : Matrix u d ℝ) (hStab : (-repairedStabilityLMI A_e A_c B_c Ω PiMat).PosDef) :
    (-((Ω - 1) * Ω)).PosDef ∧ (Ω⁻¹ - 1).PosDef := by
  have h11 : (-((Ω - 1) * Ω)).PosDef := by
    have hHerm : (-((Ω - 1) * Ω)).IsHermitian := by
      have hsymm : Ωᵀ = Ω := (isSymm_of_posDef hΩ).eq
      rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_neg,
        Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one, hsymm, Matrix.sub_mul,
        Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
    let z : d ⊕ d → ℝ := Sum.elim x 0
    have hz : z ≠ 0 := fun h0 ↦ hx (funext fun i ↦ congrFun h0 (Sum.inl i))
    have hpos := hStab.dotProduct_mulVec_pos hz
    have hquad : z ⬝ᵥ ((-repairedStabilityLMI A_e A_c B_c Ω PiMat) *ᵥ z) =
        x ⬝ᵥ ((-((Ω - 1) * Ω)) *ᵥ x) := by
      simp [z, repairedStabilityLMI_def, dotProduct, Matrix.mulVec, Matrix.fromBlocks]
    simpa [star_trivial, hquad] using hpos
  have hStein : (Matrix.steinLinearMap
      (closedLoopErrorMatrix A_e A_c B_c (feedbackGain PiMat Ω)) Ω⁻¹ - 1).PosDef :=
    (neg_repairedStabilityLMI_posDef_iff A_e A_c B_c hΩ PiMat).mp hStab
  have hP1 : (Ω⁻¹ - 1).PosDef := by
    let A_cl := closedLoopErrorMatrix A_e A_c B_c (feedbackGain PiMat Ω)
    have hsub : (Ω⁻¹ - 1) - (Matrix.steinLinearMap A_cl Ω⁻¹ - 1) = A_clᵀ * Ω⁻¹ * A_cl := by
      rw [Matrix.steinLinearMap_apply]; abel
    have hpsd : ((Ω⁻¹ - 1) - (Matrix.steinLinearMap A_cl Ω⁻¹ - 1)).PosSemidef := by
      rw [hsub]
      have hct : A_clᵀ * Ω⁻¹ * A_cl = A_clᴴ * Ω⁻¹ * A_cl := by
        rw [Matrix.conjTranspose_eq_transpose_of_trivial]
      rw [hct]
      exact hΩ.inv.posSemidef.conjTranspose_mul_mul_same A_cl
    exact Matrix.posDef_of_posDef_of_posSemidef_sub hStein hpsd
  exact ⟨h11, hP1⟩

/-- The Section V.B initial guess `sectionFiveInitOmega d = (1 + 10⁻⁶) I` is strictly positive
definite yet violates the $(1,1)$-block condition of `repairedStabilityLMI` on any nonempty index
type `d` (consistent with its role as an infeasible initial seed rather than a solved LMI point). -/
theorem not_neg_repairedStabilityLMI_sectionFiveInitOmega {d u : Type*} [Fintype d] [Nonempty d]
    [DecidableEq d] [Fintype u] (A_e A_c : Matrix d d ℝ) (B_c : Matrix d u ℝ)
    (PiMat : Matrix u d ℝ) :
    (sectionFiveInitOmega d).PosDef ∧
      ¬ (-repairedStabilityLMI A_e A_c B_c (sectionFiveInitOmega d) PiMat).PosDef := by
  have hΩ : (sectionFiveInitOmega d).PosDef := by
    rw [sectionFiveInitOmega_def]
    exact Matrix.PosDef.one.smul (by norm_num)
  refine ⟨hΩ, fun hStab ↦ ?_⟩
  have h11 := (neg_repairedStabilityLMI_requires_omega_lt_one A_e A_c B_c hΩ PiMat hStab).1
  obtain ⟨i₀⟩ := ‹Nonempty d›
  let e : d → ℝ := Pi.single i₀ (1 : ℝ)
  have he : e ≠ 0 := fun h0 ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [e] using congrFun h0 i₀)
  have hpos :
      0 < e ⬝ᵥ ((-((sectionFiveInitOmega d - 1) * sectionFiveInitOmega d)) *ᵥ e) := by
    simpa [star_trivial] using h11.dotProduct_mulVec_pos he
  have hval :
      e ⬝ᵥ ((-((sectionFiveInitOmega d - 1) * sectionFiveInitOmega d)) *ᵥ e) =
        -(((1 : ℝ) / 10 ^ 6) * ((1 : ℝ) + (1 : ℝ) / 10 ^ 6)) := by
    have hmat : -((sectionFiveInitOmega d - 1) * sectionFiveInitOmega d) =
        (-(((1 : ℝ) / 10 ^ 6) * ((1 : ℝ) + (1 : ℝ) / 10 ^ 6))) • (1 : Matrix d d ℝ) := by
      rw [sectionFiveInitOmega_def]
      nth_rw 2 [← one_smul ℝ (1 : Matrix d d ℝ)]
      rw [← sub_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← neg_smul]
      norm_num
    rw [hmat, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp [e]
  rw [hval] at hpos
  norm_num at hpos

/-- **Joint Non-Vacuity Witness on Section V.B Example 2 (`exampleTwoDistributedGraph`, $N = 7$,
$n = 6$, $m = 4$)**: there exist a genuinely distributed connected 7-agent network, an invertible
6-mode reduced error operator `A_e`, an open-loop unstable nonzero plant `(A_c, B_c)`, a nonzero
feedback gain matrix `Π`, a positive definite matrix `Ω`, a scalar `α > 0`, and a nonzero initial
error `E₀` jointly satisfying both repaired LMIs strictly (`PosDef`), yielding Schur stability,
asymptotic error decay to `0`, and strict Lyapunov decrease. -/
theorem exists_joint_witness_exampleTwoDistributedGraph :
    let R := Matrix.householderDisagreementBasis 6
    let A_e : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℝ :=
      (Rᵀ * normalizedLaplacianMatrix exampleTwoDistributedGraph * R) ⊗ₖ
        (1 : Matrix (Fin 6) (Fin 6) ℝ)
    ∃ (A_c : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℝ)
      (B_c : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 4) ℝ)
      (Ω : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℝ)
      (PiMat : Matrix (Fin 6 × Fin 4) (Fin 6 × Fin 6) ℝ)
      (α : ℝ) (E₀ : Fin 6 × Fin 6 → ℝ),
      exampleTwoDistributedGraph.Connected ∧
        (∀ i : Fin 7, closedNeighborhood exampleTwoDistributedGraph i ≠ Finset.univ) ∧
        IsUnit A_e ∧ 0 < α ∧ Ω.PosDef ∧
        A_c ≠ 0 ∧ ¬ A_c.IsSchurStable ∧ B_c ≠ 0 ∧ PiMat ≠ 0 ∧ E₀ ≠ 0 ∧
        (repairedBoundLMI α Ω E₀).PosDef ∧
        (-repairedStabilityLMI A_e A_c B_c Ω PiMat).PosDef ∧
        (closedLoopErrorMatrix A_e A_c B_c (feedbackGain PiMat Ω)).IsSchurStable ∧
        Filter.Tendsto
          (fun k : ℕ ↦ (closedLoopErrorMatrix A_e A_c B_c (feedbackGain PiMat Ω)) ^ k *ᵥ E₀)
          Filter.atTop (𝓝 0) ∧
        (∀ k : ℕ,
          lyapunovCandidate Ω⁻¹
            ((closedLoopErrorMatrix A_e A_c B_c (feedbackGain PiMat Ω)) ^ (k + 1) *ᵥ E₀) <
          lyapunovCandidate Ω⁻¹
            ((closedLoopErrorMatrix A_e A_c B_c (feedbackGain PiMat Ω)) ^ k *ᵥ E₀)) := by
  intro R A_e
  let M : Matrix (Fin 6) (Fin 6) ℝ :=
    Rᵀ * normalizedLaplacianMatrix exampleTwoDistributedGraph * R
  have hM : IsUnit M := isUnit_reducedNormalizedLaplacian exampleTwoDistributedGraph_connected
    (Matrix.isDisagreementBasis_householderDisagreementBasis 6)
  have hAe : IsUnit A_e := isUnit_reducedCompactErrorMatrix exampleTwoDistributedGraph_connected
    (Matrix.isDisagreementBasis_householderDisagreementBasis 6)
  let A_loc : Matrix (Fin 6) (Fin 6) ℝ :=
    Matrix.diagonal ![3 / 2, 3 / 2, 3 / 2, 3 / 2, 1 / 2, 1 / 2]
  let B_loc : Matrix (Fin 6) (Fin 4) ℝ :=
    Matrix.of fun i j ↦ if i.val = j.val then 1 else 0
  let K_loc : Matrix (Fin 4) (Fin 6) ℝ :=
    Matrix.of fun j i ↦ if j.val = i.val then -1 else 0
  let A_c : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℝ := (1 : Matrix (Fin 6) (Fin 6) ℝ) ⊗ₖ A_loc
  let B_c : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 4) ℝ := (1 : Matrix (Fin 6) (Fin 6) ℝ) ⊗ₖ B_loc
  let Ω : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℝ := (1 / 2 : ℝ) • 1
  let PiMat : Matrix (Fin 6 × Fin 4) (Fin 6 × Fin 6) ℝ := (1 / 2 : ℝ) • (M⁻¹ ⊗ₖ K_loc)
  let α : ℝ := 100
  let E₀ : Fin 6 × Fin 6 → ℝ := fun _ ↦ 1
  have hΩ : Ω.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hK : feedbackGain PiMat Ω = M⁻¹ ⊗ₖ K_loc := by
    rw [feedbackGain_def, inv_smul_eq_of_isUnit isUnit_one (by norm_num), matrix_inv_one,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_one]
    norm_num
  have hloc : A_loc + B_loc * K_loc = (1 / 2 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [A_loc, B_loc, K_loc, Matrix.add_apply, Matrix.mul_apply, Matrix.diagonal_apply,
        Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.sum_univ_four] <;>
      norm_num
  have hAcl : closedLoopErrorMatrix A_e A_c B_c (feedbackGain PiMat Ω) = (1 / 2 : ℝ) • 1 := by
    rw [closedLoopErrorMatrix_def, hK]
    change (M ⊗ₖ (1 : Matrix (Fin 6) (Fin 6) ℝ)) * ((1 : Matrix (Fin 6) (Fin 6) ℝ) ⊗ₖ A_loc) *
        (M ⊗ₖ (1 : Matrix (Fin 6) (Fin 6) ℝ))⁻¹ +
      (M ⊗ₖ (1 : Matrix (Fin 6) (Fin 6) ℝ)) * ((1 : Matrix (Fin 6) (Fin 6) ℝ) ⊗ₖ B_loc) *
        (M⁻¹ ⊗ₖ K_loc) = (1 / 2 : ℝ) • 1
    rw [kron_mul_kron_inv_cancel_left hM A_loc, kron_inv_mul_kron_cancel hM B_loc K_loc]
    ext ⟨r₁, r₂⟩ ⟨s₁, s₂⟩
    have hij := congrFun (congrFun hloc r₂) s₂
    simp only [Matrix.add_apply, Matrix.kronecker_apply, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul] at hij ⊢
    by_cases h1 : r₁ = s₁ <;> by_cases h2 : r₂ = s₂ <;>
      simp only [h1, h2, ↓reduceIte, Prod.mk.injEq, and_self, and_false, false_and, one_mul,
        zero_mul, mul_one, mul_zero, add_zero] at hij ⊢ <;> linarith
  have hAc_ne : A_c ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 (0, 0)) (0, 0)
    simp [A_c, A_loc] at h00
  have hAc_unstable : ¬ A_c.IsSchurStable := by
    intro hS
    have hpow : ∀ k : ℕ, (A_c ^ k) (0, 0) (0, 0) = (3 / 2 : ℝ) ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hk : A_c ^ (k + 1) = A_c ^ k * A_c := pow_succ A_c k
        have hcol : ∀ q : Fin 6 × Fin 6, q ≠ (0, 0) → A_c q (0, 0) = 0 := by
          intro ⟨q₁, q₂⟩ hq
          by_cases hq1 : q₁ = 0
          · have hq2 : q₂ ≠ 0 := fun h ↦ hq (Prod.ext hq1 h)
            simp [A_c, A_loc, hq2]
          · simp [A_c, A_loc, hq1]
        rw [hk, Matrix.mul_apply, Finset.sum_eq_single (0, 0)
          (fun q _ hq ↦ by rw [hcol q hq, mul_zero])
          (fun hmem ↦ absurd (Finset.mem_univ _) hmem), ih]
        simp only [A_c, A_loc, Matrix.kronecker_apply, Matrix.one_apply_eq, one_mul,
          Matrix.diagonal_apply_eq, Matrix.cons_val_zero, ← pow_succ]
    have h00 : Filter.Tendsto (fun k : ℕ ↦ (3 / 2 : ℝ) ^ k) Filter.atTop (𝓝 0) := by
      have hraw := (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp (Matrix.isSchurStable_iff.mp hS))
        (0, 0))) (0, 0)
      rw [Matrix.zero_apply] at hraw
      exact hraw.congr hpow
    obtain ⟨k₀, hk₀⟩ := ((tendsto_order.mp h00).2 1 one_pos).exists
    have hge : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ k₀ := one_le_pow₀ (by norm_num)
    linarith
  have hBc_ne : B_c ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 (0, 0)) (0, 0)
    simp [B_c, B_loc] at h00
  have hPi_ne : PiMat ≠ 0 := by
    intro h0
    have hMinv : M⁻¹ ≠ 0 := by
      intro hinv0
      have hid := Matrix.mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp hM)
      rw [hinv0, Matrix.mul_zero] at hid
      exact one_ne_zero (congrFun (congrFun hid.symm 0) 0)
    obtain ⟨i₀, j₀, hij⟩ : ∃ i j : Fin 6, M⁻¹ i j ≠ 0 := by
      by_contra hall; push Not at hall
      exact hMinv (Matrix.ext fun i j ↦ hall i j)
    have h00 : (1 / 2 : ℝ) * (M⁻¹ i₀ j₀ * (-1)) = 0 := by
      simpa [PiMat, K_loc] using congrFun (congrFun h0 (i₀, 0)) (j₀, 0)
    exact hij (by linear_combination -2 * h00)
  have hE0_ne : E₀ ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 (0, 0))
  have hBound : (repairedBoundLMI α Ω E₀).PosDef := by
    rw [repairedBoundLMI_posDef_iff (by norm_num) hΩ E₀, lyapunovCandidate_def]
    dsimp only [Ω]
    rw [inv_smul_eq_of_isUnit isUnit_one (by norm_num), matrix_inv_one]
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Pi.smul_apply, E₀, smul_eq_mul,
      mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul]
    norm_num [α]
  have hStab : (-repairedStabilityLMI A_e A_c B_c Ω PiMat).PosDef := by
    rw [neg_repairedStabilityLMI_posDef_iff A_e A_c B_c hΩ PiMat, hAcl]
    dsimp only [Ω]
    rw [inv_smul_eq_of_isUnit isUnit_one (by norm_num), matrix_inv_one, Matrix.steinLinearMap_apply]
    have hsub :
        ((1 / 2 : ℝ)⁻¹ • (1 : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℝ) -
          ((1 / 2 : ℝ) • 1)ᵀ * ((1 / 2 : ℝ)⁻¹ • 1) * ((1 / 2 : ℝ) • 1) - 1) =
          (1 / 2 : ℝ) • 1 := by
      rw [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, smul_smul, smul_smul, ← sub_smul]
      nth_rw 2 [← one_smul ℝ (1 : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℝ)]
      rw [← sub_smul]
      norm_num
    rw [hsub]
    exact Matrix.PosDef.one.smul (by norm_num)
  have hT1 := repairedLMPC_theoremOne (by norm_num) A_e A_c B_c hΩ PiMat E₀ hBound.posSemidef hStab
  have hpow_half : ∀ k : ℕ,
      (((1 / 2 : ℝ) • (1 : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℝ)) ^ k) =
        ((1 / 2 : ℝ) ^ k) • 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, Matrix.smul_mul, Matrix.one_mul, smul_smul, ← pow_succ]
  refine ⟨A_c, B_c, Ω, PiMat, α, E₀, exampleTwoDistributedGraph_connected,
    closedNeighborhood_exampleTwoDistributedGraph_ne_univ, hAe, by norm_num, hΩ,
    hAc_ne, hAc_unstable, hBc_ne, hPi_ne, hE0_ne, hBound, hStab, hT1.2.2.1, hT1.2.2.2.2.1,
    fun k ↦ hT1.2.2.2.2.2.2.2 k ?_⟩
  rw [hAcl, hpow_half k]
  intro hk0
  have h00 := congrFun hk0 (0, 0)
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, E₀, mul_one,
    Pi.zero_apply] at h00
  exact pow_ne_zero k (by norm_num) h00

end

end SectionFiveBenchmarks

end Papers.arxiv_2512_03708
