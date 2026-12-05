module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Como, Fabio Fagnani, and Anton
   Proskurnikov, "Wisdom of Crowds Through Myopic Self-Confidence Adaptation", arXiv:2506.18195
   (2025-06-22, centrality-game-main.tex), https://arxiv.org/abs/2506.18195.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2506_18195.BestResponseNash

/-!
# Section 6 Numerical Example and Source Discrepancy Counterexamples

Formalization of the 4-agent numerical example from Section 6 (`\label{subsec:exampl}`, lines
838–865) of Como, Fagnani, and Proskurnikov, *Wisdom of Crowds Through Myopic Self-Confidence
Adaptation* (`arXiv:2506.18195`, `centrality-game-main.tex`), together with verified genuine-carrier
counterexamples for the three mathematical errata identified in `centrality-game-main.tex`.

## Source correspondence

* Section 6 (`\label{subsec:exampl}`, `\eqref{eq.p-example}`, lines 838–865):
  `exampleP`, `exampleSigmaSq`, `examplePi`, `centralityVec_exampleP`,
  `example_pi_mul_sigmaSq_ordering`, `example_pareto_ranking`, `example_nashEqSet_eq_paretoSet`.
* Errata counterexamples (`\label{lin-sys}` line 264, `\label{prop:brm}` line 495,
  `\label{prop:reachable}` line 539):
  `erratum_lin_sys_counterexample`, `erratum_prop_brm_min_vs_max_counterexample`,
  `erratum_prop_reachable_global_vs_local_counterexample`.
-/

@[expose] public section

open Matrix
open scoped BigOperators

namespace Papers.arxiv_2506_18195

/-! ### 1. Primitivity helper for finite row-stochastic matrices -/

section Primitivity

private lemma isIrreducible_and_isAperiodic_of_pow_pos {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hSto : P ∈ Matrix.rowStochastic ℝ V) {m₀ : ℕ} (hm₀ : 1 ≤ m₀)
    (hpow : ∀ i j : V, 0 < (P ^ m₀) i j) :
    P.IsIrreducible ∧ P.IsAperiodic := by
  have hnn : ∀ i j : V, 0 ≤ P i j := fun _ _ ↦ Matrix.nonneg_of_mem_rowStochastic hSto
  refine ⟨(Matrix.isIrreducible_iff_forall_hasAccess hnn).mpr fun i j ↦ ⟨m₀, hm₀, hpow i j⟩, ?_⟩
  have hstep : ∀ (r : ℕ) (i j : V), 0 < (P ^ (m₀ + r)) i j := by
    intro r
    induction r with
    | zero => simpa using hpow
    | succ r ih =>
      intro i j
      have hsum : ∑ l : V, P i l = 1 := Matrix.sum_row_of_mem_rowStochastic hSto i
      have hex : ∃ l : V, 0 < P i l := by
        by_contra hall
        push Not at hall
        have hzero : ∑ l : V, P i l = 0 :=
          Finset.sum_eq_zero fun l _ ↦ le_antisymm (hall l) (hnn i l)
        linarith
      obtain ⟨l₀, hl₀⟩ := hex
      have hpow_eq : (P ^ (m₀ + (r + 1))) i j = ∑ l : V, P i l * (P ^ (m₀ + r)) l j := by
        rw [← Nat.add_assoc, pow_succ', Matrix.mul_apply]
      rw [hpow_eq]
      exact lt_of_lt_of_le (mul_pos hl₀ (ih l₀ j))
        (Finset.single_le_sum (f := fun l : V ↦ P i l * (P ^ (m₀ + r)) l j)
          (fun l _ ↦ mul_nonneg (hnn i l) (ih l j).le) (Finset.mem_univ l₀))
  intro x
  refine ⟨m₀, fun k hk ↦ ?_⟩
  rw [← Nat.add_sub_of_le hk]
  exact hstep (k - m₀) x x

end Primitivity

/-! ### 2. Section 6 4-agent numerical example (`\label{subsec:exampl}`, `\eqref{eq.p-example}`) -/

section NumericalExample

/-- The 4-agent row-stochastic influence matrix `P` from `\eqref{eq.p-example}` (0-indexed:
agents `0, 1, 2, 3` correspond to paper agents `1, 2, 3, 4`). -/
noncomputable def exampleP : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1 / 10, 1 / 5, 7 / 10;
     1 / 4, 0, 1 / 4, 1 / 2;
     1 / 2, 1 / 2, 0, 0;
     1 / 5, 0, 4 / 5, 0]

/-- The vector of observation noise variances `σ^2 = (0.32^2, 0.35^2, 0.38^2, 0.29^2)` from
Section 6. -/
noncomputable def exampleSigmaSq : Fin 4 → ℝ :=
  ![(32 / 100 : ℝ) ^ 2, (35 / 100 : ℝ) ^ 2, (38 / 100 : ℝ) ^ 2, (29 / 100 : ℝ) ^ 2]

/-- The exact rational eigenvector centrality vector
`π = (90/359, 64/359, 110/359, 95/359) ≈ (0.2507, 0.1783, 0.3064, 0.2646)` of `exampleP`. -/
noncomputable def examplePi : Fin 4 → ℝ :=
  ![(90 / 359 : ℝ), 64 / 359, 110 / 359, 95 / 359]

theorem exampleP_mem_rowStochastic : exampleP ∈ Matrix.rowStochastic ℝ (Fin 4) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [exampleP] <;> norm_num
  · fin_cases i <;> simp [exampleP, Fin.sum_univ_four] <;> norm_num

private lemma exampleP_sq_pos (i j : Fin 4) : 0 < (exampleP ^ 2) i j := by
  rw [sq, Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [exampleP] <;> norm_num

theorem exampleP_isIrreducible : exampleP.IsIrreducible :=
  (isIrreducible_and_isAperiodic_of_pow_pos exampleP_mem_rowStochastic
    (by decide : 1 ≤ 2) exampleP_sq_pos).1

theorem exampleP_isAperiodic : exampleP.IsAperiodic :=
  (isIrreducible_and_isAperiodic_of_pow_pos exampleP_mem_rowStochastic
    (by decide : 1 ≤ 2) exampleP_sq_pos).2

theorem centralityVec_exampleP : centralityVec exampleP = examplePi := by
  refine (centralityVec_unique exampleP_mem_rowStochastic exampleP_isIrreducible
    (fun i ↦ by fin_cases i <;> simp [examplePi])
    (by simp [examplePi, Fin.sum_univ_four]; norm_num) ?_).symm
  ext j
  rw [Matrix.vecMul, dotProduct, Fin.sum_univ_four]
  fin_cases j <;> simp [examplePi, exampleP] <;> norm_num

theorem exampleSigmaSq_pos (i : Fin 4) : 0 < exampleSigmaSq i := by
  fin_cases i <;> simp [exampleSigmaSq]

theorem exampleSigmaSq_injective : Function.Injective exampleSigmaSq := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [exampleSigmaSq] at hij ⊢ <;> norm_num at hij

/-- Exact ordering of `[π]σ^2` entries in Section 6:
`π_2 σ_2^2 < π_4 σ_4^2 < π_1 σ_1^2 < π_3 σ_3^2` (in 1-based indexing). -/
theorem example_pi_mul_sigmaSq_ordering :
    centralityVec exampleP 1 * exampleSigmaSq 1 <
      centralityVec exampleP 3 * exampleSigmaSq 3 ∧
    centralityVec exampleP 3 * exampleSigmaSq 3 <
      centralityVec exampleP 0 * exampleSigmaSq 0 ∧
    centralityVec exampleP 0 * exampleSigmaSq 0 <
      centralityVec exampleP 2 * exampleSigmaSq 2 := by
  rw [centralityVec_exampleP]
  simp only [examplePi, exampleSigmaSq, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three]
  norm_num

/-- For every Pareto-optimal profile `z ∈ Z*` of the 4-agent example, agent 2 (`index 1`) holds the
strictly highest self-confidence and agent 3 (`index 2`) holds the strictly lowest self-confidence,
even though agent 2 is neither the most central nor the wisest. -/
theorem example_pareto_ranking {z : Fin 4 → ℝ} (hz : z ∈ paretoSet exampleP exampleSigmaSq) :
    z 2 < z 0 ∧ z 0 < z 3 ∧ z 3 < z 1 := by
  rw [mem_paretoSet_iff] at hz
  obtain ⟨α, hα, hz_eq⟩ := hz
  have hord := example_pi_mul_sigmaSq_ordering
  rw [hz_eq 2, hz_eq 0, hz_eq 3, hz_eq 1]
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [hα.1, hord.2.2]
  · nlinarith [hα.1, hord.2.1]
  · nlinarith [hα.1, hord.1]

/-- By Corollary 1 (`strictNashEqSet_eq_paretoSet`), since the variances in `exampleSigmaSq` are
pairwise distinct, every Nash equilibrium of the 4-agent network is strict and coincides with
`Z*`. -/
theorem example_nashEqSet_eq_paretoSet :
    nashEqSet exampleP exampleSigmaSq = paretoSet exampleP exampleSigmaSq ∧
      strictNashEqSet exampleP exampleSigmaSq = paretoSet exampleP exampleSigmaSq := by
  have hcor := strictNashEqSet_eq_paretoSet exampleP_mem_rowStochastic exampleP_isIrreducible
    exampleP_isAperiodic exampleSigmaSq_pos
  exact ⟨hcor.2 exampleSigmaSq_injective, hcor.1⟩

end NumericalExample

/-! ### 3. Verified genuine-carrier counterexamples for source discrepancies -/

section ErrataCounterexamples

/-- Symmetric two-agent doubly stochastic influence matrix `P_{ij} = 1/2`. -/
noncomputable def twoNodeSymP : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 / 2, 1 / 2;
     1 / 2, 1 / 2]

private lemma twoNodeSymP_mem_rowStochastic : twoNodeSymP ∈ Matrix.rowStochastic ℝ (Fin 2) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [twoNodeSymP]
  · fin_cases i <;> simp [twoNodeSymP, Fin.sum_univ_two] <;> norm_num

private lemma twoNodeSymP_isIrreducible_and_isAperiodic :
    twoNodeSymP.IsIrreducible ∧ twoNodeSymP.IsAperiodic :=
  isIrreducible_and_isAperiodic_of_pow_pos twoNodeSymP_mem_rowStochastic (by decide : 1 ≤ 1)
    fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [twoNodeSymP]

/-- **Erratum 1 counterexample (`\label{lin-sys}`, line 264)**:
The paper prints `H_{ij}(z) = ∑_k P_{ik} H_{ik}(z)` for `i ∉ S(z)`, summing over `H_{ik}(z)`
instead of `H_{kj}(z)`. On `Fin 2` with `P_{ij} = 1/2` and `z = (0, 1)`, `0 ∉ S(z)` and
`H_{0,1}(z) = 1`, whereas `∑_k P_{0,k} H_{0,k}(z) = 1/2 ≠ 1` and the repaired formula
`∑_k P_{0,k} H_{k,1}(z)` equals `1`. -/
theorem erratum_lin_sys_counterexample :
    let P := twoNodeSymP
    let z : Fin 2 → ℝ := ![0, 1]
    z ∈ selfConfCube (Fin 2) ∧
    (0 : Fin 2) ∉ stubbornSet z ∧
    limitMatrix P z 0 1 = 1 ∧
    (∑ k : Fin 2, P 0 k * limitMatrix P z 0 k) ≠ limitMatrix P z 0 1 ∧
    (∑ k : Fin 2, P 0 k * limitMatrix P z k 1) = limitMatrix P z 0 1 := by
  dsimp only
  let z : Fin 2 → ℝ := ![0, 1]
  have hz : z ∈ selfConfCube (Fin 2) := mem_selfConfCube_iff.mpr fun i ↦ by
    fin_cases i <;> simp [z]
  have h0_reg : (0 : Fin 2) ∉ stubbornSet z := by
    rw [mem_stubbornSet_iff]; simp [z]
  have h1_stub : (1 : Fin 2) ∈ stubbornSet z := by
    rw [mem_stubbornSet_iff]; simp [z]
  have hlin := limitMatrix_linear_system twoNodeSymP_mem_rowStochastic
    twoNodeSymP_isIrreducible_and_isAperiodic.1 twoNodeSymP_isIrreducible_and_isAperiodic.2 hz
  have h00 : limitMatrix twoNodeSymP z 0 0 = 0 := by
    have h0 := hlin.1 0 h0_reg 0
    have h10 := hlin.2 1 h1_stub 0
    rw [Fin.sum_univ_two] at h0
    have hp0 : twoNodeSymP 0 0 = 1 / 2 := by simp [twoNodeSymP]
    have hp1 : twoNodeSymP 0 1 = 1 / 2 := by simp [twoNodeSymP]
    have h10' : limitMatrix twoNodeSymP z 1 0 = 0 := by simpa using h10
    rw [hp0, hp1, h10'] at h0
    linarith
  have h01 : limitMatrix twoNodeSymP z 0 1 = 1 := by
    have h0 := hlin.1 0 h0_reg 1
    have h11 := hlin.2 1 h1_stub 1
    rw [Fin.sum_univ_two] at h0
    have hp0 : twoNodeSymP 0 0 = 1 / 2 := by simp [twoNodeSymP]
    have hp1 : twoNodeSymP 0 1 = 1 / 2 := by simp [twoNodeSymP]
    have h11' : limitMatrix twoNodeSymP z 1 1 = 1 := by simpa using h11
    rw [hp0, hp1, h11'] at h0
    linarith
  refine ⟨hz, h0_reg, h01, ?_, (hlin.1 0 h0_reg 1).symm⟩
  rw [Fin.sum_univ_two, h00, h01]
  have hp0 : twoNodeSymP 0 0 = 1 / 2 := by simp [twoNodeSymP]
  have hp1 : twoNodeSymP 0 1 = 1 / 2 := by simp [twoNodeSymP]
  rw [hp0, hp1]
  norm_num

/-- **Erratum 2 counterexample (`\label{prop:brm}` proof, line 495)**:
The paper prints `y_i^* = min {1, \bar B_i(y_{-i}) / (\bar A_i(y_{-i}) π_i σ_i^2)}` instead of
`max {1, ...}`. On `Fin 2` with `P_{ij} = 1/2`, `σ^2 = (1, 4)`, and `z = (0, 0)`, the ratio is `4`,
so `min {1, 4} = 1` yields `z_0 = 0` with cost `V(0, 0) = 5/4`, whereas the true best response
`interiorBestResponse P σSq z 0 = 3/4` (`y_0^* = max {1, 4} = 4`) achieves `V(3/4, 0) = 4/5 < 5/4`.
-/
theorem erratum_prop_brm_min_vs_max_counterexample :
    let P := twoNodeSymP
    let σSq : Fin 2 → ℝ := ![1, 4]
    let z : Fin 2 → ℝ := ![0, 0]
    otherStubbornSet z 0 = ∅ ∧
    min (1 : ℝ) (otherAggSqSumY P σSq (zToY z) 0 /
      (otherAggSumY P (zToY z) 0 * centralityVec P 0 * σSq 0)) = 1 ∧
    interiorBestResponse P σSq z 0 = 3 / 4 ∧
    commonCost P σSq (Function.update z 0 (3 / 4)) < commonCost P σSq z := by
  dsimp only
  let σSq : Fin 2 → ℝ := ![1, 4]
  let z : Fin 2 → ℝ := ![0, 0]
  have hpi : centralityVec twoNodeSymP = ![(1 / 2 : ℝ), 1 / 2] := by
    refine (centralityVec_unique twoNodeSymP_mem_rowStochastic
      twoNodeSymP_isIrreducible_and_isAperiodic.1
      (fun i : Fin 2 ↦ by fin_cases i <;> simp)
      (by simp [Fin.sum_univ_two]; norm_num) ?_).symm
    ext j
    rw [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    fin_cases j <;> simp [twoNodeSymP] <;> norm_num
  have hSe : otherStubbornSet z 0 = ∅ := by
    ext j
    rw [mem_otherStubbornSet_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hne, h1⟩
    fin_cases j <;> simp [z] at hne h1
  have hA_y : otherAggSumY twoNodeSymP (zToY z) 0 = 1 / 2 := by
    rw [otherAggSumY_def]
    have herase : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
    rw [herase, Finset.sum_singleton, hpi, zToY_def]
    simp [z]
  have hB_y : otherAggSqSumY twoNodeSymP σSq (zToY z) 0 = 1 := by
    rw [otherAggSqSumY_def]
    have herase : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
    rw [herase, Finset.sum_singleton, hpi, zToY_def]
    simp [z, σSq]
    norm_num
  have hA_z : otherAggSum twoNodeSymP z 0 = 1 / 2 := by
    rw [otherAggSum_def]
    have herase : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
    rw [herase, Finset.sum_singleton, hpi]
    simp [z]
  have hB_z : otherAggSqSum twoNodeSymP σSq z 0 = 1 := by
    rw [otherAggSqSum_def]
    have herase : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
    rw [herase, Finset.sum_singleton, hpi]
    simp [z, σSq]
    norm_num
  have hbr : interiorBestResponse twoNodeSymP σSq z 0 = 3 / 4 := by
    rw [interiorBestResponse_def, hA_z, hB_z, hpi]
    simp only [Matrix.cons_val_zero, σSq]
    norm_num
  have hcost0 : commonCost twoNodeSymP σSq z = 5 / 4 := by
    rw [commonCost_def, gammaScale_def, hpi]
    simp only [Fin.sum_univ_two, z, σSq, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hcost1 : commonCost twoNodeSymP σSq (Function.update z 0 (3 / 4)) = 4 / 5 := by
    rw [commonCost_def, gammaScale_def, hpi]
    simp only [Fin.sum_univ_two, z, σSq, Function.update_self, Function.update_of_ne one_ne_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  refine ⟨hSe, ?_, hbr, by linarith⟩
  rw [hA_y, hB_y, hpi]
  simp only [Matrix.cons_val_zero]
  norm_num

/-- **Erratum 3 counterexample (`\label{prop:reachable}`, line 539 vs `\label{theo:other-Nash}`,
line 608)**:
Proposition 5 states the hypothesis `σ_j^2 ≤ σ_i^2` for all `j ∈ V`, whereas Theorem 2 applies it
to `i ∈ argmax_{ℓ ∈ S(z)} σ_ℓ^2`, which only guarantees `σ_j^2 ≤ σ_i^2` for `j ∈ S(z_{-i})`.
On `Fin 3` with `σ^2 = (1, 2, 10)` and `z = (0, 1, 0)`, agent `1` maximizes `σ_ℓ^2` over
`S(z) = {1}` (`S(z_{-1}) = ∅`), so the localized condition holds while `σ_1^2 < σ_2^2` fails the
global condition. -/
theorem erratum_prop_reachable_global_vs_local_counterexample :
    let σSq : Fin 3 → ℝ := ![1, 2, 10]
    let z : Fin 3 → ℝ := ![0, 1, 0]
    (1 : Fin 3) ∈ stubbornSet z ∧
    (∀ j ∈ otherStubbornSet z 1, σSq j ≤ σSq 1) ∧
    ¬(∀ j : Fin 3, σSq j ≤ σSq 1) := by
  intro σSq z
  refine ⟨by rw [mem_stubbornSet_iff]; simp [z], ?_, ?_⟩
  · intro j hj
    rw [mem_otherStubbornSet_iff] at hj
    fin_cases j <;> simp [z] at hj
  · intro hall
    have h2 := hall 2
    simp [σSq] at h2
    norm_num at h2

end ErrataCounterexamples

end Papers.arxiv_2506_18195
