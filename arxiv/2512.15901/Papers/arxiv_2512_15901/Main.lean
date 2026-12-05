module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Bohac, "Closed-Form Optimal
   Quantum Circuits for Single-Query Identification of Boolean Functions", arXiv:2512.15901,
   https://arxiv.org/abs/2512.15901. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_15901.Circuit
public import Papers.arxiv_2512_15901.Defs
public import Papers.arxiv_2512_15901.Optimality

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Main Results: Optimal Single-Query Identification of One-Bit Boolean Functions

This module assembles the headline optimality, attainability, circuit-synthesis, and sharpness
results for Leonardo Bohac, *Closed-Form Optimal Quantum Circuits for Single-Query Identification
of Boolean Functions* (`arXiv:2512.15901`, `main.tex:34–49, 72–78, 133–270`).

All theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main results

* `Papers.arxiv_2512_15901.optimal_single_query_identification_unitary`: the Helstrom-optimal
  single-query identification probability over all two-qubit unitary protocols `(U₀, U₁)` is
  `P⋆ = 3 / 4`, attained by `(prepUnitary, measUnitary)`.
* `Papers.arxiv_2512_15901.optimal_single_query_identification_povm`: no two-qubit probe state
  and general 4-outcome POVM exceeds `3 / 4`, and `(optimalProbe, measurementPOVM measUnitary)`
  attains `3 / 4` while matching the canonical square-root measurement on every post-oracle state.
* `Papers.arxiv_2512_15901.optimal_single_query_identification_ancilla_povm`: even with an
  arbitrary finite ancilla register and general POVM, the average identification probability never
  exceeds `3 / 4`, and `3 / 4` is already achieved on two qubits with zero ancilla qubits.
* `Papers.arxiv_2512_15901.explicit_optimal_circuit_theorem`: combines optimality, separable
  product-state probe preparation (`0` two-qubit gates), exact two-CNOT measurement preprocessing
  (`2 CNOT + 2 H + 4 R_y` over `fixedGateSet`), and exact `3 / 4` computational-basis readout
  probability on every oracle `f_m`.
* `Papers.arxiv_2512_15901.twoQubitPovmSuccessProb_ket_zeroBits_le_half`,
  `Papers.arxiv_2512_15901.nonvacuity_optimal_protocol`: sharpness witness showing the naive
  probe `|00⟩` cannot exceed `1 / 2` under any POVM, together with non-degeneracy of the optimal
  post-oracle ensemble and symmetry group.
-/

public section

namespace Papers.arxiv_2512_15901

/-! ### Headline optimality and attainability theorems -/

/-- **Headline unitary optimality theorem** (`main.tex:35–39, 74, 125–131, 168, 224–227`):
every two-qubit single-query unitary protocol `(U₀, U₁)` has average identification probability at
most `3 / 4`, and the explicit closed-form protocol `(prepUnitary, measUnitary)` attains `3 / 4`. -/
theorem optimal_single_query_identification_unitary :
    (∀ U₀ U₁ : Cslib.Quantum.Gate 2, unitarySuccessProb U₀ U₁ ≤ 3 / 4) ∧
      unitarySuccessProb prepUnitary measUnitary = 3 / 4 :=
  ⟨unitarySuccessProb_le_three_fourths, unitarySuccessProb_optimal⟩

/-- **Headline two-qubit POVM optimality and SRM realization** (`main.tex:135–170, 212–227`):
for every unit two-qubit probe `|φ⟩` and every 4-outcome POVM `M`, the average identification
probability is at most `3 / 4`; `(optimalProbe, measurementPOVM measUnitary)` attains `3 / 4` and
realizes the canonical square-root measurement on all four post-oracle states. -/
theorem optimal_single_query_identification_povm :
    (∀ (φ : Cslib.Quantum.Qubits 2), ‖φ‖ = 1 →
      ∀ M : Cslib.Quantum.POVM (Fin 4) (Fin 2 → Bool), twoQubitPovmSuccessProb φ M ≤ 3 / 4) ∧
    twoQubitPovmSuccessProb optimalProbe (measurementPOVM measUnitary) = 3 / 4 ∧
    (∀ m k : Fin 4,
      (measurementPOVM measUnitary).prob (postOracleState optimalProbe k) m =
        (squareRootPOVM (postOracleState optimalProbe)).prob
          (postOracleState optimalProbe k) m) := by
  refine ⟨twoQubitPovmSuccessProb_le_three_fourths, ?_,
    measurementPOVM_measUnitary_eq_squareRootPOVM⟩
  have h := unitarySuccessProb_eq_povmSuccessProb prepUnitary measUnitary
  rw [prepUnitary_apply_zero, unitarySuccessProb_optimal] at h
  exact h.symm

/-- **Ancilla-assisted POVM optimality and zero-ancilla attainment** (`main.tex:301–303`):
even with an arbitrary finite ancilla register `ι`, every unit probe and 4-outcome POVM satisfies
`povmSuccessProb φ M ≤ 3 / 4`, and `3 / 4` is already attained without ancillas (`ι = PUnit`) by
the explicit two-qubit protocol `(prepUnitary, measUnitary)`. -/
theorem optimal_single_query_identification_ancilla_povm.{u} :
    (∀ (ι : Type u) [Fintype ι] [DecidableEq ι]
      (φ : EuclideanSpace ℂ ((Fin 2 → Bool) × ι)), ‖φ‖ = 1 →
      ∀ M : Cslib.Quantum.POVM (Fin 4) ((Fin 2 → Bool) × ι), povmSuccessProb φ M ≤ 3 / 4) ∧
    (∃ (φ : EuclideanSpace ℂ ((Fin 2 → Bool) × PUnit.{u + 1}))
      (M : Cslib.Quantum.POVM (Fin 4) ((Fin 2 → Bool) × PUnit.{u + 1})),
      ‖φ‖ = 1 ∧ povmSuccessProb φ M = 3 / 4) := by
  refine ⟨fun ι _ _ φ hφ M ↦ povmSuccessProb_le_three_fourths φ hφ M, ?_⟩
  let e : (Fin 2 → Bool) ≃ (Fin 2 → Bool) × PUnit.{u + 1} :=
    (Equiv.prodPUnit (Fin 2 → Bool)).symm
  let φ' : EuclideanSpace ℂ ((Fin 2 → Bool) × PUnit.{u + 1}) :=
    WithLp.toLp 2 fun p ↦ optimalProbe.ofLp p.1
  let M' : Cslib.Quantum.POVM (Fin 4) ((Fin 2 → Bool) × PUnit.{u + 1}) :=
    (measurementPOVM measUnitary).reindex e
  have hφ' : ‖φ'‖ = 1 := by
    have hsq : ‖φ'‖ ^ 2 = ‖optimalProbe‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type_right]
      simp [φ']
    rw [norm_optimalProbe] at hsq
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
  refine ⟨φ', M', hφ', ?_⟩
  have hprob : twoQubitPovmSuccessProb optimalProbe (measurementPOVM measUnitary) =
      povmSuccessProb φ' M' := by
    rw [twoQubitPovmSuccessProb_eq, povmSuccessProb_eq]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hst : (postOracleAncillaState φ' m).ofLp =
        (postOracleState optimalProbe m).ofLp ∘ e.symm := by
      ext ⟨x, u⟩
      rw [postOracleAncillaState_eq, Cslib.Quantum.unitaryEquiv_apply, oracleAncillaUnitary_coe]
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type_right, Finset.univ_unique,
        Finset.sum_singleton, Matrix.kronecker_apply, Matrix.one_apply, ↓reduceIte, mul_one,
        Function.comp_apply, e, Equiv.symm_symm, Equiv.prodPUnit_apply, φ', postOracleState_apply]
    have hstar := Cslib.Quantum.star_dotProduct_submatrix_mulVec e
      ((measurementPOVM measUnitary).effect m) (postOracleState optimalProbe m).ofLp
    simp only [Cslib.Quantum.POVM.prob, M', Cslib.Quantum.POVM.reindex, hst, hstar]
  rw [← hprob]
  exact optimal_single_query_identification_povm.2.1

/-- **Complete constructive circuit theorem** (`main.tex:72–78, 172–270`):
summarizes the full gate-level construction of `arXiv:2512.15901`:
1. the optimal probe `|φ⟩` is a normalized separable product state;
2. `prepCircuit` prepares `|φ⟩` from `|00⟩` using `0` two-qubit gates and `2` single-qubit gates;
3. `measCircuit` implements `U₁` using `2` CNOTs and `6` single-qubit gates (`2 H + 4 R_y`);
4. both circuits lie in the fixed gate set `{H, CNOT} ∪ {R_y(θ)}`;
5. running `fullCircuit (boolFun m)` on `|00⟩` and measuring in the computational basis identifies
   every oracle `f_m` with exact probability `3 / 4`;
6. `3 / 4` is optimal over all single-query unitary protocols and POVMs. -/
theorem explicit_optimal_circuit_theorem :
    ‖optimalProbe‖ = 1 ∧
    (∀ x : Fin 2 → Bool, optimalProbe.ofLp x =
      (Cslib.Quantum.prodState plusState probeSecondQubit).ofLp (finTwoArrowEquiv Bool x)) ∧
    prepCircuit.run zeroBits = optimalProbe ∧
    Cslib.Circuits.Frontier.twoQubitCount prepCircuit = 0 ∧
    measCircuit.matrix = measUnitary ∧
    Cslib.Circuits.Frontier.twoQubitCount measCircuit = 2 ∧
    Cslib.Circuits.Frontier.twoQubitCount (prepCircuit ++ measCircuit) = 2 ∧
    prepCircuit.IsOver fixedGateSet ∧
    measCircuit.IsOver fixedGateSet ∧
    (∀ m : Fin 4,
      Cslib.Quantum.measureProb ((fullCircuit (boolFun m)).run zeroBits) {basisEquiv m} = 3 / 4) ∧
    (∀ U₀ U₁ : Cslib.Quantum.Gate 2, unitarySuccessProb U₀ U₁ ≤ 3 / 4) :=
  ⟨norm_optimalProbe,
   optimalProbe_eq_prodState,
   prepCircuit_run_zero,
   twoQubitCount_prepCircuit,
   measCircuit_matrix,
   twoQubitCount_measCircuit,
   twoQubitCount_nonOracle,
   prepCircuit_isOver,
   measCircuit_isOver,
   fullCircuit_measureProb,
   unitarySuccessProb_le_three_fourths⟩

/-! ### Sharpness and non-vacuity witnesses -/

/-- **Probe-choice sharpness witness**: on the computational-basis probe `|00⟩`, the oracles
`f₀, f₂` produce identical post-oracle states (`|00⟩`) and `f₁, f₃` produce identical post-oracle
states (`|01⟩`), so NO 4-outcome POVM can achieve average success probability above `1 / 2`
(strictly below `P⋆ = 3 / 4`). -/
theorem twoQubitPovmSuccessProb_ket_zeroBits_le_half
    (M : Cslib.Quantum.POVM (Fin 4) (Fin 2 → Bool)) :
    twoQubitPovmSuccessProb (Cslib.Quantum.ket zeroBits) M ≤ 1 / 2 := by
  have h02 : postOracleState (Cslib.Quantum.ket zeroBits) 2 =
      postOracleState (Cslib.Quantum.ket zeroBits) 0 := by
    ext z
    simp only [postOracleState_eq, oracleEval_apply, boolFun_zero, boolFun_two,
      Cslib.Quantum.ket_apply]
    cases hz0 : z 0
    · simp
    · have hne1 : ![true, !z 1] ≠ zeroBits := fun h ↦ by
        have h0 := congrFun h 0; simp at h0
      have hne2 : ![true, z 1] ≠ zeroBits := fun h ↦ by
        have h0 := congrFun h 0; simp at h0
      simp [hne1, hne2]
  have h13 : postOracleState (Cslib.Quantum.ket zeroBits) 3 =
      postOracleState (Cslib.Quantum.ket zeroBits) 1 := by
    ext z
    simp only [postOracleState_eq, oracleEval_apply, boolFun_one, boolFun_three,
      Cslib.Quantum.ket_apply]
    cases hz0 : z 0
    · simp
    · have hne1 : ![true, z 1] ≠ zeroBits := fun h ↦ by
        have h0 := congrFun h 0; simp at h0
      have hne2 : ![true, !z 1] ≠ zeroBits := fun h ↦ by
        have h0 := congrFun h 0; simp at h0
      simp [hne1, hne2]
  have hsum0 : M.prob (postOracleState (Cslib.Quantum.ket zeroBits) 0) 0 +
      M.prob (postOracleState (Cslib.Quantum.ket zeroBits) 0) 2 ≤ 1 := by
    have hnorm : ‖postOracleState (Cslib.Quantum.ket zeroBits) 0‖ = 1 := by
      rw [norm_postOracleState, Cslib.Quantum.norm_ket]
    have htot := M.sum_prob (postOracleState (Cslib.Quantum.ket zeroBits) 0)
    rw [Fin.sum_univ_four, hnorm, one_pow] at htot
    have h1 := M.prob_nonneg (postOracleState (Cslib.Quantum.ket zeroBits) 0) 1
    have h3 := M.prob_nonneg (postOracleState (Cslib.Quantum.ket zeroBits) 0) 3
    linarith
  have hsum1 : M.prob (postOracleState (Cslib.Quantum.ket zeroBits) 1) 1 +
      M.prob (postOracleState (Cslib.Quantum.ket zeroBits) 1) 3 ≤ 1 := by
    have hnorm : ‖postOracleState (Cslib.Quantum.ket zeroBits) 1‖ = 1 := by
      rw [norm_postOracleState, Cslib.Quantum.norm_ket]
    have htot := M.sum_prob (postOracleState (Cslib.Quantum.ket zeroBits) 1)
    rw [Fin.sum_univ_four, hnorm, one_pow] at htot
    have h0 := M.prob_nonneg (postOracleState (Cslib.Quantum.ket zeroBits) 1) 0
    have h2 := M.prob_nonneg (postOracleState (Cslib.Quantum.ket zeroBits) 1) 2
    linarith
  rw [twoQubitPovmSuccessProb_eq, Fin.sum_univ_four, h02, h13]
  linarith

/-- Any unitary protocol with trivial preparation `U₀ = 1` achieves at most `1 / 2`. -/
theorem unitarySuccessProb_one_le_half (U₁ : Cslib.Quantum.Gate 2) :
    unitarySuccessProb 1 U₁ ≤ 1 / 2 := by
  rw [unitarySuccessProb_eq_povmSuccessProb]
  have hone : Cslib.Quantum.unitaryEquiv (1 : Cslib.Quantum.Gate 2) (Cslib.Quantum.ket zeroBits) =
      Cslib.Quantum.ket zeroBits := by
    ext z
    rw [Cslib.Quantum.unitaryEquiv_apply]
    simp
  rw [hone]
  exact twoQubitPovmSuccessProb_ket_zeroBits_le_half (measurementPOVM U₁)

/-- **Non-vacuity and non-degeneracy witness**: the oracle symmetry group has order `4`,
the four optimal post-oracle states are pairwise distinct unit vectors, and the optimal
protocol strictly outperforms the trivial probe `|00⟩` (`1 / 2 < 3 / 4`). -/
theorem nonvacuity_optimal_protocol :
    Nat.card oracleSubgroup = 4 ∧
    (∀ m : Fin 4, ‖postOracleState optimalProbe m‖ = 1) ∧
    Function.Injective (postOracleState optimalProbe) ∧
    (∀ U₁ : Cslib.Quantum.Gate 2,
      unitarySuccessProb 1 U₁ < unitarySuccessProb prepUnitary measUnitary) := by
  refine ⟨natCard_oracleSubgroup,
    fun m ↦ by rw [norm_postOracleState, norm_optimalProbe], ?_, ?_⟩
  · intro i j hij
    by_contra hne
    have hinner : inner ℂ (postOracleState optimalProbe i) (postOracleState optimalProbe j) =
        optimalGram i j := by
      rw [← gram_postOracleState_optimalProbe, Matrix.gram_apply]
    have hsame : inner ℂ (postOracleState optimalProbe i) (postOracleState optimalProbe j) = 1 := by
      rw [hij, inner_self_eq_norm_sq_to_K, norm_postOracleState, norm_optimalProbe]
      norm_num
    rw [hsame] at hinner
    fin_cases i <;> fin_cases j <;> simp_all [optimalGram_apply] <;> norm_num at hinner
  · intro U₁
    have h1 := unitarySuccessProb_one_le_half U₁
    rw [unitarySuccessProb_optimal]
    linarith

end Papers.arxiv_2512_15901
