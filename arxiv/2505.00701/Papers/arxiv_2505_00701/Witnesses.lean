module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory D. Kahanamoku-Meyer, John Blue,
   Thiago Bergamaschi, Craig Gidney, Isaac L. Chuang, "A log-depth in-place quantum Fourier
   transform that rarely needs ancillas", arXiv:2505.00701, https://arxiv.org/abs/2505.00701.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00701.OptimisticFactoring
public import Papers.arxiv_2505_00701.PurifiedApproxQFT

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Joint Non-Vacuity Witnesses on Intended-Domain Instances

This module provides unconditional, non-degenerate joint witnesses (under standard Lean axioms)
confirming that the hypotheses of all main definitions, structures, and theorems of
`arXiv:2505.00701` are jointly inhabited on intended multi-qubit and Shor-factoring instances
(including `n = 4` qubits and the canonical Shor factoring instance `N = 15 = 3 × 5`, `g = 7`,
`ord = 4 ∣ 2^4`, `c = 8`).

## Main results

* `Papers.arxiv_2505_00701.witness_optimisticQft_n4`: non-degenerate 4-qubit witness for
  Theorem 3 (`exists_optimistic_qft_nn1d`).
* `Papers.arxiv_2505_00701.witness_approxCtrlPhaseGrad_n4`: non-degenerate 8-qubit witness for
  Lemma 3 (`exists_approxCtrlPhaseGrad`).
* `Papers.arxiv_2505_00701.witness_randomizedApproxQft_n4`: non-degenerate 4-qubit witness for
  Theorem 4 (`exists_randomized_approx_qft`).
* `Papers.arxiv_2505_00701.witness_purifiedApproxQft_n4`: non-degenerate 12+-qubit witness for
  Theorem 5 (`exists_purified_approx_qft`).
* `Papers.arxiv_2505_00701.witness_fourQftMultiplier_N15`: non-degenerate Shor-multiplier
  witness for Theorem 6 (`exists_fourQftMultiplier` + `optimisticMultiplier_error_le_32`) on
  `N = 15`, `n = 4`, `c = 8` (`gcd(8, 15) = gcd(7, 15) = 1`).
* `Papers.arxiv_2505_00701.witness_shor_periodFinding_N15`: end-to-end Shor period-finding
  witness for Theorem 7 (`shor_optimistic_periodFinding_recover_ge`) on `N = 15`, `g = 7`,
  `ord = 4 ∣ 2^4`, connecting directly to `Cslib.Quantum.HasExactPeriod`.
-/

public section

namespace Papers.arxiv_2505_00701

open Cslib.Quantum

/-- Non-degenerate 4-qubit (`dim = 16`) witness for **Theorem 3** (`exists_optimistic_qft_nn1d`)
at error `ε = 1 / 10`. -/
theorem witness_optimisticQft_n4 :
    ∃ C : LayeredCircuit 4,
      IsOptimisticCircuit (qftBitRev 4) C.toCircuit (1 / 10) ∧
      C.ArityBounded 2 ∧
      C.LocalityRange 1 ∧
      (C.depth : ℝ) ≤ 20 * (28 + 4 * Real.logb 2 (max 1 ((4 : ℝ) / (1 / 10)))) := by
  obtain ⟨C, hopt, har, hloc, hd, _⟩ := exists_optimistic_qft_nn1d (n := 4) (ε := 1 / 10)
    (by norm_num)
  exact ⟨C, hopt, har, hloc, hd⟩

/-- Non-degenerate 8-qubit witness for **Lemma 3** (`exists_approxCtrlPhaseGrad`) at `n = 4`,
`δ = 1 / 4`. -/
theorem witness_approxCtrlPhaseGrad_n4 :
    ∃ C : LayeredCircuit (4 + 4),
      C.ArityBounded 2 ∧
      (C.depth : ℝ) ≤ 4 + Real.logb 2 (max 1 ((4 : ℝ) / (1 / 4))) ∧
      ∀ ψ : Qubits (4 + 4),
        ‖unitaryEquiv (ctrlPhaseGradUnitary 4) ψ - C.eval ψ‖ ≤ (1 / 4 : ℝ) * ‖ψ‖ := by
  obtain ⟨C, har, hd, _, herr⟩ := exists_approxCtrlPhaseGrad (n := 4) (δ := 1 / 4) (by norm_num)
  exact ⟨C, har, hd, herr⟩

/-- Non-degenerate 4-qubit witness for **Theorem 4** (`exists_randomized_approx_qft`) at
`ε = 1 / 10`, evaluated on the non-trivial computational basis state `|1010⟩`. -/
theorem witness_randomizedApproxQft_n4 :
    have : NeZero (2 ^ 4) := ⟨by norm_num⟩
    ∃ (A : ℕ) (C : ZMod (2 ^ 4) × ZMod (2 ^ 4) → LayeredCircuit (4 + A)),
      (∀ p, (C p).ArityBounded 2) ∧
      (∑ p : ZMod (2 ^ 4) × ZMod (2 ^ 4),
          ‖(C p).eval (padZeroState 4 A (ket fun i : Fin 4 => decide (i.val % 2 = 0))) -
            padZeroState 4 A
              (unitaryEquiv (qftBitRev 4) (ket fun i : Fin 4 => decide (i.val % 2 = 0)))‖ ^ 2) /
        (Fintype.card (ZMod (2 ^ 4) × ZMod (2 ^ 4)) : ℝ) ≤ 1 / 10 := by
  have : NeZero (2 ^ 4) := ⟨by norm_num⟩
  obtain ⟨A, C, _, har, _, _, herr⟩ :=
    exists_randomized_approx_qft (n := 4) (ε := 1 / 10) (by norm_num)
  exact ⟨A, C, har, herr _ (norm_ket _)⟩

/-- Non-degenerate 4-qubit witness for **Theorem 5** (`exists_purified_approx_qft`) at `ε = 1 / 10`,
evaluated on `|1010⟩`. -/
theorem witness_purifiedApproxQft_n4 :
    ∃ (A : ℕ) (C : LayeredCircuit (3 * 4 + A)),
      C.ArityBounded 2 ∧
      ‖C.eval (purifiedInitState 4 A (ket fun i : Fin 4 => decide (i.val % 2 = 0))) -
        purifiedTargetState 4 A (ket fun i : Fin 4 => decide (i.val % 2 = 0))‖ ^ 2 ≤ 1 / 10 := by
  obtain ⟨A, C, _, har, _, _, herr⟩ :=
    exists_purified_approx_qft (n := 4) (ε := 1 / 10) (by norm_num)
  exact ⟨A, C, har, herr _ (norm_ket _)⟩

/-- Helper: `frobeniusErrorSq` is invariant under taking inverses of both unitaries. -/
private theorem isOptimisticUnitary_inv {n : ℕ} {U U_tilde : Gate n} {ε : ℝ}
    (h : IsOptimisticUnitary (unitaryEquiv U) (unitaryEquiv U_tilde) ε) :
    IsOptimisticUnitary (unitaryEquiv U⁻¹) (unitaryEquiv U_tilde⁻¹) ε := by
  have hsq : frobeniusErrorSq (unitaryEquiv U⁻¹) (unitaryEquiv U_tilde⁻¹) =
      frobeniusErrorSq (unitaryEquiv U) (unitaryEquiv U_tilde) := by
    rw [← frobeniusErrorSq_gate_mul_left_right U_tilde U⁻¹ U_tilde⁻¹ U]
    have h1 : U_tilde * U⁻¹ * U = U_tilde := by simp [mul_assoc]
    have h2 : U_tilde * U_tilde⁻¹ * U = U := by simp
    rw [h1, h2, frobeniusErrorSq_comm]
  exact hsq.le.trans h

/-- Non-degenerate Shor-multiplier witness for **Theorem 6** (`thm:opt-mult`) on the canonical
factoring modulus `N = 15 = 3 × 5`, `n = 4` (`2^3 < 15 ≤ 2^4`), multiplier `c = 8`
(`gcd(8, 15) = gcd(7, 15) = 1`), and optimistic QFT error `ε = 1 / 1000`. -/
theorem witness_fourQftMultiplier_N15 :
    ∃ (M : FourQftMultiplier 4 15 8 (by decide) 8) (Q_tilde : Gate 4),
      IsOptimisticUnitary (unitaryEquiv (qftBitRev 4)) (unitaryEquiv Q_tilde) (1 / 1000) ∧
      (∑ y : Fin 15,
          ‖unitaryEquiv (M.replaceQfts Q_tilde Q_tilde Q_tilde Q_tilde⁻¹)
              (ket (padModBits 4 15 8 y)) -
            ket (padModBits 4 15 8 ⟨(8 * y.val) % 15, Nat.mod_lt _ (by decide)⟩)‖ ^ 2) /
        (15 : ℝ) ≤ 32 * (1 / 1000 : ℝ) := by
  obtain ⟨M, hQ1, hQ2, hQ3, hQ4⟩ := exists_fourQftMultiplier (n := 4) (N := 15) (c := 8)
    (by decide) (by decide) (by decide)
  let Q_tilde : Gate 4 := (optimisticQftNN1DCircuit 4 (oqftBlockSize 4 (1 / 1000))).matrix
  have hopt : IsOptimisticUnitary (unitaryEquiv (qftBitRev 4)) (unitaryEquiv Q_tilde) (1 / 1000) :=
    optimisticQftNN1D_isOptimistic (n := 4) (ε := 1 / 1000) (by norm_num)
  have hopt_inv : IsOptimisticUnitary (unitaryEquiv (qftBitRev 4)⁻¹)
      (unitaryEquiv Q_tilde⁻¹) (1 / 1000) := isOptimisticUnitary_inv hopt
  refine ⟨M, Q_tilde, hopt, ?_⟩
  exact optimisticMultiplier_error_le_32 (n := 4) (N := 15) (c := 8) (by decide) (by decide)
    (by decide) (by decide) (by decide) M
    (by rw [hQ1]; exact hopt) (by rw [hQ2]; exact hopt)
    (by rw [hQ3]; exact hopt) (by rw [hQ4]; exact hopt_inv)

/-- The multiplicative order of `7` modulo `15` is `4` (dividing `2^4 = 16`). -/
private theorem orderOf_seven_mod_15 :
    orderOf (ZMod.unitOfCoprime 7 (by decide : Nat.Coprime 7 15)) = 4 := by
  have hpow4 : (ZMod.unitOfCoprime 7 (by decide : Nat.Coprime 7 15)) ^ 4 = 1 := by
    apply Units.ext; decide
  have hdvd : orderOf (ZMod.unitOfCoprime 7 (by decide : Nat.Coprime 7 15)) ∣ 4 :=
    orderOf_dvd_of_pow_eq_one hpow4
  have hne1 : (ZMod.unitOfCoprime 7 (by decide : Nat.Coprime 7 15)) ^ 1 ≠ 1 := by
    intro h; have := congrArg Units.val h; revert this; decide
  have hne2 : (ZMod.unitOfCoprime 7 (by decide : Nat.Coprime 7 15)) ^ 2 ≠ 1 := by
    intro h; have := congrArg Units.val h; revert this; decide
  have hpos : 0 < orderOf (ZMod.unitOfCoprime 7 (by decide : Nat.Coprime 7 15)) :=
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨4, by norm_num, hpow4⟩)
  have hle : orderOf (ZMod.unitOfCoprime 7 (by decide : Nat.Coprime 7 15)) ≤ 4 :=
    Nat.le_of_dvd (by norm_num) hdvd
  interval_cases hord : orderOf (ZMod.unitOfCoprime 7 (by decide : Nat.Coprime 7 15))
  · exact absurd (by rw [← hord]; exact pow_orderOf_eq_one _) hne1
  · exact absurd (by rw [← hord]; exact pow_orderOf_eq_one _) hne2
  · exact absurd hdvd (by decide)
  · rfl

/-- End-to-end Shor period-finding witness for **Theorem 7** (`shoroqftthm`) on `N = 15 = 3 × 5`,
`g = 7` (`ord = 4 ∣ 2^4 = 16`), `k = 4`, instantiated on `Cslib.Quantum.HasExactPeriod` and
`Cslib.Quantum.measureProb` with `δ = 0` (exact multipliers) showing the period-recovery lower
bound `1 / (log₂ 4 + 1) = 1 / 3` holds jointly with zero vacuity. -/
theorem witness_shor_periodFinding_N15 :
    have : NeZero (2 ^ 4) := ⟨by norm_num⟩
    have : NeZero 15 := ⟨by norm_num⟩
    let ord := orderOf (ZMod.unitOfCoprime 7 (by decide : Nat.Coprime 7 15))
    let Srec : Finset (ZMod (2 ^ 4) × (Fin (4 + 8) → Bool)) :=
      Finset.univ.filter fun p => (2 ^ 4) / Nat.gcd (2 ^ 4) p.1.val = ord
    ∃ U_tilde : Fin 4 → Gate (4 + 8),
      ((Nat.log 2 ord + 1 : ℕ) : ℝ)⁻¹ ≤
        (∑ r : (ZMod 15)ˣ,
          measureProb
            (unitaryEquiv (onFirst (qft (2 ^ 4)))
              (shorOptState 4 4 15 8 U_tilde ⟨(r : ZMod 15).val, ZMod.val_lt _⟩))
            Srec) / (Nat.totient 15 : ℝ) := by
  have : NeZero (2 ^ 4) := ⟨by norm_num⟩
  have : NeZero 15 := ⟨by norm_num⟩
  dsimp only
  have hM : ∀ j : Fin 4, ∃ M : FourQftMultiplier 4 15 (7 ^ (2 ^ j.val)) (by decide) 8, True :=
    fun j => by
      have hcop : Nat.Coprime (7 ^ (2 ^ j.val)) 15 :=
        (by decide : Nat.Coprime 7 15).pow_left _
      obtain ⟨M, _⟩ := exists_fourQftMultiplier (n := 4) (N := 15) (c := 7 ^ (2 ^ j.val))
        (by decide) (by decide) hcop
      exact ⟨M, trivial⟩
  let U_tilde : Fin 4 → Gate (4 + 8) := fun j =>
    let M := Classical.choose (hM j)
    M.W₅ * place M.e₄ M.Q₄ * M.W₄ * place M.e₃ M.Q₃ * M.W₃ *
      place M.e₂ M.Q₂ * M.W₂ * place M.e₁ M.Q₁ * M.W₁
  have hmult : ∀ j : Fin 4,
      (∑ y : Fin 15,
        ‖unitaryEquiv (U_tilde j) (ket (padModBits 4 15 8 y)) -
          ket (padModBits 4 15 8 ⟨(7 ^ (2 ^ j.val) * y.val) % 15, Nat.mod_lt _ (by decide)⟩)‖ ^ 2) /
        (15 : ℝ) ≤ 0 := fun j => by
    have hact := (Classical.choose (hM j)).exact_action
    have hsum0 : (∑ y : Fin 15,
        ‖unitaryEquiv (U_tilde j) (ket (padModBits 4 15 8 y)) -
          ket (padModBits 4 15 8 ⟨(7 ^ (2 ^ j.val) * y.val) % 15, Nat.mod_lt _ (by decide)⟩)‖ ^ 2) =
        0 := by
      refine Finset.sum_eq_zero fun y _ => ?_
      dsimp only [U_tilde]
      rw [hact y, sub_self, norm_zero, zero_pow (by norm_num)]
    rw [hsum0, zero_div]
  have hdvd : orderOf (ZMod.unitOfCoprime 7 (by decide : Nat.Coprime 7 15)) ∣ 2 ^ 4 := by
    rw [orderOf_seven_mod_15]; decide
  have hrec := shor_optimistic_periodFinding_recover_ge (k := 4) (n := 4) (N := 15) (a := 8)
    (by decide) (by decide) (g := 7) (by decide) hdvd (δ := 0) le_rfl hmult
  simp only [mul_zero, Real.sqrt_zero, sub_zero] at hrec
  exact ⟨U_tilde, hrec⟩

end Papers.arxiv_2505_00701
