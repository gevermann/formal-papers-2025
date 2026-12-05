module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rayan Trabelsi, "From Symmetric Toeplitz
   Hamiltonians to Quantum Circuits", arXiv:2508.10167, https://arxiv.org/abs/2508.10167.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Papers.arxiv_2508_10167.Decomposition
public import Papers.arxiv_2508_10167.Defs
public import Papers.arxiv_2508_10167.Trotter

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Matrix

/-!
# Quantum Circuit Synthesis from Theorems 1 and 2 (`arXiv:2508.10167`)

Formalization of Section 2.3 (`main.tex:211-295`, Figures 1 and 2) of Rayan Trabelsi,
*"From Symmetric Toeplitz Hamiltonians to Quantum Circuits"* (`arXiv:2508.10167`).

## Main definitions

* `fig1LiteralInner`: the literal inner subcircuit of Figure 1 (`main.tex:241-245`),
  `MCX · R_x(-2θ) · MCX · R_x(2θ)`.
* `fig1RepairedInnerMcz`, `fig1RepairedInnerMcrx`: exact unitary inner circuits implementing
  $e^{-i\theta E_k}$ via multi-controlled-$Z$ (`MCZ · R_x(θ) · MCZ · R_x(θ)`) and direct
  multi-controlled-$R_x$ (`MCR_x(-2θ) · R_x(2θ)`).
* `theorem1TrotterStep`: one first-order Trotter step for $M_{2^m}$ (`m < n - 1`).
* `congruenceHamiltonian`: the congruence-class Hamiltonian $\sigma_j = \sum_{k \in C_j} M_k$
  (`main.tex:253`).
* `fig2LiteralCircuit`, `fig2RepairedCircuit`, `fig2ZeroMcrzCircuit`: the literal Figure 2
  circuit (`main.tex:286-290`), the repaired 4-gate $0$-controlled-$R_z$ decomposition, and the
  direct $0$-controlled-$R_z(\phi_j)$ circuit.

## Main results

* `exp_pauliXAt_eq_rxGate`: $e^{-i\theta T_k} = I^{\otimes(n-m-1)} \otimes R_x(2\theta) \otimes
  I^{\otimes m}$ (`main.tex:226`).
* `exp_conj_truncOp`, `exp_conj_truncOp_literal`: conjugation of matrix exponentials by $P^{\pm k}$
  (`main.tex:230`).
* `exp_truncOp_eq_mcz_circuit`, `exp_truncOp_eq_mcrx_circuit`: exact circuit synthesis for
  $e^{-i\theta E_k}$.
* `fig1_literal_inner_eq_one`, `fig1_literal_inner_ne_exp_truncOp`: counterexample showing the
  literal inner subcircuit of Figure 1 (`main.tex:241-245`) simplifies identically to $I$.
* `theorem1_top_bit_evolution`, `tendsto_theorem1_trotter_circuit`: exact $m = n - 1$ evolution
  (`main.tex:251`) and Trotter convergence of the repaired Theorem 1 circuit (`main.tex:222`).
* `congruenceHamiltonian_eq_factored`, `congruenceHamiltonian_eq_hadamard_conj`,
  `congruenceEvolution_eq_hadamard_exp_diag`: exact tensor factorization, Hadamard diagonalization,
  and Trotter-free evolution of $\sigma_j$ (`main.tex:253-276`).
* `congruenceEvolution_eq_zeroMcrz_circuit`, `congruenceEvolution_eq_repaired_fig2_circuit`:
  exact circuit synthesis for $U_{\sigma_j}(t)$ with $\phi_j = t a_{2^{j-1}} 2^{n-j+1}$.
* `fig2_literal_ne_congruenceEvolution`: counterexample showing the literal gate diagram in
  Figure 2 (`main.tex:286-290`) disagrees with $U_{\sigma_j}(t)$.
-/

public section

open scoped Matrix Topology

namespace Papers.arxiv_2508_10167

/-! ### 1. Circuit Synthesis from Theorem 1 (Section 2.3 & Figure 1) -/

section Theorem1Circuit

/-- Single-qubit rotation identity (`main.tex:226`):
$e^{-i \theta T_k} = I^{\otimes (n - m - 1)} \otimes R_x(2\theta) \otimes I^{\otimes m}$. -/
theorem exp_pauliXAt_eq_rxGate {n m : ℕ} (hm : m < n) (θ : ℝ) :
    NormedSpace.exp ((-Complex.I * (θ : ℂ)) • pauliXAt n m) =
      singleQubitGate n m (rxGate (2 * θ)) := by
  rw [exp_neg_I_smul_of_mul_self_eq_one (pauliXAt_mul_self n m) θ]
  ext r c
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply,
    pauliXAt_apply hm, singleQubitGate_apply hm]
  simp only [smul_eq_mul, rxGate_apply, mul_div_cancel_left₀ θ two_ne_zero]
  by_cases hall : ∀ b : ℕ, b < n → b ≠ m → r.val.testBit b = c.val.testBit b
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hall)]
    by_cases hrc : r = c
    · subst hrc
      simp [Nat.xor_self, (Nat.two_pow_pos m).ne]
    · have hbit_ne : r.val.testBit m ≠ c.val.testBit m := by
        intro heq
        apply hrc
        apply Fin.ext
        apply Nat.eq_of_testBit_eq
        intro b
        by_cases hbn : b < n
        · by_cases hbm : b = m
          · subst hbm; exact heq
          · exact hall b hbn hbm
        · have hpow : 2 ^ n ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) (by omega)
          rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le r.isLt hpow),
            Nat.testBit_eq_false_of_lt (lt_of_lt_of_le c.isLt hpow)]
      have hxor : r.val ^^^ c.val = 2 ^ m := by
        apply Nat.eq_of_testBit_eq
        intro b
        rw [Nat.testBit_xor, Nat.testBit_two_pow]
        by_cases hbn : b < n
        · by_cases hbm : b = m
          · subst hbm
            cases hr : r.val.testBit b <;> cases hc : c.val.testBit b <;> simp_all
          · have : m ≠ b := Ne.symm hbm
            simp [hall b hbn hbm, this]
        · have hmb : m ≠ b := by omega
          have hpow : 2 ^ n ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) (by omega)
          rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le r.isLt hpow),
            Nat.testBit_eq_false_of_lt (lt_of_lt_of_le c.isLt hpow)]
          simp [hmb]
      simp only [hrc, hxor, ↓reduceIte]
      have hfin_ne : (⟨if r.val.testBit m then 1 else 0, by split_ifs <;> omega⟩ : Fin 2) ≠
          ⟨if c.val.testBit m then 1 else 0, by split_ifs <;> omega⟩ := by
        intro h
        have hv := congrArg Fin.val h
        dsimp at hv
        by_cases hr : r.val.testBit m <;> by_cases hc : c.val.testBit m <;> simp_all
      simp [hfin_ne]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hall)]
    have hrc : r ≠ c := by
      intro h; subst h; exact hall (fun _ _ _ ↦ rfl)
    have hxor : r.val ^^^ c.val ≠ 2 ^ m := by
      intro hxor
      apply hall
      intro b _ hbm
      have htb := congrArg (fun x ↦ x.testBit b) hxor
      rw [Nat.testBit_xor, Nat.testBit_two_pow] at htb
      have hne : decide (m = b) = false := decide_eq_false (Ne.symm hbm)
      rw [hne] at htb
      cases h1 : r.val.testBit b <;> cases h2 : c.val.testBit b <;> simp_all
    simp [hrc, hxor]

/-- Conjugation of the exponential of `E_k` by `P^{-k}` and `P^k` (`main.tex:230`, repaired
direction matching Theorem 1): `exp (-i θ P^{-k} E_k P^k) = P^{-k} exp (-i θ E_k) P^k`. -/
theorem exp_conj_truncOp (n m : ℕ) (θ : ℝ) :
    NormedSpace.exp
        ((-Complex.I * (θ : ℂ)) •
          ((cyclicDecMat n ^ (2 ^ m))⁻¹ * truncOp n m * cyclicDecMat n ^ (2 ^ m))) =
      (cyclicDecMat n ^ (2 ^ m))⁻¹ *
        NormedSpace.exp ((-Complex.I * (θ : ℂ)) • truncOp n m) *
        cyclicDecMat n ^ (2 ^ m) := by
  have hsmul : (-Complex.I * (θ : ℂ)) •
      ((cyclicDecMat n ^ (2 ^ m))⁻¹ * truncOp n m * cyclicDecMat n ^ (2 ^ m)) =
      (cyclicDecMat n ^ (2 ^ m))⁻¹ * ((-Complex.I * (θ : ℂ)) • truncOp n m) *
        cyclicDecMat n ^ (2 ^ m) := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [hsmul]
  exact Matrix.exp_conj' (cyclicDecMat n ^ (2 ^ m)) _ (cyclicDecMat_pow_isUnit n (2 ^ m))

/-- Conjugation of the exponential of `E_k` in the literal direction `P^k E_k P^{-k}`
(`main.tex:230`): `exp (-i θ P^k E_k P^{-k}) = P^k exp (-i θ E_k) P^{-k}`. -/
theorem exp_conj_truncOp_literal (n m : ℕ) (θ : ℝ) :
    NormedSpace.exp
        ((-Complex.I * (θ : ℂ)) •
          (cyclicDecMat n ^ (2 ^ m) * truncOp n m * (cyclicDecMat n ^ (2 ^ m))⁻¹)) =
      cyclicDecMat n ^ (2 ^ m) *
        NormedSpace.exp ((-Complex.I * (θ : ℂ)) • truncOp n m) *
        (cyclicDecMat n ^ (2 ^ m))⁻¹ := by
  have hsmul : (-Complex.I * (θ : ℂ)) •
      (cyclicDecMat n ^ (2 ^ m) * truncOp n m * (cyclicDecMat n ^ (2 ^ m))⁻¹) =
      cyclicDecMat n ^ (2 ^ m) * ((-Complex.I * (θ : ℂ)) • truncOp n m) *
        (cyclicDecMat n ^ (2 ^ m))⁻¹ := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [hsmul]
  exact Matrix.exp_conj (cyclicDecMat n ^ (2 ^ m)) _ (cyclicDecMat_pow_isUnit n (2 ^ m))

/-- Helper: flipping bit `m` (with `m + 1 < n`) preserves whether `x < 2^n - 2 * 2^m`. -/
private lemma upper_block_preserved_by_xor {n m : ℕ} (hm : m + 1 < n) {r c : Fin (2 ^ n)}
    (hxor : r.val ^^^ c.val = 2 ^ m) :
    2 ^ n - 2 * 2 ^ m ≤ r.val ↔ 2 ^ n - 2 * 2 ^ m ≤ c.val := by
  have h2k : 2 ^ n = 2 ^ (n - (m + 1)) * 2 ^ (m + 1) := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
  have hpos : 0 < 2 ^ (m + 1) := Nat.two_pow_pos (m + 1)
  have hdiv_eq : r.val / 2 ^ (m + 1) = c.val / 2 ^ (m + 1) := by
    apply Nat.eq_of_testBit_eq
    intro b
    rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
    have htb := congrArg (fun x ↦ x.testBit (b + (m + 1))) hxor
    rw [Nat.testBit_xor, Nat.testBit_two_pow] at htb
    have hne : decide (m = b + (m + 1)) = false := decide_eq_false (by omega)
    rw [hne] at htb
    cases h1 : r.val.testBit (b + (m + 1)) <;> cases h2 : c.val.testBit (b + (m + 1)) <;> simp_all
  have hbound : 2 ^ n - 2 * 2 ^ m = (2 ^ (n - (m + 1)) - 1) * 2 ^ (m + 1) := by
    rw [Nat.sub_mul, one_mul, ← h2k, hpow]
  rw [hbound, ← Nat.le_div_iff_mul_le hpos, ← Nat.le_div_iff_mul_le hpos, hdiv_eq]

/-- Helper: if `singleQubitGate n m U r c ≠ 0` (`m + 1 < n`), then `r` and `c` lie on the same
side of the boundary `2^n - 2 * 2^m`. -/
private lemma upper_block_preserved_by_singleQubitGate {n m : ℕ} (hm : m + 1 < n)
    {r c : Fin (2 ^ n)} (hall : ∀ b : ℕ, b < n → b ≠ m → r.val.testBit b = c.val.testBit b) :
    2 ^ n - 2 * 2 ^ m ≤ r.val ↔ 2 ^ n - 2 * 2 ^ m ≤ c.val := by
  have h2k : 2 ^ n = 2 ^ (n - (m + 1)) * 2 ^ (m + 1) := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
  have hpos : 0 < 2 ^ (m + 1) := Nat.two_pow_pos (m + 1)
  have hdiv_eq : r.val / 2 ^ (m + 1) = c.val / 2 ^ (m + 1) := by
    apply Nat.eq_of_testBit_eq
    intro b
    rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
    by_cases hlt : b + (m + 1) < n
    · exact hall (b + (m + 1)) hlt (by omega)
    · have hle : n ≤ b + (m + 1) := by omega
      rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le r.isLt (Nat.pow_le_pow_right (by omega) hle)),
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le c.isLt (Nat.pow_le_pow_right (by omega) hle))]
  have hbound : 2 ^ n - 2 * 2 ^ m = (2 ^ (n - (m + 1)) - 1) * 2 ^ (m + 1) := by
    rw [Nat.sub_mul, one_mul, ← h2k, hpow]
  rw [hbound, ← Nat.le_div_iff_mul_le hpos, ← Nat.le_div_iff_mul_le hpos, hdiv_eq]

/-- Entrywise characterization of `exp (-i θ E_k)` for `m < n - 1`: it acts as `R_x(2θ)` on
qubit `q_{m+1}` when the upper control qubits `q_{m+2}, ..., q_n` are not all `1`, and as the
identity on the all-`1` control subspace (`r, c ≥ 2^n - 2k`). -/
theorem exp_truncOp_apply {n m : ℕ} (hm : m + 1 < n) (θ : ℝ) (r c : Fin (2 ^ n)) :
    NormedSpace.exp ((-Complex.I * (θ : ℂ)) • truncOp n m) r c =
      if 2 ^ n - 2 * 2 ^ m ≤ r.val ∧ 2 ^ n - 2 * 2 ^ m ≤ c.val then
        (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) r c
      else
        singleQubitGate n m (rxGate (2 * θ)) r c := by
  have hm_lt : m < n := by omega
  let Q : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
    Matrix.diagonal fun x : Fin (2 ^ n) ↦ if 2 ^ n - 2 * 2 ^ m ≤ x.val then 0 else 1
  have htrunc_eq : truncOp n m = Q * pauliXAt n m := by
    ext i j
    rw [truncOp_apply, Matrix.diagonal_mul, pauliXAt_apply hm_lt]
    by_cases hxor : i.val ^^^ j.val = 2 ^ m
    · have hiff := upper_block_preserved_by_xor hm hxor
      by_cases hi : 2 ^ n - 2 * 2 ^ m ≤ i.val
      · simp [hi, hiff.mp hi]
      · simp [hi, hxor]
    · simp [hxor]
  have hcomm : Q * pauliXAt n m = pauliXAt n m * Q := by
    ext i j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, pauliXAt_apply hm_lt]
    by_cases hxor : i.val ^^^ j.val = 2 ^ m
    · have hiff := upper_block_preserved_by_xor hm hxor
      by_cases hi : 2 ^ n - 2 * 2 ^ m ≤ i.val
      · simp [hi, hiff.mp hi]
      · have hj : ¬ 2 ^ n - 2 * 2 ^ m ≤ j.val := fun hj ↦ hi (hiff.mpr hj)
        simp [hi, hj, hxor]
    · simp [hxor]
  have hQQ : Q * Q = Q := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext x; split_ifs <;> simp
  have hAA : truncOp n m * truncOp n m = Q := by
    calc
      truncOp n m * truncOp n m = (Q * pauliXAt n m) * (Q * pauliXAt n m) := by rw [htrunc_eq]
      _ = Q * (pauliXAt n m * Q) * pauliXAt n m := by simp only [Matrix.mul_assoc]
      _ = Q * (Q * pauliXAt n m) * pauliXAt n m := by rw [hcomm]
      _ = (Q * Q) * (pauliXAt n m * pauliXAt n m) := by simp only [Matrix.mul_assoc]
      _ = Q := by rw [hQQ, pauliXAt_mul_self, Matrix.mul_one]
  have hQA : Q * truncOp n m = truncOp n m := by
    rw [htrunc_eq, ← Matrix.mul_assoc, hQQ]
  have hAQ : truncOp n m * Q = truncOp n m := by
    rw [htrunc_eq, Matrix.mul_assoc, ← hcomm, ← Matrix.mul_assoc, hQQ]
  rw [exp_neg_I_smul_of_sq_proj hAA hQQ hQA hAQ θ]
  rw [← exp_pauliXAt_eq_rxGate hm_lt θ, exp_neg_I_smul_of_mul_self_eq_one (pauliXAt_mul_self n m) θ]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.diagonal_apply, truncOp_apply, pauliXAt_apply hm_lt, smul_eq_mul, Q]
  by_cases hcut : 2 ^ n - 2 * 2 ^ m ≤ r.val ∧ 2 ^ n - 2 * 2 ^ m ≤ c.val
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hcut), ite_eq_left_of_eq_true _ _ (eq_true hcut)]
    by_cases hrc : r = c
    · subst hrc; simp [hcut.1]
    · simp [hrc]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hcut),
      ite_eq_right_of_eq_false _ _ (eq_false hcut)]
    by_cases hrc : r = c
    · subst hrc
      have hr : ¬ 2 ^ n - 2 * 2 ^ m ≤ r.val := fun h ↦ hcut ⟨h, h⟩
      simp [hr]
    · simp [hrc]

/-- Block-preserving multiplication law for `upperOneControlledGate` with `singleQubitGate`. -/
private lemma upperOneControlledGate_mul_singleQubitGate {n m : ℕ} (hm : m + 1 < n)
    (U V : Matrix (Fin 2) (Fin 2) ℂ) :
    upperOneControlledGate n m U * singleQubitGate n m V =
      Matrix.of fun r c ↦
        if 2 ^ n - 2 * 2 ^ m ≤ r.val ∧ 2 ^ n - 2 * 2 ^ m ≤ c.val then
          singleQubitGate n m (U * V) r c
        else
          singleQubitGate n m V r c := by
  have hm_lt : m < n := by omega
  ext r c
  rw [Matrix.mul_apply, Matrix.of_apply]
  by_cases hcut : 2 ^ n - 2 * 2 ^ m ≤ r.val ∧ 2 ^ n - 2 * 2 ^ m ≤ c.val
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hcut), ← singleQubitGate_mul, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [upperOneControlledGate_apply]
    by_cases hk : 2 ^ n - 2 * 2 ^ m ≤ k.val
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hcut.1, hk⟩)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hk h.2)]
      have h1 : (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) r k = 0 :=
        Matrix.one_apply_ne fun h ↦ hk (h ▸ hcut.1)
      have h2 : singleQubitGate n m V k c = 0 := by
        rw [singleQubitGate_apply hm_lt]
        refine ite_eq_right fun hall ↦ False.elim (hk ?_)
        exact (upper_block_preserved_by_singleQubitGate hm hall).mpr hcut.2
      rw [h1, h2, zero_mul, mul_zero]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hcut)]
    by_cases hr : 2 ^ n - 2 * 2 ^ m ≤ r.val
    · have hc : ¬ 2 ^ n - 2 * 2 ^ m ≤ c.val := fun h ↦ hcut ⟨hr, h⟩
      have hrhs : singleQubitGate n m V r c = 0 := by
        rw [singleQubitGate_apply hm_lt]
        refine ite_eq_right fun hall ↦ False.elim (hc ?_)
        exact (upper_block_preserved_by_singleQubitGate hm hall).mp hr
      rw [hrhs]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [upperOneControlledGate_apply]
      by_cases hk : 2 ^ n - 2 * 2 ^ m ≤ k.val
      · have hV0 : singleQubitGate n m V k c = 0 := by
          rw [singleQubitGate_apply hm_lt]
          refine ite_eq_right fun hall ↦ False.elim (hc ?_)
          exact (upper_block_preserved_by_singleQubitGate hm hall).mp hk
        rw [hV0, mul_zero]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hk h.2),
          Matrix.one_apply_ne (fun h : r = k ↦ hk (h ▸ hr)), zero_mul]
    · rw [Finset.sum_eq_single r]
      · simp [upperOneControlledGate_apply, hr]
      · intro k _ hkr
        simp [upperOneControlledGate_apply, hr, Matrix.one_apply_ne (Ne.symm hkr)]
      · intro h; exact (h (Finset.mem_univ _)).elim

/-- Block-preserving multiplication of `singleQubitGate` on the left of `upperOneControlledGate`. -/
private lemma singleQubitGate_mul_upperOneControlledGate {n m : ℕ} (hm : m + 1 < n)
    (U V : Matrix (Fin 2) (Fin 2) ℂ) :
    singleQubitGate n m U * upperOneControlledGate n m V =
      Matrix.of fun r c ↦
        if 2 ^ n - 2 * 2 ^ m ≤ r.val ∧ 2 ^ n - 2 * 2 ^ m ≤ c.val then
          singleQubitGate n m (U * V) r c
        else
          singleQubitGate n m U r c := by
  have hm_lt : m < n := by omega
  ext r c
  rw [Matrix.mul_apply, Matrix.of_apply]
  by_cases hcut : 2 ^ n - 2 * 2 ^ m ≤ r.val ∧ 2 ^ n - 2 * 2 ^ m ≤ c.val
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hcut), ← singleQubitGate_mul, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [upperOneControlledGate_apply]
    by_cases hk : 2 ^ n - 2 * 2 ^ m ≤ k.val
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hk, hcut.2⟩)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hk h.1)]
      have h1 : (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) k c = 0 :=
        Matrix.one_apply_ne fun h ↦ hk (h.symm ▸ hcut.2)
      have h2 : singleQubitGate n m U r k = 0 := by
        rw [singleQubitGate_apply hm_lt]
        refine ite_eq_right fun hall ↦ False.elim (hk ?_)
        exact (upper_block_preserved_by_singleQubitGate hm hall).mp hcut.1
      rw [h1, h2, mul_zero, zero_mul]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hcut)]
    by_cases hc : 2 ^ n - 2 * 2 ^ m ≤ c.val
    · have hr : ¬ 2 ^ n - 2 * 2 ^ m ≤ r.val := fun h ↦ hcut ⟨h, hc⟩
      have hrhs : singleQubitGate n m U r c = 0 := by
        rw [singleQubitGate_apply hm_lt]
        refine ite_eq_right fun hall ↦ False.elim (hr ?_)
        exact (upper_block_preserved_by_singleQubitGate hm hall).mpr hc
      rw [hrhs]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [upperOneControlledGate_apply]
      by_cases hk : 2 ^ n - 2 * 2 ^ m ≤ k.val
      · have hU0 : singleQubitGate n m U r k = 0 := by
          rw [singleQubitGate_apply hm_lt]
          refine ite_eq_right fun hall ↦ False.elim (hr ?_)
          exact (upper_block_preserved_by_singleQubitGate hm hall).mpr hk
        rw [hU0, zero_mul]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hk h.1),
          Matrix.one_apply_ne (fun h : k = c ↦ hk (h.symm ▸ hc)), mul_zero]
    · rw [Finset.sum_eq_single c]
      · simp [upperOneControlledGate_apply, hc]
      · intro k _ hkc
        simp [upperOneControlledGate_apply, hc, Matrix.one_apply_ne hkc]
      · intro h; exact (h (Finset.mem_univ _)).elim

/-- Multiplication of two `upperOneControlledGate`s on the same target and controls. -/
private lemma upperOneControlledGate_mul {n m : ℕ} (hm : m + 1 < n)
    (U V : Matrix (Fin 2) (Fin 2) ℂ) :
    upperOneControlledGate n m U * upperOneControlledGate n m V =
      upperOneControlledGate n m (U * V) := by
  have hm_lt : m < n := by omega
  ext r c
  rw [Matrix.mul_apply, upperOneControlledGate_apply]
  by_cases hcut : 2 ^ n - 2 * 2 ^ m ≤ r.val ∧ 2 ^ n - 2 * 2 ^ m ≤ c.val
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hcut), ← singleQubitGate_mul, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [upperOneControlledGate_apply, upperOneControlledGate_apply]
    by_cases hk : 2 ^ n - 2 * 2 ^ m ≤ k.val
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hcut.1, hk⟩),
        ite_eq_left_of_eq_true _ _ (eq_true ⟨hk, hcut.2⟩)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hk h.2),
        ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hk h.1),
        Matrix.one_apply_ne (fun h : r = k ↦ hk (h ▸ hcut.1)), zero_mul]
      have hU0 : singleQubitGate n m U r k = 0 := by
        rw [singleQubitGate_apply hm_lt]
        refine ite_eq_right fun hall ↦ False.elim (hk ?_)
        exact (upper_block_preserved_by_singleQubitGate hm hall).mp hcut.1
      rw [hU0, zero_mul]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hcut)]
    by_cases hr : 2 ^ n - 2 * 2 ^ m ≤ r.val
    · have hc : ¬ 2 ^ n - 2 * 2 ^ m ≤ c.val := fun h ↦ hcut ⟨hr, h⟩
      rw [Matrix.one_apply_ne (fun h : r = c ↦ hc (h ▸ hr))]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [upperOneControlledGate_apply, upperOneControlledGate_apply]
      by_cases hk : 2 ^ n - 2 * 2 ^ m ≤ k.val
      · have hne : k ≠ c := fun h ↦ hc (h ▸ hk)
        simp only [hr, hk, hc, and_false, ↓reduceIte, Matrix.one_apply_ne hne, mul_zero]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hk h.2),
          Matrix.one_apply_ne (fun h : r = k ↦ hk (h ▸ hr)), zero_mul]
    · rw [Finset.sum_eq_single r]
      · simp only [upperOneControlledGate_apply, hr, false_and, ↓reduceIte,
          Matrix.one_apply_eq, one_mul]
      · intro k _ hkr
        simp [upperOneControlledGate_apply, hr, Matrix.one_apply_ne (Ne.symm hkr)]
      · intro h; exact (h (Finset.mem_univ _)).elim

/-- Exact direct controlled-rotation circuit for $e^{-i\theta E_k}$ (`main.tex:232`):
$\mathrm{MCR}_x(-2\theta) \cdot R_x^{(m)}(2\theta) = e^{-i\theta E_k}$. -/
noncomputable def fig1RepairedInnerMcrx (n m : ℕ) (θ : ℝ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  mcrxGate n m (-2 * θ) * singleQubitGate n m (rxGate (2 * θ))

/-- Proof that `fig1RepairedInnerMcrx` implements `exp (-i θ E_k)` exactly for `m < n - 1`. -/
theorem exp_truncOp_eq_mcrx_circuit {n m : ℕ} (hm : m + 1 < n) (θ : ℝ) :
    NormedSpace.exp ((-Complex.I * (θ : ℂ)) • truncOp n m) = fig1RepairedInnerMcrx n m θ := by
  rw [fig1RepairedInnerMcrx, mcrxGate_eq, upperOneControlledGate_mul_singleQubitGate hm]
  ext r c
  rw [exp_truncOp_apply hm θ r c, Matrix.of_apply, rxGate_mul, show -2 * θ + 2 * θ = 0 by ring,
    rxGate_zero, singleQubitGate_one]

/-- Repaired 4-gate inner circuit for $e^{-i\theta E_k}$ using multi-controlled-$Z$ gates:
$\mathrm{MCZ} \cdot R_x^{(m)}(\theta) \cdot \mathrm{MCZ} \cdot R_x^{(m)}(\theta)$. -/
noncomputable def fig1RepairedInnerMcz (n m : ℕ) (θ : ℝ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  mczGate n m * singleQubitGate n m (rxGate θ) * mczGate n m * singleQubitGate n m (rxGate θ)

/-- Proof that `fig1RepairedInnerMcz` implements `exp (-i θ E_k)` exactly for `m < n - 1`. -/
theorem exp_truncOp_eq_mcz_circuit {n m : ℕ} (hm : m + 1 < n) (θ : ℝ) :
    NormedSpace.exp ((-Complex.I * (θ : ℂ)) • truncOp n m) = fig1RepairedInnerMcz n m θ := by
  have hm_lt : m < n := by omega
  have h1 : mczGate n m * singleQubitGate n m (rxGate θ) * mczGate n m =
      Matrix.of fun r c ↦
        if 2 ^ n - 2 * 2 ^ m ≤ r.val ∧ 2 ^ n - 2 * 2 ^ m ≤ c.val then
          singleQubitGate n m (rxGate (-θ)) r c
        else
          singleQubitGate n m (rxGate θ) r c := by
    have hstep : mczGate n m * singleQubitGate n m (rxGate θ) =
        Matrix.of fun r c ↦
          if 2 ^ n - 2 * 2 ^ m ≤ r.val ∧ 2 ^ n - 2 * 2 ^ m ≤ c.val then
            singleQubitGate n m (Matrix.pauliZFin ℂ * rxGate θ) r c
          else
            singleQubitGate n m (rxGate θ) r c := by
      rw [mczGate_eq]
      exact upperOneControlledGate_mul_singleQubitGate hm _ _
    rw [hstep]
    ext r c
    rw [Matrix.mul_apply, Matrix.of_apply]
    by_cases hcut : 2 ^ n - 2 * 2 ^ m ≤ r.val ∧ 2 ^ n - 2 * 2 ^ m ≤ c.val
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hcut)]
      conv_rhs => rw [← pauliZFin_conj_rxGate θ, ← singleQubitGate_mul, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.of_apply, mczGate_eq, upperOneControlledGate_apply]
      by_cases hk : 2 ^ n - 2 * 2 ^ m ≤ k.val
      · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hcut.1, hk⟩),
          ite_eq_left_of_eq_true _ _ (eq_true ⟨hk, hcut.2⟩)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hk h.2),
          ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hk h.1),
          Matrix.one_apply_ne (fun h : k = c ↦ hk (h.symm ▸ hcut.2)), mul_zero]
        have h0 : singleQubitGate n m (Matrix.pauliZFin ℂ * rxGate θ) r k = 0 := by
          rw [singleQubitGate_apply hm_lt]
          refine ite_eq_right fun hall ↦ False.elim (hk ?_)
          exact (upper_block_preserved_by_singleQubitGate hm hall).mp hcut.1
        rw [h0, zero_mul]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hcut)]
      by_cases hc : 2 ^ n - 2 * 2 ^ m ≤ c.val
      · have hr : ¬ 2 ^ n - 2 * 2 ^ m ≤ r.val := fun h ↦ hcut ⟨h, hc⟩
        have h0 : singleQubitGate n m (rxGate θ) r c = 0 := by
          rw [singleQubitGate_apply hm_lt]
          refine ite_eq_right fun hall ↦ False.elim (hr ?_)
          exact (upper_block_preserved_by_singleQubitGate hm hall).mpr hc
        rw [h0]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [Matrix.of_apply, mczGate_eq, upperOneControlledGate_apply,
          ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hr h.1)]
        by_cases hk : 2 ^ n - 2 * 2 ^ m ≤ k.val
        · have h1' : singleQubitGate n m (rxGate θ) r k = 0 := by
            rw [singleQubitGate_apply hm_lt]
            refine ite_eq_right fun hall ↦ False.elim (hr ?_)
            exact (upper_block_preserved_by_singleQubitGate hm hall).mpr hk
          rw [h1', zero_mul]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hk h.1),
            Matrix.one_apply_ne (fun h : k = c ↦ hk (h.symm ▸ hc)), mul_zero]
      · rw [Finset.sum_eq_single c]
        · simp only [Matrix.of_apply, mczGate_eq, upperOneControlledGate_apply, hc, and_false,
            ↓reduceIte, Matrix.one_apply_eq, mul_one]
        · intro k _ hkc
          simp only [mczGate_eq, upperOneControlledGate_apply, hc, and_false, ↓reduceIte,
            Matrix.one_apply_ne hkc, mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
  have h2 : fig1RepairedInnerMcz n m θ =
      Matrix.of fun r c ↦
        if 2 ^ n - 2 * 2 ^ m ≤ r.val ∧ 2 ^ n - 2 * 2 ^ m ≤ c.val then
          (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) r c
        else
          singleQubitGate n m (rxGate (2 * θ)) r c := by
    rw [fig1RepairedInnerMcz, h1]
    ext r c
    rw [Matrix.mul_apply, Matrix.of_apply]
    by_cases hcut : 2 ^ n - 2 * 2 ^ m ≤ r.val ∧ 2 ^ n - 2 * 2 ^ m ≤ c.val
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hcut)]
      have h1' : (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) =
          singleQubitGate n m (rxGate (-θ)) * singleQubitGate n m (rxGate θ) := by
        rw [singleQubitGate_mul, rxGate_mul, neg_add_cancel, rxGate_zero, singleQubitGate_one]
      rw [h1', Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.of_apply]
      by_cases hk : 2 ^ n - 2 * 2 ^ m ≤ k.val
      · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hcut.1, hk⟩)]
      · have h0 : singleQubitGate n m (rxGate θ) k c = 0 := by
          rw [singleQubitGate_apply hm_lt]
          refine ite_eq_right fun hall ↦ False.elim (hk ?_)
          exact (upper_block_preserved_by_singleQubitGate hm hall).mpr hcut.2
        rw [h0, mul_zero, mul_zero]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hcut)]
      have h2' : singleQubitGate n m (rxGate (2 * θ)) =
          singleQubitGate n m (rxGate θ) * singleQubitGate n m (rxGate θ) := by
        rw [singleQubitGate_mul, rxGate_mul, two_mul]
      rw [h2', Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.of_apply]
      by_cases hr : 2 ^ n - 2 * 2 ^ m ≤ r.val
      · have hc : ¬ 2 ^ n - 2 * 2 ^ m ≤ c.val := fun h ↦ hcut ⟨hr, h⟩
        by_cases hk : 2 ^ n - 2 * 2 ^ m ≤ k.val
        · have h0 : singleQubitGate n m (rxGate θ) k c = 0 := by
            rw [singleQubitGate_apply hm_lt]
            refine ite_eq_right fun hall ↦ False.elim (hc ?_)
            exact (upper_block_preserved_by_singleQubitGate hm hall).mp hk
          rw [h0, mul_zero, mul_zero]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hk h.2)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hr h.1)]
  rw [h2]
  ext r c
  rw [exp_truncOp_apply hm θ r c, Matrix.of_apply]

/-- The literal inner subcircuit of Figure 1 (`main.tex:241-245`) and the Poisson circuit
(`main.tex:347-351`): `MCX · R_x(-2θ) · MCX · R_x(2θ)`. -/
noncomputable def fig1LiteralInner (n m : ℕ) (θ : ℝ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  mcxGate n m * singleQubitGate n m (rxGate (-2 * θ)) * mcxGate n m *
    singleQubitGate n m (rxGate (2 * θ))

/-- Counterexample for Figure 1 (`main.tex:241-245`): because `X` commutes with `R_x`, the literal
inner subcircuit `MCX · R_x(-2θ) · MCX · R_x(2θ)` collapses identically to the identity matrix `1`
for every `n`, `m < n - 1`, and `θ`. -/
theorem fig1_literal_inner_eq_one {n m : ℕ} (hm : m + 1 < n) (θ : ℝ) :
    fig1LiteralInner n m θ = 1 := by
  have hcomm : mcxGate n m * singleQubitGate n m (rxGate (-2 * θ)) =
      singleQubitGate n m (rxGate (-2 * θ)) * mcxGate n m := by
    rw [mcxGate_eq, upperOneControlledGate_mul_singleQubitGate hm,
      singleQubitGate_mul_upperOneControlledGate hm, pauliXFin_mul_rxGate]
  have hmcx_sq : mcxGate n m * mcxGate n m = 1 := by
    rw [mcxGate_eq, upperOneControlledGate_mul hm, Matrix.pauliXFin_mul_pauliXFin]
    ext r c
    simp [upperOneControlledGate_apply, singleQubitGate_one]
  calc
    fig1LiteralInner n m θ
        = (mcxGate n m * singleQubitGate n m (rxGate (-2 * θ))) * mcxGate n m *
            singleQubitGate n m (rxGate (2 * θ)) := rfl
    _ = (singleQubitGate n m (rxGate (-2 * θ)) * mcxGate n m) * mcxGate n m *
            singleQubitGate n m (rxGate (2 * θ)) := by rw [hcomm]
    _ = singleQubitGate n m (rxGate (-2 * θ)) * (mcxGate n m * mcxGate n m) *
            singleQubitGate n m (rxGate (2 * θ)) := by simp only [Matrix.mul_assoc]
    _ = singleQubitGate n m (rxGate (-2 * θ)) * singleQubitGate n m (rxGate (2 * θ)) := by
      rw [hmcx_sq, Matrix.mul_one]
    _ = 1 := by
      rw [singleQubitGate_mul, rxGate_mul, neg_mul, neg_add_cancel, rxGate_zero,
        singleQubitGate_one]

/-- Counterexample showing `fig1LiteralInner n m θ ≠ exp (-i θ E_k)` whenever `m < n - 1` and
`sin θ ≠ 0` (e.g. at `n = 2, m = 0, θ = π / 2`). -/
theorem fig1_literal_inner_ne_exp_truncOp {n m : ℕ} (hm : m + 1 < n) {θ : ℝ}
    (hsin : Real.sin θ ≠ 0) :
    fig1LiteralInner n m θ ≠ NormedSpace.exp ((-Complex.I * (θ : ℂ)) • truncOp n m) := by
  rw [fig1_literal_inner_eq_one hm θ]
  intro h
  have hm_lt : m < n := by omega
  have hk_pos : 0 < 2 ^ m := Nat.two_pow_pos m
  have h4k : 4 * 2 ^ m ≤ 2 ^ n := by
    calc
      4 * 2 ^ m = 2 ^ (m + 2) := by rw [pow_succ, pow_succ]; ring
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
  let r : Fin (2 ^ n) := ⟨0, Nat.two_pow_pos n⟩
  let c : Fin (2 ^ n) := ⟨2 ^ m, by omega⟩
  have hrc := congr_fun (congr_fun h r) c
  rw [exp_truncOp_apply hm θ r c] at hrc
  have hnot_cut : ¬ (2 ^ n - 2 * 2 ^ m ≤ r.val ∧ 2 ^ n - 2 * 2 ^ m ≤ c.val) := by
    dsimp [r, c]; omega
  have hne_rc : r ≠ c := by
    intro heq
    have := congrArg Fin.val heq
    dsimp [r, c] at this
    omega
  rw [ite_eq_right_of_eq_false _ _ (eq_false hnot_cut), Matrix.one_apply_ne hne_rc,
    singleQubitGate_apply hm_lt] at hrc
  have hall : ∀ b : ℕ, b < n → b ≠ m → r.val.testBit b = c.val.testBit b := by
    intro b _ hbm
    dsimp [r, c]
    rw [Nat.zero_testBit, Nat.testBit_two_pow]
    simp [Ne.symm hbm]
  rw [ite_eq_left_of_eq_true _ _ (eq_true hall)] at hrc
  have hrb : r.val.testBit m = false := Nat.zero_testBit m
  have hcb : c.val.testBit m = true := by dsimp [c]; rw [Nat.testBit_two_pow]; simp
  simp only [hrb, hcb, Bool.false_eq_true, ↓reduceIte, rxGate_apply,
    mul_div_cancel_left₀ θ two_ne_zero, Fin.mk_zero, Fin.mk_one, zero_ne_one, mul_zero, mul_one,
    zero_sub] at hrc
  have hzero : Complex.I * (Real.sin θ : ℂ) = 0 := by linear_combination hrc
  have hsinC : (Real.sin θ : ℂ) = 0 := (mul_eq_zero.mp hzero).resolve_left Complex.I_ne_zero
  exact hsin (Complex.ofReal_eq_zero.mp hsinC)

/-- Exact single-gate unitary evolution for Theorem 1, Case 1 (`m = n - 1`, `main.tex:251`):
$e^{-i t M_{2^{n-1}}} = R_x^{(n-1)}(2 a_{2^{n-1}} t)$. -/
theorem theorem1_top_bit_evolution {n : ℕ} (hn : 1 ≤ n) (a : ℕ → ℝ) (t : ℝ) :
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • diagComponent n a (2 ^ (n - 1))) =
      singleQubitGate n (n - 1) (rxGate (2 * (t * a (2 ^ (n - 1))))) := by
  rw [theorem1_top_bit hn a, smul_smul]
  have hmul : -Complex.I * (t : ℂ) * (a (2 ^ (n - 1)) : ℂ) =
      -Complex.I * ((t * a (2 ^ (n - 1)) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hmul]
  exact exp_pauliXAt_eq_rxGate (by omega) (t * a (2 ^ (n - 1)))

/-- One Trotter step of the repaired quantum circuit for $M_{2^m}$ (`m < n - 1`, `main.tex:222`),
combining the single-qubit rotation `R_x(2 θ)` on qubit `q_{m+1}` with the conjugated circuit
`P^{-k} · fig1RepairedInnerMcz · P^k`. -/
noncomputable def theorem1TrotterStep (n m : ℕ) (θ : ℝ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  singleQubitGate n m (rxGate (2 * θ)) *
    ((cyclicDecMat n ^ (2 ^ m))⁻¹ * fig1RepairedInnerMcz n m θ * cyclicDecMat n ^ (2 ^ m))

/-- First-order Trotter convergence of the repaired Theorem 1 circuit (`main.tex:222`):
as the Trotter number `v → ∞`, `(theorem1TrotterStep n m ((t / v) * a_k)) ^ v` converges to
`exp (-i t M_k)`. -/
theorem tendsto_theorem1_trotter_circuit {n m : ℕ} (hm : m + 1 < n) (a : ℕ → ℝ) (t : ℝ) :
    Filter.Tendsto
      (fun v : ℕ ↦ (theorem1TrotterStep n m (t / (v : ℝ) * a (2 ^ m))) ^ v)
      Filter.atTop (𝓝 (NormedSpace.exp ((-Complex.I * (t : ℂ)) • diagComponent n a (2 ^ m)))) := by
  have hm_lt : m < n := by omega
  let A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
    (-Complex.I * ((t * a (2 ^ m) : ℝ) : ℂ)) • pauliXAt n m
  let B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
    (-Complex.I * ((t * a (2 ^ m) : ℝ) : ℂ)) •
      ((cyclicDecMat n ^ (2 ^ m))⁻¹ * truncOp n m * cyclicDecMat n ^ (2 ^ m))
  have hAB : A + B = (-Complex.I * (t : ℂ)) • diagComponent n a (2 ^ m) := by
    rw [theorem1_sub_top_bit hm a, smul_smul, smul_add]
    dsimp [A, B]
    have hcoeff :
        -Complex.I * ((t * a (2 ^ m) : ℝ) : ℂ) = -Complex.I * (t : ℂ) * (a (2 ^ m) : ℂ) := by
      push_cast; ring
    rw [hcoeff]
  have hstep : ∀ v : ℕ,
      theorem1TrotterStep n m (t / (v : ℝ) * a (2 ^ m)) =
        NormedSpace.exp (((v : ℝ)⁻¹) • A) * NormedSpace.exp (((v : ℝ)⁻¹) • B) := by
    intro v
    rw [theorem1TrotterStep, ← exp_pauliXAt_eq_rxGate hm_lt, ← exp_truncOp_eq_mcz_circuit hm,
      ← exp_conj_truncOp]
    dsimp [A, B]
    congr 2 <;>
      · rw [← Complex.coe_smul, smul_smul]
        congr 1
        push_cast
        ring
  simpa [hAB, hstep] using tendsto_trotter_two A B

end Theorem1Circuit

/-! ### 2. Circuit Synthesis from Theorem 2 (Section 2.3 & Figure 2) -/

section Theorem2Circuit

/-- The congruence-class Hamiltonian $\sigma_j = \sum_{k \in C_j} M_k$ (`main.tex:253`). -/
def congruenceHamiltonian (n j : ℕ) (a : ℕ → ℝ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  ∑ k ∈ congruenceClass n j, diagComponent n a k

/-- Pointwise scalar extraction from `Matrix.qubitTensor`. -/
private lemma qubitTensor_smul_fun {n : ℕ} (s : Fin n → ℂ)
    (M : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.qubitTensor n (fun i ↦ s i • M i) = (∏ i : Fin n, s i) • Matrix.qubitTensor n M := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Matrix.qubitTensor_succ, Matrix.qubitTensor_succ, Fin.prod_univ_castSucc]
    have hinit : Fin.init (fun i : Fin (n + 1) ↦ s i • M i) =
        fun i : Fin n ↦ s i.castSucc • M i.castSucc := rfl
    rw [hinit, ih (fun i ↦ s i.castSucc) (fun i ↦ M i.castSucc),
      Matrix.qubitKronecker_smul_left, Matrix.qubitKronecker_smul_right, smul_smul, mul_comm]
    rfl

/-- Exact tensor factorization of the Pauli-$X$ sum over `C_j` (`main.tex:262-266`):
for `1 ≤ j ≤ n`, $\sum_{k \in C_j} T'_k = (I + X)^{\otimes (n - j)} \otimes X \otimes
I^{\otimes (j - 1)}$. -/
theorem sum_pauliXString_congruenceClass {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    ∑ k ∈ congruenceClass n j, pauliXString n k = factoredCongruenceOp n j := by
  ext r c
  rw [Matrix.sum_apply]
  have hlhs : (∑ k ∈ congruenceClass n j, pauliXString n k r c) =
      if (r.val ^^^ c.val) ∈ congruenceClass n j then 1 else 0 := by
    by_cases hmem : (r.val ^^^ c.val) ∈ congruenceClass n j
    · simp only [hmem, ↓reduceIte]
      rw [Finset.sum_eq_single (r.val ^^^ c.val)]
      · rw [pauliXString_apply (mem_congruenceClass.mp hmem).2.1 r c]
        simp
      · intro k hk hne
        rw [pauliXString_apply (mem_congruenceClass.mp hk).2.1 r c]
        simp [Ne.symm hne]
      · intro h; exact (h hmem).elim
    · simp only [hmem, ↓reduceIte]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [pauliXString_apply (mem_congruenceClass.mp hk).2.1]
      refine ite_eq_right fun heq ↦ False.elim ?_
      exact hmem (heq ▸ hk)
  rw [hlhs]
  set ρ := (Matrix.bitsEquiv n).symm r
  set σ := (Matrix.bitsEquiv n).symm c
  have hr : r = Matrix.bitsEquiv n ρ := ((Matrix.bitsEquiv n).apply_symm_apply r).symm
  have hc : c = Matrix.bitsEquiv n σ := ((Matrix.bitsEquiv n).apply_symm_apply c).symm
  conv_rhs => rw [hr, hc, factoredCongruenceOp_eq_qubitTensor, Matrix.qubitTensor_bitsEquiv_apply]
  have hbit_iff : ∀ i : Fin n,
      (ρ i = σ i) ↔ (r.val ^^^ c.val).testBit (n - 1 - i.val) = false := by
    intro i
    rw [Fin.ext_iff, bitsEquiv_symm_val n r i, bitsEquiv_symm_val n c i, Nat.testBit_xor]
    by_cases h1 : r.val.testBit (n - 1 - i.val) <;>
      by_cases h2 : c.val.testBit (n - 1 - i.val) <;> simp [h1, h2]
  have hfac : ∀ i : Fin n,
      (if i.val < n - j then (1 : Matrix (Fin 2) (Fin 2) ℂ) + Matrix.pauliXFin ℂ
       else if i.val = n - j then Matrix.pauliXFin ℂ
       else 1) (ρ i) (σ i) =
      if i.val < n - j then 1
      else if i.val = n - j then
        (if (r.val ^^^ c.val).testBit (j - 1) = true then 1 else 0)
      else
        (if (r.val ^^^ c.val).testBit (n - 1 - i.val) = false then 1 else 0) := by
    intro i
    by_cases hlt : i.val < n - j
    · simp only [hlt, ↓reduceIte, Matrix.add_apply, Matrix.one_apply, Matrix.pauliXFin_apply]
      split_ifs <;> simp
    · simp only [hlt, ↓reduceIte]
      by_cases heq : i.val = n - j
      · simp only [heq, ↓reduceIte, Matrix.pauliXFin_apply]
        have hsub : n - 1 - i.val = j - 1 := by omega
        have hiff := hbit_iff i
        rw [hsub] at hiff
        by_cases htb : (r.val ^^^ c.val).testBit (j - 1) = true
        · have hne : ρ i ≠ σ i := fun h ↦ by rw [hiff.mp h] at htb; exact Bool.false_ne_true htb
          simp [hne, htb]
        · have hbf : (r.val ^^^ c.val).testBit (j - 1) = false := Bool.eq_false_iff.mpr htb
          simp [hiff.mpr hbf, htb]
      · simp only [heq, ↓reduceIte, Matrix.one_apply]
        by_cases hbf : (r.val ^^^ c.val).testBit (n - 1 - i.val) = false
        · simp [hbf, (hbit_iff i).mpr hbf]
        · have hne : ρ i ≠ σ i := fun h ↦ hbf ((hbit_iff i).mp h)
          simp [hbf, hne]
  simp_rw [hfac]
  have hmem_char : (r.val ^^^ c.val) ∈ congruenceClass n j ↔
      (r.val ^^^ c.val).testBit (j - 1) = true ∧
        ∀ b : ℕ, b < j - 1 → (r.val ^^^ c.val).testBit b = false := by
    rw [mem_congruenceClass]
    have hxor_lt : r.val ^^^ c.val < 2 ^ n := Nat.xor_lt_two_pow r.isLt c.isLt
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    simp only [Nat.succ_sub_one]
    have hmod_iff : (r.val ^^^ c.val) % 2 ^ (d + 1) = 2 ^ d ↔
        (r.val ^^^ c.val).testBit d = true ∧ ∀ b < d, (r.val ^^^ c.val).testBit b = false := by
      have hpos : 0 < 2 ^ d := Nat.two_pow_pos d
      have hpow : 2 ^ (d + 1) = 2 ^ d * 2 := by rw [pow_succ]
      have hrem_lt : (r.val ^^^ c.val) % 2 ^ d < 2 ^ d := Nat.mod_lt _ hpos
      have hbit_lt : ((r.val ^^^ c.val) / 2 ^ d) % 2 < 2 := Nat.mod_lt _ (by omega)
      have hmod_split : (r.val ^^^ c.val) % (2 ^ d * 2) =
          (r.val ^^^ c.val) % 2 ^ d + 2 ^ d * (((r.val ^^^ c.val) / 2 ^ d) % 2) := by
        have hdiv1 := Nat.div_add_mod (r.val ^^^ c.val) (2 ^ d)
        have hdiv2 := Nat.div_add_mod ((r.val ^^^ c.val) / 2 ^ d) 2
        have hx : r.val ^^^ c.val =
            ((r.val ^^^ c.val) % 2 ^ d + 2 ^ d * (((r.val ^^^ c.val) / 2 ^ d) % 2)) +
              (2 ^ d * 2) * ((r.val ^^^ c.val) / 2 ^ d / 2) := by nlinarith
        have hlt : (r.val ^^^ c.val) % 2 ^ d + 2 ^ d * (((r.val ^^^ c.val) / 2 ^ d) % 2) <
            2 ^ d * 2 := by nlinarith
        conv_lhs => rw [hx]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
      rw [hpow, hmod_split]
      constructor
      · intro h
        have hbit : ((r.val ^^^ c.val) / 2 ^ d) % 2 = 0 ∨
            ((r.val ^^^ c.val) / 2 ^ d) % 2 = 1 := by omega
        have hbit1 : ((r.val ^^^ c.val) / 2 ^ d) % 2 = 1 := by
          rcases hbit with h0 | h1
          · exfalso; nlinarith
          · exact h1
        have hrem0 : (r.val ^^^ c.val) % 2 ^ d = 0 := by nlinarith
        refine ⟨by rw [Nat.testBit_eq_decide_div_mod_eq]; simp [hbit1], fun b hbd ↦ ?_⟩
        have htb := Nat.testBit_mod_two_pow (r.val ^^^ c.val) d b
        rw [hrem0, Nat.zero_testBit, decide_eq_true hbd, Bool.true_and] at htb
        exact htb.symm
      · rintro ⟨hd, hlow⟩
        have hrem0 : (r.val ^^^ c.val) % 2 ^ d = 0 := by
          apply Nat.eq_of_testBit_eq
          intro b
          rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
          by_cases hbd : b < d
          · simp [hbd, hlow b hbd]
          · simp [hbd]
        have hbit1 : ((r.val ^^^ c.val) / 2 ^ d) % 2 = 1 := by
          rw [Nat.testBit_eq_decide_div_mod_eq] at hd
          simpa using hd
        rw [hrem0, hbit1]
        ring
    constructor
    · rintro ⟨_, _, hm⟩; exact hmod_iff.mp hm
    · intro h
      have hm := hmod_iff.mpr h
      have hpos : 1 ≤ r.val ^^^ c.val := by
        by_contra h0
        have h0' : r.val ^^^ c.val = 0 := by omega
        rw [h0', Nat.zero_mod] at hm
        have := Nat.one_le_two_pow (n := d)
        omega
      exact ⟨hpos, hxor_lt, hm⟩
  by_cases hmem : (r.val ^^^ c.val) ∈ congruenceClass n j
  · simp only [hmem, ↓reduceIte]
    obtain ⟨hbit, hlow⟩ := hmem_char.mp hmem
    symm
    refine Finset.prod_eq_one fun i _ ↦ ?_
    by_cases hlt : i.val < n - j
    · simp only [hlt, ↓reduceIte]
    · by_cases heq : i.val = n - j
      · simp only [heq, lt_irrefl, hbit, ↓reduceIte]
      · have hlt' : n - 1 - i.val < j - 1 := by omega
        simp only [hlt, heq, hlow _ hlt', ↓reduceIte]
  · simp only [hmem, ↓reduceIte]
    have hnot : ¬ ((r.val ^^^ c.val).testBit (j - 1) = true ∧
        ∀ b : ℕ, b < j - 1 → (r.val ^^^ c.val).testBit b = false) :=
      fun h ↦ hmem (hmem_char.mpr h)
    symm
    by_cases hbit : (r.val ^^^ c.val).testBit (j - 1) = true
    · have hnotlow : ¬ ∀ b : ℕ, b < j - 1 → (r.val ^^^ c.val).testBit b = false :=
        fun h ↦ hnot ⟨hbit, h⟩
      push Not at hnotlow
      obtain ⟨b, hbj, hbf⟩ := hnotlow
      let i0 : Fin n := ⟨n - 1 - b, by omega⟩
      refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_
      have h1 : ¬ i0.val < n - j := by dsimp [i0]; omega
      have h2 : i0.val ≠ n - j := by dsimp [i0]; omega
      have hsub : n - 1 - i0.val = b := by dsimp [i0]; omega
      have hbt : (r.val ^^^ c.val).testBit b = true := Bool.eq_true_of_not_eq_false hbf
      simp only [h1, h2, hsub, hbt, Bool.true_eq_false, ↓reduceIte]
    · let i0 : Fin n := ⟨n - j, by omega⟩
      refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_
      have h2 : i0.val = n - j := rfl
      have hbf : (r.val ^^^ c.val).testBit (j - 1) = false := Bool.eq_false_iff.mpr hbit
      simp only [h2, lt_irrefl, hbf, Bool.false_eq_true, ↓reduceIte]

/-- Factored form of the congruence-class Hamiltonian (`main.tex:266`):
$\sigma_j = a_{2^{j-1}} (I + X)^{\otimes (n - j)} \otimes X \otimes I^{\otimes (j - 1)}$. -/
theorem congruenceHamiltonian_eq_factored {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) (a : ℕ → ℝ)
    (hconst : ∀ k ∈ congruenceClass n j, a k = a (2 ^ (j - 1))) :
    congruenceHamiltonian n j a = (a (2 ^ (j - 1)) : ℂ) • factoredCongruenceOp n j := by
  rw [congruenceHamiltonian, theorem2 hj1 a hconst, sum_pauliXString_congruenceClass hj1 hjn]

/-- Hadamard diagonalization of `factoredCongruenceOp` (`main.tex:270`):
$(I + X)^{\otimes (n - j)} \otimes X \otimes I^{\otimes (j - 1)} =
2^{n - j} \mathcal{H} \big((\ket{0}\bra{0})^{\otimes (n - j)} \otimes Z
\otimes I^{\otimes (j - 1)}\big) \mathcal{H}$. -/
theorem factoredCongruenceOp_eq_hadamard_conj {n j : ℕ} (hjn : j ≤ n) :
    factoredCongruenceOp n j =
      ((2 : ℂ) ^ (n - j)) • (hadamardLayer n j * diagCongruenceOp n j * hadamardLayer n j) := by
  rw [hadamardLayer_eq_qubitTensor, diagCongruenceOp_eq_qubitTensor, ← Matrix.qubitTensor_mul,
    ← Matrix.qubitTensor_mul]
  let s : Fin n → ℂ := fun i ↦ if i.val < n - j then 2 else 1
  have hprod : (∏ i : Fin n, s i) = (2 : ℂ) ^ (n - j) := by
    have hcard : (Finset.univ.filter fun i : Fin n ↦ i.val < n - j).card = n - j := by
      let emb : Fin (n - j) ↪ Fin n :=
        ⟨fun k ↦ ⟨k.val, by omega⟩, fun a b h ↦ Fin.ext (by cases a; cases b; simpa using h)⟩
      have hbij : (Finset.univ.filter fun i : Fin n ↦ i.val < n - j) =
          (Finset.univ : Finset (Fin (n - j))).map emb := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
        constructor
        · intro hi; exact ⟨⟨i.val, hi⟩, rfl⟩
        · rintro ⟨k, rfl⟩; exact k.isLt
      rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    calc
      (∏ i : Fin n, s i) = ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < n - j), (2 : ℂ) := by
        rw [Finset.prod_filter]
      _ = (2 : ℂ) ^ (n - j) := by rw [Finset.prod_const, hcard]
  rw [← hprod, ← qubitTensor_smul_fun, factoredCongruenceOp_eq_qubitTensor]
  congr 1
  funext i
  dsimp [s]
  by_cases hlt : i.val < n - j
  · have hle : i.val ≤ n - j := le_of_lt hlt
    simp only [hlt, hle, ↓reduceIte, one_add_pauliX_eq_two_hadamard_projZero_hadamard]
  · simp only [hlt, ↓reduceIte, one_smul]
    by_cases heq : i.val = n - j
    · simp only [heq, le_refl, ↓reduceIte, pauliX_eq_hadamard_pauliZ_hadamard]
    · have hnle : ¬ i.val ≤ n - j := by omega
      simp only [heq, hnle, ↓reduceIte, Matrix.mul_one]

/-- Hadamard diagonalization of the congruence-class Hamiltonian (`main.tex:270`):
$\sigma_j = a_{2^{j-1}} 2^{n-j} \mathcal{H} \big((\ket{0}\bra{0})^{\otimes (n-j)} \otimes Z \otimes
I^{\otimes (j-1)}\big) \mathcal{H}$. -/
theorem congruenceHamiltonian_eq_hadamard_conj {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) (a : ℕ → ℝ)
    (hconst : ∀ k ∈ congruenceClass n j, a k = a (2 ^ (j - 1))) :
    congruenceHamiltonian n j a =
      ((a (2 ^ (j - 1)) : ℂ) * (2 : ℂ) ^ (n - j)) •
        (hadamardLayer n j * diagCongruenceOp n j * hadamardLayer n j) := by
  rw [congruenceHamiltonian_eq_factored hj1 hjn a hconst, factoredCongruenceOp_eq_hadamard_conj hjn,
    smul_smul]

/-- Exact diagonal representation of `diagCongruenceOp n j` in the computational basis:
diagonal entry `+1` if `x < 2^j` and bit `j-1` is `0`, `-1` if `x < 2^j` and bit `j-1` is `1`,
and `0` if `x ≥ 2^j`. -/
theorem diagCongruenceOp_eq_diagonal {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    diagCongruenceOp n j =
      Matrix.diagonal fun x : Fin (2 ^ n) ↦
        if x.val < 2 ^ j then
          if x.val.testBit (j - 1) then (-1 : ℂ) else 1
        else 0 := by
  ext r c
  set ρ := (Matrix.bitsEquiv n).symm r
  set σ := (Matrix.bitsEquiv n).symm c
  have hr : r = Matrix.bitsEquiv n ρ := ((Matrix.bitsEquiv n).apply_symm_apply r).symm
  have hc : c = Matrix.bitsEquiv n σ := ((Matrix.bitsEquiv n).apply_symm_apply c).symm
  conv_lhs => rw [hr, hc, diagCongruenceOp_eq_qubitTensor, Matrix.qubitTensor_bitsEquiv_apply]
  rw [Matrix.diagonal_apply]
  by_cases hrc : r = c
  · subst hrc
    have hρσ : σ = ρ := rfl
    simp only [hρσ, ↓reduceIte]
    have hlt_iff : r.val < 2 ^ j ↔ ∀ i : Fin n, i.val < n - j → ρ i = 0 := by
      constructor
      · intro hrlt i hi
        apply Fin.ext
        rw [bitsEquiv_symm_val n r i]
        have hle : j ≤ n - 1 - i.val := by omega
        have hpow : 2 ^ j ≤ 2 ^ (n - 1 - i.val) := Nat.pow_le_pow_right (by omega) hle
        rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hrlt hpow)]
        simp
      · intro hall
        have hmod : r.val % 2 ^ j = r.val := by
          apply Nat.eq_of_testBit_eq
          intro b
          rw [Nat.testBit_mod_two_pow]
          by_cases hbj : b < j
          · simp [hbj]
          · simp only [decide_eq_false hbj, Bool.false_and]
            by_cases hbn : b < n
            · have hi := hall ⟨n - 1 - b, by omega⟩ (by dsimp; omega)
              have hv := bitsEquiv_symm_val n r ⟨n - 1 - b, by omega⟩
              have hsub : n - 1 - (n - 1 - b) = b := by omega
              rw [hsub] at hv
              have h0 : (ρ ⟨n - 1 - b, by omega⟩ : ℕ) = 0 := congrArg Fin.val hi
              rw [h0] at hv
              by_cases htb : r.val.testBit b = true
              · simp [htb] at hv
              · exact (Bool.eq_false_iff.mpr htb).symm
            · exact (Nat.testBit_eq_false_of_lt
                (lt_of_lt_of_le r.isLt (Nat.pow_le_pow_right (by omega) (by omega)))).symm
        rw [← hmod]
        exact Nat.mod_lt _ (Nat.two_pow_pos j)
    by_cases hrlt : r.val < 2 ^ j
    · simp only [hrlt, ↓reduceIte]
      have hall := hlt_iff.mp hrlt
      let i0 : Fin n := ⟨n - j, by omega⟩
      rw [Finset.prod_eq_single i0]
      · have h2 : i0.val = n - j := rfl
        simp only [h2, lt_irrefl, ↓reduceIte, Matrix.pauliZFin_apply]
        have hv := bitsEquiv_symm_val n r i0
        have hsub : n - 1 - i0.val = j - 1 := by dsimp [i0]; omega
        rw [hsub] at hv
        by_cases htb : r.val.testBit (j - 1) = true
        · simp only [htb, ↓reduceIte] at hv ⊢
          have hne : ρ i0 ≠ 0 := by intro h; have := congrArg Fin.val h; dsimp [ρ] at this; omega
          simp only [hne, ↓reduceIte]
        · have hbf : r.val.testBit (j - 1) = false := Bool.eq_false_iff.mpr htb
          simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hv ⊢
          have heq0 : ρ i0 = 0 := Fin.ext hv
          simp only [heq0, ↓reduceIte]
      · intro i _ hi
        by_cases hlt : i.val < n - j
        · simp only [hlt, ↓reduceIte, hall i hlt, projZero_apply]
          simp
        · have hne : i.val ≠ n - j := fun h ↦ hi (Fin.ext h)
          simp only [hlt, hne, ↓reduceIte, Matrix.one_apply_eq]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [hrlt, ↓reduceIte]
      have hnot : ¬ ∀ i : Fin n, i.val < n - j → ρ i = 0 := fun h ↦ hrlt (hlt_iff.mpr h)
      push Not at hnot
      obtain ⟨i, hi, hne0⟩ := hnot
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp only [hi, ↓reduceIte, projZero_apply]
      simp [hne0]
  · simp only [hrc, ↓reduceIte]
    have hne : ∃ i : Fin n, ρ i ≠ σ i := by
      by_contra hall
      push Not at hall
      exact hrc (by rw [hr, hc, funext hall])
    obtain ⟨i, hi⟩ := hne
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    split_ifs
    · rw [projZero_apply]
      have hnot : ¬ (ρ i = 0 ∧ σ i = 0) := fun ⟨h1, h2⟩ ↦ hi (h1.trans h2.symm)
      simp only [hnot, ↓reduceIte]
    · simp only [Matrix.pauliZFin_apply, hi, ↓reduceIte]
    · exact Matrix.one_apply_ne hi

/-- Exact Trotter-free unitary evolution of $\sigma_j$ (`main.tex:272-276`):
$U_{\sigma_j}(t) = e^{-i t \sigma_j} = \mathcal{H} e^{-i t a_{2^{j-1}} 2^{n-j} D_j} \mathcal{H}$.
-/
theorem congruenceEvolution_eq_hadamard_exp_diag {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n)
    (a : ℕ → ℝ) (hconst : ∀ k ∈ congruenceClass n j, a k = a (2 ^ (j - 1))) (t : ℝ) :
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • congruenceHamiltonian n j a) =
      hadamardLayer n j *
        NormedSpace.exp
          ((-Complex.I * ((t * a (2 ^ (j - 1)) * (2 : ℝ) ^ (n - j) : ℝ) : ℂ)) •
            diagCongruenceOp n j) *
        hadamardLayer n j := by
  rw [congruenceHamiltonian_eq_hadamard_conj hj1 hjn a hconst, smul_smul]
  have hcoeff : -Complex.I * (t : ℂ) * ((a (2 ^ (j - 1)) : ℂ) * (2 : ℂ) ^ (n - j)) =
      -Complex.I * ((t * a (2 ^ (j - 1)) * (2 : ℝ) ^ (n - j) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hcoeff, ← Matrix.smul_mul, ← Matrix.mul_smul]
  have hconj := Matrix.exp_conj (hadamardLayer n j)
    ((-Complex.I * ((t * a (2 ^ (j - 1)) * (2 : ℝ) ^ (n - j) : ℝ) : ℂ)) • diagCongruenceOp n j)
    (hadamardLayer_isUnit n j)
  simpa [hadamardLayer_inv] using hconj

/-- Helper: single-qubit `rzGate φ` on qubit `j - 1` is diagonal. -/
private lemma singleQubitGate_rzGate_eq_diagonal {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) (φ : ℝ) :
    singleQubitGate n (j - 1) (rzGate φ) =
      Matrix.diagonal fun x : Fin (2 ^ n) ↦
        if x.val.testBit (j - 1) then
          Complex.exp (Complex.I * (φ / 2 : ℝ))
        else
          Complex.exp (-Complex.I * (φ / 2 : ℝ)) := by
  have hj_lt : j - 1 < n := by omega
  ext r c
  rw [singleQubitGate_apply hj_lt, Matrix.diagonal_apply]
  by_cases hrc : r = c
  · subst hrc
    rw [ite_eq_left_of_eq_true _ _ (eq_true (fun _ _ _ ↦ rfl)), rzGate_apply]
    simp only [↓reduceIte]
    by_cases hb : r.val.testBit (j - 1) = true
    · simp [hb]
    · simp [hb]
  · simp only [hrc, ↓reduceIte]
    by_cases hall : ∀ b : ℕ, b < n → b ≠ j - 1 → r.val.testBit b = c.val.testBit b
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hall), rzGate_apply]
      have hne_bit : r.val.testBit (j - 1) ≠ c.val.testBit (j - 1) := by
        intro heq
        apply hrc
        apply Fin.ext
        apply Nat.eq_of_testBit_eq
        intro b
        by_cases hbn : b < n
        · by_cases hbj : b = j - 1
          · subst hbj; exact heq
          · exact hall b hbn hbj
        · have hpow : 2 ^ n ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) (by omega)
          rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le r.isLt hpow),
            Nat.testBit_eq_false_of_lt (lt_of_lt_of_le c.isLt hpow)]
      have hfin_ne :
          (⟨if r.val.testBit (j - 1) then 1 else 0, by split_ifs <;> omega⟩ : Fin 2) ≠
          ⟨if c.val.testBit (j - 1) then 1 else 0, by split_ifs <;> omega⟩ := by
        intro h
        have hv := congrArg Fin.val h
        dsimp at hv
        by_cases hr : r.val.testBit (j - 1) <;> by_cases hc : c.val.testBit (j - 1) <;> simp_all
      simp [hfin_ne]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hall)]

/-- Helper: `zeroMcrzGate n j φ` is diagonal, matching `exp (-i (φ / 2) diagCongruenceOp n j)`. -/
private lemma exp_diagCongruenceOp_eq_zeroMcrzGate {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) (θ : ℝ) :
    NormedSpace.exp ((-Complex.I * (θ : ℂ)) • diagCongruenceOp n j) =
      zeroMcrzGate n j (2 * θ) := by
  rw [diagCongruenceOp_eq_diagonal hj1 hjn]
  have hsmul : (-Complex.I * (θ : ℂ)) •
      (Matrix.diagonal fun x : Fin (2 ^ n) ↦
        if x.val < 2 ^ j then
          if x.val.testBit (j - 1) then (-1 : ℂ) else 1
        else 0) =
      Matrix.diagonal fun x : Fin (2 ^ n) ↦
        if x.val < 2 ^ j then
          if x.val.testBit (j - 1) then Complex.I * (θ : ℂ) else -Complex.I * (θ : ℂ)
        else 0 := by
    ext r c
    rw [Matrix.smul_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
    by_cases hrc : r = c
    · subst hrc
      simp only [↓reduceIte, smul_eq_mul]
      split_ifs <;> ring
    · simp [hrc]
  rw [hsmul, Matrix.exp_diagonal]
  ext r c
  rw [Matrix.diagonal_apply, zeroMcrzGate_eq, upperZeroControlledGate_apply,
    singleQubitGate_rzGate_eq_diagonal hj1 hjn, Matrix.diagonal_apply]
  by_cases hrc : r = c
  · subst hrc
    simp only [↓reduceIte, Pi.coe_exp, mul_div_cancel_left₀ θ two_ne_zero, and_self]
    by_cases hlt : r.val < 2 ^ j
    · simp only [hlt, ↓reduceIte, ← Complex.exp_eq_exp_ℂ]
      by_cases hb : r.val.testBit (j - 1) = true <;> simp [hb]
    · simp [hlt]
  · simp [hrc]

/-- Exact quantum circuit for $U_{\sigma_j}(t)$ using a direct $0$-controlled $R_z(\phi_j)$ gate
with $\phi_j = t a_{2^{j-1}} 2^{n-j+1}$ (`main.tex:274-276`):
$\mathcal{H} \cdot (0\text{-MCR}_z^{(j-1)}(\phi_j)) \cdot \mathcal{H}$. -/
noncomputable def fig2ZeroMcrzCircuit (n j : ℕ) (φ : ℝ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  hadamardLayer n j * zeroMcrzGate n j φ * hadamardLayer n j

/-- Proof that `fig2ZeroMcrzCircuit` implements $U_{\sigma_j}(t)$ exactly without Trotterization. -/
theorem congruenceEvolution_eq_zeroMcrz_circuit {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n)
    (a : ℕ → ℝ) (hconst : ∀ k ∈ congruenceClass n j, a k = a (2 ^ (j - 1))) (t : ℝ) :
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • congruenceHamiltonian n j a) =
      fig2ZeroMcrzCircuit n j (t * a (2 ^ (j - 1)) * (2 : ℝ) ^ (n - j + 1)) := by
  rw [congruenceEvolution_eq_hadamard_exp_diag hj1 hjn a hconst t,
    exp_diagCongruenceOp_eq_zeroMcrzGate hj1 hjn, fig2ZeroMcrzCircuit]
  have hphi : 2 * (t * a (2 ^ (j - 1)) * (2 : ℝ) ^ (n - j)) =
      t * a (2 ^ (j - 1)) * (2 : ℝ) ^ (n - j + 1) := by
    rw [pow_succ]
    ring
  rw [hphi]

/-- Conjugation of `R_z(φ)` on qubit `q_j` by `0`-controlled `X`: flips the sign of `φ` when
controls `q_{j+1}, ..., q_n = 0` (`x < 2^j`), and leaves `R_z(φ)` unchanged otherwise (`x ≥ 2^j`).
-/
theorem zeroMcxGate_conj_rzGate {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) (φ : ℝ) :
    zeroMcxGate n j * singleQubitGate n (j - 1) (rzGate φ) * zeroMcxGate n j =
      Matrix.diagonal fun x : Fin (2 ^ n) ↦
        if x.val < 2 ^ j then
          if x.val.testBit (j - 1) then
            Complex.exp (-Complex.I * (φ / 2 : ℝ))
          else
            Complex.exp (Complex.I * (φ / 2 : ℝ))
        else
          if x.val.testBit (j - 1) then
            Complex.exp (Complex.I * (φ / 2 : ℝ))
          else
            Complex.exp (-Complex.I * (φ / 2 : ℝ)) := by
  have hj_lt : j - 1 < n := by omega
  have hmcx : ∀ r c : Fin (2 ^ n),
      zeroMcxGate n j r c =
        if r.val < 2 ^ j ∧ c.val < 2 ^ j then
          if r.val ^^^ c.val = 2 ^ (j - 1) then 1 else 0
        else
          if r = c then 1 else 0 := by
    intro r c
    rw [zeroMcxGate_eq, upperZeroControlledGate_apply, ← pauliXAt_eq_singleQubitGate,
      pauliXAt_apply hj_lt, Matrix.one_apply]
  rw [singleQubitGate_rzGate_eq_diagonal hj1 hjn φ]
  ext r c
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  have hmid : ∀ k : Fin (2 ^ n),
      (zeroMcxGate n j * Matrix.diagonal fun x : Fin (2 ^ n) ↦
        if x.val.testBit (j - 1) then Complex.exp (Complex.I * (φ / 2 : ℝ))
        else Complex.exp (-Complex.I * (φ / 2 : ℝ))) r k =
      zeroMcxGate n j r k *
        (if k.val.testBit (j - 1) then Complex.exp (Complex.I * (φ / 2 : ℝ))
         else Complex.exp (-Complex.I * (φ / 2 : ℝ))) := fun k ↦
    Matrix.mul_diagonal _ _ r k
  simp_rw [hmid]
  by_cases hr : r.val < 2 ^ j
  · let k0 : Fin (2 ^ n) :=
      ⟨r.val ^^^ 2 ^ (j - 1),
        Nat.xor_lt_two_pow r.isLt (Nat.pow_lt_pow_right (by omega) hj_lt)⟩
    have hk0_lt : k0.val < 2 ^ j :=
      Nat.xor_lt_two_pow hr (Nat.pow_lt_pow_right (by omega) (by omega))
    have hrxor : r.val ^^^ k0.val = 2 ^ (j - 1) := by
      dsimp [k0]; rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    rw [Finset.sum_eq_single k0]
    · rw [hmcx r k0, hmcx k0 c]
      simp only [hr, hk0_lt, hrxor, and_self, ↓reduceIte, one_mul]
      by_cases hrc : r = c
      · subst hrc
        have hrxor' : k0.val ^^^ r.val = 2 ^ (j - 1) := by rw [Nat.xor_comm, hrxor]
        simp only [hr, hrxor', and_self, ↓reduceIte, mul_one]
        have hkbit : k0.val.testBit (j - 1) = !r.val.testBit (j - 1) := by
          dsimp [k0]; rw [Nat.testBit_xor, Nat.testBit_two_pow]; simp
        rw [hkbit]
        cases r.val.testBit (j - 1) <;> simp
      · simp only [hrc, ↓reduceIte]
        by_cases hc : c.val < 2 ^ j
        · have hne : k0.val ^^^ c.val ≠ 2 ^ (j - 1) := by
            intro h
            apply hrc
            apply Fin.ext
            calc
              r.val = k0.val ^^^ 2 ^ (j - 1) := by
                dsimp [k0]; rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
              _ = k0.val ^^^ (k0.val ^^^ c.val) := by rw [h]
              _ = c.val := by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
          simp only [hc, hne, and_self, ↓reduceIte, mul_zero]
        · have hne : k0 ≠ c := fun h ↦ hc (h ▸ hk0_lt)
          simp only [hc, and_false, hne, ↓reduceIte, mul_zero]
    · intro k _ hk
      rw [hmcx r k]
      by_cases hklt : k.val < 2 ^ j
      · have hne : r.val ^^^ k.val ≠ 2 ^ (j - 1) := by
          intro h
          apply hk
          apply Fin.ext
          dsimp [k0]
          calc
            k.val = r.val ^^^ (r.val ^^^ k.val) := by
              rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
            _ = r.val ^^^ 2 ^ (j - 1) := by rw [h]
        simp only [hr, hklt, hne, and_self, ↓reduceIte, zero_mul]
      · have hne : r ≠ k := fun h ↦ hklt (h ▸ hr)
        simp only [hklt, and_false, hne, ↓reduceIte, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [Finset.sum_eq_single r]
    · rw [hmcx r r, hmcx r c]
      simp only [hr, false_and, ↓reduceIte, one_mul]
      by_cases hrc : r = c
      · subst hrc; simp only [↓reduceIte, mul_one]
      · simp only [hrc, ↓reduceIte, mul_zero]
    · intro k _ hk
      rw [hmcx r k]
      simp only [hr, false_and, Ne.symm hk, ↓reduceIte, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim

/-- Repaired 4-gate circuit for $U_{\sigma_j}(t)$ decomposing $0$-controlled $R_z(\phi_j)$ via
two $0$-controlled-$X$ gates:
$\mathcal{H} \cdot R_z^{(j-1)}(\phi_j/2) \cdot (0\text{-MCX}) \cdot R_z^{(j-1)}(-\phi_j/2) \cdot
(0\text{-MCX}) \cdot \mathcal{H}$. -/
noncomputable def fig2RepairedCircuit (n j : ℕ) (φ : ℝ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  hadamardLayer n j *
    (singleQubitGate n (j - 1) (rzGate (φ / 2)) *
      (zeroMcxGate n j * singleQubitGate n (j - 1) (rzGate (-(φ / 2))) * zeroMcxGate n j)) *
    hadamardLayer n j

/-- Proof that `fig2RepairedCircuit` implements $U_{\sigma_j}(t)$ exactly without Trotterization. -/
theorem congruenceEvolution_eq_repaired_fig2_circuit {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n)
    (a : ℕ → ℝ) (hconst : ∀ k ∈ congruenceClass n j, a k = a (2 ^ (j - 1))) (t : ℝ) :
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • congruenceHamiltonian n j a) =
      fig2RepairedCircuit n j (t * a (2 ^ (j - 1)) * (2 : ℝ) ^ (n - j + 1)) := by
  rw [congruenceEvolution_eq_zeroMcrz_circuit hj1 hjn a hconst t, fig2ZeroMcrzCircuit,
    fig2RepairedCircuit]
  set φ := t * a (2 ^ (j - 1)) * (2 : ℝ) ^ (n - j + 1)
  congr 2
  rw [zeroMcxGate_conj_rzGate hj1 hjn, singleQubitGate_rzGate_eq_diagonal hj1 hjn,
    Matrix.diagonal_mul_diagonal]
  ext r c
  rw [zeroMcrzGate_eq, upperZeroControlledGate_apply,
    singleQubitGate_rzGate_eq_diagonal hj1 hjn, Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases hrc : r = c
  · subst hrc
    simp only [↓reduceIte, and_self]
    by_cases hlt : r.val < 2 ^ j
    · simp only [hlt, ↓reduceIte]
      by_cases hb : r.val.testBit (j - 1) = true
      · simp only [hb, ↓reduceIte, ← Complex.exp_add]
        congr 1; push_cast; ring
      · simp only [hb, Bool.false_eq_true, ↓reduceIte, ← Complex.exp_add]
        congr 1; push_cast; ring
    · simp only [hlt, ↓reduceIte, Matrix.one_apply_eq]
      by_cases hb : r.val.testBit (j - 1) = true
      · simp only [hb, ↓reduceIte, ← Complex.exp_add]
        have h0 : Complex.I * ((φ / 2 / 2 : ℝ) : ℂ) + Complex.I * ((-(φ / 2) / 2 : ℝ) : ℂ) = 0 := by
          push_cast; ring
        rw [h0, Complex.exp_zero]
      · simp only [hb, Bool.false_eq_true, ↓reduceIte, ← Complex.exp_add]
        have h0 :
            -Complex.I * ((φ / 2 / 2 : ℝ) : ℂ) + -Complex.I * ((-(φ / 2) / 2 : ℝ) : ℂ) = 0 := by
          push_cast; ring
        rw [h0, Complex.exp_zero]
  · simp [hrc]

/-- The literal Figure 2 gate diagram (`main.tex:286-290`):
$\mathcal{H} \cdot (0\text{-MCX}) \cdot R_z^{(j-1)}(\phi_j) \cdot (0\text{-MCX}) \cdot \mathcal{H}$.
-/
noncomputable def fig2LiteralCircuit (n j : ℕ) (φ : ℝ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  hadamardLayer n j *
    (zeroMcxGate n j * singleQubitGate n (j - 1) (rzGate φ) * zeroMcxGate n j) *
    hadamardLayer n j

/-- Counterexample for Figure 2 (`main.tex:286-290`): at `n = 2, j = 1, a = 1, t = π / 8`
(so `φ_1 = π / 2`), the literal Figure 2 circuit applies `R_z(-φ_1)` on the control subspace and
`R_z(+φ_1)` off the control subspace, disagreeing with $U_{\sigma_1}(t)$. -/
theorem fig2_literal_ne_congruenceEvolution :
    fig2LiteralCircuit 2 1 (Real.pi / 8 * (1 : ℝ) * (2 : ℝ) ^ (2 - 1 + 1)) ≠
      NormedSpace.exp
        ((-Complex.I * ((Real.pi / 8 : ℝ) : ℂ)) • congruenceHamiltonian 2 1 (fun _ ↦ 1)) := by
  intro heq
  have hconst : ∀ k ∈ congruenceClass 2 1, (fun _ : ℕ ↦ (1 : ℝ)) k = (fun _ ↦ 1) (2 ^ (1 - 1)) :=
    fun _ _ ↦ rfl
  rw [congruenceEvolution_eq_zeroMcrz_circuit (by omega) (by omega) _ hconst, fig2ZeroMcrzCircuit,
    fig2LiteralCircuit] at heq
  have hinner :
      zeroMcxGate 2 1 *
          singleQubitGate 2 0 (rzGate (Real.pi / 8 * 1 * (2 : ℝ) ^ (2 - 1 + 1))) *
          zeroMcxGate 2 1 =
        zeroMcrzGate 2 1 (Real.pi / 8 * 1 * (2 : ℝ) ^ (2 - 1 + 1)) := by
    calc
      _ = hadamardLayer 2 1 *
            (hadamardLayer 2 1 *
              (zeroMcxGate 2 1 *
                singleQubitGate 2 0 (rzGate (Real.pi / 8 * 1 * (2 : ℝ) ^ (2 - 1 + 1))) *
                zeroMcxGate 2 1) *
              hadamardLayer 2 1) *
            hadamardLayer 2 1 := by
        simp only [← Matrix.mul_assoc, hadamardLayer_mul_self, Matrix.one_mul]
        simp only [Matrix.mul_assoc, hadamardLayer_mul_self, Matrix.mul_one]
      _ = hadamardLayer 2 1 *
            (hadamardLayer 2 1 *
              zeroMcrzGate 2 1 (Real.pi / 8 * 1 * (2 : ℝ) ^ (2 - 1 + 1)) *
              hadamardLayer 2 1) *
            hadamardLayer 2 1 := by rw [heq]
      _ = zeroMcrzGate 2 1 (Real.pi / 8 * 1 * (2 : ℝ) ^ (2 - 1 + 1)) := by
        simp only [← Matrix.mul_assoc, hadamardLayer_mul_self, Matrix.one_mul]
        simp only [Matrix.mul_assoc, hadamardLayer_mul_self, Matrix.mul_one]
  rw [zeroMcxGate_conj_rzGate (n := 2) (j := 1) (by omega) (by omega)] at hinner
  have h22 := congr_fun (congr_fun hinner ⟨2, by omega⟩) ⟨2, by omega⟩
  simp only [Matrix.diagonal_apply_eq, zeroMcrzGate_eq, upperZeroControlledGate_apply,
    Matrix.one_apply_eq] at h22
  have h2_ge : ¬ (2 : ℕ) < 2 ^ 1 := by omega
  have h2_bit : (2 : ℕ).testBit 0 = false := by decide
  have hangle : (Real.pi / 8 * (1 : ℝ) * (2 : ℝ) ^ (2 - 1 + 1)) / 2 = Real.pi / 4 := by ring
  simp only [h2_ge, and_self, Nat.sub_self, h2_bit, hangle, Bool.false_eq_true, ↓reduceIte] at h22
  have him := congrArg Complex.im h22
  have hexp_im : (Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ))).im =
      -Real.sin (Real.pi / 4) := by
    have hmul : -Complex.I * ((Real.pi / 4 : ℝ) : ℂ) =
        ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hmul, Complex.exp_mul_I, Complex.add_im, Complex.mul_im,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp
  rw [hexp_im, Real.sin_pi_div_four, Complex.one_im] at him
  have hpos : 0 < √2 / 2 := by positivity
  linarith

end Theorem2Circuit

end Papers.arxiv_2508_10167
