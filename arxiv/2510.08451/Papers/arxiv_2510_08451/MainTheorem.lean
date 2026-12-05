module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jon Nelson, Joel Rajakumar, Michael J.
   Gullans, "Non-Clifford Gates are Required for Long-Term Memory", arXiv:2510.08451,
   https://arxiv.org/abs/2510.08451. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
public import Papers.arxiv_2510_08451.BatchedCounting
public import Papers.arxiv_2510_08451.TwoQubitContraction

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Theorem: Non-Clifford Gates are Required for Long-Term Memory (Theorem 1.1)

This file formalizes the main theorem and operational indistinguishability consequence of
Nelson–Rajakumar–Gullans, *Non-Clifford Gates are Required for Long-Term Memory*
(`arXiv:2510.08451`), together with an explicit non-degenerate 2-qubit Clifford+reset witness.

## Main results

* `Papers.arxiv_2510_08451.traceNorm_circuitChannel_two_le`: exact per-layer trace-norm
  contraction `‖Φ(Δ)‖₁ ≤ (1 - γ)^d ‖Δ‖₁` for 2-qubit noisy Clifford-reset circuits on Hermitian
  traceless `Δ`.
* `Papers.arxiv_2510_08451.main_theorem_explicit` and `main_theorem`: **Theorem 1.1**
  (`theorem:main`, `main.tex:279-284`): for every $n \ge 2$, $\gamma \in (0, 1]$, $\epsilon > 0$,
  $d$-layer noisy Clifford-reset circuit $\Phi$ with
  $d \ge 216\,\gamma^{-1} \log(n) \log(n / \epsilon)$, and any two input states $\rho, \sigma$,
  $$\|\Phi(\rho) - \Phi(\sigma)\|_1 \le \epsilon.$$
* `Papers.arxiv_2510_08451.main_theorem_one_qubit` and `main_theorem_zero_qubits`: companion
  theorems for $n = 1$ and $n = 0$.
* `Papers.arxiv_2510_08451.distinguisher_success_prob_le`: operational Holevo–Helstrom
  indistinguishability bound (`main.tex:285`).
* `Papers.arxiv_2510_08451.nonvacuity_main_theorem`: unconditional non-degenerate joint witness
  instantiating `main_theorem_explicit` and `batched_counting_bound_explicit` on an entangling
  2-qubit CNOT + mid-circuit reset circuit and orthogonal pure input states $|00\rangle\langle 00|$
  and $|11\rangle\langle 11|$.
-/

public section

namespace Papers.arxiv_2510_08451

open Matrix Finset Cslib.Quantum Cslib.BitString
open scoped ComplexOrder

/-! ### Exact 2-qubit circuit contraction -/

/-- For any 2-qubit noisy Clifford-reset circuit of depth `d` with depolarizing rate `γ ∈ [0, 1]`
and any Hermitian traceless operator `Δ`, `‖Φ(Δ)‖₁ ≤ (1 - γ) ^ d * ‖Δ‖₁`. -/
theorem traceNorm_circuitChannel_two_le :
    ∀ {d : ℕ} (C : NoisyCliffordResetCircuit 2 d) (γ : Set.Icc (0 : ℝ) 1)
      {Δ : Matrix (QubitBasis 2) (QubitBasis 2) ℂ},
      Δ.IsHermitian → Δ.trace = 0 →
      (C.circuitChannel (γ : ℝ) Δ).traceNorm ≤ (1 - (γ : ℝ)) ^ d * Δ.traceNorm
  | 0, C, γ, Δ, _, _ => by
    simp
  | d + 1, C, γ, Δ, hH, htr => by
    rw [C.circuitChannel_succ]
    set Δ' := layerChannel (C.layers (Fin.last d)) (C.init.circuitChannel (γ : ℝ) Δ)
    have hH' : Δ'.IsHermitian :=
      isHermitian_layerChannel _ (C.init.isHermitian_circuitChannel γ hH)
    have htr' : Δ'.trace = 0 := by
      rw [trace_layerChannel, C.init.trace_circuitChannel, htr]
    have h1 := traceNorm_depolLayer_two_le γ hH' htr'
    have h2 : Δ'.traceNorm ≤ (C.init.circuitChannel (γ : ℝ) Δ).traceNorm :=
      traceNorm_layerChannel_le _ _
    have h3 := traceNorm_circuitChannel_two_le C.init γ hH htr
    have hγ1 : 0 ≤ 1 - (γ : ℝ) := sub_nonneg.mpr γ.2.2
    calc (depolLayer (γ : ℝ) Δ').traceNorm
        ≤ (1 - (γ : ℝ)) * Δ'.traceNorm := h1
      _ ≤ (1 - (γ : ℝ)) * (C.init.circuitChannel (γ : ℝ) Δ).traceNorm :=
          mul_le_mul_of_nonneg_left h2 hγ1
      _ ≤ (1 - (γ : ℝ)) * ((1 - (γ : ℝ)) ^ d * Δ.traceNorm) :=
          mul_le_mul_of_nonneg_left h3 hγ1
      _ = (1 - (γ : ℝ)) ^ (d + 1) * Δ.traceNorm := by rw [pow_succ', mul_assoc]

/-! ### Theorem 1.1: Main Theorem -/

private theorem one_lt_two_mul_log_two : (1 : ℝ) < 2 * Real.log 2 := by
  have hexp : Real.exp 1 < (4 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hlog4 : (1 : ℝ) < Real.log 4 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp
  have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  linarith

/-- **Theorem 1.1** (`theorem:main`, `main.tex:279-284`), explicit constant form:
for any $n \ge 2$ qubits, depolarizing noise strength $\gamma \in (0, 1]$, tolerance $\epsilon > 0$,
any $d$-layer noisy Clifford-reset circuit $\Phi$ with
$d \ge 216\,\gamma^{-1} \log(n) \log(n / \epsilon)$, and any two input density matrices
$\rho, \sigma$,
$$\|\Phi(\rho) - \Phi(\sigma)\|_1 \le \epsilon.$$ -/
theorem main_theorem_explicit {n d : ℕ} (hn : 2 ≤ n)
    (C : NoisyCliffordResetCircuit n d) (γ : Set.Icc (0 : ℝ) 1) (hγ : 0 < (γ : ℝ))
    {ρ σ : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    {ε : ℝ} (hε : 0 < ε)
    (hd : 216 * (γ : ℝ)⁻¹ * Real.log (n : ℝ) * Real.log ((n : ℝ) / ε) ≤ (d : ℝ)) :
    (C.circuitChannel (γ : ℝ) ρ - C.circuitChannel (γ : ℝ) σ).traceNorm ≤ ε := by
  by_cases hε2 : 2 ≤ ε
  · have htd : traceDistance (C.circuitChannel (γ : ℝ) ρ) (C.circuitChannel (γ : ℝ) σ) ≤ 1 :=
      traceDistance_le_one (C.isDensityMatrix_circuitChannel γ hρ)
        (C.isDensityMatrix_circuitChannel γ hσ)
    unfold traceDistance at htd
    linarith
  push Not at hε2
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_n_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hγinv_pos : 0 < (γ : ℝ)⁻¹ := inv_pos.mpr hγ
  by_cases hcase : ε ≤ 1 ∨ 3 ≤ n
  · have hlog2_le : Real.log 2 ≤ 2 * Real.log ((n : ℝ) / ε) := by
      rcases hcase with hε1 | hn3
      · have hge2 : (2 : ℝ) ≤ (n : ℝ) / ε := by
          rw [le_div_iff₀ hε]
          nlinarith
        have h1 : Real.log 2 ≤ Real.log ((n : ℝ) / ε) := Real.log_le_log (by norm_num) hge2
        have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        linarith
      · have hn3R : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
        have hgt : (3 / 2 : ℝ) < (n : ℝ) / ε := by
          rw [lt_div_iff₀ hε]
          nlinarith
        have hsq : (2 : ℝ) ≤ ((n : ℝ) / ε) ^ 2 := by nlinarith
        have h1 := Real.log_le_log (by norm_num) hsq
        rw [Real.log_pow] at h1
        simpa using h1
    have hlog_half : Real.log ((n : ℝ) / (ε / 2)) ≤ 3 * Real.log ((n : ℝ) / ε) := by
      have hdiv : (n : ℝ) / (ε / 2) = 2 * ((n : ℝ) / ε) := by ring
      rw [hdiv, Real.log_mul (by norm_num) (ne_of_gt (by positivity))]
      linarith
    have hd_half :
        72 * (γ : ℝ)⁻¹ * Real.log (n : ℝ) * Real.log ((n : ℝ) / (ε / 2)) ≤ (d : ℝ) := by
      have hcoeff : 0 ≤ 72 * (γ : ℝ)⁻¹ * Real.log (n : ℝ) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hlog_half hcoeff
      linarith
    have hred := survival_probability_reduction C γ hρ hσ
    have hcnt := batched_counting_bound_explicit hn C γ hγ (half_pos hε) hd_half
    linarith
  · push Not at hcase
    have hn2 : n = 2 := by omega
    subst hn2
    have hΔH : (ρ - σ).IsHermitian :=
      hρ.posSemidef.isHermitian.sub hσ.posSemidef.isHermitian
    have hΔtr : (ρ - σ).trace = 0 := by
      rw [trace_sub, hρ.trace_eq_one, hσ.trace_eq_one, sub_self]
    have hΔnorm : (ρ - σ).traceNorm ≤ 2 := by
      have htd := traceDistance_le_one hρ hσ
      unfold traceDistance at htd
      linarith
    have hlin : C.circuitChannel (γ : ℝ) ρ - C.circuitChannel (γ : ℝ) σ =
        C.circuitChannel (γ : ℝ) (ρ - σ) := (map_sub _ ρ σ).symm
    rw [hlin]
    have hcontr := traceNorm_circuitChannel_two_le C γ hΔH hΔtr
    have hexp1 : (1 - (γ : ℝ)) ^ d ≤ Real.exp (-(d : ℝ) * (γ : ℝ)) := by
      have h1 : 1 - (γ : ℝ) ≤ Real.exp (-(γ : ℝ)) := by
        simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(γ : ℝ))
      have h2 := pow_le_pow_left₀ (sub_nonneg.mpr γ.2.2) h1 d
      rwa [← Real.exp_nat_mul, mul_neg, ← neg_mul] at h2
    have hlog2ε_pos : 0 < Real.log (2 / ε) := Real.log_pos ((one_lt_div hε).mpr hε2)
    have hdγ : Real.log (2 / ε) ≤ (d : ℝ) * (γ : ℝ) := by
      have h216 : (1 : ℝ) ≤ 216 * Real.log 2 := by linarith [one_lt_two_mul_log_two]
      have h1 : Real.log (2 / ε) ≤ 216 * Real.log 2 * Real.log (2 / ε) := by nlinarith
      have h2 : 216 * Real.log 2 * Real.log (2 / ε) ≤ (d : ℝ) * (γ : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right hd (le_of_lt hγ)
        have heq : 216 * (γ : ℝ)⁻¹ * Real.log (2 : ℝ) * Real.log ((2 : ℝ) / ε) * (γ : ℝ) =
            216 * Real.log 2 * Real.log (2 / ε) := by
          field_simp [ne_of_gt hγ]
        norm_num at hmul
        linarith
      exact h1.trans h2
    have hexp2 : Real.exp (-(d : ℝ) * (γ : ℝ)) ≤ ε / 2 := by
      have h2ε : 0 < 2 / ε := by positivity
      rw [neg_mul, Real.exp_neg, ← inv_div 2 ε, ← Real.exp_log h2ε]
      exact inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.mpr hdγ)
    calc (C.circuitChannel (γ : ℝ) (ρ - σ)).traceNorm
        ≤ (1 - (γ : ℝ)) ^ d * (ρ - σ).traceNorm := hcontr
      _ ≤ (1 - (γ : ℝ)) ^ d * 2 :=
          mul_le_mul_of_nonneg_left hΔnorm (pow_nonneg (sub_nonneg.mpr γ.2.2) d)
      _ ≤ Real.exp (-(d : ℝ) * (γ : ℝ)) * 2 :=
          mul_le_mul_of_nonneg_right hexp1 (by norm_num)
      _ ≤ (ε / 2) * 2 := mul_le_mul_of_nonneg_right hexp2 (by norm_num)
      _ = ε := by ring

/-- **Theorem 1.1** (`theorem:main`, `main.tex:279-284`), existential $O(\cdot)$ form:
there exists a universal constant $C > 0$ such that for every $n \ge 2$, $\gamma \in (0, 1]$,
$\epsilon > 0$, $d$-layer noisy Clifford-reset circuit $\Phi$ with
$d > C \gamma^{-1} \log(n) \log(n / \epsilon)$, and any two input states $\rho, \sigma$,
$$\|\Phi(\rho) - \Phi(\sigma)\|_1 \le \epsilon.$$ -/
theorem main_theorem :
    ∃ c : ℝ, 0 < c ∧
      ∀ {n d : ℕ}, 2 ≤ n →
        ∀ (C : NoisyCliffordResetCircuit n d) (γ : Set.Icc (0 : ℝ) 1), 0 < (γ : ℝ) →
        ∀ {ρ σ : Matrix (QubitBasis n) (QubitBasis n) ℂ},
          IsDensityMatrix ρ → IsDensityMatrix σ →
        ∀ {ε : ℝ}, 0 < ε →
        c * (γ : ℝ)⁻¹ * Real.log (n : ℝ) * Real.log ((n : ℝ) / ε) < (d : ℝ) →
        (C.circuitChannel (γ : ℝ) ρ - C.circuitChannel (γ : ℝ) σ).traceNorm ≤ ε :=
  ⟨216, by norm_num, fun hn C γ hγ _ _ hρ hσ _ hε hd ↦
    main_theorem_explicit hn C γ hγ hρ hσ hε (le_of_lt hd)⟩

/-! ### Edge cases `n = 1` and `n = 0` -/

/-- Companion memory-loss bound for `n = 1` qubit (where `Real.log 1 = 0`):
$\|\Phi(\rho) - \Phi(\sigma)\|_1 \le \epsilon$ whenever $d \ge \gamma^{-1} \log(6 / \epsilon)$. -/
theorem main_theorem_one_qubit {d : ℕ}
    (C : NoisyCliffordResetCircuit 1 d) (γ : Set.Icc (0 : ℝ) 1) (hγ : 0 < (γ : ℝ))
    {ρ σ : Matrix (QubitBasis 1) (QubitBasis 1) ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    {ε : ℝ} (hε : 0 < ε) (hd : (γ : ℝ)⁻¹ * Real.log (6 / ε) ≤ (d : ℝ)) :
    (C.circuitChannel (γ : ℝ) ρ - C.circuitChannel (γ : ℝ) σ).traceNorm ≤ ε := by
  have hred := survival_probability_reduction C γ hρ hσ
  have h6 : (3 : ℝ) / (ε / 2) = 6 / ε := by ring
  have hcnt := batched_counting_bound_one_qubit C γ hγ (half_pos hε) (by rwa [h6])
  linarith

/-- Companion memory-loss identity for `n = 0` qubits: the 1-dimensional state space has a unique
density matrix, so $\|\Phi(\rho) - \Phi(\sigma)\|_1 = 0$. -/
theorem main_theorem_zero_qubits {d : ℕ}
    (C : NoisyCliffordResetCircuit 0 d) (γ : Set.Icc (0 : ℝ) 1)
    {ρ σ : Matrix (QubitBasis 0) (QubitBasis 0) ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    (C.circuitChannel (γ : ℝ) ρ - C.circuitChannel (γ : ℝ) σ).traceNorm = 0 := by
  have hred := survival_probability_reduction C γ hρ hσ
  rw [batched_counting_bound_zero_qubits C γ, mul_zero] at hred
  exact le_antisymm hred (traceNorm_nonneg _)

/-! ### Operational Holevo–Helstrom distinguishability consequence (`main.tex:285`) -/

/-- Operational indistinguishability consequence of **Theorem 1.1** (`main.tex:285`):
under the hypotheses of `main_theorem_explicit`, no two-outcome POVM distinguisher can distinguish
$\Phi(\rho)$ from $\Phi(\sigma)$ with equal-prior success probability exceeding
$1/2 + \epsilon / 4$. -/
theorem distinguisher_success_prob_le {n d : ℕ} (hn : 2 ≤ n)
    (C : NoisyCliffordResetCircuit n d) (γ : Set.Icc (0 : ℝ) 1) (hγ : 0 < (γ : ℝ))
    {ρ σ : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    {ε : ℝ} (hε : 0 < ε)
    (hd : 216 * (γ : ℝ)⁻¹ * Real.log (n : ℝ) * Real.log ((n : ℝ) / ε) ≤ (d : ℝ))
    (M : POVM Bool (QubitBasis n)) :
    (1 / 2 : ℝ) * (M.densityProb (C.circuitChannel (γ : ℝ) ρ) false +
        M.densityProb (C.circuitChannel (γ : ℝ) σ) true) ≤
      1 / 2 + ε / 4 := by
  have hhel := helstrom_success_le M (C.isDensityMatrix_circuitChannel γ hρ)
    (C.isDensityMatrix_circuitChannel γ hσ)
  have hmain := main_theorem_explicit hn C γ hγ hρ hσ hε hd
  unfold traceDistance at hhel
  linarith

/-! ### Concrete non-degenerate 2-qubit Clifford+reset non-vacuity witness -/

private def cnotPerm (x : QubitBasis 2) : QubitBasis 2 :=
  fun i ↦ if i = 0 then x 0 else xor (x 0) (x 1)

private theorem cnotPerm_invol (x : QubitBasis 2) : cnotPerm (cnotPerm x) = x := by
  funext i
  fin_cases i
  · simp [cnotPerm]
  · simp only [cnotPerm, Fin.mk_one, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ite_false, ite_true]
    cases x 0 <;> cases x 1 <;> rfl

/-- The 2-qubit entangling CNOT gate $|a, b\rangle \mapsto |a, a \oplus b\rangle$. -/
def cnot2Matrix : Matrix (QubitBasis 2) (QubitBasis 2) ℂ :=
  Matrix.of fun i j ↦ if j = cnotPerm i then 1 else 0

private theorem cnot2Matrix_conjTranspose : cnot2Matrixᴴ = cnot2Matrix := by
  ext i j
  simp only [conjTranspose_apply, cnot2Matrix, of_apply]
  by_cases h : i = cnotPerm j
  · have h' : j = cnotPerm i := by rw [h, cnotPerm_invol]
    rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h')]
    simp
  · have h' : j ≠ cnotPerm i := fun heq ↦ h (by rw [heq, cnotPerm_invol])
    simp [h, h']

private theorem cnot2Matrix_mul_self : cnot2Matrix * cnot2Matrix = 1 := by
  ext i j
  simp only [Matrix.mul_apply, cnot2Matrix, of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (cnotPerm i)]
  · simp only [ite_true, one_mul]
    by_cases h : j = i
    · subst h; simp [cnotPerm_invol]
    · have h' : j ≠ cnotPerm (cnotPerm i) := by rwa [cnotPerm_invol]
      simp [h', Ne.symm h]
  · intro k _ hk
    simp [hk]
  · intro h
    exact absurd (Finset.mem_univ _) h

private theorem cnot2Matrix_mem_unitaryGroup :
    cnot2Matrix ∈ Matrix.unitaryGroup (QubitBasis 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, cnot2Matrix_conjTranspose]
  exact cnot2Matrix_mul_self

private def cnotPauliImage (s : PhaselessPauli 2) : PhaselessPauli 2 :=
  ⟨fun i ↦ if i = 0 then s.x 0 else xor (s.x 0) (s.x 1),
   fun i ↦ if i = 0 then xor (s.z 0) (s.z 1) else s.z 1⟩

private def cnotPauliPhase (s : PhaselessPauli 2) : ZMod 4 :=
  if s.x 0 && s.z 1 && (s.x 1 == s.z 0) then 2 else 0

private theorem cnot2Matrix_conj_pauli (s : PhaselessPauli 2) :
    cnot2Matrix * s.toMatrix * cnot2Matrixᴴ =
      (Complex.I ^ (cnotPauliPhase s).val) • (cnotPauliImage s).toMatrix := by
  rw [cnot2Matrix_conjTranspose]
  ext i j
  have hmul : (cnot2Matrix * s.toMatrix * cnot2Matrix) i j =
      s.toMatrix (cnotPerm i) (cnotPerm j) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (cnotPerm j)]
    · rw [Matrix.mul_apply, Finset.sum_eq_single (cnotPerm i)]
      · simp [cnot2Matrix, cnotPerm_invol]
      · intro k _ hk; simp [cnot2Matrix, hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro k _ hk
      have hk' : j ≠ cnotPerm k := fun h ↦ hk (by rw [h, cnotPerm_invol])
      simp [cnot2Matrix, hk']
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hmul, Matrix.smul_apply, smul_eq_mul, PhaselessPauli.toMatrix_apply_eq_prod,
    PhaselessPauli.toMatrix_apply_eq_prod, Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [cnotPerm, cnotPauliImage, cnotPauliPhase, Fin.isValue, ite_true,
    Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ite_false, pauli1_apply]
  have hbool : ∀ (a0 a1 b0 b1 x0 x1 z0 z1 : Bool),
      ((if b0 = a0 + x0 then
          (if x0 && z0 then Complex.I else 1) * (if z0 then (signVal b0 : ℂ) else 1)
        else 0) *
        if xor b0 b1 = xor a0 a1 + x1 then
          (if x1 && z1 then Complex.I else 1) * (if z1 then (signVal (xor b0 b1) : ℂ) else 1)
        else 0) =
      Complex.I ^ (if x0 && z1 && (x1 == z0) then (2 : ZMod 4) else 0).val *
        ((if b0 = a0 + x0 then
            (if x0 && xor z0 z1 then Complex.I else 1) *
              (if xor z0 z1 then (signVal b0 : ℂ) else 1)
          else 0) *
          if b1 = a1 + xor x0 x1 then
            (if xor x0 x1 && z1 then Complex.I else 1) * (if z1 then (signVal b1 : ℂ) else 1)
          else 0) := by
    intro a0 a1 b0 b1 x0 x1 z0 z1
    have hcond : (b0 = a0 + x0 ∧ xor b0 b1 = xor a0 a1 + x1) ↔
        (b0 = a0 + x0 ∧ b1 = a1 + xor x0 x1) := by
      cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> cases x0 <;> cases x1 <;> decide
    by_cases h1 : b0 = a0 + x0
    · by_cases h2 : b1 = a1 + xor x0 x1
      · have h2' : xor b0 b1 = xor a0 a1 + x1 := (hcond.mpr ⟨h1, h2⟩).2
        rw [ite_eq_left_of_eq_true _ _ (eq_true h2')]
        simp only [h1, h2, ite_true]
        have hsign_gen : ∀ u v : Bool,
            (if z0 then (signVal u : ℂ) else 1) *
              (if z1 then (signVal (xor u v) : ℂ) else 1) =
            (if xor z0 z1 then (signVal u : ℂ) else 1) *
              (if z1 then (signVal v : ℂ) else 1) := by
          intro u v
          cases u <;> cases v <;> cases z0 <;> cases z1 <;> simp [signVal]
        have hsign := hsign_gen (a0 + x0) (a1 + xor x0 x1)
        have hval2 : (2 : ZMod 4).val = 2 := rfl
        have hphase : (if x0 && z0 then Complex.I else 1) *
            (if x1 && z1 then Complex.I else 1) =
            Complex.I ^ (if x0 && z1 && (x1 == z0) then (2 : ZMod 4) else 0).val *
              ((if x0 && xor z0 z1 then Complex.I else 1) *
                (if xor x0 x1 && z1 then Complex.I else 1)) := by
          cases x0 <;> cases x1 <;> cases z0 <;> cases z1 <;>
            norm_num [ZMod.val_zero, hval2, Complex.I_sq]
        have hmul_rearr :
            ((if x0 && z0 then Complex.I else 1) * (if z0 then (signVal (a0 + x0) : ℂ) else 1)) *
              ((if x1 && z1 then Complex.I else 1) *
                (if z1 then (signVal (xor (a0 + x0) (a1 + xor x0 x1)) : ℂ) else 1)) =
            ((if x0 && z0 then Complex.I else 1) * (if x1 && z1 then Complex.I else 1)) *
              ((if z0 then (signVal (a0 + x0) : ℂ) else 1) *
                (if z1 then (signVal (xor (a0 + x0) (a1 + xor x0 x1)) : ℂ) else 1)) := by ring
        rw [hmul_rearr, hphase, hsign]
        ring
      · have h2' : xor b0 b1 ≠ xor a0 a1 + x1 := fun hc ↦ h2 (hcond.mp ⟨h1, hc⟩).2
        rw [ite_eq_right (fun hc ↦ absurd hc h2')]
        simp [h1, h2]
    · simp [h1]
  exact hbool (i 0) (i 1) (j 0) (j 1) (s.x 0) (s.x 1) (s.z 0) (s.z 1)

/-- The 2-qubit CNOT gate belongs to the 2-qubit Clifford group $\mathsf{C}_2$. -/
theorem isClifford_cnot2Matrix : IsClifford 2 cnot2Matrix :=
  IsClifford.of_conj_phaseless cnot2Matrix_mem_unitaryGroup fun s ↦
    ⟨cnotPauliPhase s, cnotPauliImage s, cnot2Matrix_conj_pauli s⟩

/-- Computational basis pure state $|b\rangle\langle b|$ as a density matrix. -/
private noncomputable def basisState {ι : Type*} [DecidableEq ι] (b : ι) :
    Matrix ι ι ℂ :=
  pureState (WithLp.toLp 2 (fun i : ι ↦ if i = b then (1 : ℂ) else 0))

private theorem isDensityMatrix_basisState {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ι) :
    IsDensityMatrix (basisState b) := by
  refine isDensityMatrix_pureState ?_
  rw [EuclideanSpace.norm_eq]
  rw [Finset.sum_eq_single b]
  · simp
  · intro i _ hi; simp [hi]
  · intro h; exact absurd (Finset.mem_univ b) h

/-- Unconditional non-degenerate joint witness for `main_theorem_explicit` and
`batched_counting_bound_explicit`: on $n = 2$ qubits, depth $d = 500$, noise rate $\gamma = 1/2$,
tolerance $\epsilon = 1/2$, with an explicit entangling CNOT + mid-circuit $|0\rangle\langle 0|$
reset circuit and distinct orthogonal pure input states $|00\rangle\langle 00| \neq
|11\rangle\langle 11|$, all hypotheses hold simultaneously and both conclusions follow. -/
theorem nonvacuity_main_theorem :
    ∃ (C : NoisyCliffordResetCircuit 2 500) (γ : Set.Icc (0 : ℝ) 1)
      (ρ σ : Matrix (QubitBasis 2) (QubitBasis 2) ℂ) (ε : ℝ),
      0 < (γ : ℝ) ∧ IsDensityMatrix ρ ∧ IsDensityMatrix σ ∧ ρ ≠ σ ∧ 0 < ε ∧
      216 * (γ : ℝ)⁻¹ * Real.log (2 : ℝ) * Real.log ((2 : ℝ) / ε) ≤ (500 : ℝ) ∧
      72 * (γ : ℝ)⁻¹ * Real.log (2 : ℝ) * Real.log ((2 : ℝ) / ε) ≤ (500 : ℝ) ∧
      (C.circuitChannel (γ : ℝ) ρ - C.circuitChannel (γ : ℝ) σ).traceNorm ≤ ε ∧
      ((circuitNoisePMF 2 500 γ).toOuterMeasure
        { b | ∃ s : PhaselessPauli 2, s ≠ 1 ∧
          IsNonIdentityPauliMultiple (C.sampledAdjoint b s.toMatrix) }).toReal ≤ ε := by
  let gCNOT : CliffordResetGate 2 := CliffordResetGate.clifford cnot2Matrix isClifford_cnot2Matrix
  let gReset : CliffordResetGate 2 :=
    CliffordResetGate.reset 1 (basisState false) (isDensityMatrix_basisState false)
  let C : NoisyCliffordResetCircuit 2 500 := ⟨fun _ ↦ [gCNOT, gReset]⟩
  let γ : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  let ρ : Matrix (QubitBasis 2) (QubitBasis 2) ℂ := basisState (fun _ : Fin 2 ↦ false)
  let σ : Matrix (QubitBasis 2) (QubitBasis 2) ℂ := basisState (fun _ : Fin 2 ↦ true)
  have hρ : IsDensityMatrix ρ := isDensityMatrix_basisState _
  have hσ : IsDensityMatrix σ := isDensityMatrix_basisState _
  have hne : ρ ≠ σ := by
    intro heq
    have h00 := congrFun (congrFun heq (fun _ ↦ false)) (fun _ ↦ false)
    have hft : (fun _ : Fin 2 ↦ false) ≠ (fun _ : Fin 2 ↦ true) := by
      intro h
      exact Bool.false_ne_true (congrFun h 0)
    simp [ρ, σ, basisState, hft] at h00
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hlog4 : Real.log ((2 : ℝ) / (1 / 2 : ℝ)) = 2 * Real.log 2 := by
    rw [show (2 : ℝ) / (1 / 2 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hd216 : 216 * (γ : ℝ)⁻¹ * Real.log (2 : ℝ) * Real.log ((2 : ℝ) / (1 / 2 : ℝ)) ≤
      (500 : ℝ) := by
    rw [hlog4]
    have hγval : (γ : ℝ)⁻¹ = 2 := by norm_num [γ]
    rw [hγval]
    have hsq : Real.log 2 * Real.log 2 < 0.49 := by nlinarith
    linarith
  have hd72 : 72 * (γ : ℝ)⁻¹ * Real.log (2 : ℝ) * Real.log ((2 : ℝ) / (1 / 2 : ℝ)) ≤
      (500 : ℝ) := by
    have hpos : 0 ≤ (γ : ℝ)⁻¹ * Real.log (2 : ℝ) * Real.log ((2 : ℝ) / (1 / 2 : ℝ)) := by
      rw [hlog4]; positivity
    linarith
  refine ⟨C, γ, ρ, σ, 1 / 2, by norm_num [γ], hρ, hσ, hne, by norm_num, hd216, hd72,
    main_theorem_explicit (by norm_num) C γ (by norm_num [γ]) hρ hσ (by norm_num) hd216,
    batched_counting_bound_explicit (by norm_num) C γ (by norm_num [γ]) (by norm_num) hd72⟩

end Papers.arxiv_2510_08451
