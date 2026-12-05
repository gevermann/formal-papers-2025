module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fengxia Liu, Zhiyong Zheng, Oleksiy
   Zhedanov, Yi Zhang, Heng Guo, Kun Tian, Zixian Gong, Zhiming Zheng, Zhe Hu, "Authenticated
   Sublinear Quantum Private Information Retrieval", arXiv:2504.04041v1,
   https://arxiv.org/abs/2504.04041v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Protocols.PIR.Collusion
public import CslibFrontier.Crypto.Protocols.PIR.Cube
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.Fourier
public import CslibFrontier.Foundations.Quantum.Pauli
public import Papers.arxiv_2504_04041.AuthenticatedQPIR
import CslibFrontier.Foundations.Quantum.POVM.Density

/-!
# Section 6: Multi-Server Quantum PIR (Algorithms 3–4, Remarks 1–2, Privacy & Collusion)

This module formalizes Section 6 of Liu et al., *Authenticated Sublinear Quantum Private
Information Retrieval* (`arXiv:2504.04041`, `main.tex:571-725`):

- **Query Toggle (`main.tex:578-585`)**: `toggleQuery Q i = symmDiff Q {i}` and exact parity
  recovery `paritySum x Q + paritySum x (toggleQuery Q i) = x i`.
- **Algorithm 3 (Two-Server QPIR via QFT, `main.tex:586-649`, `706`, `722`)**:
  - Genuine Hilbert-space states `|ψ₁⟩, |ψ₂⟩, |ψ₃⟩, |ψ₅⟩` using `Cslib.Quantum.qft N`.
  - Ancilla integrity check (`twoServer_ancilla_zero_prob`: `|0⟩` with probability `1`).
  - Generalized `QFT⁻¹` identity (`qftInv_phase_sum`, `main.tex:706`) and exact `m = 1` bit
    recovery (`twoServer_m1_exact_recovery`).
  - Privacy Claim 3 (`twoServer_server2_reduced_state`, `twoServer_psi3_local_reduced_states`,
    `main.tex:722`): reduced states of `|ψ₂⟩` and `|ψ₃⟩` on every single register are
    maximally mixed `(1 / N) I_N`, independent of `x_Q` and `x_Q + x_{Q'}`.
- **Remark 1 (`main.tex:652`) — Counterexample & Repair**:
  - `remark1_cyclic_qft_fails_m2`: for `m = 2` (`N = 4`), cyclic `QFT_4` computes modular sum
    `(1 + 1) mod 4 = 2 ≠ 0 = 1 ⊕ 1`.
  - `remark1_hadamard_xor_repair`: replacing cyclic `QFT_{2^m}` with the `(ℤ/2ℤ)^m` Fourier
    transform `H^{⊗ m}` extracts exact bitwise XOR `x_Q ⊕ x_{Q'}` for all `m ≥ 1`.
- **Remark 2 (`main.tex:655-656`)**: `pauliZ_ket` (`Z |x⟩ = (-1)^x |x⟩`) and phase-kickback
  bit extraction (`remark2_z_gate_extraction`).
- **Algorithm 4 (`k = 2^d`-Server QPIR, `main.tex:659-720`)**:
  - Direct recall of `Cslib.Crypto.Protocols.PIR.cube`: correctness (`isCorrect_cube`),
    single-server privacy (`isPrivate_cube`), uniform marginals (`eval_serverQuery_cube`),
    and communication (`communication_cube`, `hasScheme_two_pow_of_le_pow`).
  - Explicit subcube-parity counting (`subcube_target_in_unique`, `subcube_nontarget_even`,
    `subcube_xor_recovery`, `main.tex:701-703`).
  - **Refutation of Multi-Server `t`-Collusion Claim (`main.tex:714-719`)**:
    `kServer_two_colluding_servers_recover_index` and `kServer_not_two_private`, proving that
    for every `d ≥ 1` and `ℓ ≥ 2`, the two complementary servers `0^d` and `1^d` recover the
    entire target index `i` with probability `1`, so `¬ (cube (Fin d) (Fin ℓ)).IsTPrivate t`
    for every `t ≥ 2`.

## Main definitions

- `toggleQuery`, `paritySum`
- `twoServerPsi1`, `twoServerPsi2`, `twoServerPsi3`, `twoServerPsi5`
- `kServerSubcube`

## Main results

- `toggleQuery_eq_ite`, `paritySum_add_toggleQuery`
- `twoServerPsi1_apply_eq_exp`, `twoServer_ancilla_zero_prob`, `qftInv_phase_sum`,
  `twoServer_m1_exact_recovery`
- `twoServer_server2_reduced_state`, `twoServer_psi3_local_reduced_states`
- `remark1_cyclic_qft_fails_m2`, `remark1_hadamard_xor_repair`
- `pauliZ_ket`, `remark2_z_gate_extraction`
- `kServer_correct`, `kServer_single_server_private`, `kServer_communication`,
  `subcube_target_in_unique`, `subcube_nontarget_even`, `subcube_xor_recovery`
- `kServer_two_colluding_servers_recover_index`, `kServer_not_two_private`,
  `kServer_not_tPrivate_of_two_le`
-/

public section

namespace Papers.arxiv_2504_04041

open scoped BigOperators Matrix
open Cslib.Quantum Cslib.Crypto.Protocols.PIR

/-! ### Section 6.1: Query Toggle and Parity Recovery (`main.tex:578-585`) -/

section QueryToggle

/-- Query-set toggle `Q' = Q ⊕ i` (`main.tex:581-583`): adds `i` if `i ∉ Q` and removes `i`
if `i ∈ Q`. -/
def toggleQuery {α : Type*} [DecidableEq α] (Q : Finset α) (i : α) : Finset α :=
  symmDiff Q {i}

/-- Piecewise characterization of `toggleQuery` matching `main.tex:581-583` verbatim. -/
theorem toggleQuery_eq_ite {α : Type*} [DecidableEq α] (Q : Finset α) (i : α) :
    toggleQuery Q i = if i ∈ Q then Q.erase i else insert i Q := by
  ext j
  unfold toggleQuery
  simp only [Finset.mem_symmDiff, Finset.mem_singleton]
  split_ifs with hi
  · simp only [Finset.mem_erase]
    by_cases hji : j = i
    · subst hji; simp [hi]
    · simp [hji]
  · simp only [Finset.mem_insert]
    by_cases hji : j = i
    · subst hji; simp [hi]
    · simp [hji]

/-- Membership in `toggleQuery Q i` flips membership precisely at `j = i`. -/
theorem mem_toggleQuery_iff {α : Type*} [DecidableEq α] (Q : Finset α) (i j : α) :
    j ∈ toggleQuery Q i ↔ (if j = i then j ∉ Q else j ∈ Q) := by
  unfold toggleQuery
  simp only [Finset.mem_symmDiff, Finset.mem_singleton]
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji]

/-- XOR parity of database bits indexed by a subset `Q`, valued in `ZMod 2`. -/
def paritySum {α : Type*} (x : α → ZMod 2) (Q : Finset α) : ZMod 2 :=
  ∑ j ∈ Q, x j

/-- Exact two-server XOR recovery: `x_Q + x_{Q ⊕ i} = x_i` in `ZMod 2`. -/
theorem paritySum_add_toggleQuery {α : Type*} [DecidableEq α]
    (x : α → ZMod 2) (Q : Finset α) (i : α) :
    paritySum x Q + paritySum x (toggleQuery Q i) = x i := by
  rw [paritySum, paritySum, toggleQuery_eq_ite]
  have hchar2 : ∀ a : ZMod 2, a + a = 0 := fun a => by fin_cases a <;> decide
  split_ifs with hi
  · have hsplit := Finset.add_sum_erase Q x hi
    rw [← hsplit]
    calc
      x i + ∑ j ∈ Q.erase i, x j + ∑ j ∈ Q.erase i, x j
        = x i + ((∑ j ∈ Q.erase i, x j) + ∑ j ∈ Q.erase i, x j) := by ring
      _ = x i + 0 := by rw [hchar2]
      _ = x i := add_zero _
  · rw [Finset.sum_insert hi]
    calc
      (∑ j ∈ Q, x j) + (x i + ∑ j ∈ Q, x j)
        = x i + ((∑ j ∈ Q, x j) + ∑ j ∈ Q, x j) := by ring
      _ = x i + 0 := by rw [hchar2]
      _ = x i := add_zero _

end QueryToggle

/-! ### Section 6.2: Algorithm 3 (Two-Server QPIR via QFT, `main.tex:586-649, 706, 722`) -/

section TwoServerQPIR

/-- Stage 2 state `|ψ₁⟩ = QFT_N |x_Q⟩` of Server 1 (`main.tex:597-602`), using
`Cslib.Quantum.qft N`. -/
noncomputable def twoServerPsi1 (N : ℕ) [NeZero N] (xQ : ZMod N) :
    EuclideanSpace ℂ (ZMod N) :=
  WithLp.toLp 2 ((qft N : Matrix (ZMod N) (ZMod N) ℂ) *ᵥ (ket xQ).ofLp)

/-- Explicit exponential amplitude formula for `|ψ₁⟩` (`main.tex:597-600`):
`(|ψ₁⟩)_j = exp (2 π i · j · x_Q / N) / √N`. -/
theorem twoServerPsi1_apply_eq_exp (N : ℕ) [NeZero N] (xQ j : ZMod N) :
    (twoServerPsi1 N xQ).ofLp j =
      Complex.exp (2 * Real.pi * Complex.I * j.val * xQ.val / N) / Real.sqrt N := by
  simp only [twoServerPsi1, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, ket_apply]
  rw [Finset.sum_eq_single xQ]
  · simp [qft_apply_eq_exp]
  · intro k _ hk; simp [hk]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Explicit `stdAddChar` amplitude formula for `|ψ₁⟩`:
`(|ψ₁⟩)_j = (√N)⁻¹ · stdAddChar (j * x_Q)`. -/
theorem twoServerPsi1_apply (N : ℕ) [NeZero N] (xQ j : ZMod N) :
    (twoServerPsi1 N xQ).ofLp j = (((Real.sqrt N)⁻¹ : ℝ) : ℂ) * ZMod.stdAddChar (j * xQ) := by
  simp only [twoServerPsi1, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, ket_apply]
  rw [Finset.sum_eq_single xQ]
  · simp [qft_apply]
  · intro k _ hk; simp [hk]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Stage 2 state `|ψ₂⟩` after Server 1 applies parallel CNOTs onto ancilla `|0⟩_t`
(`main.tex:605-609`): `N^{-1/2} ∑_j e^{2πi x_Q j / N} |j⟩_c |j⟩_t`. -/
noncomputable def twoServerPsi2 (N : ℕ) [NeZero N] (xQ : ZMod N) :
    EuclideanSpace ℂ (ZMod N × ZMod N) :=
  WithLp.toLp 2 fun p => if p.1 = p.2 then (twoServerPsi1 N xQ).ofLp p.1 else 0

/-- Stage 2 global state `|ψ₃⟩` after Server 2 applies the controlled phase gate `C_j`
(`main.tex:613-627`): `N^{-1/2} ∑_j e^{2πi (x_Q + x_{Q'}) j / N} |j⟩_c |j⟩_t |x_{Q'}⟩`. -/
noncomputable def twoServerPsi3 (N : ℕ) [NeZero N] (xQ xQ' : ZMod N) :
    EuclideanSpace ℂ (ZMod N × ZMod N × ZMod N) :=
  WithLp.toLp 2 fun p =>
    if p.1 = p.2.1 ∧ p.2.2 = xQ' then (twoServerPsi1 N (xQ + xQ')).ofLp p.1 else 0

/-- Stage 3 state `|ψ₅⟩` after Client uncomputes register `t` via `|c, t⟩ ↦ |c, t - c⟩`
(`main.tex:640-645`): `N^{-1/2} ∑_j e^{2πi (x_Q + x_{Q'}) j / N} |j⟩_c |0⟩_t |x_{Q'}⟩`. -/
noncomputable def twoServerPsi5 (N : ℕ) [NeZero N] (xQ xQ' : ZMod N) :
    EuclideanSpace ℂ (ZMod N × ZMod N × ZMod N) :=
  WithLp.toLp 2 fun p => (twoServerPsi3 N xQ xQ').ofLp (p.1, p.2.1 + p.1, p.2.2)

/-- Explicit formula for `|ψ₅⟩`: register `t` is disentangled in `|0⟩_t`. -/
theorem twoServerPsi5_apply (N : ℕ) [NeZero N] (xQ xQ' : ZMod N)
    (p : ZMod N × ZMod N × ZMod N) :
    (twoServerPsi5 N xQ xQ').ofLp p =
      if p.2.1 = 0 ∧ p.2.2 = xQ' then (twoServerPsi1 N (xQ + xQ')).ofLp p.1 else 0 := by
  simp only [twoServerPsi5, twoServerPsi3, WithLp.ofLp_toLp]
  have heq : (p.1 = p.2.1 + p.1) ↔ p.2.1 = 0 := by
    constructor
    · intro h
      have := congrArg (· - p.1) h
      simpa using this.symm
    · intro h; simp [h]
  simp only [heq]

/-- Helper: `star (stdAddChar a) * stdAddChar a = 1` on `ZMod N`. -/
private theorem star_stdAddChar_mul_self (N : ℕ) [NeZero N] (a : ZMod N) :
    star (ZMod.stdAddChar a) * ZMod.stdAddChar a = 1 := by
  have h1 : star (ZMod.stdAddChar a) = ZMod.stdAddChar (-a) := by
    rw [Complex.star_def, ← AddChar.inv_apply_eq_conj, AddChar.map_neg_eq_inv]
  rw [h1, ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]

/-- Every `|ψ₁⟩` has unit norm. -/
theorem norm_twoServerPsi1 (N : ℕ) [NeZero N] (xQ : ZMod N) :
    ‖twoServerPsi1 N xQ‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have hterm : ∀ j : ZMod N, ‖(twoServerPsi1 N xQ).ofLp j‖ ^ 2 = (N : ℝ)⁻¹ := fun j => by
    rw [twoServerPsi1_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hch : ‖ZMod.stdAddChar (j * xQ)‖ = 1 := by
      have hsq : ‖ZMod.stdAddChar (j * xQ)‖ ^ 2 = 1 := by
        have h := star_stdAddChar_mul_self N (j * xQ)
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
        exact_mod_cast h
      nlinarith [norm_nonneg (ZMod.stdAddChar (j * xQ))]
    rw [hch, mul_one, sq_abs, inv_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
  simp_rw [hterm]
  simp [ZMod.card, NeZero.ne N]

/-- **Stage 3 Ancilla Integrity Check (`main.tex:646`)**:
measuring register `t` of `|ψ₅⟩` in the computational basis yields `|0⟩_t` with exact
probability `1` whenever both servers behave honestly. -/
theorem twoServer_ancilla_zero_prob (N : ℕ) [NeZero N] (xQ xQ' : ZMod N) :
    (POVM.basis (ι := ZMod N)).densityProb
      (partialTraceRight (partialTraceLeft (pureState (twoServerPsi5 N xQ xQ')))) 0 = 1 := by
  rw [POVM.densityProb_basis, partialTraceRight_apply]
  simp_rw [partialTraceLeft_apply]
  have hinner : ∀ s : ZMod N,
      ∑ c : ZMod N, pureState (twoServerPsi5 N xQ xQ') (c, 0, s) (c, 0, s) =
        if s = xQ' then 1 else 0 := fun s => by
    by_cases hs : s = xQ'
    · subst hs
      simp only [↓reduceIte, pureState_apply, twoServerPsi5_apply, and_self, twoServerPsi1_apply]
      have hterm : ∀ c : ZMod N,
          (((Real.sqrt N)⁻¹ : ℝ) : ℂ) * ZMod.stdAddChar (c * (xQ + s)) *
            star ((((Real.sqrt N)⁻¹ : ℝ) : ℂ) * ZMod.stdAddChar (c * (xQ + s))) =
          (N : ℂ)⁻¹ := fun c => by
        rw [star_mul']
        calc
          (((Real.sqrt N)⁻¹ : ℝ) : ℂ) * ZMod.stdAddChar (c * (xQ + s)) *
              (star (((Real.sqrt N)⁻¹ : ℝ) : ℂ) * star (ZMod.stdAddChar (c * (xQ + s))))
            = ((((Real.sqrt N)⁻¹ : ℝ) : ℂ) * star (((Real.sqrt N)⁻¹ : ℝ) : ℂ)) *
                (star (ZMod.stdAddChar (c * (xQ + s))) * ZMod.stdAddChar (c * (xQ + s))) := by
                ring
          _ = (N : ℂ)⁻¹ * 1 := by
                rw [star_stdAddChar_mul_self, Complex.star_def, Complex.conj_ofReal,
                  sqrt_inv_mul_sqrt_inv]
          _ = (N : ℂ)⁻¹ := mul_one _
      simp_rw [hterm]
      simp [ZMod.card, NeZero.ne N]
    · simp only [hs, ↓reduceIte]
      refine Finset.sum_eq_zero fun c _ => ?_
      simp [pureState_apply, twoServerPsi5_apply, hs]
  have hsum :
      (∑ s : ZMod N, ∑ c : ZMod N,
        pureState (twoServerPsi5 N xQ xQ') (c, 0, s) (c, 0, s)) = 1 := by
    simp_rw [hinner]
    simp
  rw [hsum, Complex.one_re]

/-- **Generalized `QFT⁻¹` Phase-Sum Extraction (`main.tex:647, 706`)**:
applying `QFT_N⁻¹ = (qft N)ᴴ` to the Fourier state `|ψ₁(S)⟩ = N^{-1/2} ∑_j e^{2πi S j / N} |j⟩`
recovers the exact basis state `|S⟩ = |(∑ x_k) mod N⟩` for any `S : ZMod N`. -/
theorem qftInv_phase_sum (N : ℕ) [NeZero N] (S : ZMod N) :
    WithLp.toLp 2 ((qft N : Matrix (ZMod N) (ZMod N) ℂ)ᴴ *ᵥ (twoServerPsi1 N S).ofLp) =
      ket S := by
  ext j
  simp only [twoServerPsi1, WithLp.ofLp_toLp, Matrix.mulVec_mulVec]
  have hu : (qft N : Matrix (ZMod N) (ZMod N) ℂ)ᴴ * (qft N : Matrix (ZMod N) (ZMod N) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (qft N).prop
  rw [hu, Matrix.one_mulVec]

/-- **Algorithm 3 Single-Bit (`m = 1, N = 2`) Exact Recovery (`main.tex:647`)**:
when `m = 1` (`N = 2`), modular addition in `ZMod 2` coincides with XOR, so applying `QFT_2⁻¹`
to `|ψ₁(x_Q + x_{Q⊕i})⟩` recovers `|x_i⟩` with exact probability `1`. -/
theorem twoServer_m1_exact_recovery {ℓ : ℕ} (x : Fin ℓ → ZMod 2)
    (Q : Finset (Fin ℓ)) (i : Fin ℓ) :
    WithLp.toLp 2 ((qft 2 : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ *ᵥ
      (twoServerPsi1 2 (paritySum x Q + paritySum x (toggleQuery Q i))).ofLp) = ket (x i) := by
  rw [qftInv_phase_sum, paritySum_add_toggleQuery]

/-- **Privacy Claim 3a (`main.tex:722`)**:
tracing out Server 1's register `c` from `|ψ₂⟩⟨ψ₂|` leaves Server 2's received register `t` in
the maximally mixed state `(1 / N) I_N`, completely independent of Server 1's value `x_Q`. -/
theorem twoServer_server2_reduced_state (N : ℕ) [NeZero N] (xQ : ZMod N) :
    partialTraceLeft (pureState (twoServerPsi2 N xQ)) =
      (N : ℂ)⁻¹ • (1 : Matrix (ZMod N) (ZMod N) ℂ) := by
  ext t₁ t₂
  simp only [partialTraceLeft_apply, pureState_apply, twoServerPsi2,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases ht : t₁ = t₂
  · subst ht
    simp only [↓reduceIte, mul_one]
    rw [Finset.sum_eq_single t₁]
    · simp only [↓reduceIte, twoServerPsi1_apply, star_mul']
      calc
        (((Real.sqrt N)⁻¹ : ℝ) : ℂ) * ZMod.stdAddChar (t₁ * xQ) *
            (star (((Real.sqrt N)⁻¹ : ℝ) : ℂ) * star (ZMod.stdAddChar (t₁ * xQ)))
          = ((((Real.sqrt N)⁻¹ : ℝ) : ℂ) * star (((Real.sqrt N)⁻¹ : ℝ) : ℂ)) *
              (star (ZMod.stdAddChar (t₁ * xQ)) * ZMod.stdAddChar (t₁ * xQ)) := by ring
        _ = (N : ℂ)⁻¹ * 1 := by
              rw [star_stdAddChar_mul_self, Complex.star_def, Complex.conj_ofReal,
                sqrt_inv_mul_sqrt_inv]
        _ = (N : ℂ)⁻¹ := mul_one _
    · intro c _ hc; simp [hc]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · simp only [ht, ↓reduceIte, mul_zero]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases h1 : c = t₁
    · have h2 : c ≠ t₂ := fun h => ht (h1.symm.trans h)
      simp [h2]
    · simp [h1]

/-- **Privacy Claim 3b (`main.tex:722`)**:
in the global state `|ψ₃⟩`, the local reduced density matrix on register `c` alone and on
register `t` alone are both equal to `(1 / N) I_N`, completely independent of `x_Q + x_{Q'}`. -/
theorem twoServer_psi3_local_reduced_states (N : ℕ) [NeZero N] (xQ xQ' : ZMod N) :
    partialTraceRight (pureState (twoServerPsi3 N xQ xQ')) =
        (N : ℂ)⁻¹ • (1 : Matrix (ZMod N) (ZMod N) ℂ) ∧
      partialTraceRight (partialTraceLeft (pureState (twoServerPsi3 N xQ xQ'))) =
        (N : ℂ)⁻¹ • (1 : Matrix (ZMod N) (ZMod N) ℂ) := by
  have hphase : ∀ j : ZMod N,
      (twoServerPsi1 N (xQ + xQ')).ofLp j * star ((twoServerPsi1 N (xQ + xQ')).ofLp j) =
        (N : ℂ)⁻¹ := fun j => by
    rw [twoServerPsi1_apply, star_mul']
    calc
      (((Real.sqrt N)⁻¹ : ℝ) : ℂ) * ZMod.stdAddChar (j * (xQ + xQ')) *
          (star (((Real.sqrt N)⁻¹ : ℝ) : ℂ) * star (ZMod.stdAddChar (j * (xQ + xQ'))))
        = ((((Real.sqrt N)⁻¹ : ℝ) : ℂ) * star (((Real.sqrt N)⁻¹ : ℝ) : ℂ)) *
            (star (ZMod.stdAddChar (j * (xQ + xQ'))) * ZMod.stdAddChar (j * (xQ + xQ'))) := by
            ring
      _ = (N : ℂ)⁻¹ * 1 := by
            rw [star_stdAddChar_mul_self, Complex.star_def, Complex.conj_ofReal,
              sqrt_inv_mul_sqrt_inv]
      _ = (N : ℂ)⁻¹ := mul_one _
  refine ⟨?_, ?_⟩
  · ext c₁ c₂
    simp only [partialTraceRight_apply, pureState_apply, twoServerPsi3,
      Fintype.sum_prod_type, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hc : c₁ = c₂
    · subst hc
      simp only [↓reduceIte, mul_one]
      rw [Finset.sum_eq_single c₁]
      · rw [Finset.sum_eq_single xQ']
        · simp only [and_self, ↓reduceIte, hphase]
        · intro s _ hs; simp [hs]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro t _ ht; refine Finset.sum_eq_zero fun s _ => ?_; simp [Ne.symm ht]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [hc, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun s _ => ?_
      by_cases h1 : c₁ = t
      · have h2 : c₂ ≠ t := fun h => hc (h1.trans h.symm)
        simp [h2]
      · simp [h1]
  · ext t₁ t₂
    simp only [partialTraceRight_apply, partialTraceLeft_apply, pureState_apply, twoServerPsi3,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases ht : t₁ = t₂
    · subst ht
      simp only [↓reduceIte, mul_one]
      rw [Finset.sum_eq_single xQ']
      · rw [Finset.sum_eq_single t₁]
        · simp only [and_self, ↓reduceIte, hphase]
        · intro c _ hc; simp [hc]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro s _ hs; refine Finset.sum_eq_zero fun c _ => ?_; simp [hs]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [ht, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun c _ => ?_
      by_cases h1 : c = t₁
      · have h2 : c ≠ t₂ := fun h => ht (h1.symm.trans h)
        simp [h2]
      · simp [h1]

end TwoServerQPIR

/-! ### Section 6.3: Remark 1 (Counterexample & Bitwise `H^{⊗ m}` Repair) and Remark 2 -/

section Remarks1And2

/-- **Formalization note witness (Remark 1, `main.tex:652`)**:
for multi-bit records (`m = 2`, `N = 2^2 = 4`), cyclic `QFT_4` extracts modular addition
`(1 + 1) mod 4 = 2`, which differs from bitwise XOR `1 ⊕ 1 = 0`. -/
theorem remark1_cyclic_qft_fails_m2 :
    let xQ : ZMod 4 := 1
    let xQ' : ZMod 4 := 1
    WithLp.toLp 2 ((qft 4 : Matrix (ZMod 4) (ZMod 4) ℂ)ᴴ *ᵥ
      (twoServerPsi1 4 (xQ + xQ')).ofLp) = ket (2 : ZMod 4) ∧
      (2 : ZMod 4) ≠ (0 : ZMod 4) := by
  refine ⟨?_, by decide⟩
  simpa [show (1 : ZMod 4) + 1 = 2 by decide] using qftInv_phase_sum 4 (2 : ZMod 4)

/-- **Repaired Remark 1 (`main.tex:652`)**:
replacing cyclic `QFT_{2^m}` with the group Fourier transform `H^{⊗ m}` over `(ℤ/2ℤ)^m`
transforms the phase state `2^{-m/2} ∑_j (-1)^{j · (x_Q ⊕ x_{Q'})} |j⟩` into the exact bitwise
XOR state `|x_Q ⊕ x_{Q'}⟩` for every word length `m : ℕ`. -/
theorem remark1_hadamard_xor_repair {m : ℕ} (xQ xQ' : Fin m → Bool) :
    let phaseState : EuclideanSpace ℂ (Fin m → Bool) :=
      WithLp.toLp 2 fun j =>
        (((Real.sqrt (2 ^ m : ℝ))⁻¹ : ℝ) : ℂ) * gf2Sign j xQ * gf2Sign j xQ'
    let hadamardApply : EuclideanSpace ℂ (Fin m → Bool) :=
      WithLp.toLp 2 fun z =>
        (((Real.sqrt (2 ^ m : ℝ))⁻¹ : ℝ) : ℂ) *
          ∑ j : Fin m → Bool, gf2Sign j z * phaseState.ofLp j
    hadamardApply = ket (fun k => xor (xQ k) (xQ' k)) := by
  intro phaseState hadamardApply
  ext z
  simp only [hadamardApply, phaseState, ket_apply]
  have hsc : (((Real.sqrt (2 ^ m : ℝ))⁻¹ : ℝ) : ℂ) *
      (((Real.sqrt (2 ^ m : ℝ))⁻¹ : ℝ) : ℂ) = ((2 ^ m : ℂ)⁻¹) := by
    rw [← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2 ^ m)]
    simp
  have hcomb :
      (((Real.sqrt (2 ^ m : ℝ))⁻¹ : ℝ) : ℂ) *
        ∑ j : Fin m → Bool,
          gf2Sign j z * ((((Real.sqrt (2 ^ m : ℝ))⁻¹ : ℝ) : ℂ) * gf2Sign j xQ * gf2Sign j xQ') =
      ((2 ^ m : ℂ)⁻¹) *
        ∑ j : Fin m → Bool, gf2Sign j (fun k => xor (z k) (xor (xQ k) (xQ' k))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : gf2Sign j z * (gf2Sign j xQ * gf2Sign j xQ') =
        gf2Sign j (fun k => xor (z k) (xor (xQ k) (xQ' k))) := by
      rw [gf2Sign_mul_gf2Sign, gf2Sign_mul_gf2Sign]
    rw [← hsc, ← h1]
    ring
  rw [hcomb, sum_gf2Sign]
  have hiff : ((fun k => xor (z k) (xor (xQ k) (xQ' k))) = fun _ => false) ↔
      z = fun k => xor (xQ k) (xQ' k) := by
    constructor
    · intro h
      ext k
      have hk := congrFun h k
      cases hzk : z k <;> cases h1 : xQ k <;> cases h2 : xQ' k <;> simp_all
    · intro h
      subst h
      ext k
      dsimp only
      cases xQ k <;> cases xQ' k <;> rfl
  simp only [hiff]
  by_cases hz : z = fun k => xor (xQ k) (xQ' k)
  · subst hz
    simp only [↓reduceIte]
    exact inv_mul_cancel₀ (pow_ne_zero m (by norm_num : (2 : ℂ) ≠ 0))
  · simp [hz]

/-- **Remark 2 (`main.tex:655`)**: `pauliZ |x⟩ = (-1)^x |x⟩` on computational basis kets. -/
theorem pauliZ_ket (x : Bool) :
    WithLp.toLp 2 (pauliZ *ᵥ (ket x).ofLp) =
      (if x then (-1 : ℂ) else 1) • ket x := by
  ext b
  simp only [pauliZ_mulVec, ket_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases hbx : b = x
  · subst hbx; simp
  · simp [hbx]

/-- **Remark 2 (`main.tex:655-656`)**: `Z`-gate phase-kickback bit extraction recovers
`|x_Q ⊕ x_{Q'}⟩` via `H · Z^{x_{Q'}} · Z^{x_Q} · H |0⟩ = |x_Q ⊕ x_{Q'}⟩`. -/
theorem remark2_z_gate_extraction (xQ xQ' : Bool) :
    let H : Matrix Bool Bool ℂ :=
      Matrix.of fun a b => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * if a && b then (-1 : ℂ) else 1
    let Zpow (b : Bool) : Matrix Bool Bool ℂ := if b then pauliZ else 1
    WithLp.toLp 2 ((H * Zpow xQ' * Zpow xQ * H) *ᵥ (ket false).ofLp) = ket (xor xQ xQ') := by
  intro H Zpow
  have hsq2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  ext b
  cases xQ <;> cases xQ' <;> cases b <;>
    (simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, H, Zpow, Matrix.of_apply,
      pauliZ_apply, ket_apply, Fintype.sum_bool, Bool.false_eq_true, Bool.true_eq_false,
      Bool.false_and, Bool.true_and, Bool.bne_false, Bool.bne_true, Bool.not_false, Bool.not_true,
      ↓reduceIte, mul_one, mul_zero, add_zero, zero_add, mul_neg, neg_mul, neg_neg]
     ring_nf)
  all_goals (rw [hsq2]; norm_num)

end Remarks1And2

/-! ### Section 6.4: Algorithm 4 (`k = 2^d`-Server QPIR) & Collusion Refutation -/

section KServerQPIR

/-- Direct recall of Algorithm 4 correctness (`main.tex:701-703`): the `2^d`-server cube PIR
scheme `Cslib.Crypto.Protocols.PIR.cube (Fin d) (Fin ℓ)` is perfectly correct. -/
theorem kServer_correct (d ℓ : ℕ) : (cube (Fin d) (Fin ℓ)).IsCorrect :=
  isCorrect_cube

/-- Direct recall of Algorithm 4 single-server privacy (Privacy Claim 1, `main.tex:712`):
`Cslib.Crypto.Protocols.PIR.cube (Fin d) (Fin ℓ)` is information-theoretically 1-private,
with every individual server's query uniformly distributed. -/
theorem kServer_single_server_private (d ℓ : ℕ) :
    (cube (Fin d) (Fin ℓ)).IsPrivate ∧
      ∀ (σ : Fin d → Bool) (i : Fin d → Fin ℓ),
        Cslib.ProbComp.eval ((cube (Fin d) (Fin ℓ)).serverQuery σ i) =
          Cslib.Probability.PMF.uniformOfFintype (Fin d → Fin ℓ → Bool) :=
  ⟨isPrivate_cube, fun σ i => eval_serverQuery_cube σ i⟩

/-- Direct recall of Algorithm 4 communication complexity (`main.tex:659-698`):
`2^d · (d · ℓ + 1)` bits total across `2^d` servers for `n ≤ ℓ^d`. -/
theorem kServer_communication (d ℓ : ℕ) :
    communication (Fin d → Bool) (Fin d → Fin ℓ → Bool) Bool = 2 ^ d * (d * ℓ + 1) := by
  simpa using communication_cube (D := Fin d) (ι := Fin ℓ)

/-- Sublinear multi-server existence theorem (`main.tex:659-698`), recalling
`Cslib.Crypto.Protocols.PIR.hasScheme_two_pow_of_le_pow`. -/
theorem kServer_hasScheme {n d ℓ : ℕ} (h : n ≤ ℓ ^ d) :
    HasScheme (Fin n) (2 ^ d) (2 ^ d * (d * ℓ + 1)) :=
  hasScheme_two_pow_of_le_pow h

/-- The `d`-dimensional subcube query family sent to server `σ : Fin d → Bool` in Algorithm 4
(`main.tex:667-676`): `Q_t^0` if `σ t = false` and `Q_t^0 ⊕ i_t` if `σ t = true`. -/
def kServerSubcube {d ℓ : ℕ} (Q₀ : Fin d → Finset (Fin ℓ)) (i : Fin d → Fin ℓ)
    (σ : Fin d → Bool) : Finset (Fin d → Fin ℓ) :=
  Finset.univ.filter fun j =>
    ∀ t : Fin d, j t ∈ (if σ t then toggleQuery (Q₀ t) (i t) else Q₀ t)

/-- **Subcube Parity Lemma 1 (`main.tex:702`)**:
the target index `i = (i₁, ..., i_d)` lies in **exactly one** of the `2^d` subcubes
`kServerSubcube Q₀ i σ`. -/
theorem subcube_target_in_unique {d ℓ : ℕ} (Q₀ : Fin d → Finset (Fin ℓ)) (i : Fin d → Fin ℓ) :
    ∃! σ : Fin d → Bool, i ∈ kServerSubcube Q₀ i σ := by
  let σ₀ : Fin d → Bool := fun t => decide (i t ∉ Q₀ t)
  refine ⟨σ₀, ?_, ?_⟩
  · simp only [kServerSubcube, Finset.mem_filter, Finset.mem_univ, true_and]
    intro t
    by_cases ht : i t ∈ Q₀ t
    · simp [σ₀, ht]
    · simp [σ₀, ht, mem_toggleQuery_iff]
  · intro σ hσ
    simp only [kServerSubcube, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    ext t
    have ht := hσ t
    by_cases hmem : i t ∈ Q₀ t
    · cases hσt : σ t
      · simp [σ₀, hmem]
      · simp [hσt, mem_toggleQuery_iff, hmem] at ht
    · cases hσt : σ t
      · simp [hσt, hmem] at ht
      · simp [σ₀, hmem]

/-- **Subcube Parity Lemma 2 (`main.tex:702`)**:
every non-target index `j ≠ i` lies in an **even** number of the `2^d` subcubes
`kServerSubcube Q₀ i σ`. -/
theorem subcube_nontarget_even {d ℓ : ℕ} (Q₀ : Fin d → Finset (Fin ℓ))
    {i j : Fin d → Fin ℓ} (hne : j ≠ i) :
    Even (Finset.univ.filter fun σ : Fin d → Bool => j ∈ kServerSubcube Q₀ i σ).card := by
  have hex : ∃ t₀ : Fin d, j t₀ ≠ i t₀ := by
    by_contra h
    push Not at h
    exact hne (funext h)
  obtain ⟨t₀, ht₀⟩ := hex
  let S := Finset.univ.filter fun σ : Fin d → Bool => j ∈ kServerSubcube Q₀ i σ
  let f : (Fin d → Bool) → (Fin d → Bool) := fun σ => Function.update σ t₀ !(σ t₀)
  have hf_inv : ∀ σ, f (f σ) = σ := fun σ => by
    ext t; by_cases h : t = t₀ <;> simp [f, h]
  have hf_ne : ∀ σ, f σ ≠ σ := fun σ h => by
    have ht := congrFun h t₀
    simp [f] at ht
  have hf_mem : ∀ σ ∈ S, f σ ∈ S := fun σ hσ => by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, kServerSubcube] at hσ ⊢
    intro t
    by_cases h : t = t₀
    · subst h
      have horig := hσ t
      simp only [f, Function.update_self]
      cases hσt : σ t
      · simp only [hσt, Bool.false_eq_true, ↓reduceIte] at horig
        simp [mem_toggleQuery_iff, ht₀, horig]
      · simp only [hσt, ↓reduceIte, mem_toggleQuery_iff, ht₀] at horig
        simp [horig]
    · simpa [f, Function.update_of_ne h] using hσ t
  -- Partition `S` into `σ t₀ = false` and `σ t₀ = true`; `f` is a bijection between them
  let S₀ := S.filter fun σ => σ t₀ = false
  let S₁ := S.filter fun σ => σ t₀ = true
  have hdisj : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_left]
    intro σ h0 h1
    simp only [S₀, S₁, Finset.mem_filter] at h0 h1
    rw [h0.2] at h1
    exact Bool.false_ne_true h1.2
  have hunion : S₀ ∪ S₁ = S := by
    ext σ
    simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter]
    cases σ t₀ <;> simp
  have hcard_eq : S₀.card = S₁.card := by
    refine Finset.card_bij (fun σ _ => f σ) ?_ ?_ ?_
    · intro σ hσ
      simp only [S₀, S₁, Finset.mem_filter] at hσ ⊢
      exact ⟨hf_mem σ hσ.1, by simp [f, hσ.2]⟩
    · intro σ₁ _ σ₂ _ heq
      have := congrArg f heq
      rwa [hf_inv, hf_inv] at this
    · intro σ hσ
      simp only [S₁, Finset.mem_filter] at hσ
      refine ⟨f σ, ?_, hf_inv σ⟩
      simp only [S₀, Finset.mem_filter]
      exact ⟨hf_mem σ hσ.1, by simp [f, hσ.2]⟩
  change Even S.card
  rw [← hunion, Finset.card_union_of_disjoint hdisj, hcard_eq]
  exact ⟨S₁.card, rfl⟩

/-- **Algorithm 4 Explicit Subcube XOR Recovery (`main.tex:695-703`)**:
XORing all `2^d` subcube parities recovers the exact target bit `x i` in `ZMod 2`. -/
theorem subcube_xor_recovery {d ℓ : ℕ} (Q₀ : Fin d → Finset (Fin ℓ))
    (x : (Fin d → Fin ℓ) → ZMod 2) (i : Fin d → Fin ℓ) :
    (∑ σ : Fin d → Bool, paritySum x (kServerSubcube Q₀ i σ)) = x i := by
  simp only [paritySum]
  have hswap :
      (∑ σ : Fin d → Bool, ∑ j ∈ kServerSubcube Q₀ i σ, x j) =
        ∑ j : Fin d → Fin ℓ,
          ((Finset.univ.filter fun σ : Fin d → Bool => j ∈ kServerSubcube Q₀ i σ).card : ZMod 2) *
            x j := by
    calc
      ∑ σ : Fin d → Bool, ∑ j ∈ kServerSubcube Q₀ i σ, x j
        = ∑ σ : Fin d → Bool, ∑ j : Fin d → Fin ℓ,
            if j ∈ kServerSubcube Q₀ i σ then x j else 0 := by
            refine Finset.sum_congr rfl fun σ _ => ?_
            rw [← Finset.sum_filter]
            congr 1
            ext j
            simp
      _ = ∑ j : Fin d → Fin ℓ, ∑ σ : Fin d → Bool,
            if j ∈ kServerSubcube Q₀ i σ then x j else 0 := Finset.sum_comm
      _ = ∑ j : Fin d → Fin ℓ,
            ((Finset.univ.filter fun σ : Fin d → Bool => j ∈ kServerSubcube Q₀ i σ).card : ZMod 2) *
              x j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hswap, Finset.sum_eq_single i]
  · obtain ⟨σ₀, hσ₀, huniq⟩ := subcube_target_in_unique Q₀ i
    have hfilt : (Finset.univ.filter fun σ : Fin d → Bool => i ∈ kServerSubcube Q₀ i σ) = {σ₀} := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => huniq σ h, fun h => h ▸ hσ₀⟩
    rw [hfilt, Finset.card_singleton, Nat.cast_one, one_mul]
  · intro j _ hj
    obtain ⟨m, hm⟩ := subcube_nontarget_even Q₀ hj
    have hzero : ((m + m : ℕ) : ZMod 2) = 0 := by
      push_cast
      have h2 : (2 : ZMod 2) = 0 := by decide
      calc
        (m : ZMod 2) + (m : ZMod 2) = (2 : ZMod 2) * (m : ZMod 2) := by ring
        _ = 0 := by rw [h2, zero_mul]
    rw [hm, hzero, zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- **Collusion Refutation Lemma (`main.tex:714-719`)**:
in Algorithm 4 (`cube (Fin d) (Fin ℓ)`), for EVERY query sample `(r, q)` in the support of
`(cube (Fin d) (Fin ℓ)).query i`, the two complementary servers `σ₀ = (fun _ => false)` and
`σ₁ = (fun _ => true)` satisfy `q σ₀ t + q σ₁ t = Pi.single (i t) true` for every coordinate
`t : Fin d`, deterministically revealing the entire target index `i` with probability `1`. -/
theorem kServer_two_colluding_servers_recover_index {d ℓ : ℕ}
    {i : Fin d → Fin ℓ} {r : Unit} {q : (Fin d → Bool) → Fin d → Fin ℓ → Bool}
    (hrq : (r, q) ∈ (Cslib.ProbComp.eval ((cube (Fin d) (Fin ℓ)).query i)).support) :
    ∀ t : Fin d, q (fun _ => false) t + q (fun _ => true) t = Pi.single (i t) true := by
  -- Flip coordinates `0, 1, ..., k - 1` one by one using `query_update_cube`
  let prefixMask (k : ℕ) : Fin d → Bool := fun s => decide (s.val < k)
  have hstep : ∀ k : ℕ, k ≤ d →
      ∀ t : Fin d,
        q (prefixMask k) t =
          if t.val < k then q (fun _ => false) t + Pi.single (i t) true
          else q (fun _ => false) t := by
    intro k
    induction k with
    | zero =>
      intro _ t
      simp [prefixMask]
    | succ k ih =>
      intro hk t
      let l : Fin d := ⟨k, hk⟩
      have hupd : Function.update (prefixMask k) l (!(prefixMask k l)) = prefixMask (k + 1) := by
        ext s
        by_cases hsl : s = l
        · subst hsl
          simp [prefixMask, l]
        · have hne : s.val ≠ k := fun h => hsl (Fin.ext h)
          have hiff : s.val < k + 1 ↔ s.val < k := by omega
          simp [Function.update_of_ne hsl, prefixMask, hiff]
      have hq_upd := query_update_cube hrq (prefixMask k) l
      rw [hupd] at hq_upd
      have ht_eq := congrFun hq_upd t
      by_cases htl : t = l
      · subst htl
        simp only [Function.update_self, l, lt_add_iff_pos_right, zero_lt_one,
          ↓reduceIte] at ht_eq ⊢
        rw [ht_eq, ih (Nat.le_of_lt hk) l]
        simp [l]
      · have hne : t.val ≠ k := fun h => htl (Fin.ext h)
        have hiff : t.val < k + 1 ↔ t.val < k := by omega
        simp only [Function.update_of_ne htl] at ht_eq
        rw [ht_eq, ih (Nat.le_of_lt hk) t]
        simp only [hiff]
  have htrue : prefixMask d = fun _ => true := by
    ext s; simp [prefixMask, s.isLt]
  intro t
  have hlast := hstep d le_rfl t
  rw [htrue] at hlast
  simp only [t.isLt, ↓reduceIte] at hlast
  rw [hlast]
  ext u
  simp only [Pi.add_apply]
  cases q (fun _ => false) t u <;> cases (Pi.single (i t) true : Fin ℓ → Bool) u <;> decide

/-- **Refutation of Multi-Server `t`-Collusion Claim (`arXiv:2504.04041`,
`main.tex:714-719`)**:
for every `d ≥ 1` and `ℓ ≥ 2` (`k = 2^d` servers, database size `n = ℓ^d`), the Algorithm 4
cube PIR scheme `cube (Fin d) (Fin ℓ)` is **NOT** `2`-private (`¬ IsTPrivate 2`). -/
theorem kServer_not_two_private {d ℓ : ℕ} (hd : 1 ≤ d) (hℓ : 2 ≤ ℓ) :
    ¬ (cube (Fin d) (Fin ℓ)).IsTPrivate 2 := by
  intro hpriv
  let t₀ : Fin d := ⟨0, hd⟩
  let i₀ : Fin d → Fin ℓ := fun _ => ⟨0, by omega⟩
  let i₁ : Fin d → Fin ℓ := fun _ => ⟨1, hℓ⟩
  let servers : Fin 2 → (Fin d → Bool) := fun b =>
    if b.val = 0 then (fun _ => false) else (fun _ => true)
  have heq := hpriv.eval_tupleQuery_eq servers (by simp) i₀ i₁
  -- Pick any query tuple `((), q)` in the nonempty support of `(cube (Fin d) (Fin ℓ)).query i₀`
  obtain ⟨⟨r, q⟩, hrq⟩ :=
    (Cslib.ProbComp.eval ((cube (Fin d) (Fin ℓ)).query i₀)).support_nonempty
  let view : Fin 2 → Fin d → Fin ℓ → Bool := fun j => q (servers j)
  have hmem0 :
      view ∈ (Cslib.ProbComp.eval ((cube (Fin d) (Fin ℓ)).tupleQuery servers i₀)).support := by
    rw [Scheme.eval_tupleQuery, PMF.mem_support_map_iff]
    exact ⟨(r, q), hrq, rfl⟩
  rw [heq, Scheme.eval_tupleQuery, PMF.mem_support_map_iff] at hmem0
  obtain ⟨⟨r', q'⟩, hrq', hview⟩ := hmem0
  have hrec0 := kServer_two_colluding_servers_recover_index hrq t₀
  have hrec1 := kServer_two_colluding_servers_recover_index hrq' t₀
  have hq0 : q' (fun _ => false) = q (fun _ => false) := congrFun hview ⟨0, by omega⟩
  have hq1 : q' (fun _ => true) = q (fun _ => true) := congrFun hview ⟨1, by omega⟩
  rw [hq0, hq1] at hrec1
  have hsingle : (Pi.single (i₀ t₀) true : Fin ℓ → Bool) = Pi.single (i₁ t₀) true :=
    hrec0.symm.trans hrec1
  have hval := congrFun hsingle ⟨0, by omega⟩
  have hne01 : (⟨0, by omega⟩ : Fin ℓ) ≠ ⟨1, hℓ⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  simp only [i₀, i₁, Pi.single_eq_same, Pi.single_eq_of_ne hne01] at hval
  cases hval

/-- **Collusion Refutation for all `t ≥ 2`**:
for every `d ≥ 1`, `ℓ ≥ 2`, and collusion threshold `t ≥ 2`,
`¬ (cube (Fin d) (Fin ℓ)).IsTPrivate t`. -/
theorem kServer_not_tPrivate_of_two_le {d ℓ t : ℕ} (hd : 1 ≤ d) (hℓ : 2 ≤ ℓ) (ht : 2 ≤ t) :
    ¬ (cube (Fin d) (Fin ℓ)).IsTPrivate t := fun h =>
  kServer_not_two_private hd hℓ (h.mono ht)

/-- Non-vacuity witness for Algorithm 4 (`d = 2, ℓ = 2`, `4` servers, `4`-bit database):
`cube (Fin 2) (Fin 2)` satisfies correctness and `1`-privacy, yet fails `2`-privacy. -/
theorem kServer_cube_nonvacuous_and_refuted :
    (cube (Fin 2) (Fin 2)).IsCorrect ∧
      (cube (Fin 2) (Fin 2)).IsPrivate ∧
      ¬ (cube (Fin 2) (Fin 2)).IsTPrivate 2 :=
  ⟨isCorrect_cube, isPrivate_cube, kServer_not_two_private (by norm_num) (by norm_num)⟩

end KServerQPIR

end Papers.arxiv_2504_04041

end
