module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michelle Wynne Sze, David Zsolt Manrique,
   David Muñoz Ramo, Nathan Fitzpatrick, "Shorter width truncated Taylor series for Hamiltonian
   dynamics simulations", arXiv:2511.09461, https://arxiv.org/abs/2511.09461. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Basic.NNReal.Defs
public import Papers.arxiv_2511_09461.BerryEquivalence
public import Papers.arxiv_2511_09461.BlockEncoding
public import Papers.arxiv_2511_09461.Hamiltonian
public import Papers.arxiv_2511_09461.RuntimeAnalysis
public import Papers.arxiv_2511_09461.ShorterWidthCircuit

import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import CslibFrontier.Foundations.Quantum.Measurement
import CslibFrontier.Foundations.Quantum.Pauli
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 1D Transverse-Field Ising Model and Joint Non-Vacuity Witnesses

This module formalizes the 1D transverse-field Ising model Hamiltonian
$H = J \sum_{\langle i, j \rangle} Z_i Z_j + h \sum_{i=0}^{n-1} X_i$ used throughout Sze et al.,
*Shorter width truncated Taylor series for Hamiltonian dynamics simulations* (`arXiv:2511.09461`,
Figs. 3, 4, 6 at `main.tex:286, 406, 484`), and constructs unconditional, non-degenerate joint
witnesses instantiating the paper's headline block-encoding, circuit equivalence, qubit reduction,
spectral lower-bound, and runtime-advantage theorems.

## Main definitions

* `ising1DHamiltonian`: open-chain $n$-site 1D transverse-field Ising model as an explicit
  `pauliLCU` Hamiltonian with $(n - 1) + n$ Pauli terms.

## Main results

* `ising1DHamiltonian_isHermitian`: the 1D Ising Hamiltonian is Hermitian for all $n, J, h$.
* `ising1DHamiltonian_l1Norm`: exact $\ell_1$-norm $\|\alpha\|_1 = (n - 1) J + n h$.
* `ising1DHamiltonian_fourSite_params`: exact Fig. 3 / Fig. 4 parameters ($n = 4, L = 7, J = 1,
  h = 1/2, \|\alpha\|_1 = 5$) and qubit width drop from $32$ to $10$ at $K = 7$.
* `ising_twoSite_full_pipeline_witness`: unconditional joint non-vacuity instantiation of
  `exists_prepare_unitary`, `wTildeOp_successProb`, `berryCircuitW_successProb_eq_wTilde`,
  `shorterWidthQubits_lt_berryQubits`, `successProb_Hk_ge_spectral`,
  `deferredRuntime_Hk_le_spectral`, `midCircuitTotalRuntime_Hk_lt_of_prob_lt_one`, and
  `wTildeAvgRuntime_lt_firstOrder_sharp` on the 2-site Ising model ($J = 1, h = 1/2, \tau = 1/20,
  K = 3, \kappa = 2$).
-/

public section

open scoped NNReal Matrix

namespace Papers.arxiv_2511_09461

section IsingModel

/-- LCU coefficients for the open-chain $n$-site 1D transverse-field Ising model: $n - 1$ bond
couplings $J$ followed by $n$ transverse-field strengths $h$. -/
def ising1DCoeff (n : ℕ) (J h : ℝ≥0) : Fin ((n - 1) + n) → ℝ≥0 :=
  fun ℓ ↦ if ℓ.val < n - 1 then J else h

/-- Pauli strings for the open-chain $n$-site 1D transverse-field Ising model: nearest-neighbor
$Z_i Z_{i+1}$ for $0 \le i < n - 1$, followed by single-site $X_i$ for $0 \le i < n$. -/
def ising1DPauli (n : ℕ) : Fin ((n - 1) + n) → Fin n → PauliOp :=
  fun ℓ q ↦
    if ℓ.val < n - 1 then
      if q.val = ℓ.val ∨ q.val = ℓ.val + 1 then PauliOp.Z else PauliOp.I
    else
      if q.val = ℓ.val - (n - 1) then PauliOp.X else PauliOp.I

/-- Open-chain $n$-site 1D transverse-field Ising model Hamiltonian
$H = J \sum_{i=0}^{n-2} Z_i Z_{i+1} + h \sum_{i=0}^{n-1} X_i$ (`main.tex:286, 406, 484`). -/
noncomputable def ising1DHamiltonian (n : ℕ) (J h : ℝ≥0) :
    LCUHamiltonian (Fin n → Bool) ((n - 1) + n) :=
  pauliLCU n ((n - 1) + n) (ising1DCoeff n J h) (fun _ ↦ 0) (ising1DPauli n)

/-- Every 1D transverse-field Ising Hamiltonian is Hermitian. -/
theorem ising1DHamiltonian_isHermitian (n : ℕ) (J h : ℝ≥0) :
    (ising1DHamiltonian n J h).hamiltonian.IsHermitian := by
  unfold ising1DHamiltonian Matrix.IsHermitian
  rw [LCUHamiltonian.hamiltonian_eq_sum, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [pauliLCU_coeff, pauliLCU_term, phasedPauliUnitary_coe]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul, Matrix.conjTranspose_smul,
    Complex.star_def, Complex.conj_ofReal]
  rw [(pauliStringMatrix_isHermitian (ising1DPauli n ℓ)).eq]

/-- Exact $\ell_1$-norm of the $n$-site open-chain 1D transverse-field Ising model:
$\|\alpha\|_1 = (n - 1) J + n h$. -/
theorem ising1DHamiltonian_l1Norm (n : ℕ) (J h : ℝ≥0) :
    (ising1DHamiltonian n J h).l1Norm = ((n - 1 : ℕ) : ℝ) * (J : ℝ) + (n : ℝ) * (h : ℝ) := by
  unfold ising1DHamiltonian
  rw [LCUHamiltonian.l1Norm_eq_sum]
  simp only [pauliLCU_coeff, ising1DCoeff]
  rw [Fin.sum_univ_add]
  have h1 :
      ∑ i : Fin (n - 1),
          ((if (Fin.castAdd n i).val < n - 1 then J else h : ℝ≥0) : ℝ) =
        ((n - 1 : ℕ) : ℝ) * (J : ℝ) := by
    have hterm : ∀ i : Fin (n - 1),
        ((if (Fin.castAdd n i).val < n - 1 then J else h : ℝ≥0) : ℝ) = (J : ℝ) := fun i ↦ by
      simp [i.isLt]
    simp_rw [hterm]
    simp
  have h2 :
      ∑ i : Fin n,
          ((if (Fin.natAdd (n - 1) i).val < n - 1 then J else h : ℝ≥0) : ℝ) =
        (n : ℝ) * (h : ℝ) := by
    have hterm : ∀ i : Fin n,
        ((if (Fin.natAdd (n - 1) i).val < n - 1 then J else h : ℝ≥0) : ℝ) = (h : ℝ) := fun i ↦ by
      simp
    simp_rw [hterm]
    simp
  rw [h1, h2]

/-- Fig. 3 / Fig. 4 4-site 1D Ising parameters ($n = 4, L = 7, J = 1, h = 1/2$):
$\|\alpha\|_1 = 5$, and at $K = 7$ ($\kappa = 3$) the circuit width drops from $32$ qubits
in Berry et al.'s $W$ to $10$ qubits in $\widetilde{W}$. -/
theorem ising1DHamiltonian_fourSite_params :
    (ising1DHamiltonian 4 1 (1 / 2 : ℝ≥0)).l1Norm = 5 ∧
    berryQubits 7 7 4 = 32 ∧
    shorterWidthQubits 7 7 4 = 10 ∧
    shorterWidthQubits 7 7 4 < berryQubits 7 7 4 := by
  have hl1 : (ising1DHamiltonian 4 1 (1 / 2 : ℝ≥0)).l1Norm = 5 := by
    rw [ising1DHamiltonian_l1Norm]
    norm_num
  have hb : berryQubits 7 7 4 = 32 := by decide
  have hs : shorterWidthQubits 7 7 4 = 10 := by decide
  exact ⟨hl1, hb, hs, by omega⟩

end IsingModel

section NonVacuityWitness

private lemma sum_fin2_bool_ex {α : Type*} [AddCommMonoid α] (f : (Fin 2 → Bool) → α) :
    ∑ r : Fin 2 → Bool, f r =
      f ![false, false] + f ![false, true] + f ![true, false] + f ![true, true] := by
  let e : (Fin 2 → Bool) ≃ Bool × Bool :=
    { toFun := fun g ↦ (g 0, g 1)
      invFun := fun p ↦ ![p.1, p.2]
      left_inv := fun g ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun p ↦ by rfl }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  simp only [e, Fintype.sum_bool]
  ac_rfl

private lemma vec2_eq_iff_ex (a b c d : Bool) :
    (![a, b] : Fin 2 → Bool) = ![c, d] ↔ a = c ∧ b = d := by
  constructor
  · intro h; exact ⟨congr_fun h 0, congr_fun h 1⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- Explicit expansion of the 2-site 1D Ising Hamiltonian with $J = 1, h = 1/2$:
$H = Z_0 Z_1 + \frac{1}{2} X_0 + \frac{1}{2} X_1$. -/
private lemma ising2_hamiltonian_eq :
    (ising1DHamiltonian 2 1 (1 / 2 : ℝ≥0)).hamiltonian =
      pauliStringMatrix ![PauliOp.Z, PauliOp.Z] +
        ((1 / 2 : ℂ) • pauliStringMatrix ![PauliOp.X, PauliOp.I]) +
        ((1 / 2 : ℂ) • pauliStringMatrix ![PauliOp.I, PauliOp.X]) := by
  unfold ising1DHamiltonian
  rw [LCUHamiltonian.hamiltonian_eq_sum]
  have hsum3 :
      ∑ ℓ : Fin ((2 - 1) + 2),
          (((pauliLCU 2 ((2 - 1) + 2) (ising1DCoeff 2 1 (1 / 2 : ℝ≥0)) (fun _ ↦ 0)
              (ising1DPauli 2)).coeff ℓ : ℝ) : ℂ) •
            ((pauliLCU 2 ((2 - 1) + 2) (ising1DCoeff 2 1 (1 / 2 : ℝ≥0)) (fun _ ↦ 0)
              (ising1DPauli 2)).term ℓ : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) =
        pauliStringMatrix (ising1DPauli 2 ⟨0, by norm_num⟩) +
          ((1 / 2 : ℂ) • pauliStringMatrix (ising1DPauli 2 ⟨1, by norm_num⟩)) +
          ((1 / 2 : ℂ) • pauliStringMatrix (ising1DPauli 2 ⟨2, by norm_num⟩)) := by
    simp only [pauliLCU_coeff, pauliLCU_term, phasedPauliUnitary_coe, Complex.ofReal_zero,
      mul_zero, Complex.exp_zero, one_smul]
    rw [Fin.sum_univ_three]
    simp only [ising1DCoeff, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
  rw [hsum3]
  have hp0 : ising1DPauli 2 ⟨0, by norm_num⟩ = ![PauliOp.Z, PauliOp.Z] := by
    ext i; fin_cases i <;> decide
  have hp1 : ising1DPauli 2 ⟨1, by norm_num⟩ = ![PauliOp.X, PauliOp.I] := by
    ext i; fin_cases i <;> decide
  have hp2 : ising1DPauli 2 ⟨2, by norm_num⟩ = ![PauliOp.I, PauliOp.X] := by
    ext i; fin_cases i <;> decide
  rw [hp0, hp1, hp2]

/-- Squared identity $H^2 = \frac{3}{2} I + \frac{1}{2} X_0 X_1$ for the 2-site 1D Ising model
($J = 1, h = 1/2$). -/
private lemma ising2_hamiltonian_sq :
    (ising1DHamiltonian 2 1 (1 / 2 : ℝ≥0)).hamiltonian ^ 2 =
      ((3 / 2 : ℂ) • (1 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)) +
        ((1 / 2 : ℂ) • pauliStringMatrix ![PauliOp.X, PauliOp.X]) := by
  rw [sq, ising2_hamiltonian_eq]
  ext p q
  have hp : p = ![p 0, p 1] := by ext i; fin_cases i <;> rfl
  have hq : q = ![q 0, q 1] := by ext i; fin_cases i <;> rfl
  rw [hp, hq]
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, sum_fin2_bool_ex,
    pauliStringMatrix_apply, Fin.prod_univ_two, PauliOp.matrix_I, PauliOp.matrix_X,
      PauliOp.matrix_Z,
    Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliZ_apply, Matrix.one_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, vec2_eq_iff_ex]
  cases p 0 <;> cases p 1 <;> cases q 0 <;> cases q 1 <;>
    norm_num [Bool.not_true, Bool.not_false]

/-- Unconditional, concrete, non-degenerate joint non-vacuity witness instantiating ALL major
results of `arXiv:2511.09461` simultaneously on the 2-site 1D transverse-field Ising model
($J = 1, h = 1/2, \|\alpha\|_1 = 2, \tau = 1/20, K = 3, \kappa = 2, |\psi\rangle = |00\rangle,
d = \widetilde{d} = 1$):
1. Constructive $\mathrm{PREPARE}$ unitaries $P, \widetilde{B}, B_k$ exist with unit target states.
2. Shorter-width circuit $\widetilde{W}$ achieves exact success probability
   $\|U_{\tau, 3} |00\rangle\|^2 / \|\widetilde{\beta}\|_1^2 > 0$, identical to Berry et al.'s $W$.
3. Strict qubit reduction: $6 < 11$ qubits.
4. Spectral lower bound (`main.tex:331-333`) with $\lambda_0 = 1 > 0$:
   $(\lambda_0 / \|\alpha\|_1)^{4} = 1/16 \le \|\widetilde{H}^2 |00\rangle\|^2 = 5/32$.
5. Strict Eq. (15) mid-circuit runtime advantage for $k = 2$ ($p_1 = 3/8 < 1$).
6. Strict repaired Eq. (16) runtime upper bound for $\widetilde{W}$ at $K = 3, \tau = 1/20$. -/
theorem ising_twoSite_full_pipeline_witness :
    let H := ising1DHamiltonian 2 1 (1 / 2 : ℝ≥0)
    let τ : ℝ≥0 := (1 / 20 : ℝ≥0)
    let ψ : EuclideanSpace ℂ (Fin 2 → Bool) := Cslib.Quantum.ket ![false, false]
    let emb : Fin ((2 - 1) + 2) ↪ (Fin 2 → Bool) :=
      finToBitsEmb 2 2 (by norm_num)
    let hK : 3 < 2 ^ 2 := by norm_num
    ∃ (P : Matrix.unitaryGroup (Fin 2 → Bool) ℂ)
      (Btilde : Matrix.unitaryGroup (Fin 2 → Bool) ℂ)
      (Bk : Matrix.unitaryGroup (Fin 3 → Bool) ℂ),
      IsPrepareUnitary P (fun _ ↦ false) (prepareVec H.coeff emb) ∧
      IsPrepareUnitary Btilde (fun _ ↦ false) (taylorPrepareVec H τ 3 2 hK) ∧
      IsPrepareUnitary Bk (fun _ ↦ false) (unaryPrepareVec H τ 3) ∧
      H.hamiltonian.IsHermitian ∧
      H.l1Norm = 2 ∧
      ‖ψ‖ = 1 ∧
      ‖Matrix.toEuclideanCLM (n := Fin 2 → Bool) (𝕜 := ℂ) H.rescaledHamiltonian ψ‖ ^ 2 = 3 / 8 ∧
      ‖Matrix.toEuclideanCLM (n := Fin 2 → Bool) (𝕜 := ℂ) (H.rescaledHamiltonian ^ 2) ψ‖ ^ 2 =
        5 / 32 ∧
      0 < ‖Matrix.toEuclideanCLM (n := Fin 2 → Bool) (𝕜 := ℂ) (H.truncatedTaylor τ 3) ψ‖ ^ 2 /
        H.taylorL1Norm τ 3 ^ 2 ∧
      Cslib.Quantum.measureProb
          (Matrix.toEuclideanCLM (n := (Fin 2 → Bool) × ((Fin 2 → Bool) × (Fin 2 → Bool))) (𝕜 := ℂ)
            (wTildeOp Btilde (lcuBlockUnitary H emb P) (fun _ ↦ false))
            (Cslib.Quantum.prodState (Cslib.Quantum.ket (fun _ ↦ false))
              (Cslib.Quantum.prodState (Cslib.Quantum.ket (fun _ ↦ false)) ψ)))
          (Finset.univ.filter fun p ↦ p.1 = fun _ ↦ false) =
        ‖Matrix.toEuclideanCLM (n := Fin 2 → Bool) (𝕜 := ℂ) (H.truncatedTaylor τ 3) ψ‖ ^ 2 /
          H.taylorL1Norm τ 3 ^ 2 ∧
      ‖Cslib.Quantum.condState (fun _ : Fin 3 ↦ (fun _ : Fin 2 ↦ false))
          (Cslib.Quantum.condState (fun _ : Fin 3 ↦ false)
            (Matrix.toEuclideanCLM
              (n := (Fin 3 → Bool) × ((Fin 3 → Fin 2 → Bool) × (Fin 2 → Bool))) (𝕜 := ℂ)
              (berryCircuitW Bk (lcuBlockUnitary H emb P) : Matrix _ _ ℂ)
              (Cslib.Quantum.prodState (Cslib.Quantum.ket (fun _ ↦ false))
                (Cslib.Quantum.prodState
                  (Cslib.Quantum.ket (fun _ : Fin 3 ↦ (fun _ : Fin 2 ↦ false))) ψ))))‖ ^ 2 =
        Cslib.Quantum.measureProb
          (Matrix.toEuclideanCLM (n := (Fin 2 → Bool) × ((Fin 2 → Bool) × (Fin 2 → Bool))) (𝕜 := ℂ)
            (wTildeOp Btilde (lcuBlockUnitary H emb P) (fun _ ↦ false))
            (Cslib.Quantum.prodState (Cslib.Quantum.ket (fun _ ↦ false))
              (Cslib.Quantum.prodState (Cslib.Quantum.ket (fun _ ↦ false)) ψ)))
          (Finset.univ.filter fun p ↦ p.1 = fun _ ↦ false) ∧
      shorterWidthQubits 3 3 2 < berryQubits 3 3 2 ∧
      midCircuitSingleShotRuntime (stepSuccessProb H.rescaledHamiltonian ψ) 1 2 /
          (∏ i ∈ Finset.range 2, stepSuccessProb H.rescaledHamiltonian ψ i) <
        (2 : ℝ) * 1 /
          ‖Matrix.toEuclideanCLM (n := Fin 2 → Bool) (𝕜 := ℂ) (H.rescaledHamiltonian ^ 2) ψ‖ ^ 2 ∧
      (1 / H.l1Norm) ^ (2 * 2) ≤
        ‖Matrix.toEuclideanCLM (n := Fin 2 → Bool) (𝕜 := ℂ) (H.rescaledHamiltonian ^ 2) ψ‖ ^ 2 ∧
      wTildeAvgRuntime H τ 2 1 ψ <
        ((3 : ℝ) * 1 /
          (‖Matrix.toEuclideanCLM (n := Fin 2 → Bool) (𝕜 := ℂ) (H.truncatedTaylor τ 3) ψ‖ ^ 2 /
            H.taylorL1Norm τ 3 ^ 2)) *
          (1 - (((2 : ℕ) : ℝ) / (3 : ℝ)) *
            (((τ : ℝ) * H.l1Norm / H.taylorL1Norm τ 3) *
              (1 - ‖Matrix.toEuclideanCLM (n := Fin 2 → Bool) (𝕜 := ℂ)
                H.rescaledHamiltonian ψ‖ ^ 2))) := by
  intro H τ ψ emb hK
  have hHerm : H.hamiltonian.IsHermitian := ising1DHamiltonian_isHermitian 2 1 (1 / 2 : ℝ≥0)
  have hl1 : H.l1Norm = 2 := by
    rw [ising1DHamiltonian_l1Norm]
    norm_num
  have hα : 0 < H.l1Norm := by linarith
  have hψ : ‖ψ‖ = 1 := Cslib.Quantum.norm_ket _
  have hsum_pos : 0 < ∑ j : Fin ((2 - 1) + 2), (H.coeff j : ℝ) := by
    rw [← H.l1Norm_eq_sum]; exact hα
  obtain ⟨P, hP⟩ := exists_prepare_unitary (fun _ : Fin 2 ↦ false) (prepareVec H.coeff emb)
    (norm_prepareVec H.coeff emb hsum_pos)
  obtain ⟨Btilde, hB⟩ := exists_prepare_unitary (fun _ : Fin 2 ↦ false)
    (taylorPrepareVec H τ 3 2 hK) (norm_taylorPrepareVec H τ 3 2 hK)
  obtain ⟨Bk, hBk⟩ := exists_prepare_unitary (fun _ : Fin 3 ↦ false)
    (unaryPrepareVec H τ 3) (norm_unaryPrepareVec H τ 3)
  have hH_psi_norm :
      ‖Matrix.toEuclideanCLM (n := Fin 2 → Bool) (𝕜 := ℂ) H.hamiltonian ψ‖ ^ 2 = 3 / 2 := by
    rw [EuclideanSpace.norm_sq_eq, sum_fin2_bool_ex]
    have hentry : ∀ (a b : Bool),
        (Matrix.toEuclideanCLM (n := Fin 2 → Bool) (𝕜 := ℂ) H.hamiltonian ψ).ofLp ![a, b] =
          if a = false ∧ b = false then (1 : ℂ)
          else if a = true ∧ b = false then (1 / 2 : ℂ)
          else if a = false ∧ b = true then (1 / 2 : ℂ)
          else 0 := by
      intro a b
      rw [toEuclideanCLM_ofLp, ising2_hamiltonian_eq]
      simp only [Matrix.mulVec, dotProduct, sum_fin2_bool_ex, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, pauliStringMatrix_apply, Fin.prod_univ_two, PauliOp.matrix_I,
        PauliOp.matrix_X, PauliOp.matrix_Z, Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliZ_apply,
        Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ψ, Cslib.Quantum.ket_apply,
        vec2_eq_iff_ex]
      cases a <;> cases b <;> norm_num [Bool.not_true, Bool.not_false]
    rw [hentry false false, hentry false true, hentry true false, hentry true true]
    norm_num
  have hp1 :
      ‖Matrix.toEuclideanCLM (n := Fin 2 → Bool) (𝕜 := ℂ) H.rescaledHamiltonian ψ‖ ^ 2 = 3 / 8 := by
    rw [H.rescaledHamiltonian_eq_smul, map_smul, FunLike.coe_smul, Pi.smul_apply, norm_smul,
      mul_pow, norm_div, norm_neg, Complex.norm_I, Complex.norm_real, hl1,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hH_psi_norm]
    norm_num
  have hH2_psi_norm :
      ‖Matrix.toEuclideanCLM (n := Fin 2 → Bool) (𝕜 := ℂ) (H.hamiltonian ^ 2) ψ‖ ^ 2 = 5 / 2 := by
    rw [EuclideanSpace.norm_sq_eq, sum_fin2_bool_ex]
    have hentry : ∀ (a b : Bool),
        (Matrix.toEuclideanCLM (n := Fin 2 → Bool) (𝕜 := ℂ) (H.hamiltonian ^ 2) ψ).ofLp ![a, b] =
          if a = false ∧ b = false then (3 / 2 : ℂ)
          else if a = true ∧ b = true then (1 / 2 : ℂ)
          else 0 := by
      intro a b
      rw [toEuclideanCLM_ofLp, ising2_hamiltonian_sq]
      simp only [Matrix.mulVec, dotProduct, sum_fin2_bool_ex, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, pauliStringMatrix_apply, Fin.prod_univ_two, PauliOp.matrix_X,
        Cslib.Quantum.pauliX_apply, Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        ψ, Cslib.Quantum.ket_apply, vec2_eq_iff_ex]
      cases a <;> cases b <;> norm_num [Bool.not_true, Bool.not_false]
    rw [hentry false false, hentry false true, hentry true false, hentry true true]
    norm_num
  have hp2 :
      ‖Matrix.toEuclideanCLM (n := Fin 2 → Bool) (𝕜 := ℂ) (H.rescaledHamiltonian ^ 2) ψ‖ ^ 2 =
        5 / 32 := by
    rw [H.rescaledHamiltonian_pow 2, map_smul, FunLike.coe_smul, Pi.smul_apply, norm_smul,
      mul_pow, norm_div, norm_pow, norm_neg, Complex.norm_I, one_pow, norm_pow, Complex.norm_real,
      hl1, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hH2_psi_norm]
    norm_num
  -- Positivity of `p_W̃`: `‖U_{τ,3} ψ‖ ≥ ‖ψ‖ - ∑_{k=1}^3 β̃_k ‖H̃^k ψ‖ ≥ 1 - (‖β̃‖₁ - 1) > 0`
  have hpW_pos :
      0 < ‖Matrix.toEuclideanCLM (n := Fin 2 → Bool) (𝕜 := ℂ) (H.truncatedTaylor τ 3) ψ‖ ^ 2 /
        H.taylorL1Norm τ 3 ^ 2 := by
    have hnorm_pos :
        0 < ‖Matrix.toEuclideanCLM (n := Fin 2 → Bool) (𝕜 := ℂ) (H.truncatedTaylor τ 3) ψ‖ := by
      have hdecomp :
          Matrix.toEuclideanCLM (n := Fin 2 → Bool) (𝕜 := ℂ) (H.truncatedTaylor τ 3) ψ =
            ψ + ∑ k ∈ (Finset.range 4).erase 0,
              (H.taylorCoeff τ k : ℂ) •
                Matrix.toEuclideanCLM (n := Fin 2 → Bool) (𝕜 := ℂ)
                  (H.rescaledHamiltonian ^ k) ψ := by
        rw [H.truncatedTaylor_eq_sum, map_sum, FunLike.coe_sum, Finset.sum_apply,
          ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by norm_num : 0 < 4))]
        simp only [LCUHamiltonian.taylorCoeff_zero, Complex.ofReal_one, pow_zero, one_smul,
          map_one, one_apply_eq_self, map_smul, FunLike.coe_smul, Pi.smul_apply]
      have htail_le :
          ‖∑ k ∈ (Finset.range 4).erase 0,
              (H.taylorCoeff τ k : ℂ) •
                Matrix.toEuclideanCLM (n := Fin 2 → Bool) (𝕜 := ℂ)
                  (H.rescaledHamiltonian ^ k) ψ‖ ≤
            ∑ k ∈ (Finset.range 4).erase 0, H.taylorCoeff τ k := by
        calc
          ‖∑ k ∈ (Finset.range 4).erase 0,
              (H.taylorCoeff τ k : ℂ) •
                Matrix.toEuclideanCLM (n := Fin 2 → Bool) (𝕜 := ℂ)
                  (H.rescaledHamiltonian ^ k) ψ‖
            ≤ ∑ k ∈ (Finset.range 4).erase 0,
                ‖(H.taylorCoeff τ k : ℂ) •
                  Matrix.toEuclideanCLM (n := Fin 2 → Bool) (𝕜 := ℂ)
                    (H.rescaledHamiltonian ^ k) ψ‖ := norm_sum_le _ _
          _ ≤ ∑ k ∈ (Finset.range 4).erase 0, H.taylorCoeff τ k := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              rw [norm_smul, Complex.norm_real,
                Real.norm_of_nonneg (H.taylorCoeff_nonneg τ k)]
              have hk := H.norm_rescaledHamiltonian_pow_mulVec_le k ψ
              rw [hψ] at hk
              nlinarith [H.taylorCoeff_nonneg τ k]
      have htail_val : ∑ k ∈ (Finset.range 4).erase 0, H.taylorCoeff τ k < 1 := by
        have hsum4 := Finset.add_sum_erase (Finset.range 4) (H.taylorCoeff τ)
          (Finset.mem_range.mpr (by norm_num : 0 < 4))
        have hfull : ∑ k ∈ Finset.range 4, H.taylorCoeff τ k =
            1 + 1 / 10 + (1 / 10) ^ 2 / 2 + (1 / 10) ^ 3 / 6 := by
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
            Finset.sum_range_one]
          have hτ : (τ : ℝ) = 1 / 20 := by norm_num [τ]
          simp only [LCUHamiltonian.taylorCoeff_eq, hl1, hτ, Nat.factorial]
          norm_num
        rw [LCUHamiltonian.taylorCoeff_zero] at hsum4
        linarith
      have hrev := norm_add_le
        (ψ + ∑ k ∈ (Finset.range 4).erase 0,
          (H.taylorCoeff τ k : ℂ) •
            Matrix.toEuclideanCLM (n := Fin 2 → Bool) (𝕜 := ℂ) (H.rescaledHamiltonian ^ k) ψ)
        (-(∑ k ∈ (Finset.range 4).erase 0,
          (H.taylorCoeff τ k : ℂ) •
            Matrix.toEuclideanCLM (n := Fin 2 → Bool) (𝕜 := ℂ) (H.rescaledHamiltonian ^ k) ψ))
      simp only [add_neg_cancel_right, norm_neg, hψ] at hrev
      rw [hdecomp]
      linarith
    exact div_pos (sq_pos_of_pos hnorm_pos) (sq_pos_of_pos (H.taylorL1Norm_pos τ 3))
  -- Spectral lower bound: every eigenvalue of `H` satisfies `1 ≤ |λ_r|` because `H^2 = 3/2 I + 1/2
  -- X_0 X_1`
  have heig_ge : ∀ r : Fin 2 → Bool, 1 ≤ |hHerm.eigenvalues r| := by
    intro r
    let v : EuclideanSpace ℂ (Fin 2 → Bool) := hHerm.eigenvectorBasis r
    have hv_norm : ‖v‖ = 1 := hHerm.eigenvectorBasis.orthonormal.1 r
    have hHv : Matrix.toEuclideanCLM (n := Fin 2 → Bool) (𝕜 := ℂ) H.hamiltonian v =
        (hHerm.eigenvalues r : ℂ) • v := by
      ext i
      simpa [v, toEuclideanCLM_ofLp] using congr_fun (hHerm.mulVec_eigenvectorBasis r) i
    have hH2v : Matrix.toEuclideanCLM (n := Fin 2 → Bool) (𝕜 := ℂ) (H.hamiltonian ^ 2) v =
        ((hHerm.eigenvalues r : ℂ) ^ 2) • v := by
      rw [sq, map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hHv,
        map_smul, hHv, smul_smul, sq]
    have hnorm_lhs :
        ‖Matrix.toEuclideanCLM (n := Fin 2 → Bool) (𝕜 := ℂ) (H.hamiltonian ^ 2) v‖ =
          |hHerm.eigenvalues r| ^ 2 := by
      rw [hH2v, norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs, hv_norm, mul_one]
    have hnorm_rhs :
        1 ≤ ‖Matrix.toEuclideanCLM (n := Fin 2 → Bool) (𝕜 := ℂ) (H.hamiltonian ^ 2) v‖ := by
      rw [ising2_hamiltonian_sq, map_add, add_apply, map_smul, map_smul,
        FunLike.coe_smul, FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply, map_one,
        one_apply_eq_self]
      have hXX_norm :
          ‖Matrix.toEuclideanCLM (n := Fin 2 → Bool) (𝕜 := ℂ)
              (pauliStringMatrix ![PauliOp.X, PauliOp.X]) v‖ = 1 := by
        rw [(Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM _).mp
          (pauliStringMatrix_mem_unitaryGroup _), hv_norm]
      have h1 : ‖(3 / 2 : ℂ) • v‖ = 3 / 2 := by
        rw [norm_smul, hv_norm, mul_one]; norm_num
      have h2 :
          ‖(1 / 2 : ℂ) • Matrix.toEuclideanCLM (n := Fin 2 → Bool) (𝕜 := ℂ)
              (pauliStringMatrix ![PauliOp.X, PauliOp.X]) v‖ = 1 / 2 := by
        rw [norm_smul, hXX_norm, mul_one]; norm_num
      have hrev := norm_add_le
        ((3 / 2 : ℂ) • v + (1 / 2 : ℂ) • Matrix.toEuclideanCLM (n := Fin 2 → Bool) (𝕜 := ℂ)
          (pauliStringMatrix ![PauliOp.X, PauliOp.X]) v)
        (-((1 / 2 : ℂ) • Matrix.toEuclideanCLM (n := Fin 2 → Bool) (𝕜 := ℂ)
          (pauliStringMatrix ![PauliOp.X, PauliOp.X]) v))
      simp only [add_neg_cancel_right, norm_neg, h1, h2] at hrev
      linarith
    have hsq : 1 ≤ |hHerm.eigenvalues r| ^ 2 := by linarith
    nlinarith [abs_nonneg (hHerm.eigenvalues r)]
  have hspec := successProb_Hk_ge_spectral H hHerm hα (by norm_num : (0 : ℝ) ≤ 1) heig_ge 2 ψ hψ
  have hrt_Hk := midCircuitTotalRuntime_Hk_lt_of_prob_lt_one H 1 (by norm_num) (le_refl 2) ψ hψ
    (by rw [hp2]; norm_num) (by
      rw [stepSuccessProb_eq]
      have h0 : iterPostState H.rescaledHamiltonian ψ 0 = ψ := by
        simpa [hψ] using iterPostState_eq_normalized H.rescaledHamiltonian ψ hψ 0 (by
          simpa [hψ] using norm_ne_zero_iff.mp (by rw [hψ]; norm_num))
      rw [h0, hp1]
      norm_num)
  have hrt_W := wTildeAvgRuntime_lt_firstOrder_sharp H hα τ (by norm_num [τ]) (le_refl 2) 1
    (by norm_num) ψ hψ (by simpa using hpW_pos) (by rw [hp1]; norm_num)
  refine ⟨P, Btilde, Bk, hP, hB, hBk, hHerm, hl1, hψ, hp1, hp2, hpW_pos,
    wTildeOp_successProb H emb P (fun _ ↦ false) hP hα τ 3 2 hK Btilde hB ψ,
    berryCircuitW_successProb_eq_wTilde H emb P (fun _ ↦ false) hP hα τ 3 2 hK Btilde hB Bk hBk ψ,
    shorterWidthQubits_lt_berryQubits (Or.inl (le_refl 3)),
    hrt_Hk, hspec, ?_⟩
  simpa using hrt_W

end NonVacuityWitness

end Papers.arxiv_2511_09461
