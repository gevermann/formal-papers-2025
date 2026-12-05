module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdessatar Souissi, Amenallah Andolsi,
   "Dynamics of Matrix Product States in the Heisenberg Picture: Projectivity, Ergodicity, and
   Mixing", arXiv:2503.06546 (v1), https://arxiv.org/abs/2503.06546. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_06546.ErgodicMPS
public import TauCeti.LinearAlgebra.Matrix.Pauli

import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Depolarizing Matrix Product States and Non-Projectivity

This module formalizes Section 6 of Abdessatar Souissi and Amenallah
Andolsi, *Dynamics of Matrix Product States in the Heisenberg Picture: Projectivity, Ergodicity,
and Mixing*, `arXiv:2503.06546v1`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2503_06546.maxMixedQubit`,
  `Papers.arxiv_2503_06546.depolarizingTensors`,
  `Papers.arxiv_2503_06546.depolarizingChannel`,
  `Papers.arxiv_2503_06546.tiSiteCPMap_depolarizingTensors`,
  `Papers.arxiv_2503_06546.satisfiesMPSGauge_depolarizingTensors`: the maximally mixed qubit
  state $\frac{1}{2}I_2$, the four Kraus tensors $A_0, \dots, A_3$ built from `TauCeti.pauli`,
  the depolarizing channel $\Phi(M) = (1-p)M + \frac{p}{3}(\sigma_x M \sigma_x^\dagger +
  \sigma_y M \sigma_y^\dagger + \sigma_z M \sigma_z^\dagger)$, and its gauge/CPTP properties.
- `Papers.arxiv_2503_06546.depolarizingChannel_apply_eq_matrix`,
  `Papers.arxiv_2503_06546.depolarizingChannel_pow`,
  `Papers.arxiv_2503_06546.isMarkovDobrushinOperatorInf_depolarizingChannel`,
  `Papers.arxiv_2503_06546.markovDobrushinTrace_depolarizingChannel`,
  `Papers.arxiv_2503_06546.isMixingChannel_depolarizingChannel`: explicit matrix entries,
  spectral power formula, exact Markov–Dobrushin operator infimum $\min(2p/3, 1 - 2p/3)I_2$,
  and mixing for $0 < p \le 1$.
- `Papers.arxiv_2503_06546.depolarizingLimitState`,
  `Papers.arxiv_2503_06546.isInfiniteVolumeMPS_depolarizingLimitState`,
  `Papers.arxiv_2503_06546.tendsto_weakStar_depolarizingMPS`,
  `depolarizingLimitState_embed_eq_sum`: Theorem 6.1, proving weak-* convergence and the local
  correlation formula for all
  $p \in [0, 1]$ (with $p = 0$ proved directly and $0 < p \le 1$ via Theorem 5.6).
- `Papers.arxiv_2503_06546.mpsNormConst_depolarizingTensors`,
  `Papers.arxiv_2503_06546.depolarizingTestObs0`,
  `Papers.arxiv_2503_06546.mpsHeisenbergState_depolarizingTestObs0`,
  `Papers.arxiv_2503_06546.depolarizingLimitState_depolarizingTestObs0`,
  `Papers.arxiv_2503_06546.not_isProjectiveStateSeq_depolarizingTensors`,
  `Papers.arxiv_2503_06546.isProjectiveStateSeq_depolarizingTensors_iff`: Subsection 6.1
  formulas for $\mathcal{N}(2)$, $\varphi_1(|0\rangle\langle 0|)$, and
  $\varphi(|0\rangle\langle 0|)$, exact projectivity characterization ($p = 0 \lor p = 3/4$), and
  boundary counterexamples.

## Source correspondence & errata

- **Theorem 6.1 (`\label{eq_depMPS}`, `main.tex` lines 680–725)**:
  `depolarizingLimitState`, `isInfiniteVolumeMPS_depolarizingLimitState`,
  `tendsto_weakStar_depolarizingMPS`, `depolarizingLimitState_embed_eq_sum`.
  *Erratum 1 (`main.tex` line 703)*: the proof states $\kappa_\Phi = \frac{2p}{3} I$ for all
  $p \in [0, 1]$, which fails to be a lower bound when $p \in (3/4, 1]$
  (`exists_not_isMarkovDobrushinLowerBound_twoThirds_smul_one`); the true operator infimum is
  $\min(2p/3, 1 - 2p/3) I$.
  *Erratum 2 (`main.tex` line 708)*: the proof states $\Phi$ is mixing whenever $p \ne 3/4$,
  which fails at $p = 0$ where $\Phi = \mathrm{id}$ is neither ergodic nor mixing
  (`not_isErgodicChannel_depolarizingChannel_zero`), although the limiting state formula
  `\eqref{eq_depMPS}` remains valid at $p = 0$.
- **Subsection 6.1 (`main.tex` lines 730–754)**:
  `mpsNormConst_depolarizingTensors_two`, `mpsHeisenbergState_depolarizingTestObs0`,
  `depolarizingLimitState_depolarizingTestObs0`, `isProjectiveStateSeq_depolarizingTensors_iff`.
  *Erratum 3 (`main.tex` line 753)*: the strict inequality $\varphi(|0\rangle\langle 0|) \ne
  \varphi_1(|0\rangle\langle 0|)$ fails at $p \in \{0, 3/4, 1\}$, and $\{\varphi_n\}$ is
  projective iff $p \in \{0, 3/4\}$ (non-projectivity at $p = 1$ holds at $n = 2$ on
  $|1,1\rangle\langle 1,1|$, `not_projective_depolarizingTensors_one_two`).
-/

public section

noncomputable section

namespace Papers.arxiv_2503_06546

open Filter Matrix CStarAlgebra
open scoped BigOperators ComplexOrder Kronecker Matrix Topology

/-! ### 1. Pauli Kraus Operators and the Qubit Depolarizing Channel -/

section DepolarizingChannel

/-- Maximally mixed qubit density matrix $\rho_* = \frac{1}{2} I_2$. -/
def maxMixedQubit : Matrix (Fin 2) (Fin 2) ℂ := (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)

theorem maxMixedQubit_def :
    maxMixedQubit = (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by rfl

theorem isDensityMatrix_maxMixedQubit : maxMixedQubit.IsDensityMatrix := by
  simpa [maxMixedQubit] using (Matrix.isDensityMatrix_inv_card_smul_one (m := Fin 2) (𝕜 := ℂ))

/-- Pauli basis matrices $\sigma_x, \sigma_y, \sigma_z$ via `TauCeti.pauli`. -/
def qubitPauli (j : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli (Pi.single j (1 : ℝ))

theorem qubitPauli_def (j : Fin 3) :
    qubitPauli j = TauCeti.pauli (Pi.single j (1 : ℝ)) := by rfl

theorem isHermitian_qubitPauli (j : Fin 3) : (qubitPauli j).IsHermitian :=
  TauCeti.isHermitian_pauli _

@[simp]
theorem conjTranspose_qubitPauli (j : Fin 3) : (qubitPauli j)ᴴ = qubitPauli j :=
  (isHermitian_qubitPauli j).eq

@[simp]
theorem trace_qubitPauli (j : Fin 3) : (qubitPauli j).trace = 0 :=
  TauCeti.trace_pauli _

@[simp]
theorem qubitPauli_mul_self (j : Fin 3) :
    qubitPauli j * qubitPauli j = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [qubitPauli_def, TauCeti.pauli_mul_self]
  have hdot : (Pi.single j (1 : ℝ) : Fin 3 → ℝ) ⬝ᵥ Pi.single j (1 : ℝ) = 1 := by
    fin_cases j <;> simp [dotProduct, Fin.sum_univ_three]
  rw [hdot]
  simp

@[simp]
theorem trace_qubitPauli_mul_qubitPauli (i j : Fin 3) :
    (qubitPauli i * qubitPauli j).trace = if i = j then 2 else 0 := by
  rw [qubitPauli_def, qubitPauli_def, TauCeti.trace_pauli_mul_pauli]
  by_cases hij : i = j
  · subst hij
    have hdot : (Pi.single i (1 : ℝ) : Fin 3 → ℝ) ⬝ᵥ Pi.single i (1 : ℝ) = 1 := by
      fin_cases i <;> simp [dotProduct, Fin.sum_univ_three]
    simp [hdot]
  · have hdot : (Pi.single i (1 : ℝ) : Fin 3 → ℝ) ⬝ᵥ Pi.single j (1 : ℝ) = 0 := by
      fin_cases i <;> fin_cases j <;> simp_all [dotProduct, Fin.sum_univ_three]
    simp [hdot, hij]

theorem qubitPauli_zero_apply (r s : Fin 2) :
    qubitPauli 0 r s = if r = s then 0 else 1 := by
  rw [qubitPauli_def, TauCeti.pauli_apply]
  fin_cases r <;> fin_cases s <;> simp

theorem qubitPauli_one_apply (r s : Fin 2) :
    qubitPauli 1 r s = if r = s then 0 else if r = 0 then -Complex.I else Complex.I := by
  rw [qubitPauli_def, TauCeti.pauli_apply]
  fin_cases r <;> fin_cases s <;> simp

theorem qubitPauli_two_apply (r s : Fin 2) :
    qubitPauli 2 r s = if r = s then (if r = 0 then 1 else -1) else 0 := by
  rw [qubitPauli_def, TauCeti.pauli_apply]
  fin_cases r <;> fin_cases s <;> simp

/-- Depolarizing MPS Kraus tensors $A_0, A_1, A_2, A_3$ (`main.tex` line 651). -/
def depolarizingTensors (p : ℝ) (k : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  match k with
  | 0 => ((Real.sqrt (1 - p) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  | 1 => ((Real.sqrt (p / 3) : ℝ) : ℂ) • qubitPauli 0
  | 2 => ((Real.sqrt (p / 3) : ℝ) : ℂ) • qubitPauli 1
  | 3 => ((Real.sqrt (p / 3) : ℝ) : ℂ) • qubitPauli 2

@[simp]
theorem depolarizingTensors_zero (p : ℝ) :
    depolarizingTensors p 0 = ((Real.sqrt (1 - p) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rfl

@[simp]
theorem depolarizingTensors_one (p : ℝ) :
    depolarizingTensors p 1 = ((Real.sqrt (p / 3) : ℝ) : ℂ) • qubitPauli 0 := by rfl

@[simp]
theorem depolarizingTensors_two (p : ℝ) :
    depolarizingTensors p 2 = ((Real.sqrt (p / 3) : ℝ) : ℂ) • qubitPauli 1 := by rfl

@[simp]
theorem depolarizingTensors_three (p : ℝ) :
    depolarizingTensors p 3 = ((Real.sqrt (p / 3) : ℝ) : ℂ) • qubitPauli 2 := by rfl

private theorem depolarizingTensors_succ (p : ℝ) (j : Fin 3) :
    depolarizingTensors p j.succ = ((Real.sqrt (p / 3) : ℝ) : ℂ) • qubitPauli j := by
  fin_cases j <;> rfl

theorem isHermitian_depolarizingTensors (p : ℝ) (k : Fin 4) :
    (depolarizingTensors p k).IsHermitian := by
  fin_cases k
  · simp [IsHermitian, Matrix.conjTranspose_smul]
  · simp [IsHermitian, Matrix.conjTranspose_smul]
  · simp [IsHermitian, Matrix.conjTranspose_smul]
  · simp [IsHermitian, Matrix.conjTranspose_smul]

@[simp]
theorem conjTranspose_depolarizingTensors (p : ℝ) (k : Fin 4) :
    (depolarizingTensors p k)ᴴ = depolarizingTensors p k :=
  (isHermitian_depolarizingTensors p k).eq

@[simp]
theorem trace_depolarizingTensors (p : ℝ) (k : Fin 4) :
    (depolarizingTensors p k).trace =
      if k = 0 then (2 : ℂ) * ((Real.sqrt (1 - p) : ℝ) : ℂ) else 0 := by
  fin_cases k <;> simp [Matrix.trace_one, mul_comm]

private theorem ofReal_sqrt_mul_self {r : ℝ} (hr : 0 ≤ r) :
    ((Real.sqrt r : ℝ) : ℂ) * ((Real.sqrt r : ℝ) : ℂ) = (r : ℂ) := by
  exact_mod_cast Real.mul_self_sqrt hr

theorem trace_depolarizingTensors_mul (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (i j : Fin 4) :
    (depolarizingTensors p i * depolarizingTensors p j).trace =
      if i = j then (if i = 0 then (2 * (1 - p) : ℝ) else (2 / 3 * p : ℝ)) else 0 := by
  have h1p := ofReal_sqrt_mul_self (sub_nonneg.mpr hp1)
  have hp3 := ofReal_sqrt_mul_self (show 0 ≤ p / 3 by positivity)
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero =>
      simp only [depolarizingTensors_zero, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.one_mul, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, ↓reduceIte, h1p]
      simp; ring
    | succ j =>
      simp [depolarizingTensors_zero, depolarizingTensors_succ, Matrix.trace_smul]
      simp [(Fin.succ_ne_zero j).symm]
  | succ i =>
    cases j using Fin.cases with
    | zero =>
      simp [depolarizingTensors_succ, depolarizingTensors_zero, Matrix.trace_smul]
    | succ j =>
      simp only [depolarizingTensors_succ, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.trace_smul, trace_qubitPauli_mul_qubitPauli, smul_eq_mul, hp3]
      by_cases hij : i = j
      · subst hij; simp; ring
      · simp [hij]

/-- Qubit depolarizing map (`main.tex` line 642):
$\Phi_p(M) = (1 - p)M + \frac{p}{3}(\sigma_x M \sigma_x^\dagger + \sigma_y M \sigma_y^\dagger +
\sigma_z M \sigma_z^\dagger)$. -/
def depolarizingChannel (p : ℝ) : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun M :=
    ((1 - p : ℝ) : ℂ) • M +
      ((p / 3 : ℝ) : ℂ) •
        ∑ j : Fin 3, qubitPauli j * M * (qubitPauli j)ᴴ
  map_add' M N := by
    simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib, smul_add]
    abel
  map_smul' c M := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum, smul_comm c, smul_add,
      RingHom.id_apply]

theorem depolarizingChannel_def (p : ℝ) :
    depolarizingChannel p =
      { toFun := fun M ↦
          ((1 - p : ℝ) : ℂ) • M +
            ((p / 3 : ℝ) : ℂ) • ∑ j : Fin 3, qubitPauli j * M * (qubitPauli j)ᴴ
        map_add' := fun M N ↦ by
          simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib, smul_add]; abel
        map_smul' := fun c M ↦ by
          simp only [Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum, smul_comm c, smul_add,
            RingHom.id_apply] } := by rfl

@[simp]
theorem depolarizingChannel_apply (p : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    depolarizingChannel p M =
      ((1 - p : ℝ) : ℂ) • M +
        ((p / 3 : ℝ) : ℂ) • ∑ j : Fin 3, qubitPauli j * M * (qubitPauli j)ᴴ := by rfl

/-- Explicit 2×2 matrix representation of `depolarizingChannel p M` (`main.tex` lines 697–698). -/
theorem depolarizingChannel_apply_eq_matrix (p : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    depolarizingChannel p M = Matrix.of fun r s : Fin 2 ↦
      if r = 0 then
        if s = 0 then (1 - 2 / 3 * (p : ℂ)) * M 0 0 + 2 / 3 * (p : ℂ) * M 1 1
        else (1 - 4 / 3 * (p : ℂ)) * M 0 1
      else
        if s = 0 then (1 - 4 / 3 * (p : ℂ)) * M 1 0
        else (1 - 2 / 3 * (p : ℂ)) * M 1 1 + 2 / 3 * (p : ℂ) * M 0 0 := by
  ext r s
  simp only [depolarizingChannel_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    conjTranspose_qubitPauli, Fin.sum_univ_three, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply, qubitPauli_zero_apply, qubitPauli_one_apply, qubitPauli_two_apply]
  fin_cases r <;> fin_cases s <;> simp <;> ring_nf <;> simp only [Complex.I_sq] <;> ring

/-- Spectral decomposition of `depolarizingChannel p`:
$\Phi_p(M) = (1 - \frac{4}{3}p) M + \frac{4}{3}p \cdot \frac{\mathrm{Tr}(M)}{2} I_2$. -/
theorem depolarizingChannel_eq_add_stationaryChannel (p : ℝ) :
    depolarizingChannel p =
      (1 - 4 / 3 * (p : ℂ)) • LinearMap.id +
        (4 / 3 * (p : ℂ)) • stationaryChannel maxMixedQubit := by
  ext M r s
  rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.id_apply,
    stationaryChannel_apply, depolarizingChannel_apply_eq_matrix]
  fin_cases r <;> fin_cases s <;>
    simp [maxMixedQubit_def, Matrix.trace, Fin.sum_univ_two, Complex.real_smul] <;> ring

theorem depolarizingChannel_one (p : ℝ) :
    depolarizingChannel p (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  ext r s
  rw [depolarizingChannel_apply_eq_matrix]
  fin_cases r <;> fin_cases s <;> simp

theorem depolarizingChannel_zero_eq_id :
    depolarizingChannel 0 = (LinearMap.id : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] _) := by
  rw [depolarizingChannel_eq_add_stationaryChannel]; simp

theorem depolarizingChannel_three_fourths :
    depolarizingChannel (3 / 4 : ℝ) = stationaryChannel maxMixedQubit := by
  rw [depolarizingChannel_eq_add_stationaryChannel]
  have h0 : (1 : ℂ) - 4 / 3 * ((3 / 4 : ℝ) : ℂ) = 0 := by norm_num
  have h1 : 4 / 3 * ((3 / 4 : ℝ) : ℂ) = 1 := by norm_num
  rw [h0, h1, zero_smul, zero_add, one_smul]

theorem tiSiteCPMap_depolarizingTensors {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    tiSiteCPMap (depolarizingTensors p) = depolarizingChannel p := by
  have h1p := ofReal_sqrt_mul_self (sub_nonneg.mpr hp1)
  have hp3 := ofReal_sqrt_mul_self (show 0 ≤ p / 3 by positivity)
  have h0 : ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
      (depolarizingTensors p 0)ᴴ * M * depolarizingTensors p 0 =
        ((1 - p : ℝ) : ℂ) • M := fun M ↦ by
    simp only [depolarizingTensors_zero, conjTranspose_smul, conjTranspose_one,
      Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Matrix.one_mul, Matrix.mul_one, h1p]
  have hs : ∀ (M : Matrix (Fin 2) (Fin 2) ℂ) (j : Fin 3),
      (depolarizingTensors p j.succ)ᴴ * M * depolarizingTensors p j.succ =
        ((p / 3 : ℝ) : ℂ) • (qubitPauli j * M * (qubitPauli j)ᴴ) := fun M j ↦ by
    simp only [depolarizingTensors_succ, conjTranspose_smul, conjTranspose_qubitPauli,
      Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hp3]
  ext M r s
  rw [tiSiteCPMap_apply, Fin.sum_univ_succ, depolarizingChannel_apply, h0 M]
  simp_rw [hs M, ← Finset.smul_sum]

theorem satisfiesMPSGauge_depolarizingTensors {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    SatisfiesMPSGauge (fun _ ↦ depolarizingTensors p) := by
  rw [satisfiesMPSGauge_const_iff, Fin.sum_univ_succ]
  have h1p := ofReal_sqrt_mul_self (sub_nonneg.mpr hp1)
  have hp3 := ofReal_sqrt_mul_self (show 0 ≤ p / 3 by positivity)
  have h0 : depolarizingTensors p 0 * (depolarizingTensors p 0)ᴴ =
      ((1 - p : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    simp only [depolarizingTensors_zero, conjTranspose_smul, conjTranspose_one,
      Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Matrix.one_mul, h1p]
  have hs : ∀ j : Fin 3, depolarizingTensors p j.succ * (depolarizingTensors p j.succ)ᴴ =
      ((p / 3 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := fun j ↦ by
    simp only [depolarizingTensors_succ, conjTranspose_smul, conjTranspose_qubitPauli,
      Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, qubitPauli_mul_self, hp3]
  rw [h0]
  simp_rw [hs]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul, ← add_smul]
  have h1 : ((1 - p : ℝ) : ℂ) + (3 : ℕ) * ((p / 3 : ℝ) : ℂ) = 1 := by push_cast; ring
  rw [h1, one_smul]

theorem isQuantumChannel_depolarizingTensors {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Matrix.IsQuantumChannel (tiSiteCPMap (depolarizingTensors p)) :=
  isQuantumChannel_tiSiteCPMap (satisfiesMPSGauge_depolarizingTensors hp0 hp1)

theorem isQuantumChannel_depolarizingChannel {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Matrix.IsQuantumChannel (depolarizingChannel p) := by
  rw [← tiSiteCPMap_depolarizingTensors hp0 hp1]
  exact isQuantumChannel_depolarizingTensors hp0 hp1

/-- Iterated depolarizing channel formula valid for all `p : ℝ` and `n : ℕ`:
$\Phi_p^n(M) = (1 - \frac{4}{3}p)^n (M - \mathrm{Tr}(M)\rho_*) + \mathrm{Tr}(M)\rho_*$. -/
theorem depolarizingChannel_pow (p : ℝ) (n : ℕ) :
    (depolarizingChannel p) ^ n =
      (1 - 4 / 3 * (p : ℂ)) ^ n • (LinearMap.id - stationaryChannel maxMixedQubit) +
        stationaryChannel maxMixedQubit := by
  have hstat_idem :
      (stationaryChannel maxMixedQubit).comp (stationaryChannel maxMixedQubit) =
        stationaryChannel maxMixedQubit := by
    ext M r s
    simp [stationaryChannel_apply, isDensityMatrix_maxMixedQubit.trace]
  have hstep : depolarizingChannel p =
      (1 - 4 / 3 * (p : ℂ)) • (LinearMap.id - stationaryChannel maxMixedQubit) +
        stationaryChannel maxMixedQubit := by
    rw [depolarizingChannel_eq_add_stationaryChannel, smul_sub, sub_add_eq_add_sub, add_comm]
    ext M r s
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      stationaryChannel_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  induction n with
  | zero =>
    ext M r s
    simp
  | succ n ih =>
    ext M r s
    rw [pow_succ']
    change (depolarizingChannel p ((depolarizingChannel p ^ n) M)) r s = _
    rw [ih, hstep]
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, map_add, map_sub, map_smul]
    have hcomp_m := congrFun (congrFun (LinearMap.congr_fun hstat_idem M) r) s
    simp only [LinearMap.comp_apply] at hcomp_m
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hcomp_m ⊢
    rw [hcomp_m]
    ring

/-! ### 2. Exact Markov–Dobrushin Operator Infimum, Mixing, and Errata Witnesses -/

private theorem vec_orthogonal_unitVecProj {ξ η : EuclideanSpace ℂ (Fin 2)} :
    (∀ i, η.ofLp i = if i = 0 then -star (ξ.ofLp 1) else star (ξ.ofLp 0)) →
      ‖ξ‖ = 1 →
        unitVecProj ξ + unitVecProj η = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
          star η.ofLp ⬝ᵥ (unitVecProj ξ *ᵥ η.ofLp) = 0 := by
  intro hη hξ
  have hnorm : (starRingEnd ℂ) (ξ.ofLp 0) * ξ.ofLp 0 +
      (starRingEnd ℂ) (ξ.ofLp 1) * ξ.ofLp 1 = 1 := by
    have ht := trace_unitVecProj ξ
    rw [hξ] at ht
    simpa [Matrix.trace, Fin.sum_univ_two, unitVecProj_apply, mul_comm] using ht
  refine ⟨?_, ?_⟩
  · ext r s
    fin_cases r <;> fin_cases s <;>
      simp [unitVecProj_apply, hη 0, hη 1]
    · linear_combination hnorm
    · ring
    · ring
    · linear_combination hnorm
  · simp [dotProduct, mulVec, Fin.sum_univ_two, unitVecProj_apply, hη 0, hη 1]
    ring

private theorem posSemidef_sub_of_unit_quad {B : Matrix (Fin 2) (Fin 2) ℂ}
    (hHerm : B.IsHermitian)
    (hunit : ∀ ξ : EuclideanSpace ℂ (Fin 2), ‖ξ‖ = 1 →
      0 ≤ star ξ.ofLp ⬝ᵥ (B *ᵥ ξ.ofLp)) : B.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun v ↦ ?_
  let vLp : EuclideanSpace ℂ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℂ)).symm v
  by_cases hv : ‖vLp‖ = 0
  · have hv0 : v = 0 := by
      have h0 : vLp = 0 := norm_eq_zero.mp hv
      exact congrArg (WithLp.equiv 2 (Fin 2 → ℂ)) h0
    subst hv0
    simp
  · let ξ : EuclideanSpace ℂ (Fin 2) := (‖vLp‖⁻¹ : ℝ) • vLp
    have hξ : ‖ξ‖ = 1 := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ hv]
    have hv_eq : v = ((‖vLp‖ : ℝ) : ℂ) • ξ.ofLp := by
      ext i
      change v i = ((‖vLp‖ : ℝ) : ℂ) * ((‖vLp‖⁻¹ : ℝ) * v i)
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hv, Complex.ofReal_one, one_mul]
    have hquad : star v ⬝ᵥ (B *ᵥ v) = (‖vLp‖ ^ 2 : ℝ) • (star ξ.ofLp ⬝ᵥ (B *ᵥ ξ.ofLp)) := by
      rw [hv_eq]
      simp only [dotProduct, mulVec, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul',
        Complex.star_def, Complex.conj_ofReal, Finset.mul_sum, Complex.real_smul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      push_cast; ring
    rw [hquad]
    exact smul_nonneg (sq_nonneg _) (hunit ξ hξ)

/-- Exact Markov–Dobrushin operator infimum for `depolarizingChannel p` on `0 ≤ p ≤ 3/4`:
$\kappa_{\Phi_p} = \frac{2p}{3} I_2$ (`main.tex` line 703). -/
theorem isMarkovDobrushinOperatorInf_depolarizingChannel_of_le {p : ℝ}
    (hp0 : 0 ≤ p) (hp34 : p ≤ 3 / 4) :
    IsMarkovDobrushinOperatorInf (depolarizingChannel p)
      ((2 / 3 * p : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  let c : ℝ := 2 / 3 * p
  let κ : Matrix (Fin 2) (Fin 2) ℂ := c • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  rw [isMarkovDobrushinOperatorInf_iff]
  refine ⟨(Matrix.PosSemidef.one.smul (by positivity)).isHermitian,
    fun ξ hξ ↦ ?_, fun B hB hlow ↦ ?_⟩
  · have htr : (unitVecProj ξ).trace = 1 := (isDensityMatrix_unitVecProj hξ).trace
    have hdiff : depolarizingChannel p (unitVecProj ξ) - κ =
        (1 - 4 / 3 * p) • unitVecProj ξ := by
      rw [depolarizingChannel_eq_add_stationaryChannel]
      ext r s
      simp only [κ, c, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
        stationaryChannel_apply, htr, one_smul, Matrix.sub_apply, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul, Complex.real_smul, maxMixedQubit_def,
        Matrix.one_apply]
      push_cast; ring
    rw [hdiff]
    exact (posSemidef_unitVecProj ξ).smul (by linarith)
  · refine posSemidef_sub_of_unit_quad
      ((Matrix.PosSemidef.one.smul (by positivity)).isHermitian.sub hB) fun η hη ↦ ?_
    let ξ : EuclideanSpace ℂ (Fin 2) :=
      (WithLp.equiv 2 (Fin 2 → ℂ)).symm ![star (η.ofLp 1), -star (η.ofLp 0)]
    have hξ : ‖ξ‖ = 1 := by
      have hsq : ‖ξ‖ ^ 2 = 1 := by
        have ht : ‖η‖ ^ 2 = 1 := by rw [hη, one_pow]
        simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, ξ,
          WithLp.equiv_symm_apply_ofLp, Matrix.cons_val_zero, Matrix.cons_val_one,
          norm_neg, norm_star] at ht ⊢
        linarith
      nlinarith [norm_nonneg ξ]
    have hη_spec : ∀ i, η.ofLp i = if i = 0 then -star (ξ.ofLp 1) else star (ξ.ofLp 0) :=
      fun i ↦ by fin_cases i <;> simp [ξ]
    obtain ⟨_, horth⟩ := vec_orthogonal_unitVecProj hη_spec hξ
    have htr : (unitVecProj ξ).trace = 1 := (isDensityMatrix_unitVecProj hξ).trace
    have hq := (hlow ξ hξ).dotProduct_mulVec_nonneg η.ofLp
    have hΦ_eq : depolarizingChannel p (unitVecProj ξ) =
        (1 - 4 / 3 * p) • unitVecProj ξ + κ := by
      rw [depolarizingChannel_eq_add_stationaryChannel]
      ext r s
      simp only [κ, c, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
        stationaryChannel_apply, htr, one_smul, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, Complex.real_smul, maxMixedQubit_def, Matrix.one_apply]
      push_cast; ring
    have heq_quad : star η.ofLp ⬝ᵥ ((depolarizingChannel p (unitVecProj ξ) - B) *ᵥ η.ofLp) =
        star η.ofLp ⬝ᵥ ((κ - B) *ᵥ η.ofLp) := by
      rw [hΦ_eq, sub_eq_add_neg, add_assoc, ← sub_eq_add_neg, Matrix.add_mulVec,
        dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, horth, smul_zero, zero_add]
    rwa [← heq_quad]

/-- Exact Markov–Dobrushin operator infimum for `depolarizingChannel p` on `3/4 ≤ p ≤ 1`:
$\kappa_{\Phi_p} = (1 - \frac{2p}{3}) I_2$ (correcting `main.tex` line 703 for $p > 3/4$). -/
theorem isMarkovDobrushinOperatorInf_depolarizingChannel_of_ge {p : ℝ}
    (hp34 : 3 / 4 ≤ p) (hp1 : p ≤ 1) :
    IsMarkovDobrushinOperatorInf (depolarizingChannel p)
      ((1 - 2 / 3 * p : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  let c : ℝ := 1 - 2 / 3 * p
  let κ : Matrix (Fin 2) (Fin 2) ℂ := c • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  rw [isMarkovDobrushinOperatorInf_iff]
  refine ⟨(Matrix.PosSemidef.one.smul (by linarith)).isHermitian,
    fun ξ hξ ↦ ?_, fun B hB hlow ↦ ?_⟩
  · let η : EuclideanSpace ℂ (Fin 2) :=
      (WithLp.equiv 2 (Fin 2 → ℂ)).symm ![-star (ξ.ofLp 1), star (ξ.ofLp 0)]
    have hη : ∀ i, η.ofLp i = if i = 0 then -star (ξ.ofLp 1) else star (ξ.ofLp 0) :=
      fun i ↦ by fin_cases i <;> simp [η]
    obtain ⟨hsum, _⟩ := vec_orthogonal_unitVecProj hη hξ
    have htr : (unitVecProj ξ).trace = 1 := (isDensityMatrix_unitVecProj hξ).trace
    have hdiff : depolarizingChannel p (unitVecProj ξ) - κ =
        (4 / 3 * p - 1) • unitVecProj η := by
      have h1sub : unitVecProj η = 1 - unitVecProj ξ := eq_sub_of_add_eq' hsum
      rw [h1sub, depolarizingChannel_eq_add_stationaryChannel]
      ext r s
      simp only [κ, c, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
        stationaryChannel_apply, htr, one_smul, Matrix.sub_apply, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul, Complex.real_smul, maxMixedQubit_def,
        Matrix.one_apply]
      push_cast; ring
    rw [hdiff]
    exact (posSemidef_unitVecProj η).smul (by linarith)
  · refine posSemidef_sub_of_unit_quad
      ((Matrix.PosSemidef.one.smul (by linarith)).isHermitian.sub hB) fun ξ hξ ↦ ?_
    have htr : (unitVecProj ξ).trace = 1 := (isDensityMatrix_unitVecProj hξ).trace
    have hq := (hlow ξ hξ).dotProduct_mulVec_nonneg ξ.ofLp
    have hdiag_1 : star ξ.ofLp ⬝ᵥ (unitVecProj ξ *ᵥ ξ.ofLp) = 1 := by
      have hnorm : (starRingEnd ℂ) (ξ.ofLp 0) * ξ.ofLp 0 +
          (starRingEnd ℂ) (ξ.ofLp 1) * ξ.ofLp 1 = 1 := by
        have ht := trace_unitVecProj ξ
        rw [hξ] at ht
        simpa [Matrix.trace, Fin.sum_univ_two, unitVecProj_apply, mul_comm] using ht
      have hmul : star ξ.ofLp ⬝ᵥ (unitVecProj ξ *ᵥ ξ.ofLp) =
          ((starRingEnd ℂ) (ξ.ofLp 0) * ξ.ofLp 0 +
            (starRingEnd ℂ) (ξ.ofLp 1) * ξ.ofLp 1) ^ 2 := by
        simp [dotProduct, mulVec, Fin.sum_univ_two, unitVecProj_apply]; ring
      rw [hmul, hnorm, one_pow]
    have h1_quad : star ξ.ofLp ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ξ.ofLp) = 1 := by
      have ht := trace_unitVecProj ξ
      rw [hξ] at ht
      simpa [dotProduct, Matrix.one_mulVec, Matrix.trace, Fin.sum_univ_two, unitVecProj_apply,
        mul_comm] using ht
    have hΦ_eq : depolarizingChannel p (unitVecProj ξ) =
        (1 - 4 / 3 * p) • unitVecProj ξ + (2 / 3 * p : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [depolarizingChannel_eq_add_stationaryChannel]
      ext r s
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
        stationaryChannel_apply, htr, one_smul, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, Complex.real_smul, maxMixedQubit_def, Matrix.one_apply]
      push_cast; ring
    have heq_quad : star ξ.ofLp ⬝ᵥ ((depolarizingChannel p (unitVecProj ξ) - B) *ᵥ ξ.ofLp) =
        star ξ.ofLp ⬝ᵥ ((κ - B) *ᵥ ξ.ofLp) := by
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.sub_mulVec, dotProduct_sub, hΦ_eq,
        Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul,
        Matrix.smul_mulVec, dotProduct_smul, hdiag_1, h1_quad]
      simp only [κ, c, Matrix.smul_mulVec, dotProduct_smul, h1_quad, Complex.real_smul, mul_one]
      push_cast; ring
    rwa [← heq_quad]

/-- Unified Markov–Dobrushin operator infimum for `depolarizingChannel p` on `p ∈ [0, 1]`:
$\kappa_{\Phi_p} = \min(2p/3, 1 - 2p/3) I_2$. -/
theorem isMarkovDobrushinOperatorInf_depolarizingChannel {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsMarkovDobrushinOperatorInf (depolarizingChannel p)
      ((min (2 / 3 * p) (1 - 2 / 3 * p) : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  rcases le_total p (3 / 4) with hp34 | hp34
  · rw [min_eq_left (by linarith)]
    exact isMarkovDobrushinOperatorInf_depolarizingChannel_of_le hp0 hp34
  · rw [min_eq_right (by linarith)]
    exact isMarkovDobrushinOperatorInf_depolarizingChannel_of_ge hp34 hp1

theorem markovDobrushinTrace_depolarizingChannel {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    markovDobrushinTrace (depolarizingChannel p) = 2 * min (2 / 3 * p) (1 - 2 / 3 * p) := by
  have hinf := isMarkovDobrushinOperatorInf_depolarizingChannel hp0 hp1
  rw [← hinf.re_trace_eq_markovDobrushinTrace
    (isQuantumChannel_depolarizingChannel hp0 hp1).isPositiveMap]
  simp [Matrix.trace_smul, Matrix.trace_one, Complex.real_smul, mul_comm]

theorem markovDobrushinTrace_depolarizingChannel_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    0 < markovDobrushinTrace (depolarizingChannel p) := by
  rw [markovDobrushinTrace_depolarizingChannel hp0.le hp1]
  have hm : 0 < min (2 / 3 * p) (1 - 2 / 3 * p) := lt_min (by linarith) (by linarith)
  linarith

theorem isMixingChannel_depolarizingChannel {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    IsMixingChannel (depolarizingChannel p) :=
  isMixingChannel_of_markovDobrushinTrace_pos
    (isQuantumChannel_depolarizingChannel hp0.le hp1)
    (markovDobrushinTrace_depolarizingChannel_pos hp0 hp1)

/-- Counterexample to `main.tex` line 703: for `3 / 4 < p ≤ 1` (e.g. `p = 1`),
$\frac{2p}{3} I_2$ is not even a Markov–Dobrushin lower bound for `depolarizingChannel p`. -/
theorem exists_not_isMarkovDobrushinLowerBound_twoThirds_smul_one :
    ∀ p : ℝ, 3 / 4 < p → p ≤ 1 →
      ¬ IsMarkovDobrushinLowerBound (depolarizingChannel p)
        ((2 / 3 * p : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  intro p hp34 hp1 hlb
  rw [isMarkovDobrushinLowerBound_iff] at hlb
  let ξ₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (1 : ℂ)
  have hξ₀ : ‖ξ₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).1 0
  have h00 := RCLike.nonneg_iff.mp ((hlb.2 ξ₀ hξ₀).diag_nonneg (i := 0))
  have hev : (depolarizingChannel p (unitVecProj ξ₀) -
      ((2 / 3 * p : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))) 0 0 =
      ((1 - 4 / 3 * p : ℝ) : ℂ) := by
    rw [Matrix.sub_apply, depolarizingChannel_apply_eq_matrix]
    simp [ξ₀, unitVecProj_apply, Complex.real_smul]
    ring
  rw [hev] at h00
  simp only [RCLike.re_eq_complex_re, Complex.ofReal_re] at h00
  linarith

/-- Counterexample to `main.tex` line 708: at `p = 0 ≠ 3 / 4`, `depolarizingChannel 0` is the
identity channel, which is neither ergodic nor mixing. -/
theorem not_isErgodicChannel_depolarizingChannel_zero :
    ¬ IsErgodicChannel (depolarizingChannel 0) ∧ ¬ IsMixingChannel (depolarizingChannel 0) := by
  rw [depolarizingChannel_zero_eq_id]
  have h := not_forall_quantumChannel_exists_tendsto_stationaryChannel
  refine ⟨h.2.1, fun hmix ↦ h.2.1 hmix.isErgodicChannel⟩

/-! ### 3. Theorem 6.1: Weak-* Limit State of the Depolarizing MPS -/

/-- Limiting infinite-volume state `\label{eq_depMPS}` for the depolarizing MPS (`p ∈ [0, 1]`). -/
def depolarizingLimitState (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    WeakDual ℂ (spinChainAlgebra (Fin 4)) :=
  tiMPSLimitState (depolarizingTensors p) maxMixedQubit
    (isQuantumChannel_depolarizingTensors hp0 hp1) isDensityMatrix_maxMixedQubit

theorem depolarizingLimitState_mem_stateSpace {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    depolarizingLimitState p hp0 hp1 ∈ TauCeti.stateSpace (spinChainAlgebra (Fin 4)) :=
  tiMPSLimitState_mem_stateSpace (depolarizingTensors p) maxMixedQubit
    (isQuantumChannel_depolarizingTensors hp0 hp1) isDensityMatrix_maxMixedQubit

/-- Explicit local correlation formula `\label{eq_depMPS}` (`main.tex` line 683):
$\varphi(X) = \frac{1}{2} \sum_{I, J} \langle I | X | J \rangle
\mathrm{Tr}((A_I^{[0..N)})^\dagger A_J^{[0..N)})$. -/
theorem depolarizingLimitState_embed_eq_sum {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (N : ℕ) (X : prefixLocalAlgebra (Fin 4) N) :
    depolarizingLimitState p hp0 hp1 (quasiLocalSpinEmbed (prefixRegion N) X) =
      (2⁻¹ : ℂ) * ∑ f : Fin N → Fin 4, ∑ g : Fin N → Fin 4,
        (finToPrefixStarAlgEquiv (Fin 4) N).symm X f g *
          ((mpsWord (fun _ ↦ depolarizingTensors p) 0 N (fun k ↦ extendFin f (k - 0)))ᴴ *
            mpsWord (fun _ ↦ depolarizingTensors p) 0 N (fun k ↦ extendFin g (k - 0))).trace := by
  have hmax : maxMixedQubit = (2⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext r s; simp [maxMixedQubit_def, Complex.real_smul]
  rw [depolarizingLimitState, tiMPSLimitState_embed_eq_trace, hmax, map_smul, Matrix.trace_smul,
    smul_eq_mul, obsTransferOp_apply, Matrix.trace_sum]
  congr 1
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [Matrix.trace_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  simp [Matrix.trace_smul, smul_eq_mul]

/-- Closed-form normalization constant for the depolarizing MPS:
$\mathcal{N}(n) = 3(1 - \frac{4}{3}p)^n + 1$. -/
theorem mpsNormConst_depolarizingTensors {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    mpsNormConst (fun _ ↦ depolarizingTensors p) n = 3 * (1 - 4 / 3 * p) ^ n + 1 := by
  have hC : ((mpsNormConst (fun _ ↦ depolarizingTensors p) n : ℝ) : ℂ) =
      ((3 * (1 - 4 / 3 * p) ^ n + 1 : ℝ) : ℂ) := by
    rw [mpsNormConst_eq_superopTrace, siteMapRegion_const, tiSiteCPMap_depolarizingTensors hp0 hp1,
      depolarizingChannel_pow, superopTrace_add, superopTrace_smul]
    have htr_id : superopTrace (LinearMap.id : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] _) = 4 := by
      rw [superopTrace_def]
      simp
      norm_num
    have htr_stat : superopTrace (stationaryChannel maxMixedQubit) = 1 := by
      rw [superopTrace_def]
      simp [stationaryChannel_apply, maxMixedQubit_def, Fin.sum_univ_two, Complex.real_smul]
      norm_num
    have htr_sub :
        superopTrace (LinearMap.id - stationaryChannel maxMixedQubit) = 3 := by
      rw [sub_eq_add_neg, superopTrace_add, show superopTrace (-stationaryChannel maxMixedQubit) =
        -superopTrace (stationaryChannel maxMixedQubit) from by
          rw [← neg_one_smul ℂ, superopTrace_smul]; simp, htr_id, htr_stat]
      norm_num
    rw [htr_sub, htr_stat]
    push_cast; ring
  exact Complex.ofReal_injective hC

theorem mpsNormConst_depolarizingTensors_succ_succ_pos {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (n : ℕ) : 0 < mpsNormConst (fun _ ↦ depolarizingTensors p) (n + 2) := by
  rw [mpsNormConst_depolarizingTensors hp0 hp1 (n + 2)]
  rcases le_total 0 (1 - 4 / 3 * p) with hnonneg | hneg
  · have hp : 0 ≤ (1 - 4 / 3 * p) ^ (n + 2) := pow_nonneg hnonneg _
    linarith
  · have hle : |1 - 4 / 3 * p| ≤ 1 / 3 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hpow : |1 - 4 / 3 * p| ^ (n + 2) ≤ (1 / 3 : ℝ) ^ 2 :=
      (pow_le_pow_left₀ (abs_nonneg _) hle (n + 2)).trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
    have hneg_pow : -(1 / 9 : ℝ) ≤ (1 - 4 / 3 * p) ^ (n + 2) := by
      have h1 := neg_le_abs ((1 - 4 / 3 * p) ^ (n + 2))
      rw [abs_pow] at h1
      linarith
    linarith

theorem mpsNormConst_depolarizingTensors_succ_pos_of_lt {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (n : ℕ) : 0 < mpsNormConst (fun _ ↦ depolarizingTensors p) (n + 1) := by
  rcases n with _ | n
  · rw [mpsNormConst_depolarizingTensors hp0 hp1.le 1]; linarith
  · exact mpsNormConst_depolarizingTensors_succ_succ_pos hp0 hp1.le n

private theorem mpsWord_depolarizingTensors_zero (m len : ℕ) (idx : ℕ → Fin 4) :
    mpsWord (fun _ ↦ depolarizingTensors 0) m len idx =
      if ∀ t : ℕ, m ≤ t → t < m + len → idx t = 0 then 1 else 0 := by
  induction len generalizing m with
  | zero =>
    have h : ∀ t : ℕ, m ≤ t → t < m + 0 → idx t = 0 := fun t ht₁ ht₂ ↦ by omega
    rw [ite_eq_left_iff.mpr fun hc ↦ absurd h hc, mpsWord_zero]
  | succ len ih =>
    rw [mpsWord_succ, ih (m + 1)]
    have h0 : depolarizingTensors 0 0 = 1 := by simp [depolarizingTensors_zero]
    have hne : ∀ k : Fin 4, k ≠ 0 → depolarizingTensors 0 k = 0 := fun k hk ↦ by
      fin_cases k <;> simp_all [depolarizingTensors]
    by_cases hm : idx m = 0
    · by_cases htail : ∀ t : ℕ, m + 1 ≤ t → t < m + 1 + len → idx t = 0
      · have hall : ∀ t : ℕ, m ≤ t → t < m + (len + 1) → idx t = 0 := fun t ht₁ ht₂ ↦ by
          rcases eq_or_lt_of_le ht₁ with rfl | hlt
          · exact hm
          · exact htail t hlt (by omega)
        rw [ite_eq_left_iff.mpr (fun hc ↦ absurd htail hc),
          ite_eq_left_iff.mpr (fun hc ↦ absurd hall hc), hm, h0, Matrix.one_mul]
      · have hnot : ¬ ∀ t : ℕ, m ≤ t → t < m + (len + 1) → idx t = 0 := fun hall ↦
          htail fun t ht₁ ht₂ ↦ hall t (by omega) (by omega)
        rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc htail),
          ite_eq_right_iff.mpr (fun hc ↦ absurd hc hnot), Matrix.mul_zero]
    · have hnot : ¬ ∀ t : ℕ, m ≤ t → t < m + (len + 1) → idx t = 0 := fun hall ↦
        hm (hall m (le_refl m) (by omega))
      rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hnot), hne _ hm, Matrix.zero_mul]

private theorem mpsHeisenbergState_depolarizingTensors_zero (N : ℕ)
    (X : prefixLocalAlgebra (Fin 4) N) :
    mpsHeisenbergState (fun _ ↦ depolarizingTensors 0) N X = X (fun _ ↦ 0) (fun _ ↦ 0) := by
  have hnorm : mpsNormConst (fun _ ↦ depolarizingTensors 0) (N + 1) = 4 := by
    rw [mpsNormConst_depolarizingTensors le_rfl (by norm_num) (N + 1)]; norm_num
  have hnum : mpsLocalExpectationNum (fun _ ↦ depolarizingTensors 0) N X =
      4 * X (fun _ ↦ 0) (fun _ ↦ 0) := by
    rw [mpsLocalExpectationNum_eq_superopTrace, siteCPMap_const,
      tiSiteCPMap_depolarizingTensors le_rfl (by norm_num), depolarizingChannel_zero_eq_id,
      LinearMap.id_comp, superopTrace_def]
    have hword : ∀ (f : Fin N → Fin 4),
        mpsWord (fun _ ↦ depolarizingTensors 0) 0 N (fun k ↦ extendFin f (k - 0)) =
          if f = fun _ ↦ 0 then 1 else 0 := fun f ↦ by
      rw [mpsWord_depolarizingTensors_zero]
      have hiff : (∀ t : ℕ, 0 ≤ t → t < 0 + N → extendFin f (t - 0) = 0) ↔
          f = fun _ ↦ 0 := by
        refine ⟨fun h ↦ funext fun i ↦ ?_, fun h t _ ht ↦ ?_⟩
        · have hi := h i.1 (Nat.zero_le _) (by omega)
          simpa using hi
        · subst h
          have ht' : t - 0 < N := by omega
          rw [extendFin_lt _ ht']
      exact if_congr hiff rfl rfl
    have heval : ∀ (M : Matrix (Fin 2) (Fin 2) ℂ),
        obsTransferOp (fun _ ↦ depolarizingTensors 0) 0 N
            ((finToPrefixStarAlgEquiv (Fin 4) N).symm X) M =
          X (fun _ ↦ 0) (fun _ ↦ 0) • M := fun M ↦ by
      rw [obsTransferOp_apply]
      have hterm : ∀ f g : Fin N → Fin 4,
          ((finToPrefixStarAlgEquiv (Fin 4) N).symm X) f g •
            ((mpsWord (fun _ ↦ depolarizingTensors 0) 0 N (fun k ↦ extendFin f (k - 0)))ᴴ *
              M * mpsWord (fun _ ↦ depolarizingTensors 0) 0 N (fun k ↦ extendFin g (k - 0))) =
            if f = (fun _ ↦ 0) ∧ g = (fun _ ↦ 0) then X (fun _ ↦ 0) (fun _ ↦ 0) • M else 0 :=
        fun f g ↦ by
          rw [hword f, hword g]
          by_cases hf : f = fun _ ↦ 0 <;> by_cases hg : g = fun _ ↦ 0
          · subst hf; subst hg
            have hX0 : (finToPrefixStarAlgEquiv (Fin 4) N).symm X (fun _ ↦ 0) (fun _ ↦ 0) =
                X (fun _ ↦ 0) (fun _ ↦ 0) := by
              rw [finToPrefixStarAlgEquiv_symm_apply]
              congr 1 <;> exact funext fun _ ↦ prefixConfigEquiv_symm_apply _ _
            simp only [and_self, ↓reduceIte, Matrix.conjTranspose_one, Matrix.one_mul,
              Matrix.mul_one, hX0]
          · simp [hf, hg]
          · simp [hf, hg]
          · simp [hf, hg]
      simp_rw [hterm]
      rw [Fintype.sum_eq_single (fun _ : Fin N ↦ (0 : Fin 4)) fun f hf ↦
          Finset.sum_eq_zero fun g _ ↦ by simp [hf],
        Fintype.sum_eq_single (fun _ : Fin N ↦ (0 : Fin 4)) fun g hg ↦ by simp [hg]]
      simp
    simp_rw [heval]
    simp; ring
  rw [mpsHeisenbergState_apply, mpsHeisenbergFunctional_apply, hnum, hnorm]
  norm_num

private theorem depolarizingLimitState_zero_embed (N : ℕ) (X : prefixLocalAlgebra (Fin 4) N) :
    depolarizingLimitState 0 le_rfl (by norm_num) (quasiLocalSpinEmbed (prefixRegion N) X) =
      X (fun _ ↦ 0) (fun _ ↦ 0) := by
  rw [depolarizingLimitState_embed_eq_sum]
  have hword : ∀ f : Fin N → Fin 4,
      mpsWord (fun _ ↦ depolarizingTensors 0) 0 N (fun k ↦ extendFin f (k - 0)) =
        if f = fun _ ↦ 0 then 1 else 0 := fun f ↦ by
    rw [mpsWord_depolarizingTensors_zero]
    have hiff : (∀ t : ℕ, 0 ≤ t → t < 0 + N → extendFin f (t - 0) = 0) ↔
        f = fun _ ↦ 0 := by
      refine ⟨fun h ↦ funext fun i ↦ ?_, fun h t _ ht ↦ ?_⟩
      · have hi := h i.1 (Nat.zero_le _) (by omega)
        simpa using hi
      · subst h
        have ht' : t - 0 < N := by omega
        rw [extendFin_lt _ ht']
    exact if_congr hiff rfl rfl
  simp_rw [hword]
  rw [Fintype.sum_eq_single (fun _ : Fin N ↦ (0 : Fin 4)) fun f hf ↦
      Finset.sum_eq_zero fun g _ ↦ by simp [hf],
    Fintype.sum_eq_single (fun _ : Fin N ↦ (0 : Fin 4)) fun g hg ↦ by simp [hg]]
  have hX0 : (finToPrefixStarAlgEquiv (Fin 4) N).symm X (fun _ ↦ 0) (fun _ ↦ 0) =
      X (fun _ ↦ 0) (fun _ ↦ 0) := by
    rw [finToPrefixStarAlgEquiv_symm_apply]
    congr 1 <;> exact funext fun _ ↦ prefixConfigEquiv_symm_apply _ _
  simp only [↓reduceIte, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.trace_one, hX0,
    Fintype.card_fin]
  ring

/-- Theorem 6.1 (`\label{eq_depMPS}`, pointwise convergence): for every `p ∈ [0, 1]`,
`depolarizingLimitState p hp0 hp1` is the unique infinite-volume MPS limit state of
`depolarizingTensors p`. -/
theorem isInfiniteVolumeMPS_depolarizingLimitState {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsInfiniteVolumeMPS (fun _ ↦ depolarizingTensors p) (depolarizingLimitState p hp0 hp1) := by
  rcases eq_or_lt_of_le hp0 with rfl | hpos
  · rw [isInfiniteVolumeMPS_def]
    refine ⟨depolarizingLimitState_mem_stateSpace le_rfl hp1, fun N X ↦ ?_⟩
    have hconst : (fun n : ℕ ↦ mpsHeisenbergState (fun _ ↦ depolarizingTensors 0) (N + n)
        (cstarSpinInclusion (prefixRegion_mono (Nat.le_add_right N n)) X)) =
        fun _ ↦ X (fun _ ↦ 0) (fun _ ↦ 0) := funext fun n ↦ by
      rw [mpsHeisenbergState_depolarizingTensors_zero, cstarSpinInclusion_apply,
        CStarMatrix.ofMatrix_apply, TauCeti.QuantumSpin.inclusion_apply]
      simp; rfl
    rw [hconst, depolarizingLimitState_zero_embed]
    exact tendsto_const_nhds
  · have hmix : IsMixingMPS (depolarizingTensors p) := by
      rw [isMixingMPS_iff, tiSiteCPMap_depolarizingTensors hp0 hp1]
      exact isMixingChannel_depolarizingChannel hpos hp1
    have hfix : tiSiteCPMap (depolarizingTensors p) maxMixedQubit = maxMixedQubit := by
      rw [tiSiteCPMap_depolarizingTensors hp0 hp1, depolarizingChannel_eq_add_stationaryChannel]
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
        stationaryChannel_apply, isDensityMatrix_maxMixedQubit.trace, one_smul]
      rw [← add_smul]
      norm_num
    exact isInfiniteVolumeMPS_tiMPSLimitState_of_isMixingMPS hmix isDensityMatrix_maxMixedQubit hfix

/-- Theorem 6.1 (weak-* convergence on `TauCeti.stateSpace (spinChainAlgebra (Fin 4))` for all
`p ∈ [0, 1]`): local extensions from `n + 1 ≥ 1` sites converge weak-* to
`depolarizingLimitState p hp0 hp1`. -/
theorem tendsto_weakStar_depolarizingMPS {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Tendsto (fun n : ℕ ↦
        localSpinStateExtend (prefixRegion (n + 1))
          (mpsHeisenbergState (fun _ ↦ depolarizingTensors p) (n + 1))
          (mpsHeisenbergState_mem_stateSpace
            (mpsNormConst_depolarizingTensors_succ_succ_pos hp0 hp1 n)))
      atTop (𝓝 (depolarizingLimitState p hp0 hp1)) := by
  have hconv := tendsto_weakStar_localSpinStateExtend_of_isInfiniteVolumeMPS
    (isInfiniteVolumeMPS_depolarizingLimitState hp0 hp1) (n₀ := 1)
    fun k ↦ by
      simpa [Nat.add_comm 1 k, Nat.add_assoc] using
        mpsNormConst_depolarizingTensors_succ_succ_pos hp0 hp1 k
  have hcongr : ∀ k : ℕ,
      localSpinStateExtend (prefixRegion (1 + k))
        (mpsHeisenbergState (fun _ ↦ depolarizingTensors p) (1 + k))
        (mpsHeisenbergState_mem_stateSpace (by
          simpa [Nat.add_comm 1 k, Nat.add_assoc] using
            mpsNormConst_depolarizingTensors_succ_succ_pos hp0 hp1 k)) =
      localSpinStateExtend (prefixRegion (k + 1))
        (mpsHeisenbergState (fun _ ↦ depolarizingTensors p) (k + 1))
        (mpsHeisenbergState_mem_stateSpace
          (mpsNormConst_depolarizingTensors_succ_succ_pos hp0 hp1 k)) := by
    intro k
    have hgen : ∀ {a b : ℕ} (hab : a = b)
        (ha : 0 < mpsNormConst (fun _ ↦ depolarizingTensors p) (a + 1))
        (hb : 0 < mpsNormConst (fun _ ↦ depolarizingTensors p) (b + 1)),
        localSpinStateExtend (prefixRegion a)
          (mpsHeisenbergState (fun _ ↦ depolarizingTensors p) a)
          (mpsHeisenbergState_mem_stateSpace ha) =
        localSpinStateExtend (prefixRegion b)
          (mpsHeisenbergState (fun _ ↦ depolarizingTensors p) b)
          (mpsHeisenbergState_mem_stateSpace hb) := by
      rintro a b rfl _ _; rfl
    exact hgen (Nat.add_comm 1 k)
      (by simpa [Nat.add_comm 1 k, Nat.add_assoc] using
        mpsNormConst_depolarizingTensors_succ_succ_pos hp0 hp1 k)
      (mpsNormConst_depolarizingTensors_succ_succ_pos hp0 hp1 k)
  exact hconv.congr hcongr

theorem eq_depolarizingLimitState_of_isInfiniteVolumeMPS {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {φ_inf : WeakDual ℂ (spinChainAlgebra (Fin 4))}
    (hφ : IsInfiniteVolumeMPS (fun _ ↦ depolarizingTensors p) φ_inf) :
    φ_inf = depolarizingLimitState p hp0 hp1 := by
  have hlim := isInfiniteVolumeMPS_depolarizingLimitState hp0 hp1
  rw [isInfiniteVolumeMPS_def] at hφ hlim
  exact eq_tiMPSLimitState_of_forall_embed (isQuantumChannel_depolarizingTensors hp0 hp1)
    isDensityMatrix_maxMixedQubit fun N X ↦ by
      rw [← tiMPSLimitState_embed (depolarizingTensors p) maxMixedQubit
        (isQuantumChannel_depolarizingTensors hp0 hp1) isDensityMatrix_maxMixedQubit N X]
      exact tendsto_nhds_unique (hφ.2 N X) (hlim.2 N X)

/-! ### 4. Subsection 6.1: Non-Projectivity and Exact Projectivity Characterization -/

/-- Single-site projector $|0\rangle\langle 0| \in \mathcal{B}_1$ (`main.tex` line 734). -/
def depolarizingTestObs0 : prefixLocalAlgebra (Fin 4) 1 :=
  CStarMatrix.ofMatrix <| Matrix.single (fun _ ↦ (0 : Fin 4)) (fun _ ↦ (0 : Fin 4)) 1

theorem depolarizingTestObs0_apply (σ τ : prefixRegion 1 → Fin 4) :
    depolarizingTestObs0 σ τ =
      if σ = (fun _ ↦ 0) ∧ τ = (fun _ ↦ 0) then 1 else 0 := by
  change Matrix.single (fun _ ↦ (0 : Fin 4)) (fun _ ↦ (0 : Fin 4)) (1 : ℂ) σ τ = _
  rw [Matrix.single_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exfalso; exact h2 ⟨h1.1.symm, h1.2.symm⟩
  · exfalso; exact h1 ⟨h2.1.symm, h2.2.symm⟩
  · rfl

/-- Two-site projector $|1,1\rangle\langle 1,1| \in \mathcal{B}_{[1,2]}$ witnessing
non-projectivity at $p = 1$. -/
def depolarizingTestObs11 : prefixLocalAlgebra (Fin 4) 2 :=
  CStarMatrix.ofMatrix <| Matrix.single (fun _ ↦ (1 : Fin 4)) (fun _ ↦ (1 : Fin 4)) 1

/-- Exact normalization formula at `n = 2` (`main.tex` line 736):
$\mathcal{N}(2) = 4\bigl((1 - p)^2 + \frac{p^2}{3}\bigr)$. -/
theorem mpsNormConst_depolarizingTensors_two {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    mpsNormConst (fun _ ↦ depolarizingTensors p) 2 = 4 * ((1 - p) ^ 2 + p ^ 2 / 3) := by
  rw [mpsNormConst_depolarizingTensors hp0 hp1 2]; ring

/-- Raw expectation value on `|0⟩⟨0|` (`main.tex` line 742):
$\langle \Psi_2 | (|0\rangle\langle 0| \otimes I_2) | \Psi_2 \rangle = 4(1 - p)^2$. -/
theorem mpsLocalExpectationNum_depolarizingTestObs0 {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    mpsLocalExpectationNum (fun _ ↦ depolarizingTensors p) 1 depolarizingTestObs0 =
      ((4 * (1 - p) ^ 2 : ℝ) : ℂ) := by
  have hword1 : ∀ f : Fin 1 → Fin 4,
      mpsWord (fun _ ↦ depolarizingTensors p) 0 1 (fun k ↦ extendFin f (k - 0)) =
        depolarizingTensors p (f 0) := fun f ↦ by
    rw [mpsWord_succ, mpsWord_zero, Matrix.mul_one, Nat.sub_zero,
      extendFin_lt f (Nat.zero_lt_one)]
    rfl
  have hXfin : ∀ f g : Fin 1 → Fin 4,
      (finToPrefixStarAlgEquiv (Fin 4) 1).symm depolarizingTestObs0 f g =
        if f = (fun _ ↦ 0) ∧ g = (fun _ ↦ 0) then 1 else 0 := fun f g ↦ by
    rw [finToPrefixStarAlgEquiv_symm_apply, depolarizingTestObs0_apply]
    have hiff : ((prefixConfigEquiv (Fin 4) 1).symm f = (fun _ ↦ 0) ∧
        (prefixConfigEquiv (Fin 4) 1).symm g = (fun _ ↦ 0)) ↔
        (f = (fun _ ↦ 0) ∧ g = (fun _ ↦ 0)) := by
      constructor
      · rintro ⟨hf, hg⟩
        exact ⟨funext fun i ↦ by simpa [Fin.eq_zero i] using congrFun hf ⟨0, by simp⟩,
          funext fun i ↦ by simpa [Fin.eq_zero i] using congrFun hg ⟨0, by simp⟩⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨funext fun _ ↦ prefixConfigEquiv_symm_apply _ _,
          funext fun _ ↦ prefixConfigEquiv_symm_apply _ _⟩
    exact if_congr hiff rfl rfl
  have hobs : ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
      obsTransferOp (fun _ ↦ depolarizingTensors p) 0 1
          ((finToPrefixStarAlgEquiv (Fin 4) 1).symm depolarizingTestObs0) M =
        ((1 - p : ℝ) : ℂ) • M := fun M ↦ by
    rw [obsTransferOp_apply]
    have hterm : ∀ f g : Fin 1 → Fin 4,
        ((finToPrefixStarAlgEquiv (Fin 4) 1).symm depolarizingTestObs0) f g •
          ((mpsWord (fun _ ↦ depolarizingTensors p) 0 1 (fun k ↦ extendFin f (k - 0)))ᴴ * M *
            mpsWord (fun _ ↦ depolarizingTensors p) 0 1 (fun k ↦ extendFin g (k - 0))) =
          if f = (fun _ ↦ 0) ∧ g = (fun _ ↦ 0) then ((1 - p : ℝ) : ℂ) • M else 0 := by
      intro f g; rw [hXfin f g, hword1 f, hword1 g]
      by_cases hf : f = fun _ ↦ 0 <;> by_cases hg : g = fun _ ↦ 0
      · subst hf; subst hg
        have h1p : ((Real.sqrt (1 - p) : ℝ) : ℂ) * ((Real.sqrt (1 - p) : ℝ) : ℂ) =
            ((1 - p : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (sub_nonneg.mpr hp1)]
        simp only [and_self, ↓reduceIte, one_mul, depolarizingTensors_zero, conjTranspose_smul,
          conjTranspose_one, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
          Matrix.mul_smul, smul_smul, Matrix.mul_one, h1p]
      · simp [hf, hg]
      · simp [hf, hg]
      · simp [hf, hg]
    simp_rw [hterm]
    rw [Fintype.sum_eq_single (fun _ : Fin 1 ↦ (0 : Fin 4)) fun f hf ↦
        Finset.sum_eq_zero fun g _ ↦ by simp [hf],
      Fintype.sum_eq_single (fun _ : Fin 1 ↦ (0 : Fin 4)) fun g hg ↦ by simp [hg]]
    simp
  rw [mpsLocalExpectationNum_eq_superopTrace, siteCPMap_const,
    tiSiteCPMap_depolarizingTensors hp0 hp1, superopTrace_def]
  simp only [LinearMap.comp_apply, hobs, map_smul, depolarizingChannel_apply_eq_matrix,
    Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Fin.sum_univ_two]
  simp; ring

/-- Local state evaluation $\varphi_1(|0\rangle\langle 0|)$ (`main.tex` line 746):
$\varphi_1(|0\rangle\langle 0|) = \frac{(1-p)^2}{(1-p)^2 + p^2/3}$. -/
theorem mpsHeisenbergState_depolarizingTestObs0 {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    mpsHeisenbergState (fun _ ↦ depolarizingTensors p) 1 depolarizingTestObs0 =
      (((1 - p) ^ 2 / ((1 - p) ^ 2 + p ^ 2 / 3) : ℝ) : ℂ) := by
  rw [mpsHeisenbergState_apply, mpsHeisenbergFunctional_apply,
    mpsLocalExpectationNum_depolarizingTestObs0 hp0 hp1,
    mpsNormConst_depolarizingTensors_two hp0 hp1]
  have hden : ((1 - p) ^ 2 + p ^ 2 / 3 : ℝ) ≠ 0 := by
    have hpos : (0 : ℝ) < (1 - p) ^ 2 + p ^ 2 / 3 := by
      nlinarith [sq_nonneg (p - 3 / 4)]
    exact hpos.ne'
  rw [← Complex.ofReal_div]
  congr 1
  field_simp

/-- Limiting state evaluation $\varphi(|0\rangle\langle 0|) = 1 - p$ (`main.tex` line 750). -/
theorem depolarizingLimitState_depolarizingTestObs0 {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    depolarizingLimitState p hp0 hp1 (quasiLocalSpinEmbed (prefixRegion 1) depolarizingTestObs0) =
      ((1 - p : ℝ) : ℂ) := by
  rw [depolarizingLimitState_embed_eq_sum]
  have hXfin : ∀ f g : Fin 1 → Fin 4,
      (finToPrefixStarAlgEquiv (Fin 4) 1).symm depolarizingTestObs0 f g =
        if f = (fun _ ↦ 0) ∧ g = (fun _ ↦ 0) then 1 else 0 := fun f g ↦ by
    rw [finToPrefixStarAlgEquiv_symm_apply, depolarizingTestObs0_apply]
    have hiff : ((prefixConfigEquiv (Fin 4) 1).symm f = (fun _ ↦ 0) ∧
        (prefixConfigEquiv (Fin 4) 1).symm g = (fun _ ↦ 0)) ↔
        (f = (fun _ ↦ 0) ∧ g = (fun _ ↦ 0)) := by
      constructor
      · rintro ⟨hf, hg⟩
        exact ⟨funext fun i ↦ by simpa [Fin.eq_zero i] using congrFun hf ⟨0, by simp⟩,
          funext fun i ↦ by simpa [Fin.eq_zero i] using congrFun hg ⟨0, by simp⟩⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨funext fun _ ↦ prefixConfigEquiv_symm_apply _ _,
          funext fun _ ↦ prefixConfigEquiv_symm_apply _ _⟩
    exact if_congr hiff rfl rfl
  simp_rw [hXfin]
  rw [Fintype.sum_eq_single (fun _ : Fin 1 ↦ (0 : Fin 4)) fun f hf ↦
      Finset.sum_eq_zero fun g _ ↦ by simp [hf],
    Fintype.sum_eq_single (fun _ : Fin 1 ↦ (0 : Fin 4)) fun g hg ↦ by simp [hg]]
  simp only [and_self, ↓reduceIte, one_mul, mpsWord_succ, mpsWord_zero, Matrix.mul_one,
    Nat.sub_zero, extendFin_lt _ Nat.zero_lt_one, conjTranspose_depolarizingTensors]
  rw [trace_depolarizingTensors_mul p hp0 hp1 0 0]
  simp

/-- Exact gap $\varphi(|0\rangle\langle 0|) - \varphi_1(|0\rangle\langle 0|) =
\frac{p(1 - p)(\frac{4}{3}p - 1)}{(1 - p)^2 + p^2/3}$. -/
theorem depolarizingLimitState_sub_mpsHeisenbergState_depolarizingTestObs0 {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    depolarizingLimitState p hp0 hp1
        (quasiLocalSpinEmbed (prefixRegion 1) depolarizingTestObs0) -
      mpsHeisenbergState (fun _ ↦ depolarizingTensors p) 1 depolarizingTestObs0 =
      ((p * (1 - p) * (4 / 3 * p - 1) / ((1 - p) ^ 2 + p ^ 2 / 3) : ℝ) : ℂ) := by
  rw [depolarizingLimitState_depolarizingTestObs0 hp0 hp1,
    mpsHeisenbergState_depolarizingTestObs0 hp0 hp1, ← Complex.ofReal_sub]
  congr 1
  have hden : (1 - p) ^ 2 + p ^ 2 / 3 ≠ 0 := by
    have hpos : (0 : ℝ) < (1 - p) ^ 2 + p ^ 2 / 3 := by nlinarith [sq_nonneg (p - 3 / 4)]
    exact hpos.ne'
  rw [eq_div_iff hden, sub_mul, div_mul_cancel₀ _ hden]
  ring

theorem depolarizingLimitState_ne_mpsHeisenbergState_depolarizingTestObs0 {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hp34 : p ≠ 3 / 4) :
    depolarizingLimitState p hp0.le hp1.le
        (quasiLocalSpinEmbed (prefixRegion 1) depolarizingTestObs0) ≠
      mpsHeisenbergState (fun _ ↦ depolarizingTensors p) 1 depolarizingTestObs0 := by
  intro heq
  have hsub := sub_eq_zero.mpr heq
  rw [depolarizingLimitState_sub_mpsHeisenbergState_depolarizingTestObs0 hp0.le hp1.le] at hsub
  have hR : p * (1 - p) * (4 / 3 * p - 1) / ((1 - p) ^ 2 + p ^ 2 / 3) = 0 :=
    Complex.ofReal_eq_zero.mp hsub
  have hpos : (0 : ℝ) < (1 - p) ^ 2 + p ^ 2 / 3 := by nlinarith [sq_nonneg (p - 3 / 4)]
  have hmul : p * (1 - p) * (4 / 3 * p - 1) = 0 := (div_eq_zero_iff.mp hR).resolve_right hpos.ne'
  rcases mul_eq_zero.mp hmul with h1 | h3
  · rcases mul_eq_zero.mp h1 with h | h <;> linarith
  · apply hp34; linarith

/-- Counterexample witnessing non-projectivity at $p = 1$ using `depolarizingTestObs11` on
two sites: $\varphi_2(|1,1\rangle\langle 1,1|) = 0 \neq \frac{1}{7} =
\varphi_3(|1,1\rangle\langle 1,1| \otimes I_3)$ and
$\varphi(|1,1\rangle\langle 1,1|) = \frac{1}{9}$. -/
theorem not_projective_depolarizingTensors_one_two :
    mpsHeisenbergState (fun _ ↦ depolarizingTensors 1) 2 depolarizingTestObs11 = 0 ∧
      mpsHeisenbergState (fun _ ↦ depolarizingTensors 1) (2 + 1)
        (cstarSpinInclusion (prefixRegion_mono (Nat.le_succ 2)) depolarizingTestObs11) =
        (1 / 7 : ℂ) ∧
      depolarizingLimitState 1 (by norm_num) le_rfl
        (quasiLocalSpinEmbed (prefixRegion 2) depolarizingTestObs11) = (1 / 9 : ℂ) := by
  let A := depolarizingTensors 1
  have hXfin : ∀ f g : Fin 2 → Fin 4,
      (finToPrefixStarAlgEquiv (Fin 4) 2).symm depolarizingTestObs11 f g =
        if f = (fun _ ↦ 1) ∧ g = (fun _ ↦ 1) then 1 else 0 := fun f g ↦ by
    rw [finToPrefixStarAlgEquiv_symm_apply]
    change Matrix.single (fun _ ↦ (1 : Fin 4)) (fun _ ↦ (1 : Fin 4)) (1 : ℂ)
      ((prefixConfigEquiv (Fin 4) 2).symm f) ((prefixConfigEquiv (Fin 4) 2).symm g) = _
    rw [Matrix.single_apply]
    have hiff : ((fun _ ↦ (1 : Fin 4)) = (prefixConfigEquiv (Fin 4) 2).symm f ∧
        (fun _ ↦ (1 : Fin 4)) = (prefixConfigEquiv (Fin 4) 2).symm g) ↔
        (f = (fun _ ↦ 1) ∧ g = (fun _ ↦ 1)) := by
      constructor
      · rintro ⟨hf, hg⟩
        exact ⟨funext fun i ↦ by simpa using (congrFun hf ⟨i.1, mem_prefixRegion.mpr i.2⟩).symm,
          funext fun i ↦ by simpa using (congrFun hg ⟨i.1, mem_prefixRegion.mpr i.2⟩).symm⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨funext fun _ ↦ (prefixConfigEquiv_symm_apply (fun _ : Fin 2 ↦ (1 : Fin 4)) _).symm,
          funext fun _ ↦ (prefixConfigEquiv_symm_apply (fun _ : Fin 2 ↦ (1 : Fin 4)) _).symm⟩
    exact if_congr hiff rfl rfl
  have hword1 : mpsWord (fun _ ↦ A) 0 2 (fun k ↦ extendFin (fun _ : Fin 2 ↦ (1 : Fin 4)) (k - 0)) =
      ((3⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [mpsWord_succ, mpsWord_succ, mpsWord_zero, Matrix.mul_one]
    simp only [Nat.sub_zero, extendFin_lt _ (by omega : 0 < 2),
      extendFin_lt _ (by omega : 1 < 2), A, depolarizingTensors_one, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, qubitPauli_mul_self]
    have h3 : ((Real.sqrt (1 / 3 : ℝ) : ℝ) : ℂ) * ((Real.sqrt (1 / 3 : ℝ) : ℝ) : ℂ) =
        ((3⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    rw [h3]
  have hobs : ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
      obsTransferOp (fun _ ↦ A) 0 2
          ((finToPrefixStarAlgEquiv (Fin 4) 2).symm depolarizingTestObs11) M =
        (1 / 9 : ℂ) • M := fun M ↦ by
    rw [obsTransferOp_apply]
    have hterm : ∀ f g : Fin 2 → Fin 4,
        ((finToPrefixStarAlgEquiv (Fin 4) 2).symm depolarizingTestObs11) f g •
          ((mpsWord (fun _ ↦ A) 0 2 (fun k ↦ extendFin f (k - 0)))ᴴ * M *
            mpsWord (fun _ ↦ A) 0 2 (fun k ↦ extendFin g (k - 0))) =
          if f = (fun _ ↦ 1) ∧ g = (fun _ ↦ 1) then (1 / 9 : ℂ) • M else 0 := fun f g ↦ by
      rw [hXfin f g]
      by_cases hf : f = fun _ ↦ 1 <;> by_cases hg : g = fun _ ↦ 1
      · subst hf; subst hg
        simp only [and_self, ↓reduceIte, hword1, Matrix.conjTranspose_smul,
          Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          Matrix.one_mul, Matrix.mul_one]
        congr 1; norm_num
      · simp [hf, hg]
      · simp [hf, hg]
      · simp [hf, hg]
    simp_rw [hterm]
    rw [Fintype.sum_eq_single (fun _ : Fin 2 ↦ (1 : Fin 4)) fun f hf ↦
        Finset.sum_eq_zero fun g _ ↦ by simp [hf],
      Fintype.sum_eq_single (fun _ : Fin 2 ↦ (1 : Fin 4)) fun g hg ↦ by simp [hg]]
    simp
  have hnorm4 : mpsNormConst (fun _ ↦ A) 4 = 28 / 27 := by
    rw [mpsNormConst_depolarizingTensors (by norm_num) le_rfl 4]; norm_num
  have hnum2 : mpsLocalExpectationNum (fun _ ↦ A) 2 depolarizingTestObs11 = 0 := by
    rw [mpsLocalExpectationNum_eq_superopTrace, siteCPMap_const,
      tiSiteCPMap_depolarizingTensors (by norm_num) le_rfl, superopTrace_def]
    simp only [LinearMap.comp_apply, hobs, map_smul, depolarizingChannel_apply_eq_matrix,
      Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Fin.sum_univ_two]
    simp; norm_num
  have hnum3 : mpsLocalExpectationNum (fun _ ↦ A) (2 + 1)
      (cstarSpinInclusion (prefixRegion_mono (Nat.le_succ 2)) depolarizingTestObs11) = 4 / 27 := by
    rw [mpsLocalExpectationNum_cstarSpinInclusion_eq_superopTrace]
    have hreg : siteMapRegion (fun _ ↦ A) 2 (1 + 1) = (depolarizingChannel 1) ^ 2 := by
      rw [siteMapRegion_const, tiSiteCPMap_depolarizingTensors (by norm_num) le_rfl]
    rw [hreg, superopTrace_def]
    simp only [LinearMap.comp_apply, hobs, map_smul, depolarizingChannel_pow,
      LinearMap.add_apply, LinearMap.smul_apply, stationaryChannel_apply,
      maxMixedQubit_def, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
      smul_eq_mul, Fin.sum_univ_two, Complex.real_smul, Matrix.trace]
    simp; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [mpsHeisenbergState_apply, mpsHeisenbergFunctional_apply, hnum2, zero_div]
  · rw [mpsHeisenbergState_apply, mpsHeisenbergFunctional_apply, hnum3, hnorm4]; norm_num
  · rw [depolarizingLimitState, tiMPSLimitState_embed_eq_trace, hobs, Matrix.trace_smul,
      isDensityMatrix_maxMixedQubit.trace, smul_eq_mul, mul_one]

/-- Projectivity holds for `p = 3 / 4` since `depolarizingChannel (3 / 4)` is the stationary
channel `stationaryChannel maxMixedQubit`. -/
theorem isProjectiveStateSeq_depolarizingTensors_three_fourths :
    IsProjectiveStateSeq (mpsHeisenbergState (fun _ ↦ depolarizingTensors (3 / 4 : ℝ))) := by
  have hseq : mpsHeisenbergState (fun _ ↦ depolarizingTensors (3 / 4 : ℝ)) =
      tiMPSLimitLocalFunctional (depolarizingTensors (3 / 4 : ℝ)) maxMixedQubit := by
    funext N
    refine DFunLike.ext _ _ fun X ↦ ?_
    have hnorm : mpsNormConst (fun _ ↦ depolarizingTensors (3 / 4 : ℝ)) (N + 1) = 1 := by
      rw [mpsNormConst_depolarizingTensors (by norm_num) (by norm_num) (N + 1)]; norm_num
    rw [mpsHeisenbergState_apply, mpsHeisenbergFunctional_apply, hnorm, Complex.ofReal_one,
      div_one, mpsLocalExpectationNum_eq_superopTrace, siteCPMap_const,
      tiSiteCPMap_depolarizingTensors (by norm_num) (by norm_num),
      depolarizingChannel_three_fourths, tiMPSLimitLocalFunctional_apply]
  rw [hseq]
  exact isProjectiveStateSeq_tiMPSLimitLocalFunctional
    (isQuantumChannel_depolarizingTensors (by norm_num) (by norm_num))
    isDensityMatrix_maxMixedQubit

/-- Projectivity holds for `p = 0` since `mpsHeisenbergState ... n X = X (fun _ ↦ 0) (fun _ ↦ 0)`.
-/
theorem isProjectiveStateSeq_depolarizingTensors_zero :
    IsProjectiveStateSeq (mpsHeisenbergState (fun _ ↦ depolarizingTensors 0)) := by
  rw [isProjectiveStateSeq_iff]
  refine ⟨fun n ↦ mpsHeisenbergState_mem_stateSpace
      (mpsNormConst_depolarizingTensors_succ_pos_of_lt le_rfl (by norm_num) n), fun n X ↦ ?_⟩
  rw [mpsHeisenbergState_depolarizingTensors_zero, mpsHeisenbergState_depolarizingTensors_zero,
    cstarSpinInclusion_apply, CStarMatrix.ofMatrix_apply, TauCeti.QuantumSpin.inclusion_apply]
  simp; rfl

/-- Non-projectivity of the depolarizing MPS (`main.tex` Subsection 6.1, line 753) for all
`p ∈ (0, 1] \ {3 / 4}`. -/
theorem not_isProjectiveStateSeq_depolarizingTensors {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hp34 : p ≠ 3 / 4) :
    ¬ IsProjectiveStateSeq (mpsHeisenbergState (fun _ ↦ depolarizingTensors p)) := by
  intro hproj
  rcases lt_or_eq_of_le hp1 with hp_lt | rfl
  · have hlim := isInfiniteVolumeMPS_depolarizingLimitState hp0.le hp1
    have hshift : ∀ {a b : ℕ} (hab : a = b) (ha : 1 ≤ a) (hb : 1 ≤ b),
        mpsHeisenbergState (fun _ ↦ depolarizingTensors p) a
          (cstarSpinInclusion (prefixRegion_mono ha) depolarizingTestObs0) =
        mpsHeisenbergState (fun _ ↦ depolarizingTensors p) b
          (cstarSpinInclusion (prefixRegion_mono hb) depolarizingTestObs0) := by
      rintro a b rfl _ _; rfl
    have hcompat : ∀ k : ℕ, mpsHeisenbergState (fun _ ↦ depolarizingTensors p) (1 + k)
        (cstarSpinInclusion (prefixRegion_mono (Nat.le_add_right 1 k)) depolarizingTestObs0) =
        mpsHeisenbergState (fun _ ↦ depolarizingTensors p) 1 depolarizingTestObs0 := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [hshift (Nat.add_assoc 1 k 1).symm (Nat.le_add_right 1 (k + 1)) (by omega),
          ← cstarSpinInclusion_cstarSpinInclusion
            (prefixRegion_mono (Nat.le_add_right 1 k))
            (prefixRegion_mono (Nat.le_succ (1 + k))),
          (isProjectiveStateSeq_iff.mp hproj).2, ih]
    have ht := ((isInfiniteVolumeMPS_def _ _).mp hlim).2 1 depolarizingTestObs0
    simp_rw [hcompat] at ht
    have heq := tendsto_nhds_unique ht tendsto_const_nhds
    exact depolarizingLimitState_ne_mpsHeisenbergState_depolarizingTestObs0 hp0 hp_lt hp34 heq
  · have h23 := (isProjectiveStateSeq_iff.mp hproj).2 2 depolarizingTestObs11
    obtain ⟨h2, h3, _⟩ := not_projective_depolarizingTensors_one_two
    rw [h2, h3] at h23; norm_num at h23

/-- Exact characterization of projectivity for the depolarizing MPS on `p ∈ [0, 1]`:
`IsProjectiveStateSeq (mpsHeisenbergState (fun _ ↦ depolarizingTensors p)) ↔ p = 0 ∨ p = 3 / 4`. -/
theorem isProjectiveStateSeq_depolarizingTensors_iff {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProjectiveStateSeq (mpsHeisenbergState (fun _ ↦ depolarizingTensors p)) ↔
      p = 0 ∨ p = 3 / 4 := by
  refine ⟨fun hproj ↦ ?_, fun h ↦ ?_⟩
  · by_contra hne
    push Not at hne
    have hpos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hne.1)
    exact not_isProjectiveStateSeq_depolarizingTensors hpos hp1 hne.2 hproj
  · rcases h with rfl | rfl
    · exact isProjectiveStateSeq_depolarizingTensors_zero
    · exact isProjectiveStateSeq_depolarizingTensors_three_fourths

/-- Shifted (`1 ≤ n`) projectivity compatibility for the depolarizing MPS holds if and only if
`p = 0 ∨ p = 3 / 4` (showing non-projectivity at `p = 1` does not arise from `n = 0`). -/
theorem shifted_projective_depolarizingTensors_iff {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∀ (n : ℕ), 1 ≤ n → ∀ (X : prefixLocalAlgebra (Fin 4) n),
      mpsHeisenbergState (fun _ ↦ depolarizingTensors p) (n + 1)
          (cstarSpinInclusion (prefixRegion_mono (Nat.le_succ n)) X) =
        mpsHeisenbergState (fun _ ↦ depolarizingTensors p) n X) ↔
      p = 0 ∨ p = 3 / 4 := by
  refine ⟨fun hcompat ↦ ?_, fun h n _ X ↦ ?_⟩
  · by_contra hne
    push Not at hne
    have hpos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hne.1)
    rcases lt_or_eq_of_le hp1 with hp_lt | rfl
    · have hlim := isInfiniteVolumeMPS_depolarizingLimitState hp0 hp1
      have hshift : ∀ {a b : ℕ} (hab : a = b) (ha : 1 ≤ a) (hb : 1 ≤ b),
          mpsHeisenbergState (fun _ ↦ depolarizingTensors p) a
            (cstarSpinInclusion (prefixRegion_mono ha) depolarizingTestObs0) =
          mpsHeisenbergState (fun _ ↦ depolarizingTensors p) b
            (cstarSpinInclusion (prefixRegion_mono hb) depolarizingTestObs0) := by
        rintro a b rfl _ _; rfl
      have hst : ∀ k : ℕ, mpsHeisenbergState (fun _ ↦ depolarizingTensors p) (1 + k)
          (cstarSpinInclusion (prefixRegion_mono (Nat.le_add_right 1 k)) depolarizingTestObs0) =
          mpsHeisenbergState (fun _ ↦ depolarizingTensors p) 1 depolarizingTestObs0 := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [hshift (Nat.add_assoc 1 k 1).symm (Nat.le_add_right 1 (k + 1)) (by omega),
            ← cstarSpinInclusion_cstarSpinInclusion
              (prefixRegion_mono (Nat.le_add_right 1 k))
              (prefixRegion_mono (Nat.le_succ (1 + k))),
            hcompat (1 + k) (by omega), ih]
      have ht := ((isInfiniteVolumeMPS_def _ _).mp hlim).2 1 depolarizingTestObs0
      simp_rw [hst] at ht
      exact depolarizingLimitState_ne_mpsHeisenbergState_depolarizingTestObs0 hpos hp_lt hne.2
        (tendsto_nhds_unique ht tendsto_const_nhds)
    · have h23 := hcompat 2 (by omega) depolarizingTestObs11
      obtain ⟨h2, h3, _⟩ := not_projective_depolarizingTensors_one_two
      rw [h2, h3] at h23; norm_num at h23
  · rcases h with rfl | rfl
    · exact (isProjectiveStateSeq_iff.mp isProjectiveStateSeq_depolarizingTensors_zero).2 n X
    · exact (isProjectiveStateSeq_iff.mp
        isProjectiveStateSeq_depolarizingTensors_three_fourths).2 n X

end DepolarizingChannel

end Papers.arxiv_2503_06546
