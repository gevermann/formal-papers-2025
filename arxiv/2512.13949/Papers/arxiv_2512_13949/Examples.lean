module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachariah Malik, Quinn Langfitt, Zain
   Saleem, "Coherence Response in Noisy Quantum Measurements", arXiv:2512.13949 (v2),
   https://arxiv.org/abs/2512.13949. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2512_13949.Framework

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Representative Noise Channels and Pauli / Row-Monomial Examples

This module formalizes Section 4 and the Pauli-channel remarks (Sections 1 and 7) of Zachariah
Malik, Quinn Langfitt, and Zain Saleem, *Coherence Response in Noisy Quantum Measurements*
(`arXiv:2512.13949v2`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2512_13949.pauliX`, `Papers.arxiv_2512_13949.pauliY`,
  `Papers.arxiv_2512_13949.pauliZ`, `Papers.arxiv_2512_13949.pureDephasingChannel`:
  single-qubit Pauli matrices and the computational-basis pure dephasing channel (`C = 0`, `A = 1`).
- `Papers.arxiv_2512_13949.ampDampKraus`, `Papers.arxiv_2512_13949.ampDampChannel`,
  `Papers.arxiv_2512_13949.ampDampChannel_ne_pauliChannel`:
  single-qubit amplitude damping channel (`C = 0`, upper-triangular `A`, non-unital and non-Pauli
  for `0 < γ`).
- `Papers.arxiv_2512_13949.rotY`, `Papers.arxiv_2512_13949.not_exists_popVec_model_rotY`:
  coherent over-rotation $R_y(\theta) = \exp(-i \theta Y / 2)$, its effective POVM
  $F_k = U^\dagger \lvert k \rangle \langle k \rvert U$, assignment and coherence-response matrices
  $A$ and $C$, outcome probabilities $z_0, z_1$, sharp vanishing criterion $\sin \theta = 0$
  (including $\theta = \pi$), and impossibility of any population-only model when
  $\sin \theta \neq 0$.
- `Papers.arxiv_2512_13949.IsRowMonomial`, `Papers.arxiv_2512_13949.pauliOp`,
  `Papers.arxiv_2512_13949.nQubitPauli`, `Papers.arxiv_2512_13949.pauliChannel`,
  `Papers.arxiv_2512_13949.pauliChannel_one`:
  general row-monomial vanishing theorem for Kraus channels and unitary mixtures, and unitality,
  diagonal $F_k$, and $C = 0$ for $n$-qubit Pauli channels.

## Source correspondence

Compiled source: `AndC_matrix.tex` (`arXiv:2512.13949v2`):

- Section 4.1: `pauliX`, `pauliY`, `pauliZ`, `pureDephasingKraus`,
  `pureDephasingChannel`, `effectivePOVM_pureDephasing`, `coherenceMatrix_pureDephasing`,
  `assignmentMatrix_pureDephasing`, `observedProb_pureDephasing`.
- Section 4.2: `ampDampKraus`, `ampDampChannel`, `ampDampKraus_tp`,
  `isQuantumChannel_ampDampChannel`, `effectivePOVM_ampDamp_zero`, `effectivePOVM_ampDamp_one`,
  `coherenceMatrix_ampDamp`, `assignmentMatrix_ampDamp`, `observedProb_ampDamp_zero`,
  `observedProb_ampDamp_one`, `ampDampChannel_one_ne_one`, `assignmentMatrix_ampDamp_ne_one`,
  `ampDampChannel_ne_pauliChannel`.
- Section 4.3: `rotY`, `rotY_eq`, `rotY_mem_unitaryGroup`,
  `isQuantumChannel_rotY`, `effectivePOVM_rotY_zero`, `effectivePOVM_rotY_one`,
  `assignmentMatrix_rotY`, `coherenceMatrix_rotY`, `observedProb_rotY_zero`,
  `observedProb_rotY_one`, `coherenceMatrix_rotY_ne_zero_iff`, `coherenceMatrix_rotY_pi`,
  `rotY_pi_ne_one`, `not_exists_popVec_model_rotY`.
- Section 1 & Section 7: `IsRowMonomial`,
  `isDiag_effectivePOVM_krausChannel_of_isRowMonomial`,
  `coherenceMatrix_krausChannel_of_isRowMonomial`,
  `isDiag_effectivePOVM_unitaryMixture_of_isRowMonomial`,
  `coherenceMatrix_unitaryMixture_of_isRowMonomial`,
  `isDiag_effectivePOVM_unitaryChannel_of_isRowMonomial`,
  `coherenceMatrix_unitaryChannel_of_isRowMonomial`,
  `observedProb_krausChannel_of_isRowMonomial`,
  `pauliOp`, `nQubitPauli`, `nQubitPauli_mem_unitaryGroup`, `isRowMonomial_nQubitPauli`,
  `pauliChannel`, `isQuantumChannel_pauliChannel`, `isDiag_effectivePOVM_pauliChannel`,
  `coherenceMatrix_pauliChannel`, `observedProb_pauliChannel`, `pauliChannel_one`,
  `ampDampChannel_ne_pauliChannel`.

## Formalization notes

- In Section 4.3 of `AndC_matrix.tex`, the
  printed $R_y(\theta)$ formulas correspond to $U \lvert k \rangle \langle k \rvert U^\dagger$
  rather than $U^\dagger \lvert k \rangle \langle k \rvert U$, which reverses the signs of the
  off-diagonal POVM entries, the matrix $C$, and the $\sin\theta\, c^{(R)}_{01}$ terms in
  $z_0, z_1$, while the concluding remark states $C \neq 0$ whenever $\theta \neq 0$ (missing
  $\theta = \pi$, where $\sin \pi = 0$ and $C = 0$). This module proves the
  $U^\dagger \lvert k \rangle \langle k \rvert U$ effective POVM, matrix $C$, outcome
  probabilities, exact non-vanishing locus $\sin \theta \neq 0$, and impossibility of any
  population-only model when $\sin \theta \neq 0$; see `Papers/arxiv_2512_13949/Errata.lean` and
  `## Formalization Notes` in `Papers/arxiv_2512_13949/README.md` for compiling counterexamples
  to the literal printed expressions.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_13949

open scoped ComplexOrder Matrix MatrixOrder

private lemma mem_unitaryGroup_of_isHermitian_of_mul_self {n : ℕ}
    {U : Matrix (Fin n) (Fin n) ℂ} (hH : U.IsHermitian) (hsq : U * U = 1) :
    U ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  simpa only [Matrix.star_eq_conjTranspose, hH.eq] using hsq

private lemma fin_two_cases (k : Fin 2) : k = 0 ∨ k = 1 := by
  fin_cases k <;> simp

private lemma coherenceMatrix_fin_two_zero
    (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) (k : Fin 2) :
    coherenceMatrix Φ k 0 = 2 * betaRe Φ k 0 1 := by
  conv_lhs => rw [← cohIdxEquiv_two_zero, coherenceMatrix_apply_cohIdxEquiv]
  simp

private lemma coherenceMatrix_fin_two_one
    (Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) (k : Fin 2) :
    coherenceMatrix Φ k 1 = 2 * betaIm Φ k 0 1 := by
  conv_lhs => rw [← cohIdxEquiv_two_one, coherenceMatrix_apply_cohIdxEquiv]
  simp

private lemma coherenceMatrix_zero_of_isDiag {N : ℕ}
    {Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ}
    (hdiag : ∀ k : Fin N, Matrix.IsDiag (effectivePOVM Φ k)) :
    coherenceMatrix Φ = 0 := by
  ext k j
  obtain ⟨⟨p, t⟩, rfl⟩ := (cohIdxEquiv N).surjective j
  have h0 := hdiag k (ne_of_lt p.2)
  simp only [coherenceMatrix_apply_cohIdxEquiv, Matrix.zero_apply, betaRe_apply, betaIm_apply, h0,
    Complex.zero_re, Complex.zero_im, mul_zero, ite_self]

private lemma ketBra_zero_add_one :
    ketBra 2 0 0 + ketBra 2 1 1 = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma ofReal_sqrt_mul_self {r : ℝ} (hr : 0 ≤ r) :
    ((Real.sqrt r : ℝ) : ℂ) * ((Real.sqrt r : ℝ) : ℂ) = (r : ℂ) := by
  exact_mod_cast Real.mul_self_sqrt hr

private lemma sum_upperPair_two (f : UpperPair 2 → ℝ) :
    ∑ p : UpperPair 2, f p = f ⟨(0, 1), Nat.zero_lt_one⟩ := by
  rw [Finset.sum_eq_single ⟨(0, 1), Nat.zero_lt_one⟩]
  · intro q _ hq
    exfalso
    apply hq
    obtain ⟨⟨a, b⟩, hab⟩ := q
    fin_cases a <;> fin_cases b
    · exfalso; revert hab; decide
    · rfl
    · exfalso; revert hab; decide
    · exfalso; revert hab; decide
  · simp

private lemma isDiag_ketBra_self (k : Fin 2) : Matrix.IsDiag (ketBra 2 k k) := by
  intro ℓ r hne
  rw [ketBra_apply, ite_eq_right_iff]
  exact fun ⟨h1, h2⟩ ↦ (hne (h1.symm.trans h2)).elim

section PureDephasing

/-- Single-qubit Pauli-$X$ matrix $\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

/-- Definitional expansion of `pauliX`. -/
theorem pauliX_def :
    pauliX = Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : ℂ) else 1 := by
  unfold pauliX
  rfl

/-- Entrywise evaluation of `pauliX`. -/
@[simp, grind =]
theorem pauliX_apply (i j : Fin 2) :
    pauliX i j = if i = j then (0 : ℂ) else 1 := by
  unfold pauliX
  rfl

/-- Single-qubit Pauli-$Y$ matrix $\begin{pmatrix} 0 & -i \\ i & 0 \end{pmatrix}$. -/
def pauliY : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then -Complex.I else if i = 1 ∧ j = 0 then Complex.I else 0

/-- Definitional expansion of `pauliY`. -/
theorem pauliY_def :
    pauliY = Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 1 then -Complex.I else if i = 1 ∧ j = 0 then Complex.I else 0 := by
  unfold pauliY
  rfl

/-- Entrywise evaluation of `pauliY`. -/
@[simp, grind =]
theorem pauliY_apply (i j : Fin 2) :
    pauliY i j =
      if i = 0 ∧ j = 1 then -Complex.I else if i = 1 ∧ j = 0 then Complex.I else 0 := by
  unfold pauliY
  rfl

/-- Single-qubit Pauli-$Z$ matrix $\begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = j then (if i = 0 then 1 else -1) else 0

/-- Definitional expansion of `pauliZ`. -/
theorem pauliZ_def :
    pauliZ = Matrix.of fun i j : Fin 2 ↦
      if i = j then (if i = 0 then (1 : ℂ) else -1) else 0 := by
  unfold pauliZ
  rfl

/-- Entrywise evaluation of `pauliZ`. -/
@[simp, grind =]
theorem pauliZ_apply (i j : Fin 2) :
    pauliZ i j = if i = j then (if i = 0 then (1 : ℂ) else -1) else 0 := by
  unfold pauliZ
  rfl

/-- `pauliX` is Hermitian. -/
theorem isHermitian_pauliX : pauliX.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `pauliY` is Hermitian. -/
theorem isHermitian_pauliY : pauliY.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `pauliZ` is Hermitian. -/
theorem isHermitian_pauliZ : pauliZ.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `pauliX` is an involution: $X^2 = I$. -/
theorem pauliX_mul_self : pauliX * pauliX = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- `pauliY` is an involution: $Y^2 = I$. -/
theorem pauliY_mul_self : pauliY * pauliY = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- `pauliZ` is an involution: $Z^2 = I$. -/
theorem pauliZ_mul_self : pauliZ * pauliZ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- `pauliX` belongs to the unitary group $U(2)$. -/
theorem pauliX_mem_unitaryGroup : pauliX ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  mem_unitaryGroup_of_isHermitian_of_mul_self isHermitian_pauliX pauliX_mul_self

/-- `pauliY` belongs to the unitary group $U(2)$. -/
theorem pauliY_mem_unitaryGroup : pauliY ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  mem_unitaryGroup_of_isHermitian_of_mul_self isHermitian_pauliY pauliY_mul_self

/-- `pauliZ` belongs to the unitary group $U(2)$. -/
theorem pauliZ_mem_unitaryGroup : pauliZ ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  mem_unitaryGroup_of_isHermitian_of_mul_self isHermitian_pauliZ pauliZ_mul_self

/-- Pure dephasing channel in the computational basis with coherence damping factor `lam`:
$\mathcal{E}(\rho)_{ii} = \rho_{ii}$ and $\mathcal{E}(\rho)_{ij} = \lambda \rho_{ij}$ for
$i \neq j$. -/
def pureDephasingChannel (lam : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun ρ := Matrix.of fun i j ↦ if i = j then ρ i j else (lam : ℂ) * ρ i j
  map_add' ρ σ := by
    ext i j
    simp only [Matrix.add_apply, Matrix.of_apply]
    split_ifs <;> simp [mul_add]
  map_smul' c ρ := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

/-- Definitional expansion of `pureDephasingChannel`. -/
theorem pureDephasingChannel_def (lam : ℝ) :
    pureDephasingChannel lam =
      { toFun := fun ρ ↦ Matrix.of fun i j ↦ if i = j then ρ i j else (lam : ℂ) * ρ i j
        map_add' := fun ρ σ ↦ by
          ext i j; simp only [Matrix.add_apply, Matrix.of_apply]; split_ifs <;> simp [mul_add]
        map_smul' := fun c ρ ↦ by
          ext i j
          simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, RingHom.id_apply]
          split_ifs <;> ring } := by
  unfold pureDephasingChannel
  rfl

/-- Entrywise evaluation of `pureDephasingChannel`. -/
@[simp, grind =]
theorem pureDephasingChannel_apply (lam : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    pureDephasingChannel lam ρ i j = if i = j then ρ i j else (lam : ℂ) * ρ i j := by
  unfold pureDephasingChannel
  rfl

/-- Kraus operators for `pureDephasingChannel lam` when $|\lambda| \le 1$:
$K_{\mathrm{false}} = \sqrt{(1+\lambda)/2}\, I$, $K_{\mathrm{true}} = \sqrt{(1-\lambda)/2}\, Z$.
-/
def pureDephasingKraus (lam : ℝ) : Bool → Matrix (Fin 2) (Fin 2) ℂ
  | false => ((Real.sqrt ((1 + lam) / 2) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  | true => ((Real.sqrt ((1 - lam) / 2) : ℝ) : ℂ) • pauliZ

/-- Evaluation of `pureDephasingKraus` at `false`. -/
@[simp]
theorem pureDephasingKraus_false (lam : ℝ) :
    pureDephasingKraus lam false =
      ((Real.sqrt ((1 + lam) / 2) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  unfold pureDephasingKraus
  rfl

/-- Evaluation of `pureDephasingKraus` at `true`. -/
@[simp]
theorem pureDephasingKraus_true (lam : ℝ) :
    pureDephasingKraus lam true = ((Real.sqrt ((1 - lam) / 2) : ℝ) : ℂ) • pauliZ := by
  unfold pureDephasingKraus
  rfl

/-- For $|\lambda| \le 1$, `pureDephasingChannel lam` coincides with the Kraus channel generated
by `pureDephasingKraus lam`. -/
theorem pureDephasingChannel_eq_kraus {lam : ℝ} (hlam : |lam| ≤ 1) :
    pureDephasingChannel lam = Matrix.krausChannel (pureDephasingKraus lam) := by
  obtain ⟨hl1, hl2⟩ := abs_le.mp hlam
  have hsqp := ofReal_sqrt_mul_self (by linarith : 0 ≤ (1 + lam) / 2)
  have hsqm := ofReal_sqrt_mul_self (by linarith : 0 ≤ (1 - lam) / 2)
  ext1 ρ
  ext i j
  simp only [pureDephasingChannel_apply, Matrix.krausChannel_apply, Fintype.sum_bool,
    pureDephasingKraus_false, pureDephasingKraus_true, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, isHermitian_pauliZ.eq, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, Complex.star_def, Complex.conj_ofReal, smul_smul, hsqp, hsqm,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;> ring

/-- For $|\lambda| \le 1$, `pureDephasingChannel lam` is a quantum channel. -/
theorem isQuantumChannel_pureDephasingChannel {lam : ℝ} (hlam : |lam| ≤ 1) :
    Matrix.IsQuantumChannel (pureDephasingChannel lam) := by
  rw [pureDephasingChannel_eq_kraus hlam]
  refine Matrix.isQuantumChannel_krausChannel ?_
  obtain ⟨hl1, hl2⟩ := abs_le.mp hlam
  have hsqp := ofReal_sqrt_mul_self (by linarith : 0 ≤ (1 + lam) / 2)
  have hsqm := ofReal_sqrt_mul_self (by linarith : 0 ≤ (1 - lam) / 2)
  simp only [Fintype.sum_bool, pureDephasingKraus_false, pureDephasingKraus_true,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_one, isHermitian_pauliZ.eq, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, pauliZ_mul_self, Complex.star_def, Complex.conj_ofReal,
    smul_smul, hsqp, hsqm, ← add_smul]
  push_cast
  have hsum : ((1 - (lam : ℂ)) / 2 + (1 + (lam : ℂ)) / 2) = 1 := by ring
  rw [hsum, one_smul]

/-- Effective POVM of pure dephasing in the computational basis:
$F_k = \lvert k \rangle \langle k \rvert$. -/
theorem effectivePOVM_pureDephasing (lam : ℝ) (k : Fin 2) :
    effectivePOVM (pureDephasingChannel lam) k = ketBra 2 k k := by
  ext ℓ r
  simp only [effectivePOVM_apply, pureDephasingChannel_apply, ↓reduceIte, ketBra_apply]
  rcases fin_two_cases k with rfl | rfl <;>
    rcases fin_two_cases ℓ with rfl | rfl <;>
    rcases fin_two_cases r with rfl | rfl <;>
    simp

/-- Every effective POVM element of `pureDephasingChannel` is diagonal. -/
theorem isDiag_effectivePOVM_pureDephasing (lam : ℝ) (k : Fin 2) :
    Matrix.IsDiag (effectivePOVM (pureDephasingChannel lam) k) := by
  rw [effectivePOVM_pureDephasing]
  exact isDiag_ketBra_self k

/-- The coherence-response matrix of `pureDephasingChannel` vanishes identically: $C = 0$. -/
theorem coherenceMatrix_pureDephasing (lam : ℝ) :
    coherenceMatrix (pureDephasingChannel lam) = 0 :=
  coherenceMatrix_zero_of_isDiag (isDiag_effectivePOVM_pureDephasing lam)

/-- The assignment matrix of `pureDephasingChannel` is the identity matrix: $A = \mathbb{1}$. -/
theorem assignmentMatrix_pureDephasing (lam : ℝ) :
    assignmentMatrix (pureDephasingChannel lam) = 1 := by
  ext k ℓ
  rw [assignmentMatrix_apply, alphaCoeff_apply, effectivePOVM_pureDephasing, ketBra_apply]
  fin_cases k <;> fin_cases ℓ <;> simp

/-- Observed probabilities under pure dephasing equal the ideal computational-basis
populations: $z = x$. -/
theorem observedProb_pureDephasing (lam : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    observedProb (pureDephasingChannel lam) ρ = popVec ρ := by
  ext k
  simp [observedProb_apply, popVec_apply]

end PureDephasing

section AmplitudeDamping

/-- Kraus operators for single-qubit amplitude damping with damping parameter $\gamma \in [0, 1]$:
$E_0 = \lvert 0 \rangle \langle 0 \rvert + \sqrt{1 - \gamma}\,\lvert 1 \rangle \langle 1 \rvert$
and $E_1 = \sqrt{\gamma}\,\lvert 0 \rangle \langle 1 \rvert$. -/
def ampDampKraus (γ : ℝ) : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => ketBra 2 0 0 + ((Real.sqrt (1 - γ) : ℝ) : ℂ) • ketBra 2 1 1
  | 1 => ((Real.sqrt γ : ℝ) : ℂ) • ketBra 2 0 1

/-- Evaluation of `ampDampKraus` at index `0`. -/
@[simp]
theorem ampDampKraus_zero (γ : ℝ) :
    ampDampKraus γ 0 = ketBra 2 0 0 + ((Real.sqrt (1 - γ) : ℝ) : ℂ) • ketBra 2 1 1 := by
  unfold ampDampKraus
  rfl

/-- Evaluation of `ampDampKraus` at index `1`. -/
@[simp]
theorem ampDampKraus_one (γ : ℝ) :
    ampDampKraus γ 1 = ((Real.sqrt γ : ℝ) : ℂ) • ketBra 2 0 1 := by
  unfold ampDampKraus
  rfl

/-- Single-qubit amplitude damping channel $\mathcal{E}(\rho) = \sum_{a=0}^1 E_a \rho E_a^\dagger$.
-/
def ampDampChannel (γ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.krausChannel (ampDampKraus γ)

/-- Definitional expansion of `ampDampChannel`. -/
theorem ampDampChannel_def (γ : ℝ) :
    ampDampChannel γ = Matrix.krausChannel (ampDampKraus γ) := by
  unfold ampDampChannel
  rfl

/-- Evaluation of `ampDampChannel`. -/
@[simp, grind =]
theorem ampDampChannel_apply (γ : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    ampDampChannel γ ρ = Matrix.krausChannel (ampDampKraus γ) ρ := by
  unfold ampDampChannel
  rfl

/-- Trace-preservation identity for `ampDampKraus`: $\sum_a E_a^\dagger E_a = \mathbb{1}$ when
$0 \le \gamma \le 1$. -/
theorem ampDampKraus_tp {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    ∑ a : Fin 2, (ampDampKraus γ a)ᴴ * ampDampKraus γ a = 1 := by
  rw [Fin.sum_univ_two, ampDampKraus_zero, ampDampKraus_one]
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, ketBra_conjTranspose,
    Complex.star_def, Complex.conj_ofReal, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul, ketBra_mul_ketBra, ↓reduceIte, zero_ne_one, one_ne_zero, smul_zero, add_zero,
    zero_add, smul_smul]
  rw [ofReal_sqrt_mul_self h0, ofReal_sqrt_mul_self (sub_nonneg.mpr h1), add_assoc, ← add_smul,
    Complex.ofReal_sub, Complex.ofReal_one, sub_add_cancel, one_smul]
  exact ketBra_zero_add_one

/-- For $\gamma \in [0, 1]$, `ampDampChannel γ` is a quantum channel. -/
theorem isQuantumChannel_ampDampChannel {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    Matrix.IsQuantumChannel (ampDampChannel γ) := by
  rw [ampDampChannel_def]
  exact Matrix.isQuantumChannel_krausChannel (ampDampKraus_tp h0 h1)

/-- Effective POVM element $F_0$ for amplitude damping:
$F_0 = \lvert 0 \rangle \langle 0 \rvert + \gamma \lvert 1 \rangle \langle 1 \rvert$. -/
theorem effectivePOVM_ampDamp_zero {γ : ℝ} (h0 : 0 ≤ γ) :
    effectivePOVM (ampDampChannel γ) 0 = ketBra 2 0 0 + (γ : ℂ) • ketBra 2 1 1 := by
  rw [ampDampChannel_def, effectivePOVM_krausChannel, Fin.sum_univ_two, ampDampKraus_zero,
    ampDampKraus_one]
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, ketBra_conjTranspose,
    Complex.star_def, Complex.conj_ofReal, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul, ketBra_mul_ketBra, ↓reduceIte, zero_ne_one, one_ne_zero, smul_zero, add_zero,
    smul_smul, ofReal_sqrt_mul_self h0]

/-- Effective POVM element $F_1$ for amplitude damping:
$F_1 = (1 - \gamma) \lvert 1 \rangle \langle 1 \rvert$. -/
theorem effectivePOVM_ampDamp_one {γ : ℝ} (h1 : γ ≤ 1) :
    effectivePOVM (ampDampChannel γ) 1 = ((1 - γ : ℝ) : ℂ) • ketBra 2 1 1 := by
  rw [ampDampChannel_def, effectivePOVM_krausChannel, Fin.sum_univ_two, ampDampKraus_zero,
    ampDampKraus_one]
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, ketBra_conjTranspose,
    Complex.star_def, Complex.conj_ofReal, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul, ketBra_mul_ketBra, ↓reduceIte, zero_ne_one, one_ne_zero, Matrix.zero_mul,
    smul_zero, zero_add, add_zero, smul_smul, ofReal_sqrt_mul_self (sub_nonneg.mpr h1)]

/-- Every effective POVM element of `ampDampChannel γ` is diagonal when $0 \le \gamma \le 1$. -/
theorem isDiag_effectivePOVM_ampDamp {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (k : Fin 2) :
    Matrix.IsDiag (effectivePOVM (ampDampChannel γ) k) := by
  rcases fin_two_cases k with rfl | rfl
  · rw [effectivePOVM_ampDamp_zero h0]
    exact (isDiag_ketBra_self 0).add ((isDiag_ketBra_self 1).smul _)
  · rw [effectivePOVM_ampDamp_one h1]
    exact (isDiag_ketBra_self 1).smul _

/-- The coherence-response matrix of `ampDampChannel γ` vanishes: $C = 0$. -/
theorem coherenceMatrix_ampDamp {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    coherenceMatrix (ampDampChannel γ) = 0 :=
  coherenceMatrix_zero_of_isDiag (isDiag_effectivePOVM_ampDamp h0 h1)

/-- Assignment matrix of `ampDampChannel γ`:
$A = \begin{pmatrix} 1 & \gamma \\ 0 & 1 - \gamma \end{pmatrix}$. -/
theorem assignmentMatrix_ampDamp {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    assignmentMatrix (ampDampChannel γ) = Matrix.of fun k ℓ : Fin 2 ↦
      if k = 0 then (if ℓ = 0 then 1 else γ) else (if ℓ = 0 then 0 else 1 - γ) := by
  ext k ℓ
  rw [assignmentMatrix_apply, alphaCoeff_apply]
  rcases fin_two_cases k with rfl | rfl
  · rw [effectivePOVM_ampDamp_zero h0]
    fin_cases ℓ <;> simp
  · rw [effectivePOVM_ampDamp_one h1]
    fin_cases ℓ <;> simp

/-- Observed outcome `0` probability under amplitude damping: $z_0 = x_0 + \gamma x_1$. -/
theorem observedProb_ampDamp_zero {γ : ℝ} (h0 : 0 ≤ γ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    observedProb (ampDampChannel γ) ρ 0 = popVec ρ 0 + γ * popVec ρ 1 := by
  rw [observedProb_eq_re_trace_effectivePOVM, effectivePOVM_ampDamp_zero h0, Matrix.add_mul,
    Matrix.trace_add, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  have h00 : (ketBra 2 0 0 * ρ).trace = ρ 0 0 := by
    rw [ketBra_self_eq_stdBasisPOVM, Matrix.trace_stdBasisPOVM_mul]
  have h11 : (ketBra 2 1 1 * ρ).trace = ρ 1 1 := by
    rw [ketBra_self_eq_stdBasisPOVM, Matrix.trace_stdBasisPOVM_mul]
  rw [h00, h11]
  simp [popVec_apply]

/-- Observed outcome `1` probability under amplitude damping: $z_1 = (1 - \gamma) x_1$. -/
theorem observedProb_ampDamp_one {γ : ℝ} (h1 : γ ≤ 1) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    observedProb (ampDampChannel γ) ρ 1 = (1 - γ) * popVec ρ 1 := by
  rw [observedProb_eq_re_trace_effectivePOVM, effectivePOVM_ampDamp_one h1, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul]
  have h11 : (ketBra 2 1 1 * ρ).trace = ρ 1 1 := by
    rw [ketBra_self_eq_stdBasisPOVM, Matrix.trace_stdBasisPOVM_mul]
  rw [h11]
  simp [popVec_apply]

/-- For $0 < \gamma$, amplitude damping is non-unital: $\mathcal{E}(\mathbb{1}) \neq \mathbb{1}$.
-/
theorem ampDampChannel_one_ne_one {γ : ℝ} (hγ : 0 < γ) :
    ampDampChannel γ 1 ≠ 1 := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h
  have hval : ampDampChannel γ 1 0 0 = 1 + (γ : ℂ) := by
    rw [ampDampChannel_apply, Matrix.krausChannel_apply, Fin.sum_univ_two, ampDampKraus_zero,
      ampDampKraus_one, Matrix.mul_one]
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, ketBra_conjTranspose,
      Complex.star_def, Complex.conj_ofReal, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul, ketBra_mul_ketBra, smul_smul, ofReal_sqrt_mul_self hγ.le]
    simp
  rw [hval, Matrix.one_apply_eq] at h00
  have hre := congrArg Complex.re h00
  simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re] at hre
  linarith

/-- For $0 < \gamma$, the assignment matrix of amplitude damping changes populations
($A \neq \mathbb{1}$). -/
theorem assignmentMatrix_ampDamp_ne_one {γ : ℝ} (hγ : 0 < γ) :
    assignmentMatrix (ampDampChannel γ) ≠ 1 := by
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) h
  rw [assignmentMatrix_apply, alphaCoeff_apply, effectivePOVM_ampDamp_zero hγ.le] at h01
  simp only [Matrix.add_apply, ketBra_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide)] at h01
  norm_num at h01
  linarith

end AmplitudeDamping

section CoherentOverRotation

/-- Single-qubit $Y$-rotation $R_y(\theta) = \exp(-i \theta Y / 2)$. -/
def rotY (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  NormedSpace.exp ((-Complex.I * (θ / 2 : ℂ)) • pauliY)

/-- Definitional expansion of `rotY`. -/
theorem rotY_def (θ : ℝ) :
    rotY θ = NormedSpace.exp ((-Complex.I * (θ / 2 : ℂ)) • pauliY) := by
  unfold rotY
  rfl

private lemma neg_I_smul_pauliY_sq :
    ((-Complex.I) • pauliY) ^ 2 = -(1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [sq, Matrix.smul_mul, Matrix.mul_smul, pauliY_mul_self, smul_smul]
  have h : (-Complex.I) * (-Complex.I) = (-1 : ℂ) := by
    rw [neg_mul_neg, Complex.I_mul_I]
  rw [h, neg_one_smul]

private lemma neg_I_smul_pauliY_even (k : ℕ) :
    ((-Complex.I) • pauliY) ^ (2 * k) = (-1 : ℂ) ^ k • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [pow_mul, neg_I_smul_pauliY_sq]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, pow_succ, smul_mul_assoc, mul_neg_one, smul_neg, ← neg_smul, mul_neg_one]

private lemma neg_I_smul_pauliY_odd (k : ℕ) :
    ((-Complex.I) • pauliY) ^ (2 * k + 1) = (-1 : ℂ) ^ k • ((-Complex.I) • pauliY) := by
  rw [pow_succ, neg_I_smul_pauliY_even, Matrix.smul_mul, Matrix.one_mul]

/-- Closed-form matrix representation of $R_y(\theta) = \exp(-i\theta Y / 2)$:
$R_y(\theta) = \begin{pmatrix} \cos(\theta/2) & -\sin(\theta/2) \\ \sin(\theta/2) &
\cos(\theta/2) \end{pmatrix}$. -/
theorem rotY_eq (θ : ℝ) :
    rotY θ = Matrix.of fun i j : Fin 2 ↦
      if i = j then Complex.cos (θ / 2)
      else if i = 0 then -Complex.sin (θ / 2)
      else Complex.sin (θ / 2) := by
  let J : Matrix (Fin 2) (Fin 2) ℂ := (-Complex.I) • pauliY
  let t : ℂ := (θ / 2 : ℂ)
  let A : Matrix (Fin 2) (Fin 2) ℂ := t • J
  have hA : (-Complex.I * t) • pauliY = A := by
    simp only [A, J, smul_smul]
    ring_nf
  have hpow (n : ℕ) : A ^ n = t ^ n • J ^ n := smul_pow t J n
  let sm1 : ℂ →+ Matrix (Fin 2) (Fin 2) ℂ :=
    { toFun := fun c ↦ c • (1 : Matrix (Fin 2) (Fin 2) ℂ)
      map_zero' := zero_smul _ _
      map_add' := fun a b ↦ add_smul a b _ }
  let smJ : ℂ →+ Matrix (Fin 2) (Fin 2) ℂ :=
    { toFun := fun c ↦ c • J
      map_zero' := zero_smul _ _
      map_add' := fun a b ↦ add_smul a b _ }
  have hcos_term (k : ℕ) :
      ((Nat.factorial (2 * k) : ℂ)⁻¹) • A ^ (2 * k) =
        sm1 ((-1 : ℂ) ^ k * t ^ (2 * k) / (Nat.factorial (2 * k) : ℂ)) := by
    rw [hpow]
    change ((Nat.factorial (2 * k) : ℂ)⁻¹) •
        (t ^ (2 * k) • ((-Complex.I) • pauliY) ^ (2 * k)) = _
    rw [neg_I_smul_pauliY_even, smul_smul, smul_smul]
    simp only [sm1, AddMonoidHom.coe_mk, ZeroHom.coe_mk, div_eq_mul_inv]
    congr 1
    ring
  have hsin_term (k : ℕ) :
      ((Nat.factorial (2 * k + 1) : ℂ)⁻¹) • A ^ (2 * k + 1) =
        smJ ((-1 : ℂ) ^ k * t ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℂ)) := by
    rw [hpow]
    change ((Nat.factorial (2 * k + 1) : ℂ)⁻¹) •
        (t ^ (2 * k + 1) • ((-Complex.I) • pauliY) ^ (2 * k + 1)) = _
    rw [neg_I_smul_pauliY_odd, smul_smul, smul_smul]
    simp only [smJ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, div_eq_mul_inv]
    congr 1
    ring
  have hcos : HasSum (fun k : ℕ ↦ ((Nat.factorial (2 * k) : ℂ)⁻¹) • A ^ (2 * k))
      (Complex.cos t • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    simp_rw [hcos_term]
    exact (Complex.hasSum_cos t).map sm1 (continuous_id.smul continuous_const)
  have hsin : HasSum (fun k : ℕ ↦ ((Nat.factorial (2 * k + 1) : ℂ)⁻¹) • A ^ (2 * k + 1))
      (Complex.sin t • J) := by
    simp_rw [hsin_term]
    exact (Complex.hasSum_sin t).map smJ (continuous_id.smul continuous_const)
  have hsum : HasSum (fun n : ℕ ↦ ((Nat.factorial n : ℂ)⁻¹) • A ^ n)
      (Complex.cos t • (1 : Matrix (Fin 2) (Fin 2) ℂ) + Complex.sin t • J) :=
    hcos.even_add_odd hsin
  have hexp : rotY θ = Complex.cos t • (1 : Matrix (Fin 2) (Fin 2) ℂ) + Complex.sin t • J := by
    rw [rotY_def, hA, NormedSpace.exp_eq_tsum ℂ]
    exact hsum.tsum_eq
  rw [hexp]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J, t]

/-- Entrywise evaluation of `rotY θ`. -/
@[simp, grind =]
theorem rotY_apply (θ : ℝ) (i j : Fin 2) :
    rotY θ i j =
      if i = j then Complex.cos (θ / 2)
      else if i = 0 then -Complex.sin (θ / 2)
      else Complex.sin (θ / 2) := by
  rw [rotY_eq]
  rfl

/-- $(0, 0)$ entry of $R_y(\theta)$. -/
theorem rotY_zero_zero (θ : ℝ) : rotY θ 0 0 = Complex.cos (θ / 2) := by simp

/-- $(0, 1)$ entry of $R_y(\theta)$. -/
theorem rotY_zero_one (θ : ℝ) : rotY θ 0 1 = -Complex.sin (θ / 2) := by simp

/-- $(1, 0)$ entry of $R_y(\theta)$. -/
theorem rotY_one_zero (θ : ℝ) : rotY θ 1 0 = Complex.sin (θ / 2) := by simp

/-- $(1, 1)$ entry of $R_y(\theta)$. -/
theorem rotY_one_one (θ : ℝ) : rotY θ 1 1 = Complex.cos (θ / 2) := by simp

private lemma rotY_eq_real (θ : ℝ) :
    rotY θ = Matrix.of fun i j : Fin 2 ↦
      if i = j then (Real.cos (θ / 2) : ℂ)
      else if i = 0 then -(Real.sin (θ / 2) : ℂ)
      else (Real.sin (θ / 2) : ℂ) := by
  rw [rotY_eq]
  ext i j
  rw [Matrix.of_apply, Matrix.of_apply]
  split_ifs <;> simp [Complex.ofReal_div]

/-- $R_y(\theta)$ is unitary for all $\theta \in \mathbb{R}$. -/
theorem rotY_mem_unitaryGroup (θ : ℝ) : rotY θ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hpyth : (Real.cos (θ / 2) : ℂ) * Real.cos (θ / 2) +
      (Real.sin (θ / 2) : ℂ) * Real.sin (θ / 2) = 1 := by
    exact_mod_cast (by simpa [sq] using Real.cos_sq_add_sin_sq (θ / 2))
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply, Matrix.conjTranspose_apply, rotY_eq_real]
  rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases j with rfl | rfl <;>
    simp only [Matrix.of_apply, ↓reduceIte, zero_ne_one, one_ne_zero, Matrix.one_apply_eq,
      Matrix.one_apply_ne zero_ne_one, Matrix.one_apply_ne one_ne_zero, star_neg, Complex.star_def,
      Complex.conj_ofReal, neg_mul_neg]
  · exact hpyth
  · ring
  · ring
  · exact (add_comm _ _).trans hpyth

/-- The conjugation channel $\mathcal{E}(\rho) = R_y(\theta) \rho R_y(\theta)^\dagger$ is a
quantum channel. -/
theorem isQuantumChannel_rotY (θ : ℝ) :
    Matrix.IsQuantumChannel (Matrix.unitaryChannel (rotY θ)) :=
  Matrix.isQuantumChannel_unitaryChannel_of_mem_unitaryGroup (rotY_mem_unitaryGroup θ)

private lemma rotY_half_sin_cos_mul (θ : ℝ) :
    Real.sin (θ / 2) * Real.cos (θ / 2) = (1 / 2 : ℝ) * Real.sin θ := by
  have h := Real.sin_two_mul (θ / 2)
  have h2 : 2 * (θ / 2) = θ := by ring
  rw [h2] at h
  linarith

private lemma effectivePOVM_unitaryChannel_fin_two_apply
    (U : Matrix (Fin 2) (Fin 2) ℂ) (k i j : Fin 2) :
    effectivePOVM (Matrix.unitaryChannel U) k i j = star (U k i) * U k j := by
  rw [effectivePOVM_unitaryChannel, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, ketBra_apply]
  fin_cases k <;> simp

/-- Repaired effective POVM element $F_0 = R_y(\theta)^\dagger \lvert 0 \rangle \langle 0 \rvert
R_y(\theta) = \begin{pmatrix} \cos^2(\theta/2) & -\tfrac{1}{2}\sin\theta \\ -\tfrac{1}{2}\sin\theta
& \sin^2(\theta/2) \end{pmatrix}$. -/
theorem effectivePOVM_rotY_zero (θ : ℝ) :
    effectivePOVM (Matrix.unitaryChannel (rotY θ)) 0 = Matrix.of fun i j : Fin 2 ↦
      if i = 0 then
        if j = 0 then ((Real.cos (θ / 2) ^ 2 : ℝ) : ℂ) else ((-(1 / 2) * Real.sin θ : ℝ) : ℂ)
      else
        if j = 0 then ((-(1 / 2) * Real.sin θ : ℝ) : ℂ) else ((Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) := by
  have hsc := rotY_half_sin_cos_mul θ
  ext i j
  rw [effectivePOVM_unitaryChannel_fin_two_apply, rotY_eq_real]
  rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases j with rfl | rfl <;>
    simp only [Matrix.of_apply, ↓reduceIte, zero_ne_one, one_ne_zero, star_neg,
      Complex.star_def, Complex.conj_ofReal, neg_mul_neg]
  · push_cast; ring
  · exact_mod_cast (by linarith : Real.cos (θ / 2) * (-Real.sin (θ / 2)) = -(1 / 2) * Real.sin θ)
  · exact_mod_cast (by linarith : -Real.sin (θ / 2) * Real.cos (θ / 2) = -(1 / 2) * Real.sin θ)
  · push_cast; ring

/-- Repaired effective POVM element $F_1 = R_y(\theta)^\dagger \lvert 1 \rangle \langle 1 \rvert
R_y(\theta) = \begin{pmatrix} \sin^2(\theta/2) & \tfrac{1}{2}\sin\theta \\ \tfrac{1}{2}\sin\theta
& \cos^2(\theta/2) \end{pmatrix}$. -/
theorem effectivePOVM_rotY_one (θ : ℝ) :
    effectivePOVM (Matrix.unitaryChannel (rotY θ)) 1 = Matrix.of fun i j : Fin 2 ↦
      if i = 0 then
        if j = 0 then ((Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) else ((1 / 2 * Real.sin θ : ℝ) : ℂ)
      else
        if j = 0 then ((1 / 2 * Real.sin θ : ℝ) : ℂ) else ((Real.cos (θ / 2) ^ 2 : ℝ) : ℂ) := by
  have hsc := rotY_half_sin_cos_mul θ
  ext i j
  rw [effectivePOVM_unitaryChannel_fin_two_apply, rotY_eq_real]
  rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases j with rfl | rfl <;>
    simp only [Matrix.of_apply, ↓reduceIte, one_ne_zero, Complex.star_def, Complex.conj_ofReal]
  · push_cast; ring
  · exact_mod_cast hsc
  · exact_mod_cast (by linarith : Real.cos (θ / 2) * Real.sin (θ / 2) = 1 / 2 * Real.sin θ)
  · push_cast; ring

/-- Assignment matrix for the $R_y(\theta)$ over-rotation:
$A = \begin{pmatrix} \cos^2(\theta/2) & \sin^2(\theta/2) \\ \sin^2(\theta/2) & \cos^2(\theta/2)
\end{pmatrix}$. -/
theorem assignmentMatrix_rotY (θ : ℝ) :
    assignmentMatrix (Matrix.unitaryChannel (rotY θ)) = Matrix.of fun k ℓ : Fin 2 ↦
      if k = ℓ then Real.cos (θ / 2) ^ 2 else Real.sin (θ / 2) ^ 2 := by
  ext k ℓ
  rw [assignmentMatrix_apply, alphaCoeff_apply]
  rcases fin_two_cases k with rfl | rfl
  · rw [effectivePOVM_rotY_zero]
    rcases fin_two_cases ℓ with rfl | rfl <;>
      simp only [Matrix.of_apply, ↓reduceIte, one_ne_zero, zero_ne_one, Complex.ofReal_re]
  · rw [effectivePOVM_rotY_one]
    rcases fin_two_cases ℓ with rfl | rfl <;>
      simp only [Matrix.of_apply, ↓reduceIte, one_ne_zero, Complex.ofReal_re]

/-- Repaired coherence-response matrix for the $R_y(\theta)$ over-rotation:
$C = \begin{pmatrix} -\sin\theta & 0 \\ \sin\theta & 0 \end{pmatrix}$. -/
theorem coherenceMatrix_rotY (θ : ℝ) :
    coherenceMatrix (Matrix.unitaryChannel (rotY θ)) = Matrix.of fun k j : Fin 2 ↦
      if j = 0 then (if k = 0 then -Real.sin θ else Real.sin θ) else 0 := by
  ext k j
  rcases fin_two_cases j with rfl | rfl
  · rw [coherenceMatrix_fin_two_zero, betaRe_apply]
    rcases fin_two_cases k with rfl | rfl
    · rw [effectivePOVM_rotY_zero]
      simp only [Matrix.of_apply, ↓reduceIte, one_ne_zero, Complex.ofReal_re]
      ring
    · rw [effectivePOVM_rotY_one]
      simp only [Matrix.of_apply, ↓reduceIte, one_ne_zero, Complex.ofReal_re]
      ring
  · rw [coherenceMatrix_fin_two_one, betaIm_apply]
    rcases fin_two_cases k with rfl | rfl
    · rw [effectivePOVM_rotY_zero]
      simp
    · rw [effectivePOVM_rotY_one]
      simp

/-- Repaired outcome `0` probability under $R_y(\theta)$:
$z_0 = \cos^2(\theta/2) x_0 + \sin^2(\theta/2) x_1 - \sin\theta\, c^{(R)}_{01}$. -/
theorem observedProb_rotY_zero (θ : ℝ) {ρ : Matrix (Fin 2) (Fin 2) ℂ} (hρ : ρ.IsHermitian) :
    observedProb (Matrix.unitaryChannel (rotY θ)) ρ 0 =
      Real.cos (θ / 2) ^ 2 * popVec ρ 0 + Real.sin (θ / 2) ^ 2 * popVec ρ 1 -
        Real.sin θ * cohRe ρ 0 1 := by
  rw [observedProb_eq_master (isQuantumChannel_rotY θ) hρ 0, Fin.sum_univ_two, sum_upperPair_two]
  simp only [alphaCoeff_apply, betaRe_apply, betaIm_apply]
  rw [effectivePOVM_rotY_zero]
  simp only [Matrix.of_apply, ↓reduceIte, one_ne_zero, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero]
  ring

/-- Repaired outcome `1` probability under $R_y(\theta)$:
$z_1 = \sin^2(\theta/2) x_0 + \cos^2(\theta/2) x_1 + \sin\theta\, c^{(R)}_{01}$. -/
theorem observedProb_rotY_one (θ : ℝ) {ρ : Matrix (Fin 2) (Fin 2) ℂ} (hρ : ρ.IsHermitian) :
    observedProb (Matrix.unitaryChannel (rotY θ)) ρ 1 =
      Real.sin (θ / 2) ^ 2 * popVec ρ 0 + Real.cos (θ / 2) ^ 2 * popVec ρ 1 +
        Real.sin θ * cohRe ρ 0 1 := by
  rw [observedProb_eq_master (isQuantumChannel_rotY θ) hρ 1, Fin.sum_univ_two, sum_upperPair_two]
  simp only [alphaCoeff_apply, betaRe_apply, betaIm_apply]
  rw [effectivePOVM_rotY_one]
  simp only [Matrix.of_apply, ↓reduceIte, one_ne_zero, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero]
  ring

/-- Sharp non-vanishing characterization for the coherence-response matrix of $R_y(\theta)$:
$C \neq 0 \iff \sin\theta \neq 0$. -/
theorem coherenceMatrix_rotY_ne_zero_iff (θ : ℝ) :
    coherenceMatrix (Matrix.unitaryChannel (rotY θ)) ≠ 0 ↔ Real.sin θ ≠ 0 := by
  rw [coherenceMatrix_rotY]
  constructor
  · intro hC hsin
    apply hC
    ext k j
    fin_cases k <;> fin_cases j <;> simp [hsin]
  · intro hsin hC
    have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 0) hC
    simp only [Matrix.of_apply, ↓reduceIte, one_ne_zero, Matrix.zero_apply] at h10
    exact hsin h10

/-- At $\theta = \pi$, $R_y(\pi)$ is nonzero ($\neq \mathbb{1}$) yet its coherence-response
matrix vanishes identically because $\sin\pi = 0$. -/
theorem coherenceMatrix_rotY_pi :
    coherenceMatrix (Matrix.unitaryChannel (rotY Real.pi)) = 0 := by
  by_contra hne
  exact (coherenceMatrix_rotY_ne_zero_iff Real.pi).mp hne Real.sin_pi

/-- $R_y(\pi)$ is not the identity unitary ($R_y(\pi) \neq \mathbb{1}$). -/
theorem rotY_pi_ne_one : rotY Real.pi ≠ 1 := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h
  rw [rotY_eq_real] at h00
  simp only [Matrix.of_apply, ↓reduceIte, Real.cos_pi_div_two, Complex.ofReal_zero,
    Matrix.one_apply_eq] at h00
  exact zero_ne_one h00

/-- Whenever $\sin\theta \neq 0$, no function of the ideal computational-basis populations
$x = \mathrm{diag}(\tilde{\rho})$ alone can reproduce the observed measurement probabilities
of the $R_y(\theta)$ over-rotation channel on all density matrices. -/
theorem not_exists_popVec_model_rotY {θ : ℝ} (hθ : Real.sin θ ≠ 0) :
    ¬ ∃ f : (Fin 2 → ℝ) → (Fin 2 → ℝ),
      ∀ ρ : Matrix (Fin 2) (Fin 2) ℂ, ρ.IsDensityMatrix →
        observedProb (Matrix.unitaryChannel (rotY θ)) ρ = f (popVec ρ) := by
  rw [← classicality_iff_depends_only_on_popVec (isQuantumChannel_rotY θ)]
  exact (coherenceMatrix_rotY_ne_zero_iff θ).mpr hθ

end CoherentOverRotation

section PauliAndRowMonomial

/-- A matrix `A` is row-monomial if every row contains at most one nonzero entry:
for all $k$ and $\ell \neq r$, $A_{k\ell} = 0 \lor A_{kr} = 0$. -/
def IsRowMonomial {m n α : Type*} [Zero α] (A : Matrix m n α) : Prop :=
  ∀ k ℓ r, ℓ ≠ r → A k ℓ = 0 ∨ A k r = 0

/-- Definitional expansion of `IsRowMonomial`. -/
theorem isRowMonomial_def {m n α : Type*} [Zero α] (A : Matrix m n α) :
    IsRowMonomial A = ∀ k ℓ r, ℓ ≠ r → A k ℓ = 0 ∨ A k r = 0 := by
  unfold IsRowMonomial
  rfl

/-- Characterization of `IsRowMonomial`. -/
theorem isRowMonomial_iff {m n α : Type*} [Zero α] {A : Matrix m n α} :
    IsRowMonomial A ↔ ∀ k ℓ r, ℓ ≠ r → A k ℓ = 0 ∨ A k r = 0 := Iff.rfl

/-- Scaling preserves row-monomiality. -/
theorem IsRowMonomial.smul {m n R α : Type*} [Zero α] [SMulZeroClass R α]
    (c : R) {A : Matrix m n α} (hA : IsRowMonomial A) :
    IsRowMonomial (c • A) := by
  intro k ℓ r hne
  rcases hA k ℓ r hne with h | h
  · left; simp [h]
  · right; simp [h]

/-- General row-monomial criterion (part 1): for any Kraus channel $\Phi(\rho) = \sum_a K_a \rho
K_a^\dagger$ whose Kraus operators are all row-monomial, every effective POVM element $F_k$ is
diagonal in the computational basis. -/
theorem isDiag_effectivePOVM_krausChannel_of_isRowMonomial {N : ℕ} {ι : Type*} [Fintype ι]
    (K : ι → Matrix (Fin N) (Fin N) ℂ) (hK : ∀ a, IsRowMonomial (K a)) (k : Fin N) :
    Matrix.IsDiag (effectivePOVM (Matrix.krausChannel K) k) := by
  intro ℓ r hne
  rw [effectivePOVM_krausChannel, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  have hent : ((K a)ᴴ * ketBra N k k * K a) ℓ r = star (K a k ℓ) * K a k r := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, ketBra_apply]
    rw [Finset.sum_eq_single k]
    · simp only [mul_one, mul_ite, mul_zero]
      rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hik
        simp [hik.symm]
      · simp
    · intro i _ hik
      simp [hik.symm]
    · simp
  rw [hent]
  rcases hK a k ℓ r hne with h0 | h0
  · simp [h0]
  · simp [h0]

/-- Whenever every effective POVM element $F_k$ of a linear map $\Phi$ is diagonal, the
coherence-response matrix vanishes: $C = 0$. -/
theorem coherenceMatrix_eq_zero_of_isDiag_effectivePOVM {N : ℕ}
    {Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ}
    (hdiag : ∀ k : Fin N, Matrix.IsDiag (effectivePOVM Φ k)) :
    coherenceMatrix Φ = 0 :=
  coherenceMatrix_zero_of_isDiag hdiag

/-- General row-monomial criterion (part 2): for any Kraus channel $\Phi(\rho) = \sum_a K_a \rho
K_a^\dagger$ whose Kraus operators are all row-monomial, $C = 0$. -/
theorem coherenceMatrix_krausChannel_of_isRowMonomial {N : ℕ} {ι : Type*} [Fintype ι]
    (K : ι → Matrix (Fin N) (Fin N) ℂ) (hK : ∀ a, IsRowMonomial (K a)) :
    coherenceMatrix (Matrix.krausChannel K) = 0 :=
  coherenceMatrix_eq_zero_of_isDiag_effectivePOVM
    (isDiag_effectivePOVM_krausChannel_of_isRowMonomial K hK)

/-- For any unitary mixture $\Phi(\rho) = \sum_a w_a U_a \rho (w_a U_a)^\dagger$ whose unitaries
$U_a$ are all row-monomial, every effective POVM element $F_k$ is diagonal. -/
theorem isDiag_effectivePOVM_unitaryMixture_of_isRowMonomial {N : ℕ} {ι : Type*} [Fintype ι]
    (w : ι → ℂ) (U : ι → Matrix (Fin N) (Fin N) ℂ) (hU : ∀ a, IsRowMonomial (U a))
    (k : Fin N) :
    Matrix.IsDiag (effectivePOVM (Matrix.krausChannel fun a ↦ w a • U a) k) :=
  isDiag_effectivePOVM_krausChannel_of_isRowMonomial (fun a ↦ w a • U a)
    (fun a ↦ (hU a).smul (w a)) k

/-- For any unitary mixture $\Phi(\rho) = \sum_a w_a U_a \rho (w_a U_a)^\dagger$ whose unitaries
$U_a$ are all row-monomial, the coherence-response matrix vanishes: $C = 0$. -/
theorem coherenceMatrix_unitaryMixture_of_isRowMonomial {N : ℕ} {ι : Type*} [Fintype ι]
    (w : ι → ℂ) (U : ι → Matrix (Fin N) (Fin N) ℂ) (hU : ∀ a, IsRowMonomial (U a)) :
    coherenceMatrix (Matrix.krausChannel fun a ↦ w a • U a) = 0 :=
  coherenceMatrix_eq_zero_of_isDiag_effectivePOVM
    (isDiag_effectivePOVM_unitaryMixture_of_isRowMonomial w U hU)

/-- For any single row-monomial matrix $U$, every effective POVM element of
`Matrix.unitaryChannel U` is diagonal. -/
theorem isDiag_effectivePOVM_unitaryChannel_of_isRowMonomial {N : ℕ}
    {U : Matrix (Fin N) (Fin N) ℂ} (hU : IsRowMonomial U) (k : Fin N) :
    Matrix.IsDiag (effectivePOVM (Matrix.unitaryChannel U) k) := by
  have hunit : Matrix.unitaryChannel U = Matrix.krausChannel (fun _ : Unit ↦ U) := by
    ext1 X
    simp
  rw [hunit]
  exact isDiag_effectivePOVM_krausChannel_of_isRowMonomial _ (fun _ ↦ hU) k

/-- For any single row-monomial matrix $U$, the coherence-response matrix of
`Matrix.unitaryChannel U` vanishes: $C = 0$. -/
theorem coherenceMatrix_unitaryChannel_of_isRowMonomial {N : ℕ}
    {U : Matrix (Fin N) (Fin N) ℂ} (hU : IsRowMonomial U) :
    coherenceMatrix (Matrix.unitaryChannel U) = 0 :=
  coherenceMatrix_eq_zero_of_isDiag_effectivePOVM
    (isDiag_effectivePOVM_unitaryChannel_of_isRowMonomial hU)

/-- Any quantum Kraus channel whose Kraus operators are all row-monomial obeys the classical
assignment model $z = A x$ on all density matrices. -/
theorem observedProb_krausChannel_of_isRowMonomial {N : ℕ} {ι : Type*} [Fintype ι]
    {K : ι → Matrix (Fin N) (Fin N) ℂ} (hK_tp : ∑ a, (K a)ᴴ * K a = 1)
    (hK : ∀ a, IsRowMonomial (K a)) {ρ : Matrix (Fin N) (Fin N) ℂ} (hρ : ρ.IsDensityMatrix) :
    observedProb (Matrix.krausChannel K) ρ =
      assignmentMatrix (Matrix.krausChannel K) *ᵥ popVec ρ := by
  rw [observedProb_eq_assignment_add_coherence (Matrix.isQuantumChannel_krausChannel hK_tp)
      hρ.isHermitian,
    coherenceMatrix_krausChannel_of_isRowMonomial K hK, Matrix.zero_mulVec, add_zero]

/-- Single-qubit Pauli operators indexed by `Fin 4`: `0 ↦ I`, `1 ↦ X`, `2 ↦ Y`, `3 ↦ Z`. -/
def pauliOp : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | 1 => pauliX
  | 2 => pauliY
  | 3 => pauliZ

/-- Evaluation of `pauliOp` at `0`. -/
@[simp]
theorem pauliOp_zero : pauliOp 0 = 1 := by
  unfold pauliOp
  rfl

/-- Evaluation of `pauliOp` at `1`. -/
@[simp]
theorem pauliOp_one : pauliOp 1 = pauliX := by
  unfold pauliOp
  rfl

/-- Evaluation of `pauliOp` at `2`. -/
@[simp]
theorem pauliOp_two : pauliOp 2 = pauliY := by
  unfold pauliOp
  rfl

/-- Evaluation of `pauliOp` at `3`. -/
@[simp]
theorem pauliOp_three : pauliOp 3 = pauliZ := by
  unfold pauliOp
  rfl

/-- Every single-qubit Pauli operator is Hermitian. -/
theorem isHermitian_pauliOp (a : Fin 4) : (pauliOp a).IsHermitian := by
  fin_cases a
  · exact Matrix.isHermitian_one
  · exact isHermitian_pauliX
  · exact isHermitian_pauliY
  · exact isHermitian_pauliZ

/-- Every single-qubit Pauli operator squares to the identity. -/
theorem pauliOp_mul_self (a : Fin 4) : pauliOp a * pauliOp a = 1 := by
  fin_cases a
  · exact Matrix.one_mul 1
  · exact pauliX_mul_self
  · exact pauliY_mul_self
  · exact pauliZ_mul_self

/-- Every single-qubit Pauli operator is row-monomial. -/
theorem isRowMonomial_pauliOp (a : Fin 4) : IsRowMonomial (pauliOp a) := by
  intro k ℓ r hne
  fin_cases a <;> fin_cases k <;> fin_cases ℓ <;> fin_cases r <;> simp_all

/-- $n$-qubit Pauli operator $\bigotimes_{m=0}^{n-1} \sigma_{\alpha_m}$ acting on
$\mathbb{C}^{2^n}$ via `finFunctionFinEquiv : (Fin n → Fin 2) ≃ Fin (2 ^ n)`. -/
def nQubitPauli (n : ℕ) (α : Fin n → Fin 4) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.of fun i j ↦
    ∏ m : Fin n, pauliOp (α m) ((finFunctionFinEquiv.symm i) m) ((finFunctionFinEquiv.symm j) m)

/-- Definitional expansion of `nQubitPauli`. -/
theorem nQubitPauli_def (n : ℕ) (α : Fin n → Fin 4) :
    nQubitPauli n α = Matrix.of fun i j ↦
      ∏ m : Fin n, pauliOp (α m) ((finFunctionFinEquiv.symm i) m)
        ((finFunctionFinEquiv.symm j) m) := by
  unfold nQubitPauli
  rfl

/-- Entrywise evaluation of `nQubitPauli`. -/
@[simp, grind =]
theorem nQubitPauli_apply (n : ℕ) (α : Fin n → Fin 4) (i j : Fin (2 ^ n)) :
    nQubitPauli n α i j =
      ∏ m : Fin n, pauliOp (α m) ((finFunctionFinEquiv.symm i) m)
        ((finFunctionFinEquiv.symm j) m) := by
  unfold nQubitPauli
  rfl

/-- Every $n$-qubit Pauli operator is Hermitian. -/
theorem isHermitian_nQubitPauli (n : ℕ) (α : Fin n → Fin 4) :
    (nQubitPauli n α).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, nQubitPauli_apply, star_prod]
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  have hH := (isHermitian_pauliOp (α m)).apply ((finFunctionFinEquiv.symm i) m)
    ((finFunctionFinEquiv.symm j) m)
  simpa [Matrix.conjTranspose_apply] using hH

/-- Every $n$-qubit Pauli operator is involutive: $P_\alpha^2 = \mathbb{1}_{2^n}$. -/
theorem nQubitPauli_mul_self (n : ℕ) (α : Fin n → Fin 4) :
    nQubitPauli n α * nQubitPauli n α = 1 := by
  ext i j
  rw [Matrix.mul_apply, ← Equiv.sum_comp finFunctionFinEquiv]
  simp_rw [nQubitPauli_apply, Equiv.symm_apply_apply, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun m b ↦
    pauliOp (α m) ((finFunctionFinEquiv.symm i) m) b *
      pauliOp (α m) b ((finFunctionFinEquiv.symm j) m))]
  have hterm (m : Fin n) :
      (∑ b : Fin 2, pauliOp (α m) ((finFunctionFinEquiv.symm i) m) b *
        pauliOp (α m) b ((finFunctionFinEquiv.symm j) m)) =
        if (finFunctionFinEquiv.symm i) m = (finFunctionFinEquiv.symm j) m then 1 else 0 := by
    change (pauliOp (α m) * pauliOp (α m)) ((finFunctionFinEquiv.symm i) m)
      ((finFunctionFinEquiv.symm j) m) = _
    rw [pauliOp_mul_self, Matrix.one_apply]
  simp_rw [hterm]
  by_cases hij : i = j
  · subst hij
    simp
  · have hne : finFunctionFinEquiv.symm i ≠ finFunctionFinEquiv.symm j :=
      fun h ↦ hij (finFunctionFinEquiv.symm.injective h)
    obtain ⟨m₀, hm₀⟩ := Function.ne_iff.mp hne
    rw [Matrix.one_apply_ne hij]
    exact Finset.prod_eq_zero (Finset.mem_univ m₀) (ite_eq_right_iff.mpr fun h ↦ absurd h hm₀)

/-- Every $n$-qubit Pauli operator belongs to the unitary group $U(2^n)$. -/
theorem nQubitPauli_mem_unitaryGroup (n : ℕ) (α : Fin n → Fin 4) :
    nQubitPauli n α ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ :=
  mem_unitaryGroup_of_isHermitian_of_mul_self
    (isHermitian_nQubitPauli n α) (nQubitPauli_mul_self n α)

/-- Every $n$-qubit Pauli operator is row-monomial. -/
theorem isRowMonomial_nQubitPauli (n : ℕ) (α : Fin n → Fin 4) :
    IsRowMonomial (nQubitPauli n α) := by
  intro k ℓ r hne
  have hfun : finFunctionFinEquiv.symm ℓ ≠ finFunctionFinEquiv.symm r :=
    fun h ↦ hne (finFunctionFinEquiv.symm.injective h)
  obtain ⟨m₀, hm₀⟩ := Function.ne_iff.mp hfun
  rcases isRowMonomial_pauliOp (α m₀) ((finFunctionFinEquiv.symm k) m₀)
      ((finFunctionFinEquiv.symm ℓ) m₀) ((finFunctionFinEquiv.symm r) m₀) hm₀ with h0 | h0
  · left
    rw [nQubitPauli_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ m₀) h0
  · right
    rw [nQubitPauli_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ m₀) h0

/-- $n$-qubit Pauli channel $\mathcal{E}(\rho) = \sum_{\alpha \in \{0,1,2,3\}^n} p(\alpha)\,
P_\alpha \rho P_\alpha^\dagger$. -/
def pauliChannel (n : ℕ) (p : (Fin n → Fin 4) → ℝ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ →ₗ[ℂ] Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.krausChannel fun α ↦ ((Real.sqrt (p α) : ℝ) : ℂ) • nQubitPauli n α

/-- Definitional expansion of `pauliChannel`. -/
theorem pauliChannel_def (n : ℕ) (p : (Fin n → Fin 4) → ℝ) :
    pauliChannel n p =
      Matrix.krausChannel fun α ↦ ((Real.sqrt (p α) : ℝ) : ℂ) • nQubitPauli n α := by
  unfold pauliChannel
  rfl

/-- Evaluation of `pauliChannel`. -/
@[simp, grind =]
theorem pauliChannel_apply (n : ℕ) (p : (Fin n → Fin 4) → ℝ)
    (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    pauliChannel n p ρ =
      Matrix.krausChannel (fun α ↦ ((Real.sqrt (p α) : ℝ) : ℂ) • nQubitPauli n α) ρ := by
  unfold pauliChannel
  rfl

/-- For any probability distribution `p` on $\{0, 1, 2, 3\}^n$, `pauliChannel n p` is a quantum
channel. -/
theorem isQuantumChannel_pauliChannel {n : ℕ} {p : (Fin n → Fin 4) → ℝ}
    (hp_nonneg : ∀ α, 0 ≤ p α) (hp_sum : ∑ α, p α = 1) :
    Matrix.IsQuantumChannel (pauliChannel n p) := by
  rw [pauliChannel_def]
  refine Matrix.isQuantumChannel_krausChannel ?_
  have hterm (α : Fin n → Fin 4) :
      (((Real.sqrt (p α) : ℝ) : ℂ) • nQubitPauli n α)ᴴ *
          (((Real.sqrt (p α) : ℝ) : ℂ) • nQubitPauli n α) =
        ((p α : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) := by
    rw [Matrix.conjTranspose_smul, (isHermitian_nQubitPauli n α).eq, Matrix.smul_mul,
      Matrix.mul_smul, nQubitPauli_mul_self, smul_smul, Complex.star_def, Complex.conj_ofReal,
      ofReal_sqrt_mul_self (hp_nonneg α)]
  simp_rw [hterm, ← Finset.sum_smul]
  have hsumC : ∑ α, ((p α : ℝ) : ℂ) = 1 := by
    exact_mod_cast hp_sum
  rw [hsumC, one_smul]

/-- Every effective POVM element of an $n$-qubit Pauli channel is diagonal in the computational
basis. -/
theorem isDiag_effectivePOVM_pauliChannel (n : ℕ) (p : (Fin n → Fin 4) → ℝ)
    (k : Fin (2 ^ n)) :
    Matrix.IsDiag (effectivePOVM (pauliChannel n p) k) := by
  rw [pauliChannel_def]
  exact isDiag_effectivePOVM_krausChannel_of_isRowMonomial _
    (fun α ↦ (isRowMonomial_nQubitPauli n α).smul _) k

/-- The coherence-response matrix of every $n$-qubit Pauli channel vanishes identically: $C = 0$.
-/
theorem coherenceMatrix_pauliChannel (n : ℕ) (p : (Fin n → Fin 4) → ℝ) :
    coherenceMatrix (pauliChannel n p) = 0 :=
  coherenceMatrix_eq_zero_of_isDiag_effectivePOVM (isDiag_effectivePOVM_pauliChannel n p)

/-- Every $n$-qubit Pauli channel obeys the classical assignment readout model $z = A x$ on all
density matrices. -/
theorem observedProb_pauliChannel {n : ℕ} {p : (Fin n → Fin 4) → ℝ}
    (hp_nonneg : ∀ α, 0 ≤ p α) (hp_sum : ∑ α, p α = 1)
    {ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hρ : ρ.IsDensityMatrix) :
    observedProb (pauliChannel n p) ρ = assignmentMatrix (pauliChannel n p) *ᵥ popVec ρ := by
  rw [observedProb_eq_assignment_add_coherence (isQuantumChannel_pauliChannel hp_nonneg hp_sum)
      hρ.isHermitian,
    coherenceMatrix_pauliChannel, Matrix.zero_mulVec, add_zero]

/-- Every $n$-qubit Pauli channel is unital: $\mathcal{E}(\mathbb{1}) = \mathbb{1}$. -/
theorem pauliChannel_one {n : ℕ} {p : (Fin n → Fin 4) → ℝ}
    (hp_nonneg : ∀ α, 0 ≤ p α) (hp_sum : ∑ α, p α = 1) :
    pauliChannel n p 1 = 1 := by
  rw [pauliChannel_apply, Matrix.krausChannel_apply]
  have hterm (α : Fin n → Fin 4) :
      (((Real.sqrt (p α) : ℝ) : ℂ) • nQubitPauli n α) *
          (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) *
          (((Real.sqrt (p α) : ℝ) : ℂ) • nQubitPauli n α)ᴴ =
        ((p α : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) := by
    rw [Matrix.mul_one, Matrix.conjTranspose_smul, (isHermitian_nQubitPauli n α).eq,
      Matrix.smul_mul, Matrix.mul_smul, nQubitPauli_mul_self, smul_smul, Complex.star_def,
      Complex.conj_ofReal, ofReal_sqrt_mul_self (hp_nonneg α)]
  simp_rw [hterm, ← Finset.sum_smul]
  have hsumC : ∑ α, ((p α : ℝ) : ℂ) = 1 := by
    exact_mod_cast hp_sum
  rw [hsumC, one_smul]

/-- For $0 < \gamma$, the single-qubit amplitude damping channel is not a Pauli channel. -/
theorem ampDampChannel_ne_pauliChannel {γ : ℝ} (hγ : 0 < γ)
    (p : (Fin 1 → Fin 4) → ℝ) (hp_nonneg : ∀ α, 0 ≤ p α) (hp_sum : ∑ α, p α = 1) :
    ampDampChannel γ ≠ pauliChannel 1 p := by
  intro h
  have h1 : ampDampChannel γ 1 = pauliChannel 1 p 1 := congrFun (congrArg DFunLike.coe h) 1
  rw [pauliChannel_one hp_nonneg hp_sum] at h1
  exact ampDampChannel_one_ne_one hγ h1

end PauliAndRowMonomial

end Papers.arxiv_2512_13949
