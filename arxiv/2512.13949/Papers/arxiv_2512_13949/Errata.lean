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

public import Papers.arxiv_2512_13949.Examples

/-!
# Source Discrepancy Counterexamples for `arXiv:2512.13949v2`

This module formalizes counterexamples on canonical `Matrix.IsQuantumChannel` and
`Matrix.IsDensityMatrix` carriers witnessing three formula discrepancies in the compiled source
`AndC_matrix.tex` (`arXiv:2512.13949v2`) under standard Lean
axioms, corresponding to `## Formalization Notes` in `Papers/arxiv_2512_13949/README.md`.

## Main declarations

- `Papers.arxiv_2512_13949.ampDampAdjointKraus`,
  `Papers.arxiv_2512_13949.erratum_eqFullError_cptp_not_unital`,
  `Papers.arxiv_2512_13949.erratum_eqFullError_unital_not_tp`,
  `Papers.arxiv_2512_13949.erratum_line90_effects_not_povm`: counterexamples to the Kraus
  normalization $\sum_a E_a E_a^\dagger = \mathbb{1}$ (Section 2.1, Eq. (4)) and POVM remark
  $P_m := E_m E_m^\dagger$ (following Eq. (6)), showing amplitude damping is CPTP yet non-unital
  and its adjoint Kraus family satisfies $\sum_a K_a K_a^\dagger = \mathbb{1}$ yet fails trace
  preservation on $\lvert 0 \rangle \langle 0 \rvert$.
- `Papers.arxiv_2512_13949.betaImFlipped`, `Papers.arxiv_2512_13949.coherenceMatrixNoTwo`,
  `Papers.arxiv_2512_13949.cyMinusSign`, `Papers.arxiv_2512_13949.rxPiHalf`,
  `Papers.arxiv_2512_13949.plusIState`, `Papers.arxiv_2512_13949.plusState`,
  `Papers.arxiv_2512_13949.erratum_betaIm_flip_refutes_master`,
  `Papers.arxiv_2512_13949.erratum_coherenceMatrix_noTwo_refutes_eqAxCy`: counterexamples to
  the flipped $\beta^{(I)}_{k,\ell r} = \mathrm{Im}\langle r \vert F_k \vert \ell \rangle$
  convention (Section 2.2, Eqs. (14)–(15)), the minus sign in `(C y)_k` (Section 3, Eq. (28)),
  and the omitted factor of `2` in `[C]_k` (Section 2.2, Eq. (21)).
- `Papers.arxiv_2512_13949.paperRotY_F0`, `Papers.arxiv_2512_13949.paperRotY_C`,
  `Papers.arxiv_2512_13949.paperRotY_z0`,
  `Papers.arxiv_2512_13949.erratum_rotY_sign_refutes_POVM_and_C`,
  `Papers.arxiv_2512_13949.erratum_rotY_pi_vanishes`: counterexamples to the sign-reversed
  $R_y(\theta)$ formulas (Section 4.3) and the claim $C \neq 0$ whenever $\theta \neq 0$
  (refuted at $\theta = \pi$).

## Source correspondence

Compiled source: `AndC_matrix.tex` (`arXiv:2512.13949v2`):

- Section 2.1 (Eq. (4) and POVM remark following Eq. (6)): `ampDampAdjointKraus`,
  `erratum_eqFullError_cptp_not_unital`, `erratum_eqFullError_unital_not_tp`,
  `erratum_line90_effects_not_povm`.
- Section 2.2 (Eqs. (14)–(15), Eq. (21)) & Section 3 (Eq. (28)): `betaImFlipped`,
  `coherenceMatrixNoTwo`, `cyMinusSign`, `rxPiHalf`, `plusIState`, `plusState`,
  `erratum_betaIm_flip_refutes_master`, `erratum_coherenceMatrix_noTwo_refutes_eqAxCy`.
- Section 4.3: `paperRotY_F0`, `paperRotY_C`, `paperRotY_z0`,
  `erratum_rotY_sign_refutes_POVM_and_C`, `erratum_rotY_pi_vanishes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_13949

open scoped ComplexOrder Matrix MatrixOrder

private lemma inv_ofReal_sqrt_two_mul_self :
    (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (1 / 2 : ℂ) := by
  have hr : (Real.sqrt 2 : ℝ)⁻¹ * (Real.sqrt 2 : ℝ)⁻¹ = (1 / 2 : ℝ) := by
    rw [← sq, inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hc := congrArg Complex.ofReal hr
  push_cast at hc
  exact hc

private lemma inv_ofReal_sqrt_two_sq :
    ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
  rw [sq, inv_ofReal_sqrt_two_mul_self]

private lemma ofReal_sqrt_half_mul_self :
    ((Real.sqrt (1 / 2 : ℝ) : ℝ) : ℂ) * ((Real.sqrt (1 / 2 : ℝ) : ℝ) : ℂ) = (1 / 2 : ℂ) := by
  have hr : Real.sqrt (1 / 2 : ℝ) * Real.sqrt (1 / 2) = 1 / 2 :=
    Real.mul_self_sqrt (by norm_num)
  have hc := congrArg Complex.ofReal hr
  push_cast at hc
  exact hc

private lemma isDensityMatrix_ketBra_zero :
    (ketBra 2 0 0).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff, ketBra_self_eq_stdBasisPOVM]
  refine ⟨Matrix.posSemidef_stdBasisPOVM 0, ?_⟩
  rw [← ketBra_self_eq_stdBasisPOVM, trace_ketBra]
  simp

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

section Erratum1KrausCondition

/-- Adjoint Kraus family `E_a^\dagger` for single-qubit amplitude damping at $\gamma = 1 / 2$,
satisfying the paper's unitality condition $\sum_a K_a K_a^\dagger = \mathbb{1}$ while failing
trace preservation. -/
def ampDampAdjointKraus (a : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  (ampDampKraus (1 / 2) a)ᴴ

/-- Definitional expansion of `ampDampAdjointKraus`. -/
theorem ampDampAdjointKraus_def :
    ampDampAdjointKraus = fun a : Fin 2 ↦ (ampDampKraus (1 / 2) a)ᴴ := by
  unfold ampDampAdjointKraus
  rfl

/-- Evaluation of `ampDampAdjointKraus`. -/
@[simp, grind =]
theorem ampDampAdjointKraus_apply (a : Fin 2) :
    ampDampAdjointKraus a = (ampDampKraus (1 / 2) a)ᴴ := by
  unfold ampDampAdjointKraus
  rfl

/-- **Erratum 1a** (`AndC_matrix.tex`, line 79, `\label{Eq: Full error channel}`): the amplitude
damping channel at $\gamma = 1 / 2$ is a genuine quantum channel (`Matrix.IsQuantumChannel`), yet
its Kraus operators satisfy $\sum_a E_a E_a^\dagger \neq \mathbb{1}$ (the `(0, 0)` entry equals
`3 / 2 ≠ 1`). -/
theorem erratum_eqFullError_cptp_not_unital :
    Matrix.IsQuantumChannel (ampDampChannel (1 / 2)) ∧
      ampDampChannel (1 / 2) = Matrix.krausChannel (ampDampKraus (1 / 2)) ∧
      (∑ a : Fin 2, ampDampKraus (1 / 2) a * (ampDampKraus (1 / 2) a)ᴴ) 0 0 = (3 / 2 : ℂ) ∧
      ∑ a : Fin 2, ampDampKraus (1 / 2) a * (ampDampKraus (1 / 2) a)ᴴ ≠ 1 := by
  have hqc : Matrix.IsQuantumChannel (ampDampChannel (1 / 2)) :=
    isQuantumChannel_ampDampChannel (by norm_num) (by norm_num)
  have hdef : ampDampChannel (1 / 2) = Matrix.krausChannel (ampDampKraus (1 / 2)) :=
    ampDampChannel_def (1 / 2)
  have hsum_00 :
      (∑ a : Fin 2, ampDampKraus (1 / 2) a * (ampDampKraus (1 / 2) a)ᴴ) 0 0 = (3 / 2 : ℂ) := by
    rw [Fin.sum_univ_two, ampDampKraus_zero, ampDampKraus_one]
    have hhalf : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
    simp only [hhalf, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, ketBra_conjTranspose,
      Complex.star_def, Complex.conj_ofReal, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul, ketBra_mul_ketBra, ↓reduceIte, zero_ne_one, one_ne_zero, smul_zero,
      add_zero, zero_add, smul_smul, ofReal_sqrt_half_mul_self, Matrix.add_apply,
      Matrix.smul_apply, ketBra_apply, smul_eq_mul, and_self, mul_one, mul_zero]
    norm_num
  have hne : ∑ a : Fin 2, ampDampKraus (1 / 2) a * (ampDampKraus (1 / 2) a)ᴴ ≠ 1 := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h
    rw [hsum_00, Matrix.one_apply_eq] at h00
    norm_num at h00
  exact ⟨hqc, hdef, hsum_00, hne⟩

/-- **Erratum 1b** (`AndC_matrix.tex`, line 79, `\label{Eq: Full error channel}`): the adjoint
Kraus family `ampDampAdjointKraus` satisfies the paper's normalization
$\sum_a K_a K_a^\dagger = \mathbb{1}$, yet its Kraus map increases the trace of the valid density
matrix $\lvert 0 \rangle \langle 0 \rvert$ from `1` to `3 / 2`, so it is neither trace-preserving
nor a quantum channel. -/
theorem erratum_eqFullError_unital_not_tp :
    ∑ a : Fin 2, ampDampAdjointKraus a * (ampDampAdjointKraus a)ᴴ = 1 ∧
      (ketBra 2 0 0).IsDensityMatrix ∧
      (Matrix.krausChannel ampDampAdjointKraus (ketBra 2 0 0)).trace = (3 / 2 : ℂ) ∧
      ¬ Matrix.IsTracePreservingMap (Matrix.krausChannel ampDampAdjointKraus) ∧
      ¬ Matrix.IsQuantumChannel (Matrix.krausChannel ampDampAdjointKraus) := by
  have hunital : ∑ a : Fin 2, ampDampAdjointKraus a * (ampDampAdjointKraus a)ᴴ = 1 := by
    simp only [ampDampAdjointKraus_apply, Matrix.conjTranspose_conjTranspose]
    exact ampDampKraus_tp (by norm_num) (by norm_num)
  have hdm := isDensityMatrix_ketBra_zero
  have htr : (Matrix.krausChannel ampDampAdjointKraus (ketBra 2 0 0)).trace = (3 / 2 : ℂ) := by
    rw [Matrix.krausChannel_apply, Fin.sum_univ_two, ampDampAdjointKraus_apply,
      ampDampAdjointKraus_apply, ampDampKraus_zero, ampDampKraus_one,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose]
    have hhalf : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
    simp only [hhalf, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, ketBra_conjTranspose,
      Complex.star_def, Complex.conj_ofReal, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul, ketBra_mul_ketBra, ↓reduceIte, zero_ne_one, one_ne_zero, smul_zero,
      add_zero, smul_smul, ofReal_sqrt_half_mul_self, Matrix.trace_add, Matrix.trace_smul,
      trace_ketBra, smul_eq_mul, mul_one]
    norm_num
  have hnot_tp : ¬ Matrix.IsTracePreservingMap (Matrix.krausChannel ampDampAdjointKraus) := by
    intro htp
    have h0 := Matrix.isTracePreservingMap_iff.mp htp (ketBra 2 0 0)
    rw [htr, hdm.trace] at h0
    norm_num at h0
  have hnot_qc : ¬ Matrix.IsQuantumChannel (Matrix.krausChannel ampDampAdjointKraus) :=
    fun hqc ↦ hnot_tp hqc.isTracePreservingMap
  exact ⟨hunital, hdm, htr, hnot_tp, hnot_qc⟩

/-- **Erratum 1c** (`AndC_matrix.tex`, line 90): for amplitude damping at $\gamma = 1 / 2$, the
correct Kraus effect family `a ↦ (E_a)ᴴ * E_a` is a valid POVM (`Matrix.IsPOVM`), whereas
`a ↦ E_a * (E_a)ᴴ` fails completeness and is not a POVM. -/
theorem erratum_line90_effects_not_povm :
    Matrix.IsPOVM (fun a : Fin 2 ↦ (ampDampKraus (1 / 2) a)ᴴ * ampDampKraus (1 / 2) a) ∧
      ¬ Matrix.IsPOVM (fun a : Fin 2 ↦ ampDampKraus (1 / 2) a * (ampDampKraus (1 / 2) a)ᴴ) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.isPOVM_iff]
    refine ⟨fun a ↦ ?_, ampDampKraus_tp (by norm_num) (by norm_num)⟩
    simpa [Matrix.conjTranspose_conjTranspose] using
      (Matrix.PosSemidef.one (n := Fin 2) (R := ℂ)).conjTranspose_mul_mul_same
        (ampDampKraus (1 / 2) a)
  · intro hpovm
    exact erratum_eqFullError_cptp_not_unital.2.2.2 (Matrix.isPOVM_iff.mp hpovm).2

end Erratum1KrausCondition

section Erratum2SignsAndFactor

/-- Paper's flipped off-diagonal imaginary POVM coefficient (`AndC_matrix.tex`, line 153):
$\beta^{\mathrm{flipped},(I)}_{k,\ell r} = \mathrm{Im}\langle r \vert F_k \vert \ell \rangle$,
which has opposite sign to $\mathrm{Im}\langle \ell \vert F_k \vert r \rangle$ when $F_k$ is
Hermitian. -/
def betaImFlipped {N : ℕ}
    (Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ)
    (k ℓ r : Fin N) : ℝ :=
  (effectivePOVM Φ k r ℓ).im

/-- Definitional expansion of `betaImFlipped`. -/
theorem betaImFlipped_def {N : ℕ}
    (Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ)
    (k ℓ r : Fin N) :
    betaImFlipped Φ k ℓ r = (effectivePOVM Φ k r ℓ).im := by
  unfold betaImFlipped
  rfl

/-- Entrywise evaluation of `betaImFlipped`. -/
@[simp, grind =]
theorem betaImFlipped_apply {N : ℕ}
    (Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ)
    (k ℓ r : Fin N) :
    betaImFlipped Φ k ℓ r = (effectivePOVM Φ k r ℓ).im := by
  unfold betaImFlipped
  rfl

/-- Paper's coherence-response matrix omitting the factor of `2` in `[C]_k` (`AndC_matrix.tex`,
lines 186–188). -/
def coherenceMatrixNoTwo {N : ℕ}
    (Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin (N * (N - 1))) ℝ :=
  Matrix.of fun k j ↦
    let idx := (cohIdxEquiv N).symm j
    if idx.2 = 0 then betaRe Φ k idx.1.1.1 idx.1.1.2
    else betaIm Φ k idx.1.1.1 idx.1.1.2

/-- Definitional expansion of `coherenceMatrixNoTwo`. -/
theorem coherenceMatrixNoTwo_def {N : ℕ}
    (Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ) :
    coherenceMatrixNoTwo Φ = Matrix.of fun k j ↦
      let idx := (cohIdxEquiv N).symm j
      if idx.2 = 0 then betaRe Φ k idx.1.1.1 idx.1.1.2
      else betaIm Φ k idx.1.1.1 idx.1.1.2 := by
  unfold coherenceMatrixNoTwo
  rfl

/-- Entrywise evaluation of `coherenceMatrixNoTwo` at an encoded `CohIdx`. -/
@[simp, grind =]
theorem coherenceMatrixNoTwo_apply_cohIdxEquiv {N : ℕ}
    (Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ)
    (k : Fin N) (p : UpperPair N) (t : Fin 2) :
    coherenceMatrixNoTwo Φ k (cohIdxEquiv N (p, t)) =
      if t = 0 then betaRe Φ k p.1.1 p.1.2 else betaIm Φ k p.1.1 p.1.2 := by
  simp [coherenceMatrixNoTwo]

/-- Paper's Section 3 expression for $(C y)_k$ with a minus sign before $2\beta^{(I)}_{k,\ell r}$
(`AndC_matrix.tex`, line 235). -/
def cyMinusSign {N : ℕ}
    (Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ)
    (ρ : Matrix (Fin N) (Fin N) ℂ) (k : Fin N) : ℝ :=
  ∑ p : UpperPair N,
    (2 * betaRe Φ k p.1.1 p.1.2 * cohRe ρ p.1.1 p.1.2 -
      2 * betaIm Φ k p.1.1 p.1.2 * cohIm ρ p.1.1 p.1.2)

/-- Definitional expansion of `cyMinusSign`. -/
theorem cyMinusSign_def {N : ℕ}
    (Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ)
    (ρ : Matrix (Fin N) (Fin N) ℂ) (k : Fin N) :
    cyMinusSign Φ ρ k = ∑ p : UpperPair N,
      (2 * betaRe Φ k p.1.1 p.1.2 * cohRe ρ p.1.1 p.1.2 -
        2 * betaIm Φ k p.1.1 p.1.2 * cohIm ρ p.1.1 p.1.2) := by
  unfold cyMinusSign
  rfl

/-- Evaluation of `cyMinusSign`. -/
@[simp, grind =]
theorem cyMinusSign_apply {N : ℕ}
    (Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ)
    (ρ : Matrix (Fin N) (Fin N) ℂ) (k : Fin N) :
    cyMinusSign Φ ρ k = ∑ p : UpperPair N,
      (2 * betaRe Φ k p.1.1 p.1.2 * cohRe ρ p.1.1 p.1.2 -
        2 * betaIm Φ k p.1.1 p.1.2 * cohIm ρ p.1.1 p.1.2) := by
  unfold cyMinusSign
  rfl

/-- Unitary matrix $R_x(\pi / 2) = \tfrac{1}{\sqrt{2}} \begin{pmatrix} 1 & -i \\ -i & 1
\end{pmatrix}$. -/
def rxPiHalf : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = j then ((1 / Real.sqrt 2 : ℝ) : ℂ) else -Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ)

/-- Definitional expansion of `rxPiHalf`. -/
theorem rxPiHalf_def :
    rxPiHalf = Matrix.of fun i j : Fin 2 ↦
      if i = j then ((1 / Real.sqrt 2 : ℝ) : ℂ)
      else -Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
  unfold rxPiHalf
  rfl

/-- Entrywise evaluation of `rxPiHalf`. -/
@[simp, grind =]
theorem rxPiHalf_apply (i j : Fin 2) :
    rxPiHalf i j =
      if i = j then ((1 / Real.sqrt 2 : ℝ) : ℂ)
      else -Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
  unfold rxPiHalf
  rfl

/-- `rxPiHalf` belongs to the unitary group $U(2)$. -/
theorem rxPiHalf_mem_unitaryGroup : rxPiHalf ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Matrix.conjTranspose_apply]
  fin_cases i <;> fin_cases j <;> simp
  · ring_nf; rw [inv_ofReal_sqrt_two_sq, Complex.I_sq]; norm_num
  · ring
  · ring
  · ring_nf; rw [inv_ofReal_sqrt_two_sq, Complex.I_sq]; norm_num

/-- The conjugation channel induced by `rxPiHalf` is a quantum channel. -/
theorem isQuantumChannel_rxPiHalf :
    Matrix.IsQuantumChannel (Matrix.unitaryChannel rxPiHalf) :=
  Matrix.isQuantumChannel_unitaryChannel_of_mem_unitaryGroup rxPiHalf_mem_unitaryGroup

/-- Pure state $\lvert +i \rangle \langle +i \rvert = \tfrac{1}{2} \begin{pmatrix} 1 & -i \\
i & 1 \end{pmatrix}$. -/
def plusIState : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = j then (1 / 2 : ℂ)
    else if i = 0 then (-Complex.I / 2 : ℂ)
    else (Complex.I / 2 : ℂ)

/-- Definitional expansion of `plusIState`. -/
theorem plusIState_def :
    plusIState = Matrix.of fun i j : Fin 2 ↦
      if i = j then (1 / 2 : ℂ)
      else if i = 0 then (-Complex.I / 2 : ℂ)
      else (Complex.I / 2 : ℂ) := by
  unfold plusIState
  rfl

/-- Entrywise evaluation of `plusIState`. -/
@[simp, grind =]
theorem plusIState_apply (i j : Fin 2) :
    plusIState i j =
      if i = j then (1 / 2 : ℂ)
      else if i = 0 then (-Complex.I / 2 : ℂ)
      else (Complex.I / 2 : ℂ) := by
  unfold plusIState
  rfl

/-- `plusIState` is a valid density matrix. -/
theorem isDensityMatrix_plusIState : plusIState.IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  let v : Fin 2 → ℂ := fun i ↦
    if i = 0 then ((1 / Real.sqrt 2 : ℝ) : ℂ) else Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ)
  have heq : plusIState = Matrix.vecMulVec v (star v) := by
    ext i j
    simp only [Matrix.vecMulVec_apply, Pi.star_apply, v]
    fin_cases i <;> fin_cases j <;> simp [inv_ofReal_sqrt_two_mul_self]
    · ring_nf; rw [inv_ofReal_sqrt_two_sq]; ring
    · ring_nf; rw [inv_ofReal_sqrt_two_sq]
    · ring_nf; rw [inv_ofReal_sqrt_two_sq, Complex.I_sq]; norm_num
  refine ⟨?_, ?_⟩
  · rw [heq]
    exact Matrix.posSemidef_vecMulVec_self_star v
  · rw [Matrix.trace, Fin.sum_univ_two]
    simp only [Matrix.diag_apply, plusIState_apply, ↓reduceIte]
    norm_num

/-- Pure state $\lvert + \rangle \langle + \rvert = \tfrac{1}{2} \begin{pmatrix} 1 & 1 \\
1 & 1 \end{pmatrix}$. -/
def plusState : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun _ _ : Fin 2 ↦ (1 / 2 : ℂ)

/-- Definitional expansion of `plusState`. -/
theorem plusState_def :
    plusState = Matrix.of fun _ _ : Fin 2 ↦ (1 / 2 : ℂ) := by
  unfold plusState
  rfl

/-- Entrywise evaluation of `plusState`. -/
@[simp, grind =]
theorem plusState_apply (i j : Fin 2) : plusState i j = (1 / 2 : ℂ) := by
  unfold plusState
  rfl

/-- `plusState` is a valid density matrix. -/
theorem isDensityMatrix_plusState : plusState.IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  let v : Fin 2 → ℂ := fun _ ↦ ((1 / Real.sqrt 2 : ℝ) : ℂ)
  have heq : plusState = Matrix.vecMulVec v (star v) := by
    ext i j
    simp only [Matrix.vecMulVec_apply, Pi.star_apply, v]
    fin_cases i <;> fin_cases j <;> simp [inv_ofReal_sqrt_two_mul_self]
  refine ⟨?_, ?_⟩
  · rw [heq]
    exact Matrix.posSemidef_vecMulVec_self_star v
  · rw [Matrix.trace, Fin.sum_univ_two]
    simp only [Matrix.diag_apply, plusState_apply]
    norm_num

private lemma effectivePOVM_rxPiHalf_zero :
    effectivePOVM (Matrix.unitaryChannel rxPiHalf) 0 = plusIState := by
  rw [effectivePOVM_unitaryChannel]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, ketBra_apply]
  fin_cases i <;> fin_cases j <;> simp [inv_ofReal_sqrt_two_mul_self]
  · ring_nf; rw [inv_ofReal_sqrt_two_sq]; ring
  · ring_nf; rw [inv_ofReal_sqrt_two_sq]
  · ring_nf; rw [inv_ofReal_sqrt_two_sq, Complex.I_sq]; norm_num

/-- **Erratum 2a** (`AndC_matrix.tex`, Sec. 2.2 lines 152–155 & Sec. 3 line 235): on the
unitary quantum channel `Matrix.unitaryChannel rxPiHalf` and density matrix `plusIState`, the
true outcome probability is `observedProb = 1`, whereas replacing `betaIm` by `betaImFlipped` in
the master equation evaluates to `0 ≠ 1`, and likewise using `cyMinusSign` (`- 2 * betaIm`)
evaluates to `0 ≠ 1`. -/
theorem erratum_betaIm_flip_refutes_master :
    Matrix.IsQuantumChannel (Matrix.unitaryChannel rxPiHalf) ∧
      plusIState.IsDensityMatrix ∧
      observedProb (Matrix.unitaryChannel rxPiHalf) plusIState 0 = 1 ∧
      (∑ ℓ : Fin 2,
          alphaCoeff (Matrix.unitaryChannel rxPiHalf) 0 ℓ * popVec plusIState ℓ +
        2 * ∑ p : UpperPair 2,
          (betaRe (Matrix.unitaryChannel rxPiHalf) 0 p.1.1 p.1.2 *
              cohRe plusIState p.1.1 p.1.2 +
            betaImFlipped (Matrix.unitaryChannel rxPiHalf) 0 p.1.1 p.1.2 *
              cohIm plusIState p.1.1 p.1.2)) = 0 ∧
      ((assignmentMatrix (Matrix.unitaryChannel rxPiHalf) *ᵥ popVec plusIState) 0 +
        cyMinusSign (Matrix.unitaryChannel rxPiHalf) plusIState 0) = 0 ∧
      observedProb (Matrix.unitaryChannel rxPiHalf) plusIState 0 ≠
        (∑ ℓ : Fin 2,
            alphaCoeff (Matrix.unitaryChannel rxPiHalf) 0 ℓ * popVec plusIState ℓ +
          2 * ∑ p : UpperPair 2,
            (betaRe (Matrix.unitaryChannel rxPiHalf) 0 p.1.1 p.1.2 *
                cohRe plusIState p.1.1 p.1.2 +
              betaImFlipped (Matrix.unitaryChannel rxPiHalf) 0 p.1.1 p.1.2 *
                cohIm plusIState p.1.1 p.1.2)) ∧
      observedProb (Matrix.unitaryChannel rxPiHalf) plusIState 0 ≠
        ((assignmentMatrix (Matrix.unitaryChannel rxPiHalf) *ᵥ popVec plusIState) 0 +
          cyMinusSign (Matrix.unitaryChannel rxPiHalf) plusIState 0) := by
  have hqc := isQuantumChannel_rxPiHalf
  have hdm := isDensityMatrix_plusIState
  have hobs : observedProb (Matrix.unitaryChannel rxPiHalf) plusIState 0 = 1 := by
    rw [observedProb_eq_re_trace_effectivePOVM, effectivePOVM_rxPiHalf_zero, Matrix.trace,
      Fin.sum_univ_two]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, plusIState_apply,
      ↓reduceIte, zero_ne_one, one_ne_zero]
    norm_num
  have hflip :
      (∑ ℓ : Fin 2,
          alphaCoeff (Matrix.unitaryChannel rxPiHalf) 0 ℓ * popVec plusIState ℓ +
        2 * ∑ p : UpperPair 2,
          (betaRe (Matrix.unitaryChannel rxPiHalf) 0 p.1.1 p.1.2 *
              cohRe plusIState p.1.1 p.1.2 +
            betaImFlipped (Matrix.unitaryChannel rxPiHalf) 0 p.1.1 p.1.2 *
              cohIm plusIState p.1.1 p.1.2)) = 0 := by
    rw [Fin.sum_univ_two, sum_upperPair_two]
    simp only [alphaCoeff_apply, betaRe_apply, betaImFlipped_apply, popVec_apply, cohRe_apply,
      cohIm_apply, effectivePOVM_rxPiHalf_zero, plusIState_apply, ↓reduceIte, zero_ne_one,
      one_ne_zero]
    norm_num
  have hminus :
      ((assignmentMatrix (Matrix.unitaryChannel rxPiHalf) *ᵥ popVec plusIState) 0 +
        cyMinusSign (Matrix.unitaryChannel rxPiHalf) plusIState 0) = 0 := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, cyMinusSign_apply, sum_upperPair_two]
    simp only [assignmentMatrix_apply, alphaCoeff_apply, betaRe_apply, betaIm_apply, popVec_apply,
      cohRe_apply, cohIm_apply, effectivePOVM_rxPiHalf_zero, plusIState_apply, ↓reduceIte,
      zero_ne_one]
    norm_num
  have hne_flip :
      observedProb (Matrix.unitaryChannel rxPiHalf) plusIState 0 ≠
        (∑ ℓ : Fin 2,
            alphaCoeff (Matrix.unitaryChannel rxPiHalf) 0 ℓ * popVec plusIState ℓ +
          2 * ∑ p : UpperPair 2,
            (betaRe (Matrix.unitaryChannel rxPiHalf) 0 p.1.1 p.1.2 *
                cohRe plusIState p.1.1 p.1.2 +
              betaImFlipped (Matrix.unitaryChannel rxPiHalf) 0 p.1.1 p.1.2 *
                cohIm plusIState p.1.1 p.1.2)) := by
    rw [hobs, hflip]
    norm_num
  have hne_minus :
      observedProb (Matrix.unitaryChannel rxPiHalf) plusIState 0 ≠
        ((assignmentMatrix (Matrix.unitaryChannel rxPiHalf) *ᵥ popVec plusIState) 0 +
          cyMinusSign (Matrix.unitaryChannel rxPiHalf) plusIState 0) := by
    rw [hobs, hminus]
    norm_num
  exact ⟨hqc, hdm, hobs, hflip, hminus, hne_flip, hne_minus⟩

private lemma cos_pi_div_four_sq : Real.cos (Real.pi / 2 / 2) ^ 2 = (1 / 2 : ℝ) := by
  have h4 : Real.pi / 2 / 2 = Real.pi / 4 := by ring
  rw [h4, Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private lemma sin_pi_div_four_sq : Real.sin (Real.pi / 2 / 2) ^ 2 = (1 / 2 : ℝ) := by
  have h4 : Real.pi / 2 / 2 = Real.pi / 4 := by ring
  rw [h4, Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- **Erratum 2b** (`AndC_matrix.tex`, Sec. 2.2 lines 185–189): omitting the factor of `2` in
`coherenceMatrixNoTwo` breaks the master relation `z = A x + C y` on
`Matrix.unitaryChannel (rotY (Real.pi / 2))` and `plusState`: entry `0` of
`A *ᵥ x + coherenceMatrixNoTwo *ᵥ y` equals `1 / 4 ≠ 0 = observedProb Φ ρ 0`. -/
theorem erratum_coherenceMatrix_noTwo_refutes_eqAxCy :
    Matrix.IsQuantumChannel (Matrix.unitaryChannel (rotY (Real.pi / 2))) ∧
      plusState.IsDensityMatrix ∧
      (assignmentMatrix (Matrix.unitaryChannel (rotY (Real.pi / 2))) *ᵥ popVec plusState +
        coherenceMatrixNoTwo (Matrix.unitaryChannel (rotY (Real.pi / 2))) *ᵥ
          cohVec plusState) 0 = 1 / 4 ∧
      observedProb (Matrix.unitaryChannel (rotY (Real.pi / 2))) plusState 0 = 0 ∧
      assignmentMatrix (Matrix.unitaryChannel (rotY (Real.pi / 2))) *ᵥ popVec plusState +
        coherenceMatrixNoTwo (Matrix.unitaryChannel (rotY (Real.pi / 2))) *ᵥ
          cohVec plusState ≠
        observedProb (Matrix.unitaryChannel (rotY (Real.pi / 2))) plusState := by
  have hqc := isQuantumChannel_rotY (Real.pi / 2)
  have hdm := isDensityMatrix_plusState
  have hlhs :
      (assignmentMatrix (Matrix.unitaryChannel (rotY (Real.pi / 2))) *ᵥ popVec plusState +
        coherenceMatrixNoTwo (Matrix.unitaryChannel (rotY (Real.pi / 2))) *ᵥ
          cohVec plusState) 0 = 1 / 4 := by
    rw [Pi.add_apply, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Fin.sum_univ_two,
      ← Equiv.sum_comp (cohIdxEquiv 2), Fintype.sum_prod_type, sum_upperPair_two,
      Fin.sum_univ_two]
    simp only [assignmentMatrix_rotY, Matrix.of_apply, ↓reduceIte, zero_ne_one,
      coherenceMatrixNoTwo_apply_cohIdxEquiv, cohVec_cohIdxEquiv, betaRe_apply, betaIm_apply,
      effectivePOVM_rotY_zero, popVec_apply, cohRe_apply, cohIm_apply, plusState_apply,
      cos_pi_div_four_sq, sin_pi_div_four_sq, Real.sin_pi_div_two]
    norm_num
  have hrhs : observedProb (Matrix.unitaryChannel (rotY (Real.pi / 2))) plusState 0 = 0 := by
    rw [observedProb_rotY_zero (Real.pi / 2) hdm.isHermitian]
    simp only [popVec_apply, cohRe_apply, plusState_apply, cos_pi_div_four_sq, sin_pi_div_four_sq,
      Real.sin_pi_div_two]
    norm_num
  have hne :
      assignmentMatrix (Matrix.unitaryChannel (rotY (Real.pi / 2))) *ᵥ popVec plusState +
        coherenceMatrixNoTwo (Matrix.unitaryChannel (rotY (Real.pi / 2))) *ᵥ
          cohVec plusState ≠
        observedProb (Matrix.unitaryChannel (rotY (Real.pi / 2))) plusState := by
    intro h
    have h0 := congrFun h 0
    rw [hlhs, hrhs] at h0
    norm_num at h0
  exact ⟨hqc, hdm, hlhs, hrhs, hne⟩

end Erratum2SignsAndFactor

section Erratum3RotYSignAndVanishing

/-- Paper's Section 4.3 expression for $F_0$ (`AndC_matrix.tex`, lines 322–326), which reverses
the sign of the off-diagonal $\tfrac{1}{2}\sin\theta$ entries relative to
$R_y(\theta)^\dagger \lvert 0 \rangle \langle 0 \rvert R_y(\theta)$. -/
def paperRotY_F0 (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then
      if j = 0 then ((Real.cos (θ / 2) ^ 2 : ℝ) : ℂ) else ((1 / 2 * Real.sin θ : ℝ) : ℂ)
    else
      if j = 0 then ((1 / 2 * Real.sin θ : ℝ) : ℂ) else ((Real.sin (θ / 2) ^ 2 : ℝ) : ℂ)

/-- Definitional expansion of `paperRotY_F0`. -/
theorem paperRotY_F0_def (θ : ℝ) :
    paperRotY_F0 θ = Matrix.of fun i j : Fin 2 ↦
      if i = 0 then
        if j = 0 then ((Real.cos (θ / 2) ^ 2 : ℝ) : ℂ) else ((1 / 2 * Real.sin θ : ℝ) : ℂ)
      else
        if j = 0 then ((1 / 2 * Real.sin θ : ℝ) : ℂ) else ((Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) := by
  unfold paperRotY_F0
  rfl

/-- Entrywise evaluation of `paperRotY_F0`. -/
@[simp, grind =]
theorem paperRotY_F0_apply (θ : ℝ) (i j : Fin 2) :
    paperRotY_F0 θ i j =
      if i = 0 then
        if j = 0 then ((Real.cos (θ / 2) ^ 2 : ℝ) : ℂ) else ((1 / 2 * Real.sin θ : ℝ) : ℂ)
      else
        if j = 0 then ((1 / 2 * Real.sin θ : ℝ) : ℂ) else ((Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) := by
  unfold paperRotY_F0
  rfl

/-- Paper's Section 4.3 expression for the coherence-response matrix $C$ (`AndC_matrix.tex`,
lines 358–360), with signs reversed relative to `coherenceMatrix (Matrix.unitaryChannel (rotY θ))`.
-/
def paperRotY_C (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun k j : Fin 2 ↦
    if j = 0 then (if k = 0 then Real.sin θ else -Real.sin θ) else 0

/-- Definitional expansion of `paperRotY_C`. -/
theorem paperRotY_C_def (θ : ℝ) :
    paperRotY_C θ = Matrix.of fun k j : Fin 2 ↦
      if j = 0 then (if k = 0 then Real.sin θ else -Real.sin θ) else 0 := by
  unfold paperRotY_C
  rfl

/-- Entrywise evaluation of `paperRotY_C`. -/
@[simp, grind =]
theorem paperRotY_C_apply (θ : ℝ) (k j : Fin 2) :
    paperRotY_C θ k j = if j = 0 then (if k = 0 then Real.sin θ else -Real.sin θ) else 0 := by
  unfold paperRotY_C
  rfl

/-- Paper's Section 4.3 formula for $z_0$ (`AndC_matrix.tex`, line 344), with `+\sin\theta\,
c^{(R)}_{01}` instead of `-\sin\theta\, c^{(R)}_{01}`. -/
def paperRotY_z0 (θ : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  Real.cos (θ / 2) ^ 2 * popVec ρ 0 + Real.sin (θ / 2) ^ 2 * popVec ρ 1 +
    Real.sin θ * cohRe ρ 0 1

/-- Definitional expansion of `paperRotY_z0`. -/
theorem paperRotY_z0_def (θ : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    paperRotY_z0 θ ρ =
      Real.cos (θ / 2) ^ 2 * popVec ρ 0 + Real.sin (θ / 2) ^ 2 * popVec ρ 1 +
        Real.sin θ * cohRe ρ 0 1 := by
  unfold paperRotY_z0
  rfl

/-- Evaluation of `paperRotY_z0`. -/
@[simp, grind =]
theorem paperRotY_z0_apply (θ : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    paperRotY_z0 θ ρ =
      Real.cos (θ / 2) ^ 2 * popVec ρ 0 + Real.sin (θ / 2) ^ 2 * popVec ρ 1 +
        Real.sin θ * cohRe ρ 0 1 := by
  unfold paperRotY_z0
  rfl

/-- **Erratum 3a** (`AndC_matrix.tex`, Sec. 4.3 lines 322–360): at $\theta = \pi / 2$ and
$\rho = \lvert + \rangle \langle + \rvert$, the paper's sign-reversed $F_0$, $C$, and $z_0$
all fail: `effectivePOVM ≠ paperRotY_F0`, `coherenceMatrix ≠ paperRotY_C`, and
`observedProb = 0 ≠ 1 = paperRotY_z0`. -/
theorem erratum_rotY_sign_refutes_POVM_and_C :
    Matrix.IsQuantumChannel (Matrix.unitaryChannel (rotY (Real.pi / 2))) ∧
      plusState.IsDensityMatrix ∧
      effectivePOVM (Matrix.unitaryChannel (rotY (Real.pi / 2))) 0 ≠
        paperRotY_F0 (Real.pi / 2) ∧
      coherenceMatrix (Matrix.unitaryChannel (rotY (Real.pi / 2))) ≠
        paperRotY_C (Real.pi / 2) ∧
      observedProb (Matrix.unitaryChannel (rotY (Real.pi / 2))) plusState 0 = 0 ∧
      paperRotY_z0 (Real.pi / 2) plusState = 1 ∧
      observedProb (Matrix.unitaryChannel (rotY (Real.pi / 2))) plusState 0 ≠
        paperRotY_z0 (Real.pi / 2) plusState := by
  have hqc := isQuantumChannel_rotY (Real.pi / 2)
  have hdm := isDensityMatrix_plusState
  have hF0 :
      effectivePOVM (Matrix.unitaryChannel (rotY (Real.pi / 2))) 0 ≠
        paperRotY_F0 (Real.pi / 2) := by
    intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) h
    rw [effectivePOVM_rotY_zero, paperRotY_F0_apply] at h01
    simp only [Matrix.of_apply, ↓reduceIte, one_ne_zero, Real.sin_pi_div_two, mul_one] at h01
    norm_num at h01
  have hC :
      coherenceMatrix (Matrix.unitaryChannel (rotY (Real.pi / 2))) ≠
        paperRotY_C (Real.pi / 2) := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    rw [coherenceMatrix_rotY, paperRotY_C_apply] at h00
    simp only [Matrix.of_apply, ↓reduceIte, Real.sin_pi_div_two] at h00
    norm_num at h00
  have hz0 : observedProb (Matrix.unitaryChannel (rotY (Real.pi / 2))) plusState 0 = 0 := by
    rw [observedProb_rotY_zero (Real.pi / 2) hdm.isHermitian]
    simp only [popVec_apply, cohRe_apply, plusState_apply, cos_pi_div_four_sq, sin_pi_div_four_sq,
      Real.sin_pi_div_two]
    norm_num
  have hpz0 : paperRotY_z0 (Real.pi / 2) plusState = 1 := by
    simp only [paperRotY_z0_apply, popVec_apply, cohRe_apply, plusState_apply, cos_pi_div_four_sq,
      sin_pi_div_four_sq, Real.sin_pi_div_two]
    norm_num
  have hz_ne :
      observedProb (Matrix.unitaryChannel (rotY (Real.pi / 2))) plusState 0 ≠
        paperRotY_z0 (Real.pi / 2) plusState := by
    rw [hz0, hpz0]
    norm_num
  exact ⟨hqc, hdm, hF0, hC, hz0, hpz0, hz_ne⟩

/-- **Erratum 3b** (`AndC_matrix.tex`, Sec. 4.3 line 362): refutation of the claim that
$\theta \neq 0 \implies C \neq 0$. At $\theta = \pi \neq 0$, $R_y(\pi) \neq \mathbb{1}$ defines
a genuine unitary quantum channel, yet its coherence-response matrix vanishes identically
(`C = 0`). -/
theorem erratum_rotY_pi_vanishes :
    Real.pi ≠ 0 ∧
      Matrix.IsQuantumChannel (Matrix.unitaryChannel (rotY Real.pi)) ∧
      rotY Real.pi ≠ 1 ∧
      coherenceMatrix (Matrix.unitaryChannel (rotY Real.pi)) = 0 :=
  ⟨Real.pi_ne_zero, isQuantumChannel_rotY Real.pi, rotY_pi_ne_one, coherenceMatrix_rotY_pi⟩

end Erratum3RotYSignAndVanishing

end Papers.arxiv_2512_13949
