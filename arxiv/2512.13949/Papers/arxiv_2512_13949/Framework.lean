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

public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Papers.arxiv_2512_13949.Basic

/-!
# General Coherence-Response Framework and Classicality Equivalence

This module formalizes Sections 2.1–2.3, Section 3, and Appendix A of Zachariah Malik,
Quinn Langfitt, and Zain Saleem, *Coherence Response in Noisy Quantum Measurements*
(`arXiv:2512.13949v2`).

## Main declarations

- `Papers.arxiv_2512_13949.isDensityMatrix_postCircuit`,
  `Papers.arxiv_2512_13949.exists_kraus_of_isQuantumChannel`,
  `Papers.arxiv_2512_13949.effectivePOVM_krausChannel`,
  `Papers.arxiv_2512_13949.isPOVM_effectivePOVM`,
  `Papers.arxiv_2512_13949.observedProb_eq_re_trace_effectivePOVM`,
  `Papers.arxiv_2512_13949.trace_effectivePOVM_mul_eq_ofReal_observedProb`,
  `Papers.arxiv_2512_13949.trace_stdBasisPOVM_mul_eq_ofReal_observedProb`,
  `Papers.arxiv_2512_13949.observedProb_nonneg`,
  `Papers.arxiv_2512_13949.sum_observedProb_eq_one`: Heisenberg-picture POVM formulation,
  Kraus representation, real-valuedness of Born-rule traces, and discrete probability measure
  properties.
- `Papers.arxiv_2512_13949.hermitian_decomp`,
  `Papers.arxiv_2512_13949.matrix_offDiag_decomp`: decompositions of Hermitian matrices in
  the computational-basis operator basis.
- `Papers.arxiv_2512_13949.assignmentMatrix_mem_colStochastic`,
  `Papers.arxiv_2512_13949.sum_betaCoeff_eq_zero`,
  `Papers.arxiv_2512_13949.sum_coherenceMatrix_col_eq_zero`: column-stochasticity of $A$ and
  zero column sums of $C$.
- `Papers.arxiv_2512_13949.observedProb_eq_master`,
  `Papers.arxiv_2512_13949.observedProb_eq_assignment_add_coherence`: the component master
  equation and matrix-vector law $z = A x + C y$.
- `Papers.arxiv_2512_13949.opKernel_krausChannel`,
  `Papers.arxiv_2512_13949.betaCoeff_eq_opKernel`,
  `Papers.arxiv_2512_13949.observedProb_eq_opKernel`,
  `Papers.arxiv_2512_13949.observedProb_ofReal_eq_opKernel`,
  `Papers.arxiv_2512_13949.classicality_tfae`,
  `Papers.arxiv_2512_13949.classicality_iff_depends_only_on_popVec`: operator-valued kernel
  representation and classicality equivalences characterizing classical assignment readout
  ($C = 0$).

## Source correspondence

Compiled source: `AndC_matrix.tex` (`arXiv:2512.13949v2`):

- Section 2.1 (Eqs. (4), (7), (9)):
  `isDensityMatrix_postCircuit`, `exists_kraus_of_isQuantumChannel`,
  `effectivePOVM_krausChannel`, `isPOVM_effectivePOVM`,
  `observedProb_eq_re_trace_effectivePOVM`, `trace_effectivePOVM_mul_eq_ofReal_observedProb`,
  `trace_stdBasisPOVM_mul_eq_ofReal_observedProb`, `observedProb_nonneg`,
  `sum_observedProb_eq_one`.
- Section 2.2 & Appendix A (Eqs. (11), (12), (16), (19)):
  `hermitian_decomp`, `assignmentMatrix_mem_colStochastic`, `sum_betaCoeff_eq_zero`,
  `observedProb_eq_master`, `observedProb_eq_assignment_add_coherence`.
- Section 2.3 & Section 3 (Eqs. (23), (27)):
  `opKernel_krausChannel`, `betaCoeff_eq_opKernel`, `observedProb_eq_opKernel`,
  `observedProb_ofReal_eq_opKernel`, `classicality_tfae`,
  `classicality_iff_depends_only_on_popVec`, `assignmentMatrix_entry_eq_observedProb_ketBra`.

## Formalization notes

- Section 2.1 (Eq. (4)) writes $\sum_a E_a E_a^\dagger = \mathbb{1}$ where trace preservation
  requires $\sum_a E_a^\dagger E_a = \mathbb{1}$; we adopt the trace-preserving convention
  $\sum_a E_a^\dagger E_a = \mathbb{1}$ matching `Matrix.IsQuantumChannel` and Section 4.2.
- In Section 2.2 (Eqs. (14)–(15), Eq. (21)), the conventions for $\beta^{(I)}$ and `[C]_k`
  are aligned in `Basic.lean` so that Eq. (19) and $z = A x + C y$ hold
  consistently; see `Papers/arxiv_2512_13949/Errata.lean` and the `## Formalization Notes`
  section of `Papers/arxiv_2512_13949/README.md` for details and counterexamples.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_13949

open scoped ComplexOrder Matrix MatrixOrder

section HeisenbergPOVM

variable {N : ℕ}

/-- Unitary circuit evolution $\tilde{\rho} = U \rho U^\dagger$ maps density matrices to density
matrices. -/
theorem isDensityMatrix_postCircuit {U ρ : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) (hρ : ρ.IsDensityMatrix) :
    (Matrix.unitaryChannel U ρ).IsDensityMatrix :=
  (Matrix.isQuantumChannel_unitaryChannel_of_mem_unitaryGroup hU).isDensityMatrix hρ

/-- Effective POVM element of a Kraus channel $\mathcal{E}(\rho) = \sum_a E_a \rho E_a^\dagger$
is $F_k = \sum_a E_a^\dagger \lvert k \rangle \langle k \rvert E_a$. -/
theorem effectivePOVM_krausChannel {ι : Type*} [Fintype ι]
    (K : ι → Matrix (Fin N) (Fin N) ℂ) (k : Fin N) :
    effectivePOVM (Matrix.krausChannel K) k = ∑ a, (K a)ᴴ * ketBra N k k * K a := by
  rw [effectivePOVM_def, Matrix.adjointMap_krausChannel, ketBra_self_eq_stdBasisPOVM]

/-- Effective POVM element of a unitary channel $X \mapsto U X U^\dagger$ is
$F_k = U^\dagger \lvert k \rangle \langle k \rvert U$. -/
theorem effectivePOVM_unitaryChannel (U : Matrix (Fin N) (Fin N) ℂ) (k : Fin N) :
    effectivePOVM (Matrix.unitaryChannel U) k = Uᴴ * ketBra N k k * U := by
  have hunit : Matrix.unitaryChannel U =
      Matrix.krausChannel (fun _ : Unit ↦ U) := by
    ext1 X
    simp
  rw [hunit, effectivePOVM_krausChannel]
  simp

/-- For every quantum channel $\Phi$, the family $\{F_k\}$ of effective Heisenberg operators
forms a valid POVM ($F_k \ge 0$ and $\sum_k F_k = \mathbb{1}$). -/
theorem isPOVM_effectivePOVM
    {Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ}
    (hΦ : Matrix.IsQuantumChannel Φ) :
    Matrix.IsPOVM (effectivePOVM Φ) := by
  have heq : effectivePOVM Φ = fun k ↦ Matrix.adjointMap Φ (Matrix.stdBasisPOVM ℂ (Fin N) k) :=
    funext (effectivePOVM_def Φ)
  rw [heq]
  exact hΦ.adjointMap_isPOVM Matrix.isPOVM_stdBasisPOVM

/-- Each effective POVM element of a quantum channel is Hermitian. -/
theorem isHermitian_effectivePOVM
    {Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ}
    (hΦ : Matrix.IsQuantumChannel Φ) (k : Fin N) :
    (effectivePOVM Φ k).IsHermitian :=
  ((Matrix.isPOVM_iff.mp (isPOVM_effectivePOVM hΦ)).1 k).isHermitian

/-- Completeness of the effective POVM: $\sum_k F_k = \mathbb{1}$. -/
theorem sum_effectivePOVM_eq_one
    {Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ}
    (hΦ : Matrix.IsQuantumChannel Φ) :
    ∑ k, effectivePOVM Φ k = 1 :=
  (Matrix.isPOVM_iff.mp (isPOVM_effectivePOVM hΦ)).2

/-- Complex trace duality $\mathrm{Tr}(\lvert k \rangle \langle k \rvert \Phi(\tilde{\rho})) =
\mathrm{Tr}(F_k \tilde{\rho})$. -/
theorem trace_stdBasisPOVM_mul_eq_effectivePOVM
    (Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ)
    (ρ : Matrix (Fin N) (Fin N) ℂ) (k : Fin N) :
    (Matrix.stdBasisPOVM ℂ (Fin N) k * Φ ρ).trace = (effectivePOVM Φ k * ρ).trace := by
  rw [effectivePOVM_def, Matrix.trace_stdBasisPOVM_mul_apply_eq]

/-- Observed measurement probability in the Heisenberg picture:
$z_k = \mathrm{Re}\,\mathrm{Tr}(F_k \tilde{\rho})$. -/
theorem observedProb_eq_re_trace_effectivePOVM
    (Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ)
    (ρ : Matrix (Fin N) (Fin N) ℂ) (k : Fin N) :
    observedProb Φ ρ k = ((effectivePOVM Φ k * ρ).trace).re := by
  rw [observedProb_def, trace_stdBasisPOVM_mul_eq_effectivePOVM]

/-- Kraus operator-sum identity for outcome probabilities:
$z_k = \mathrm{Re} \sum_a \mathrm{Tr}(E_a^\dagger \lvert k \rangle \langle k \rvert E_a
\tilde{\rho})$. -/
theorem observedProb_kraus_eq {ι : Type*} [Fintype ι]
    (K : ι → Matrix (Fin N) (Fin N) ℂ) (ρ : Matrix (Fin N) (Fin N) ℂ) (k : Fin N) :
    observedProb (Matrix.krausChannel K) ρ k =
      (∑ a, ((K a)ᴴ * ketBra N k k * K a * ρ).trace).re := by
  rw [observedProb_eq_re_trace_effectivePOVM, effectivePOVM_krausChannel, Matrix.sum_mul,
    Matrix.trace_sum]

/-- For a quantum channel and a density matrix $\tilde{\rho}$, every observed outcome
probability satisfies $z_k \ge 0$. -/
theorem observedProb_nonneg
    {Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ}
    (hΦ : Matrix.IsQuantumChannel Φ) {ρ : Matrix (Fin N) (Fin N) ℂ} (hρ : ρ.IsDensityMatrix)
    (k : Fin N) :
    0 ≤ observedProb Φ ρ k := by
  rw [observedProb_apply]
  have hpos : (Φ ρ).PosSemidef := hΦ.isPositiveMap hρ.posSemidef
  have h0 := hpos.dotProduct_mulVec_nonneg (Pi.single k (1 : ℂ))
  have hval : star (Pi.single k (1 : ℂ)) ⬝ᵥ (Φ ρ) *ᵥ (Pi.single k (1 : ℂ)) = Φ ρ k k := by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  rw [hval] at h0
  exact (Complex.nonneg_iff.mp h0).1

/-- For a quantum channel and a density matrix $\tilde{\rho}$, the observed outcome
probabilities sum to $1$: $\sum_k z_k = 1$. -/
theorem sum_observedProb_eq_one
    {Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ}
    (hΦ : Matrix.IsQuantumChannel Φ) {ρ : Matrix (Fin N) (Fin N) ℂ} (hρ : ρ.IsDensityMatrix) :
    ∑ k, observedProb Φ ρ k = 1 := by
  simp only [observedProb_eq_re_trace_effectivePOVM, ← Complex.re_sum, ← Matrix.trace_sum,
    ← Finset.sum_mul, sum_effectivePOVM_eq_one hΦ, Matrix.one_mul, hρ.trace, Complex.one_re]

/-- For a quantum channel and a density matrix $\tilde{\rho}$, every observed outcome
probability satisfies $z_k \le 1$. -/
theorem observedProb_le_one
    {Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ}
    (hΦ : Matrix.IsQuantumChannel Φ) {ρ : Matrix (Fin N) (Fin N) ℂ} (hρ : ρ.IsDensityMatrix)
    (k : Fin N) :
    observedProb Φ ρ k ≤ 1 := by
  have hle : observedProb Φ ρ k ≤ ∑ j, observedProb Φ ρ j :=
    Finset.single_le_sum (fun j _ ↦ observedProb_nonneg hΦ hρ j) (Finset.mem_univ k)
  simpa only [sum_observedProb_eq_one hΦ hρ] using hle

/-- Every quantum channel admits a Kraus operator-sum representation
$\Phi(\rho) = \sum_a E_a \rho E_a^\dagger$ satisfying $\sum_a E_a^\dagger E_a = \mathbb{1}$. -/
theorem exists_kraus_of_isQuantumChannel
    {Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ}
    (hΦ : Matrix.IsQuantumChannel Φ) :
    ∃ K : (Fin N × Fin N) → Matrix (Fin N) (Fin N) ℂ,
      Φ = Matrix.krausChannel K ∧ ∑ a, (K a)ᴴ * K a = 1 :=
  hΦ.exists_kraus

/-- For a quantum channel $\Phi$ and a Hermitian matrix $\tilde{\rho}$, the complex trace
$\mathrm{Tr}(F_k \tilde{\rho})$ is real and equals the observed probability $z_k$. -/
theorem trace_effectivePOVM_mul_eq_ofReal_observedProb
    {Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ}
    (hΦ : Matrix.IsQuantumChannel Φ) {ρ : Matrix (Fin N) (Fin N) ℂ} (hρ : ρ.IsHermitian)
    (k : Fin N) :
    (effectivePOVM Φ k * ρ).trace = (observedProb Φ ρ k : ℂ) := by
  have hconj : star (effectivePOVM Φ k * ρ).trace = (effectivePOVM Φ k * ρ).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hρ.eq,
      (isHermitian_effectivePOVM hΦ k).eq, Matrix.trace_mul_comm]
  rw [observedProb_eq_re_trace_effectivePOVM]
  exact (Complex.conj_eq_iff_re.mp (by simpa [Complex.star_def] using hconj)).symm

/-- For a quantum channel $\Phi$ and a Hermitian matrix $\tilde{\rho}$, the complex Born-rule
trace $\mathrm{Tr}(\lvert k \rangle \langle k \rvert \Phi(\tilde{\rho}))$ equals the real
observed probability $z_k$. -/
theorem trace_stdBasisPOVM_mul_eq_ofReal_observedProb
    {Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ}
    (hΦ : Matrix.IsQuantumChannel Φ) {ρ : Matrix (Fin N) (Fin N) ℂ} (hρ : ρ.IsHermitian)
    (k : Fin N) :
    (Matrix.stdBasisPOVM ℂ (Fin N) k * Φ ρ).trace = (observedProb Φ ρ k : ℂ) := by
  rw [trace_stdBasisPOVM_mul_eq_effectivePOVM,
    trace_effectivePOVM_mul_eq_ofReal_observedProb hΦ hρ k]

end HeisenbergPOVM

section BasisOrthogonalityAndDecomp

variable {N : ℕ}

private lemma trace_ketBra_mul_ketBra (a b c d : Fin N) :
    (ketBra N a b * ketBra N c d).trace = if a = d ∧ b = c then 1 else 0 := by
  rw [ketBra_mul_ketBra]
  by_cases hbc : b = c <;> by_cases had : a = d <;> simp [hbc, had]

private lemma trace_ketBra_self_mul_symBasisOp (ℓ : Fin N) (p : UpperPair N) :
    (ketBra N ℓ ℓ * symBasisOp N p.1.1 p.1.2).trace = 0 := by
  have hne : p.1.1 ≠ p.1.2 := ne_of_lt p.2
  rw [symBasisOp_def, Matrix.mul_add, Matrix.trace_add, trace_ketBra_mul_ketBra,
    trace_ketBra_mul_ketBra]
  by_cases h1 : ℓ = p.1.2 ∧ ℓ = p.1.1
  · exact absurd (h1.2.symm.trans h1.1) hne
  · by_cases h2 : ℓ = p.1.1 ∧ ℓ = p.1.2
    · exact absurd (h2.1.symm.trans h2.2) hne
    · simp [h1, h2]

private lemma trace_ketBra_self_mul_asymBasisOp (ℓ : Fin N) (p : UpperPair N) :
    (ketBra N ℓ ℓ * asymBasisOp N p.1.1 p.1.2).trace = 0 := by
  have hne : p.1.1 ≠ p.1.2 := ne_of_lt p.2
  rw [asymBasisOp_def, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sub, Matrix.trace_sub,
    trace_ketBra_mul_ketBra, trace_ketBra_mul_ketBra]
  by_cases h1 : ℓ = p.1.2 ∧ ℓ = p.1.1
  · exact absurd (h1.2.symm.trans h1.1) hne
  · by_cases h2 : ℓ = p.1.1 ∧ ℓ = p.1.2
    · exact absurd (h2.1.symm.trans h2.2) hne
    · simp [h1, h2]

private lemma trace_symBasisOp_mul_ketBra_self (p : UpperPair N) (ℓ : Fin N) :
    (symBasisOp N p.1.1 p.1.2 * ketBra N ℓ ℓ).trace = 0 := by
  rw [Matrix.trace_mul_comm, trace_ketBra_self_mul_symBasisOp]

private lemma trace_asymBasisOp_mul_ketBra_self (p : UpperPair N) (ℓ : Fin N) :
    (asymBasisOp N p.1.1 p.1.2 * ketBra N ℓ ℓ).trace = 0 := by
  rw [Matrix.trace_mul_comm, trace_ketBra_self_mul_asymBasisOp]

private lemma upperPair_ne_disjoint {p q : UpperPair N} (hpq : p ≠ q) :
    ¬(p.1.1 = q.1.2 ∧ p.1.2 = q.1.1) ∧
    ¬(p.1.1 = q.1.1 ∧ p.1.2 = q.1.2) ∧
    ¬(p.1.2 = q.1.2 ∧ p.1.1 = q.1.1) ∧
    ¬(p.1.2 = q.1.1 ∧ p.1.1 = q.1.2) := by
  have hne : p.1 ≠ q.1 := fun h ↦ hpq (Subtype.ext h)
  exact ⟨fun h ↦ lt_asymm p.2 (h.1.symm ▸ h.2.symm ▸ q.2),
    fun h ↦ hne (Prod.ext h.1 h.2),
    fun h ↦ hne (Prod.ext h.2 h.1),
    fun h ↦ lt_asymm p.2 (h.1.symm ▸ h.2.symm ▸ q.2)⟩

private lemma trace_symBasisOp_mul_symBasisOp (p q : UpperPair N) :
    (symBasisOp N p.1.1 p.1.2 * symBasisOp N q.1.1 q.1.2).trace =
      if p = q then 2 else 0 := by
  rw [symBasisOp_def, symBasisOp_def, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, trace_ketBra_mul_ketBra,
    trace_ketBra_mul_ketBra, trace_ketBra_mul_ketBra, trace_ketBra_mul_ketBra]
  have hp : p.1.1 ≠ p.1.2 := ne_of_lt p.2
  by_cases hpq : p = q
  · subst hpq
    simp [hp, hp.symm]
    norm_num
  · obtain ⟨h1, h2, h3, h4⟩ := upperPair_ne_disjoint hpq
    simp [hpq, h1, h2, h3, h4]

private lemma trace_asymBasisOp_mul_asymBasisOp (p q : UpperPair N) :
    (asymBasisOp N p.1.1 p.1.2 * asymBasisOp N q.1.1 q.1.2).trace =
      if p = q then 2 else 0 := by
  rw [asymBasisOp_def, asymBasisOp_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.trace_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub,
    Matrix.trace_sub, Matrix.trace_sub, trace_ketBra_mul_ketBra, trace_ketBra_mul_ketBra,
    trace_ketBra_mul_ketBra, trace_ketBra_mul_ketBra]
  have hp : p.1.1 ≠ p.1.2 := ne_of_lt p.2
  by_cases hpq : p = q
  · subst hpq
    simp [hp, hp.symm, smul_eq_mul, Complex.I_mul_I]
    norm_num
  · obtain ⟨h1, h2, h3, h4⟩ := upperPair_ne_disjoint hpq
    simp [hpq, h1, h2, h3, h4]

private lemma trace_symBasisOp_mul_asymBasisOp (p q : UpperPair N) :
    (symBasisOp N p.1.1 p.1.2 * asymBasisOp N q.1.1 q.1.2).trace = 0 := by
  rw [symBasisOp_def, asymBasisOp_def, Matrix.mul_smul, Matrix.trace_smul, Matrix.add_mul,
    Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
    trace_ketBra_mul_ketBra, trace_ketBra_mul_ketBra, trace_ketBra_mul_ketBra,
    trace_ketBra_mul_ketBra]
  by_cases hpq : p = q
  · subst hpq
    have hp : p.1.1 ≠ p.1.2 := ne_of_lt p.2
    simp [hp, hp.symm]
  · obtain ⟨h1, h2, h3, h4⟩ := upperPair_ne_disjoint hpq
    simp [h1, h2, h3, h4]

private lemma trace_asymBasisOp_mul_symBasisOp (p q : UpperPair N) :
    (asymBasisOp N p.1.1 p.1.2 * symBasisOp N q.1.1 q.1.2).trace = 0 := by
  rw [Matrix.trace_mul_comm, trace_symBasisOp_mul_asymBasisOp]

/-- Any Hermitian matrix $H$ decomposes in the real computational-basis operator basis as
$H = \sum_\ell \mathrm{Re}(H_{\ell\ell}) \lvert \ell \rangle \langle \ell \rvert +
\sum_{\ell < r} \big[\mathrm{Re}(H_{\ell r}) (\lvert \ell \rangle \langle r \rvert +
\lvert r \rangle \langle \ell \rvert) + \mathrm{Im}(H_{\ell r})\, i(\lvert \ell \rangle
\langle r \rvert - \lvert r \rangle \langle \ell \rvert)\big]$. -/
theorem hermitian_decomp {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian) :
    H = ∑ ℓ : Fin N, ((H ℓ ℓ).re : ℂ) • ketBra N ℓ ℓ +
      ∑ p : UpperPair N, (((H p.1.1 p.1.2).re : ℂ) • symBasisOp N p.1.1 p.1.2 +
        ((H p.1.1 p.1.2).im : ℂ) • asymBasisOp N p.1.1 p.1.2) := by
  ext i j
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ketBra_apply,
    symBasisOp_apply, asymBasisOp_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hdiag : ∑ ℓ : Fin N, ((H ℓ ℓ).re : ℂ) * (if ℓ = i ∧ ℓ = j then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
      split_ifs with h
      · exact absurd (h.1.symm.trans h.2) (ne_of_lt hij)
      · ring
    let q : UpperPair N := ⟨(i, j), hij⟩
    have hq : ∑ p : UpperPair N,
        (((H p.1.1 p.1.2).re : ℂ) *
          ((if p.1.1 = i ∧ p.1.2 = j then (1 : ℂ) else 0) +
            (if p.1.2 = i ∧ p.1.1 = j then 1 else 0)) +
          ((H p.1.1 p.1.2).im : ℂ) * (Complex.I *
            ((if p.1.1 = i ∧ p.1.2 = j then (1 : ℂ) else 0) -
              (if p.1.2 = i ∧ p.1.1 = j then 1 else 0)))) =
        H i j := by
      rw [Finset.sum_eq_single q]
      · have hno' : ¬(j = i ∧ i = j) := fun h ↦ ne_of_lt hij h.2
        simp only [q, ↓reduceIte, hno', add_zero, sub_zero, and_self, mul_one]
        exact Complex.re_add_im (H i j)
      · intro p _ hpq
        have h1 : ¬(p.1.1 = i ∧ p.1.2 = j) := fun h ↦
          hpq (Subtype.ext (Prod.ext h.1 h.2))
        have h2 : ¬(p.1.2 = i ∧ p.1.1 = j) := fun h ↦ by
          have : p.1.2 < p.1.1 := h.1.symm ▸ h.2.symm ▸ hij
          exact lt_asymm p.2 this
        simp [h1, h2]
      · simp
    rw [hdiag, zero_add, hq]
  · have hdiag : ∑ ℓ : Fin N, ((H ℓ ℓ).re : ℂ) * (if ℓ = i ∧ ℓ = i then (1 : ℂ) else 0) =
        H i i := by
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, and_self, mul_one]
        exact Complex.conj_eq_iff_re.mp (by simpa [Complex.star_def] using hH.apply i i)
      · intro ℓ _ hℓi
        simp [hℓi]
      · simp
    have hoff : ∑ p : UpperPair N,
        (((H p.1.1 p.1.2).re : ℂ) *
          ((if p.1.1 = i ∧ p.1.2 = i then (1 : ℂ) else 0) +
            (if p.1.2 = i ∧ p.1.1 = i then 1 else 0)) +
          ((H p.1.1 p.1.2).im : ℂ) * (Complex.I *
            ((if p.1.1 = i ∧ p.1.2 = i then (1 : ℂ) else 0) -
              (if p.1.2 = i ∧ p.1.1 = i then 1 else 0)))) = 0 := by
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      have h1 : ¬(p.1.1 = i ∧ p.1.2 = i) := fun h ↦ ne_of_lt p.2 (h.1.trans h.2.symm)
      have h2 : ¬(p.1.2 = i ∧ p.1.1 = i) := fun h ↦ ne_of_lt p.2 (h.2.trans h.1.symm)
      simp [h1, h2]
    rw [hdiag, hoff, add_zero]
  · have hdiag : ∑ ℓ : Fin N, ((H ℓ ℓ).re : ℂ) * (if ℓ = i ∧ ℓ = j then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
      split_ifs with h
      · exact absurd (h.1.symm.trans h.2) (ne_of_gt hji)
      · ring
    let q : UpperPair N := ⟨(j, i), hji⟩
    have hq : ∑ p : UpperPair N,
        (((H p.1.1 p.1.2).re : ℂ) *
          ((if p.1.1 = i ∧ p.1.2 = j then (1 : ℂ) else 0) +
            (if p.1.2 = i ∧ p.1.1 = j then 1 else 0)) +
          ((H p.1.1 p.1.2).im : ℂ) * (Complex.I *
            ((if p.1.1 = i ∧ p.1.2 = j then (1 : ℂ) else 0) -
              (if p.1.2 = i ∧ p.1.1 = j then 1 else 0)))) =
        H i j := by
      rw [Finset.sum_eq_single q]
      · have hno' : ¬(j = i ∧ i = j) := fun h ↦ ne_of_lt hji h.1
        simp only [q, ↓reduceIte, hno', zero_add, zero_sub, and_self, mul_one, mul_neg]
        rw [← hH.apply i j, Complex.star_def]
        apply Complex.ext <;> simp
      · intro p _ hpq
        have h1 : ¬(p.1.1 = i ∧ p.1.2 = j) := fun h ↦ by
          have : p.1.2 < p.1.1 := h.1.symm ▸ h.2.symm ▸ hji
          exact lt_asymm p.2 this
        have h2 : ¬(p.1.2 = i ∧ p.1.1 = j) := fun h ↦
          hpq (Subtype.ext (Prod.ext h.2 h.1))
        simp [h1, h2]
      · simp
    rw [hdiag, zero_add, hq]

/-- Operator-basis decomposition of the ideal post-circuit Hermitian state $\tilde{\rho}$. -/
theorem densityMatrix_decomp {ρ : Matrix (Fin N) (Fin N) ℂ} (hρ : ρ.IsHermitian) :
    ρ = ∑ ℓ : Fin N, (popVec ρ ℓ : ℂ) • ketBra N ℓ ℓ +
      ∑ p : UpperPair N, ((cohRe ρ p.1.1 p.1.2 : ℂ) • symBasisOp N p.1.1 p.1.2 +
        (cohIm ρ p.1.1 p.1.2 : ℂ) • asymBasisOp N p.1.1 p.1.2) := by
  simpa only [popVec_apply, cohRe_apply, cohIm_apply] using hermitian_decomp hρ

/-- Operator-basis decomposition of each effective POVM element $F_k$. -/
theorem effectivePOVM_decomp
    {Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ}
    (hΦ : Matrix.IsQuantumChannel Φ) (k : Fin N) :
    effectivePOVM Φ k = ∑ ℓ : Fin N, (alphaCoeff Φ k ℓ : ℂ) • ketBra N ℓ ℓ +
      ∑ p : UpperPair N, ((betaRe Φ k p.1.1 p.1.2 : ℂ) • symBasisOp N p.1.1 p.1.2 +
        (betaIm Φ k p.1.1 p.1.2 : ℂ) • asymBasisOp N p.1.1 p.1.2) := by
  simpa only [alphaCoeff_apply, betaRe_apply, betaIm_apply] using
    hermitian_decomp (isHermitian_effectivePOVM hΦ k)

/-- Off-diagonal matrix-unit decomposition of any matrix $M$:
$M = \sum_\ell M_{\ell\ell} \lvert \ell \rangle \langle \ell \rvert +
\sum_{\ell \neq r} M_{\ell r} \lvert \ell \rangle \langle r \rvert$. -/
theorem matrix_offDiag_decomp (M : Matrix (Fin N) (Fin N) ℂ) :
    M = ∑ ℓ : Fin N, M ℓ ℓ • ketBra N ℓ ℓ +
      ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 ≠ p.2),
        M p.1 p.2 • ketBra N p.1 p.2 := by
  classical
  ext i j
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ketBra_apply]
  by_cases hij : i = j
  · subst hij
    have h1 : ∑ ℓ : Fin N, M ℓ ℓ * (if ℓ = i ∧ ℓ = i then (1 : ℂ) else 0) = M i i := by
      rw [Finset.sum_eq_single i] <;> simp_all
    have h2 : ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 ≠ p.2),
        M p.1 p.2 * (if p.1 = i ∧ p.2 = i then (1 : ℂ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hne := (Finset.mem_filter.mp hp).2
      split_ifs with h
      · exact absurd (h.1.trans h.2.symm) hne
      · ring
    rw [h1, h2, add_zero]
  · have h1 : ∑ ℓ : Fin N, M ℓ ℓ * (if ℓ = i ∧ ℓ = j then (1 : ℂ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
      split_ifs with h
      · exact absurd (h.1.symm.trans h.2) hij
      · ring
    have h2 : ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 ≠ p.2),
        M p.1 p.2 * (if p.1 = i ∧ p.2 = j then (1 : ℂ) else 0) = M i j := by
      rw [Finset.sum_eq_single (i, j)]
      · simp
      · intro p _ hp
        split_ifs with h
        · exact absurd (Prod.ext h.1 h.2) hp
        · ring
      · intro hmem
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩) hmem
    rw [h1, zero_add, h2]

end BasisOrthogonalityAndDecomp

section MatrixPropertiesAndMaster

variable {N : ℕ}

/-- Every entry $\alpha_{k\ell} = \langle \ell \vert F_k \vert \ell \rangle$ of the assignment
matrix is nonnegative for a quantum channel. -/
theorem alphaCoeff_nonneg
    {Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ}
    (hΦ : Matrix.IsQuantumChannel Φ) (k ℓ : Fin N) :
    0 ≤ alphaCoeff Φ k ℓ := by
  have hps : Matrix.PosSemidef (effectivePOVM Φ k) :=
    (Matrix.isPOVM_iff.mp (isPOVM_effectivePOVM hΦ)).1 k
  have h0 := hps.dotProduct_mulVec_nonneg (Pi.single ℓ (1 : ℂ))
  have hval : star (Pi.single ℓ (1 : ℂ)) ⬝ᵥ (effectivePOVM Φ k) *ᵥ (Pi.single ℓ (1 : ℂ)) =
      effectivePOVM Φ k ℓ ℓ := by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  rw [hval] at h0
  rw [alphaCoeff_apply]
  exact (Complex.nonneg_iff.mp h0).1

/-- Column sums of the assignment matrix equal $1$: $\sum_k \alpha_{k\ell} = 1$. -/
theorem sum_alphaCoeff_eq_one
    {Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ}
    (hΦ : Matrix.IsQuantumChannel Φ) (ℓ : Fin N) :
    ∑ k, alphaCoeff Φ k ℓ = 1 := by
  have hsum := congrFun (congrFun (sum_effectivePOVM_eq_one hΦ) ℓ) ℓ
  simp only [Matrix.sum_apply, Matrix.one_apply_eq] at hsum
  have hre := congrArg Complex.re hsum
  simpa only [alphaCoeff_apply, Complex.re_sum, Complex.one_re] using hre

/-- For every quantum channel $\Phi$, the assignment matrix $A$ is column-stochastic
(`assignmentMatrix Φ ∈ Matrix.colStochastic ℝ (Fin N)`). -/
theorem assignmentMatrix_mem_colStochastic
    {Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ}
    (hΦ : Matrix.IsQuantumChannel Φ) :
    assignmentMatrix Φ ∈ Matrix.colStochastic ℝ (Fin N) := by
  rw [Matrix.mem_colStochastic]
  refine ⟨fun k ℓ ↦ ?_, ?_⟩
  · simpa only [assignmentMatrix_apply] using alphaCoeff_nonneg hΦ k ℓ
  · ext ℓ
    simp only [Matrix.vecMul, dotProduct, Pi.one_apply, one_mul, assignmentMatrix_apply]
    exact sum_alphaCoeff_eq_one hΦ ℓ

/-- Off-diagonal POVM elements sum to $0$ over outcomes: $\sum_k \beta_{k,\ell r} = 0$ for
$\ell \neq r$. -/
theorem sum_betaCoeff_eq_zero
    {Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ}
    (hΦ : Matrix.IsQuantumChannel Φ) {ℓ r : Fin N} (hne : ℓ ≠ r) :
    ∑ k, betaCoeff Φ k ℓ r = 0 := by
  have hsum := congrFun (congrFun (sum_effectivePOVM_eq_one hΦ) ℓ) r
  simp only [Matrix.sum_apply, Matrix.one_apply_ne hne] at hsum
  simpa only [betaCoeff_apply] using hsum

/-- Real parts of off-diagonal POVM elements sum to $0$: $\sum_k \beta^{(R)}_{k,\ell r} = 0$
for $\ell \neq r$. -/
theorem sum_betaRe_eq_zero
    {Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ}
    (hΦ : Matrix.IsQuantumChannel Φ) {ℓ r : Fin N} (hne : ℓ ≠ r) :
    ∑ k, betaRe Φ k ℓ r = 0 := by
  have h := congrArg Complex.re (sum_betaCoeff_eq_zero hΦ hne)
  simpa only [betaCoeff_apply, betaRe_apply, Complex.re_sum, Complex.zero_re] using h

/-- Imaginary parts of off-diagonal POVM elements sum to $0$:
$\sum_k \beta^{(I)}_{k,\ell r} = 0$ for $\ell \neq r$. -/
theorem sum_betaIm_eq_zero
    {Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ}
    (hΦ : Matrix.IsQuantumChannel Φ) {ℓ r : Fin N} (hne : ℓ ≠ r) :
    ∑ k, betaIm Φ k ℓ r = 0 := by
  have h := congrArg Complex.im (sum_betaCoeff_eq_zero hΦ hne)
  simpa only [betaCoeff_apply, betaIm_apply, Complex.im_sum, Complex.zero_im] using h

/-- Every column of the coherence-response matrix $C$ sums to zero. -/
theorem sum_coherenceMatrix_col_eq_zero
    {Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ}
    (hΦ : Matrix.IsQuantumChannel Φ) (j : Fin (N * (N - 1))) :
    ∑ k, coherenceMatrix Φ k j = 0 := by
  obtain ⟨⟨p, t⟩, rfl⟩ := (cohIdxEquiv N).surjective j
  simp only [coherenceMatrix_apply_cohIdxEquiv]
  split_ifs
  · rw [← Finset.mul_sum, sum_betaRe_eq_zero hΦ (ne_of_lt p.2), mul_zero]
  · rw [← Finset.mul_sum, sum_betaIm_eq_zero hΦ (ne_of_lt p.2), mul_zero]

/-- **Component Master Equation** (`\eqref{eq:zk_master}`): for any quantum channel $\Phi$ and
Hermitian state $\tilde{\rho}$,
$z_k = \sum_\ell \alpha_{k\ell} x_\ell + 2 \sum_{\ell < r} \big(\beta^{(R)}_{k,\ell r}
c^{(R)}_{\ell r} + \beta^{(I)}_{k,\ell r} c^{(I)}_{\ell r}\big)$. -/
theorem observedProb_eq_master
    {Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ}
    (hΦ : Matrix.IsQuantumChannel Φ) {ρ : Matrix (Fin N) (Fin N) ℂ} (hρ : ρ.IsHermitian)
    (k : Fin N) :
    observedProb Φ ρ k =
      ∑ ℓ : Fin N, alphaCoeff Φ k ℓ * popVec ρ ℓ +
        2 * ∑ p : UpperPair N,
          (betaRe Φ k p.1.1 p.1.2 * cohRe ρ p.1.1 p.1.2 +
            betaIm Φ k p.1.1 p.1.2 * cohIm ρ p.1.1 p.1.2) := by
  rw [observedProb_eq_re_trace_effectivePOVM]
  conv_lhs =>
    rw [effectivePOVM_decomp hΦ k, densityMatrix_decomp hρ]
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add,
    Matrix.trace_add]
  have hDD :
      ((∑ ℓ, (alphaCoeff Φ k ℓ : ℂ) • ketBra N ℓ ℓ) *
        (∑ m, (popVec ρ m : ℂ) • ketBra N m m)).trace =
        ((∑ ℓ, alphaCoeff Φ k ℓ * popVec ρ ℓ : ℝ) : ℂ) := by
    rw [Matrix.sum_mul, Matrix.trace_sum]
    push_cast
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [Matrix.mul_sum, Matrix.trace_sum, Finset.sum_eq_single ℓ]
    · simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, ketBra_mul_ketBra, ↓reduceIte,
        trace_ketBra, smul_eq_mul, mul_one]
      ring
    · intro m _ hmℓ
      simp [Ne.symm hmℓ]
    · simp
  have hDO :
      ((∑ ℓ, (alphaCoeff Φ k ℓ : ℂ) • ketBra N ℓ ℓ) *
        (∑ p : UpperPair N,
          ((cohRe ρ p.1.1 p.1.2 : ℂ) • symBasisOp N p.1.1 p.1.2 +
            (cohIm ρ p.1.1 p.1.2 : ℂ) • asymBasisOp N p.1.1 p.1.2))).trace = 0 := by
    rw [Matrix.sum_mul, Matrix.trace_sum]
    refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
    rw [Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    simp only [Matrix.smul_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_smul,
      Matrix.trace_add, trace_ketBra_self_mul_symBasisOp, trace_ketBra_self_mul_asymBasisOp,
      smul_zero, add_zero]
  have hOD :
      ((∑ p : UpperPair N,
          ((betaRe Φ k p.1.1 p.1.2 : ℂ) • symBasisOp N p.1.1 p.1.2 +
            (betaIm Φ k p.1.1 p.1.2 : ℂ) • asymBasisOp N p.1.1 p.1.2)) *
        (∑ m, (popVec ρ m : ℂ) • ketBra N m m)).trace = 0 := by
    rw [Matrix.sum_mul, Matrix.trace_sum]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_add,
      Matrix.trace_smul, trace_symBasisOp_mul_ketBra_self, trace_asymBasisOp_mul_ketBra_self,
      smul_zero, add_zero]
  have hOO :
      ((∑ p : UpperPair N,
          ((betaRe Φ k p.1.1 p.1.2 : ℂ) • symBasisOp N p.1.1 p.1.2 +
            (betaIm Φ k p.1.1 p.1.2 : ℂ) • asymBasisOp N p.1.1 p.1.2)) *
        (∑ q : UpperPair N,
          ((cohRe ρ q.1.1 q.1.2 : ℂ) • symBasisOp N q.1.1 q.1.2 +
            (cohIm ρ q.1.1 q.1.2 : ℂ) • asymBasisOp N q.1.1 q.1.2))).trace =
        ((2 * ∑ p : UpperPair N,
          (betaRe Φ k p.1.1 p.1.2 * cohRe ρ p.1.1 p.1.2 +
            betaIm Φ k p.1.1 p.1.2 * cohIm ρ p.1.1 p.1.2) : ℝ) : ℂ) := by
    rw [Matrix.sum_mul, Matrix.trace_sum]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Matrix.mul_sum, Matrix.trace_sum, Finset.sum_eq_single p]
    · simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.trace_add, Matrix.trace_smul, trace_symBasisOp_mul_symBasisOp,
        trace_asymBasisOp_mul_asymBasisOp, trace_symBasisOp_mul_asymBasisOp,
        trace_asymBasisOp_mul_symBasisOp, ↓reduceIte, smul_eq_mul, mul_zero, add_zero, zero_add]
      ring
    · intro q _ hqp
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.trace_add, Matrix.trace_smul, trace_symBasisOp_mul_symBasisOp,
        trace_asymBasisOp_mul_asymBasisOp, trace_symBasisOp_mul_asymBasisOp,
        trace_asymBasisOp_mul_symBasisOp, ite_eq_right_iff.mpr (fun h ↦ absurd h hqp.symm),
        smul_eq_mul, mul_zero, add_zero]
    · simp
  rw [hDD, hDO, hOD, hOO, add_zero, zero_add, ← Complex.ofReal_add, Complex.ofReal_re]

/-- Action of the coherence-response matrix $C$ on the coherence vector $y$. -/
theorem coherenceMatrix_mulVec_cohVec
    (Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ)
    (ρ : Matrix (Fin N) (Fin N) ℂ) (k : Fin N) :
    (coherenceMatrix Φ *ᵥ cohVec ρ) k =
      2 * ∑ p : UpperPair N,
        (betaRe Φ k p.1.1 p.1.2 * cohRe ρ p.1.1 p.1.2 +
          betaIm Φ k p.1.1 p.1.2 * cohIm ρ p.1.1 p.1.2) := by
  rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp (cohIdxEquiv N)]
  simp only [coherenceMatrix_apply_cohIdxEquiv, cohVec_cohIdxEquiv, Fintype.sum_prod_type,
    Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  ring

/-- **Matrix-Vector Master Identity** (`\eqref{eq:AxCy}`): for every quantum channel $\Phi$ and
Hermitian state $\tilde{\rho}$,
$z = A x + C y$. -/
theorem observedProb_eq_assignment_add_coherence
    {Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ}
    (hΦ : Matrix.IsQuantumChannel Φ) {ρ : Matrix (Fin N) (Fin N) ℂ} (hρ : ρ.IsHermitian) :
    observedProb Φ ρ = assignmentMatrix Φ *ᵥ popVec ρ + coherenceMatrix Φ *ᵥ cohVec ρ := by
  ext k
  rw [Pi.add_apply, Matrix.mulVec, dotProduct]
  simp only [assignmentMatrix_apply]
  rw [coherenceMatrix_mulVec_cohVec]
  exact observedProb_eq_master hΦ hρ k

end MatrixPropertiesAndMaster

section KernelAndClassicality

variable {N : ℕ}

/-- Kraus expansion of the operator-valued kernel $K(s, t) = \sum_a E_a \lvert s \rangle
\langle t \rvert E_a^\dagger$. -/
theorem opKernel_krausChannel {ι : Type*} [Fintype ι]
    (K : ι → Matrix (Fin N) (Fin N) ℂ) (s t : Fin N) :
    opKernel (Matrix.krausChannel K) s t = ∑ a, K a * ketBra N s t * (K a)ᴴ := by
  rw [opKernel_def, Matrix.krausChannel_apply]

/-- Relation between off-diagonal POVM entries and diagonal kernel entries:
$\beta_{k,\ell r} = \langle \ell \vert F_k \vert r \rangle = \langle k \vert K(r, \ell)
\vert k \rangle = \mathrm{Tr}(\lvert k \rangle \langle k \rvert K(r, \ell))$. -/
theorem betaCoeff_eq_opKernel
    (Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ) (k ℓ r : Fin N) :
    betaCoeff Φ k ℓ r = (ketBra N k k * opKernel Φ r ℓ).trace := by
  rw [betaCoeff_apply, effectivePOVM_apply, opKernel_def, ketBra_self_eq_stdBasisPOVM,
    Matrix.trace_stdBasisPOVM_mul]

/-- Alternative kernel expansion (`line 220`):
$z_k = \mathrm{Re}\!\left(\sum_\ell x_\ell \langle k \vert K(\ell, \ell) \vert k \rangle +
\sum_{\ell \neq r} c_{\ell r} \langle k \vert K(\ell, r) \vert k \rangle\right)$. -/
theorem observedProb_eq_opKernel
    (Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ)
    {ρ : Matrix (Fin N) (Fin N) ℂ} (hρ : ρ.IsHermitian) (k : Fin N) :
    observedProb Φ ρ k =
      (∑ ℓ : Fin N, (popVec ρ ℓ : ℂ) * opKernel Φ ℓ ℓ k k +
        ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 ≠ p.2),
          cohCoeff ρ p.1 p.2 * opKernel Φ p.1 p.2 k k).re := by
  classical
  rw [observedProb_apply]
  conv_lhs =>
    rw [matrix_offDiag_decomp ρ]
  rw [map_add, map_sum, map_sum, Matrix.add_apply, Matrix.sum_apply, Matrix.sum_apply]
  congr 1
  congr 1
  · refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [map_smul, Matrix.smul_apply, smul_eq_mul, opKernel_def]
    congr 1
    rw [popVec_apply]
    exact (Complex.conj_eq_iff_re.mp (by simpa [Complex.star_def] using hρ.apply ℓ ℓ)).symm
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [map_smul, Matrix.smul_apply, smul_eq_mul, opKernel_def, cohCoeff_apply]

/-- When a state $\tilde{\rho}$ is diagonal in the computational basis, its coherence vector
vanishes and $z = A x$. -/
theorem observedProb_eq_assignment_of_isDiag
    {Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ}
    (hΦ : Matrix.IsQuantumChannel Φ) {ρ : Matrix (Fin N) (Fin N) ℂ}
    (hρ : ρ.IsHermitian) (hdiag : Matrix.IsDiag ρ) :
    observedProb Φ ρ = assignmentMatrix Φ *ᵥ popVec ρ := by
  rw [observedProb_eq_assignment_add_coherence hΦ hρ]
  have hcoh : cohVec ρ = 0 := by
    ext j
    obtain ⟨⟨p, t⟩, rfl⟩ := (cohIdxEquiv N).surjective j
    simp only [cohVec_cohIdxEquiv, Pi.zero_apply]
    have h0 : ρ p.1.1 p.1.2 = 0 := hdiag (ne_of_lt p.2)
    split_ifs <;> simp [cohRe_apply, cohIm_apply, h0]
  rw [hcoh, Matrix.mulVec_zero, add_zero]

/-- Physical interpretation of $A_{k\ell}$: preparing the basis state
$\lvert \ell \rangle \langle \ell \rvert$ produces outcome $k$ with probability $A_{k\ell}$. -/
theorem assignmentMatrix_entry_eq_observedProb_ketBra
    (Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ) (k ℓ : Fin N) :
    assignmentMatrix Φ k ℓ = observedProb Φ (ketBra N ℓ ℓ) k := by
  simp only [assignmentMatrix_apply, alphaCoeff_apply, effectivePOVM_apply, observedProb_apply]

/-- **Classicality Equivalence Theorem**: for any quantum channel $\Phi$, the following are
equivalent:
1. $C = 0$ (the coherence-response matrix vanishes identically);
2. $\beta^{(R)}_{k,\ell r} = \beta^{(I)}_{k,\ell r} = 0$ for all $k$ and $\ell < r$;
3. every effective POVM element $F_k$ is diagonal in the computational basis;
4. $\mathrm{Tr}(\lvert k \rangle \langle k \rvert K(\ell, r)) = 0$ for all $k$ and
   $\ell \neq r$;
5. the classical assignment model $z = A x$ holds for every density matrix $\tilde{\rho}$. -/
theorem classicality_tfae
    {Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ}
    (hΦ : Matrix.IsQuantumChannel Φ) :
    List.TFAE [
      coherenceMatrix Φ = 0,
      ∀ (k : Fin N) (p : UpperPair N), betaRe Φ k p.1.1 p.1.2 = 0 ∧ betaIm Φ k p.1.1 p.1.2 = 0,
      ∀ k : Fin N, Matrix.IsDiag (effectivePOVM Φ k),
      ∀ k ℓ r : Fin N, ℓ ≠ r → (ketBra N k k * opKernel Φ ℓ r).trace = 0,
      ∀ ρ : Matrix (Fin N) (Fin N) ℂ,
        ρ.IsDensityMatrix → observedProb Φ ρ = assignmentMatrix Φ *ᵥ popVec ρ
    ] := by
  tfae_have 1 → 2 := by
    intro hC k p
    have h0 := congrFun (congrFun hC k) (cohIdxEquiv N (p, 0))
    have h1 := congrFun (congrFun hC k) (cohIdxEquiv N (p, 1))
    simp only [coherenceMatrix_apply_cohIdxEquiv, ↓reduceIte, one_ne_zero,
      Matrix.zero_apply] at h0 h1
    exact ⟨by linarith, by linarith⟩
  tfae_have 2 → 3 := by
    intro hbeta k ℓ r hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨hr, hi⟩ := hbeta k ⟨(ℓ, r), hlt⟩
      simp only [betaRe_apply, betaIm_apply] at hr hi
      exact Complex.ext hr hi
    · obtain ⟨hr, hi⟩ := hbeta k ⟨(r, ℓ), hgt⟩
      simp only [betaRe_apply, betaIm_apply] at hr hi
      have hH := (isHermitian_effectivePOVM hΦ k).apply r ℓ
      have hrl : effectivePOVM Φ k r ℓ = 0 := Complex.ext hr hi
      exact star_eq_zero.mp (hH.trans hrl)
  tfae_have 3 → 4 := by
    intro hdiag k ℓ r hne
    rw [← betaCoeff_eq_opKernel Φ k r ℓ, betaCoeff_apply]
    exact hdiag k hne.symm
  tfae_have 4 → 1 := by
    intro hkern
    ext k j
    obtain ⟨⟨p, t⟩, rfl⟩ := (cohIdxEquiv N).surjective j
    have h0 : effectivePOVM Φ k p.1.1 p.1.2 = 0 := by
      rw [← betaCoeff_apply, betaCoeff_eq_opKernel]
      exact hkern k p.1.2 p.1.1 (ne_of_gt p.2)
    simp only [coherenceMatrix_apply_cohIdxEquiv, Matrix.zero_apply]
    split_ifs <;>
      simp only [betaRe_apply, betaIm_apply, h0, Complex.zero_re, Complex.zero_im, mul_zero]
  tfae_have 1 → 5 := by
    intro hC ρ hρ
    rw [observedProb_eq_assignment_add_coherence hΦ hρ.isHermitian, hC, Matrix.zero_mulVec,
      add_zero]
  tfae_have 5 → 2 := by
    intro hclass k p
    let ℓ := p.1.1
    let r := p.1.2
    have hne : ℓ ≠ r := ne_of_lt p.2
    have hinv_sq : (1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ)) = (1 / 2 : ℂ) := by
      have hr : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) := by
        rw [one_div_mul_one_div, ← sq, Real.sq_sqrt (by norm_num)]
      have hc : ((1 / Real.sqrt 2 * (1 / Real.sqrt 2) : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) :=
        congrArg Complex.ofReal hr
      push_cast at hc
      exact hc
    let vPlus : Fin N → ℂ := fun i ↦
      if i = ℓ then (1 / Real.sqrt 2 : ℂ) else if i = r then (1 / Real.sqrt 2 : ℂ) else 0
    let vImag : Fin N → ℂ := fun i ↦
      if i = ℓ then (1 / Real.sqrt 2 : ℂ) else if i = r then (-Complex.I / Real.sqrt 2 : ℂ) else 0
    have hnorm (v : Fin N → ℂ)
        (hv : ∀ i, v i * star (v i) = if i = ℓ ∨ i = r then (1 / 2 : ℂ) else 0) :
        (Matrix.vecMulVec v (star v)).IsDensityMatrix := by
      refine Matrix.isDensityMatrix_iff.mpr ⟨Matrix.posSemidef_vecMulVec_self_star v, ?_⟩
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply]
      have hsplit : ∑ i : Fin N, v i * star (v i) =
          ∑ i ∈ ({ℓ, r} : Finset (Fin N)), (1 / 2 : ℂ) := by
        rw [← Finset.sum_subset (Finset.subset_univ {ℓ, r})]
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [hv i]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          simp [hi]
        · intro i _ hi
          rw [hv i]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          simp [hi]
      rw [hsplit, Finset.sum_pair hne]
      norm_num
    have hρPlus : (Matrix.vecMulVec vPlus (star vPlus)).IsDensityMatrix := by
      refine hnorm vPlus fun i ↦ ?_
      by_cases hiℓ : i = ℓ
      · subst hiℓ
        simp only [vPlus, ↓reduceIte, star_div₀, star_one, Complex.star_def, Complex.conj_ofReal,
          true_or, hinv_sq]
      · by_cases hir : i = r
        · subst hir
          simp only [vPlus, hne.symm, ↓reduceIte, star_div₀, star_one, Complex.star_def,
            Complex.conj_ofReal, or_true, hinv_sq]
        · simp [vPlus, hiℓ, hir]
    have hρImag : (Matrix.vecMulVec vImag (star vImag)).IsDensityMatrix := by
      refine hnorm vImag fun i ↦ ?_
      by_cases hiℓ : i = ℓ
      · subst hiℓ
        simp only [vImag, ↓reduceIte, star_div₀, star_one, Complex.star_def, Complex.conj_ofReal,
          true_or, hinv_sq]
      · by_cases hir : i = r
        · subst hir
          simp only [vImag, hne.symm, ↓reduceIte, or_true]
          have hstar : star (-Complex.I / (Real.sqrt 2 : ℂ)) = Complex.I / (Real.sqrt 2 : ℂ) := by
            simp
          rw [hstar]
          calc (-Complex.I / (Real.sqrt 2 : ℂ)) * (Complex.I / (Real.sqrt 2 : ℂ))
              = (-(Complex.I * Complex.I)) * ((1 / (Real.sqrt 2 : ℂ)) *
                  (1 / (Real.sqrt 2 : ℂ))) := by ring
            _ = (1 / 2 : ℂ) := by rw [Complex.I_mul_I, hinv_sq]; ring
        · simp [vImag, hiℓ, hir]
    have hzero (v : Fin N → ℂ) (hv : ∀ i, i ≠ ℓ → i ≠ r → v i = 0)
        (q : UpperPair N) (hqp : q ≠ p) :
        Matrix.vecMulVec v (star v) q.1.1 q.1.2 = 0 := by
      simp only [Matrix.vecMulVec_apply, Pi.star_apply]
      have hne_q : q.1.1 ≠ q.1.2 := ne_of_lt q.2
      have hnot : ¬((q.1.1 = ℓ ∧ q.1.2 = r) ∨ (q.1.1 = r ∧ q.1.2 = ℓ)) := by
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact hqp (Subtype.ext (Prod.ext h1 h2))
        · exact lt_asymm q.2 (h1.symm ▸ h2.symm ▸ p.2)
      by_cases h1 : q.1.1 = ℓ
      · have h2 : q.1.2 ≠ r := fun hr ↦ hnot (Or.inl ⟨h1, hr⟩)
        have h2' : q.1.2 ≠ ℓ := h1 ▸ hne_q.symm
        simp [hv q.1.2 h2' h2]
      · by_cases h1' : q.1.1 = r
        · have h2 : q.1.2 ≠ ℓ := fun hl ↦ hnot (Or.inr ⟨h1', hl⟩)
          have h2' : q.1.2 ≠ r := h1' ▸ hne_q.symm
          simp [hv q.1.2 h2 h2']
        · simp [hv q.1.1 h1 h1']
    have hvPlus_zero : ∀ i, i ≠ ℓ → i ≠ r → vPlus i = 0 := fun i hiℓ hir ↦ by
      simp [vPlus, hiℓ, hir]
    have hvImag_zero : ∀ i, i ≠ ℓ → i ≠ r → vImag i = 0 := fun i hiℓ hir ↦ by
      simp [vImag, hiℓ, hir]
    have hPlusEq := congrFun (hclass _ hρPlus) k
    rw [observedProb_eq_assignment_add_coherence hΦ hρPlus.isHermitian, Pi.add_apply] at hPlusEq
    have hCohPlus : (coherenceMatrix Φ *ᵥ cohVec (Matrix.vecMulVec vPlus (star vPlus))) k =
        betaRe Φ k ℓ r := by
      rw [coherenceMatrix_mulVec_cohVec, Finset.sum_eq_single p]
      · have hent : Matrix.vecMulVec vPlus (star vPlus) ℓ r = (1 / 2 : ℂ) := by
          simp only [Matrix.vecMulVec_apply, Pi.star_apply, vPlus, ↓reduceIte, hne.symm,
            star_div₀, star_one, Complex.star_def, Complex.conj_ofReal, hinv_sq]
        have hv0 : cohRe (Matrix.vecMulVec vPlus (star vPlus)) ℓ r = 1 / 2 := by
          rw [cohRe_apply, hent]
          norm_num
        have hv1 : cohIm (Matrix.vecMulVec vPlus (star vPlus)) ℓ r = 0 := by
          rw [cohIm_apply, hent]
          norm_num
        rw [hv0, hv1]
        ring
      · intro q _ hqp
        have hz := hzero vPlus hvPlus_zero q hqp
        simp [cohRe_apply, cohIm_apply, hz]
      · simp
    have hImagEq := congrFun (hclass _ hρImag) k
    rw [observedProb_eq_assignment_add_coherence hΦ hρImag.isHermitian, Pi.add_apply] at hImagEq
    have hCohImag : (coherenceMatrix Φ *ᵥ cohVec (Matrix.vecMulVec vImag (star vImag))) k =
        betaIm Φ k ℓ r := by
      rw [coherenceMatrix_mulVec_cohVec, Finset.sum_eq_single p]
      · have hstar : star (-Complex.I / (Real.sqrt 2 : ℂ)) = Complex.I / (Real.sqrt 2 : ℂ) := by
          simp
        have hent : Matrix.vecMulVec vImag (star vImag) ℓ r = Complex.I / 2 := by
          simp only [Matrix.vecMulVec_apply, Pi.star_apply, vImag, ↓reduceIte, hne.symm]
          rw [hstar]
          calc (1 / (Real.sqrt 2 : ℂ)) * (Complex.I / (Real.sqrt 2 : ℂ))
              = Complex.I * ((1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ))) := by ring
            _ = Complex.I / 2 := by rw [hinv_sq]; ring
        have hv0 : cohRe (Matrix.vecMulVec vImag (star vImag)) ℓ r = 0 := by
          rw [cohRe_apply, hent]
          simp
        have hv1 : cohIm (Matrix.vecMulVec vImag (star vImag)) ℓ r = 1 / 2 := by
          rw [cohIm_apply, hent]
          simp
        rw [hv0, hv1]
        ring
      · intro q _ hqp
        have hz := hzero vImag hvImag_zero q hqp
        simp [cohRe_apply, cohIm_apply, hz]
      · simp
    rw [hCohPlus] at hPlusEq
    rw [hCohImag] at hImagEq
    exact ⟨by linarith, by linarith⟩
  tfae_finish

/-- Complex-valued operator-kernel expansion for a quantum channel $\Phi$ and a Hermitian state
$\tilde{\rho}$:
$z_k = \sum_\ell x_\ell \langle k \vert K(\ell, \ell) \vert k \rangle +
\sum_{\ell \neq r} c_{\ell r} \langle k \vert K(\ell, r) \vert k \rangle$. -/
theorem observedProb_ofReal_eq_opKernel
    {Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ}
    (hΦ : Matrix.IsQuantumChannel Φ) {ρ : Matrix (Fin N) (Fin N) ℂ} (hρ : ρ.IsHermitian)
    (k : Fin N) :
    (observedProb Φ ρ k : ℂ) =
      ∑ ℓ : Fin N, (popVec ρ ℓ : ℂ) * opKernel Φ ℓ ℓ k k +
        ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 ≠ p.2),
          cohCoeff ρ p.1 p.2 * opKernel Φ p.1 p.2 k k := by
  classical
  rw [← trace_stdBasisPOVM_mul_eq_ofReal_observedProb hΦ hρ k, Matrix.trace_stdBasisPOVM_mul]
  conv_lhs =>
    rw [matrix_offDiag_decomp ρ]
  rw [map_add, map_sum, map_sum, Matrix.add_apply, Matrix.sum_apply, Matrix.sum_apply]
  congr 1
  · refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [map_smul, Matrix.smul_apply, smul_eq_mul, opKernel_def]
    congr 1
    rw [popVec_apply]
    exact (Complex.conj_eq_iff_re.mp (by simpa [Complex.star_def] using hρ.apply ℓ ℓ)).symm
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [map_smul, Matrix.smul_apply, smul_eq_mul, opKernel_def, cohCoeff_apply]

/-- The coherence-response matrix vanishes ($C = 0$) if and only if the observed outcome
distribution $z$ depends on a density matrix $\tilde{\rho}$ solely through its ideal
computational-basis population vector $x = \mathrm{diag}(\tilde{\rho})$. -/
theorem classicality_iff_depends_only_on_popVec
    {Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ}
    (hΦ : Matrix.IsQuantumChannel Φ) :
    coherenceMatrix Φ = 0 ↔
      ∃ f : (Fin N → ℝ) → (Fin N → ℝ),
        ∀ ρ : Matrix (Fin N) (Fin N) ℂ,
          ρ.IsDensityMatrix → observedProb Φ ρ = f (popVec ρ) := by
  constructor
  · intro hC
    refine ⟨(assignmentMatrix Φ *ᵥ ·), ?_⟩
    exact ((classicality_tfae hΦ).out 1 5).mp hC
  · rintro ⟨f, hf⟩
    refine ((classicality_tfae hΦ).out 1 5).mpr fun ρ hρ ↦ ?_
    let ρDiag : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal fun ℓ ↦ (popVec ρ ℓ : ℂ)
    have hρDiag_dm : ρDiag.IsDensityMatrix := by
      refine Matrix.isDensityMatrix_iff.mpr ⟨?_, ?_⟩
      · refine Matrix.posSemidef_diagonal_iff.mpr fun ℓ ↦ ?_
        have h0 := hρ.posSemidef.dotProduct_mulVec_nonneg (Pi.single ℓ (1 : ℂ))
        have hval : star (Pi.single ℓ (1 : ℂ)) ⬝ᵥ ρ *ᵥ (Pi.single ℓ (1 : ℂ)) = ρ ℓ ℓ := by
          simp [dotProduct, Matrix.mulVec, Pi.single_apply]
        rw [hval] at h0
        exact Complex.nonneg_iff.mpr
          ⟨by simpa [popVec_apply] using (Complex.nonneg_iff.mp h0).1, by simp⟩
      · rw [Matrix.trace_diagonal]
        have htr : ∑ ℓ : Fin N, (popVec ρ ℓ : ℂ) = ρ.trace := by
          simp only [Matrix.trace, Matrix.diag_apply]
          refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
          rw [popVec_apply]
          exact Complex.conj_eq_iff_re.mp
            (by simpa [Complex.star_def] using hρ.isHermitian.apply ℓ ℓ)
        rw [htr, hρ.trace]
    have hpop : popVec ρDiag = popVec ρ := by
      ext ℓ
      simp [ρDiag, popVec_apply]
    have hdiag : Matrix.IsDiag ρDiag := Matrix.isDiag_diagonal _
    calc observedProb Φ ρ
        = f (popVec ρ) := hf ρ hρ
      _ = f (popVec ρDiag) := by rw [hpop]
      _ = observedProb Φ ρDiag := (hf ρDiag hρDiag_dm).symm
      _ = assignmentMatrix Φ *ᵥ popVec ρDiag :=
          observedProb_eq_assignment_of_isDiag hΦ hρDiag_dm.isHermitian hdiag
      _ = assignmentMatrix Φ *ᵥ popVec ρ := by rw [hpop]

end KernelAndClassicality

end Papers.arxiv_2512_13949
