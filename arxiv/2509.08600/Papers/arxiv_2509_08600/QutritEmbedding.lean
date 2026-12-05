module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Tsirulev, "Computation of
   operator exponentials using the Dunford-Cauchy integral", arXiv:2509.08600 (v1),
   https://arxiv.org/abs/2509.08600v1, DOI: https://doi.org/10.1134/S1063779625700078. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_08600.Algorithm

/-!
# Section 4: Isometric Embeddings of Qutrit and Five-Qutrit Systems

This module formalizes the Hilbert-space embedding remark in Section 4 of
Alexander Tsirulev, *Computation of operator exponentials using the Dunford-Cauchy integral*
(`arXiv:2509.08600v1`), over canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers under
standard Lean axioms:

1. **Single-qutrit embedding $\widetilde{\mathcal{H}} \hookrightarrow \mathcal{H}_2$:**
   `qutritExampleMat`, `qutritBitEmbed`, `qutritEmbed`, `qutritEmbedMat`, `qutritEmbeddedMat`,
   `qutritEmbeddedMat_eq_pauliOp`, `toEuclideanCLM_qutritEmbeddedMat_qutritEmbed`,
   `qutritEmbedMat_mul_exp_qutritEmbeddedMat`, `gibbsPartitionFn_qutritEmbeddedMat`.
2. **Closed 7-element Pauli support and algorithmic formula:**
   `qutritBaseSupport`, `qutritClosureSupport`, `qutritClosureSupport_card`, `qutritCoeff`,
   `qutritKeyEquiv`, `exp_qutritEmbeddedMat_eq_sum_residue_algo`,
   `gibbsPartitionFn_qutritEmbeddedMat_eq_sum_residue_algo`.
3. **Five-qutrit embedding $\widetilde{\mathcal{H}}^{\otimes 5} \hookrightarrow \mathcal{H}_8$:**
   `card_fiveQutrit`, `qubitHilbertDim_eight`, `card_fiveQutrit_lt_qubitHilbertDim_eight`,
   `fiveQutritToNat`, `natToEightBits`, `fiveQutritBitEmbed`, `nonempty_fiveQutritBitEmbed`,
   `fiveQutritEmbed`.
-/

@[expose] public section

namespace Papers.arxiv_2509_08600

open QuantumInformation
open scoped Matrix ComplexOrder InnerProductSpace Matrix.Norms.L2Operator

section QutritEmbedding

/-- Qutrit Hamiltonian $\hat{H}' = 2\ket{\tilde{0}}\bra{\tilde{0}} -
4i\ket{\tilde{1}}\bra{\tilde{2}} + 4i\ket{\tilde{2}}\bra{\tilde{1}} -
2\ket{\tilde{2}}\bra{\tilde{2}}$ on $\mathbb{C}^3$. -/
def qutritExampleMat : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j : Fin 3 ↦ match i, j with
    | 0, 0 => 2
    | 1, 2 => -4 * Complex.I
    | 2, 1 => 4 * Complex.I
    | 2, 2 => -2
    | _, _ => 0

/-- Definitional equation for `qutritExampleMat`. -/
theorem qutritExampleMat_def (i j : Fin 3) :
    qutritExampleMat i j = match i, j with
      | 0, 0 => 2
      | 1, 2 => -4 * Complex.I
      | 2, 1 => 4 * Complex.I
      | 2, 2 => -2
      | _, _ => 0 := rfl

/-- The qutrit Hamiltonian $\hat{H}'$ is Hermitian. -/
theorem qutritExampleMat_isHermitian : qutritExampleMat.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [qutritExampleMat_def]

/-- The qutrit Hamiltonian $\hat{H}'$ is traceless. -/
theorem qutritExampleMat_trace : qutritExampleMat.trace = 0 := by
  simp [qutritExampleMat_def, Matrix.trace, Fin.sum_univ_three]

/-- Computational-basis embedding of a qutrit into two qubits:
$\ket{\tilde{0}} \mapsto \ket{00}$, $\ket{\tilde{1}} \mapsto \ket{01}$,
$\ket{\tilde{2}} \mapsto \ket{10}$. -/
def qutritBitEmbed : Fin 3 ↪ (Fin 2 → Bool) where
  toFun := fun i : Fin 3 ↦ match i with
    | ⟨0, _⟩ => ![false, false]
    | ⟨1, _⟩ => ![false, true]
    | ⟨2, _⟩ => ![true, false]
  inj' i j hij := by fin_cases i <;> fin_cases j <;> simp_all

/-- Image of `0` under `qutritBitEmbed`. -/
@[simp] theorem qutritBitEmbed_zero : qutritBitEmbed 0 = ![false, false] := rfl

/-- Image of `1` under `qutritBitEmbed`. -/
@[simp] theorem qutritBitEmbed_one : qutritBitEmbed 1 = ![false, true] := rfl

/-- Image of `2` under `qutritBitEmbed`. -/
@[simp] theorem qutritBitEmbed_two : qutritBitEmbed 2 = ![true, false] := rfl

/-- The two-qubit state `![true, true]` lies outside the range of `qutritBitEmbed`. -/
theorem true_true_notMem_range_qutritBitEmbed :
    (![true, true] : Fin 2 → Bool) ∉ Set.range qutritBitEmbed := by
  rintro ⟨i, hi⟩
  fin_cases i <;> simp at hi

/-- Isometric linear embedding $\widetilde{\mathcal{H}} \hookrightarrow \mathcal{H}_2$ extending
coordinates by zero on $\ket{11}$. -/
noncomputable def qutritEmbed : EuclideanSpace ℂ (Fin 3) →ₗᵢ[ℂ] QubitSpace 2 :=
  LinearIsometry.piLpExtendByZero 2 ℂ ℂ qutritBitEmbed

/-- Definitional equation for `qutritEmbed`. -/
theorem qutritEmbed_def :
    qutritEmbed = LinearIsometry.piLpExtendByZero 2 ℂ ℂ qutritBitEmbed := rfl

/-- `qutritEmbed` maps standard qutrit basis vectors to the corresponding two-qubit kets. -/
@[simp]
theorem qutritEmbed_single (i : Fin 3) :
    qutritEmbed (EuclideanSpace.single i 1) = ket (qutritBitEmbed i) := by
  rw [qutritEmbed_def, ket_def]
  exact LinearIsometry.piLpExtendByZero_apply_single qutritBitEmbed i 1

/-- Coordinate evaluation of `qutritEmbed ψ` at an embedded bitstring `qutritBitEmbed i`. -/
@[simp]
theorem qutritEmbed_apply_bitEmbed (ψ : EuclideanSpace ℂ (Fin 3)) (i : Fin 3) :
    (qutritEmbed ψ).ofLp (qutritBitEmbed i) = ψ.ofLp i := by
  rw [qutritEmbed_def]
  change LinearIsometry.piLpExtendByZero 2 ℂ ℂ qutritBitEmbed ψ (qutritBitEmbed i) = ψ.ofLp i
  simpa using qutritBitEmbed.injective.extend_apply (fun j ↦ ψ.ofLp j) 0 i

/-- Every vector in the image of `qutritEmbed` vanishes on `![true, true]`. -/
@[simp]
theorem qutritEmbed_apply_true_true (ψ : EuclideanSpace ℂ (Fin 3)) :
    (qutritEmbed ψ).ofLp ![true, true] = 0 := by
  rw [qutritEmbed_def]
  exact LinearIsometry.piLpExtendByZero_apply_eq_zero true_true_notMem_range_qutritBitEmbed ψ

/-- Matrix representation `V : Matrix (Fin 2 → Bool) (Fin 3) ℂ` of the isometric embedding
`qutritEmbed`. -/
def qutritEmbedMat : Matrix (Fin 2 → Bool) (Fin 3) ℂ :=
  Matrix.of fun a j ↦ if a = qutritBitEmbed j then 1 else 0

/-- Definitional equation for `qutritEmbedMat`. -/
theorem qutritEmbedMat_def :
    qutritEmbedMat = Matrix.of fun a j ↦ if a = qutritBitEmbed j then 1 else 0 := rfl

/-- Entry formula for `qutritEmbedMat`. -/
@[simp]
theorem qutritEmbedMat_apply (a : Fin 2 → Bool) (j : Fin 3) :
    qutritEmbedMat a j = if a = qutritBitEmbed j then 1 else 0 := rfl

/-- Isometric identity $V^\dagger V = I_3$ for `qutritEmbedMat`. -/
@[simp]
theorem qutritEmbedMat_conjTranspose_mul_self : qutritEmbedMatᴴ * qutritEmbedMat = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply, qutritEmbedMat_apply, apply_ite star, star_one, star_zero]
  rw [Finset.sum_eq_single (qutritBitEmbed i)]
  · by_cases hij : i = j
    · subst hij; simp
    · have hne : qutritBitEmbed i ≠ qutritBitEmbed j := qutritBitEmbed.injective.ne hij
      simp [hij, hne]
  · intro a _ ha
    simp [ha]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `Matrix.toEuclideanLin qutritEmbedMat` coincides with `qutritEmbed`. -/
theorem toEuclideanLin_qutritEmbedMat (ψ : EuclideanSpace ℂ (Fin 3)) :
    Matrix.toEuclideanLin qutritEmbedMat ψ = qutritEmbed ψ := by
  ext a
  rw [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  by_cases ha : a ∈ Set.range qutritBitEmbed
  · obtain ⟨i, rfl⟩ := ha
    rw [qutritEmbed_apply_bitEmbed, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have hne : qutritBitEmbed i ≠ qutritBitEmbed j := qutritBitEmbed.injective.ne hji.symm
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ i) h
  · rw [qutritEmbed_def,
      show (LinearIsometry.piLpExtendByZero 2 ℂ ℂ qutritBitEmbed ψ).ofLp a =
        LinearIsometry.piLpExtendByZero 2 ℂ ℂ qutritBitEmbed ψ a from rfl,
      LinearIsometry.piLpExtendByZero_apply_eq_zero ha]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : a ≠ qutritBitEmbed j := fun h ↦ ha ⟨j, h.symm⟩
    simp [hne]

/-- The embedded two-qubit matrix $\hat{H}' = \sum_{i,j=0}^2 H'_{ij}\ket{q(i)}\bra{q(j)}$ on
`Fin 2 → Bool`. -/
def qutritEmbeddedMat : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    qutritExampleMat i j • Matrix.single (qutritBitEmbed i) (qutritBitEmbed j) 1

/-- Definitional equation for `qutritEmbeddedMat`. -/
theorem qutritEmbeddedMat_def :
    qutritEmbeddedMat =
      ∑ i : Fin 3, ∑ j : Fin 3,
        qutritExampleMat i j • Matrix.single (qutritBitEmbed i) (qutritBitEmbed j) 1 := rfl

/-- Conjugation identity $\hat{H}'_{\mathrm{emb}} = V \hat{H}' V^\dagger$. -/
theorem qutritEmbeddedMat_eq_conj :
    qutritEmbeddedMat = qutritEmbedMat * qutritExampleMat * qutritEmbedMatᴴ := by
  ext a b
  rw [qutritEmbeddedMat_def, Matrix.mul_apply, Matrix.sum_apply]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply, mul_ite,
    mul_one, mul_zero, Matrix.mul_apply, Matrix.conjTranspose_apply, qutritEmbedMat_apply,
    apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hb : qutritBitEmbed j = b
  · simp only [hb, and_true, ↓reduceIte]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases ha : qutritBitEmbed i = a
    · simp [ha]
    · simp [ha, Ne.symm ha]
  · simp [hb, Ne.symm hb]

/-- Exact Pauli expansion of the embedded qutrit Hamiltonian:
$\hat{H}' = \hat{\sigma}_{30} + \hat{\sigma}_{33} - 2\hat{\sigma}_{12} + 2\hat{\sigma}_{21}$. -/
theorem qutritEmbeddedMat_eq_pauliOp :
    qutritEmbeddedMat =
      pauliOp ![3, 0] + pauliOp ![3, 3] - (2 : ℂ) • pauliOp ![1, 2] +
        (2 : ℂ) • pauliOp ![2, 1] := by
  ext a b
  have h2 (x : Fin 2 → Bool) :
      x = ![false, false] ∨ x = ![false, true] ∨ x = ![true, false] ∨ x = ![true, true] := by
    cases hx0 : x 0 <;> cases hx1 : x 1 <;>
      [left; (right; left); (right; right; left); (right; right; right)] <;>
      funext k <;> fin_cases k <;> simp [hx0, hx1]
  rcases h2 a with rfl | rfl | rfl | rfl <;> rcases h2 b with rfl | rfl | rfl | rfl <;>
    simp [qutritEmbeddedMat_def, qutritExampleMat_def, pauliOp_entry, Fin.prod_univ_two,
      finTwoEquiv, Fin.sum_univ_three] <;> ring

/-- The embedded two-qubit Hamiltonian `qutritEmbeddedMat` is Hermitian. -/
theorem qutritEmbeddedMat_isHermitian : qutritEmbeddedMat.IsHermitian := by
  rw [qutritEmbeddedMat_eq_conj, Matrix.IsHermitian, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, qutritExampleMat_isHermitian.eq,
    ← Matrix.mul_assoc]

/-- The embedded two-qubit Hamiltonian `qutritEmbeddedMat` is traceless. -/
theorem qutritEmbeddedMat_trace : qutritEmbeddedMat.trace = 0 := by
  rw [qutritEmbeddedMat_eq_conj, Matrix.trace_mul_cycle, qutritEmbedMat_conjTranspose_mul_self,
    one_mul, qutritExampleMat_trace]

/-- Intertwining property: `qutritEmbeddedMat` acts on `qutritEmbed ψ` as `qutritExampleMat` acts
on `ψ`. -/
theorem toEuclideanCLM_qutritEmbeddedMat_qutritEmbed (ψ : EuclideanSpace ℂ (Fin 3)) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) qutritEmbeddedMat (qutritEmbed ψ) =
      qutritEmbed (Matrix.toEuclideanCLM (𝕜 := ℂ) qutritExampleMat ψ) := by
  apply WithLp.ofLp_injective
  rw [Matrix.ofLp_toEuclideanCLM, ← toEuclideanLin_qutritEmbedMat,
    Matrix.ofLp_toLpLin, Matrix.toLin'_apply, ← toEuclideanLin_qutritEmbedMat,
    Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.ofLp_toEuclideanCLM,
    qutritEmbeddedMat_eq_conj, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    qutritEmbedMat_conjTranspose_mul_self, Matrix.mul_one, ← Matrix.mulVec_mulVec]

/-- The orthogonal complement state `ket ![true, true]` lies in the kernel of
`qutritEmbeddedMat`. -/
theorem toEuclideanCLM_qutritEmbeddedMat_ket_true_true :
    Matrix.toEuclideanCLM (𝕜 := ℂ) qutritEmbeddedMat (ket ![true, true]) = 0 := by
  apply WithLp.ofLp_injective
  rw [Matrix.ofLp_toEuclideanCLM, qutritEmbeddedMat_eq_conj, ← Matrix.mulVec_mulVec]
  have h0 : (qutritEmbedMatᴴ *ᵥ (ket ![true, true]).ofLp) = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, qutritEmbedMat_apply,
      ket_apply, Pi.zero_apply]
    rw [Finset.sum_eq_zero]
    intro b _
    by_cases hb : b = ![true, true]
    · subst hb
      have hne : (![true, true] : Fin 2 → Bool) ≠ qutritBitEmbed i := by
        fin_cases i <;> decide
      simp [hne]
    · simp [hb]
  rw [h0, Matrix.mulVec_zero]; rfl

private lemma qutritEmbeddedMat_pow_succ (β : ℂ) (k : ℕ) :
    ((-β) • qutritEmbeddedMat) ^ (k + 1) =
      qutritEmbedMat * (((-β) • qutritExampleMat) ^ (k + 1)) * qutritEmbedMatᴴ := by
  induction k with
  | zero =>
    simp [qutritEmbeddedMat_eq_conj, Matrix.smul_mul, Matrix.mul_smul]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    have h1 : ((-β) • qutritEmbeddedMat) =
        qutritEmbedMat * ((-β) • qutritExampleMat) * qutritEmbedMatᴴ := by
      simp [qutritEmbeddedMat_eq_conj, Matrix.smul_mul, Matrix.mul_smul]
    rw [h1]
    calc (qutritEmbedMat * ((-β) • qutritExampleMat) ^ (k + 1) * qutritEmbedMatᴴ) *
          (qutritEmbedMat * ((-β) • qutritExampleMat) * qutritEmbedMatᴴ)
        = qutritEmbedMat * (((-β) • qutritExampleMat) ^ (k + 1) *
            (qutritEmbedMatᴴ * qutritEmbedMat) * ((-β) • qutritExampleMat)) * qutritEmbedMatᴴ := by
          simp only [Matrix.mul_assoc]
      _ = qutritEmbedMat * (((-β) • qutritExampleMat) ^ (k + 1) * ((-β) • qutritExampleMat)) *
            qutritEmbedMatᴴ := by
          rw [qutritEmbedMat_conjTranspose_mul_self, mul_one]

private lemma qutritEmbedMat_mul_pow_qutritEmbeddedMat (β : ℂ) (k : ℕ) :
    qutritEmbedMatᴴ * (((-β) • qutritEmbeddedMat) ^ k) * qutritEmbedMat =
      ((-β) • qutritExampleMat) ^ k := by
  cases k with
  | zero => simp [qutritEmbedMat_conjTranspose_mul_self]
  | succ k =>
    rw [qutritEmbeddedMat_pow_succ]
    calc qutritEmbedMatᴴ *
          (qutritEmbedMat * ((-β) • qutritExampleMat) ^ (k + 1) * qutritEmbedMatᴴ) *
          qutritEmbedMat
        = (qutritEmbedMatᴴ * qutritEmbedMat) * ((-β) • qutritExampleMat) ^ (k + 1) *
            (qutritEmbedMatᴴ * qutritEmbedMat) := by simp only [Matrix.mul_assoc]
      _ = ((-β) • qutritExampleMat) ^ (k + 1) := by
          rw [qutritEmbedMat_conjTranspose_mul_self, one_mul, mul_one]

private noncomputable def qutritConjCLM :
    Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ →L[ℂ] Matrix (Fin 3) (Fin 3) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ qutritEmbedMatᴴ * M * qutritEmbedMat
      map_add' := fun A B ↦ by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c A ↦ by simp [Matrix.mul_smul, Matrix.smul_mul] }

/-- Preserving matrix exponentials on the embedded qutrit subspace:
$V^\dagger \mathrm{e}^{-\beta \hat{H}'_{\mathrm{emb}}} V = \mathrm{e}^{-\beta \hat{H}'}$. -/
theorem qutritEmbedMat_mul_exp_qutritEmbeddedMat (β : ℂ) :
    qutritEmbedMatᴴ * NormedSpace.exp ((-β) • qutritEmbeddedMat) * qutritEmbedMat =
      NormedSpace.exp ((-β) • qutritExampleMat) := by
  open scoped Matrix.Norms.L2Operator in
  let +nondep : NormedAlgebra ℚ (Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  let +nondep : NormedAlgebra ℚ (Matrix (Fin 3) (Fin 3) ℂ) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  have h1 : HasSum (fun k : ℕ ↦ (k.factorial : ℂ)⁻¹ • ((-β) • qutritEmbeddedMat) ^ k)
      (NormedSpace.exp ((-β) • qutritEmbeddedMat)) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((-β) • qutritEmbeddedMat)
  have hk : ∀ k : ℕ, qutritConjCLM ((k.factorial : ℂ)⁻¹ • ((-β) • qutritEmbeddedMat) ^ k) =
      (k.factorial : ℂ)⁻¹ • ((-β) • qutritExampleMat) ^ k := fun k ↦ by
    change qutritEmbedMatᴴ * ((k.factorial : ℂ)⁻¹ • ((-β) • qutritEmbeddedMat) ^ k) *
        qutritEmbedMat = (k.factorial : ℂ)⁻¹ • ((-β) • qutritExampleMat) ^ k
    rw [Matrix.mul_smul, Matrix.smul_mul, qutritEmbedMat_mul_pow_qutritEmbeddedMat]
  have h2 : HasSum (fun k : ℕ ↦ (k.factorial : ℂ)⁻¹ • ((-β) • qutritExampleMat) ^ k)
      (qutritConjCLM (NormedSpace.exp ((-β) • qutritEmbeddedMat))) :=
    (h1.map qutritConjCLM qutritConjCLM.continuous).congr_fun fun k ↦ (hk k).symm
  have h3 : HasSum (fun k : ℕ ↦ (k.factorial : ℂ)⁻¹ • ((-β) • qutritExampleMat) ^ k)
      (NormedSpace.exp ((-β) • qutritExampleMat)) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((-β) • qutritExampleMat)
  exact h2.unique h3

private noncomputable def entryTrueTrueCLM :
    Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M ![true, true] ![true, true]
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- Gibbs partition function relation:
$\mathcal{Z}(\hat{H}'_{\mathrm{emb}}) = \mathrm{tr}\,\mathrm{e}^{-\beta \hat{H}'} + 1$. -/
theorem gibbsPartitionFn_qutritEmbeddedMat (β : ℂ) :
    gibbsPartitionFn qutritEmbeddedMat β =
      (NormedSpace.exp ((-β) • qutritExampleMat)).trace + 1 := by
  have htr : ∀ M : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ,
      M.trace = (qutritEmbedMatᴴ * M * qutritEmbedMat).trace + M ![true, true] ![true, true] := by
    intro M
    have hdiag : (qutritEmbedMatᴴ * M * qutritEmbedMat).trace =
        M ![false, false] ![false, false] + M ![false, true] ![false, true] +
          M ![true, false] ![true, false] := by
      simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three, Matrix.mul_apply,
        Matrix.conjTranspose_apply, qutritEmbedMat_apply, apply_ite star, star_one, star_zero]
      have hs : ∀ i : Fin 3, (∑ a : Fin 2 → Bool, (∑ b : Fin 2 → Bool,
          (if b = qutritBitEmbed i then (1 : ℂ) else 0) * M b a) *
          (if a = qutritBitEmbed i then 1 else 0)) = M (qutritBitEmbed i) (qutritBitEmbed i) := by
        intro i
        rw [Finset.sum_eq_single (qutritBitEmbed i) (fun a _ ha ↦ by simp [ha])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        rw [Finset.sum_eq_single (qutritBitEmbed i) (fun b _ hb ↦ by simp [hb])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp
      rw [hs 0, hs 1, hs 2, qutritBitEmbed_zero, qutritBitEmbed_one, qutritBitEmbed_two, add_assoc]
    rw [hdiag, Matrix.trace]
    have huniv : (Finset.univ : Finset (Fin 2 → Bool)) =
        {![false, false], ![false, true], ![true, false], ![true, true]} := by decide
    rw [huniv]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [Matrix.diag]; ring
  have htt : NormedSpace.exp ((-β) • qutritEmbeddedMat) ![true, true] ![true, true] = 1 := by
    open scoped Matrix.Norms.L2Operator in
    let +nondep : NormedAlgebra ℚ (Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) :=
      NormedAlgebra.restrictScalars ℚ ℂ _
    have h1 : HasSum (fun k : ℕ ↦ (k.factorial : ℂ)⁻¹ • ((-β) • qutritEmbeddedMat) ^ k)
        (NormedSpace.exp ((-β) • qutritEmbeddedMat)) :=
      NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((-β) • qutritEmbeddedMat)
    have hk : ∀ k : ℕ,
        entryTrueTrueCLM ((k.factorial : ℂ)⁻¹ • ((-β) • qutritEmbeddedMat) ^ k) =
          if k = 0 then (1 : ℂ) else 0 := fun k ↦ by
      change (k.factorial : ℂ)⁻¹ *
          ((((-β) • qutritEmbeddedMat) ^ k) ![true, true] ![true, true]) =
        if k = 0 then (1 : ℂ) else 0
      cases k with
      | zero => simp
      | succ k =>
        rw [qutritEmbeddedMat_pow_succ β k]
        have hzero : (qutritEmbedMat * (((-β) • qutritExampleMat) ^ (k + 1)) *
            qutritEmbedMatᴴ) ![true, true] ![true, true] = 0 := by
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, qutritEmbedMat_apply]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hne : (![true, true] : Fin 2 → Bool) ≠ qutritBitEmbed j := by
            fin_cases j <;> decide
          simp [hne]
        rw [hzero, mul_zero]; simp
    have h2 : HasSum (fun k : ℕ ↦ if k = 0 then (1 : ℂ) else 0)
        (entryTrueTrueCLM (NormedSpace.exp ((-β) • qutritEmbeddedMat))) :=
      (h1.map entryTrueTrueCLM entryTrueTrueCLM.continuous).congr_fun fun k ↦ (hk k).symm
    have h3 : HasSum (fun k : ℕ ↦ if k = 0 then (1 : ℂ) else 0) 1 := by
      simpa using hasSum_ite_eq (0 : ℕ) (1 : ℂ)
    exact h2.unique h3
  change (NormedSpace.exp ((-β) • qutritEmbeddedMat)).trace = _
  rw [htr, qutritEmbedMat_mul_exp_qutritEmbeddedMat, htt]

/-- The four initial Pauli keys `{30, 33, 12, 21}` appearing in `qutritEmbeddedMat`. -/
def qutritBaseSupport : Finset (PauliKey 2) :=
  {![3, 0], ![3, 3], ![1, 2], ![2, 1]}

/-- Definitional equation for `qutritBaseSupport`. -/
theorem qutritBaseSupport_def :
    qutritBaseSupport = {![3, 0], ![3, 3], ![1, 2], ![2, 1]} := rfl

/-- The traceless closed Pauli support generated by `{30, 33, 12, 21}` (`7` keys). -/
def qutritClosureSupport : Finset (PauliKey 2) :=
  (pauliComposeClosure qutritBaseSupport).erase 0

/-- Definitional equation for `qutritClosureSupport`. -/
theorem qutritClosureSupport_def :
    qutritClosureSupport = (pauliComposeClosure qutritBaseSupport).erase 0 := rfl

/-- Explicit enumeration of the 7 non-identity Pauli keys in `qutritClosureSupport`. -/
theorem qutritClosureSupport_eq :
    qutritClosureSupport =
      {![3, 0], ![3, 3], ![1, 2], ![2, 1], ![0, 3], ![1, 1], ![2, 2]} := by
  decide

/-- `0 ∉ qutritClosureSupport`. -/
theorem zero_notMem_qutritClosureSupport : (0 : PauliKey 2) ∉ qutritClosureSupport :=
  Finset.notMem_erase 0 _

/-- `qutritClosureSupport` is closed under Pauli composition. -/
theorem isPauliComposeClosed_qutritClosureSupport :
    IsPauliComposeClosed qutritClosureSupport :=
  isPauliComposeClosed_erase_zero_pauliComposeClosure qutritBaseSupport

/-- Cardinality of `qutritClosureSupport` is `7`. -/
theorem qutritClosureSupport_card : qutritClosureSupport.card = 7 := by
  rw [qutritClosureSupport_eq]; decide

/-- The closed Pauli support size `7` is strictly smaller than `N^2 = 16`. -/
theorem qutritClosureSupport_card_lt : qutritClosureSupport.card < qubitHilbertDim 2 ^ 2 := by
  rw [qutritClosureSupport_card, qubitHilbertDim_def]; norm_num

/-- Real Pauli coefficients for `qutritEmbeddedMat`. -/
def qutritCoeff (K : PauliKey 2) : ℝ :=
  if K = ![3, 0] then 1
  else if K = ![3, 3] then 1
  else if K = ![1, 2] then -2
  else if K = ![2, 1] then 2
  else 0

/-- Definitional equation for `qutritCoeff`. -/
theorem qutritCoeff_def (K : PauliKey 2) :
    qutritCoeff K =
      if K = ![3, 0] then 1
      else if K = ![3, 3] then 1
      else if K = ![1, 2] then -2
      else if K = ![2, 1] then 2
      else 0 := rfl

/-- Value of `qutritCoeff` at `![3, 0]`. -/
@[simp] theorem qutritCoeff_30 : qutritCoeff ![3, 0] = 1 := by simp [qutritCoeff_def]

/-- Value of `qutritCoeff` at `![3, 3]`. -/
@[simp] theorem qutritCoeff_33 : qutritCoeff ![3, 3] = 1 := by simp [qutritCoeff_def]

/-- Value of `qutritCoeff` at `![1, 2]`. -/
@[simp] theorem qutritCoeff_12 : qutritCoeff ![1, 2] = -2 := by simp [qutritCoeff_def]

/-- Value of `qutritCoeff` at `![2, 1]`. -/
@[simp] theorem qutritCoeff_21 : qutritCoeff ![2, 1] = 2 := by simp [qutritCoeff_def]

/-- Value of `qutritCoeff` at `![0, 3]`. -/
@[simp] theorem qutritCoeff_03 : qutritCoeff ![0, 3] = 0 := by simp [qutritCoeff_def]

/-- Value of `qutritCoeff` at `![1, 1]`. -/
@[simp] theorem qutritCoeff_11 : qutritCoeff ![1, 1] = 0 := by simp [qutritCoeff_def]

/-- Value of `qutritCoeff` at `![2, 2]`. -/
@[simp] theorem qutritCoeff_22 : qutritCoeff ![2, 2] = 0 := by simp [qutritCoeff_def]

/-- Representation of `qutritEmbeddedMat` as a `pauliHamiltonian` on `qutritClosureSupport`. -/
theorem qutritEmbeddedMat_eq_pauliHamiltonian :
    qutritEmbeddedMat = pauliHamiltonian qutritClosureSupport qutritCoeff := by
  rw [qutritEmbeddedMat_eq_pauliOp, pauliHamiltonian_def, qutritClosureSupport_eq]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [qutritCoeff_30, qutritCoeff_33, qutritCoeff_12, qutritCoeff_21, qutritCoeff_03,
    qutritCoeff_11, qutritCoeff_22, Complex.ofReal_one, Complex.ofReal_neg, Complex.ofReal_ofNat,
    Complex.ofReal_zero, one_smul, zero_smul, add_zero, neg_smul, sub_eq_add_neg, add_assoc]

/-- Explicit enumeration of the 7 Pauli keys in `qutritClosureSupport`. -/
def qutritKeyEquiv : Fin 7 ≃ { K : PauliKey 2 // K ∈ qutritClosureSupport } where
  toFun := fun i : Fin 7 ↦ match i with
    | ⟨0, _⟩ => ⟨![3, 0], by rw [qutritClosureSupport_eq]; decide⟩
    | ⟨1, _⟩ => ⟨![3, 3], by rw [qutritClosureSupport_eq]; decide⟩
    | ⟨2, _⟩ => ⟨![1, 2], by rw [qutritClosureSupport_eq]; decide⟩
    | ⟨3, _⟩ => ⟨![2, 1], by rw [qutritClosureSupport_eq]; decide⟩
    | ⟨4, _⟩ => ⟨![0, 3], by rw [qutritClosureSupport_eq]; decide⟩
    | ⟨5, _⟩ => ⟨![1, 1], by rw [qutritClosureSupport_eq]; decide⟩
    | ⟨6, _⟩ => ⟨![2, 2], by rw [qutritClosureSupport_eq]; decide⟩
  invFun K :=
    if K.1 = ![3, 0] then 0
    else if K.1 = ![3, 3] then 1
    else if K.1 = ![1, 2] then 2
    else if K.1 = ![2, 1] then 3
    else if K.1 = ![0, 3] then 4
    else if K.1 = ![1, 1] then 5
    else 6
  left_inv i := by fin_cases i <;> rfl
  right_inv K := by
    rcases K with ⟨K, hK⟩
    simp only [qutritClosureSupport_eq, Finset.mem_insert, Finset.mem_singleton] at hK
    rcases hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Evaluation equation for `qutritKeyEquiv`. -/
theorem qutritKeyEquiv_def (i : Fin 7) :
    (qutritKeyEquiv i).1 =
      match i with
      | ⟨0, _⟩ => ![3, 0]
      | ⟨1, _⟩ => ![3, 3]
      | ⟨2, _⟩ => ![1, 2]
      | ⟨3, _⟩ => ![2, 1]
      | ⟨4, _⟩ => ![0, 3]
      | ⟨5, _⟩ => ![1, 1]
      | ⟨6, _⟩ => ![2, 2] := by
  fin_cases i <;> rfl

/-- Connection to the algorithmic residue formula: `exp ((-β) • qutritEmbeddedMat)` via the
`8 × 8` matrix `pauliAlgoMatrix qutritCoeff qutritKeyEquiv`. -/
theorem exp_qutritEmbeddedMat_eq_sum_residue_algo (β : ℂ) :
    NormedSpace.exp ((-β) • qutritEmbeddedMat) =
      ∑ i : Fin 8,
        (∑ s ∈ spectrumFinset qutritEmbeddedMat, TauCeti.Contour.residue
          (fun z ↦ Complex.exp (-β * z) *
            _root_.resolvent (pauliAlgoMatrix qutritCoeff qutritKeyEquiv) z i 0) s) •
          pauliOp (pauliAlgoKey qutritKeyEquiv i) := by
  rw [qutritEmbeddedMat_eq_pauliHamiltonian]
  exact exp_pauliHamiltonian_eq_sum_residue_algo zero_notMem_qutritClosureSupport
    isPauliComposeClosed_qutritClosureSupport qutritCoeff qutritKeyEquiv β

/-- Algorithmic partition function formula for `qutritEmbeddedMat`. -/
theorem gibbsPartitionFn_qutritEmbeddedMat_eq_sum_residue_algo (β : ℂ) :
    gibbsPartitionFn qutritEmbeddedMat β =
      4 * ∑ s ∈ spectrumFinset qutritEmbeddedMat, TauCeti.Contour.residue
        (fun z ↦ Complex.exp (-β * z) *
          _root_.resolvent (pauliAlgoMatrix qutritCoeff qutritKeyEquiv) z 0 0) s := by
  rw [qutritEmbeddedMat_eq_pauliHamiltonian]
  have h := gibbsPartitionFn_pauliHamiltonian_eq_sum_residue zero_notMem_qutritClosureSupport
    isPauliComposeClosed_qutritClosureSupport qutritCoeff qutritKeyEquiv β
  simpa [qubitHilbertDim_def] using h

/-- The Hilbert-space dimension of five qutrits $\widetilde{\mathcal{H}}^{\otimes 5}$ is
$3^5 = 243$. -/
theorem card_fiveQutrit : Fintype.card (Fin 5 → Fin 3) = 243 := by simp

/-- The Hilbert-space dimension of eight qubits $\mathcal{H}_8$ is $2^8 = 256$. -/
theorem qubitHilbertDim_eight : qubitHilbertDim 8 = 256 := by
  rw [qubitHilbertDim_def]; norm_num

/-- Five qutrits embed into eight qubits: $243 < 256$. -/
theorem card_fiveQutrit_lt_qubitHilbertDim_eight :
    Fintype.card (Fin 5 → Fin 3) < qubitHilbertDim 8 := by
  rw [card_fiveQutrit, qubitHilbertDim_eight]; norm_num

/-- Base-3 integer encoding of a five-qutrit computational-basis state in `{0, ..., 242}`. -/
def fiveQutritToNat (f : Fin 5 → Fin 3) : ℕ :=
  ((((((f 4).1 * 3 + (f 3).1) * 3 + (f 2).1) * 3 + (f 1).1) * 3) + (f 0).1)

/-- Eight-bit binary encoding of a natural number `< 256`. -/
def natToEightBits (n : ℕ) : Fin 8 → Bool :=
  ![decide (n % 2 = 1), decide ((n / 2) % 2 = 1), decide ((n / 4) % 2 = 1),
    decide ((n / 8) % 2 = 1), decide ((n / 16) % 2 = 1), decide ((n / 32) % 2 = 1),
    decide ((n / 64) % 2 = 1), decide ((n / 128) % 2 = 1)]

/-- Every base-3 five-qutrit encoding is strictly less than `256`. -/
theorem fiveQutritToNat_lt (f : Fin 5 → Fin 3) : fiveQutritToNat f < 256 := by
  have h0 := (f 0).isLt; have h1 := (f 1).isLt; have h2 := (f 2).isLt
  have h3 := (f 3).isLt; have h4 := (f 4).isLt
  dsimp only [fiveQutritToNat]; omega

/-- The base-3 encoding `fiveQutritToNat` is injective. -/
theorem fiveQutritToNat_injective : Function.Injective fiveQutritToNat := by
  intro f g h
  have hf0 := (f 0).isLt; have hf1 := (f 1).isLt; have hf2 := (f 2).isLt
  have hf3 := (f 3).isLt; have hf4 := (f 4).isLt
  have hg0 := (g 0).isLt; have hg1 := (g 1).isLt; have hg2 := (g 2).isLt
  have hg3 := (g 3).isLt; have hg4 := (g 4).isLt
  dsimp only [fiveQutritToNat] at h
  have h0 : (f 0).1 = (g 0).1 := by omega
  have h1 : (f 1).1 = (g 1).1 := by omega
  have h2 : (f 2).1 = (g 2).1 := by omega
  have h3 : (f 3).1 = (g 3).1 := by omega
  have h4 : (f 4).1 = (g 4).1 := by omega
  funext i
  match i with
  | 0 => exact Fin.ext h0 | 1 => exact Fin.ext h1 | 2 => exact Fin.ext h2
  | 3 => exact Fin.ext h3 | 4 => exact Fin.ext h4

/-- Eight-bit binary encoding `natToEightBits` is injective on `{0, ..., 255}`. -/
theorem natToEightBits_injOn {m n : ℕ} (hm : m < 256) (hn : n < 256)
    (h : natToEightBits m = natToEightBits n) : m = n := by
  have hstep : ∀ (d : ℕ), m / (d * 2) = n / (d * 2) →
      ((m / d) % 2 = 1 ↔ (n / d) % 2 = 1) → m / d = n / d := fun d hq hb ↦ by
    rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at hq
    omega
  have d7 : m / 128 = n / 128 :=
    hstep 128 (by omega) (by simpa [natToEightBits] using congrFun h 7)
  have d6 : m / 64 = n / 64 := hstep 64 d7 (by simpa [natToEightBits] using congrFun h 6)
  have d5 : m / 32 = n / 32 := hstep 32 d6 (by simpa [natToEightBits] using congrFun h 5)
  have d4 : m / 16 = n / 16 := hstep 16 d5 (by simpa [natToEightBits] using congrFun h 4)
  have d3 : m / 8 = n / 8 := hstep 8 d4 (by simpa [natToEightBits] using congrFun h 3)
  have d2 : m / 4 = n / 4 := hstep 4 d3 (by simpa [natToEightBits] using congrFun h 2)
  have d1 : m / 2 = n / 2 := hstep 2 d2 (by simpa [natToEightBits] using congrFun h 1)
  simpa using hstep 1 d1 (by simpa [natToEightBits] using congrFun h 0)

/-- Explicit basis embedding of five qutrits into eight qubits (`243 < 256`). -/
def fiveQutritBitEmbed : (Fin 5 → Fin 3) ↪ (Fin 8 → Bool) where
  toFun f := natToEightBits (fiveQutritToNat f)
  inj' f g h := fiveQutritToNat_injective
    (natToEightBits_injOn (fiveQutritToNat_lt f) (fiveQutritToNat_lt g) h)

/-- Definitional equation for `fiveQutritBitEmbed`. -/
theorem fiveQutritBitEmbed_def (f : Fin 5 → Fin 3) :
    fiveQutritBitEmbed f = natToEightBits (fiveQutritToNat f) := rfl

/-- Existence of a computational-basis embedding `(Fin 5 → Fin 3) ↪ (Fin 8 → Bool)`. -/
theorem nonempty_fiveQutritBitEmbed : Nonempty ((Fin 5 → Fin 3) ↪ (Fin 8 → Bool)) :=
  ⟨fiveQutritBitEmbed⟩

/-- Isometric Hilbert-space embedding $\widetilde{\mathcal{H}}^{\otimes 5} \hookrightarrow
\mathcal{H}_8$. -/
noncomputable def fiveQutritEmbed :
    EuclideanSpace ℂ (Fin 5 → Fin 3) →ₗᵢ[ℂ] QubitSpace 8 :=
  LinearIsometry.piLpExtendByZero 2 ℂ ℂ fiveQutritBitEmbed

/-- Definitional equation for `fiveQutritEmbed`. -/
theorem fiveQutritEmbed_def :
    fiveQutritEmbed = LinearIsometry.piLpExtendByZero 2 ℂ ℂ fiveQutritBitEmbed := rfl

end QutritEmbedding

end Papers.arxiv_2509_08600
