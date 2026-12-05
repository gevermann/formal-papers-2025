module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdessatar Souissi, Amenallah Andolsi, "A
   Hidden Quantum Markov model framework for Entanglement and Topological Order in the AKLT
   Chain", arXiv:2512.18642 (v1), https://arxiv.org/abs/2512.18642. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_18642.Defs

/-!
# AKLT Transition Expectations, Spin-1 Algebra, and Dual Channels

Proves the structural properties of Stinespring transition expectations, the spin-$1$
$\mathfrak{su}(2)$ algebra, Clebsch–Gordan triplet projection, AKLT ground-state eigenvector
property, the bi-stochastic AKLT transfer channel and its Pauli spectrum, the hidden transition
expectation and encoding channel, the emission transition expectation and dual channel, and the
AKLT HQMM instantiation, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_18642.IsUnitalMap.stinespringMap`,
  `Papers.arxiv_2512_18642.isCompletelyPositiveMap_stinespringMap`,
  `Papers.arxiv_2512_18642.isTransitionExpectation_stinespringMap`,
  `Papers.arxiv_2512_18642.adjointMap_stinespringMap`: general Stinespring transition
  expectation and Hilbert–Schmidt duality lemmas.
* `Papers.arxiv_2512_18642.spin1X_comm_spin1Y`, `spin1_casimir`,
  `tripletProj_mul_conjTranspose`, `tripletProj_conjTranspose_mul`, `spin2Projector`,
  `akltHamiltonian_mulVec_akltPeriodicVector`: spin-$1$ $\mathfrak{su}(2)$ algebra,
  Clebsch–Gordan projection, spin-$2$ bond projector, and AKLT ground-state eigenvector equation.
* `Papers.arxiv_2512_18642.isQuantumChannel_akltChannel`, `akltChannel_eq`,
  `akltChannel_iterate`: Kraus completeness, bi-stochasticity, self-adjointness, Pauli spectrum,
  and iterate contraction of the AKLT transfer channel.
* `Papers.arxiv_2512_18642.isTransitionExpectation_akltHiddenExpectation`,
  `isQuantumChannel_akltEncodingChannel`, `akltEncodingChannel_diagonal_qubit`,
  `akltHiddenExpectation_comp_akltEncodingChannel`: Lemma 3.1 and Remark 3.2.
* `Papers.arxiv_2512_18642.isTransitionExpectation_akltEmissionExpectation`,
  `akltEmissionExpectation_kronecker`, `adjointMap_akltEmissionExpectation`,
  `akltEmissionDual_eq`: Lemma 3.3 and counterexamples for the Eq. 14 / line-520 errata.
* `Papers.arxiv_2512_18642.akltHQMM`, `akltTraceState`,
  `isQuantumState_akltTraceState`: AKLT HQMM triplet and stationary trace state.

## Source correspondence

Formalizes Section 2.2 and
Section 3 (`\label{Sect_HQMM_AKLT}`,
Remark 3.2) of
`arXiv:2512.18642v1` (`HQMM_associated_with_AKLT.tex`).

## Formalization Notes

* In `\label{eq:EOH}` (Eq. 14), `HQMM_associated_with_AKLT.tex` equates
  $W^\dagger (X \otimes Y) W$ (with $W\xi = \sum_k A_k \xi \otimes \lvert k \rangle$,
  `obsIsometry`) to $\sum_{k,k'} \langle k' \rvert Y \lvert k \rangle A_k X A_{k'}^\dagger$.
  In fact `stinespringMap obsIsometry (X ⊗ₖ Y)` gives
  $\sum_{k,k'} \langle k \rvert Y \lvert k' \rangle A_k^\dagger X A_{k'}$, while the dual
  `\label{eq:EOH_dual}` and downstream theorems use `akltEmissionExpectation`, i.e.,
  `stinespringMap emissionIsometry (X ⊗ₖ Y) =`
  $\sum_{k,k'} \langle k \rvert Y \lvert k' \rangle A_k X A_{k'}^\dagger$. Concrete
  counterexamples (`X = 1`, `Y = Matrix.single 0 1 1`) show all three expressions differ.
* In the proof of `\label{lem:emission_transition}` (line 520 of `HQMM_associated_with_AKLT.tex`),
  $W Z W^\dagger$ is expanded as $\sum_{k,k'} A_k Z A_{k'}^\dagger \otimes \lvert k \rangle
  \langle k' \rvert$ (`obsIsometry * Z * obsIsometryᴴ`), whereas `\label{eq:EOH_dual}` equals
  `emissionIsometry * Z * emissionIsometryᴴ`. A concrete counterexample
  (`Z = Matrix.single 0 0 1`) proves `obsIsometry * Z * obsIsometryᴴ ≠ akltEmissionDual Z`.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_18642

open Matrix Complex
open scoped ComplexOrder Kronecker Matrix

/-! ### Part 1: Unital, Completely Positive, and Stinespring Channel Helpers -/

section ChannelHelpers

/-- The identity linear map is unital. -/
theorem isUnitalMap_id {m : Type*} [DecidableEq m] :
    IsUnitalMap (LinearMap.id : Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ) := by
  rw [isUnitalMap_iff, LinearMap.id_apply]

/-- Composition of unital maps is unital. -/
theorem IsUnitalMap.comp {m n p : Type*} [DecidableEq m] [DecidableEq n] [DecidableEq p]
    {Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix p p ℂ} {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hΨ : IsUnitalMap Ψ) (hΦ : IsUnitalMap Φ) : IsUnitalMap (Ψ.comp Φ) := by
  rw [isUnitalMap_iff] at hΨ hΦ ⊢; rw [LinearMap.comp_apply, hΦ, hΨ]

/-- Composition of completely positive maps is completely positive. -/
theorem IsCompletelyPositiveMap.comp {m n p : Type*}
    {Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix p p ℂ} {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hΨ : Matrix.IsCompletelyPositiveMap Ψ) (hΦ : Matrix.IsCompletelyPositiveMap Φ) :
    Matrix.IsCompletelyPositiveMap (Ψ.comp Φ) := by
  rw [Matrix.isCompletelyPositiveMap_iff] at hΨ hΦ ⊢
  intro k X hX; rw [Matrix.idTensorMap_comp, LinearMap.comp_apply]; exact hΨ k (hΦ k hX)

/-- Reindexing a matrix by an index equivalence preserves unitality. -/
theorem IsUnitalMap.submatrix_equiv {m n : Type*} [DecidableEq m] [DecidableEq n] (e : m ≃ n) :
    IsUnitalMap
      ({ toFun := fun X : Matrix n n ℂ ↦ X.submatrix e e
         map_add' := fun _ _ ↦ by ext _ _; simp
         map_smul' := fun _ _ ↦ by ext _ _; simp } : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) := by
  rw [isUnitalMap_iff]; ext i j; simp [Matrix.one_apply, e.injective.eq_iff]

/-- Reindexing a matrix by an index equivalence is completely positive. -/
theorem isCompletelyPositiveMap_submatrix_equiv {m n : Type*} (e : m ≃ n) :
    Matrix.IsCompletelyPositiveMap
      ({ toFun := fun X : Matrix n n ℂ ↦ X.submatrix e e
         map_add' := fun _ _ ↦ by ext _ _; simp
         map_smul' := fun _ _ ↦ by ext _ _; simp } : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) := by
  rw [Matrix.isCompletelyPositiveMap_iff]
  intro k X hX; exact hX.submatrix (Equiv.prodCongr (Equiv.refl (Fin k)) e)

/-- Tensor amplification `Matrix.idTensorMap K Φ` preserves unitality. -/
theorem IsUnitalMap.idTensorMap {m n : Type*} (K : Type*) [DecidableEq K]
    [DecidableEq m] [DecidableEq n] {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hΦ : IsUnitalMap Φ) : IsUnitalMap (Matrix.idTensorMap K Φ) := by
  rw [isUnitalMap_iff] at hΦ ⊢; ext ⟨a, i⟩ ⟨b, j⟩; rw [Matrix.idTensorMap_apply]
  by_cases hab : a = b
  · subst hab; rw [show (1 : Matrix (K × m) (K × m) ℂ).submatrix (a, ·) (a, ·) = 1 from
      by ext _ _; simp [Matrix.one_apply], hΦ, Matrix.one_apply, Matrix.one_apply]; simp
  · rw [show (1 : Matrix (K × m) (K × m) ℂ).submatrix (a, ·) (b, ·) = 0 from
      by ext _ _; simp [hab], map_zero, Matrix.zero_apply, Matrix.one_apply]; simp [hab]

/-- Tensor amplification `Matrix.idTensorMap K Φ` preserves complete positivity when `K` is
finite. -/
theorem IsCompletelyPositiveMap.idTensorMap {m n : Type*} (K : Type*) [Finite K]
    {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hΦ : Matrix.IsCompletelyPositiveMap Φ) :
    Matrix.IsCompletelyPositiveMap (Matrix.idTensorMap K Φ) := by
  rw [Matrix.isCompletelyPositiveMap_iff]; intro k X hX
  let e₁ : (Fin k × (K × m)) ≃ ((Fin k × K) × m) :=
    { toFun := fun p ↦ ((p.1, p.2.1), p.2.2), invFun := fun p ↦ (p.1.1, (p.1.2, p.2)),
      left_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl, right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  let e₂ : (Fin k × (K × n)) ≃ ((Fin k × K) × n) :=
    { toFun := fun p ↦ ((p.1, p.2.1), p.2.2), invFun := fun p ↦ (p.1.1, (p.1.2, p.2)),
      left_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl, right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  have heq : Matrix.idTensorMap (Fin k) (Matrix.idTensorMap K Φ) X =
      (Matrix.idTensorMap (Fin k × K) Φ (X.submatrix e₁.symm e₁.symm)).submatrix e₂ e₂ := rfl
  rw [heq]; exact ((hΦ.isPositiveMap_idTensorMap (Fin k × K)) (hX.submatrix e₁.symm)).submatrix e₂

/-- Tensor amplification `tensorIdMap K Φ` preserves unitality. -/
theorem IsUnitalMap.tensorIdMap {H₁ H₂ : Type*} (K : Type*) [DecidableEq K]
    [DecidableEq H₁] [DecidableEq H₂] {Φ : Matrix H₁ H₁ ℂ →ₗ[ℂ] Matrix H₂ H₂ ℂ}
    (hΦ : IsUnitalMap Φ) : IsUnitalMap (Papers.arxiv_2512_18642.tensorIdMap K Φ) := by
  rw [isUnitalMap_iff] at hΦ ⊢; ext ⟨i, c⟩ ⟨j, d⟩; rw [tensorIdMap_apply]
  by_cases hcd : c = d
  · subst hcd; rw [show (1 : Matrix (H₁ × K) (H₁ × K) ℂ).submatrix (·, c) (·, c) = 1 from
      by ext _ _; simp [Matrix.one_apply], hΦ, Matrix.one_apply, Matrix.one_apply]; simp
  · rw [show (1 : Matrix (H₁ × K) (H₁ × K) ℂ).submatrix (·, c) (·, d) = 0 from
      by ext _ _; simp [hcd], map_zero, Matrix.zero_apply, Matrix.one_apply]; simp [hcd]

/-- Tensor amplification `tensorIdMap K Φ` preserves complete positivity when `K` is finite. -/
theorem IsCompletelyPositiveMap.tensorIdMap {H₁ H₂ : Type*} (K : Type*) [Finite K]
    {Φ : Matrix H₁ H₁ ℂ →ₗ[ℂ] Matrix H₂ H₂ ℂ} (hΦ : Matrix.IsCompletelyPositiveMap Φ) :
    Matrix.IsCompletelyPositiveMap (Papers.arxiv_2512_18642.tensorIdMap K Φ) := by
  rw [Matrix.isCompletelyPositiveMap_iff]; intro k X hX
  let e₁ : (Fin k × (H₁ × K)) ≃ ((Fin k × K) × H₁) :=
    { toFun := fun p ↦ ((p.1, p.2.2), p.2.1), invFun := fun p ↦ (p.1.1, (p.2, p.1.2)),
      left_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl, right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  let e₂ : (Fin k × (H₂ × K)) ≃ ((Fin k × K) × H₂) :=
    { toFun := fun p ↦ ((p.1, p.2.2), p.2.1), invFun := fun p ↦ (p.1.1, (p.2, p.1.2)),
      left_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl, right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  have heq : Matrix.idTensorMap (Fin k) (Papers.arxiv_2512_18642.tensorIdMap K Φ) X =
      (Matrix.idTensorMap (Fin k × K) Φ (X.submatrix e₁.symm e₁.symm)).submatrix e₂ e₂ := by
    ext ⟨a, ⟨p, c⟩⟩ ⟨b, ⟨q, d⟩⟩
    simp only [Matrix.idTensorMap_apply, tensorIdMap_apply, Matrix.submatrix_apply]
    exact congrArg (fun M ↦ Φ M p q) (by ext _ _; rfl)
  rw [heq]; exact ((hΦ.isPositiveMap_idTensorMap (Fin k × K)) (hX.submatrix e₁.symm)).submatrix e₂

/-- A transition expectation yields a completely positive, unital map under `tensorIdMap`. -/
theorem IsTransitionExpectation.tensorIdMap {H K : Type*} [DecidableEq H] [DecidableEq K]
    (K' : Type*) [Finite K'] [DecidableEq K']
    {𝓔 : Matrix (H × K) (H × K) ℂ →ₗ[ℂ] Matrix H H ℂ} (h𝓔 : IsTransitionExpectation 𝓔) :
    Matrix.IsCompletelyPositiveMap (Papers.arxiv_2512_18642.tensorIdMap K' 𝓔) ∧
      IsUnitalMap (Papers.arxiv_2512_18642.tensorIdMap K' 𝓔) := by
  rw [isTransitionExpectation_def] at h𝓔
  exact ⟨IsCompletelyPositiveMap.tensorIdMap K' h𝓔.1, h𝓔.2.tensorIdMap K'⟩

/-- Composing a transition expectation with a completely positive, unital map preserves the
transition expectation property. -/
theorem IsTransitionExpectation.comp {H K K' : Type*} [DecidableEq H] [DecidableEq K]
    [DecidableEq K'] {𝓔 : Matrix (H × K) (H × K) ℂ →ₗ[ℂ] Matrix H H ℂ}
    {Φ : Matrix (H × K') (H × K') ℂ →ₗ[ℂ] Matrix (H × K) (H × K) ℂ}
    (h𝓔 : IsTransitionExpectation 𝓔) (hΦ_cp : Matrix.IsCompletelyPositiveMap Φ)
    (hΦ_u : IsUnitalMap Φ) : IsTransitionExpectation (𝓔.comp Φ) := by
  rw [isTransitionExpectation_def] at h𝓔 ⊢
  exact ⟨IsCompletelyPositiveMap.comp h𝓔.1 hΦ_cp, h𝓔.2.comp hΦ_u⟩

private lemma idTensorMap_stinespringMap {n m : Type*} [Fintype n] (k : ℕ) (L : Matrix n m ℂ)
    (X : Matrix (Fin k × n) (Fin k × n) ℂ) :
    Matrix.idTensorMap (Fin k) (stinespringMap L) X =
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ L)ᴴ * X *
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ L) := by
  have hleft (a : Fin k) (i : m) (d : Fin k) (q : n) :
      (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ L)ᴴ * X) (a, i) (d, q) =
        ∑ p : n, Lᴴ i p * X (a, p) (d, q) := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
      Matrix.kronecker_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single a]
    · simp
    · intro c _ hca; simp [hca]
    · simp
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [Matrix.idTensorMap_apply, stinespringMap_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, hleft, Matrix.kronecker_apply, Matrix.one_apply,
    Matrix.submatrix_apply]
  rw [Finset.sum_eq_single b]
  · simp [Finset.sum_mul, mul_assoc]
  · intro d _ hdb; simp [hdb]
  · simp

/-- Any Stinespring compression `M ↦ Lᴴ * M * L` is completely positive. -/
theorem isCompletelyPositiveMap_stinespringMap {n m : Type*} [Fintype n] [Finite m]
    (L : Matrix n m ℂ) : Matrix.IsCompletelyPositiveMap (stinespringMap L) := by
  rw [Matrix.isCompletelyPositiveMap_iff]; intro k X hX
  rw [idTensorMap_stinespringMap k L X]
  exact hX.conjTranspose_mul_mul_same ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ L)

/-- If `Lᴴ * L = 1`, then `stinespringMap L` is unital. -/
theorem IsUnitalMap.stinespringMap {n m : Type*} [Fintype n] [DecidableEq n] [DecidableEq m]
    {L : Matrix n m ℂ} (hL : Lᴴ * L = 1) : IsUnitalMap (stinespringMap L) := by
  rw [isUnitalMap_iff, stinespringMap_apply, Matrix.mul_one, hL]

/-- If `L : Matrix (H × K) H ℂ` is an isometry (`Lᴴ * L = 1`), then `stinespringMap L` is a
transition expectation. -/
theorem isTransitionExpectation_stinespringMap {H K : Type*} [Fintype H] [Fintype K]
    [DecidableEq H] [DecidableEq K] {L : Matrix (H × K) H ℂ} (hL : Lᴴ * L = 1) :
    IsTransitionExpectation (stinespringMap L) := by
  rw [isTransitionExpectation_def]
  exact ⟨isCompletelyPositiveMap_stinespringMap L, IsUnitalMap.stinespringMap hL⟩

private lemma trace_mul_single_eq {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (i j : n) : (M * Matrix.single j i (1 : ℂ)).trace = M i j := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hlj; simp [hlj.symm]
    · simp
  · intro k _ hki; simp [hki.symm]
  · simp

/-- The Hilbert–Schmidt adjoint of `stinespringMap L` is `Matrix.unitaryChannel L`. -/
theorem adjointMap_stinespringMap {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (L : Matrix n m ℂ) : Matrix.adjointMap (stinespringMap L) = Matrix.unitaryChannel L := by
  ext1 P; ext i j
  rw [Matrix.adjointMap_apply, stinespringMap_apply, Matrix.unitaryChannel_apply]
  have hcyc : (P * (Lᴴ * Matrix.single j i (1 : ℂ) * L)).trace =
      ((L * P * Lᴴ) * Matrix.single j i (1 : ℂ)).trace := by
    calc (P * (Lᴴ * Matrix.single j i (1 : ℂ) * L)).trace
        = ((P * Lᴴ * Matrix.single j i (1 : ℂ)) * L).trace := by simp only [Matrix.mul_assoc]
      _ = (L * (P * Lᴴ * Matrix.single j i (1 : ℂ))).trace := Matrix.trace_mul_comm _ L
      _ = ((L * P * Lᴴ) * Matrix.single j i (1 : ℂ)).trace := by simp only [Matrix.mul_assoc]
  rw [hcyc, trace_mul_single_eq]

/-- Hilbert–Schmidt inner product identity for `stinespringMap L` and
`Matrix.unitaryChannel L`. -/
theorem trace_conjTranspose_stinespringMap_mul {n m : Type*} [Fintype n] [Fintype m]
    (L : Matrix n m ℂ) (M : Matrix n n ℂ) (ρ : Matrix m m ℂ) :
    ((stinespringMap L M)ᴴ * ρ).trace = (Mᴴ * Matrix.unitaryChannel L ρ).trace := by
  rw [stinespringMap_apply, Matrix.unitaryChannel_apply, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  calc (Lᴴ * (Mᴴ * (L * ρ))).trace
      = ((Lᴴ * Mᴴ) * (L * ρ)).trace := by simp only [Matrix.mul_assoc]
    _ = ((L * ρ) * (Lᴴ * Mᴴ)).trace := Matrix.trace_mul_comm _ _
    _ = ((L * (ρ * Lᴴ)) * Mᴴ).trace := by simp only [Matrix.mul_assoc]
    _ = (Mᴴ * (L * (ρ * Lᴴ))).trace := Matrix.trace_mul_comm _ Mᴴ

end ChannelHelpers

/-! ### Part 2: Spin-1 Algebra, Clebsch–Gordan Projection, AKLT Hamiltonian, and Channel -/

section Spin1AndAKLTChannel

private lemma sqrt2_sq_c : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  norm_cast; exact Real.sq_sqrt (by norm_num)

private lemma sqrt2_inv_sq_c : ((Real.sqrt 2 : ℂ) ^ 2)⁻¹ = (2⁻¹ : ℂ) := by rw [sqrt2_sq_c]

private lemma sqrt2_inv_pow_cube :
    ((Real.sqrt 2 : ℂ)⁻¹) ^ 3 = (2⁻¹ : ℂ) * (Real.sqrt 2 : ℂ)⁻¹ := by
  rw [pow_succ', inv_pow, sqrt2_sq_c]; ring

private lemma sqrt3_sq_c : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
  norm_cast; exact Real.sq_sqrt (by norm_num)

private lemma sqrt3_inv_sq_c : ((Real.sqrt 3 : ℂ) ^ 2)⁻¹ = (3⁻¹ : ℂ) := by rw [sqrt3_sq_c]

private lemma sqrt3_inv_pow_sq : ((Real.sqrt 3 : ℂ)⁻¹) ^ 2 = (3⁻¹ : ℂ) := by
  rw [inv_pow, sqrt3_sq_c]

private lemma sqrt4_c : (Real.sqrt 4 : ℂ) = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num

private lemma spin1X_apply (i j : Fin 3) :
    spin1X i j =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then
        (Real.sqrt 2 : ℂ)⁻¹ else 0 := by
  rw [spin1X_def]; fin_cases i <;> fin_cases j <;> simp [Matrix.single]

private lemma spin1Y_apply (i j : Fin 3) :
    spin1Y i j =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) then -I * (Real.sqrt 2 : ℂ)⁻¹
      else if (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 1) then I * (Real.sqrt 2 : ℂ)⁻¹ else 0 := by
  rw [spin1Y_def]
  have hinv : ((Real.sqrt 2 : ℂ) * I)⁻¹ = -I * (Real.sqrt 2 : ℂ)⁻¹ := by
    rw [mul_inv, inv_I, mul_comm]
  fin_cases i <;> fin_cases j <;> simp [Matrix.single, hinv]

private lemma spin1Z_apply (i j : Fin 3) :
    spin1Z i j = if i = 0 ∧ j = 0 then 1 else if i = 2 ∧ j = 2 then -1 else 0 := by
  rw [spin1Z_def]; fin_cases i <;> fin_cases j <;> simp

/-- `spin1X` is Hermitian. -/
theorem isHermitian_spin1X : spin1X.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [spin1X_apply]

/-- `spin1Y` is Hermitian. -/
theorem isHermitian_spin1Y : spin1Y.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [spin1Y_apply]

/-- `spin1Z` is Hermitian. -/
theorem isHermitian_spin1Z : spin1Z.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [spin1Z_apply]

/-- Spin-$1$ $\mathfrak{su}(2)$ commutation relation $[S^x, S^y] = i S^z$. -/
theorem spin1X_comm_spin1Y : spin1X * spin1Y - spin1Y * spin1X = I • spin1Z := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_three, spin1X_apply, spin1Y_apply, spin1Z_apply] <;>
    norm_num <;> ring_nf <;> norm_num [sqrt2_inv_sq_c, Complex.I_sq] <;> ring

/-- Spin-$1$ $\mathfrak{su}(2)$ commutation relation $[S^y, S^z] = i S^x$. -/
theorem spin1Y_comm_spin1Z : spin1Y * spin1Z - spin1Z * spin1Y = I • spin1X := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_three, spin1Y_apply, spin1Z_apply, spin1X_apply] <;> norm_num

/-- Spin-$1$ $\mathfrak{su}(2)$ commutation relation $[S^z, S^x] = i S^y$. -/
theorem spin1Z_comm_spin1X : spin1Z * spin1X - spin1X * spin1Z = I • spin1Y := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_three, spin1Z_apply, spin1X_apply, spin1Y_apply] <;>
    norm_num <;> ring_nf <;> norm_num [Complex.I_sq]

/-- Spin-$1$ Casimir identity $(S^x)^2 + (S^y)^2 + (S^z)^2 = 2 I_3$. -/
theorem spin1_casimir : spin1X ^ 2 + spin1Y ^ 2 + spin1Z ^ 2 = (2 : ℂ) • 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [sq, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Fin.sum_univ_three, spin1X_apply, spin1Y_apply, spin1Z_apply] <;>
    norm_num <;> ring_nf <;> norm_num [sqrt2_inv_sq_c, Complex.I_sq]

private lemma tripletProj_apply (k : Fin 3) (p : Fin 2 × Fin 2) :
    tripletProj k p =
      if k = 0 ∧ p = (0, 0) then 1
      else if k = 1 ∧ (p = (0, 1) ∨ p = (1, 0)) then (Real.sqrt 2 : ℂ)⁻¹
      else if k = 2 ∧ p = (1, 1) then 1 else 0 := by
  rw [tripletProj_def]; rcases p with ⟨a, b⟩
  fin_cases k <;> fin_cases a <;> fin_cases b <;> simp

/-- `tripletProj * tripletProjᴴ = 1`, establishing that `tripletProj` is a co-isometry. -/
theorem tripletProj_mul_conjTranspose : tripletProj * tripletProjᴴ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, tripletProj_apply] <;>
    norm_num [← sq, sqrt2_inv_sq_c]

/-- `tripletProjᴴ * tripletProj = symmetricProjector`. -/
theorem tripletProj_conjTranspose_mul : tripletProjᴴ * tripletProj = symmetricProjector := by
  rw [symmetricProjector_def]; ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.one_apply,
      ketBra_apply, bellSinglet_apply, Fin.sum_univ_three, tripletProj_apply] <;>
    norm_num [← sq, sqrt2_inv_sq_c]

/-- `symmetricProjector` is Hermitian. -/
theorem isHermitian_symmetricProjector : symmetricProjector.IsHermitian := by
  rw [← tripletProj_conjTranspose_mul]; exact isHermitian_conjTranspose_mul_self tripletProj

/-- `symmetricProjector` is idempotent. -/
theorem symmetricProjector_mul_self :
    symmetricProjector * symmetricProjector = symmetricProjector := by
  rw [← tripletProj_conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc tripletProj,
    tripletProj_mul_conjTranspose, Matrix.one_mul]

/-- `symmetricProjector` annihilates the singlet state `bellSinglet`. -/
theorem symmetricProjector_mulVec_bellSinglet : symmetricProjector *ᵥ bellSinglet = 0 := by
  rw [symmetricProjector_def]; ext ⟨a, b⟩
  fin_cases a <;> fin_cases b <;>
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply, ketBra_apply,
      bellSinglet_apply, Pi.zero_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;>
    norm_num <;> ring_nf <;> rw [sqrt2_inv_pow_cube] <;> ring

private lemma spin1BondDot_apply (p q : Fin 3 × Fin 3) :
    spin1BondDot p q =
      if p = (0, 0) ∧ q = (0, 0) then 1 else if p = (2, 2) ∧ q = (2, 2) then 1
      else if p = (0, 2) ∧ q = (0, 2) then -1 else if p = (2, 0) ∧ q = (2, 0) then -1
      else if (p = (0, 1) ∧ q = (1, 0)) ∨ (p = (1, 0) ∧ q = (0, 1)) ∨
          (p = (1, 2) ∧ q = (2, 1)) ∨ (p = (2, 1) ∧ q = (1, 2)) ∨
          (p = (0, 2) ∧ q = (1, 1)) ∨ (p = (1, 1) ∧ q = (0, 2)) ∨
          (p = (1, 1) ∧ q = (2, 0)) ∨ (p = (2, 0) ∧ q = (1, 1)) then 1 else 0 := by
  rw [spin1BondDot_def]; rcases p with ⟨a₁, a₂⟩; rcases q with ⟨b₁, b₂⟩
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
    simp [spin1X_apply, spin1Y_apply, spin1Z_apply] <;>
    ring_nf <;> norm_num [sqrt2_inv_sq_c, Complex.I_sq]

private lemma spin1BondDot_sq_apply (p q : Fin 3 × Fin 3) :
    (spin1BondDot * spin1BondDot) p q =
      if (p = (0, 2) ∧ q = (0, 2)) ∨ (p = (1, 1) ∧ q = (1, 1)) ∨
          (p = (2, 0) ∧ q = (2, 0)) then 2
      else if (p = (0, 2) ∧ q = (1, 1)) ∨ (p = (1, 1) ∧ q = (0, 2)) ∨
          (p = (1, 1) ∧ q = (2, 0)) ∨ (p = (2, 0) ∧ q = (1, 1)) then -1
      else if p = q ∨ (p = (0, 2) ∧ q = (2, 0)) ∨ (p = (2, 0) ∧ q = (0, 2)) then 1 else 0 := by
  rcases p with ⟨a₁, a₂⟩; rcases q with ⟨b₁, b₂⟩
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three, spin1BondDot_apply] <;>
    norm_num

private lemma spin1BondDot_cubic :
    (spin1BondDot - 1) * (spin1BondDot + 1) * (spin1BondDot + (2 : ℂ) • 1) = 0 := by
  have hpoly : (spin1BondDot - 1) * (spin1BondDot + 1) * (spin1BondDot + (2 : ℂ) • 1) =
      spin1BondDot * (spin1BondDot * spin1BondDot) + (2 : ℂ) • (spin1BondDot * spin1BondDot) -
        spin1BondDot - (2 : ℂ) • 1 := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, ← Matrix.mul_assoc]; module
  rw [hpoly]; ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three, spin1BondDot_apply] <;>
    norm_num

/-- Orthogonal projector onto the spin-$2$ subspace of $\mathcal{H}_1 \otimes \mathcal{H}_1$. -/
def spin2Projector : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  (2⁻¹ : ℂ) • (akltBondInteraction + (2 / 3 : ℂ) • 1)

theorem spin2Projector_def :
    spin2Projector = (2⁻¹ : ℂ) • (akltBondInteraction + (2 / 3 : ℂ) • 1) := by rfl

private lemma spin2Projector_eq_factor :
    spin2Projector = (6⁻¹ : ℂ) • ((spin1BondDot + 1) * (spin1BondDot + (2 : ℂ) • 1)) := by
  rw [spin2Projector_def, akltBondInteraction_def]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  module

/-- `spin1BondDot` is Hermitian. -/
theorem isHermitian_spin1BondDot : spin1BondDot.IsHermitian := by
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;> simp [spin1BondDot_apply]

/-- `akltBondInteraction` is Hermitian. -/
theorem isHermitian_akltBondInteraction : akltBondInteraction.IsHermitian := by
  rw [akltBondInteraction_def, Matrix.IsHermitian, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, isHermitian_spin1BondDot.eq]
  simp

/-- `spin2Projector` is Hermitian. -/
theorem isHermitian_spin2Projector : spin2Projector.IsHermitian := by
  rw [spin2Projector_def, Matrix.IsHermitian, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    isHermitian_akltBondInteraction.eq]
  simp

/-- `spin2Projector` is idempotent. -/
theorem spin2Projector_mul_self : spin2Projector * spin2Projector = spin2Projector := by
  rw [spin2Projector_eq_factor]
  have hrem : (spin1BondDot + 1) * (spin1BondDot + (2 : ℂ) • 1) *
      ((spin1BondDot + 1) * (spin1BondDot + (2 : ℂ) • 1)) -
      (6 : ℂ) • ((spin1BondDot + 1) * (spin1BondDot + (2 : ℂ) • 1)) =
      (spin1BondDot + (4 : ℂ) • 1) *
        ((spin1BondDot - 1) * (spin1BondDot + 1) * (spin1BondDot + (2 : ℂ) • 1)) := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one, ← Matrix.mul_assoc]; module
  rw [spin1BondDot_cubic, Matrix.mul_zero, sub_eq_zero] at hrem
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hrem, smul_smul]; norm_num

/-- `spin2Projector` has trace $5$, matching $\dim(\mathrm{spin}\text{-}2) = 5$. -/
theorem trace_spin2Projector : spin2Projector.trace = 5 := by
  rw [spin2Projector_def, akltBondInteraction_def]
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_three,
    Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul,
    spin1BondDot_apply, spin1BondDot_sq_apply]
  norm_num

/-- Spectral decomposition of `akltBondInteraction`: $+4/3$ on `spin2Projector` and $-2/3$ on its
complement. -/
theorem akltBondInteraction_eq_spin2Projector :
    akltBondInteraction =
      (4 / 3 : ℂ) • spin2Projector - (2 / 3 : ℂ) • (1 - spin2Projector) := by
  rw [spin2Projector_def]; module

/-- `akltBondInteraction` acts as $+4/3$ on `spin2Projector`. -/
theorem akltBondInteraction_mul_spin2Projector :
    akltBondInteraction * spin2Projector = (4 / 3 : ℂ) • spin2Projector := by
  conv_lhs => rw [akltBondInteraction_eq_spin2Projector]
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul,
    spin2Projector_mul_self, sub_self, smul_zero, sub_zero]

/-- `akltBondInteraction` acts as $-2/3$ on `1 - spin2Projector`. -/
theorem akltBondInteraction_mul_one_sub_spin2Projector :
    akltBondInteraction * (1 - spin2Projector) = -(2 / 3 : ℂ) • (1 - spin2Projector) := by
  conv_lhs => rw [akltBondInteraction_eq_spin2Projector]
  have horth : spin2Projector * (1 - spin2Projector) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, spin2Projector_mul_self, sub_self]
  have hidem : (1 - spin2Projector) * (1 - spin2Projector) = 1 - spin2Projector := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
      spin2Projector_mul_self, sub_self, sub_zero]
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, horth, hidem, smul_zero, zero_sub,
    neg_smul]

/-- Total two-site spin Casimir operator $\vec{S}_{\mathrm{tot}}^2$ on
$\mathcal{H}_1 \otimes \mathcal{H}_1$. -/
def spin1TotalSq : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  (spin1X ⊗ₖ 1 + 1 ⊗ₖ spin1X) ^ 2 + (spin1Y ⊗ₖ 1 + 1 ⊗ₖ spin1Y) ^ 2 +
    (spin1Z ⊗ₖ 1 + 1 ⊗ₖ spin1Z) ^ 2

theorem spin1TotalSq_def :
    spin1TotalSq = (spin1X ⊗ₖ 1 + 1 ⊗ₖ spin1X) ^ 2 + (spin1Y ⊗ₖ 1 + 1 ⊗ₖ spin1Y) ^ 2 +
      (spin1Z ⊗ₖ 1 + 1 ⊗ₖ spin1Z) ^ 2 := by rfl

private lemma sq_add_kronecker_one (A : Matrix (Fin 3) (Fin 3) ℂ) :
    (A ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ) + (1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ A) ^ 2 =
      (A ^ 2) ⊗ₖ 1 + 1 ⊗ₖ (A ^ 2) + (2 : ℂ) • (A ⊗ₖ A) := by
  rw [sq, add_mul, mul_add, mul_add, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp only [Matrix.one_mul, Matrix.mul_one, one_pow, ← sq, two_smul]; abel

/-- Identity $\vec{S}_{\mathrm{tot}}^2 = 4 I + 2 \vec{S}_1 \cdot \vec{S}_2$. -/
theorem spin1TotalSq_eq : spin1TotalSq = (4 : ℂ) • 1 + (2 : ℂ) • spin1BondDot := by
  rw [spin1TotalSq_def, sq_add_kronecker_one, sq_add_kronecker_one, sq_add_kronecker_one,
    spin1BondDot_def]
  have hc1 : (spin1X ^ 2) ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ) + (spin1Y ^ 2) ⊗ₖ 1 +
      (spin1Z ^ 2) ⊗ₖ 1 = (2 : ℂ) • 1 := by
    rw [← Matrix.add_kronecker, ← Matrix.add_kronecker, spin1_casimir, Matrix.smul_kronecker,
      Matrix.one_kronecker_one]
  have hc2 : (1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ (spin1X ^ 2) + 1 ⊗ₖ (spin1Y ^ 2) +
      1 ⊗ₖ (spin1Z ^ 2) = (2 : ℂ) • 1 := by
    rw [← Matrix.kronecker_add, ← Matrix.kronecker_add, spin1_casimir, Matrix.kronecker_smul,
      Matrix.one_kronecker_one]
  calc (spin1X ^ 2) ⊗ₖ 1 + 1 ⊗ₖ (spin1X ^ 2) + (2 : ℂ) • (spin1X ⊗ₖ spin1X) +
        ((spin1Y ^ 2) ⊗ₖ 1 + 1 ⊗ₖ (spin1Y ^ 2) + (2 : ℂ) • (spin1Y ⊗ₖ spin1Y)) +
        ((spin1Z ^ 2) ⊗ₖ 1 + 1 ⊗ₖ (spin1Z ^ 2) + (2 : ℂ) • (spin1Z ⊗ₖ spin1Z))
      = ((spin1X ^ 2) ⊗ₖ 1 + (spin1Y ^ 2) ⊗ₖ 1 + (spin1Z ^ 2) ⊗ₖ 1) +
          (1 ⊗ₖ (spin1X ^ 2) + 1 ⊗ₖ (spin1Y ^ 2) + 1 ⊗ₖ (spin1Z ^ 2)) +
          (2 : ℂ) • (spin1X ⊗ₖ spin1X + spin1Y ⊗ₖ spin1Y + spin1Z ⊗ₖ spin1Z) := by
          simp only [smul_add]; abel
    _ = (4 : ℂ) • 1 + (2 : ℂ) • (spin1X ⊗ₖ spin1X + spin1Y ⊗ₖ spin1Y + spin1Z ⊗ₖ spin1Z) := by
          rw [hc1, hc2, ← add_smul]; norm_num

/-- `spin2Projector` projects onto the $S_{\mathrm{tot}} = 2$ eigenspace
($\vec{S}_{\mathrm{tot}}^2 = 6$). -/
theorem spin1TotalSq_mul_spin2Projector :
    spin1TotalSq * spin2Projector = (6 : ℂ) • spin2Projector := by
  rw [spin1TotalSq_eq, spin2Projector_eq_factor]
  have h : ((4 : ℂ) • 1 + (2 : ℂ) • spin1BondDot) *
      ((6⁻¹ : ℂ) • ((spin1BondDot + 1) * (spin1BondDot + (2 : ℂ) • 1))) -
      (6 : ℂ) • ((6⁻¹ : ℂ) • ((spin1BondDot + 1) * (spin1BondDot + (2 : ℂ) • 1))) =
      (3⁻¹ : ℂ) • ((spin1BondDot - 1) * (spin1BondDot + 1) * (spin1BondDot + (2 : ℂ) • 1)) := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      smul_add, smul_sub, smul_smul, Matrix.one_mul, Matrix.mul_one, ← Matrix.mul_assoc]; module
  rw [spin1BondDot_cubic, smul_zero, sub_eq_zero] at h; exact h

/-- `1 - spin2Projector` projects onto the $S_{\mathrm{tot}} \in \{0, 1\}$ sector. -/
theorem spin1TotalSq_compl_eq_zero :
    spin1TotalSq * (spin1TotalSq - (2 : ℂ) • 1) * (1 - spin2Projector) = 0 := by
  rw [spin1TotalSq_eq, spin2Projector_eq_factor]
  have h : ((4 : ℂ) • 1 + (2 : ℂ) • spin1BondDot) *
      (((4 : ℂ) • 1 + (2 : ℂ) • spin1BondDot) - (2 : ℂ) • 1) *
      (1 - (6⁻¹ : ℂ) • ((spin1BondDot + 1) * (spin1BondDot + (2 : ℂ) • 1))) =
      -((2 / 3 : ℂ) • (spin1BondDot + (4 : ℂ) • 1)) *
        ((spin1BondDot - 1) * (spin1BondDot + 1) * (spin1BondDot + (2 : ℂ) • 1)) := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.neg_mul, smul_add, smul_sub, smul_neg, smul_smul, Matrix.one_mul,
      Matrix.mul_one, ← Matrix.mul_assoc]; module
  rw [h, spin1BondDot_cubic, Matrix.mul_zero]

/-- Casimir polynomial formula for `akltBondInteraction`. -/
theorem akltBondInteraction_eq_spin1TotalSq :
    akltBondInteraction =
      (12⁻¹ : ℂ) • (spin1TotalSq * (spin1TotalSq - (2 : ℂ) • 1)) - (2 / 3 : ℂ) • 1 := by
  rw [akltBondInteraction_def, spin1TotalSq_eq]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul,
    smul_add, smul_sub, smul_smul, Matrix.one_mul, Matrix.mul_one]; module

/-- Singlet-contraction link between `tripletProj` and `akltMatrix`. -/
theorem akltMatrix_eq_tripletProj_singlet (k : Fin 3) (a b : Fin 2) :
    akltMatrix k a b =
      -(Real.sqrt (4 / 3) : ℂ) * ∑ l : Fin 2, ∑ r : Fin 2, ∑ c : Fin 2,
        sigmaZ a l * tripletProj k (l, r) * bellSinglet (r, c) * sigmaZ c b := by
  have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := by norm_cast; positivity
  have hs3 : (Real.sqrt 3 : ℂ) ≠ 0 := by norm_cast; positivity
  fin_cases k <;> fin_cases a <;> fin_cases b <;>
    simp [tripletProj_apply] <;> field_simp [hs2, hs3] <;>
    norm_num [sqrt2_sq_c, sqrt4_c]

/-- Every two-site AKLT MPS matrix product lies in the kernel of `akltBondInteraction + 2/3`. -/
theorem akltBondInteraction_add_two_thirds_mulVec_akltMatrix_prod (a b : Fin 2) :
    (akltBondInteraction + (2 / 3 : ℂ) • 1) *ᵥ
      (fun p : Fin 3 × Fin 3 ↦ (akltMatrix p.1 * akltMatrix p.2) a b) = 0 := by
  have hs23 : (Real.sqrt (2 / 3) : ℂ) * Real.sqrt (1 / 3) = Real.sqrt 2 / 3 := by
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by norm_num),
      show (2 / 3 : ℝ) * (1 / 3) = 2 / 9 by norm_num, Real.sqrt_div (by norm_num),
      show Real.sqrt 9 = 3 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    norm_num
  have hs22 : (Real.sqrt (2 / 3) : ℂ) * Real.sqrt (2 / 3) = 2 / 3 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hs11 : (Real.sqrt (1 / 3) : ℂ) * Real.sqrt (1 / 3) = 1 / 3 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hmul : akltBondInteraction + (2 / 3 : ℂ) • 1 =
      (3⁻¹ : ℂ) • (spin1BondDot * spin1BondDot + (3 : ℂ) • spin1BondDot + (2 : ℂ) • 1) := by
    rw [akltBondInteraction_def]; simp only [smul_add, smul_smul]; module
  have hcoeff (q₁ q₂ : Fin 3) : (akltMatrix q₁ * akltMatrix q₂) a b =
      if q₁ = 0 ∧ q₂ = 1 then if a = 0 ∧ b = 1 then -(Real.sqrt 2 / 3 : ℂ) else 0
      else if q₁ = 0 ∧ q₂ = 2 then if a = 0 ∧ b = 0 then -(2 / 3 : ℂ) else 0
      else if q₁ = 1 ∧ q₂ = 0 then if a = 0 ∧ b = 1 then (Real.sqrt 2 / 3 : ℂ) else 0
      else if q₁ = 1 ∧ q₂ = 1 then if a = b then (1 / 3 : ℂ) else 0
      else if q₁ = 1 ∧ q₂ = 2 then if a = 1 ∧ b = 0 then (Real.sqrt 2 / 3 : ℂ) else 0
      else if q₁ = 2 ∧ q₂ = 0 then if a = 1 ∧ b = 1 then -(2 / 3 : ℂ) else 0
      else if q₁ = 2 ∧ q₂ = 1 then if a = 1 ∧ b = 0 then -(Real.sqrt 2 / 3 : ℂ) else 0
      else 0 := by
    fin_cases q₁ <;> fin_cases q₂ <;> fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply] <;> ring_nf <;>
      norm_num [sqrt2_sq_c, sqrt3_inv_sq_c] <;> ring
  rw [hmul]; ext ⟨p₁, p₂⟩
  simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.smul_apply,
    Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
  suffices h0 : (∑ q₁ : Fin 3, ∑ q₂ : Fin 3,
      ((spin1BondDot * spin1BondDot) (p₁, p₂) (q₁, q₂) +
        3 * spin1BondDot (p₁, p₂) (q₁, q₂) + 2 * (if (p₁, p₂) = (q₁, q₂) then 1 else 0)) *
        (akltMatrix q₁ * akltMatrix q₂) a b) = 0 by
    simp_rw [mul_assoc, ← Finset.mul_sum, h0, mul_zero]
  simp only [hcoeff]
  fin_cases p₁ <;> fin_cases p₂ <;> fin_cases a <;> fin_cases b <;>
    simp [Fin.sum_univ_three, spin1BondDot_sq_apply, spin1BondDot_apply] <;> ring

private def twoSiteLift {n : ℕ} {i j : Fin n} (_hij : i ≠ j)
    (B : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) :
    Matrix (Fin n → Fin 3) (Fin n → Fin 3) ℂ :=
  Matrix.of fun σ τ ↦
    if ∀ k, k ≠ i → k ≠ j → σ k = τ k then B (σ i, σ j) (τ i, τ j) else 0

private def twoSiteUpdate {n : ℕ} (σ : Fin n → Fin 3) (i j : Fin n) (p : Fin 3 × Fin 3) :
    Fin n → Fin 3 :=
  Function.update (Function.update σ i p.1) j p.2

private lemma twoSiteUpdate_left {n : ℕ} {i j : Fin n} (hij : i ≠ j) (σ : Fin n → Fin 3)
    (p : Fin 3 × Fin 3) : twoSiteUpdate σ i j p i = p.1 := by
  simp [twoSiteUpdate, Function.update_of_ne hij]

private lemma twoSiteUpdate_right {n : ℕ} (i j : Fin n) (σ : Fin n → Fin 3)
    (p : Fin 3 × Fin 3) : twoSiteUpdate σ i j p j = p.2 := by
  simp [twoSiteUpdate]

private lemma twoSiteUpdate_of_ne {n : ℕ} (i j : Fin n) (σ : Fin n → Fin 3)
    (p : Fin 3 × Fin 3) {k : Fin n} (hki : k ≠ i) (hkj : k ≠ j) :
    twoSiteUpdate σ i j p k = σ k := by
  simp [twoSiteUpdate, Function.update_of_ne hki, Function.update_of_ne hkj]

private lemma sum_ite_twoSite {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (σ : Fin n → Fin 3) (f : (Fin n → Fin 3) → ℂ) :
    (∑ τ : Fin n → Fin 3, if (∀ k, k ≠ i → k ≠ j → σ k = τ k) then f τ else 0) =
      ∑ p : Fin 3 × Fin 3, f (twoSiteUpdate σ i j p) := by
  have hinj : Function.Injective (twoSiteUpdate σ i j) := fun p q hpq ↦
    Prod.ext (by rw [← twoSiteUpdate_left hij σ p, ← twoSiteUpdate_left hij σ q, hpq])
      (by rw [← twoSiteUpdate_right i j σ p, ← twoSiteUpdate_right i j σ q, hpq])
  rw [← Finset.sum_subset (s₁ := Finset.univ.image (twoSiteUpdate σ i j)) (Finset.subset_univ _)]
  · rw [Finset.sum_image (fun p _ q _ hpq ↦ hinj hpq)]
    refine Finset.sum_congr rfl fun p _ ↦
      ite_eq_left fun k hki hkj ↦ (twoSiteUpdate_of_ne i j σ p hki hkj).symm
  · intro τ _ hτ
    refine ite_eq_right fun h ↦ hτ (Finset.mem_image.mpr ⟨(τ i, τ j), Finset.mem_univ _,
      funext fun k ↦ ?_⟩)
    by_cases hki : k = i
    · subst hki; exact twoSiteUpdate_left hij σ _
    · by_cases hkj : k = j
      · rw [hkj]; exact twoSiteUpdate_right i j σ _
      · exact (twoSiteUpdate_of_ne i j σ _ hki hkj).trans (h k hki hkj)

private lemma twoSiteLift_kronecker {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (A₁ A₂ : Matrix (Fin 3) (Fin 3) ℂ) :
    twoSiteLift hij (A₁ ⊗ₖ A₂) =
      Matrix.subsystemLift (α := fun _ : Fin n ↦ Fin 3) i A₁ *
        Matrix.subsystemLift (α := fun _ : Fin n ↦ Fin 3) j A₂ := by
  ext σ τ
  simp only [twoSiteLift, Matrix.of_apply, Matrix.kronecker_apply, Matrix.mul_apply,
    Matrix.subsystemLift_apply, ite_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_eq_single (Function.update σ i (τ i))]
  · have h1 : ∀ k, k ≠ i → σ k = Function.update σ i (τ i) k :=
      fun k hk ↦ (Function.update_of_ne hk (τ i) σ).symm
    have hiff : (∀ k, k ≠ j → Function.update σ i (τ i) k = τ k) ↔
        ∀ k, k ≠ i → k ≠ j → σ k = τ k :=
      ⟨fun h k hki hkj ↦ by simpa [Function.update_of_ne hki] using h k hkj,
       fun h k hkj ↦ if hki : k = i then by subst hki; simp
         else by simpa [Function.update_of_ne hki] using h k hki hkj⟩
    by_cases h : ∀ k, k ≠ i → k ≠ j → σ k = τ k
    · simp [ite_eq_left h1, ite_eq_left (hiff.mpr h), ite_eq_left h,
        Function.update_of_ne hij.symm]
    · simp [ite_eq_right fun hm ↦ h (hiff.mp hm), ite_eq_right h]
  · intro ρ _ hne
    by_cases h1 : ∀ k, k ≠ i → σ k = ρ k
    · have h2 : ¬ ∀ k, k ≠ j → ρ k = τ k := fun h2 ↦ hne <| funext fun k ↦
        if hki : k = i then by rw [hki, Function.update_self]; exact h2 i hij
        else by rw [Function.update_of_ne hki]; exact (h1 k hki).symm
      simp [ite_eq_right h2]
    · simp [ite_eq_right h1]
  · simp

private lemma twoSiteLift_add {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (B₁ B₂ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) :
    twoSiteLift hij (B₁ + B₂) = twoSiteLift hij B₁ + twoSiteLift hij B₂ := by
  ext σ τ; simp only [twoSiteLift, Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp

private lemma twoSiteLift_smul {n : ℕ} {i j : Fin n} (hij : i ≠ j) (c : ℂ)
    (B : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) :
    twoSiteLift hij (c • B) = c • twoSiteLift hij B := by
  ext σ τ; simp only [twoSiteLift, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

private lemma twoSiteLift_one {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    twoSiteLift hij (1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) = 1 := by
  ext σ τ; simp only [twoSiteLift, Matrix.of_apply, Matrix.one_apply]
  by_cases h : ∀ k, k ≠ i → k ≠ j → σ k = τ k
  · by_cases hij_eq : σ i = τ i ∧ σ j = τ j
    · have hst : σ = τ := funext fun k ↦
        if hki : k = i then hki.symm ▸ hij_eq.1
        else if hkj : k = j then hkj.symm ▸ hij_eq.2 else h k hki hkj
      subst hst; simp
    · simp [show σ ≠ τ from fun heq ↦ hij_eq ⟨congrFun heq i, congrFun heq j⟩,
        Prod.ext_iff, hij_eq]
  · simp [ite_eq_right h, show σ ≠ τ from fun heq ↦ h fun k _ _ ↦ congrFun heq k]

private lemma twoSiteLift_mul {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (B₁ B₂ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) :
    twoSiteLift hij (B₁ * B₂) = twoSiteLift hij B₁ * twoSiteLift hij B₂ := by
  ext σ τ
  simp only [twoSiteLift, Matrix.of_apply, Matrix.mul_apply, ite_mul, zero_mul]
  rw [sum_ite_twoSite hij σ]
  by_cases h : ∀ k, k ≠ i → k ≠ j → σ k = τ k
  · rw [ite_eq_left h, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [ite_eq_left (fun k hki hkj ↦ (twoSiteUpdate_of_ne i j σ (a, b) hki hkj).trans
      (h k hki hkj)), twoSiteUpdate_left hij, twoSiteUpdate_right]
  · rw [ite_eq_right h]; refine (Finset.sum_eq_zero fun p _ ↦ ?_).symm
    have hn : ¬ ∀ k, k ≠ i → k ≠ j → twoSiteUpdate σ i j p k = τ k :=
      fun hp ↦ h fun k hki hkj ↦ (twoSiteUpdate_of_ne i j σ p hki hkj).symm.trans (hp k hki hkj)
    rw [mul_ite, mul_zero, ite_eq_right hn]

private lemma trace_ofFn_succ_rotate {n : ℕ} (hn : 2 ≤ n) (i : Fin n)
    (f : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    let j : Fin n := ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩
    ∃ R : Matrix (Fin 2) (Fin 2) ℂ,
      ∀ g : Fin n → Matrix (Fin 2) (Fin 2) ℂ, (∀ k, k ≠ i → k ≠ j → g k = f k) →
        ((List.ofFn g).prod).trace = (g i * g j * R).trace := by
  intro j
  let idx (t : Fin (n - 2)) : Fin n := ⟨(t.1 + 2 + i.1) % n, Nat.mod_lt _ (by omega)⟩
  refine ⟨(List.ofFn fun t : Fin (n - 2) ↦ f (idx t)).prod, fun g hg ↦ ?_⟩
  have hrot : ((List.ofFn g).prod).trace = (((List.ofFn g).rotate i.1).prod).trace := by
    rw [List.rotate_eq_drop_append_take (by simp [le_of_lt i.isLt]), List.prod_append,
      Matrix.trace_mul_comm, ← List.prod_append, List.take_append_drop]
  have hof : (List.ofFn g).rotate i.1 =
      g i :: g j :: List.ofFn fun t : Fin (n - 2) ↦ f (idx t) := by
    refine List.ext_getElem (by simp; omega) fun k hk₁ hk₂ ↦ ?_
    rw [List.getElem_rotate]
    rcases k with _ | _ | k
    · simp [Nat.mod_eq_of_lt i.isLt]
    · simp [j, Nat.add_comm 1 i.1]
    · have hk_lt : k < n - 2 := by simp at hk₂; omega
      have hidx : idx ⟨k, hk_lt⟩ ≠ i ∧ idx ⟨k, hk_lt⟩ ≠ j := by
        have h1 : (k + 2 + i.1) % n ≠ i.1 := by
          by_cases hc : k + 2 + i.1 < n
          · rw [Nat.mod_eq_of_lt hc]; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        have h2 : (k + 2 + i.1) % n ≠ (i.1 + 1) % n := by
          by_cases hc1 : k + 2 + i.1 < n
          · rw [Nat.mod_eq_of_lt hc1, Nat.mod_eq_of_lt (by omega)]; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            by_cases hc2 : i.1 + 1 < n
            · rw [Nat.mod_eq_of_lt hc2]; omega
            · rw [show i.1 + 1 = n by omega, Nat.mod_self]; omega
        exact ⟨Fin.ne_of_val_ne h1, Fin.ne_of_val_ne h2⟩
      simp [List.getElem_cons_succ, List.getElem_ofFn, hg _ hidx.1 hidx.2, idx]
  rw [hrot, hof]; simp [Matrix.mul_assoc]

/-- The uniform periodic MPS vector `akltPeriodicVector n` is an exact eigenvector of
`akltHamiltonian n` with eigenvalue $-\frac{2}{3} n$ for every chain length `n ≥ 2`. -/
theorem akltHamiltonian_mulVec_akltPeriodicVector {n : ℕ} (hn : 2 ≤ n) [NeZero n] :
    akltHamiltonian n *ᵥ akltPeriodicVector n =
      ((-(2 / 3 : ℂ) * n) • akltPeriodicVector n) := by
  rw [akltHamiltonian_def]
  have hterm (i : Fin n) :
      let j : Fin n := ⟨(i.1 + 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩
      let sDot :=
        Matrix.subsystemLift (α := fun _ : Fin n ↦ Fin 3) i spin1X *
          Matrix.subsystemLift (α := fun _ : Fin n ↦ Fin 3) j spin1X +
        Matrix.subsystemLift (α := fun _ : Fin n ↦ Fin 3) i spin1Y *
          Matrix.subsystemLift (α := fun _ : Fin n ↦ Fin 3) j spin1Y +
        Matrix.subsystemLift (α := fun _ : Fin n ↦ Fin 3) i spin1Z *
          Matrix.subsystemLift (α := fun _ : Fin n ↦ Fin 3) j spin1Z
      (sDot + (3⁻¹ : ℂ) • (sDot * sDot)) *ᵥ akltPeriodicVector n =
        (-(2 / 3 : ℂ)) • akltPeriodicVector n := by
    intro j sDot
    have hij : i ≠ j := by
      intro heq; have hval := congrArg Fin.val heq; dsimp only [j] at hval; have hi_lt := i.isLt
      by_cases hlt : i.1 + 1 < n
      · rw [Nat.mod_eq_of_lt hlt] at hval; omega
      · rw [show i.1 + 1 = n by omega, Nat.mod_self] at hval; omega
    have hbond : sDot + (3⁻¹ : ℂ) • (sDot * sDot) = twoSiteLift hij akltBondInteraction := by
      have hsDot : sDot = twoSiteLift hij spin1BondDot := by
        rw [spin1BondDot_def, twoSiteLift_add, twoSiteLift_add, twoSiteLift_kronecker hij,
          twoSiteLift_kronecker hij, twoSiteLift_kronecker hij]
      rw [hsDot, akltBondInteraction_def, twoSiteLift_add, twoSiteLift_smul, twoSiteLift_mul hij]
    have hshift : twoSiteLift hij (akltBondInteraction + (2 / 3 : ℂ) • 1) *ᵥ
        akltPeriodicVector n = 0 := by
      ext σ; obtain ⟨R, hR⟩ := trace_ofFn_succ_rotate hn i (fun k ↦ akltMatrix (σ k))
      let M := akltBondInteraction + (2 / 3 : ℂ) • 1
      have hvec : (twoSiteLift hij M *ᵥ akltPeriodicVector n) σ =
          ∑ a : Fin 2, ∑ b : Fin 2, R b a *
            (M *ᵥ (fun p : Fin 3 × Fin 3 ↦ (akltMatrix p.1 * akltMatrix p.2) a b))
              (σ i, σ j) := by
        simp only [Matrix.mulVec, dotProduct, twoSiteLift, Matrix.of_apply, ite_mul, zero_mul]
        rw [sum_ite_twoSite hij σ]
        have hterm_g (p : Fin 3 × Fin 3) :
            M (σ i, σ j) (twoSiteUpdate σ i j p i, twoSiteUpdate σ i j p j) *
              akltPeriodicVector n (twoSiteUpdate σ i j p) =
              M (σ i, σ j) p * ∑ a : Fin 2, ∑ b : Fin 2,
                (akltMatrix p.1 * akltMatrix p.2) a b * R b a := by
          rw [twoSiteUpdate_left hij, twoSiteUpdate_right, akltPeriodicVector_apply,
            hR (fun k ↦ akltMatrix (twoSiteUpdate σ i j p k))
              (fun k hki hkj ↦ by simp [twoSiteUpdate_of_ne i j σ p hki hkj]),
            twoSiteUpdate_left hij, twoSiteUpdate_right]
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul,
            Finset.mul_sum]
        simp_rw [hterm_g, Finset.mul_sum]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦
          Finset.sum_congr rfl fun p _ ↦ by ring
      rw [hvec]; simp [M, akltBondInteraction_add_two_thirds_mulVec_akltMatrix_prod]
    rw [twoSiteLift_add, twoSiteLift_smul, twoSiteLift_one, ← hbond, Matrix.add_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec] at hshift
    exact eq_neg_of_add_eq_zero_left hshift |>.trans (by rw [neg_smul])
  rw [Matrix.sum_mulVec]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ n, smul_smul, mul_comm (n : ℂ)]

/-- Non-degeneracy of the 2-site periodic AKLT ground state. -/
theorem akltPeriodicVector_two_ne_zero : akltPeriodicVector 2 ≠ 0 := by
  intro hzero
  have h := congrFun hzero (fun _ ↦ 1)
  have hsq : akltMatrix 1 * akltMatrix 1 = (1 / 3 : ℂ) • 1 := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp only [akltMatrix_one, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, sigmaZ_apply, Fin.sum_univ_two] <;>
      norm_num [← mul_inv, ← sq, sqrt3_sq_c]
  have hz : akltPeriodicVector 2 (fun _ ↦ 1) = (2 / 3 : ℂ) := by
    rw [akltPeriodicVector_apply]
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, Matrix.mul_one]
    rw [hsq, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]; norm_num
  rw [hz] at h; norm_num at h

/-- Left Kraus completeness relation $\sum_{k \in \{+,0,-\}} A_k^\dagger A_k = I_2$. -/
theorem sum_akltMatrix_conjTranspose_mul :
    ∑ k : Fin 3, (akltMatrix k)ᴴ * akltMatrix k = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_three, Matrix.mul_apply, ← sq] <;>
    norm_num [div_pow, sqrt2_sq_c, sqrt3_sq_c, sqrt3_inv_pow_sq]

/-- Right Kraus completeness relation $\sum_{k \in \{+,0,-\}} A_k A_k^\dagger = I_2$. -/
theorem sum_akltMatrix_mul_conjTranspose :
    ∑ k : Fin 3, akltMatrix k * (akltMatrix k)ᴴ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_three, Matrix.mul_apply, ← sq] <;>
    norm_num [div_pow, sqrt2_sq_c, sqrt3_sq_c, sqrt3_inv_pow_sq]

/-- The AKLT transfer map `akltChannel` is a quantum channel (CPTP). -/
theorem isQuantumChannel_akltChannel : Matrix.IsQuantumChannel akltChannel := by
  rw [akltChannel_def]
  exact Matrix.isQuantumChannel_krausChannel sum_akltMatrix_conjTranspose_mul

/-- The AKLT transfer map `akltChannel` is unital (hence bi-stochastic). -/
theorem isUnitalMap_akltChannel : IsUnitalMap akltChannel := by
  rw [isUnitalMap_iff, akltChannel_apply]
  simp only [Matrix.mul_one]; exact sum_akltMatrix_mul_conjTranspose

/-- Exact spectral action formula for `akltChannel`. -/
theorem akltChannel_eq (Z : Matrix (Fin 2) (Fin 2) ℂ) :
    akltChannel Z =
      ((2⁻¹ : ℂ) * Z.trace) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (3⁻¹ : ℂ) • (Z - ((2⁻¹ : ℂ) * Z.trace) • 1) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_three, Matrix.mul_apply, Matrix.trace_fin_two] <;>
    ring_nf <;> norm_num [sqrt2_sq_c, sqrt3_inv_sq_c] <;> ring

/-- The AKLT transfer channel is self-adjoint with respect to the Hilbert–Schmidt inner
product. -/
theorem adjointMap_akltChannel : Matrix.adjointMap akltChannel = akltChannel := by
  ext1 Z; ext i j
  rw [Matrix.adjointMap_apply, akltChannel_eq, akltChannel_eq]
  have htrZ : Z.trace = Z 0 0 + Z 1 1 := Matrix.trace_fin_two Z
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.trace_fin_two, Fin.sum_univ_two, Matrix.single,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, htrZ] <;>
    norm_num <;> ring

private lemma akltChannel_of_trace_zero {Z : Matrix (Fin 2) (Fin 2) ℂ} (htr : Z.trace = 0) :
    akltChannel Z = -(3⁻¹ : ℂ) • Z := by
  rw [akltChannel_eq, htr, mul_zero, zero_smul, zero_sub, sub_zero, neg_smul]

/-- Identity eigenvector of `akltChannel`: $\Phi_{\mathrm{AKLT}}(I_2) = I_2$. -/
theorem akltChannel_one : akltChannel 1 = 1 :=
  isUnitalMap_iff.mp isUnitalMap_akltChannel

/-- Pauli $X$ is an eigenvector of `akltChannel` with eigenvalue $-1/3$. -/
theorem akltChannel_sigmaX : akltChannel sigmaX = -(3⁻¹ : ℂ) • sigmaX :=
  akltChannel_of_trace_zero (by simp [Matrix.trace_fin_two])

/-- Pauli $Y$ is an eigenvector of `akltChannel` with eigenvalue $-1/3$. -/
theorem akltChannel_sigmaY : akltChannel sigmaY = -(3⁻¹ : ℂ) • sigmaY :=
  akltChannel_of_trace_zero (by simp [Matrix.trace_fin_two])

/-- Pauli $Z$ is an eigenvector of `akltChannel` with eigenvalue $-1/3$. -/
theorem akltChannel_sigmaZ : akltChannel sigmaZ = -(3⁻¹ : ℂ) • sigmaZ :=
  akltChannel_of_trace_zero (by simp [Matrix.trace_fin_two])

/-- Exact $m$-step iterate decay formula for `akltChannel`. -/
theorem akltChannel_iterate (m : ℕ) (Z : Matrix (Fin 2) (Fin 2) ℂ) :
    akltChannel^[m] Z =
      ((2⁻¹ : ℂ) * Z.trace) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (-(3⁻¹ : ℂ)) ^ m • (Z - ((2⁻¹ : ℂ) * Z.trace) • 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, map_add, map_smul, map_smul, akltChannel_one]
    have htr0 : (Z - ((2⁻¹ : ℂ) * Z.trace) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).trace = 0 := by
      rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
      simp [smul_eq_mul]; ring
    rw [akltChannel_of_trace_zero htr0, smul_smul, pow_succ', mul_comm (-(3⁻¹ : ℂ))]

end Spin1AndAKLTChannel

/-! ### Part 3: Hidden Transition Expectation and Encoding Channel (Lemma 3.1 & Remark 3.2) -/

section HiddenTransition

/-- `virtualIsometry` is an isometry: $V^\dagger V = I_2$. -/
theorem virtualIsometry_conjTranspose_mul_self : virtualIsometryᴴ * virtualIsometry = 1 := by
  rw [virtualIsometry_def]; ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.one_apply,
      ketBra_apply, bellSinglet_apply, bellTripletZero_apply, ketUp_apply, ketDown_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two] <;>
    norm_num <;> ring_nf <;> norm_num [sqrt2_inv_sq_c]

/-- `virtualIsometry` is a partial isometry: $V V^\dagger V = V$. -/
theorem virtualIsometry_partialIsometry :
    virtualIsometry * virtualIsometryᴴ * virtualIsometry = virtualIsometry := by
  rw [Matrix.mul_assoc, virtualIsometry_conjTranspose_mul_self, Matrix.mul_one]

/-- `akltHiddenExpectation` is a completely positive, unital transition expectation. -/
theorem isTransitionExpectation_akltHiddenExpectation :
    IsTransitionExpectation akltHiddenExpectation := by
  rw [akltHiddenExpectation_def]
  exact isTransitionExpectation_stinespringMap virtualIsometry_conjTranspose_mul_self

/-- The Hilbert–Schmidt adjoint of `akltHiddenExpectation` is `akltEncodingChannel`. -/
theorem adjointMap_akltHiddenExpectation :
    Matrix.adjointMap akltHiddenExpectation = akltEncodingChannel := by
  rw [akltHiddenExpectation_def, akltEncodingChannel_def]
  exact adjointMap_stinespringMap virtualIsometry

/-- `akltEncodingChannel` is a quantum channel (CPTP). -/
theorem isQuantumChannel_akltEncodingChannel :
    Matrix.IsQuantumChannel akltEncodingChannel := by
  rw [akltEncodingChannel_def]
  exact Matrix.isQuantumChannel_unitaryChannel virtualIsometry_conjTranspose_mul_self

/-- Explicit action of `akltEncodingChannel` on a diagonal qubit state. -/
theorem akltEncodingChannel_diagonal_qubit (p : ℂ) :
    akltEncodingChannel (p • ketBra ketUp ketUp + (1 - p) • ketBra ketDown ketDown) =
      (2⁻¹ : ℂ) •
          (ketBra (tensorKet ketUp ketDown) (tensorKet ketUp ketDown) +
            ketBra (tensorKet ketDown ketUp) (tensorKet ketDown ketUp)) +
        ((1 - 2 * p) / 2) •
          (ketBra (tensorKet ketUp ketDown) (tensorKet ketDown ketUp) +
            ketBra (tensorKet ketDown ketUp) (tensorKet ketUp ketDown)) := by
  rw [akltEncodingChannel_apply, virtualIsometry_def]; ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, ketBra_apply, bellSinglet_apply, bellTripletZero_apply, ketUp_apply,
      ketDown_apply, tensorKet_apply, Fin.sum_univ_two] <;>
    norm_num <;> ring_nf <;> norm_num [sqrt2_inv_sq_c] <;> ring

/-- `akltEncodingChannel` maps $\lvert \uparrow \rangle\langle \uparrow \rvert$ to the singlet
projector. -/
theorem akltEncodingChannel_ketUp :
    akltEncodingChannel (ketBra ketUp ketUp) = ketBra bellSinglet bellSinglet := by
  have h := akltEncodingChannel_diagonal_qubit 1
  simp only [one_smul, sub_self, zero_smul, add_zero] at h; rw [h]
  ext ⟨a, b⟩ ⟨c, d⟩; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ketBra_apply, bellSinglet_apply,
      tensorKet_apply, ketUp_apply, ketDown_apply] <;>
    norm_num [← mul_inv, ← sq, sqrt2_sq_c]

/-- `akltEncodingChannel` maps $\lvert \downarrow \rangle\langle \downarrow \rvert$ to the
triplet projector. -/
theorem akltEncodingChannel_ketDown :
    akltEncodingChannel (ketBra ketDown ketDown) = ketBra bellTripletZero bellTripletZero := by
  have h := akltEncodingChannel_diagonal_qubit 0
  simp only [zero_smul, sub_zero, one_smul, zero_add] at h; rw [h]
  ext ⟨a, b⟩ ⟨c, d⟩; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ketBra_apply,
      bellTripletZero_apply, tensorKet_apply, ketUp_apply, ketDown_apply] <;>
    norm_num [← mul_inv, ← sq, sqrt2_sq_c]

/-- Left-inverse decoding property: $\mathcal{E}_H \circ \mathcal{E}_H^* = \mathrm{id}$. -/
theorem akltHiddenExpectation_comp_akltEncodingChannel :
    akltHiddenExpectation.comp akltEncodingChannel = LinearMap.id := by
  ext1 ρ; rw [LinearMap.comp_apply, LinearMap.id_apply, akltHiddenExpectation_apply,
    akltEncodingChannel_apply]
  calc virtualIsometryᴴ * (virtualIsometry * ρ * virtualIsometryᴴ) * virtualIsometry
      = (virtualIsometryᴴ * virtualIsometry) * ρ * (virtualIsometryᴴ * virtualIsometry) := by
          simp only [Matrix.mul_assoc]
    _ = ρ := by rw [virtualIsometry_conjTranspose_mul_self, Matrix.one_mul, Matrix.mul_one]

/-- Applied decoding identity: $\mathcal{E}_H(\mathcal{E}_H^*(\rho)) = \rho$. -/
theorem akltHiddenExpectation_akltEncodingChannel (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    akltHiddenExpectation (akltEncodingChannel ρ) = ρ :=
  LinearMap.congr_fun akltHiddenExpectation_comp_akltEncodingChannel ρ

/-- Projector action of $\mathcal{E}_H^* \circ \mathcal{E}_H$: conjugation by $V V^\dagger$. -/
theorem akltEncodingChannel_comp_akltHiddenExpectation
    (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    akltEncodingChannel (akltHiddenExpectation M) =
      (virtualIsometry * virtualIsometryᴴ) * M * (virtualIsometry * virtualIsometryᴴ) := by
  rw [akltEncodingChannel_apply, akltHiddenExpectation_apply]; simp only [Matrix.mul_assoc]

/-- The range projector $V V^\dagger$ equals the rank-2 Bell projector. -/
theorem virtualIsometry_mul_conjTranspose :
    virtualIsometry * virtualIsometryᴴ =
      ketBra bellSinglet bellSinglet + ketBra bellTripletZero bellTripletZero := by
  rw [virtualIsometry_def]; ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.add_apply, ketBra_apply,
      bellSinglet_apply, bellTripletZero_apply, ketUp_apply, ketDown_apply, Fin.sum_univ_two] <;>
    norm_num

end HiddenTransition

/-! ### Part 4: Emission Transition Expectation, Dual Channel, and Eq. 14 Errata -/

section EmissionTransition

/-- `obsIsometry` ($W$) is an isometry: $W^\dagger W = I_2$. -/
theorem obsIsometry_conjTranspose_mul_self : obsIsometryᴴ * obsIsometry = 1 := by
  have hsum : obsIsometryᴴ * obsIsometry = ∑ k : Fin 3, (akltMatrix k)ᴴ * akltMatrix k := by
    ext i j; simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
      obsIsometry_apply, Matrix.sum_apply]
    exact Finset.sum_comm
  rw [hsum, sum_akltMatrix_conjTranspose_mul]

/-- `emissionIsometry` ($\widetilde{W}$) is an isometry:
$\widetilde{W}^\dagger \widetilde{W} = I_2$. -/
theorem emissionIsometry_conjTranspose_mul_self : emissionIsometryᴴ * emissionIsometry = 1 := by
  have hsum : emissionIsometryᴴ * emissionIsometry =
      ∑ k : Fin 3, akltMatrix k * (akltMatrix k)ᴴ := by
    ext i j; simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
      emissionIsometry_apply, Matrix.sum_apply, star_star]
    exact Finset.sum_comm
  rw [hsum, sum_akltMatrix_mul_conjTranspose]

/-- `akltEmissionExpectation` is a completely positive, unital transition expectation. -/
theorem isTransitionExpectation_akltEmissionExpectation :
    IsTransitionExpectation akltEmissionExpectation := by
  rw [akltEmissionExpectation_def]
  exact isTransitionExpectation_stinespringMap emissionIsometry_conjTranspose_mul_self

/-- `stinespringMap obsIsometry` is also a transition expectation. -/
theorem isTransitionExpectation_stinespringMap_obsIsometry :
    IsTransitionExpectation (stinespringMap obsIsometry) :=
  isTransitionExpectation_stinespringMap obsIsometry_conjTranspose_mul_self

/-- Kronecker-product expansion of the emission transition expectation:
$\mathcal{E}_{O,H}(X \otimes Y) = \sum_{k,k'} \langle k \rvert Y \lvert k' \rangle
A_k X A_{k'}^\dagger$. -/
theorem akltEmissionExpectation_kronecker (X : Matrix (Fin 2) (Fin 2) ℂ)
    (Y : Matrix (Fin 3) (Fin 3) ℂ) :
    akltEmissionExpectation (X ⊗ₖ Y) =
      ∑ k : Fin 3, ∑ k' : Fin 3, Y k k' • (akltMatrix k * X * (akltMatrix k')ᴴ) := by
  ext i j
  let e : ((Fin 2 × Fin 3) × (Fin 2 × Fin 3)) ≃ ((Fin 3 × Fin 3) × (Fin 2 × Fin 2)) :=
    { toFun := fun p ↦ ((p.2.2, p.1.2), (p.2.1, p.1.1)),
      invFun := fun q ↦ ((q.2.2, q.1.2), (q.2.1, q.1.1)),
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl, right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  have hl : (∑ r : (Fin 2 × Fin 3) × (Fin 2 × Fin 3),
        akltMatrix r.2.2 i r.2.1 * (X r.2.1 r.1.1 * Y r.2.2 r.1.2) *
          (akltMatrix r.1.2)ᴴ r.1.1 j) = akltEmissionExpectation (X ⊗ₖ Y) i j := by
    rw [Fintype.sum_prod_type]
    simp only [akltEmissionExpectation_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      emissionIsometry_def, Matrix.of_apply, star_star, Matrix.kroneckerMap_apply, Finset.sum_mul]
  have hr : (∑ k : Fin 3, ∑ k' : Fin 3, Y k k' • (akltMatrix k * X * (akltMatrix k')ᴴ)) i j =
      ∑ q : (Fin 3 × Fin 3) × (Fin 2 × Fin 2),
        Y q.1.1 q.1.2 *
          (akltMatrix q.1.1 i q.2.1 * X q.2.1 q.2.2 * (akltMatrix q.1.2)ᴴ q.2.2 j) := by
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.sum_mul,
      Finset.mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun k' _ ↦ Finset.sum_comm
  rw [← hl, hr]
  exact Fintype.sum_equiv e _ _ fun ⟨⟨s', k'⟩, ⟨s, k⟩⟩ ↦ by
    simp only [e, Equiv.coe_fn_mk]; ring

/-- Specialization at $Y = I_3$: $\mathcal{E}_{O,H}(X \otimes I_3) = \Phi_{\mathrm{AKLT}}(X)$. -/
theorem akltEmissionExpectation_kronecker_one (X : Matrix (Fin 2) (Fin 2) ℂ) :
    akltEmissionExpectation (X ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) = akltChannel X := by
  rw [akltEmissionExpectation_kronecker, akltChannel_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single k]
  · simp
  · intro k' _ hne; simp [hne.symm]
  · simp

/-- The Hilbert–Schmidt adjoint of `akltEmissionExpectation` is `akltEmissionDual`. -/
theorem adjointMap_akltEmissionExpectation :
    Matrix.adjointMap akltEmissionExpectation = akltEmissionDual := by
  rw [akltEmissionExpectation_def, akltEmissionDual_def]
  exact adjointMap_stinespringMap emissionIsometry

/-- `akltEmissionDual` is a quantum channel (CPTP). -/
theorem isQuantumChannel_akltEmissionDual : Matrix.IsQuantumChannel akltEmissionDual := by
  rw [akltEmissionDual_def]
  exact Matrix.isQuantumChannel_unitaryChannel emissionIsometry_conjTranspose_mul_self

/-- Explicit Kraus-ket expansion of `akltEmissionDual`. -/
theorem akltEmissionDual_eq (Z : Matrix (Fin 2) (Fin 2) ℂ) :
    akltEmissionDual Z =
      ∑ k : Fin 3, ∑ k' : Fin 3,
        ((akltMatrix k)ᴴ * Z * akltMatrix k') ⊗ₖ
          ketBra (Pi.single k (1 : ℂ)) (Pi.single k' (1 : ℂ)) := by
  ext ⟨s, k⟩ ⟨s', k'⟩
  simp only [akltEmissionDual_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    emissionIsometry_apply, Matrix.sum_apply, Matrix.kronecker_apply, ketBra_apply,
    Pi.single_apply, star_star]
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single k']
    · simp only [↓reduceIte, star_one, mul_one]
    · intro m' _ hm'; simp [hm'.symm]
    · simp
  · intro m _ hm; simp [hm.symm]
  · simp

private lemma erratum_eqEOH_rhs_10 :
    (∑ k : Fin 3, ∑ k' : Fin 3,
        (Matrix.single (0 : Fin 3) 1 (1 : ℂ)) k' k •
          (akltMatrix k * (1 : Matrix (Fin 2) (Fin 2) ℂ) * (akltMatrix k')ᴴ)) 1 0 =
      -(Real.sqrt (1 / 3) : ℂ) * Real.sqrt (2 / 3) := by
  simp [Fin.sum_univ_three, Matrix.single, Matrix.mul_apply]; ring

private lemma erratum_obsIsometry_10 :
    stinespringMap obsIsometry
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ Matrix.single (0 : Fin 3) 1 1) 1 0 =
      (Real.sqrt (2 / 3) : ℂ) * Real.sqrt (1 / 3) := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.single, Fin.sum_univ_three,
    Fin.sum_univ_two]

private lemma erratum_akltEmissionExpectation_10 :
    akltEmissionExpectation
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ Matrix.single (0 : Fin 3) 1 1) 1 0 = 0 := by
  rw [akltEmissionExpectation_kronecker]
  simp [Fin.sum_univ_three, Matrix.single, Matrix.mul_apply]

/-- Counterexample witness showing `stinespringMap obsIsometry (X ⊗ₖ Y)` differs from the
swapped-index sum $\sum_{k,k'} \langle k' \rvert Y \lvert k \rangle A_k X A_{k'}^\dagger$ at
$X = I_2, Y = E_{01}$. -/
theorem exists_obsIsometry_ne_eq_EOH_rhs :
    ∃ (X : Matrix (Fin 2) (Fin 2) ℂ) (Y : Matrix (Fin 3) (Fin 3) ℂ),
      stinespringMap obsIsometry (X ⊗ₖ Y) ≠
        ∑ k : Fin 3, ∑ k' : Fin 3, Y k' k • (akltMatrix k * X * (akltMatrix k')ᴴ) := by
  refine ⟨1, Matrix.single 0 1 1, fun heq ↦ ?_⟩
  have h10 := congr_fun₂ heq 1 0
  rw [erratum_obsIsometry_10, erratum_eqEOH_rhs_10] at h10
  have hpos : (0 : ℝ) < Real.sqrt (2 / 3) * Real.sqrt (1 / 3) := by positivity
  norm_cast at h10; linarith

/-- Counterexample witness showing `akltEmissionExpectation (X ⊗ₖ Y)` differs from the
swapped-index sum $\sum_{k,k'} \langle k' \rvert Y \lvert k \rangle A_k X A_{k'}^\dagger$ at
$X = I_2, Y = E_{01}$. -/
theorem exists_akltEmissionExpectation_ne_eq_EOH_rhs :
    ∃ (X : Matrix (Fin 2) (Fin 2) ℂ) (Y : Matrix (Fin 3) (Fin 3) ℂ),
      akltEmissionExpectation (X ⊗ₖ Y) ≠
        ∑ k : Fin 3, ∑ k' : Fin 3, Y k' k • (akltMatrix k * X * (akltMatrix k')ᴴ) := by
  refine ⟨1, Matrix.single 0 1 1, fun heq ↦ ?_⟩
  have h10 := congr_fun₂ heq 1 0
  rw [erratum_akltEmissionExpectation_10, erratum_eqEOH_rhs_10] at h10
  have hpos : (0 : ℝ) < Real.sqrt (1 / 3) * Real.sqrt (2 / 3) := by positivity
  norm_cast at h10; linarith

/-- Source erratum witness: `stinespringMap obsIsometry (X ⊗ₖ Y)` differs from
`akltEmissionExpectation (X ⊗ₖ Y)` at $X = I_2, Y = E_{01}$. -/
theorem exists_obsIsometry_ne_akltEmissionExpectation :
    ∃ (X : Matrix (Fin 2) (Fin 2) ℂ) (Y : Matrix (Fin 3) (Fin 3) ℂ),
      stinespringMap obsIsometry (X ⊗ₖ Y) ≠ akltEmissionExpectation (X ⊗ₖ Y) := by
  refine ⟨1, Matrix.single 0 1 1, fun heq ↦ ?_⟩
  have h10 := congr_fun₂ heq 1 0
  rw [erratum_obsIsometry_10, erratum_akltEmissionExpectation_10] at h10
  have hs : (Real.sqrt (2 / 3) : ℂ) * Real.sqrt (1 / 3) ≠ 0 := by norm_cast; positivity
  exact hs h10

/-- Counterexample witness showing `obsIsometry * Z * obsIsometryᴴ` disagrees with the Kraus-ket
expansion $\sum_{k,k'} A_k^\dagger Z A_{k'} \otimes \lvert k \rangle\langle k' \rvert$ at
$Z = E_{00}$. -/
theorem exists_obsIsometry_dual_ne_eq_EOH_dual :
    ∃ Z : Matrix (Fin 2) (Fin 2) ℂ,
      obsIsometry * Z * obsIsometryᴴ ≠
        ∑ k : Fin 3, ∑ k' : Fin 3,
          ((akltMatrix k)ᴴ * Z * akltMatrix k') ⊗ₖ
            ketBra (Pi.single k (1 : ℂ)) (Pi.single k' (1 : ℂ)) := by
  refine ⟨Matrix.single 0 0 1, fun heq ↦ ?_⟩
  have h10 := congr_fun₂ heq (1, 0) (1, 0)
  simp [Matrix.mul_apply, Matrix.of_apply, Matrix.single, Fin.sum_univ_three, Fin.sum_univ_two]
    at h10

end EmissionTransition

/-! ### Part 5: AKLT HQMM Instantiation and Stationary Trace State -/

section AKLTHQMM

open scoped Matrix.Norms.Frobenius InnerProductSpace in
/-- Every density matrix induces an algebraic quantum state via `densityFunctional`. -/
theorem isQuantumState_densityFunctional {H : Type*} [Fintype H] [DecidableEq H]
    {ρ : Matrix H H ℂ} (hρ : ρ.IsDensityMatrix) :
    IsQuantumState (densityFunctional ρ) := by
  rw [isQuantumState_iff]
  refine ⟨fun A hA ↦ ?_, ?_⟩
  · rw [densityFunctional_apply]
    have hre : 0 ≤ RCLike.re (ρ * A).trace := by
      have h : 0 ≤ RCLike.re ⟪ρ, A⟫_ℂ := hρ.posSemidef.re_frobenius_inner_nonneg hA
      rwa [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, hρ.posSemidef.isHermitian.eq] at h
    have hreal : (ρ * A).trace = ((RCLike.re (ρ * A).trace : ℝ) : ℂ) := by
      refine (RCLike.conj_eq_iff_re.mp ?_).symm
      rw [← RCLike.star_def, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
        hρ.posSemidef.isHermitian.eq, hA.isHermitian.eq, Matrix.trace_mul_comm]
    rw [hreal]; exact Complex.zero_le_real.mpr hre
  · rw [densityFunctional_apply, Matrix.mul_one, hρ.trace]

/-- The generative HQMM triplet $\Xi_{\mathrm{AKLT}} = (\phi_0, \mathcal{E}_H,
\mathcal{E}_{O,H})$ for the AKLT spin-$1$ chain with initial hidden state $\phi_0$. -/
def akltHQMM (φ₀ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ) (hφ₀ : IsQuantumState φ₀) :
    HiddenQuantumMarkovChain (Fin 2) (Fin 3) where
  init := φ₀
  hidden := akltHiddenExpectation
  emission := akltEmissionExpectation
  isQuantumState_init := hφ₀
  isTransitionExpectation_hidden := isTransitionExpectation_akltHiddenExpectation
  isTransitionExpectation_emission := isTransitionExpectation_akltEmissionExpectation

theorem akltHQMM_def (φ₀ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ) (hφ₀ : IsQuantumState φ₀) :
    akltHQMM φ₀ hφ₀ =
      { init := φ₀
        hidden := akltHiddenExpectation
        emission := akltEmissionExpectation
        isQuantumState_init := hφ₀
        isTransitionExpectation_hidden := isTransitionExpectation_akltHiddenExpectation
        isTransitionExpectation_emission :=
          isTransitionExpectation_akltEmissionExpectation } := by rfl

@[simp, grind =]
theorem akltHQMM_init (φ₀ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ) (hφ₀ : IsQuantumState φ₀) :
    (akltHQMM φ₀ hφ₀).init = φ₀ := by rfl

@[simp, grind =]
theorem akltHQMM_hidden (φ₀ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ) (hφ₀ : IsQuantumState φ₀) :
    (akltHQMM φ₀ hφ₀).hidden = akltHiddenExpectation := by rfl

@[simp, grind =]
theorem akltHQMM_emission (φ₀ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ) (hφ₀ : IsQuantumState φ₀) :
    (akltHQMM φ₀ hφ₀).emission = akltEmissionExpectation := by rfl

/-- Normalized trace state $\tau(X) = \frac{1}{2}\mathrm{Tr}(X)$ on the hidden qubit algebra
$\mathcal{B}(\mathcal{H}_{1/2})$. -/
def akltTraceState : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ :=
  densityFunctional ((2⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))

theorem akltTraceState_def :
    akltTraceState = densityFunctional ((2⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by rfl

@[simp, grind =]
theorem akltTraceState_apply (X : Matrix (Fin 2) (Fin 2) ℂ) :
    akltTraceState X = (2⁻¹ : ℂ) * X.trace := by
  rw [akltTraceState_def, densityFunctional_apply, Matrix.smul_mul, Matrix.one_mul,
    Matrix.trace_smul, smul_eq_mul]

/-- The maximally mixed trace functional `akltTraceState` is a valid quantum state. -/
theorem isQuantumState_akltTraceState : IsQuantumState akltTraceState := by
  have hdm : ((2⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).IsDensityMatrix := by
    have hcard : (Fintype.card (Fin 2) : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
        (2⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j; simp [Matrix.one_apply]
    rw [← hcard]; exact Matrix.isDensityMatrix_inv_card_smul_one
  rw [akltTraceState_def]; exact isQuantumState_densityFunctional hdm

end AKLTHQMM

end Papers.arxiv_2512_18642
