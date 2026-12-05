module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans-Thomas Elze, "The Dirac Equation, Mass
   and Arithmetic by Permutations of Automaton States", arXiv:2504.06883 (v1),
   https://arxiv.org/abs/2504.06883v1, DOI: https://doi.org/10.3390/e27040395. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_06883.Cogwheel
public import Papers.arxiv_2504_06883.SpinChain
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.GroupTheory.Perm.Sign

/-!
# Necklace-of-Necklaces Torus Lattice and Transverse Operators

Formalizes the torus ("Necklace of Necklaces") qubit lattice, restricted single-spin-up automaton
states, transverse position operators $\hat L(k')$, transverse unit-shift operators
$\hat U_\perp(k')$, their Cogwheel Hamiltonians $\hat H_\perp(k')$, nearest-neighbor spin-exchange
factorizations, and the qubit-space matrix algebra bridge for Hans-Thomas Elze, *"The Dirac
Equation, Mass and Arithmetic by Permutations of Automaton States"* (`arXiv:2504.06883v1`),
verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2504_06883.qubitOpMatrix`, `Papers.arxiv_2504_06883.matrixToQubitOp`,
  `Papers.arxiv_2504_06883.qubitOpMatrixAlgEquiv`,
  `Papers.arxiv_2504_06883.chainEvolutionHamiltonian`,
  `Papers.arxiv_2504_06883.exp_mul_mulVec_of_commute`: computational-basis matrix algebra
  isomorphism on `QubitSpace n`, periodic spin-chain Hamiltonian $\hat H$, and commuting matrix
  exponential eigenvector law.
- `Papers.arxiv_2504_06883.necklaceNumQubits`, `Papers.arxiv_2504_06883.NecklaceSpace`,
  `Papers.arxiv_2504_06883.necklaceSiteEquiv`, `Papers.arxiv_2504_06883.necklaceSite`,
  `Papers.arxiv_2504_06883.IsSingleSpinUp`, `Papers.arxiv_2504_06883.encodeNecklace`,
  `Papers.arxiv_2504_06883.necklaceKet`, `Papers.arxiv_2504_06883.encodeChiralNecklace`,
  `Papers.arxiv_2504_06883.chiralNecklaceKet`: $(2S)(2S+1)$-qubit torus lattice, longitudinal
  and transverse periodic boundary conditions, centered `ZMod.valMinAbs` coordinates in
  $[-S, S]$, and the $(2S+1)^{2S}$ single-spin-up ontological states.
- `Papers.arxiv_2504_06883.transversePosVal`, `Papers.arxiv_2504_06883.transversePosOp`:
  transverse position operator $\hat L(k') = \sum_{l=-S}^S \frac{l}{2}(\hat\sigma^z_{k',l}+1)$
  and its exact integer eigenvalue action on computational and single-spin-up kets.
- `Papers.arxiv_2504_06883.transverseShiftPerm`, `Papers.arxiv_2504_06883.transverseShiftOp`,
  `Papers.arxiv_2504_06883.transverseShiftZPow`,
  `Papers.arxiv_2504_06883.transverseHamiltonian`,
  `Papers.arxiv_2504_06883.transverseShiftSwapProd`,
  `Papers.arxiv_2504_06883.transverseShiftSwapProdPaper`: $(2S+1)$-periodic transverse shift
  $\hat U_\perp(k')$, Cogwheel Hamiltonian $\hat H_\perp(k')$, repaired $2S$-transposition
  product, and parity obstruction for the literal $(2S+1)$-transposition product.

## Source correspondence

- `entropy-3548001.tex` (`arXiv:2504.06883v1`):
  - `\label{A7}`: `qubitOpMatrixAlgEquiv`, `chainEvolutionHamiltonian`,
    `isHermitian_chainEvolutionHamiltonian`, `chainEvolutionHamiltonian_mem_adjoin`,
    `exp_neg_I_smul_chainEvolutionHamiltonian`.
  - `\label{PsiDirac}`, `\label{lperiod}`: `necklaceNumQubits`,
    `NecklaceSpace`, `necklaceSiteEquiv`, `necklaceSite`,
    `necklaceSite_periodicChainSite_add_two_mul`, `necklace_transverse_wrap_pos`,
    `necklace_transverse_wrap_neg`, `valMinAbs_mem_Icc_necklace`,
    `valMinAbs_intCast_of_mem_Icc`, `IsSingleSpinUp`, `encodeNecklace`, `necklaceKet`,
    `card_singleSpinUp`, `encodeChiralNecklace`, `chiralNecklaceKet`.
  - `\label{Lk}`, `\label{L2k+1}`: `transversePosVal`, `transversePosOp`,
    `transversePosOp_eq_sum_Icc`, `transversePosOp_ket`, `transversePosOp_necklaceKet`,
    `transversePosOp_chiralNecklaceKet_odd`, `transversePosOp_chiralNecklaceKet_even`.
  - `\label{Utransverse}`, `\label{scatteringopk1}`: `transverseShiftPerm`, `transverseShiftOp`,
    `transverseShiftZPow`, `transverseShiftOp_pow_period`, `transverseShiftOp_necklaceKet`,
    `transverseShiftZPow_necklaceKet`, `commute_transverseShiftOp_transversePosOp`,
    `transverseHamiltonian`, `exp_zsmul_neg_I_smul_transverseHamiltonian`,
    `commute_transverseHamiltonian_transversePosOp`, `exp_mul_mulVec_of_commute`.
  - `\label{Utransverse1}`: `transverseShiftSwapProd`, `transverseShiftOp_eq_swapProd`,
    `transverseShiftZPow_neg_one_eq_reverse_swapProd`, `transverseShiftSwapProdPaper`,
    `sign_transverseShiftPerm`, `sign_transverseShiftSwapPermPaper`,
    `transverseShiftSwapProdPaper_necklaceKet_ne`,
    `transverseShiftSwapProdPaper_ne_transverseShiftOp`.

## Formalization Notes

- Section 2.2.1, `\label{Utransverse1}` (`arXiv:2504.06883v1`, line 458): writes the
  $(2S+1)$-cycle $\hat U_\perp(k')$ as a product $\prod_{l=-S}^S \hat P_{l, l+1}(k')$ over all
  $2S+1$ values $l \in \{-S, \dots, S\}$. A $(2S+1)$-cycle is an even permutation
  (`sign_transverseShiftPerm`) and equals the product of the $2S$ transpositions
  $l = -S, \dots, S - 1$ (`transverseShiftOp_eq_swapProd`). Including the wrap-around
  transposition $l = S$ multiplies by $\hat P_{S, -S}(k')$, producing an odd permutation for all
  $S \ge 1$ (`sign_transverseShiftSwapPermPaper`) that fixes the single-up state at $l = -S$
  instead of shifting it to $-S + 1$ (`transverseShiftSwapProdPaper_necklaceKet_ne`). See
  `README.md#formalization-notes`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2504_06883

open QuantumInformation

/-! ### Section 1: Qubit-Space Matrix Algebra Isomorphism and Periodic Hamiltonians -/

private lemma ofLp_finset_sum {ι : Type*} {n : ℕ} (s : Finset ι) (f : ι → QubitSpace n)
    (x : Fin n → Bool) : (∑ i ∈ s, f i).ofLp x = ∑ i ∈ s, (f i).ofLp x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert _ _ ha ih => rw [Finset.sum_insert ha, PiLp.add_apply, ih, Finset.sum_insert ha]

/-- Computational-basis matrix representation of a linear operator on `QubitSpace n`. -/
noncomputable def qubitOpMatrix {n : ℕ} (A : QubitSpace n →ₗ[ℂ] QubitSpace n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun x y ↦ (A (ket y)).ofLp x
theorem qubitOpMatrix_def {n : ℕ} (A : QubitSpace n →ₗ[ℂ] QubitSpace n) :
    qubitOpMatrix A = Matrix.of fun x y ↦ (A (ket y)).ofLp x := by rfl
@[simp, grind =] theorem qubitOpMatrix_apply {n : ℕ} (A : QubitSpace n →ₗ[ℂ] QubitSpace n)
    (x y : Fin n → Bool) : qubitOpMatrix A x y = (A (ket y)).ofLp x := by rfl

/-- Linear operator on `QubitSpace n` induced by left multiplication by a matrix `M`. -/
noncomputable def matrixToQubitOp {n : ℕ}
    (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : QubitSpace n →ₗ[ℂ] QubitSpace n where
  toFun ψ := WithLp.toLp 2 (M *ᵥ ψ.ofLp)
  map_add' ψ φ := by ext x; simp [Matrix.mulVec_add]
  map_smul' c ψ := by ext x; simp [Matrix.mulVec_smul]
theorem matrixToQubitOp_def {n : ℕ} (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (ψ : QubitSpace n) : matrixToQubitOp M ψ = WithLp.toLp 2 (M *ᵥ ψ.ofLp) := by rfl
@[simp, grind =] theorem matrixToQubitOp_apply {n : ℕ}
    (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (matrixToQubitOp M ψ).ofLp x = (M *ᵥ ψ.ofLp) x := by rfl
@[simp] theorem matrixToQubitOp_ket {n : ℕ} (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (y : Fin n → Bool) : matrixToQubitOp M (ket y) = WithLp.toLp 2 (fun x ↦ M x y) := by
  ext x; simp [Matrix.mulVec, dotProduct, ket_apply]
theorem matrixToQubitOp_eq_of_mulVec_eq {n : ℕ}
    {M₁ M₂ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} {ψ : QubitSpace n}
    (h : M₁ *ᵥ ψ.ofLp = M₂ *ᵥ ψ.ofLp) : matrixToQubitOp M₁ ψ = matrixToQubitOp M₂ ψ := by
  ext x; simp [h]

private lemma ket_basis_decomp {n : ℕ} (ψ : QubitSpace n) :
    ψ = ∑ y : Fin n → Bool, ψ.ofLp y • ket y := by
  ext x; rw [ofLp_finset_sum]; simp [ket_apply]

@[simp] theorem qubitOpMatrix_mulVec {n : ℕ} (A : QubitSpace n →ₗ[ℂ] QubitSpace n)
    (ψ : QubitSpace n) : qubitOpMatrix A *ᵥ ψ.ofLp = (A ψ).ofLp := by
  ext x; conv_rhs => rw [ket_basis_decomp ψ, map_sum]
  rw [ofLp_finset_sum]; simp [Matrix.mulVec, dotProduct, mul_comm]

@[simp] theorem matrixToQubitOp_qubitOpMatrix {n : ℕ} (A : QubitSpace n →ₗ[ℂ] QubitSpace n) :
    matrixToQubitOp (qubitOpMatrix A) = A := by
  ext ψ x; rw [matrixToQubitOp_apply, qubitOpMatrix_mulVec]
@[simp] theorem qubitOpMatrix_matrixToQubitOp {n : ℕ}
    (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : qubitOpMatrix (matrixToQubitOp M) = M := by
  ext x y; simp
theorem qubitOpMatrix_injective {n : ℕ} : Function.Injective (@qubitOpMatrix n) :=
  Function.LeftInverse.injective matrixToQubitOp_qubitOpMatrix

@[simp] theorem qubitOpMatrix_zero {n : ℕ} :
    qubitOpMatrix (0 : QubitSpace n →ₗ[ℂ] QubitSpace n) = 0 := by ext x y; simp
@[simp] theorem qubitOpMatrix_one {n : ℕ} :
    qubitOpMatrix (1 : QubitSpace n →ₗ[ℂ] QubitSpace n) = 1 := by
  ext x y; simp [ket_apply, Matrix.one_apply]
@[simp] theorem qubitOpMatrix_add {n : ℕ} (A B : QubitSpace n →ₗ[ℂ] QubitSpace n) :
    qubitOpMatrix (A + B) = qubitOpMatrix A + qubitOpMatrix B := by ext x y; simp
@[simp] theorem qubitOpMatrix_smul {n : ℕ} (c : ℂ) (A : QubitSpace n →ₗ[ℂ] QubitSpace n) :
    qubitOpMatrix (c • A) = c • qubitOpMatrix A := by ext x y; simp
@[simp] theorem qubitOpMatrix_mul {n : ℕ} (A B : QubitSpace n →ₗ[ℂ] QubitSpace n) :
    qubitOpMatrix (A * B) = qubitOpMatrix A * qubitOpMatrix B := by
  ext x y; rw [qubitOpMatrix_apply, Matrix.mul_apply]
  simpa [Matrix.mulVec, dotProduct] using (congr_fun (qubitOpMatrix_mulVec A (B (ket y))) x).symm
@[simp] theorem qubitOpMatrix_pow {n : ℕ} (A : QubitSpace n →ₗ[ℂ] QubitSpace n) (k : ℕ) :
    qubitOpMatrix (A ^ k) = (qubitOpMatrix A) ^ k := by
  induction k with | zero => simp | succ k ih => rw [pow_succ, pow_succ, qubitOpMatrix_mul, ih]
@[simp] theorem matrixToQubitOp_one {n : ℕ} :
    matrixToQubitOp (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = 1 := by
  rw [← qubitOpMatrix_one, matrixToQubitOp_qubitOpMatrix]
@[simp] theorem matrixToQubitOp_mul {n : ℕ}
    (M₁ M₂ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    matrixToQubitOp (M₁ * M₂) = matrixToQubitOp M₁ * matrixToQubitOp M₂ :=
  qubitOpMatrix_injective (by simp)
@[simp] theorem commute_qubitOpMatrix_iff {n : ℕ} {A B : QubitSpace n →ₗ[ℂ] QubitSpace n} :
    Commute (qubitOpMatrix A) (qubitOpMatrix B) ↔ Commute A B := by
  simp only [Commute, SemiconjBy, ← qubitOpMatrix_mul, qubitOpMatrix_injective.eq_iff]

/-- $\mathbb{C}$-algebra isomorphism between operators on `QubitSpace n` and matrices indexed by
`Fin n → Bool`. -/
noncomputable def qubitOpMatrixAlgEquiv (n : ℕ) :
    (QubitSpace n →ₗ[ℂ] QubitSpace n) ≃ₐ[ℂ] Matrix (Fin n → Bool) (Fin n → Bool) ℂ where
  toFun := qubitOpMatrix
  invFun := matrixToQubitOp
  left_inv := matrixToQubitOp_qubitOpMatrix
  right_inv := qubitOpMatrix_matrixToQubitOp
  map_mul' := qubitOpMatrix_mul
  map_add' := qubitOpMatrix_add
  commutes' c := by ext x y; simp [Algebra.algebraMap_eq_smul_one, ket_apply, Matrix.one_apply]
@[simp] theorem qubitOpMatrixAlgEquiv_apply {n : ℕ} (A : QubitSpace n →ₗ[ℂ] QubitSpace n) :
    qubitOpMatrixAlgEquiv n A = qubitOpMatrix A := by rfl
@[simp] theorem qubitOpMatrixAlgEquiv_symm_apply {n : ℕ}
    (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    (qubitOpMatrixAlgEquiv n).symm M = matrixToQubitOp M := by rfl

/-- Conjugate transpose of `qubitOpMatrix (sitePermOp σ)` equals
`qubitOpMatrix (sitePermOp σ.symm)`. -/
@[simp] theorem conjTranspose_qubitOpMatrix_sitePermOp {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (qubitOpMatrix (sitePermOp σ))ᴴ = qubitOpMatrix (sitePermOp σ.symm) := by
  ext x y
  have heq : (y = x ∘ σ.symm) ↔ (x = y ∘ σ) :=
    ⟨fun h ↦ by subst h; ext i; simp, fun h ↦ by subst h; ext i; simp⟩
  simp [Matrix.conjTranspose_apply, ket_apply, heq]

/-- Every site-permutation operator has a unitary computational-basis matrix. -/
@[simp] theorem qubitOpMatrix_sitePermOp_mem_unitaryGroup {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    qubitOpMatrix (sitePermOp σ) ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change qubitOpMatrix (sitePermOp σ) * (qubitOpMatrix (sitePermOp σ))ᴴ = 1
  rw [conjTranspose_qubitOpMatrix_sitePermOp, ← qubitOpMatrix_mul, ← sitePermOp_mul,
    ← Equiv.Perm.inv_def, mul_inv_cancel, sitePermOp_one, qubitOpMatrix_one]

/-- Integer powers of `qubitOpMatrix (sitePermOp σ)` match `sitePermOp (σ ^ z)`. -/
theorem qubitOpMatrix_sitePermOp_zpow {n : ℕ} (σ : Equiv.Perm (Fin n)) (z : ℤ) :
    qubitOpMatrix (sitePermOp (σ ^ z)) = (qubitOpMatrix (sitePermOp σ)) ^ z := by
  have hinv (τ : Equiv.Perm (Fin n)) :
      (qubitOpMatrix (sitePermOp τ))⁻¹ = qubitOpMatrix (sitePermOp τ⁻¹) :=
    Matrix.inv_eq_left_inv (by
      rw [← qubitOpMatrix_mul, ← sitePermOp_mul, inv_mul_cancel, sitePermOp_one,
        qubitOpMatrix_one])
  cases z with
  | ofNat k => simp only [Int.ofNat_eq_natCast, zpow_natCast, sitePermOp_pow, qubitOpMatrix_pow]
  | negSucc k => rw [zpow_negSucc, zpow_negSucc, ← hinv, sitePermOp_pow, qubitOpMatrix_pow]

/-- Discrete Fourier polynomial Hamiltonian $\hat H$ of the $2S$-site staggered spin-chain
evolution operator $\hat U$. -/
noncomputable def chainEvolutionHamiltonian (S : ℕ) [NeZero S] (T : ℝ) :
    Matrix (Fin (2 * S) → Bool) (Fin (2 * S) → Bool) ℂ :=
  periodicMatrixHamiltonian S T (qubitOpMatrix (chainEvolutionOp S))
theorem chainEvolutionHamiltonian_def (S : ℕ) [NeZero S] (T : ℝ) :
    chainEvolutionHamiltonian S T =
      periodicMatrixHamiltonian S T (qubitOpMatrix (chainEvolutionOp S)) := by rfl

private lemma qubitOpMatrix_chainEvolutionOp_pow_self (S : ℕ) [NeZero S] :
    qubitOpMatrix (chainEvolutionOp S) ^ S = 1 := by
  rw [← qubitOpMatrix_pow, chainEvolutionOp_pow_self, qubitOpMatrix_one]

private lemma qubitOpMatrix_list_prod {n : ℕ} (L : List (QubitSpace n →ₗ[ℂ] QubitSpace n)) :
    qubitOpMatrix L.prod = (L.map qubitOpMatrix).prod := by
  induction L with
  | nil => simp
  | cons A As ih => rw [List.prod_cons, List.map_cons, List.prod_cons, qubitOpMatrix_mul, ih]

/-- `chainEvolutionHamiltonian S T` is Hermitian for all $S \ne 0$ and $T$. -/
theorem isHermitian_chainEvolutionHamiltonian (S : ℕ) [NeZero S] (T : ℝ) :
    (chainEvolutionHamiltonian S T).IsHermitian := by
  rw [chainEvolutionHamiltonian_def]
  refine isHermitian_periodicMatrixHamiltonian T ?_ (qubitOpMatrix_chainEvolutionOp_pow_self S)
  rw [chainEvolutionOp_eq_prod_spinExchangeOp, qubitOpMatrix_mul, qubitOpMatrix_list_prod,
    qubitOpMatrix_list_prod]
  refine Submonoid.mul_mem _ (Submonoid.list_prod_mem _ ?_) (Submonoid.list_prod_mem _ ?_) <;>
    · simp only [List.mem_map, List.mem_ofFn]
      rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      rw [spinExchangeOp_def]
      exact qubitOpMatrix_sitePermOp_mem_unitaryGroup _

/-- `chainEvolutionHamiltonian S T` lies in the $\mathbb{C}$-subalgebra generated by $\hat U$ and
$\hat U^\dagger$. -/
theorem chainEvolutionHamiltonian_mem_adjoin (S : ℕ) [NeZero S] (T : ℝ) :
    chainEvolutionHamiltonian S T ∈ Algebra.adjoin ℂ
      ({qubitOpMatrix (chainEvolutionOp S), (qubitOpMatrix (chainEvolutionOp S))ᴴ} : Set _) := by
  rw [chainEvolutionHamiltonian_def]; exact periodicMatrixHamiltonian_mem_adjoin S T _

/-- Exact time-$T$ reconstruction $\exp(-i T \hat H) = \hat U$ for the spin-chain Hamiltonian. -/
theorem exp_neg_I_smul_chainEvolutionHamiltonian (S : ℕ) [NeZero S] {T : ℝ} (hT : T ≠ 0) :
    NormedSpace.exp (-(Complex.I * (T : ℂ)) • chainEvolutionHamiltonian S T) =
      qubitOpMatrix (chainEvolutionOp S) := by
  rw [chainEvolutionHamiltonian_def]
  exact exp_neg_I_smul_periodicMatrixHamiltonian hT (qubitOpMatrix_chainEvolutionOp_pow_self S)

/-- Action of $\exp(A D)$ on a right eigenvector $D v = c v$ when $A$ and $D$ commute. -/
theorem exp_mul_mulVec_of_commute {m : Type*} [Fintype m] [DecidableEq m]
    {A D : Matrix m m ℂ} (hcomm : Commute A D) {v : m → ℂ} {c : ℂ} (hv : D *ᵥ v = c • v) :
    NormedSpace.exp (A * D) *ᵥ v = NormedSpace.exp (c • A) *ᵥ v := by
  let _ : NormedRing (Matrix m m ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix m m ℂ) := Matrix.linftyOpNormedAlgebra
  have hDpow (r : ℕ) : (D ^ r) *ᵥ v = (c ^ r) • v := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv, smul_smul, pow_succ]
  have hpow (r : ℕ) : ((A * D) ^ r) *ᵥ v = ((c • A) ^ r) *ᵥ v := by
    rw [hcomm.mul_pow, ← Matrix.mulVec_mulVec, hDpow, Matrix.mulVec_smul, smul_pow,
      Matrix.smul_mulVec]
  let evalVec : Matrix m m ℂ →+ (m → ℂ) :=
    { toFun := fun X ↦ X *ᵥ v, map_zero' := by simp
      map_add' := fun X Y ↦ Matrix.add_mulVec X Y v }
  have hcont : Continuous evalVec := continuous_id.matrix_mulVec continuous_const
  have hsum (M : Matrix m m ℂ) :=
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) M).map evalVec hcont
  exact (hsum (A * D)).unique ((hsum (c • A)).congr_fun fun r ↦ by
    dsimp [evalVec]; rw [Matrix.smul_mulVec, Matrix.smul_mulVec, hpow r])

/-! ### Section 2: Necklace-of-Necklaces Torus Lattice and Periodic Coordinates -/

/-- Total number of torus qubits $(2S)(2S + 1)$ in the Necklace-of-Necklaces automaton. -/
abbrev necklaceNumQubits (S : ℕ) : ℕ := (2 * S) * (2 * S + 1)
/-- Hilbert space `QubitSpace ((2 * S) * (2 * S + 1))` of the Necklace-of-Necklaces automaton. -/
abbrev NecklaceSpace (S : ℕ) : Type := QubitSpace (necklaceNumQubits S)

private def zmodSuccFinEquiv (n : ℕ) : ZMod (n + 1) ≃ Fin (n + 1) where
  toFun l := ⟨l.val, l.val_lt⟩
  invFun f := (f.val : ZMod (n + 1))
  left_inv l := ZMod.natCast_zmod_val l
  right_inv f := Fin.ext (ZMod.val_natCast_of_lt f.isLt)

/-- Canonical bijection between torus site pairs `(i, l)` and `Fin (necklaceNumQubits S)`. -/
def necklaceSiteEquiv (S : ℕ) :
    (Fin (2 * S) × ZMod (2 * S + 1)) ≃ Fin (necklaceNumQubits S) :=
  (Equiv.prodCongr (Equiv.refl (Fin (2 * S))) (zmodSuccFinEquiv (2 * S))).trans finProdFinEquiv

/-- Flattened qubit index of longitudinal site `i` and transverse necklace coordinate `l`. -/
def necklaceSite (S : ℕ) (i : Fin (2 * S)) (l : ZMod (2 * S + 1)) : Fin (necklaceNumQubits S) :=
  necklaceSiteEquiv S (i, l)
theorem necklaceSite_def (S : ℕ) (i : Fin (2 * S)) (l : ZMod (2 * S + 1)) :
    necklaceSite S i l = necklaceSiteEquiv S (i, l) := by rfl
@[simp, grind =] theorem necklaceSiteEquiv_symm_necklaceSite (S : ℕ) (i : Fin (2 * S))
    (l : ZMod (2 * S + 1)) : (necklaceSiteEquiv S).symm (necklaceSite S i l) = (i, l) := by
  exact (necklaceSiteEquiv S).symm_apply_apply (i, l)
@[simp] theorem necklaceSite_symm_apply (S : ℕ) (q : Fin (necklaceNumQubits S)) :
    necklaceSite S ((necklaceSiteEquiv S).symm q).1 ((necklaceSiteEquiv S).symm q).2 = q := by
  exact (necklaceSiteEquiv S).apply_symm_apply q
theorem necklaceSite_injective (S : ℕ) : Function.Injective (Function.uncurry (necklaceSite S)) :=
  by exact (necklaceSiteEquiv S).injective
@[simp] theorem necklaceSite_inj {S : ℕ} {i₁ i₂ : Fin (2 * S)} {l₁ l₂ : ZMod (2 * S + 1)} :
    necklaceSite S i₁ l₁ = necklaceSite S i₂ l₂ ↔ i₁ = i₂ ∧ l₁ = l₂ := by
  rw [necklaceSite_def, necklaceSite_def, (necklaceSiteEquiv S).apply_eq_iff_eq, Prod.mk.injEq]
theorem exists_necklaceSite (S : ℕ) (q : Fin (necklaceNumQubits S)) :
    ∃ (i : Fin (2 * S)) (l : ZMod (2 * S + 1)), q = necklaceSite S i l :=
  ⟨((necklaceSiteEquiv S).symm q).1, ((necklaceSiteEquiv S).symm q).2,
    (necklaceSite_symm_apply S q).symm⟩

/-- Longitudinal periodic boundary condition modulo $2S$ along the torus. -/
theorem necklaceSite_periodicChainSite_add_two_mul (S : ℕ) [NeZero S] (m : ℤ)
    (l : ZMod (2 * S + 1)) :
    necklaceSite S (periodicChainSite S (m + 2 * S)) l =
      necklaceSite S (periodicChainSite S m) l := by
  rw [periodicChainSite_add_two_mul]

/-- Upper transverse periodic wrap-around $S + 1 \equiv -S$ in `ZMod (2 * S + 1)`. -/
theorem necklace_transverse_wrap_pos (S : ℕ) :
    ((S : ℤ) + 1 : ZMod (2 * S + 1)) = -((S : ℤ) : ZMod (2 * S + 1)) := by
  rw [eq_neg_iff_add_eq_zero]
  have hcast : (((S : ℤ) + 1 : ZMod (2 * S + 1)) + (S : ℤ)) =
      ((2 * S + 1 : ℕ) : ZMod (2 * S + 1)) := by push_cast; ring
  rw [hcast, ZMod.natCast_self]

/-- Lower transverse periodic wrap-around $-S - 1 \equiv S$ in `ZMod (2 * S + 1)`. -/
theorem necklace_transverse_wrap_neg (S : ℕ) :
    (-(S : ℤ) - 1 : ZMod (2 * S + 1)) = ((S : ℤ) : ZMod (2 * S + 1)) := by
  rw [sub_eq_iff_eq_add]; exact (necklace_transverse_wrap_pos S).symm

/-- Centered integer representative `l.valMinAbs` on `ZMod (2 * S + 1)` lies in $[-S, S]$. -/
theorem valMinAbs_mem_Icc_necklace (S : ℕ) (l : ZMod (2 * S + 1)) :
    -(S : ℤ) ≤ l.valMinAbs ∧ l.valMinAbs ≤ (S : ℤ) := by
  have h := ZMod.natAbs_valMinAbs_le l; omega

/-- Casting $m \in [-S, S]$ into `ZMod (2 * S + 1)` and taking `valMinAbs` recovers $m$. -/
theorem valMinAbs_intCast_of_mem_Icc {S : ℕ} {m : ℤ} (hm₁ : -(S : ℤ) ≤ m) (hm₂ : m ≤ (S : ℤ)) :
    ((m : ZMod (2 * S + 1))).valMinAbs = m := by
  set y : ℤ := ((m : ZMod (2 * S + 1))).valMinAbs
  have hy_bound := ZMod.natAbs_valMinAbs_le (m : ZMod (2 * S + 1))
  have hy_icc : -(S : ℤ) ≤ y ∧ y ≤ (S : ℤ) := by omega
  have hy_cast : ((y - m : ℤ) : ZMod (2 * S + 1)) = 0 := by
    rw [Int.cast_sub, ZMod.coe_valMinAbs, sub_self]
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (y - m) (2 * S + 1)).mp hy_cast
  have h2S : ((2 * S + 1 : ℕ) : ℤ) = 2 * (S : ℤ) + 1 := by push_cast; ring
  rw [h2S] at hk
  rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
  · exfalso; nlinarith
  · omega
  · exfalso; nlinarith

/-- Integer casts map `Finset.Icc (-S) S` onto `Finset.univ : Finset (ZMod (2 * S + 1))`. -/
theorem image_intCast_Icc_necklace (S : ℕ) :
    (Finset.Icc (-(S : ℤ)) (S : ℤ)).image (fun m : ℤ ↦ (m : ZMod (2 * S + 1))) = Finset.univ := by
  ext l; simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_univ, iff_true]
  exact ⟨l.valMinAbs, valMinAbs_mem_Icc_necklace S l, ZMod.coe_valMinAbs l⟩

/-- Reindexing any sum over `ZMod (2 * S + 1)` as an integer sum over `Finset.Icc (-S) S`. -/
theorem sum_zmod_necklace_eq_sum_Icc {α : Type*} [AddCommMonoid α] (S : ℕ)
    (f : ZMod (2 * S + 1) → α) :
    (∑ l : ZMod (2 * S + 1), f l) =
      ∑ m ∈ Finset.Icc (-(S : ℤ)) (S : ℤ), f (m : ZMod (2 * S + 1)) :=
  Finset.sum_bij (fun l _ ↦ l.valMinAbs)
    (fun l _ ↦ Finset.mem_Icc.mpr (valMinAbs_mem_Icc_necklace S l))
    (fun _ _ _ _ h ↦ ZMod.valMinAbs_inj.mp h)
    (fun m hm ↦ ⟨(m : ZMod (2 * S + 1)), Finset.mem_univ _,
      valMinAbs_intCast_of_mem_Icc (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2⟩)
    (fun l _ ↦ by rw [ZMod.coe_valMinAbs])

/-! ### Section 3: Restricted Single-Spin-Up Automaton States -/

/-- Single-spin-up restriction: each longitudinal coordinate `i` has a unique transverse site `l`
with spin up (`false`, corresponding to $s_{i,l} = +1$). -/
def IsSingleSpinUp (S : ℕ) (x : Fin (necklaceNumQubits S) → Bool) : Prop :=
  ∀ i : Fin (2 * S), ∃! l : ZMod (2 * S + 1), x (necklaceSite S i l) = false
theorem isSingleSpinUp_def (S : ℕ) (x : Fin (necklaceNumQubits S) → Bool) :
    IsSingleSpinUp S x =
      (∀ i : Fin (2 * S), ∃! l : ZMod (2 * S + 1), x (necklaceSite S i l) = false) := by rfl
@[simp, grind =] theorem isSingleSpinUp_iff (S : ℕ) (x : Fin (necklaceNumQubits S) → Bool) :
    IsSingleSpinUp S x ↔
      ∀ i : Fin (2 * S), ∃! l : ZMod (2 * S + 1), x (necklaceSite S i l) = false := by rfl

/-- Decidability of `IsSingleSpinUp S x` by finite quantification over torus sites. -/
instance instDecidableIsSingleSpinUp (S : ℕ) (x : Fin (necklaceNumQubits S) → Bool) :
    Decidable (IsSingleSpinUp S x) :=
  decidable_of_iff
    (∀ i : Fin (2 * S), ∃ l : ZMod (2 * S + 1),
      x (necklaceSite S i l) = false ∧ ∀ l', x (necklaceSite S i l') = false → l' = l)
    (by simp only [isSingleSpinUp_iff, ExistsUnique])

/-- Ontological bitstring encoding a transverse position profile `pos` with spin up (`false`) at
`pos i` and spin down (`true`) at all `l ≠ pos i`. -/
def encodeNecklace (S : ℕ) (pos : Fin (2 * S) → ZMod (2 * S + 1)) :
    Fin (necklaceNumQubits S) → Bool :=
  fun q ↦ let p := (necklaceSiteEquiv S).symm q; decide (p.2 ≠ pos p.1)
theorem encodeNecklace_def (S : ℕ) (pos : Fin (2 * S) → ZMod (2 * S + 1)) :
    encodeNecklace S pos =
      fun q ↦ let p := (necklaceSiteEquiv S).symm q; decide (p.2 ≠ pos p.1) := by rfl
@[simp, grind =] theorem encodeNecklace_necklaceSite (S : ℕ)
    (pos : Fin (2 * S) → ZMod (2 * S + 1)) (i : Fin (2 * S)) (l : ZMod (2 * S + 1)) :
    encodeNecklace S pos (necklaceSite S i l) = decide (l ≠ pos i) := by
  simp [encodeNecklace_def]

/-- Spin variable values $s_{i,l} \in \{+1, -1\}$ of `encodeNecklace S pos`. -/
theorem bitSpin_encodeNecklace_necklaceSite (S : ℕ) (pos : Fin (2 * S) → ZMod (2 * S + 1))
    (i : Fin (2 * S)) (l : ZMod (2 * S + 1)) :
    bitSpin (encodeNecklace S pos (necklaceSite S i l)) = if l = pos i then 1 else -1 := by
  by_cases hl : l = pos i <;> simp [hl]

theorem encodeNecklace_injective (S : ℕ) : Function.Injective (encodeNecklace S) := by
  intro pos₁ pos₂ h; ext i
  have hi := congr_fun h (necklaceSite S i (pos₁ i))
  rw [encodeNecklace_necklaceSite, encodeNecklace_necklaceSite] at hi
  by_contra hne; simp [hne] at hi
@[simp] theorem encodeNecklace_inj {S : ℕ} {pos₁ pos₂ : Fin (2 * S) → ZMod (2 * S + 1)} :
    encodeNecklace S pos₁ = encodeNecklace S pos₂ ↔ pos₁ = pos₂ :=
  (encodeNecklace_injective S).eq_iff

theorem isSingleSpinUp_encodeNecklace (S : ℕ) (pos : Fin (2 * S) → ZMod (2 * S + 1)) :
    IsSingleSpinUp S (encodeNecklace S pos) := by
  rw [isSingleSpinUp_iff]; exact fun i ↦ ⟨pos i, by simp, fun l hl ↦ by simpa using hl⟩

/-- A torus bitstring satisfies `IsSingleSpinUp S` iff it equals `encodeNecklace S pos`. -/
theorem isSingleSpinUp_iff_exists_encodeNecklace (S : ℕ) (x : Fin (necklaceNumQubits S) → Bool) :
    IsSingleSpinUp S x ↔ ∃ pos : Fin (2 * S) → ZMod (2 * S + 1), x = encodeNecklace S pos := by
  constructor
  · intro hx; rw [isSingleSpinUp_iff] at hx
    choose pos hpos huniq using hx
    refine ⟨pos, funext fun q ↦ ?_⟩
    obtain ⟨i, l, rfl⟩ := exists_necklaceSite S q
    rw [encodeNecklace_necklaceSite]
    cases hxl : x (necklaceSite S i l)
    · have heq := huniq i l hxl; simp [heq]
    · symm; rw [decide_eq_true_eq]; intro h; rw [h, hpos i] at hxl; cases hxl
  · rintro ⟨pos, rfl⟩; exact isSingleSpinUp_encodeNecklace S pos

/-- Bijection between transverse position profiles and single-spin-up torus configurations. -/
noncomputable def singleSpinUpEquiv (S : ℕ) :
    (Fin (2 * S) → ZMod (2 * S + 1)) ≃ {x // IsSingleSpinUp S x} :=
  Equiv.ofBijective (fun pos ↦ ⟨encodeNecklace S pos, isSingleSpinUp_encodeNecklace S pos⟩)
    ⟨fun _ _ h ↦ encodeNecklace_injective S (Subtype.ext_iff.mp h),
      fun ⟨x, hx⟩ ↦ let ⟨pos, hpos⟩ := (isSingleSpinUp_iff_exists_encodeNecklace S x).mp hx
        ⟨pos, Subtype.ext hpos.symm⟩⟩

/-- There are $(2S + 1)^{2S}$ restricted single-spin-up ontological states. -/
theorem card_singleSpinUp (S : ℕ) :
    Fintype.card {x // IsSingleSpinUp S x} = (2 * S + 1) ^ (2 * S) := by
  rw [← Fintype.card_congr (singleSpinUpEquiv S)]; simp

/-- Computational-basis ket $|\Psi\rangle$ encoding transverse position profile `pos`. -/
noncomputable def necklaceKet (S : ℕ) (pos : Fin (2 * S) → ZMod (2 * S + 1)) : NecklaceSpace S :=
  ket (encodeNecklace S pos)
theorem necklaceKet_def (S : ℕ) (pos : Fin (2 * S) → ZMod (2 * S + 1)) :
    necklaceKet S pos = ket (encodeNecklace S pos) := by rfl
@[simp] theorem necklaceKet_inj {S : ℕ} {pos₁ pos₂ : Fin (2 * S) → ZMod (2 * S + 1)} :
    necklaceKet S pos₁ = necklaceKet S pos₂ ↔ pos₁ = pos₂ := by
  refine ⟨fun h ↦ encodeNecklace_injective S ?_, congr_arg _⟩
  by_contra hne
  have heval := congr_arg (fun ψ : NecklaceSpace S ↦ ψ.ofLp (encodeNecklace S pos₁)) h
  simp [necklaceKet_def, ket_apply, hne] at heval
theorem isNormalizedState_necklaceKet (S : ℕ) (pos : Fin (2 * S) → ZMod (2 * S + 1)) :
    IsNormalizedState (necklaceKet S pos) := by
  rw [isNormalizedState_iff_inner_self_eq_one (𝕜 := ℂ), necklaceKet_def, inner_ket_left]
  simp [ket_apply]

/-- Chiral `(sL, sR)` transverse position profile assigning `p.1 k` to `oddChainSite S k` and
`p.2 k` to `evenChainSite S k`. -/
def chiralNecklacePos (S : ℕ)
    (p : (ZMod S → ZMod (2 * S + 1)) × (ZMod S → ZMod (2 * S + 1))) :
    Fin (2 * S) → ZMod (2 * S + 1) :=
  fun i ↦ if i.val % 2 = 0 then p.1 ((i.val / 2 : ℕ) : ZMod S)
    else p.2 ((i.val / 2 : ℕ) : ZMod S)
@[simp, grind =] theorem chiralNecklacePos_oddChainSite (S : ℕ) [NeZero S]
    (p : (ZMod S → ZMod (2 * S + 1)) × (ZMod S → ZMod (2 * S + 1))) (k : ZMod S) :
    chiralNecklacePos S p (oddChainSite S k) = p.1 k := by simp [chiralNecklacePos]
@[simp, grind =] theorem chiralNecklacePos_evenChainSite (S : ℕ) [NeZero S]
    (p : (ZMod S → ZMod (2 * S + 1)) × (ZMod S → ZMod (2 * S + 1))) (k : ZMod S) :
    chiralNecklacePos S p (evenChainSite S k) = p.2 k := by
  simp [chiralNecklacePos, Nat.mul_add_div]
theorem chiralNecklacePos_injective (S : ℕ) [NeZero S] :
    Function.Injective (chiralNecklacePos S) := by
  rintro ⟨L₁, R₁⟩ ⟨L₂, R₂⟩ h
  exact Prod.ext (funext fun k ↦ by simpa using congr_fun h (oddChainSite S k))
    (funext fun k ↦ by simpa using congr_fun h (evenChainSite S k))
@[simp] theorem chiralNecklacePos_inj {S : ℕ} [NeZero S]
    {p₁ p₂ : (ZMod S → ZMod (2 * S + 1)) × (ZMod S → ZMod (2 * S + 1))} :
    chiralNecklacePos S p₁ = chiralNecklacePos S p₂ ↔ p₁ = p₂ :=
  (chiralNecklacePos_injective S).eq_iff
@[simp] theorem update_chiralNecklacePos_oddChainSite (S : ℕ) [NeZero S]
    (p : (ZMod S → ZMod (2 * S + 1)) × (ZMod S → ZMod (2 * S + 1))) (k : ZMod S)
    (v : ZMod (2 * S + 1)) :
    Function.update (chiralNecklacePos S p) (oddChainSite S k) v =
      chiralNecklacePos S (Function.update p.1 k v, p.2) := by
  ext i; rcases eq_oddChainSite_or_evenChainSite S i with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · by_cases hm : m = k <;> simp [hm]
  · simp [Function.update_of_ne (oddChainSite_ne_evenChainSite S k m).symm]
@[simp] theorem update_chiralNecklacePos_evenChainSite (S : ℕ) [NeZero S]
    (p : (ZMod S → ZMod (2 * S + 1)) × (ZMod S → ZMod (2 * S + 1))) (k : ZMod S)
    (v : ZMod (2 * S + 1)) :
    Function.update (chiralNecklacePos S p) (evenChainSite S k) v =
      chiralNecklacePos S (p.1, Function.update p.2 k v) := by
  ext i; rcases eq_oddChainSite_or_evenChainSite S i with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · simp [Function.update_of_ne (oddChainSite_ne_evenChainSite S m k)]
  · by_cases hm : m = k <;> simp [hm]

/-- Chiral ontological bitstring encoding for a pair `(sL, sR)` of odd/even profiles. -/
def encodeChiralNecklace (S : ℕ)
    (p : (ZMod S → ZMod (2 * S + 1)) × (ZMod S → ZMod (2 * S + 1))) :
    Fin (necklaceNumQubits S) → Bool :=
  encodeNecklace S (chiralNecklacePos S p)
theorem encodeChiralNecklace_def (S : ℕ)
    (p : (ZMod S → ZMod (2 * S + 1)) × (ZMod S → ZMod (2 * S + 1))) :
    encodeChiralNecklace S p = encodeNecklace S (chiralNecklacePos S p) := by rfl
@[simp] theorem encodeChiralNecklace_oddChainSite (S : ℕ) [NeZero S]
    (p : (ZMod S → ZMod (2 * S + 1)) × (ZMod S → ZMod (2 * S + 1))) (k : ZMod S)
    (l : ZMod (2 * S + 1)) :
    encodeChiralNecklace S p (necklaceSite S (oddChainSite S k) l) = decide (l ≠ p.1 k) := by
  simp [encodeChiralNecklace_def]
@[simp] theorem encodeChiralNecklace_evenChainSite (S : ℕ) [NeZero S]
    (p : (ZMod S → ZMod (2 * S + 1)) × (ZMod S → ZMod (2 * S + 1))) (k : ZMod S)
    (l : ZMod (2 * S + 1)) :
    encodeChiralNecklace S p (necklaceSite S (evenChainSite S k) l) = decide (l ≠ p.2 k) := by
  simp [encodeChiralNecklace_def]
theorem isSingleSpinUp_encodeChiralNecklace (S : ℕ)
    (p : (ZMod S → ZMod (2 * S + 1)) × (ZMod S → ZMod (2 * S + 1))) :
    IsSingleSpinUp S (encodeChiralNecklace S p) := by
  rw [encodeChiralNecklace_def]; exact isSingleSpinUp_encodeNecklace S _
theorem encodeChiralNecklace_injective (S : ℕ) [NeZero S] :
    Function.Injective (encodeChiralNecklace S) :=
  (encodeNecklace_injective S).comp (chiralNecklacePos_injective S)

/-- Chiral single-spin-up ket encoding `(sL, sR)` on `NecklaceSpace S`. -/
noncomputable def chiralNecklaceKet (S : ℕ)
    (p : (ZMod S → ZMod (2 * S + 1)) × (ZMod S → ZMod (2 * S + 1))) : NecklaceSpace S :=
  ket (encodeChiralNecklace S p)
theorem chiralNecklaceKet_def (S : ℕ)
    (p : (ZMod S → ZMod (2 * S + 1)) × (ZMod S → ZMod (2 * S + 1))) :
    chiralNecklaceKet S p = ket (encodeChiralNecklace S p) := by rfl
theorem chiralNecklaceKet_eq_necklaceKet (S : ℕ)
    (p : (ZMod S → ZMod (2 * S + 1)) × (ZMod S → ZMod (2 * S + 1))) :
    chiralNecklaceKet S p = necklaceKet S (chiralNecklacePos S p) := by rfl
@[simp] theorem chiralNecklaceKet_inj {S : ℕ} [NeZero S]
    {p₁ p₂ : (ZMod S → ZMod (2 * S + 1)) × (ZMod S → ZMod (2 * S + 1))} :
    chiralNecklaceKet S p₁ = chiralNecklaceKet S p₂ ↔ p₁ = p₂ := by
  rw [chiralNecklaceKet_eq_necklaceKet, chiralNecklaceKet_eq_necklaceKet, necklaceKet_inj,
    chiralNecklacePos_inj]

/-! ### Section 4: Transverse Position Operator $\hat L(k')$ -/

/-- Transverse position eigenvalue functional $\sum_l l \cdot \mathbf{1}_{s_{i,l}=+1}$ on torus
configurations. -/
def transversePosVal (S : ℕ) (i : Fin (2 * S)) (x : Fin (necklaceNumQubits S) → Bool) : ℤ :=
  ∑ l : ZMod (2 * S + 1), if x (necklaceSite S i l) = false then l.valMinAbs else 0
theorem transversePosVal_def (S : ℕ) (i : Fin (2 * S)) (x : Fin (necklaceNumQubits S) → Bool) :
    transversePosVal S i x =
      ∑ l : ZMod (2 * S + 1), if x (necklaceSite S i l) = false then l.valMinAbs else 0 := by rfl
@[simp] theorem transversePosVal_encodeNecklace (S : ℕ) (i : Fin (2 * S))
    (pos : Fin (2 * S) → ZMod (2 * S + 1)) :
    transversePosVal S i (encodeNecklace S pos) = (pos i).valMinAbs := by
  simp [transversePosVal_def]

/-- Transverse position operator $\hat L(i) = \sum_{l} \frac{l}{2}(\hat\sigma^z_{i,l} + 1)$ on
`NecklaceSpace S`. -/
noncomputable def transversePosOp (S : ℕ) (i : Fin (2 * S)) :
    NecklaceSpace S →ₗ[ℂ] NecklaceSpace S :=
  ∑ l : ZMod (2 * S + 1), ((l.valMinAbs : ℂ) / 2) • (pauliZOp (necklaceSite S i l) + 1)
theorem transversePosOp_def (S : ℕ) (i : Fin (2 * S)) :
    transversePosOp S i =
      ∑ l : ZMod (2 * S + 1), ((l.valMinAbs : ℂ) / 2) • (pauliZOp (necklaceSite S i l) + 1) := by
  rfl

/-- Centered integer interval sum representation $\sum_{l=-S}^S \frac{l}{2}(\hat\sigma^z_{i,l}+1)$
of `transversePosOp S i`. -/
theorem transversePosOp_eq_sum_Icc (S : ℕ) (i : Fin (2 * S)) :
    transversePosOp S i = ∑ l ∈ Finset.Icc (-(S : ℤ)) (S : ℤ),
      ((l : ℂ) / 2) • (pauliZOp (necklaceSite S i (l : ZMod (2 * S + 1))) + 1) := by
  rw [transversePosOp_def, sum_zmod_necklace_eq_sum_Icc]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [valMinAbs_intCast_of_mem_Icc (Finset.mem_Icc.mp hl).1 (Finset.mem_Icc.mp hl).2]

/-- Diagonal coordinate action of `transversePosOp S i`. -/
@[simp, grind =] theorem transversePosOp_apply (S : ℕ) (i : Fin (2 * S)) (ψ : NecklaceSpace S)
    (x : Fin (necklaceNumQubits S) → Bool) :
    (transversePosOp S i ψ).ofLp x = (transversePosVal S i x : ℂ) * ψ.ofLp x := by
  rw [transversePosOp_def, LinearMap.sum_apply, ofLp_finset_sum, transversePosVal_def,
    Int.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [LinearMap.smul_apply, LinearMap.add_apply, one_apply_eq_self, PiLp.smul_apply,
    PiLp.add_apply, pauliZOp_apply, smul_eq_mul]
  cases hx : x (necklaceSite S i l) <;> simp [bitSpin_false, bitSpin_true]; ring

@[simp] theorem qubitOpMatrix_transversePosOp (S : ℕ) (i : Fin (2 * S)) :
    qubitOpMatrix (transversePosOp S i) =
      Matrix.diagonal (fun x ↦ (transversePosVal S i x : ℂ)) := by
  ext x y; by_cases hxy : x = y <;> simp [Matrix.diagonal, ket_apply, hxy]
@[simp] theorem transversePosOp_ket (S : ℕ) (i : Fin (2 * S))
    (x : Fin (necklaceNumQubits S) → Bool) :
    transversePosOp S i (ket x) = (transversePosVal S i x : ℂ) • ket x := by
  ext y; by_cases hyx : y = x <;> simp [ket_apply, hyx]
theorem qubitOpMatrix_transversePosOp_mulVec_ket (S : ℕ) (i : Fin (2 * S))
    (x : Fin (necklaceNumQubits S) → Bool) :
    qubitOpMatrix (transversePosOp S i) *ᵥ (ket x).ofLp =
      (transversePosVal S i x : ℂ) • (ket x).ofLp := by
  rw [qubitOpMatrix_mulVec, transversePosOp_ket]; rfl

/-- Single-spin-up kets satisfy $\hat L(i)|\Psi\rangle = l_i |\Psi\rangle$. -/
@[simp] theorem transversePosOp_necklaceKet (S : ℕ) (i : Fin (2 * S))
    (pos : Fin (2 * S) → ZMod (2 * S + 1)) :
    transversePosOp S i (necklaceKet S pos) = ((pos i).valMinAbs : ℂ) • necklaceKet S pos := by
  rw [necklaceKet_def, transversePosOp_ket, transversePosVal_encodeNecklace]
theorem qubitOpMatrix_transversePosOp_mulVec_necklaceKet (S : ℕ) (i : Fin (2 * S))
    (pos : Fin (2 * S) → ZMod (2 * S + 1)) :
    qubitOpMatrix (transversePosOp S i) *ᵥ (necklaceKet S pos).ofLp =
      ((pos i).valMinAbs : ℂ) • (necklaceKet S pos).ofLp := by
  rw [qubitOpMatrix_mulVec, transversePosOp_necklaceKet]; rfl
@[simp] theorem transversePosOp_chiralNecklaceKet_odd (S : ℕ) [NeZero S] (k : ZMod S)
    (p : (ZMod S → ZMod (2 * S + 1)) × (ZMod S → ZMod (2 * S + 1))) :
    transversePosOp S (oddChainSite S k) (chiralNecklaceKet S p) =
      ((p.1 k).valMinAbs : ℂ) • chiralNecklaceKet S p := by
  rw [chiralNecklaceKet_eq_necklaceKet, transversePosOp_necklaceKet,
    chiralNecklacePos_oddChainSite]
@[simp] theorem transversePosOp_chiralNecklaceKet_even (S : ℕ) [NeZero S] (k : ZMod S)
    (p : (ZMod S → ZMod (2 * S + 1)) × (ZMod S → ZMod (2 * S + 1))) :
    transversePosOp S (evenChainSite S k) (chiralNecklaceKet S p) =
      ((p.2 k).valMinAbs : ℂ) • chiralNecklaceKet S p := by
  rw [chiralNecklaceKet_eq_necklaceKet, transversePosOp_necklaceKet,
    chiralNecklacePos_evenChainSite]
@[simp] theorem commute_transversePosOp (S : ℕ) (i j : Fin (2 * S)) :
    Commute (transversePosOp S i) (transversePosOp S j) := by
  rw [Commute, SemiconjBy]; ext ψ x; simp [mul_left_comm]

/-! ### Section 5: Transverse Unit Shift $\hat U_\perp(k')$, $2S$-Swap Product, and Parity -/

private def transverseCoordPerm (S : ℕ) (i : Fin (2 * S)) :
    Equiv.Perm (Fin (2 * S) × ZMod (2 * S + 1)) where
  toFun p := (p.1, if p.1 = i then p.2 + 1 else p.2)
  invFun p := (p.1, if p.1 = i then p.2 - 1 else p.2)
  left_inv p := by rcases p with ⟨j, l⟩; by_cases hj : j = i <;> simp [hj]
  right_inv p := by rcases p with ⟨j, l⟩; by_cases hj : j = i <;> simp [hj]

/-- Torus site permutation shifting transverse necklace `i` by $+1$ and fixing all `j ≠ i`. -/
def transverseShiftPerm (S : ℕ) (i : Fin (2 * S)) : Equiv.Perm (Fin (necklaceNumQubits S)) :=
  (necklaceSiteEquiv S).symm.trans ((transverseCoordPerm S i).trans (necklaceSiteEquiv S))
@[simp, grind =] theorem transverseShiftPerm_necklaceSite_same (S : ℕ) (i : Fin (2 * S))
    (l : ZMod (2 * S + 1)) :
    transverseShiftPerm S i (necklaceSite S i l) = necklaceSite S i (l + 1) := by
  simp [transverseShiftPerm, transverseCoordPerm, necklaceSite_def]
@[simp] theorem transverseShiftPerm_necklaceSite_ne {S : ℕ} {i j : Fin (2 * S)} (hij : j ≠ i)
    (l : ZMod (2 * S + 1)) :
    transverseShiftPerm S i (necklaceSite S j l) = necklaceSite S j l := by
  simp [transverseShiftPerm, transverseCoordPerm, necklaceSite_def, hij]

theorem transverseShiftPerm_zpow_necklaceSite_same (S : ℕ) (i : Fin (2 * S)) (z : ℤ)
    (l : ZMod (2 * S + 1)) :
    ((transverseShiftPerm S i) ^ z) (necklaceSite S i l) = necklaceSite S i (l + z) := by
  have hnat (k : ℕ) (m : ZMod (2 * S + 1)) :
      ((transverseShiftPerm S i) ^ k) (necklaceSite S i m) = necklaceSite S i (m + k) := by
    induction k generalizing m with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, transverseShiftPerm_necklaceSite_same,
        Nat.cast_add, Nat.cast_one, add_assoc]
  cases z with
  | ofNat k => simpa using hnat k l
  | negSucc k =>
    rw [zpow_negSucc]
    exact (Equiv.Perm.inv_def _).symm ▸
      ((transverseShiftPerm S i ^ (k + 1)).symm_apply_eq.mpr <| by
        rw [hnat]; congr 1; push_cast; ring)

theorem transverseShiftPerm_zpow_necklaceSite_ne {S : ℕ} {i j : Fin (2 * S)} (hij : j ≠ i)
    (z : ℤ) (l : ZMod (2 * S + 1)) :
    ((transverseShiftPerm S i) ^ z) (necklaceSite S j l) = necklaceSite S j l := by
  have hnat (k : ℕ) :
      ((transverseShiftPerm S i) ^ k) (necklaceSite S j l) = necklaceSite S j l := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, transverseShiftPerm_necklaceSite_ne hij]
  cases z with
  | ofNat k => exact hnat k
  | negSucc k =>
    rw [zpow_negSucc]
    exact (Equiv.Perm.inv_def _).symm ▸
      ((transverseShiftPerm S i ^ (k + 1)).symm_apply_eq.mpr (hnat (k + 1)).symm)

@[simp] theorem transverseShiftPerm_pow_period (S : ℕ) (i : Fin (2 * S)) :
    (transverseShiftPerm S i) ^ (2 * S + 1) = 1 := by
  refine Equiv.ext fun q ↦ ?_
  obtain ⟨j, l, rfl⟩ := exists_necklaceSite S q
  by_cases hj : j = i
  · subst hj
    have h := transverseShiftPerm_zpow_necklaceSite_same S j ((2 * S + 1 : ℕ) : ℤ) l
    rw [zpow_natCast, Int.cast_natCast, ZMod.natCast_self, add_zero] at h; exact h
  · have h := transverseShiftPerm_zpow_necklaceSite_ne hj ((2 * S + 1 : ℕ) : ℤ) l
    rw [zpow_natCast] at h; exact h

/-- Unitary positive transverse unit-shift operator $\hat U_\perp(i)$ on `NecklaceSpace S`. -/
def transverseShiftOp (S : ℕ) (i : Fin (2 * S)) : NecklaceSpace S →ₗ[ℂ] NecklaceSpace S :=
  sitePermOp (transverseShiftPerm S i)
theorem transverseShiftOp_def (S : ℕ) (i : Fin (2 * S)) :
    transverseShiftOp S i = sitePermOp (transverseShiftPerm S i) := by rfl

/-- Integer-power transverse shift operator $\hat U_\perp(i)^z$ on `NecklaceSpace S`. -/
def transverseShiftZPow (S : ℕ) (i : Fin (2 * S)) (z : ℤ) :
    NecklaceSpace S →ₗ[ℂ] NecklaceSpace S :=
  sitePermOp ((transverseShiftPerm S i) ^ z)
theorem transverseShiftZPow_def (S : ℕ) (i : Fin (2 * S)) (z : ℤ) :
    transverseShiftZPow S i z = sitePermOp ((transverseShiftPerm S i) ^ z) := by rfl
@[simp] theorem transverseShiftZPow_zero (S : ℕ) (i : Fin (2 * S)) :
    transverseShiftZPow S i 0 = 1 := by simp [transverseShiftZPow_def]
@[simp] theorem transverseShiftZPow_one (S : ℕ) (i : Fin (2 * S)) :
    transverseShiftZPow S i 1 = transverseShiftOp S i := by
  simp [transverseShiftZPow_def, transverseShiftOp_def]
@[simp] theorem transverseShiftZPow_natCast (S : ℕ) (i : Fin (2 * S)) (k : ℕ) :
    transverseShiftZPow S i (k : ℤ) = (transverseShiftOp S i) ^ k := by
  rw [transverseShiftZPow_def, zpow_natCast, sitePermOp_pow, transverseShiftOp_def]
theorem transverseShiftZPow_add (S : ℕ) (i : Fin (2 * S)) (z₁ z₂ : ℤ) :
    transverseShiftZPow S i (z₁ + z₂) =
      transverseShiftZPow S i z₁ * transverseShiftZPow S i z₂ := by
  rw [transverseShiftZPow_def, zpow_add, sitePermOp_mul, ← transverseShiftZPow_def,
    ← transverseShiftZPow_def]
@[simp] theorem transverseShiftOp_pow_period (S : ℕ) (i : Fin (2 * S)) :
    (transverseShiftOp S i) ^ (2 * S + 1) = 1 := by
  rw [transverseShiftOp_def, ← sitePermOp_pow, transverseShiftPerm_pow_period, sitePermOp_one]
@[simp] theorem qubitOpMatrix_transverseShiftZPow (S : ℕ) (i : Fin (2 * S)) (z : ℤ) :
    qubitOpMatrix (transverseShiftZPow S i z) = (qubitOpMatrix (transverseShiftOp S i)) ^ z := by
  rw [transverseShiftZPow_def, transverseShiftOp_def]
  exact qubitOpMatrix_sitePermOp_zpow (transverseShiftPerm S i) z
@[simp] theorem qubitOpMatrix_transverseShiftOp_mem_unitaryGroup (S : ℕ) (i : Fin (2 * S)) :
    qubitOpMatrix (transverseShiftOp S i) ∈
      Matrix.unitaryGroup (Fin (necklaceNumQubits S) → Bool) ℂ := by
  rw [transverseShiftOp_def]; exact qubitOpMatrix_sitePermOp_mem_unitaryGroup _

/-- Action of $\hat U_\perp(i)^z$ on single-spin-up kets shifts coordinate `pos i` by `z`. -/
@[simp] theorem transverseShiftZPow_necklaceKet (S : ℕ) (i : Fin (2 * S)) (z : ℤ)
    (pos : Fin (2 * S) → ZMod (2 * S + 1)) :
    transverseShiftZPow S i z (necklaceKet S pos) =
      necklaceKet S (Function.update pos i (pos i + z)) := by
  rw [transverseShiftZPow_def, necklaceKet_def, sitePermOp_ket, necklaceKet_def]
  congr 1; ext q; obtain ⟨j, l, rfl⟩ := exists_necklaceSite S q
  change encodeNecklace S pos (((transverseShiftPerm S i ^ z)⁻¹) (necklaceSite S j l)) = _
  rw [← zpow_neg]
  by_cases hj : j = i
  · subst hj
    rw [transverseShiftPerm_zpow_necklaceSite_same, encodeNecklace_necklaceSite,
      encodeNecklace_necklaceSite, Function.update_self]
    simp [Int.cast_neg, ← sub_eq_add_neg, sub_eq_iff_eq_add]
  · rw [transverseShiftPerm_zpow_necklaceSite_ne hj, encodeNecklace_necklaceSite,
      encodeNecklace_necklaceSite, Function.update_of_ne hj]

/-- Positive unit shift $\hat U_\perp(i)|\Psi\rangle$ increments `pos i` by $+1$. -/
@[simp] theorem transverseShiftOp_necklaceKet (S : ℕ) (i : Fin (2 * S))
    (pos : Fin (2 * S) → ZMod (2 * S + 1)) :
    transverseShiftOp S i (necklaceKet S pos) =
      necklaceKet S (Function.update pos i (pos i + 1)) := by
  simpa using transverseShiftZPow_necklaceKet S i 1 pos

private lemma transverseShiftPerm_commute (S : ℕ) (i j : Fin (2 * S)) :
    Commute (transverseShiftPerm S i) (transverseShiftPerm S j) := by
  by_cases hij : i = j
  · subst hij; exact Commute.refl _
  · rw [Commute, SemiconjBy]; ext q; obtain ⟨m, l, rfl⟩ := exists_necklaceSite S q
    by_cases hmi : m = i
    · subst hmi; simp [hij]
    · by_cases hmj : m = j
      · subst hmj; simp [Ne.symm hij]
      · simp [hmi, hmj]

theorem commute_transverseShiftZPow (S : ℕ) (i j : Fin (2 * S)) (z₁ z₂ : ℤ) :
    Commute (transverseShiftZPow S i z₁) (transverseShiftZPow S j z₂) := by
  rw [Commute, SemiconjBy, transverseShiftZPow_def, transverseShiftZPow_def, ← sitePermOp_mul,
    ← sitePermOp_mul, ((transverseShiftPerm_commute S i j).zpow_left z₁).zpow_right z₂]
theorem commute_transverseShiftOp (S : ℕ) (i j : Fin (2 * S)) :
    Commute (transverseShiftOp S i) (transverseShiftOp S j) := by
  simpa using commute_transverseShiftZPow S i j 1 1

theorem commute_transverseShiftZPow_transversePosOp {S : ℕ} {i j : Fin (2 * S)} (hij : i ≠ j)
    (z : ℤ) : Commute (transverseShiftZPow S i z) (transversePosOp S j) := by
  rw [Commute, SemiconjBy]; ext ψ x
  simp only [mul_apply_eq_comp, transverseShiftZPow_def, sitePermOp_apply, transversePosOp_apply]
  congr 2; simp only [transversePosVal_def]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Function.comp_apply, transverseShiftPerm_zpow_necklaceSite_ne hij.symm]
theorem commute_transverseShiftOp_transversePosOp {S : ℕ} {i j : Fin (2 * S)} (hij : i ≠ j) :
    Commute (transverseShiftOp S i) (transversePosOp S j) := by
  simpa using commute_transverseShiftZPow_transversePosOp hij 1

/-- Transverse Cogwheel Hamiltonian $\hat H_\perp(i)$ of the $(2S+1)$-periodic shift
$\hat U_\perp(i)$. -/
noncomputable def transverseHamiltonian (S : ℕ) (T : ℝ) (i : Fin (2 * S)) :
    Matrix (Fin (necklaceNumQubits S) → Bool) (Fin (necklaceNumQubits S) → Bool) ℂ :=
  periodicMatrixHamiltonian (2 * S + 1) T (qubitOpMatrix (transverseShiftOp S i))
theorem transverseHamiltonian_def (S : ℕ) (T : ℝ) (i : Fin (2 * S)) :
    transverseHamiltonian S T i =
      periodicMatrixHamiltonian (2 * S + 1) T (qubitOpMatrix (transverseShiftOp S i)) := by rfl

private lemma qubitOpMatrix_transverseShiftOp_pow_period (S : ℕ) (i : Fin (2 * S)) :
    qubitOpMatrix (transverseShiftOp S i) ^ (2 * S + 1) = 1 := by
  rw [← qubitOpMatrix_pow, transverseShiftOp_pow_period, qubitOpMatrix_one]

theorem isHermitian_transverseHamiltonian (S : ℕ) (T : ℝ) (i : Fin (2 * S)) :
    (transverseHamiltonian S T i).IsHermitian := by
  rw [transverseHamiltonian_def]
  exact isHermitian_periodicMatrixHamiltonian T
    (qubitOpMatrix_transverseShiftOp_mem_unitaryGroup S i)
    (qubitOpMatrix_transverseShiftOp_pow_period S i)

theorem exp_neg_I_smul_transverseHamiltonian (S : ℕ) {T : ℝ} (hT : T ≠ 0) (i : Fin (2 * S)) :
    NormedSpace.exp (-(Complex.I * (T : ℂ)) • transverseHamiltonian S T i) =
      qubitOpMatrix (transverseShiftOp S i) := by
  rw [transverseHamiltonian_def]
  exact exp_neg_I_smul_periodicMatrixHamiltonian hT
    (qubitOpMatrix_transverseShiftOp_pow_period S i)

theorem exp_zsmul_neg_I_smul_transverseHamiltonian (S : ℕ) {T : ℝ} (hT : T ≠ 0)
    (i : Fin (2 * S)) (z : ℤ) :
    NormedSpace.exp (z • (-(Complex.I * (T : ℂ)) • transverseHamiltonian S T i)) =
      qubitOpMatrix (transverseShiftZPow S i z) := by
  rw [transverseHamiltonian_def,
    exp_zsmul_neg_I_smul_periodicMatrixHamiltonian hT
      (qubitOpMatrix_transverseShiftOp_pow_period S i),
    qubitOpMatrix_transverseShiftZPow]

theorem commute_transverseHamiltonian (S : ℕ) (T : ℝ) (i j : Fin (2 * S)) :
    Commute (transverseHamiltonian S T i) (transverseHamiltonian S T j) := by
  rw [transverseHamiltonian_def, transverseHamiltonian_def]
  have h1 : Commute (qubitOpMatrix (transverseShiftOp S j))
      (periodicMatrixHamiltonian (2 * S + 1) T (qubitOpMatrix (transverseShiftOp S i))) :=
    (commute_periodicMatrixHamiltonian (2 * S + 1) T
      (commute_qubitOpMatrix_iff.mpr (commute_transverseShiftOp S i j))).symm
  exact (commute_periodicMatrixHamiltonian (2 * S + 1) T h1).symm

theorem commute_transverseHamiltonian_transversePosOp {S : ℕ} (T : ℝ) {i j : Fin (2 * S)}
    (hij : i ≠ j) :
    Commute (transverseHamiltonian S T i) (qubitOpMatrix (transversePosOp S j)) := by
  rw [transverseHamiltonian_def]
  exact commute_periodicMatrixHamiltonian (2 * S + 1) T
    (commute_qubitOpMatrix_iff.mpr (commute_transverseShiftOp_transversePosOp hij))

/-! ### Section 6: Nearest-Neighbor Transposition Factorization and Parity Obstruction -/

private lemma list_prod_adjacent_swaps {α : Type*} [DecidableEq α] :
    ∀ {n : ℕ} {a : Fin (n + 1) → α} (_ha : Function.Injective a),
      let P : Equiv.Perm α :=
        (List.ofFn fun m : Fin n ↦ Equiv.swap (a m.castSucc) (a m.succ)).prod
      (∀ x, (∀ k, x ≠ a k) → P x = x) ∧
      (∀ k : Fin n, P (a k.castSucc) = a k.succ) ∧
      P (a (Fin.last n)) = a 0
  | 0, a, _ => ⟨fun _ _ ↦ rfl, fun k ↦ Fin.elim0 k, rfl⟩
  | n + 1, a, ha => by
    have ha' : Function.Injective (fun k : Fin (n + 1) ↦ a k.succ) :=
      fun _ _ h ↦ Fin.succ_injective _ (ha h)
    obtain ⟨hfix', hstep', hlast'⟩ := list_prod_adjacent_swaps ha'
    have hcons : (List.ofFn fun m : Fin (n + 1) ↦ Equiv.swap (a m.castSucc) (a m.succ)).prod =
        Equiv.swap (a 0) (a (Fin.succ 0)) *
          (List.ofFn fun m : Fin n ↦ Equiv.swap (a m.castSucc.succ) (a m.succ.succ)).prod := by
      rw [List.ofFn_succ, List.prod_cons, Fin.castSucc_zero]
      exact congr_arg _ (congr_arg List.prod
        (congr_arg List.ofFn (funext fun m ↦ by rw [Fin.castSucc_succ])))
    refine ⟨fun x hx ↦ ?_, fun k ↦ ?_, ?_⟩
    · rw [hcons, Equiv.Perm.mul_apply, hfix' x (fun k ↦ hx k.succ),
        Equiv.swap_apply_of_ne_of_ne (hx 0) (hx (Fin.succ 0))]
    · rw [hcons, Equiv.Perm.mul_apply]
      refine Fin.cases ?_ (fun j ↦ ?_) k
      · rw [Fin.castSucc_zero, hfix' (a 0) (fun m h ↦ Fin.succ_ne_zero m (ha h).symm),
          Equiv.swap_apply_left]
      · rw [Fin.castSucc_succ, hstep' j, Equiv.swap_apply_of_ne_of_ne
          (ha.ne (Fin.succ_ne_zero _)) (ha.ne ((Fin.succ_injective _).ne (Fin.succ_ne_zero j)))]
    · rw [hcons, Equiv.Perm.mul_apply, show Fin.last (n + 1) = (Fin.last n).succ from rfl,
        hlast', Equiv.swap_apply_right]

private def necklaceCycleNode (S : ℕ) (i : Fin (2 * S)) (k : Fin (2 * S + 1)) :
    Fin (necklaceNumQubits S) :=
  necklaceSite S i ((-(S : ℤ) + (k.val : ℤ) : ℤ) : ZMod (2 * S + 1))

private lemma necklaceCycleNode_injective (S : ℕ) (i : Fin (2 * S)) :
    Function.Injective (necklaceCycleNode S i) := by
  intro k₁ k₂ h
  have hz : ((-(S : ℤ) + (k₁.val : ℤ) : ℤ) : ZMod (2 * S + 1)) =
      ((-(S : ℤ) + (k₂.val : ℤ) : ℤ) : ZMod (2 * S + 1)) := (necklaceSite_inj.mp h).2
  simp only [Int.cast_add, Int.cast_neg, Int.cast_natCast, add_right_inj] at hz
  have hv := congr_arg ZMod.val hz
  rw [ZMod.val_natCast_of_lt k₁.isLt, ZMod.val_natCast_of_lt k₂.isLt] at hv
  exact Fin.ext hv

private lemma transverseShiftPerm_eq_prod_swaps (S : ℕ) (i : Fin (2 * S)) :
    transverseShiftPerm S i = (List.ofFn fun m : Fin (2 * S) ↦
      let l : ℤ := -(S : ℤ) + m.val
      Equiv.swap (necklaceSite S i (l : ZMod (2 * S + 1)))
        (necklaceSite S i ((l + 1 : ℤ) : ZMod (2 * S + 1)))).prod := by
  obtain ⟨hfix, hstep, hlast⟩ := list_prod_adjacent_swaps (necklaceCycleNode_injective S i)
  have hlist : (List.ofFn fun m : Fin (2 * S) ↦
        Equiv.swap (necklaceCycleNode S i m.castSucc) (necklaceCycleNode S i m.succ)) =
      List.ofFn fun m : Fin (2 * S) ↦
        let l : ℤ := -(S : ℤ) + m.val
        Equiv.swap (necklaceSite S i (l : ZMod (2 * S + 1)))
          (necklaceSite S i ((l + 1 : ℤ) : ZMod (2 * S + 1))) :=
    congr_arg List.ofFn (funext fun m ↦ by
      dsimp only [necklaceCycleNode]; rw [Fin.val_castSucc, Fin.val_succ]; push_cast; ring_nf)
  rw [← hlist]
  let f : Fin (2 * S + 1) → ZMod (2 * S + 1) :=
    fun k ↦ ((-(S : ℤ) + (k.val : ℤ) : ℤ) : ZMod (2 * S + 1))
  have hf_inj : Function.Injective f := fun k₁ k₂ h ↦
    necklaceCycleNode_injective S i (congr_arg (necklaceSite S i) h)
  have hbij := Finite.injective_iff_bijective.mp hf_inj
  refine Equiv.ext fun q ↦ ?_
  obtain ⟨j, l, rfl⟩ := exists_necklaceSite S q
  by_cases hj : j = i
  · subst hj
    obtain ⟨k, rfl⟩ := hbij.2 l
    by_cases hk : k = Fin.last (2 * S)
    · subst hk
      have heq : necklaceSite S j (f (Fin.last (2 * S))) =
          necklaceCycleNode S j (Fin.last (2 * S)) := rfl
      rw [heq, hlast]; dsimp only [necklaceCycleNode]
      rw [Fin.val_last, Fin.val_zero, Nat.cast_zero, add_zero,
        transverseShiftPerm_necklaceSite_same]
      congr 1
      have hs : -(S : ℤ) + ((2 * S : ℕ) : ℤ) = (S : ℤ) := by omega
      rw [hs, Int.cast_neg, ← necklace_transverse_wrap_pos S]
    · obtain ⟨m, rfl⟩ := Fin.eq_castSucc_of_ne_last hk
      have heq : necklaceSite S j (f m.castSucc) = necklaceCycleNode S j m.castSucc := rfl
      rw [heq, hstep m]; dsimp only [necklaceCycleNode]
      rw [Fin.val_castSucc, Fin.val_succ, transverseShiftPerm_necklaceSite_same]
      congr 1; push_cast; ring
  · rw [transverseShiftPerm_necklaceSite_ne hj,
      (hfix (necklaceSite S j l) fun k h ↦ hj (necklaceSite_inj.mp h).1)]

/-- Repaired ordered product of the $2S$ nearest-neighbor spin-exchange operators
$l = -S, \dots, S - 1$ along transverse necklace `i`. -/
def transverseShiftSwapProd (S : ℕ) (i : Fin (2 * S)) :
    NecklaceSpace S →ₗ[ℂ] NecklaceSpace S :=
  (List.ofFn fun m : Fin (2 * S) ↦
    let l : ℤ := -(S : ℤ) + m.val
    spinExchangeOp (necklaceSite S i (l : ZMod (2 * S + 1)))
      (necklaceSite S i ((l + 1 : ℤ) : ZMod (2 * S + 1)))).prod
theorem transverseShiftSwapProd_def (S : ℕ) (i : Fin (2 * S)) :
    transverseShiftSwapProd S i = (List.ofFn fun m : Fin (2 * S) ↦
      let l : ℤ := -(S : ℤ) + m.val
      spinExchangeOp (necklaceSite S i (l : ZMod (2 * S + 1)))
        (necklaceSite S i ((l + 1 : ℤ) : ZMod (2 * S + 1)))).prod := by rfl

/-- Exact factorization of $\hat U_\perp(i)$ as the product of $2S$ nearest-neighbor exchanges. -/
theorem transverseShiftOp_eq_swapProd (S : ℕ) (i : Fin (2 * S)) :
    transverseShiftOp S i = transverseShiftSwapProd S i := by
  rw [transverseShiftOp_def, transverseShiftPerm_eq_prod_swaps, ← sitePermMonoidHom_apply,
    map_list_prod, List.map_ofFn, transverseShiftSwapProd_def]
  exact congr_arg List.prod (congr_arg List.ofFn (funext fun m ↦ by
    dsimp only [Function.comp_apply]; rw [sitePermMonoidHom_apply, spinExchangeOp_def]))

/-- Negative unit shift $\hat U_\perp(i)^{-1}$ as the reversed product of the $2S$ exchanges. -/
theorem transverseShiftZPow_neg_one_eq_reverse_swapProd (S : ℕ) (i : Fin (2 * S)) :
    transverseShiftZPow S i (-1) = ((List.ofFn fun m : Fin (2 * S) ↦
      let l : ℤ := -(S : ℤ) + m.val
      spinExchangeOp (necklaceSite S i (l : ZMod (2 * S + 1)))
        (necklaceSite S i ((l + 1 : ℤ) : ZMod (2 * S + 1)))).reverse).prod := by
  rw [transverseShiftZPow_def, zpow_neg_one, transverseShiftPerm_eq_prod_swaps,
    List.prod_inv_reverse, ← sitePermMonoidHom_apply, map_list_prod, List.map_reverse,
    List.map_map, List.map_ofFn]
  exact congr_arg List.prod (congr_arg List.reverse (congr_arg List.ofFn (funext fun m ↦ by
    dsimp only [Function.comp_apply]; rw [Equiv.swap_inv, sitePermMonoidHom_apply,
      spinExchangeOp_def])))

/-- Literal $(2S + 1)$-transposition site permutation corresponding to $l = -S, \dots, S$. -/
def transverseShiftSwapPermPaper (S : ℕ) (i : Fin (2 * S)) :
    Equiv.Perm (Fin (necklaceNumQubits S)) :=
  (List.ofFn fun m : Fin (2 * S + 1) ↦
    let l : ℤ := -(S : ℤ) + m.val
    Equiv.swap (necklaceSite S i (l : ZMod (2 * S + 1)))
      (necklaceSite S i ((l + 1 : ℤ) : ZMod (2 * S + 1)))).prod
theorem transverseShiftSwapPermPaper_def (S : ℕ) (i : Fin (2 * S)) :
    transverseShiftSwapPermPaper S i = (List.ofFn fun m : Fin (2 * S + 1) ↦
      let l : ℤ := -(S : ℤ) + m.val
      Equiv.swap (necklaceSite S i (l : ZMod (2 * S + 1)))
        (necklaceSite S i ((l + 1 : ℤ) : ZMod (2 * S + 1)))).prod := by rfl

/-- Literal $(2S + 1)$-transposition operator printed in the source for $l = -S, \dots, S$. -/
def transverseShiftSwapProdPaper (S : ℕ) (i : Fin (2 * S)) :
    NecklaceSpace S →ₗ[ℂ] NecklaceSpace S :=
  (List.ofFn fun m : Fin (2 * S + 1) ↦
    let l : ℤ := -(S : ℤ) + m.val
    spinExchangeOp (necklaceSite S i (l : ZMod (2 * S + 1)))
      (necklaceSite S i ((l + 1 : ℤ) : ZMod (2 * S + 1)))).prod
theorem transverseShiftSwapProdPaper_def (S : ℕ) (i : Fin (2 * S)) :
    transverseShiftSwapProdPaper S i = (List.ofFn fun m : Fin (2 * S + 1) ↦
      let l : ℤ := -(S : ℤ) + m.val
      spinExchangeOp (necklaceSite S i (l : ZMod (2 * S + 1)))
        (necklaceSite S i ((l + 1 : ℤ) : ZMod (2 * S + 1)))).prod := by rfl
theorem transverseShiftSwapProdPaper_eq_sitePermOp (S : ℕ) (i : Fin (2 * S)) :
    transverseShiftSwapProdPaper S i = sitePermOp (transverseShiftSwapPermPaper S i) := by
  rw [transverseShiftSwapPermPaper_def, ← sitePermMonoidHom_apply, map_list_prod, List.map_ofFn,
    transverseShiftSwapProdPaper_def]
  exact congr_arg List.prod (congr_arg List.ofFn (funext fun m ↦ by
    dsimp only [Function.comp_apply]; rw [sitePermMonoidHom_apply, spinExchangeOp_def])).symm

/-- `transverseShiftSwapPermPaper S i` differs from `transverseShiftPerm S i` by the wrap-around
transposition swapping `S` and `-S` on necklace `i`. -/
theorem transverseShiftSwapPermPaper_eq_mul_swap (S : ℕ) (i : Fin (2 * S)) :
    transverseShiftSwapPermPaper S i = transverseShiftPerm S i *
      Equiv.swap (necklaceSite S i ((S : ℤ) : ZMod (2 * S + 1)))
        (necklaceSite S i (-((S : ℤ) : ZMod (2 * S + 1)))) := by
  rw [transverseShiftSwapPermPaper_def, List.ofFn_succ', List.prod_concat]
  simp only [Fin.val_castSucc, ← transverseShiftPerm_eq_prod_swaps]
  congr 2
  · simp only [Fin.val_last]; congr 2; omega
  · simp only [Fin.val_last]
    have hs : -(S : ℤ) + ((2 * S : ℕ) : ℤ) = (S : ℤ) := by omega
    rw [hs, Int.cast_add, Int.cast_one, necklace_transverse_wrap_pos]

/-- `transverseShiftPerm S i` is an even permutation (`sign = 1`) for all `S`. -/
theorem sign_transverseShiftPerm (S : ℕ) (i : Fin (2 * S)) :
    Equiv.Perm.sign (transverseShiftPerm S i) = 1 := by
  have hi := i.isLt
  rw [transverseShiftPerm_eq_prod_swaps, Equiv.Perm.sign_prod_list_swap]
  · simp [pow_mul]
  · simp only [List.mem_ofFn]; rintro _ ⟨m, rfl⟩
    refine ⟨_, _, ?_, rfl⟩
    rw [ne_eq, necklaceSite_inj, not_and_or]; right; intro h
    have h01 : (0 : ZMod (2 * S + 1)) = 1 := by push_cast at h; linear_combination h
    let _ : Fact (1 < 2 * S + 1) := ⟨by omega⟩
    exact zero_ne_one h01

private lemma cast_pos_ne_neg_necklace {S : ℕ} (hS : 1 ≤ S) :
    ((S : ℤ) : ZMod (2 * S + 1)) ≠ -((S : ℤ) : ZMod (2 * S + 1)) := fun h ↦ by
  rw [← Int.cast_neg] at h
  have hv := congr_arg ZMod.valMinAbs h
  rw [valMinAbs_intCast_of_mem_Icc (by omega) (by omega),
    valMinAbs_intCast_of_mem_Icc (by omega) (by omega)] at hv
  omega

/-- For all $S \ge 1$, `transverseShiftSwapPermPaper S i` is an odd permutation (`sign = -1`). -/
theorem sign_transverseShiftSwapPermPaper {S : ℕ} (hS : 1 ≤ S) (i : Fin (2 * S)) :
    Equiv.Perm.sign (transverseShiftSwapPermPaper S i) = -1 := by
  rw [transverseShiftSwapPermPaper_eq_mul_swap, map_mul, sign_transverseShiftPerm, one_mul]
  exact Equiv.Perm.sign_swap
    (necklaceSite_inj.not.mpr (not_and_of_not_right _ (cast_pos_ne_neg_necklace hS)))

/-- Parity inequality `transverseShiftSwapPermPaper S i ≠ transverseShiftPerm S i` for $S \ge 1$.
-/
theorem transverseShiftSwapPermPaper_ne_transverseShiftPerm {S : ℕ} (hS : 1 ≤ S)
    (i : Fin (2 * S)) : transverseShiftSwapPermPaper S i ≠ transverseShiftPerm S i := fun h ↦ by
  have hs := congr_arg Equiv.Perm.sign h
  rw [sign_transverseShiftSwapPermPaper hS, sign_transverseShiftPerm] at hs
  exact absurd (congr_arg Units.val hs) (by decide)

/-- The literal $(2S+1)$-transposition product leaves the single-spin-up ket at $l = -S$
completely fixed instead of shifting it. -/
theorem transverseShiftSwapProdPaper_necklaceKet_neg (S : ℕ) (i : Fin (2 * S)) :
    transverseShiftSwapProdPaper S i
        (necklaceKet S (fun _ ↦ -((S : ℤ) : ZMod (2 * S + 1)))) =
      necklaceKet S (fun _ ↦ -((S : ℤ) : ZMod (2 * S + 1))) := by
  let l₀ : ZMod (2 * S + 1) := -((S : ℤ) : ZMod (2 * S + 1))
  have hfix_i : transverseShiftSwapPermPaper S i (necklaceSite S i l₀) = necklaceSite S i l₀ := by
    rw [transverseShiftSwapPermPaper_eq_mul_swap, Equiv.Perm.mul_apply, Equiv.swap_apply_right,
      transverseShiftPerm_necklaceSite_same, necklace_transverse_wrap_pos]
  have hfix_ne {j : Fin (2 * S)} (hj : j ≠ i) (l : ZMod (2 * S + 1)) :
      transverseShiftSwapPermPaper S i (necklaceSite S j l) = necklaceSite S j l := by
    rw [transverseShiftSwapPermPaper_eq_mul_swap, Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne (by simp [hj]) (by simp [hj]),
      transverseShiftPerm_necklaceSite_ne hj]
  rw [transverseShiftSwapProdPaper_eq_sitePermOp, necklaceKet_def, sitePermOp_ket]
  congr 1; ext q; obtain ⟨j, l, rfl⟩ := exists_necklaceSite S q
  by_cases hj : j = i
  · subst hj
    by_cases hl : l = l₀
    · subst hl
      have hs := (transverseShiftSwapPermPaper S j).symm_apply_eq.mpr hfix_i.symm
      rw [Function.comp_apply, hs]
    · have hne_symm : (transverseShiftSwapPermPaper S j).symm (necklaceSite S j l) ≠
          necklaceSite S j l₀ := fun h ↦ by
        have h' := congr_arg (transverseShiftSwapPermPaper S j) h
        rw [Equiv.apply_symm_apply, hfix_i] at h'
        exact hl (necklaceSite_inj.mp h').2
      obtain ⟨j', l', hq'⟩ := exists_necklaceSite S
        ((transverseShiftSwapPermPaper S j).symm (necklaceSite S j l))
      have hj' : j' = j := by
        by_contra hne_j
        have h1 := congr_arg (transverseShiftSwapPermPaper S j) hq'
        rw [Equiv.apply_symm_apply, hfix_ne hne_j] at h1
        exact hne_j (necklaceSite_inj.mp h1).1.symm
      subst hj'
      have hl' : l' ≠ l₀ := fun h ↦ hne_symm (by rw [hq', h])
      rw [Function.comp_apply, hq', encodeNecklace_necklaceSite, encodeNecklace_necklaceSite,
        decide_eq_true hl', decide_eq_true hl]
  · have hs := (transverseShiftSwapPermPaper S i).symm_apply_eq.mpr (hfix_ne hj l).symm
    rw [Function.comp_apply, hs]

/-- Single-spin-up counterexample for all $S \ge 1$: `transverseShiftSwapProdPaper S i` disagrees
with `transverseShiftOp S i` on the valid single-up state `necklaceKet S (fun _ ↦ -S)`. -/
theorem transverseShiftSwapProdPaper_necklaceKet_ne {S : ℕ} (hS : 1 ≤ S) (i : Fin (2 * S)) :
    transverseShiftSwapProdPaper S i
        (necklaceKet S (fun _ ↦ -((S : ℤ) : ZMod (2 * S + 1)))) ≠
      transverseShiftOp S i
        (necklaceKet S (fun _ ↦ -((S : ℤ) : ZMod (2 * S + 1)))) := by
  rw [transverseShiftSwapProdPaper_necklaceKet_neg, transverseShiftOp_necklaceKet, ne_eq,
    necklaceKet_inj]
  intro h
  have hi := congr_fun h i
  rw [Function.update_self] at hi
  have h10 : (0 : ZMod (2 * S + 1)) = 1 := by linear_combination hi
  let _ : Fact (1 < 2 * S + 1) := ⟨by omega⟩
  exact zero_ne_one h10

/-- Concrete $S = 1, i = 0$ single-spin-up counterexample to the literal $(2S+1)$-swap product. -/
theorem transverseShiftSwapProdPaper_one_zero_necklaceKet :
    transverseShiftSwapProdPaper 1 0 (necklaceKet 1 (fun _ ↦ (-1 : ZMod 3))) =
        necklaceKet 1 (fun _ ↦ (-1 : ZMod 3)) ∧
      transverseShiftSwapProdPaper 1 0 (necklaceKet 1 (fun _ ↦ (-1 : ZMod 3))) ≠
        transverseShiftOp 1 0 (necklaceKet 1 (fun _ ↦ (-1 : ZMod 3))) :=
  ⟨by simpa using transverseShiftSwapProdPaper_necklaceKet_neg 1 0,
   by simpa using transverseShiftSwapProdPaper_necklaceKet_ne (le_refl 1) 0⟩

/-- Operator inequality `transverseShiftSwapProdPaper S i ≠ transverseShiftOp S i` for all
$S \ge 1$. -/
theorem transverseShiftSwapProdPaper_ne_transverseShiftOp {S : ℕ} (hS : 1 ≤ S)
    (i : Fin (2 * S)) : transverseShiftSwapProdPaper S i ≠ transverseShiftOp S i := fun h ↦
  transverseShiftSwapProdPaper_necklaceKet_ne hS i (DFunLike.congr_fun h _)

end Papers.arxiv_2504_06883
