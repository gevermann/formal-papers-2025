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

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import PaperLib.InformationTheory.QuantumEntropy.QuantumChannels
public import TauCeti.LinearAlgebra.Matrix.Pauli

/-!
# Hidden Quantum Markov Framework and AKLT Chain Definitions

Core operator-algebraic definitions for hidden quantum Markov chains (HQMMs), transition
expectations, finite-chain bipartite states, spin-$1/2$ and spin-$1$ operators, Affleck–Kennedy–
Lieb–Tasaki (AKLT) matrix product tensors, the Clebsch–Gordan triplet projection, the AKLT
transfer channel, and the virtual and emission Stinespring isometries.

## Main declarations

* `Papers.arxiv_2512_18642.IsUnitalMap`: identity-preserving linear maps between matrix algebras.
* `Papers.arxiv_2512_18642.IsTransitionExpectation`: completely positive, identity-preserving
  bipartite maps $\mathcal{E} : \mathcal{B}(\mathcal{H} \otimes \mathcal{K}) \to
  \mathcal{B}(\mathcal{H})$.
* `Papers.arxiv_2512_18642.IsQuantumState`: positive, normalized linear functionals on finite
  matrix algebras, with `densityState` constructing trace states from density matrices.
* `Papers.arxiv_2512_18642.HiddenQuantumMarkovChain`: generative triplet
  $\Xi = (\phi_0, \mathcal{E}_H, \mathcal{E}_{O,H})$ together with its forward transition map
  `forwardMap`, $n$-step bipartite operator map `chainMap`, joint state `jointState`, hidden
  marginal `hiddenMarginal`, and observable marginal `observableMarginal`.
* `Papers.arxiv_2512_18642.akltMatrix`, `akltPeriodicVector`, `akltChannel`, `tripletProj`,
  `akltHamiltonian`: AKLT local MPS matrices, periodic state vector, transfer channel,
  Clebsch–Gordan projection, and spin-$1$ chain Hamiltonian.
* `Papers.arxiv_2512_18642.virtualIsometry`, `obsIsometry`, `emissionIsometry`,
  `akltHiddenExpectation`, `akltEncodingChannel`, `akltEmissionExpectation`, `akltEmissionDual`:
  Bell-subspace virtual isometry $V$, observation isometry $W$, adjoint-Kraus emission isometry
  $\widetilde{W}$, and induced transition expectations and dual channels.

## Source correspondence

Formalizes the definitions of Section 2 (Eqs. (1)–(6)) and Section 3 (Eqs. (8)–(15)) of
`arXiv:2512.18642v1` (`HQMM_associated_with_AKLT.tex`).
-/

public section

noncomputable section

namespace Papers.arxiv_2512_18642

open Matrix Complex
open scoped ComplexOrder Kronecker Matrix

/-! ### Section 1: Transition Expectations, Quantum States, and HQMM Dynamics -/

section QuantumMarkovPreliminaries

/-- A linear map between square matrix algebras is *unital* (identity-preserving) if it maps the
identity matrix to the identity matrix. -/
def IsUnitalMap {m n : Type*} [DecidableEq m] [DecidableEq n]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) : Prop :=
  Φ 1 = 1

theorem isUnitalMap_def {m n : Type*} [DecidableEq m] [DecidableEq n]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    IsUnitalMap Φ = (Φ 1 = 1) := by rfl

@[simp, grind =]
theorem isUnitalMap_iff {m n : Type*} [DecidableEq m] [DecidableEq n]
    {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} :
    IsUnitalMap Φ ↔ Φ 1 = 1 := by rfl

/-- A *transition expectation* from $\mathcal{B}(\mathcal{H}) \otimes \mathcal{B}(\mathcal{K})$ to
$\mathcal{B}(\mathcal{H})$ is a completely positive, identity-preserving linear map. -/
def IsTransitionExpectation {H K : Type*} [DecidableEq H] [DecidableEq K]
    (𝓔 : Matrix (H × K) (H × K) ℂ →ₗ[ℂ] Matrix H H ℂ) : Prop :=
  Matrix.IsCompletelyPositiveMap 𝓔 ∧ IsUnitalMap 𝓔

theorem isTransitionExpectation_def {H K : Type*} [DecidableEq H] [DecidableEq K]
    (𝓔 : Matrix (H × K) (H × K) ℂ →ₗ[ℂ] Matrix H H ℂ) :
    IsTransitionExpectation 𝓔 = (Matrix.IsCompletelyPositiveMap 𝓔 ∧ IsUnitalMap 𝓔) := by rfl

@[simp, grind =]
theorem isTransitionExpectation_iff {H K : Type*} [DecidableEq H] [DecidableEq K]
    {𝓔 : Matrix (H × K) (H × K) ℂ →ₗ[ℂ] Matrix H H ℂ} :
    IsTransitionExpectation 𝓔 ↔ Matrix.IsCompletelyPositiveMap 𝓔 ∧ 𝓔 1 = 1 := by rfl

/-- A complex linear functional $\phi : \mathcal{B}(\mathcal{H}) \to \mathbb{C}$ is an algebraic
*quantum state* if it is nonnegative on positive semidefinite matrices and normalized at the
identity. -/
def IsQuantumState {H : Type*} [DecidableEq H] (φ : Matrix H H ℂ →ₗ[ℂ] ℂ) : Prop :=
  (∀ A : Matrix H H ℂ, A.PosSemidef → 0 ≤ φ A) ∧ φ 1 = 1

theorem isQuantumState_def {H : Type*} [DecidableEq H] (φ : Matrix H H ℂ →ₗ[ℂ] ℂ) :
    IsQuantumState φ = ((∀ A : Matrix H H ℂ, A.PosSemidef → 0 ≤ φ A) ∧ φ 1 = 1) := by rfl

@[simp, grind =]
theorem isQuantumState_iff {H : Type*} [DecidableEq H] {φ : Matrix H H ℂ →ₗ[ℂ] ℂ} :
    IsQuantumState φ ↔ (∀ A : Matrix H H ℂ, A.PosSemidef → 0 ≤ φ A) ∧ φ 1 = 1 := by rfl

/-- The linear functional $X \mapsto \mathrm{Tr}(\rho X)$ induced by a matrix $\rho$. -/
def densityFunctional {H : Type*} [Fintype H] (ρ : Matrix H H ℂ) :
    Matrix H H ℂ →ₗ[ℂ] ℂ where
  toFun X := (ρ * X).trace
  map_add' X Y := by simp [Matrix.mul_add]
  map_smul' c X := by simp [Matrix.mul_smul]

theorem densityFunctional_def {H : Type*} [Fintype H] (ρ : Matrix H H ℂ) :
    densityFunctional ρ =
      { toFun := fun X ↦ (ρ * X).trace
        map_add' := fun X Y ↦ by simp [Matrix.mul_add]
        map_smul' := fun c X ↦ by simp [Matrix.mul_smul] } := by rfl

@[simp, grind =]
theorem densityFunctional_apply {H : Type*} [Fintype H] (ρ X : Matrix H H ℂ) :
    densityFunctional ρ X = (ρ * X).trace := by rfl

/-- Tensor amplification $\Phi \otimes \mathrm{id}_K$ acting on the first factor of a bipartite
matrix algebra $\mathcal{B}(\mathcal{H}_1 \otimes \mathcal{K}) \to
\mathcal{B}(\mathcal{H}_2 \otimes \mathcal{K})$. -/
def tensorIdMap {H₁ H₂ : Type*} (K : Type*)
    (Φ : Matrix H₁ H₁ ℂ →ₗ[ℂ] Matrix H₂ H₂ ℂ) :
    Matrix (H₁ × K) (H₁ × K) ℂ →ₗ[ℂ] Matrix (H₂ × K) (H₂ × K) ℂ where
  toFun X := (Matrix.idTensorMap K Φ (X.submatrix (Equiv.prodComm K H₁)
    (Equiv.prodComm K H₁))).submatrix (Equiv.prodComm H₂ K) (Equiv.prodComm H₂ K)
  map_add' X Y := by
    ext p q
    simp [Matrix.submatrix_add]
  map_smul' c X := by
    ext p q
    simp [Matrix.submatrix_smul]

theorem tensorIdMap_def {H₁ H₂ : Type*} (K : Type*)
    (Φ : Matrix H₁ H₁ ℂ →ₗ[ℂ] Matrix H₂ H₂ ℂ) :
    tensorIdMap K Φ =
      { toFun := fun X ↦ (Matrix.idTensorMap K Φ (X.submatrix (Equiv.prodComm K H₁)
          (Equiv.prodComm K H₁))).submatrix (Equiv.prodComm H₂ K) (Equiv.prodComm H₂ K)
        map_add' := fun X Y ↦ by ext p q; simp [Matrix.submatrix_add]
        map_smul' := fun c X ↦ by ext p q; simp [Matrix.submatrix_smul] } := by rfl

@[simp, grind =]
theorem tensorIdMap_apply {H₁ H₂ : Type*} (K : Type*)
    (Φ : Matrix H₁ H₁ ℂ →ₗ[ℂ] Matrix H₂ H₂ ℂ)
    (X : Matrix (H₁ × K) (H₁ × K) ℂ) (p q : H₂ × K) :
    tensorIdMap K Φ X p q = Φ (X.submatrix (·, p.2) (·, q.2)) p.1 q.1 := by
  rfl

/-- Head-tail index splitting equivalence for a $(n + 1)$-step bipartite spin chain, separating
site $0$ from the remaining $n$ sites. -/
def chainConsEquiv (H O : Type*) (n : ℕ) :
    ((H × O) × ((Fin n → H) × (Fin n → O))) ≃
      ((Fin (n + 1) → H) × (Fin (n + 1) → O)) where
  toFun p := (Fin.cons p.1.1 p.2.1, Fin.cons p.1.2 p.2.2)
  invFun q := ((q.1 0, q.2 0), (Fin.tail q.1, Fin.tail q.2))
  left_inv p := by
    rcases p with ⟨⟨h₀, o₀⟩, ⟨hs, os⟩⟩
    simp
  right_inv q := by
    rcases q with ⟨hs, os⟩
    simp

@[simp, grind =]
theorem chainConsEquiv_apply (H O : Type*) (n : ℕ)
    (p : (H × O) × ((Fin n → H) × (Fin n → O))) :
    chainConsEquiv H O n p = (Fin.cons p.1.1 p.2.1, Fin.cons p.1.2 p.2.2) := by rfl

@[simp, grind =]
theorem chainConsEquiv_symm_apply (H O : Type*) (n : ℕ)
    (q : (Fin (n + 1) → H) × (Fin (n + 1) → O)) :
    (chainConsEquiv H O n).symm q = ((q.1 0, q.2 0), (Fin.tail q.1, Fin.tail q.2)) := by rfl

/-- A *Hidden Quantum Markov Chain* (HQMM) generative triplet $\Xi = (\phi_0, \mathcal{E}_H,
\mathcal{E}_{O,H})$ over a finite hidden Hilbert space index `H` and finite observable Hilbert
space index `O`. -/
@[ext]
structure HiddenQuantumMarkovChain (H O : Type*) [DecidableEq H] [DecidableEq O] where
  /-- Initial state $\phi_0 : \mathcal{B}(\mathcal{H}) \to \mathbb{C}$ on the hidden algebra. -/
  init : Matrix H H ℂ →ₗ[ℂ] ℂ
  /-- Hidden transition expectation $\mathcal{E}_H : \mathcal{B}(\mathcal{H} \otimes \mathcal{H})
  \to \mathcal{B}(\mathcal{H})$. -/
  hidden : Matrix (H × H) (H × H) ℂ →ₗ[ℂ] Matrix H H ℂ
  /-- Emission transition expectation $\mathcal{E}_{O,H} :
  \mathcal{B}(\mathcal{H} \otimes \mathcal{O}) \to \mathcal{B}(\mathcal{H})$. -/
  emission : Matrix (H × O) (H × O) ℂ →ₗ[ℂ] Matrix H H ℂ
  /-- Positivity and normalization of the initial state $\phi_0$. -/
  isQuantumState_init : IsQuantumState init
  /-- Complete positivity and unitality of the hidden transition expectation $\mathcal{E}_H$. -/
  isTransitionExpectation_hidden : IsTransitionExpectation hidden
  /-- Complete positivity and unitality of the emission transition expectation
  $\mathcal{E}_{O,H}$. -/
  isTransitionExpectation_emission : IsTransitionExpectation emission

/-- Single-step HQMM forward transition map
$E_{X,Y}(Z) = \mathcal{E}_H(\mathcal{E}_{O,H}(X \otimes Y) \otimes Z)$ on
$\mathcal{B}(\mathcal{H})$. -/
def HiddenQuantumMarkovChain.forwardMap {H O : Type*} [DecidableEq H] [DecidableEq O]
    (Ξ : HiddenQuantumMarkovChain H O) (X : Matrix H H ℂ) (Y : Matrix O O ℂ) :
    Matrix H H ℂ →ₗ[ℂ] Matrix H H ℂ where
  toFun Z := Ξ.hidden (Ξ.emission (X ⊗ₖ Y) ⊗ₖ Z)
  map_add' Z₁ Z₂ := by simp [Matrix.kronecker_add]
  map_smul' c Z := by simp [Matrix.kronecker_smul]

theorem HiddenQuantumMarkovChain.forwardMap_def {H O : Type*} [DecidableEq H] [DecidableEq O]
    (Ξ : HiddenQuantumMarkovChain H O) (X : Matrix H H ℂ) (Y : Matrix O O ℂ) :
    Ξ.forwardMap X Y =
      { toFun := fun Z ↦ Ξ.hidden (Ξ.emission (X ⊗ₖ Y) ⊗ₖ Z)
        map_add' := fun Z₁ Z₂ ↦ by simp [Matrix.kronecker_add]
        map_smul' := fun c Z ↦ by simp [Matrix.kronecker_smul] } := by rfl

@[simp, grind =]
theorem HiddenQuantumMarkovChain.forwardMap_apply {H O : Type*} [DecidableEq H] [DecidableEq O]
    (Ξ : HiddenQuantumMarkovChain H O) (X : Matrix H H ℂ) (Y : Matrix O O ℂ)
    (Z : Matrix H H ℂ) :
    Ξ.forwardMap X Y Z = Ξ.hidden (Ξ.emission (X ⊗ₖ Y) ⊗ₖ Z) := by rfl

/-- Multi-step HQMM operator map $\mathcal{T}_n :
\mathcal{B}(\mathcal{H}^{\otimes n} \otimes \mathcal{O}^{\otimes n}) \to
\mathcal{B}(\mathcal{H})$ defined on the full $n$-site bipartite matrix algebra. -/
def HiddenQuantumMarkovChain.chainMap {H O : Type*} [DecidableEq H] [DecidableEq O]
    (Ξ : HiddenQuantumMarkovChain H O) :
    ∀ n : ℕ, Matrix ((Fin n → H) × (Fin n → O)) ((Fin n → H) × (Fin n → O)) ℂ →ₗ[ℂ]
      Matrix H H ℂ
  | 0 =>
    { toFun := fun M ↦ M (Fin.elim0, Fin.elim0) (Fin.elim0, Fin.elim0) • (1 : Matrix H H ℂ)
      map_add' := fun M₁ M₂ ↦ by simp [add_smul]
      map_smul' := fun c M ↦ by simp [mul_smul] }
  | n + 1 =>
    { toFun := fun M ↦
        Ξ.hidden (tensorIdMap H Ξ.emission
          (Matrix.idTensorMap (H × O) (Ξ.chainMap n)
            (M.submatrix (chainConsEquiv H O n) (chainConsEquiv H O n))))
      map_add' := fun M₁ M₂ ↦ by
        simp [Matrix.submatrix_add]
      map_smul' := fun c M ↦ by
        simp [Matrix.submatrix_smul] }

@[simp, grind =]
theorem HiddenQuantumMarkovChain.chainMap_zero_apply {H O : Type*} [DecidableEq H] [DecidableEq O]
    (Ξ : HiddenQuantumMarkovChain H O)
    (M : Matrix ((Fin 0 → H) × (Fin 0 → O)) ((Fin 0 → H) × (Fin 0 → O)) ℂ) :
    Ξ.chainMap 0 M = M (Fin.elim0, Fin.elim0) (Fin.elim0, Fin.elim0) • (1 : Matrix H H ℂ) := by rfl

theorem HiddenQuantumMarkovChain.chainMap_succ_apply {H O : Type*} [DecidableEq H] [DecidableEq O]
    (Ξ : HiddenQuantumMarkovChain H O) (n : ℕ)
    (M : Matrix ((Fin (n + 1) → H) × (Fin (n + 1) → O))
      ((Fin (n + 1) → H) × (Fin (n + 1) → O)) ℂ) :
    Ξ.chainMap (n + 1) M =
      Ξ.hidden (tensorIdMap H Ξ.emission
        (Matrix.idTensorMap (H × O) (Ξ.chainMap n)
          (M.submatrix (chainConsEquiv H O n) (chainConsEquiv H O n)))) := by rfl

/-- The $n$-site bipartite HQMM quantum state $\varphi_{O,H}^{(n)} = \phi_0 \circ \mathcal{T}_n$
on $\mathcal{B}(\mathcal{H}^{\otimes n} \otimes \mathcal{O}^{\otimes n})$. -/
def HiddenQuantumMarkovChain.jointState {H O : Type*} [DecidableEq H] [DecidableEq O]
    (Ξ : HiddenQuantumMarkovChain H O) (n : ℕ) :
    Matrix ((Fin n → H) × (Fin n → O)) ((Fin n → H) × (Fin n → O)) ℂ →ₗ[ℂ] ℂ :=
  Ξ.init.comp (Ξ.chainMap n)

theorem HiddenQuantumMarkovChain.jointState_def {H O : Type*} [DecidableEq H] [DecidableEq O]
    (Ξ : HiddenQuantumMarkovChain H O) (n : ℕ) :
    Ξ.jointState n = Ξ.init.comp (Ξ.chainMap n) := by rfl

@[simp, grind =]
theorem HiddenQuantumMarkovChain.jointState_apply {H O : Type*} [DecidableEq H] [DecidableEq O]
    (Ξ : HiddenQuantumMarkovChain H O) (n : ℕ)
    (M : Matrix ((Fin n → H) × (Fin n → O)) ((Fin n → H) × (Fin n → O)) ℂ) :
    Ξ.jointState n M = Ξ.init (Ξ.chainMap n M) := by rfl

/-- The $n$-site hidden marginal state $\varphi_H^{(n)}(A) =
\varphi_{O,H}^{(n)}(A \otimes \mathbf{1}_{\mathcal{O}}^{\otimes n})$ on
$\mathcal{B}(\mathcal{H}^{\otimes n})$. -/
def HiddenQuantumMarkovChain.hiddenMarginal {H O : Type*} [DecidableEq H] [DecidableEq O]
    (Ξ : HiddenQuantumMarkovChain H O) (n : ℕ) :
    Matrix (Fin n → H) (Fin n → H) ℂ →ₗ[ℂ] ℂ where
  toFun A := Ξ.jointState n (A ⊗ₖ (1 : Matrix (Fin n → O) (Fin n → O) ℂ))
  map_add' A₁ A₂ := by simp [Matrix.add_kronecker]
  map_smul' c A := by simp [Matrix.smul_kronecker]

@[simp, grind =]
theorem HiddenQuantumMarkovChain.hiddenMarginal_apply {H O : Type*}
    [DecidableEq H] [DecidableEq O]
    (Ξ : HiddenQuantumMarkovChain H O) (n : ℕ) (A : Matrix (Fin n → H) (Fin n → H) ℂ) :
    Ξ.hiddenMarginal n A =
      Ξ.jointState n (A ⊗ₖ (1 : Matrix (Fin n → O) (Fin n → O) ℂ)) := by rfl

/-- The $n$-site observable marginal state $\varphi_O^{(n)}(B) =
\varphi_{O,H}^{(n)}(\mathbf{1}_{\mathcal{H}}^{\otimes n} \otimes B)$ on
$\mathcal{B}(\mathcal{O}^{\otimes n})$. -/
def HiddenQuantumMarkovChain.observableMarginal {H O : Type*} [DecidableEq H] [DecidableEq O]
    (Ξ : HiddenQuantumMarkovChain H O) (n : ℕ) :
    Matrix (Fin n → O) (Fin n → O) ℂ →ₗ[ℂ] ℂ where
  toFun B := Ξ.jointState n ((1 : Matrix (Fin n → H) (Fin n → H) ℂ) ⊗ₖ B)
  map_add' B₁ B₂ := by simp [Matrix.kronecker_add]
  map_smul' c B := by simp [Matrix.kronecker_smul]

@[simp, grind =]
theorem HiddenQuantumMarkovChain.observableMarginal_apply {H O : Type*}
    [DecidableEq H] [DecidableEq O]
    (Ξ : HiddenQuantumMarkovChain H O) (n : ℕ) (B : Matrix (Fin n → O) (Fin n → O) ℂ) :
    Ξ.observableMarginal n B =
      Ξ.jointState n ((1 : Matrix (Fin n → H) (Fin n → H) ℂ) ⊗ₖ B) := by rfl

end QuantumMarkovPreliminaries

/-! ### Section 2: Spin-1/2 and Spin-1 Operators, AKLT MPS Tensors, and Channels -/

section AKLTDefinitions

/-- Tensor product vector $\lvert u \rangle \otimes \lvert v \rangle$ in `(m × n) → ℂ`. -/
def tensorKet {m n : Type*} (u : m → ℂ) (v : n → ℂ) : m × n → ℂ :=
  fun p ↦ u p.1 * v p.2

theorem tensorKet_def {m n : Type*} (u : m → ℂ) (v : n → ℂ) :
    tensorKet u v = fun p ↦ u p.1 * v p.2 := by rfl

@[simp, grind =]
theorem tensorKet_apply {m n : Type*} (u : m → ℂ) (v : n → ℂ) (i : m) (j : n) :
    tensorKet u v (i, j) = u i * v j := by rfl

/-- Outer-product operator $\lvert u \rangle\langle v \rvert : \mathbb{C}^n \to \mathbb{C}^m$ with
$(i, j)$-entry $u_i \overline{v_j}$. -/
def ketBra {m n : Type*} (u : m → ℂ) (v : n → ℂ) : Matrix m n ℂ :=
  Matrix.vecMulVec u (star v)

theorem ketBra_def {m n : Type*} (u : m → ℂ) (v : n → ℂ) :
    ketBra u v = Matrix.vecMulVec u (star v) := by rfl

@[simp, grind =]
theorem ketBra_apply {m n : Type*} (u : m → ℂ) (v : n → ℂ) (i : m) (j : n) :
    ketBra u v i j = u i * star (v j) := by rfl

/-- Spin-up basis state $\lvert \uparrow \rangle = (1, 0)^T$ of the virtual qubit space
$\mathcal{H}_{1/2} = \mathbb{C}^2$. -/
def ketUp : Fin 2 → ℂ := Pi.single 0 1

/-- Spin-down basis state $\lvert \downarrow \rangle = (0, 1)^T$ of the virtual qubit space
$\mathcal{H}_{1/2} = \mathbb{C}^2$. -/
def ketDown : Fin 2 → ℂ := Pi.single 1 1

@[simp, grind =]
theorem ketUp_apply (i : Fin 2) : ketUp i = if i = 0 then 1 else 0 := by
  simp [ketUp, Pi.single_apply]

@[simp, grind =]
theorem ketDown_apply (i : Fin 2) : ketDown i = if i = 1 then 1 else 0 := by
  simp [ketDown, Pi.single_apply]

/-- Spin-$1$ basis index $+ \leftrightarrow 0 \in \mathrm{Fin}\,3$. -/
def spin1Plus : Fin 3 := 0

/-- Spin-$1$ basis index $0 \leftrightarrow 1 \in \mathrm{Fin}\,3$. -/
def spin1Zero : Fin 3 := 1

/-- Spin-$1$ basis index $- \leftrightarrow 2 \in \mathrm{Fin}\,3$. -/
def spin1Minus : Fin 3 := 2

@[simp, grind =] theorem spin1Plus_val : spin1Plus = (0 : Fin 3) := by rfl
@[simp, grind =] theorem spin1Zero_val : spin1Zero = (1 : Fin 3) := by rfl
@[simp, grind =] theorem spin1Minus_val : spin1Minus = (2 : Fin 3) := by rfl

/-- Orthonormal $S^z$-eigenbasis vector $\lvert + \rangle$ of $\mathcal{H}_1 = \mathbb{C}^3$. -/
def ketPlus : Fin 3 → ℂ := Pi.single 0 1

/-- Orthonormal $S^z$-eigenbasis vector $\lvert 0 \rangle$ of $\mathcal{H}_1 = \mathbb{C}^3$. -/
def ketZero : Fin 3 → ℂ := Pi.single 1 1

/-- Orthonormal $S^z$-eigenbasis vector $\lvert - \rangle$ of $\mathcal{H}_1 = \mathbb{C}^3$. -/
def ketMinus : Fin 3 → ℂ := Pi.single 2 1

@[simp, grind =]
theorem ketPlus_apply (k : Fin 3) : ketPlus k = if k = 0 then 1 else 0 := by
  simp [ketPlus, Pi.single_apply]

@[simp, grind =]
theorem ketZero_apply (k : Fin 3) : ketZero k = if k = 1 then 1 else 0 := by
  simp [ketZero, Pi.single_apply]

@[simp, grind =]
theorem ketMinus_apply (k : Fin 3) : ketMinus k = if k = 2 then 1 else 0 := by
  simp [ketMinus, Pi.single_apply]

/-- Raising operator $\sigma^+ = \lvert \uparrow \rangle\langle \downarrow \rvert$ on
$\mathcal{H}_{1/2}$. -/
def sigmaPlus : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1

/-- Lowering operator $\sigma^- = \lvert \downarrow \rangle\langle \uparrow \rvert$ on
$\mathcal{H}_{1/2}$. -/
def sigmaMinus : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 1 0 1

/-- Pauli matrix $\sigma^x = \mathrm{pauli}\,(1, 0, 0)$ on $\mathcal{H}_{1/2}$. -/
def sigmaX : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![1, 0, 0]

/-- Pauli matrix $\sigma^y = \mathrm{pauli}\,(0, 1, 0)$ on $\mathcal{H}_{1/2}$. -/
def sigmaY : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![0, 1, 0]

/-- Pauli matrix $\sigma^z = \mathrm{pauli}\,(0, 0, 1)$ on $\mathcal{H}_{1/2}$. -/
def sigmaZ : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![0, 0, 1]

theorem sigmaPlus_def : sigmaPlus = Matrix.single 0 1 1 := by rfl
theorem sigmaMinus_def : sigmaMinus = Matrix.single 1 0 1 := by rfl
theorem sigmaX_def : sigmaX = TauCeti.pauli ![1, 0, 0] := by rfl
theorem sigmaY_def : sigmaY = TauCeti.pauli ![0, 1, 0] := by rfl
theorem sigmaZ_def : sigmaZ = TauCeti.pauli ![0, 0, 1] := by rfl

@[simp, grind =]
theorem sigmaPlus_apply (i j : Fin 2) :
    sigmaPlus i j = if i = 0 ∧ j = 1 then 1 else 0 := by
  simp [sigmaPlus, Matrix.single, eq_comm]

@[simp, grind =]
theorem sigmaMinus_apply (i j : Fin 2) :
    sigmaMinus i j = if i = 1 ∧ j = 0 then 1 else 0 := by
  simp [sigmaMinus, Matrix.single, eq_comm]

@[simp, grind =]
theorem sigmaX_apply (i j : Fin 2) :
    sigmaX i j = if i = j then 0 else 1 := by
  fin_cases i <;> fin_cases j <;> simp [sigmaX, TauCeti.pauli_apply]

@[simp, grind =]
theorem sigmaY_apply (i j : Fin 2) :
    sigmaY i j = if i = 0 ∧ j = 1 then -I else if i = 1 ∧ j = 0 then I else 0 := by
  fin_cases i <;> fin_cases j <;> simp [sigmaY, TauCeti.pauli_apply]

@[simp, grind =]
theorem sigmaZ_apply (i j : Fin 2) :
    sigmaZ i j = if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [sigmaZ, TauCeti.pauli_apply]

/-- Physical spin-$1$ operator $S^x$ in the $\{+, 0, -\}$ eigenbasis of $S^z$. -/
def spin1X : Matrix (Fin 3) (Fin 3) ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) •
    (Matrix.single 0 1 1 + Matrix.single 1 0 1 + Matrix.single 1 2 1 + Matrix.single 2 1 1)

/-- Physical spin-$1$ operator $S^y$ in the $\{+, 0, -\}$ eigenbasis of $S^z$. -/
def spin1Y : Matrix (Fin 3) (Fin 3) ℂ :=
  (((Real.sqrt 2 : ℂ) * I)⁻¹) •
    (Matrix.single 0 1 1 - Matrix.single 1 0 1 + Matrix.single 1 2 1 - Matrix.single 2 1 1)

/-- Physical spin-$1$ operator $S^z = \mathrm{diag}(1, 0, -1)$ in the $\{+, 0, -\}$ basis. -/
def spin1Z : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![1, 0, -1]

theorem spin1X_def :
    spin1X = ((Real.sqrt 2 : ℂ)⁻¹) •
      (Matrix.single 0 1 1 + Matrix.single 1 0 1 + Matrix.single 1 2 1 + Matrix.single 2 1 1) := by
  rfl

theorem spin1Y_def :
    spin1Y = (((Real.sqrt 2 : ℂ) * I)⁻¹) •
      (Matrix.single 0 1 1 - Matrix.single 1 0 1 + Matrix.single 1 2 1 - Matrix.single 2 1 1) := by
  rfl

theorem spin1Z_def : spin1Z = Matrix.diagonal ![1, 0, -1] := by rfl

/-- Two-site spin-$1$ Heisenberg dot product $\vec{S}_1 \cdot \vec{S}_2$ on
$\mathcal{H}_1 \otimes \mathcal{H}_1$. -/
def spin1BondDot : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  spin1X ⊗ₖ spin1X + spin1Y ⊗ₖ spin1Y + spin1Z ⊗ₖ spin1Z

/-- Two-site AKLT interaction $\vec{S}_1 \cdot \vec{S}_2 + \frac{1}{3}(\vec{S}_1 \cdot \vec{S}_2)^2$
on $\mathcal{H}_1 \otimes \mathcal{H}_1$. -/
def akltBondInteraction : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  spin1BondDot + (3⁻¹ : ℂ) • (spin1BondDot * spin1BondDot)

theorem spin1BondDot_def :
    spin1BondDot = spin1X ⊗ₖ spin1X + spin1Y ⊗ₖ spin1Y + spin1Z ⊗ₖ spin1Z := by rfl

theorem akltBondInteraction_def :
    akltBondInteraction = spin1BondDot + (3⁻¹ : ℂ) • (spin1BondDot * spin1BondDot) := by rfl

/-- Periodic $n$-site AKLT Hamiltonian
$\hat{H}_{\mathrm{AKLT}}^{(n)} = \sum_{i \in \mathrm{Fin}\,n}
(\vec{S}_i \cdot \vec{S}_{i+1} + \frac{1}{3}(\vec{S}_i \cdot \vec{S}_{i+1})^2)$ on
$(\mathcal{H}_1)^{\otimes n}$. -/
def akltHamiltonian (n : ℕ) [NeZero n] : Matrix (Fin n → Fin 3) (Fin n → Fin 3) ℂ :=
  ∑ i : Fin n,
    let j : Fin n := ⟨(i.1 + 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩
    let sDot :=
      Matrix.subsystemLift (α := fun _ : Fin n ↦ Fin 3) i spin1X *
        Matrix.subsystemLift (α := fun _ : Fin n ↦ Fin 3) j spin1X +
      Matrix.subsystemLift (α := fun _ : Fin n ↦ Fin 3) i spin1Y *
        Matrix.subsystemLift (α := fun _ : Fin n ↦ Fin 3) j spin1Y +
      Matrix.subsystemLift (α := fun _ : Fin n ↦ Fin 3) i spin1Z *
        Matrix.subsystemLift (α := fun _ : Fin n ↦ Fin 3) j spin1Z
    sDot + (3⁻¹ : ℂ) • (sDot * sDot)

theorem akltHamiltonian_def (n : ℕ) [NeZero n] :
    akltHamiltonian n =
      ∑ i : Fin n,
        let j : Fin n := ⟨(i.1 + 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩
        let sDot :=
          Matrix.subsystemLift (α := fun _ : Fin n ↦ Fin 3) i spin1X *
            Matrix.subsystemLift (α := fun _ : Fin n ↦ Fin 3) j spin1X +
          Matrix.subsystemLift (α := fun _ : Fin n ↦ Fin 3) i spin1Y *
            Matrix.subsystemLift (α := fun _ : Fin n ↦ Fin 3) j spin1Y +
          Matrix.subsystemLift (α := fun _ : Fin n ↦ Fin 3) i spin1Z *
            Matrix.subsystemLift (α := fun _ : Fin n ↦ Fin 3) j spin1Z
        sDot + (3⁻¹ : ℂ) • (sDot * sDot) := by rfl

/-- Canonical AKLT MPS matrices $\{A_+, A_0, A_-\} \subset M_2(\mathbb{C})$ indexed by
`Fin 3`: $A_+ = \sqrt{2/3}\,\sigma^+$, $A_0 = \sqrt{1/3}\,\sigma^z$, and
$A_- = -\sqrt{2/3}\,\sigma^-$. -/
def akltMatrix : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => (Real.sqrt (2 / 3) : ℂ) • sigmaPlus
  | 1 => (Real.sqrt (1 / 3) : ℂ) • sigmaZ
  | 2 => -(Real.sqrt (2 / 3) : ℂ) • sigmaMinus

@[simp, grind =]
theorem akltMatrix_zero :
    akltMatrix 0 = (Real.sqrt (2 / 3) : ℂ) • sigmaPlus := by rfl

@[simp, grind =]
theorem akltMatrix_one :
    akltMatrix 1 = (Real.sqrt (1 / 3) : ℂ) • sigmaZ := by rfl

@[simp, grind =]
theorem akltMatrix_two :
    akltMatrix 2 = -(Real.sqrt (2 / 3) : ℂ) • sigmaMinus := by rfl

/-- Uniform $n$-site periodic AKLT matrix product state vector
$\lvert \psi_{\mathrm{AKLT}}^{(n)} \rangle =
\sum_{k_1,\dots,k_n} \mathrm{Tr}(A_{k_1}\cdots A_{k_n}) \lvert k_1\cdots k_n \rangle$. -/
def akltPeriodicVector (n : ℕ) : (Fin n → Fin 3) → ℂ :=
  fun k ↦ ((List.ofFn fun i : Fin n ↦ akltMatrix (k i)).prod).trace

theorem akltPeriodicVector_def (n : ℕ) :
    akltPeriodicVector n =
      fun k ↦ ((List.ofFn fun i : Fin n ↦ akltMatrix (k i)).prod).trace := by rfl

@[simp, grind =]
theorem akltPeriodicVector_apply (n : ℕ) (k : Fin n → Fin 3) :
    akltPeriodicVector n k = ((List.ofFn fun i : Fin n ↦ akltMatrix (k i)).prod).trace := by rfl

/-- Two-qubit singlet state $\lvert \Psi^- \rangle = \frac{1}{\sqrt{2}}(\lvert \uparrow\downarrow
\rangle - \lvert \downarrow\uparrow \rangle)$ in $\mathcal{H}_{1/2} \otimes \mathcal{H}_{1/2}$. -/
def bellSinglet : Fin 2 × Fin 2 → ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) • (tensorKet ketUp ketDown - tensorKet ketDown ketUp)

/-- Two-qubit symmetric $m = 0$ Bell triplet state
$\lvert \Psi^+ \rangle = \frac{1}{\sqrt{2}}(\lvert \uparrow\downarrow \rangle +
\lvert \downarrow\uparrow \rangle)$ in $\mathcal{H}_{1/2} \otimes \mathcal{H}_{1/2}$. -/
def bellTripletZero : Fin 2 × Fin 2 → ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) • (tensorKet ketUp ketDown + tensorKet ketDown ketUp)

theorem bellSinglet_def :
    bellSinglet = ((Real.sqrt 2 : ℂ)⁻¹) • (tensorKet ketUp ketDown - tensorKet ketDown ketUp) := by
  rfl

theorem bellTripletZero_def :
    bellTripletZero =
      ((Real.sqrt 2 : ℂ)⁻¹) • (tensorKet ketUp ketDown + tensorKet ketDown ketUp) := by
  rfl

@[simp, grind =]
theorem bellSinglet_apply (p : Fin 2 × Fin 2) :
    bellSinglet p =
      if p = (0, 1) then (Real.sqrt 2 : ℂ)⁻¹
      else if p = (1, 0) then -(Real.sqrt 2 : ℂ)⁻¹
      else 0 := by
  rcases p with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp [bellSinglet]

@[simp, grind =]
theorem bellTripletZero_apply (p : Fin 2 × Fin 2) :
    bellTripletZero p =
      if p = (0, 1) then (Real.sqrt 2 : ℂ)⁻¹
      else if p = (1, 0) then (Real.sqrt 2 : ℂ)⁻¹
      else 0 := by
  rcases p with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp [bellTripletZero]

/-- Clebsch–Gordan isometric projection
$P : \mathcal{H}_{1/2} \otimes \mathcal{H}_{1/2} \to \mathcal{H}_1$ onto the spin-$1$ triplet
space: $P = \lvert + \rangle\langle \uparrow\uparrow \rvert +
\lvert - \rangle\langle \downarrow\downarrow \rvert +
\lvert 0 \rangle \frac{1}{\sqrt{2}}(\langle \uparrow\downarrow \rvert +
\langle \downarrow\uparrow \rvert)$. -/
def tripletProj : Matrix (Fin 3) (Fin 2 × Fin 2) ℂ :=
  ketBra ketPlus (tensorKet ketUp ketUp) +
    ketBra ketMinus (tensorKet ketDown ketDown) +
    ketBra ketZero bellTripletZero

theorem tripletProj_def :
    tripletProj =
      ketBra ketPlus (tensorKet ketUp ketUp) +
        ketBra ketMinus (tensorKet ketDown ketDown) +
        ketBra ketZero bellTripletZero := by rfl

/-- Orthogonal projector $\Pi_{\mathrm{sym}} = I_4 - \lvert \Psi^- \rangle\langle \Psi^- \rvert$
onto the three-dimensional symmetric triplet subspace of
$\mathcal{H}_{1/2} \otimes \mathcal{H}_{1/2}$. -/
def symmetricProjector : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  1 - ketBra bellSinglet bellSinglet

theorem symmetricProjector_def :
    symmetricProjector = 1 - ketBra bellSinglet bellSinglet := by rfl

/-- The AKLT quantum channel $\Phi_{\mathrm{AKLT}}(Z) = \sum_{k \in \{+,0,-\}} A_k Z A_k^\dagger$
on $\mathcal{B}(\mathcal{H}_{1/2})$. -/
def akltChannel : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.krausChannel akltMatrix

theorem akltChannel_def : akltChannel = Matrix.krausChannel akltMatrix := by rfl

@[simp, grind =]
theorem akltChannel_apply (Z : Matrix (Fin 2) (Fin 2) ℂ) :
    akltChannel Z = ∑ k : Fin 3, akltMatrix k * Z * (akltMatrix k)ᴴ := by rfl

/-- Virtual bond Stinespring isometry
$V = \lvert \Psi^- \rangle\langle \uparrow \rvert + \lvert \Psi^+ \rangle\langle \downarrow \rvert
: \mathcal{H}_{1/2} \to \mathcal{H}_{1/2} \otimes \mathcal{H}_{1/2}$. -/
def virtualIsometry : Matrix (Fin 2 × Fin 2) (Fin 2) ℂ :=
  ketBra bellSinglet ketUp + ketBra bellTripletZero ketDown

theorem virtualIsometry_def :
    virtualIsometry = ketBra bellSinglet ketUp + ketBra bellTripletZero ketDown := by rfl

/-- Observation isometry $W : \mathcal{H}_{1/2} \to \mathcal{H}_{1/2} \otimes \mathcal{H}_1$ acting
as $W\xi = \sum_{k \in \{+,0,-\}} A_k\xi \otimes \lvert k \rangle$. -/
def obsIsometry : Matrix (Fin 2 × Fin 3) (Fin 2) ℂ :=
  Matrix.of fun sk j ↦ akltMatrix sk.2 sk.1 j

theorem obsIsometry_def :
    obsIsometry = Matrix.of fun sk j ↦ akltMatrix sk.2 sk.1 j := by rfl

@[simp, grind =]
theorem obsIsometry_apply (s : Fin 2) (k : Fin 3) (j : Fin 2) :
    obsIsometry (s, k) j = akltMatrix k s j := by rfl

/-- Adjoint-Kraus emission isometry $\widetilde{W} : \mathcal{H}_{1/2} \to
\mathcal{H}_{1/2} \otimes \mathcal{H}_1$ acting as $\widetilde{W}\xi =
\sum_{k \in \{+,0,-\}} A_k^\dagger \xi \otimes \lvert k \rangle$. -/
def emissionIsometry : Matrix (Fin 2 × Fin 3) (Fin 2) ℂ :=
  Matrix.of fun sk j ↦ (akltMatrix sk.2)ᴴ sk.1 j

theorem emissionIsometry_def :
    emissionIsometry = Matrix.of fun sk j ↦ (akltMatrix sk.2)ᴴ sk.1 j := by rfl

@[simp, grind =]
theorem emissionIsometry_apply (s : Fin 2) (k : Fin 3) (j : Fin 2) :
    emissionIsometry (s, k) j = (akltMatrix k)ᴴ s j := by rfl

/-- Stinespring compression map $M \mapsto L^\dagger M L$ induced by an operator
$L : \mathbb{C}^m \to \mathbb{C}^n$. -/
def stinespringMap {n m : Type*} [Fintype n] (L : Matrix n m ℂ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ where
  toFun M := Lᴴ * M * L
  map_add' M₁ M₂ := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c M := by simp [Matrix.mul_smul, Matrix.smul_mul]

theorem stinespringMap_def {n m : Type*} [Fintype n] (L : Matrix n m ℂ) :
    stinespringMap L =
      { toFun := fun M ↦ Lᴴ * M * L
        map_add' := fun M₁ M₂ ↦ by simp [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c M ↦ by simp [Matrix.mul_smul, Matrix.smul_mul] } := by rfl

@[simp, grind =]
theorem stinespringMap_apply {n m : Type*} [Fintype n] (L : Matrix n m ℂ) (M : Matrix n n ℂ) :
    stinespringMap L M = Lᴴ * M * L := by rfl

/-- Hidden transition expectation $\mathcal{E}_H :
\mathcal{B}(\mathcal{H}_{1/2} \otimes \mathcal{H}_{1/2}) \to \mathcal{B}(\mathcal{H}_{1/2})$
given by $\mathcal{E}_H(M) = V^\dagger M V$. -/
def akltHiddenExpectation :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  stinespringMap virtualIsometry

theorem akltHiddenExpectation_def :
    akltHiddenExpectation = stinespringMap virtualIsometry := by rfl

@[simp, grind =]
theorem akltHiddenExpectation_apply (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    akltHiddenExpectation M = virtualIsometryᴴ * M * virtualIsometry := by rfl

/-- Hidden encoding quantum channel $\mathcal{E}_H^* : \mathcal{B}(\mathcal{H}_{1/2}) \to
\mathcal{B}(\mathcal{H}_{1/2} \otimes \mathcal{H}_{1/2})$ given by $\mathcal{E}_H^*(\rho) =
V \rho V^\dagger$. -/
def akltEncodingChannel :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.unitaryChannel virtualIsometry

theorem akltEncodingChannel_def :
    akltEncodingChannel = Matrix.unitaryChannel virtualIsometry := by rfl

@[simp, grind =]
theorem akltEncodingChannel_apply (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    akltEncodingChannel ρ = virtualIsometry * ρ * virtualIsometryᴴ := by rfl

/-- AKLT emission transition expectation $\mathcal{E}_{O,H} :
\mathcal{B}(\mathcal{H}_{1/2} \otimes \mathcal{H}_1) \to \mathcal{B}(\mathcal{H}_{1/2})$
defined by the Stinespring dilation $\mathcal{E}_{O,H}(M) = \widetilde{W}^\dagger M \widetilde{W}$
so that $\mathcal{E}_{O,H}(X \otimes Y) =
\sum_{k,k'} \langle k \rvert Y \lvert k' \rangle A_k X A_{k'}^\dagger$. -/
def akltEmissionExpectation :
    Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  stinespringMap emissionIsometry

theorem akltEmissionExpectation_def :
    akltEmissionExpectation = stinespringMap emissionIsometry := by rfl

@[simp, grind =]
theorem akltEmissionExpectation_apply (M : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ) :
    akltEmissionExpectation M = emissionIsometryᴴ * M * emissionIsometry := by rfl

/-- Dual emission quantum channel $\mathcal{E}_{O,H}^* : \mathcal{B}(\mathcal{H}_{1/2}) \to
\mathcal{B}(\mathcal{H}_{1/2} \otimes \mathcal{H}_1)$ acting as
$\mathcal{E}_{O,H}^*(Z) = \widetilde{W} Z \widetilde{W}^\dagger =
\sum_{k,k'} A_k^\dagger Z A_{k'} \otimes \lvert k \rangle\langle k' \rvert$. -/
def akltEmissionDual :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ :=
  Matrix.unitaryChannel emissionIsometry

theorem akltEmissionDual_def :
    akltEmissionDual = Matrix.unitaryChannel emissionIsometry := by rfl

@[simp, grind =]
theorem akltEmissionDual_apply (Z : Matrix (Fin 2) (Fin 2) ℂ) :
    akltEmissionDual Z = emissionIsometry * Z * emissionIsometryᴴ := by rfl

end AKLTDefinitions

end Papers.arxiv_2512_18642
