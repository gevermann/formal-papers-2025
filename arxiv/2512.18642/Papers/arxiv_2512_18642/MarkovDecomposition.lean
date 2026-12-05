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

public import Papers.arxiv_2512_18642.TransitionChannels

/-!
# HQMM Markov Decomposition, Theorem 3.4, Corollary 3.5, and Memory Witnesses

Establishes general finite-chain properties of Hidden Quantum Markov Chains (HQMMs), proves the
operator-valued and scalar-valued Markov decomposition of the AKLT HQMM state (Theorem 3.4),
derives the hidden quantum Markov chain representation and non-Markovian observable marginal
representation (Corollary 3.5), and exhibits explicit non-factorizing two-site and three-site
hidden-memory witnesses, all under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2512_18642.isTransitionExpectation_chainMap`,
  `Papers.arxiv_2512_18642.isQuantumState_jointState`,
  `Papers.arxiv_2512_18642.isQuantumState_hiddenMarginal`,
  `Papers.arxiv_2512_18642.isQuantumState_observableMarginal`,
  `Papers.arxiv_2512_18642.chainMap_piKronecker`,
  `Papers.arxiv_2512_18642.jointState_piKronecker`: general HQMM chain positivity, unitality,
  and product-observable recursion.
* `Papers.arxiv_2512_18642.akltCoeffMatrix`,
  `Papers.arxiv_2512_18642.akltCoeffFunctional`,
  `Papers.arxiv_2512_18642.akltHQMM_chainMap_piKronecker`,
  `Papers.arxiv_2512_18642.akltHQMM_jointState_piKronecker`: Theorem 3.4 nested AKLT
  coefficient functionals and bipartite decomposition.
* `Papers.arxiv_2512_18642.akltHiddenForward`,
  `Papers.arxiv_2512_18642.akltHQMM_hiddenMarginal_piKronecker_eq_sum`,
  `Papers.arxiv_2512_18642.akltHQMM_hiddenMarginal_piKronecker_eq_markov`,
  `Papers.arxiv_2512_18642.akltHQMM_observableMarginal_piKronecker`: Corollary 3.5 hidden
  quantum Markov chain and observable marginal formulas.
* `Papers.arxiv_2512_18642.exists_nonfactorizing_observableMarginal`,
  `Papers.arxiv_2512_18642.observableMarginal_three_site_memory`: explicit non-Markovian
  and hidden-memory witnesses on two-site and three-site spin-1 observables.

## Source correspondence

Formalizes Section 2.1,
Section 3, Theorem 3.4, and Corollary 3.5 of
`arXiv:2512.18642v1` (`HQMM_associated_with_AKLT.tex`).

## Formalization Notes

* In `\label{eq:phiH}` (line 591 of `HQMM_associated_with_AKLT.tex`), the formula for the hidden
  marginal $\varphi_H(X)$ prints a stray prime on the adjoint Kraus factor $A_{k'_\ell}^\dagger$
  inside the single sum $\sum_{k_1,\dots,k_n}$, whereas lines 618–625 of the proof of
  `\label{cor:extended_hidden_markov}` evaluate the diagonal functional $k'_\ell = k_\ell$,
  yielding $\sum_k A_{k_\ell} X_\ell A_{k_\ell}^\dagger = \Phi_{\mathrm{AKLT}}(X_\ell)$.
* Following `TransitionChannels.lean`, `akltHQMM` uses the adjoint-Kraus emission isometry
  `emissionIsometry` ($\widetilde{W}$) matching `\label{eq:EOH_dual}` and the corrected
  `\label{eq:EOH}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_18642

open Matrix Complex
open scoped ComplexOrder Kronecker Matrix

/-! ### Section 1: General HQMM Chain Properties (§2.1) -/

section GeneralHQMM

private lemma idTensorMap_kronecker {K m n : Type*}
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (A : Matrix K K ℂ) (B : Matrix m m ℂ) :
    Matrix.idTensorMap K Φ (A ⊗ₖ B) = A ⊗ₖ Φ B := by
  ext ⟨a, i⟩ ⟨b, j⟩
  have hsub : (A ⊗ₖ B).submatrix (a, ·) (b, ·) = A a b • B := by
    ext x y
    simp
  rw [Matrix.idTensorMap_apply, hsub, map_smul, Matrix.smul_apply, smul_eq_mul,
    Matrix.kronecker_apply]

private lemma tensorIdMap_kronecker {H₁ H₂ K : Type*}
    (Ψ : Matrix H₁ H₁ ℂ →ₗ[ℂ] Matrix H₂ H₂ ℂ) (A : Matrix H₁ H₁ ℂ) (C : Matrix K K ℂ) :
    tensorIdMap K Ψ (A ⊗ₖ C) = Ψ A ⊗ₖ C := by
  ext ⟨i, c⟩ ⟨j, d⟩
  have hsub : (A ⊗ₖ C).submatrix (·, c) (·, d) = C c d • A := by
    ext x y
    simp [mul_comm]
  rw [tensorIdMap_apply, hsub, map_smul, Matrix.smul_apply, smul_eq_mul,
    Matrix.kronecker_apply, mul_comm]

private lemma submatrix_chainConsEquiv_piKronecker {H O : Type*} (n : ℕ)
    (X : Fin (n + 1) → Matrix H H ℂ) (Y : Fin (n + 1) → Matrix O O ℂ) :
    (Matrix.piKronecker X ⊗ₖ Matrix.piKronecker Y).submatrix
        (chainConsEquiv H O n) (chainConsEquiv H O n) =
      (X 0 ⊗ₖ Y 0) ⊗ₖ
        (Matrix.piKronecker (Fin.tail X) ⊗ₖ Matrix.piKronecker (Fin.tail Y)) := by
  ext ⟨⟨h₀, o₀⟩, ⟨hs, os⟩⟩ ⟨⟨h₀', o₀'⟩, ⟨hs', os'⟩⟩
  simp only [Matrix.submatrix_apply, chainConsEquiv_apply, Matrix.kronecker_apply,
    Matrix.piKronecker_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.tail_def]
  ring

private def chainSubmatrixMap (H O : Type*) (n : ℕ) :
    Matrix ((Fin (n + 1) → H) × (Fin (n + 1) → O))
        ((Fin (n + 1) → H) × (Fin (n + 1) → O)) ℂ →ₗ[ℂ]
      Matrix ((H × O) × ((Fin n → H) × (Fin n → O)))
        ((H × O) × ((Fin n → H) × (Fin n → O))) ℂ where
  toFun M := M.submatrix (chainConsEquiv H O n) (chainConsEquiv H O n)
  map_add' M₁ M₂ := by ext _ _; simp
  map_smul' c M := by ext _ _; simp

private lemma chainMap_succ_eq_comp {H O : Type*} [DecidableEq H] [DecidableEq O]
    (Ξ : HiddenQuantumMarkovChain H O) (n : ℕ) :
    Ξ.chainMap (n + 1) =
      Ξ.hidden.comp
        ((tensorIdMap H Ξ.emission).comp
          ((Matrix.idTensorMap (H × O) (Ξ.chainMap n)).comp (chainSubmatrixMap H O n))) := by
  ext1 M
  exact Ξ.chainMap_succ_apply n M

/-- For every chain length `n : ℕ`, the $n$-step HQMM operator map `Ξ.chainMap n` is unital. -/
theorem isUnitalMap_chainMap {H O : Type*} [DecidableEq H] [DecidableEq O]
    (Ξ : HiddenQuantumMarkovChain H O) (n : ℕ) : IsUnitalMap (Ξ.chainMap n) := by
  induction n with
  | zero =>
    rw [isUnitalMap_iff, Ξ.chainMap_zero_apply, Matrix.one_apply_eq, one_smul]
  | succ n ih =>
    rw [chainMap_succ_eq_comp]
    have h1 : IsUnitalMap Ξ.hidden :=
      isUnitalMap_iff.mpr (isTransitionExpectation_iff.mp Ξ.isTransitionExpectation_hidden).2
    have h2 : IsUnitalMap (tensorIdMap H Ξ.emission) :=
      IsUnitalMap.tensorIdMap H
        (isUnitalMap_iff.mpr
          (isTransitionExpectation_iff.mp Ξ.isTransitionExpectation_emission).2)
    have h3 : IsUnitalMap (Matrix.idTensorMap (H × O) (Ξ.chainMap n)) :=
      IsUnitalMap.idTensorMap (H × O) ih
    have h4 : IsUnitalMap (chainSubmatrixMap H O n) :=
      IsUnitalMap.submatrix_equiv (chainConsEquiv H O n)
    exact h1.comp (h2.comp (h3.comp h4))

/-- For every chain length `n : ℕ`, the $n$-step HQMM operator map `Ξ.chainMap n` is completely
positive. -/
theorem isCompletelyPositiveMap_chainMap {H O : Type*} [DecidableEq H] [DecidableEq O]
    [Finite H] [Finite O] (Ξ : HiddenQuantumMarkovChain H O) (n : ℕ) :
    Matrix.IsCompletelyPositiveMap (Ξ.chainMap n) := by
  induction n with
  | zero =>
    rw [Matrix.isCompletelyPositiveMap_iff]
    intro k X hX
    let X₀ : Matrix (Fin k) (Fin k) ℂ :=
      X.submatrix (fun a ↦ (a, (Fin.elim0, Fin.elim0)))
        (fun a ↦ (a, (Fin.elim0, Fin.elim0)))
    have hX₀ : X₀.PosSemidef := hX.submatrix _
    have hid : Matrix.idTensorMap (Fin k) (Ξ.chainMap 0) X =
        X₀ ⊗ₖ (1 : Matrix H H ℂ) := by
      ext ⟨a, i⟩ ⟨b, j⟩
      rw [Matrix.idTensorMap_apply, Ξ.chainMap_zero_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.kronecker_apply]
      rfl
    rw [hid]
    exact hX₀.kronecker Matrix.PosSemidef.one
  | succ n ih =>
    rw [chainMap_succ_eq_comp]
    have h1 : Matrix.IsCompletelyPositiveMap Ξ.hidden :=
      (isTransitionExpectation_iff.mp Ξ.isTransitionExpectation_hidden).1
    have h2 : Matrix.IsCompletelyPositiveMap (tensorIdMap H Ξ.emission) :=
      IsCompletelyPositiveMap.tensorIdMap H
        (isTransitionExpectation_iff.mp Ξ.isTransitionExpectation_emission).1
    have h3 : Matrix.IsCompletelyPositiveMap (Matrix.idTensorMap (H × O) (Ξ.chainMap n)) :=
      IsCompletelyPositiveMap.idTensorMap (H × O) ih
    have h4 : Matrix.IsCompletelyPositiveMap (chainSubmatrixMap H O n) :=
      isCompletelyPositiveMap_submatrix_equiv (chainConsEquiv H O n)
    exact IsCompletelyPositiveMap.comp h1
      (IsCompletelyPositiveMap.comp h2 (IsCompletelyPositiveMap.comp h3 h4))

/-- For every chain length `n : ℕ`, the $n$-step HQMM map `Ξ.chainMap n` is completely positive
and unital (a multi-site transition expectation). -/
theorem isTransitionExpectation_chainMap {H O : Type*} [DecidableEq H] [DecidableEq O]
    [Finite H] [Finite O] (Ξ : HiddenQuantumMarkovChain H O) (n : ℕ) :
    Matrix.IsCompletelyPositiveMap (Ξ.chainMap n) ∧ IsUnitalMap (Ξ.chainMap n) :=
  ⟨isCompletelyPositiveMap_chainMap Ξ n, isUnitalMap_chainMap Ξ n⟩

/-- The $n$-site bipartite joint functional `Ξ.jointState n` is an algebraic quantum state. -/
theorem isQuantumState_jointState {H O : Type*} [DecidableEq H] [DecidableEq O]
    [Finite H] [Finite O] (Ξ : HiddenQuantumMarkovChain H O) (n : ℕ) :
    IsQuantumState (Ξ.jointState n) := by
  have hinit := isQuantumState_iff.mp Ξ.isQuantumState_init
  have hcp := isCompletelyPositiveMap_chainMap Ξ n
  have hu := isUnitalMap_iff.mp (isUnitalMap_chainMap Ξ n)
  rw [isQuantumState_iff]
  refine ⟨fun M hM ↦ ?_, ?_⟩
  · rw [Ξ.jointState_apply]
    exact hinit.1 _ (hcp.isPositiveMap hM)
  · rw [Ξ.jointState_apply, hu, hinit.2]

/-- The $n$-site hidden marginal functional `Ξ.hiddenMarginal n` is an algebraic quantum state.
-/
theorem isQuantumState_hiddenMarginal {H O : Type*} [DecidableEq H] [DecidableEq O]
    [Finite H] [Finite O] (Ξ : HiddenQuantumMarkovChain H O) (n : ℕ) :
    IsQuantumState (Ξ.hiddenMarginal n) := by
  have hjoint := isQuantumState_iff.mp (isQuantumState_jointState Ξ n)
  rw [isQuantumState_iff]
  refine ⟨fun A hA ↦ ?_, ?_⟩
  · rw [Ξ.hiddenMarginal_apply]
    exact hjoint.1 _ (hA.kronecker Matrix.PosSemidef.one)
  · rw [Ξ.hiddenMarginal_apply, Matrix.one_kronecker_one, hjoint.2]

/-- The $n$-site observable marginal functional `Ξ.observableMarginal n` is an algebraic quantum
state. -/
theorem isQuantumState_observableMarginal {H O : Type*} [DecidableEq H] [DecidableEq O]
    [Finite H] [Finite O] (Ξ : HiddenQuantumMarkovChain H O) (n : ℕ) :
    IsQuantumState (Ξ.observableMarginal n) := by
  have hjoint := isQuantumState_iff.mp (isQuantumState_jointState Ξ n)
  rw [isQuantumState_iff]
  refine ⟨fun B hB ↦ ?_, ?_⟩
  · rw [Ξ.observableMarginal_apply]
    exact hjoint.1 _ (Matrix.PosSemidef.one.kronecker hB)
  · rw [Ξ.observableMarginal_apply, Matrix.one_kronecker_one, hjoint.2]

/-- Evaluating `Ξ.chainMap n` on a multi-site product observable `piKronecker X ⊗ₖ piKronecker Y`
yields the $n$-fold composition of single-site forward transition maps `Ξ.forwardMap (X i) (Y i)`
applied to the hidden identity. -/
theorem chainMap_piKronecker {H O : Type*} [DecidableEq H] [DecidableEq O]
    (Ξ : HiddenQuantumMarkovChain H O) (n : ℕ)
    (X : Fin n → Matrix H H ℂ) (Y : Fin n → Matrix O O ℂ) :
    Ξ.chainMap n (Matrix.piKronecker X ⊗ₖ Matrix.piKronecker Y) =
      (List.ofFn fun i : Fin n ↦ Ξ.forwardMap (X i) (Y i)).foldr (· ∘ₗ ·) LinearMap.id 1 := by
  induction n with
  | zero =>
    rw [Ξ.chainMap_zero_apply, Matrix.kronecker_apply, Matrix.piKronecker_apply,
      Matrix.piKronecker_apply]
    simp
  | succ n ih =>
    rw [Ξ.chainMap_succ_apply, submatrix_chainConsEquiv_piKronecker, idTensorMap_kronecker,
      tensorIdMap_kronecker, ih (Fin.tail X) (Fin.tail Y), List.ofFn_succ, List.foldr_cons,
      LinearMap.comp_apply, Ξ.forwardMap_apply]
    rfl

/-- Evaluating `Ξ.jointState n` on a product observable `piKronecker X ⊗ₖ piKronecker Y`
factors through `Ξ.init` and the $n$-fold forward composition. -/
theorem jointState_piKronecker {H O : Type*} [DecidableEq H] [DecidableEq O]
    (Ξ : HiddenQuantumMarkovChain H O) (n : ℕ)
    (X : Fin n → Matrix H H ℂ) (Y : Fin n → Matrix O O ℂ) :
    Ξ.jointState n (Matrix.piKronecker X ⊗ₖ Matrix.piKronecker Y) =
      Ξ.init
        ((List.ofFn fun i : Fin n ↦ Ξ.forwardMap (X i) (Y i)).foldr (· ∘ₗ ·) LinearMap.id 1) := by
  rw [Ξ.jointState_apply, chainMap_piKronecker]

end GeneralHQMM

/-! ### Section 2: AKLT HQMM Decomposition (Theorem 3.4) -/

section Theorem34

/-- Nested virtual matrix operator entering the AKLT coefficient functional: recursively applies
`akltHiddenExpectation ((akltMatrix (k i) * X i * (akltMatrix (k' i))ᴴ) ⊗ₖ ·)` from site
`n - 1` back to site `0`, starting from `1`. -/
def akltCoeffMatrix :
    ∀ n : ℕ, (Fin n → Fin 3) → (Fin n → Fin 3) → (Fin n → Matrix (Fin 2) (Fin 2) ℂ) →
      Matrix (Fin 2) (Fin 2) ℂ
  | 0, _, _, _ => 1
  | n + 1, k, k', X =>
    akltHiddenExpectation
      ((akltMatrix (k 0) * X 0 * (akltMatrix (k' 0))ᴴ) ⊗ₖ
        akltCoeffMatrix n (Fin.tail k) (Fin.tail k') (Fin.tail X))

@[simp, grind =]
theorem akltCoeffMatrix_zero (k k' : Fin 0 → Fin 3)
    (X : Fin 0 → Matrix (Fin 2) (Fin 2) ℂ) :
    akltCoeffMatrix 0 k k' X = 1 := by rfl

@[simp, grind =]
theorem akltCoeffMatrix_succ (n : ℕ) (k k' : Fin (n + 1) → Fin 3)
    (X : Fin (n + 1) → Matrix (Fin 2) (Fin 2) ℂ) :
    akltCoeffMatrix (n + 1) k k' X =
      akltHiddenExpectation
        ((akltMatrix (k 0) * X 0 * (akltMatrix (k' 0))ᴴ) ⊗ₖ
          akltCoeffMatrix n (Fin.tail k) (Fin.tail k') (Fin.tail X)) := by rfl

/-- Nested-composition form of `akltCoeffMatrix`. -/
theorem akltCoeffMatrix_eq_foldr (n : ℕ) (k k' : Fin n → Fin 3)
    (X : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    akltCoeffMatrix n k k' X =
      (List.ofFn fun i : Fin n ↦
        ({ toFun := fun Z ↦
            akltHiddenExpectation ((akltMatrix (k i) * X i * (akltMatrix (k' i))ᴴ) ⊗ₖ Z)
           map_add' := fun Z₁ Z₂ ↦ by rw [Matrix.kronecker_add, map_add]
           map_smul' := fun c Z ↦ by rw [Matrix.kronecker_smul, map_smul]; rfl } :
          Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)).foldr
        (· ∘ₗ ·) LinearMap.id 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [akltCoeffMatrix_succ, List.ofFn_succ, List.foldr_cons, LinearMap.comp_apply]
    simpa [Fin.tail_def] using congrArg
      (fun Z ↦ akltHiddenExpectation ((akltMatrix (k 0) * X 0 * (akltMatrix (k' 0))ᴴ) ⊗ₖ Z))
      (ih (Fin.tail k) (Fin.tail k') (Fin.tail X))

/-- Scalar AKLT coefficient functional:
$\varphi_{k_1,\dots,k_n; k'_1,\dots,k'_n}(X) =
\phi_0(V^\dagger (A_{k_0} X_0 A_{k'_0}^\dagger \otimes \cdots \otimes
V^\dagger (A_{k_{n-1}} X_{n-1} A_{k'_{n-1}}^\dagger \otimes I_2) V \cdots) V)$. -/
def akltCoeffFunctional (φ₀ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ)
    (n : ℕ) (k k' : Fin n → Fin 3) (X : Fin n → Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  φ₀ (akltCoeffMatrix n k k' X)

/-- Definitional expansion of `akltCoeffFunctional`. -/
theorem akltCoeffFunctional_def (φ₀ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ) :
    akltCoeffFunctional φ₀ = fun n k k' X ↦ φ₀ (akltCoeffMatrix n k k' X) := by rfl

/-- Evaluation of `akltCoeffFunctional`. -/
@[simp, grind =]
theorem akltCoeffFunctional_apply (φ₀ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ)
    (n : ℕ) (k k' : Fin n → Fin 3) (X : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    akltCoeffFunctional φ₀ n k k' X = φ₀ (akltCoeffMatrix n k k' X) := by rfl

private lemma kronecker_sum_left {m n ι : Type*} (s : Finset ι)
    (A : ι → Matrix m m ℂ) (B : Matrix n n ℂ) :
    (∑ i ∈ s, A i) ⊗ₖ B = ∑ i ∈ s, (A i ⊗ₖ B) := by
  ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
  simp only [Matrix.kronecker_apply, Matrix.sum_apply, Finset.sum_mul]

private lemma kronecker_sum_right {m n ι : Type*} (s : Finset ι)
    (A : Matrix m m ℂ) (B : ι → Matrix n n ℂ) :
    A ⊗ₖ (∑ i ∈ s, B i) = ∑ i ∈ s, (A ⊗ₖ B i) := by
  ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
  simp only [Matrix.kronecker_apply, Matrix.sum_apply, Finset.mul_sum]

private lemma akltHQMM_forwardMap_eq (φ₀ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ)
    (hφ₀ : IsQuantumState φ₀) (X : Matrix (Fin 2) (Fin 2) ℂ) (Y : Matrix (Fin 3) (Fin 3) ℂ)
    (Z : Matrix (Fin 2) (Fin 2) ℂ) :
    (akltHQMM φ₀ hφ₀).forwardMap X Y Z =
      ∑ k : Fin 3, ∑ k' : Fin 3,
        Y k k' • akltHiddenExpectation ((akltMatrix k * X * (akltMatrix k')ᴴ) ⊗ₖ Z) := by
  rw [HiddenQuantumMarkovChain.forwardMap_apply, akltHQMM_hidden, akltHQMM_emission,
    akltEmissionExpectation_kronecker, kronecker_sum_left]
  simp only [kronecker_sum_left, Matrix.smul_kronecker, map_sum, map_smul]

private lemma sum_fin_succ_prod {α β : Type*} [Fintype α] [AddCommMonoid β] (n : ℕ)
    (f : (Fin (n + 1) → α) → β) :
    (∑ k : Fin (n + 1) → α, f k) =
      ∑ k₀ : α, ∑ ks : Fin n → α, f (Fin.cons k₀ ks) := by
  let e : α × (Fin n → α) ≃ (Fin (n + 1) → α) :=
    { toFun := fun p ↦ Fin.cons p.1 p.2
      invFun := fun k ↦ (k 0, Fin.tail k)
      left_inv := fun ⟨k₀, ks⟩ ↦ by simp
      right_inv := fun k ↦ by simp }
  rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
  simp only [e, Equiv.coe_fn_mk]

/-- Operator-valued Markov decomposition of the AKLT HQMM chain map `(akltHQMM φ₀ hφ₀).chainMap n`
on multi-site product observables `piKronecker X ⊗ₖ piKronecker Y`. -/
theorem akltHQMM_chainMap_piKronecker (φ₀ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ)
    (hφ₀ : IsQuantumState φ₀) (n : ℕ)
    (X : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (Y : Fin n → Matrix (Fin 3) (Fin 3) ℂ) :
    (akltHQMM φ₀ hφ₀).chainMap n (Matrix.piKronecker X ⊗ₖ Matrix.piKronecker Y) =
      ∑ k : Fin n → Fin 3, ∑ k' : Fin n → Fin 3,
        (∏ ℓ : Fin n, Y ℓ (k ℓ) (k' ℓ)) • akltCoeffMatrix n k k' X := by
  induction n with
  | zero =>
    rw [(akltHQMM φ₀ hφ₀).chainMap_zero_apply, Matrix.kronecker_apply, Matrix.piKronecker_apply,
      Matrix.piKronecker_apply]
    simp
  | succ n ih =>
    have hstep :
        (akltHQMM φ₀ hφ₀).chainMap (n + 1) (Matrix.piKronecker X ⊗ₖ Matrix.piKronecker Y) =
          (akltHQMM φ₀ hφ₀).forwardMap (X 0) (Y 0)
            ((akltHQMM φ₀ hφ₀).chainMap n
              (Matrix.piKronecker (Fin.tail X) ⊗ₖ Matrix.piKronecker (Fin.tail Y))) := by
      rw [chainMap_piKronecker, chainMap_piKronecker, List.ofFn_succ, List.foldr_cons,
        LinearMap.comp_apply]
      rfl
    rw [hstep, ih (Fin.tail X) (Fin.tail Y), akltHQMM_forwardMap_eq]
    simp only [kronecker_sum_right, Matrix.kronecker_smul, map_sum, map_smul, Finset.smul_sum,
      smul_smul]
    rw [sum_fin_succ_prod n]
    refine Finset.sum_congr rfl fun k₀ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ks _ ↦ ?_
    rw [sum_fin_succ_prod n]
    refine Finset.sum_congr rfl fun k₀' _ ↦ ?_
    refine Finset.sum_congr rfl fun ks' _ ↦ ?_
    rw [Fin.prod_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]
    rw [akltCoeffMatrix_succ]
    simp only [Fin.cons_zero, Fin.tail_cons]
    rfl

/-- Markov decomposition of the AKLT HQMM joint state on product observables
`Matrix.piKronecker X ⊗ₖ Matrix.piKronecker Y` in terms of `akltCoeffFunctional`. -/
theorem akltHQMM_jointState_piKronecker (φ₀ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ)
    (hφ₀ : IsQuantumState φ₀) (n : ℕ)
    (X : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (Y : Fin n → Matrix (Fin 3) (Fin 3) ℂ) :
    (akltHQMM φ₀ hφ₀).jointState n (Matrix.piKronecker X ⊗ₖ Matrix.piKronecker Y) =
      ∑ k : Fin n → Fin 3, ∑ k' : Fin n → Fin 3,
        (∏ ℓ : Fin n, Y ℓ (k ℓ) (k' ℓ)) * akltCoeffFunctional φ₀ n k k' X := by
  rw [HiddenQuantumMarkovChain.jointState_apply, akltHQMM_init, akltHQMM_chainMap_piKronecker]
  simp only [map_sum, map_smul, smul_eq_mul, akltCoeffFunctional_apply]

end Theorem34

/-! ### Section 3: Corollary 3.5 — Hidden QMC and Non-Markovian Observable Process -/

section Corollary35

/-- Hidden-layer QMC forward transition map $E_Z(W) = \mathcal{E}_H(\Phi_{\mathrm{AKLT}}(Z)
\otimes W)$ governing the hidden marginal process. -/
def akltHiddenForward (Z : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun W := akltHiddenExpectation (akltChannel Z ⊗ₖ W)
  map_add' W₁ W₂ := by rw [Matrix.kronecker_add, map_add]
  map_smul' c W := by rw [Matrix.kronecker_smul, map_smul]; rfl

/-- Definitional expansion of `akltHiddenForward`. -/
theorem akltHiddenForward_def (Z : Matrix (Fin 2) (Fin 2) ℂ) :
    akltHiddenForward Z =
      { toFun := fun W ↦ akltHiddenExpectation (akltChannel Z ⊗ₖ W)
        map_add' := fun W₁ W₂ ↦ by rw [Matrix.kronecker_add, map_add]
        map_smul' := fun c W ↦ by rw [Matrix.kronecker_smul, map_smul]; rfl } := by rfl

/-- Evaluation of `akltHiddenForward`. -/
@[simp, grind =]
theorem akltHiddenForward_apply (Z W : Matrix (Fin 2) (Fin 2) ℂ) :
    akltHiddenForward Z W = akltHiddenExpectation (akltChannel Z ⊗ₖ W) := by rfl

/-- Normalization of the hidden QMC forward map at the identity: $E_1(1) = 1$. -/
theorem akltHiddenForward_one_one : akltHiddenForward 1 1 = 1 := by
  rw [akltHiddenForward_apply, akltChannel_one, Matrix.one_kronecker_one]
  exact (isTransitionExpectation_iff.mp isTransitionExpectation_akltHiddenExpectation).2

/-- The hidden QMC transition map `akltHiddenForward 1` is unital. -/
theorem isUnitalMap_akltHiddenForward_one : IsUnitalMap (akltHiddenForward 1) := by
  rw [isUnitalMap_iff]
  exact akltHiddenForward_one_one

/-- For every positive semidefinite `Z`, `akltHiddenForward Z` is completely positive. -/
theorem isCompletelyPositiveMap_akltHiddenForward_of_posSemidef
    {Z : Matrix (Fin 2) (Fin 2) ℂ} (hZ : Z.PosSemidef) :
    Matrix.IsCompletelyPositiveMap (akltHiddenForward Z) := by
  let leftKron :
      Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    { toFun := fun W ↦ akltChannel Z ⊗ₖ W
      map_add' := fun W₁ W₂ ↦ by rw [Matrix.kronecker_add]
      map_smul' := fun c W ↦ by rw [Matrix.kronecker_smul]; rfl }
  have hcp_kron : Matrix.IsCompletelyPositiveMap leftKron := by
    rw [Matrix.isCompletelyPositiveMap_iff]
    intro k X hX
    let e : (Fin k × (Fin 2 × Fin 2)) ≃ (Fin 2 × (Fin k × Fin 2)) :=
      { toFun := fun p ↦ (p.2.1, (p.1, p.2.2))
        invFun := fun q ↦ (q.2.1, (q.1, q.2.2))
        left_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
    have hsub : Matrix.idTensorMap (Fin k) leftKron X =
        ((akltChannel Z ⊗ₖ X).submatrix e e) := by
      ext ⟨a, ⟨i, j⟩⟩ ⟨b, ⟨i', j'⟩⟩
      simp [Matrix.idTensorMap_apply, leftKron, e]
    rw [hsub]
    have hCZ : (akltChannel Z).PosSemidef := isQuantumChannel_akltChannel.isPositiveMap hZ
    exact (hCZ.kronecker hX).submatrix e
  have hcomp : akltHiddenForward Z = akltHiddenExpectation.comp leftKron := by
    ext1 W
    rfl
  rw [hcomp]
  exact IsCompletelyPositiveMap.comp
    (isTransitionExpectation_iff.mp isTransitionExpectation_akltHiddenExpectation).1 hcp_kron

/-- The hidden QMC transition map `akltHiddenForward 1` is completely positive. -/
theorem isCompletelyPositiveMap_akltHiddenForward_one :
    Matrix.IsCompletelyPositiveMap (akltHiddenForward 1) :=
  isCompletelyPositiveMap_akltHiddenForward_of_posSemidef Matrix.PosSemidef.one

/-- `akltTraceState` is stationary under the hidden QMC transition map `akltHiddenForward 1`. -/
theorem akltTraceState_akltHiddenForward_one (W : Matrix (Fin 2) (Fin 2) ℂ) :
    akltTraceState (akltHiddenForward 1 W) = akltTraceState W := by
  rw [akltTraceState_apply, akltTraceState_apply, akltHiddenForward_apply, akltChannel_one,
    akltHiddenExpectation_apply, Matrix.trace_mul_cycle, Matrix.trace_mul_comm,
    virtualIsometry_mul_conjTranspose]
  have htr : (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ W) *
      (ketBra bellSinglet bellSinglet + ketBra bellTripletZero bellTripletZero)).trace =
      W.trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.add_apply,
      Matrix.kronecker_apply, Matrix.one_apply, ketBra_apply, bellSinglet_apply,
      bellTripletZero_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num
    ring_nf
    norm_num [show (Real.sqrt 2 : ℂ) ^ 2 = 2 by norm_cast; exact Real.sq_sqrt (by norm_num)]
    ring
  rw [htr]

/-- Diagonal-sum representation of the hidden marginal `(akltHQMM φ₀ hφ₀).hiddenMarginal n` on
multi-site product observables `Matrix.piKronecker X`. -/
theorem akltHQMM_hiddenMarginal_piKronecker_eq_sum
    (φ₀ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ) (hφ₀ : IsQuantumState φ₀) (n : ℕ)
    (X : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    (akltHQMM φ₀ hφ₀).hiddenMarginal n (Matrix.piKronecker X) =
      ∑ k : Fin n → Fin 3, akltCoeffFunctional φ₀ n k k X := by
  rw [HiddenQuantumMarkovChain.hiddenMarginal_apply, ← Matrix.piKronecker_one,
    akltHQMM_jointState_piKronecker]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single k]
  · simp
  · intro k' _ hne
    have hidx : ∃ ℓ : Fin n, k ℓ ≠ k' ℓ := by
      by_contra h
      push Not at h
      exact hne (funext h).symm
    obtain ⟨ℓ, hℓ⟩ := hidx
    have hprod : (∏ j : Fin n, (1 : Matrix (Fin 3) (Fin 3) ℂ) (k j) (k' j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ ℓ) (by simp [hℓ])
    rw [hprod, zero_mul]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- Quantum Markov chain form of the hidden marginal `(akltHQMM φ₀ hφ₀).hiddenMarginal n` on
`Matrix.piKronecker X`, generated by `akltHiddenForward (X i)`. -/
theorem akltHQMM_hiddenMarginal_piKronecker_eq_markov
    (φ₀ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ) (hφ₀ : IsQuantumState φ₀) (n : ℕ)
    (X : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    (akltHQMM φ₀ hφ₀).hiddenMarginal n (Matrix.piKronecker X) =
      φ₀ ((List.ofFn fun i : Fin n ↦ akltHiddenForward (X i)).foldr
        (· ∘ₗ ·) LinearMap.id 1) := by
  rw [HiddenQuantumMarkovChain.hiddenMarginal_apply, ← Matrix.piKronecker_one,
    jointState_piKronecker, akltHQMM_init]
  have hfwd (i : Fin n) :
      (akltHQMM φ₀ hφ₀).forwardMap (X i) 1 = akltHiddenForward (X i) := by
    ext1 W
    rw [HiddenQuantumMarkovChain.forwardMap_apply, akltHQMM_hidden, akltHQMM_emission,
      akltEmissionExpectation_kronecker_one, akltHiddenForward_apply]
  simp_rw [hfwd]

/-- Nested-functional expansion of the observable marginal `(akltHQMM φ₀ hφ₀).observableMarginal n`
on multi-site physical product observables `Matrix.piKronecker Y`. -/
theorem akltHQMM_observableMarginal_piKronecker
    (φ₀ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ) (hφ₀ : IsQuantumState φ₀) (n : ℕ)
    (Y : Fin n → Matrix (Fin 3) (Fin 3) ℂ) :
    (akltHQMM φ₀ hφ₀).observableMarginal n (Matrix.piKronecker Y) =
      ∑ k : Fin n → Fin 3, ∑ k' : Fin n → Fin 3,
        (∏ ℓ : Fin n, Y ℓ (k ℓ) (k' ℓ)) * akltCoeffFunctional φ₀ n k k' (fun _ ↦ 1) := by
  rw [HiddenQuantumMarkovChain.observableMarginal_apply, ← Matrix.piKronecker_one,
    akltHQMM_jointState_piKronecker]

end Corollary35

/-! ### Section 4: Non-Markovian and Hidden-Memory Witnesses -/

section MemoryWitnesses

private lemma sqrt2_sq_c : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  norm_cast; exact Real.sq_sqrt (by norm_num)

private lemma sqrt2_inv_sq_c : ((Real.sqrt 2 : ℂ) ^ 2)⁻¹ = (2⁻¹ : ℂ) := by
  rw [sqrt2_sq_c]

private lemma sqrt3_inv_sq_c : ((Real.sqrt 3 : ℂ) ^ 2)⁻¹ = (3⁻¹ : ℂ) := by
  have h : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    norm_cast; exact Real.sq_sqrt (by norm_num)
  rw [h]

private lemma spin1X_entry (i j : Fin 3) :
    spin1X i j =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then
        (Real.sqrt 2 : ℂ)⁻¹ else 0 := by
  rw [spin1X_def]
  fin_cases i <;> fin_cases j <;> simp [Matrix.single]

private lemma spin1Z_entry (i j : Fin 3) :
    spin1Z i j = if i = 0 ∧ j = 0 then 1 else if i = 2 ∧ j = 2 then -1 else 0 := by
  rw [spin1Z_def]
  fin_cases i <;> fin_cases j <;> simp

private lemma akltEmission_one_one :
    akltEmissionExpectation (1 ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) = 1 := by
  rw [akltEmissionExpectation_kronecker_one, akltChannel_one]

private lemma akltEmission_one_spin1Z :
    akltEmissionExpectation (1 ⊗ₖ spin1Z) = (2 / 3 : ℂ) • sigmaZ := by
  rw [akltEmissionExpectation_kronecker]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_three, spin1Z_entry, Matrix.mul_apply] <;>
    ring_nf <;> norm_num [sqrt2_sq_c, sqrt3_inv_sq_c]

private lemma akltEmission_one_spin1X :
    akltEmissionExpectation (1 ⊗ₖ spin1X) = -(2 / 3 : ℂ) • sigmaX := by
  rw [akltEmissionExpectation_kronecker]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_three, spin1X_entry, Matrix.mul_apply] <;>
    ring_nf <;> norm_num [sqrt2_inv_sq_c, sqrt3_inv_sq_c]

private lemma akltHidden_one_one : akltHiddenExpectation (1 ⊗ₖ 1) = 1 := by
  rw [Matrix.one_kronecker_one]
  exact (isTransitionExpectation_iff.mp isTransitionExpectation_akltHiddenExpectation).2

private lemma akltHidden_sigmaZ_one : akltHiddenExpectation (sigmaZ ⊗ₖ 1) = sigmaX := by
  rw [akltHiddenExpectation_apply, virtualIsometry_def]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.add_apply,
      Matrix.kronecker_apply, Matrix.one_apply, ketBra_apply, bellSinglet_apply,
      bellTripletZero_apply, ketUp_apply, ketDown_apply, sigmaZ_apply, sigmaX_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two] <;>
    norm_num <;> ring_nf <;> norm_num [sqrt2_inv_sq_c]

private lemma akltHidden_sigmaX_one : akltHiddenExpectation (sigmaX ⊗ₖ 1) = 0 := by
  rw [akltHiddenExpectation_apply, virtualIsometry_def]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.add_apply,
      Matrix.kronecker_apply, Matrix.one_apply, Matrix.zero_apply, ketBra_apply,
      bellSinglet_apply, bellTripletZero_apply, ketUp_apply, ketDown_apply, sigmaX_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two] <;>
    norm_num

private lemma akltHidden_one_sigmaX : akltHiddenExpectation (1 ⊗ₖ sigmaX) = 0 := by
  rw [akltHiddenExpectation_apply, virtualIsometry_def]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.add_apply,
      Matrix.kronecker_apply, Matrix.one_apply, Matrix.zero_apply, ketBra_apply,
      bellSinglet_apply, bellTripletZero_apply, ketUp_apply, ketDown_apply, sigmaX_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two] <;>
    norm_num

private lemma akltHidden_sigmaX_sigmaX :
    akltHiddenExpectation (sigmaX ⊗ₖ sigmaX) = -sigmaZ := by
  rw [akltHiddenExpectation_apply, virtualIsometry_def]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.neg_apply,
      Matrix.kronecker_apply, ketBra_apply, bellSinglet_apply, bellTripletZero_apply,
      ketUp_apply, ketDown_apply, sigmaX_apply, sigmaZ_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two] <;>
    norm_num <;> ring_nf <;> norm_num [sqrt2_inv_sq_c]

private lemma akltHidden_sigmaZ_sigmaX : akltHiddenExpectation (sigmaZ ⊗ₖ sigmaX) = 0 := by
  rw [akltHiddenExpectation_apply, virtualIsometry_def]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.add_apply,
      Matrix.kronecker_apply, Matrix.zero_apply, ketBra_apply, bellSinglet_apply,
      bellTripletZero_apply, ketUp_apply, ketDown_apply, sigmaZ_apply, sigmaX_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two] <;>
    norm_num

private lemma akltHidden_one_sigmaZ : akltHiddenExpectation (1 ⊗ₖ sigmaZ) = -sigmaX := by
  rw [akltHiddenExpectation_apply, virtualIsometry_def]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.neg_apply,
      Matrix.kronecker_apply, Matrix.one_apply, ketBra_apply, bellSinglet_apply,
      bellTripletZero_apply, ketUp_apply, ketDown_apply, sigmaZ_apply, sigmaX_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two] <;>
    norm_num <;> ring_nf <;> norm_num [sqrt2_inv_sq_c]

private lemma akltHidden_sigmaZ_sigmaZ : akltHiddenExpectation (sigmaZ ⊗ₖ sigmaZ) = -1 := by
  rw [akltHiddenExpectation_apply, virtualIsometry_def]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.neg_apply,
      Matrix.kronecker_apply, Matrix.one_apply, ketBra_apply, bellSinglet_apply,
      bellTripletZero_apply, ketUp_apply, ketDown_apply, sigmaZ_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two] <;>
    norm_num <;> ring_nf <;> norm_num [sqrt2_inv_sq_c]

private lemma aklt_fwd_one_one (φ₀ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ)
    (hφ₀ : IsQuantumState φ₀) :
    (akltHQMM φ₀ hφ₀).forwardMap 1 1 1 = 1 := by
  rw [HiddenQuantumMarkovChain.forwardMap_apply, akltHQMM_hidden, akltHQMM_emission,
    akltEmission_one_one, akltHidden_one_one]

private lemma aklt_fwd_spin1Z_one (φ₀ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ)
    (hφ₀ : IsQuantumState φ₀) :
    (akltHQMM φ₀ hφ₀).forwardMap 1 spin1Z 1 = (2 / 3 : ℂ) • sigmaX := by
  rw [HiddenQuantumMarkovChain.forwardMap_apply, akltHQMM_hidden, akltHQMM_emission,
    akltEmission_one_spin1Z, Matrix.smul_kronecker, map_smul, akltHidden_sigmaZ_one]

private lemma aklt_fwd_spin1X_one (φ₀ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ)
    (hφ₀ : IsQuantumState φ₀) :
    (akltHQMM φ₀ hφ₀).forwardMap 1 spin1X 1 = 0 := by
  rw [HiddenQuantumMarkovChain.forwardMap_apply, akltHQMM_hidden, akltHQMM_emission,
    akltEmission_one_spin1X, Matrix.smul_kronecker, map_smul, akltHidden_sigmaX_one, smul_zero]

private lemma aklt_fwd_one_sigmaX (φ₀ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ)
    (hφ₀ : IsQuantumState φ₀) :
    (akltHQMM φ₀ hφ₀).forwardMap 1 1 sigmaX = 0 := by
  rw [HiddenQuantumMarkovChain.forwardMap_apply, akltHQMM_hidden, akltHQMM_emission,
    akltEmission_one_one, akltHidden_one_sigmaX]

private lemma aklt_fwd_spin1X_sigmaX (φ₀ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ)
    (hφ₀ : IsQuantumState φ₀) :
    (akltHQMM φ₀ hφ₀).forwardMap 1 spin1X sigmaX = (2 / 3 : ℂ) • sigmaZ := by
  rw [HiddenQuantumMarkovChain.forwardMap_apply, akltHQMM_hidden, akltHQMM_emission,
    akltEmission_one_spin1X, Matrix.smul_kronecker, map_smul, akltHidden_sigmaX_sigmaX,
    smul_neg, neg_smul, neg_neg]

private lemma aklt_fwd_spin1Z_sigmaX (φ₀ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ)
    (hφ₀ : IsQuantumState φ₀) :
    (akltHQMM φ₀ hφ₀).forwardMap 1 spin1Z sigmaX = 0 := by
  rw [HiddenQuantumMarkovChain.forwardMap_apply, akltHQMM_hidden, akltHQMM_emission,
    akltEmission_one_spin1Z, Matrix.smul_kronecker, map_smul, akltHidden_sigmaZ_sigmaX, smul_zero]

private lemma aklt_fwd_one_sigmaZ (φ₀ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ)
    (hφ₀ : IsQuantumState φ₀) :
    (akltHQMM φ₀ hφ₀).forwardMap 1 1 sigmaZ = -sigmaX := by
  rw [HiddenQuantumMarkovChain.forwardMap_apply, akltHQMM_hidden, akltHQMM_emission,
    akltEmission_one_one, akltHidden_one_sigmaZ]

private lemma aklt_fwd_spin1Z_sigmaZ (φ₀ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ)
    (hφ₀ : IsQuantumState φ₀) :
    (akltHQMM φ₀ hφ₀).forwardMap 1 spin1Z sigmaZ =
      -(2 / 3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [HiddenQuantumMarkovChain.forwardMap_apply, akltHQMM_hidden, akltHQMM_emission,
    akltEmission_one_spin1Z, Matrix.smul_kronecker, map_smul, akltHidden_sigmaZ_sigmaZ,
    smul_neg, neg_smul]

private lemma obs_one (φ₀ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ) (hφ₀ : IsQuantumState φ₀)
    (Y₀ : Matrix (Fin 3) (Fin 3) ℂ) :
    (akltHQMM φ₀ hφ₀).observableMarginal 1 (Matrix.piKronecker ![Y₀]) =
      φ₀ ((akltHQMM φ₀ hφ₀).forwardMap 1 Y₀ 1) := by
  rw [HiddenQuantumMarkovChain.observableMarginal_apply, ← Matrix.piKronecker_one,
    jointState_piKronecker, akltHQMM_init]
  simp [List.ofFn_succ]

private lemma obs_two (φ₀ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ) (hφ₀ : IsQuantumState φ₀)
    (Y₀ Y₁ : Matrix (Fin 3) (Fin 3) ℂ) :
    (akltHQMM φ₀ hφ₀).observableMarginal 2 (Matrix.piKronecker ![Y₀, Y₁]) =
      φ₀ ((akltHQMM φ₀ hφ₀).forwardMap 1 Y₀ ((akltHQMM φ₀ hφ₀).forwardMap 1 Y₁ 1)) := by
  rw [HiddenQuantumMarkovChain.observableMarginal_apply, ← Matrix.piKronecker_one,
    jointState_piKronecker, akltHQMM_init]
  simp [List.ofFn_succ]

private lemma obs_three (φ₀ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ) (hφ₀ : IsQuantumState φ₀)
    (Y₀ Y₁ Y₂ : Matrix (Fin 3) (Fin 3) ℂ) :
    (akltHQMM φ₀ hφ₀).observableMarginal 3 (Matrix.piKronecker ![Y₀, Y₁, Y₂]) =
      φ₀ ((akltHQMM φ₀ hφ₀).forwardMap 1 Y₀
        ((akltHQMM φ₀ hφ₀).forwardMap 1 Y₁ ((akltHQMM φ₀ hφ₀).forwardMap 1 Y₂ 1))) := by
  rw [HiddenQuantumMarkovChain.observableMarginal_apply, ← Matrix.piKronecker_one,
    jointState_piKronecker, akltHQMM_init]
  simp [List.ofFn_succ]

private lemma isQuantumState_ketUp :
    IsQuantumState (densityFunctional (ketBra ketUp ketUp)) := by
  refine isQuantumState_densityFunctional (Matrix.isDensityMatrix_iff.mpr ⟨?_, ?_⟩)
  · simpa only [ketBra_def] using Matrix.posSemidef_vecMulVec_self_star ketUp
  · simp [Matrix.trace, Matrix.diag_apply]

/-- Non-factorizing observable marginal witness: for the pure initial state
$\phi_0 = \mathrm{Tr}(\lvert \uparrow \rangle\langle \uparrow \rvert \,\cdot\,)$ at chain length
$n = 2$, the two-site correlation $\varphi_O^{(2)}(S^x \otimes S^z) = 4/9 \neq 0$, whereas all
single-site marginals at $S^x$ and $S^z$ vanish, demonstrating non-factorization and memory in
the observable process. -/
theorem exists_nonfactorizing_observableMarginal :
    ∃ (φ₀ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ) (hφ₀ : IsQuantumState φ₀),
      (akltHQMM φ₀ hφ₀).observableMarginal 2 (Matrix.piKronecker ![spin1X, spin1Z]) = 4 / 9 ∧
      (4 / 9 : ℂ) ≠ 0 ∧
      (akltHQMM φ₀ hφ₀).observableMarginal 2 (Matrix.piKronecker ![spin1X, 1]) = 0 ∧
      (akltHQMM φ₀ hφ₀).observableMarginal 2 (Matrix.piKronecker ![1, spin1Z]) = 0 ∧
      (akltHQMM φ₀ hφ₀).observableMarginal 1 (Matrix.piKronecker ![spin1X]) = 0 ∧
      (akltHQMM φ₀ hφ₀).observableMarginal 1 (Matrix.piKronecker ![spin1Z]) = 0 := by
  let φ₀ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ := densityFunctional (ketBra ketUp ketUp)
  have hφ₀ : IsQuantumState φ₀ := isQuantumState_ketUp
  refine ⟨φ₀, hφ₀, ?_, by norm_num, ?_, ?_, ?_, ?_⟩
  · rw [obs_two, aklt_fwd_spin1Z_one]
    simp only [map_smul]
    rw [aklt_fwd_spin1X_sigmaX]
    simp only [map_smul, φ₀, densityFunctional_apply, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, ketBra_apply, ketUp_apply, sigmaZ_apply, Fin.sum_univ_two, smul_eq_mul]
    norm_num
  · rw [obs_two, aklt_fwd_one_one, aklt_fwd_spin1X_one, map_zero]
  · rw [obs_two, aklt_fwd_spin1Z_one]
    simp only [map_smul]
    rw [aklt_fwd_one_sigmaX]
    simp only [map_zero, smul_zero]
  · rw [obs_one, aklt_fwd_spin1X_one, map_zero]
  · rw [obs_one, aklt_fwd_spin1Z_one]
    simp only [map_smul, φ₀, densityFunctional_apply, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, ketBra_apply, ketUp_apply, sigmaX_apply, Fin.sum_univ_two, smul_eq_mul]
    norm_num

/-- Three-site non-Markovian hidden-memory witness: for the stationary maximally mixed hidden
state `akltTraceState` at $n = 3$, the three-site observable expectation
$\varphi_O^{(3)}(S^z \otimes S^x \otimes S^z) = -8/27 \neq 0$, whereas every one-site and
two-site marginal of $(S^z, S^x, S^z)$ vanishes, demonstrating multi-site memory in the AKLT
observable process. -/
theorem observableMarginal_three_site_memory :
    (akltHQMM akltTraceState isQuantumState_akltTraceState).observableMarginal 3
        (Matrix.piKronecker ![spin1Z, spin1X, spin1Z]) = -8 / 27 ∧
      (-8 / 27 : ℂ) ≠ 0 ∧
      (akltHQMM akltTraceState isQuantumState_akltTraceState).observableMarginal 3
        (Matrix.piKronecker ![spin1Z, 1, 1]) = 0 ∧
      (akltHQMM akltTraceState isQuantumState_akltTraceState).observableMarginal 3
        (Matrix.piKronecker ![1, spin1X, 1]) = 0 ∧
      (akltHQMM akltTraceState isQuantumState_akltTraceState).observableMarginal 3
        (Matrix.piKronecker ![1, 1, spin1Z]) = 0 ∧
      (akltHQMM akltTraceState isQuantumState_akltTraceState).observableMarginal 3
        (Matrix.piKronecker ![spin1Z, spin1X, 1]) = 0 ∧
      (akltHQMM akltTraceState isQuantumState_akltTraceState).observableMarginal 3
        (Matrix.piKronecker ![1, spin1X, spin1Z]) = 0 ∧
      (akltHQMM akltTraceState isQuantumState_akltTraceState).observableMarginal 3
        (Matrix.piKronecker ![spin1Z, 1, spin1Z]) = 0 := by
  refine ⟨?_, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [obs_three, aklt_fwd_spin1Z_one]
    simp only [map_smul]
    rw [aklt_fwd_spin1X_sigmaX]
    simp only [map_smul]
    rw [aklt_fwd_spin1Z_sigmaZ]
    simp only [map_smul, smul_eq_mul, akltTraceState_apply, Matrix.trace_one, Fintype.card_fin]
    norm_num
  · rw [obs_three, aklt_fwd_one_one, aklt_fwd_one_one, aklt_fwd_spin1Z_one]
    simp [Matrix.trace_fin_two]
  · rw [obs_three, aklt_fwd_one_one, aklt_fwd_spin1X_one, map_zero, map_zero]
  · rw [obs_three, aklt_fwd_spin1Z_one]
    simp only [map_smul]
    rw [aklt_fwd_one_sigmaX]
    simp only [map_zero, smul_zero]
  · rw [obs_three, aklt_fwd_one_one, aklt_fwd_spin1X_one, map_zero, map_zero]
  · rw [obs_three, aklt_fwd_spin1Z_one]
    simp only [map_smul]
    rw [aklt_fwd_spin1X_sigmaX]
    simp only [map_smul]
    rw [aklt_fwd_one_sigmaZ]
    simp [Matrix.trace_fin_two]
  · rw [obs_three, aklt_fwd_spin1Z_one]
    simp only [map_smul]
    rw [aklt_fwd_one_sigmaX]
    simp only [map_zero, smul_zero]

/-- Subword one-site and two-site observable expectations for `akltTraceState` along
$(S^z, S^x, S^z)$ also vanish. -/
theorem observableMarginal_akltTraceState_subwords :
    (akltHQMM akltTraceState isQuantumState_akltTraceState).observableMarginal 1
        (Matrix.piKronecker ![spin1Z]) = 0 ∧
      (akltHQMM akltTraceState isQuantumState_akltTraceState).observableMarginal 1
        (Matrix.piKronecker ![spin1X]) = 0 ∧
      (akltHQMM akltTraceState isQuantumState_akltTraceState).observableMarginal 2
        (Matrix.piKronecker ![spin1Z, spin1X]) = 0 ∧
      (akltHQMM akltTraceState isQuantumState_akltTraceState).observableMarginal 2
        (Matrix.piKronecker ![spin1X, spin1Z]) = 0 ∧
      (akltHQMM akltTraceState isQuantumState_akltTraceState).observableMarginal 2
        (Matrix.piKronecker ![spin1Z, spin1Z]) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [obs_one, aklt_fwd_spin1Z_one]
    simp [Matrix.trace_fin_two]
  · rw [obs_one, aklt_fwd_spin1X_one, map_zero]
  · rw [obs_two, aklt_fwd_spin1X_one, map_zero, map_zero]
  · rw [obs_two, aklt_fwd_spin1Z_one]
    simp only [map_smul]
    rw [aklt_fwd_spin1X_sigmaX]
    simp [Matrix.trace_fin_two]
  · rw [obs_two, aklt_fwd_spin1Z_one]
    simp only [map_smul]
    rw [aklt_fwd_spin1Z_sigmaX]
    simp only [map_zero, smul_zero]

end MemoryWitnesses

end Papers.arxiv_2512_18642
