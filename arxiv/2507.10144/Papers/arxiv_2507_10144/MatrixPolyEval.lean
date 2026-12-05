module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nian Shao, "A structural bound for cluster
   robustness of randomized small-block Lanczos", arXiv:2507.10144 (v2),
   https://arxiv.org/abs/2507.10144. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.MatrixPolynomial.Basic

/-!
# Left Matrix Polynomial Evaluation, Spectral Bounds, Solvents, and Generalized Bézout

This module formalizes matrix polynomials, lambda-matrices, spectral operator-norm bounds,
left solvents, latent roots/vectors, and the generalized Bézout theorem under standard Lean axioms,
corresponding to Section 2.1–2.2 of Nian Shao, *A structural bound for cluster robustness of
randomized small-block Lanczos* (`arXiv_new.tex`,
`arXiv:2507.10144v2`).

## Main declarations

- **Left evaluation, scalar reduction, and linear left multiplication**:
  - `leftEval`, `scalarEval`, `leftEval_smul_one`, `scalarEval_eq_eval`, `subLeftMul`,
    `leftEval_subLeftMul`, `scalarEval_sub_left_mul`.
- **Left solvents, latent roots, and left latent vectors**:
  - `IsLeftSolvent`, `IsLatentRoot`, `isLatentRoot_iff_det_eq_zero`, `IsLeftLatentVector`,
    `IsLeftLatentVector.isLatentRoot`, `isLatentRoot_iff_exists_isLeftLatentVector`.
- **Spectral operator-norm bounds**:
  - `norm_leftEval_le_sup'`, `nonempty_norm_scalarEval_image`, `bddAbove_norm_scalarEval_image`,
    `norm_leftEval_le_sSup_Icc`, `norm_leftEval_le_sSup_of_monotone`.
- **Generalized Bézout theorem and left-eigenpair characterization**:
  - `leftSolventQuotient`, `subLeftMul_leftSolventQuotient`, `exists_factor_sub_left_solvent`,
    `isLeftSolvent_of_forall_scalarEval_eq_sub_mul`, `isLeftSolvent_iff_forall_leftEigenpair`.
- **Non-vacuity benchmark witness on `Fin 2 × Fin 2`**:
  - `exists_fin2_nondiag_leftEval_bound_and_solvent`.

## Source correspondence

- `arXiv_new.tex`, Section 2:
  - Definition 1 (Matrix polynomial and lambda-matrix, `\eqref{eq:defPhiX}`, lines 240–247):
    `leftEval`, `scalarEval`, `leftEval_smul_one`, `scalarEval_eq_eval`.
  - Section 2.1, Lemma 1 (`\label{lem:boundMP}`, lines 256–285): `norm_leftEval_le_sup'`,
    `norm_leftEval_le_sSup_Icc`, `norm_leftEval_le_sSup_of_monotone`.
  - Section 2.2, Definition 2 (Solvent and latent root/vector, lines 289–293):
    `IsLeftSolvent`, `IsLatentRoot`, `isLatentRoot_iff_det_eq_zero`, `IsLeftLatentVector`.
  - Generalized Bézout theorem (`[Gantmacher1998, Chap 4.3, Thm. 1]`, lines 294–297):
    `subLeftMul`, `scalarEval_sub_left_mul`, `leftSolventQuotient`,
    `subLeftMul_leftSolventQuotient`, `exists_factor_sub_left_solvent`,
    `isLeftSolvent_of_forall_scalarEval_eq_sub_mul`.
  - Section 2.2, Lemma 2 (`\label{prop:Bezout}`, lines 300–315):
    `isLeftSolvent_iff_forall_leftEigenpair`.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2507_10144

open MatrixPolynomial

/-! ### Left evaluation, scalar reduction, and linear left multiplication -/

section LeftEvalSemiring
variable {R : Type*} [Semiring R] {m b : ℕ}

/-- Matrix-variable left evaluation of a length-`m` matrix polynomial `Φ` at `X`,
given by $\Phi(X) = \sum_{i=0}^{m-1} X^i C_i$. -/
@[expose] def leftEval (Φ : Fin m → Matrix (Fin b) (Fin b) R) (X : Matrix (Fin b) (Fin b) R) :
    Matrix (Fin b) (Fin b) R :=
  ∑ i : Fin m, X ^ (i : ℕ) * Φ i

@[simp] theorem leftEval_fin_zero (Φ : Fin 0 → Matrix (Fin b) (Fin b) R)
    (X : Matrix (Fin b) (Fin b) R) :
    leftEval Φ X = 0 := by
  simp [leftEval]

@[simp] theorem leftEval_zero (X : Matrix (Fin b) (Fin b) R) :
    leftEval (0 : Fin m → Matrix (Fin b) (Fin b) R) X = 0 := by
  simp [leftEval]

@[simp] theorem leftEval_add (Φ Ψ : Fin m → Matrix (Fin b) (Fin b) R)
    (X : Matrix (Fin b) (Fin b) R) :
    leftEval (Φ + Ψ) X = leftEval Φ X + leftEval Ψ X := by
  simp [leftEval, mul_add, Finset.sum_add_distrib]

@[simp] theorem leftEval_mul_right (Φ : Fin m → Matrix (Fin b) (Fin b) R)
    (X A : Matrix (Fin b) (Fin b) R) :
    leftEval (fun i ↦ Φ i * A) X = leftEval Φ X * A := by
  simp [leftEval, Finset.sum_mul, mul_assoc]

/-- Scalar-variable evaluation (lambda-matrix) of a length-`m` matrix polynomial `Φ` at `lam`,
given by $\Phi(\lambda) = \sum_{i=0}^{m-1} \lambda^i C_i$. -/
@[expose] def scalarEval (Φ : Fin m → Matrix (Fin b) (Fin b) R) (lam : R) :
    Matrix (Fin b) (Fin b) R :=
  ∑ i : Fin m, lam ^ (i : ℕ) • Φ i

private lemma smul_one_pow (lam : R) (k : ℕ) :
    (lam • (1 : Matrix (Fin b) (Fin b) R)) ^ k = lam ^ k • (1 : Matrix (Fin b) (Fin b) R) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    ext r s
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      mul_ite, ite_mul, zero_mul, mul_zero]
    rw [Finset.sum_eq_single r]
    · by_cases hrs : r = s <;> simp [hrs]
    · intro t _ htr; simp [htr.symm]
    · intro hr; exact False.elim (hr (Finset.mem_univ r))

/-- Evaluating `leftEval Φ` at the scalar matrix `lam • 1` reduces to `scalarEval Φ lam`. -/
@[simp] theorem leftEval_smul_one (Φ : Fin m → Matrix (Fin b) (Fin b) R) (lam : R) :
    leftEval Φ (lam • (1 : Matrix (Fin b) (Fin b) R)) = scalarEval Φ lam := by
  unfold leftEval scalarEval
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_one_pow]
  ext r s
  simp [Matrix.mul_apply, Matrix.one_apply]

@[simp] theorem scalarEval_fin_zero (Φ : Fin 0 → Matrix (Fin b) (Fin b) R) (lam : R) :
    scalarEval Φ lam = 0 := by
  simp [scalarEval]

@[simp] theorem scalarEval_zero (lam : R) :
    scalarEval (0 : Fin m → Matrix (Fin b) (Fin b) R) lam = 0 := by
  simp [scalarEval]

@[simp] theorem scalarEval_add (Φ Ψ : Fin m → Matrix (Fin b) (Fin b) R) (lam : R) :
    scalarEval (Φ + Ψ) lam = scalarEval Φ lam + scalarEval Ψ lam := by
  simp [scalarEval, smul_add, Finset.sum_add_distrib]

@[simp] theorem scalarEval_mul_right (Φ : Fin m → Matrix (Fin b) (Fin b) R) (lam : R)
    (A : Matrix (Fin b) (Fin b) R) :
    scalarEval (fun i ↦ Φ i * A) lam = scalarEval Φ lam * A := by
  unfold scalarEval
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ext r s
  simp [Matrix.mul_apply, Finset.mul_sum, mul_assoc]

end LeftEvalSemiring

section LeftEvalCommSemiring
variable {R : Type*} [CommSemiring R] {m b : ℕ}

@[simp] theorem leftEval_smul (c : R) (Φ : Fin m → Matrix (Fin b) (Fin b) R)
    (X : Matrix (Fin b) (Fin b) R) :
    leftEval (c • Φ) X = c • leftEval Φ X := by
  unfold leftEval
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ext r s
  simp only [Pi.smul_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

@[simp] theorem scalarEval_smul (c : R) (Φ : Fin m → Matrix (Fin b) (Fin b) R) (lam : R) :
    scalarEval (c • Φ) lam = c • scalarEval Φ lam := by
  unfold scalarEval
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ext r s
  simp only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  ring

end LeftEvalCommSemiring

section LeftEvalRing
variable {R : Type*} [Ring R] {m b : ℕ}

@[simp] theorem leftEval_neg (Φ : Fin m → Matrix (Fin b) (Fin b) R)
    (X : Matrix (Fin b) (Fin b) R) :
    leftEval (-Φ) X = -leftEval Φ X := by
  simp [leftEval]

@[simp] theorem leftEval_sub (Φ Ψ : Fin m → Matrix (Fin b) (Fin b) R)
    (X : Matrix (Fin b) (Fin b) R) :
    leftEval (Φ - Ψ) X = leftEval Φ X - leftEval Ψ X := by
  simp [leftEval, mul_sub, Finset.sum_sub_distrib]

@[simp] theorem scalarEval_neg (Φ : Fin m → Matrix (Fin b) (Fin b) R) (lam : R) :
    scalarEval (-Φ) lam = -scalarEval Φ lam := by
  simp [scalarEval]

@[simp] theorem scalarEval_sub (Φ Ψ : Fin m → Matrix (Fin b) (Fin b) R) (lam : R) :
    scalarEval (Φ - Ψ) lam = scalarEval Φ lam - scalarEval Ψ lam := by
  simp [scalarEval, smul_sub]

/-- Coefficient tuple of `(X - B₀) * Q(X)` (for `X` commuting with `B₀`), sending a length-`m`
tuple `Q` to a length-`m + 1` tuple with `k`-th coefficient `Q_{k-1} - B₀ * Q_k`. -/
def subLeftMul (B₀ : Matrix (Fin b) (Fin b) R)
    (Q : Fin m → Matrix (Fin b) (Fin b) R) :
    Fin (m + 1) → Matrix (Fin b) (Fin b) R :=
  fun (k : Fin (m + 1)) ↦
    (if hk : 0 < k.1 then Q ⟨k.1 - 1, by omega⟩ else 0) -
      (if hkm : k.1 < m then B₀ * Q ⟨k.1, hkm⟩ else 0)

/-- Entrywise evaluation of `subLeftMul B₀ Q` at index `k`. -/
theorem subLeftMul_apply (B₀ : Matrix (Fin b) (Fin b) R)
    (Q : Fin m → Matrix (Fin b) (Fin b) R) (k : Fin (m + 1)) :
    subLeftMul B₀ Q k =
      (if hk : 0 < k.1 then Q ⟨k.1 - 1, by omega⟩ else 0) -
        (if hkm : k.1 < m then B₀ * Q ⟨k.1, hkm⟩ else 0) := by rfl

@[simp] theorem subLeftMul_fin_zero (B₀ : Matrix (Fin b) (Fin b) R)
    (Q : Fin 0 → Matrix (Fin b) (Fin b) R) :
    subLeftMul B₀ Q = 0 := by
  funext k
  simp [subLeftMul_apply]

/-- When `X` commutes with `B₀`, `(X - B₀) * leftEval Q X = leftEval (subLeftMul B₀ Q) X`. -/
theorem leftEval_subLeftMul_of_commute (B₀ : Matrix (Fin b) (Fin b) R)
    (Q : Fin m → Matrix (Fin b) (Fin b) R) {X : Matrix (Fin b) (Fin b) R}
    (hcomm : Commute X B₀) :
    (X - B₀) * leftEval Q X = leftEval (subLeftMul B₀ Q) X := by
  unfold leftEval
  have hL : (X - B₀) * ∑ i : Fin m, X ^ (i : ℕ) * Q i =
      ∑ i : Fin m, X ^ ((i : ℕ) + 1) * Q i -
        ∑ i : Fin m, X ^ (i : ℕ) * (B₀ * Q i) := by
    rw [sub_mul, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_assoc, ← pow_succ']
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_assoc, (hcomm.symm.pow_right (i : ℕ)).eq, mul_assoc]
  have hR1 : ∑ k : Fin (m + 1),
      X ^ (k : ℕ) * (if hk : 0 < k.1 then Q ⟨k.1 - 1, by omega⟩ else 0) =
      ∑ i : Fin m, X ^ ((i : ℕ) + 1) * Q i := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, mul_zero, zero_add,
      Fin.val_succ, Nat.add_pos_right, Nat.zero_lt_one, Nat.add_sub_cancel, Fin.eta]
  have hR2 : ∑ k : Fin (m + 1),
      X ^ (k : ℕ) * (if hkm : k.1 < m then B₀ * Q ⟨k.1, hkm⟩ else 0) =
      ∑ i : Fin m, X ^ (i : ℕ) * (B₀ * Q i) := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.eta, Fin.val_last,
      lt_self_iff_false, mul_zero, add_zero]
  calc
    (X - B₀) * ∑ i : Fin m, X ^ (i : ℕ) * Q i
        = ∑ i : Fin m, X ^ ((i : ℕ) + 1) * Q i - ∑ i : Fin m, X ^ (i : ℕ) * (B₀ * Q i) := hL
    _ = ∑ k : Fin (m + 1),
          X ^ (k : ℕ) * (if hk : 0 < k.1 then Q ⟨k.1 - 1, by omega⟩ else 0) -
        ∑ k : Fin (m + 1),
          X ^ (k : ℕ) * (if hkm : k.1 < m then B₀ * Q ⟨k.1, hkm⟩ else 0) := by
          rw [hR1, hR2]
    _ = ∑ k : Fin (m + 1), X ^ (k : ℕ) * subLeftMul B₀ Q k := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [subLeftMul_apply, mul_sub]

/-- Every matrix polynomial of the form `subLeftMul B₀ Q` has `B₀` as a left solvent. -/
@[simp] theorem leftEval_subLeftMul (B₀ : Matrix (Fin b) (Fin b) R)
    (Q : Fin m → Matrix (Fin b) (Fin b) R) :
    leftEval (subLeftMul B₀ Q) B₀ = 0 := by
  have h := leftEval_subLeftMul_of_commute B₀ Q (Commute.refl B₀)
  simpa using h.symm

end LeftEvalRing

section LeftEvalCommRing
variable {R : Type*} [CommRing R] {m d b : ℕ}

/-- On length `d + 1` over a commutative ring, `scalarEval` coincides with
`MatrixPolynomial.eval`. -/
theorem scalarEval_eq_eval (Φ : Fin (d + 1) → Matrix (Fin b) (Fin b) R) (lam : R) :
    scalarEval Φ lam = eval Φ lam := by
  unfold scalarEval
  rw [eval_def]

/-- Left multiplication by `(lam • 1 - B₀)` on `scalarEval Q lam` equals
`scalarEval (subLeftMul B₀ Q) lam`. -/
theorem scalarEval_sub_left_mul (B₀ : Matrix (Fin b) (Fin b) R)
    (Q : Fin m → Matrix (Fin b) (Fin b) R) (lam : R) :
    (lam • (1 : Matrix (Fin b) (Fin b) R) - B₀) * scalarEval Q lam =
      scalarEval (subLeftMul B₀ Q) lam := by
  have hcomm : Commute (lam • (1 : Matrix (Fin b) (Fin b) R)) B₀ := by
    ext r s
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      ite_mul, zero_mul, mul_ite, mul_zero]
    rw [Finset.sum_eq_single r, Finset.sum_eq_single s]
    · simp [mul_comm]
    · intro k _ hks; simp [hks]
    · intro hs; exact False.elim (hs (Finset.mem_univ s))
    · intro k _ hkr; simp [hkr.symm]
    · intro hr; exact False.elim (hr (Finset.mem_univ r))
  rw [← leftEval_smul_one, ← leftEval_smul_one]
  exact leftEval_subLeftMul_of_commute B₀ Q hcomm

end LeftEvalCommRing

/-! ### Left solvents, latent roots, and left latent vectors (Definition 2) -/

section SolventAndLatent
variable {R : Type*} [Semiring R] {m b : ℕ}

/-- A matrix `B` is a left solvent of `Φ` if `leftEval Φ B = 0`. -/
def IsLeftSolvent (Φ : Fin m → Matrix (Fin b) (Fin b) R)
    (B : Matrix (Fin b) (Fin b) R) : Prop :=
  leftEval Φ B = 0

@[simp, grind =] theorem isLeftSolvent_iff (Φ : Fin m → Matrix (Fin b) (Fin b) R)
    (B : Matrix (Fin b) (Fin b) R) :
    IsLeftSolvent Φ B ↔ leftEval Φ B = 0 := Iff.rfl

/-- A scalar `lam` is a latent root of `Φ` if `scalarEval Φ lam` is not a unit. -/
def IsLatentRoot (Φ : Fin m → Matrix (Fin b) (Fin b) R) (lam : R) : Prop :=
  ¬ IsUnit (scalarEval Φ lam)

@[simp, grind =] theorem isLatentRoot_iff (Φ : Fin m → Matrix (Fin b) (Fin b) R) (lam : R) :
    IsLatentRoot Φ lam ↔ ¬ IsUnit (scalarEval Φ lam) := Iff.rfl

/-- A vector `ω` is a left latent vector of `Φ` at `lam` if `ω ≠ 0` and
`ω ᵥ* scalarEval Φ lam = 0`. -/
def IsLeftLatentVector (Φ : Fin m → Matrix (Fin b) (Fin b) R) (lam : R)
    (ω : Fin b → R) : Prop :=
  ω ≠ 0 ∧ ω ᵥ* scalarEval Φ lam = 0

/-- Characterization of `IsLeftLatentVector` via nonvanishing and row annihilation. -/
@[grind =] theorem isLeftLatentVector_iff (Φ : Fin m → Matrix (Fin b) (Fin b) R)
    (lam : R) (ω : Fin b → R) :
    IsLeftLatentVector Φ lam ω ↔ ω ≠ 0 ∧ ω ᵥ* scalarEval Φ lam = 0 := Iff.rfl

/-- Any scalar `lam` admitting a left latent vector of `Φ` is a latent root of `Φ`. -/
theorem IsLeftLatentVector.isLatentRoot {Φ : Fin m → Matrix (Fin b) (Fin b) R} {lam : R}
    {ω : Fin b → R} (hω : IsLeftLatentVector Φ lam ω) :
    IsLatentRoot Φ lam := by
  rw [isLeftLatentVector_iff] at hω
  rw [isLatentRoot_iff]
  rintro ⟨u, hu⟩
  apply hω.1
  have hmul : (ω ᵥ* (u : Matrix (Fin b) (Fin b) R)) ᵥ* (↑u⁻¹ : Matrix (Fin b) (Fin b) R) = 0 := by
    rw [hu, hω.2, Matrix.zero_vecMul]
  rwa [Matrix.vecMul_vecMul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
    Matrix.vecMul_one] at hmul

end SolventAndLatent

section LatentField
variable {K : Type*} [Field K] {m b : ℕ}

/-- Over a field `K`, `lam` is a latent root of `Φ` if and only if
`(scalarEval Φ lam).det = 0`. -/
theorem isLatentRoot_iff_det_eq_zero (Φ : Fin m → Matrix (Fin b) (Fin b) K) (lam : K) :
    IsLatentRoot Φ lam ↔ (scalarEval Φ lam).det = 0 := by
  rw [isLatentRoot_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]

/-- Over a field `K`, `lam` is a latent root of `Φ` if and only if there exists a left
latent vector `ω` at `lam`. -/
theorem isLatentRoot_iff_exists_isLeftLatentVector (Φ : Fin m → Matrix (Fin b) (Fin b) K)
    (lam : K) :
    IsLatentRoot Φ lam ↔ ∃ ω : Fin b → K, IsLeftLatentVector Φ lam ω := by
  constructor
  · intro h
    rw [isLatentRoot_iff_det_eq_zero, ← Matrix.det_transpose] at h
    obtain ⟨ω, hω0, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    refine ⟨ω, (isLeftLatentVector_iff Φ lam ω).mpr ⟨hω0, ?_⟩⟩
    rwa [← Matrix.mulVec_transpose]
  · rintro ⟨ω, hω⟩
    exact hω.isLatentRoot

end LatentField

/-! ### Upper bound on `‖leftEval Φ B₀‖` (Lemma 1) -/

section SpectralBound
variable {m b : ℕ}

private lemma sim_pow {R : Type*} [CommRing R] {B₀ Ω₀ D : Matrix (Fin b) (Fin b) R}
    (hΩ : IsUnit Ω₀) (hB₀ : B₀ = Ω₀⁻¹ * D * Ω₀) (k : ℕ) :
    B₀ ^ k = Ω₀⁻¹ * D ^ k * Ω₀ := by
  have hdet : IsUnit Ω₀.det := (Matrix.isUnit_iff_isUnit_det Ω₀).mp hΩ
  induction k with
  | zero =>
    simp [Matrix.nonsing_inv_mul Ω₀ hdet]
  | succ k ih =>
    calc
      B₀ ^ (k + 1) = B₀ ^ k * B₀ := pow_succ B₀ k
      _ = (Ω₀⁻¹ * D ^ k * Ω₀) * (Ω₀⁻¹ * D * Ω₀) := by rw [ih, hB₀]
      _ = Ω₀⁻¹ * D ^ k * (Ω₀ * Ω₀⁻¹) * D * Ω₀ := by simp only [mul_assoc]
      _ = Ω₀⁻¹ * (D ^ k * D) * Ω₀ := by
          rw [Matrix.mul_nonsing_inv Ω₀ hdet, mul_one]; simp only [mul_assoc]
      _ = Ω₀⁻¹ * D ^ (k + 1) * Ω₀ := by rw [← pow_succ]

private lemma leftEval_conj_diagonal {R : Type*} [CommRing R]
    (Φ : Fin m → Matrix (Fin b) (Fin b) R)
    {B₀ Ω₀ : Matrix (Fin b) (Fin b) R} {lam₀ : Fin b → R}
    (hΩ : IsUnit Ω₀) (hB₀ : B₀ = Ω₀⁻¹ * Matrix.diagonal lam₀ * Ω₀) :
    leftEval Φ B₀ =
      Ω₀⁻¹ * ∑ i : Fin m, Matrix.diagonal (fun j ↦ lam₀ j ^ (i : ℕ)) * (Ω₀ * Φ i) := by
  unfold leftEval
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sim_pow hΩ hB₀ (i : ℕ), Matrix.diagonal_pow]
  simp only [mul_assoc]
  rfl

private lemma l2OpNorm_leftEval_le_of_bound (Φ : Fin m → Matrix (Fin b) (Fin b) ℝ)
    {B₀ Ω₀ : Matrix (Fin b) (Fin b) ℝ} {lam₀ : Fin b → ℝ}
    (hΩ : IsUnit Ω₀) (hB₀ : B₀ = Ω₀⁻¹ * Matrix.diagonal lam₀ * Ω₀)
    {S : ℝ} (hS0 : 0 ≤ S) (hS : ∀ j : Fin b, ‖scalarEval Φ (lam₀ j)‖ ≤ S) :
    ‖leftEval Φ B₀‖ ≤ Real.sqrt b * ‖Ω₀⁻¹‖ * ‖Ω₀‖ * S := by
  have hM0 : 0 ≤ Real.sqrt b * ‖Ω₀⁻¹‖ * ‖Ω₀‖ * S := by positivity
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound
    (Matrix.toEuclideanCLM (n := Fin b) (𝕜 := ℝ) (leftEval Φ B₀)) hM0 fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM0 (norm_nonneg x))).mp ?_
  set D : Matrix (Fin b) (Fin b) ℝ :=
    ∑ i : Fin m, Matrix.diagonal (fun j ↦ lam₀ j ^ (i : ℕ)) * (Ω₀ * Φ i)
  have hfac : leftEval Φ B₀ = Ω₀⁻¹ * D := leftEval_conj_diagonal Φ hΩ hB₀
  set y : EuclideanSpace ℝ (Fin b) := Matrix.toEuclideanCLM (n := Fin b) (𝕜 := ℝ) D x
  have hmul : Matrix.toEuclideanCLM (n := Fin b) (𝕜 := ℝ) (leftEval Φ B₀) x =
      Matrix.toEuclideanCLM (n := Fin b) (𝕜 := ℝ) (Ω₀⁻¹) y := by
    rw [hfac, map_mul]; rfl
  have hstep1 : ‖Matrix.toEuclideanCLM (n := Fin b) (𝕜 := ℝ) (leftEval Φ B₀) x‖ ^ 2 ≤
      ‖Ω₀⁻¹‖ ^ 2 * ‖y‖ ^ 2 := by
    rw [hmul, ← mul_pow]
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg y))).mpr ?_
    simpa [Matrix.cstar_norm_def] using
      (Matrix.toEuclideanCLM (n := Fin b) (𝕜 := ℝ) (Ω₀⁻¹)).le_opNorm y
  have hy_coord (j : Fin b) :
      y.ofLp j =
        (Matrix.toEuclideanCLM (n := Fin b) (𝕜 := ℝ) (Ω₀ * scalarEval Φ (lam₀ j)) x).ofLp j := by
    simp only [y, Matrix.ofLp_toEuclideanCLM, D, Matrix.sum_mulVec, Finset.sum_apply,
      scalarEval, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, Matrix.mul_smul, Matrix.smul_mulVec,
      Pi.smul_apply, smul_eq_mul]
  have hy_sq (j : Fin b) : (y.ofLp j) ^ 2 ≤ (‖Ω₀‖ * S * ‖x‖) ^ 2 := by
    rw [hy_coord j]
    set z : EuclideanSpace ℝ (Fin b) :=
      Matrix.toEuclideanCLM (n := Fin b) (𝕜 := ℝ) (Ω₀ * scalarEval Φ (lam₀ j)) x
    have hcoord_le : (z.ofLp j) ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine (Finset.single_le_sum (f := fun k : Fin b ↦ ‖z.ofLp k‖ ^ 2)
        (fun k _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans_eq' ?_
      simp [Real.norm_eq_abs, sq_abs]
    have hz_le : ‖z‖ ≤ ‖Ω₀‖ * S * ‖x‖ := by
      calc
        ‖z‖ ≤ ‖Ω₀ * scalarEval Φ (lam₀ j)‖ * ‖x‖ := by
              simpa [Matrix.cstar_norm_def, z] using
                (Matrix.toEuclideanCLM (n := Fin b) (𝕜 := ℝ)
                  (Ω₀ * scalarEval Φ (lam₀ j))).le_opNorm x
        _ ≤ (‖Ω₀‖ * ‖scalarEval Φ (lam₀ j)‖) * ‖x‖ :=
              mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg x)
        _ ≤ (‖Ω₀‖ * S) * ‖x‖ := by
              gcongr
              exact hS j
        _ = ‖Ω₀‖ * S * ‖x‖ := by ring
    exact hcoord_le.trans ((sq_le_sq₀ (norm_nonneg z) (by positivity)).mpr hz_le)
  have hy_norm_sq : ‖y‖ ^ 2 ≤ (b : ℝ) * (‖Ω₀‖ * S * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      ∑ j : Fin b, ‖y.ofLp j‖ ^ 2
          = ∑ j : Fin b, (y.ofLp j) ^ 2 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp [Real.norm_eq_abs, sq_abs]
      _ ≤ ∑ _j : Fin b, (‖Ω₀‖ * S * ‖x‖) ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ hy_sq j
      _ = (b : ℝ) * (‖Ω₀‖ * S * ‖x‖) ^ 2 := by simp
  calc
    ‖Matrix.toEuclideanCLM (n := Fin b) (𝕜 := ℝ) (leftEval Φ B₀) x‖ ^ 2
        ≤ ‖Ω₀⁻¹‖ ^ 2 * ‖y‖ ^ 2 := hstep1
    _ ≤ ‖Ω₀⁻¹‖ ^ 2 * ((b : ℝ) * (‖Ω₀‖ * S * ‖x‖) ^ 2) :=
          mul_le_mul_of_nonneg_left hy_norm_sq (sq_nonneg _)
    _ = (Real.sqrt b * ‖Ω₀⁻¹‖ * ‖Ω₀‖ * S * ‖x‖) ^ 2 := by
          simp only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg b)]
          ring

/-- **Discrete-spectrum spectral norm bound**: if `1 ≤ b`, `IsUnit Ω₀`, and
`B₀ = Ω₀⁻¹ * Matrix.diagonal lam₀ * Ω₀`, then
`‖leftEval Φ B₀‖ ≤ √b * ‖Ω₀⁻¹‖ * ‖Ω₀‖ * sup'_j ‖scalarEval Φ (lam₀ j)‖`. -/
theorem norm_leftEval_le_sup' (hb : 1 ≤ b) (Φ : Fin m → Matrix (Fin b) (Fin b) ℝ)
    {B₀ Ω₀ : Matrix (Fin b) (Fin b) ℝ} {lam₀ : Fin b → ℝ}
    (hΩ : IsUnit Ω₀) (hB₀ : B₀ = Ω₀⁻¹ * Matrix.diagonal lam₀ * Ω₀) :
    ‖leftEval Φ B₀‖ ≤
      Real.sqrt b * ‖Ω₀⁻¹‖ * ‖Ω₀‖ *
        Finset.univ.sup' ⟨⟨0, hb⟩, Finset.mem_univ _⟩ (fun j : Fin b ↦ ‖scalarEval Φ (lam₀ j)‖) :=
  l2OpNorm_leftEval_le_of_bound Φ hΩ hB₀
    (le_trans (norm_nonneg _)
      (Finset.le_sup' (fun j : Fin b ↦ ‖scalarEval Φ (lam₀ j)‖) (Finset.mem_univ ⟨0, hb⟩)))
    fun j ↦ Finset.le_sup' (fun k : Fin b ↦ ‖scalarEval Φ (lam₀ k)‖) (Finset.mem_univ j)

/-- Continuity of the lambda-matrix evaluation map `lam ↦ scalarEval Φ lam`. -/
theorem continuous_scalarEval (Φ : Fin m → Matrix (Fin b) (Fin b) ℝ) :
    Continuous (scalarEval Φ) := by
  have hfun : scalarEval Φ = fun lam ↦ ∑ i : Fin m, lam ^ (i : ℕ) • Φ i := rfl
  rw [hfun]
  fun_prop

/-- Continuity of `lam ↦ ‖scalarEval Φ lam‖` under the Euclidean operator norm. -/
theorem continuous_norm_scalarEval (Φ : Fin m → Matrix (Fin b) (Fin b) ℝ) :
    Continuous (fun lam ↦ ‖scalarEval Φ lam‖) :=
  continuous_norm.comp (continuous_scalarEval Φ)

/-- Nonemptiness of the image of `Set.Icc lmin lmax` under `lam ↦ ‖scalarEval Φ lam‖`
when `lmin ≤ lmax`. -/
theorem nonempty_norm_scalarEval_image (Φ : Fin m → Matrix (Fin b) (Fin b) ℝ)
    {lmin lmax : ℝ} (hl : lmin ≤ lmax) :
    ((fun lam ↦ ‖scalarEval Φ lam‖) '' Set.Icc lmin lmax).Nonempty :=
  ⟨‖scalarEval Φ lmin‖, lmin, ⟨le_rfl, hl⟩, rfl⟩

/-- Upper boundedness of the image of `Set.Icc lmin lmax` under `lam ↦ ‖scalarEval Φ lam‖`. -/
theorem bddAbove_norm_scalarEval_image (Φ : Fin m → Matrix (Fin b) (Fin b) ℝ)
    (lmin lmax : ℝ) :
    BddAbove ((fun lam ↦ ‖scalarEval Φ lam‖) '' Set.Icc lmin lmax) :=
  (isCompact_Icc.image (continuous_norm_scalarEval Φ)).bddAbove

/-- **Interval spectral norm bound**: if `1 ≤ b`, `IsUnit Ω₀`,
`B₀ = Ω₀⁻¹ * Matrix.diagonal lam₀ * Ω₀`, and `∀ j, lam₀ j ∈ Set.Icc lmin lmax`, then
`‖leftEval Φ B₀‖ ≤ √b * ‖Ω₀⁻¹‖ * ‖Ω₀‖ * sSup ((fun lam ↦ ‖scalarEval Φ lam‖) '' Icc lmin lmax)`. -/
theorem norm_leftEval_le_sSup_Icc (hb : 1 ≤ b) (Φ : Fin m → Matrix (Fin b) (Fin b) ℝ)
    {B₀ Ω₀ : Matrix (Fin b) (Fin b) ℝ} {lam₀ : Fin b → ℝ} {lmin lmax : ℝ}
    (hΩ : IsUnit Ω₀) (hB₀ : B₀ = Ω₀⁻¹ * Matrix.diagonal lam₀ * Ω₀)
    (hlam : ∀ j : Fin b, lmin ≤ lam₀ j ∧ lam₀ j ≤ lmax) :
    ‖leftEval Φ B₀‖ ≤
      Real.sqrt b * ‖Ω₀⁻¹‖ * ‖Ω₀‖ *
        sSup ((fun lam ↦ ‖scalarEval Φ lam‖) '' Set.Icc lmin lmax) := by
  have hl : lmin ≤ lmax := (hlam ⟨0, hb⟩).1.trans (hlam ⟨0, hb⟩).2
  have hbdd : BddAbove ((fun lam ↦ ‖scalarEval Φ lam‖) '' Set.Icc lmin lmax) :=
    bddAbove_norm_scalarEval_image Φ lmin lmax
  have hS0 : 0 ≤ sSup ((fun lam ↦ ‖scalarEval Φ lam‖) '' Set.Icc lmin lmax) :=
    (norm_nonneg (scalarEval Φ lmin)).trans (le_csSup hbdd ⟨lmin, ⟨le_rfl, hl⟩, rfl⟩)
  refine l2OpNorm_leftEval_le_of_bound Φ hΩ hB₀ hS0 fun j ↦ ?_
  exact le_csSup hbdd ⟨lam₀ j, hlam j, rfl⟩

/-- **Monotone-spectrum interval spectral norm bound**: if `1 ≤ b`, `IsUnit Ω₀`,
`B₀ = Ω₀⁻¹ * Matrix.diagonal lam₀ * Ω₀`, and `Monotone lam₀`, then `‖leftEval Φ B₀‖` is bounded by
`√b * ‖Ω₀⁻¹‖ * ‖Ω₀‖ * sSup ((fun lam ↦ ‖scalarEval Φ lam‖) '' Icc (lam₀ 0) (lam₀ (b - 1)))`. -/
theorem norm_leftEval_le_sSup_of_monotone (hb : 1 ≤ b) (Φ : Fin m → Matrix (Fin b) (Fin b) ℝ)
    {B₀ Ω₀ : Matrix (Fin b) (Fin b) ℝ} {lam₀ : Fin b → ℝ}
    (hΩ : IsUnit Ω₀) (hB₀ : B₀ = Ω₀⁻¹ * Matrix.diagonal lam₀ * Ω₀) (hmono : Monotone lam₀) :
    ‖leftEval Φ B₀‖ ≤
      Real.sqrt b * ‖Ω₀⁻¹‖ * ‖Ω₀‖ *
        sSup ((fun lam ↦ ‖scalarEval Φ lam‖) ''
          Set.Icc (lam₀ ⟨0, hb⟩) (lam₀ ⟨b - 1, Nat.sub_lt hb Nat.one_pos⟩)) :=
  norm_leftEval_le_sSup_Icc hb Φ hΩ hB₀ fun j ↦
    ⟨hmono (Fin.le_def.mpr (Nat.zero_le (j : ℕ))),
      hmono (Fin.le_def.mpr (Nat.le_sub_one_of_lt j.isLt))⟩

end SpectralBound

/-! ### Generalized Bézout theorem (`[Gantmacher1998, Chap 4.3, Thm. 1]`) -/

section GeneralizedBezoutRing
variable {R : Type*} [Ring R] {d b : ℕ}

/-- Explicit quotient polynomial `Q : Fin d → Matrix (Fin b) (Fin b) R` associated to a
left solvent `B₀` of `Φ : Fin (d + 1) → Matrix (Fin b) (Fin b) R`, defined by backward Horner
accumulation $Q_j = \sum_{t=0}^{d - 1 - j} B_0^t \Phi_{j + 1 + t}$. -/
def leftSolventQuotient (Φ : Fin (d + 1) → Matrix (Fin b) (Fin b) R)
    (B₀ : Matrix (Fin b) (Fin b) R) :
    Fin d → Matrix (Fin b) (Fin b) R :=
  fun (j : Fin d) ↦
    ∑ t : Fin (d - j.1), B₀ ^ (t : ℕ) * Φ ⟨j.1 + 1 + (t : ℕ), by omega⟩

private lemma leftSolventQuotient_succ_step (Φ : Fin (d + 1) → Matrix (Fin b) (Fin b) R)
    (B₀ : Matrix (Fin b) (Fin b) R) (j : Fin d) (hj : j.1 + 1 < d) :
    leftSolventQuotient Φ B₀ j - B₀ * leftSolventQuotient Φ B₀ ⟨j.1 + 1, hj⟩ =
      Φ ⟨j.1 + 1, by omega⟩ := by
  have hlen : (d - (j.1 + 1)) + 1 = d - j.1 := by omega
  let e : Fin ((d - (j.1 + 1)) + 1) ≃ Fin (d - j.1) := finCongr hlen
  have hQ : leftSolventQuotient Φ B₀ j =
      Φ ⟨j.1 + 1, by omega⟩ + B₀ * leftSolventQuotient Φ B₀ ⟨j.1 + 1, hj⟩ := by
    conv_lhs => dsimp only [leftSolventQuotient]
    rw [← Equiv.sum_comp e, Fin.sum_univ_succ]
    congr 1
    · have h0 : (e 0 : ℕ) = 0 := by simp [e]
      have hidx : (⟨j.1 + 1 + (e 0 : ℕ), by omega⟩ : Fin (d + 1)) = ⟨j.1 + 1, by omega⟩ :=
        Fin.ext (by simp [h0])
      rw [hidx, h0, pow_zero, one_mul]
    · dsimp only [leftSolventQuotient]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hpow : (e t.succ : ℕ) = (t : ℕ) + 1 := by simp [e]
      have hidx : (⟨j.1 + 1 + (e t.succ : ℕ), by omega⟩ : Fin (d + 1)) =
          ⟨j.1 + 1 + 1 + (t : ℕ), by omega⟩ := Fin.ext (by simp [hpow]; omega)
      rw [hidx, hpow, pow_succ', mul_assoc]
  rw [hQ, add_sub_cancel_right]

/-- If `leftEval Φ B₀ = 0` over an arbitrary ring `R`, then
`subLeftMul B₀ (leftSolventQuotient Φ B₀) = Φ`. -/
theorem subLeftMul_leftSolventQuotient (Φ : Fin (d + 1) → Matrix (Fin b) (Fin b) R)
    (B₀ : Matrix (Fin b) (Fin b) R) (hsol : leftEval Φ B₀ = 0) :
    subLeftMul B₀ (leftSolventQuotient Φ B₀) = Φ := by
  funext k
  rcases Nat.eq_zero_or_pos (k : ℕ) with hk0 | hkpos
  · have hk_eq : k = 0 := Fin.ext hk0
    subst hk_eq
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · have h0 : Φ 0 = 0 := by simpa [leftEval] using hsol
      simp [subLeftMul_apply, h0]
    · have h0 : Φ 0 + B₀ * leftSolventQuotient Φ B₀ ⟨0, hd⟩ = 0 := by
        dsimp only [leftEval] at hsol
        rw [Fin.sum_univ_succ] at hsol
        dsimp only [leftSolventQuotient]
        rw [Finset.mul_sum]
        have hsum : ∑ t : Fin (d - 0), B₀ * (B₀ ^ (t : ℕ) * Φ ⟨0 + 1 + (t : ℕ), by omega⟩) =
            ∑ x : Fin d, B₀ ^ (x.succ : ℕ) * Φ x.succ := by
          let e : Fin d ≃ Fin (d - 0) := finCongr (Nat.sub_zero d).symm
          rw [← Equiv.sum_comp e]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          have he : (e x : ℕ) = (x : ℕ) := by simp [e]
          have hpow : B₀ * B₀ ^ (e x : ℕ) = B₀ ^ (x.succ : ℕ) := by
            rw [← pow_succ', he, Fin.val_succ]
          have hidx : (⟨0 + 1 + (e x : ℕ), by omega⟩ : Fin (d + 1)) = x.succ :=
            Fin.ext (by simp [he, add_comm])
          rw [← mul_assoc, hpow, hidx]
        simpa [hsum] using hsol
      have hsub : subLeftMul B₀ (leftSolventQuotient Φ B₀) 0 =
          -(B₀ * leftSolventQuotient Φ B₀ ⟨0, hd⟩) := by
        simp [subLeftMul_apply, hd]
      rw [hsub]
      symm
      rw [eq_neg_iff_add_eq_zero]
      exact h0
  · by_cases hkd : (k : ℕ) < d
    · have hlt : (k : ℕ) - 1 < d := by omega
      have hk1 : ((⟨(k : ℕ) - 1, hlt⟩ : Fin d) : ℕ) + 1 < d := by simp; omega
      have hstep := leftSolventQuotient_succ_step Φ B₀ ⟨(k : ℕ) - 1, hlt⟩ hk1
      have hk_eq : (⟨(k : ℕ) - 1 + 1, by omega⟩ : Fin (d + 1)) = k := Fin.ext (by simp; omega)
      have harg_eq : (⟨(k : ℕ) - 1 + 1, hk1⟩ : Fin d) = ⟨(k : ℕ), hkd⟩ :=
        Fin.ext (by simp; omega)
      rw [hk_eq, harg_eq] at hstep
      simpa [subLeftMul_apply, hkpos, hkd] using hstep
    · have hkd_eq : (k : ℕ) = d := by omega
      have hlt : (k : ℕ) - 1 < d := by omega
      have hlast : leftSolventQuotient Φ B₀ ⟨(k : ℕ) - 1, hlt⟩ = Φ k := by
        dsimp only [leftSolventQuotient]
        have h1 : 1 = d - ((k : ℕ) - 1) := by omega
        let e : Fin 1 ≃ Fin (d - ((k : ℕ) - 1)) := finCongr h1
        rw [← Equiv.sum_comp e, Fin.sum_univ_one]
        simp only [e, finCongr_apply, Fin.val_zero, Fin.val_cast, pow_zero, one_mul]
        congr 1
        exact Fin.ext (by simp; omega)
      simpa [subLeftMul_apply, hkpos, hkd] using hlast

end GeneralizedBezoutRing

section GeneralizedBezoutCommRing
variable {R : Type*} [CommRing R] {d b : ℕ}

/-- **Generalized Bézout theorem**: if `B₀` is a left solvent of `Φ` (`leftEval Φ B₀ = 0`), then
there exists `Q : Fin d → Matrix (Fin b) (Fin b) R` such that `Φ = subLeftMul B₀ Q` and
`scalarEval Φ lam = (lam • 1 - B₀) * scalarEval Q lam` for every `lam : R`. -/
theorem exists_factor_sub_left_solvent (Φ : Fin (d + 1) → Matrix (Fin b) (Fin b) R)
    (B₀ : Matrix (Fin b) (Fin b) R) (hsol : leftEval Φ B₀ = 0) :
    ∃ Q : Fin d → Matrix (Fin b) (Fin b) R,
      Φ = subLeftMul B₀ Q ∧
        ∀ lam : R,
          scalarEval Φ lam = (lam • (1 : Matrix (Fin b) (Fin b) R) - B₀) * scalarEval Q lam := by
  refine ⟨leftSolventQuotient Φ B₀, (subLeftMul_leftSolventQuotient Φ B₀ hsol).symm, fun lam ↦ ?_⟩
  conv_lhs => rw [← subLeftMul_leftSolventQuotient Φ B₀ hsol]
  exact (scalarEval_sub_left_mul B₀ (leftSolventQuotient Φ B₀) lam).symm

end GeneralizedBezoutCommRing

section GeneralizedBezoutConverse
open scoped Polynomial

/-- If a matrix polynomial over an infinite domain vanishes identically under `scalarEval`, then
all of its matrix coefficients vanish. -/
theorem eq_zero_of_forall_scalarEval_eq_zero {R : Type*} [CommRing R] [IsDomain R] [Infinite R]
    {m b : ℕ} (Ψ : Fin m → Matrix (Fin b) (Fin b) R) (h : ∀ lam : R, scalarEval Ψ lam = 0) :
    Ψ = 0 := by
  funext k
  ext r s
  let p : R[X] := ∑ i : Fin m, Polynomial.C (Ψ i r s) * Polynomial.X ^ (i : ℕ)
  have hp_eval : ∀ lam : R, p.eval lam = 0 := by
    intro lam
    have hlam := congr_fun (congr_fun (h lam) r) s
    change (Polynomial.evalRingHom lam) p = 0
    simp only [p, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom,
      Polynomial.eval_C, Polynomial.eval_X]
    simpa [scalarEval, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_comm] using hlam
  have hp0 : p = 0 := Polynomial.zero_of_eval_zero p hp_eval
  have hcoeff := congr_arg (fun q : R[X] ↦ q.coeff (k : ℕ)) hp0
  have hcoeff_eq : p.coeff (k : ℕ) = Ψ k r s := by
    simp only [p, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hik
      have hne : (i : ℕ) ≠ (k : ℕ) := fun hval ↦ hik (Fin.ext hval)
      simp [hne.symm]
    · intro hkmem
      exact False.elim (hkmem (Finset.mem_univ k))
  rw [hcoeff_eq] at hcoeff
  simpa using hcoeff

/-- **Converse to Generalized Bézout over `ℝ`**: if `Φ` and `Q` satisfy
`scalarEval Φ lam = (lam • 1 - B₀) * scalarEval Q lam` for all `lam : ℝ`, then
`Φ = subLeftMul B₀ Q` and `leftEval Φ B₀ = 0`. -/
theorem isLeftSolvent_of_forall_scalarEval_eq_sub_mul {d b : ℕ}
    (Φ : Fin (d + 1) → Matrix (Fin b) (Fin b) ℝ) (B₀ : Matrix (Fin b) (Fin b) ℝ)
    (Q : Fin d → Matrix (Fin b) (Fin b) ℝ)
    (h : ∀ lam : ℝ,
      scalarEval Φ lam = (lam • (1 : Matrix (Fin b) (Fin b) ℝ) - B₀) * scalarEval Q lam) :
    Φ = subLeftMul B₀ Q ∧ leftEval Φ B₀ = 0 := by
  have hdiff : ∀ lam : ℝ, scalarEval (Φ - subLeftMul B₀ Q) lam = 0 := by
    intro lam
    rw [scalarEval_sub, h lam, scalarEval_sub_left_mul, sub_self]
  have hΦ : Φ = subLeftMul B₀ Q :=
    sub_eq_zero.mp (eq_zero_of_forall_scalarEval_eq_zero (Φ - subLeftMul B₀ Q) hdiff)
  refine ⟨hΦ, ?_⟩
  rw [hΦ, leftEval_subLeftMul]

end GeneralizedBezoutConverse

/-! ### Left-eigenpair characterization of left solvents (Lemma 2) -/

section LeftEigenpairCharacterization
variable {m b : ℕ}

private lemma vecMul_pow_of_vecMul_eq_smul {R : Type*} [CommRing R]
    {B : Matrix (Fin b) (Fin b) R} {lam : R} {ω : Fin b → R}
    (hω : ω ᵥ* B = lam • ω) (k : ℕ) :
    ω ᵥ* B ^ k = lam ^ k • ω := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Matrix.vecMul_vecMul, ih, Matrix.smul_vecMul, hω, smul_smul, pow_succ]

/-- **Left-eigenpair characterization of left solvents**: if `IsUnit Ω₀` and
`B₀ = Ω₀⁻¹ * Matrix.diagonal lam₀ * Ω₀`, then `B₀` is a left solvent of `Φ` if and only if
`ω ᵥ* scalarEval Φ lam = 0` for every left eigenpair `(lam, ω)` of `B₀`. -/
theorem isLeftSolvent_iff_forall_leftEigenpair (Φ : Fin m → Matrix (Fin b) (Fin b) ℝ)
    {B₀ Ω₀ : Matrix (Fin b) (Fin b) ℝ} {lam₀ : Fin b → ℝ}
    (hΩ : IsUnit Ω₀) (hB₀ : B₀ = Ω₀⁻¹ * Matrix.diagonal lam₀ * Ω₀) :
    IsLeftSolvent Φ B₀ ↔
      ∀ (lam : ℝ) (ω : Fin b → ℝ), ω ≠ 0 → ω ᵥ* B₀ = lam • ω → ω ᵥ* scalarEval Φ lam = 0 := by
  rw [isLeftSolvent_iff]
  have hdet : IsUnit Ω₀.det := (Matrix.isUnit_iff_isUnit_det Ω₀).mp hΩ
  constructor
  · intro hsol lam ω _ hω
    have heq : ω ᵥ* scalarEval Φ lam = ω ᵥ* leftEval Φ B₀ := by
      unfold scalarEval leftEval
      rw [Matrix.vecMul_sum, Matrix.vecMul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.vecMul_smul, ← Matrix.vecMul_vecMul, vecMul_pow_of_vecMul_eq_smul hω (i : ℕ),
        Matrix.smul_vecMul]
    rw [heq, hsol, Matrix.vecMul_zero]
  · intro hforall
    have hmul_eq : Ω₀ * leftEval Φ B₀ = 0 := by
      ext j k
      have hj_ne : Ω₀ j ≠ 0 := by
        intro hj0
        have h1 := congr_fun (congr_fun (Matrix.mul_nonsing_inv Ω₀ hdet) j) j
        simp only [Matrix.mul_apply, Matrix.one_apply_eq] at h1
        have h0 : ∑ r : Fin b, Ω₀ j r * Ω₀⁻¹ r j = 0 :=
          Finset.sum_eq_zero fun r _ ↦ by simp [congr_fun hj0 r]
        linarith
      have hj_eig : (Ω₀ j) ᵥ* B₀ = lam₀ j • (Ω₀ j) := by
        have hΩB : Ω₀ * B₀ = Matrix.diagonal lam₀ * Ω₀ := by
          rw [hB₀, ← mul_assoc, ← mul_assoc, Matrix.mul_nonsing_inv Ω₀ hdet, one_mul]
        ext r
        have hjr := congr_fun (congr_fun hΩB j) r
        rw [Matrix.diagonal_mul] at hjr
        simpa [Matrix.vecMul, dotProduct, Matrix.mul_apply] using hjr
      have hj_eval := congr_fun (hforall (lam₀ j) (Ω₀ j) hj_ne hj_eig) k
      have hconj := leftEval_conj_diagonal Φ hΩ hB₀
      have hΩL : Ω₀ * leftEval Φ B₀ =
          ∑ i : Fin m, Matrix.diagonal (fun r ↦ lam₀ r ^ (i : ℕ)) * (Ω₀ * Φ i) := by
        rw [hconj, ← mul_assoc, Matrix.mul_nonsing_inv Ω₀ hdet, one_mul]
      rw [hΩL, Matrix.sum_apply]
      have hterm (i : Fin m) :
          (Matrix.diagonal (fun r ↦ lam₀ r ^ (i : ℕ)) * (Ω₀ * Φ i)) j k =
            (Ω₀ j ᵥ* (lam₀ j ^ (i : ℕ) • Φ i)) k := by
        rw [Matrix.diagonal_mul, Matrix.vecMul_smul, Pi.smul_apply, smul_eq_mul]
        simp only [Matrix.mul_apply, Matrix.vecMul, dotProduct, Finset.mul_sum]
      simp_rw [hterm]
      simpa [scalarEval, Matrix.vecMul_sum, Finset.sum_apply] using hj_eval
    calc
      leftEval Φ B₀ = (Ω₀⁻¹ * Ω₀) * leftEval Φ B₀ := by
        rw [Matrix.nonsing_inv_mul Ω₀ hdet, one_mul]
      _ = Ω₀⁻¹ * (Ω₀ * leftEval Φ B₀) := mul_assoc _ _ _
      _ = 0 := by rw [hmul_eq, Matrix.mul_zero]

end LeftEigenpairCharacterization

/-! ### Non-vacuity benchmark witness on `Fin 2 × Fin 2` -/

section ConcreteWitness

/-- Non-vacuity witness on `Fin 2 × Fin 2`: for the non-diagonal shear eigenvector matrix
$\Omega_0 = \begin{bmatrix} 1 & 1 \\ 0 & 1 \end{bmatrix}$ and strictly monotone eigenvalues
$\lambda_0 = (1, 2)$, $B_0 = \Omega_0^{-1}\mathrm{diag}(\lambda_0)\Omega_0 =
\begin{bmatrix} 1 & -1 \\ 0 & 2 \end{bmatrix}$ is non-diagonal, satisfies both the discrete
and interval spectral norm bounds on a quadratic matrix polynomial `Φ₁` with `0 < ‖leftEval Φ₁ B₀‖`,
and satisfies the left-eigenpair solvent characterization (together with latent-root and
left-latent-vector properties) on a quadratic matrix polynomial `Φ₂` with nonzero constant and
leading terms. -/
theorem exists_fin2_nondiag_leftEval_bound_and_solvent :
    ∃ (Ω₀ B₀ : Matrix (Fin 2) (Fin 2) ℝ) (lam₀ : Fin 2 → ℝ)
      (Φ₁ Φ₂ : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ),
      Ω₀ 0 1 ≠ 0 ∧
      IsUnit Ω₀ ∧
      StrictMono lam₀ ∧
      B₀ = Ω₀⁻¹ * Matrix.diagonal lam₀ * Ω₀ ∧
      B₀ 0 1 ≠ 0 ∧
      0 < ‖leftEval Φ₁ B₀‖ ∧
      ‖leftEval Φ₁ B₀‖ ≤
        Real.sqrt 2 * ‖Ω₀⁻¹‖ * ‖Ω₀‖ *
          Finset.univ.sup' Finset.univ_nonempty (fun j : Fin 2 ↦ ‖scalarEval Φ₁ (lam₀ j)‖) ∧
      ‖leftEval Φ₁ B₀‖ ≤
        Real.sqrt 2 * ‖Ω₀⁻¹‖ * ‖Ω₀‖ *
          sSup ((fun lam ↦ ‖scalarEval Φ₁ lam‖) '' Set.Icc (lam₀ 0) (lam₀ 1)) ∧
      Φ₂ 2 ≠ 0 ∧
      Φ₂ 0 ≠ 0 ∧
      IsLeftSolvent Φ₂ B₀ ∧
      IsLatentRoot Φ₂ (lam₀ 0) ∧
      IsLatentRoot Φ₂ (lam₀ 1) ∧
      IsLeftLatentVector Φ₂ (lam₀ 0) (Ω₀ 0) ∧
      IsLeftLatentVector Φ₂ (lam₀ 1) (Ω₀ 1) ∧
      (∀ (lam : ℝ) (ω : Fin 2 → ℝ), ω ≠ 0 → ω ᵥ* B₀ = lam • ω → ω ᵥ* scalarEval Φ₂ lam = 0) := by
  let Ω₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![ ![1, 1], ![0, 1] ]
  let Ω₀Inv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![ ![1, -1], ![0, 1] ]
  let lam₀ : Fin 2 → ℝ := ![1, 2]
  let B₀ : Matrix (Fin 2) (Fin 2) ℝ := Ω₀⁻¹ * Matrix.diagonal lam₀ * Ω₀
  let Φ₁ : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ :=
    ![ (1 : Matrix (Fin 2) (Fin 2) ℝ), Matrix.diagonal ![1, 2], (1 : Matrix (Fin 2) (Fin 2) ℝ) ]
  let Q : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
    ![ Matrix.of ![ ![0, 1], ![1, 0] ], (1 : Matrix (Fin 2) (Fin 2) ℝ) ]
  let Φ₂ : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ := subLeftMul B₀ Q
  have hΩ_mul_inv : Ω₀ * Ω₀Inv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Ω₀, Ω₀Inv, Matrix.mul_apply, Fin.sum_univ_two]
  have hΩ_inv_mul : Ω₀Inv * Ω₀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Ω₀, Ω₀Inv, Matrix.mul_apply, Fin.sum_univ_two]
  have hΩ_det : Ω₀.det = 1 := by
    simp [Ω₀, Matrix.det_fin_two]
  have hΩ_unit : IsUnit Ω₀ := by
    rw [Matrix.isUnit_iff_isUnit_det, hΩ_det]
    exact isUnit_one
  have hΩ_inv : Ω₀⁻¹ = Ω₀Inv := by
    calc
      Ω₀⁻¹ = (Ω₀Inv * Ω₀) * Ω₀⁻¹ := by rw [hΩ_inv_mul, one_mul]
      _ = Ω₀Inv * (Ω₀ * Ω₀⁻¹) := mul_assoc _ _ _
      _ = Ω₀Inv := by
        rw [Matrix.mul_nonsing_inv Ω₀ ((Matrix.isUnit_iff_isUnit_det Ω₀).mp hΩ_unit), mul_one]
  have hlam_mono : StrictMono lam₀ := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [lam₀]
  have hB₀_eq : B₀ = Matrix.of ![ ![1, -1], ![0, 2] ] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B₀, hΩ_inv, Ω₀Inv, Ω₀, lam₀, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    norm_num
  have hB₀_01 : B₀ 0 1 = -1 := by simp [hB₀_eq]
  have hΦ₁_00 : leftEval Φ₁ B₀ 0 0 = 3 := by
    unfold leftEval
    rw [Fin.sum_univ_three, hB₀_eq]
    simp [Φ₁, Matrix.vecMul, dotProduct, Fin.sum_univ_two, pow_two]
    norm_num
  have hΦ₁_pos : 0 < ‖leftEval Φ₁ B₀‖ := by
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (Pi.single 0 1)
    have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
    have hentry : |leftEval Φ₁ B₀ 0 0| ≤
        ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (leftEval Φ₁ B₀) e₀‖ := by
      have hle := PiLp.norm_apply_le
        (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (leftEval Φ₁ B₀) e₀) 0
      simpa [e₀, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_single, Real.norm_eq_abs] using hle
    have hop : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (leftEval Φ₁ B₀) e₀‖ ≤
        ‖leftEval Φ₁ B₀‖ := by
      simpa [Matrix.cstar_norm_def, he₀] using
        (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (leftEval Φ₁ B₀)).le_opNorm e₀
    have habs : (0 : ℝ) < |leftEval Φ₁ B₀ 0 0| := by rw [hΦ₁_00]; norm_num
    exact habs.trans_le (hentry.trans hop)
  have hsol : IsLeftSolvent Φ₂ B₀ := by
    rw [isLeftSolvent_iff]
    exact leftEval_subLeftMul B₀ Q
  have hchar : ∀ (lam : ℝ) (ω : Fin 2 → ℝ), ω ≠ 0 → ω ᵥ* B₀ = lam • ω →
      ω ᵥ* scalarEval Φ₂ lam = 0 :=
    (isLeftSolvent_iff_forall_leftEigenpair Φ₂ hΩ_unit rfl).mp hsol
  have hΩ_row_ne (j : Fin 2) : Ω₀ j ≠ 0 := by
    intro hj
    have h1 := congr_fun (congr_fun hΩ_mul_inv j) j
    have h0 : (Ω₀ * Ω₀Inv) j j = 0 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two, congr_fun hj 0, congr_fun hj 1]
    rw [h0] at h1
    norm_num at h1
  have hΩ_row_eig (j : Fin 2) : (Ω₀ j) ᵥ* B₀ = lam₀ j • (Ω₀ j) := by
    have hΩB : Ω₀ * B₀ = Matrix.diagonal lam₀ * Ω₀ := by
      rw [show B₀ = Ω₀⁻¹ * Matrix.diagonal lam₀ * Ω₀ from rfl, ← mul_assoc, ← mul_assoc,
        Matrix.mul_nonsing_inv Ω₀ ((Matrix.isUnit_iff_isUnit_det Ω₀).mp hΩ_unit), one_mul]
    ext r
    have hjr := congr_fun (congr_fun hΩB j) r
    rw [Matrix.diagonal_mul] at hjr
    simpa [Matrix.vecMul, dotProduct, Matrix.mul_apply] using hjr
  have hlat0 : IsLeftLatentVector Φ₂ (lam₀ 0) (Ω₀ 0) :=
    (isLeftLatentVector_iff Φ₂ (lam₀ 0) (Ω₀ 0)).mpr
      ⟨hΩ_row_ne 0, hchar (lam₀ 0) (Ω₀ 0) (hΩ_row_ne 0) (hΩ_row_eig 0)⟩
  have hlat1 : IsLeftLatentVector Φ₂ (lam₀ 1) (Ω₀ 1) :=
    (isLeftLatentVector_iff Φ₂ (lam₀ 1) (Ω₀ 1)).mpr
      ⟨hΩ_row_ne 1, hchar (lam₀ 1) (Ω₀ 1) (hΩ_row_ne 1) (hΩ_row_eig 1)⟩
  have hΦ₂_2 : Φ₂ 2 ≠ 0 := by
    intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp [Φ₂, subLeftMul_apply, Q] at h00
  have hΦ₂_0 : Φ₂ 0 ≠ 0 := by
    intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp [Φ₂, subLeftMul_apply, Q, hB₀_eq] at h00
  refine ⟨Ω₀, B₀, lam₀, Φ₁, Φ₂, ?_, hΩ_unit, hlam_mono, rfl, ?_, hΦ₁_pos, ?_, ?_, hΦ₂_2, hΦ₂_0,
    hsol, hlat0.isLatentRoot, hlat1.isLatentRoot, hlat0, hlat1, hchar⟩
  · simp [Ω₀]
  · rw [hB₀_01]; norm_num
  · exact norm_leftEval_le_sup' (by omega) Φ₁ hΩ_unit rfl
  · exact norm_leftEval_le_sSup_of_monotone (by omega) Φ₁ hΩ_unit rfl hlam_mono.monotone

end ConcreteWitness

end Papers.arxiv_2507_10144
