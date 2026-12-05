module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alex Dunbar, Elizabeth Newman, "Tensor-Tensor Products, Group Representations, and Semidefinite
Programming", arXiv:2507.12729 (2025-07-17), https://arxiv.org/abs/2507.12729. Original paper
copyright (c) 2025 Alex Dunbar and Elizabeth Newman, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2507.12729/README.md. -/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Ring.SumsOfSquares
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Papers.arxiv_2507_12729.Equivariance
public import Papers.arxiv_2507_12729.SemidefiniteProgram

import PaperLib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.Finsupp.MonomialOrder.DegLex
import Mathlib.Data.Sym.Card
import Mathlib.Order.Prod.Lex.Basic

/-!
# $M$-SOS Polynomials, Group-Invariant Quadratic Forms, and Multiplicity Counterexample

Formalization of Section `\label{sec:MSOS}` from `main.tex`
(`arXiv:2507.12729v1`), verified under standard Lean axioms: the lateral-slice folding operator,
$M$-SOS polynomials and Gram tensors, the sum-of-squares certificate via the $\star_M$-PSD square
root, the canonical degree-bounded monomial vector of length $\binom{k + d}{d}$, both directions
of Theorem `\label{thm:QuadraticForms}` characterizing group-invariant SOS quadratic forms under
multiplicity-at-most-one symmetry-adapted decompositions. The $S_3$ orthogonal $M$-SOS quadratic
form example and the $S_2$ multiplicity-two counterexample (`\label{ex:HighMult_not_MSOS}`) are
formalized in `Papers.«arxiv-2507.12729».MSOSExamples`.

## Main declarations and source correspondence

* `main.tex` (`arXiv:2507.12729v1`, Section `\label{sec:MSOS}`):
  * Folding operator (`\label{eq:fold_k}`): `foldTensor`, `foldFinVec`, `tubeOf_foldTensor`,
    `stackVec_foldTensor`, `foldTensor_stackVec`.
  * $M$-SOS polynomials and Gram tensors (`main.tex:1451-1468`): `gramTensorEval`,
    `gramTensorEval_eq_sum_kronMatRep`, `IsGramTensor`, `IsMSOSPoly`,
    `IsGramTensor.exists_sum_sq_starMRank`, `IsMSOSPoly.isSumSq`,
    `IsMSOSPoly.exists_sum_sq_degree_le`, `degLeExponents`, `card_degLeExponents`,
    `degLeMonomialVec`, `foldedMonomialVec`, `IsStandardMSOSPoly`.
  * Invariant quadratic forms (`\label{thm:QuadraticForms}`): `quadVarVec`, `quadFormPoly`,
    `kronPolyAction`, `quadFormPoly_eq_iff_of_isSymm`,
    `exists_posSemidef_quadFormPoly_of_isHomogeneous_two_isSumSq`,
    `isSumSq_and_invariant_of_gramTensor_equivariant`,
    `exists_equivariant_gramTensor_of_isSumSq_and_invariant`,
    `isSumSq_and_invariant_iff_exists_equivariant_gramTensor`.
-/

public section

open scoped Matrix Kronecker

namespace Papers.arxiv_2507_12729

/-! ### 1. Lateral-Slice Folding Operator (`\label{eq:fold_k}`) -/

section FoldOperator

/-- Reshapes a block-indexed vector $v \in R^{n \times n_3}$ into a lateral slice in
$R^{n \times 1 \times n_3}$ whose $i$-th tube is $k \mapsto v(i, k)$. -/
def foldTensor {R : Type*} {n n₃ : ℕ} (v : Fin n × Fin n₃ → R) :
    Fin n → Fin 1 → Fin n₃ → R :=
  fun i _ k ↦ v (i, k)

theorem foldTensor_def {R : Type*} {n n₃ : ℕ} (v : Fin n × Fin n₃ → R) :
    foldTensor v = fun i _ k ↦ v (i, k) := by rfl

@[simp, grind =]
theorem foldTensor_apply {R : Type*} {n n₃ : ℕ} (v : Fin n × Fin n₃ → R)
    (i : Fin n) (j : Fin 1) (k : Fin n₃) : foldTensor v i j k = v (i, k) := by rfl

/-- The $(i, 0)$-th tube of `foldTensor v` is `tube (fun k ↦ v (i, k))`. -/
@[simp]
theorem tubeOf_foldTensor {R : Type*} {n n₃ : ℕ} (v : Fin n × Fin n₃ → R) (i : Fin n) :
    tubeOf (foldTensor v) i 0 = tube (fun k ↦ v (i, k)) := by rfl

/-- Stacking the tubes of `foldTensor v` recovers `v`. -/
@[simp]
theorem stackVec_foldTensor {R : Type*} {n n₃ : ℕ} (v : Fin n × Fin n₃ → R) :
    stackVec (foldTensor v) = v := by ext ⟨_, _⟩; rfl

/-- Folding the stacked vector of a lateral slice `X` recovers `X`. -/
@[simp]
theorem foldTensor_stackVec {R : Type*} {n n₃ : ℕ} (X : Fin n → Fin 1 → Fin n₃ → R) :
    foldTensor (stackVec X) = X := by ext i j k; rw [Subsingleton.elim j 0]; rfl

/-- Over a semiring, `(stackVecLinearEquiv R n n₃).symm` coincides with `foldTensor`. -/
theorem stackVecLinearEquiv_symm_eq_foldTensor (R : Type*) [Semiring R] (n n₃ : ℕ)
    (v : Fin n × Fin n₃ → R) : (stackVecLinearEquiv R n n₃).symm v = foldTensor v := by rfl

/-- Reshapes a flat vector $v \in R^{n n_3}$ into $n$ tubes of length $n_3$ in row-major block
order via `finProdFinEquiv`. -/
def foldFinVec {R : Type*} {n n₃ : ℕ} (v : Fin (n * n₃) → R) : Fin n → Fin 1 → Fin n₃ → R :=
  foldTensor (v ∘ finProdFinEquiv)

theorem foldFinVec_def {R : Type*} {n n₃ : ℕ} (v : Fin (n * n₃) → R) :
    foldFinVec v = foldTensor (v ∘ finProdFinEquiv) := by rfl

@[simp, grind =]
theorem foldFinVec_apply {R : Type*} {n n₃ : ℕ} (v : Fin (n * n₃) → R)
    (i : Fin n) (j : Fin 1) (k : Fin n₃) :
    foldFinVec v i j k = v (finProdFinEquiv (i, k)) := by rfl

@[simp]
theorem tubeOf_foldFinVec {R : Type*} {n n₃ : ℕ} (v : Fin (n * n₃) → R) (i : Fin n) :
    tubeOf (foldFinVec v) i 0 = tube (fun k ↦ v (finProdFinEquiv (i, k))) := by rfl

end FoldOperator

/-! ### 2. $M$-SOS Polynomials, Gram Tensors, and SOS Certificates (`main.tex:1451-1468`) -/

section MSOSPolynomials

private lemma map_C_ringInverse {σ : Type*} (r : ℝ) :
    Ring.inverse (MvPolynomial.C r : MvPolynomial σ ℝ) = MvPolynomial.C (Ring.inverse r) := by
  by_cases hr : r = 0
  · subst hr; simp
  · let u : (MvPolynomial σ ℝ)ˣ :=
      ⟨MvPolynomial.C r, MvPolynomial.C r⁻¹,
        by rw [← map_mul, mul_inv_cancel₀ hr, map_one],
        by rw [← map_mul, inv_mul_cancel₀ hr, map_one]⟩
    change Ring.inverse (u : MvPolynomial σ ℝ) = _
    rw [Ring.inverse_unit u, Ring.inverse_eq_inv]; rfl

private lemma map_C_nonsing_inv {σ : Type*} {n₃ : ℕ} (M : Matrix (Fin n₃) (Fin n₃) ℝ) :
    (M.map (MvPolynomial.C : ℝ →+* MvPolynomial σ ℝ))⁻¹ =
      M⁻¹.map (MvPolynomial.C : ℝ →+* MvPolynomial σ ℝ) := by
  let φ : ℝ →+* MvPolynomial σ ℝ := MvPolynomial.C
  change (φ.mapMatrix M)⁻¹ = φ.mapMatrix M⁻¹
  rw [Matrix.inv_def, Matrix.inv_def, ← φ.map_det, ← φ.map_adjugate, map_C_ringInverse]
  refine Matrix.ext fun i j ↦ ?_
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
  rfl

private lemma kronMatRep_map_C {σ : Type*} {n₁ n₂ n₃ : ℕ}
    (M : Matrix (Fin n₃) (Fin n₃) ℝ) (Q : Fin n₁ → Fin n₂ → Fin n₃ → ℝ) :
    kronMatRep (M.map (MvPolynomial.C : ℝ →+* MvPolynomial σ ℝ))
        (fun a b r ↦ (MvPolynomial.C (Q a b r) : MvPolynomial σ ℝ)) =
      (kronMatRep M Q).map MvPolynomial.C := by
  let φ : ℝ →+* MvPolynomial σ ℝ := MvPolynomial.C
  refine Matrix.ext fun ⟨i, k⟩ ⟨j, l⟩ ↦ ?_
  rw [kronMatRep_apply, Matrix.map_apply, kronMatRep_apply, map_C_nonsing_inv]
  have hdiag : Matrix.diagonal (M.map φ *ᵥ fun s ↦ φ (Q i j s)) =
      (Matrix.diagonal (M *ᵥ fun s ↦ Q i j s)).map φ := by
    refine Matrix.ext fun r₁ r₂ ↦ ?_
    by_cases hr : r₁ = r₂
    · subst hr; simp [Matrix.mulVec, dotProduct]
    · simp [Matrix.diagonal_apply_ne _ hr]
  rw [hdiag]
  change ((φ.mapMatrix M⁻¹) * (φ.mapMatrix (Matrix.diagonal (M *ᵥ fun s ↦ Q i j s))) *
      (φ.mapMatrix M)) k l =
    φ ((M⁻¹ * Matrix.diagonal (M *ᵥ fun s ↦ Q i j s) * M) k l)
  rw [← map_mul, ← map_mul]; rfl

/-- Polynomial quadratic tensor evaluation $\langle \mathcal{X}, \mathcal{Q} \star_M \mathcal{X}
\rangle$ for $\mathcal{X} = \mathrm{fold}_{n_3}(\xi)$ with entries in `MvPolynomial σ ℝ`. -/
noncomputable def gramTensorEval {σ : Type*} {n n₃ : ℕ}
    (M : Matrix (Fin n₃) (Fin n₃) ℝ) (Q : Fin n → Fin n → Fin n₃ → ℝ)
    (ξ : Fin n × Fin n₃ → MvPolynomial σ ℝ) : MvPolynomial σ ℝ :=
  ∑ i : Fin n, ∑ k : Fin n₃, foldTensor ξ i 0 k *
    starMProd (M.map MvPolynomial.C) (fun a b r ↦ MvPolynomial.C (Q a b r)) (foldTensor ξ) i 0 k

theorem gramTensorEval_def {σ : Type*} {n n₃ : ℕ}
    (M : Matrix (Fin n₃) (Fin n₃) ℝ) (Q : Fin n → Fin n → Fin n₃ → ℝ)
    (ξ : Fin n × Fin n₃ → MvPolynomial σ ℝ) :
    gramTensorEval M Q ξ = ∑ i : Fin n, ∑ k : Fin n₃, foldTensor ξ i 0 k *
      starMProd (M.map MvPolynomial.C) (fun a b r ↦ MvPolynomial.C (Q a b r))
        (foldTensor ξ) i 0 k := by rfl

/-- Matrix-representative expansion of `gramTensorEval`:
$\langle \mathcal{X}, \mathcal{Q} \star_M \mathcal{X} \rangle =
\sum_{p, q} (\widehat{Q})_{p, q}\,\xi_p\,\xi_q$ where $\widehat{Q} = \mathrm{kronMatRep}_M(Q)$. -/
theorem gramTensorEval_eq_sum_kronMatRep {σ : Type*} {n n₃ : ℕ}
    (M : Matrix (Fin n₃) (Fin n₃) ℝ) (Q : Fin n → Fin n → Fin n₃ → ℝ)
    (ξ : Fin n × Fin n₃ → MvPolynomial σ ℝ) :
    gramTensorEval M Q ξ = ∑ p : Fin n × Fin n₃, ∑ q : Fin n × Fin n₃,
      MvPolynomial.C (kronMatRep M Q p q) * ξ p * ξ q := by
  rw [gramTensorEval_def, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  have hst := congrFun (stackVec_starMProd (M.map (MvPolynomial.C : ℝ →+* MvPolynomial σ ℝ))
    (fun a b r ↦ (MvPolynomial.C (Q a b r) : MvPolynomial σ ℝ)) (foldTensor ξ)) (i, k)
  rw [stackVec_apply, stackVec_foldTensor, kronMatRep_map_C] at hst
  rw [foldTensor_apply, hst, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ by rw [Matrix.map_apply]; ring

/-- Pointwise evaluation of `gramTensorEval` at $x \in \mathbb{R}^\sigma$ equals the real tensor
inner product $\langle \mathcal{X}(x), \mathcal{Q} \star_M \mathcal{X}(x) \rangle$. -/
theorem eval_gramTensorEval {σ : Type*} {n n₃ : ℕ}
    (M : Matrix (Fin n₃) (Fin n₃) ℝ) (Q : Fin n → Fin n → Fin n₃ → ℝ)
    (ξ : Fin n × Fin n₃ → MvPolynomial σ ℝ) (x : σ → ℝ) :
    MvPolynomial.eval x (gramTensorEval M Q ξ) =
      tensorInner (foldTensor fun p ↦ MvPolynomial.eval x (ξ p))
        (starMProd M Q (foldTensor fun p ↦ MvPolynomial.eval x (ξ p))) := by
  rw [gramTensorEval_eq_sum_kronMatRep, tensorInner_eq_dotProduct_stackVec, stackVec_starMProd,
    stackVec_foldTensor]
  simp only [map_sum, map_mul, MvPolynomial.eval_C, dotProduct, Pi.star_apply, star_trivial,
    Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Predicate asserting that $\mathcal{Q} \in \mathrm{PSD}_M^n$ is a Gram tensor for $f$ with
respect to $\xi$: $\mathcal{Q}$ is $\star_M$-PSD and
$f = \langle \mathrm{fold}_{n_3}(\xi), \mathcal{Q} \star_M \mathrm{fold}_{n_3}(\xi) \rangle$. -/
def IsGramTensor {σ : Type*} {n n₃ : ℕ} (M : Matrix (Fin n₃) (Fin n₃) ℝ)
    (ξ : Fin n × Fin n₃ → MvPolynomial σ ℝ) (Q : Fin n → Fin n → Fin n₃ → ℝ)
    (f : MvPolynomial σ ℝ) : Prop :=
  IsStarMPSD M Q ∧ f = gramTensorEval M Q ξ

theorem isGramTensor_def {σ : Type*} {n n₃ : ℕ} (M : Matrix (Fin n₃) (Fin n₃) ℝ)
    (ξ : Fin n × Fin n₃ → MvPolynomial σ ℝ) (Q : Fin n → Fin n → Fin n₃ → ℝ)
    (f : MvPolynomial σ ℝ) :
    IsGramTensor M ξ Q f = (IsStarMPSD M Q ∧ f = gramTensorEval M Q ξ) := by rfl

@[simp, grind =]
theorem isGramTensor_iff {σ : Type*} {n n₃ : ℕ} (M : Matrix (Fin n₃) (Fin n₃) ℝ)
    (ξ : Fin n × Fin n₃ → MvPolynomial σ ℝ) (Q : Fin n → Fin n → Fin n₃ → ℝ)
    (f : MvPolynomial σ ℝ) :
    IsGramTensor M ξ Q f ↔ IsStarMPSD M Q ∧ f = gramTensorEval M Q ξ := Iff.rfl

/-- A polynomial $f \in \mathbb{R}[\sigma]$ is $M$-SOS with respect to $\xi$ if it admits a
$\star_M$-PSD Gram tensor $\mathcal{Q} \in \mathrm{PSD}_M^n$. -/
def IsMSOSPoly {σ : Type*} {n n₃ : ℕ} (M : Matrix (Fin n₃) (Fin n₃) ℝ)
    (ξ : Fin n × Fin n₃ → MvPolynomial σ ℝ) (f : MvPolynomial σ ℝ) : Prop :=
  ∃ Q : Fin n → Fin n → Fin n₃ → ℝ, IsGramTensor M ξ Q f

theorem isMSOSPoly_def {σ : Type*} {n n₃ : ℕ} (M : Matrix (Fin n₃) (Fin n₃) ℝ)
    (ξ : Fin n × Fin n₃ → MvPolynomial σ ℝ) (f : MvPolynomial σ ℝ) :
    IsMSOSPoly M ξ f = ∃ Q : Fin n → Fin n → Fin n₃ → ℝ, IsGramTensor M ξ Q f := by rfl

@[simp, grind =]
theorem isMSOSPoly_iff {σ : Type*} {n n₃ : ℕ} (M : Matrix (Fin n₃) (Fin n₃) ℝ)
    (ξ : Fin n × Fin n₃ → MvPolynomial σ ℝ) (f : MvPolynomial σ ℝ) :
    IsMSOSPoly M ξ f ↔ ∃ Q : Fin n → Fin n → Fin n₃ → ℝ, IsGramTensor M ξ Q f := Iff.rfl

private lemma isUnit_of_mem_orthogonalGroup_msos {n₃ : ℕ} {M : Matrix (Fin n₃) (Fin n₃) ℝ}
    (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ) : IsUnit M :=
  ⟨⟨M, Mᵀ, (Matrix.mem_orthogonalGroup_iff (A := M)).mp hM,
    (Matrix.mem_orthogonalGroup_iff' (A := M)).mp hM⟩, rfl⟩

/-- Explicit $\star_M$-square-root SOS decomposition of a polynomial admitting a Gram tensor
$\mathcal{Q} \in \mathrm{PSD}_M^n$: writing $\mathcal{Q} = \mathcal{B}^\top \star_M \mathcal{B}$
with $\mathcal{B} \in \mathbb{R}^{r \times n \times n_3}$ and $r = \mathrm{rank}_{\star_M}(Q)$,
$f = \sum_{\ell=1}^r \sum_{k=1}^{n_3} (\mathcal{B}_{\ell,:,:} \star_M \mathcal{X})_{0,0,k}^2$. -/
theorem IsGramTensor.exists_sum_sq_starMRank {σ : Type*} {n n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) ℝ} (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ)
    {ξ : Fin n × Fin n₃ → MvPolynomial σ ℝ} {Q : Fin n → Fin n → Fin n₃ → ℝ}
    {f : MvPolynomial σ ℝ} (hGram : IsGramTensor M ξ Q f) :
    ∃ C : Fin (starMRank M Q) → Fin n → Fin n₃ → ℝ,
      Q = starMProd M (starMConjTranspose M C) C ∧
      f = ∑ ℓ : Fin (starMRank M Q), ∑ k : Fin n₃,
        (starMProd (M.map MvPolynomial.C)
          (fun (_ : Fin 1) j s ↦ MvPolynomial.C (C ℓ j s)) (foldTensor ξ) 0 0 k) ^ 2 := by
  have hunit := isUnit_of_mem_orthogonalGroup_msos hM
  obtain ⟨B, hB⟩ := (isStarMPSD_iff_exists_starMProd_starMRank hM Q).mp hGram.1
  let C : Fin (starMRank M Q) → Fin n → Fin n₃ → ℝ := starMConjTranspose M B
  have hQC : Q = starMProd M (starMConjTranspose M C) C := by
    dsimp only [C]; rw [starMConjTranspose_starMConjTranspose hunit]; exact hB
  have hkronQ : kronMatRep M Q = (kronMatRep M C)ᵀ * kronMatRep M C := by
    rw [← kronMatRep_starMConjTranspose_real hM, ← kronMatRep_starMProd hunit, ← hQC]
  refine ⟨C, hQC, ?_⟩
  let K : Matrix (Fin (starMRank M Q) × Fin n₃) (Fin n × Fin n₃) (MvPolynomial σ ℝ) :=
    (kronMatRep M C).map MvPolynomial.C
  have hrow (ℓ : Fin (starMRank M Q)) (k : Fin n₃) :
      starMProd (M.map MvPolynomial.C)
          (fun (_ : Fin 1) j s ↦ MvPolynomial.C (C ℓ j s)) (foldTensor ξ) 0 0 k =
        ∑ p : Fin n × Fin n₃, K (ℓ, k) p * ξ p := by
    have hfull := congrFun (stackVec_starMProd (M.map (MvPolynomial.C : ℝ →+* MvPolynomial σ ℝ))
      (fun a b s ↦ (MvPolynomial.C (C a b s) : MvPolynomial σ ℝ)) (foldTensor ξ)) (ℓ, k)
    rw [stackVec_apply, stackVec_foldTensor, kronMatRep_map_C] at hfull
    have hslice : starMProd (M.map MvPolynomial.C)
          (fun (_ : Fin 1) j s ↦ MvPolynomial.C (C ℓ j s)) (foldTensor ξ) 0 0 k =
        starMProd (M.map MvPolynomial.C)
          (fun a b s ↦ MvPolynomial.C (C a b s)) (foldTensor ξ) ℓ 0 k := by
      simp only [starMProd_apply_tube]; rfl
    rw [hslice, hfull]; rfl
  rw [hGram.2, gramTensorEval_eq_sum_kronMatRep]
  simp_rw [hkronQ, hrow]
  calc ∑ p : Fin n × Fin n₃, ∑ q : Fin n × Fin n₃,
        MvPolynomial.C (((kronMatRep M C)ᵀ * kronMatRep M C) p q) * ξ p * ξ q
      = ∑ p : Fin n × Fin n₃, ∑ q : Fin n × Fin n₃,
          ∑ u : Fin (starMRank M Q) × Fin n₃, (K u p * ξ p) * (K u q * ξ q) :=
        Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, map_sum, map_mul,
            Finset.sum_mul, K, Matrix.map_apply]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ p : Fin n × Fin n₃, ∑ u : Fin (starMRank M Q) × Fin n₃,
          ∑ q : Fin n × Fin n₃, (K u p * ξ p) * (K u q * ξ q) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ u : Fin (starMRank M Q) × Fin n₃, ∑ p : Fin n × Fin n₃,
          ∑ q : Fin n × Fin n₃, (K u p * ξ p) * (K u q * ξ q) := Finset.sum_comm
    _ = ∑ u : Fin (starMRank M Q) × Fin n₃, (∑ p : Fin n × Fin n₃, K u p * ξ p) ^ 2 :=
        Finset.sum_congr rfl fun _ _ ↦ by
          simp only [sq, Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_comm
    _ = ∑ ℓ : Fin (starMRank M Q), ∑ k : Fin n₃, (∑ p : Fin n × Fin n₃, K (ℓ, k) p * ξ p) ^ 2 :=
        Fintype.sum_prod_type fun u : Fin (starMRank M Q) × Fin n₃ ↦
          (∑ p : Fin n × Fin n₃, K u p * ξ p) ^ 2

/-- Every polynomial with a $\star_M$-PSD Gram tensor ($M \in \mathrm{O}_{n_3}(\mathbb{R})$) is a
sum of squares in `MvPolynomial σ ℝ`. -/
theorem IsGramTensor.isSumSq {σ : Type*} {n n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) ℝ} (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ)
    {ξ : Fin n × Fin n₃ → MvPolynomial σ ℝ} {Q : Fin n → Fin n → Fin n₃ → ℝ}
    {f : MvPolynomial σ ℝ} (hGram : IsGramTensor M ξ Q f) : IsSumSq f := by
  obtain ⟨C, _, hf⟩ := hGram.exists_sum_sq_starMRank hM
  rw [hf]; exact IsSumSq.sum fun ℓ _ ↦ IsSumSq.sum_sq Finset.univ _

/-- Every $M$-SOS polynomial ($M \in \mathrm{O}_{n_3}(\mathbb{R})$) is a sum of squares in
`MvPolynomial σ ℝ`. -/
theorem IsMSOSPoly.isSumSq {σ : Type*} {n n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) ℝ} (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ)
    {ξ : Fin n × Fin n₃ → MvPolynomial σ ℝ} {f : MvPolynomial σ ℝ}
    (hf : IsMSOSPoly M ξ f) : IsSumSq f :=
  let ⟨_, hQ⟩ := hf; hQ.isSumSq hM

/-- Pointwise nonnegativity of any $M$-SOS polynomial on $\mathbb{R}^\sigma$. -/
theorem IsMSOSPoly.eval_nonneg {σ : Type*} {n n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) ℝ} {ξ : Fin n × Fin n₃ → MvPolynomial σ ℝ}
    {f : MvPolynomial σ ℝ} (hf : IsMSOSPoly M ξ f) (x : σ → ℝ) :
    0 ≤ MvPolynomial.eval x f := by
  obtain ⟨Q, hQ, rfl⟩ := hf; rw [eval_gramTensorEval]; exact hQ.nonneg _

/-- If every feature polynomial $\xi_p$ has total degree at most $d$, then any $M$-SOS polynomial
with respect to $\xi$ decomposes as a finite sum of squares of polynomials of degree at most
$d$. -/
theorem IsMSOSPoly.exists_sum_sq_degree_le {σ : Type*} {n n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) ℝ} (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ)
    {ξ : Fin n × Fin n₃ → MvPolynomial σ ℝ} {d : ℕ}
    (hdeg : ∀ p : Fin n × Fin n₃, (ξ p).totalDegree ≤ d)
    {f : MvPolynomial σ ℝ} (hf : IsMSOSPoly M ξ f) :
    ∃ (m : ℕ) (g : Fin m → MvPolynomial σ ℝ),
      (∀ i, (g i).totalDegree ≤ d) ∧ f = ∑ i, g i ^ 2 := by
  obtain ⟨Q, hGram⟩ := hf
  obtain ⟨C, _, hfeq⟩ := hGram.exists_sum_sq_starMRank hM
  let r := starMRank M Q
  let g : Fin r × Fin n₃ → MvPolynomial σ ℝ := fun u ↦
    starMProd (M.map MvPolynomial.C)
      (fun (_ : Fin 1) j s ↦ MvPolynomial.C (C u.1 j s)) (foldTensor ξ) 0 0 u.2
  refine ⟨r * n₃, g ∘ finProdFinEquiv.symm, fun idx ↦ ?_, ?_⟩
  · rcases hidx : finProdFinEquiv.symm idx with ⟨ℓ, k⟩
    rw [Function.comp_apply, hidx]
    have hg : g (ℓ, k) =
        ∑ p : Fin n × Fin n₃, MvPolynomial.C (kronMatRep M C (ℓ, k) p) * ξ p := by
      have hfull := congrFun (stackVec_starMProd (M.map (MvPolynomial.C : ℝ →+* MvPolynomial σ ℝ))
        (fun a b s ↦ (MvPolynomial.C (C a b s) : MvPolynomial σ ℝ)) (foldTensor ξ)) (ℓ, k)
      rw [stackVec_apply, stackVec_foldTensor, kronMatRep_map_C] at hfull
      have hslice : g (ℓ, k) = starMProd (M.map MvPolynomial.C)
          (fun a b s ↦ MvPolynomial.C (C a b s)) (foldTensor ξ) ℓ 0 k := by
        simp only [g, starMProd_apply_tube]; rfl
      rw [hslice, hfull]; rfl
    rw [hg]
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun p _ ↦ ?_)
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simp [hdeg p])
  · rw [hfeq]
    exact (Fintype.sum_prod_type (fun u : Fin r × Fin n₃ ↦ (g u) ^ 2)).symm.trans
      (Equiv.sum_comp finProdFinEquiv.symm fun u ↦ (g u) ^ 2).symm

/-- Total-degree bound $\deg(f) \le 2d$ when every feature polynomial $\xi_p$ has degree at most
$d$. -/
theorem IsMSOSPoly.totalDegree_le {σ : Type*} {n n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) ℝ} (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ)
    {ξ : Fin n × Fin n₃ → MvPolynomial σ ℝ} {d : ℕ}
    (hdeg : ∀ p : Fin n × Fin n₃, (ξ p).totalDegree ≤ d)
    {f : MvPolynomial σ ℝ} (hf : IsMSOSPoly M ξ f) :
    f.totalDegree ≤ 2 * d := by
  obtain ⟨m, g, hg, rfl⟩ := hf.exists_sum_sq_degree_le hM hdeg
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ ↦ ?_)
  exact (MvPolynomial.totalDegree_pow _ 2).trans (Nat.mul_le_mul_left 2 (hg i))

/-- Finite set of all multi-indices in `Fin k →₀ ℕ` of total degree at most `d`. -/
noncomputable def degLeExponents (k d : ℕ) : Finset (Fin k →₀ ℕ) :=
  ((Fintype.piFinset fun _ : Fin k ↦ Finset.range (d + 1)).image
    Finsupp.equivFunOnFinite.symm).filter fun s ↦ s.degree ≤ d

@[simp, grind =]
theorem mem_degLeExponents {k d : ℕ} {s : Fin k →₀ ℕ} :
    s ∈ degLeExponents k d ↔ s.degree ≤ d := by
  simp only [degLeExponents, Finset.mem_filter, Finset.mem_image, Fintype.mem_piFinset,
    Finset.mem_range, and_iff_right_iff_imp]
  intro hs
  refine ⟨s, fun i ↦ ?_, by ext _; rfl⟩
  have hle : s i ≤ s.degree := by
    rw [Finsupp.degree_eq_sum]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- Stars-and-bars count: there are exactly $\binom{k + d}{d}$ monomials in $k$ variables of
degree at most $d$. -/
theorem card_degLeExponents (k d : ℕ) : (degLeExponents k d).card = (k + d).choose d := by
  let pad : (Fin k → ℕ) → Option (Fin k) → ℕ | f, none => d - ∑ i, f i | f, some i => f i
  let e₁ : {s : Fin k →₀ ℕ // s ∈ degLeExponents k d} ≃ {f : Fin k → ℕ // ∑ i, f i ≤ d} :=
    { toFun := fun s ↦ ⟨s.1, by
        have hs := mem_degLeExponents.mp s.2; rwa [Finsupp.degree_eq_sum] at hs⟩
      invFun := fun f ↦ ⟨Finsupp.equivFunOnFinite.symm f.1, by
        rw [mem_degLeExponents, Finsupp.degree_eq_sum]; exact f.2⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by ext _; rfl)
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by ext _; rfl) }
  let e₂ : {f : Fin k → ℕ // ∑ i, f i ≤ d} ≃ {P : Option (Fin k) → ℕ // ∑ x, P x = d} :=
    { toFun := fun f ↦ ⟨pad f.1, by rw [Fintype.sum_option]; exact Nat.sub_add_cancel f.2⟩
      invFun := fun P ↦ ⟨fun i ↦ P.1 (some i), by
        have hP := P.2; rw [Fintype.sum_option] at hP; change ∑ i : Fin k, P.1 (some i) ≤ d; omega⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by ext _; rfl)
      right_inv := fun ⟨P, hP⟩ ↦ Subtype.ext <| by
        rw [Fintype.sum_option] at hP; ext (_ | _)
        · change d - ∑ j : Fin k, P (some j) = P none; omega
        · rfl }
  have hcard : Fintype.card {s : Fin k →₀ ℕ // s ∈ degLeExponents k d} = (k + d).choose d := by
    rw [Fintype.card_congr ((e₁.trans e₂).trans (Sym.equivNatSumOfFintype (Option (Fin k)) d).symm),
      Sym.card_sym_eq_choose, Fintype.card_option, Fintype.card_fin]
    congr 1; omega
  simpa only [Fintype.card_coe] using hcard

private def degRevLexUnkey {k : ℕ} (x : ℕ ×ₗ (Lex (Fin k →₀ ℕ))ᵒᵈ) : Fin k →₀ ℕ :=
  ofLex (OrderDual.ofDual (ofLex x).2)

private def degRevLexKey {k : ℕ} : (Fin k →₀ ℕ) ↪ ℕ ×ₗ (Lex (Fin k →₀ ℕ))ᵒᵈ where
  toFun s := toLex (s.degree, OrderDual.toDual (toLex s))
  inj' _ _ h := congrArg degRevLexUnkey h

@[simp]
private lemma degRevLexUnkey_key {k : ℕ} (s : Fin k →₀ ℕ) :
    degRevLexUnkey (degRevLexKey s) = s := rfl

/-- Canonical vector $\xi \in (\mathbb{R}[x_1, \dots, x_k])^{\binom{k + d}{d}}$ collecting all
monomials in $k$ variables of degree at most $d$ in graded-lexicographic order
$[1, x_1, \dots, x_k, x_1^2, x_1 x_2, \dots, x_k^d]^\top$. -/
noncomputable def degLeMonomialVec (k d : ℕ) :
    Fin ((k + d).choose d) → MvPolynomial (Fin k) ℝ :=
  let S := (degLeExponents k d).map degRevLexKey
  have hS : S.card = (k + d).choose d := by rw [Finset.card_map, card_degLeExponents]
  fun idx ↦ MvPolynomial.monomial (degRevLexUnkey (S.orderEmbOfFin hS idx)) (1 : ℝ)

/-- `degLeMonomialVec k d` lists distinct monomials with no duplicates. -/
theorem degLeMonomialVec_injective (k d : ℕ) : Function.Injective (degLeMonomialVec k d) := by
  intro i₁ i₂ h
  let S := (degLeExponents k d).map degRevLexKey
  have hS : S.card = (k + d).choose d := by rw [Finset.card_map, card_degLeExponents]
  let e₁ := degRevLexUnkey (S.orderEmbOfFin hS i₁)
  let e₂ := degRevLexUnkey (S.orderEmbOfFin hS i₂)
  have hexp : e₁ = e₂ := by
    have hc := congrArg (fun P : MvPolynomial (Fin k) ℝ ↦ P.coeff e₁) h
    dsimp only [degLeMonomialVec] at hc
    rw [MvPolynomial.coeff_monomial, ite_eq_left rfl, MvPolynomial.coeff_monomial] at hc
    by_contra hne
    rw [ite_eq_right (Ne.symm hne)] at hc
    exact one_ne_zero hc
  obtain ⟨s₁, _, hs₁⟩ := Finset.mem_map.mp (Finset.orderEmbOfFin_mem S hS i₁)
  obtain ⟨s₂, _, hs₂⟩ := Finset.mem_map.mp (Finset.orderEmbOfFin_mem S hS i₂)
  have hs12 : s₁ = s₂ := by
    calc s₁ = degRevLexUnkey (degRevLexKey s₁) := rfl
      _ = e₁ := congrArg degRevLexUnkey hs₁
      _ = e₂ := hexp
      _ = degRevLexUnkey (degRevLexKey s₂) := congrArg degRevLexUnkey hs₂.symm
      _ = s₂ := rfl
  exact (S.orderEmbOfFin hS).injective (hs₁.symm.trans (hs12 ▸ hs₂))

/-- The entries of `degLeMonomialVec k d` are precisely all monic monomials of degree at most
$d$. -/
theorem range_degLeMonomialVec (k d : ℕ) :
    Set.range (degLeMonomialVec k d) =
      {m : MvPolynomial (Fin k) ℝ |
        ∃ s : Fin k →₀ ℕ, s.degree ≤ d ∧ m = MvPolynomial.monomial s 1} := by
  let S := (degLeExponents k d).map degRevLexKey
  have hS : S.card = (k + d).choose d := by rw [Finset.card_map, card_degLeExponents]
  ext m; constructor
  · rintro ⟨idx, rfl⟩
    obtain ⟨s, hs, hkey⟩ := Finset.mem_map.mp (Finset.orderEmbOfFin_mem S hS idx)
    refine ⟨s, mem_degLeExponents.mp hs, ?_⟩
    dsimp only [degLeMonomialVec]; rw [← hkey, degRevLexUnkey_key]
  · rintro ⟨s, hs, rfl⟩
    have hmem : degRevLexKey s ∈ S := Finset.mem_map.mpr ⟨s, mem_degLeExponents.mpr hs, rfl⟩
    let idx := (S.orderIsoOfFin hS).symm ⟨degRevLexKey s, hmem⟩
    refine ⟨idx, ?_⟩
    dsimp only [degLeMonomialVec]
    have happ : S.orderEmbOfFin hS idx = degRevLexKey s :=
      congrArg Subtype.val ((S.orderIsoOfFin hS).apply_symm_apply ⟨degRevLexKey s, hmem⟩)
    rw [happ, degRevLexUnkey_key]

/-- Every monomial in `degLeMonomialVec k d` has total degree at most `d`. -/
theorem totalDegree_degLeMonomialVec_le (k d : ℕ) (idx : Fin ((k + d).choose d)) :
    (degLeMonomialVec k d idx).totalDegree ≤ d := by
  have hmem : degLeMonomialVec k d idx ∈ Set.range (degLeMonomialVec k d) := ⟨idx, rfl⟩
  rw [range_degLeMonomialVec] at hmem
  rcases hmem with ⟨s, hs, heq⟩
  rw [heq, MvPolynomial.totalDegree_monomial _ one_ne_zero]
  exact hs

/-- Block-indexed reshaping of `degLeMonomialVec k d` when $\binom{k + d}{d} = n n_3$. -/
noncomputable def foldedMonomialVec {k d n n₃ : ℕ} (hN : (k + d).choose d = n * n₃) :
    Fin n × Fin n₃ → MvPolynomial (Fin k) ℝ :=
  fun p ↦ degLeMonomialVec k d (Fin.cast hN.symm (finProdFinEquiv p))

/-- Standard degree-$2d$ $M$-SOS predicate for polynomials in $k$ variables with respect to the
canonical length-$\binom{k + d}{d}$ monomial vector partitioned into $n$ tubes of length $n_3$. -/
def IsStandardMSOSPoly {k n n₃ : ℕ} (d : ℕ) (hN : (k + d).choose d = n * n₃)
    (M : Matrix (Fin n₃) (Fin n₃) ℝ) (f : MvPolynomial (Fin k) ℝ) : Prop :=
  IsMSOSPoly M (foldedMonomialVec hN) f

theorem IsStandardMSOSPoly.isSumSq {k n n₃ : ℕ} {d : ℕ} {hN : (k + d).choose d = n * n₃}
    {M : Matrix (Fin n₃) (Fin n₃) ℝ} (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ)
    {f : MvPolynomial (Fin k) ℝ} (hf : IsStandardMSOSPoly d hN M f) : IsSumSq f :=
  IsMSOSPoly.isSumSq hM hf

theorem IsStandardMSOSPoly.exists_sum_sq_degree_le {k n n₃ : ℕ} {d : ℕ}
    {hN : (k + d).choose d = n * n₃} {M : Matrix (Fin n₃) (Fin n₃) ℝ}
    (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ) {f : MvPolynomial (Fin k) ℝ}
    (hf : IsStandardMSOSPoly d hN M f) :
    ∃ (m : ℕ) (g : Fin m → MvPolynomial (Fin k) ℝ),
      (∀ i, (g i).totalDegree ≤ d) ∧ f = ∑ i, g i ^ 2 :=
  IsMSOSPoly.exists_sum_sq_degree_le hM (fun _ ↦ totalDegree_degLeMonomialVec_le k d _) hf

theorem IsStandardMSOSPoly.totalDegree_le {k n n₃ : ℕ} {d : ℕ}
    {hN : (k + d).choose d = n * n₃} {M : Matrix (Fin n₃) (Fin n₃) ℝ}
    (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ) {f : MvPolynomial (Fin k) ℝ}
    (hf : IsStandardMSOSPoly d hN M f) : f.totalDegree ≤ 2 * d :=
  IsMSOSPoly.totalDegree_le hM (fun _ ↦ totalDegree_degLeMonomialVec_le k d _) hf

end MSOSPolynomials

/-! ### 3. Group-Invariant Quadratic Forms (`\label{thm:QuadraticForms}`) -/

section InvariantQuadraticForms

/-- Linear variable vector $\xi = [x_{1,1}, \dots, x_{m, n_3}]^\top$ in
`MvPolynomial (Fin m × Fin n₃) ℝ`. -/
noncomputable def quadVarVec (m n₃ : ℕ) : Fin m × Fin n₃ → MvPolynomial (Fin m × Fin n₃) ℝ :=
  fun p ↦ MvPolynomial.X p

theorem quadVarVec_def (m n₃ : ℕ) : quadVarVec m n₃ = fun p ↦ MvPolynomial.X p := by rfl

@[simp, grind =]
theorem quadVarVec_apply (m n₃ : ℕ) (p : Fin m × Fin n₃) :
    quadVarVec m n₃ p = MvPolynomial.X p := by rfl

/-- Homogeneous quadratic form $\xi^\top A \xi = \sum_{p, q} A_{p, q} X_p X_q$ associated to a
real matrix $A \in \mathbb{R}^{\sigma \times \sigma}$. -/
noncomputable def quadFormPoly {σ : Type*} [Fintype σ] (A : Matrix σ σ ℝ) : MvPolynomial σ ℝ :=
  ∑ p : σ, ∑ q : σ, MvPolynomial.C (A p q) * MvPolynomial.X p * MvPolynomial.X q

theorem quadFormPoly_def {σ : Type*} [Fintype σ] (A : Matrix σ σ ℝ) :
    quadFormPoly A =
      ∑ p : σ, ∑ q : σ, MvPolynomial.C (A p q) * MvPolynomial.X p * MvPolynomial.X q := by rfl

/-- For `quadVarVec m n₃`, `gramTensorEval M Q` coincides with `quadFormPoly (kronMatRep M Q)`. -/
theorem gramTensorEval_quadVarVec_eq_quadFormPoly {m n₃ : ℕ}
    (M : Matrix (Fin n₃) (Fin n₃) ℝ) (Q : Fin m → Fin m → Fin n₃ → ℝ) :
    gramTensorEval M Q (quadVarVec m n₃) = quadFormPoly (kronMatRep M Q) := by
  rw [gramTensorEval_eq_sum_kronMatRep, quadFormPoly_def]; rfl

/-- Every `quadFormPoly A` is homogeneous of degree `2`. -/
theorem isHomogeneous_quadFormPoly {σ : Type*} [Fintype σ] (A : Matrix σ σ ℝ) :
    MvPolynomial.IsHomogeneous (quadFormPoly A) 2 := by
  rw [quadFormPoly_def]
  exact MvPolynomial.IsHomogeneous.sum Finset.univ _ 2 fun p _ ↦
    MvPolynomial.IsHomogeneous.sum Finset.univ _ 2 fun q _ ↦
      (MvPolynomial.isHomogeneous_C_mul_X (A p q) p).mul (MvPolynomial.isHomogeneous_X ℝ q)

/-- Linear variable action of $G$ on $\mathbb{R}[x_{1,1}, \dots, x_{m, n_3}]$ sending
$\xi \mapsto (I_m \otimes \rho(g))\,\xi$. -/
noncomputable def kronPolyAction {G : Type*} [Monoid G] {m n₃ : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n₃) ℝ) (g : G) :
    MvPolynomial (Fin m × Fin n₃) ℝ →ₐ[ℝ] MvPolynomial (Fin m × Fin n₃) ℝ :=
  MvPolynomial.aeval fun p : Fin m × Fin n₃ ↦
    ∑ q : Fin m × Fin n₃,
      MvPolynomial.C
        (((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ (ρ g : Matrix (Fin n₃) (Fin n₃) ℝ)) p q) *
        MvPolynomial.X q

theorem kronPolyAction_def {G : Type*} [Monoid G] {m n₃ : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n₃) ℝ) (g : G) :
    kronPolyAction ρ g = MvPolynomial.aeval fun p : Fin m × Fin n₃ ↦
      ∑ q : Fin m × Fin n₃,
        MvPolynomial.C
          (((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ (ρ g : Matrix (Fin n₃) (Fin n₃) ℝ)) p q) *
          MvPolynomial.X q := by rfl

@[simp, grind =]
theorem kronPolyAction_X {G : Type*} [Monoid G] {m n₃ : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n₃) ℝ) (g : G) (p : Fin m × Fin n₃) :
    kronPolyAction ρ g (MvPolynomial.X p) = ∑ q : Fin m × Fin n₃,
      MvPolynomial.C
        (((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ (ρ g : Matrix (Fin n₃) (Fin n₃) ℝ)) p q) *
        MvPolynomial.X q := by
  simp [kronPolyAction_def]

theorem kronPolyAction_C {G : Type*} [Monoid G] {m n₃ : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n₃) ℝ) (g : G) (r : ℝ) :
    kronPolyAction (m := m) ρ g (MvPolynomial.C r) = MvPolynomial.C r :=
  MvPolynomial.aeval_C _ r

/-- Action of `kronPolyAction ρ g` on `quadFormPoly A` conjugates `A` by $I_m \otimes \rho(g)$. -/
theorem kronPolyAction_quadFormPoly {G : Type*} [Monoid G] {m n₃ : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n₃) ℝ) (g : G)
    (A : Matrix (Fin m × Fin n₃) (Fin m × Fin n₃) ℝ) :
    kronPolyAction ρ g (quadFormPoly A) =
      quadFormPoly
        ((((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ (ρ g : Matrix (Fin n₃) (Fin n₃) ℝ))ᵀ) * A *
          ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ (ρ g : Matrix (Fin n₃) (Fin n₃) ℝ))) := by
  let U : Matrix (Fin m × Fin n₃) (Fin m × Fin n₃) ℝ :=
    (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ (ρ g : Matrix (Fin n₃) (Fin n₃) ℝ)
  rw [quadFormPoly_def, quadFormPoly_def]
  calc kronPolyAction ρ g (∑ p, ∑ q, MvPolynomial.C (A p q) * MvPolynomial.X p * MvPolynomial.X q)
      = ∑ p, ∑ q, ∑ p', ∑ q',
          MvPolynomial.C (U p p' * A p q * U q q') * MvPolynomial.X p' * MvPolynomial.X q' := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [map_sum]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [map_mul, map_mul, kronPolyAction_C, kronPolyAction_X, kronPolyAction_X,
          Finset.mul_sum (a := MvPolynomial.C (A p q)), Finset.sum_mul]
        refine Finset.sum_congr rfl fun p' _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun q' _ ↦ by simp only [map_mul]; ring
    _ = ∑ p, ∑ p', ∑ q, ∑ q',
          MvPolynomial.C (U p p' * A p q * U q q') * MvPolynomial.X p' * MvPolynomial.X q' :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ p', ∑ p, ∑ q, ∑ q',
          MvPolynomial.C (U p p' * A p q * U q q') * MvPolynomial.X p' * MvPolynomial.X q' :=
        Finset.sum_comm
    _ = ∑ p', ∑ p, ∑ q', ∑ q,
          MvPolynomial.C (U p p' * A p q * U q q') * MvPolynomial.X p' * MvPolynomial.X q' :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ p', ∑ q', ∑ p, ∑ q,
          MvPolynomial.C (U p p' * A p q * U q q') * MvPolynomial.X p' * MvPolynomial.X q' :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ p', ∑ q', ∑ q, ∑ p,
          MvPolynomial.C (U p p' * A p q * U q q') * MvPolynomial.X p' * MvPolynomial.X q' :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ p', ∑ q', MvPolynomial.C ((Uᵀ * A * U) p' q') * MvPolynomial.X p' * MvPolynomial.X q' :=
        Finset.sum_congr rfl fun p' _ ↦ Finset.sum_congr rfl fun q' _ ↦ by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, map_sum, map_mul,
            mul_assoc]

private lemma c_mul_X_mul_X_eq_monomial {σ : Type*} (c : ℝ) (r s : σ) :
    MvPolynomial.C c * MvPolynomial.X r * MvPolynomial.X s =
      MvPolynomial.monomial (Finsupp.single r 1 + Finsupp.single s 1) c := by
  rw [MvPolynomial.X, MvPolynomial.X, mul_assoc, MvPolynomial.monomial_mul_monomial, one_mul,
    MvPolynomial.C_mul_monomial, mul_one]

private lemma coeff_quadFormPoly_diag {σ : Type*} [Fintype σ] (A : Matrix σ σ ℝ) (p : σ) :
    (quadFormPoly A).coeff (Finsupp.single p 1 + Finsupp.single p 1) = A p p := by
  classical
  rw [quadFormPoly_def]
  simp_rw [c_mul_X_mul_X_eq_monomial, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single p]
  · rw [Finset.sum_eq_single p]
    · exact ite_eq_left rfl
    · intro s _ hsp
      refine ite_eq_right fun heq ↦ ?_
      have hp := DFunLike.congr_fun heq p
      simp [hsp] at hp
    · intro hp; exact False.elim (hp (Finset.mem_univ p))
  · intro r _ hrp
    refine Finset.sum_eq_zero fun s _ ↦ ite_eq_right fun heq ↦ ?_
    have hp := DFunLike.congr_fun heq p
    by_cases hsp : s = p <;> simp [hrp, hsp] at hp
  · intro hp; exact False.elim (hp (Finset.mem_univ p))

private lemma coeff_quadFormPoly_offDiag {σ : Type*} [Fintype σ]
    (A : Matrix σ σ ℝ) {p q : σ} (hpq : p ≠ q) :
    (quadFormPoly A).coeff (Finsupp.single p 1 + Finsupp.single q 1) = A p q + A q p := by
  classical
  have hpair (r s : σ) :
      Finsupp.single r (1 : ℕ) + Finsupp.single s 1 =
        Finsupp.single p 1 + Finsupp.single q 1 ↔ (r = p ∧ s = q) ∨ (r = q ∧ s = p) := by
    refine ⟨fun heq ↦ ?_, fun h ↦ ?_⟩
    · have hp := DFunLike.congr_fun heq p
      have hq := DFunLike.congr_fun heq q
      simp only [Finsupp.add_apply, Finsupp.single_apply] at hp hq
      by_cases hrp : r = p
      · have hsp : s ≠ p := fun hsp ↦ by simp [hrp, hsp, hpq.symm] at hp
        have hsq : s = q := by by_contra hsq; simp [hrp, hpq, hsq] at hq
        exact Or.inl ⟨hrp, hsq⟩
      · have hsp : s = p := by by_contra hsp; simp [hrp, hsp, hpq.symm] at hp
        have hrq : r = q := by by_contra hrq; simp [hsp, hrq, hpq] at hq
        exact Or.inr ⟨hrq, hsp⟩
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact add_comm _ _
  rw [quadFormPoly_def]
  simp_rw [c_mul_X_mul_X_eq_monomial, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, hpair]
  rw [← Finset.sum_add_sum_compl {p, q}]
  have hcompl : ∑ r ∈ ({p, q} : Finset σ)ᶜ, ∑ s : σ,
      (if (r = p ∧ s = q) ∨ (r = q ∧ s = p) then A r s else 0) = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ Finset.sum_eq_zero fun s _ ↦ ?_
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    exact ite_eq_right (by tauto)
  rw [hcompl, add_zero, Finset.sum_pair hpq]
  have hp_row : ∑ s : σ, (if (p = p ∧ s = q) ∨ (p = q ∧ s = p) then A p s else 0) = A p q := by
    rw [Finset.sum_eq_single q]
    · exact ite_eq_left (Or.inl ⟨rfl, rfl⟩)
    · intro s _ hsq; exact ite_eq_right (by tauto)
    · intro hq; exact False.elim (hq (Finset.mem_univ q))
  have hq_row : ∑ s : σ, (if (q = p ∧ s = q) ∨ (q = q ∧ s = p) then A q s else 0) = A q p := by
    rw [Finset.sum_eq_single p]
    · exact ite_eq_left (Or.inr ⟨rfl, rfl⟩)
    · intro s _ hsp; exact ite_eq_right (by tauto)
    · intro hp; exact False.elim (hp (Finset.mem_univ p))
  rw [hp_row, hq_row]

/-- Uniqueness of the symmetric Gram matrix of a quadratic form: two real symmetric matrices
define the same quadratic polynomial if and only if they are equal. -/
theorem quadFormPoly_eq_iff_of_isSymm {σ : Type*} [Fintype σ]
    {A B : Matrix σ σ ℝ} (hA : A.IsSymm) (hB : B.IsSymm) :
    quadFormPoly A = quadFormPoly B ↔ A = B := by
  refine ⟨fun h ↦ Matrix.ext fun p q ↦ ?_, fun h ↦ h ▸ rfl⟩
  by_cases hpq : p = q
  · subst hpq
    have hc := congrArg
      (fun P : MvPolynomial σ ℝ ↦ P.coeff (Finsupp.single p 1 + Finsupp.single p 1)) h
    rwa [coeff_quadFormPoly_diag, coeff_quadFormPoly_diag] at hc
  · have hc := congrArg
      (fun P : MvPolynomial σ ℝ ↦ P.coeff (Finsupp.single p 1 + Finsupp.single q 1)) h
    rw [coeff_quadFormPoly_offDiag A hpq, coeff_quadFormPoly_offDiag B hpq] at hc
    have hAqp : A q p = A p q := congrFun (congrFun hA p) q
    have hBqp : B q p = B p q := congrFun (congrFun hB p) q
    linarith

private lemma isSumSq_exists_fin_sum {R : Type*} [CommSemiring R] {f : R} (hf : IsSumSq f) :
    ∃ (r : ℕ) (g : Fin r → R), f = ∑ i : Fin r, g i ^ 2 := by
  induction hf with
  | zero => exact ⟨0, Fin.elim0, by simp⟩
  | sq_add a _ ih =>
    obtain ⟨r, g, rfl⟩ := ih
    exact ⟨r + 1, Fin.cons a g, by rw [Fin.sum_univ_succ]; simp [sq]⟩

private lemma homogeneousComponent_two_sq_of_coeff_zero {σ : Type*}
    {p : MvPolynomial σ ℝ} (hp0 : p.coeff 0 = 0) :
    MvPolynomial.homogeneousComponent 2 (p ^ 2) = (MvPolynomial.homogeneousComponent 1 p) ^ 2 := by
  classical
  have hsq : ((MvPolynomial.homogeneousComponent 1 p) ^ 2).IsHomogeneous 2 := by
    simpa using (MvPolynomial.homogeneousComponent_isHomogeneous 1 p).pow 2
  ext d
  rw [MvPolynomial.coeff_homogeneousComponent]
  by_cases hd : d.degree = 2
  · rw [ite_eq_left hd, sq, sq, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    have hdeg : ij.1.degree + ij.2.degree = 2 := by
      rw [← map_add, Finset.mem_antidiagonal.mp hij, hd]
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
    by_cases h1d : ij.1.degree = 1
    · have h2d : ij.2.degree = 1 := by omega
      simp [h1d, h2d]
    · by_cases h1z : ij.1.degree = 0
      · have hij1 : ij.1 = 0 := (Finsupp.degree_eq_zero_iff ij.1).mp h1z
        rw [hij1, hp0]; simp
      · have h2z : ij.2.degree = 0 := by omega
        have hij2 : ij.2 = 0 := (Finsupp.degree_eq_zero_iff ij.2).mp h2z
        rw [hij2, hp0]; simp
  · rw [ite_eq_right hd, hsq.coeff_eq_zero hd]

private lemma eq_sum_linear_of_isHomogeneous_one {σ : Type*} [Fintype σ]
    {ℓ : MvPolynomial σ ℝ} (hℓ : ℓ.IsHomogeneous 1) :
    ℓ = ∑ p : σ, MvPolynomial.C (ℓ.coeff (Finsupp.single p 1)) * MvPolynomial.X p := by
  classical
  have hrhs :
      (∑ p : σ, MvPolynomial.C (ℓ.coeff (Finsupp.single p 1)) * MvPolynomial.X p).IsHomogeneous 1 :=
    MvPolynomial.IsHomogeneous.sum Finset.univ _ 1 fun p _ ↦ MvPolynomial.isHomogeneous_C_mul_X _ p
  ext d
  by_cases hd : d.degree = 1
  · have hex : ∃ p : σ, d = Finsupp.single p 1 := by
      have hne : d ≠ 0 := fun h0 ↦ by simp [h0] at hd
      obtain ⟨p, hp⟩ := Finsupp.support_nonempty_iff.mpr hne
      have hdp_pos : 0 < d p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
      have hsum : ∑ x : σ, d x = 1 := by simpa [Finsupp.degree_eq_sum] using hd
      have hdp : d p = 1 := by
        have := Finset.single_le_sum (f := fun x ↦ d x) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ p)
        omega
      refine ⟨p, Finsupp.ext fun q ↦ ?_⟩
      by_cases hqp : q = p
      · rw [hqp]; simp [hdp]
      · have hpair : d p + d q ≤ ∑ x : σ, d x := by
          simpa [Finset.sum_pair (Ne.symm hqp)] using
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({p, q} : Finset σ))
              (fun _ _ _ ↦ Nat.zero_le _)
        have hdq : d q = 0 := by omega
        rw [hdq, Finsupp.single_eq_of_ne hqp]
    obtain ⟨p, rfl⟩ := hex
    have hmon (q : σ) : MvPolynomial.C (ℓ.coeff (Finsupp.single q 1)) * MvPolynomial.X q =
        MvPolynomial.monomial (Finsupp.single q 1) (ℓ.coeff (Finsupp.single q 1)) := by
      rw [MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one]
    simp_rw [hmon, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    symm
    rw [Finset.sum_eq_single p]
    · exact ite_eq_left rfl
    · intro q _ hqp
      refine ite_eq_right fun h ↦ ?_
      have hp := DFunLike.congr_fun h p
      simp [hqp] at hp
    · intro hp; exact False.elim (hp (Finset.mem_univ p))
  · rw [hℓ.coeff_eq_zero hd, hrhs.coeff_eq_zero hd]

/-- Every homogeneous degree-2 sum-of-squares polynomial in `MvPolynomial σ ℝ` admits a positive
semidefinite Gram matrix $Q \in \mathbb{R}^{\sigma \times \sigma}$ with $f = \xi^\top Q \xi$. -/
theorem exists_posSemidef_quadFormPoly_of_isHomogeneous_two_isSumSq {σ : Type*} [Fintype σ]
    {f : MvPolynomial σ ℝ} (hf_hom : f.IsHomogeneous 2) (hf_sos : IsSumSq f) :
    ∃ Q : Matrix σ σ ℝ, Q.PosSemidef ∧ f = quadFormPoly Q := by
  obtain ⟨r, g, hfg⟩ := isSumSq_exists_fin_sum hf_sos
  have hf0 : MvPolynomial.constantCoeff f = 0 := by
    rw [MvPolynomial.constantCoeff_eq]; exact hf_hom.coeff_eq_zero (by simp)
  have hsum0 : ∑ α : Fin r, (MvPolynomial.constantCoeff (g α)) ^ 2 = 0 := by
    simpa [map_sum, map_pow, hfg] using hf0
  have hg0 (α : Fin r) : (g α).coeff 0 = 0 := by
    have hsq0 : (MvPolynomial.constantCoeff (g α)) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 α (Finset.mem_univ α)
    rw [← MvPolynomial.constantCoeff_eq]; exact sq_eq_zero_iff.mp hsq0
  let B : Matrix (Fin r) σ ℝ :=
    Matrix.of fun α p ↦ (MvPolynomial.homogeneousComponent 1 (g α)).coeff (Finsupp.single p 1)
  refine ⟨Bᵀ * B, ?_, ?_⟩
  · rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_conjTranspose_mul_self B
  · calc f
        = MvPolynomial.homogeneousComponent 2 f :=
          (MvPolynomial.homogeneousComponent_eq_self hf_hom).symm
      _ = ∑ α : Fin r, (MvPolynomial.homogeneousComponent 1 (g α)) ^ 2 := by
          rw [hfg, map_sum]
          exact Finset.sum_congr rfl fun α _ ↦ homogeneousComponent_two_sq_of_coeff_zero (hg0 α)
      _ = ∑ α : Fin r, (∑ p : σ, MvPolynomial.C (B α p) * MvPolynomial.X p) ^ 2 :=
          Finset.sum_congr rfl fun α _ ↦ congrArg (· ^ 2) <|
            eq_sum_linear_of_isHomogeneous_one (MvPolynomial.homogeneousComponent_isHomogeneous 1 _)
      _ = ∑ α : Fin r, ∑ p : σ, ∑ q : σ,
            MvPolynomial.C (B α p * B α q) * MvPolynomial.X p * MvPolynomial.X q :=
          Finset.sum_congr rfl fun α _ ↦ by
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun q _ ↦ by simp only [map_mul]; ring
      _ = ∑ p : σ, ∑ α : Fin r, ∑ q : σ,
            MvPolynomial.C (B α p * B α q) * MvPolynomial.X p * MvPolynomial.X q := Finset.sum_comm
      _ = ∑ p : σ, ∑ q : σ, ∑ α : Fin r,
            MvPolynomial.C (B α p * B α q) * MvPolynomial.X p * MvPolynomial.X q :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = quadFormPoly (Bᵀ * B) := by
          rw [quadFormPoly_def]
          exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by
            simp only [Matrix.mul_apply, Matrix.transpose_apply, map_sum, map_mul, Finset.sum_mul]

/-- If $\mathcal{Q} \in \mathrm{PSD}_M^m$ is a Gram tensor for $f$ whose tubes lie in the
equivariant subspace $W_\rho$, then $f$ is a homogeneous degree-2 sum-of-squares polynomial
invariant under $(I_m \otimes \rho(g))$. -/
theorem isSumSq_and_invariant_of_gramTensor_equivariant {G : Type*} [Monoid G] {m s n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) ℝ} (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ)
    {d : Fin s → ℕ} {hd : ∑ j : Fin s, d j = n₃}
    {ρ : G →* Matrix.GeneralLinearGroup (Fin n₃) ℝ}
    (hρ_orth : ∀ g : G, (ρ g : Matrix (Fin n₃) (Fin n₃) ℝ) ∈ Matrix.orthogonalGroup (Fin n₃) ℝ)
    (hM_sa : IsSymmetryAdaptedMatrix (orthogonalToGL hM) d hd ρ)
    {Q : Fin m → Fin m → Fin n₃ → ℝ} {f : MvPolynomial (Fin m × Fin n₃) ℝ}
    (hGram : IsGramTensor M (quadVarVec m n₃) Q f)
    (hW : ∀ i j : Fin m, tubeOf Q i j ∈ equivariantTubeSubspace ℝ d hd (orthogonalToGL hM)) :
    f.IsHomogeneous 2 ∧ IsSumSq f ∧ ∀ g : G, kronPolyAction ρ g f = f := by
  have hf_quad : f = quadFormPoly (kronMatRep M Q) := by
    rw [hGram.2, gramTensorEval_quadVarVec_eq_quadFormPoly]
  refine ⟨hf_quad ▸ isHomogeneous_quadFormPoly _, hGram.isSumSq hM, fun g ↦ ?_⟩
  rw [hf_quad, kronPolyAction_quadFormPoly]
  congr 1
  let R : Matrix (Fin n₃) (Fin n₃) ℝ := ρ g
  let U : Matrix (Fin m × Fin n₃) (Fin m × Fin n₃) ℝ := (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ R
  have hcomm : kronMatRep M Q * U = U * kronMatRep M Q := by
    have hblk (i j : Fin m) : tubalRep M (tubeOf Q i j) * R = R * tubalRep M (tubeOf Q i j) := by
      have heq := (isRepEquivariant_tubeStarM_iff_mem_equivariantTubeSubspace hM_sa
        (tubeOf Q i j)).mpr (hW i j)
      rw [coe_orthogonalToGL] at heq
      exact (isRepEquivariant_tubeStarM_iff_commute ρ M (tubeOf Q i j)).mp heq g
    ext ⟨i, k⟩ ⟨j, l⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, U, Matrix.kroneckerMap_apply,
      Matrix.one_apply]
    have hL : (∑ i' : Fin m, ∑ k' : Fin n₃,
        kronMatRep M Q (i, k) (i', k') * ((if i' = j then 1 else 0) * R k' l)) =
        (tubalRep M (tubeOf Q i j) * R) k l := by
      rw [Finset.sum_eq_single j]
      · simp [Matrix.mul_apply, kronMatRep_apply, tubalRep_def, vec_def]
      · intro i' _ hi'; simp [hi']
      · intro hj; exact False.elim (hj (Finset.mem_univ j))
    have hR : (∑ i' : Fin m, ∑ k' : Fin n₃,
        (if i = i' then 1 else 0) * R k k' * kronMatRep M Q (i', k') (j, l)) =
        (R * tubalRep M (tubeOf Q i j)) k l := by
      rw [Finset.sum_eq_single i]
      · simp [Matrix.mul_apply, kronMatRep_apply, tubalRep_def, vec_def]
      · intro i' _ hi'; simp [hi'.symm]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    rw [hL, hR, hblk i j]
  have hUTU : Uᵀ * U = 1 := by
    have hRTR : Rᵀ * R = 1 := (Matrix.mem_orthogonalGroup_iff' (A := R)).mp (hρ_orth g)
    have htr : Uᵀ = (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Rᵀ := by
      rw [Matrix.transpose_kronecker, Matrix.transpose_one]
    rw [htr, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hRTR, Matrix.one_kronecker_one]
  calc Uᵀ * kronMatRep M Q * U
      = Uᵀ * (kronMatRep M Q * U) := Matrix.mul_assoc _ _ _
    _ = Uᵀ * (U * kronMatRep M Q) := by rw [hcomm]
    _ = (Uᵀ * U) * kronMatRep M Q := (Matrix.mul_assoc _ _ _).symm
    _ = kronMatRep M Q := by rw [hUTU, Matrix.one_mul]

/-- When every irreducible block in the symmetry-adapted decomposition of $\mathbb{R}^{n_3}$
appears with multiplicity at most one, every $(I_m \otimes \rho(g))$-invariant SOS quadratic form
admits a $\star_M$-PSD Gram tensor with all tubes in $W_\rho$. -/
theorem exists_equivariant_gramTensor_of_isSumSq_and_invariant {G : Type*} [Monoid G] {m s n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) ℝ} (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ)
    {d : Fin s → ℕ} {hd : ∑ j : Fin s, d j = n₃}
    {ρ : G →* Matrix.GeneralLinearGroup (Fin n₃) ℝ}
    (hρ_orth : ∀ g : G, (ρ g : Matrix (Fin n₃) (Fin n₃) ℝ) ∈ Matrix.orthogonalGroup (Fin n₃) ℝ)
    (hM_sa : IsSymmetryAdaptedMatrix (orthogonalToGL hM) d hd ρ)
    (hmult : Pairwise fun j₁ j₂ : Fin s ↦
      IsEmpty ((adaptedBlockRep (orthogonalToGL hM) d hd ρ hM_sa.blockDiag j₁).Equiv
        (adaptedBlockRep (orthogonalToGL hM) d hd ρ hM_sa.blockDiag j₂)))
    {f : MvPolynomial (Fin m × Fin n₃) ℝ}
    (hf_hom : f.IsHomogeneous 2) (hf_sos : IsSumSq f)
    (hf_inv : ∀ g : G, kronPolyAction ρ g f = f) :
    ∃ Q : Fin m → Fin m → Fin n₃ → ℝ,
      IsGramTensor M (quadVarVec m n₃) Q f ∧
        ∀ i j : Fin m, tubeOf Q i j ∈ equivariantTubeSubspace ℝ d hd (orthogonalToGL hM) := by
  obtain ⟨Qmat, hQpsd, hfeq⟩ :=
    exists_posSemidef_quadFormPoly_of_isHomogeneous_two_isSumSq hf_hom hf_sos
  have hQsymm : Qmat.IsSymm := by
    simpa [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial] using hQpsd.isHermitian.eq
  have hQ_inv (g : G) :
      let U := (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ (ρ g : Matrix (Fin n₃) (Fin n₃) ℝ)
      Uᵀ * Qmat * U = Qmat := by
    intro U
    have hUsymm : (Uᵀ * Qmat * U).IsSymm := by
      change (Uᵀ * Qmat * U)ᵀ = Uᵀ * Qmat * U
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hQsymm.eq,
        Matrix.mul_assoc]
    have hpoly : quadFormPoly (Uᵀ * Qmat * U) = quadFormPoly Qmat := by
      rw [← kronPolyAction_quadFormPoly ρ g Qmat, ← hfeq, hf_inv g]
    exact (quadFormPoly_eq_iff_of_isSymm hUsymm hQsymm).mp hpoly
  let Qblk (i j : Fin m) : Matrix (Fin n₃) (Fin n₃) ℝ := Matrix.of fun k l ↦ Qmat (i, k) (j, l)
  have hblk_comm (i j : Fin m) (g : G) :
      Qblk i j * (ρ g : Matrix (Fin n₃) (Fin n₃) ℝ) =
        (ρ g : Matrix (Fin n₃) (Fin n₃) ℝ) * Qblk i j := by
    let R : Matrix (Fin n₃) (Fin n₃) ℝ := ρ g
    let U : Matrix (Fin m × Fin n₃) (Fin m × Fin n₃) ℝ := (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ R
    have hUUT : U * Uᵀ = 1 := by
      have hRRT : R * Rᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (A := R)).mp (hρ_orth g)
      have htr : Uᵀ = (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Rᵀ := by
        rw [Matrix.transpose_kronecker, Matrix.transpose_one]
      rw [htr, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hRRT, Matrix.one_kronecker_one]
    have hUcomm : Qmat * U = U * Qmat := by
      calc Qmat * U
          = (U * Uᵀ) * Qmat * U := by rw [hUUT, Matrix.one_mul]
        _ = U * (Uᵀ * Qmat * U) := by simp only [Matrix.mul_assoc]
        _ = U * Qmat := by rw [hQ_inv g]
    ext k l
    have hent := congrFun (congrFun hUcomm (i, k)) (j, l)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, U, Matrix.kroneckerMap_apply,
      Matrix.one_apply] at hent
    have hL : (∑ i' : Fin m, ∑ k' : Fin n₃,
        Qmat (i, k) (i', k') * ((if i' = j then 1 else 0) * R k' l)) = (Qblk i j * R) k l := by
      rw [Finset.sum_eq_single j]
      · simp [Qblk, Matrix.mul_apply]
      · intro i' _ hi'; simp [hi']
      · intro hj; exact False.elim (hj (Finset.mem_univ j))
    have hR : (∑ i' : Fin m, ∑ k' : Fin n₃,
        (if i = i' then 1 else 0) * R k k' * Qmat (i', k') (j, l)) = (R * Qblk i j) k l := by
      rw [Finset.sum_eq_single i]
      · simp [Qblk, Matrix.mul_apply]
      · intro i' _ hi'; simp [hi'.symm]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    exact (hL.symm.trans hent).trans hR
  choose q hq_mem hq_rep using fun i j ↦
    exists_tubalRep_mem_equivariantTubeSubspace_of_commute_of_pairwise hM_sa hmult (hblk_comm i j)
  let Q : Fin m → Fin m → Fin n₃ → ℝ := fun i j k ↦ q i j 0 0 k
  have htube (i j : Fin m) : tubeOf Q i j = q i j := by
    ext a b _; rw [Subsingleton.elim a 0, Subsingleton.elim b 0]; rfl
  have hkron : kronMatRep M Q = Qmat := by
    ext ⟨i, k⟩ ⟨j, l⟩
    have hrep := congrFun (congrFun (hq_rep i j) k) l
    simpa only [coe_orthogonalToGL, tubalRep_def, ← htube i j, vec_def, tubeOf_apply,
      ← kronMatRep_apply, Qblk, Matrix.of_apply] using hrep
  refine ⟨Q, ⟨?_, ?_⟩, fun i j ↦ htube i j ▸ hq_mem i j⟩
  · rw [isStarMPSD_iff_posSemidef_kronMatRep hM, hkron]; exact hQpsd
  · rw [gramTensorEval_quadVarVec_eq_quadFormPoly, hkron, hfeq]

/-- Equivalence between $(I_m \otimes \rho(g))$-invariant SOS quadratic forms and equivariant
$\star_M$-PSD Gram tensors when every irreducible block has multiplicity at most one. -/
theorem isSumSq_and_invariant_iff_exists_equivariant_gramTensor {G : Type*} [Monoid G] {m s n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) ℝ} (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ)
    {d : Fin s → ℕ} {hd : ∑ j : Fin s, d j = n₃}
    {ρ : G →* Matrix.GeneralLinearGroup (Fin n₃) ℝ}
    (hρ_orth : ∀ g : G, (ρ g : Matrix (Fin n₃) (Fin n₃) ℝ) ∈ Matrix.orthogonalGroup (Fin n₃) ℝ)
    (hM_sa : IsSymmetryAdaptedMatrix (orthogonalToGL hM) d hd ρ)
    (hmult : Pairwise fun j₁ j₂ : Fin s ↦
      IsEmpty ((adaptedBlockRep (orthogonalToGL hM) d hd ρ hM_sa.blockDiag j₁).Equiv
        (adaptedBlockRep (orthogonalToGL hM) d hd ρ hM_sa.blockDiag j₂)))
    (f : MvPolynomial (Fin m × Fin n₃) ℝ) :
    (f.IsHomogeneous 2 ∧ IsSumSq f ∧ ∀ g : G, kronPolyAction ρ g f = f) ↔
      ∃ Q : Fin m → Fin m → Fin n₃ → ℝ,
        IsGramTensor M (quadVarVec m n₃) Q f ∧
          ∀ i j : Fin m, tubeOf Q i j ∈ equivariantTubeSubspace ℝ d hd (orthogonalToGL hM) :=
  ⟨fun ⟨hhom, hsos, hinv⟩ ↦
    exists_equivariant_gramTensor_of_isSumSq_and_invariant hM hρ_orth hM_sa hmult hhom hsos hinv,
    fun ⟨_, hGram, hW⟩ ↦
      isSumSq_and_invariant_of_gramTensor_equivariant hM hρ_orth hM_sa hGram hW⟩

end InvariantQuadraticForms

end Papers.arxiv_2507_12729
