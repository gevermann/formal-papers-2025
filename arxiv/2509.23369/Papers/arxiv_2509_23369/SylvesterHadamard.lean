module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Derek Courchesne, Sébastien Tremblay,
   "Binary Representation in Multicomplex and Clifford Algebras", arXiv:2509.23369 (v1),
   https://arxiv.org/abs/2509.23369. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
public import Papers.arxiv_2509_23369.DiagonalBasis
public import Papers.arxiv_2509_23369.HypercomplexXOR

/-!
# Sylvester-Hadamard Matrices and Constructive Diagonal Basis

Formalization of Subsection 5.1 of Derek Courchesne and Sébastien Tremblay,
*Binary Representation in Multicomplex and Clifford Algebras*, `arXiv:2509.23369v1`
(`main.tex:626-762`).

## Main declarations

- `sylvesterHadamard`, `sylvesterHadamard_isHadamard`: the `2 ^ n × 2 ^ n` Sylvester-Hadamard
  matrix `H_n = [(-1) ^ bitInner n p q]` (`main.tex:629-642`), with `sylvesterHadamard_transpose`,
  `sylvesterHadamard_mul_self`, and Mathlib's `Matrix.IsHadamard`.
- `bitInner_orthogonality`: orthogonality of binary inner product characters
  `∑ k, (-1) ^ bitInner n p k * (-1) ^ bitInner n k q = if p = q then 2 ^ n else 0`
  (Proposition 20, `main.tex:643-672`).
- `hadamardSolutionMatrix`, `hadamardSolutionMatrix_conjTranspose_mul_self`, and
  `hadamardSolutionMatrix_isHadamard`: column-scaled Sylvester-Hadamard matrix
  `T_n = [ν q * (-1) ^ bitInner n p q]` satisfying `T_nᴴ * T_n = 2 ^ n • 1` and
  `Matrix.IsHadamard` when `‖ν q‖ = 1` (Proposition 21, `main.tex:673-689`).
- `hadamardSolutionInv`: explicit inverse `(2 ^ n)⁻¹ * (ν p)⁻¹ * (-1) ^ bitInner n p q` over a
  field with `(2 : K) ≠ 0` and `ν p ≠ 0`.
- `hadamardDiagBasis`, `hadamardDiagBasis_isDiagBasis`,
  `exists_diagBasis_of_comm_hypercomplex`, `exists_diagBasis_of_comm_hypercomplex_of_sqRoots`,
  `exists_diagBasis_complex_comm_hypercomplex`, `exists_diagBasis_real_multiperplex`, and
  `not_isDiagBasis_principal_branch_bicomplex`:
  constructive diagonalization of commutative hypercomplex algebras with nonvanishing unit squares
  via `T_n` (Theorem 22 and Remark 23, `main.tex:690-762`), together with the sign-choice
  counterexample on `PreMulticomplex ℂ 0 2`.

## Source correspondence

- `main.tex:629-642` (Eq. (17)–(18)):
  `sylvesterHadamard`, `sylvesterHadamard_transpose`, `sylvesterHadamard_mul_self`,
  `sylvesterHadamard_isHadamard`.
- `main.tex:643-672` (Proposition 20):
  `bitInner_orthogonality`.
- `main.tex:673-689` (Proposition 21):
  `hadamardSolutionMatrix`, `hadamardSolutionMatrix_conjTranspose_mul_self`,
  `hadamardSolutionMatrix_isHadamard`.
- `main.tex:690-759` (Theorem 22):
  `nuOfRoots`, `hadamardDiagBasis`, `hadamardDiagBasis_isDiagBasis`,
  `exists_diagBasis_of_comm_hypercomplex`, `exists_diagBasis_of_comm_hypercomplex_of_sqRoots`,
  `exists_diagBasis_complex_comm_hypercomplex`, `not_isDiagBasis_principal_branch_bicomplex`.
- `main.tex:760-762` (Remark 23): `exists_diagBasis_real_multiperplex`.

## Formalization Notes

Theorem 22 (`main.tex:690-695`) asserts the existence of a diagonal basis with change-of-coordinates
matrix `T_n := [ν_q (-1)^{⟨p, q⟩}]` satisfying `ν_q^2 = s(q, q)`, and its proof chooses
`ν_q ∈ {1, i}` (`main.tex:697`) and deduces in Eq. (21) (`main.tex:724`)
`ν_{q+2^n} = \sqrt{s(2^n,2^n)s(q,q)} = ν_{2^n} ν_q`.
The existential theorem holds unconditionally over `ℂ`
(`exists_diagBasis_complex_comm_hypercomplex`) and over any field `K` with `(2 : K) ≠ 0` in which
each `h.sqSign i` has a square root (`exists_diagBasis_of_comm_hypercomplex_of_sqRoots`). However,
for the commutative hypercomplex algebra `𝕄_{0,2}(ℂ)` (`u₁^2 = u₂^2 = -1`), taking an arbitrary root
choice `ν = (1, i, i, 1)` satisfies `ν_q ∈ {1, i}` and `ν_q^2 = s(q, q)` for all `q`, yet violates
`ν_{q+2^n} = ν_{2^n} ν_q` at `q = 1` (`ν₃ = 1 ≠ -1 = ν₂ ν₁`) and fails to produce a diagonal basis
(`not_isDiagBasis_principal_branch_bicomplex`). Requiring `ν₀ = 1` and disjoint-bit
multiplicativity `ν(p ⊕ q) = ν(p) ν(q)` when `p ∧ q = 0` (`nuOfRoots`) restores the constructive
statement (`hadamardDiagBasis_isDiagBasis`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2509_23369

open scoped Matrix

section HalfSplit

@[simp]
private lemma val_lowHalf (n : ℕ) (p : Fin (2 ^ n)) : (lowHalf n p).1 = p.1 :=
  rfl

@[simp]
private lemma val_highHalf (n : ℕ) (p : Fin (2 ^ n)) : (highHalf n p).1 = p.1 + 2 ^ n :=
  rfl

/-- Equivalence splitting `Fin (2 ^ (n + 1))` into its lower half `lowHalf n` and upper half
`highHalf n`. -/
def halfSumEquiv (n : ℕ) : Fin (2 ^ n) ⊕ Fin (2 ^ n) ≃ Fin (2 ^ (n + 1)) where
  toFun
    | Sum.inl p => lowHalf n p
    | Sum.inr p => highHalf n p
  invFun x :=
    if h : x.1 < 2 ^ n then Sum.inl ⟨x.1, h⟩
    else Sum.inr ⟨x.1 - 2 ^ n, by
      have hx : x.1 < 2 * 2 ^ n := by simpa [pow_succ'] using x.2
      omega⟩
  left_inv
    | Sum.inl p => by simp [p.2]
    | Sum.inr p => by
      have hge : ¬ (p.1 + 2 ^ n < 2 ^ n) := by omega
      simp [hge]
  right_inv x := by
    by_cases h : x.1 < 2 ^ n
    · simp only [h, ↓reduceDIte]
      ext
      simp
    · simp only [h, ↓reduceDIte]
      ext
      simp
      omega

/-- Splitting a sum over `Fin (2 ^ (n + 1))` into sums over the lower half and upper half. -/
theorem sum_fin_two_pow_succ {M : Type*} [AddCommMonoid M] (n : ℕ)
    (f : Fin (2 ^ (n + 1)) → M) :
    ∑ k : Fin (2 ^ (n + 1)), f k =
      (∑ k : Fin (2 ^ n), f (lowHalf n k)) + (∑ k : Fin (2 ^ n), f (highHalf n k)) := by
  rw [← (halfSumEquiv n).sum_comp, Fintype.sum_sum_type]
  simp [halfSumEquiv]

/-- Every element of `Fin (2 ^ (n + 1))` lies in the image of `lowHalf n` or `highHalf n`. -/
theorem eq_lowHalf_or_highHalf (n : ℕ) (x : Fin (2 ^ (n + 1))) :
    (∃ p : Fin (2 ^ n), x = lowHalf n p) ∨ (∃ p : Fin (2 ^ n), x = highHalf n p) := by
  rcases hx : (halfSumEquiv n).symm x with p | p
  · left
    refine ⟨p, ?_⟩
    have happ : halfSumEquiv n ((halfSumEquiv n).symm x) = x := (halfSumEquiv n).apply_symm_apply x
    rw [hx] at happ
    exact happ.symm
  · right
    refine ⟨p, ?_⟩
    have happ : halfSumEquiv n ((halfSumEquiv n).symm x) = x := (halfSumEquiv n).apply_symm_apply x
    rw [hx] at happ
    exact happ.symm

/-- `lowHalf n` is injective. -/
theorem lowHalf_injective (n : ℕ) : Function.Injective (lowHalf n) := by
  intro p q h
  ext
  simpa using congr_arg Fin.val h

/-- `highHalf n` is injective. -/
theorem highHalf_injective (n : ℕ) : Function.Injective (highHalf n) := by
  intro p q h
  ext
  have hv : (highHalf n p).1 = (highHalf n q).1 := congr_arg Fin.val h
  simp only [val_highHalf] at hv
  omega

/-- Images of `lowHalf n` and `highHalf n` are disjoint. -/
theorem lowHalf_ne_highHalf (n : ℕ) (p q : Fin (2 ^ n)) :
    lowHalf n p ≠ highHalf n q := by
  intro h
  have hv : (lowHalf n p).1 = (highHalf n q).1 := congr_arg Fin.val h
  simp only [val_lowHalf, val_highHalf] at hv
  have hp := p.2
  omega

end HalfSplit

section SylvesterHadamard

/-- The `2 ^ n × 2 ^ n` Sylvester-Hadamard matrix `H_n` with `(p, q)`-entry
`(-1) ^ bitInner n p q`. -/
@[expose] def sylvesterHadamard (K : Type*) [CommRing K] (n : ℕ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) K :=
  Matrix.of fun p q ↦ (-1 : K) ^ bitInner n p q

theorem sylvesterHadamard_def (K : Type*) [CommRing K] (n : ℕ) :
    sylvesterHadamard K n = Matrix.of fun p q ↦ (-1 : K) ^ bitInner n p q :=
  rfl

@[simp]
theorem sylvesterHadamard_apply (K : Type*) [CommRing K] (n : ℕ) (p q : Fin (2 ^ n)) :
    sylvesterHadamard K n p q = (-1 : K) ^ bitInner n p q :=
  rfl

/-- Symmetry of the Sylvester-Hadamard matrix: `H_nᵀ = H_n`. -/
theorem sylvesterHadamard_transpose (K : Type*) [CommRing K] (n : ℕ) :
    (sylvesterHadamard K n)ᵀ = sylvesterHadamard K n := by
  ext p q
  simp [Matrix.transpose_apply, bitInner_comm]

/-- Orthogonality of binary inner product characters over any commutative ring `K`. -/
theorem bitInner_orthogonality (K : Type*) [CommRing K] :
    ∀ (n : ℕ) (p q : Fin (2 ^ n)),
      ∑ k : Fin (2 ^ n), (-1 : K) ^ bitInner n p k * (-1 : K) ^ bitInner n k q =
        if p = q then (2 ^ n : K) else 0
  | 0, p, q => by
    have hpq : p = q := by
      ext
      have hp := p.2
      have hq := q.2
      simp only [pow_zero] at hp hq
      omega
    subst hpq
    simp
  | n + 1, p, q => by
    rw [sum_fin_two_pow_succ]
    have hneg_mul : ∀ a b : ℕ, (-1 : K) ^ a * (-1 : K) ^ (b + 1) =
        -((-1 : K) ^ a * (-1 : K) ^ b) := fun a b ↦ by
      rw [pow_succ, mul_neg, mul_one, mul_neg]
    have hmul_neg : ∀ a b : ℕ, (-1 : K) ^ (a + 1) * (-1 : K) ^ b =
        -((-1 : K) ^ a * (-1 : K) ^ b) := fun a b ↦ by
      rw [pow_succ, mul_neg, mul_one, neg_mul]
    have hneg_neg : ∀ a b : ℕ, (-1 : K) ^ (a + 1) * (-1 : K) ^ (b + 1) =
        (-1 : K) ^ a * (-1 : K) ^ b := fun a b ↦ by
      rw [hneg_mul, hmul_neg, neg_neg]
    rcases eq_lowHalf_or_highHalf n p with ⟨p₀, rfl⟩ | ⟨p₀, rfl⟩ <;>
      rcases eq_lowHalf_or_highHalf n q with ⟨q₀, rfl⟩ | ⟨q₀, rfl⟩
    · simp only [bitInner_lowHalf_lowHalf, bitInner_lowHalf_highHalf, bitInner_highHalf_lowHalf,
        bitInner_orthogonality K n p₀ q₀, (lowHalf_injective n).eq_iff]
      split_ifs <;> simp [pow_succ, mul_two]
    · simp only [bitInner_lowHalf_lowHalf, bitInner_lowHalf_highHalf, bitInner_highHalf_highHalf,
        hneg_mul, Finset.sum_neg_distrib, add_neg_cancel, lowHalf_ne_highHalf]
      simp
    · simp only [bitInner_highHalf_lowHalf, bitInner_lowHalf_lowHalf, bitInner_highHalf_highHalf,
        hmul_neg, Finset.sum_neg_distrib, add_neg_cancel, (lowHalf_ne_highHalf n q₀ p₀).symm]
      simp
    · simp only [bitInner_highHalf_lowHalf, bitInner_lowHalf_highHalf, bitInner_highHalf_highHalf,
        hneg_neg, bitInner_orthogonality K n p₀ q₀, (highHalf_injective n).eq_iff]
      split_ifs <;> simp [pow_succ, mul_two]

/-- Fundamental Hadamard identity `H_n * H_n = 2 ^ n • 1` over any commutative ring `K`. -/
theorem sylvesterHadamard_mul_self (K : Type*) [CommRing K] (n : ℕ) :
    sylvesterHadamard K n * sylvesterHadamard K n =
      (2 ^ n : K) • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) K) := by
  ext p q
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simpa [sylvesterHadamard_apply, mul_boole] using bitInner_orthogonality K n p q

/-- The Sylvester-Hadamard matrix `sylvesterHadamard K n` satisfies Mathlib's `Matrix.IsHadamard`
whenever `K` is a commutative ring with trivial `star`. -/
theorem sylvesterHadamard_isHadamard (K : Type*) [CommRing K] [StarRing K] [TrivialStar K]
    (n : ℕ) :
    (sylvesterHadamard K n).IsHadamard where
  apply_mem p q := by
    rw [sylvesterHadamard_apply, Unitary.mem_iff, star_trivial, ← sq]
    simp [← pow_mul]
  mul_conjTranspose := by
    have hct : (sylvesterHadamard K n)ᴴ = (sylvesterHadamard K n)ᵀ := by
      ext p q
      simp [Matrix.conjTranspose_apply, star_trivial]
    rw [hct, sylvesterHadamard_transpose, sylvesterHadamard_mul_self, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_ofNat]
  conjTranspose_mul := by
    have hct : (sylvesterHadamard K n)ᴴ = (sylvesterHadamard K n)ᵀ := by
      ext p q
      simp [Matrix.conjTranspose_apply, star_trivial]
    rw [hct, sylvesterHadamard_transpose, sylvesterHadamard_mul_self, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_ofNat]

end SylvesterHadamard

section HadamardSolutionMatrix

/-- The Hadamard-solution matrix `T_n = [ν q * (-1) ^ bitInner n p q]` obtained by scaling column
`q` of `sylvesterHadamard K n` by `ν q`. -/
@[expose] def hadamardSolutionMatrix {K : Type*} [CommRing K] {n : ℕ} (ν : Fin (2 ^ n) → K) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) K :=
  Matrix.of fun p q ↦ ν q * (-1 : K) ^ bitInner n p q

theorem hadamardSolutionMatrix_def {K : Type*} [CommRing K] {n : ℕ} (ν : Fin (2 ^ n) → K) :
    hadamardSolutionMatrix ν = Matrix.of fun p q ↦ ν q * (-1 : K) ^ bitInner n p q :=
  rfl

@[simp]
theorem hadamardSolutionMatrix_apply {K : Type*} [CommRing K] {n : ℕ} (ν : Fin (2 ^ n) → K)
    (p q : Fin (2 ^ n)) :
    hadamardSolutionMatrix ν p q = ν q * (-1 : K) ^ bitInner n p q :=
  rfl

/-- When `ν = 1`, `hadamardSolutionMatrix` reduces to `sylvesterHadamard`. -/
theorem hadamardSolutionMatrix_one (K : Type*) [CommRing K] (n : ℕ) :
    hadamardSolutionMatrix (fun _ : Fin (2 ^ n) ↦ (1 : K)) = sylvesterHadamard K n := by
  ext p q
  simp

/-- Over `ℂ`, if `‖ν q‖ = 1` for every `q`, then `T_nᴴ * T_n = 2 ^ n • 1`. -/
theorem hadamardSolutionMatrix_conjTranspose_mul_self {n : ℕ} {ν : Fin (2 ^ n) → ℂ}
    (hν : ∀ q : Fin (2 ^ n), ‖ν q‖ = 1) :
    (hadamardSolutionMatrix ν)ᴴ * hadamardSolutionMatrix ν =
      (2 ^ n : ℂ) • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) := by
  ext p q
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hterm : ∀ k : Fin (2 ^ n),
      (hadamardSolutionMatrix ν)ᴴ p k * hadamardSolutionMatrix ν k q =
        (star (ν p) * ν q) * ((-1 : ℂ) ^ bitInner n p k * (-1 : ℂ) ^ bitInner n k q) := by
    intro k
    rw [Matrix.conjTranspose_apply, hadamardSolutionMatrix_apply, hadamardSolutionMatrix_apply]
    simp only [star_mul', star_pow, star_neg, star_one, bitInner_comm n k p]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [bitInner_orthogonality ℂ n p q]
  split_ifs with hpq
  · subst hpq
    have hnorm : star (ν p) * ν p = 1 := by
      rw [RCLike.star_def, Complex.conj_mul', hν p]
      norm_num
    rw [hnorm, one_mul, mul_one]
  · simp

/-- Over `ℂ`, if `‖ν q‖ = 1` for every `q`, then `hadamardSolutionMatrix ν` is a complex Hadamard
matrix in the sense of Mathlib's `Matrix.IsHadamard`. -/
theorem hadamardSolutionMatrix_isHadamard {n : ℕ} {ν : Fin (2 ^ n) → ℂ}
    (hν : ∀ q : Fin (2 ^ n), ‖ν q‖ = 1) :
    (hadamardSolutionMatrix ν).IsHadamard := by
  rw [← Matrix.isHadamard_conjTranspose_iff]
  refine Matrix.IsHadamard.of_mul_conjTranspose (fun p q ↦ ?_) ?_ ?_
  · rw [Unitary.mem_iff, Matrix.conjTranspose_apply, hadamardSolutionMatrix_apply, star_star]
    have hq : star (ν p) * ν p = 1 := by
      rw [RCLike.star_def, Complex.conj_mul', hν p]; norm_num
    have hsign : star ((-1 : ℂ) ^ bitInner n q p) * (-1 : ℂ) ^ bitInner n q p = 1 := by
      simp [← pow_add, ← two_mul, pow_mul]
    have hmul :
        (ν p * (-1 : ℂ) ^ bitInner n q p) * star (ν p * (-1 : ℂ) ^ bitInner n q p) = 1 := by
      calc (ν p * (-1 : ℂ) ^ bitInner n q p) * star (ν p * (-1 : ℂ) ^ bitInner n q p)
          = (star (ν p) * ν p) *
              (star ((-1 : ℂ) ^ bitInner n q p) * (-1 : ℂ) ^ bitInner n q p) := by
            rw [star_mul']; ring
        _ = 1 := by rw [hq, hsign, mul_one]
    exact ⟨hmul, by rw [mul_comm, hmul]⟩
  · rw [Matrix.conjTranspose_conjTranspose, hadamardSolutionMatrix_conjTranspose_mul_self hν,
      Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  · rw [Fintype.card_fin]
    exact IsRegular.of_ne_zero (Nat.cast_ne_zero.mpr (by positivity))

/-- Explicit inverse `(T_n)⁻¹` of `hadamardSolutionMatrix ν` over a field `K`, with `(p, q)`-entry
`(2 ^ n)⁻¹ * (ν p)⁻¹ * (-1) ^ bitInner n p q`. -/
@[expose] def hadamardSolutionInv {K : Type*} [Field K] {n : ℕ} (ν : Fin (2 ^ n) → K) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) K :=
  Matrix.of fun p q ↦ (2 ^ n : K)⁻¹ * (ν p)⁻¹ * (-1 : K) ^ bitInner n p q

theorem hadamardSolutionInv_def {K : Type*} [Field K] {n : ℕ} (ν : Fin (2 ^ n) → K) :
    hadamardSolutionInv ν =
      Matrix.of fun p q ↦ (2 ^ n : K)⁻¹ * (ν p)⁻¹ * (-1 : K) ^ bitInner n p q :=
  rfl

@[simp]
theorem hadamardSolutionInv_apply {K : Type*} [Field K] {n : ℕ} (ν : Fin (2 ^ n) → K)
    (p q : Fin (2 ^ n)) :
    hadamardSolutionInv ν p q = (2 ^ n : K)⁻¹ * (ν p)⁻¹ * (-1 : K) ^ bitInner n p q :=
  rfl

/-- Left inverse property `hadamardSolutionInv ν * hadamardSolutionMatrix ν = 1` when `(2 : K) ≠ 0`
and `ν q ≠ 0` for all `q`. -/
theorem hadamardSolutionInv_mul_self {K : Type*} [Field K] {n : ℕ} (h2 : (2 : K) ≠ 0)
    {ν : Fin (2 ^ n) → K} (hν : ∀ q : Fin (2 ^ n), ν q ≠ 0) :
    hadamardSolutionInv ν * hadamardSolutionMatrix ν = 1 := by
  ext p q
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm : ∀ k : Fin (2 ^ n),
      hadamardSolutionInv ν p k * hadamardSolutionMatrix ν k q =
        ((2 ^ n : K)⁻¹ * (ν p)⁻¹ * ν q) *
          ((-1 : K) ^ bitInner n p k * (-1 : K) ^ bitInner n k q) := fun k ↦ by
    simp only [hadamardSolutionInv_apply, hadamardSolutionMatrix_apply]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [bitInner_orthogonality K n p q]
  split_ifs with hpq
  · subst hpq
    calc ((2 ^ n : K)⁻¹ * (ν p)⁻¹ * ν p) * (2 ^ n : K)
        = ((2 ^ n : K)⁻¹ * (2 ^ n : K)) * ((ν p)⁻¹ * ν p) := by ring
      _ = 1 := by rw [inv_mul_cancel₀ (pow_ne_zero n h2), inv_mul_cancel₀ (hν p), mul_one]
  · simp

/-- Right inverse property `hadamardSolutionMatrix ν * hadamardSolutionInv ν = 1` when `(2 : K) ≠ 0`
and `ν q ≠ 0` for all `q`. -/
theorem hadamardSolutionMatrix_mul_inv {K : Type*} [Field K] {n : ℕ} (h2 : (2 : K) ≠ 0)
    {ν : Fin (2 ^ n) → K} (hν : ∀ q : Fin (2 ^ n), ν q ≠ 0) :
    hadamardSolutionMatrix ν * hadamardSolutionInv ν = 1 := by
  ext p q
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm : ∀ k : Fin (2 ^ n),
      hadamardSolutionMatrix ν p k * hadamardSolutionInv ν k q =
        (2 ^ n : K)⁻¹ * ((-1 : K) ^ bitInner n p k * (-1 : K) ^ bitInner n k q) := by
    intro k
    simp only [hadamardSolutionMatrix_apply, hadamardSolutionInv_apply]
    calc ν k * (-1 : K) ^ bitInner n p k * ((2 ^ n : K)⁻¹ * (ν k)⁻¹ * (-1 : K) ^ bitInner n k q)
        = (2 ^ n : K)⁻¹ * (ν k * (ν k)⁻¹) *
            ((-1 : K) ^ bitInner n p k * (-1 : K) ^ bitInner n k q) := by ring
      _ = (2 ^ n : K)⁻¹ * ((-1 : K) ^ bitInner n p k * (-1 : K) ^ bitInner n k q) := by
          rw [mul_inv_cancel₀ (hν k), mul_one]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [bitInner_orthogonality K n p q]
  split_ifs with hpq
  · subst hpq
    exact inv_mul_cancel₀ (pow_ne_zero n h2)
  · simp

end HadamardSolutionMatrix

section ConstructiveDiagonalBasis

/-- Multiplicative column-scaling profile `ν_q = ∏ j, μ j ^ (bin n q j).1` generated by square roots
`μ : Fin n → K` of the quadratic unit signs. -/
@[expose] def nuOfRoots {K : Type*} [CommRing K] {n : ℕ} (μ : Fin n → K) (q : Fin (2 ^ n)) : K :=
  ∏ j : Fin n, μ j ^ (bin n q j).1

theorem nuOfRoots_def {K : Type*} [CommRing K] {n : ℕ} (μ : Fin n → K) (q : Fin (2 ^ n)) :
    nuOfRoots μ q = ∏ j : Fin n, μ j ^ (bin n q j).1 :=
  rfl

@[simp]
theorem nuOfRoots_zero {K : Type*} [CommRing K] {n : ℕ} (μ : Fin n → K) :
    nuOfRoots μ 0 = 1 := by
  simp [nuOfRoots_def]

theorem nuOfRoots_sq {K : Type*} [CommRing K] {n : ℕ} {μ sqSign : Fin n → K}
    (hμ : ∀ j : Fin n, μ j ^ 2 = sqSign j) (q : Fin (2 ^ n)) :
    nuOfRoots μ q ^ 2 = hypercomplexMult (1 : K) sqSign q q := by
  rw [nuOfRoots_def, ← Finset.prod_pow, hypercomplexMult_def, one_pow, mul_one]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  generalize bin n q j = hb
  fin_cases hb <;> simp [hμ j]

theorem nuOfRoots_bitXor_of_bitAnd_eq_zero {K : Type*} [CommRing K] {n : ℕ} (μ : Fin n → K)
    {p q : Fin (2 ^ n)} (hpq : bitAnd n p q = 0) :
    nuOfRoots μ (bitXor n p q) = nuOfRoots μ p * nuOfRoots μ q := by
  rw [nuOfRoots_def, nuOfRoots_def, nuOfRoots_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hand : (bin n (bitAnd n p q) j).1 = 0 := by simp [hpq]
  simp only [bin_bitAnd] at hand
  simp only [bin_bitXor]
  generalize bin n p j = hbp, bin n q j = hbq at hand ⊢
  fin_cases hbp <;> fin_cases hbq <;> simp at hand ⊢

private lemma binaryProd_lowHalf {A : Type*} [Monoid A] {n : ℕ} (u : Fin (n + 1) → A)
    (α : Fin (2 ^ n)) :
    binaryProd u (lowHalf n α) = binaryProd (fun j : Fin n ↦ u j.castSucc) α := by
  rw [binaryProd_def, List.ofFn_succ', List.concat_eq_append, List.prod_append,
    List.prod_singleton, binaryProd_def]
  simp

private lemma binaryProd_highHalf {A : Type*} [Monoid A] {n : ℕ} (u : Fin (n + 1) → A)
    (α : Fin (2 ^ n)) :
    binaryProd u (highHalf n α) =
      binaryProd (fun j : Fin n ↦ u j.castSucc) α * u (Fin.last n) := by
  rw [binaryProd_def, List.ofFn_succ', List.concat_eq_append, List.prod_append,
    List.prod_singleton, binaryProd_def]
  simp

private lemma bitAnd_highHalf_zero_lowHalf (n : ℕ) (q : Fin (2 ^ n)) :
    bitAnd (n + 1) (highHalf n 0) (lowHalf n q) = 0 := by
  apply (binEquiv (n + 1)).injective; ext j; refine Fin.lastCases ?_ ?_ j <;> simp

private lemma bitXor_highHalf_zero_lowHalf (n : ℕ) (q : Fin (2 ^ n)) :
    bitXor (n + 1) (highHalf n 0) (lowHalf n q) = highHalf n q := by
  apply (binEquiv (n + 1)).injective; ext j; refine Fin.lastCases ?_ ?_ j <;> simp

private lemma bitAnd_lowHalf_lowHalf (n : ℕ) (p q : Fin (2 ^ n)) :
    bitAnd (n + 1) (lowHalf n p) (lowHalf n q) = lowHalf n (bitAnd n p q) := by
  apply (binEquiv (n + 1)).injective; ext j; refine Fin.lastCases ?_ ?_ j <;> simp

private lemma bitXor_lowHalf_lowHalf (n : ℕ) (p q : Fin (2 ^ n)) :
    bitXor (n + 1) (lowHalf n p) (lowHalf n q) = lowHalf n (bitXor n p q) := by
  apply (binEquiv (n + 1)).injective; ext j; refine Fin.lastCases ?_ ?_ j <;> simp

private lemma hypercomplexMult_lowHalf_self {K : Type*} [CommRing K] {n : ℕ}
    (sqSign : Fin (n + 1) → K) (q : Fin (2 ^ n)) :
    hypercomplexMult (1 : K) sqSign (lowHalf n q) (lowHalf n q) =
      hypercomplexMult (1 : K) (fun j : Fin n ↦ sqSign j.castSucc) q q := by
  rw [hypercomplexMult_def, hypercomplexMult_def, Fin.prod_univ_castSucc, one_pow, one_pow,
    mul_one, mul_one]
  simp

private lemma hypercomplexMult_highHalf_zero_self {K : Type*} [CommRing K] {n : ℕ}
    (sqSign : Fin (n + 1) → K) :
    hypercomplexMult (1 : K) sqSign (highHalf n 0) (highHalf n 0) = sqSign (Fin.last n) := by
  rw [hypercomplexMult_def, Fin.prod_univ_castSucc, one_pow, mul_one]
  simp

private lemma hypercomplexMult_diag_ne_zero {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {n : ℕ}
    {sqSign : Fin n → K} (hsq : ∀ i : Fin n, sqSign i ∈ ({-1, 0, 1} : Set K))
    (hsq_ne : ∀ i : Fin n, sqSign i ≠ 0) (q : Fin (2 ^ n)) :
    hypercomplexMult (1 : K) sqSign q q ≠ 0 := by
  have hsq' : ∀ i : Fin n, sqSign i ∈ ({-1, 1} : Set K) := fun i ↦ by
    rcases hsq i with h | h | h
    · exact Or.inl h
    · exact False.elim (hsq_ne i h)
    · exact Or.inr h
  rcases hypercomplexMult_mem_negOne_one (Or.inl rfl) hsq' q q with h | h <;> rw [h]
  · intro hneg1
    have h1 : (1 : K) = 0 := neg_eq_zero.mp hneg1
    exact h2 (by rw [← one_add_one_eq_two, h1, add_zero])
  · exact one_ne_zero

/-- Candidate transformed elements `∑ α, (T_n)⁻¹ α k • binaryProd u α` used in the inductive proof
of the Sylvester–Hadamard diagonal basis construction. -/
def hadamardElem {K A : Type*} [Field K] [Ring A] [Algebra K A] {n : ℕ}
    (u : Fin n → A) (ν : Fin (2 ^ n) → K) (k : Fin (2 ^ n)) : A :=
  ∑ α : Fin (2 ^ n), hadamardSolutionInv ν α k • binaryProd u α

private lemma comm_with_binaryProd {A : Type*} [Monoid A] {w : A} :
    ∀ {n : ℕ} (u : Fin n → A) (α : Fin (2 ^ n)),
      (∀ j : Fin n, w * u j = u j * w) →
      w * binaryProd u α = binaryProd u α * w
  | 0, _, _, _ => by simp [binaryProd_def]
  | n + 1, u, α, hw => by
    let u' : Fin n → A := fun j ↦ u j.castSucc
    let α' : Fin (2 ^ n) := val n fun j ↦ bin (n + 1) α j.castSucc
    have hsplit : binaryProd u α =
        binaryProd u' α' * (u (Fin.last n)) ^ (bin (n + 1) α (Fin.last n)).1 := by
      rw [binaryProd_def, List.ofFn_succ', List.concat_eq_append, List.prod_append,
        List.prod_singleton, binaryProd_def]
      simp [u', α']
    have ih := comm_with_binaryProd u' α' (fun j ↦ hw j.castSucc)
    have hpow := Commute.pow_right (hw (Fin.last n)) (bin (n + 1) α (Fin.last n)).1
    rw [hsplit]
    calc w * (binaryProd u' α' * _) = (w * binaryProd u' α') * _ := (mul_assoc _ _ _).symm
      _ = (binaryProd u' α' * w) * _ := by rw [ih]
      _ = binaryProd u' α' * (w * _) := mul_assoc _ _ _
      _ = binaryProd u' α' * (_ * w) := by rw [hpow]
      _ = (binaryProd u' α' * _) * w := (mul_assoc _ _ _).symm

private lemma comm_with_hadamardElem {K A : Type*} [Field K] [Ring A] [Algebra K A] {n : ℕ}
    {w : A} {u : Fin n → A} (hw : ∀ j : Fin n, w * u j = u j * w)
    (ν : Fin (2 ^ n) → K) (p : Fin (2 ^ n)) :
    w * hadamardElem u ν p = hadamardElem u ν p * w := by
  simp only [hadamardElem, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [mul_smul_comm, smul_mul_assoc, comm_with_binaryProd u α hw]

private lemma projector_identities {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (h2 : (2 : K) ≠ 0) {w : A} {c : K} (hzc : c ^ 2 • (w * w) = (1 : A)) :
    let pPlus : A := (2 : K)⁻¹ • (1 + c • w)
    let pMinus : A := (2 : K)⁻¹ • (1 - c • w)
    pPlus * pPlus = pPlus ∧ pMinus * pMinus = pMinus ∧
      pPlus * pMinus = 0 ∧ pMinus * pPlus = 0 := by
  intro pPlus pMinus
  let z : A := c • w
  have hz2 : z * z = 1 := by
    dsimp [z]; rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← sq]; exact hzc
  have h2inv : (2 : K)⁻¹ * (2 : K)⁻¹ * (2 : K) = (2 : K)⁻¹ := by
    rw [mul_assoc, inv_mul_cancel₀ h2, mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : (1 + z) * (1 + z) = (2 : K) • (1 + z) := by
      calc (1 + z) * (1 + z) = 1 + z + z + z * z := by noncomm_ring
        _ = (2 : K) • (1 + z) := by rw [hz2, two_smul]; abel
    dsimp [pPlus]; rw [smul_mul_assoc, mul_smul_comm, smul_smul, h1, smul_smul, h2inv]
  · have h1 : (1 - z) * (1 - z) = (2 : K) • (1 - z) := by
      calc (1 - z) * (1 - z) = 1 - z - z + z * z := by noncomm_ring
        _ = (2 : K) • (1 - z) := by rw [hz2, two_smul]; abel
    dsimp [pMinus]; rw [smul_mul_assoc, mul_smul_comm, smul_smul, h1, smul_smul, h2inv]
  · have h1 : (1 + z) * (1 - z) = 0 := by
      calc (1 + z) * (1 - z) = 1 - z * z := by noncomm_ring
        _ = 0 := by rw [hz2, sub_self]
    dsimp [pPlus, pMinus]; rw [smul_mul_assoc, mul_smul_comm, smul_smul, h1, smul_zero]
  · have h1 : (1 - z) * (1 + z) = 0 := by
      calc (1 - z) * (1 + z) = 1 - z * z := by noncomm_ring
        _ = 0 := by rw [hz2, sub_self]
    dsimp [pPlus, pMinus]; rw [smul_mul_assoc, mul_smul_comm, smul_smul, h1, smul_zero]

private lemma sum_lowHalf_hadamardElem {K A : Type*} [Field K] [Ring A] [Algebra K A] {n : ℕ}
    (u : Fin (n + 1) → A) (ν : Fin (2 ^ (n + 1)) → K) (k : Fin (2 ^ (n + 1)))
    (r : Fin (2 ^ n)) (hk : ∀ α : Fin (2 ^ n), bitInner (n + 1) (lowHalf n α) k = bitInner n α r) :
    (∑ α : Fin (2 ^ n), hadamardSolutionInv ν (lowHalf n α) k • binaryProd u (lowHalf n α)) =
      (2 : K)⁻¹ • hadamardElem (fun j : Fin n ↦ u j.castSucc) (fun q ↦ ν (lowHalf n q)) r := by
  have h2pow : (2 ^ (n + 1) : K)⁻¹ = (2 : K)⁻¹ * (2 ^ n : K)⁻¹ := by rw [pow_succ', mul_inv]
  rw [hadamardElem, Finset.smul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [hadamardSolutionInv_apply, hk α, h2pow, binaryProd_lowHalf, smul_smul]
  congr 1
  simp only [hadamardSolutionInv_apply]
  ring

private lemma sum_highHalf_hadamardElem {K A : Type*} [Field K] [Ring A] [Algebra K A] {n : ℕ}
    (u : Fin (n + 1) → A) (ν : Fin (2 ^ (n + 1)) → K) (k : Fin (2 ^ (n + 1)))
    (r : Fin (2 ^ n)) (ε νLast : K)
    (hν_step : ∀ α : Fin (2 ^ n), ν (highHalf n α) = νLast * ν (lowHalf n α))
    (hk : ∀ α : Fin (2 ^ n),
      (-1 : K) ^ bitInner (n + 1) (highHalf n α) k = ε * (-1 : K) ^ bitInner n α r) :
    (∑ α : Fin (2 ^ n), hadamardSolutionInv ν (highHalf n α) k • binaryProd u (highHalf n α)) =
      (ε * (2 : K)⁻¹ * (νLast)⁻¹) •
        (hadamardElem (fun j : Fin n ↦ u j.castSucc) (fun q ↦ ν (lowHalf n q)) r *
          u (Fin.last n)) := by
  have h2pow : (2 ^ (n + 1) : K)⁻¹ = (2 : K)⁻¹ * (2 ^ n : K)⁻¹ := by rw [pow_succ', mul_inv]
  rw [hadamardElem, Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [binaryProd_highHalf, smul_mul_assoc, smul_smul]
  congr 1
  simp only [hadamardSolutionInv_apply, hk α, h2pow, hν_step α, mul_inv]
  ring

/-- Inductive core of the Sylvester–Hadamard diagonalization: the transformed family
`hadamardElem u ν` forms a system of pairwise orthogonal idempotents. -/
theorem hadamardElem_isOrthoIdempotent {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (h2 : (2 : K) ≠ 0) :
    ∀ {n : ℕ} {u : Fin n → A} {sqSign : Fin n → K}
      (_hu_sq : ∀ i : Fin n, u i * u i = algebraMap K A (sqSign i))
      (_hu_comm : ∀ i j : Fin n, i ≠ j → u i * u j = u j * u i)
      (_hsq : ∀ i : Fin n, sqSign i ∈ ({-1, 0, 1} : Set K))
      (_hsq_ne : ∀ i : Fin n, sqSign i ≠ 0)
      {ν : Fin (2 ^ n) → K}
      (_hν : ∀ q : Fin (2 ^ n), ν q ^ 2 = hypercomplexMult (1 : K) sqSign q q)
      (_hν_zero : ν 0 = 1)
      (_hν_mul : ∀ p q : Fin (2 ^ n), bitAnd n p q = 0 → ν (bitXor n p q) = ν p * ν q)
      (p q : Fin (2 ^ n)),
      hadamardElem u ν p * hadamardElem u ν q =
        if p = q then hadamardElem u ν p else 0
  | 0, u, sqSign, _, _, _, _, ν, _, hν_zero, _, p, q => by
    have hp0 : p = 0 := by ext; have hp := p.2; simp only [pow_zero] at hp; omega
    have hq0 : q = 0 := by ext; have hq := q.2; simp only [pow_zero] at hq; omega
    subst hp0 hq0
    simp [hadamardElem, hadamardSolutionInv_apply, hν_zero]
  | n + 1, u, sqSign, hu_sq, hu_comm, hsq, hsq_ne, ν, hν, hν_zero, hν_mul, p, q => by
    let u' : Fin n → A := fun j ↦ u j.castSucc
    let sqSign' : Fin n → K := fun j ↦ sqSign j.castSucc
    let ν' : Fin (2 ^ n) → K := fun r ↦ ν (lowHalf n r)
    let w : A := u (Fin.last n)
    let νLast : K := ν (highHalf n 0)
    have hν_step : ∀ r : Fin (2 ^ n), ν (highHalf n r) = νLast * ν' r := fun r ↦ by
      have h1 := hν_mul (highHalf n 0) (lowHalf n r) (bitAnd_highHalf_zero_lowHalf n r)
      rwa [bitXor_highHalf_zero_lowHalf] at h1
    have hνLast_sq : νLast ^ 2 = sqSign (Fin.last n) := by
      rw [hν (highHalf n 0), hypercomplexMult_highHalf_zero_self]
    have hzc : (νLast)⁻¹ ^ 2 • (w * w) = (1 : A) := by
      rw [hu_sq (Fin.last n), Algebra.algebraMap_eq_smul_one, smul_smul, inv_pow, hνLast_sq,
        inv_mul_cancel₀ (hsq_ne (Fin.last n)), one_smul]
    let pPlus : A := (2 : K)⁻¹ • (1 + (νLast)⁻¹ • w)
    let pMinus : A := (2 : K)⁻¹ • (1 - (νLast)⁻¹ • w)
    obtain ⟨hp_idem, hm_idem, hpm_zero, hmp_zero⟩ := projector_identities h2 hzc
    have hw_comm_u' : ∀ j : Fin n, w * u' j = u' j * w :=
      fun j ↦ hu_comm (Fin.last n) j.castSucc (Fin.castSucc_ne_last j).symm
    have hcomm_plus : ∀ r : Fin (2 ^ n), pPlus * hadamardElem u' ν' r =
        hadamardElem u' ν' r * pPlus := fun r ↦ by
      dsimp [pPlus]
      rw [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one,
        smul_mul_assoc, mul_smul_comm, comm_with_hadamardElem hw_comm_u']
    have hcomm_minus : ∀ r : Fin (2 ^ n), pMinus * hadamardElem u' ν' r =
        hadamardElem u' ν' r * pMinus := fun r ↦ by
      dsimp [pMinus]
      rw [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one,
        smul_mul_assoc, mul_smul_comm, comm_with_hadamardElem hw_comm_u']
    have helem_low : ∀ r : Fin (2 ^ n),
        hadamardElem u ν (lowHalf n r) = hadamardElem u' ν' r * pPlus := fun r ↦ by
      rw [hadamardElem, sum_fin_two_pow_succ,
        sum_lowHalf_hadamardElem u ν (lowHalf n r) r (fun α ↦ bitInner_lowHalf_lowHalf n α r),
        sum_highHalf_hadamardElem u ν (lowHalf n r) r 1 νLast hν_step
          (fun α ↦ by rw [bitInner_highHalf_lowHalf, one_mul])]
      dsimp [pPlus, u', ν', w]
      rw [mul_smul_comm, mul_add, mul_one, mul_smul_comm, smul_add, smul_smul, one_mul]
    have helem_high : ∀ r : Fin (2 ^ n),
        hadamardElem u ν (highHalf n r) = hadamardElem u' ν' r * pMinus := fun r ↦ by
      rw [hadamardElem, sum_fin_two_pow_succ,
        sum_lowHalf_hadamardElem u ν (highHalf n r) r (fun α ↦ bitInner_lowHalf_highHalf n α r),
        sum_highHalf_hadamardElem u ν (highHalf n r) r (-1) νLast hν_step
          (fun α ↦ by rw [bitInner_highHalf_highHalf, pow_succ]; ring)]
      dsimp [pMinus, u', ν', w]
      rw [mul_smul_comm, mul_sub, mul_one, mul_smul_comm, smul_sub, smul_smul, sub_eq_add_neg,
        ← neg_smul]
      congr 2
      ring
    have ih := hadamardElem_isOrthoIdempotent h2 (u := u') (sqSign := sqSign') (ν := ν')
      (fun j ↦ hu_sq j.castSucc)
      (fun i j hij ↦ hu_comm i.castSucc j.castSucc (fun h ↦ hij (Fin.castSucc_injective n h)))
      (fun j ↦ hsq j.castSucc) (fun j ↦ hsq_ne j.castSucc)
      (fun r ↦ by
        change ν (lowHalf n r) ^ 2 = hypercomplexMult 1 (fun j ↦ sqSign j.castSucc) r r
        rw [hν (lowHalf n r), hypercomplexMult_lowHalf_self])
      (by
        change ν (lowHalf n 0) = 1
        have h0 : lowHalf n 0 = 0 := by ext; simp
        rw [h0, hν_zero])
      (fun r s hrs ↦ by
        change ν (lowHalf n (bitXor n r s)) = ν (lowHalf n r) * ν (lowHalf n s)
        have hrs' : bitAnd (n + 1) (lowHalf n r) (lowHalf n s) = 0 := by
          rw [bitAnd_lowHalf_lowHalf, hrs]; ext; simp
        have h1 := hν_mul (lowHalf n r) (lowHalf n s) hrs'
        rwa [bitXor_lowHalf_lowHalf] at h1)
    rcases eq_lowHalf_or_highHalf n p with ⟨p₀, rfl⟩ | ⟨p₀, rfl⟩ <;>
      rcases eq_lowHalf_or_highHalf n q with ⟨q₀, rfl⟩ | ⟨q₀, rfl⟩
    · rw [helem_low, helem_low]
      simp only [(lowHalf_injective n).eq_iff]
      calc (hadamardElem u' ν' p₀ * pPlus) * (hadamardElem u' ν' q₀ * pPlus)
          = (hadamardElem u' ν' p₀ * hadamardElem u' ν' q₀) * (pPlus * pPlus) := by
            rw [mul_assoc, ← mul_assoc pPlus, hcomm_plus q₀]; simp only [mul_assoc]
        _ = (if p₀ = q₀ then hadamardElem u' ν' p₀ else 0) * pPlus := by rw [ih p₀ q₀, hp_idem]
        _ = if p₀ = q₀ then hadamardElem u' ν' p₀ * pPlus else 0 := by split_ifs <;> simp
    · rw [helem_low, helem_high]
      simp only [lowHalf_ne_highHalf]
      calc (hadamardElem u' ν' p₀ * pPlus) * (hadamardElem u' ν' q₀ * pMinus)
          = (hadamardElem u' ν' p₀ * hadamardElem u' ν' q₀) * (pPlus * pMinus) := by
            rw [mul_assoc, ← mul_assoc pPlus, hcomm_plus q₀]; simp only [mul_assoc]
        _ = 0 := by rw [hpm_zero, mul_zero]
    · rw [helem_high, helem_low]
      simp only [(lowHalf_ne_highHalf n q₀ p₀).symm]
      calc (hadamardElem u' ν' p₀ * pMinus) * (hadamardElem u' ν' q₀ * pPlus)
          = (hadamardElem u' ν' p₀ * hadamardElem u' ν' q₀) * (pMinus * pPlus) := by
            rw [mul_assoc, ← mul_assoc pMinus, hcomm_minus q₀]; simp only [mul_assoc]
        _ = 0 := by rw [hmp_zero, mul_zero]
    · rw [helem_high, helem_high]
      simp only [(highHalf_injective n).eq_iff]
      calc (hadamardElem u' ν' p₀ * pMinus) * (hadamardElem u' ν' q₀ * pMinus)
          = (hadamardElem u' ν' p₀ * hadamardElem u' ν' q₀) * (pMinus * pMinus) := by
            rw [mul_assoc, ← mul_assoc pMinus, hcomm_minus q₀]; simp only [mul_assoc]
        _ = (if p₀ = q₀ then hadamardElem u' ν' p₀ else 0) * pMinus := by rw [ih p₀ q₀, hm_idem]
        _ = if p₀ = q₀ then hadamardElem u' ν' p₀ * pMinus else 0 := by split_ifs <;> simp

private lemma basis_double_sum_cancel {ι K V : Type*} [Fintype ι] [DecidableEq ι] [CommRing K]
    [AddCommGroup V] [Module K V] (b : Module.Basis ι K V) (M₁ M₂ : Matrix ι ι K)
    (hM : M₂ * M₁ = 1) (k : ι) :
    (∑ α : ι, M₁ α k • ∑ β : ι, M₂ β α • b β) = b k := by
  calc (∑ α : ι, M₁ α k • ∑ β : ι, M₂ β α • b β)
      = ∑ α : ι, ∑ β : ι, (M₁ α k * M₂ β α) • b β := by
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun β _ ↦ smul_smul _ _ _
    _ = ∑ β : ι, (∑ α : ι, M₁ α k * M₂ β α) • b β := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_smul.symm
    _ = ∑ β : ι, (if β = k then (1 : K) else 0) • b β := by
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        have hent := congr_fun (congr_fun hM β) k
        rw [Matrix.mul_apply, Matrix.one_apply] at hent
        congr 1; simpa [mul_comm] using hent
    _ = b k := by simp

/-- The transformed basis `{tildeE_k}` of `A` obtained from `h.stdBasis` via
`(hadamardSolutionMatrix ν)⁻¹` when `(2 : K) ≠ 0` and `∀ q, ν q ≠ 0`. -/
noncomputable def hadamardDiagBasis {K A : Type*} [Field K] [Ring A] [Algebra K A] {n : ℕ}
    (h : HypercomplexBasis K A n) (h2 : (2 : K) ≠ 0)
    (ν : Fin (2 ^ n) → K) (hν_ne : ∀ q : Fin (2 ^ n), ν q ≠ 0) :
    Module.Basis (Fin (2 ^ n)) K A :=
  let f : A →ₗ[K] A := h.stdBasis.constr ℕ fun k ↦
    ∑ α : Fin (2 ^ n), hadamardSolutionInv ν α k • h.stdBasis α
  let g : A →ₗ[K] A := h.stdBasis.constr ℕ fun k ↦
    ∑ α : Fin (2 ^ n), hadamardSolutionMatrix ν α k • h.stdBasis α
  have hcomp : ∀ (M₁ M₂ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) K), M₂ * M₁ = 1 →
      (h.stdBasis.constr ℕ fun k ↦ ∑ α, M₂ α k • h.stdBasis α).comp
        (h.stdBasis.constr ℕ fun k ↦ ∑ α, M₁ α k • h.stdBasis α) = LinearMap.id := by
    intro M₁ M₂ hM
    refine h.stdBasis.ext fun k ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.id_apply, Module.Basis.constr_basis, map_sum,
      map_smul]
    exact basis_double_sum_cancel h.stdBasis M₁ M₂ hM k
  h.stdBasis.map (LinearEquiv.ofLinearMap f g
    (hcomp _ _ (hadamardSolutionInv_mul_self h2 hν_ne))
    (hcomp _ _ (hadamardSolutionMatrix_mul_inv h2 hν_ne)))

@[simp]
theorem hadamardDiagBasis_apply {K A : Type*} [Field K] [Ring A] [Algebra K A] {n : ℕ}
    (h : HypercomplexBasis K A n) (h2 : (2 : K) ≠ 0)
    (ν : Fin (2 ^ n) → K) (hν_ne : ∀ q : Fin (2 ^ n), ν q ≠ 0) (k : Fin (2 ^ n)) :
    hadamardDiagBasis h h2 ν hν_ne k =
      ∑ α : Fin (2 ^ n), hadamardSolutionInv ν α k • h.stdBasis α := by
  change (h.stdBasis.map _) k = _
  simp

/-- The change-of-coordinates matrix from `hadamardDiagBasis h h2 ν hν_ne` to `h.stdBasis` is
`hadamardSolutionMatrix ν`. -/
theorem changeOfCoordMatrix_hadamardDiagBasis {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {n : ℕ} (h : HypercomplexBasis K A n) (h2 : (2 : K) ≠ 0)
    (ν : Fin (2 ^ n) → K) (hν_ne : ∀ q : Fin (2 ^ n), ν q ≠ 0) :
    changeOfCoordMatrix (hadamardDiagBasis h h2 ν hν_ne) h.stdBasis =
      hadamardSolutionMatrix ν := by
  ext α k
  rw [changeOfCoordMatrix_apply]
  have hsum : h.stdBasis k =
      ∑ γ : Fin (2 ^ n), hadamardSolutionMatrix ν γ k • hadamardDiagBasis h h2 ν hν_ne γ := by
    simp_rw [hadamardDiagBasis_apply]
    exact (basis_double_sum_cancel h.stdBasis (hadamardSolutionMatrix ν)
      (hadamardSolutionInv ν) (hadamardSolutionInv_mul_self h2 hν_ne) k).symm
  conv_lhs => rw [hsum]
  simp [map_sum, Finsupp.single_apply, -hadamardDiagBasis_apply]

/-- `hadamardDiagBasis` is a multiplicative diagonal basis when `h.lam = 1`, `h.sqSign i ≠ 0`,
`ν 0 = 1`, `ν q ^ 2 = s(q, q)`, and `ν` is multiplicative on disjoint-bit XOR. -/
theorem hadamardDiagBasis_isDiagBasis {K A : Type*} [Field K] [Ring A] [Algebra K A] {n : ℕ}
    (h : HypercomplexBasis K A n) (h2 : (2 : K) ≠ 0) (hcomm : h.lam = 1)
    (hsq_ne : ∀ i : Fin n, h.sqSign i ≠ 0)
    (ν : Fin (2 ^ n) → K) (hν_ne : ∀ q : Fin (2 ^ n), ν q ≠ 0)
    (hν : ∀ q : Fin (2 ^ n), ν q ^ 2 = hypercomplexMult 1 h.sqSign q q)
    (hν_zero : ν 0 = 1)
    (hν_mul : ∀ p q : Fin (2 ^ n), bitAnd n p q = 0 → ν (bitXor n p q) = ν p * ν q) :
    IsDiagBasis (hadamardDiagBasis h h2 ν hν_ne) := by
  intro p q
  have heq : ∀ k : Fin (2 ^ n), hadamardDiagBasis h h2 ν hν_ne k = hadamardElem h.u ν k := by
    intro k
    simp [hadamardElem, h.stdBasis_eq]
  rw [heq p, heq q, hadamardElem_isOrthoIdempotent h2 h.u_sq
    (fun i j hij ↦ by rw [h.u_comm i j hij, hcomm, one_smul])
    h.sqSign_mem hsq_ne hν hν_zero hν_mul p q]
  congr 1

/-- Every commutative hypercomplex algebra over a field `K` with `(2 : K) ≠ 0` and nonvanishing
unit squares admits a multiplicative diagonal basis with change-of-coordinates matrix
`hadamardSolutionMatrix ν` for any disjoint-bit-multiplicative profile `ν`. -/
theorem exists_diagBasis_of_comm_hypercomplex {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {n : ℕ} (h2 : (2 : K) ≠ 0) (h : HypercomplexBasis K A n) (hcomm : h.lam = 1)
    (hsq_ne : ∀ i : Fin n, h.sqSign i ≠ 0)
    (ν : Fin (2 ^ n) → K)
    (hν : ∀ q : Fin (2 ^ n), ν q ^ 2 = hypercomplexMult 1 h.sqSign q q)
    (hν_zero : ν 0 = 1)
    (hν_mul : ∀ p q : Fin (2 ^ n), bitAnd n p q = 0 → ν (bitXor n p q) = ν p * ν q) :
    ∃ bDiag : Module.Basis (Fin (2 ^ n)) K A,
      IsDiagBasis bDiag ∧
      changeOfCoordMatrix bDiag h.stdBasis = hadamardSolutionMatrix ν := by
  have hν_ne : ∀ q : Fin (2 ^ n), ν q ≠ 0 := fun q h0 ↦
    hypercomplexMult_diag_ne_zero h2 h.sqSign_mem hsq_ne q (by rw [← hν q, h0]; simp)
  refine ⟨hadamardDiagBasis h h2 ν hν_ne,
    hadamardDiagBasis_isDiagBasis h h2 hcomm hsq_ne ν hν_ne hν hν_zero hν_mul,
    changeOfCoordMatrix_hadamardDiagBasis h h2 ν hν_ne⟩

/-- Existential form of Theorem 22 over any field `K` with `(2 : K) ≠ 0` in which every
principal unit square `h.sqSign i` admits a square root in `K` (without requiring the caller to
supply `ν` or `hν_mul`). -/
theorem exists_diagBasis_of_comm_hypercomplex_of_sqRoots {K A : Type*} [Field K] [Ring A]
    [Algebra K A] {n : ℕ} (h2 : (2 : K) ≠ 0) (h : HypercomplexBasis K A n)
    (hcomm : h.lam = 1) (hsq_ne : ∀ i : Fin n, h.sqSign i ≠ 0)
    (hroots : ∀ i : Fin n, ∃ μ : K, μ ^ 2 = h.sqSign i) :
    ∃ (ν : Fin (2 ^ n) → K) (bDiag : Module.Basis (Fin (2 ^ n)) K A),
      (∀ q : Fin (2 ^ n), ν q ^ 2 = hypercomplexMult 1 h.sqSign q q) ∧
      IsDiagBasis bDiag ∧
      changeOfCoordMatrix bDiag h.stdBasis = hadamardSolutionMatrix ν := by
  choose μ hμ using hroots
  let ν : Fin (2 ^ n) → K := nuOfRoots μ
  have hν_sq : ∀ q : Fin (2 ^ n), ν q ^ 2 = hypercomplexMult 1 h.sqSign q q := nuOfRoots_sq hμ
  obtain ⟨bDiag, hbDiag, hT⟩ := exists_diagBasis_of_comm_hypercomplex h2 h hcomm hsq_ne ν hν_sq
    (nuOfRoots_zero μ) (fun p q hpq ↦ nuOfRoots_bitXor_of_bitAnd_eq_zero μ hpq)
  exact ⟨ν, bDiag, hν_sq, hbDiag, hT⟩

/-- Every commutative hypercomplex algebra over `ℂ` with nonvanishing unit squares admits a
multiplicative diagonal basis with unitary column-scaled Sylvester-Hadamard change-of-coordinates
matrix `hadamardSolutionMatrix ν` (`‖ν q‖ = 1`). -/
theorem exists_diagBasis_complex_comm_hypercomplex {A : Type*} [Ring A] [Algebra ℂ A]
    {n : ℕ} (h : HypercomplexBasis ℂ A n) (hcomm : h.lam = 1)
    (hsq_ne : ∀ i : Fin n, h.sqSign i ≠ 0) :
    ∃ (ν : Fin (2 ^ n) → ℂ) (bDiag : Module.Basis (Fin (2 ^ n)) ℂ A),
      (∀ q : Fin (2 ^ n), ‖ν q‖ = 1) ∧
      (∀ q : Fin (2 ^ n), ν q ^ 2 = hypercomplexMult 1 h.sqSign q q) ∧
      IsDiagBasis bDiag ∧
      changeOfCoordMatrix bDiag h.stdBasis = hadamardSolutionMatrix ν := by
  let μ : Fin n → ℂ := fun i ↦ if h.sqSign i = 1 then 1 else Complex.I
  have hμ_sq : ∀ i : Fin n, μ i ^ 2 = h.sqSign i := fun i ↦ by
    dsimp [μ]
    rcases h.sqSign_mem i with h1 | h0 | h2
    · simp [h1]; norm_num
    · exact False.elim (hsq_ne i h0)
    · have h2' : h.sqSign i = 1 := h2; simp [h2']
  have hμ_norm : ∀ i : Fin n, ‖μ i‖ = 1 := fun i ↦ by dsimp [μ]; split_ifs <;> simp
  let ν : Fin (2 ^ n) → ℂ := nuOfRoots μ
  have hν_norm : ∀ q : Fin (2 ^ n), ‖ν q‖ = 1 := fun q ↦ by simp [ν, nuOfRoots_def, hμ_norm]
  have hν_sq : ∀ q : Fin (2 ^ n), ν q ^ 2 = hypercomplexMult 1 h.sqSign q q := nuOfRoots_sq hμ_sq
  obtain ⟨bDiag, hbDiag, hT⟩ := exists_diagBasis_of_comm_hypercomplex
    (by norm_num : (2 : ℂ) ≠ 0) h hcomm hsq_ne ν hν_sq (nuOfRoots_zero μ)
    (fun p q hpq ↦ nuOfRoots_bitXor_of_bitAnd_eq_zero μ hpq)
  exact ⟨ν, bDiag, hν_norm, hν_sq, hbDiag, hT⟩

/-- Every commutative hypercomplex algebra over `ℝ` whose principal units all square to `+1` admits
a multiplicative diagonal basis with change-of-coordinates matrix `sylvesterHadamard ℝ n`. -/
theorem exists_diagBasis_real_multiperplex {A : Type*} [Ring A] [Algebra ℝ A]
    {n : ℕ} (h : HypercomplexBasis ℝ A n) (hcomm : h.lam = 1)
    (hsq : ∀ i : Fin n, h.sqSign i = 1) :
    ∃ bDiag : Module.Basis (Fin (2 ^ n)) ℝ A,
      IsDiagBasis bDiag ∧
      changeOfCoordMatrix bDiag h.stdBasis = sylvesterHadamard ℝ n := by
  have hsq_ne : ∀ i : Fin n, h.sqSign i ≠ 0 := fun i ↦ by rw [hsq i]; exact one_ne_zero
  let ν : Fin (2 ^ n) → ℝ := fun _ ↦ 1
  have hν_sq : ∀ q : Fin (2 ^ n), ν q ^ 2 = hypercomplexMult 1 h.sqSign q q := fun q ↦ by
    dsimp [ν]; rw [one_pow, hypercomplexMult_eq_one rfl hsq q q]
  obtain ⟨bDiag, hbDiag, hT⟩ := exists_diagBasis_of_comm_hypercomplex
    (by norm_num : (2 : ℝ) ≠ 0) h hcomm hsq_ne ν hν_sq rfl (fun _ _ _ ↦ by simp [ν])
  refine ⟨bDiag, hbDiag, ?_⟩
  rw [hT]; exact hadamardSolutionMatrix_one ℝ n

/-- Counterexample showing that without the inductive sign-consistency relation
`ν_{q+2^n} = ν_{2^n} ν_q`, arbitrary `ν_q ∈ {1, i}` satisfying `ν_q^2 = s(q, q)` fail to yield a
diagonal basis: in `ModelHypercomplex ℂ 2 1 (one_pow 2) (fun _ ↦ -1)` (`𝕄_{0,2}(ℂ)`), choosing
`ν = ![1, Complex.I, Complex.I, 1]` satisfies `ν_q ∈ {1, i}`, `‖ν_q‖ = 1`, and `ν_q^2 = s(q, q)`
for all `q`, yet `hadamardDiagBasis` is not a diagonal basis. -/
theorem not_isDiagBasis_principal_branch_bicomplex :
    let h := ModelHypercomplex.hypercomplexBasis 2 (1 : ℂ) (one_pow 2) (fun _ ↦ (-1 : ℂ))
      (fun _ ↦ Or.inl rfl)
    let ν : Fin (2 ^ 2) → ℂ := ![1, Complex.I, Complex.I, 1]
    (∀ q : Fin (2 ^ 2), ν q = 1 ∨ ν q = Complex.I) ∧
    (∀ q : Fin (2 ^ 2), ‖ν q‖ = 1) ∧
    (∀ q : Fin (2 ^ 2), ν q ^ 2 = hypercomplexMult 1 h.sqSign q q) ∧
    (∀ hν_ne : (∀ q : Fin (2 ^ 2), ν q ≠ 0),
      ¬ IsDiagBasis (hadamardDiagBasis h (by norm_num : (2 : ℂ) ≠ 0) ν hν_ne)) := by
  let h := ModelHypercomplex.hypercomplexBasis 2 (1 : ℂ) (one_pow 2) (fun _ ↦ (-1 : ℂ))
    (fun _ ↦ Or.inl rfl)
  let ν : Fin (2 ^ 2) → ℂ := ![1, Complex.I, Complex.I, 1]
  refine ⟨fun q ↦ by fin_cases q <;> simp,
    fun q ↦ by fin_cases q <;> simp,
    fun q ↦ ?_, ?_⟩
  · have hsq : h.sqSign = fun _ : Fin 2 ↦ (-1 : ℂ) := rfl
    rw [hsq]
    fin_cases q <;> simp [hypercomplexMult_def, inversionCount_def]
  · intro hν_ne hdiag
    have heq := diagBasis_coord_eq h.hasMultIndex_xor hdiag 0 1 2
    rw [changeOfCoordMatrix_hadamardDiagBasis] at heq
    have hlam : h.lam = 1 := rfl
    have hsq : h.sqSign = fun _ : Fin 2 ↦ (-1 : ℂ) := rfl
    have h12 : hypercomplexMult h.lam h.sqSign 1 2 = 1 := by
      rw [hlam, hsq]
      simp [hypercomplexMult_def, inversionCount_def]
    have hxor12 : bitXor 2 1 2 = 3 := by decide
    rw [h12, hxor12, one_mul, hadamardSolutionMatrix_apply, hadamardSolutionMatrix_apply,
      hadamardSolutionMatrix_apply] at heq
    simp at heq
    norm_num at heq

end ConstructiveDiagonalBasis

end Papers.arxiv_2509_23369
