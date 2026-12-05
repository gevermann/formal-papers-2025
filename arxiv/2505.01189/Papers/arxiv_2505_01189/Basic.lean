module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiqi Zhou, "Principal Non-singularity of
   Fourier Matrices on $\mathbb Z_p \times \mathbb Z_q$ and $\mathbb Z_2^k \times \mathbb Z_q$",
   arXiv:2505.01189, https://arxiv.org/abs/2505.01189. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Fourier Matrices, Principal Minors, and Kronecker Permutations

Core definitions and basic structural properties for the formalization of Weiqi Zhou,
*Principal Non-singularity of Fourier Matrices on $\mathbb Z_p \times \mathbb Z_q$ and
$\mathbb Z_2^k \times \mathbb Z_q$* (`arXiv:2505.01189`).

## Main declarations

- `principalSubmatrix`, `principalMinor`: principal submatrix $A[\mathcal I, \mathcal I]$ and
  its determinant for a square matrix `A : Matrix α α R` and subset `I : Finset α`.
- `IsPrincipallyNonsingular`, `IsPrincipallyNonsingularUponPerm`: non-vanishing of all principal
  minors of `A`, and existence of a column permutation making `A` principally non-singular.
- `fourierMatrix`, `complexFourierMatrix`, `prodFourierMatrix`: unnormalized DFT matrices on
  $\mathbb Z_n$ and finite product groups $\prod_{\ell} \mathbb Z_{n_\ell}$.
- `fourierMatrix_eq_vandermonde`, `fourierMatrix_kronecker_apply`,
  `fourierMatrix_kronecker_perm_fourierMatrix_of_coprime`: Vandermonde identification, Kronecker
  product factorization on $\mathbb Z_m \times \mathbb Z_n$, and Chinese Remainder Theorem
  permutation equivalence with $F_{mn}$ when $\gcd(m, n) = 1$.
- `isPrincipallyNonsingular_complexFourierMatrix_two`,
  `not_isPrincipallyNonsingular_complexFourierMatrix_four`: baseline examples for $F_2$ and $F_4$.

## Source correspondence

Corresponds to `fpq.tex`, Section 1 (`\label{EqDefK}` and
surrounding definitions and remarks).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix Kronecker

namespace Papers.arxiv_2505_01189

/-! ### Principal submatrices and principal non-singularity -/

section PrincipalMinors

variable {α R : Type*}

/-- The principal submatrix $A[\mathcal I, \mathcal I]$ indexed by `I : Finset α`. -/
def principalSubmatrix (A : Matrix α α R) (I : Finset α) : Matrix I I R :=
  A.submatrix Subtype.val Subtype.val

/-- Definitional expansion of `principalSubmatrix`. -/
theorem principalSubmatrix_def (A : Matrix α α R) (I : Finset α) :
    principalSubmatrix A I = A.submatrix Subtype.val Subtype.val :=
  rfl

/-- Entrywise evaluation of `principalSubmatrix`. -/
@[simp, grind =]
theorem principalSubmatrix_apply (A : Matrix α α R) (I : Finset α) (i j : I) :
    principalSubmatrix A I i j = A i.1 j.1 :=
  rfl

/-- Entrywise map commutes with `principalSubmatrix`. -/
theorem principalSubmatrix_map {S : Type*} (A : Matrix α α R) (I : Finset α) (f : R → S) :
    (principalSubmatrix A I).map f = principalSubmatrix (A.map f) I :=
  rfl

section CommRing

variable [CommRing R]

/-- The principal minor $\det(A[\mathcal I, \mathcal I])$ for `I : Finset α`. -/
noncomputable def principalMinor (A : Matrix α α R) (I : Finset α) : R := by
  classical exact (principalSubmatrix A I).det

/-- Definitional expansion of `principalMinor`. -/
theorem principalMinor_def (A : Matrix α α R) (I : Finset α) [DecidableEq I] :
    principalMinor A I = (principalSubmatrix A I).det := by
  unfold principalMinor
  congr

/-- The empty principal minor equals `1`. -/
@[simp]
theorem principalMinor_empty (A : Matrix α α R) :
    principalMinor A ∅ = 1 := by
  rw [principalMinor_def]
  exact Matrix.det_isEmpty

/-- Ring homomorphisms commute with `principalMinor`. -/
theorem map_principalMinor {S : Type*} [CommRing S] (f : R →+* S)
    (A : Matrix α α R) (I : Finset α) :
    f (principalMinor A I) = principalMinor (A.map f) I := by
  classical
  simp only [principalMinor_def]
  rw [RingHom.map_det]
  rfl

/-- A square matrix `A` is *principally non-singular* if all of its principal minors are
non-zero. -/
def IsPrincipallyNonsingular (A : Matrix α α R) : Prop :=
  ∀ I : Finset α, principalMinor A I ≠ 0

/-- Characterization of `IsPrincipallyNonsingular`. -/
@[simp, grind =]
theorem isPrincipallyNonsingular_iff (A : Matrix α α R) :
    IsPrincipallyNonsingular A ↔ ∀ I : Finset α, principalMinor A I ≠ 0 :=
  Iff.rfl

/-- A square matrix `A` is *principally non-singular upon permutation* if there exists a column
permutation `σ` such that `A.submatrix id σ` is principally non-singular. -/
def IsPrincipallyNonsingularUponPerm (A : Matrix α α R) : Prop :=
  ∃ σ : Equiv.Perm α, IsPrincipallyNonsingular (A.submatrix id σ)

/-- Characterization of `IsPrincipallyNonsingularUponPerm`. -/
@[simp, grind =]
theorem isPrincipallyNonsingularUponPerm_iff (A : Matrix α α R) :
    IsPrincipallyNonsingularUponPerm A ↔
      ∃ σ : Equiv.Perm α, IsPrincipallyNonsingular (A.submatrix id σ) :=
  Iff.rfl

/-- Every principally non-singular matrix is principally non-singular upon permutation via `1`. -/
theorem IsPrincipallyNonsingular.isPrincipallyNonsingularUponPerm {A : Matrix α α R}
    (hA : IsPrincipallyNonsingular A) : IsPrincipallyNonsingularUponPerm A :=
  ⟨1, by simpa using hA⟩

/-- Right multiplication by `σ.permMatrix R` permutes columns by `σ.symm`. -/
theorem mul_permMatrix_eq_submatrix [Fintype α] [DecidableEq α]
    (A : Matrix α α R) (σ : Equiv.Perm α) :
    A * σ.permMatrix R = A.submatrix id σ.symm := by
  ext i j
  rw [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Finset.sum_eq_single (σ.symm j)]
  · simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  · intro x _ hx
    have hne : ¬ (σ x = j) := fun h ↦ hx (σ.symm_apply_eq.mpr h.symm).symm
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- `IsPrincipallyNonsingularUponPerm` is equivalent to right-multiplying by a permutation
matrix. -/
theorem isPrincipallyNonsingularUponPerm_iff_permMatrix [Fintype α] [DecidableEq α]
    (A : Matrix α α R) :
    IsPrincipallyNonsingularUponPerm A ↔
      ∃ σ : Equiv.Perm α, IsPrincipallyNonsingular (A * σ.permMatrix R) := by
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨σ.symm, ?_⟩
    rw [mul_permMatrix_eq_submatrix, Equiv.symm_symm]
    exact hσ
  · rintro ⟨σ, hσ⟩
    rw [mul_permMatrix_eq_submatrix] at hσ
    exact ⟨σ.symm, hσ⟩

/-- Simultaneous row-and-column permutation preserves principal non-singularity. -/
theorem isPrincipallyNonsingular_submatrix_perm
    {A : Matrix α α R} (hA : IsPrincipallyNonsingular A) (σ : Equiv.Perm α) :
    IsPrincipallyNonsingular (A.submatrix σ σ) := by
  classical
  intro I
  let e : I ≃ (I.map σ.toEmbedding : Finset α) :=
    { toFun := fun x ↦ ⟨σ x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨σ.symm y.1, by
        rcases Finset.mem_map.mp y.2 with ⟨x, hx, hxy⟩
        have h : σ.symm y.1 = x := σ.symm_apply_eq.mpr hxy.symm
        rwa [h]⟩
      left_inv := fun x ↦ Subtype.ext (σ.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (σ.apply_symm_apply y.1) }
  have heq : principalSubmatrix (A.submatrix σ σ) I =
      (principalSubmatrix A (I.map σ.toEmbedding)).reindex e.symm e.symm := by
    ext i j
    simp [principalSubmatrix_apply, Matrix.reindex_apply, e]
  rw [principalMinor_def, heq, Matrix.det_reindex_self, ← principalMinor_def]
  exact hA (I.map σ.toEmbedding)

/-- Row-and-column permutation preserves principal non-singularity upon permutation. -/
theorem isPrincipallyNonsingularUponPerm_submatrix
    {A : Matrix α α R} (hA : IsPrincipallyNonsingularUponPerm A) (ρ τ : Equiv.Perm α) :
    IsPrincipallyNonsingularUponPerm (A.submatrix ρ τ) := by
  obtain ⟨σ, hσ⟩ := hA
  refine ⟨τ⁻¹ * σ * ρ, ?_⟩
  have hsub : (A.submatrix ρ τ).submatrix id (τ⁻¹ * σ * ρ) =
      (A.submatrix id σ).submatrix ρ ρ := by
    ext i j
    simp [Matrix.submatrix_apply]
  rw [hsub]
  exact isPrincipallyNonsingular_submatrix_perm hσ ρ

/-- If `(A.submatrix id σ) ⊗ₖ B` is principally non-singular, then `A ⊗ₖ B` is principally
non-singular upon permutation. -/
theorem isPrincipallyNonsingularUponPerm_kronecker_of_submatrix
    {β : Type*} {A : Matrix α α R} {B : Matrix β β R} {σ : Equiv.Perm α}
    (h : IsPrincipallyNonsingular ((A.submatrix id σ) ⊗ₖ B)) :
    IsPrincipallyNonsingularUponPerm (A ⊗ₖ B) := by
  refine ⟨Equiv.prodCongr σ (Equiv.refl β), ?_⟩
  have hsub : (A ⊗ₖ B).submatrix id (Equiv.prodCongr σ (Equiv.refl β)) =
      (A.submatrix id σ) ⊗ₖ B := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    rfl
  rw [hsub]
  exact h

end CommRing

end PrincipalMinors

/-! ### Unnormalized Fourier matrices on cyclic and product groups -/

section FourierMatrices

/-- The unnormalized $n \times n$ Fourier matrix $F_n(\zeta)_{j,k} = \zeta^{j k}$ over any
monoid `R`. -/
def fourierMatrix {R : Type*} [Monoid R] (n : ℕ) (ζ : R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun j k ↦ ζ ^ (j.1 * k.1)

/-- Definitional expansion of `fourierMatrix`. -/
theorem fourierMatrix_def {R : Type*} [Monoid R] (n : ℕ) (ζ : R) :
    fourierMatrix n ζ = Matrix.of fun j k ↦ ζ ^ (j.1 * k.1) :=
  rfl

/-- Entrywise formula for `fourierMatrix`. -/
@[simp, grind =]
theorem fourierMatrix_apply {R : Type*} [Monoid R] (n : ℕ) (ζ : R) (j k : Fin n) :
    fourierMatrix n ζ j k = ζ ^ (j.1 * k.1) :=
  rfl

/-- Mapping a monoid homomorphism over `fourierMatrix n ζ` yields `fourierMatrix n (f ζ)`. -/
theorem fourierMatrix_map {R S : Type*} [Monoid R] [Monoid S]
    (f : R →* S) (n : ℕ) (ζ : R) :
    (fourierMatrix n ζ).map f = fourierMatrix n (f ζ) := by
  ext j k
  simp [map_pow]

/-- Over a commutative ring, `fourierMatrix n ζ` is the Vandermonde matrix on `j ↦ ζ ^ j.1`. -/
theorem fourierMatrix_eq_vandermonde {R : Type*} [CommRing R] (n : ℕ) (ζ : R) :
    fourierMatrix n ζ = Matrix.vandermonde fun j : Fin n ↦ ζ ^ j.1 := by
  ext j k
  simp [Matrix.vandermonde_apply, pow_mul]

/-- The standard complex primitive $n$-th root of unity $\zeta_n = e^{2\pi i / n}$. -/
noncomputable def stdRootOfUnity (n : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))

/-- Definitional expansion of `stdRootOfUnity`. -/
theorem stdRootOfUnity_def (n : ℕ) :
    stdRootOfUnity n = Complex.exp (2 * Real.pi * Complex.I / (n : ℂ)) :=
  rfl

/-- For `n ≠ 0`, `stdRootOfUnity n` is a primitive $n$-th root of unity in `ℂ`. -/
theorem isPrimitiveRoot_stdRootOfUnity (n : ℕ) [NeZero n] :
    IsPrimitiveRoot (stdRootOfUnity n) n :=
  Complex.isPrimitiveRoot_exp n (NeZero.ne n)

/-- Raising `stdRootOfUnity (m * n)` to the `n`-th power gives `stdRootOfUnity m` when `n ≠ 0`. -/
theorem stdRootOfUnity_mul_pow_right (m n : ℕ) [NeZero n] :
    (stdRootOfUnity (m * n)) ^ n = stdRootOfUnity m := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [stdRootOfUnity_def, stdRootOfUnity_def, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp [hn]

/-- Raising `stdRootOfUnity (m * n)` to the `m`-th power gives `stdRootOfUnity n` when `m ≠ 0`. -/
theorem stdRootOfUnity_mul_pow_left (m n : ℕ) [NeZero m] :
    (stdRootOfUnity (m * n)) ^ m = stdRootOfUnity n := by
  rw [mul_comm, stdRootOfUnity_mul_pow_right]

/-- The unnormalized complex Fourier matrix $F_n$ with $(j, k)$-entry $\zeta_n^{jk}$. -/
noncomputable def complexFourierMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  fourierMatrix n (stdRootOfUnity n)

/-- Definitional expansion of `complexFourierMatrix`. -/
theorem complexFourierMatrix_def (n : ℕ) :
    complexFourierMatrix n = fourierMatrix n (stdRootOfUnity n) :=
  rfl

/-- Entrywise formula for `complexFourierMatrix`. -/
@[simp, grind =]
theorem complexFourierMatrix_apply (n : ℕ) (j k : Fin n) :
    complexFourierMatrix n j k = (stdRootOfUnity n) ^ (j.1 * k.1) :=
  rfl

/-- The unnormalized Fourier matrix on a finite product $\prod_{\ell} \mathbb Z_{n_\ell}$. -/
def prodFourierMatrix {ι R : Type*} [Fintype ι] [CommMonoid R]
    (n : ι → ℕ) (ζ : ι → R) :
    Matrix ((i : ι) → Fin (n i)) ((i : ι) → Fin (n i)) R :=
  Matrix.of fun j k ↦ ∏ i : ι, (ζ i) ^ ((j i).1 * (k i).1)

/-- Entrywise formula for `prodFourierMatrix`. -/
@[simp, grind =]
theorem prodFourierMatrix_apply {ι R : Type*} [Fintype ι] [CommMonoid R]
    (n : ι → ℕ) (ζ : ι → R) (j k : (i : ι) → Fin (n i)) :
    prodFourierMatrix n ζ j k = ∏ i : ι, (ζ i) ^ ((j i).1 * (k i).1) :=
  rfl

/-- Entrywise formula for the Kronecker product `fourierMatrix m ζ₁ ⊗ₖ fourierMatrix n ζ₂`. -/
@[simp, grind =]
theorem fourierMatrix_kronecker_apply {R : Type*} [CommSemiring R]
    (m n : ℕ) (ζ₁ ζ₂ : R) (j : Fin m × Fin n) (k : Fin m × Fin n) :
    (fourierMatrix m ζ₁ ⊗ₖ fourierMatrix n ζ₂) j k =
      ζ₁ ^ (j.1.1 * k.1.1) * ζ₂ ^ (j.2.1 * k.2.1) :=
  rfl

/-- `fourierMatrix m ζ₁ ⊗ₖ fourierMatrix n ζ₂` coincides with `prodFourierMatrix` on `Fin 2`. -/
theorem fourierMatrix_kronecker_eq_prodFourierMatrix {R : Type*} [CommSemiring R]
    (m n : ℕ) (ζ₁ ζ₂ : R) :
    (fourierMatrix m ζ₁ ⊗ₖ fourierMatrix n ζ₂).submatrix
        (fun f : (i : Fin 2) → Fin (![m, n] i) ↦ (f 0, f 1))
        (fun f : (i : Fin 2) → Fin (![m, n] i) ↦ (f 0, f 1)) =
      prodFourierMatrix ![m, n] ![ζ₁, ζ₂] := by
  ext j k
  rw [Matrix.submatrix_apply, fourierMatrix_kronecker_apply, prodFourierMatrix_apply,
    Fin.prod_univ_two]
  rfl

/-- Swapping factors in `fourierMatrix m ζ₁ ⊗ₖ fourierMatrix n ζ₂` corresponds to a simultaneous
row-and-column permutation. -/
theorem fourierMatrix_kronecker_swap {R : Type*} [CommSemiring R]
    (m n : ℕ) (ζ₁ ζ₂ : R) :
    (fourierMatrix m ζ₁ ⊗ₖ fourierMatrix n ζ₂).submatrix
        (Equiv.prodComm (Fin n) (Fin m)) (Equiv.prodComm (Fin n) (Fin m)) =
      fourierMatrix n ζ₂ ⊗ₖ fourierMatrix m ζ₁ := by
  ext ⟨j₂, j₁⟩ ⟨k₂, k₁⟩
  simp [mul_comm]

/-- When `m` and `n` are coprime, `fourierMatrix m (ζ ^ n) ⊗ₖ fourierMatrix n (ζ ^ m)` differs
from `fourierMatrix (m * n) ζ` by explicit row and column permutations (CRT isomorphism
$\mathbb Z_m \times \mathbb Z_n \simeq \mathbb Z_{mn}$). -/
theorem fourierMatrix_kronecker_perm_fourierMatrix_of_coprime
    {R : Type*} [CommSemiring R] {m n : ℕ} [NeZero m] [NeZero n]
    (hcop : Nat.Coprime m n) {ζ : R} (hζ : ζ ^ (m * n) = 1) :
    ∃ ρ τ : (Fin m × Fin n) ≃ Fin (m * n),
      fourierMatrix m (ζ ^ n) ⊗ₖ fourierMatrix n (ζ ^ m) =
        (fourierMatrix (m * n) ζ).submatrix ρ τ := by
  rcases Nat.exists_eq_succ_of_ne_zero (NeZero.ne m) with ⟨m', rfl⟩
  rcases Nat.exists_eq_succ_of_ne_zero (NeZero.ne n) with ⟨n', rfl⟩
  let e : ZMod ((m' + 1) * (n' + 1)) ≃+* ZMod (m' + 1) × ZMod (n' + 1) :=
    ZMod.chineseRemainder hcop
  let un : (ZMod (m' + 1))ˣ := ZMod.unitOfCoprime (n' + 1) hcop.symm
  let um : (ZMod (n' + 1))ˣ := ZMod.unitOfCoprime (m' + 1) hcop
  let ρ : (Fin (m' + 1) × Fin (n' + 1)) ≃ Fin ((m' + 1) * (n' + 1)) := e.symm.toEquiv
  let mulRightUnit {k : ℕ} (u : (ZMod k)ˣ) : ZMod k ≃ ZMod k :=
    { toFun := fun x ↦ x * (u : ZMod k)
      invFun := fun x ↦ x * ((u⁻¹ : (ZMod k)ˣ) : ZMod k)
      left_inv := fun x ↦ by simp [mul_assoc]
      right_inv := fun x ↦ by simp [mul_assoc] }
  let scale : (ZMod (m' + 1) × ZMod (n' + 1)) ≃ (ZMod (m' + 1) × ZMod (n' + 1)) :=
    (mulRightUnit un).prodCongr (mulRightUnit um)
  let τ : (Fin (m' + 1) × Fin (n' + 1)) ≃ Fin ((m' + 1) * (n' + 1)) :=
    scale.trans e.symm.toEquiv
  refine ⟨ρ, τ, ?_⟩
  ext ⟨j₁, j₂⟩ ⟨k₁, k₂⟩
  have hmod : ((ρ (j₁, j₂)).1 * (τ (k₁, k₂)).1) ≡
      (j₁.1 * k₁.1 * (n' + 1) + j₂.1 * k₂.1 * (m' + 1)) [MOD (m' + 1) * (n' + 1)] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    let j₁z : ZMod (m' + 1) := j₁
    let j₂z : ZMod (n' + 1) := j₂
    let k₁z : ZMod (m' + 1) := k₁
    let k₂z : ZMod (n' + 1) := k₂
    have hρ : ((ρ (j₁, j₂)).1 : ZMod ((m' + 1) * (n' + 1))) = e.symm (j₁z, j₂z) :=
      ZMod.natCast_zmod_val (e.symm (j₁z, j₂z))
    have hτ : ((τ (k₁, k₂)).1 : ZMod ((m' + 1) * (n' + 1))) =
        e.symm (k₁z * ((n' + 1 : ℕ) : ZMod (m' + 1)),
          k₂z * ((m' + 1 : ℕ) : ZMod (n' + 1))) := by
      have hval : ((τ (k₁, k₂)).1 : ZMod ((m' + 1) * (n' + 1))) = τ (k₁, k₂) :=
        ZMod.natCast_zmod_val (n := (m' + 1) * (n' + 1)) (τ (k₁, k₂))
      rw [hval]
      rfl
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
    rw [hρ, hτ, ← map_mul]
    apply e.injective
    simp only [RingEquiv.apply_symm_apply, map_add, map_mul]
    have he_n : e ((n' + 1 : ℕ) : ZMod ((m' + 1) * (n' + 1))) =
        (((n' + 1 : ℕ) : ZMod (m' + 1)), 0) := by
      rw [map_natCast]
      ext
      · rfl
      · exact ZMod.natCast_self (n' + 1)
    have he_m : e ((m' + 1 : ℕ) : ZMod ((m' + 1) * (n' + 1))) =
        (0, ((m' + 1 : ℕ) : ZMod (n' + 1))) := by
      rw [map_natCast]
      ext
      · exact ZMod.natCast_self (m' + 1)
      · rfl
    rw [he_n, he_m]
    have hj₁ : (j₁.1 : ZMod (m' + 1)) = j₁z := ZMod.natCast_zmod_val j₁z
    have hk₁ : (k₁.1 : ZMod (m' + 1)) = k₁z := ZMod.natCast_zmod_val k₁z
    have hj₂ : (j₂.1 : ZMod (n' + 1)) = j₂z := ZMod.natCast_zmod_val j₂z
    have hk₂ : (k₂.1 : ZMod (n' + 1)) = k₂z := ZMod.natCast_zmod_val k₂z
    ext <;> simp [hj₁, hk₁, hj₂, hk₂, mul_assoc]
  have hpow : ζ ^ ((ρ (j₁, j₂)).1 * (τ (k₁, k₂)).1) =
      ζ ^ (j₁.1 * k₁.1 * (n' + 1) + j₂.1 * k₂.1 * (m' + 1)) :=
    pow_eq_pow_of_modEq hmod hζ
  rw [fourierMatrix_kronecker_apply, Matrix.submatrix_apply, fourierMatrix_apply,
    hpow, pow_add, ← pow_mul, ← pow_mul]
  congr 2 <;> simp only [Nat.succ_eq_add_one] <;> ring

end FourierMatrices

/-! ### Baseline examples: $F_2$ and $F_4$ -/

section Examples

private lemma det_principalSubmatrix_pair {α R : Type*} [CommRing R] [DecidableEq α]
    (A : Matrix α α R) {a b : α} (hab : a ≠ b) :
    principalMinor A (insert a {b}) = A a a * A b b - A a b * A b a := by
  let e : Fin 2 ≃ (insert a {b} : Finset α) :=
    ⟨fun i : Fin 2 ↦ if i = 0 then ⟨a, Finset.mem_insert_self a {b}⟩
        else ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩,
      fun x ↦ if x.1 = a then 0 else 1,
      fun i ↦ by fin_cases i <;> simp [hab.symm],
      fun x ↦ by
        apply Subtype.ext
        rcases Finset.mem_insert.mp x.2 with hxa | hxb
        · simp [hxa]
        · have hxb' : x.1 = b := Finset.mem_singleton.mp hxb
          simp [hxb', hab.symm]⟩
  rw [principalMinor_def]
  have hreindex := Matrix.det_reindex_self e.symm (principalSubmatrix A (insert a {b}))
  rw [Matrix.det_fin_two] at hreindex
  convert hreindex.symm <;> simp [Matrix.reindex_apply, e]

/-- The $2 \times 2$ complex Fourier matrix $F_2$ is principally non-singular. -/
theorem isPrincipallyNonsingular_complexFourierMatrix_two :
    IsPrincipallyNonsingular (complexFourierMatrix 2) := by
  have hζ : stdRootOfUnity 2 = -1 := by
    rw [stdRootOfUnity_def]
    convert Complex.exp_pi_mul_I using 2
    ring
  intro I
  have hcases : I = ∅ ∨ I = {0} ∨ I = {1} ∨ I = {0, 1} := by
    revert I
    decide
  rcases hcases with rfl | rfl | rfl | rfl
  · simp
  · rw [principalMinor_def, Matrix.det_unique]
    simp
  · rw [principalMinor_def, Matrix.det_unique]
    simp [hζ]
  · rw [det_principalSubmatrix_pair (complexFourierMatrix 2) (by decide : (0 : Fin 2) ≠ 1)]
    simp [hζ]
    norm_num

/-- The $4 \times 4$ complex Fourier matrix $F_4$ is NOT principally non-singular: the principal
minor indexed by $\mathcal I = \{0, 2\}$ vanishes because $F_4[\mathcal I, \mathcal I]$ has all
entries equal to $1$. -/
theorem not_isPrincipallyNonsingular_complexFourierMatrix_four :
    ¬ IsPrincipallyNonsingular (complexFourierMatrix 4) := by
  intro h
  have h02 : principalMinor (complexFourierMatrix 4) {0, 2} = 0 := by
    have hζ : (stdRootOfUnity 4) ^ 4 = 1 :=
      (isPrimitiveRoot_stdRootOfUnity 4).pow_eq_one
    rw [det_principalSubmatrix_pair (complexFourierMatrix 4) (by decide : (0 : Fin 4) ≠ 2)]
    simp only [complexFourierMatrix_apply, Fin.val_zero, Fin.val_two, zero_mul, mul_zero,
      pow_zero, one_mul]
    have h22 : (stdRootOfUnity 4) ^ (2 * 2) = 1 := hζ
    rw [h22, sub_self]
  exact h {0, 2} h02

end Examples

end Papers.arxiv_2505_01189
