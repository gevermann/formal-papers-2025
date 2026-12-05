module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni Giuseppe Grimaldi, "Homomorphic
   encryption schemes based on coding theory and polynomials", arXiv:2509.13788,
   https://arxiv.org/abs/2509.13788. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Papers.arxiv_2509_13788.BFV

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The CKKS Approximate Homomorphic Encryption Scheme

Formalizes Section 4.4 of Giovanni Giuseppe Grimaldi,
*"Homomorphic encryption schemes based on coding theory and polynomials"* (`arXiv:2509.13788`,
`main.tex`, lines 700–780):

## Main definitions

* `Papers.arxiv_2509_13788.ckksXi`, `Papers.arxiv_2509_13788.ckksRoot`,
  `Papers.arxiv_2509_13788.CKKSComplexRing`, `Papers.arxiv_2509_13788.ckksEmbedInt`,
  `Papers.arxiv_2509_13788.ckksSigma`, `Papers.arxiv_2509_13788.ckksVandermonde`,
  `Papers.arxiv_2509_13788.ckksSigmaEquiv`: primitive `2n`-th root of unity
  `ξ = exp(2πi / (2n))`, odd-power roots `ξ^(2j+1)`, square `n × n` Vandermonde matrix, and the
  canonical embedding isomorphism `σ : ℂ[x]/(x^n + 1) ≃ₐ[ℂ] ℂ^n` (`main.tex:703–710, 721–727`).
* `Papers.arxiv_2509_13788.ckksH`, `Papers.arxiv_2509_13788.ckksPi`,
  `Papers.arxiv_2509_13788.ckksPiInv`, `Papers.arxiv_2509_13788.ckksEncode`,
  `Papers.arxiv_2509_13788.ckksDecode`: conjugate-symmetric subspace `H ⊂ ℂ^(2k)`, mirror
  projection `π : ℂ^k → ℂ^(2k)` (repaired from the typographical `z̄_n` in `main.tex:713`), and
  CKKS encoding/decoding between `ℂ^k` and `ℤ[x]/(x^(2k) + 1)` (`main.tex:711–733`).
* `Papers.arxiv_2509_13788.ckksModulus`, `Papers.arxiv_2509_13788.ringModReduce`,
  `Papers.arxiv_2509_13788.ckksHWT`, `Papers.arxiv_2509_13788.CKKSPublicKey`,
  `Papers.arxiv_2509_13788.CKKSCiphertext`, `Papers.arxiv_2509_13788.ckksPublicKey`,
  `Papers.arxiv_2509_13788.ckksEncrypt`, `Papers.arxiv_2509_13788.ckksDecrypt`,
  `Papers.arxiv_2509_13788.ckksEvalAdd`, `Papers.arxiv_2509_13788.ckksEvk`,
  `Papers.arxiv_2509_13788.ckksEvalMult`, `Papers.arxiv_2509_13788.ckksRescale`:
  levelled modulus chain `q_ℓ = p^ℓ · q₀`, ternary Hamming-weight set `HWT(h)`, key generation,
  encryption, decryption, homomorphic addition, evaluation-key multiplication, and rescaling
  (`main.tex:735–776`).

## Main results

* `Papers.arxiv_2509_13788.ckksRoot_pow_n`, `Papers.arxiv_2509_13788.ckksRoot_injective`,
  `Papers.arxiv_2509_13788.star_ckksRoot`,
  `Papers.arxiv_2509_13788.ckksVandermonde_conjTranspose_mul`,
  `Papers.arxiv_2509_13788.ckksSigma_bijective`,
  `Papers.arxiv_2509_13788.ckksSigma_embedInt_mem_H`,
  `Papers.arxiv_2509_13788.ckks_decode_encode_error_le`: canonical embedding isomorphism,
  Hermitian orthogonality `Vᴴ V = n I`, reality on `H`, and exact decoding error bound
  `‖Decode(Encode(z)) - z‖_∞ ≤ k / Δ = n / (2 Δ)`.
* `Papers.arxiv_2509_13788.ckks_decrypt_encrypt_eq`,
  `Papers.arxiv_2509_13788.ckks_evalAdd_decrypt_eq`,
  `Papers.arxiv_2509_13788.ckks_evk_eval_eq`,
  `Papers.arxiv_2509_13788.ckks_evalMult_poly_eq`,
  `Papers.arxiv_2509_13788.ckks_evk_relinearize_scaled_error`,
  `Papers.arxiv_2509_13788.ckks_rescale_scaled_error`.
* Counterexample for `main.tex:730–731` (applying `A⁻¹` a second time to rounded integer vector
  `ã ∈ ℤ^n` leaves `ℤ^n`): `Papers.arxiv_2509_13788.ckks_sigma_inv_not_int_counterexample`.
* Non-vacuity witness: `Papers.arxiv_2509_13788.ckks_nonvacuity_witness`.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_13788

open Finset Matrix Polynomial

/-! ### Canonical Embedding `σ : ℂ[x]/(x^n + 1) ≃ₐ[ℂ] ℂ^n` and Vandermonde Orthogonality
(`main.tex:703–733`) -/

section CanonicalEmbedding

/-- Primitive `2n`-th root of unity `ξ = exp(2πi / (2n))` (`main.tex:707`). -/
def ckksXi (n : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (2 * (n : ℂ)))

/-- Odd-power roots of `x^n + 1`: `ckksRoot n j = ξ^(2j + 1)` (`main.tex:709`). -/
def ckksRoot (n : ℕ) (j : Fin n) : ℂ :=
  ckksXi n ^ (2 * j.1 + 1)

/-- `ξ` is a primitive `2n`-th root of unity for `0 < n`. -/
theorem ckksXi_isPrimitiveRoot {n : ℕ} (hn : 0 < n) :
    IsPrimitiveRoot (ckksXi n) (2 * n) := by
  have h2n : 2 * n ≠ 0 := by omega
  have h := Complex.isPrimitiveRoot_exp (2 * n) h2n
  have heq : ckksXi n = Complex.exp (2 * Real.pi * Complex.I / ((2 * n : ℕ) : ℂ)) := by
    unfold ckksXi
    push_cast
    rfl
  rwa [heq]

/-- `ξ^n = -1` for `0 < n`. -/
theorem ckksXi_pow_n {n : ℕ} (hn : 0 < n) : ckksXi n ^ n = -1 := by
  unfold ckksXi
  rw [← Complex.exp_nat_mul]
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg : (n : ℂ) * (2 * Real.pi * Complex.I / (2 * (n : ℂ))) = Real.pi * Complex.I := by
    field_simp [hnC]
  rw [harg, Complex.exp_pi_mul_I]

/-- Every odd power `ξ^(2j + 1)` is a root of `x^n + 1`, i.e., `(ckksRoot n j)^n = -1`. -/
theorem ckksRoot_pow_n {n : ℕ} (hn : 0 < n) (j : Fin n) : ckksRoot n j ^ n = -1 := by
  unfold ckksRoot
  rw [← pow_mul, mul_comm (2 * j.1 + 1) n, pow_mul, ckksXi_pow_n hn]
  rw [pow_add, pow_mul, pow_one, neg_one_sq, one_pow, one_mul]

/-- Every `ckksXi n` lies on the complex unit circle: `‖ckksXi n‖ = 1`. -/
theorem ckksXi_norm (n : ℕ) : ‖ckksXi n‖ = 1 := by
  unfold ckksXi
  have harg : (2 * Real.pi * Complex.I / (2 * (n : ℂ))) =
      ((2 * Real.pi / (2 * (n : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

/-- Every `ckksRoot n j` lies on the complex unit circle: `‖ckksRoot n j‖ = 1`. -/
theorem ckksRoot_norm (n : ℕ) (j : Fin n) : ‖ckksRoot n j‖ = 1 := by
  unfold ckksRoot
  rw [norm_pow, ckksXi_norm, one_pow]

/-- Complex conjugation reverses the index of odd-power roots:
`star (ckksRoot n j) = ckksRoot n (n - 1 - j)`. -/
theorem star_ckksRoot {n : ℕ} (hn : 0 < n) (j : Fin n) :
    star (ckksRoot n j) = ckksRoot n ⟨n - 1 - j.1, by omega⟩ := by
  have hprod : ckksRoot n j * ckksRoot n ⟨n - 1 - j.1, by omega⟩ = 1 := by
    unfold ckksRoot
    rw [← pow_add]
    have hexp : (2 * j.1 + 1) + (2 * (n - 1 - j.1) + 1) = 2 * n := by omega
    rw [hexp, mul_comm 2 n, pow_mul, ckksXi_pow_n hn, neg_one_sq]
  have hstar_mul : ckksRoot n j * star (ckksRoot n j) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, ckksRoot_norm]
    norm_num
  have hne : ckksRoot n j ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hprod
    exact zero_ne_one hprod
  exact mul_left_cancel₀ hne (hstar_mul.trans hprod.symm)

/-- The `n` roots `ξ, ξ^3, …, ξ^(2n - 1)` are pairwise distinct for `0 < n`. -/
theorem ckksRoot_injective {n : ℕ} (hn : 0 < n) : Function.Injective (ckksRoot n) := by
  intro i j hij
  have hprim := ckksXi_isPrimitiveRoot hn
  have hpow : (ckksXi n) ^ (2 * i.1 + 1) = (ckksXi n) ^ (2 * j.1 + 1) := hij
  have heq := hprim.injOn_pow (by simp; omega) (by simp; omega) hpow
  exact Fin.ext (by omega)

/-- Complex negacyclic quotient ring `ℂ[x]/(x^n + 1)` (`main.tex:705`). -/
abbrev CKKSComplexRing (n : ℕ) : Type :=
  AdjoinRoot (cyclotomicPoly ℂ n)

/-- Canonical ring embedding `ℤ[x]/(x^n + 1) →+* ℂ[x]/(x^n + 1)`. -/
def ckksEmbedInt (n : ℕ) : BFVRing n →+* CKKSComplexRing n :=
  AdjoinRoot.lift
    ((AdjoinRoot.of (cyclotomicPoly ℂ n)).comp (Int.castRingHom ℂ))
    (AdjoinRoot.root (cyclotomicPoly ℂ n))
    (by
      rw [← Polynomial.eval₂_map, cyclotomicPoly_map]
      exact AdjoinRoot.eval₂_root (cyclotomicPoly ℂ n))

/-- `ckksEmbedInt` maps integer constants to complex constants. -/
theorem ckksEmbedInt_of (n : ℕ) (a : ℤ) :
    ckksEmbedInt n (AdjoinRoot.of (cyclotomicPoly ℤ n) a) =
      AdjoinRoot.of (cyclotomicPoly ℂ n) (a : ℂ) :=
  AdjoinRoot.lift_of _

/-- `ckksEmbedInt` maps the adjoined root `x` to `x`. -/
@[simp]
theorem ckksEmbedInt_root (n : ℕ) :
    ckksEmbedInt n (AdjoinRoot.root (cyclotomicPoly ℤ n)) =
      AdjoinRoot.root (cyclotomicPoly ℂ n) :=
  AdjoinRoot.lift_root _

/-- `ckksEmbedInt` casts every power-basis coefficient from `ℤ` to `ℂ`. -/
theorem ringCoeffs_ckksEmbedInt {n : ℕ} (hn : 0 < n) (x : BFVRing n) (i : Fin n) :
    ringCoeffs (R := ℂ) hn (ckksEmbedInt n x) i = (ringCoeffs (R := ℤ) hn x i : ℂ) := by
  have hx : ckksEmbedInt n x =
      ringOfCoeffs (R := ℂ) hn (fun j ↦ (ringCoeffs (R := ℤ) hn x j : ℂ)) := by
    conv_lhs => rw [← ringOfCoeffs_ringCoeffs hn x, ringOfCoeffs_eq_sum_smul]
    rw [ringOfCoeffs_eq_sum_smul, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ringBasis_apply, ringBasis_apply, Algebra.smul_def, Algebra.smul_def,
      AdjoinRoot.algebraMap_eq, AdjoinRoot.algebraMap_eq, map_mul, ckksEmbedInt_of,
      map_pow, ckksEmbedInt_root]
  rw [hx, ringCoeffs_ringOfCoeffs]

private lemma ckksEvalAt_root_zero {n : ℕ} (hn : 0 < n) (j : Fin n) :
    Polynomial.eval₂ (RingHom.id ℂ) (ckksRoot n j) (cyclotomicPoly ℂ n) = 0 := by
  rw [cyclotomicPoly_eq]
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_one,
    ckksRoot_pow_n hn, neg_add_cancel]

/-- Single-root evaluation homomorphism `ℂ[x]/(x^n + 1) →ₐ[ℂ] ℂ` sending `x ↦ ξ^(2j + 1)`. -/
def ckksEvalAt {n : ℕ} (hn : 0 < n) (j : Fin n) : CKKSComplexRing n →ₐ[ℂ] ℂ where
  toRingHom := AdjoinRoot.lift (RingHom.id ℂ) (ckksRoot n j) (ckksEvalAt_root_zero hn j)
  commutes' := fun a ↦ by
    change AdjoinRoot.lift (RingHom.id ℂ) (ckksRoot n j) (ckksEvalAt_root_zero hn j)
      (AdjoinRoot.of _ a) = a
    exact AdjoinRoot.lift_of _

/-- `ckksEvalAt` maps constant complex scalars to themselves. -/
@[simp]
theorem ckksEvalAt_of {n : ℕ} (hn : 0 < n) (j : Fin n) (a : ℂ) :
    ckksEvalAt hn j (AdjoinRoot.of (cyclotomicPoly ℂ n) a) = a := by
  change AdjoinRoot.lift (RingHom.id ℂ) (ckksRoot n j) (ckksEvalAt_root_zero hn j)
    (AdjoinRoot.of _ a) = a
  exact AdjoinRoot.lift_of _

/-- `ckksEvalAt` maps the adjoined root `x` to `ckksRoot n j`. -/
@[simp]
theorem ckksEvalAt_root {n : ℕ} (hn : 0 < n) (j : Fin n) :
    ckksEvalAt hn j (AdjoinRoot.root (cyclotomicPoly ℂ n)) = ckksRoot n j := by
  change AdjoinRoot.lift (RingHom.id ℂ) (ckksRoot n j) (ckksEvalAt_root_zero hn j)
    (AdjoinRoot.root _) = ckksRoot n j
  exact AdjoinRoot.lift_root _

/-- Canonical embedding `σ : ℂ[x]/(x^n + 1) →ₐ[ℂ] ℂ^n`,
`σ(f) = (f(ξ), f(ξ^3), …, f(ξ^(2n - 1)))` (`main.tex:705–709`). -/
def ckksSigma {n : ℕ} (hn : 0 < n) : CKKSComplexRing n →ₐ[ℂ] (Fin n → ℂ) :=
  AlgHom.pi (fun j : Fin n ↦ ckksEvalAt hn j)

/-- Square `n × n` Vandermonde matrix `V_{i,j} = (ξ^(2i + 1))^j` (`main.tex:721–727`, repaired to
square `n × n` dimensions matching `deg(x^n + 1) = n`). -/
def ckksVandermonde (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.vandermonde (ckksRoot n)

/-- Canonical embedding agrees with multiplying the coefficient vector by `ckksVandermonde n`. -/
theorem ckksSigma_eq_vandermonde_mulVec {n : ℕ} (hn : 0 < n) (f : CKKSComplexRing n) :
    ckksSigma hn f = ckksVandermonde n *ᵥ ringCoeffs (R := ℂ) hn f := by
  ext i
  conv_lhs => rw [← ringOfCoeffs_ringCoeffs (R := ℂ) hn f, ringOfCoeffs_eq_sum_smul]
  rw [ckksSigma, AlgHom.pi_apply, map_sum]
  simp only [Matrix.mulVec, dotProduct, ckksVandermonde, Matrix.vandermonde_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ringBasis_apply, Algebra.smul_def, AdjoinRoot.algebraMap_eq, map_mul, ckksEvalAt_of,
    map_pow, ckksEvalAt_root, mul_comm]

/-- Determinant of `ckksVandermonde n` is nonzero for `0 < n`. -/
theorem ckksVandermonde_det_ne_zero {n : ℕ} (hn : 0 < n) :
    (ckksVandermonde n).det ≠ 0 := by
  unfold ckksVandermonde
  rw [Matrix.det_vandermonde]
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
  rw [Finset.mem_Ioi] at hj
  exact sub_ne_zero.mpr (fun h ↦ (ne_of_gt hj) (ckksRoot_injective hn h))

/-- Hermitian orthogonality of the Vandermonde columns: `Vᴴ * V = n • 1` (`main.tex:719`). -/
theorem ckksVandermonde_conjTranspose_mul {n : ℕ} (hn : 0 < n) :
    (ckksVandermonde n)ᴴ * ckksVandermonde n = (n : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  ext k l
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simp only [Matrix.conjTranspose_apply, ckksVandermonde, Matrix.vandermonde_apply, star_pow]
  by_cases hkl : k = l
  · subst hkl
    simp only [↓reduceIte, mul_one]
    have hterm : ∀ j : Fin n, star (ckksRoot n j) ^ (k : ℕ) * ckksRoot n j ^ (k : ℕ) = 1 := by
      intro j
      rw [← mul_pow, mul_comm, Complex.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, ckksRoot_norm]
      norm_num
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  · simp only [hkl, ↓reduceIte, mul_zero]
    have hstar_inv : ∀ j : Fin n, star (ckksRoot n j) = (ckksRoot n j)⁻¹ := by
      intro j
      have hmul : ckksRoot n j * star (ckksRoot n j) = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, ckksRoot_norm]
        norm_num
      have hne : ckksRoot n j ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hmul; exact zero_ne_one hmul
      exact mul_left_cancel₀ hne (hmul.trans (mul_inv_cancel₀ hne).symm)
    have hsum_zero : ∀ d : ℕ, 0 < d → d < n →
        ∑ j : Fin n, ckksRoot n j ^ d = 0 := by
      intro d hd0 hdn
      set r : ℂ := ckksXi n ^ (2 * d)
      have hr_ne1 : r ≠ 1 := by
        intro h1
        have hprim := ckksXi_isPrimitiveRoot hn
        have hdiv : 2 * n ∣ 2 * d := hprim.dvd_of_pow_eq_one (2 * d) h1
        have hle : 2 * n ≤ 2 * d := Nat.le_of_dvd (by omega) hdiv
        omega
      have hr_pow : r ^ n = 1 := by
        dsimp only [r]
        rw [← pow_mul, show 2 * d * n = n * (2 * d) by ring, pow_mul, ckksXi_pow_n hn,
          pow_mul, neg_one_sq, one_pow]
      have hfactor : ∑ j : Fin n, ckksRoot n j ^ d =
          ckksXi n ^ d * ∑ j ∈ Finset.range n, r ^ j := by
        unfold ckksRoot
        rw [Fin.sum_univ_eq_sum_range (fun j ↦ (ckksXi n ^ (2 * j + 1)) ^ d) n,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [r]
        rw [← pow_mul, ← pow_mul, ← pow_add]
        congr 1
        ring
      have hgeom : (∑ j ∈ Finset.range n, r ^ j) * (r - 1) = r ^ n - 1 :=
        geom_sum_mul r n
      rw [hr_pow, sub_self] at hgeom
      have hzero : ∑ j ∈ Finset.range n, r ^ j = 0 :=
        (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hr_ne1)
      rw [hfactor, hzero, mul_zero]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hkl) with hlt | hgt
    · have hterm : ∀ j : Fin n,
          star (ckksRoot n j) ^ (k : ℕ) * ckksRoot n j ^ (l : ℕ) =
            ckksRoot n j ^ (l.1 - k.1) := by
        intro j
        rw [hstar_inv, inv_pow]
        have hne : ckksRoot n j ≠ 0 := by
          intro h0; have := ckksRoot_norm n j; rw [h0, norm_zero] at this; norm_num at this
        have hsplit : (l : ℕ) = (k : ℕ) + (l.1 - k.1) := by omega
        conv_lhs => rw [hsplit, pow_add]
        rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hne), one_mul]
      simp_rw [hterm]
      exact hsum_zero (l.1 - k.1) (by omega) (by omega)
    · have hterm : ∀ j : Fin n,
          star (ckksRoot n j) ^ (k : ℕ) * ckksRoot n j ^ (l : ℕ) =
            star (ckksRoot n j ^ (k.1 - l.1)) := by
        intro j
        rw [star_pow, hstar_inv, inv_pow, inv_pow]
        have hne : ckksRoot n j ≠ 0 := by
          intro h0; have := ckksRoot_norm n j; rw [h0, norm_zero] at this; norm_num at this
        have hsplit : (k : ℕ) = (l : ℕ) + (k.1 - l.1) := by omega
        conv_lhs => rw [hsplit, pow_add, mul_inv]
        rw [mul_comm ((ckksRoot n j ^ (l : ℕ))⁻¹), mul_assoc,
          inv_mul_cancel₀ (pow_ne_zero _ hne), mul_one]
      simp_rw [hterm]
      rw [← star_sum, hsum_zero (k.1 - l.1) (by omega) (by omega), star_zero]

/-- Explicit inverse formula for the square Vandermonde matrix:
`(ckksVandermonde n)⁻¹ = (n : ℂ)⁻¹ • (ckksVandermonde n)ᴴ`. -/
theorem ckksVandermonde_inv_eq {n : ℕ} (hn : 0 < n) :
    (ckksVandermonde n)⁻¹ = ((n : ℂ)⁻¹) • (ckksVandermonde n)ᴴ := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hleft : (((n : ℂ)⁻¹) • (ckksVandermonde n)ᴴ) * ckksVandermonde n = 1 := by
    rw [Matrix.smul_mul, ckksVandermonde_conjTranspose_mul hn, smul_smul, inv_mul_cancel₀ hnC,
      one_smul]
  have hunit : IsUnit (ckksVandermonde n).det := (ckksVandermonde_det_ne_zero hn).isUnit
  calc (ckksVandermonde n)⁻¹
      = 1 * (ckksVandermonde n)⁻¹ := (Matrix.one_mul _).symm
    _ = ((((n : ℂ)⁻¹) • (ckksVandermonde n)ᴴ) * ckksVandermonde n) * (ckksVandermonde n)⁻¹ := by
        rw [hleft]
    _ = (((n : ℂ)⁻¹) • (ckksVandermonde n)ᴴ) *
          (ckksVandermonde n * (ckksVandermonde n)⁻¹) := Matrix.mul_assoc _ _ _
    _ = (((n : ℂ)⁻¹) • (ckksVandermonde n)ᴴ) * 1 := by
        rw [Matrix.mul_nonsing_inv _ hunit]
    _ = ((n : ℂ)⁻¹) • (ckksVandermonde n)ᴴ := Matrix.mul_one _

/-- `ckksSigma hn : ℂ[x]/(x^n + 1) →ₐ[ℂ] ℂ^n` is bijective (`main.tex:705`). -/
theorem ckksSigma_bijective {n : ℕ} (hn : 0 < n) : Function.Bijective (ckksSigma hn) := by
  have hunit : IsUnit (ckksVandermonde n).det := (ckksVandermonde_det_ne_zero hn).isUnit
  constructor
  · intro f g hfg
    rw [ckksSigma_eq_vandermonde_mulVec, ckksSigma_eq_vandermonde_mulVec] at hfg
    have hcoeff : ringCoeffs (R := ℂ) hn f = ringCoeffs (R := ℂ) hn g := by
      have h1 := congrArg ((ckksVandermonde n)⁻¹ *ᵥ ·) hfg
      simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec] using h1
    exact ringCoeffs_injective (R := ℂ) hn hcoeff
  · intro w
    refine ⟨ringOfCoeffs (R := ℂ) hn ((ckksVandermonde n)⁻¹ *ᵥ w), ?_⟩
    rw [ckksSigma_eq_vandermonde_mulVec, ringCoeffs_ringOfCoeffs, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]

/-- The canonical embedding `σ : ℂ[x]/(x^n + 1) ≃ₐ[ℂ] ℂ^n` as an algebra equivalence
(`main.tex:705`). -/
def ckksSigmaEquiv {n : ℕ} (hn : 0 < n) : CKKSComplexRing n ≃ₐ[ℂ] (Fin n → ℂ) :=
  AlgEquiv.ofBijective (ckksSigma hn) (ckksSigma_bijective hn)

/-- Conjugate-symmetric subspace `H = {w ∈ ℂ^n | ∀ j, w (n - 1 - j) = star (w j)}`
(`main.tex:711–714`). -/
def ckksH (n : ℕ) : Set (Fin n → ℂ) :=
  {w | ∀ j : Fin n, w ⟨n - 1 - j.1, by omega⟩ = star (w j)}

/-- Conjugate-mirror embedding `π : ℂ^k → ℂ^(2k)`,
`π(z) = (z₀, …, z_{k-1}, z̄_{k-1}, …, z̄₀)` (`main.tex:713`, repairing the trailing `z̄_n` typo). -/
def ckksPi {k : ℕ} (z : Fin k → ℂ) : Fin (2 * k) → ℂ :=
  fun j ↦ if h : j.1 < k then z ⟨j.1, h⟩ else star (z ⟨2 * k - 1 - j.1, by omega⟩)

/-- Inverse projection `π⁻¹ : ℂ^(2k) → ℂ^k` extracting the first `k` slots (`main.tex:733`). -/
def ckksPiInv {k : ℕ} (w : Fin (2 * k) → ℂ) : Fin k → ℂ :=
  fun j ↦ w ⟨j.1, by omega⟩

/-- `π⁻¹ (π z) = z`. -/
@[simp]
theorem ckksPiInv_ckksPi {k : ℕ} (z : Fin k → ℂ) : ckksPiInv (ckksPi z) = z := by
  ext j
  simp [ckksPiInv, ckksPi, j.2]

/-- `π z` always lands in the conjugate-symmetric subspace `H ⊂ ℂ^(2k)`. -/
theorem ckksPi_mem_H {k : ℕ} (z : Fin k → ℂ) : ckksPi z ∈ ckksH (2 * k) := by
  intro j
  unfold ckksPi
  by_cases hj : j.1 < k
  · have hnot : ¬ (2 * k - 1 - j.1 < k) := by omega
    simp only [hj, ↓reduceDIte, hnot]
    congr 2
    ext
    dsimp only
    omega
  · have hlt : 2 * k - 1 - j.1 < k := by omega
    simp only [hj, ↓reduceDIte, hlt, star_star]

/-- `π` preserves componentwise addition. -/
theorem ckksPi_add {k : ℕ} (z₁ z₂ : Fin k → ℂ) :
    ckksPi (z₁ + z₂) = ckksPi z₁ + ckksPi z₂ := by
  ext j
  unfold ckksPi
  by_cases hj : j.1 < k <;> simp [hj]

/-- `π` preserves componentwise (Hadamard) multiplication. -/
theorem ckksPi_mul {k : ℕ} (z₁ z₂ : Fin k → ℂ) :
    ckksPi (fun i ↦ z₁ i * z₂ i) = fun j ↦ ckksPi z₁ j * ckksPi z₂ j := by
  ext j
  unfold ckksPi
  by_cases hj : j.1 < k <;> simp [hj]

/-- Every integer polynomial `f ∈ ℤ[x]/(x^n + 1)` embeds into `H`: `σ(f) ∈ ckksH n`. -/
theorem ckksSigma_embedInt_mem_H {n : ℕ} (hn : 0 < n) (f : BFVRing n) :
    ckksSigma hn (ckksEmbedInt n f) ∈ ckksH n := by
  intro j
  rw [ckksSigma_eq_vandermonde_mulVec]
  simp only [Matrix.mulVec, dotProduct, ckksVandermonde, Matrix.vandermonde_apply,
    ringCoeffs_ckksEmbedInt]
  rw [Complex.star_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, map_pow, map_intCast, ← Complex.star_def, star_ckksRoot hn]

/-- For every `w ∈ ckksH n`, the inverse Vandermonde coordinates `(V⁻¹ *ᵥ w) i` are purely real. -/
theorem ckksVandermonde_inv_mulVec_im_eq_zero {n : ℕ} (hn : 0 < n) {w : Fin n → ℂ}
    (hw : w ∈ ckksH n) (i : Fin n) :
    (((ckksVandermonde n)⁻¹ *ᵥ w) i).im = 0 := by
  have hstar : star (((ckksVandermonde n)⁻¹ *ᵥ w) i) = ((ckksVandermonde n)⁻¹ *ᵥ w) i := by
    rw [ckksVandermonde_inv_eq hn]
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, mul_assoc,
      Matrix.conjTranspose_apply, ckksVandermonde, Matrix.vandermonde_apply]
    rw [← Finset.mul_sum, star_mul', star_inv₀,
      Complex.star_def, Complex.conj_natCast, ← Complex.star_def]
    congr 1
    rw [star_sum]
    let rev : Fin n ≃ Fin n :=
      { toFun := fun j ↦ ⟨n - 1 - j.1, by omega⟩
        invFun := fun j ↦ ⟨n - 1 - j.1, by omega⟩
        left_inv := fun j ↦ Fin.ext (by dsimp only; omega)
        right_inv := fun j ↦ Fin.ext (by dsimp only; omega) }
    rw [← Equiv.sum_comp rev]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hrev_root : ckksRoot n (rev j) = star (ckksRoot n j) := (star_ckksRoot hn j).symm
    have hrev_w : star (w (rev j)) = w j := by
      have h1 := hw j
      change w (rev j) = star (w j) at h1
      rw [h1, star_star]
    rw [star_mul', star_star, hrev_root, hrev_w, ← star_pow]
  have hconj : ((ckksVandermonde n)⁻¹ *ᵥ w) i = star (((ckksVandermonde n)⁻¹ *ᵥ w) i) :=
    hstar.symm
  have him := congrArg Complex.im hconj
  rw [Complex.star_def, Complex.conj_im] at him
  linarith

/-- Repaired CKKS encoding `Encode(z, Δ) ∈ ℤ[x]/(x^(2k) + 1)` (`main.tex:715–731`):
computes the real coordinates `a = V⁻¹ · (Δ · π(z))` in the canonical lattice basis
`{σ(x^0), …, σ(x^(2k-1))}` and rounds each `a_i` to the nearest integer `ã_i = ⌈a_i⌋`, returning
`∑ ã_i x^i ∈ ℤ[x]/(x^(2k) + 1)`. -/
def ckksEncode {k : ℕ} (hk : 0 < k) (Δ : ℝ) (z : Fin k → ℂ) : BFVRing (2 * k) :=
  let hn : 0 < 2 * k := by omega
  let a : Fin (2 * k) → ℂ := (ckksVandermonde (2 * k))⁻¹ *ᵥ ((Δ : ℂ) • ckksPi z)
  ringOfCoeffs (R := ℤ) hn fun i ↦ roundInt (a i).re

/-- CKKS decoding `Decode(g, Δ) = π⁻¹(σ(Δ⁻¹ · g)) ∈ ℂ^k` (`main.tex:733`). -/
def ckksDecode {k : ℕ} (hk : 0 < k) (Δ : ℝ) (g : BFVRing (2 * k)) : Fin k → ℂ :=
  let hn : 0 < 2 * k := by omega
  ckksPiInv ((Δ⁻¹ : ℂ) • ckksSigma hn (ckksEmbedInt (2 * k) g))

/-- Exact CKKS encoding-decoding approximation bound (`main.tex:715–733`):
for `0 < k`, `0 < Δ`, and any `z : Fin k → ℂ`, every slot `j` satisfies
`‖Decode(Encode(z, Δ), Δ) j - z j‖ ≤ k / Δ = (2k) / (2 Δ)`. -/
theorem ckks_decode_encode_error_le {k : ℕ} (hk : 0 < k) {Δ : ℝ} (hΔ : 0 < Δ)
    (z : Fin k → ℂ) (j : Fin k) :
    ‖ckksDecode hk Δ (ckksEncode hk Δ z) j - z j‖ ≤ (k : ℝ) / Δ := by
  let hn : 0 < 2 * k := by omega
  set a : Fin (2 * k) → ℂ := (ckksVandermonde (2 * k))⁻¹ *ᵥ ((Δ : ℂ) • ckksPi z)
  have hH : ((Δ : ℂ) • ckksPi z) ∈ ckksH (2 * k) := by
    intro idx
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.star_def, ckksPi_mem_H z idx]
  have ha_real : ∀ i : Fin (2 * k), a i = ((a i).re : ℂ) := by
    intro i
    apply Complex.ext
    · simp
    · simp only [Complex.ofReal_im]
      exact ckksVandermonde_inv_mulVec_im_eq_zero hn hH i
  have hunit : IsUnit (ckksVandermonde (2 * k)).det := (ckksVandermonde_det_ne_zero hn).isUnit
  have hVa : ckksVandermonde (2 * k) *ᵥ a = (Δ : ℂ) • ckksPi z := by
    dsimp only [a]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  let idx : Fin (2 * k) := ⟨j.1, by omega⟩
  have hpi_idx : ckksPi z idx = z j := by
    simp [ckksPi, idx, j.2]
  have hΔC : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ.ne'
  have hdiff : ckksDecode hk Δ (ckksEncode hk Δ z) j - z j =
      (Δ⁻¹ : ℂ) * ∑ i : Fin (2 * k), ckksRoot (2 * k) idx ^ (i : ℕ) *
        ((((roundInt (a i).re : ℤ) : ℝ) - (a i).re : ℝ) : ℂ) := by
    have hsig : ckksSigma hn (ckksEmbedInt (2 * k) (ckksEncode hk Δ z)) idx =
        ∑ i : Fin (2 * k), ckksRoot (2 * k) idx ^ (i : ℕ) * ((roundInt (a i).re : ℤ) : ℂ) := by
      rw [ckksSigma_eq_vandermonde_mulVec]
      simp only [Matrix.mulVec, dotProduct, ckksVandermonde, Matrix.vandermonde_apply,
        ringCoeffs_ckksEmbedInt, ckksEncode, ringCoeffs_ringOfCoeffs]
      rfl
    have hDz : (Δ : ℂ) * z j =
        ∑ i : Fin (2 * k), ckksRoot (2 * k) idx ^ (i : ℕ) * ((a i).re : ℂ) := by
      have h0 := congr_fun hVa idx
      simp only [Pi.smul_apply, smul_eq_mul, hpi_idx, Matrix.mulVec, dotProduct,
        ckksVandermonde, Matrix.vandermonde_apply] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← ha_real i]
    unfold ckksDecode ckksPiInv
    simp only [Pi.smul_apply, smul_eq_mul]
    change (Δ⁻¹ : ℂ) * ckksSigma hn (ckksEmbedInt (2 * k) (ckksEncode hk Δ z)) idx - z j = _
    rw [hsig]
    have hzj : z j = (Δ⁻¹ : ℂ) * ((Δ : ℂ) * z j) := by
      rw [← mul_assoc, inv_mul_cancel₀ hΔC, one_mul]
    conv_lhs => rw [hzj, hDz, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    push_cast
    ring
  rw [hdiff, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hΔ.le]
  have hsum_le : ‖∑ i : Fin (2 * k), ckksRoot (2 * k) idx ^ (i : ℕ) *
      ((((roundInt (a i).re : ℤ) : ℝ) - (a i).re : ℝ) : ℂ)‖ ≤ (k : ℝ) := by
    calc ‖∑ i : Fin (2 * k), ckksRoot (2 * k) idx ^ (i : ℕ) *
            ((((roundInt (a i).re : ℤ) : ℝ) - (a i).re : ℝ) : ℂ)‖
        ≤ ∑ i : Fin (2 * k), ‖ckksRoot (2 * k) idx ^ (i : ℕ) *
            ((((roundInt (a i).re : ℤ) : ℝ) - (a i).re : ℝ) : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin (2 * k), ((1 : ℝ) / 2) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [norm_mul, norm_pow, ckksRoot_norm, one_pow, one_mul, Complex.norm_real,
            Real.norm_eq_abs]
          exact abs_roundInt_sub_le (a i).re
      _ = (k : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  calc Δ⁻¹ * ‖∑ i : Fin (2 * k), ckksRoot (2 * k) idx ^ (i : ℕ) *
          ((((roundInt (a i).re : ℤ) : ℝ) - (a i).re : ℝ) : ℂ)‖
      ≤ Δ⁻¹ * (k : ℝ) := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hΔ.le)
    _ = (k : ℝ) / Δ := by rw [div_eq_inv_mul]

/-- Counterexample documenting `main.tex:730–731`: applying `A⁻¹ = (ckksVandermonde n)⁻¹` directly
to a rounded integer vector `ã ∈ ℤ^n` does NOT in general yield integer polynomial coefficients.
For `n = 2` (`ξ = exp(iπ/2) = i`) and `ã = (1, 0)`, the `0`-th coordinate of `V⁻¹ ã` is
`1/2 ∉ ℤ`. -/
theorem ckks_sigma_inv_not_int_counterexample :
    let aTilde : Fin 2 → ℂ := ![1, 0]
    ∀ m : ℤ, ((ckksVandermonde 2)⁻¹ *ᵥ aTilde) 0 ≠ (m : ℂ) := by
  intro aTilde m hm
  rw [ckksVandermonde_inv_eq (by decide : 0 < 2)] at hm
  simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul,
    Matrix.conjTranspose_apply, ckksVandermonde, Matrix.vandermonde_apply, Fin.sum_univ_two,
    aTilde, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, pow_zero, star_one,
    mul_one, mul_zero, add_zero] at hm
  have hre := congrArg Complex.re hm
  have hlhs : ((((2 : ℕ) : ℂ)⁻¹ : ℂ)).re = (1 : ℝ) / 2 := by norm_num
  rw [hlhs, Complex.intCast_re] at hre
  have hmul : (2 : ℝ) * (m : ℝ) = 1 := by linarith
  have hmulZ : (2 : ℤ) * m = 1 := by exact_mod_cast hmul
  omega

end CanonicalEmbedding

/-! ### Levelled CKKS Encryption, Decryption, Multiplication, and Rescaling (`main.tex:735–779`) -/

section CKKSScheme

/-- Levelled ciphertext modulus `q_ℓ = p^ℓ · q₀` (`main.tex:735`). -/
def ckksModulus (q₀ p ℓ : ℕ) : ℕ :=
  p ^ ℓ * q₀

/-- Modulus-reduction ring homomorphism `R_{q₁} →+* R_{q₂}` whenever `q₂ ∣ q₁`. -/
def ringModReduce {q₁ q₂ n : ℕ} (hdvd : q₂ ∣ q₁) : BFVRingMod q₁ n →+* BFVRingMod q₂ n :=
  AdjoinRoot.lift
    ((AdjoinRoot.of (cyclotomicPoly (ZMod q₂) n)).comp (ZMod.castHom hdvd (ZMod q₂)))
    (AdjoinRoot.root (cyclotomicPoly (ZMod q₂) n))
    (by
      rw [← Polynomial.eval₂_map, cyclotomicPoly_map]
      exact AdjoinRoot.eval₂_root (cyclotomicPoly (ZMod q₂) n))

/-- `ringModReduce` commutes with `ringModMap`: reducing from `ℤ` to `q₁` and then to `q₂` equals
reducing directly from `ℤ` to `q₂`. -/
theorem ringModReduce_ringModMap {q₁ q₂ n : ℕ} (hdvd : q₂ ∣ q₁) (x : BFVRing n) :
    ringModReduce hdvd (ringModMap q₁ n x) = ringModMap q₂ n x := by
  induction x using AdjoinRoot.induction_on with
  | ih p =>
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      simp only [map_add, ih₁, ih₂]
    | monomial k a =>
      have hmk : AdjoinRoot.mk (cyclotomicPoly ℤ n) (Polynomial.monomial k a) =
          AdjoinRoot.of (cyclotomicPoly ℤ n) a * AdjoinRoot.root (cyclotomicPoly ℤ n) ^ k := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
        rfl
      rw [hmk]
      simp only [map_mul, map_pow, ringModMap_of, ringModMap_root, ringModReduce,
        AdjoinRoot.lift_root, map_intCast]

/-- Divisibility along the CKKS modulus chain: `ℓ ≤ L → q_ℓ ∣ q_L` (`main.tex:735`). -/
theorem ckksModulus_dvd_of_le (q₀ p : ℕ) {ℓ L : ℕ} (hℓL : ℓ ≤ L) :
    ckksModulus q₀ p ℓ ∣ ckksModulus q₀ p L := by
  refine ⟨p ^ (L - ℓ), ?_⟩
  unfold ckksModulus
  calc p ^ L * q₀ = p ^ (ℓ + (L - ℓ)) * q₀ := by rw [Nat.add_sub_of_le hℓL]
    _ = (p ^ ℓ * q₀) * p ^ (L - ℓ) := by rw [pow_add]; ring

/-- Hamming-weight-`h` ternary polynomial set `HWT(h) ⊂ R` with coefficients in `{-1, 0, 1}`
and exactly `h` nonzero coefficients (`main.tex:736–739`). -/
def ckksHWT {n : ℕ} (hn : 0 < n) (h : ℕ) : Set (BFVRing n) :=
  {f | (∀ i : Fin n, ringCoeffs (R := ℤ) hn f i ∈ ({-1, 0, 1} : Set ℤ)) ∧
    (Finset.univ.filter fun i : Fin n ↦ ringCoeffs (R := ℤ) hn f i ≠ 0).card = h}

/-- CKKS public key `pk = (-a · s + e mod q_L, a) ∈ R_{q_L}^2` (`main.tex:747`). -/
@[ext]
structure CKKSPublicKey (qL n : ℕ) where
  /-- First component `pk[0] = -a · s + e mod q_L`. -/
  pk0 : BFVRingMod qL n
  /-- Second component `pk[1] = a`. -/
  pk1 : BFVRingMod qL n

/-- CKKS ciphertext `c = (c[0], c[1]) ∈ R_{q_ℓ}^2` (`main.tex:751`). -/
@[ext]
structure CKKSCiphertext (qℓ n : ℕ) where
  /-- First component `c[0]`. -/
  c0 : BFVRingMod qℓ n
  /-- Second component `c[1]`. -/
  c1 : BFVRingMod qℓ n

/-- CKKS key generation for public key (`main.tex:747`):
`pk = (-a · s + e mod q_L, a)`. -/
def ckksPublicKey (qL n : ℕ) (s e : BFVRing n) (a : BFVRingMod qL n) : CKKSPublicKey qL n :=
  ⟨-a * ringModMap qL n s + ringModMap qL n e, a⟩

/-- CKKS encryption at level `ℓ ≤ L` (`main.tex:751`):
`c = (v · pk[0] + m + e₀ mod q_ℓ, v · pk[1] + e₁ mod q_ℓ)`. -/
def ckksEncrypt {q₀ p ℓ L n : ℕ} (hℓL : ℓ ≤ L)
    (pk : CKKSPublicKey (ckksModulus q₀ p L) n) (m v e₀ e₁ : BFVRing n) :
    CKKSCiphertext (ckksModulus q₀ p ℓ) n :=
  let hdvd := ckksModulus_dvd_of_le q₀ p hℓL
  let qℓ := ckksModulus q₀ p ℓ
  ⟨ringModMap qℓ n v * ringModReduce hdvd pk.pk0 + ringModMap qℓ n m + ringModMap qℓ n e₀,
    ringModMap qℓ n v * ringModReduce hdvd pk.pk1 + ringModMap qℓ n e₁⟩

/-- CKKS decryption (`main.tex:756`): `c[0] + c[1] · s (mod q_ℓ)`. -/
def ckksDecrypt {qℓ n : ℕ} (s : BFVRing n) (ct : CKKSCiphertext qℓ n) : BFVRingMod qℓ n :=
  ct.c0 + ct.c1 * ringModMap qℓ n s

/-- Exact CKKS decryption phase identity (`main.tex:747–758`):
`ckksDecrypt s (ckksEncrypt hℓL pk m v e₀ e₁) = m + (v · e + e₀ + e₁ · s)` in `R_{q_ℓ}`. -/
theorem ckks_decrypt_encrypt_eq {q₀ p ℓ L n : ℕ} (hℓL : ℓ ≤ L)
    (s e : BFVRing n) (a : BFVRingMod (ckksModulus q₀ p L) n)
    (m v e₀ e₁ : BFVRing n) :
    ckksDecrypt s (ckksEncrypt hℓL (ckksPublicKey (ckksModulus q₀ p L) n s e a) m v e₀ e₁) =
      ringModMap (ckksModulus q₀ p ℓ) n (m + (v * e + e₀ + e₁ * s)) := by
  simp only [ckksDecrypt, ckksEncrypt, ckksPublicKey, map_add, map_mul, map_neg,
    ringModReduce_ringModMap]
  ring

/-- CKKS homomorphic addition (`main.tex:762`): `c₃ = c₁ + c₂ (mod q_ℓ)`. -/
def ckksEvalAdd {qℓ n : ℕ} (c₁ c₂ : CKKSCiphertext qℓ n) : CKKSCiphertext qℓ n :=
  ⟨c₁.c0 + c₂.c0, c₁.c1 + c₂.c1⟩

/-- Homomorphic addition is exact on decrypted phases (`main.tex:762`). -/
theorem ckks_evalAdd_decrypt_eq {qℓ n : ℕ} (s : BFVRing n) (c₁ c₂ : CKKSCiphertext qℓ n) :
    ckksDecrypt s (ckksEvalAdd c₁ c₂) = ckksDecrypt s c₁ + ckksDecrypt s c₂ := by
  simp only [ckksDecrypt, ckksEvalAdd]
  ring

/-- Adding two fresh CKKS encryptions yields a fresh encryption of `m₁ + m₂` (`main.tex:762`). -/
theorem ckks_evalAdd_encrypt_eq {q₀ p ℓ L n : ℕ} (hℓL : ℓ ≤ L)
    (pk : CKKSPublicKey (ckksModulus q₀ p L) n)
    (m₁ m₂ v₁ v₂ e₀₁ e₁₁ e₀₂ e₁₂ : BFVRing n) :
    ckksEvalAdd (ckksEncrypt hℓL pk m₁ v₁ e₀₁ e₁₁) (ckksEncrypt hℓL pk m₂ v₂ e₀₂ e₁₂) =
      ckksEncrypt hℓL pk (m₁ + m₂) (v₁ + v₂) (e₀₁ + e₀₂) (e₁₁ + e₁₂) := by
  ext <;> simp only [ckksEvalAdd, ckksEncrypt, map_add] <;> ring

/-- CKKS evaluation key (`main.tex:767`):
`evk = (-a' · s + e' + P · s² mod (P · q_L), a') ∈ R_{P · q_L}^2`. -/
def ckksEvk (P qL n : ℕ) (s e' : BFVRing n) (a' : BFVRingMod (P * qL) n) :
    CKKSCiphertext (P * qL) n :=
  ⟨-a' * ringModMap (P * qL) n s + ringModMap (P * qL) n e' +
      ((P : ℤ) : BFVRingMod (P * qL) n) * ringModMap (P * qL) n (s ^ 2),
    a'⟩

/-- Evaluating `evk` at `s` recovers `P · s² + e'` in `R_{P · q_L}` (`main.tex:767`). -/
theorem ckks_evk_eval_eq (P qL n : ℕ) (s e' : BFVRing n) (a' : BFVRingMod (P * qL) n) :
    ckksDecrypt s (ckksEvk P qL n s e' a') =
      ((P : ℤ) : BFVRingMod (P * qL) n) * ringModMap (P * qL) n (s ^ 2) +
        ringModMap (P * qL) n e' := by
  simp only [ckksDecrypt, ckksEvk]
  ring

/-- Degree-2 ciphertext product expansion for CKKS (`main.tex:764–765`):
`(b₁ + a₁ s)(b₂ + a₂ s) = d₀ + d₁ s + d₂ s²`. -/
theorem ckks_evalMult_poly_eq {qℓ n : ℕ} (s : BFVRing n) (c₁ c₂ : CKKSCiphertext qℓ n) :
    ckksDecrypt s c₁ * ckksDecrypt s c₂ =
      c₁.c0 * c₂.c0 + (c₁.c1 * c₂.c0 + c₂.c1 * c₁.c0) * ringModMap qℓ n s +
      (c₁.c1 * c₂.c1) * ringModMap qℓ n (s ^ 2) := by
  simp only [ckksDecrypt, map_pow]
  ring

/-- CKKS evaluation-key relinearization pair `(⌈P⁻¹ d₂ evk[0]⌋, ⌈P⁻¹ d₂ evk[1]⌋)` in `BFVRing n`
(`main.tex:771`). -/
def ckksRelinearizeInt {P qL n : ℕ} (hPq : 1 < P * qL) (hn : 0 < n)
    (d₂ : BFVRing n) (evk : CKKSCiphertext (P * qL) n) : BFVRing n × BFVRing n :=
  have : Fact (1 < P * qL) := ⟨hPq⟩
  let r₀ := ringLiftCentered hn evk.c0
  let r₁ := ringLiftCentered hn evk.c1
  (ringRoundDiv hn (P : ℝ) (d₂ * r₀), ringRoundDiv hn (P : ℝ) (d₂ * r₁))

/-- CKKS homomorphic multiplication (`main.tex:764–772`):
`c₃ = (d₀ + ⌈P⁻¹ d₂ evk[0]⌋ mod q_ℓ, d₁ + ⌈P⁻¹ d₂ evk[1]⌋ mod q_ℓ)`. -/
def ckksEvalMult {qℓ P qL n : ℕ} [Fact (1 < qℓ)] (hPq : 1 < P * qL) (hn : 0 < n)
    (evk : CKKSCiphertext (P * qL) n) (c₁ c₂ : CKKSCiphertext qℓ n) : CKKSCiphertext qℓ n :=
  let d₀ := c₁.c0 * c₂.c0
  let d₁ := c₁.c1 * c₂.c0 + c₂.c1 * c₁.c0
  let d₂ := ringLiftCentered hn (c₁.c1 * c₂.c1)
  let (r₀, r₁) := ckksRelinearizeInt hPq hn d₂ evk
  ⟨d₀ + ringModMap qℓ n r₀, d₁ + ringModMap qℓ n r₁⟩

/-- Exact `P`-scaled relinearization error decomposition for CKKS (`main.tex:767–772`):
there exist rounding residuals `ρ₀, ρ₁` with `|coeff ρ_k i| ≤ P / 2` and a wrap polynomial `K`
such that `P · (r₀ + r₁ s) = P · (d₂ s²) + d₂ e' + (P · q_L) K + (ρ₀ + ρ₁ s)` in `BFVRing n`. -/
theorem ckks_evk_relinearize_scaled_error {P qL n : ℕ} (hPq : 1 < P * qL) (hn : 0 < n)
    (hP : 0 < P) (s e' d₂ : BFVRing n) (a' : BFVRingMod (P * qL) n) :
    let evk := ckksEvk P qL n s e' a'
    let (r₀, r₁) := ckksRelinearizeInt hPq hn d₂ evk
    ∃ ρ₀ ρ₁ K : BFVRing n,
      (∀ i : Fin n, |(ringCoeffs (R := ℤ) hn ρ₀ i : ℝ)| ≤ (P : ℝ) / 2) ∧
      (∀ i : Fin n, |(ringCoeffs (R := ℤ) hn ρ₁ i : ℝ)| ≤ (P : ℝ) / 2) ∧
      ((P : ℤ) : BFVRing n) * (r₀ + r₁ * s) =
        ((P : ℤ) : BFVRing n) * (d₂ * s ^ 2) + d₂ * e' +
          (((P * qL : ℕ) : ℤ) : BFVRing n) * K + (ρ₀ + ρ₁ * s) := by
  have : Fact (1 < P * qL) := ⟨hPq⟩
  intro evk
  dsimp only [ckksRelinearizeInt]
  set e₀ := ringLiftCentered hn evk.c0
  set e₁ := ringLiftCentered hn evk.c1
  set r₀ := ringRoundDiv hn (P : ℝ) (d₂ * e₀)
  set r₁ := ringRoundDiv hn (P : ℝ) (d₂ * e₁)
  have hmod : ringModMap (P * qL) n (e₀ + e₁ * s - (((P : ℤ) : BFVRing n) * s ^ 2 + e')) = 0 := by
    rw [map_sub, map_add, map_mul, map_add, map_mul, map_intCast,
      ringModMap_ringLiftCentered, ringModMap_ringLiftCentered]
    have h := ckks_evk_eval_eq P qL n s e' a'
    dsimp only [ckksDecrypt] at h
    rw [show evk.c0 + evk.c1 * ringModMap (P * qL) n s =
      ((P : ℤ) : BFVRingMod (P * qL) n) * ringModMap (P * qL) n (s ^ 2) +
        ringModMap (P * qL) n e' from h, sub_self]
  have hexK0 : ∃ K₀ : BFVRing n,
      e₀ + e₁ * s - (((P : ℤ) : BFVRing n) * s ^ 2 + e') =
        (((P * qL : ℕ) : ℤ) : BFVRing n) * K₀ := by
    have hdiv : ∀ i : Fin n, (((P * qL : ℕ) : ℤ)) ∣
        ringCoeffs (R := ℤ) hn (e₀ + e₁ * s - (((P : ℤ) : BFVRing n) * s ^ 2 + e')) i := by
      intro i
      have h0 := congrArg (fun z ↦ ringCoeffs (R := ZMod (P * qL)) hn z i) hmod
      rw [ringCoeffs_ringModMap, ringCoeffs_zero, Pi.zero_apply] at h0
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ (P * qL)).mp h0
    choose kvec hkvec using hdiv
    refine ⟨ringOfCoeffs (R := ℤ) hn kvec, ?_⟩
    apply ringCoeffs_injective (R := ℤ) hn
    ext i
    rw [ringCoeffs_intCast_mul, ringCoeffs_ringOfCoeffs]
    exact hkvec i
  obtain ⟨K₀, hK₀⟩ := hexK0
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  refine ⟨((P : ℤ) : BFVRing n) * r₀ - d₂ * e₀,
    ((P : ℤ) : BFVRing n) * r₁ - d₂ * e₁, d₂ * K₀, ?_, ?_, ?_⟩
  · intro i
    rw [ringCoeffs_sub, Pi.sub_apply, ringCoeffs_intCast_mul, ringCoeffs_ringRoundDiv]
    simpa [Int.cast_sub, Int.cast_mul] using
      abs_mul_roundInt_div_sub_le hPpos (ringCoeffs (R := ℤ) hn (d₂ * e₀) i)
  · intro i
    rw [ringCoeffs_sub, Pi.sub_apply, ringCoeffs_intCast_mul, ringCoeffs_ringRoundDiv]
    simpa [Int.cast_sub, Int.cast_mul] using
      abs_mul_roundInt_div_sub_le hPpos (ringCoeffs (R := ℤ) hn (d₂ * e₁) i)
  · have he_eq : e₀ + e₁ * s =
        ((P : ℤ) : BFVRing n) * s ^ 2 + e' + (((P * qL : ℕ) : ℤ) : BFVRing n) * K₀ := by
      calc e₀ + e₁ * s
          = (e₀ + e₁ * s - (((P : ℤ) : BFVRing n) * s ^ 2 + e')) +
              (((P : ℤ) : BFVRing n) * s ^ 2 + e') := by ring
        _ = (((P * qL : ℕ) : ℤ) : BFVRing n) * K₀ +
              (((P : ℤ) : BFVRing n) * s ^ 2 + e') := by rw [hK₀]
        _ = ((P : ℤ) : BFVRing n) * s ^ 2 + e' +
              (((P * qL : ℕ) : ℤ) : BFVRing n) * K₀ := by ring
    calc ((P : ℤ) : BFVRing n) * (r₀ + r₁ * s)
        = d₂ * (e₀ + e₁ * s) +
            ((((P : ℤ) : BFVRing n) * r₀ - d₂ * e₀) +
              (((P : ℤ) : BFVRing n) * r₁ - d₂ * e₁) * s) := by ring
      _ = d₂ * (((P : ℤ) : BFVRing n) * s ^ 2 + e' + (((P * qL : ℕ) : ℤ) : BFVRing n) * K₀) +
            ((((P : ℤ) : BFVRing n) * r₀ - d₂ * e₀) +
              (((P : ℤ) : BFVRing n) * r₁ - d₂ * e₁) * s) := by rw [he_eq]
      _ = ((P : ℤ) : BFVRing n) * (d₂ * s ^ 2) + d₂ * e' +
            (((P * qL : ℕ) : ℤ) : BFVRing n) * (d₂ * K₀) +
            ((((P : ℤ) : BFVRing n) * r₀ - d₂ * e₀) +
              (((P : ℤ) : BFVRing n) * r₁ - d₂ * e₁) * s) := by ring

/-- CKKS rescaling from level `ℓ` down to `ℓ' < ℓ` (`main.tex:775`):
`c' = ⌈(q_{ℓ'} / q_ℓ) · c⌋ mod q_{ℓ'}` (where `q_ℓ / q_{ℓ'} = p^(ℓ - ℓ')`). -/
def ckksRescale {q₀ p ℓ ℓ' n : ℕ} (hqℓ : 1 < ckksModulus q₀ p ℓ) (hn : 0 < n)
    (ct : CKKSCiphertext (ckksModulus q₀ p ℓ) n) : CKKSCiphertext (ckksModulus q₀ p ℓ') n :=
  have : Fact (1 < ckksModulus q₀ p ℓ) := ⟨hqℓ⟩
  let scale : ℝ := ((p ^ (ℓ - ℓ') : ℕ) : ℝ)
  ⟨ringModMap (ckksModulus q₀ p ℓ') n (ringRoundDiv hn scale (ringLiftCentered hn ct.c0)),
    ringModMap (ckksModulus q₀ p ℓ') n (ringRoundDiv hn scale (ringLiftCentered hn ct.c1))⟩

/-- Exact rescaling invariant (`main.tex:775`): letting `S = p^(ℓ - ℓ')` (`0 < p`, `ℓ' < ℓ`),
the integer-lifted rescaled pair `(c₀', c₁')` satisfies
`S · (c₀' + c₁' s) = (c₀ + c₁ s) + (ρ₀ + ρ₁ s)` in `BFVRing n`, where both rounding residuals
satisfy `|coeff ρ_k i| ≤ S / 2`. Dividing by `S` therefore reduces both the message scaling factor
and the prior approximation noise by `p^(ℓ - ℓ')`. -/
theorem ckks_rescale_scaled_error {q₀ p ℓ ℓ' n : ℕ} (hqℓ : 1 < ckksModulus q₀ p ℓ)
    (hn : 0 < n) (hp : 0 < p) (s : BFVRing n) (ct : CKKSCiphertext (ckksModulus q₀ p ℓ) n) :
    have : Fact (1 < ckksModulus q₀ p ℓ) := ⟨hqℓ⟩
    let S : ℕ := p ^ (ℓ - ℓ')
    let c₀ := ringLiftCentered hn ct.c0
    let c₁ := ringLiftCentered hn ct.c1
    let c₀' := ringRoundDiv hn (S : ℝ) c₀
    let c₁' := ringRoundDiv hn (S : ℝ) c₁
    ∃ ρ₀ ρ₁ : BFVRing n,
      (∀ i : Fin n, |(ringCoeffs (R := ℤ) hn ρ₀ i : ℝ)| ≤ (S : ℝ) / 2) ∧
      (∀ i : Fin n, |(ringCoeffs (R := ℤ) hn ρ₁ i : ℝ)| ≤ (S : ℝ) / 2) ∧
      ((S : ℤ) : BFVRing n) * (c₀' + c₁' * s) = (c₀ + c₁ * s) + (ρ₀ + ρ₁ * s) := by
  intro _ S c₀ c₁ c₀' c₁'
  have hSpos : (0 : ℝ) < (S : ℝ) := by
    dsimp only [S]
    exact_mod_cast pow_pos hp (ℓ - ℓ')
  refine ⟨((S : ℤ) : BFVRing n) * c₀' - c₀, ((S : ℤ) : BFVRing n) * c₁' - c₁, ?_, ?_, ?_⟩
  · intro i
    rw [ringCoeffs_sub, Pi.sub_apply, ringCoeffs_intCast_mul, ringCoeffs_ringRoundDiv]
    simpa [Int.cast_sub, Int.cast_mul] using
      abs_mul_roundInt_div_sub_le hSpos (ringCoeffs (R := ℤ) hn c₀ i)
  · intro i
    rw [ringCoeffs_sub, Pi.sub_apply, ringCoeffs_intCast_mul, ringCoeffs_ringRoundDiv]
    simpa [Int.cast_sub, Int.cast_mul] using
      abs_mul_roundInt_div_sub_le hSpos (ringCoeffs (R := ℤ) hn c₁ i)
  · ring

/-! ### Non-Vacuity Witness -/

/-- Non-degenerate witness for CKKS (`k = 2, n = 4, Δ = 64, q₀ = 16, p = 4, L = 2, ℓ = 1`):
nontrivial complex message `z = (1 + i, 2 - i)`, Hamming-weight-2 ternary secret key
`s = 1 - x² ∈ HWT(2)`, nontrivial public key and encryption errors, witnessing encoding/decoding
accuracy `‖Decode(Encode(z)) - z‖ ≤ 2 / 64`, exact decryption phase identity, and additive
homomorphism. -/
theorem ckks_nonvacuity_witness :
    let hk : 0 < 2 := by decide
    let hn : 0 < 2 * 2 := by decide
    let z : Fin 2 → ℂ := ![1 + Complex.I, 2 - Complex.I]
    let m : BFVRing (2 * 2) := ckksEncode hk 64 z
    let s : BFVRing (2 * 2) := ringOfCoeffs (R := ℤ) hn ![1, 0, -1, 0]
    let e : BFVRing (2 * 2) := 1
    let a : BFVRingMod (ckksModulus 16 4 2) (2 * 2) := AdjoinRoot.of _ 5 + AdjoinRoot.root _
    let pk := ckksPublicKey (ckksModulus 16 4 2) (2 * 2) s e a
    let ct := ckksEncrypt (q₀ := 16) (p := 4) (ℓ := 1) (L := 2) (by decide) pk m 1 1 0
    s ∈ ckksHWT hn 2 ∧
      (∀ j : Fin 2, ‖ckksDecode hk 64 m j - z j‖ ≤ (2 : ℝ) / 64) ∧
      ckksDecrypt s ct = ringModMap (ckksModulus 16 4 1) (2 * 2) (m + (1 * e + 1 + 0 * s)) ∧
      ckksDecrypt s (ckksEvalAdd ct ct) =
        ringModMap (ckksModulus 16 4 1) (2 * 2)
          ((m + m) + ((1 + 1) * e + (1 + 1) + (0 + 0) * s)) := by
  intro hk hn z m s e a pk ct
  have hs : s ∈ ckksHWT hn 2 := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · dsimp only [s]
      rw [ringCoeffs_ringOfCoeffs]
      fin_cases i <;> simp
    · have hfilt : (Finset.univ.filter fun i : Fin (2 * 2) ↦
          ringCoeffs (R := ℤ) hn s i ≠ 0) = {0, 2} := by
        ext i
        dsimp only [s]
        rw [ringCoeffs_ringOfCoeffs]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        fin_cases i <;> simp
      rw [hfilt]
      decide
  have hdec : ckksDecrypt s ct =
      ringModMap (ckksModulus 16 4 1) (2 * 2) (m + (1 * e + 1 + 0 * s)) :=
    ckks_decrypt_encrypt_eq (q₀ := 16) (p := 4) (ℓ := 1) (L := 2) (by decide) s e a m 1 1 0
  have hadd : ckksDecrypt s (ckksEvalAdd ct ct) =
      ringModMap (ckksModulus 16 4 1) (2 * 2)
        ((m + m) + ((1 + 1) * e + (1 + 1) + (0 + 0) * s)) := by
    rw [ckks_evalAdd_decrypt_eq, hdec, ← map_add]
    congr 1
    ring
  exact ⟨hs, fun j ↦ ckks_decode_encode_error_le hk (by norm_num) z j, hdec, hadd⟩

end CKKSScheme

end Papers.arxiv_2509_13788
