module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Garimella, Austin Ebel, Brandon
   Reagen, "EinHops: Einsum Notation for Expressive Homomorphic Operations on RNS-CKKS Tensors",
   arXiv:2507.07972, https://arxiv.org/abs/2507.07972. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# RNS-CKKS Algebraic Foundations (Section 2.1 of `arXiv:2507.07972`)

This module formalizes the ring-theoretic foundations of the RNS-CKKS homomorphic encryption
scheme presented in Section 2.1 (`main.tex`, lines 212–246):

- The negacyclic polynomial quotient ring `R_Q = (ZMod Q)[X] / (X^N + 1)` (`CkksRing Q N`).
- Ciphertext pairs `ct = (b(X), a(X)) ∈ R_Q × R_Q`, RLWE encryption
  `b(X) = -a(X) * s(X) + m(X) + e(X)`, decryption `m'(X) = b(X) + a(X) * s(X) = m(X) + e(X)`,
  homomorphic addition, plaintext-ciphertext scaling, and degree-2 ciphertext multiplication.
- Canonical slot decoding as a ring homomorphism from `K[X] / (X^N + 1)` to `Fin S → K` via
  evaluation at roots of `X^N + 1`, proving SIMD addition/multiplication preservation and
  surjectivity (interpolating any `N / 2`-slot complex vector at odd `2N`-th roots of unity).
- Residue Number System (RNS) decomposition via the Chinese Remainder Theorem, lifting
  `ZMod Q_L ≃+* ∀ i, ZMod (q i)` to `R_{Q_L} ≃+* ∀ i, R_{q_i}`, together with level-dropping
  modulus projection `R_{Q_{l+1}} →+* R_{Q_l}`.

All theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2507_07972

open Polynomial

/-- The negacyclic ideal `(X^N + 1)` in `R[X]`. -/
@[expose]
public noncomputable def negacyclicIdeal (R : Type*) [CommRing R] (N : ℕ) : Ideal R[X] :=
  Ideal.span {(X : R[X]) ^ N + 1}

/-- The negacyclic polynomial quotient ring `R[X] / (X^N + 1)`. -/
public abbrev NegacyclicRing (R : Type*) [CommRing R] (N : ℕ) : Type _ :=
  R[X] ⧸ negacyclicIdeal R N

/-- The CKKS plaintext/ciphertext polynomial ring `R_Q = (ZMod Q)[X] / (X^N + 1)`
(Section 2.1, `main.tex:216`). -/
public abbrev CkksRing (Q N : ℕ) : Type :=
  NegacyclicRing (ZMod Q) N

/-- A CKKS ciphertext pair `(b(X), a(X))` in `R × R` (Section 2.1, `main.tex:216, 231`). -/
@[ext]
public structure CkksCiphertext (R : Type*) where
  /-- Masked body component `b(X) = -a(X) * s(X) + m(X) + e(X)`. -/
  b : R
  /-- Uniformly sampled mask component `a(X)`. -/
  a : R

/-- Componentwise homomorphic addition of CKKS ciphertexts (`main.tex:240`). -/
public def CkksCiphertext.add {R : Type*} [Add R] (ct₁ ct₂ : CkksCiphertext R) :
    CkksCiphertext R :=
  ⟨ct₁.b + ct₂.b, ct₁.a + ct₂.a⟩

/-- Plaintext-ciphertext multiplication `pt * ct` in `R × R`. -/
public def CkksCiphertext.ptMul {R : Type*} [Mul R] (pt : R) (ct : CkksCiphertext R) :
    CkksCiphertext R :=
  ⟨pt * ct.b, pt * ct.a⟩

/-- A degree-2 ciphertext triple `(c₀, c₁, c₂)` arising from homomorphic ciphertext-ciphertext
multiplication before relinearization (`main.tex:240`). -/
@[ext]
public structure CkksQuadCiphertext (R : Type*) where
  /-- Degree-0 term `b₁ * b₂`. -/
  c₀ : R
  /-- Degree-1 term `b₁ * a₂ + a₁ * b₂`. -/
  c₁ : R
  /-- Degree-2 term `a₁ * a₂`. -/
  c₂ : R

/-- Raw (un-relinearized) homomorphic ciphertext-ciphertext product (`main.tex:240`). -/
public def CkksCiphertext.mulRaw {R : Type*} [CommSemiring R] (ct₁ ct₂ : CkksCiphertext R) :
    CkksQuadCiphertext R :=
  ⟨ct₁.b * ct₂.b, ct₁.b * ct₂.a + ct₁.a * ct₂.b, ct₁.a * ct₂.a⟩

/-- RLWE encryption `ct = (-a * s + m + e, a)` in a commutative ring `R` (`main.tex:231`). -/
public def ckksEncrypt {R : Type*} [CommRing R] (s a m e : R) : CkksCiphertext R :=
  ⟨-a * s + m + e, a⟩

@[simp]
public theorem CkksCiphertext.add_b {R : Type*} [Add R] (ct₁ ct₂ : CkksCiphertext R) :
    (ct₁.add ct₂).b = ct₁.b + ct₂.b := by
  rfl

@[simp]
public theorem CkksCiphertext.add_a {R : Type*} [Add R] (ct₁ ct₂ : CkksCiphertext R) :
    (ct₁.add ct₂).a = ct₁.a + ct₂.a := by
  rfl

@[simp]
public theorem CkksCiphertext.ptMul_b {R : Type*} [Mul R] (pt : R) (ct : CkksCiphertext R) :
    (ct.ptMul pt).b = pt * ct.b := by
  rfl

@[simp]
public theorem CkksCiphertext.ptMul_a {R : Type*} [Mul R] (pt : R) (ct : CkksCiphertext R) :
    (ct.ptMul pt).a = pt * ct.a := by
  rfl

@[simp]
public theorem ckksEncrypt_b {R : Type*} [CommRing R] (s a m e : R) :
    (ckksEncrypt s a m e).b = -a * s + m + e := by
  rfl

@[simp]
public theorem ckksEncrypt_a {R : Type*} [CommRing R] (s a m e : R) :
    (ckksEncrypt s a m e).a = a := by
  rfl

/-- RLWE decryption `m' = b + a * s` (`main.tex:232`). -/
public def ckksDecrypt {R : Type*} [CommRing R] (s : R) (ct : CkksCiphertext R) : R :=
  ct.b + ct.a * s

/-- Decryption of a degree-2 ciphertext `c₀ + c₁ * s + c₂ * s^2`. -/
public def ckksQuadDecrypt {R : Type*} [CommRing R] (s : R) (qct : CkksQuadCiphertext R) : R :=
  qct.c₀ + qct.c₁ * s + qct.c₂ * s ^ 2

/-- Exact RLWE decryption identity (`main.tex:233-237`):
`b + a * s = (-a * s + m + e) + a * s = m + e` in any commutative ring `R`
(in particular `CkksRing Q N`). -/
public theorem ckksDecrypt_encrypt {R : Type*} [CommRing R] (s a m e : R) :
    ckksDecrypt s (ckksEncrypt s a m e) = m + e := by
  dsimp only [ckksDecrypt, ckksEncrypt]
  ring

/-- Homomorphic addition preserves decryption linearly (`main.tex:240`). -/
public theorem ckksDecrypt_add {R : Type*} [CommRing R] (s : R) (ct₁ ct₂ : CkksCiphertext R) :
    ckksDecrypt s (ct₁.add ct₂) = ckksDecrypt s ct₁ + ckksDecrypt s ct₂ := by
  dsimp only [ckksDecrypt, CkksCiphertext.add]
  ring

/-- Decrypting the homomorphic sum of two fresh ciphertexts yields `(m₁ + m₂) + (e₁ + e₂)`
(`main.tex:240`). -/
public theorem ckksDecrypt_add_encrypt {R : Type*} [CommRing R]
    (s a₁ a₂ m₁ m₂ e₁ e₂ : R) :
    ckksDecrypt s ((ckksEncrypt s a₁ m₁ e₁).add (ckksEncrypt s a₂ m₂ e₂)) =
      (m₁ + m₂) + (e₁ + e₂) := by
  rw [ckksDecrypt_add, ckksDecrypt_encrypt, ckksDecrypt_encrypt]
  ring

/-- Plaintext-ciphertext multiplication scales the decrypted plaintext and noise
(`main.tex:240`). -/
public theorem ckksDecrypt_ptMul {R : Type*} [CommRing R] (s pt : R) (ct : CkksCiphertext R) :
    ckksDecrypt s (ct.ptMul pt) = pt * ckksDecrypt s ct := by
  dsimp only [ckksDecrypt, CkksCiphertext.ptMul]
  ring

/-- Homomorphic raw ciphertext multiplication decrypts to the product of decrypted messages
(`main.tex:240`). -/
public theorem ckksQuadDecrypt_mulRaw {R : Type*} [CommRing R]
    (s : R) (ct₁ ct₂ : CkksCiphertext R) :
    ckksQuadDecrypt s (ct₁.mulRaw ct₂) = ckksDecrypt s ct₁ * ckksDecrypt s ct₂ := by
  dsimp only [ckksQuadDecrypt, CkksCiphertext.mulRaw, ckksDecrypt]
  ring

/-- Decrypting the raw product of two fresh ciphertexts yields `(m₁ + e₁) * (m₂ + e₂)`
(`main.tex:240`). -/
public theorem ckksQuadDecrypt_mulRaw_encrypt {R : Type*} [CommRing R]
    (s a₁ a₂ m₁ m₂ e₁ e₂ : R) :
    ckksQuadDecrypt s ((ckksEncrypt s a₁ m₁ e₁).mulRaw (ckksEncrypt s a₂ m₂ e₂)) =
      (m₁ + e₁) * (m₂ + e₂) := by
  rw [ckksQuadDecrypt_mulRaw, ckksDecrypt_encrypt, ckksDecrypt_encrypt]

/-! ### Canonical Slot Encoding and SIMD Homomorphism (`main.tex:227-228, 240`) -/

/-- Canonical slot decoding homomorphism from `K[X] / (X^N + 1)` to `Fin S → K`, evaluating a
plaintext polynomial at `S` roots `ζ j` of `X^N + 1` (`main.tex:227, 240`). -/
public noncomputable def slotDecodeHom {K : Type*} [CommRing K] {N S : ℕ}
    (ζ : Fin S → K) (hζ : ∀ j, ζ j ^ N + 1 = 0) :
    NegacyclicRing K N →+* (Fin S → K) :=
  Ideal.Quotient.lift (negacyclicIdeal K N)
    (RingHom.pi fun j ↦ Polynomial.evalRingHom (ζ j))
    (by
      intro p hp
      rw [negacyclicIdeal, Ideal.mem_span_singleton] at hp
      rcases hp with ⟨q, rfl⟩
      ext j
      change Polynomial.eval (ζ j) ((X ^ N + 1) * q) = 0
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one, hζ j, zero_mul])

/-- Evaluating `slotDecodeHom` on a quotient class `mk p` recovers `fun j ↦ p.eval (ζ j)`. -/
@[simp]
public theorem slotDecodeHom_mk {K : Type*} [CommRing K] {N S : ℕ}
    (ζ : Fin S → K) (hζ : ∀ j, ζ j ^ N + 1 = 0) (p : K[X]) (j : Fin S) :
    slotDecodeHom ζ hζ (Ideal.Quotient.mk (negacyclicIdeal K N) p) j = p.eval (ζ j) := by
  rfl

/-- Polynomial addition in `K[X] / (X^N + 1)` corresponds to element-wise SIMD addition on slots
(`main.tex:227, 240`). -/
public theorem slotDecodeHom_add {K : Type*} [CommRing K] {N S : ℕ}
    (ζ : Fin S → K) (hζ : ∀ j, ζ j ^ N + 1 = 0) (p q : NegacyclicRing K N) (j : Fin S) :
    slotDecodeHom ζ hζ (p + q) j = slotDecodeHom ζ hζ p j + slotDecodeHom ζ hζ q j := by
  simp only [map_add, Pi.add_apply]

/-- Polynomial multiplication in `K[X] / (X^N + 1)` corresponds to element-wise SIMD
multiplication on slots (`main.tex:227, 240`). -/
public theorem slotDecodeHom_mul {K : Type*} [CommRing K] {N S : ℕ}
    (ζ : Fin S → K) (hζ : ∀ j, ζ j ^ N + 1 = 0) (p q : NegacyclicRing K N) (j : Fin S) :
    slotDecodeHom ζ hζ (p * q) j = slotDecodeHom ζ hζ p j * slotDecodeHom ζ hζ q j := by
  simp only [map_mul, Pi.mul_apply]

/-- Over a field `K`, if the `S` evaluation roots `ζ : Fin S → K` of `X^N + 1` are pairwise
distinct, every cleartext vector `v : Fin S → K` is encoded by some polynomial class in
`K[X] / (X^N + 1)` (`main.tex:227`). -/
public theorem slotDecodeHom_surjective {K : Type*} [Field K] {N S : ℕ}
    (ζ : Fin S → K) (hζ : ∀ j, ζ j ^ N + 1 = 0) (hinj : Function.Injective ζ) :
    Function.Surjective (slotDecodeHom ζ hζ) := by
  intro v
  classical
  refine ⟨Ideal.Quotient.mk (negacyclicIdeal K N) (Lagrange.interpolate Finset.univ ζ v), ?_⟩
  ext j
  rw [slotDecodeHom_mk]
  exact Lagrange.eval_interpolate_at_node v (fun _ _ _ _ h ↦ hinj h) (Finset.mem_univ j)

/-- The `S` odd `2N`-th complex roots of unity `ζ_j = exp(π * i * (2j + 1) / N)` used for
CKKS canonical slot encoding (`main.tex:227`). -/
public noncomputable def ckksComplexRoots (N S : ℕ) (j : Fin S) : ℂ :=
  Complex.exp ((Real.pi : ℂ) * Complex.I * (2 * (j.val : ℂ) + 1) / (N : ℂ))

/-- Every `ckksComplexRoots N S j` (for `N ≠ 0`) is a root of `X^N + 1`. -/
public theorem ckksComplexRoots_pow_add_one {N S : ℕ} (hN : N ≠ 0) (j : Fin S) :
    ckksComplexRoots N S j ^ N + 1 = 0 := by
  unfold ckksComplexRoots
  rw [← Complex.exp_nat_mul]
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have harg : (N : ℂ) * ((Real.pi : ℂ) * Complex.I * (2 * (j.val : ℂ) + 1) / (N : ℂ)) =
      (2 * (j.val : ℂ)) * ((Real.pi : ℂ) * Complex.I) + (Real.pi : ℂ) * Complex.I := by
    field_simp [hN']
  rw [harg, Complex.exp_add, Complex.exp_pi_mul_I]
  have h2 : Complex.exp ((2 * (j.val : ℂ)) * ((Real.pi : ℂ) * Complex.I)) = 1 := by
    have hmul : (2 * (j.val : ℂ)) * ((Real.pi : ℂ) * Complex.I) =
        (j.val : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
    rw [hmul, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  rw [h2]
  ring

/-- For `S ≤ N`, the `S` complex roots `ckksComplexRoots N S` (in particular the `N / 2` slots
of CKKS) are pairwise distinct. -/
public theorem ckksComplexRoots_injective {N S : ℕ} (hS : S ≤ N) :
    Function.Injective (ckksComplexRoots N S) := by
  intro j₁ j₂ h
  by_cases hN : N = 0
  · subst hN
    exact Fin.elim0 (Fin.cast (Nat.eq_zero_of_le_zero hS) j₁)
  · unfold ckksComplexRoots at h
    rw [Complex.exp_eq_exp_iff_exists_int] at h
    rcases h with ⟨k, hk⟩
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have him : Real.pi * (2 * (j₁.val : ℝ) + 1) / (N : ℝ) =
        Real.pi * (2 * (j₂.val : ℝ) + 1) / (N : ℝ) + (k : ℝ) * (2 * Real.pi) := by
      have hIm := congr_arg Complex.im hk
      have hleft : Complex.im ((Real.pi : ℂ) * Complex.I * (2 * (j₁.val : ℂ) + 1) / (N : ℂ)) =
          Real.pi * (2 * (j₁.val : ℝ) + 1) / (N : ℝ) := by
        have h1 : (Real.pi : ℂ) * Complex.I * (2 * (j₁.val : ℂ) + 1) / (N : ℂ) =
            ((Real.pi * (2 * (j₁.val : ℝ) + 1) / (N : ℝ) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [h1, Complex.mul_I_im, Complex.ofReal_re]
      have hright : Complex.im ((Real.pi : ℂ) * Complex.I * (2 * (j₂.val : ℂ) + 1) / (N : ℂ) +
            (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) =
          Real.pi * (2 * (j₂.val : ℝ) + 1) / (N : ℝ) + (k : ℝ) * (2 * Real.pi) := by
        have h2 : (Real.pi : ℂ) * Complex.I * (2 * (j₂.val : ℂ) + 1) / (N : ℂ) =
            ((Real.pi * (2 * (j₂.val : ℝ) + 1) / (N : ℝ) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        have h3 : (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
            (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [Complex.add_im, h2, h3, Complex.mul_I_im, Complex.mul_I_im,
          Complex.ofReal_re, Complex.ofReal_re]
      linarith
    have hdiff : ((j₁.val : ℝ) - (j₂.val : ℝ)) = (k : ℝ) * (N : ℝ) := by
      have hmul := congr_arg (· * (N : ℝ)) him
      field_simp [ne_of_gt hNpos, hpi] at hmul
      linarith
    have hj₁ : (j₁.val : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (lt_of_lt_of_le j₁.isLt hS)
    have hj₂ : (j₂.val : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (lt_of_lt_of_le j₂.isLt hS)
    have hk0 : k = 0 := by
      by_contra hkne
      rcases lt_or_gt_of_ne hkne with hlt | hgt
      · have hle : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        nlinarith [Nat.cast_nonneg (α := ℝ) j₁.val]
      · have hge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
        nlinarith [Nat.cast_nonneg (α := ℝ) j₂.val]
    subst hk0
    have hval : (j₁.val : ℝ) = (j₂.val : ℝ) := by
      simp only [Int.cast_zero, zero_mul] at hdiff
      linarith
    exact Fin.ext (Nat.cast_injective hval)

/-- Any `N / 2`-slot complex cleartext vector can be interpolated into `ℂ[X] / (X^N + 1)` so that
canonical slot decoding turns polynomial addition and multiplication into exact SIMD slot
operations (`main.tex:227`). -/
public theorem ckksComplexDecode_surjective {N : ℕ} (hN : N ≠ 0) :
    Function.Surjective
      (slotDecodeHom (ckksComplexRoots N (N / 2)) (ckksComplexRoots_pow_add_one hN)) :=
  slotDecodeHom_surjective (ckksComplexRoots N (N / 2)) (ckksComplexRoots_pow_add_one hN)
    (ckksComplexRoots_injective (Nat.div_le_self N 2))

/-! ### Residual Number System (RNS) CRT Decomposition & Level Dropping (`main.tex:242-245`) -/

private theorem zmod_ringHom_eq {n : ℕ} {R : Type*} [Ring R] (f g : ZMod n →+* R) : f = g := by
  ext x
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
  rw [map_intCast, map_intCast]

/-- Ring equivalence between `ZMod (∏ i : Fin n, q i)` and `∀ i : Fin n, ZMod (q i)` for pairwise
coprime RNS moduli `q : Fin n → ℕ` (`main.tex:242`). -/
public noncomputable def rnsZModEquiv :
    ∀ {n : ℕ} (q : Fin n → ℕ), Pairwise (fun i j ↦ Nat.Coprime (q i) (q j)) →
      ZMod (∏ i : Fin n, q i) ≃+* ((i : Fin n) → ZMod (q i))
  | 0, q, _ =>
      { toFun := fun _ i ↦ Fin.elim0 i
        invFun := fun _ ↦ 0
        left_inv := fun x ↦ by
          have h1 : (∏ i : Fin 0, q i) = 1 := Finset.prod_empty
          have hsub : Subsingleton (ZMod (∏ i : Fin 0, q i)) := h1 ▸ inferInstance
          exact @Subsingleton.elim _ hsub _ _
        right_inv := fun f ↦ by ext i; exact Fin.elim0 i
        map_mul' := fun _ _ ↦ by ext i; exact Fin.elim0 i
        map_add' := fun _ _ ↦ by ext i; exact Fin.elim0 i }
  | n + 1, q, hcop =>
      let hcop_head : Nat.Coprime (q 0) (∏ i : Fin n, q i.succ) :=
        Nat.Coprime.prod_right fun i _ ↦ hcop (Fin.succ_ne_zero i).symm
      let hcop_tail : Pairwise (fun i j : Fin n ↦ Nat.Coprime (q i.succ) (q j.succ)) :=
        fun _ _ hij ↦ hcop (Fin.succ_injective _ |>.ne hij)
      let eProd : ZMod (∏ i : Fin (n + 1), q i) ≃+*
          ZMod (q 0) × ZMod (∏ i : Fin n, q i.succ) :=
        (ZMod.ringEquivCongr (Fin.prod_univ_succ q)).trans (ZMod.chineseRemainder hcop_head)
      let eTail : ZMod (∏ i : Fin n, q i.succ) ≃+* ((i : Fin n) → ZMod (q i.succ)) :=
        rnsZModEquiv (fun i ↦ q i.succ) hcop_tail
      let ePi : ZMod (q 0) × ((i : Fin n) → ZMod (q i.succ)) ≃+*
          ((i : Fin (n + 1)) → ZMod (q i)) :=
        { toFun := fun p i ↦ Fin.cases p.1 p.2 i
          invFun := fun f ↦ (f 0, fun i ↦ f i.succ)
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun f ↦ by
            ext i
            exact Fin.cases rfl (fun _ ↦ rfl) i
          map_mul' := fun _ _ ↦ by
            ext i
            exact Fin.cases rfl (fun _ ↦ rfl) i
          map_add' := fun _ _ ↦ by
            ext i
            exact Fin.cases rfl (fun _ ↦ rfl) i }
      (eProd.trans (RingEquiv.prodCongr (RingEquiv.refl _) eTail)).trans ePi

/-- Every coordinate `i` of `rnsZModEquiv` is the canonical residue reduction
`ZMod.castHom (dvd_prod) (ZMod (q i))`. -/
public theorem rnsZModEquiv_apply :
    ∀ {n : ℕ} (q : Fin n → ℕ) (hcop : Pairwise (fun i j ↦ Nat.Coprime (q i) (q j)))
      (z : ZMod (∏ i : Fin n, q i)) (i : Fin n),
      rnsZModEquiv q hcop z i =
        ZMod.castHom (Finset.dvd_prod_of_mem q (Finset.mem_univ i)) (ZMod (q i)) z
  | 0, _, _, _, i => Fin.elim0 i
  | n + 1, q, hcop, z, i => by
      have hcop_head : Nat.Coprime (q 0) (∏ k : Fin n, q k.succ) :=
        Nat.Coprime.prod_right fun k _ ↦ hcop (Fin.succ_ne_zero k).symm
      have hcop_tail : Pairwise (fun a b : Fin n ↦ Nat.Coprime (q a.succ) (q b.succ)) :=
        fun _ _ hab ↦ hcop (Fin.succ_injective _ |>.ne hab)
      refine Fin.cases ?_ ?_ i
      · change (ZMod.chineseRemainder hcop_head
            (ZMod.ringEquivCongr (Fin.prod_univ_succ q) z)).1 = _
        have hcomp : ((RingHom.fst (ZMod (q 0)) (ZMod (∏ j : Fin n, q j.succ))).comp
            (ZMod.chineseRemainder hcop_head).toRingHom).comp
            (ZMod.ringEquivCongr (Fin.prod_univ_succ q)).toRingHom =
            ZMod.castHom (Finset.dvd_prod_of_mem q (Finset.mem_univ 0)) (ZMod (q 0)) :=
          zmod_ringHom_eq _ _
        exact congr_fun (congr_arg DFunLike.coe hcomp) z
      · intro j
        change rnsZModEquiv (fun k : Fin n ↦ q k.succ) hcop_tail
            (ZMod.chineseRemainder hcop_head
              (ZMod.ringEquivCongr (Fin.prod_univ_succ q) z)).2 j = _
        rw [rnsZModEquiv_apply]
        have hcomp : ((ZMod.castHom (Finset.dvd_prod_of_mem (fun k : Fin n ↦ q k.succ)
            (Finset.mem_univ j)) (ZMod (q j.succ))).comp
            ((RingHom.snd (ZMod (q 0)) (ZMod (∏ k : Fin n, q k.succ))).comp
              (ZMod.chineseRemainder hcop_head).toRingHom)).comp
            (ZMod.ringEquivCongr (Fin.prod_univ_succ q)).toRingHom =
            ZMod.castHom (Finset.dvd_prod_of_mem q (Finset.mem_univ j.succ)) (ZMod (q j.succ)) :=
          zmod_ringHom_eq _ _
        exact congr_fun (congr_arg DFunLike.coe hcomp) z

private noncomputable def polyRingEquivPi {A : Type*} [CommRing A] {ι : Type*} [Fintype ι]
    {B : ι → Type*} [∀ i, CommRing (B i)] (e : A ≃+* ((i : ι) → B i)) :
    A[X] ≃+* ((i : ι) → (B i)[X]) := by
  classical
  let toFun : A[X] →+* ((i : ι) → (B i)[X]) :=
    RingHom.pi fun i ↦ Polynomial.mapRingHom ((Pi.evalRingHom B i).comp e.toRingHom)
  let invFun : ((i : ι) → (B i)[X]) → A[X] := fun p ↦
    let D := Finset.univ.sup (fun i ↦ (p i).natDegree) + 1
    ∑ k ∈ Finset.range D, Polynomial.monomial k (e.symm fun i ↦ (p i).coeff k)
  refine RingEquiv.ofBijective toFun ⟨?_, ?_⟩
  · intro p₁ p₂ h
    ext k
    apply e.injective
    ext i
    have hi := congr_arg (fun f ↦ (f i).coeff k) h
    have hcoeff : ∀ p : A[X], (toFun p i).coeff k = e (p.coeff k) i := fun p ↦ by
      change (p.map ((Pi.evalRingHom B i).comp e.toRingHom)).coeff k = _
      rw [Polynomial.coeff_map]
      rfl
    rw [hcoeff, hcoeff] at hi
    exact hi
  · intro p
    refine ⟨invFun p, ?_⟩
    ext i k
    have hcoeff : ∀ q : A[X], (toFun q i).coeff k = e (q.coeff k) i := fun q ↦ by
      change (q.map ((Pi.evalRingHom B i).comp e.toRingHom)).coeff k = _
      rw [Polynomial.coeff_map]
      rfl
    rw [hcoeff]
    have hsum : (invFun p).coeff k =
        ∑ j ∈ Finset.range (Finset.univ.sup (fun t ↦ (p t).natDegree) + 1),
          if j = k then e.symm (fun t ↦ (p t).coeff j) else 0 := by
      dsimp only [invFun]
      rw [← Polynomial.lcoeff_apply, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
      exact Finsupp.single_apply
    rw [hsum]
    by_cases hk : k < Finset.univ.sup (fun t ↦ (p t).natDegree) + 1
    · rw [Finset.sum_eq_single k]
      · simp only [↓reduceIte, RingEquiv.apply_symm_apply]
      · intro j _ hjk
        rw [ite_eq_right_iff]
        intro heq
        exact absurd heq hjk
      · intro hkn
        exact absurd (Finset.mem_range.mpr hk) hkn
    · rw [Finset.sum_eq_zero]
      · rw [map_zero, Pi.zero_apply, Polynomial.coeff_eq_zero_of_natDegree_lt]
        have hle : (p i).natDegree ≤ Finset.univ.sup (fun t ↦ (p t).natDegree) :=
          Finset.le_sup (f := fun t ↦ (p t).natDegree) (Finset.mem_univ i)
        have hkge : Finset.univ.sup (fun t ↦ (p t).natDegree) + 1 ≤ k := not_lt.mp hk
        exact lt_of_le_of_lt hle (Nat.lt_of_succ_le hkge)
      · intro j hj
        have hlt : j < k := lt_of_lt_of_le (Finset.mem_range.mp hj) (not_lt.mp hk)
        rw [ite_eq_right_iff]
        intro heq
        exact absurd heq (ne_of_lt hlt)

private theorem polyRingEquivPi_apply {A : Type*} [CommRing A] {ι : Type*} [Fintype ι]
    {B : ι → Type*} [∀ i, CommRing (B i)] (e : A ≃+* ((i : ι) → B i)) (p : A[X]) (i : ι) :
    polyRingEquivPi e p i = p.map ((Pi.evalRingHom B i).comp e.toRingHom) :=
  rfl

/-- Lifting any finite product ring isomorphism `A ≃+* ∀ i, B i` to the negacyclic polynomial
quotient rings `A[X] / (X^N + 1) ≃+* ∀ i, (B i)[X] / (X^N + 1)`. -/
public noncomputable def negacyclicRingEquivPi {A : Type*} [CommRing A] {ι : Type*} [Fintype ι]
    {B : ι → Type*} [∀ i, CommRing (B i)] (e : A ≃+* ((i : ι) → B i)) (N : ℕ) :
    NegacyclicRing A N ≃+* ((i : ι) → NegacyclicRing (B i) N) := by
  let ψ := polyRingEquivPi e
  have hψ_mod : ψ ((X : A[X]) ^ N + 1) = fun i ↦ (X : (B i)[X]) ^ N + 1 := by
    ext i
    simp only [ψ, polyRingEquivPi_apply, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_one]
  let fwd : NegacyclicRing A N →+* ((i : ι) → NegacyclicRing (B i) N) :=
    Ideal.Quotient.lift (negacyclicIdeal A N)
      ((RingHom.pi fun i ↦ (Ideal.Quotient.mk (negacyclicIdeal (B i) N)).comp
        (Pi.evalRingHom (fun j ↦ (B j)[X]) i)).comp ψ.toRingHom)
      (by
        intro p hp
        rw [negacyclicIdeal, Ideal.mem_span_singleton] at hp
        rcases hp with ⟨q, rfl⟩
        ext i
        change Ideal.Quotient.mk (negacyclicIdeal (B i) N) (ψ (((X : A[X]) ^ N + 1) * q) i) = 0
        rw [map_mul, Pi.mul_apply, hψ_mod, map_mul]
        have hmem : (X : (B i)[X]) ^ N + 1 ∈ negacyclicIdeal (B i) N :=
          Ideal.subset_span (Set.mem_singleton _)
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, zero_mul])
  refine RingEquiv.ofBijective fwd ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.eq_zero_iff_mem, negacyclicIdeal, Ideal.mem_span_singleton]
    have hmem : ∀ i, ψ p i ∈ negacyclicIdeal (B i) N := fun i ↦ by
      have hi := congr_fun hx i
      exact Ideal.Quotient.eq_zero_iff_mem.mp hi
    choose q hq using fun i ↦ Ideal.mem_span_singleton.mp (hmem i)
    refine ⟨ψ.symm q, ψ.injective ?_⟩
    rw [map_mul, hψ_mod, RingEquiv.apply_symm_apply]
    funext i
    exact hq i
  · intro y
    choose p hp using fun i ↦ Ideal.Quotient.mk_surjective (y i)
    refine ⟨Ideal.Quotient.mk (negacyclicIdeal A N) (ψ.symm p), ?_⟩
    ext i
    change Ideal.Quotient.mk (negacyclicIdeal (B i) N) (ψ (ψ.symm p) i) = y i
    rw [RingEquiv.apply_symm_apply, hp i]

/-- RNS polynomial ring isomorphism (`main.tex:242`): for pairwise coprime moduli
`q₀, …, q_L` with `Q_L = ∏ i, q_i`, the CKKS polynomial ring `R_{Q_L} = Z_{Q_L}[X] / (X^N + 1)`
is ring-isomorphic to the product of limb rings `∏ i, R_{q_i}`, so all polynomial additions and
multiplications execute independently in parallel per RNS limb. -/
public noncomputable def rnsPolyRingEquiv {L N : ℕ} (q : Fin (L + 1) → ℕ)
    (hcop : Pairwise (fun i j ↦ Nat.Coprime (q i) (q j))) :
    CkksRing (∏ i : Fin (L + 1), q i) N ≃+* ((i : Fin (L + 1)) → CkksRing (q i) N) :=
  negacyclicRingEquivPi (rnsZModEquiv q hcop) N

/-- Evaluating limb `i` of `rnsPolyRingEquiv` on a polynomial class `mk p` reduces the
coefficients of `p` modulo `q i`. -/
public theorem rnsPolyRingEquiv_mk {L N : ℕ} (q : Fin (L + 1) → ℕ)
    (hcop : Pairwise (fun i j ↦ Nat.Coprime (q i) (q j)))
    (p : (ZMod (∏ i : Fin (L + 1), q i))[X]) (i : Fin (L + 1)) :
    rnsPolyRingEquiv q hcop (Ideal.Quotient.mk (negacyclicIdeal _ N) p) i =
      Ideal.Quotient.mk (negacyclicIdeal (ZMod (q i)) N)
        (p.map (ZMod.castHom (Finset.dvd_prod_of_mem q (Finset.mem_univ i)) (ZMod (q i)))) := by
  change Ideal.Quotient.mk _ (p.map ((Pi.evalRingHom _ i).comp (rnsZModEquiv q hcop).toRingHom)) = _
  congr 2
  ext z
  exact rnsZModEquiv_apply q hcop z i

/-- Level-dropping RNS modulus reduction `R_{Q_{l+1}} →+* R_{Q_l}` dropping the top modulus
`q_{l+1}` (`main.tex:245`). -/
public noncomputable def rnsDropLevel {l N : ℕ} (q : Fin (l + 2) → ℕ) :
    CkksRing (∏ i : Fin (l + 2), q i) N →+*
      CkksRing (∏ i : Fin (l + 1), q i.castSucc) N :=
  have hdvd : (∏ i : Fin (l + 1), q i.castSucc) ∣ (∏ i : Fin (l + 2), q i) := by
    rw [Fin.prod_univ_castSucc q]
    exact dvd_mul_right _ _
  Ideal.Quotient.lift (negacyclicIdeal _ N)
    ((Ideal.Quotient.mk (negacyclicIdeal _ N)).comp
      (Polynomial.mapRingHom (ZMod.castHom hdvd _)))
    (by
      intro p hp
      rw [negacyclicIdeal, Ideal.mem_span_singleton] at hp
      rcases hp with ⟨r, rfl⟩
      simp only [RingHom.coe_comp, Function.comp_apply, Polynomial.coe_mapRingHom,
        Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_one, map_mul]
      have hmem : (X : (ZMod (∏ i : Fin (l + 1), q i.castSucc))[X]) ^ N + 1 ∈
          negacyclicIdeal _ N :=
        Ideal.subset_span (Set.mem_singleton _)
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, zero_mul])

/-- Dropping the top RNS prime `q_{l+1}` corresponds in the RNS limb representation to forgetting
the last limb while keeping limbs `0, …, l` intact (`main.tex:245`). -/
public theorem rnsDropLevel_commutes_rnsPolyRingEquiv {l N : ℕ} (q : Fin (l + 2) → ℕ)
    (hcop : Pairwise (fun i j ↦ Nat.Coprime (q i) (q j)))
    (x : CkksRing (∏ i : Fin (l + 2), q i) N) (i : Fin (l + 1)) :
    rnsPolyRingEquiv (fun j : Fin (l + 1) ↦ q j.castSucc)
        (fun _ _ hab ↦ hcop (Fin.castSucc_injective _ |>.ne hab)) (rnsDropLevel q x) i =
      rnsPolyRingEquiv q hcop x i.castSucc := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hdvd : (∏ j : Fin (l + 1), q j.castSucc) ∣ (∏ j : Fin (l + 2), q j) := by
    rw [Fin.prod_univ_castSucc q]
    exact dvd_mul_right _ _
  have hL := rnsPolyRingEquiv_mk (N := N) (fun j : Fin (l + 1) ↦ q j.castSucc)
    (fun _ _ hab ↦ hcop (Fin.castSucc_injective _ |>.ne hab))
    (p.map (ZMod.castHom hdvd (ZMod (∏ j : Fin (l + 1), q j.castSucc)))) i
  have hR := rnsPolyRingEquiv_mk (N := N) q hcop p i.castSucc
  change rnsPolyRingEquiv (fun j : Fin (l + 1) ↦ q j.castSucc)
      (fun a b hab ↦ hcop (Fin.castSucc_injective _ |>.ne hab))
      (Ideal.Quotient.mk (negacyclicIdeal _ N)
        (p.map (ZMod.castHom hdvd (ZMod (∏ j : Fin (l + 1), q j.castSucc))))) i = _
  rw [hL, hR, Polynomial.map_map]
  congr 2
  exact zmod_ringHom_eq _ _

/-- Non-vacuity witness for RNS-CKKS: three pairwise coprime moduli `(3, 5, 7)` (so `Q = 105`),
ring degree `N = 4`, RNS ring isomorphism onto the 3 limbs, RLWE encryption/decryption identity,
and complex slot encoding surjectivity on `N / 2 = 2` slots. -/
public theorem rns_ckks_nonvacuity :
    ∃ (q : Fin 3 → ℕ) (hcop : Pairwise (fun i j ↦ Nat.Coprime (q i) (q j))),
      (∏ i : Fin 3, q i) = 105 ∧
      Function.Bijective (rnsPolyRingEquiv (N := 4) q hcop) ∧
      (∀ s a m e : CkksRing (∏ i : Fin 3, q i) 4,
        ckksDecrypt s (ckksEncrypt s a m e) = m + e) ∧
      Function.Surjective
        (slotDecodeHom (ckksComplexRoots 4 2) (ckksComplexRoots_pow_add_one (by decide))) := by
  have hcop : Pairwise (fun i j : Fin 3 ↦ Nat.Coprime ((![3, 5, 7] : Fin 3 → ℕ) i)
      ((![3, 5, 7] : Fin 3 → ℕ) j)) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  exact ⟨![3, 5, 7], hcop, by decide, (rnsPolyRingEquiv (N := 4) ![3, 5, 7] hcop).bijective,
    fun s a m e ↦ ckksDecrypt_encrypt s a m e,
    ckksComplexDecode_surjective (N := 4) (by decide)⟩

end Papers.arxiv_2507_07972
