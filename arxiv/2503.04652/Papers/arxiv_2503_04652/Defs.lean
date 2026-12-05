module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William J Buchanan, Hisham Ali, "Evaluation
   of Privacy-aware Support Vector Machine (SVM) Learning using Homomorphic Encryption",
   arXiv:2503.04652, https://arxiv.org/abs/2503.04652. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Algebra.Negacyclic
public import Mathlib.Algebra.Order.Round
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.ValMinAbs

import CslibFrontier.Crypto.Computational.SIS.Polynomial
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Privacy-Aware SVM Learning under Homomorphic Encryption

Core algebraic, cryptographic, and machine-learning definitions formalizing the mathematical
constructions of William J. Buchanan and Hisham Ali, *Evaluation of Privacy-aware Support Vector
Machine (SVM) Learning using Homomorphic Encryption* (`arXiv:2503.04652`):

- Negacyclic cyclotomic rings `Cslib.Negacyclic R n` (`R[X] / (X^n + 1)`), binary and ternary
  plaintext encodings (§2.6 Eqs. 1–2, §2.7.1 Eq. 11), primitive `2n`-th roots of unity, the
  canonical embedding ring homomorphism `canonicalEmbed`, and odd-index Galois slot automorphisms
  `galoisMap`.
- Symmetric BFV/BGV encryption, intended decryption, literal Eq. 5 parenthesization, homomorphic
  addition, and degree-2 tensor multiplication (§2.6 Eqs. 3–10).
- Concrete RLWE-based CKKS approximate encryption, decryption, addition, plaintext multiplication,
  rescaling, key-switching relinearization, and iterative exponentiation (§2.7, §3.4.1, §5.2).
- Linear, polynomial, and dual-kernel SVM decision functions, sign classification, Algorithm 1
  (`alg:homomorphic_svm`, §5.2), and §2.8 / §3.2–3.3 primitives (sigmoid via `Real.sigmoid`,
  matrix product formulas, and Pearson chi-square GWAS statistic).
-/

public section

namespace Papers.arxiv_2503_04652

/-! ### Negacyclic Ring Homomorphisms, Norms, and Canonical Embedding -/

/-- Coefficientwise ring homomorphism `Cslib.Negacyclic R n →+* Cslib.Negacyclic S n` induced by a
ring homomorphism `f : R →+* S`. -/
def negacyclicMap {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    Cslib.Negacyclic R n →+* Cslib.Negacyclic S n where
  toFun a := Cslib.Negacyclic.ofCoeffs (f ∘ a.coeffs)
  map_one' := by
    apply Cslib.Negacyclic.ext
    funext i
    simp only [Function.comp_apply, Cslib.Negacyclic.coeffs_one]
    split_ifs <;> simp
  map_mul' a b := by
    apply Cslib.Negacyclic.ext
    simp only [Cslib.Negacyclic.coeffs_mul]
    exact Cslib.map_negacyclicMul f a.coeffs b.coeffs
  map_zero' := by
    apply Cslib.Negacyclic.ext
    funext i
    simp
  map_add' a b := by
    apply Cslib.Negacyclic.ext
    funext i
    simp

@[simp]
theorem coeffs_negacyclicMap {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (a : Cslib.Negacyclic R n) (i : Fin n) :
    (negacyclicMap f a).coeffs i = f (a.coeffs i) := by
  rfl

/-- Encode an `n`-bit binary vector `a_0, ..., a_{n-1}` into the negacyclic integer polynomial
`∑ i, a_i X^i` (§2.6 Eqs. 1–2, `main.tex:159-167`). -/
def binaryPoly {n : ℕ} (bits : Fin n → Fin 2) : Cslib.Negacyclic ℤ n :=
  Cslib.Negacyclic.ofCoeffs fun i ↦ ((bits i : ℕ) : ℤ)

@[simp]
theorem coeffs_binaryPoly {n : ℕ} (bits : Fin n → Fin 2) (i : Fin n) :
    (binaryPoly bits).coeffs i = ((bits i : ℕ) : ℤ) := by
  rfl

/-- Predicate that an integer negacyclic polynomial has binary coefficients in `{0, 1}` (§2.6). -/
def IsBinaryPoly {n : ℕ} (a : Cslib.Negacyclic ℤ n) : Prop :=
  ∀ i : Fin n, a.coeffs i = 0 ∨ a.coeffs i = 1

/-- Characterization of `IsBinaryPoly` by coefficient membership in `{0, 1}`. -/
theorem isBinaryPoly_iff {n : ℕ} (a : Cslib.Negacyclic ℤ n) :
    IsBinaryPoly a ↔ ∀ i : Fin n, a.coeffs i = 0 ∨ a.coeffs i = 1 := by
  rfl

/-- Predicate that an integer negacyclic polynomial has ternary coefficients in `{-1, 0, 1}`
(§2.6, `main.tex:169`). -/
def IsTernaryPoly {n : ℕ} (a : Cslib.Negacyclic ℤ n) : Prop :=
  ∀ i : Fin n, a.coeffs i = -1 ∨ a.coeffs i = 0 ∨ a.coeffs i = 1

/-- Characterization of `IsTernaryPoly` by coefficient membership in `{-1, 0, 1}`. -/
theorem isTernaryPoly_iff {n : ℕ} (a : Cslib.Negacyclic ℤ n) :
    IsTernaryPoly a ↔ ∀ i : Fin n, a.coeffs i = -1 ∨ a.coeffs i = 0 ∨ a.coeffs i = 1 := by
  rfl

/-- The `ℓ¹` coefficient norm `∑ i, |a_i|` of an integer polynomial in `ℤ[X] / (X^n + 1)`. -/
def negacyclicL1Norm {n : ℕ} (a : Cslib.Negacyclic ℤ n) : ℝ :=
  ∑ i : Fin n, |(a.coeffs i : ℝ)|

theorem negacyclicL1Norm_eq_sum {n : ℕ} (a : Cslib.Negacyclic ℤ n) :
    negacyclicL1Norm a = ∑ i : Fin n, |(a.coeffs i : ℝ)| := by
  rfl

/-- The `ℓ¹` coefficient norm is always nonnegative. -/
theorem negacyclicL1Norm_nonneg {n : ℕ} (a : Cslib.Negacyclic ℤ n) :
    0 ≤ negacyclicL1Norm a := by
  rw [negacyclicL1Norm_eq_sum]
  exact Finset.sum_nonneg fun i _ ↦ abs_nonneg _

@[simp]
theorem negacyclicL1Norm_zero {n : ℕ} : negacyclicL1Norm (0 : Cslib.Negacyclic ℤ n) = 0 := by
  rw [negacyclicL1Norm_eq_sum]
  simp

/-- Uniform coefficient bound `|a_i| ≤ B` implies `negacyclicL1Norm a ≤ n * B`. -/
theorem negacyclicL1Norm_le_of_coeff_le {n : ℕ} {a : Cslib.Negacyclic ℤ n} {B : ℝ}
    (hB : ∀ i : Fin n, |(a.coeffs i : ℝ)| ≤ B) :
    negacyclicL1Norm a ≤ (n : ℝ) * B := by
  rw [negacyclicL1Norm_eq_sum]
  calc ∑ i : Fin n, |(a.coeffs i : ℝ)|
      ≤ ∑ _i : Fin n, B := Finset.sum_le_sum fun i _ ↦ hB i
    _ = (n : ℝ) * B := by simp

/-- Coefficientwise nearest-integer division `round (a_i / Δ)` in `ℤ[X] / (X^n + 1)`. -/
noncomputable def roundDivNegacyclic {n : ℕ} (a : Cslib.Negacyclic ℤ n) (Δ : ℝ) :
    Cslib.Negacyclic ℤ n :=
  Cslib.Negacyclic.ofCoeffs fun i ↦ round ((a.coeffs i : ℝ) / Δ)

@[simp]
theorem coeffs_roundDivNegacyclic {n : ℕ} (a : Cslib.Negacyclic ℤ n) (Δ : ℝ) (i : Fin n) :
    (roundDivNegacyclic a Δ).coeffs i = round ((a.coeffs i : ℝ) / Δ) := by
  rfl

/-- Primitive `2n`-th root of unity `ζ_j = exp(i π (2j + 1) / n)` satisfying `ζ_j^n = -1`, used
as the `j`-th evaluation slot of the CKKS canonical embedding. -/
noncomputable def canonicalRoot (n : ℕ) (j : Fin n) : ℂ :=
  Complex.exp (Complex.I * Real.pi * (2 * (j : ℕ) + 1) / n)

theorem canonicalRoot_eq_exp (n : ℕ) (j : Fin n) :
    canonicalRoot n j = Complex.exp (Complex.I * Real.pi * (2 * (j : ℕ) + 1) / n) := by
  rfl

/-- Every canonical root `ζ_j` satisfies `ζ_j^n = -1` for `n ≠ 0`. -/
theorem canonicalRoot_pow_eq_neg_one {n : ℕ} (hn : n ≠ 0) (j : Fin n) :
    canonicalRoot n j ^ n = -1 := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [canonicalRoot, ← Complex.exp_nat_mul]
  have harg : (n : ℂ) * (Complex.I * Real.pi * (2 * (j : ℕ) + 1) / n) =
      ((j : ℕ) : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I := by
    field_simp [hnC]
  rw [harg, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, one_mul,
    Complex.exp_pi_mul_I]

/-- Every canonical root `ζ_j` lies on the unit circle (`‖ζ_j‖ = 1`). -/
theorem norm_canonicalRoot (n : ℕ) (j : Fin n) : ‖canonicalRoot n j‖ = 1 := by
  rw [canonicalRoot]
  have harg : Complex.I * Real.pi * (2 * (j : ℕ) + 1) / n =
      ((Real.pi * (2 * (j : ℕ) + 1) / n : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg]
  exact Complex.norm_exp_ofReal_mul_I _

private theorem aeval_canonicalRoot_eq_zero {n : ℕ} (hn : n ≠ 0) (j : Fin n) :
    Polynomial.eval₂ (RingHom.id ℂ) (canonicalRoot n j) ((Polynomial.X : Polynomial ℂ) ^ n + 1) =
      0 := by
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_one,
    canonicalRoot_pow_eq_neg_one hn j, neg_add_cancel]

/-- The `j`-th slot evaluation `ℂ[X] / (X^n + 1) →+* ℂ` at the primitive `2n`-th root `ζ_j`. -/
noncomputable def canonicalEmbedEval {n : ℕ} (hn : n ≠ 0) (j : Fin n) :
    Cslib.Negacyclic ℂ n →+* ℂ :=
  (AdjoinRoot.lift (RingHom.id ℂ) (canonicalRoot n j)
    (aeval_canonicalRoot_eq_zero hn j)).comp
    (Cslib.Crypto.negacyclicEquiv hn).toRingHom

/-- Explicit evaluation formula for `canonicalEmbedEval` on coefficient vectors. -/
theorem canonicalEmbedEval_apply {n : ℕ} (hn : n ≠ 0) (j : Fin n) (a : Cslib.Negacyclic ℂ n) :
    canonicalEmbedEval hn j a = ∑ i : Fin n, a.coeffs i * canonicalRoot n j ^ (i : ℕ) := by
  rw [canonicalEmbedEval, RingHom.comp_apply]
  change AdjoinRoot.lift (RingHom.id ℂ) (canonicalRoot n j) (aeval_canonicalRoot_eq_zero hn j)
    (Cslib.Crypto.negacyclicEquiv hn a) = _
  rw [Cslib.Crypto.negacyclicEquiv_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, map_pow, AdjoinRoot.lift_root]
  change AdjoinRoot.lift (RingHom.id ℂ) (canonicalRoot n j) (aeval_canonicalRoot_eq_zero hn j)
      (AdjoinRoot.of _ (a.coeffs i)) * _ = _
  rw [AdjoinRoot.lift_of]
  rfl

/-- The CKKS canonical embedding ring homomorphism `ℂ[X] / (X^n + 1) →+* (Fin n → ℂ)`. -/
noncomputable def canonicalEmbed {n : ℕ} (hn : n ≠ 0) :
    Cslib.Negacyclic ℂ n →+* (Fin n → ℂ) :=
  RingHom.pi (canonicalEmbedEval hn)

theorem canonicalEmbed_apply {n : ℕ} (hn : n ≠ 0) (a : Cslib.Negacyclic ℂ n) (j : Fin n) :
    canonicalEmbed hn a j = ∑ i : Fin n, a.coeffs i * canonicalRoot n j ^ (i : ℕ) :=
  canonicalEmbedEval_apply hn j a

/-- The integer canonical embedding ring homomorphism `ℤ[X] / (X^n + 1) →+* (Fin n → ℂ)`. -/
noncomputable def intCanonicalEmbed {n : ℕ} (hn : n ≠ 0) :
    Cslib.Negacyclic ℤ n →+* (Fin n → ℂ) :=
  (canonicalEmbed hn).comp (negacyclicMap (Int.castRingHom ℂ))

/-- Pointwise evaluation of `canonicalEmbed` agrees with `canonicalEmbedEval`. -/
theorem canonicalEmbed_eq_eval {n : ℕ} (hn : n ≠ 0) (a : Cslib.Negacyclic ℂ n) (j : Fin n) :
    canonicalEmbed hn a j = canonicalEmbedEval hn j a := by
  rfl

/-- Characterization of `intCanonicalEmbed` via `canonicalEmbed` and integer-to-complex coercion. -/
theorem intCanonicalEmbed_eq_canonicalEmbed {n : ℕ} (hn : n ≠ 0) (a : Cslib.Negacyclic ℤ n)
    (j : Fin n) :
    intCanonicalEmbed hn a j =
      canonicalEmbed hn (negacyclicMap (Int.castRingHom ℂ) a) j := by
  rfl

/-- Explicit coefficient-sum formula for `intCanonicalEmbed`. -/
theorem intCanonicalEmbed_apply {n : ℕ} (hn : n ≠ 0) (a : Cslib.Negacyclic ℤ n) (j : Fin n) :
    intCanonicalEmbed hn a j = ∑ i : Fin n, (a.coeffs i : ℂ) * canonicalRoot n j ^ (i : ℕ) := by
  simp only [intCanonicalEmbed, RingHom.comp_apply, canonicalEmbed_apply, coeffs_negacyclicMap,
    eq_intCast]

private theorem root_pow_odd_eval_eq_zero {n g : ℕ} {R : Type*} [CommRing R] (hg : Odd g) :
    Polynomial.eval₂ (AdjoinRoot.of ((Polynomial.X : Polynomial R) ^ n + 1))
      (AdjoinRoot.root ((Polynomial.X : Polynomial R) ^ n + 1) ^ g)
      ((Polynomial.X : Polynomial R) ^ n + 1) = 0 := by
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_one]
  have hr : AdjoinRoot.root ((Polynomial.X : Polynomial R) ^ n + 1) ^ n = -1 := by
    have h0 := AdjoinRoot.eval₂_root ((Polynomial.X : Polynomial R) ^ n + 1)
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_one] at h0
    exact eq_neg_of_add_eq_zero_left h0
  rw [← pow_mul, mul_comm g n, pow_mul, hr, Odd.neg_one_pow hg, neg_add_cancel]

/-- Galois ring endomorphism `X ↦ X^g` on `R[X] / (X^n + 1)` for any odd `g : ℕ`, used for CKKS
encrypted slot rotations. -/
noncomputable def galoisMap {n g : ℕ} {R : Type*} [CommRing R] [Nontrivial R]
    (hn : n ≠ 0) (hg : Odd g) :
    Cslib.Negacyclic R n →+* Cslib.Negacyclic R n :=
  ((Cslib.Crypto.negacyclicEquiv hn).symm.toRingHom.comp
    (AdjoinRoot.lift (AdjoinRoot.of ((Polynomial.X : Polynomial R) ^ n + 1))
      (AdjoinRoot.root ((Polynomial.X : Polynomial R) ^ n + 1) ^ g)
      (root_pow_odd_eval_eq_zero hg))).comp
    (Cslib.Crypto.negacyclicEquiv hn).toRingHom

/-- The slot permutation `j ↦ (((2j + 1) * g) mod 2n) / 2` induced on `Fin n` by an odd Galois
index `g`. -/
def galoisSlotPerm {n : ℕ} (hn : n ≠ 0) (g : ℕ) (j : Fin n) : Fin n :=
  ⟨(((2 * (j : ℕ) + 1) * g) % (2 * n)) / 2, by
    have hlt : ((2 * (j : ℕ) + 1) * g) % (2 * n) < 2 * n := Nat.mod_lt _ (by omega)
    omega⟩

theorem galoisSlotPerm_val {n : ℕ} (hn : n ≠ 0) (g : ℕ) (j : Fin n) :
    (galoisSlotPerm hn g j : ℕ) = (((2 * (j : ℕ) + 1) * g) % (2 * n)) / 2 := by
  rfl

/-- Applying `galoisMap hn hg` commutes with `canonicalEmbedEval` by replacing `ζ_j` with `ζ_j^g`.
-/
theorem canonicalEmbedEval_galoisMap {n g : ℕ} (hn : n ≠ 0) (hg : Odd g) (j : Fin n)
    (a : Cslib.Negacyclic ℂ n) :
    canonicalEmbedEval hn j (galoisMap hn hg a) =
      ∑ i : Fin n, a.coeffs i * (canonicalRoot n j ^ g) ^ (i : ℕ) := by
  rw [canonicalEmbedEval, galoisMap, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply]
  change AdjoinRoot.lift (RingHom.id ℂ) (canonicalRoot n j) (aeval_canonicalRoot_eq_zero hn j)
    ((Cslib.Crypto.negacyclicEquiv hn)
      ((Cslib.Crypto.negacyclicEquiv hn).symm
        (AdjoinRoot.lift (AdjoinRoot.of _) (AdjoinRoot.root _ ^ g) (root_pow_odd_eval_eq_zero hg)
          (Cslib.Crypto.negacyclicEquiv hn a)))) = _
  rw [AlgEquiv.apply_symm_apply, Cslib.Crypto.negacyclicEquiv_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, map_pow, AdjoinRoot.lift_root, map_mul, map_pow, map_pow, AdjoinRoot.lift_root]
  change AdjoinRoot.lift (RingHom.id ℂ) (canonicalRoot n j) (aeval_canonicalRoot_eq_zero hn j)
    (AdjoinRoot.lift (AdjoinRoot.of _) _ _ (AdjoinRoot.of _ (a.coeffs i))) * _ = _
  rw [AdjoinRoot.lift_of, AdjoinRoot.lift_of]
  rfl

/-- Coefficientwise integer-to-complex coercion commutes with `galoisMap`. -/
theorem negacyclicMap_intCast_galoisMap {n g : ℕ} (hn : n ≠ 0) (hg : Odd g)
    (a : Cslib.Negacyclic ℤ n) :
    negacyclicMap (Int.castRingHom ℂ) (galoisMap hn hg a) =
      galoisMap hn hg (negacyclicMap (Int.castRingHom ℂ) a) := by
  set f : Cslib.Negacyclic ℤ n →+* Cslib.Negacyclic ℂ n := negacyclicMap (Int.castRingHom ℂ)
  have h1 : Cslib.Crypto.negacyclicEquiv hn (f (galoisMap hn hg a)) =
      AdjoinRoot.lift (AdjoinRoot.of ((Polynomial.X : Polynomial ℂ) ^ n + 1) |>.comp
        (Int.castRingHom ℂ))
        (AdjoinRoot.root ((Polynomial.X : Polynomial ℂ) ^ n + 1) ^ g)
        (by
          simp only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
            Polynomial.eval₂_one]
          have hr : AdjoinRoot.root ((Polynomial.X : Polynomial ℂ) ^ n + 1) ^ n = -1 := by
            have h0 := AdjoinRoot.eval₂_root ((Polynomial.X : Polynomial ℂ) ^ n + 1)
            simp only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
              Polynomial.eval₂_one] at h0
            exact eq_neg_of_add_eq_zero_left h0
          rw [← pow_mul, mul_comm g n, pow_mul, hr, Odd.neg_one_pow hg, neg_add_cancel])
        (Cslib.Crypto.negacyclicEquiv hn a) := by
    have hmap : ∀ b : Cslib.Negacyclic ℤ n,
        Cslib.Crypto.negacyclicEquiv hn (f b) =
          AdjoinRoot.lift ((AdjoinRoot.of ((Polynomial.X : Polynomial ℂ) ^ n + 1)).comp
            (Int.castRingHom ℂ))
            (AdjoinRoot.root ((Polynomial.X : Polynomial ℂ) ^ n + 1))
            (by
              have h0 := AdjoinRoot.eval₂_root ((Polynomial.X : Polynomial ℂ) ^ n + 1)
              simp only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
                Polynomial.eval₂_one] at h0 ⊢
              exact h0)
            (Cslib.Crypto.negacyclicEquiv hn b) := by
      intro b
      rw [Cslib.Crypto.negacyclicEquiv_apply, Cslib.Crypto.negacyclicEquiv_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, map_pow, AdjoinRoot.lift_root]
      change (AdjoinRoot.of _ (f b |>.coeffs i)) * _ =
        AdjoinRoot.lift _ _ _ (AdjoinRoot.of _ (b.coeffs i)) * _
      rw [AdjoinRoot.lift_of]
      rfl
    rw [hmap (galoisMap hn hg a)]
    have hgal : Cslib.Crypto.negacyclicEquiv hn (galoisMap hn hg a) =
        AdjoinRoot.lift (AdjoinRoot.of ((Polynomial.X : Polynomial ℤ) ^ n + 1))
          (AdjoinRoot.root ((Polynomial.X : Polynomial ℤ) ^ n + 1) ^ g)
          (root_pow_odd_eval_eq_zero hg)
          (Cslib.Crypto.negacyclicEquiv hn a) := by
      rw [galoisMap, RingHom.comp_apply, RingHom.comp_apply]
      exact AlgEquiv.apply_symm_apply _ _
    rw [hgal, Cslib.Crypto.negacyclicEquiv_apply, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, map_pow, AdjoinRoot.lift_root, map_mul, map_pow, map_pow, AdjoinRoot.lift_root,
      map_mul, map_pow, AdjoinRoot.lift_root]
    change AdjoinRoot.lift _ _ _ (AdjoinRoot.lift _ _ _ (AdjoinRoot.of _ (a.coeffs i))) * _ =
      AdjoinRoot.lift _ _ _ (AdjoinRoot.of _ (a.coeffs i)) * _
    rw [AdjoinRoot.lift_of, AdjoinRoot.lift_of, AdjoinRoot.lift_of]
  apply (Cslib.Crypto.negacyclicEquiv hn).injective
  rw [h1]
  have hgal2 : Cslib.Crypto.negacyclicEquiv hn (galoisMap hn hg (f a)) =
      AdjoinRoot.lift (AdjoinRoot.of ((Polynomial.X : Polynomial ℂ) ^ n + 1))
        (AdjoinRoot.root ((Polynomial.X : Polynomial ℂ) ^ n + 1) ^ g)
        (root_pow_odd_eval_eq_zero hg)
        (Cslib.Crypto.negacyclicEquiv hn (f a)) := by
    rw [galoisMap, RingHom.comp_apply, RingHom.comp_apply]
    exact AlgEquiv.apply_symm_apply _ _
  rw [hgal2, Cslib.Crypto.negacyclicEquiv_apply, Cslib.Crypto.negacyclicEquiv_apply,
    map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, map_pow, AdjoinRoot.lift_root, map_mul, map_pow, AdjoinRoot.lift_root]
  change AdjoinRoot.lift _ _ _ (AdjoinRoot.of _ (a.coeffs i)) * _ =
    AdjoinRoot.lift _ _ _ (AdjoinRoot.of _ ((f a).coeffs i)) * _
  rw [AdjoinRoot.lift_of, AdjoinRoot.lift_of]
  rfl

/-! ### BFV / BGV Symmetric RLWE Definitions (§2.6, Eqs. 3–10) -/

/-- Prime-power plaintext modulus condition `t = p^r` with `p` prime and `r > 0`
(§2.6 Eq. 3, `main.tex:171-175`). -/
def IsPrimePowerModulus (t : ℕ) : Prop :=
  ∃ p r : ℕ, Nat.Prime p ∧ 0 < r ∧ t = p ^ r

/-- Characterization of `IsPrimePowerModulus` as `t = p^r` with `p` prime and `r > 0`. -/
theorem isPrimePowerModulus_iff (t : ℕ) :
    IsPrimePowerModulus t ↔ ∃ p r : ℕ, Nat.Prime p ∧ 0 < r ∧ t = p ^ r := by
  rfl

/-- Parameter set `(n, t, q)` for the symmetric BFV/BGV scheme over `ℤ_q[X] / (X^n + 1)`
(§2.6, `main.tex:156-208`). -/
@[ext]
structure BfvParams where
  /-- Ring dimension `n` of `ℤ_q[X] / (X^n + 1)`. -/
  n : ℕ
  /-- Plaintext modulus `t`. -/
  t : ℕ
  /-- Ciphertext modulus `q`. -/
  q : ℕ
  /-- Positivity of ring dimension `n`. -/
  n_pos : 0 < n
  /-- Nontriviality of plaintext modulus (`t > 1`). -/
  t_gt_one : 1 < t
  /-- Ciphertext modulus strictly exceeds plaintext modulus (`q > t`). -/
  t_lt_q : t < q

/-- Scaling factor `Δ = ⌊q / t⌋` used in BFV encryption (§2.6 Eq. 4). -/
def BfvParams.delta (p : BfvParams) : ℕ := p.q / p.t

theorem BfvParams.delta_eq_div (p : BfvParams) : p.delta = p.q / p.t := by
  rfl

theorem BfvParams.t_pos (p : BfvParams) : 0 < p.t := by
  have := p.t_gt_one; omega

theorem BfvParams.q_pos (p : BfvParams) : 0 < p.q := by
  have := p.t_gt_one; have := p.t_lt_q; omega

theorem BfvParams.delta_pos (p : BfvParams) : 0 < p.delta :=
  Nat.div_pos (le_of_lt p.t_lt_q) p.t_pos

/-- Two-component BFV ciphertext `(c₀, c₁) ∈ (ℤ_q[X] / (X^n + 1))²` (§2.6 Eq. 4). -/
@[ext]
structure BfvCiphertext (n q : ℕ) where
  /-- First ciphertext component `c₀`. -/
  c0 : Cslib.Negacyclic (ZMod q) n
  /-- Second ciphertext component `c₁`. -/
  c1 : Cslib.Negacyclic (ZMod q) n

/-- Three-component degree-2 BFV ciphertext `(d₀, d₁, d₂)` arising from tensor multiplication
before relinearization (§2.6 Eq. 10). -/
@[ext]
structure BfvCiphertextDeg2 (n q : ℕ) where
  /-- Constant term `d₀` in the secret key `s`. -/
  d0 : Cslib.Negacyclic (ZMod q) n
  /-- Linear term `d₁` multiplying `s`. -/
  d1 : Cslib.Negacyclic (ZMod q) n
  /-- Quadratic term `d₂` multiplying `s²`. -/
  d2 : Cslib.Negacyclic (ZMod q) n

/-- Embed a plaintext `m ∈ ℤ_t[X] / (X^n + 1)` into `ℤ[X] / (X^n + 1)` via canonical
representatives `0 ≤ m_i < t`. -/
def liftPlaintext {n t : ℕ} (m : Cslib.Negacyclic (ZMod t) n) : Cslib.Negacyclic ℤ n :=
  Cslib.Negacyclic.ofCoeffs fun i ↦ ((m.coeffs i).val : ℤ)

@[simp]
theorem coeffs_liftPlaintext {n t : ℕ} (m : Cslib.Negacyclic (ZMod t) n) (i : Fin n) :
    (liftPlaintext m).coeffs i = ((m.coeffs i).val : ℤ) := by
  rfl

/-- Centered integer lift `ZMod.valMinAbs` applied coefficientwise to `ℤ_q[X] / (X^n + 1)`. -/
def liftCenteredPoly {n q : ℕ} (a : Cslib.Negacyclic (ZMod q) n) : Cslib.Negacyclic ℤ n :=
  Cslib.Negacyclic.ofCoeffs fun i ↦ (a.coeffs i).valMinAbs

@[simp]
theorem coeffs_liftCenteredPoly {n q : ℕ} (a : Cslib.Negacyclic (ZMod q) n) (i : Fin n) :
    (liftCenteredPoly a).coeffs i = (a.coeffs i).valMinAbs := by
  rfl

/-- Symmetric BFV encryption `(c₀, c₁) = (Δ m + a s + e, -a) mod q`
(§2.6 Eq. 4, `main.tex:177-179`). -/
def bfvEncrypt (p : BfvParams) (s a e : Cslib.Negacyclic (ZMod p.q) p.n)
    (m : Cslib.Negacyclic (ZMod p.t) p.n) : BfvCiphertext p.n p.q where
  c0 := Cslib.Negacyclic.ofCoeffs (fun i ↦ ((p.delta * (m.coeffs i).val : ℕ) : ZMod p.q)) +
    a * s + e
  c1 := -a

@[simp]
theorem bfvEncrypt_c0 (p : BfvParams) (s a e : Cslib.Negacyclic (ZMod p.q) p.n)
    (m : Cslib.Negacyclic (ZMod p.t) p.n) :
    (bfvEncrypt p s a e m).c0 =
      Cslib.Negacyclic.ofCoeffs (fun i ↦ ((p.delta * (m.coeffs i).val : ℕ) : ZMod p.q)) +
        a * s + e := by
  rfl

@[simp]
theorem bfvEncrypt_c1 (p : BfvParams) (s a e : Cslib.Negacyclic (ZMod p.q) p.n)
    (m : Cslib.Negacyclic (ZMod p.t) p.n) :
    (bfvEncrypt p s a e m).c1 = -a := by
  rfl

/-- Decryption scaling-and-rounding of a single ciphertext phase coefficient `v ∈ ZMod q` to
`ZMod t`: `⌊(t / q) · valMinAbs(v)⌉ mod t`. -/
def bfvRoundCoeff (t q : ℕ) (v : ZMod q) : ZMod t :=
  (round (((t : ℚ) / (q : ℚ)) * (v.valMinAbs : ℚ)) : ZMod t)

theorem bfvRoundCoeff_eq (t q : ℕ) (v : ZMod q) :
    bfvRoundCoeff t q v = (round (((t : ℚ) / (q : ℚ)) * (v.valMinAbs : ℚ)) : ZMod t) := by
  rfl

/-- Intended BFV decryption `⌊(t / q) (c₀ + c₁ s)⌉ mod t` matching §2.6 Eqs. 6–8
(`main.tex:189-194`). -/
def bfvDecrypt (p : BfvParams) (ct : BfvCiphertext p.n p.q)
    (s : Cslib.Negacyclic (ZMod p.q) p.n) : Cslib.Negacyclic (ZMod p.t) p.n :=
  Cslib.Negacyclic.ofCoeffs fun i ↦ bfvRoundCoeff p.t p.q ((ct.c0 + ct.c1 * s).coeffs i)

@[simp]
theorem coeffs_bfvDecrypt (p : BfvParams) (ct : BfvCiphertext p.n p.q)
    (s : Cslib.Negacyclic (ZMod p.q) p.n) (i : Fin p.n) :
    (bfvDecrypt p ct s).coeffs i = bfvRoundCoeff p.t p.q ((ct.c0 + ct.c1 * s).coeffs i) := by
  rfl

/-- Literal parenthesization of §2.6 Eq. 5 (`main.tex:184`): `⌊(t / q) (c₀ + c₁) s⌉ mod t`,
recorded to exhibit the parenthesization discrepancy documented in `README.md`. -/
def bfvLiteralDecrypt (p : BfvParams) (ct : BfvCiphertext p.n p.q)
    (s : Cslib.Negacyclic (ZMod p.q) p.n) : Cslib.Negacyclic (ZMod p.t) p.n :=
  Cslib.Negacyclic.ofCoeffs fun i ↦ bfvRoundCoeff p.t p.q (((ct.c0 + ct.c1) * s).coeffs i)

@[simp]
theorem coeffs_bfvLiteralDecrypt (p : BfvParams) (ct : BfvCiphertext p.n p.q)
    (s : Cslib.Negacyclic (ZMod p.q) p.n) (i : Fin p.n) :
    (bfvLiteralDecrypt p ct s).coeffs i =
      bfvRoundCoeff p.t p.q (((ct.c0 + ct.c1) * s).coeffs i) := by
  rfl

/-- Homomorphic addition of two BFV ciphertexts `(c₀ + c₀', c₁ + c₁')` (§2.6 Eq. 9). -/
def bfvAdd {n q : ℕ} (ct₁ ct₂ : BfvCiphertext n q) : BfvCiphertext n q where
  c0 := ct₁.c0 + ct₂.c0
  c1 := ct₁.c1 + ct₂.c1

@[simp]
theorem bfvAdd_c0 {n q : ℕ} (ct₁ ct₂ : BfvCiphertext n q) :
    (bfvAdd ct₁ ct₂).c0 = ct₁.c0 + ct₂.c0 := by
  rfl

@[simp]
theorem bfvAdd_c1 {n q : ℕ} (ct₁ ct₂ : BfvCiphertext n q) :
    (bfvAdd ct₁ ct₂).c1 = ct₁.c1 + ct₂.c1 := by
  rfl

/-- Exact rational scaling and nearest-integer rounding `round ((t / q) · a_i)` in
`ℤ[X] / (X^n + 1)`. -/
def roundScalePoly {n : ℕ} (t q : ℕ) (a : Cslib.Negacyclic ℤ n) : Cslib.Negacyclic ℤ n :=
  Cslib.Negacyclic.ofCoeffs fun i ↦ round (((t : ℚ) / (q : ℚ)) * (a.coeffs i : ℚ))

@[simp]
theorem coeffs_roundScalePoly {n : ℕ} (t q : ℕ) (a : Cslib.Negacyclic ℤ n) (i : Fin n) :
    (roundScalePoly t q a).coeffs i = round (((t : ℚ) / (q : ℚ)) * (a.coeffs i : ℚ)) := by
  rfl

/-- Fan–Vercauteren BFV tensor multiplication producing a degree-2 ciphertext `(d₀, d₁, d₂)`
scaled by `t / q` (§2.6 Eq. 10). -/
def bfvMulTensor (p : BfvParams) (ct₁ ct₂ : BfvCiphertext p.n p.q) :
    BfvCiphertextDeg2 p.n p.q :=
  let c0 := liftCenteredPoly ct₁.c0
  let c1 := liftCenteredPoly ct₁.c1
  let c0' := liftCenteredPoly ct₂.c0
  let c1' := liftCenteredPoly ct₂.c1
  let castQ := negacyclicMap (Int.castRingHom (ZMod p.q))
  { d0 := castQ (roundScalePoly p.t p.q (c0 * c0'))
    d1 := castQ (roundScalePoly p.t p.q (c0 * c1' + c1 * c0'))
    d2 := castQ (roundScalePoly p.t p.q (c1 * c1')) }

@[simp]
theorem bfvMulTensor_d0 (p : BfvParams) (ct₁ ct₂ : BfvCiphertext p.n p.q) :
    (bfvMulTensor p ct₁ ct₂).d0 =
      negacyclicMap (Int.castRingHom (ZMod p.q))
        (roundScalePoly p.t p.q (liftCenteredPoly ct₁.c0 * liftCenteredPoly ct₂.c0)) := by
  rfl

@[simp]
theorem bfvMulTensor_d1 (p : BfvParams) (ct₁ ct₂ : BfvCiphertext p.n p.q) :
    (bfvMulTensor p ct₁ ct₂).d1 =
      negacyclicMap (Int.castRingHom (ZMod p.q))
        (roundScalePoly p.t p.q
          (liftCenteredPoly ct₁.c0 * liftCenteredPoly ct₂.c1 +
            liftCenteredPoly ct₁.c1 * liftCenteredPoly ct₂.c0)) := by
  rfl

@[simp]
theorem bfvMulTensor_d2 (p : BfvParams) (ct₁ ct₂ : BfvCiphertext p.n p.q) :
    (bfvMulTensor p ct₁ ct₂).d2 =
      negacyclicMap (Int.castRingHom (ZMod p.q))
        (roundScalePoly p.t p.q (liftCenteredPoly ct₁.c1 * liftCenteredPoly ct₂.c1)) := by
  rfl

/-- Degree-2 BFV decryption `⌊(t / q) (d₀ + d₁ s + d₂ s²)⌉ mod t`. -/
def bfvDecryptDeg2 (p : BfvParams) (ct : BfvCiphertextDeg2 p.n p.q)
    (s : Cslib.Negacyclic (ZMod p.q) p.n) : Cslib.Negacyclic (ZMod p.t) p.n :=
  Cslib.Negacyclic.ofCoeffs fun i ↦
    bfvRoundCoeff p.t p.q ((ct.d0 + ct.d1 * s + ct.d2 * (s * s)).coeffs i)

@[simp]
theorem coeffs_bfvDecryptDeg2 (p : BfvParams) (ct : BfvCiphertextDeg2 p.n p.q)
    (s : Cslib.Negacyclic (ZMod p.q) p.n) (i : Fin p.n) :
    (bfvDecryptDeg2 p ct s).coeffs i =
      bfvRoundCoeff p.t p.q ((ct.d0 + ct.d1 * s + ct.d2 * (s * s)).coeffs i) := by
  rfl

/-! ### Concrete CKKS RLWE Approximate Homomorphic Definitions (§2.7, §3.4.1, §5.2) -/

/-- Concrete CKKS RLWE ciphertext `(c₀, c₁) ∈ (ℤ[X] / (X^n + 1))²` with positive fixed-point
scaling factor `scale` (`Δ > 0`) (§2.7, `main.tex:240-247`). -/
@[ext]
structure CkksCiphertext (n : ℕ) where
  /-- First ciphertext polynomial `c₀`. -/
  c0 : Cslib.Negacyclic ℤ n
  /-- Second ciphertext polynomial `c₁`. -/
  c1 : Cslib.Negacyclic ℤ n
  /-- Fixed-point scaling factor `Δ`. -/
  scale : ℝ
  /-- Positivity of the scaling factor `Δ > 0`. -/
  scale_pos : 0 < scale

/-- Concrete RLWE relinearization (key-switching) key `(evk₀, evk₁)` encrypting `P · s²` under
secret key `s` with auxiliary scaling integer `P > 0`. -/
@[ext]
structure CkksRelinKey (n : ℕ) where
  /-- First key-switching polynomial `evk₀`. -/
  evk0 : Cslib.Negacyclic ℤ n
  /-- Second key-switching polynomial `evk₁`. -/
  evk1 : Cslib.Negacyclic ℤ n
  /-- Auxiliary key-switching modulus `P`. -/
  auxMod : ℕ
  /-- Positivity of `P`. -/
  auxMod_pos : 0 < auxMod

/-- Key-switching error polynomial `e_k = evk₀ + evk₁ s - P · s²` of a relinearization key. -/
def ckksRelinError {n : ℕ} (evk : CkksRelinKey n) (s : Cslib.Negacyclic ℤ n) :
    Cslib.Negacyclic ℤ n :=
  evk.evk0 + evk.evk1 * s - (evk.auxMod : ℤ) • (s * s)

theorem ckksRelinError_eq {n : ℕ} (evk : CkksRelinKey n) (s : Cslib.Negacyclic ℤ n) :
    ckksRelinError evk s = evk.evk0 + evk.evk1 * s - (evk.auxMod : ℤ) • (s * s) := by
  rfl

/-- RLWE decryption phase `⟨ct, (1, s)⟩ = c₀ + c₁ s ∈ ℤ[X] / (X^n + 1)` (§2.7, `main.tex:246`). -/
def ckksPhase {n : ℕ} (ct : CkksCiphertext n) (s : Cslib.Negacyclic ℤ n) :
    Cslib.Negacyclic ℤ n :=
  ct.c0 + ct.c1 * s

theorem ckksPhase_eq {n : ℕ} (ct : CkksCiphertext n) (s : Cslib.Negacyclic ℤ n) :
    ckksPhase ct s = ct.c0 + ct.c1 * s := by
  rfl

/-- CKKS decryption into complex slots: `j ↦ σ(c₀ + c₁ s)_j / Δ`
(§2.7, §3.4.1 `eq:ckks_decryption`, `main.tex:525`). -/
noncomputable def ckksDecrypt {n : ℕ} (hn : n ≠ 0) (ct : CkksCiphertext n)
    (s : Cslib.Negacyclic ℤ n) : Fin n → ℂ :=
  fun j ↦ intCanonicalEmbed hn (ckksPhase ct s) j / (ct.scale : ℂ)

theorem ckksDecrypt_apply {n : ℕ} (hn : n ≠ 0) (ct : CkksCiphertext n)
    (s : Cslib.Negacyclic ℤ n) (j : Fin n) :
    ckksDecrypt hn ct s j = intCanonicalEmbed hn (ckksPhase ct s) j / (ct.scale : ℂ) := by
  rfl

/-- Real-part CKKS decryption `j ↦ Re(σ(c₀ + c₁ s)_j / Δ)` used for real ML inference
(Appendix B, `main.tex:1157`). -/
noncomputable def ckksDecryptReal {n : ℕ} (hn : n ≠ 0) (ct : CkksCiphertext n)
    (s : Cslib.Negacyclic ℤ n) : Fin n → ℝ :=
  fun j ↦ (ckksDecrypt hn ct s j).re

theorem ckksDecryptReal_apply {n : ℕ} (hn : n ≠ 0) (ct : CkksCiphertext n)
    (s : Cslib.Negacyclic ℤ n) (j : Fin n) :
    ckksDecryptReal hn ct s j = (ckksDecrypt hn ct s j).re := by
  rfl

/-- Concrete CKKS RLWE encryption `(c₀, c₁) = (m + a s + e, -a)` at scale `Δ > 0`
(§2.7, §3.4.1 `eq:ckks_encryption`, `main.tex:474`). -/
def ckksEncrypt {n : ℕ} (m s a e : Cslib.Negacyclic ℤ n) (scale : ℝ) (hscale : 0 < scale) :
    CkksCiphertext n where
  c0 := m + a * s + e
  c1 := -a
  scale := scale
  scale_pos := hscale

@[simp]
theorem ckksEncrypt_c0 {n : ℕ} (m s a e : Cslib.Negacyclic ℤ n) (scale : ℝ) (hscale : 0 < scale) :
    (ckksEncrypt m s a e scale hscale).c0 = m + a * s + e := by
  rfl

@[simp]
theorem ckksEncrypt_c1 {n : ℕ} (m s a e : Cslib.Negacyclic ℤ n) (scale : ℝ) (hscale : 0 < scale) :
    (ckksEncrypt m s a e scale hscale).c1 = -a := by
  rfl

@[simp]
theorem ckksEncrypt_scale {n : ℕ} (m s a e : Cslib.Negacyclic ℤ n) (scale : ℝ)
    (hscale : 0 < scale) :
    (ckksEncrypt m s a e scale hscale).scale = scale := by
  rfl

/-- Zero CKKS ciphertext at a given positive scale `Δ > 0`. -/
def ckksZero {n : ℕ} (scale : ℝ) (hscale : 0 < scale) : CkksCiphertext n where
  c0 := 0
  c1 := 0
  scale := scale
  scale_pos := hscale

@[simp]
theorem ckksZero_c0 {n : ℕ} (scale : ℝ) (hscale : 0 < scale) :
    (ckksZero (n := n) scale hscale).c0 = 0 := by
  rfl

@[simp]
theorem ckksZero_c1 {n : ℕ} (scale : ℝ) (hscale : 0 < scale) :
    (ckksZero (n := n) scale hscale).c1 = 0 := by
  rfl

@[simp]
theorem ckksZero_scale {n : ℕ} (scale : ℝ) (hscale : 0 < scale) :
    (ckksZero (n := n) scale hscale).scale = scale := by
  rfl

/-- Trivial noiseless encryption of constant scalar `1` at scale `Δ` (coefficient `round Δ` in
degree 0). -/
noncomputable def ckksOne {n : ℕ} (scale : ℝ) (hscale : 0 < scale) : CkksCiphertext n where
  c0 := (round scale : ℤ) • (1 : Cslib.Negacyclic ℤ n)
  c1 := 0
  scale := scale
  scale_pos := hscale

@[simp]
theorem ckksOne_c0 {n : ℕ} (scale : ℝ) (hscale : 0 < scale) :
    (ckksOne (n := n) scale hscale).c0 = (round scale : ℤ) • (1 : Cslib.Negacyclic ℤ n) := by
  rfl

@[simp]
theorem ckksOne_c1 {n : ℕ} (scale : ℝ) (hscale : 0 < scale) :
    (ckksOne (n := n) scale hscale).c1 = 0 := by
  rfl

@[simp]
theorem ckksOne_scale {n : ℕ} (scale : ℝ) (hscale : 0 < scale) :
    (ckksOne (n := n) scale hscale).scale = scale := by
  rfl

/-- Homomorphic addition of two CKKS ciphertexts at equal scale. -/
def ckksAdd {n : ℕ} (ct₁ ct₂ : CkksCiphertext n) : CkksCiphertext n where
  c0 := ct₁.c0 + ct₂.c0
  c1 := ct₁.c1 + ct₂.c1
  scale := ct₁.scale
  scale_pos := ct₁.scale_pos

@[simp]
theorem ckksAdd_c0 {n : ℕ} (ct₁ ct₂ : CkksCiphertext n) :
    (ckksAdd ct₁ ct₂).c0 = ct₁.c0 + ct₂.c0 := by
  rfl

@[simp]
theorem ckksAdd_c1 {n : ℕ} (ct₁ ct₂ : CkksCiphertext n) :
    (ckksAdd ct₁ ct₂).c1 = ct₁.c1 + ct₂.c1 := by
  rfl

@[simp]
theorem ckksAdd_scale {n : ℕ} (ct₁ ct₂ : CkksCiphertext n) :
    (ckksAdd ct₁ ct₂).scale = ct₁.scale := by
  rfl

/-- Homomorphic sum of a `Fin d`-indexed family of CKKS ciphertexts at common scale `Δ`. -/
def ckksSum {n : ℕ} (scale : ℝ) (hscale : 0 < scale) :
    {d : ℕ} → (Fin d → CkksCiphertext n) → CkksCiphertext n
  | 0, _ => ckksZero scale hscale
  | d + 1, cts => ckksAdd (ckksSum scale hscale (fun i : Fin d ↦ cts i.castSucc))
      (cts (Fin.last d))

@[simp]
theorem ckksSum_zero {n : ℕ} (scale : ℝ) (hscale : 0 < scale) (cts : Fin 0 → CkksCiphertext n) :
    ckksSum scale hscale cts = ckksZero scale hscale := by
  rfl

theorem ckksSum_succ {n d : ℕ} (scale : ℝ) (hscale : 0 < scale)
    (cts : Fin (d + 1) → CkksCiphertext n) :
    ckksSum scale hscale cts =
      ckksAdd (ckksSum scale hscale (fun i : Fin d ↦ cts i.castSucc)) (cts (Fin.last d)) := by
  rfl

@[simp]
theorem ckksSum_scale {n d : ℕ} (scale : ℝ) (hscale : 0 < scale)
    (cts : Fin d → CkksCiphertext n) :
    (ckksSum scale hscale cts).scale = scale := by
  induction d with
  | zero => rfl
  | succ k ih =>
    simp only [ckksSum, ckksAdd_scale]
    exact ih _

/-- Plaintext-ciphertext multiplication `(c₀ · pt, c₁ · pt)` multiplying scales. -/
def ckksMulPlain {n : ℕ} (ct : CkksCiphertext n) (pt : Cslib.Negacyclic ℤ n)
    (ptScale : ℝ) (hptScale : 0 < ptScale) : CkksCiphertext n where
  c0 := ct.c0 * pt
  c1 := ct.c1 * pt
  scale := ct.scale * ptScale
  scale_pos := mul_pos ct.scale_pos hptScale

@[simp]
theorem ckksMulPlain_c0 {n : ℕ} (ct : CkksCiphertext n) (pt : Cslib.Negacyclic ℤ n)
    (ptScale : ℝ) (hptScale : 0 < ptScale) :
    (ckksMulPlain ct pt ptScale hptScale).c0 = ct.c0 * pt := by
  rfl

@[simp]
theorem ckksMulPlain_c1 {n : ℕ} (ct : CkksCiphertext n) (pt : Cslib.Negacyclic ℤ n)
    (ptScale : ℝ) (hptScale : 0 < ptScale) :
    (ckksMulPlain ct pt ptScale hptScale).c1 = ct.c1 * pt := by
  rfl

@[simp]
theorem ckksMulPlain_scale {n : ℕ} (ct : CkksCiphertext n) (pt : Cslib.Negacyclic ℤ n)
    (ptScale : ℝ) (hptScale : 0 < ptScale) :
    (ckksMulPlain ct pt ptScale hptScale).scale = ct.scale * ptScale := by
  rfl

/-- CKKS rescaling `RS_Δ(c₀, c₁) = (⌊c₀ / Δ⌉, ⌊c₁ / Δ⌉)` dividing the scale by `Δ > 0`
(§2.7, `main.tex:244`). -/
noncomputable def ckksRescale {n : ℕ} (ct : CkksCiphertext n) (factor : ℝ) (hfactor : 0 < factor) :
    CkksCiphertext n where
  c0 := roundDivNegacyclic ct.c0 factor
  c1 := roundDivNegacyclic ct.c1 factor
  scale := ct.scale / factor
  scale_pos := div_pos ct.scale_pos hfactor

@[simp]
theorem ckksRescale_c0 {n : ℕ} (ct : CkksCiphertext n) (factor : ℝ) (hfactor : 0 < factor) :
    (ckksRescale ct factor hfactor).c0 = roundDivNegacyclic ct.c0 factor := by
  rfl

@[simp]
theorem ckksRescale_c1 {n : ℕ} (ct : CkksCiphertext n) (factor : ℝ) (hfactor : 0 < factor) :
    (ckksRescale ct factor hfactor).c1 = roundDivNegacyclic ct.c1 factor := by
  rfl

@[simp]
theorem ckksRescale_scale {n : ℕ} (ct : CkksCiphertext n) (factor : ℝ) (hfactor : 0 < factor) :
    (ckksRescale ct factor hfactor).scale = ct.scale / factor := by
  rfl

/-- Tensor product + RLWE key-switching relinearization of two CKKS ciphertexts, producing a
degree-1 ciphertext at scale `ct₁.scale * ct₂.scale`. -/
noncomputable def ckksMulRelin {n : ℕ} (evk : CkksRelinKey n)
    (ct₁ ct₂ : CkksCiphertext n) : CkksCiphertext n :=
  let d0 := ct₁.c0 * ct₂.c0
  let d1 := ct₁.c0 * ct₂.c1 + ct₁.c1 * ct₂.c0
  let d2 := ct₁.c1 * ct₂.c1
  { c0 := d0 + roundDivNegacyclic (d2 * evk.evk0) (evk.auxMod : ℝ)
    c1 := d1 + roundDivNegacyclic (d2 * evk.evk1) (evk.auxMod : ℝ)
    scale := ct₁.scale * ct₂.scale
    scale_pos := mul_pos ct₁.scale_pos ct₂.scale_pos }

@[simp]
theorem ckksMulRelin_c0 {n : ℕ} (evk : CkksRelinKey n) (ct₁ ct₂ : CkksCiphertext n) :
    (ckksMulRelin evk ct₁ ct₂).c0 =
      ct₁.c0 * ct₂.c0 + roundDivNegacyclic (ct₁.c1 * ct₂.c1 * evk.evk0) (evk.auxMod : ℝ) := by
  rfl

@[simp]
theorem ckksMulRelin_c1 {n : ℕ} (evk : CkksRelinKey n) (ct₁ ct₂ : CkksCiphertext n) :
    (ckksMulRelin evk ct₁ ct₂).c1 =
      ct₁.c0 * ct₂.c1 + ct₁.c1 * ct₂.c0 +
        roundDivNegacyclic (ct₁.c1 * ct₂.c1 * evk.evk1) (evk.auxMod : ℝ) := by
  rfl

@[simp]
theorem ckksMulRelin_scale {n : ℕ} (evk : CkksRelinKey n) (ct₁ ct₂ : CkksCiphertext n) :
    (ckksMulRelin evk ct₁ ct₂).scale = ct₁.scale * ct₂.scale := by
  rfl

/-- Full CKKS ciphertext multiplication: tensor product, relinearization, and rescaling by
`ct₂.scale`, preserving the scale `ct₁.scale`. -/
noncomputable def ckksMul {n : ℕ} (evk : CkksRelinKey n)
    (ct₁ ct₂ : CkksCiphertext n) : CkksCiphertext n :=
  ckksRescale (ckksMulRelin evk ct₁ ct₂) ct₂.scale ct₂.scale_pos

theorem ckksMul_eq {n : ℕ} (evk : CkksRelinKey n) (ct₁ ct₂ : CkksCiphertext n) :
    ckksMul evk ct₁ ct₂ = ckksRescale (ckksMulRelin evk ct₁ ct₂) ct₂.scale ct₂.scale_pos := by
  rfl

@[simp]
theorem ckksMul_scale {n : ℕ} (evk : CkksRelinKey n) (ct₁ ct₂ : CkksCiphertext n) :
    (ckksMul evk ct₁ ct₂).scale = ct₁.scale := by
  rw [ckksMul_eq, ckksRescale_scale, ckksMulRelin_scale]
  exact mul_div_cancel_right₀ ct₁.scale (ne_of_gt ct₂.scale_pos)

/-- Iterative homomorphic exponentiation `ct^deg` using `ckksMul` for polynomial SVM evaluation
(`eq:homomorphic_polynomial_svm`, Algorithm 1 `alg:homomorphic_svm`). -/
noncomputable def ckksPow {n : ℕ} (evk : CkksRelinKey n) (ct : CkksCiphertext n) :
    ℕ → CkksCiphertext n
  | 0 => ckksOne ct.scale ct.scale_pos
  | 1 => ct
  | k + 2 => ckksMul evk (ckksPow evk ct (k + 1)) ct

@[simp]
theorem ckksPow_zero {n : ℕ} (evk : CkksRelinKey n) (ct : CkksCiphertext n) :
    ckksPow evk ct 0 = ckksOne ct.scale ct.scale_pos := by
  rfl

@[simp]
theorem ckksPow_one {n : ℕ} (evk : CkksRelinKey n) (ct : CkksCiphertext n) :
    ckksPow evk ct 1 = ct := by
  rfl

theorem ckksPow_succ_succ {n : ℕ} (evk : CkksRelinKey n) (ct : CkksCiphertext n) (k : ℕ) :
    ckksPow evk ct (k + 2) = ckksMul evk (ckksPow evk ct (k + 1)) ct := by
  rfl

@[simp]
theorem ckksPow_scale {n : ℕ} (evk : CkksRelinKey n) (ct : CkksCiphertext n) (deg : ℕ) :
    (ckksPow evk ct deg).scale = ct.scale := by
  match deg with
  | 0 => simp
  | 1 => simp
  | k + 2 =>
    rw [ckksPow_succ_succ, ckksMul_scale]
    exact ckksPow_scale evk ct (k + 1)

/-- Apply a Galois automorphism `X ↦ X^g` (`Odd g`) to both polynomials of a CKKS ciphertext
(used in packed-slot inner-product rotation, Appendix A). -/
noncomputable def ckksGaloisApply {n g : ℕ} (hn : n ≠ 0) (hg : Odd g) (ct : CkksCiphertext n) :
    CkksCiphertext n where
  c0 := galoisMap hn hg ct.c0
  c1 := galoisMap hn hg ct.c1
  scale := ct.scale
  scale_pos := ct.scale_pos

@[simp]
theorem ckksGaloisApply_c0 {n g : ℕ} (hn : n ≠ 0) (hg : Odd g) (ct : CkksCiphertext n) :
    (ckksGaloisApply hn hg ct).c0 = galoisMap hn hg ct.c0 := by
  rfl

@[simp]
theorem ckksGaloisApply_c1 {n g : ℕ} (hn : n ≠ 0) (hg : Odd g) (ct : CkksCiphertext n) :
    (ckksGaloisApply hn hg ct).c1 = galoisMap hn hg ct.c1 := by
  rfl

@[simp]
theorem ckksGaloisApply_scale {n g : ℕ} (hn : n ≠ 0) (hg : Odd g) (ct : CkksCiphertext n) :
    (ckksGaloisApply hn hg ct).scale = ct.scale := by
  rfl

/-- RLWE rotation (automorphism key-switching) key `(rtk₀, rtk₁)` encrypting `P · galoisMap(s)`
under the original secret key `s`, used for OpenFHE `EvalInnerProduct` slot rotations
(Appendix A, `main.tex:1063`). -/
@[ext]
structure CkksRotKey (n g : ℕ) where
  /-- First rotation key polynomial `rtk₀`. -/
  rtk0 : Cslib.Negacyclic ℤ n
  /-- Second rotation key polynomial `rtk₁`. -/
  rtk1 : Cslib.Negacyclic ℤ n
  /-- Auxiliary key-switching scaling modulus `P`. -/
  auxMod : ℕ
  /-- Positivity of `P`. -/
  auxMod_pos : 0 < auxMod

/-- Key-switching error polynomial `rtk₀ + rtk₁ s - P · galoisMap(s)` of a rotation key. -/
noncomputable def ckksRotError {n g : ℕ} (hn : n ≠ 0) (hg : Odd g)
    (rtk : CkksRotKey n g) (s : Cslib.Negacyclic ℤ n) : Cslib.Negacyclic ℤ n :=
  rtk.rtk0 + rtk.rtk1 * s - (rtk.auxMod : ℤ) • galoisMap hn hg s

/-- Explicit formula for `ckksRotError`. -/
theorem ckksRotError_eq {n g : ℕ} (hn : n ≠ 0) (hg : Odd g)
    (rtk : CkksRotKey n g) (s : Cslib.Negacyclic ℤ n) :
    ckksRotError hn hg rtk s = rtk.rtk0 + rtk.rtk1 * s - (rtk.auxMod : ℤ) • galoisMap hn hg s := by
  rfl

/-- Homomorphic CKKS slot rotation: applies `galoisMap hn hg` to `(c₀, c₁)` and key-switches
`galoisMap(c₁)` from `galoisMap(s)` back to `s` using `rtk`. -/
noncomputable def ckksRotate {n g : ℕ} (hn : n ≠ 0) (hg : Odd g) (rtk : CkksRotKey n g)
    (ct : CkksCiphertext n) : CkksCiphertext n where
  c0 := galoisMap hn hg ct.c0 +
    roundDivNegacyclic (galoisMap hn hg ct.c1 * rtk.rtk0) (rtk.auxMod : ℝ)
  c1 := roundDivNegacyclic (galoisMap hn hg ct.c1 * rtk.rtk1) (rtk.auxMod : ℝ)
  scale := ct.scale
  scale_pos := ct.scale_pos

@[simp]
theorem ckksRotate_c0 {n g : ℕ} (hn : n ≠ 0) (hg : Odd g) (rtk : CkksRotKey n g)
    (ct : CkksCiphertext n) :
    (ckksRotate hn hg rtk ct).c0 =
      galoisMap hn hg ct.c0 +
        roundDivNegacyclic (galoisMap hn hg ct.c1 * rtk.rtk0) (rtk.auxMod : ℝ) := by
  rfl

@[simp]
theorem ckksRotate_c1 {n g : ℕ} (hn : n ≠ 0) (hg : Odd g) (rtk : CkksRotKey n g)
    (ct : CkksCiphertext n) :
    (ckksRotate hn hg rtk ct).c1 =
      roundDivNegacyclic (galoisMap hn hg ct.c1 * rtk.rtk1) (rtk.auxMod : ℝ) := by
  rfl

@[simp]
theorem ckksRotate_scale {n g : ℕ} (hn : n ≠ 0) (hg : Odd g) (rtk : CkksRotKey n g)
    (ct : CkksCiphertext n) :
    (ckksRotate hn hg rtk ct).scale = ct.scale := by
  rfl

/-! ### SVM Decision Functions and Algorithm 1 (`alg:homomorphic_svm`, §3.4.1 & §5.2) -/

/-- Linear SVM decision function `f_lin(x) = ⟨w, x⟩ + b` on `EuclideanSpace ℝ (Fin d)`
(§3.4.1 `eq:svm_linear_decision`, `main.tex:481`). -/
noncomputable def linearSvmScore {d : ℕ} (w x : EuclideanSpace ℝ (Fin d)) (b : ℝ) : ℝ :=
  inner ℝ w x + b

theorem linearSvmScore_eq {d : ℕ} (w x : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    linearSvmScore w x b = inner ℝ w x + b := by
  rfl

/-- Polynomial SVM decision function `f_poly(x) = (⟨w, x⟩ + b)^deg`
(§3.4.1 `eq:svm_polynomial_decision`, `main.tex:504`). -/
noncomputable def polySvmScore {d : ℕ} (w x : EuclideanSpace ℝ (Fin d)) (b : ℝ) (deg : ℕ) : ℝ :=
  (inner ℝ w x + b) ^ deg

theorem polySvmScore_eq {d : ℕ} (w x : EuclideanSpace ℝ (Fin d)) (b : ℝ) (deg : ℕ) :
    polySvmScore w x b deg = (inner ℝ w x + b) ^ deg := by
  rfl

/-- General dual polynomial-kernel SVM decision function
`∑ i, α_i (γ ⟨s_i, x⟩ + c₀)^deg + b₀` corresponding to `sklearn.svm.SVC(kernel='poly')`
(Appendix A, `main.tex:1024`). -/
noncomputable def dualPolySvmScore {d m : ℕ} (sv : Fin m → EuclideanSpace ℝ (Fin d))
    (dualCoef : Fin m → ℝ) (gamma coef0 intercept : ℝ) (deg : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∑ i : Fin m, dualCoef i * (gamma * inner ℝ (sv i) x + coef0) ^ deg) + intercept

theorem dualPolySvmScore_eq {d m : ℕ} (sv : Fin m → EuclideanSpace ℝ (Fin d))
    (dualCoef : Fin m → ℝ) (gamma coef0 intercept : ℝ) (deg : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    dualPolySvmScore sv dualCoef gamma coef0 intercept deg x =
      (∑ i : Fin m, dualCoef i * (gamma * inner ℝ (sv i) x + coef0) ^ deg) + intercept := by
  rfl

/-- Binary SVM classification sign rule: `1` if `score ≥ 0`, `-1` if `score < 0`
(§3.4.1 `eq:svm_classification`, `eq:final_classification`, Algorithm 1 `main.tex:683-686`). -/
noncomputable def svmClassify (score : ℝ) : ℤ :=
  if 0 ≤ score then 1 else -1

theorem svmClassify_of_nonneg {score : ℝ} (h : 0 ≤ score) : svmClassify score = 1 := by
  rw [svmClassify, ite_eq_left_iff]
  exact fun hn ↦ absurd h hn

theorem svmClassify_of_neg {score : ℝ} (h : score < 0) : svmClassify score = -1 := by
  rw [svmClassify, ite_eq_right_iff]
  exact fun hge ↦ absurd h (not_lt.mpr hge)

/-- Kernel mode selector for Algorithm 1 (`alg:homomorphic_svm`, `main.tex:675-679`). -/
inductive SvmKernel where
  /-- Linear SVM decision function `w^T x + b`. -/
  | linear : SvmKernel
  /-- Polynomial SVM decision function `(w^T x + b)^deg`. -/
  | poly (deg : ℕ) : SvmKernel
  deriving DecidableEq

/-- Encrypted linear SVM score ciphertext `Enc(∑ i, w_i x_i + b)` computed from encrypted
coordinate ciphertexts using `ckksMul`, `ckksSum`, and `ckksAdd`
(§3.4.1 `eq:homomorphic_linear_svm`, Algorithm 1 line 676). -/
noncomputable def encryptedLinearSvmCt {n d : ℕ} (evk : CkksRelinKey n)
    (ctW ctX : Fin d → CkksCiphertext n) (ctB : CkksCiphertext n) : CkksCiphertext n :=
  ckksAdd (ckksSum ctB.scale ctB.scale_pos (fun i ↦ ckksMul evk (ctW i) (ctX i))) ctB

theorem encryptedLinearSvmCt_eq {n d : ℕ} (evk : CkksRelinKey n)
    (ctW ctX : Fin d → CkksCiphertext n) (ctB : CkksCiphertext n) :
    encryptedLinearSvmCt evk ctW ctX ctB =
      ckksAdd (ckksSum ctB.scale ctB.scale_pos (fun i ↦ ckksMul evk (ctW i) (ctX i))) ctB := by
  rfl

@[simp]
theorem encryptedLinearSvmCt_scale {n d : ℕ} (evk : CkksRelinKey n)
    (ctW ctX : Fin d → CkksCiphertext n) (ctB : CkksCiphertext n) :
    (encryptedLinearSvmCt evk ctW ctX ctB).scale = ctB.scale := by
  rw [encryptedLinearSvmCt_eq, ckksAdd_scale, ckksSum_scale]

/-- Encrypted decision-function ciphertext computed by Algorithm 1 (`alg:homomorphic_svm`,
`main.tex:675-679`) for either linear or polynomial SVM. -/
noncomputable def encryptedSvmDecisionCt {n d : ℕ} (evk : CkksRelinKey n)
    (ctW ctX : Fin d → CkksCiphertext n) (ctB : CkksCiphertext n) :
    SvmKernel → CkksCiphertext n
  | .linear => encryptedLinearSvmCt evk ctW ctX ctB
  | .poly deg => ckksPow evk (encryptedLinearSvmCt evk ctW ctX ctB) deg

@[simp]
theorem encryptedSvmDecisionCt_linear {n d : ℕ} (evk : CkksRelinKey n)
    (ctW ctX : Fin d → CkksCiphertext n) (ctB : CkksCiphertext n) :
    encryptedSvmDecisionCt evk ctW ctX ctB .linear = encryptedLinearSvmCt evk ctW ctX ctB := by
  rfl

@[simp]
theorem encryptedSvmDecisionCt_poly {n d : ℕ} (evk : CkksRelinKey n)
    (ctW ctX : Fin d → CkksCiphertext n) (ctB : CkksCiphertext n) (deg : ℕ) :
    encryptedSvmDecisionCt evk ctW ctX ctB (.poly deg) =
      ckksPow evk (encryptedLinearSvmCt evk ctW ctX ctB) deg := by
  rfl

/-- Algorithm 1 (`alg:homomorphic_svm`, `main.tex:663-692`): Homomorphic SVM Classification.
Evaluates the encrypted linear or polynomial decision function, decrypts slot `j₀` (real part)
with secret key `s`, and classifies as `1` (`≥ 0`) or `-1` (`< 0`). -/
noncomputable def homomorphicSvmAlgorithm {n d : ℕ} (hn : n ≠ 0) (evk : CkksRelinKey n)
    (ctW ctX : Fin d → CkksCiphertext n) (ctB : CkksCiphertext n)
    (s : Cslib.Negacyclic ℤ n) (j₀ : Fin n) (kernel : SvmKernel) : ℤ :=
  svmClassify (ckksDecryptReal hn (encryptedSvmDecisionCt evk ctW ctX ctB kernel) s j₀)

theorem homomorphicSvmAlgorithm_eq {n d : ℕ} (hn : n ≠ 0) (evk : CkksRelinKey n)
    (ctW ctX : Fin d → CkksCiphertext n) (ctB : CkksCiphertext n)
    (s : Cslib.Negacyclic ℤ n) (j₀ : Fin n) (kernel : SvmKernel) :
    homomorphicSvmAlgorithm hn evk ctW ctX ctB s j₀ kernel =
      svmClassify (ckksDecryptReal hn (encryptedSvmDecisionCt evk ctW ctX ctB kernel) s j₀) := by
  rfl

/-! ### Section 2.8 and Section 3.2–3.3 Primitives -/

/-- Example quadratic polynomial `p(x) = 5 x^2 + 3 x + 7` from §2.8 (`main.tex:273`). -/
noncomputable def examplePoly : Polynomial ℝ :=
  Polynomial.C 5 * Polynomial.X ^ 2 + Polynomial.C 3 * Polynomial.X + Polynomial.C 7

theorem examplePoly_eq :
    examplePoly =
      Polynomial.C 5 * Polynomial.X ^ 2 + Polynomial.C 3 * Polynomial.X + Polynomial.C 7 := by
  rfl

/-- Logistic (sigmoid) activation function `f(x) = 1 / (1 + e^{-x})` from §3.2.1
(`main.tex:330`), directly reusing Mathlib's `Real.sigmoid`. -/
noncomputable abbrev logisticFunction : ℝ → ℝ :=
  Real.sigmoid

/-- The 3×3 weight matrix `m₁` displayed in §3.2.3 (`main.tex:358`), whose `(i, j)` entry is
`w (j, i)` (row index written second in the paper's notation). -/
def paperWeightMatrix (w : Fin 3 → Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ w j i

@[simp]
theorem paperWeightMatrix_apply (w : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) :
    paperWeightMatrix w i j = w j i := by
  rfl

/-- The output vector `[y₁, y₂, y₃]` displayed in §3.2.3 (`main.tex:369, 374-376`), which takes
the dot product of `v₁ = [x₁, x₂, x₃]` with each row of `m₁` rather than each column. -/
def paperDisplayedVecMatrixProduct (v : Fin 3 → ℝ) (w : Fin 3 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i ↦ v 0 * w 0 i + v 1 * w 1 i + v 2 * w 2 i

theorem paperDisplayedVecMatrixProduct_apply (v : Fin 3 → ℝ) (w : Fin 3 → Fin 3 → ℝ) (i : Fin 3) :
    paperDisplayedVecMatrixProduct v w i = v 0 * w 0 i + v 1 * w 1 i + v 2 * w 2 i := by
  rfl

/-- Pearson chi-square GWAS test statistic `χ̃² = (1 / d) ∑_k (O_k - E_k)² / E_k` from §3.3.1
(`main.tex:399`). -/
noncomputable def chiSquareStat {n : ℕ} (d : ℝ) (observed expected : Fin n → ℝ) : ℝ :=
  (1 / d) * ∑ k : Fin n, (observed k - expected k) ^ 2 / expected k

theorem chiSquareStat_eq {n : ℕ} (d : ℝ) (observed expected : Fin n → ℝ) :
    chiSquareStat d observed expected =
      (1 / d) * ∑ k : Fin n, (observed k - expected k) ^ 2 / expected k := by
  rfl

end Papers.arxiv_2503_04652

end
