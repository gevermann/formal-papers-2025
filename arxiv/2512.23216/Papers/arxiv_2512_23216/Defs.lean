module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Partha Paul, Keshav Sinha, "Multiparty
   Authorization for Secure Data Storage in Cloud Environments using Improved Attribute-Based
   Encryption", arXiv:2512.23216, https://arxiv.org/abs/2512.23216. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Crypto.Protocols.SecretSharing.Defs
public import Cslib.Crypto.Protocols.SecretSharing.Shamir
public import CslibFrontier.Crypto.Computational.RSATrapdoor
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Shamir
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Lagrange
import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear
import CslibFrontier.Probability.Uniform
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for `arXiv:2512.23216`

Core definitions for the formalization of Partha Paul and Keshav Sinha,
*Multiparty Authorization for Secure Data Storage in Cloud Environments using Improved
Attribute-Based Encryption* (`arXiv:2512.23216`), built directly on canonical `Mathlib`,
`Cslib`, and `CslibFrontier` carriers (`Cslib.Crypto.Protocols.SecretSharing.Shamir`,
`Cslib.Crypto.Protocols.SecretSharing.AccessScheme`, `Cslib.Crypto.RSADesc`, and
`Lagrange.basis`).

## Main definitions

* **Section 3.1.1 (Eq. 1)**: `kmStep`, `kmSeed` — the KM pseudorandom generator recurrence.
* **Section 3.2 (Eqs. 2–8)**: `IsGroupAntiInvolution`, `fbscEnc`, `fileAuthKey` — group
  anti-involutions, the Functional-Based Stream Cipher (FBSC), and XOR file-authorization keys.
* **Section 3.3 & 3.4.3 (Eqs. 9–15, 25–29, Algorithm 2, Table 1)**: `parabolicPoly`,
  `parabolicShamirParams`, `parabolicScheme`, `parabolicAccessScheme`, `lagrangeBasisThree`,
  `lagrangeInterpolateThree`, `table1Poly` — degree-2 parabolic Shamir secret sharing over
  `ZMod p` (threshold `T_s = 3`) and explicit 3-point Lagrange interpolation.
* **Section 3.4 (Algorithm 3, Eqs. 21–24)**: `crtExponentP`, `crtExponentQ`, `crtPartialP`,
  `crtPartialQ`, `crtDecrypt` — CRT-accelerated RSA decryption over `Cslib.Crypto.RSADesc`.
* **Section 4.3 (Table 5)**: `userStorageProposed`, `userStorageDACMACS`, `serverStorageProposed`,
  `serverStorageDACMACS` — user and organization-server storage overhead expressions.
* **Section 4.4 (Theorems 1–3)**: `Role`, `roleShamirParams`, `multiUserAccessStructure`,
  `multiUserAccessScheme`, `TwoWayACLPolicy` — the per-consumer independent-parabola
  3-role secret-sharing repair (Organization Server, Owner, Consumer) and the two-way ACL
  authentication policy.
-/

public section

namespace Papers.arxiv_2512_23216

open Cslib.Crypto
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability Cslib.Probability.PMF
open scoped Polynomial

/-! ### Section 3.1.1: KM Pseudorandom Generator (Eq. 1) -/

/-- One step of the KM generator recurrence `Seed_{n+1} = (Seed_n * M * I) mod modulus`
(Section 3.1.1, Eq. 1). -/
def kmStep (modulus mFactor iFactor seed : ℕ) : ℕ :=
  (seed * mFactor * iFactor) % modulus

/-- The `k`-th seed produced by iterating `kmStep` from initial value `init`
(Section 3.1.1, Eq. 1). -/
def kmSeed (modulus mFactor iFactor init : ℕ) : ℕ → ℕ
  | 0 => init
  | k + 1 => kmStep modulus mFactor iFactor (kmSeed modulus mFactor iFactor init k)

/-- Evaluating `kmStep` computes `(seed * mFactor * iFactor) % modulus`. -/
theorem kmStep_eq (modulus mFactor iFactor seed : ℕ) :
    kmStep modulus mFactor iFactor seed = (seed * mFactor * iFactor) % modulus := by
  rw [kmStep]

/-- `kmSeed` at step `0` returns the initial seed. -/
@[simp]
theorem kmSeed_zero (modulus mFactor iFactor init : ℕ) :
    kmSeed modulus mFactor iFactor init 0 = init := by
  rw [kmSeed]

/-- `kmSeed` satisfies the one-step KM recurrence. -/
@[simp]
theorem kmSeed_succ (modulus mFactor iFactor init k : ℕ) :
    kmSeed modulus mFactor iFactor init (k + 1) =
      kmStep modulus mFactor iFactor (kmSeed modulus mFactor iFactor init k) := by
  rw [kmSeed]

/-! ### Section 3.2: Involutory Functional-Based Stream Cipher (Eqs. 2–8) -/

/-- A function on a group `G` that is both involutory (`f (f x) = x`) and anti-homomorphic
(`f (a * b) = f b * f a`), as described in Section 3.2 (Eqs. 2–3). -/
def IsGroupAntiInvolution {G : Type*} [Group G] (f : G → G) : Prop :=
  Function.Involutive f ∧ ∀ a b : G, f (a * b) = f b * f a

/-- Characterization of `IsGroupAntiInvolution` by its two defining laws. -/
theorem isGroupAntiInvolution_iff {G : Type*} [Group G] (f : G → G) :
    IsGroupAntiInvolution f ↔ Function.Involutive f ∧ ∀ a b : G, f (a * b) = f b * f a :=
  Iff.rfl

/-- The Functional-Based Stream Cipher (FBSC) encryption/decryption map
`f(x) = (pkSK - x^(1/r))^r` (Section 3.2, Eqs. 6–7). -/
noncomputable def fbscEnc (pkSK r x : ℝ) : ℝ :=
  (pkSK - x ^ (1 / r)) ^ r

/-- Evaluative formula for `fbscEnc`. -/
theorem fbscEnc_eq (pkSK r x : ℝ) :
    fbscEnc pkSK r x = (pkSK - x ^ (1 / r)) ^ r := by
  rw [fbscEnc]

/-- File-authorization XOR key `FK_i = a_i ⊕ x_i` binding secret key `secretKey` to file name
`fileName` (Section 3.2, Eq. 8). -/
def fileAuthKey {w : ℕ} (secretKey fileName : BitVec w) : BitVec w :=
  secretKey ^^^ fileName

/-- Evaluative formula for `fileAuthKey`. -/
theorem fileAuthKey_eq {w : ℕ} (secretKey fileName : BitVec w) :
    fileAuthKey secretKey fileName = secretKey ^^^ fileName := by
  rw [fileAuthKey]

/-! ### Section 3.3 & 3.4.3: Parabolic Shamir Secret Sharing and Lagrange Interpolation -/

/-- Parabolic key-sharing polynomial `G(X) = a₀ + a₁ X + a₂ X²` (Section 3.3.1 Eq. 10 and
Section 3.3.2 Eq. 13). -/
noncomputable def parabolicPoly {F : Type*} [CommSemiring F] (a₀ a₁ a₂ : F) : Polynomial F :=
  Polynomial.C a₀ + Polynomial.C a₁ * Polynomial.X + Polynomial.C a₂ * Polynomial.X ^ 2

/-- Algebraic expansion of `parabolicPoly`. -/
theorem parabolicPoly_eq {F : Type*} [CommSemiring F] (a₀ a₁ a₂ : F) :
    parabolicPoly a₀ a₁ a₂ =
      Polynomial.C a₀ + Polynomial.C a₁ * Polynomial.X + Polynomial.C a₂ * Polynomial.X ^ 2 := by
  rw [parabolicPoly]

/-- Evaluating `parabolicPoly a₀ a₁ a₂` at `x` yields `a₀ + a₁ * x + a₂ * x ^ 2`. -/
@[simp]
theorem parabolicPoly_eval {F : Type*} [CommSemiring F] (a₀ a₁ a₂ x : F) :
    (parabolicPoly a₀ a₁ a₂).eval x = a₀ + a₁ * x + a₂ * x ^ 2 := by
  simp only [parabolicPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_pow]

/-- The degree-0 coefficient of `parabolicPoly a₀ a₁ a₂` is the secret `a₀`. -/
@[simp]
theorem parabolicPoly_coeff_zero {F : Type*} [CommSemiring F] (a₀ a₁ a₂ : F) :
    (parabolicPoly a₀ a₁ a₂).coeff 0 = a₀ := by
  simp only [Polynomial.coeff_zero_eq_eval_zero, parabolicPoly_eval, mul_zero,
    zero_pow (by decide : 2 ≠ 0), add_zero]

/-- The constant coefficient of `parabolicPoly a₀ a₁ a₂` is the secret `a₀`. -/
theorem parabolicPoly_constantCoeff {F : Type*} [CommSemiring F] (a₀ a₁ a₂ : F) :
    (parabolicPoly a₀ a₁ a₂).constantCoeff = a₀ := by
  rw [Polynomial.constantCoeff_apply, parabolicPoly_coeff_zero]

/-- Degree-2 parabolic Shamir parameters over `ZMod p` for `numUsers` privileged users with
nonzero evaluation points `X = 1, 2, ..., numUsers` and threshold `T_s = 3` (`threshold = 2` in
`Cslib.Crypto.Protocols.SecretSharing.Shamir.Params`; Algorithm 2 and Eq. 10). -/
@[expose]
def parabolicShamirParams {p : ℕ} [Fact p.Prime] (numUsers : ℕ)
    (hmin : 3 ≤ numUsers) (hlt : numUsers < p) :
    Shamir.Params (ZMod p) (Fin numUsers) where
  threshold := 2
  threshold_lt_card := by
    rw [Fintype.card_fin]
    omega
  point i := ((i.val + 1 : ℕ) : ZMod p)
  point_injective := by
    intro i j hij
    have hi : i.val + 1 < p := by omega
    have hj : j.val + 1 < p := by omega
    have hval := congrArg ZMod.val hij
    rw [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at hval
    exact Fin.ext (by omega)
  point_nonzero := by
    intro i hzero
    have hi : i.val + 1 < p := by omega
    have hval := congrArg ZMod.val hzero
    rw [ZMod.val_natCast_of_lt hi, ZMod.val_zero] at hval
    omega

/-- Evaluation point assigned to party `i` in `parabolicShamirParams`. -/
@[simp]
theorem parabolicShamirParams_point {p : ℕ} [Fact p.Prime] (numUsers : ℕ)
    (hmin : 3 ≤ numUsers) (hlt : numUsers < p) (i : Fin numUsers) :
    (parabolicShamirParams (p := p) numUsers hmin hlt).point i = ((i.val + 1 : ℕ) : ZMod p) := by
  rw [parabolicShamirParams]

/-- Threshold parameter of `parabolicShamirParams` (`2`, corresponding to `T_s = 3` points). -/
@[simp]
theorem parabolicShamirParams_threshold {p : ℕ} [Fact p.Prime] (numUsers : ℕ)
    (hmin : 3 ≤ numUsers) (hlt : numUsers < p) :
    (parabolicShamirParams (p := p) numUsers hmin hlt).threshold = 2 := by
  rw [parabolicShamirParams]

/-- The canonical `(3, numUsers)` parabolic Shamir secret-sharing scheme over `ZMod p`, instantiated
directly via `Cslib.Crypto.Protocols.SecretSharing.Shamir.scheme` (Section 3.3.1, Eq. 10). -/
noncomputable def parabolicScheme {p : ℕ} [Fact p.Prime] (numUsers : ℕ)
    (hmin : 3 ≤ numUsers) (hlt : numUsers < p) :
    Scheme (ZMod p) (Shamir.Randomness (parabolicShamirParams (p := p) numUsers hmin hlt))
      (Fin numUsers) (ZMod p) :=
  Shamir.scheme (parabolicShamirParams (p := p) numUsers hmin hlt)

/-- The canonical `(3, numUsers)` parabolic Shamir `AccessScheme` over `ZMod p`, instantiated
directly via `Cslib.Crypto.Protocols.SecretSharing.shamirUniformAccessScheme`. -/
noncomputable def parabolicAccessScheme {p : ℕ} [Fact p.Prime] (numUsers : ℕ)
    (hmin : 3 ≤ numUsers) (hlt : numUsers < p) :
    AccessScheme (ZMod p) (Shamir.Randomness (parabolicShamirParams (p := p) numUsers hmin hlt))
      (Fin numUsers) (fun _ => ZMod p) :=
  shamirUniformAccessScheme (parabolicShamirParams (p := p) numUsers hmin hlt)

/-- `parabolicAccessScheme` equals `shamirUniformAccessScheme` on `parabolicShamirParams`. -/
theorem parabolicAccessScheme_eq {p : ℕ} [Fact p.Prime] (numUsers : ℕ)
    (hmin : 3 ≤ numUsers) (hlt : numUsers < p) :
    parabolicAccessScheme (p := p) numUsers hmin hlt =
      shamirUniformAccessScheme (parabolicShamirParams (p := p) numUsers hmin hlt) := by
  rw [parabolicAccessScheme]

/-- Share evaluation of `parabolicScheme` coincides with `Shamir.share`. -/
theorem parabolicScheme_share_eq {p : ℕ} [Fact p.Prime] (numUsers : ℕ)
    (hmin : 3 ≤ numUsers) (hlt : numUsers < p)
    (coeffs : Fin 2 → ZMod p)
    (secret : ZMod p) (i : Fin numUsers) :
    (parabolicScheme (p := p) numUsers hmin hlt).share coeffs secret i =
      Shamir.share (parabolicShamirParams (p := p) numUsers hmin hlt) coeffs secret i := by
  rw [parabolicScheme]
  rfl

/-- Share evaluation of `parabolicAccessScheme` coincides with `Shamir.share`. -/
theorem parabolicAccessScheme_share_eq {p : ℕ} [Fact p.Prime] (numUsers : ℕ)
    (hmin : 3 ≤ numUsers) (hlt : numUsers < p)
    (coeffs : Fin 2 → ZMod p)
    (secret : ZMod p) (i : Fin numUsers) :
    (parabolicAccessScheme (p := p) numUsers hmin hlt).share coeffs secret i =
      Shamir.share (parabolicShamirParams (p := p) numUsers hmin hlt) coeffs secret i := by
  rw [parabolicAccessScheme]
  rfl

/-- Uniform tail randomness belongs to the allowed source class of `parabolicAccessScheme`. -/
theorem parabolicAccessScheme_sources_mem {p : ℕ} [Fact p.Prime] (numUsers : ℕ)
    (hmin : 3 ≤ numUsers) (hlt : numUsers < p) :
    uniformOfFintype (Shamir.Randomness (parabolicShamirParams (p := p) numUsers hmin hlt)) ∈
      (parabolicAccessScheme (p := p) numUsers hmin hlt).sources := by
  rw [parabolicAccessScheme]
  exact Set.mem_singleton _

/-- Authorization predicate of `parabolicScheme`: a coalition is authorized iff it has at least
`3` distinct shares. -/
theorem parabolicScheme_authorized_iff {p : ℕ} [Fact p.Prime] (numUsers : ℕ)
    (hmin : 3 ≤ numUsers) (hlt : numUsers < p) (s : Finset (Fin numUsers)) :
    (parabolicScheme (p := p) numUsers hmin hlt).authorized s ↔ 3 ≤ s.card := by
  rw [parabolicScheme, Shamir.scheme_authorized_iff, parabolicShamirParams_threshold]

/-- Authorization predicate of `parabolicAccessScheme`: a coalition is authorized iff it has at
least `3` distinct shares. -/
theorem parabolicAccessScheme_authorized_iff {p : ℕ} [Fact p.Prime] (numUsers : ℕ)
    (hmin : 3 ≤ numUsers) (hlt : numUsers < p) (s : Finset (Fin numUsers)) :
    (parabolicAccessScheme (p := p) numUsers hmin hlt).access.authorized s ↔ 3 ≤ s.card := by
  rw [parabolicAccessScheme, shamirUniformAccessScheme_access,
    shamirAccessStructure_authorized_iff]
  change (Shamir.scheme (parabolicShamirParams (p := p) numUsers hmin hlt)).authorized s ↔
    3 ≤ s.card
  simpa only [parabolicShamirParams_threshold] using
    Shamir.scheme_authorized_iff (parabolicShamirParams (p := p) numUsers hmin hlt) s

/-- Explicit 3-point Lagrange basis polynomials `l₀, l₁, l₂` from Section 3.4.3 (Eqs. 26–28). -/
noncomputable def lagrangeBasisThree {F : Type*} [Field F] (x₀ x₁ x₂ : F) :
    Fin 3 → Polynomial F
  | ⟨0, _⟩ =>
      Polynomial.C ((x₀ - x₁)⁻¹ * (x₀ - x₂)⁻¹) *
        ((Polynomial.X - Polynomial.C x₁) * (Polynomial.X - Polynomial.C x₂))
  | ⟨1, _⟩ =>
      Polynomial.C ((x₁ - x₀)⁻¹ * (x₁ - x₂)⁻¹) *
        ((Polynomial.X - Polynomial.C x₀) * (Polynomial.X - Polynomial.C x₂))
  | ⟨2, _⟩ =>
      Polynomial.C ((x₂ - x₀)⁻¹ * (x₂ - x₁)⁻¹) *
        ((Polynomial.X - Polynomial.C x₀) * (Polynomial.X - Polynomial.C x₁))

/-- Explicit formula for `lagrangeBasisThree` at index `0`. -/
theorem lagrangeBasisThree_zero {F : Type*} [Field F] (x₀ x₁ x₂ : F) :
    lagrangeBasisThree x₀ x₁ x₂ 0 =
      Polynomial.C ((x₀ - x₁)⁻¹ * (x₀ - x₂)⁻¹) *
        ((Polynomial.X - Polynomial.C x₁) * (Polynomial.X - Polynomial.C x₂)) := by
  simp only [lagrangeBasisThree]

/-- Explicit formula for `lagrangeBasisThree` at index `1`. -/
theorem lagrangeBasisThree_one {F : Type*} [Field F] (x₀ x₁ x₂ : F) :
    lagrangeBasisThree x₀ x₁ x₂ 1 =
      Polynomial.C ((x₁ - x₀)⁻¹ * (x₁ - x₂)⁻¹) *
        ((Polynomial.X - Polynomial.C x₀) * (Polynomial.X - Polynomial.C x₂)) := by
  simp only [lagrangeBasisThree]

/-- Explicit formula for `lagrangeBasisThree` at index `2`. -/
theorem lagrangeBasisThree_two {F : Type*} [Field F] (x₀ x₁ x₂ : F) :
    lagrangeBasisThree x₀ x₁ x₂ 2 =
      Polynomial.C ((x₂ - x₀)⁻¹ * (x₂ - x₁)⁻¹) *
        ((Polynomial.X - Polynomial.C x₀) * (Polynomial.X - Polynomial.C x₁)) := by
  simp only [lagrangeBasisThree]

/-- Evaluating `lagrangeBasisThree` at `0` (index `0`, Eq. 26). -/
theorem lagrangeBasisThree_zero_eval {F : Type*} [Field F] (x₀ x₁ x₂ x : F) :
    (lagrangeBasisThree x₀ x₁ x₂ 0).eval x = ((x - x₁) / (x₀ - x₁)) * ((x - x₂) / (x₀ - x₂)) := by
  simp only [lagrangeBasisThree, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_X, div_eq_mul_inv]
  ring

/-- Evaluating `lagrangeBasisThree` at `1` (index `1`, Eq. 27). -/
theorem lagrangeBasisThree_one_eval {F : Type*} [Field F] (x₀ x₁ x₂ x : F) :
    (lagrangeBasisThree x₀ x₁ x₂ 1).eval x = ((x - x₀) / (x₁ - x₀)) * ((x - x₂) / (x₁ - x₂)) := by
  simp only [lagrangeBasisThree, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_X, div_eq_mul_inv]
  ring

/-- Evaluating `lagrangeBasisThree` at `2` (index `2`, Eq. 28). -/
theorem lagrangeBasisThree_two_eval {F : Type*} [Field F] (x₀ x₁ x₂ x : F) :
    (lagrangeBasisThree x₀ x₁ x₂ 2).eval x = ((x - x₀) / (x₂ - x₀)) * ((x - x₁) / (x₂ - x₁)) := by
  simp only [lagrangeBasisThree, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_X, div_eq_mul_inv]
  ring

/-- Explicit 3-point Lagrange interpolating polynomial `∑_{j=0}^2 y_j · l_j(x)`
(Section 3.4.3, Eq. 29). -/
noncomputable def lagrangeInterpolateThree {F : Type*} [Field F] (x₀ x₁ x₂ y₀ y₁ y₂ : F) :
    Polynomial F :=
  Polynomial.C y₀ * lagrangeBasisThree x₀ x₁ x₂ 0 +
    Polynomial.C y₁ * lagrangeBasisThree x₀ x₁ x₂ 1 +
    Polynomial.C y₂ * lagrangeBasisThree x₀ x₁ x₂ 2

/-- Algebraic expansion of `lagrangeInterpolateThree`. -/
theorem lagrangeInterpolateThree_eq {F : Type*} [Field F] (x₀ x₁ x₂ y₀ y₁ y₂ : F) :
    lagrangeInterpolateThree x₀ x₁ x₂ y₀ y₁ y₂ =
      Polynomial.C y₀ * lagrangeBasisThree x₀ x₁ x₂ 0 +
        Polynomial.C y₁ * lagrangeBasisThree x₀ x₁ x₂ 1 +
        Polynomial.C y₂ * lagrangeBasisThree x₀ x₁ x₂ 2 := by
  rw [lagrangeInterpolateThree]

/-- Evaluative expansion of `lagrangeInterpolateThree`. -/
theorem lagrangeInterpolateThree_eval {F : Type*} [Field F] (x₀ x₁ x₂ y₀ y₁ y₂ x : F) :
    (lagrangeInterpolateThree x₀ x₁ x₂ y₀ y₁ y₂).eval x =
      y₀ * (lagrangeBasisThree x₀ x₁ x₂ 0).eval x +
        y₁ * (lagrangeBasisThree x₀ x₁ x₂ 1).eval x +
        y₂ * (lagrangeBasisThree x₀ x₁ x₂ 2).eval x := by
  simp only [lagrangeInterpolateThree, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]

/-- The paper's worked parabolic example `F(X) = 94 X² + 166 X + 1234`
(Section 3.3.2, Eqs. 14–15, Table 1). -/
noncomputable def table1Poly {F : Type*} [CommSemiring F] : Polynomial F :=
  parabolicPoly 1234 166 94

/-- Algebraic expansion of `table1Poly`. -/
theorem table1Poly_eq {F : Type*} [CommSemiring F] :
    table1Poly (F := F) = parabolicPoly 1234 166 94 := by
  rw [table1Poly]

/-- Evaluating `table1Poly` at `x` gives `1234 + 166 * x + 94 * x ^ 2`. -/
@[simp]
theorem table1Poly_eval {F : Type*} [CommSemiring F] (x : F) :
    (table1Poly (F := F)).eval x = 1234 + 166 * x + 94 * x ^ 2 :=
  parabolicPoly_eval 1234 166 94 x

/-! ### Section 3.4: Improved CRT-RSA Decryption (Algorithm 3, Eqs. 21–24) -/

/-- Reduced CRT decryption exponent `D_p = d mod (p - 1)` (Section 3.4.2, Eq. 21). -/
def crtExponentP (desc : RSADesc) : ℕ :=
  desc.d % (desc.p - 1)

/-- Reduced CRT decryption exponent `D_q = d mod (q - 1)` (Section 3.4.2, Eq. 21). -/
def crtExponentQ (desc : RSADesc) : ℕ :=
  desc.d % (desc.q - 1)

/-- Partial CRT decryption modulo `p`: `X_p = c^{D_p} mod p` (Section 3.4.2, Eq. 22). -/
def crtPartialP (desc : RSADesc) (c : ℕ) : ℕ :=
  c ^ crtExponentP desc % desc.p

/-- Partial CRT decryption modulo `q`: `X_q = c^{D_q} mod q` (Section 3.4.2, Eq. 22). -/
def crtPartialQ (desc : RSADesc) (c : ℕ) : ℕ :=
  c ^ crtExponentQ desc % desc.q

/-- CRT-accelerated RSA decryption combining `X_p` and `X_q` via Eq. (23):
`M = (X_p · q · q⁻¹_p + X_q · p · p⁻¹_q) mod (p · q)`, where `q⁻¹_p` and `p⁻¹_q` are the modular
multiplicative inverses of `q mod p` and `p mod q` respectively. -/
def crtDecrypt (desc : RSADesc) (c : ℕ) : ℕ :=
  let qInv : ℕ := ((desc.q : ZMod desc.p)⁻¹).val
  let pInv : ℕ := ((desc.p : ZMod desc.q)⁻¹).val
  (crtPartialP desc c * desc.q * qInv + crtPartialQ desc c * desc.p * pInv) % desc.modulus

/-- Evaluative formula for `crtExponentP`. -/
theorem crtExponentP_eq (desc : RSADesc) : crtExponentP desc = desc.d % (desc.p - 1) := by
  rw [crtExponentP]

/-- Evaluative formula for `crtExponentQ`. -/
theorem crtExponentQ_eq (desc : RSADesc) : crtExponentQ desc = desc.d % (desc.q - 1) := by
  rw [crtExponentQ]

/-- Evaluative formula for `crtPartialP`. -/
theorem crtPartialP_eq (desc : RSADesc) (c : ℕ) :
    crtPartialP desc c = c ^ crtExponentP desc % desc.p := by
  rw [crtPartialP]

/-- Evaluative formula for `crtPartialQ`. -/
theorem crtPartialQ_eq (desc : RSADesc) (c : ℕ) :
    crtPartialQ desc c = c ^ crtExponentQ desc % desc.q := by
  rw [crtPartialQ]

/-- Evaluative formula for `crtDecrypt`. -/
theorem crtDecrypt_eq (desc : RSADesc) (c : ℕ) :
    crtDecrypt desc c =
      (crtPartialP desc c * desc.q * ((desc.q : ZMod desc.p)⁻¹).val +
        crtPartialQ desc c * desc.p * ((desc.p : ZMod desc.q)⁻¹).val) % desc.modulus := by
  rw [crtDecrypt]

/-! ### Section 4.3: Storage Overhead Comparison (Table 5) -/

/-- Proposed scheme storage overhead on the user side: `(m + 1) * |P_i|` (Table 5). -/
def userStorageProposed (m pSize : ℕ) : ℕ :=
  (m + 1) * pSize

/-- Yang's DAC-MACS storage overhead on the user side: `(m_AA + 3) * |P_i|` (Table 5). -/
def userStorageDACMACS (mAA pSize : ℕ) : ℕ :=
  (mAA + 3) * pSize

/-- Proposed scheme storage overhead on the organization server: `(K_c + 1) * |P_i|` (Table 5). -/
def serverStorageProposed (kC pSize : ℕ) : ℕ :=
  (kC + 1) * pSize

/-- Yang's DAC-MACS storage overhead on the organization server: `(3 * K_c + 3) * |P_i|`
(Table 5). -/
def serverStorageDACMACS (kC pSize : ℕ) : ℕ :=
  (3 * kC + 3) * pSize

/-- Evaluative formula for `userStorageProposed`. -/
theorem userStorageProposed_eq (m pSize : ℕ) : userStorageProposed m pSize = (m + 1) * pSize := by
  rw [userStorageProposed]

/-- Evaluative formula for `userStorageDACMACS`. -/
theorem userStorageDACMACS_eq (mAA pSize : ℕ) :
    userStorageDACMACS mAA pSize = (mAA + 3) * pSize := by
  rw [userStorageDACMACS]

/-- Evaluative formula for `serverStorageProposed`. -/
theorem serverStorageProposed_eq (kC pSize : ℕ) :
    serverStorageProposed kC pSize = (kC + 1) * pSize := by
  rw [serverStorageProposed]

/-- Evaluative formula for `serverStorageDACMACS`. -/
theorem serverStorageDACMACS_eq (kC pSize : ℕ) :
    serverStorageDACMACS kC pSize = (3 * kC + 3) * pSize := by
  rw [serverStorageDACMACS]

/-! ### Section 4.4: Three-Role Per-Consumer Independent-Parabola Scheme and Two-Way ACL -/

/-- The three multiparty authorization roles required for key reconstruction (Section 3.4.3 and
Section 4.4): Organization Server Point, Data Owner Point, and Receiver (Consumer) Point. -/
inductive Role : Type
  /-- Organization Server authorization point. -/
  | orgServer
  /-- Data Owner authorization point. -/
  | owner
  /-- Data Receiver / Consumer authorization point. -/
  | consumer
  deriving DecidableEq

/-- Canonical equivalence between `Role` and `Fin 3`. -/
def roleEquivFin3 : Role ≃ Fin 3 where
  toFun
    | .orgServer => 0
    | .owner => 1
    | .consumer => 2
  invFun
    | ⟨0, _⟩ => .orgServer
    | ⟨1, _⟩ => .owner
    | ⟨2, _⟩ => .consumer
  left_inv r := by cases r <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype Role :=
  Fintype.ofEquiv (Fin 3) roleEquivFin3.symm

/-- `Role` has cardinality `3`. -/
@[simp]
theorem card_role : Fintype.card Role = 3 := by
  rw [Fintype.card_congr roleEquivFin3, Fintype.card_fin]

/-- Shamir parameters for one consumer's 3-role parabola over `ZMod p` (`3 < p`), assigning
nonzero distinct points `1, 2, 3 : ZMod p` to `.orgServer`, `.owner`, `.consumer`. -/
@[expose]
def roleShamirParams {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) :
    Shamir.Params (ZMod p) Role where
  threshold := 2
  threshold_lt_card := by simp
  point r := (((roleEquivFin3 r).val + 1 : ℕ) : ZMod p)
  point_injective := by
    intro a b hab
    have ha : (roleEquivFin3 a).val + 1 < p := by omega
    have hb : (roleEquivFin3 b).val + 1 < p := by omega
    have hval := congrArg ZMod.val hab
    rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hval
    exact roleEquivFin3.injective (Fin.ext (by omega))
  point_nonzero := by
    intro r hr
    have hrlt : (roleEquivFin3 r).val + 1 < p := by omega
    have hval := congrArg ZMod.val hr
    rw [ZMod.val_natCast_of_lt hrlt, ZMod.val_zero] at hval
    omega

/-- Threshold parameter of `roleShamirParams` is `2`. -/
@[simp]
theorem roleShamirParams_threshold {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) :
    (roleShamirParams (p := p) hp3).threshold = 2 := by
  rw [roleShamirParams]

/-- Access structure for the per-consumer independent-parabola scheme: a coalition `s` of
`(User × Role)` share-holders is authorized iff there is at least one user `u` for whom `s`
contains all three role shares `(u, .orgServer)`, `(u, .owner)`, and `(u, .consumer)`. -/
def multiUserAccessStructure (User : Type*) : AccessStructure (User × Role) where
  authorized s :=
    ∃ u : User, (u, Role.orgServer) ∈ s ∧ (u, Role.owner) ∈ s ∧ (u, Role.consumer) ∈ s
  mono _ _ hst := fun ⟨u, h1, h2, h3⟩ => ⟨u, hst h1, hst h2, hst h3⟩

/-- Characterization of authorized coalitions in `multiUserAccessStructure`. -/
theorem multiUserAccessStructure_authorized_iff {User : Type*} (s : Finset (User × Role)) :
    (multiUserAccessStructure User).authorized s ↔
      ∃ u : User, (u, Role.orgServer) ∈ s ∧ (u, Role.owner) ∈ s ∧ (u, Role.consumer) ∈ s :=
  Iff.rfl

private def roleFiber {User : Type*} [DecidableEq User] (s : Finset (User × Role)) (u : User) :
    Finset Role :=
  Finset.univ.filter fun r => (u, r) ∈ s

private theorem mem_roleFiber_iff {User : Type*} [DecidableEq User]
    (s : Finset (User × Role)) (u : User) (r : Role) :
    r ∈ roleFiber s u ↔ (u, r) ∈ s := by
  simp [roleFiber]

private theorem roleFiber_card_le_two_of_not_authorized {User : Type*} [DecidableEq User]
    {s : Finset (User × Role)} (hs : ¬ (multiUserAccessStructure User).authorized s) (u : User) :
    (roleFiber s u).card ≤ 2 := by
  by_contra hgt
  have hge : 3 ≤ (roleFiber s u).card := by omega
  have heq : roleFiber s u = Finset.univ :=
    Finset.eq_univ_of_card (roleFiber s u)
      (le_antisymm (Finset.card_le_univ _) (by simpa using hge))
  apply hs
  refine ⟨u, ?_, ?_, ?_⟩ <;>
    exact (mem_roleFiber_iff s u _).mp (heq ▸ Finset.mem_univ _)

/-- Per-consumer independent-parabola sharing map: each user `u` gets an independent degree-2
parabola with random tail `coeffs u : Fin 2 → ZMod p` sharing the common secret `secret`. -/
noncomputable def multiUserShare {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) {User : Type*}
    (coeffs : User → Shamir.Randomness (roleShamirParams (p := p) hp3))
    (secret : ZMod p) (party : User × Role) : ZMod p :=
  Shamir.share (roleShamirParams (p := p) hp3) (coeffs party.1) secret party.2

/-- Evaluative formula for `multiUserShare`. -/
theorem multiUserShare_eq {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) {User : Type*}
    (coeffs : User → Shamir.Randomness (roleShamirParams (p := p) hp3))
    (secret : ZMod p) (u : User) (r : Role) :
    multiUserShare hp3 coeffs secret (u, r) =
      Shamir.share (roleShamirParams (p := p) hp3) (coeffs u) secret r := by
  rw [multiUserShare]

/-- Per-consumer independent-parabola reconstruction: if coalition `s` contains all 3 role shares
for some user `u`, apply 3-point Shamir Lagrange reconstruction to `u`'s three shares. -/
noncomputable def multiUserReconstruct {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) {User : Type*}
    (s : Finset (User × Role)) (v : s → ZMod p) : ZMod p := by
  classical
  exact if h : (multiUserAccessStructure User).authorized s then
    let u := h.choose
    have hu := h.choose_spec
    Shamir.reconstruct (roleShamirParams (p := p) hp3) Finset.univ fun r =>
      v ⟨(u, r.1), by
        cases hrole : r.1
        · exact hu.1
        · exact hu.2.1
        · exact hu.2.2⟩
  else 0

private noncomputable def multiUserShareZeroHom {p : ℕ} [Fact p.Prime] (hp3 : 3 < p)
    {User : Type*} (s : Finset (User × Role)) :
    (User → Shamir.Randomness (roleShamirParams (p := p) hp3)) →+ (s → ZMod p) where
  toFun coeffs i := multiUserShare hp3 coeffs 0 i.1
  map_zero' := by
    ext i
    exact Shamir.share_zero (roleShamirParams (p := p) hp3) i.1.2
  map_add' c₁ c₂ := by
    ext i
    simpa [multiUserShare] using
      Shamir.share_add (roleShamirParams (p := p) hp3) (c₁ i.1.1) (c₂ i.1.1) 0 0 i.1.2

private theorem multiUserShareZeroHom_surjective {p : ℕ} [Fact p.Prime] (hp3 : 3 < p)
    {User : Type*} {s : Finset (User × Role)}
    (hs : ¬ (multiUserAccessStructure User).authorized s) :
    Function.Surjective (multiUserShareZeroHom hp3 s) := by
  classical
  intro σ
  refine ⟨fun u => Shamir.interpCoeffs (roleShamirParams (p := p) hp3) (roleFiber s u)
    (roleFiber_card_le_two_of_not_authorized hs u) 0
    (fun r => σ ⟨(u, r.1), (mem_roleFiber_iff s u r.1).mp r.2⟩), ?_⟩
  ext ⟨⟨u, r⟩, hmem⟩
  have hr : r ∈ roleFiber s u := (mem_roleFiber_iff s u r).mpr hmem
  exact Shamir.share_interpCoeffs (roleShamirParams (p := p) hp3) (roleFiber s u)
    (roleFiber_card_le_two_of_not_authorized hs u) 0
    (fun r' => σ ⟨(u, r'.1), (mem_roleFiber_iff s u r'.1).mp r'.2⟩) ⟨r, hr⟩

/-- Marginal uniformity of any unauthorized coalition view under uniform independent per-consumer
parabola randomness. -/
theorem multiUser_viewDist_uniform {p : ℕ} [Fact p.Prime] (hp3 : 3 < p)
    {User : Type*} [Fintype User] [DecidableEq User]
    {s : Finset (User × Role)} (hs : ¬ (multiUserAccessStructure User).authorized s)
    (secret : ZMod p) :
    AccessStructure.viewDistOf
        (uniformOfFintype (User → Shamir.Randomness (roleShamirParams (p := p) hp3)))
        (multiUserShare hp3) s secret =
      uniformOfFintype (s → ZMod p) := by
  have hshift :
      (fun coeffs (i : s) => multiUserShare hp3 coeffs secret i.1) =
        (Equiv.addLeft (fun _ : s => secret)) ∘ multiUserShareZeroHom hp3 s := by
    ext coeffs i
    simpa [multiUserShareZeroHom, multiUserShare] using
      Shamir.share_add (roleShamirParams (p := p) hp3) 0 (coeffs i.1.1) secret 0 i.1.2
  change (uniformOfFintype _).map
      (fun coeffs (i : s) => multiUserShare hp3 coeffs secret i.1) = _
  rw [hshift, ← PMF.map_comp,
    Cslib.Probability.PMF.uniformOfFintype_map_addHom (multiUserShareZeroHom hp3 s)
      (multiUserShareZeroHom_surjective hp3 hs),
    PMF.uniformOfFintype_map_equiv]

/-- The per-consumer independent-parabola multiparty secret-sharing scheme as a canonical
`Cslib.Crypto.Protocols.SecretSharing.AccessScheme` over `ZMod p` (`3 < p`), repairing the
single-parabola collusion and owner-compromise attacks for Theorems 2–3. -/
noncomputable def multiUserAccessScheme {p : ℕ} [Fact p.Prime] (hp3 : 3 < p)
    (User : Type*) [Fintype User] [DecidableEq User] :
    AccessScheme (ZMod p) (User → Shamir.Randomness (roleShamirParams (p := p) hp3))
      (User × Role) (fun _ => ZMod p) where
  access := multiUserAccessStructure User
  sources := SourceClass.singleton
    (uniformOfFintype (User → Shamir.Randomness (roleShamirParams (p := p) hp3)))
  share := multiUserShare hp3
  reconstruct := multiUserReconstruct hp3
  correct coeffs secret s hs := by
    classical
    simp only [multiUserReconstruct, hs, ↓reduceDIte]
    exact (Shamir.scheme (roleShamirParams (p := p) hp3)).correct (coeffs hs.choose) secret
      Finset.univ (Shamir.authorized_univ (roleShamirParams (p := p) hp3))
  view_indist P hP s hs secret₀ secret₁ := by
    rw [Set.mem_singleton_iff.mp hP, multiUser_viewDist_uniform hp3 hs secret₀,
      multiUser_viewDist_uniform hp3 hs secret₁]

/-- Access structure of `multiUserAccessScheme`. -/
@[simp]
theorem multiUserAccessScheme_access {p : ℕ} [Fact p.Prime] (hp3 : 3 < p)
    (User : Type*) [Fintype User] [DecidableEq User] :
    (multiUserAccessScheme (p := p) hp3 User).access = multiUserAccessStructure User := by
  rw [multiUserAccessScheme]

/-- Uniform randomness source of `multiUserAccessScheme`. -/
theorem multiUserAccessScheme_sources_mem {p : ℕ} [Fact p.Prime] (hp3 : 3 < p)
    (User : Type*) [Fintype User] [DecidableEq User] :
    uniformOfFintype (User → Shamir.Randomness (roleShamirParams (p := p) hp3)) ∈
      (multiUserAccessScheme (p := p) hp3 User).sources := by
  rw [multiUserAccessScheme]
  exact Set.mem_singleton _

/-- Share evaluation of `multiUserAccessScheme` equals `multiUserShare`. -/
theorem multiUserAccessScheme_share_eq {p : ℕ} [Fact p.Prime] (hp3 : 3 < p)
    (User : Type*) [Fintype User] [DecidableEq User]
    (coeffs : User → Shamir.Randomness (roleShamirParams (p := p) hp3))
    (secret : ZMod p) (party : User × Role) :
    (multiUserAccessScheme (p := p) hp3 User).share coeffs secret party =
      multiUserShare hp3 coeffs secret party := by
  rw [multiUserAccessScheme]

/-- View distribution of `multiUserAccessScheme` under uniform randomness is uniform for every
unauthorized coalition. -/
theorem multiUserAccessScheme_viewDist_eq {p : ℕ} [Fact p.Prime] (hp3 : 3 < p)
    (User : Type*) [Fintype User] [DecidableEq User] {s : Finset (User × Role)}
    (hs : ¬ (multiUserAccessScheme (p := p) hp3 User).access.authorized s) (secret : ZMod p) :
    (multiUserAccessScheme (p := p) hp3 User).viewDist
        (uniformOfFintype (User → Shamir.Randomness (roleShamirParams (p := p) hp3))) s secret =
      uniformOfFintype (s → ZMod p) := by
  rw [AccessScheme.viewDist, multiUserAccessScheme]
  exact multiUser_viewDist_uniform hp3 hs secret

/-- Two-way ACL authorization state modeling the Organization Server ACL and Data Owner ACL
checks described in Section 3.1.3 and Theorem 3's proof (Section 4.4). -/
@[ext]
structure TwoWayACLPolicy (User : Type*) where
  /-- Users whose credentials are currently valid in the Organization Server ACL. -/
  orgServerACL : Finset User
  /-- Users currently approved by the Data Owner's file ACL. -/
  ownerACL : Finset User

/-- A user passes two-way ACL authentication iff authorized by both the Organization Server ACL
and the Data Owner ACL (Section 4.4, Theorem 3). -/
def TwoWayACLPolicy.canAuthenticate {User : Type*} (policy : TwoWayACLPolicy User) (u : User) :
    Prop :=
  u ∈ policy.orgServerACL ∧ u ∈ policy.ownerACL

/-- Characterization of `TwoWayACLPolicy.canAuthenticate`. -/
theorem TwoWayACLPolicy.canAuthenticate_iff {User : Type*} (policy : TwoWayACLPolicy User)
    (u : User) :
    policy.canAuthenticate u ↔ u ∈ policy.orgServerACL ∧ u ∈ policy.ownerACL :=
  Iff.rfl

end Papers.arxiv_2512_23216
