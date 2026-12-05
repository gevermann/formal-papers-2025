module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vanja Stojanović, Žiga Lesar, CIril Bohak,
   "Using Modular Arithmetic Optimized Neural Networks To Crack Affine Cryptographic Schemes
   Efficiently", arXiv:2507.14229, https://arxiv.org/abs/2507.14229. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Protocols.PerfectSecrecy.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Crypto.Protocols.PerfectSecrecy.Characterization
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Affine Cipher Algebraic Structure and Perfect Secrecy Dichotomy

Formalizes the algebraic and cryptographic foundation of arXiv:2507.14229
(Stojanović, Lesar, and Bohak, *Using Modular Arithmetic Optimized Neural Networks To Crack
Affine Cryptographic Schemes Efficiently*):

- Section 2, Equation (1) (`\label{additive_modular}`, `main.tex:186-189`): additive modular
  functions `f(n, m) = f₁(n) + f₂(m) mod p` and the affine cipher specialization.
- Section 3, Equation (2) (`\label{mapping}`, `main.tex:218-222`): bijection
  `h : {A, B, ..., Z} → ℤ₂₆` mapping `'A' ↦ 0, ..., 'Z' ↦ 25`.
- Section 3, Equation (3) (`\label{affine_cipher}`, `main.tex:224-231`) and Section 3.1
  (`main.tex:313`): affine keys `(a, b)` over `ℤ_m` (`m = 26`), invertibility if and only if
  `gcd(a, m) = 1`, exact cardinalities `φ(26) = 12` (`card_mulKey_eq_totient`, `card_mulKey_26`)
  and `|AffineKey 26| = 312` (`card_affineKey`, `card_affineKey_26`), group structure,
  two-point algebraic key recovery, and the `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`
  perfect-secrecy dichotomy (`L = 1` vs. `L ≥ 2`).

All declarations are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2507_14229

open Cslib.Crypto.Protocols.PerfectSecrecy
open Cslib.Probability.PMF

/-- Standard English uppercase alphabet size `m = 26` (`main.tex:220, 224`). -/
@[expose] def alphabetSize : ℕ := 26

/-- Uppercase Latin letters `{A, B, ..., Z}` (`main.tex:220`). -/
abbrev UpperLetter : Type := { c : Char // 'A' ≤ c ∧ c ≤ 'Z' }

/-- The character encoding `h : {A, B, ..., Z} → ℤ₂₆` mapping `'A' ↦ 0, ..., 'Z' ↦ 25`
(Section 3, Eq. (2), `main.tex:218-222`). -/
def charToZMod26 : UpperLetter ≃ ZMod 26 where
  toFun c := ((c.1.toNat - 'A'.toNat : ℕ) : ZMod 26)
  invFun z :=
    ⟨Char.mk (UInt32.ofNatLT (65 + z.val) (by
        have hz : z.val < 26 := z.val_lt
        change 65 + z.val < 4294967296
        omega))
      (Or.inl (by
        have hz : z.val < 26 := z.val_lt
        change 65 + z.val < 0xd800
        omega)),
      by
        have hz : z.val < 26 := z.val_lt
        constructor
        · change 65 ≤ 65 + z.val
          omega
        · change 65 + z.val ≤ 90
          omega⟩
  left_inv c := by
    apply Subtype.ext
    apply Char.ext
    apply UInt32.toNat_inj.mp
    have hge : 65 ≤ c.1.val.toNat := c.2.1
    have hle : c.1.val.toNat ≤ 90 := c.2.2
    have hA : 'A'.toNat = 65 := rfl
    have htoNat : c.1.toNat = c.1.val.toNat := rfl
    have hsub : c.1.toNat - 'A'.toNat < 26 := by omega
    have hval : (((c.1.toNat - 'A'.toNat : ℕ) : ZMod 26)).val = c.1.toNat - 'A'.toNat := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hsub]
    change 65 + (((c.1.toNat - 'A'.toNat : ℕ) : ZMod 26)).val = c.1.val.toNat
    rw [hval]
    omega
  right_inv z := by
    have hA : 'A'.toNat = 65 := rfl
    change ((65 + z.val - 'A'.toNat : ℕ) : ZMod 26) = z
    rw [hA, Nat.add_sub_cancel_left, ZMod.natCast_zmod_val]

/-- The encoding `h` maps `'A'` to `0 ∈ ℤ₂₆` (`main.tex:222`). -/
theorem charToZMod26_A :
    charToZMod26 ⟨'A', by decide, by decide⟩ = (0 : ZMod 26) := by
  rfl

/-- The encoding `h` maps `'B'` to `1 ∈ ℤ₂₆` (`main.tex:222`). -/
theorem charToZMod26_B :
    charToZMod26 ⟨'B', by decide, by decide⟩ = (1 : ZMod 26) := by
  rfl

/-- The encoding `h` maps `'Z'` to `25 ∈ ℤ₂₆` (`main.tex:222`). -/
theorem charToZMod26_Z :
    charToZMod26 ⟨'Z', by decide, by decide⟩ = (25 : ZMod 26) := by
  rfl

/-- `UpperLetter` is finite via its bijection with `ℤ₂₆`. -/
noncomputable instance instFintypeUpperLetter : Fintype UpperLetter :=
  Fintype.ofEquiv (ZMod 26) charToZMod26.symm

/-- The uppercase Latin alphabet has cardinality `26` (`main.tex:220`). -/
theorem card_upperLetter : Fintype.card UpperLetter = 26 := by
  rw [Fintype.card_congr charToZMod26, ZMod.card]

/-- Raw affine cipher transformation `y = (a * x + b) mod m` on `ℤ_m` for arbitrary parameters
`(a, b) ∈ ℤ_m × ℤ_m` (Section 1, `main.tex:180`; Section 3, Eq. (3),
`main.tex:227-230`). -/
def affineEncryptRaw (m : ℕ) (a b x : ZMod m) : ZMod m :=
  a * x + b

/-- Evaluation formula for `affineEncryptRaw`. -/
theorem affineEncryptRaw_apply (m : ℕ) (a b x : ZMod m) :
    affineEncryptRaw m a b x = a * x + b := by
  rfl

/-- Gromov's additive modular function form `f(n, m) = f₁(n) + f₂(m) mod p`
(Section 2, Eq. (1), `main.tex:186-189`). -/
def additiveModular (p : ℕ) (f₁ f₂ : ZMod p → ZMod p) (n m : ZMod p) : ZMod p :=
  f₁ n + f₂ m

/-- Evaluation formula for `additiveModular`. -/
theorem additiveModular_apply (p : ℕ) (f₁ f₂ : ZMod p → ZMod p) (n m : ZMod p) :
    additiveModular p f₁ f₂ n m = f₁ n + f₂ m := by
  rfl

/-- For fixed multiplier `a`, the affine cipher `x ↦ a * x + b (mod m)` is an instance of the
additive modular form `f₁(x) + f₂(b) (mod m)` (`main.tex:188, 229`). -/
theorem affineEncryptRaw_eq_additiveModular (m : ℕ) (a b x : ZMod m) :
    affineEncryptRaw m a b x = additiveModular m (fun t ↦ a * t) id x b := by
  rfl

/-- An element `a ∈ ℤ_m` is a unit if and only if its canonical representative `a.val` is coprime
to `m` (`main.tex:224`). -/
theorem isUnit_iff_coprime_val {m : ℕ} [NeZero m] (a : ZMod m) :
    IsUnit a ↔ Nat.Coprime a.val m := by
  conv_lhs => rw [← ZMod.natCast_zmod_val a]
  exact ZMod.isUnit_iff_coprime a.val m

/-- For any modulus `m ≥ 1`, the affine map `x ↦ a * x + b` on `ℤ_m` is bijective (invertible)
if and only if `a` is a unit in `ℤ_m` (`main.tex:224`). -/
theorem affineEncryptRaw_bijective_iff_isUnit {m : ℕ} [NeZero m] (a b : ZMod m) :
    Function.Bijective (affineEncryptRaw m a b) ↔ IsUnit a := by
  constructor
  · intro hbij
    obtain ⟨x₀, hx₀⟩ := hbij.surjective (b + 1)
    rw [affineEncryptRaw_apply] at hx₀
    have hax : a * x₀ = 1 := by
      have h := congrArg (fun t ↦ t - b) hx₀
      simpa using h
    exact isUnit_iff_exists_inv.mpr ⟨x₀, hax⟩
  · intro ⟨u, hu⟩
    subst hu
    refine ⟨?_, ?_⟩
    · intro x₁ x₂ h
      rw [affineEncryptRaw_apply, affineEncryptRaw_apply] at h
      have hmul : (u : ZMod m) * x₁ = (u : ZMod m) * x₂ := add_right_cancel h
      have h' := congrArg (fun t ↦ ((u⁻¹ : (ZMod m)ˣ) : ZMod m) * t) hmul
      simpa [← mul_assoc] using h'
    · intro y
      refine ⟨((u⁻¹ : (ZMod m)ˣ) : ZMod m) * (y - b), ?_⟩
      rw [affineEncryptRaw_apply]
      calc
        (u : ZMod m) * (((u⁻¹ : (ZMod m)ˣ) : ZMod m) * (y - b)) + b
            = ((u : ZMod m) * ((u⁻¹ : (ZMod m)ˣ) : ZMod m)) * (y - b) + b := by ring
        _ = 1 * (y - b) + b := by simp
        _ = y := by ring

/-- Exact invertibility characterization stated in Section 3 (`main.tex:224`):
`x ↦ (a * x + b) mod m` is invertible on `ℤ_m` if and only if `gcd(a, m) = 1`. -/
theorem affineEncryptRaw_bijective_iff_coprime {m : ℕ} [NeZero m] (a b : ZMod m) :
    Function.Bijective (affineEncryptRaw m a b) ↔ Nat.Coprime a.val m := by
  rw [affineEncryptRaw_bijective_iff_isUnit, isUnit_iff_coprime_val]

/-- The number of valid multiplicative keys `a ∈ (ℤ_m)ˣ` equals Euler's totient `φ(m)`. -/
theorem card_mulKey_eq_totient (m : ℕ) [NeZero m] :
    Fintype.card (ZMod m)ˣ = Nat.totient m :=
  ZMod.card_units_eq_totient m

/-- Euler's totient at the English alphabet size `26` is `12` (`main.tex:224`). -/
theorem totient_26 : Nat.totient 26 = 12 := by
  have h26 : (26 : ℕ) = 2 * 13 := by norm_num
  rw [h26, Nat.totient_mul (by decide : Nat.Coprime 2 13),
    Nat.totient_prime (by decide : Nat.Prime 2),
    Nat.totient_prime (by decide : Nat.Prime 13)]

/-- Section 3 key-count claim (`main.tex:224`): there are exactly `12` valid multiplicative keys
`a ∈ (ℤ₂₆)ˣ` coprime to `26`. -/
theorem card_mulKey_26 : Fintype.card (ZMod 26)ˣ = 12 := by
  rw [card_mulKey_eq_totient, totient_26]

/-- Every multiplicative key in `(ℤ_m)ˣ` for `m ≥ 2` is non-zero (`main.tex:224`). -/
theorem mulKey_ne_zero {m : ℕ} (hm : 2 ≤ m) (a : (ZMod m)ˣ) :
    (a : ZMod m) ≠ 0 := by
  have : Nontrivial (ZMod m) := ZMod.nontrivial_iff.mpr (by omega)
  exact a.ne_zero

/-- A valid affine cipher key `K = (a, b)` over `ℤ_m`, with `a ∈ (ℤ_m)ˣ` coprime to `m` and
shift `b ∈ ℤ_m` (Section 3, `main.tex:224, 233`). -/
@[ext]
structure AffineKey (m : ℕ) where
  /-- Multiplicative key `a ∈ (ℤ_m)ˣ` (coprime to `m`). -/
  mul : (ZMod m)ˣ
  /-- Additive shift `b ∈ ℤ_m`. -/
  shift : ZMod m
  deriving DecidableEq

/-- Canonical equivalence between `AffineKey m` and `(ZMod m)ˣ × ZMod m`. -/
def affineKeyEquivProd (m : ℕ) : AffineKey m ≃ (ZMod m)ˣ × ZMod m where
  toFun k := (k.mul, k.shift)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instInhabitedAffineKey (m : ℕ) : Inhabited (AffineKey m) :=
  ⟨⟨1, 0⟩⟩

instance instFintypeAffineKey (m : ℕ) [NeZero m] : Fintype (AffineKey m) :=
  Fintype.ofEquiv ((ZMod m)ˣ × ZMod m) (affineKeyEquivProd m).symm

/-- Affine keys form the 1D affine group `Aff₁(ℤ_m) ≅ ℤ_m ⋊ (ℤ_m)ˣ` under cipher composition. -/
instance instGroupAffineKey (m : ℕ) : Group (AffineKey m) where
  mul k₂ k₁ := ⟨k₂.mul * k₁.mul, (k₂.mul : ZMod m) * k₁.shift + k₂.shift⟩
  one := ⟨1, 0⟩
  inv k := ⟨k.mul⁻¹, -((k.mul⁻¹ : (ZMod m)ˣ) : ZMod m) * k.shift⟩
  mul_assoc k₃ k₂ k₁ := by
    apply AffineKey.ext
    · exact mul_assoc k₃.mul k₂.mul k₁.mul
    · change ((k₃.mul * k₂.mul : (ZMod m)ˣ) : ZMod m) * k₁.shift +
          ((k₃.mul : ZMod m) * k₂.shift + k₃.shift) =
        (k₃.mul : ZMod m) * ((k₂.mul : ZMod m) * k₁.shift + k₂.shift) + k₃.shift
      simp only [Units.val_mul]
      ring
  one_mul k := by
    apply AffineKey.ext
    · exact one_mul k.mul
    · change ((1 : (ZMod m)ˣ) : ZMod m) * k.shift + 0 = k.shift
      simp
  mul_one k := by
    apply AffineKey.ext
    · exact mul_one k.mul
    · change (k.mul : ZMod m) * 0 + k.shift = k.shift
      simp
  inv_mul_cancel k := by
    apply AffineKey.ext
    · exact inv_mul_cancel k.mul
    · change ((k.mul⁻¹ : (ZMod m)ˣ) : ZMod m) * k.shift +
          -((k.mul⁻¹ : (ZMod m)ˣ) : ZMod m) * k.shift = 0
      ring

/-- Multiplicative component of the identity affine key `1 : AffineKey m`. -/
@[simp]
theorem AffineKey.one_mul_val {m : ℕ} : (1 : AffineKey m).mul = 1 := by
  rfl

/-- Shift component of the identity affine key `1 : AffineKey m`. -/
@[simp]
theorem AffineKey.one_shift {m : ℕ} : (1 : AffineKey m).shift = 0 := by
  rfl

/-- Multiplicative component of a product of affine keys. -/
@[simp]
theorem AffineKey.mul_mul_val {m : ℕ} (k₂ k₁ : AffineKey m) :
    (k₂ * k₁).mul = k₂.mul * k₁.mul := by
  rfl

/-- Shift component of a product of affine keys. -/
@[simp]
theorem AffineKey.mul_shift {m : ℕ} (k₂ k₁ : AffineKey m) :
    (k₂ * k₁).shift = (k₂.mul : ZMod m) * k₁.shift + k₂.shift := by
  rfl

/-- Multiplicative component of an inverse affine key. -/
@[simp]
theorem AffineKey.inv_mul_val {m : ℕ} (k : AffineKey m) :
    k⁻¹.mul = k.mul⁻¹ := by
  rfl

/-- Shift component of an inverse affine key. -/
@[simp]
theorem AffineKey.inv_shift {m : ℕ} (k : AffineKey m) :
    k⁻¹.shift = -((k.mul⁻¹ : (ZMod m)ˣ) : ZMod m) * k.shift := by
  rfl

/-- Exact cardinality of the affine key space over `ℤ_m`: `|AffineKey m| = φ(m) * m`. -/
theorem card_affineKey (m : ℕ) [NeZero m] :
    Fintype.card (AffineKey m) = Nat.totient m * m := by
  rw [Fintype.card_congr (affineKeyEquivProd m), Fintype.card_prod,
    card_mulKey_eq_totient, ZMod.card]

/-- Section 3.1 keyspace-size claim (`main.tex:313`): there are exactly `312 = 12 × 26` valid
affine cipher keys over `ℤ₂₆`, matching the 312 output logits of the hybrid neural network. -/
theorem card_affineKey_26 : Fintype.card (AffineKey 26) = 312 := by
  rw [card_affineKey, totient_26]

/-- Canonical class-index bijection `AffineKey 26 ≃ Fin 312` indexing the 312 logit classes
(Section 3.1, `main.tex:313, 317`). -/
noncomputable def affineKey26EquivFin312 : AffineKey 26 ≃ Fin 312 :=
  Fintype.equivFinOfCardEq card_affineKey_26

/-- Affine encryption of a single letter `x ∈ ℤ_m` under key `k = (a, b)`:
`E_k(x) = a * x + b` (Section 3, Eq. (3), `main.tex:227-230`). -/
def affineEncrypt {m : ℕ} (k : AffineKey m) (x : ZMod m) : ZMod m :=
  affineEncryptRaw m (k.mul : ZMod m) k.shift x

/-- Affine decryption of a single letter `y ∈ ℤ_m` under key `k = (a, b)`:
`D_k(y) = a⁻¹ * (y - b)` (`main.tex:224, 229`). -/
def affineDecrypt {m : ℕ} (k : AffineKey m) (y : ZMod m) : ZMod m :=
  ((k.mul⁻¹ : (ZMod m)ˣ) : ZMod m) * (y - k.shift)

/-- Explicit formula for `affineEncrypt`. -/
theorem affineEncrypt_apply {m : ℕ} (k : AffineKey m) (x : ZMod m) :
    affineEncrypt k x = (k.mul : ZMod m) * x + k.shift := by
  rfl

/-- Explicit formula for `affineDecrypt`. -/
theorem affineDecrypt_apply {m : ℕ} (k : AffineKey m) (y : ZMod m) :
    affineDecrypt k y = ((k.mul⁻¹ : (ZMod m)ˣ) : ZMod m) * (y - k.shift) := by
  rfl

/-- Decryption is a left inverse to encryption for every valid affine key. -/
@[simp]
theorem affineDecrypt_affineEncrypt {m : ℕ} (k : AffineKey m) (x : ZMod m) :
    affineDecrypt k (affineEncrypt k x) = x := by
  simp only [affineDecrypt_apply, affineEncrypt_apply, add_sub_cancel_right]
  calc
    ((k.mul⁻¹ : (ZMod m)ˣ) : ZMod m) * ((k.mul : ZMod m) * x)
        = (((k.mul⁻¹ : (ZMod m)ˣ) : ZMod m) * (k.mul : ZMod m)) * x := by ring
    _ = 1 * x := by simp
    _ = x := one_mul x

/-- Decryption is a right inverse to encryption for every valid affine key. -/
@[simp]
theorem affineEncrypt_affineDecrypt {m : ℕ} (k : AffineKey m) (y : ZMod m) :
    affineEncrypt k (affineDecrypt k y) = y := by
  simp only [affineEncrypt_apply, affineDecrypt_apply]
  calc
    (k.mul : ZMod m) * (((k.mul⁻¹ : (ZMod m)ˣ) : ZMod m) * (y - k.shift)) + k.shift
        = ((k.mul : ZMod m) * ((k.mul⁻¹ : (ZMod m)ˣ) : ZMod m)) * (y - k.shift) + k.shift := by
            ring
    _ = 1 * (y - k.shift) + k.shift := by simp
    _ = y := by ring

/-- Affine encryption as a permutation of `ℤ_m`. -/
def affineEncryptEquiv {m : ℕ} (k : AffineKey m) : Equiv.Perm (ZMod m) where
  toFun := affineEncrypt k
  invFun := affineDecrypt k
  left_inv := affineDecrypt_affineEncrypt k
  right_inv := affineEncrypt_affineDecrypt k

/-- Forward application of `affineEncryptEquiv`. -/
@[simp]
theorem affineEncryptEquiv_apply {m : ℕ} (k : AffineKey m) (x : ZMod m) :
    affineEncryptEquiv k x = affineEncrypt k x := by
  rfl

/-- Inverse application of `affineEncryptEquiv`. -/
@[simp]
theorem affineEncryptEquiv_symm_apply {m : ℕ} (k : AffineKey m) (y : ZMod m) :
    (affineEncryptEquiv k).symm y = affineDecrypt k y := by
  rfl

/-- Encryption by a valid affine key is bijective. -/
theorem affineEncrypt_bijective {m : ℕ} (k : AffineKey m) :
    Function.Bijective (affineEncrypt k) :=
  (affineEncryptEquiv k).bijective

/-- Encryption is a left group action of `AffineKey m` on `ℤ_m`. -/
theorem affineEncrypt_mul {m : ℕ} (k₂ k₁ : AffineKey m) (x : ZMod m) :
    affineEncrypt (k₂ * k₁) x = affineEncrypt k₂ (affineEncrypt k₁ x) := by
  simp only [affineEncrypt_apply]
  change ((k₂.mul * k₁.mul : (ZMod m)ˣ) : ZMod m) * x +
      ((k₂.mul : ZMod m) * k₁.shift + k₂.shift) =
    (k₂.mul : ZMod m) * ((k₁.mul : ZMod m) * x + k₁.shift) + k₂.shift
  simp only [Units.val_mul]
  ring

/-- Decryption under `k` equals encryption under `k⁻¹`. -/
theorem affineDecrypt_eq_affineEncrypt_inv {m : ℕ} (k : AffineKey m) (y : ZMod m) :
    affineDecrypt k y = affineEncrypt k⁻¹ y := by
  simp only [affineDecrypt_apply, affineEncrypt_apply]
  change ((k.mul⁻¹ : (ZMod m)ˣ) : ZMod m) * (y - k.shift) =
    ((k.mul⁻¹ : (ZMod m)ˣ) : ZMod m) * y + -((k.mul⁻¹ : (ZMod m)ˣ) : ZMod m) * k.shift
  ring

/-- Character-by-character affine encryption of a plaintext sequence `P ∈ (ℤ_m)^L`
(Section 3, `main.tex:231, 233, 245`). -/
def encryptSeq {m L : ℕ} (k : AffineKey m) (p : Fin L → ZMod m) : Fin L → ZMod m :=
  fun i ↦ affineEncrypt k (p i)

/-- Character-by-character affine decryption of a ciphertext sequence `C ∈ (ℤ_m)^L`. -/
def decryptSeq {m L : ℕ} (k : AffineKey m) (c : Fin L → ZMod m) : Fin L → ZMod m :=
  fun i ↦ affineDecrypt k (c i)

/-- Entrywise evaluation of `encryptSeq`. -/
theorem encryptSeq_apply {m L : ℕ} (k : AffineKey m) (p : Fin L → ZMod m) (i : Fin L) :
    encryptSeq k p i = affineEncrypt k (p i) := by
  rfl

/-- Entrywise evaluation of `decryptSeq`. -/
theorem decryptSeq_apply {m L : ℕ} (k : AffineKey m) (c : Fin L → ZMod m) (i : Fin L) :
    decryptSeq k c i = affineDecrypt k (c i) := by
  rfl

/-- Sequence decryption is a left inverse to sequence encryption. -/
@[simp]
theorem decryptSeq_encryptSeq {m L : ℕ} (k : AffineKey m) (p : Fin L → ZMod m) :
    decryptSeq k (encryptSeq k p) = p := by
  funext i
  exact affineDecrypt_affineEncrypt k (p i)

/-- Sequence decryption is a right inverse to sequence encryption. -/
@[simp]
theorem encryptSeq_decryptSeq {m L : ℕ} (k : AffineKey m) (c : Fin L → ZMod m) :
    encryptSeq k (decryptSeq k c) = c := by
  funext i
  exact affineEncrypt_affineDecrypt k (c i)

/-- Monoalphabetic property: affine encryption preserves equality between ciphertext positions. -/
theorem encryptSeq_eq_iff {m L : ℕ} (k : AffineKey m) (p : Fin L → ZMod m) (i j : Fin L) :
    encryptSeq k p i = encryptSeq k p j ↔ p i = p j :=
  (affineEncryptEquiv k).injective.eq_iff

/-- Algebraic two-point key recovery: if two plaintext letters `x₁, x₂ ∈ ℤ_m` have invertible
difference `x₁ - x₂ ∈ (ℤ_m)ˣ`, their ciphertexts `y₁, y₂` uniquely determine the affine key `k`. -/
theorem affineKey_eq_of_two_points {m : ℕ} {k₁ k₂ : AffineKey m} {x₁ x₂ : ZMod m}
    (hunit : IsUnit (x₁ - x₂))
    (h₁ : affineEncrypt k₁ x₁ = affineEncrypt k₂ x₁)
    (h₂ : affineEncrypt k₁ x₂ = affineEncrypt k₂ x₂) :
    k₁ = k₂ := by
  simp only [affineEncrypt_apply] at h₁ h₂
  have hdiff : ((k₁.mul : ZMod m) - (k₂.mul : ZMod m)) * (x₁ - x₂) = 0 := by
    linear_combination h₁ - h₂
  obtain ⟨u, hu⟩ := hunit
  have hmul_val : (k₁.mul : ZMod m) = (k₂.mul : ZMod m) := by
    have hzero : (k₁.mul : ZMod m) - (k₂.mul : ZMod m) = 0 := by
      have h' := congrArg (fun t ↦ t * ((u⁻¹ : (ZMod m)ˣ) : ZMod m)) hdiff
      rw [← hu] at h'
      have h'' : ((k₁.mul : ZMod m) - (k₂.mul : ZMod m)) *
          ((u : ZMod m) * ((u⁻¹ : (ZMod m)ˣ) : ZMod m)) = 0 := by
        simpa [mul_assoc] using h'
      simpa using h''
    exact sub_eq_zero.mp hzero
  have hmul : k₁.mul = k₂.mul := Units.ext hmul_val
  have hshift : k₁.shift = k₂.shift := by
    rw [hmul_val] at h₁
    exact add_left_cancel h₁
  exact AffineKey.ext hmul hshift

/-- Probabilistic single-character affine encryption scheme with uniformly sampled key
`K ∈ AffineKey m` (`main.tex:224`), instantiated in `Cslib.Crypto.Protocols.PerfectSecrecy`. -/
noncomputable def affineCharEncScheme (m : ℕ) [NeZero m] :
    EncScheme (ZMod m) (AffineKey m) (ZMod m) :=
  EncScheme.ofPure (uniformOfFintype (AffineKey m)) affineEncrypt affineDecrypt
    affineDecrypt_affineEncrypt

/-- Probabilistic fixed-length sequence affine encryption scheme over `(ℤ_m)^L` with uniformly
sampled key `K ∈ AffineKey m` (`main.tex:224, 233, 245`). -/
noncomputable def affineSeqEncScheme (m L : ℕ) [NeZero m] :
    EncScheme (Fin L → ZMod m) (AffineKey m) (Fin L → ZMod m) :=
  EncScheme.ofPure (uniformOfFintype (AffineKey m)) encryptSeq decryptSeq
    decryptSeq_encryptSeq

/-- For a single letter `x ∈ ℤ_m`, the ciphertext distribution of the uniform-key affine cipher
is exactly uniform on `ℤ_m`. -/
theorem affineCharEncScheme_ciphertextDist_eq_uniform (m : ℕ) [NeZero m] (x : ZMod m) :
    (affineCharEncScheme m).ciphertextDist x = uniformOfFintype (ZMod m) := by
  ext y
  rw [affineCharEncScheme, EncScheme.ciphertextDist_ofPure_uniformOfFintype_apply,
    uniformOfFintype_apply]
  have e : { k : AffineKey m // affineEncrypt k x = y } ≃ (ZMod m)ˣ :=
    { toFun := fun k ↦ k.1.mul
      invFun := fun a ↦ ⟨⟨a, y - (a : ZMod m) * x⟩, by
        simp only [affineEncrypt_apply]
        ring⟩
      left_inv := fun ⟨⟨a, b⟩, h⟩ ↦ by
        apply Subtype.ext
        apply AffineKey.ext
        · rfl
        · simp only [affineEncrypt_apply] at h
          linear_combination -h
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, card_affineKey, card_mulKey_eq_totient,
    ZMod.card, Nat.cast_mul]
  have hφ : (Nat.totient m : ENNReal) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos m)).ne'
  have hφtop : (Nat.totient m : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl hφ) (Or.inl hφtop), ← mul_assoc,
    ENNReal.mul_inv_cancel hφ hφtop, one_mul]

/-- A single-character affine cipher over `ℤ_m` is perfectly secret in `Cslib`'s sense. -/
theorem affineCharEncScheme_perfectlySecret (m : ℕ) [NeZero m] :
    (affineCharEncScheme m).PerfectlySecret :=
  (EncScheme.perfectlySecret_iff_ciphertextIndist _).mpr fun x₀ x₁ ↦
    (affineCharEncScheme_ciphertextDist_eq_uniform m x₀).trans
      (affineCharEncScheme_ciphertextDist_eq_uniform m x₁).symm

/-- For any alphabet size `m ≥ 2` and sequence length `L ≥ 2`, the multi-character affine cipher
over `(ℤ_m)^L` is NOT perfectly secret (by Shannon's key-space bound
`EncScheme.perfectlySecret_keySpace_ge` and `φ(m) * m < m ^ L`). -/
theorem not_affineSeqEncScheme_perfectlySecret {m L : ℕ} [NeZero m]
    (hm : 2 ≤ m) (hL : 2 ≤ L) :
    ¬ (affineSeqEncScheme m L).PerfectlySecret := by
  intro hsec
  have hcard := EncScheme.perfectlySecret_keySpace_ge (affineSeqEncScheme m L) hsec
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_fin, ZMod.card, card_affineKey] at hcard
  have hlt : Nat.totient m < m := Nat.totient_lt m (by omega)
  have hmul_lt : Nat.totient m * m < m * m := Nat.mul_lt_mul_of_pos_right hlt (by omega)
  have hpow : m * m ≤ m ^ L := by
    calc
      m * m = m ^ 2 := by ring
      _ ≤ m ^ L := Nat.pow_le_pow_right (by omega) hL
  omega

/-- Concrete consequence for the paper's alphabet `m = 26` and all sequence lengths `L ≥ 2`
(including the paper's experimental lengths `L ∈ {100, 500, 1000, 10000}`, `main.tex:245`):
`affineSeqEncScheme 26 L` is not perfectly secret because `312 < 26 ^ L`. -/
theorem not_affineSeqEncScheme_26_perfectlySecret {L : ℕ} (hL : 2 ≤ L) :
    ¬ (affineSeqEncScheme 26 L).PerfectlySecret :=
  not_affineSeqEncScheme_perfectlySecret (by norm_num) hL

/-- Non-degenerate concrete key witness `(a = 5, b = 8) ∈ AffineKey 26` (`gcd(5, 26) = 1`)
verifying explicit encryption/decryption and two-point recovery at English `'E'` (`4`) and
`'T'` (`19`, with `19 - 4 = 15` coprime to `26`). -/
theorem affineCipher_26_witness :
    ∃ (k : AffineKey 26),
      k ≠ 1 ∧
      (k.mul : ZMod 26) = 5 ∧
      k.shift = 8 ∧
      affineEncrypt k 4 = 2 ∧
      affineDecrypt k 2 = 4 ∧
      IsUnit ((19 : ZMod 26) - (4 : ZMod 26)) := by
  have hu5 : IsUnit (5 : ZMod 26) := (ZMod.isUnit_iff_coprime 5 26).mpr (by decide)
  refine ⟨⟨hu5.unit, 8⟩, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · intro h
    have h1 : ((hu5.unit : (ZMod 26)ˣ) : ZMod 26) = 1 := congrArg (fun x ↦ (x.mul : ZMod 26)) h
    have h51 : (5 : ZMod 26) = 1 := by simpa using h1
    exact absurd h51 (by decide)
  · simp
  · simp only [affineEncrypt_apply, IsUnit.unit_spec]
    decide
  · have henc : affineEncrypt ⟨hu5.unit, 8⟩ 4 = 2 := by
      simp only [affineEncrypt_apply, IsUnit.unit_spec]
      decide
    rw [← henc, affineDecrypt_affineEncrypt]
  · change IsUnit (15 : ZMod 26)
    exact (ZMod.isUnit_iff_coprime 15 26).mpr (by decide)

end Papers.arxiv_2507_14229
