module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ha Xuan Son, Nguyen Quoc Anh, Phat T.
   Tran-Truong, Le Thanh Tuan, Pham Thanh Nghiem, "SLIE: A Secure and Lightweight Cryptosystem
   for Data Sharing in IoT Healthcare Services", arXiv:2510.14708,
   https://arxiv.org/abs/2510.14708. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.DiscreteLog
public import CslibFrontier.Crypto.Computational.Encryption.IdentityBased
public import Mathlib.LinearAlgebra.BilinearMap
public import Papers.arxiv_2510_14708.Expiry
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# Pairing-Based WKD-IBE Construction and Correctness for SLIE

This module instantiates SLIE's WKD-IBE interface (`eq:setup`, `eq:keyder`, `eq:encrypt`,
`eq:decrypt`, `main.tex:203-218`) concretely via the Boneh–Boyen (`BB₁`) bilinear-pairing WKD-IBE
construction over prime-order groups (`Cslib.Crypto.PrimeOrderGroupFamily`) and wires it directly
into `Cslib.Crypto.IBE`.

## Main definitions

- `Papers.arxiv_2510_14708.BilinearPairingGroup`: prime-order pairing group `(G₀, G₁, GT)`
  constructible from `Cslib.Crypto.PrimeOrderGroupFamily` (`ofPrimeOrderGroup`) or concretely over
  `ZMod q` (`zmod`).
- `Papers.arxiv_2510_14708.SLIEPublicKey`, `Papers.arxiv_2510_14708.SLIEMasterKey`,
  `Papers.arxiv_2510_14708.SLIESecretKey`, `Papers.arxiv_2510_14708.SLIECiphertext`: typed
  cryptographic keys and ciphertexts for pattern length `ℓ`.
- `Papers.arxiv_2510_14708.slieSetup`, `Papers.arxiv_2510_14708.slieKeyDer`,
  `Papers.arxiv_2510_14708.slieDelegate`, `Papers.arxiv_2510_14708.slieEncrypt`,
  `Papers.arxiv_2510_14708.slieDecrypt`: probabilistic algorithms realizing Equations (3)–(6) plus
  re-randomized wildcard key delegation.
- `Papers.arxiv_2510_14708.slieIBE`: canonical `Cslib.Crypto.IBE` instance.

## Main results

- `Papers.arxiv_2510_14708.slieDecrypt_eq_of_refines`: wildcard decryption correctness for every
  matching pattern pair `pat₁.Refines pat₂`.
- `Papers.arxiv_2510_14708.slieIBE_correct`: `Cslib.Crypto.IBE.Correct` verification.
- `Papers.arxiv_2510_14708.eval_slieDelegate_eq_eval_slieKeyDer`: exact `PMF` distributional
  invariance of re-randomized key delegation.
- `Papers.arxiv_2510_14708.slieDelegate_decrypt_correct`: decryption correctness for delegated
  keys across multi-hop refinements.
- `Papers.arxiv_2510_14708.timeBound_slie_decrypt_sound`: end-to-end time-bound clinical
  decryption soundness combining `expiryCover` with `slieIBE`.
-/

public section

namespace Papers.arxiv_2510_14708

open Cslib Cslib.Crypto Cslib.Probability
open scoped Cslib.Probability.PMF

/-- A fixed prime-order bilinear pairing group `(G₀, G₁, GT)` of prime order `q` written additively
as `ZMod q`-modules, matching `Cslib.Crypto.PairingGroupFamily` at fixed group parameters `d`. -/
structure BilinearPairingGroup where
  /-- The prime group order `q`. -/
  q : ℕ
  /-- Primality of `q`. -/
  prime_q : q.Prime
  /-- First source group `G₀`. -/
  G₀ : Type
  /-- Second source group `G₁`. -/
  G₁ : Type
  /-- Target group `GT`. -/
  GT : Type
  /-- Additive group structure on `G₀`. -/
  [addCommGroupG₀ : AddCommGroup G₀]
  /-- Additive group structure on `G₁`. -/
  [addCommGroupG₁ : AddCommGroup G₁]
  /-- Additive group structure on `GT`. -/
  [addCommGroupGT : AddCommGroup GT]
  /-- `ZMod q`-module structure on `G₀`. -/
  [moduleG₀ : Module (ZMod q) G₀]
  /-- `ZMod q`-module structure on `G₁`. -/
  [moduleG₁ : Module (ZMod q) G₁]
  /-- `ZMod q`-module structure on `GT`. -/
  [moduleGT : Module (ZMod q) GT]
  /-- Generator `g₀` of `G₀`. -/
  g₀ : G₀
  /-- Generator `g₁` of `G₁`. -/
  g₁ : G₁
  /-- Generator `gT` of `GT`. -/
  gT : GT
  /-- Non-degenerate `ZMod q`-bilinear pairing `e : G₀ × G₁ → GT`. -/
  pair : G₀ →ₗ[ZMod q] G₁ →ₗ[ZMod q] GT
  /-- Non-degeneracy: `e(g₀, g₁) = gT`. -/
  pair_generator : pair g₀ g₁ = gT
  /-- `α ↦ α • gT` is a bijection `ZMod q ≃ GT`. -/
  bijective_gT : Function.Bijective fun α : ZMod q ↦ α • gT

namespace BilinearPairingGroup

/-- Additive group instance on `B.G₀`. -/
instance instAddCommGroupG₀ (B : BilinearPairingGroup) : AddCommGroup B.G₀ :=
  B.addCommGroupG₀

/-- Additive group instance on `B.G₁`. -/
instance instAddCommGroupG₁ (B : BilinearPairingGroup) : AddCommGroup B.G₁ :=
  B.addCommGroupG₁

/-- Additive group instance on `B.GT`. -/
instance instAddCommGroupGT (B : BilinearPairingGroup) : AddCommGroup B.GT :=
  B.addCommGroupGT

/-- `ZMod B.q`-module instance on `B.G₀`. -/
instance instModuleG₀ (B : BilinearPairingGroup) : Module (ZMod B.q) B.G₀ :=
  B.moduleG₀

/-- `ZMod B.q`-module instance on `B.G₁`. -/
instance instModuleG₁ (B : BilinearPairingGroup) : Module (ZMod B.q) B.G₁ :=
  B.moduleG₁

/-- `ZMod B.q`-module instance on `B.GT`. -/
instance instModuleGT (B : BilinearPairingGroup) : Module (ZMod B.q) B.GT :=
  B.moduleGT

/-- `B.q` is nonzero because it is prime. -/
instance instNeZeroOrder (B : BilinearPairingGroup) : NeZero B.q :=
  ⟨B.prime_q.ne_zero⟩

/-- Construct a `BilinearPairingGroup` from a `Cslib.Crypto.PrimeOrderGroupFamily` `F` at public
parameters `d`, given companion source group `G₁` and a non-degenerate `ZMod (F.order d)`-bilinear
pairing. -/
def ofPrimeOrderGroup (F : PrimeOrderGroupFamily) (d : F.Desc)
    (G₁ : Type) [AddCommGroup G₁] [Module (ZMod (F.order d)) G₁] (g₁ : G₁)
    (pair : F.Carrier d →ₗ[ZMod (F.order d)] G₁ →ₗ[ZMod (F.order d)] F.Carrier d)
    (hgen : pair (F.generator d) g₁ = F.generator d) : BilinearPairingGroup where
  q := F.order d
  prime_q := F.prime_order d
  G₀ := F.Carrier d
  G₁ := G₁
  GT := F.Carrier d
  g₀ := F.generator d
  g₁ := g₁
  gT := F.generator d
  pair := pair
  pair_generator := hgen
  bijective_gT := F.smul_generator_bijective d

/-- Concrete prime-order bilinear pairing group on `ZMod q` with multiplication as the pairing. -/
@[expose] def zmod (q : ℕ) (hq : q.Prime) : BilinearPairingGroup where
  q := q
  prime_q := hq
  G₀ := ZMod q
  G₁ := ZMod q
  GT := ZMod q
  g₀ := 1
  g₁ := 1
  gT := 1
  pair := LinearMap.mul (ZMod q) (ZMod q)
  pair_generator := one_mul 1
  bijective_gT :=
    ⟨fun _ _ h ↦ by simpa only [smul_eq_mul, mul_one] using h,
      fun y ↦ ⟨y, by simp only [smul_eq_mul, mul_one]⟩⟩

/-- Bilinearity on scalar multiples: `e(α • u, β • v) = (α * β) • e(u, v)`. -/
theorem pair_smul_smul (B : BilinearPairingGroup) (α β : ZMod B.q) (u : B.G₀) (v : B.G₁) :
    B.pair (α • u) (β • v) = (α * β) • B.pair u v := by
  rw [LinearMap.map_smul₂, map_smul, smul_smul]

/-- Pairing of generator multiples: `e(α • g₀, β • g₁) = (α * β) • gT`. -/
theorem pair_smul_gen (B : BilinearPairingGroup) (α β : ZMod B.q) :
    B.pair (α • B.g₀) (β • B.g₁) = (α * β) • B.gT := by
  rw [B.pair_smul_smul, B.pair_generator]

end BilinearPairingGroup

/-- Master public parameters `Params` of SLIE's pairing-based WKD-IBE (`eq:setup`, `main.tex:205`).
-/
@[ext] structure SLIEPublicKey (B : BilinearPairingGroup) (ℓ : ℕ) where
  /-- Public element `α • g₀ ∈ G₀`. -/
  g1G0 : B.G₀
  /-- Matching companion element `α • g₁ ∈ G₁`. -/
  g1G1 : B.G₁
  /-- Public element `c • g₁ ∈ G₁`. -/
  g2G1 : B.G₁
  /-- Per-slot public parameters `h_{0,i} = β_i • g₀ ∈ G₀`. -/
  hG0 : Fin ℓ → B.G₀
  /-- Per-slot companion parameters `h_{1,i} = β_i • g₁ ∈ G₁`. -/
  hG1 : Fin ℓ → B.G₁

/-- Master secret key `MSK` paired with `Params` (`eq:setup`, `main.tex:205`). -/
@[ext] structure SLIEMasterKey (B : BilinearPairingGroup) (ℓ : ℕ) where
  /-- Associated public parameters `Params`. -/
  mpk : SLIEPublicKey B ℓ
  /-- Master secret element `(α * c) • g₁ ∈ G₁`. -/
  msk : B.G₁

/-- Pattern-bound secret key `SK` (`eq:keyder`, `main.tex:209`). -/
@[ext] structure SLIESecretKey (B : BilinearPairingGroup) (ℓ : ℕ) where
  /-- The WKD-IBE pattern `P ∈ (ℤ_q* ∪ {⊥})^ℓ` owned by this key. -/
  pat : WKDPattern B.q ℓ
  /-- Primary secret component `a₀ = msk + ∑_{P(i) = u} r_i • F_{1,i}(u) ∈ G₁`. -/
  a0 : B.G₁
  /-- Per-slot blinding components `a_{1,i} = r_i • g₁` for fixed slots and `0` for wildcards. -/
  a1 : Fin ℓ → B.G₁

/-- WKD-IBE ciphertext `C` (`eq:encrypt`, `main.tex:213`). -/
@[ext] structure SLIECiphertext (B : BilinearPairingGroup) (ℓ : ℕ) where
  /-- Masked message `M + s • e(g1G0, g2G1) ∈ GT`. -/
  c0 : B.GT
  /-- Ephemeral randomness commitment `s • g₀ ∈ G₀`. -/
  c1 : B.G₀
  /-- Per-slot pattern commitments `s • F_{0,i}(u)` for fixed slots and `0` for wildcards. -/
  c2 : Fin ℓ → B.G₀

section Construction

variable (B : BilinearPairingGroup) (ℓ : ℕ)

/-- Deterministic master public key determined by exponents `(a, c, β)`. -/
def mkPublicKey (a c : ZMod B.q) (β : Fin ℓ → ZMod B.q) : SLIEPublicKey B ℓ where
  g1G0 := a • B.g₀
  g1G1 := a • B.g₁
  g2G1 := c • B.g₁
  hG0 i := β i • B.g₀
  hG1 i := β i • B.g₁

/-- Deterministic master secret key determined by exponents `(a, c, β)`. -/
def mkMasterKey (a c : ZMod B.q) (β : Fin ℓ → ZMod B.q) : SLIEMasterKey B ℓ where
  mpk := mkPublicKey B ℓ a c β
  msk := (a * c) • B.g₁

/-- Projection `g1G0` of `mkPublicKey`. -/
@[simp] theorem mkPublicKey_g1G0 (a c : ZMod B.q) (β : Fin ℓ → ZMod B.q) :
    (mkPublicKey B ℓ a c β).g1G0 = a • B.g₀ := by
  rfl

/-- Projection `g1G1` of `mkPublicKey`. -/
@[simp] theorem mkPublicKey_g1G1 (a c : ZMod B.q) (β : Fin ℓ → ZMod B.q) :
    (mkPublicKey B ℓ a c β).g1G1 = a • B.g₁ := by
  rfl

/-- Projection `g2G1` of `mkPublicKey`. -/
@[simp] theorem mkPublicKey_g2G1 (a c : ZMod B.q) (β : Fin ℓ → ZMod B.q) :
    (mkPublicKey B ℓ a c β).g2G1 = c • B.g₁ := by
  rfl

/-- Projection `hG0` of `mkPublicKey`. -/
@[simp] theorem mkPublicKey_hG0 (a c : ZMod B.q) (β : Fin ℓ → ZMod B.q) (i : Fin ℓ) :
    (mkPublicKey B ℓ a c β).hG0 i = β i • B.g₀ := by
  rfl

/-- Projection `hG1` of `mkPublicKey`. -/
@[simp] theorem mkPublicKey_hG1 (a c : ZMod B.q) (β : Fin ℓ → ZMod B.q) (i : Fin ℓ) :
    (mkPublicKey B ℓ a c β).hG1 i = β i • B.g₁ := by
  rfl

/-- Projection `mpk` of `mkMasterKey`. -/
@[simp] theorem mkMasterKey_mpk (a c : ZMod B.q) (β : Fin ℓ → ZMod B.q) :
    (mkMasterKey B ℓ a c β).mpk = mkPublicKey B ℓ a c β := by
  rfl

/-- Projection `msk` of `mkMasterKey`. -/
@[simp] theorem mkMasterKey_msk (a c : ZMod B.q) (β : Fin ℓ → ZMod B.q) :
    (mkMasterKey B ℓ a c β).msk = (a * c) • B.g₁ := by
  rfl

/-- Boneh–Boyen slot hash `F_{0,i}(x) = x • g1G0 + h_{0,i} ∈ G₀`. -/
def slotHashG0 (mpk : SLIEPublicKey B ℓ) (i : Fin ℓ) (x : ZMod B.q) : B.G₀ :=
  x • mpk.g1G0 + mpk.hG0 i

/-- Boneh–Boyen slot hash `F_{1,i}(x) = x • g1G1 + h_{1,i} ∈ G₁`. -/
def slotHashG1 (mpk : SLIEPublicKey B ℓ) (i : Fin ℓ) (x : ZMod B.q) : B.G₁ :=
  x • mpk.g1G1 + mpk.hG1 i

/-- Evaluating `slotHashG0` on `mkPublicKey` yields `(x * a + β i) • g₀`. -/
theorem slotHashG0_mkPublicKey (a c : ZMod B.q) (β : Fin ℓ → ZMod B.q) (i : Fin ℓ)
    (x : ZMod B.q) :
    slotHashG0 B ℓ (mkPublicKey B ℓ a c β) i x = (x * a + β i) • B.g₀ := by
  simp only [slotHashG0, mkPublicKey, smul_smul, ← add_smul]

/-- Evaluating `slotHashG1` on `mkPublicKey` yields `(x * a + β i) • g₁`. -/
theorem slotHashG1_mkPublicKey (a c : ZMod B.q) (β : Fin ℓ → ZMod B.q) (i : Fin ℓ)
    (x : ZMod B.q) :
    slotHashG1 B ℓ (mkPublicKey B ℓ a c β) i x = (x * a + β i) • B.g₁ := by
  simp only [slotHashG1, mkPublicKey, smul_smul, ← add_smul]

/-- Deterministic secret key for `pat` with per-slot randomness `r : Fin ℓ → ZMod B.q`. -/
def mkSecretKey (mpk : SLIEPublicKey B ℓ) (msk : B.G₁) (pat : WKDPattern B.q ℓ)
    (r : Fin ℓ → ZMod B.q) : SLIESecretKey B ℓ where
  pat := pat
  a0 := msk + ∑ i : Fin ℓ, match pat i with
    | some u => r i • slotHashG1 B ℓ mpk i (u : ZMod B.q)
    | none => 0
  a1 i := match pat i with
    | some _ => r i • B.g₁
    | none => 0

/-- Projection `pat` of `mkSecretKey`. -/
@[simp] theorem mkSecretKey_pat (mpk : SLIEPublicKey B ℓ) (msk : B.G₁) (pat : WKDPattern B.q ℓ)
    (r : Fin ℓ → ZMod B.q) : (mkSecretKey B ℓ mpk msk pat r).pat = pat := by
  rfl

/-- Projection `a0` of `mkSecretKey`. -/
theorem mkSecretKey_a0 (mpk : SLIEPublicKey B ℓ) (msk : B.G₁) (pat : WKDPattern B.q ℓ)
    (r : Fin ℓ → ZMod B.q) :
    (mkSecretKey B ℓ mpk msk pat r).a0 =
      msk + ∑ i : Fin ℓ, match pat i with
        | some u => r i • slotHashG1 B ℓ mpk i (u : ZMod B.q)
        | none => 0 := by
  rfl

/-- Projection `a1` of `mkSecretKey`. -/
theorem mkSecretKey_a1 (mpk : SLIEPublicKey B ℓ) (msk : B.G₁) (pat : WKDPattern B.q ℓ)
    (r : Fin ℓ → ZMod B.q) (i : Fin ℓ) :
    (mkSecretKey B ℓ mpk msk pat r).a1 i =
      match pat i with
      | some _ => r i • B.g₁
      | none => 0 := by
  rfl

/-- Deterministic re-randomized key delegation from `sk` to a refined pattern `pat'` using fresh
randomness `t : Fin ℓ → ZMod B.q`. -/
def mkDelegatedKey (mpk : SLIEPublicKey B ℓ) (sk : SLIESecretKey B ℓ)
    (pat' : WKDPattern B.q ℓ) (t : Fin ℓ → ZMod B.q) : SLIESecretKey B ℓ where
  pat := pat'
  a0 := sk.a0 + ∑ i : Fin ℓ, match pat' i with
    | some u => t i • slotHashG1 B ℓ mpk i (u : ZMod B.q)
    | none => 0
  a1 i := match pat' i with
    | some _ => sk.a1 i + t i • B.g₁
    | none => 0

/-- Deterministic ciphertext encrypting `msg` under `pat` with randomness `s : ZMod B.q`. -/
def mkCiphertext (mpk : SLIEPublicKey B ℓ) (pat : WKDPattern B.q ℓ) (msg : B.GT)
    (s : ZMod B.q) : SLIECiphertext B ℓ where
  c0 := msg + s • B.pair mpk.g1G0 mpk.g2G1
  c1 := s • B.g₀
  c2 i := match pat i with
    | some u => s • slotHashG0 B ℓ mpk i (u : ZMod B.q)
    | none => 0

/-- Projection `c0` of `mkCiphertext`. -/
@[simp] theorem mkCiphertext_c0 (mpk : SLIEPublicKey B ℓ) (pat : WKDPattern B.q ℓ) (msg : B.GT)
    (s : ZMod B.q) :
    (mkCiphertext B ℓ mpk pat msg s).c0 = msg + s • B.pair mpk.g1G0 mpk.g2G1 := by
  rfl

/-- Projection `c1` of `mkCiphertext`. -/
@[simp] theorem mkCiphertext_c1 (mpk : SLIEPublicKey B ℓ) (pat : WKDPattern B.q ℓ) (msg : B.GT)
    (s : ZMod B.q) : (mkCiphertext B ℓ mpk pat msg s).c1 = s • B.g₀ := by
  rfl

/-- Projection `c2` of `mkCiphertext`. -/
theorem mkCiphertext_c2 (mpk : SLIEPublicKey B ℓ) (pat : WKDPattern B.q ℓ) (msg : B.GT)
    (s : ZMod B.q) (i : Fin ℓ) :
    (mkCiphertext B ℓ mpk pat msg s).c2 i =
      match pat i with
      | some u => s • slotHashG0 B ℓ mpk i (u : ZMod B.q)
      | none => 0 := by
  rfl

/-- Probabilistic setup algorithm `Setup` (`eq:setup`, `main.tex:205`): draws uniform exponents
`(a, c, β)` and outputs `(Params, MSK)`. -/
noncomputable def slieSetup : ProbComp (SLIEPublicKey B ℓ × SLIEMasterKey B ℓ) := do
  let a ← $ᵗ ZMod B.q
  let c ← $ᵗ ZMod B.q
  let β ← $ᵗ (Fin ℓ → ZMod B.q)
  return (mkPublicKey B ℓ a c β, mkMasterKey B ℓ a c β)

/-- Probabilistic key derivation algorithm `KeyDer` (`eq:keyder`, `main.tex:209`). -/
noncomputable def slieKeyDer (mk : SLIEMasterKey B ℓ) (pat : WKDPattern B.q ℓ) :
    ProbComp (SLIESecretKey B ℓ) := do
  let r ← $ᵗ (Fin ℓ → ZMod B.q)
  return mkSecretKey B ℓ mk.mpk mk.msk pat r

/-- Probabilistic wildcard key delegation `Delegate` re-randomizing a key for `sk.pat` into a key
for a refined pattern `pat'`. -/
noncomputable def slieDelegate (mpk : SLIEPublicKey B ℓ) (sk : SLIESecretKey B ℓ)
    (pat' : WKDPattern B.q ℓ) : ProbComp (SLIESecretKey B ℓ) := do
  let t ← $ᵗ (Fin ℓ → ZMod B.q)
  return mkDelegatedKey B ℓ mpk sk pat' t

/-- Probabilistic encryption algorithm `Encrypt` (`eq:encrypt`, `main.tex:213`). -/
noncomputable def slieEncrypt (mpk : SLIEPublicKey B ℓ) (pat : WKDPattern B.q ℓ) (msg : B.GT) :
    ProbComp (SLIECiphertext B ℓ) := do
  let s ← $ᵗ ZMod B.q
  return mkCiphertext B ℓ mpk pat msg s

/-- Deterministic decryption algorithm `Decrypt` (`eq:decrypt`, `main.tex:217`). -/
def slieDecrypt (sk : SLIESecretKey B ℓ) (ct : SLIECiphertext B ℓ) : Option B.GT :=
  some (ct.c0 - (B.pair ct.c1 sk.a0 - ∑ i : Fin ℓ, B.pair (ct.c2 i) (sk.a1 i)))

/-- SLIE's WKD-IBE packaged directly as a canonical `Cslib.Crypto.IBE` instance. -/
noncomputable def slieIBE :
    IBE (SLIEPublicKey B ℓ) (SLIEMasterKey B ℓ) (WKDPattern B.q ℓ) (SLIESecretKey B ℓ) B.GT
      (SLIECiphertext B ℓ) where
  setup := slieSetup B ℓ
  keyGen := slieKeyDer B ℓ
  encrypt := slieEncrypt B ℓ
  decrypt := slieDecrypt B ℓ

/-- `PMF` law of `slieSetup`. -/
theorem eval_slieSetup :
    ProbComp.eval (slieSetup B ℓ) =
      (PMF.uniformOfFintype (ZMod B.q)).bind fun a ↦
        (PMF.uniformOfFintype (ZMod B.q)).bind fun c ↦
          (PMF.uniformOfFintype (Fin ℓ → ZMod B.q)).bind fun β ↦
            PMF.pure (mkPublicKey B ℓ a c β, mkMasterKey B ℓ a c β) := by
  simp only [slieSetup, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]

/-- `PMF` law of `slieKeyDer`. -/
theorem eval_slieKeyDer (mk : SLIEMasterKey B ℓ) (pat : WKDPattern B.q ℓ) :
    ProbComp.eval (slieKeyDer B ℓ mk pat) =
      (PMF.uniformOfFintype (Fin ℓ → ZMod B.q)).bind fun r ↦
        PMF.pure (mkSecretKey B ℓ mk.mpk mk.msk pat r) := by
  simp only [slieKeyDer, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]

/-- `PMF` law of `slieEncrypt`. -/
theorem eval_slieEncrypt (mpk : SLIEPublicKey B ℓ) (pat : WKDPattern B.q ℓ) (msg : B.GT) :
    ProbComp.eval (slieEncrypt B ℓ mpk pat msg) =
      (PMF.uniformOfFintype (ZMod B.q)).bind fun s ↦
        PMF.pure (mkCiphertext B ℓ mpk pat msg s) := by
  simp only [slieEncrypt, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]

/-- Bilinear symmetry of `slotHashG0` and `slotHashG1` on well-formed public keys. -/
theorem pair_slotHash_eq (a c : ZMod B.q) (β : Fin ℓ → ZMod B.q) (i : Fin ℓ) (x : ZMod B.q) :
    B.pair (slotHashG0 B ℓ (mkPublicKey B ℓ a c β) i x) B.g₁ =
      B.pair B.g₀ (slotHashG1 B ℓ (mkPublicKey B ℓ a c β) i x) := by
  simp only [slotHashG0, slotHashG1, mkPublicKey, map_add, LinearMap.add_apply,
    LinearMap.smul_apply, map_smul, smul_smul, B.pair_generator]

/-- Algebraic decryption correctness for any refined pattern pair `pat₁.Refines pat₂`. -/
theorem slieDecrypt_mkSecretKey_mkCiphertext (a c : ZMod B.q) (β : Fin ℓ → ZMod B.q)
    {pat₁ pat₂ : WKDPattern B.q ℓ} (href : pat₁.Refines pat₂) (r : Fin ℓ → ZMod B.q)
    (s : ZMod B.q) (msg : B.GT) :
    slieDecrypt B ℓ
      (mkSecretKey B ℓ (mkPublicKey B ℓ a c β) ((a * c) • B.g₁) pat₁ r)
      (mkCiphertext B ℓ (mkPublicKey B ℓ a c β) pat₂ msg s) = some msg := by
  set mpk := mkPublicKey B ℓ a c β
  simp only [slieDecrypt, mkSecretKey, mkCiphertext, Option.some.injEq]
  have hsum :
      ∑ i : Fin ℓ, B.pair (match pat₂ i with
        | some u => s • slotHashG0 B ℓ mpk i (u : ZMod B.q)
        | none => 0) (match pat₁ i with
        | some _ => r i • B.g₁
        | none => 0) =
      ∑ i : Fin ℓ, B.pair (s • B.g₀) (match pat₁ i with
        | some u => r i • slotHashG1 B ℓ mpk i (u : ZMod B.q)
        | none => 0) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases h₁ : pat₁ i with
    | none => simp
    | some u =>
      have h₂ : pat₂ i = some u := href.apply h₁
      simp only [h₂, B.pair_smul_smul]
      rw [pair_slotHash_eq B ℓ a c β i (u : ZMod B.q)]
  have hmain :
      B.pair (s • B.g₀) ((a * c) • B.g₁ + ∑ i : Fin ℓ, match pat₁ i with
        | some u => r i • slotHashG1 B ℓ mpk i (u : ZMod B.q)
        | none => 0) =
      s • B.pair mpk.g1G0 mpk.g2G1 +
        ∑ i : Fin ℓ, B.pair (s • B.g₀) (match pat₁ i with
          | some u => r i • slotHashG1 B ℓ mpk i (u : ZMod B.q)
          | none => 0) := by
    rw [map_add, map_sum, B.pair_smul_gen]
    congr 1
    simp only [mpk, mkPublicKey, B.pair_smul_gen, smul_smul]
  rw [hmain, hsum, add_sub_cancel_right, add_sub_cancel_right]

/-- Algebraic delegation identity: delegating `mkSecretKey` from `pat₁` to a refined `pat₂` with
fresh randomness `t` yields `mkSecretKey` for `pat₂` with shifted randomness `r'`. -/
theorem mkDelegatedKey_mkSecretKey (mpk : SLIEPublicKey B ℓ) (msk : B.G₁)
    {pat₁ pat₂ : WKDPattern B.q ℓ} (href : pat₁.Refines pat₂) (r t : Fin ℓ → ZMod B.q) :
    mkDelegatedKey B ℓ mpk (mkSecretKey B ℓ mpk msk pat₁ r) pat₂ t =
      mkSecretKey B ℓ mpk msk pat₂ (fun i ↦ if (pat₁ i).isSome then r i + t i else t i) := by
  ext i
  · rfl
  · simp only [mkDelegatedKey, mkSecretKey]
    rw [add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    cases h₁ : pat₁ j with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, zero_add]
    | some u =>
      have h₂ : pat₂ j = some u := href.apply h₁
      simp only [h₂, Option.isSome_some, ↓reduceIte, add_smul]
  · simp only [mkDelegatedKey, mkSecretKey]
    cases h₁ : pat₁ i with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, zero_add]
    | some u =>
      have h₂ : pat₂ i = some u := href.apply h₁
      simp only [h₂, Option.isSome_some, ↓reduceIte, add_smul]

/-- Characterization of supported key pairs of `slieSetup`. -/
theorem mem_support_slieSetup {keys : SLIEPublicKey B ℓ × SLIEMasterKey B ℓ}
    (h : keys ∈ (ProbComp.eval (slieSetup B ℓ)).support) :
    ∃ a c : ZMod B.q, ∃ β : Fin ℓ → ZMod B.q,
      keys.1 = mkPublicKey B ℓ a c β ∧ keys.2 = mkMasterKey B ℓ a c β := by
  simp only [slieSetup, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h
  rcases h with ⟨a, _, c, _, β, _, heq⟩
  exact ⟨a, c, β, congrArg Prod.fst heq, congrArg Prod.snd heq⟩

/-- Characterization of supported secret keys of `slieKeyDer`. -/
theorem mem_support_slieKeyDer {mk : SLIEMasterKey B ℓ} {pat : WKDPattern B.q ℓ}
    {sk : SLIESecretKey B ℓ} (h : sk ∈ (ProbComp.eval (slieKeyDer B ℓ mk pat)).support) :
    ∃ r : Fin ℓ → ZMod B.q, sk = mkSecretKey B ℓ mk.mpk mk.msk pat r := by
  simp only [slieKeyDer, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h
  rcases h with ⟨r, _, heq⟩
  exact ⟨r, heq⟩

/-- Characterization of supported ciphertexts of `slieEncrypt`. -/
theorem mem_support_slieEncrypt {mpk : SLIEPublicKey B ℓ} {pat : WKDPattern B.q ℓ} {msg : B.GT}
    {ct : SLIECiphertext B ℓ} (h : ct ∈ (ProbComp.eval (slieEncrypt B ℓ mpk pat msg)).support) :
    ∃ s : ZMod B.q, ct = mkCiphertext B ℓ mpk pat msg s := by
  simp only [slieEncrypt, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h
  rcases h with ⟨s, _, heq⟩
  exact ⟨s, heq⟩

/-- Wildcard decryption correctness (`eq:setup`–`eq:decrypt`, `main.tex:203-218`): for every
supported master key pair, every matching pattern pair `pat₁.Refines pat₂`, every supported key for
`pat₁`, and every supported encryption of `msg` to `pat₂`, decryption recovers `some msg`. -/
theorem slieDecrypt_eq_of_refines {keys : SLIEPublicKey B ℓ × SLIEMasterKey B ℓ}
    (hkeys : keys ∈ (ProbComp.eval (slieSetup B ℓ)).support)
    {pat₁ pat₂ : WKDPattern B.q ℓ} (href : pat₁.Refines pat₂)
    {sk : SLIESecretKey B ℓ} (hsk : sk ∈ (ProbComp.eval (slieKeyDer B ℓ keys.2 pat₁)).support)
    {msg : B.GT} {ct : SLIECiphertext B ℓ}
    (hct : ct ∈ (ProbComp.eval (slieEncrypt B ℓ keys.1 pat₂ msg)).support) :
    slieDecrypt B ℓ sk ct = some msg := by
  obtain ⟨a, c, β, hmpk, hmk⟩ := mem_support_slieSetup B ℓ hkeys
  rw [hmk] at hsk
  rw [hmpk] at hct
  obtain ⟨r, rfl⟩ := mem_support_slieKeyDer B ℓ hsk
  obtain ⟨s, rfl⟩ := mem_support_slieEncrypt B ℓ hct
  exact slieDecrypt_mkSecretKey_mkCiphertext B ℓ a c β href r s msg

/-- Exact `Cslib.Crypto.IBE.Correct` verification for SLIE's WKD-IBE (`eq:setup`–`eq:decrypt`). -/
theorem slieIBE_correct : (slieIBE B ℓ).Correct :=
  fun _ hkeys pat _ _ hsk _ hct ↦
    slieDecrypt_eq_of_refines B ℓ hkeys (WKDPattern.refines_refl pat) hsk hct

/-- Exact `PMF` distributional invariance of re-randomized key delegation: delegating any supported
secret key for `pat₁` to a refined pattern `pat₂` produces the exact same probability distribution
as fresh master key derivation `slieKeyDer` for `pat₂`. -/
theorem eval_slieDelegate_eq_eval_slieKeyDer {mk : SLIEMasterKey B ℓ}
    {pat₁ pat₂ : WKDPattern B.q ℓ} (href : pat₁.Refines pat₂)
    {sk : SLIESecretKey B ℓ} (hsk : sk ∈ (ProbComp.eval (slieKeyDer B ℓ mk pat₁)).support) :
    ProbComp.eval (slieDelegate B ℓ mk.mpk sk pat₂) = ProbComp.eval (slieKeyDer B ℓ mk pat₂) := by
  obtain ⟨r, rfl⟩ := mem_support_slieKeyDer B ℓ hsk
  simp only [slieDelegate, slieKeyDer, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure]
  let shift : Fin ℓ → ZMod B.q := fun i ↦ if (pat₁ i).isSome then r i else 0
  let e : (Fin ℓ → ZMod B.q) ≃ (Fin ℓ → ZMod B.q) := Equiv.addLeft shift
  have hshift :
      (fun t : Fin ℓ → ZMod B.q ↦
        PMF.pure (mkDelegatedKey B ℓ mk.mpk (mkSecretKey B ℓ mk.mpk mk.msk pat₁ r) pat₂ t)) =
      (fun t : Fin ℓ → ZMod B.q ↦ PMF.pure (mkSecretKey B ℓ mk.mpk mk.msk pat₂ (e t))) := by
    funext t
    rw [mkDelegatedKey_mkSecretKey B ℓ mk.mpk mk.msk href r t]
    congr 2
    funext i
    by_cases hi : (pat₁ i).isSome <;> simp [e, shift, hi]
  rw [hshift]
  exact PMF.uniformOfFintype_bind_equiv e
    (fun a ↦ PMF.pure (mkSecretKey B ℓ mk.mpk mk.msk pat₂ a))

/-- Delegated key decryption correctness: any key delegated from `pat₁` to `pat₂` decrypts every
ciphertext encrypted to any further refinement `pat₃` (`pat₂.Refines pat₃`) to `some msg`. -/
theorem slieDelegate_decrypt_correct {keys : SLIEPublicKey B ℓ × SLIEMasterKey B ℓ}
    (hkeys : keys ∈ (ProbComp.eval (slieSetup B ℓ)).support)
    {pat₁ pat₂ pat₃ : WKDPattern B.q ℓ} (h₁₂ : pat₁.Refines pat₂) (h₂₃ : pat₂.Refines pat₃)
    {sk₁ : SLIESecretKey B ℓ} (hsk₁ : sk₁ ∈ (ProbComp.eval (slieKeyDer B ℓ keys.2 pat₁)).support)
    {sk₂ : SLIESecretKey B ℓ}
    (hsk₂ : sk₂ ∈ (ProbComp.eval (slieDelegate B ℓ keys.1 sk₁ pat₂)).support)
    {msg : B.GT} {ct : SLIECiphertext B ℓ}
    (hct : ct ∈ (ProbComp.eval (slieEncrypt B ℓ keys.1 pat₃ msg)).support) :
    slieDecrypt B ℓ sk₂ ct = some msg := by
  obtain ⟨a, c, β, hmpk, hmk⟩ := mem_support_slieSetup B ℓ hkeys
  have hmpk_eq : keys.1 = keys.2.mpk := by rw [hmpk, hmk]; rfl
  rw [hmpk_eq, eval_slieDelegate_eq_eval_slieKeyDer B ℓ h₁₂ hsk₁] at hsk₂
  exact slieDecrypt_eq_of_refines B ℓ hkeys h₂₃ hsk₂ hct

/-- End-to-end time-bound clinical decryption soundness (`main.tex:143-218`): for prime `B.q ≥ 3`,
any role refinement `R₁.Refines R₂`, and any valid timestamp `t ≤ τ < 2^d`, there exists a prefix
pattern `Q ∈ expiryCover B.q d B.prime_q hp τ` such that every supported WKD-IBE key for
`R₁.append Q` decrypts every ciphertext encrypted to `R₂.append (timePattern B.q d B.prime_q hp t)`
to `some msg`. -/
theorem timeBound_slie_decrypt_sound {ℓ_role d τ t : ℕ} (hp : 3 ≤ B.q) (hτ : τ < 2 ^ d)
    (ht : t < 2 ^ d) (R₁ R₂ : WKDPattern B.q ℓ_role) (hrole : R₁.Refines R₂)
    (hvalid : expire τ t = .valid)
    {keys : SLIEPublicKey B (ℓ_role + d) × SLIEMasterKey B (ℓ_role + d)}
    (hkeys : keys ∈ (ProbComp.eval (slieSetup B (ℓ_role + d))).support) :
    ∃ Q ∈ expiryCover B.q d B.prime_q hp τ,
      ∀ sk ∈ (ProbComp.eval (slieKeyDer B (ℓ_role + d) keys.2 (R₁.append Q))).support,
        ∀ msg : B.GT,
          ∀ ct ∈ (ProbComp.eval (slieEncrypt B (ℓ_role + d) keys.1
            (R₂.append (timePattern B.q d B.prime_q hp t)) msg)).support,
            slieDecrypt B (ℓ_role + d) sk ct = some msg := by
  obtain ⟨Q, hQ, href⟩ :=
    (timeBoundAccess_iff B.q B.prime_q hp hτ ht R₁ R₂).mpr ⟨hrole, hvalid⟩
  exact ⟨Q, hQ, fun _ hsk _ _ hct ↦ slieDecrypt_eq_of_refines B (ℓ_role + d) hkeys href hsk hct⟩

end Construction

end Papers.arxiv_2510_14708
