module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwangsu Lee, "Adaptive Chosen-Ciphertext
   Security of Distributed Broadcast Encryption", arXiv:2506.10338,
   https://arxiv.org/abs/2506.10338. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.Encryption.Cipher
public import CslibFrontier.Crypto.Computational.Signature.Scheme
public import CslibFrontier.Crypto.Game.HiddenBit
public import CslibFrontier.Crypto.Negligible
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Crypto.Computational.DiffieHellman.Finite
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Fintype.Card
import Mathlib.FieldTheory.Finite.Basic

/-!
# Cryptographic Primitives for Adaptive CCA-Secure Distributed Broadcast Encryption

This module formalizes Section 2 ("Preliminaries") of Kwangsu Lee, *Adaptive Chosen-Ciphertext
Security of Distributed Broadcast Encryption* (`arXiv:2506.10338`):

- Section 2.1: Asymmetric prime-order bilinear groups `(p, G₁, G₂, GT, e)` (written additively as
  `ZMod p`-modules, following `CslibFrontier.Crypto.Computational.DiffieHellman.Finite`) and
  Assumption 1 (the `ℓ`-Bilinear Diffie–Hellman Exponent, `ℓ`-BDHE, assumption).
- Keyed collision-resistant hash functions (CRHF) and key-derivation functions (KDF) used in the
  semi-static security analysis of Section 5.1.
- Section 2.2 (Definitions 2.1 and 2.2, `def:ske-omi-sec`): Symmetric key encryption (SKE) built
  directly on `Cslib.Crypto.Cipher`, and one-message indistinguishability (OMI) via
  `Cslib.Crypto.Cipher.oneTimeExperiment` and `Cslib.Crypto.Experiment.guessBit`.
- Section 2.3 (Definitions 2.3 and 2.4, `def:ots-suf-sec`): One-time signature (OTS) schemes built
  directly on `Cslib.Crypto.Signature.Scheme`, and one-time strong unforgeability (SUF) via
  `Cslib.Crypto.forgeExperiment` with `Cslib.Crypto.Signer.oneTime` and `Cslib.Crypto.freshPair`.

## Main definitions

- `Papers.arxiv_2506_10338.BilinearGroup`: asymmetric prime-order bilinear group `(p, G₁, G₂,
  GT, e)` with non-degenerate bilinear pairing `e : G₁ →ₗ[ZMod p] G₂ →ₗ[ZMod p] GT`.
- `Papers.arxiv_2506_10338.BDHEInstance`, `bdheRealExperiment`, `bdheRandExperiment`,
  `bdheAdvantage`: asymmetric `ℓ`-BDHE challenge tuple and distinguishing advantage (Assumption 1
  and Section 5.1).
- `Papers.arxiv_2506_10338.crhfExperiment`, `crhfAdvantage`: collision-finding experiment for a
  keyed hash family.
- `Papers.arxiv_2506_10338.kdfRealExperiment`, `kdfRandExperiment`, `kdfAdvantage`: key
  derivation distinguishing experiment for `H₂ : GT → K`.
- `Papers.arxiv_2506_10338.SKEScheme`, `omiWorld`, `omiExperiment`, `omiAdvantage`: symmetric
  key encryption and one-message indistinguishability (Definitions 2.1–2.2).
- `Papers.arxiv_2506_10338.OTSScheme`, `otsSufExperiment`, `otsSufAdvantage`: one-time signature
  and strong unforgeability (Definitions 2.3–2.4).
-/

public section

namespace Papers.arxiv_2506_10338

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### Section 2.1: Asymmetric Bilinear Groups -/

/-- An asymmetric prime-order bilinear group `(p, G₁, G₂, GT, e)` with generators `g₁ ∈ G₁`,
`g₂ ∈ G₂` and non-degenerate `ZMod p`-bilinear pairing `e : G₁ →ₗ[ZMod p] G₂ →ₗ[ZMod p] GT`.
Groups are written additively as `ZMod p`-modules so textbook `g^a` is `a • g`. -/
structure BilinearGroup (p : ℕ) [Fact p.Prime] (G₁ G₂ GT : Type)
    [AddCommGroup G₁] [AddCommGroup G₂] [AddCommGroup GT]
    [Module (ZMod p) G₁] [Module (ZMod p) G₂] [Module (ZMod p) GT]
    [Fintype G₁] [Fintype G₂] [Fintype GT] where
  /-- Generator `g` of `G₁`. -/
  g₁ : G₁
  /-- Generator `ĝ` of `G₂`. -/
  g₂ : G₂
  /-- Bilinear pairing `e : G₁ × G₂ → GT`. -/
  e : G₁ →ₗ[ZMod p] G₂ →ₗ[ZMod p] GT
  /-- `G₁` has prime order `p`. -/
  card₁ : Fintype.card G₁ = p
  /-- `G₂` has prime order `p`. -/
  card₂ : Fintype.card G₂ = p
  /-- `GT` has prime order `p`. -/
  cardT : Fintype.card GT = p
  /-- `g₁` is a non-identity generator of `G₁`. -/
  g₁_ne_zero : g₁ ≠ 0
  /-- `g₂` is a non-identity generator of `G₂`. -/
  g₂_ne_zero : g₂ ≠ 0
  /-- Non-degeneracy: `e(g₁, g₂)` has order `p` (is non-zero in the prime-order group `GT`). -/
  nondegenerate : e g₁ g₂ ≠ 0

namespace BilinearGroup

section AlgebraicProperties

variable {p : ℕ} [Fact p.Prime] {G₁ G₂ GT : Type}
  [AddCommGroup G₁] [AddCommGroup G₂] [AddCommGroup GT]
  [Module (ZMod p) G₁] [Module (ZMod p) G₂] [Module (ZMod p) GT]
  [Fintype G₁] [Fintype G₂] [Fintype GT]
  (bg : BilinearGroup p G₁ G₂ GT)

/-- Target generator `e(g₁, g₂) ∈ GT`. -/
@[expose] def gt : GT := bg.e bg.g₁ bg.g₂

/-- Scalar multiplication by `g₁` is injective on `ZMod p`. -/
theorem smul_g₁_injective : Function.Injective (fun a : ZMod p ↦ a • bg.g₁) := by
  intro a b hab
  dsimp only at hab
  have hsub : (a - b) • bg.g₁ = 0 := by rw [sub_smul, hab, sub_self]
  rcases smul_eq_zero.mp hsub with h | h
  · exact sub_eq_zero.mp h
  · exact absurd h bg.g₁_ne_zero

/-- Scalar multiplication by `g₂` is injective on `ZMod p`. -/
theorem smul_g₂_injective : Function.Injective (fun a : ZMod p ↦ a • bg.g₂) := by
  intro a b hab
  dsimp only at hab
  have hsub : (a - b) • bg.g₂ = 0 := by rw [sub_smul, hab, sub_self]
  rcases smul_eq_zero.mp hsub with h | h
  · exact sub_eq_zero.mp h
  · exact absurd h bg.g₂_ne_zero

/-- Scalar multiplication by `e(g₁, g₂)` is injective on `ZMod p`. -/
theorem smul_gt_injective : Function.Injective (fun a : ZMod p ↦ a • bg.gt) := by
  intro a b hab
  dsimp only at hab
  have hsub : (a - b) • bg.gt = 0 := by rw [sub_smul, hab, sub_self]
  rcases smul_eq_zero.mp hsub with h | h
  · exact sub_eq_zero.mp h
  · exact absurd h bg.nondegenerate

/-- `a ↦ a • g₁` is a bijection `ZMod p → G₁`. -/
theorem smul_g₁_bijective : Function.Bijective (fun a : ZMod p ↦ a • bg.g₁) := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨bg.smul_g₁_injective, by rw [ZMod.card, bg.card₁]⟩

/-- `a ↦ a • g₂` is a bijection `ZMod p → G₂`. -/
theorem smul_g₂_bijective : Function.Bijective (fun a : ZMod p ↦ a • bg.g₂) := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨bg.smul_g₂_injective, by rw [ZMod.card, bg.card₂]⟩

/-- `a ↦ a • e(g₁, g₂)` is a bijection `ZMod p → GT`. -/
theorem smul_gt_bijective : Function.Bijective (fun a : ZMod p ↦ a • bg.gt) := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨bg.smul_gt_injective, by rw [ZMod.card, bg.cardT]⟩

/-- Every element of `G₁` has a unique discrete logarithm base `g₁`. -/
theorem exists_dlog₁ (u : G₁) : ∃ a : ZMod p, a • bg.g₁ = u :=
  bg.smul_g₁_bijective.2 u

/-- Every element of `G₂` has a unique discrete logarithm base `g₂`. -/
theorem exists_dlog₂ (v : G₂) : ∃ b : ZMod p, b • bg.g₂ = v :=
  bg.smul_g₂_bijective.2 v

/-- Every element of `GT` has a unique discrete logarithm base `e(g₁, g₂)`. -/
theorem exists_dlogT (w : GT) : ∃ c : ZMod p, c • bg.gt = w :=
  bg.smul_gt_bijective.2 w

/-- Bilinearity of `e`: `e(a • u, b • v) = (a * b) • e(u, v)`. -/
theorem pairing_smul (a b : ZMod p) (u : G₁) (v : G₂) :
    bg.e (a • u) (b • v) = (a * b) • bg.e u v := by
  simp only [map_smul, LinearMap.smul_apply, smul_smul, mul_comm]

/-- Left-right scalar symmetry of the bilinear pairing: `e(a • u, v) = e(u, a • v)`. -/
theorem pairing_smul_comm (a : ZMod p) (u : G₁) (v : G₂) :
    bg.e (a • u) v = bg.e u (a • v) := by
  simp only [map_smul, LinearMap.smul_apply]

/-- Pairing with the generator `g₂` is injective in the first argument. -/
theorem pairing_eq_iff_left (u₁ u₂ : G₁) :
    bg.e u₁ bg.g₂ = bg.e u₂ bg.g₂ ↔ u₁ = u₂ := by
  constructor
  · intro h
    obtain ⟨a₁, rfl⟩ := bg.exists_dlog₁ u₁
    obtain ⟨a₂, rfl⟩ := bg.exists_dlog₁ u₂
    rw [map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply] at h
    have ha : a₁ = a₂ := bg.smul_gt_injective h
    rw [ha]
  · intro h; rw [h]

/-- Pairing with the generator `g₁` is injective in the second argument. -/
theorem pairing_eq_iff_right (v₁ v₂ : G₂) :
    bg.e bg.g₁ v₁ = bg.e bg.g₁ v₂ ↔ v₁ = v₂ := by
  constructor
  · intro h
    obtain ⟨b₁, rfl⟩ := bg.exists_dlog₂ v₁
    obtain ⟨b₂, rfl⟩ := bg.exists_dlog₂ v₂
    rw [map_smul, map_smul] at h
    have hb : b₁ = b₂ := bg.smul_gt_injective h
    rw [hb]
  · intro h; rw [h]

end AlgebraicProperties

/-- Concrete canonical bilinear group on `ZMod p` for any prime `p`, using field multiplication as
the non-degenerate bilinear map. Used for non-vacuity and sharpness witnesses. -/
def zmod (p : ℕ) [Fact p.Prime] : BilinearGroup p (ZMod p) (ZMod p) (ZMod p) where
  g₁ := 1
  g₂ := 1
  e := LinearMap.mul (ZMod p) (ZMod p)
  card₁ := ZMod.card p
  card₂ := ZMod.card p
  cardT := ZMod.card p
  g₁_ne_zero := one_ne_zero
  g₂_ne_zero := one_ne_zero
  nondegenerate := by simp

end BilinearGroup

/-! ### Assumption 1: Asymmetric `ℓ`-BDHE Assumption -/

/-- Valid exponent indices `k` for `g^{a^k}` in an asymmetric `ℓ`-BDHE challenge tuple:
`1 ≤ k ≤ 2ℓ` with `k ≠ ℓ + 1`. -/
abbrev BDHEIndex (ℓ : ℕ) : Type :=
  {k : Fin (2 * ℓ + 1) // 1 ≤ k.val ∧ k.val ≠ ℓ + 1}

/-- Challenge input `(D, Z)` for the asymmetric `ℓ`-BDHE assumption in a bilinear group
`(p, G₁, G₂, GT, e)`, matching the reduction tuple used in Section 5.1 (`thm:dbe-sscca-sec`):
`{a^k • g₁}_{1 ≤ k ≠ ℓ+1 ≤ 2ℓ}`, `b • g₁`, `{a^k • g₂}_{1 ≤ k ≤ ℓ}`, `b • g₂`, and `Z ∈ GT`. -/
structure BDHEInstance (ℓ : ℕ) (G₁ G₂ GT : Type) where
  /-- Powers `a^k • g₁` for `1 ≤ k ≠ ℓ + 1 ≤ 2ℓ`. -/
  g1Pow : BDHEIndex ℓ → G₁
  /-- Challenge element `b • g₁`. -/
  g1b : G₁
  /-- Powers `a^(k+1) • g₂` for `0 ≤ k < ℓ` (representing `1 ≤ k' ≤ ℓ`). -/
  g2Pow : Fin ℓ → G₂
  /-- Challenge element `b • g₂`. -/
  g2b : G₂
  /-- Target challenge element `Z ∈ GT` (either `(a^(ℓ+1) * b) • e(g₁, g₂)` or random). -/
  challenge : GT

section BDHE

variable {p : ℕ} [Fact p.Prime] {G₁ G₂ GT : Type}
  [AddCommGroup G₁] [AddCommGroup G₂] [AddCommGroup GT]
  [Module (ZMod p) G₁] [Module (ZMod p) G₂] [Module (ZMod p) GT]
  [Fintype G₁] [Fintype G₂] [Fintype GT]

/-- Construct an `ℓ`-BDHE tuple from exponents `(a, b)` and target element `Z`. -/
@[expose, simps] def mkBDHEInstance (bg : BilinearGroup p G₁ G₂ GT) (ℓ : ℕ)
    (a b : ZMod p) (z : GT) : BDHEInstance ℓ G₁ G₂ GT where
  g1Pow k := (a ^ k.1.val) • bg.g₁
  g1b := b • bg.g₁
  g2Pow k := (a ^ (k.val + 1)) • bg.g₂
  g2b := b • bg.g₂
  challenge := z

/-- Real `ℓ`-BDHE experiment: `Z = (a^(ℓ+1) * b) • e(g₁, g₂)`. -/
@[expose] noncomputable def bdheRealExperiment (bg : BilinearGroup p G₁ G₂ GT) (ℓ : ℕ)
    (A : BDHEInstance ℓ G₁ G₂ GT → ProbComp Bool) : Experiment := do
  let a ← $ᵗ ZMod p
  let b ← $ᵗ ZMod p
  A (mkBDHEInstance bg ℓ a b ((a ^ (ℓ + 1) * b) • bg.gt))

/-- Random `ℓ`-BDHE experiment: `Z = c • e(g₁, g₂)` for independent uniform `c ∈ ZMod p`. -/
@[expose] noncomputable def bdheRandExperiment (bg : BilinearGroup p G₁ G₂ GT) (ℓ : ℕ)
    (A : BDHEInstance ℓ G₁ G₂ GT → ProbComp Bool) : Experiment := do
  let a ← $ᵗ ZMod p
  let b ← $ᵗ ZMod p
  let c ← $ᵗ ZMod p
  A (mkBDHEInstance bg ℓ a b (c • bg.gt))

/-- Distinguishing advantage of `A` against the `ℓ`-BDHE problem (Assumption 1):
`|Pr[A(D, Z₀) = true] - Pr[A(D, Z₁) = true]|`. -/
@[expose] noncomputable def bdheAdvantage (bg : BilinearGroup p G₁ G₂ GT) (ℓ : ℕ)
    (A : BDHEInstance ℓ G₁ G₂ GT → ProbComp Bool) : ℝ≥0 :=
  Experiment.advantage (bdheRealExperiment bg ℓ A) (bdheRandExperiment bg ℓ A)

/-- Evaluation law for `bdheRealExperiment`. -/
theorem eval_bdheRealExperiment (bg : BilinearGroup p G₁ G₂ GT) (ℓ : ℕ)
    (A : BDHEInstance ℓ G₁ G₂ GT → ProbComp Bool) :
    ProbComp.eval (bdheRealExperiment bg ℓ A) =
      (PMF.uniformOfFintype (ZMod p)).bind fun a ↦
        (PMF.uniformOfFintype (ZMod p)).bind fun b ↦
          ProbComp.eval (A (mkBDHEInstance bg ℓ a b ((a ^ (ℓ + 1) * b) • bg.gt))) := by
  simp only [bdheRealExperiment, ProbComp.eval_bind, ProbComp.eval_uniform]

/-- In `bdheRandExperiment`, sampling `c • e(g₁, g₂)` for uniform `c : ZMod p` has the same
distribution as sampling `Z` uniformly from `GT`. -/
theorem eval_bdheRandExperiment_eq_uniform (bg : BilinearGroup p G₁ G₂ GT) (ℓ : ℕ)
    (A : BDHEInstance ℓ G₁ G₂ GT → ProbComp Bool) :
    have : Nonempty GT := ⟨bg.gt⟩
    ProbComp.eval (bdheRandExperiment bg ℓ A) =
      (PMF.uniformOfFintype (ZMod p)).bind fun a ↦
        (PMF.uniformOfFintype (ZMod p)).bind fun b ↦
          (PMF.uniformOfFintype GT).bind fun z ↦
            ProbComp.eval (A (mkBDHEInstance bg ℓ a b z)) := by
  have : Nonempty GT := ⟨bg.gt⟩
  simp only [bdheRandExperiment, ProbComp.eval_bind, ProbComp.eval_uniform]
  congr 1; funext a
  congr 1; funext b
  exact Cslib.Crypto.uniformOfFintype_bind_smul bg.smul_gt_bijective
    (fun z ↦ ProbComp.eval (A (mkBDHEInstance bg ℓ a b z)))

end BDHE

/-! ### Collision-Resistant Hash Functions (CRHF) and Key Derivation (KDF) -/

/-- Collision-finding experiment for a keyed hash function family `H : HK → X → Y`: sample a hash
key `hk ← genHK`, run `A hk` to get `(x₁, x₂)`, and accept iff `x₁ ≠ x₂ ∧ H hk x₁ = H hk x₂`. -/
@[expose] def crhfExperiment {HK X Y : Type} [DecidableEq X] [DecidableEq Y]
    (genHK : ProbComp HK) (H : HK → X → Y) (A : HK → ProbComp (X × X)) : Experiment := do
  let hk ← genHK
  let (x₁, x₂) ← A hk
  return decide (x₁ ≠ x₂ ∧ H hk x₁ = H hk x₂)

/-- Collision-finding advantage of `A` against a keyed hash function family `(genHK, H)`. -/
@[expose] noncomputable def crhfAdvantage {HK X Y : Type} [DecidableEq X] [DecidableEq Y]
    (genHK : ProbComp HK) (H : HK → X → Y) (A : HK → ProbComp (X × X)) : ℝ≥0 :=
  Experiment.succProbability (crhfExperiment genHK H A)

/-- Evaluation law for `crhfExperiment`. -/
theorem eval_crhfExperiment {HK X Y : Type} [DecidableEq X] [DecidableEq Y]
    (genHK : ProbComp HK) (H : HK → X → Y) (A : HK → ProbComp (X × X)) :
    ProbComp.eval (crhfExperiment genHK H A) =
      (ProbComp.eval genHK).bind fun hk ↦
        (ProbComp.eval (A hk)).bind fun x ↦
          PMF.pure (decide (x.1 ≠ x.2 ∧ H hk x.1 = H hk x.2)) := by
  simp only [crhfExperiment, ProbComp.eval_bind, ProbComp.eval_pure]

/-- Real coercion of `crhfAdvantage` as the success probability of `crhfExperiment`. -/
theorem coe_crhfAdvantage {HK X Y : Type} [DecidableEq X] [DecidableEq Y]
    (genHK : ProbComp HK) (H : HK → X → Y) (A : HK → ProbComp (X × X)) :
    (crhfAdvantage genHK H A : ℝ) = (ProbComp.eval (crhfExperiment genHK H A) true).toReal :=
  Experiment.coe_succProbability (crhfExperiment genHK H A)

/-- Real KDF experiment for `H₂ : HK₂ → GT → K`: sample `hk₂ ← genHK₂` and `R ← $ᵗ GT`, and feed
`(hk₂, H₂ hk₂ R)` to `D`. -/
@[expose] noncomputable def kdfRealExperiment {HK₂ GT K : Type} [Fintype GT] [Nonempty GT]
    (genHK₂ : ProbComp HK₂) (H₂ : HK₂ → GT → K) (D : HK₂ → K → ProbComp Bool) : Experiment := do
  let hk₂ ← genHK₂
  let r ← $ᵗ GT
  D hk₂ (H₂ hk₂ r)

/-- Ideal KDF experiment: sample `hk₂ ← genHK₂` and uniform `k ← $ᵗ K`, and feed `(hk₂, k)` to
`D`. -/
@[expose] noncomputable def kdfRandExperiment {HK₂ K : Type} [Fintype K] [Nonempty K]
    (genHK₂ : ProbComp HK₂) (D : HK₂ → K → ProbComp Bool) : Experiment := do
  let hk₂ ← genHK₂
  let k ← $ᵗ K
  D hk₂ k

/-- Distinguishing advantage of `D` between `(hk₂, H₂ hk₂ R)` and `(hk₂, U_K)`. -/
@[expose] noncomputable def kdfAdvantage {HK₂ GT K : Type}
    [Fintype GT] [Nonempty GT] [Fintype K] [Nonempty K]
    (genHK₂ : ProbComp HK₂) (H₂ : HK₂ → GT → K) (D : HK₂ → K → ProbComp Bool) : ℝ≥0 :=
  Experiment.advantage (kdfRealExperiment genHK₂ H₂ D) (kdfRandExperiment genHK₂ D)

/-- Evaluation law for `kdfRealExperiment`. -/
theorem eval_kdfRealExperiment {HK₂ GT K : Type} [Fintype GT] [Nonempty GT]
    (genHK₂ : ProbComp HK₂) (H₂ : HK₂ → GT → K) (D : HK₂ → K → ProbComp Bool) :
    ProbComp.eval (kdfRealExperiment genHK₂ H₂ D) =
      (ProbComp.eval genHK₂).bind fun hk₂ ↦
        (PMF.uniformOfFintype GT).bind fun r ↦ ProbComp.eval (D hk₂ (H₂ hk₂ r)) := by
  simp only [kdfRealExperiment, ProbComp.eval_bind, ProbComp.eval_uniform]

/-- Evaluation law for `kdfRandExperiment`. -/
theorem eval_kdfRandExperiment {HK₂ K : Type} [Fintype K] [Nonempty K]
    (genHK₂ : ProbComp HK₂) (D : HK₂ → K → ProbComp Bool) :
    ProbComp.eval (kdfRandExperiment genHK₂ D) =
      (ProbComp.eval genHK₂).bind fun hk₂ ↦
        (PMF.uniformOfFintype K).bind fun k ↦ ProbComp.eval (D hk₂ k) := by
  simp only [kdfRandExperiment, ProbComp.eval_bind, ProbComp.eval_uniform]

/-- Real coercion of `kdfAdvantage` as the absolute difference between real and ideal KDF games. -/
theorem coe_kdfAdvantage {HK₂ GT K : Type}
    [Fintype GT] [Nonempty GT] [Fintype K] [Nonempty K]
    (genHK₂ : ProbComp HK₂) (H₂ : HK₂ → GT → K) (D : HK₂ → K → ProbComp Bool) :
    (kdfAdvantage genHK₂ H₂ D : ℝ) =
      |Pr[kdfRealExperiment genHK₂ H₂ D] - Pr[kdfRandExperiment genHK₂ D]| :=
  Experiment.coe_advantage (kdfRealExperiment genHK₂ H₂ D) (kdfRandExperiment genHK₂ D)

/-- If `H₂ hk₂` maps uniform `GT` to uniform `K` for every supported key `hk₂`, then the KDF
advantage of every distinguisher is identically zero. -/
theorem kdfAdvantage_eq_zero_of_uniform {HK₂ GT K : Type}
    [Fintype GT] [Nonempty GT] [Fintype K] [Nonempty K]
    {genHK₂ : ProbComp HK₂} {H₂ : HK₂ → GT → K}
    (hunif : ∀ hk₂ ∈ (ProbComp.eval genHK₂).support,
      (PMF.uniformOfFintype GT).map (H₂ hk₂) = PMF.uniformOfFintype K)
    (D : HK₂ → K → ProbComp Bool) :
    kdfAdvantage genHK₂ H₂ D = 0 := by
  have heq : ProbComp.eval (kdfRealExperiment genHK₂ H₂ D) =
      ProbComp.eval (kdfRandExperiment genHK₂ D) := by
    simp only [kdfRealExperiment, kdfRandExperiment, ProbComp.eval_bind, ProbComp.eval_uniform]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun hk₂ hhk₂ ↦ ?_
    rw [← hunif hk₂ hhk₂, PMF.bind_map]
    rfl
  simp only [kdfAdvantage, Experiment.advantage, heq, Game.advantage_self]

/-! ### Section 2.2: Symmetric Key Encryption and One-Message Indistinguishability -/

/-- Definition 2.1 (Symmetric Key Encryption): key generation `genKey`, probabilistic encryption
`cipher.encrypt`, and decryption `cipher.decrypt` returning `Option M` (`none` models `⊥`),
together with the equal-length admissibility predicate `validLen` (modeling `|M₀*| = |M₁*|`). -/
structure SKEScheme (K M C : Type) where
  /-- Key generation algorithm `GenKey`. -/
  genKey : ProbComp K
  /-- Underlying symmetric cipher `(Encrypt, Decrypt)` from `Cslib.Crypto.Cipher`. -/
  cipher : Cipher K M C
  /-- Message length compatibility predicate `|M₀*| = |M₁*|`. -/
  validLen : M → M → Bool

namespace SKEScheme

variable {K M C σ : Type}

/-- Correctness of an SKE scheme (Definition 2.1): for every generated key `k`, message `m`, and
ciphertext `c` produced by `Encrypt(k, m)`, `Decrypt(k, c) = some m`. -/
def Correct (S : SKEScheme K M C) : Prop :=
  ∀ k ∈ (ProbComp.eval S.genKey).support, ∀ m,
    ∀ c ∈ (ProbComp.eval (S.cipher.encrypt k m)).support, S.cipher.decrypt k c = some m

/-- Any `Cslib.Crypto.Cipher.Correct` cipher yields a correct `SKEScheme`. -/
theorem correct_of_cipher_correct {S : SKEScheme K M C} (h : S.cipher.Correct) : S.Correct :=
  fun k _ m c hc ↦ h k m c hc

/-- Two-stage OMI adversary (Definition 2.2, `def:ske-omi-sec`), reusing `Cslib.Crypto.TwoStage`. -/
abbrev OMIAdversary (M C σ : Type) : Type :=
  TwoStage Unit (MessagePair M) C Bool σ

/-- One-message indistinguishability world for fixed bit `b` (reusing `Cipher.oneTimeExperiment`).
-/
@[expose] def omiWorld (S : SKEScheme K M C) (A : OMIAdversary M C σ) (b : Bool) : Experiment :=
  S.cipher.oneTimeExperiment S.genKey S.validLen A b

/-- Evaluation law for `SKEScheme.omiWorld`. -/
theorem eval_omiWorld (S : SKEScheme K M C) (A : OMIAdversary M C σ) (b : Bool) :
    ProbComp.eval (omiWorld S A b) =
      (ProbComp.eval S.genKey).bind fun k ↦
        ProbComp.eval (lrExperiment (fun _ ↦ S.validLen) (fun _ ↦ S.cipher.encrypt k) A b ()) := by
  simp only [omiWorld, Cipher.oneTimeExperiment, ProbComp.eval_bind]

/-- Definition 2.2 (`def:ske-omi-sec`): the one-message indistinguishability (OMI) bit-guessing
experiment `μ ← {0, 1}`, encrypt `M_μ*`, output `μ' == μ`. -/
@[expose] noncomputable def omiExperiment (S : SKEScheme K M C) (A : OMIAdversary M C σ) :
    Experiment :=
  Experiment.guessBit (omiWorld S A)

/-- OMI guessing advantage `Adv^{OMI}_{SKE, A} = |Pr[μ = μ'] - 1/2|` (Definition 2.2). -/
@[expose] noncomputable def omiAdvantage (S : SKEScheme K M C) (A : OMIAdversary M C σ) : ℝ≥0 :=
  Game.guessingAdvantage (ProbComp.eval (omiExperiment S A))

/-- Exact bridge between the two-world distinguishing advantage and twice the OMI guessing
advantage. -/
theorem two_mul_omiAdvantage_eq (S : SKEScheme K M C) (A : OMIAdversary M C σ) :
    2 * omiAdvantage S A = Experiment.advantage (omiWorld S A false) (omiWorld S A true) :=
  (Experiment.advantage_eq_two_mul_guessingAdvantage_guessBit (omiWorld S A)).symm

end SKEScheme

/-! ### Section 2.3: One-Time Signatures and Strong Unforgeability -/

/-- Definition 2.3 (One-Time Signature): directly reuses `Cslib.Crypto.Signature.Scheme`. -/
abbrev OTSScheme (VK SK M Sig : Type) : Type :=
  Signature.Scheme VK SK M Sig

/-- One-time signature forger receiving `VK`, querying a signing oracle, and outputting `(M*, σ*)`.
Directly reuses `Cslib.Crypto.Signature.Forger`. -/
abbrev OTSForger (VK M Sig : Type) : Type :=
  Signature.Forger VK M Sig

/-- Correctness of an OTS scheme (Definition 2.3): directly reuses
`Cslib.Crypto.Signature.Scheme.Correct`. -/
abbrev OTSScheme.Correct {VK SK M Sig : Type} (S : OTSScheme VK SK M Sig) : Prop :=
  Signature.Scheme.Correct S

/-- Definition 2.4 (`def:ots-suf-sec`): strong unforgeability (SUF) experiment for a one-time
signature scheme, built directly on `Cslib.Crypto.forgeExperiment` with `Signer.oneTime` (at most
one signing query) and `freshPair` (`(M*, σ*) ≠ (M, σ)`). -/
@[expose] def otsSufExperiment {VK SK M Sig : Type} [Inhabited Sig] [DecidableEq M]
    [DecidableEq Sig] (S : OTSScheme VK SK M Sig) (A : OTSForger VK M Sig) : Experiment :=
  forgeExperiment S.keyGen (Signer.ofSign S.sign).oneTime (fun pk _ ↦ S.verify pk) freshPair A

/-- Evaluation law for `otsSufExperiment`. -/
theorem eval_otsSufExperiment {VK SK M Sig : Type} [Inhabited Sig] [DecidableEq M]
    [DecidableEq Sig] (S : OTSScheme VK SK M Sig) (A : OTSForger VK M Sig) :
    ProbComp.eval (otsSufExperiment S A) =
      (ProbComp.eval S.keyGen).bind fun ⟨vk, sk⟩ ↦
        (ProbComp.eval ((A vk).runLogWith ((Signer.ofSign S.sign).oneTime sk))).map
          fun ⟨⟨m, sig⟩, log⟩ ↦ S.verify vk m sig && freshPair m sig log :=
  eval_forgeExperiment_eq S.keyGen (Signer.ofSign S.sign).oneTime
    (fun pk _ ↦ S.verify pk) freshPair A

/-- One-time strong unforgeability advantage `Adv^{SUF}_{OTS, A} = Pr[C = 1]` (Definition 2.4). -/
@[expose] noncomputable def otsSufAdvantage {VK SK M Sig : Type} [Inhabited Sig] [DecidableEq M]
    [DecidableEq Sig] (S : OTSScheme VK SK M Sig) (A : OTSForger VK M Sig) : ℝ≥0 :=
  Experiment.succProbability (otsSufExperiment S A)

end Papers.arxiv_2506_10338
