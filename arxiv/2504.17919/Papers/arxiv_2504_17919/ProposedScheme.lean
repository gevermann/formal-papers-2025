module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennady Khalimov, Yevgen Kotukh, "Secured
   Encryption scheme based on the Ree groups", arXiv:2504.17919,
   https://arxiv.org/abs/2504.17919. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Protocols.PKE.ExplicitCoin
public import CslibFrontier.Languages.Probabilistic.Basic
public import Papers.arxiv_2504_17919.GeneralScheme
public import Papers.arxiv_2504_17919.LogarithmicSignature
public import Papers.arxiv_2504_17919.ReeGroup

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.Ring

/-!
# Proposed 3-Component Bonded-Key Ree-Group Encryption Scheme

This module formalizes the proposed 3-component encryption scheme over the entire Sylow 3-subgroup
`Q(q)` of the small Ree group `Ree(q)`, following `paper.md`
(arXiv:2504.17919, Section "PROPOSED APPROACH", lines 119–242).

## Main definitions

- `Papers.arxiv_2504_17919.ReeKeySpace`: ephemeral key space `A₁ × A₂ × A₃` of size `q^3`.
- `Papers.arxiv_2504_17919.ProposedPublicKey`, `ProposedKeyPair`, `ProposedCiphertext`: public
  key, full key pair (with standing validity predicate `ProposedKeyPair.IsValid`), and ciphertext
  `(z₁, z₂, z₃)` over the full group `Q(q)`.
- `Papers.arxiv_2504_17919.projVProd`, `projWProd`, `projWSProd`: the coordinate-projection
  cover products (`paper.md:169–170, 186`).
- `Papers.arxiv_2504_17919.proposedEncrypt`, `proposedRecoverKey`, `proposedDecrypt`: encryption
  and 3-stage decryption algorithms (`paper.md:153–241`).
- `Papers.arxiv_2504_17919.proposedExplicitCoinPKE`: packaging of the scheme into CslibFrontier's
  canonical `Cslib.Crypto.Protocols.ExplicitCoinPKE` interface.

## Main results

- `proposed_z2_v_eq` and `proposed_z3_v_eq`: exact first-coordinate formulas for `z₂` and `z₃`
  (`paper.md:175, 190`).
- `proposed_step1_C_v`, `proposed_step2_C_eq`, `proposed_step3_C_eq`: exact 3-stage algebraic
  recovery of `w₁(a₁)`, `w₂(a₂)`, and `w₃(a₃)` (`paper.md:198–237`).
- `proposed_recoverKey_eq` and `proposed_decrypt_encrypt`: unconditional exact key and message
  recovery (`paper.md:238–241`).
- `proposed_z2_z3_injective`: unconditional injectivity of `a ↦ (z₂(a), z₃(a))`.
- `proposedExplicitCoinPKE_deltaCorrect_zero`: perfect (`δ = 0`) correctness in the
  `Cslib.Crypto.Protocols.ExplicitCoinPKE` framework.
- `concreteProposedKeyPairF27_isValid`: non-degenerate concrete key-pair witness over
  `GaloisField 3 3` (`n = 1`, `q = 27`, `h₁ = h₂ = h₃ = 3`, `μ = (3, 3, 3)`).
-/

public section

namespace Papers.arxiv_2504_17919

/-- The 3-component ephemeral key space `a = (a₁, a₂, a₃)` (`paper.md:154`). -/
abbrev ReeKeySpace {h₁ h₂ h₃ : ℕ}
    (μ₁ : Fin h₁ → ℕ) (μ₂ : Fin h₂ → ℕ) (μ₃ : Fin h₃ → ℕ) : Type :=
  CoverIndex μ₁ × CoverIndex μ₂ × CoverIndex μ₃

/-- First-coordinate projection product `∏_{i=1}^{h} U(v_{ij_v}, 0, 0)` (overloaded as
`φ₁(v_t'(a_t))` in `paper.md:169`). -/
def projVProd {F : Type*} [CommRing F] [CharP F 3] {n h : ℕ} {μ : Fin h → ℕ}
    (v : GroupCover (ReeSylow F n) h μ) (a : CoverIndex μ) : ReeSylow F n :=
  (v.map ReeSylow.projV).evalProd a

/-- Second-coordinate projection product `∏_{i=1}^{h} U(0, v_{ij_w}, 0)` (overloaded as
`φ₂(v_t'(a_t))` in `paper.md:170`). -/
def projWProd {F : Type*} [CommRing F] [CharP F 3] {n h : ℕ} {μ : Fin h → ℕ}
    (v : GroupCover (ReeSylow F n) h μ) (a : CoverIndex μ) : ReeSylow F n :=
  (v.map ReeSylow.projW).evalProd a

/-- `(w, σ)`-coordinate projection product `∏_{i=1}^{h} U(0, v_{ij_w}, v_{ij_σ})`
(`paper.md:186`). -/
def projWSProd {F : Type*} [CommRing F] [CharP F 3] {n h : ℕ} {μ : Fin h → ℕ}
    (v : GroupCover (ReeSylow F n) h μ) (a : CoverIndex μ) : ReeSylow F n :=
  (v.map ReeSylow.projWS).evalProd a

/-- The `v`-coordinate of `projVProd v a` is `coverSumV v a` (`paper.md:169`). -/
theorem projVProd_v {F : Type*} [CommRing F] [CharP F 3] {n h : ℕ} {μ : Fin h → ℕ}
    (v : GroupCover (ReeSylow F n) h μ) (a : CoverIndex μ) :
    (projVProd v a).v = coverSumV v a := by
  rw [projVProd, evalProd_v_eq_coverSumV, coverSumV_eq_sum, coverSumV_eq_sum]
  simp

/-- Exact evaluation `projWProd v a = U(0, coverSumW v a, 0)` (`paper.md:170`). -/
theorem projWProd_eq {F : Type*} [CommRing F] [CharP F 3] {n h : ℕ} {μ : Fin h → ℕ}
    (v : GroupCover (ReeSylow F n) h μ) (a : CoverIndex μ) :
    projWProd v a = ⟨0, coverSumW v a, 0⟩ := by
  rw [projWProd, evalProd_of_v_eq_zero _ _ (fun _ ↦ by simp)]
  ext
  · rfl
  · simp [coverSumW_eq_sum]
  · simp [coverSumS_eq_sum]

/-- Exact evaluation `projWSProd v a = U(0, coverSumW v a, coverSumS v a)` (`paper.md:186`). -/
theorem projWSProd_eq {F : Type*} [CommRing F] [CharP F 3] {n h : ℕ} {μ : Fin h → ℕ}
    (v : GroupCover (ReeSylow F n) h μ) (a : CoverIndex μ) :
    projWSProd v a = ⟨0, coverSumW v a, coverSumS v a⟩ := by
  rw [projWSProd, evalProd_of_v_eq_zero _ _ (fun _ ↦ by simp)]
  ext
  · rfl
  · simp [coverSumW_eq_sum]
  · simp [coverSumS_eq_sum]

/-- Public key of the proposed 3-component bonded-key Ree-group encryption scheme
(`paper.md:152, 156`, correcting the typo `(v_t, w_t)` in line 152 to `(v_t, ζ_t)`). -/
@[ext]
structure ProposedPublicKey (F : Type*) (n h₁ : ℕ) (μ₁ : Fin h₁ → ℕ)
    (h₂ : ℕ) (μ₂ : Fin h₂ → ℕ) (h₃ : ℕ) (μ₃ : Fin h₃ → ℕ) where
  /-- First random cover `v_{(1)}` in `Q(q)`. -/
  v₁ : GroupCover (ReeSylow F n) h₁ μ₁
  /-- Second random cover `v_{(2)}` in `Q(q)`. -/
  v₂ : GroupCover (ReeSylow F n) h₂ μ₂
  /-- Third random cover `v_{(3)}` in `Q(q)`. -/
  v₃ : GroupCover (ReeSylow F n) h₃ μ₃
  /-- First masked public cover `ζ_{(1)}`. -/
  ζ₁ : GroupCover (ReeSylow F n) h₁ μ₁
  /-- Second masked public cover `ζ_{(2)}`. -/
  ζ₂ : GroupCover (ReeSylow F n) h₂ μ₂
  /-- Third masked public cover `ζ_{(3)}`. -/
  ζ₃ : GroupCover (ReeSylow F n) h₃ μ₃
  /-- Key-mixing map `ψ(a₁, a₂, a₃) = (a₁', a₂', a₃')` (`paper.md:156`). -/
  ψ : ReeKeySpace μ₁ μ₂ μ₃ → ReeKeySpace μ₁ μ₂ μ₃

/-- Ciphertext `(z₁, z₂, z₃)` of the proposed 3-component encryption scheme
(`paper.md:157–192`). -/
@[ext]
structure ProposedCiphertext (F : Type*) (n : ℕ) where
  /-- First ciphertext component `z₁ = v'(ψ(a)) * x`. -/
  z₁ : ReeSylow F n
  /-- Second ciphertext component `z₂ = ζ(a) * projWProd v₃ a₃ * projVProd v₃ a₃ * projVProd v₂ a₂`.
  -/
  z₂ : ReeSylow F n
  /-- Third ciphertext component `z₃ = λ(a) * projVProd v₃ a₃ * projVProd v₂ a₂`. -/
  z₃ : ReeSylow F n
  deriving DecidableEq

/-- Full key-generation tuple for the proposed 3-component bonded-key Ree-group scheme
(`paper.md:124–156`). -/
structure ProposedKeyPair (F : Type*) [CommRing F] [CharP F 3] (n h₁ : ℕ) (μ₁ : Fin h₁ → ℕ)
    (h₂ : ℕ) (μ₂ : Fin h₂ → ℕ) (h₃ : ℕ) (μ₃ : Fin h₃ → ℕ) where
  /-- First tame logarithmic signature `w_{(1)}` (embedded in coordinate `v`). -/
  w₁ : TameLogSignature F h₁ μ₁
  /-- Second tame logarithmic signature `w_{(2)}` (embedded in coordinate `w`). -/
  w₂ : TameLogSignature F h₂ μ₂
  /-- Third tame logarithmic signature `w_{(3)}` (embedded in coordinate `σ`). -/
  w₃ : TameLogSignature F h₃ μ₃
  /-- First random cover `v_{(1)}` in `Q(q)`. -/
  v₁ : GroupCover (ReeSylow F n) h₁ μ₁
  /-- Second random cover `v_{(2)}` in `Q(q)`. -/
  v₂ : GroupCover (ReeSylow F n) h₂ μ₂
  /-- Third random cover `v_{(3)}` in `Q(q)`. -/
  v₃ : GroupCover (ReeSylow F n) h₃ μ₃
  /-- Blinding chain `ρ₀(1), ..., ρ_{h(1)}(1)`. -/
  ρ₁ : Fin (h₁ + 1) → ReeSylow F n
  /-- Blinding chain `ρ₀(2), ..., ρ_{h(2)}(2)`. -/
  ρ₂ : Fin (h₂ + 1) → ReeSylow F n
  /-- Blinding chain `ρ₀(3), ..., ρ_{h(3)}(3)`. -/
  ρ₃ : Fin (h₃ + 1) → ReeSylow F n
  /-- Key-mixing map `ψ(a₁, a₂, a₃) = (a₁', a₂', a₃')` (`paper.md:156`). -/
  ψ : ReeKeySpace μ₁ μ₂ μ₃ → ReeKeySpace μ₁ μ₂ μ₃
  /-- Chain link `ρ_{h(1)} = ρ₀(2)` (`paper.md:130`). -/
  hlink₁₂ : ρ₁ (Fin.last h₁) = ρ₂ 0
  /-- Chain link `ρ_{h(2)} = ρ₀(3)` (`paper.md:130`). -/
  hlink₂₃ : ρ₂ (Fin.last h₂) = ρ₃ 0

namespace ProposedKeyPair

variable {F : Type*} [CommRing F] [CharP F 3]
  {n h₁ : ℕ} {μ₁ : Fin h₁ → ℕ} {h₂ : ℕ} {μ₂ : Fin h₂ → ℕ} {h₃ : ℕ} {μ₃ : Fin h₃ → ℕ}

/-- Standing nonzero-coordinate and non-central blinding validity predicate
(`paper.md:128–130`). -/
def IsValid (kp : ProposedKeyPair F n h₁ μ₁ h₂ μ₂ h₃ μ₃) : Prop :=
  (∀ i j, (kp.v₁.blocks i j).v ≠ 0 ∧ (kp.v₁.blocks i j).w ≠ 0 ∧ (kp.v₁.blocks i j).σ ≠ 0) ∧
  (∀ i j, (kp.v₂.blocks i j).v ≠ 0 ∧ (kp.v₂.blocks i j).w ≠ 0 ∧ (kp.v₂.blocks i j).σ ≠ 0) ∧
  (∀ i j, (kp.v₃.blocks i j).v ≠ 0 ∧ (kp.v₃.blocks i j).w ≠ 0 ∧ (kp.v₃.blocks i j).σ ≠ 0) ∧
  (∀ i, kp.ρ₁ i ∉ Subgroup.center (ReeSylow F n) ∧
    (kp.ρ₁ i).v ≠ 0 ∧ (kp.ρ₁ i).w ≠ 0 ∧ (kp.ρ₁ i).σ ≠ 0) ∧
  (∀ i, kp.ρ₂ i ∉ Subgroup.center (ReeSylow F n) ∧
    (kp.ρ₂ i).v ≠ 0 ∧ (kp.ρ₂ i).w ≠ 0 ∧ (kp.ρ₂ i).σ ≠ 0) ∧
  (∀ i, kp.ρ₃ i ∉ Subgroup.center (ReeSylow F n) ∧
    (kp.ρ₃ i).v ≠ 0 ∧ (kp.ρ₃ i).w ≠ 0 ∧ (kp.ρ₃ i).σ ≠ 0)

/-- Characterization of `ProposedKeyPair.IsValid`. -/
theorem isValid_iff (kp : ProposedKeyPair F n h₁ μ₁ h₂ μ₂ h₃ μ₃) :
    kp.IsValid ↔
      (∀ i j, (kp.v₁.blocks i j).v ≠ 0 ∧ (kp.v₁.blocks i j).w ≠ 0 ∧ (kp.v₁.blocks i j).σ ≠ 0) ∧
      (∀ i j, (kp.v₂.blocks i j).v ≠ 0 ∧ (kp.v₂.blocks i j).w ≠ 0 ∧ (kp.v₂.blocks i j).σ ≠ 0) ∧
      (∀ i j, (kp.v₃.blocks i j).v ≠ 0 ∧ (kp.v₃.blocks i j).w ≠ 0 ∧ (kp.v₃.blocks i j).σ ≠ 0) ∧
      (∀ i, kp.ρ₁ i ∉ Subgroup.center (ReeSylow F n) ∧
        (kp.ρ₁ i).v ≠ 0 ∧ (kp.ρ₁ i).w ≠ 0 ∧ (kp.ρ₁ i).σ ≠ 0) ∧
      (∀ i, kp.ρ₂ i ∉ Subgroup.center (ReeSylow F n) ∧
        (kp.ρ₂ i).v ≠ 0 ∧ (kp.ρ₂ i).w ≠ 0 ∧ (kp.ρ₂ i).σ ≠ 0) ∧
      (∀ i, kp.ρ₃ i ∉ Subgroup.center (ReeSylow F n) ∧
        (kp.ρ₃ i).v ≠ 0 ∧ (kp.ρ₃ i).w ≠ 0 ∧ (kp.ρ₃ i).σ ≠ 0) :=
  Iff.rfl

/-- Unconjugated first factor cover `v_{ij(1)} * α(w_{ij(1)})` (`paper.md:147`). -/
def factor₁ (kp : ProposedKeyPair F n h₁ μ₁ h₂ μ₂ h₃ μ₃) :
    GroupCover (ReeSylow F n) h₁ μ₁ :=
  kp.v₁.mulEntrywise ⟨fun i j ↦ ReeSylow.alpha (kp.w₁.blocks i j)⟩

/-- Entry formula for `factor₁`. -/
theorem factor₁_blocks (kp : ProposedKeyPair F n h₁ μ₁ h₂ μ₂ h₃ μ₃) (i : Fin h₁) (j : Fin (μ₁ i)) :
    kp.factor₁.blocks i j = kp.v₁.blocks i j * ReeSylow.alpha (kp.w₁.blocks i j) := by
  simp [factor₁]

/-- Masked cover `ζ_{(1)}` (`paper.md:139`). -/
def zeta₁ (kp : ProposedKeyPair F n h₁ μ₁ h₂ μ₂ h₃ μ₃) : GroupCover (ReeSylow F n) h₁ μ₁ :=
  kp.factor₁.conjugate kp.ρ₁

/-- Masked cover `ζ_{(2)}` (`paper.md:140`). -/
def zeta₂ (kp : ProposedKeyPair F n h₁ μ₁ h₂ μ₂ h₃ μ₃) : GroupCover (ReeSylow F n) h₂ μ₂ :=
  ((kp.v₂.map ReeSylow.projWS).mulEntrywise ⟨fun i j ↦ ReeSylow.beta (kp.w₂.blocks i j)⟩).conjugate
    kp.ρ₂

/-- Masked cover `ζ_{(3)}` (`paper.md:141`). -/
def zeta₃ (kp : ProposedKeyPair F n h₁ μ₁ h₂ μ₂ h₃ μ₃) : GroupCover (ReeSylow F n) h₃ μ₃ :=
  ((kp.v₃.map ReeSylow.projS).mulEntrywise ⟨fun i j ↦ ReeSylow.gamma (kp.w₃.blocks i j)⟩).conjugate
    kp.ρ₃

/-- Extract the public key from a `ProposedKeyPair` (`paper.md:152, 156`). -/
def toPublicKey (kp : ProposedKeyPair F n h₁ μ₁ h₂ μ₂ h₃ μ₃) :
    ProposedPublicKey F n h₁ μ₁ h₂ μ₂ h₃ μ₃ where
  v₁ := kp.v₁
  v₂ := kp.v₂
  v₃ := kp.v₃
  ζ₁ := kp.zeta₁
  ζ₂ := kp.zeta₂
  ζ₃ := kp.zeta₃
  ψ := kp.ψ

@[simp] theorem toPublicKey_v₁ (kp : ProposedKeyPair F n h₁ μ₁ h₂ μ₂ h₃ μ₃) :
    kp.toPublicKey.v₁ = kp.v₁ := by rfl
@[simp] theorem toPublicKey_v₂ (kp : ProposedKeyPair F n h₁ μ₁ h₂ μ₂ h₃ μ₃) :
    kp.toPublicKey.v₂ = kp.v₂ := by rfl
@[simp] theorem toPublicKey_v₃ (kp : ProposedKeyPair F n h₁ μ₁ h₂ μ₂ h₃ μ₃) :
    kp.toPublicKey.v₃ = kp.v₃ := by rfl
@[simp] theorem toPublicKey_ζ₁ (kp : ProposedKeyPair F n h₁ μ₁ h₂ μ₂ h₃ μ₃) :
    kp.toPublicKey.ζ₁ = kp.zeta₁ := by rfl
@[simp] theorem toPublicKey_ζ₂ (kp : ProposedKeyPair F n h₁ μ₁ h₂ μ₂ h₃ μ₃) :
    kp.toPublicKey.ζ₂ = kp.zeta₂ := by rfl
@[simp] theorem toPublicKey_ζ₃ (kp : ProposedKeyPair F n h₁ μ₁ h₂ μ₂ h₃ μ₃) :
    kp.toPublicKey.ζ₃ = kp.zeta₃ := by rfl
@[simp] theorem toPublicKey_ψ (kp : ProposedKeyPair F n h₁ μ₁ h₂ μ₂ h₃ μ₃) :
    kp.toPublicKey.ψ = kp.ψ := by rfl

/-- Single-factor identity 1 (`paper.md:147`):
`(v_{ij(1)} * α(w_{ij(1)})).v = v_{ij(1)_v} + w_{ij(1)}`. -/
theorem factor₁_blocks_v (kp : ProposedKeyPair F n h₁ μ₁ h₂ μ₂ h₃ μ₃) (i : Fin h₁)
    (j : Fin (μ₁ i)) :
    (kp.factor₁.blocks i j).v = (kp.v₁.blocks i j).v + kp.w₁.blocks i j := by
  simp [factor₁]

/-- Single-factor identity 2 (`paper.md:148`, repairing typo `w_{ij(2)_σ}` to `v_{ij(2)_σ}`):
`φ₁(v_{ij(2)}) * β(w_{ij(2)}) = U(0, v_{ij(2)_w} + w_{ij(2)}, v_{ij(2)_σ})`. -/
theorem factor₂_blocks_eq (kp : ProposedKeyPair F n h₁ μ₁ h₂ μ₂ h₃ μ₃) (i : Fin h₂)
    (j : Fin (μ₂ i)) :
    ReeSylow.projWS (kp.v₂.blocks i j) * ReeSylow.beta (kp.w₂.blocks i j) =
      ⟨0, (kp.v₂.blocks i j).w + kp.w₂.blocks i j, (kp.v₂.blocks i j).σ⟩ := by
  rw [ReeSylow.mul_of_v_eq_zero (ReeSylow.projWS_v _) (ReeSylow.beta_v _)]
  ext <;> simp

/-- Single-factor identity 3 (`paper.md:149`):
`φ₂(v_{ij(3)}) * γ(w_{ij(3)}) = U(0, 0, v_{ij(3)_σ} + w_{ij(3)})`. -/
theorem factor₃_blocks_eq (kp : ProposedKeyPair F n h₁ μ₁ h₂ μ₂ h₃ μ₃) (i : Fin h₃)
    (j : Fin (μ₃ i)) :
    ReeSylow.projS (kp.v₃.blocks i j) * ReeSylow.gamma (kp.w₃.blocks i j) =
      ⟨0, 0, (kp.v₃.blocks i j).σ + kp.w₃.blocks i j⟩ := by
  rw [ReeSylow.mul_of_v_eq_zero (ReeSylow.projS_v _) (ReeSylow.gamma_v _)]
  ext <;> simp

/-- First coordinate of `factor₁.evalProd a₁` is `coverSumV v₁ a₁ + w₁(a₁)`. -/
theorem evalProd_factor₁_v (kp : ProposedKeyPair F n h₁ μ₁ h₂ μ₂ h₃ μ₃) (a₁ : CoverIndex μ₁) :
    (kp.factor₁.evalProd a₁).v = coverSumV kp.v₁ a₁ + kp.w₁.evalSum a₁ := by
  rw [evalProd_v_eq_coverSumV, coverSumV_eq_sum, coverSumV_eq_sum, TameLogSignature.evalSum_eq_sum]
  simp [factor₁, Finset.sum_add_distrib]

/-- Telescoping evaluation of `ζ₁'(a₁)`. -/
theorem evalProd_zeta₁ (kp : ProposedKeyPair F n h₁ μ₁ h₂ μ₂ h₃ μ₃) (a₁ : CoverIndex μ₁) :
    kp.zeta₁.evalProd a₁ = (kp.ρ₁ 0)⁻¹ * kp.factor₁.evalProd a₁ * kp.ρ₁ (Fin.last h₁) :=
  GroupCover.evalProd_conjugate kp.ρ₁ kp.factor₁ a₁

/-- Telescoping evaluation of `ζ₂'(a₂)`. -/
theorem evalProd_zeta₂ (kp : ProposedKeyPair F n h₁ μ₁ h₂ μ₂ h₃ μ₃) (a₂ : CoverIndex μ₂) :
    kp.zeta₂.evalProd a₂ =
      (kp.ρ₂ 0)⁻¹ * ⟨0, coverSumW kp.v₂ a₂ + kp.w₂.evalSum a₂, coverSumS kp.v₂ a₂⟩ *
        kp.ρ₂ (Fin.last h₂) := by
  rw [zeta₂, GroupCover.evalProd_conjugate]
  congr 2
  rw [evalProd_of_v_eq_zero]
  · ext
    · rfl
    · simp only [coverSumW_eq_sum, GroupCover.mulEntrywise_blocks, GroupCover.map_blocks,
        ReeSylow.mul_w, ReeSylow.projWS_v, ReeSylow.projWS_w, ReeSylow.beta_w,
        zero_mul, sub_zero, Finset.sum_add_distrib, TameLogSignature.evalSum_eq_sum]
    · simp only [coverSumS_eq_sum, GroupCover.mulEntrywise_blocks, GroupCover.map_blocks,
        ReeSylow.mul_σ, ReeSylow.projWS_v, ReeSylow.projWS_w, ReeSylow.projWS_σ,
        ReeSylow.beta_v, ReeSylow.beta_σ, add_zero, zero_mul, sub_zero,
        zero_pow (by decide : 2 ≠ 0)]
  · intro i
    simp

/-- Telescoping evaluation of `ζ₃'(a₃)`. -/
theorem evalProd_zeta₃ (kp : ProposedKeyPair F n h₁ μ₁ h₂ μ₂ h₃ μ₃) (a₃ : CoverIndex μ₃) :
    kp.zeta₃.evalProd a₃ =
      (kp.ρ₃ 0)⁻¹ * ⟨0, 0, coverSumS kp.v₃ a₃ + kp.w₃.evalSum a₃⟩ * kp.ρ₃ (Fin.last h₃) := by
  rw [zeta₃, GroupCover.evalProd_conjugate]
  congr 2
  rw [evalProd_of_v_eq_zero]
  · ext
    · rfl
    · simp only [coverSumW_eq_sum, GroupCover.mulEntrywise_blocks, GroupCover.map_blocks,
        ReeSylow.mul_w, ReeSylow.projS_v, ReeSylow.projS_w, ReeSylow.gamma_w,
        add_zero, zero_mul, sub_zero, Finset.sum_const_zero]
    · simp only [coverSumS_eq_sum, GroupCover.mulEntrywise_blocks, GroupCover.map_blocks,
        ReeSylow.mul_σ, ReeSylow.projS_v, ReeSylow.projS_w, ReeSylow.projS_σ,
        ReeSylow.gamma_v, ReeSylow.gamma_σ, zero_mul, sub_zero,
        zero_pow (by decide : 2 ≠ 0), Finset.sum_add_distrib, TameLogSignature.evalSum_eq_sum,
        add_zero]
  · intro i
    simp

/-- Telescoping evaluation of `ζ(a) = ζ₁'(a₁) * ζ₂'(a₂) * ζ₃'(a₃)` (`paper.md:161–162`). -/
theorem evalProd_zeta (kp : ProposedKeyPair F n h₁ μ₁ h₂ μ₂ h₃ μ₃)
    (a : ReeKeySpace μ₁ μ₂ μ₃) :
    kp.zeta₁.evalProd a.1 * kp.zeta₂.evalProd a.2.1 * kp.zeta₃.evalProd a.2.2 =
      (kp.ρ₁ 0)⁻¹ * kp.factor₁.evalProd a.1 *
        ⟨0, coverSumW kp.v₂ a.2.1 + kp.w₂.evalSum a.2.1,
            coverSumS kp.v₂ a.2.1 + (coverSumS kp.v₃ a.2.2 + kp.w₃.evalSum a.2.2)⟩ *
        kp.ρ₃ (Fin.last h₃) := by
  rw [kp.evalProd_zeta₁ a.1, kp.evalProd_zeta₂ a.2.1, kp.evalProd_zeta₃ a.2.2,
    kp.hlink₁₂, kp.hlink₂₃]
  have hcancel :
      (kp.ρ₁ 0)⁻¹ * kp.factor₁.evalProd a.1 * kp.ρ₂ 0 *
        ((kp.ρ₂ 0)⁻¹ * ⟨0, coverSumW kp.v₂ a.2.1 + kp.w₂.evalSum a.2.1, coverSumS kp.v₂ a.2.1⟩ *
          kp.ρ₃ 0) *
        ((kp.ρ₃ 0)⁻¹ * ⟨0, 0, coverSumS kp.v₃ a.2.2 + kp.w₃.evalSum a.2.2⟩ * kp.ρ₃ (Fin.last h₃)) =
      (kp.ρ₁ 0)⁻¹ * kp.factor₁.evalProd a.1 *
        ((⟨0, coverSumW kp.v₂ a.2.1 + kp.w₂.evalSum a.2.1, coverSumS kp.v₂ a.2.1⟩ : ReeSylow F n) *
          ⟨0, 0, coverSumS kp.v₃ a.2.2 + kp.w₃.evalSum a.2.2⟩) *
        kp.ρ₃ (Fin.last h₃) := by
    group
  have hmul :
      (⟨0, coverSumW kp.v₂ a.2.1 + kp.w₂.evalSum a.2.1, coverSumS kp.v₂ a.2.1⟩ : ReeSylow F n) *
        ⟨0, 0, coverSumS kp.v₃ a.2.2 + kp.w₃.evalSum a.2.2⟩ =
      ⟨0, coverSumW kp.v₂ a.2.1 + kp.w₂.evalSum a.2.1,
          coverSumS kp.v₂ a.2.1 + (coverSumS kp.v₃ a.2.2 + kp.w₃.evalSum a.2.2)⟩ := by
    rw [ReeSylow.mul_of_v_eq_zero rfl rfl]
    simp only [add_zero]
  rw [hcancel, hmul]

end ProposedKeyPair

section ProposedEncryptDecrypt

variable {F : Type*} [CommRing F] [CharP F 3]
  {n h₁ : ℕ} {μ₁ : Fin h₁ → ℕ} {h₂ : ℕ} {μ₂ : Fin h₂ → ℕ} {h₃ : ℕ} {μ₃ : Fin h₃ → ℕ}

/-- Combined cover product `v'(b) = v₁'(b₁) * v₂'(b₂) * v₃'(b₃)` (`paper.md:157`). -/
def proposedVProd (pk : ProposedPublicKey F n h₁ μ₁ h₂ μ₂ h₃ μ₃)
    (b : ReeKeySpace μ₁ μ₂ μ₃) : ReeSylow F n :=
  pk.v₁.evalProd b.1 * pk.v₂.evalProd b.2.1 * pk.v₃.evalProd b.2.2

/-- Combined masked product `ζ(a) = ζ₁'(a₁) * ζ₂'(a₂) * ζ₃'(a₃)` (`paper.md:161`). -/
def proposedZeta (pk : ProposedPublicKey F n h₁ μ₁ h₂ μ₂ h₃ μ₃)
    (a : ReeKeySpace μ₁ μ₂ μ₃) : ReeSylow F n :=
  pk.ζ₁.evalProd a.1 * pk.ζ₂.evalProd a.2.1 * pk.ζ₃.evalProd a.2.2

/-- Auxiliary factor `λ(a) = v₁'(a₁) * projWSProd v₂ a₂ * projWSProd v₃ a₃` (`paper.md:180`). -/
def proposedLambda (pk : ProposedPublicKey F n h₁ μ₁ h₂ μ₂ h₃ μ₃)
    (a : ReeKeySpace μ₁ μ₂ μ₃) : ReeSylow F n :=
  pk.v₁.evalProd a.1 * projWSProd pk.v₂ a.2.1 * projWSProd pk.v₃ a.2.2

/-- Encryption in the proposed 3-component bonded-key Ree-group scheme (`paper.md:157–192`):
- `z₁ = v'(ψ(a)) * x`,
- `z₂ = ζ(a) * projWProd v₃ a₃ * projVProd v₃ a₃ * projVProd v₂ a₂`,
- `z₃ = λ(a) * projVProd v₃ a₃ * projVProd v₂ a₂`. -/
def proposedEncrypt (pk : ProposedPublicKey F n h₁ μ₁ h₂ μ₂ h₃ μ₃)
    (x : ReeSylow F n) (a : ReeKeySpace μ₁ μ₂ μ₃) : ProposedCiphertext F n where
  z₁ := proposedVProd pk (pk.ψ a) * x
  z₂ := proposedZeta pk a * projWProd pk.v₃ a.2.2 * projVProd pk.v₃ a.2.2 * projVProd pk.v₂ a.2.1
  z₃ := proposedLambda pk a * projVProd pk.v₃ a.2.2 * projVProd pk.v₂ a.2.1

/-- First component of `proposedEncrypt`. -/
@[simp] theorem proposedEncrypt_z₁ (pk : ProposedPublicKey F n h₁ μ₁ h₂ μ₂ h₃ μ₃)
    (x : ReeSylow F n) (a : ReeKeySpace μ₁ μ₂ μ₃) :
    (proposedEncrypt pk x a).z₁ = proposedVProd pk (pk.ψ a) * x := by rfl

/-- Second component of `proposedEncrypt`. -/
@[simp] theorem proposedEncrypt_z₂ (pk : ProposedPublicKey F n h₁ μ₁ h₂ μ₂ h₃ μ₃)
    (x : ReeSylow F n) (a : ReeKeySpace μ₁ μ₂ μ₃) :
    (proposedEncrypt pk x a).z₂ =
      proposedZeta pk a * projWProd pk.v₃ a.2.2 * projVProd pk.v₃ a.2.2 * projVProd pk.v₂ a.2.1 :=
  by rfl

/-- Third component of `proposedEncrypt`. -/
@[simp] theorem proposedEncrypt_z₃ (pk : ProposedPublicKey F n h₁ μ₁ h₂ μ₂ h₃ μ₃)
    (x : ReeSylow F n) (a : ReeKeySpace μ₁ μ₂ μ₃) :
    (proposedEncrypt pk x a).z₃ =
      proposedLambda pk a * projVProd pk.v₃ a.2.2 * projVProd pk.v₂ a.2.1 := by rfl

/-- Product expansion of `proposedVProd`. -/
theorem proposedVProd_eq (pk : ProposedPublicKey F n h₁ μ₁ h₂ μ₂ h₃ μ₃)
    (b : ReeKeySpace μ₁ μ₂ μ₃) :
    proposedVProd pk b = pk.v₁.evalProd b.1 * pk.v₂.evalProd b.2.1 * pk.v₃.evalProd b.2.2 := by rfl

/-- Product expansion of `proposedZeta`. -/
theorem proposedZeta_eq (pk : ProposedPublicKey F n h₁ μ₁ h₂ μ₂ h₃ μ₃)
    (a : ReeKeySpace μ₁ μ₂ μ₃) :
    proposedZeta pk a = pk.ζ₁.evalProd a.1 * pk.ζ₂.evalProd a.2.1 * pk.ζ₃.evalProd a.2.2 := by rfl

/-- Product expansion of `proposedLambda`. -/
theorem proposedLambda_eq (pk : ProposedPublicKey F n h₁ μ₁ h₂ μ₂ h₃ μ₃)
    (a : ReeKeySpace μ₁ μ₂ μ₃) :
    proposedLambda pk a =
      pk.v₁.evalProd a.1 * projWSProd pk.v₂ a.2.1 * projWSProd pk.v₃ a.2.2 := by rfl

/-- First coordinate of `z₂` (`paper.md:175, 253`). -/
theorem proposed_z2_v_eq (kp : ProposedKeyPair F n h₁ μ₁ h₂ μ₂ h₃ μ₃)
    (x : ReeSylow F n) (a : ReeKeySpace μ₁ μ₂ μ₃) :
    (proposedEncrypt kp.toPublicKey x a).z₂.v =
      -(kp.ρ₁ 0).v + (coverSumV kp.v₁ a.1 + coverSumV kp.v₂ a.2.1 + coverSumV kp.v₃ a.2.2) +
        kp.w₁.evalSum a.1 + (kp.ρ₃ (Fin.last h₃)).v := by
  unfold proposedEncrypt proposedZeta ProposedKeyPair.toPublicKey
  dsimp only
  rw [kp.evalProd_zeta a, projWProd_eq]
  simp only [ReeSylow.mul_v, ReeSylow.inv_v, kp.evalProd_factor₁_v, projVProd_v]
  ring

/-- First coordinate of `z₃` (`paper.md:190, 263`). -/
theorem proposed_z3_v_eq (pk : ProposedPublicKey F n h₁ μ₁ h₂ μ₂ h₃ μ₃)
    (x : ReeSylow F n) (a : ReeKeySpace μ₁ μ₂ μ₃) :
    (proposedEncrypt pk x a).z₃.v =
      coverSumV pk.v₁ a.1 + coverSumV pk.v₂ a.2.1 + coverSumV pk.v₃ a.2.2 := by
  unfold proposedEncrypt proposedLambda
  dsimp only
  rw [projWSProd_eq, projWSProd_eq]
  simp only [ReeSylow.mul_v, evalProd_v_eq_coverSumV, projVProd_v]
  ring

/-- Step-1 decryption element `C(a) = ρ₀(1) * z₂ * z₃⁻¹ * ρ_{h(3)}⁻¹` (`paper.md:198`). -/
def proposedStep1C (kp : ProposedKeyPair F n h₁ μ₁ h₂ μ₂ h₃ μ₃)
    (z₂ z₃ : ReeSylow F n) : ReeSylow F n :=
  kp.ρ₁ 0 * z₂ * z₃⁻¹ * (kp.ρ₃ (Fin.last h₃))⁻¹

/-- Step-2 decryption element `C(a₂, a₃) = ρ₀(2) * z₂⁽¹⁾ * (z₃⁽¹⁾)⁻¹ * ρ_{h(3)}⁻¹`
(`paper.md:209–221`). -/
def proposedStep2C (kp : ProposedKeyPair F n h₁ μ₁ h₂ μ₂ h₃ μ₃)
    (z₂ z₃ : ReeSylow F n) (a₁ : CoverIndex μ₁) : ReeSylow F n :=
  let z₂' := (kp.zeta₁.evalProd a₁)⁻¹ * z₂
  let z₃' := (kp.v₁.evalProd a₁)⁻¹ * z₃
  kp.ρ₂ 0 * z₂' * z₃'⁻¹ * (kp.ρ₃ (Fin.last h₃))⁻¹

/-- Step-3 decryption element `C(a₃) = ρ₀(3) * z₂⁽²⁾ * (z₃⁽²⁾)⁻¹ * ρ_{h(3)}⁻¹`
(`paper.md:227–235`). -/
def proposedStep3C (kp : ProposedKeyPair F n h₁ μ₁ h₂ μ₂ h₃ μ₃)
    (z₂ z₃ : ReeSylow F n) (a₁ : CoverIndex μ₁) (a₂ : CoverIndex μ₂) : ReeSylow F n :=
  let z₂'' := (kp.zeta₂.evalProd a₂)⁻¹ * ((kp.zeta₁.evalProd a₁)⁻¹ * z₂)
  let z₃'' := (projWSProd kp.v₂ a₂)⁻¹ * ((kp.v₁.evalProd a₁)⁻¹ * z₃)
  kp.ρ₃ 0 * z₂'' * z₃''⁻¹ * (kp.ρ₃ (Fin.last h₃))⁻¹

/-- 3-stage key recovery algorithm recovering `a = (a₁, a₂, a₃)` from `(z₂, z₃)`
(`paper.md:194–238`). -/
def proposedRecoverKey (kp : ProposedKeyPair F n h₁ μ₁ h₂ μ₂ h₃ μ₃)
    (z₂ z₃ : ReeSylow F n) : ReeKeySpace μ₁ μ₂ μ₃ :=
  let a₁ := kp.w₁.inv (proposedStep1C kp z₂ z₃).v
  let a₂ := kp.w₂.inv (proposedStep2C kp z₂ z₃ a₁).w
  let a₃ := kp.w₃.inv (proposedStep3C kp z₂ z₃ a₁ a₂).σ
  (a₁, a₂, a₃)

/-- Full decryption algorithm recovering the message `x = v'(ψ(a))⁻¹ * z₁` (`paper.md:238–241`). -/
def proposedDecrypt (kp : ProposedKeyPair F n h₁ μ₁ h₂ μ₂ h₃ μ₃)
    (ct : ProposedCiphertext F n) : ReeSylow F n :=
  let a := proposedRecoverKey kp ct.z₂ ct.z₃
  (proposedVProd kp.toPublicKey (kp.ψ a))⁻¹ * ct.z₁

/-- Step-1 decryption theorem (`paper.md:198–204`): `C(a).v = w₁(a₁)`, so `w₁.inv` recovers `a₁`.
-/
theorem proposed_step1_C_v (kp : ProposedKeyPair F n h₁ μ₁ h₂ μ₂ h₃ μ₃)
    (x : ReeSylow F n) (a : ReeKeySpace μ₁ μ₂ μ₃) :
    (proposedStep1C kp (proposedEncrypt kp.toPublicKey x a).z₂
      (proposedEncrypt kp.toPublicKey x a).z₃).v = kp.w₁.evalSum a.1 := by
  unfold proposedStep1C
  simp only [ReeSylow.mul_v, ReeSylow.inv_v, proposed_z2_v_eq, proposed_z3_v_eq]
  change (kp.ρ₁ 0).v + (-(kp.ρ₁ 0).v +
      (coverSumV kp.v₁ a.1 + coverSumV kp.v₂ a.2.1 + coverSumV kp.v₃ a.2.2) +
      kp.w₁.evalSum a.1 + (kp.ρ₃ (Fin.last h₃)).v) +
    -(coverSumV kp.v₁ a.1 + coverSumV kp.v₂ a.2.1 + coverSumV kp.v₃ a.2.2) +
    -(kp.ρ₃ (Fin.last h₃)).v = kp.w₁.evalSum a.1
  ring

/-- Step-2 decryption theorem (`paper.md:209–224`):
`C(a₂, a₃) = U(0, w₂(a₂), w₃(a₃) - (ρ_{h(3)}).v * coverSumW v₂ a₂)`, so `w₂.inv` recovers `a₂`. -/
theorem proposed_step2_C_eq (kp : ProposedKeyPair F n h₁ μ₁ h₂ μ₂ h₃ μ₃)
    (x : ReeSylow F n) (a : ReeKeySpace μ₁ μ₂ μ₃) :
    proposedStep2C kp (proposedEncrypt kp.toPublicKey x a).z₂
      (proposedEncrypt kp.toPublicKey x a).z₃ a.1 =
      ⟨0, kp.w₂.evalSum a.2.1,
          kp.w₃.evalSum a.2.2 - (kp.ρ₃ (Fin.last h₃)).v * coverSumW kp.v₂ a.2.1⟩ := by
  unfold proposedStep2C proposedEncrypt proposedZeta proposedLambda ProposedKeyPair.toPublicKey
  dsimp only
  have hz₂' : (kp.zeta₁.evalProd a.1)⁻¹ *
      (kp.zeta₁.evalProd a.1 * kp.zeta₂.evalProd a.2.1 * kp.zeta₃.evalProd a.2.2 *
        projWProd kp.v₃ a.2.2 * projVProd kp.v₃ a.2.2 * projVProd kp.v₂ a.2.1) =
      kp.zeta₂.evalProd a.2.1 * kp.zeta₃.evalProd a.2.2 *
        projWProd kp.v₃ a.2.2 * (projVProd kp.v₃ a.2.2 * projVProd kp.v₂ a.2.1) := by
    group
  have hz₃' : (kp.v₁.evalProd a.1)⁻¹ *
      (kp.v₁.evalProd a.1 * projWSProd kp.v₂ a.2.1 * projWSProd kp.v₃ a.2.2 *
        projVProd kp.v₃ a.2.2 * projVProd kp.v₂ a.2.1) =
      projWSProd kp.v₂ a.2.1 * projWSProd kp.v₃ a.2.2 *
        (projVProd kp.v₃ a.2.2 * projVProd kp.v₂ a.2.1) := by
    group
  rw [hz₂', hz₃', kp.evalProd_zeta₂ a.2.1, kp.evalProd_zeta₃ a.2.2, kp.hlink₂₃]
  set P₂ : ReeSylow F n := ⟨0, coverSumW kp.v₂ a.2.1 + kp.w₂.evalSum a.2.1, coverSumS kp.v₂ a.2.1⟩
  set P₃ : ReeSylow F n := ⟨0, 0, coverSumS kp.v₃ a.2.2 + kp.w₃.evalSum a.2.2⟩
  set B₃ : ReeSylow F n := projWProd kp.v₃ a.2.2
  set D₂ : ReeSylow F n := projWSProd kp.v₂ a.2.1
  set D₃ : ReeSylow F n := projWSProd kp.v₃ a.2.2
  set A₃₂ : ReeSylow F n := projVProd kp.v₃ a.2.2 * projVProd kp.v₂ a.2.1
  set r : ReeSylow F n := kp.ρ₃ (Fin.last h₃)
  have hcancel :
      kp.ρ₂ 0 * ((kp.ρ₂ 0)⁻¹ * P₂ * kp.ρ₃ 0 * ((kp.ρ₃ 0)⁻¹ * P₃ * r) * B₃ * A₃₂) *
        (D₂ * D₃ * A₃₂)⁻¹ * r⁻¹ =
      P₂ * P₃ * (r * (B₃ * D₃⁻¹ * D₂⁻¹) * r⁻¹) := by
    group
  rw [hcancel]
  have hB₃ : B₃ = ⟨0, coverSumW kp.v₃ a.2.2, 0⟩ := projWProd_eq kp.v₃ a.2.2
  have hD₂ : D₂ = ⟨0, coverSumW kp.v₂ a.2.1, coverSumS kp.v₂ a.2.1⟩ := projWSProd_eq kp.v₂ a.2.1
  have hD₃ : D₃ = ⟨0, coverSumW kp.v₃ a.2.2, coverSumS kp.v₃ a.2.2⟩ := projWSProd_eq kp.v₃ a.2.2
  have hB₃D₃ : B₃ * D₃⁻¹ = ⟨0, 0, -coverSumS kp.v₃ a.2.2⟩ := by
    rw [hB₃, hD₃, ReeSylow.inv_of_v_eq_zero rfl, ReeSylow.mul_of_v_eq_zero rfl rfl]
    ext <;> simp
  have hinner : B₃ * D₃⁻¹ * D₂⁻¹ =
      ⟨0, -coverSumW kp.v₂ a.2.1, -coverSumS kp.v₃ a.2.2 - coverSumS kp.v₂ a.2.1⟩ := by
    rw [hB₃D₃, hD₂, ReeSylow.inv_of_v_eq_zero rfl, ReeSylow.mul_of_v_eq_zero rfl rfl]
    ext <;> simp; ring
  have hP23 : P₂ * P₃ =
      ⟨0, coverSumW kp.v₂ a.2.1 + kp.w₂.evalSum a.2.1,
          coverSumS kp.v₂ a.2.1 + (coverSumS kp.v₃ a.2.2 + kp.w₃.evalSum a.2.2)⟩ := by
    rw [ReeSylow.mul_of_v_eq_zero rfl rfl]
    ext <;> simp [P₂, P₃]
  rw [hinner, ReeSylow.conj_of_v_eq_zero r rfl, hP23, ReeSylow.mul_of_v_eq_zero rfl rfl]
  ext
  · rfl
  · change (coverSumW kp.v₂ a.2.1 + kp.w₂.evalSum a.2.1) + -coverSumW kp.v₂ a.2.1 =
      kp.w₂.evalSum a.2.1
    ring
  · change coverSumS kp.v₂ a.2.1 + (coverSumS kp.v₃ a.2.2 + kp.w₃.evalSum a.2.2) +
      (-coverSumS kp.v₃ a.2.2 - coverSumS kp.v₂ a.2.1 + r.v * -coverSumW kp.v₂ a.2.1) =
      kp.w₃.evalSum a.2.2 - r.v * coverSumW kp.v₂ a.2.1
    ring

/-- Step-3 decryption theorem (`paper.md:225–237`):
`C(a₃) = U(0, 0, w₃(a₃))`, so `w₃.inv` recovers `a₃`. -/
theorem proposed_step3_C_eq (kp : ProposedKeyPair F n h₁ μ₁ h₂ μ₂ h₃ μ₃)
    (x : ReeSylow F n) (a : ReeKeySpace μ₁ μ₂ μ₃) :
    proposedStep3C kp (proposedEncrypt kp.toPublicKey x a).z₂
      (proposedEncrypt kp.toPublicKey x a).z₃ a.1 a.2.1 =
      ReeSylow.gamma (kp.w₃.evalSum a.2.2) := by
  unfold proposedStep3C proposedEncrypt proposedZeta proposedLambda ProposedKeyPair.toPublicKey
  dsimp only
  have hz₂'' : (kp.zeta₂.evalProd a.2.1)⁻¹ * ((kp.zeta₁.evalProd a.1)⁻¹ *
      (kp.zeta₁.evalProd a.1 * kp.zeta₂.evalProd a.2.1 * kp.zeta₃.evalProd a.2.2 *
        projWProd kp.v₃ a.2.2 * projVProd kp.v₃ a.2.2 * projVProd kp.v₂ a.2.1)) =
      kp.zeta₃.evalProd a.2.2 * projWProd kp.v₃ a.2.2 *
        (projVProd kp.v₃ a.2.2 * projVProd kp.v₂ a.2.1) := by
    group
  have hz₃'' : (projWSProd kp.v₂ a.2.1)⁻¹ * ((kp.v₁.evalProd a.1)⁻¹ *
      (kp.v₁.evalProd a.1 * projWSProd kp.v₂ a.2.1 * projWSProd kp.v₃ a.2.2 *
        projVProd kp.v₃ a.2.2 * projVProd kp.v₂ a.2.1)) =
      projWSProd kp.v₃ a.2.2 * (projVProd kp.v₃ a.2.2 * projVProd kp.v₂ a.2.1) := by
    group
  rw [hz₂'', hz₃'', kp.evalProd_zeta₃ a.2.2]
  set P₃ : ReeSylow F n := ⟨0, 0, coverSumS kp.v₃ a.2.2 + kp.w₃.evalSum a.2.2⟩
  set B₃ : ReeSylow F n := projWProd kp.v₃ a.2.2
  set D₃ : ReeSylow F n := projWSProd kp.v₃ a.2.2
  set A₃₂ : ReeSylow F n := projVProd kp.v₃ a.2.2 * projVProd kp.v₂ a.2.1
  set r : ReeSylow F n := kp.ρ₃ (Fin.last h₃)
  have hcancel :
      kp.ρ₃ 0 * ((kp.ρ₃ 0)⁻¹ * P₃ * r * B₃ * A₃₂) * (D₃ * A₃₂)⁻¹ * r⁻¹ =
      P₃ * (r * (B₃ * D₃⁻¹) * r⁻¹) := by
    group
  rw [hcancel]
  have hinner : B₃ * D₃⁻¹ = ReeSylow.gamma (-coverSumS kp.v₃ a.2.2) := by
    rw [show B₃ = ⟨0, coverSumW kp.v₃ a.2.2, 0⟩ from projWProd_eq kp.v₃ a.2.2,
      show D₃ = ⟨0, coverSumW kp.v₃ a.2.2, coverSumS kp.v₃ a.2.2⟩ from projWSProd_eq kp.v₃ a.2.2,
      ReeSylow.inv_of_v_eq_zero rfl, ReeSylow.mul_of_v_eq_zero rfl rfl]
    ext <;> simp
  rw [hinner, ReeSylow.conj_gamma r, ReeSylow.mul_of_v_eq_zero rfl (ReeSylow.gamma_v _)]
  ext <;> simp [P₃]

/-- Exact key recovery theorem (`paper.md:194–238`): `proposedRecoverKey` recovers the exact
ephemeral key `a = (a₁, a₂, a₃)` from `(z₂, z₃)` for every message `x ∈ Q(q)` and key `a`. -/
theorem proposed_recoverKey_eq (kp : ProposedKeyPair F n h₁ μ₁ h₂ μ₂ h₃ μ₃)
    (x : ReeSylow F n) (a : ReeKeySpace μ₁ μ₂ μ₃) :
    proposedRecoverKey kp (proposedEncrypt kp.toPublicKey x a).z₂
      (proposedEncrypt kp.toPublicKey x a).z₃ = a := by
  unfold proposedRecoverKey
  dsimp only
  have ha₁ : kp.w₁.inv (proposedStep1C kp (proposedEncrypt kp.toPublicKey x a).z₂
      (proposedEncrypt kp.toPublicKey x a).z₃).v = a.1 := by
    rw [proposed_step1_C_v, kp.w₁.inv_evalSum]
  rw [ha₁]
  have ha₂ : kp.w₂.inv (proposedStep2C kp (proposedEncrypt kp.toPublicKey x a).z₂
      (proposedEncrypt kp.toPublicKey x a).z₃ a.1).w = a.2.1 := by
    rw [proposed_step2_C_eq]
    exact kp.w₂.inv_evalSum a.2.1
  rw [ha₂]
  have ha₃ : kp.w₃.inv (proposedStep3C kp (proposedEncrypt kp.toPublicKey x a).z₂
      (proposedEncrypt kp.toPublicKey x a).z₃ a.1 a.2.1).σ = a.2.2 := by
    rw [proposed_step3_C_eq, ReeSylow.gamma_σ, kp.w₃.inv_evalSum]
  rw [ha₃]

/-- Main decryption correctness theorem (`paper.md:238–241`): decrypting any ciphertext of any
message `x ∈ Q(q)` under any ephemeral key `a = (a₁, a₂, a₃)` recovers `x` exactly. -/
theorem proposed_decrypt_encrypt (kp : ProposedKeyPair F n h₁ μ₁ h₂ μ₂ h₃ μ₃)
    (x : ReeSylow F n) (a : ReeKeySpace μ₁ μ₂ μ₃) :
    proposedDecrypt kp (proposedEncrypt kp.toPublicKey x a) = x := by
  unfold proposedDecrypt
  dsimp only
  rw [proposed_recoverKey_eq]
  simp only [proposedEncrypt, ProposedKeyPair.toPublicKey]
  group

/-- Unconditional injectivity of `a ↦ (z₂(a), z₃(a))`: any change in any component of
`a = (a₁, a₂, a₃)` necessarily changes the ciphertext pair `(z₂, z₃)`. -/
theorem proposed_z2_z3_injective (kp : ProposedKeyPair F n h₁ μ₁ h₂ μ₂ h₃ μ₃)
    (x : ReeSylow F n) :
    Function.Injective (fun a : ReeKeySpace μ₁ μ₂ μ₃ ↦
      ((proposedEncrypt kp.toPublicKey x a).z₂, (proposedEncrypt kp.toPublicKey x a).z₃)) := by
  intro a b hab
  have h1 := congrArg (fun p : ReeSylow F n × ReeSylow F n ↦ proposedRecoverKey kp p.1 p.2) hab
  dsimp only at h1
  rw [proposed_recoverKey_eq, proposed_recoverKey_eq] at h1
  exact h1

end ProposedEncryptDecrypt

section ExplicitCoinPKEBridge

variable {F : Type} [CommRing F] [CharP F 3] [Fintype F]
  {n h₁ : ℕ} {μ₁ : Fin h₁ → ℕ} {h₂ : ℕ} {μ₂ : Fin h₂ → ℕ} {h₃ : ℕ} {μ₃ : Fin h₃ → ℕ}

/-- Packaging of the proposed Ree-group encryption scheme into CslibFrontier's canonical
`Cslib.Crypto.Protocols.ExplicitCoinPKE` structure, sampling ephemeral keys `a = (a₁, a₂, a₃)`
uniformly from `ReeKeySpace μ₁ μ₂ μ₃`. -/
noncomputable def proposedExplicitCoinPKE
    [Nonempty (ReeKeySpace μ₁ μ₂ μ₃)]
    (keyGen : Cslib.ProbComp
      (ProposedPublicKey F n h₁ μ₁ h₂ μ₂ h₃ μ₃ ×
       ProposedKeyPair F n h₁ μ₁ h₂ μ₂ h₃ μ₃)) :
    Cslib.Crypto.Protocols.ExplicitCoinPKE
      (ProposedPublicKey F n h₁ μ₁ h₂ μ₂ h₃ μ₃)
      (ProposedKeyPair F n h₁ μ₁ h₂ μ₂ h₃ μ₃)
      (ReeSylow F n)
      (ReeKeySpace μ₁ μ₂ μ₃)
      (ProposedCiphertext F n) where
  keyGen := keyGen
  sampleCoins := Cslib.ProbComp.uniform (ReeKeySpace μ₁ μ₂ μ₃)
  encDet := proposedEncrypt
  dec sk ct := some (proposedDecrypt sk ct)

/-- Perfect (`δ = 0`) correctness of `proposedExplicitCoinPKE` in CslibFrontier's `DeltaCorrect`
framework whenever every key pair in the support of `keyGen` has consistent public key
`pk = sk.toPublicKey`. -/
theorem proposedExplicitCoinPKE_deltaCorrect_zero
    [Nonempty (ReeKeySpace μ₁ μ₂ μ₃)]
    (keyGen : Cslib.ProbComp
      (ProposedPublicKey F n h₁ μ₁ h₂ μ₂ h₃ μ₃ ×
       ProposedKeyPair F n h₁ μ₁ h₂ μ₂ h₃ μ₃))
    (hsupport : ∀ pk sk, (pk, sk) ∈ (Cslib.ProbComp.eval keyGen).support →
      pk = sk.toPublicKey) :
    (proposedExplicitCoinPKE keyGen).DeltaCorrect 0 := by
  have : Nonempty (ReeSylow F n) := ⟨1⟩
  refine Cslib.Crypto.Protocols.ExplicitCoinPKE.deltaCorrect_zero_of_perfect _ ?_
  intro pk sk hmem m r _
  rw [hsupport pk sk hmem]
  simp [proposedExplicitCoinPKE, proposed_decrypt_encrypt]

end ExplicitCoinPKEBridge

section ConcreteWitness

local instance instFactPrimeThreeProposed : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- A concrete, non-degenerate, multi-block key pair for the proposed 3-component Ree-group
encryption scheme over `F_27 = GaloisField 3 3` (`n = 1`, `q = 27`, `p = 3`, `h₁ = h₂ = h₃ = 3`,
block sizes `(3, 3, 3)`), with distinct non-central blinding elements and non-constant covers. -/
noncomputable def concreteProposedKeyPairF27 :
    ProposedKeyPair (GaloisField 3 3) 1 3 (fun _ ↦ 3) 3 (fun _ ↦ 3) 3 (fun _ ↦ 3) :=
  let w := galoisFieldTameLogSignature 1
  let e1 : ReeSylow (GaloisField 3 3) 1 := ⟨1, 1, 1⟩
  let e2 : ReeSylow (GaloisField 3 3) 1 := ⟨-1, 1, -1⟩
  let e3 : ReeSylow (GaloisField 3 3) 1 := ⟨1, -1, 1⟩
  { w₁ := w
    w₂ := w
    w₃ := w
    v₁ := ⟨fun _ j ↦ if j.val = 0 then e1 else if j.val = 1 then e2 else e3⟩
    v₂ := ⟨fun _ j ↦ if j.val = 0 then e2 else if j.val = 1 then e3 else e1⟩
    v₃ := ⟨fun _ j ↦ if j.val = 0 then e3 else if j.val = 1 then e1 else e2⟩
    ρ₁ := fun i ↦ if i.val % 2 = 0 then e1 else e2
    ρ₂ := fun i ↦ if i.val % 2 = 0 then e2 else e3
    ρ₃ := fun i ↦ if i.val % 2 = 0 then e3 else e1
    ψ := id
    hlink₁₂ := by simp
    hlink₂₃ := by simp }

/-- Non-vacuity witness: `concreteProposedKeyPairF27` unconditionally satisfies all standing
key-generation validity conditions `IsValid` on `Q(27)` (`|Q(27)| = 27^3 = 19683`). -/
theorem concreteProposedKeyPairF27_isValid :
    concreteProposedKeyPairF27.IsValid := by
  have hneg1 : (-1 : GaloisField 3 3) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have he1 : (⟨1, 1, 1⟩ : ReeSylow (GaloisField 3 3) 1) ∉
      Subgroup.center (ReeSylow (GaloisField 3 3) 1) := by
    rw [ReeSylow.mem_center_iff]; exact fun h ↦ one_ne_zero h.1
  have he2 : (⟨-1, 1, -1⟩ : ReeSylow (GaloisField 3 3) 1) ∉
      Subgroup.center (ReeSylow (GaloisField 3 3) 1) := by
    rw [ReeSylow.mem_center_iff]; exact fun h ↦ hneg1 h.1
  have he3 : (⟨1, -1, 1⟩ : ReeSylow (GaloisField 3 3) 1) ∉
      Subgroup.center (ReeSylow (GaloisField 3 3) 1) := by
    rw [ReeSylow.mem_center_iff]; exact fun h ↦ one_ne_zero h.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ j; fin_cases j <;> simp [concreteProposedKeyPairF27, hneg1]
  · intro _ j; fin_cases j <;> simp [concreteProposedKeyPairF27, hneg1]
  · intro _ j; fin_cases j <;> simp [concreteProposedKeyPairF27, hneg1]
  · intro i; fin_cases i <;> simp [concreteProposedKeyPairF27, he1, he2, hneg1]
  · intro i; fin_cases i <;> simp [concreteProposedKeyPairF27, he2, he3, hneg1]
  · intro i; fin_cases i <;> simp [concreteProposedKeyPairF27, he3, he1, hneg1]

/-- Concrete `ExplicitCoinPKE` instance over `F_27 = GaloisField 3 3` achieving `DeltaCorrect 0`.
-/
theorem concreteProposedExplicitCoinPKE_F27_deltaCorrect_zero :
    let _ : Fintype (GaloisField 3 3) := Fintype.ofFinite (GaloisField 3 3)
    (proposedExplicitCoinPKE
      (pure (concreteProposedKeyPairF27.toPublicKey, concreteProposedKeyPairF27))).DeltaCorrect
      0 := by
  let _ : Fintype (GaloisField 3 3) := Fintype.ofFinite (GaloisField 3 3)
  refine proposedExplicitCoinPKE_deltaCorrect_zero _ ?_
  intro pk sk hmem
  rw [Cslib.ProbComp.eval_pure, PMF.mem_support_pure_iff] at hmem
  rcases Prod.mk.inj hmem with ⟨rfl, rfl⟩
  rfl

end ConcreteWitness

end Papers.arxiv_2504_17919
