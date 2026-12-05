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

public import Papers.arxiv_2504_17919.LogarithmicSignature
public import Papers.arxiv_2504_17919.ReeGroup

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.Ring

/-!
# General 2-Component Ree-Group Encryption Scheme and Sequential Key-Recovery Attack

This module formalizes the prior 2-component small-Ree-group encryption scheme on the derived
subgroup `Q₁(q)` and its `2q` sequential key-recovery attack, following
`paper.md` (arXiv:2504.17919, Section "GENETAL ENCRYPTION SCHEME
BASED ON REE GROUPS", lines 54–118).

## Main definitions

- `Papers.arxiv_2504_17919.GeneralPublicKey`, `GeneralKeyPair`, `GeneralCiphertext`: key and
  ciphertext structures for the 2-component scheme.
- `Papers.arxiv_2504_17919.generalEncrypt`: 2-component encryption `(z₁, z₂, z₃)`
  (`paper.md:79`).
- `Papers.arxiv_2504_17919.generalStep1Residue`, `generalStep2Residue`: decryption intermediates
  (`paper.md:88–98`).

## Main results

- `general_step2_recovers_a2`: exact algebraic recovery of `a₂` from `(z₂, z₃)` after removing
  `ζ₁'(a₁)` (`paper.md:91–98`).
- `general_step1_residue_w_eq` and `general_step1_recovers_of_h1_one_central`: exact formula for
  the `w`-coordinate of `φ(z₁)⁻¹ * C⁽¹⁾(a₁, a₂)` (`paper.md:88`), proving recovery when `h₁ = 1`
  and `x ∈ Z(Q(q))`.
- `general_step1_counterexample_nonzero_x_w` and `general_step1_counterexample_h1_ge_two`:
  compiling counterexamples over `GaloisField 3 3` showing the literal `paper.md:88` Step-1
  equation fails when `x.w ≠ 0` or when `h₁ ≥ 2` (reflecting that `φ` is not a homomorphism on
  `Q(q)`).
- `general_z1_v_eq`, `general_z1_w_eq`, `general_z3_eq`, and `general_sequential_attack_cost`:
  the sequential key-recovery attack decoupling `a₁` via `z₁.v` and `a₂` via `z₃` in
  `|A₁| + |A₂| = 2q` evaluations (`paper.md:106–116`), and the message-space size `|Q₁(q)| = q^2`
  (`paper.md:117`).
-/

public section

namespace Papers.arxiv_2504_17919

/-- Sum of `v`-coordinates along a cover evaluation `v` at index `a`. -/
def coverSumV {F : Type*} [AddCommMonoid F] {n h : ℕ} {μ : Fin h → ℕ}
    (v : GroupCover (ReeSylow F n) h μ) (a : CoverIndex μ) : F :=
  ∑ i : Fin h, (v.blocks i (a i)).v

/-- Express `coverSumV` as a `Finset.sum` over `Fin h`. -/
theorem coverSumV_eq_sum {F : Type*} [AddCommMonoid F] {n h : ℕ} {μ : Fin h → ℕ}
    (v : GroupCover (ReeSylow F n) h μ) (a : CoverIndex μ) :
    coverSumV v a = ∑ i : Fin h, (v.blocks i (a i)).v := by rfl

/-- Sum of `w`-coordinates along a cover evaluation `v` at index `a`. -/
def coverSumW {F : Type*} [AddCommMonoid F] {n h : ℕ} {μ : Fin h → ℕ}
    (v : GroupCover (ReeSylow F n) h μ) (a : CoverIndex μ) : F :=
  ∑ i : Fin h, (v.blocks i (a i)).w

/-- Express `coverSumW` as a `Finset.sum` over `Fin h`. -/
theorem coverSumW_eq_sum {F : Type*} [AddCommMonoid F] {n h : ℕ} {μ : Fin h → ℕ}
    (v : GroupCover (ReeSylow F n) h μ) (a : CoverIndex μ) :
    coverSumW v a = ∑ i : Fin h, (v.blocks i (a i)).w := by rfl

/-- Sum of `σ`-coordinates along a cover evaluation `v` at index `a`. -/
def coverSumS {F : Type*} [AddCommMonoid F] {n h : ℕ} {μ : Fin h → ℕ}
    (v : GroupCover (ReeSylow F n) h μ) (a : CoverIndex μ) : F :=
  ∑ i : Fin h, (v.blocks i (a i)).σ

/-- Express `coverSumS` as a `Finset.sum` over `Fin h`. -/
theorem coverSumS_eq_sum {F : Type*} [AddCommMonoid F] {n h : ℕ} {μ : Fin h → ℕ}
    (v : GroupCover (ReeSylow F n) h μ) (a : CoverIndex μ) :
    coverSumS v a = ∑ i : Fin h, (v.blocks i (a i)).σ := by rfl

/-- The `v`-coordinate of `v.evalProd a` equals `coverSumV v a`. -/
theorem evalProd_v_eq_coverSumV {F : Type*} [CommRing F] [CharP F 3] {n h : ℕ} {μ : Fin h → ℕ}
    (v : GroupCover (ReeSylow F n) h μ) (a : CoverIndex μ) :
    (v.evalProd a).v = coverSumV v a := by
  rw [GroupCover.evalProd_eq_listProd, ReeSylow.listProd_v, List.map_map]
  simpa [coverSumV, Function.comp_def] using
    listSum_finRange_eq_sum (fun i : Fin h ↦ (v.blocks i (a i)).v)

/-- If every block entry of `v` lies in `Q₁(q)` (`v = 0`), then `v.evalProd a` equals
`U(0, coverSumW v a, coverSumS v a)`. -/
theorem evalProd_of_v_eq_zero {F : Type*} [CommRing F] [CharP F 3] {n h : ℕ} {μ : Fin h → ℕ}
    (v : GroupCover (ReeSylow F n) h μ) (a : CoverIndex μ)
    (hv : ∀ i : Fin h, (v.blocks i (a i)).v = 0) :
    v.evalProd a = ⟨0, coverSumW v a, coverSumS v a⟩ := by
  rw [GroupCover.evalProd_eq_listProd, ReeSylow.listProd_of_v_eq_zero]
  · simp only [List.map_map]
    ext
    · rfl
    · simpa [coverSumW, Function.comp_def] using
        listSum_finRange_eq_sum (fun i : Fin h ↦ (v.blocks i (a i)).w)
    · simpa [coverSumS, Function.comp_def] using
        listSum_finRange_eq_sum (fun i : Fin h ↦ (v.blocks i (a i)).σ)
  · intro u hu
    rcases List.mem_map.mp hu with ⟨i, _, rfl⟩
    exact hv i

/-- Public key of the general 2-component Ree-group encryption scheme (`paper.md:73`). -/
@[ext]
structure GeneralPublicKey (F : Type*) (n h₁ : ℕ) (μ₁ : Fin h₁ → ℕ)
    (h₂ : ℕ) (μ₂ : Fin h₂ → ℕ) where
  /-- First random cover `v_{(1)}` in `Q(q)`. -/
  v₁ : GroupCover (ReeSylow F n) h₁ μ₁
  /-- Second random cover `v_{(2)}` in `Q₁(q)`. -/
  v₂ : GroupCover (ReeSylow F n) h₂ μ₂
  /-- First masked public cover `ζ_{(1)}`. -/
  ζ₁ : GroupCover (ReeSylow F n) h₁ μ₁
  /-- Second masked public cover `ζ_{(2)}`. -/
  ζ₂ : GroupCover (ReeSylow F n) h₂ μ₂

/-- Ciphertext `(z₁, z₂, z₃)` of the general 2-component encryption scheme (`paper.md:79–82`). -/
@[ext]
structure GeneralCiphertext (F : Type*) (n : ℕ) where
  /-- First ciphertext component `z₁ = v₁'(a₁) * v₂'(a₂) * x`. -/
  z₁ : ReeSylow F n
  /-- Second ciphertext component `z₂ = ζ₁'(a₁) * ζ₂'(a₂)`. -/
  z₂ : ReeSylow F n
  /-- Third ciphertext component `z₃ = φ(v₂'(a₂))`. -/
  z₃ : ReeSylow F n
  deriving DecidableEq

/-- Full key-generation tuple for the general 2-component Ree-group scheme (`paper.md:54–73`). -/
structure GeneralKeyPair (F : Type*) [CommRing F] [CharP F 3] (n h₁ : ℕ) (μ₁ : Fin h₁ → ℕ)
    (h₂ : ℕ) (μ₂ : Fin h₂ → ℕ) where
  /-- First tame logarithmic signature `w_{(1)}` (for coordinate `w`). -/
  w₁ : TameLogSignature F h₁ μ₁
  /-- Second tame logarithmic signature `w_{(2)}` (for coordinate `σ`). -/
  w₂ : TameLogSignature F h₂ μ₂
  /-- First random cover `v_{(1)}` in `Q(q)`. -/
  v₁ : GroupCover (ReeSylow F n) h₁ μ₁
  /-- Second random cover `v_{(2)}` in `Q₁(q)`. -/
  v₂ : GroupCover (ReeSylow F n) h₂ μ₂
  /-- Blinding chain `ρ₀(1), ..., ρ_{h(1)}(1)`. -/
  ρ₁ : Fin (h₁ + 1) → ReeSylow F n
  /-- Blinding chain `ρ₀(2), ..., ρ_{h(2)}(2)`. -/
  ρ₂ : Fin (h₂ + 1) → ReeSylow F n
  /-- Chain linking condition `ρ_{h(1)} = ρ₀(2)` (`paper.md:66`). -/
  hlink : ρ₁ (Fin.last h₁) = ρ₂ 0
  /-- Standing condition `v_{ij(2)} ∈ Q₁(q)` (`paper.md:62`). -/
  hv₂_Q1 : ∀ i j, (v₂.blocks i j).v = 0

namespace GeneralKeyPair

variable {F : Type*} [CommRing F] [CharP F 3]
  {n h₁ : ℕ} {μ₁ : Fin h₁ → ℕ} {h₂ : ℕ} {μ₂ : Fin h₂ → ℕ}

/-- Standing nonzero-coordinate and non-central blinding conditions (`paper.md:64–66`). -/
def IsValid (kp : GeneralKeyPair F n h₁ μ₁ h₂ μ₂) : Prop :=
  (∀ i j, (kp.v₁.blocks i j).v ≠ 0 ∧ (kp.v₁.blocks i j).w ≠ 0 ∧ (kp.v₁.blocks i j).σ ≠ 0) ∧
  (∀ i j, (kp.v₂.blocks i j).w ≠ 0 ∧ (kp.v₂.blocks i j).σ ≠ 0) ∧
  (∀ i, kp.ρ₁ i ∉ Subgroup.center (ReeSylow F n) ∧
    (kp.ρ₁ i).v ≠ 0 ∧ (kp.ρ₁ i).w ≠ 0 ∧ (kp.ρ₁ i).σ ≠ 0) ∧
  (∀ i, kp.ρ₂ i ∉ Subgroup.center (ReeSylow F n) ∧
    (kp.ρ₂ i).v ≠ 0 ∧ (kp.ρ₂ i).w ≠ 0 ∧ (kp.ρ₂ i).σ ≠ 0)

/-- Masked cover `ζ_{(1)}` defined by `(ζ_{ij})_{(1)} = ρ_{i-1}⁻¹ φ(v_{ij(1)}) w_{ij(1)} ρ_i`
(`paper.md:70`). -/
def zeta₁ (kp : GeneralKeyPair F n h₁ μ₁ h₂ μ₂) : GroupCover (ReeSylow F n) h₁ μ₁ :=
  ((kp.v₁.map ReeSylow.projWS).mulEntrywise ⟨fun i j ↦ ReeSylow.beta (kp.w₁.blocks i j)⟩).conjugate
    kp.ρ₁

/-- Masked cover `ζ_{(2)}` defined by `(ζ_{ij})_{(2)} = ρ_{i-1}⁻¹ φ(v_{ij(2)}) w_{ij(2)} ρ_i`
(`paper.md:70`). -/
def zeta₂ (kp : GeneralKeyPair F n h₁ μ₁ h₂ μ₂) : GroupCover (ReeSylow F n) h₂ μ₂ :=
  ((kp.v₂.map ReeSylow.projWS).mulEntrywise ⟨fun i j ↦ ReeSylow.gamma (kp.w₂.blocks i j)⟩).conjugate
    kp.ρ₂

/-- Extract the public key `(v₁, v₂, ζ₁, ζ₂)` from a key pair (`paper.md:73`). -/
def toPublicKey (kp : GeneralKeyPair F n h₁ μ₁ h₂ μ₂) :
    GeneralPublicKey F n h₁ μ₁ h₂ μ₂ where
  v₁ := kp.v₁
  v₂ := kp.v₂
  ζ₁ := kp.zeta₁
  ζ₂ := kp.zeta₂

/-- Telescoping evaluation of `ζ₁'(a₁)`. -/
theorem evalProd_zeta₁ (kp : GeneralKeyPair F n h₁ μ₁ h₂ μ₂) (a₁ : CoverIndex μ₁) :
    kp.zeta₁.evalProd a₁ =
      (kp.ρ₁ 0)⁻¹ * ⟨0, coverSumW kp.v₁ a₁ + kp.w₁.evalSum a₁, coverSumS kp.v₁ a₁⟩ *
        kp.ρ₁ (Fin.last h₁) := by
  rw [zeta₁, GroupCover.evalProd_conjugate]
  congr 2
  rw [evalProd_of_v_eq_zero]
  · ext
    · rfl
    · simp only [coverSumW, GroupCover.mulEntrywise_blocks, GroupCover.map_blocks,
        ReeSylow.mul_w, ReeSylow.projWS_v, ReeSylow.projWS_w, ReeSylow.beta_w,
        zero_mul, sub_zero, Finset.sum_add_distrib, TameLogSignature.evalSum_eq_sum]
    · simp only [coverSumS, GroupCover.mulEntrywise_blocks, GroupCover.map_blocks,
        ReeSylow.mul_σ, ReeSylow.projWS_v, ReeSylow.projWS_w, ReeSylow.projWS_σ,
        ReeSylow.beta_v, ReeSylow.beta_σ, add_zero, zero_mul, sub_zero,
        zero_pow (by decide : 2 ≠ 0)]
  · intro i
    simp

/-- Telescoping evaluation of `ζ₂'(a₂)`. -/
theorem evalProd_zeta₂ (kp : GeneralKeyPair F n h₁ μ₁ h₂ μ₂) (a₂ : CoverIndex μ₂) :
    kp.zeta₂.evalProd a₂ =
      (kp.ρ₂ 0)⁻¹ * ⟨0, coverSumW kp.v₂ a₂, coverSumS kp.v₂ a₂ + kp.w₂.evalSum a₂⟩ *
        kp.ρ₂ (Fin.last h₂) := by
  rw [zeta₂, GroupCover.evalProd_conjugate]
  congr 2
  rw [evalProd_of_v_eq_zero]
  · ext
    · rfl
    · simp only [coverSumW, GroupCover.mulEntrywise_blocks, GroupCover.map_blocks,
        ReeSylow.mul_w, ReeSylow.projWS_v, ReeSylow.projWS_w, ReeSylow.gamma_w,
        add_zero, zero_mul, sub_zero]
    · simp only [coverSumS, GroupCover.mulEntrywise_blocks, GroupCover.map_blocks,
        ReeSylow.mul_σ, ReeSylow.projWS_v, ReeSylow.projWS_w, ReeSylow.projWS_σ,
        ReeSylow.gamma_v, ReeSylow.gamma_σ, zero_mul, sub_zero,
        zero_pow (by decide : 2 ≠ 0), Finset.sum_add_distrib, TameLogSignature.evalSum_eq_sum,
        add_zero]
  · intro i
    simp

end GeneralKeyPair

section GeneralEncryptDecrypt

variable {F : Type*} [CommRing F] [CharP F 3]
  {n h₁ : ℕ} {μ₁ : Fin h₁ → ℕ} {h₂ : ℕ} {μ₂ : Fin h₂ → ℕ}

/-- Encryption in the general 2-component Ree-group scheme (`paper.md:79`):
`z₁ = v₁'(a₁) * v₂'(a₂) * x`, `z₂ = ζ₁'(a₁) * ζ₂'(a₂)`, `z₃ = φ(v₂'(a₂))`. -/
def generalEncrypt (pk : GeneralPublicKey F n h₁ μ₁ h₂ μ₂) (x : ReeSylow F n)
    (a₁ : CoverIndex μ₁) (a₂ : CoverIndex μ₂) : GeneralCiphertext F n where
  z₁ := pk.v₁.evalProd a₁ * pk.v₂.evalProd a₂ * x
  z₂ := pk.ζ₁.evalProd a₁ * pk.ζ₂.evalProd a₂
  z₃ := ReeSylow.projWS (pk.v₂.evalProd a₂)

/-- Step-1 decryption quantity `C⁽¹⁾ = ρ₀(1) * z₂ * ρ_{h(2)}⁻¹` (`paper.md:88`). -/
def generalStep1C1 (kp : GeneralKeyPair F n h₁ μ₁ h₂ μ₂) (ct : GeneralCiphertext F n) :
    ReeSylow F n :=
  kp.ρ₁ 0 * ct.z₂ * (kp.ρ₂ (Fin.last h₂))⁻¹

/-- Step-1 decryption residue `C* = φ(z₁)⁻¹ * C⁽¹⁾` (`paper.md:88`). -/
def generalStep1Residue (kp : GeneralKeyPair F n h₁ μ₁ h₂ μ₂) (ct : GeneralCiphertext F n) :
    ReeSylow F n :=
  (ReeSylow.projWS ct.z₁)⁻¹ * generalStep1C1 kp ct

/-- Step-2 decryption residue `C⁽²⁾ * z₃⁻¹ = ρ₀(2) * (ζ₁'(a₁)⁻¹ * z₂) * ρ_{h(2)}⁻¹ * z₃⁻¹`
(`paper.md:91–98`). -/
def generalStep2Residue (kp : GeneralKeyPair F n h₁ μ₁ h₂ μ₂)
    (ct : GeneralCiphertext F n) (a₁ : CoverIndex μ₁) : ReeSylow F n :=
  kp.ρ₂ 0 * ((kp.zeta₁.evalProd a₁)⁻¹ * ct.z₂) * (kp.ρ₂ (Fin.last h₂))⁻¹ * ct.z₃⁻¹

/-- Exact evaluation of `C⁽¹⁾ = ρ₀(1) * z₂ * ρ_{h(2)}⁻¹` (`paper.md:88`). -/
theorem general_step1_C1_eq (kp : GeneralKeyPair F n h₁ μ₁ h₂ μ₂) (x : ReeSylow F n)
    (a₁ : CoverIndex μ₁) (a₂ : CoverIndex μ₂) :
    generalStep1C1 kp (generalEncrypt kp.toPublicKey x a₁ a₂) =
      ⟨0, coverSumW kp.v₁ a₁ + kp.w₁.evalSum a₁ + coverSumW kp.v₂ a₂,
          coverSumS kp.v₁ a₁ + (coverSumS kp.v₂ a₂ + kp.w₂.evalSum a₂)⟩ := by
  unfold generalStep1C1 generalEncrypt GeneralKeyPair.toPublicKey
  dsimp only
  rw [kp.evalProd_zeta₁ a₁, kp.evalProd_zeta₂ a₂, kp.hlink]
  have hcancel :
      kp.ρ₁ 0 *
        ((kp.ρ₁ 0)⁻¹ * ⟨0, coverSumW kp.v₁ a₁ + kp.w₁.evalSum a₁, coverSumS kp.v₁ a₁⟩ * kp.ρ₂ 0 *
          ((kp.ρ₂ 0)⁻¹ * ⟨0, coverSumW kp.v₂ a₂, coverSumS kp.v₂ a₂ + kp.w₂.evalSum a₂⟩ *
            kp.ρ₂ (Fin.last h₂))) *
        (kp.ρ₂ (Fin.last h₂))⁻¹ =
      (⟨0, coverSumW kp.v₁ a₁ + kp.w₁.evalSum a₁, coverSumS kp.v₁ a₁⟩ : ReeSylow F n) *
        ⟨0, coverSumW kp.v₂ a₂, coverSumS kp.v₂ a₂ + kp.w₂.evalSum a₂⟩ := by
    group
  rw [hcancel, ReeSylow.mul_of_v_eq_zero rfl rfl]

/-- Step 2 of the general 2-component decryption algorithm (`paper.md:91–98`): given the true `a₁`,
`C⁽²⁾ * z₃⁻¹ = γ(w₂(a₂))`, so `w₂.inv` recovers `a₂` unconditionally for every `x` and every
block lengths `h₁, h₂`. -/
theorem general_step2_recovers_a2 (kp : GeneralKeyPair F n h₁ μ₁ h₂ μ₂) (x : ReeSylow F n)
    (a₁ : CoverIndex μ₁) (a₂ : CoverIndex μ₂) :
    generalStep2Residue kp (generalEncrypt kp.toPublicKey x a₁ a₂) a₁ =
      ReeSylow.gamma (kp.w₂.evalSum a₂) ∧
    kp.w₂.inv (generalStep2Residue kp (generalEncrypt kp.toPublicKey x a₁ a₂) a₁).σ = a₂ := by
  have hv₂ : kp.v₂.evalProd a₂ = ⟨0, coverSumW kp.v₂ a₂, coverSumS kp.v₂ a₂⟩ :=
    evalProd_of_v_eq_zero kp.v₂ a₂ (fun i ↦ kp.hv₂_Q1 i (a₂ i))
  have hres : generalStep2Residue kp (generalEncrypt kp.toPublicKey x a₁ a₂) a₁ =
      ReeSylow.gamma (kp.w₂.evalSum a₂) := by
    unfold generalStep2Residue generalEncrypt GeneralKeyPair.toPublicKey
    dsimp only
    rw [inv_mul_cancel_left, kp.evalProd_zeta₂ a₂, hv₂]
    have hcancel :
        kp.ρ₂ 0 *
          ((kp.ρ₂ 0)⁻¹ * ⟨0, coverSumW kp.v₂ a₂, coverSumS kp.v₂ a₂ + kp.w₂.evalSum a₂⟩ *
            kp.ρ₂ (Fin.last h₂)) *
          (kp.ρ₂ (Fin.last h₂))⁻¹ =
        (⟨0, coverSumW kp.v₂ a₂, coverSumS kp.v₂ a₂ + kp.w₂.evalSum a₂⟩ : ReeSylow F n) := by
      group
    rw [hcancel, ReeSylow.inv_of_v_eq_zero (ReeSylow.projWS_v _),
      ReeSylow.mul_of_v_eq_zero rfl rfl]
    ext <;> simp
  exact ⟨hres, by rw [hres, ReeSylow.gamma_σ, kp.w₂.inv_evalSum]⟩

/-- Exact formula for the `w`-coordinate of `C* = φ(z₁)⁻¹ * C⁽¹⁾` (`paper.md:88`) on messages
`x ∈ Q₁(q)`: it equals `w₁(a₁) - x.w + (coverSumW v₁ a₁ - (v₁'(a₁)).w)`. -/
theorem general_step1_residue_w_eq (kp : GeneralKeyPair F n h₁ μ₁ h₂ μ₂)
    {x : ReeSylow F n} (hx : x.v = 0) (a₁ : CoverIndex μ₁) (a₂ : CoverIndex μ₂) :
    (generalStep1Residue kp (generalEncrypt kp.toPublicKey x a₁ a₂)).w =
      kp.w₁.evalSum a₁ - x.w + (coverSumW kp.v₁ a₁ - (kp.v₁.evalProd a₁).w) := by
  have hv₂ : kp.v₂.evalProd a₂ = ⟨0, coverSumW kp.v₂ a₂, coverSumS kp.v₂ a₂⟩ :=
    evalProd_of_v_eq_zero kp.v₂ a₂ (fun i ↦ kp.hv₂_Q1 i (a₂ i))
  have hz₁w : (generalEncrypt kp.toPublicKey x a₁ a₂).z₁.w =
      (kp.v₁.evalProd a₁).w + coverSumW kp.v₂ a₂ + x.w := by
    unfold generalEncrypt GeneralKeyPair.toPublicKey
    dsimp only
    rw [hv₂, ReeSylow.mul_right_of_v_eq_zero _ hx, ReeSylow.mul_right_of_v_eq_zero _ rfl]
  unfold generalStep1Residue
  rw [general_step1_C1_eq, ReeSylow.inv_of_v_eq_zero (ReeSylow.projWS_v _),
    ReeSylow.mul_of_v_eq_zero rfl rfl]
  simp only [ReeSylow.projWS_w, hz₁w]
  ring

/-- Conditional recovery for Step 1 of the general 2-component scheme: when `h₁ = 1` and `x` lies
in the center `Z(Q(q))` (`x.v = 0 ∧ x.w = 0`), `C*.w = w₁(a₁)`, so decryption recovers `a₁`, `a₂`,
and `x`. -/
theorem general_step1_recovers_of_h1_one_central
    {μ₁ : Fin 1 → ℕ} (kp : GeneralKeyPair F n 1 μ₁ h₂ μ₂)
    {x : ReeSylow F n} (hx : x ∈ Subgroup.center (ReeSylow F n))
    (a₁ : CoverIndex μ₁) (a₂ : CoverIndex μ₂) :
    let ct := generalEncrypt kp.toPublicKey x a₁ a₂
    (generalStep1Residue kp ct).w = kp.w₁.evalSum a₁ ∧
    kp.w₁.inv (generalStep1Residue kp ct).w = a₁ ∧
    (kp.v₁.evalProd (kp.w₁.inv (generalStep1Residue kp ct).w) *
      kp.v₂.evalProd (kp.w₂.inv (generalStep2Residue kp ct
        (kp.w₁.inv (generalStep1Residue kp ct).w)).σ))⁻¹ * ct.z₁ = x := by
  rw [ReeSylow.mem_center_iff] at hx
  rcases hx with ⟨hxv, hxw⟩
  have hprod1 : kp.v₁.evalProd a₁ = kp.v₁.blocks 0 (a₁ 0) :=
    GroupCover.evalProd_one kp.v₁ a₁
  have hsum1 : coverSumW kp.v₁ a₁ = (kp.v₁.blocks 0 (a₁ 0)).w := by
    simp [coverSumW]
  have hw_eq : (generalStep1Residue kp (generalEncrypt kp.toPublicKey x a₁ a₂)).w =
      kp.w₁.evalSum a₁ := by
    rw [general_step1_residue_w_eq kp hxv a₁ a₂, hxw, hprod1, hsum1]
    ring
  have ha1 : kp.w₁.inv (generalStep1Residue kp (generalEncrypt kp.toPublicKey x a₁ a₂)).w = a₁ := by
    rw [hw_eq, kp.w₁.inv_evalSum]
  have ha2 : kp.w₂.inv
      (generalStep2Residue kp (generalEncrypt kp.toPublicKey x a₁ a₂) a₁).σ = a₂ :=
    (general_step2_recovers_a2 kp x a₁ a₂).2
  refine ⟨hw_eq, ha1, ?_⟩
  rw [ha1, ha2]
  simp only [generalEncrypt, GeneralKeyPair.toPublicKey]
  group

/-! ### Sequential Key-Recovery Attack on the 2-Component Scheme (`paper.md:106–117`) -/

/-- First coordinate of `z₁` in the 2-component scheme depends only on `a₁`, not on `a₂` or
`x ∈ Q₁(q)` (`paper.md:106–110`). -/
theorem general_z1_v_eq (kp : GeneralKeyPair F n h₁ μ₁ h₂ μ₂)
    {x : ReeSylow F n} (hx : x.v = 0) (a₁ : CoverIndex μ₁) (a₂ : CoverIndex μ₂) :
    (generalEncrypt kp.toPublicKey x a₁ a₂).z₁.v = (kp.v₁.evalProd a₁).v := by
  have hv₂ : (kp.v₂.evalProd a₂).v = 0 := by
    rw [evalProd_of_v_eq_zero kp.v₂ a₂ (fun i ↦ kp.hv₂_Q1 i (a₂ i))]
  simp [generalEncrypt, GeneralKeyPair.toPublicKey, hv₂, hx]

/-- Second coordinate of `z₁` in the 2-component scheme (`paper.md:108`):
`z₁.w = (v₁'(a₁)).w + coverSumW v₂ a₂ + x.w`. -/
theorem general_z1_w_eq (kp : GeneralKeyPair F n h₁ μ₁ h₂ μ₂)
    {x : ReeSylow F n} (hx : x.v = 0) (a₁ : CoverIndex μ₁) (a₂ : CoverIndex μ₂) :
    (generalEncrypt kp.toPublicKey x a₁ a₂).z₁.w =
      (kp.v₁.evalProd a₁).w + coverSumW kp.v₂ a₂ + x.w := by
  have hv₂ : kp.v₂.evalProd a₂ = ⟨0, coverSumW kp.v₂ a₂, coverSumS kp.v₂ a₂⟩ :=
    evalProd_of_v_eq_zero kp.v₂ a₂ (fun i ↦ kp.hv₂_Q1 i (a₂ i))
  unfold generalEncrypt GeneralKeyPair.toPublicKey
  dsimp only
  rw [hv₂, ReeSylow.mul_right_of_v_eq_zero _ hx, ReeSylow.mul_right_of_v_eq_zero _ rfl]

/-- Third ciphertext component `z₃` depends only on `a₂`, completely independent of `a₁` and `x`
(`paper.md:111–114`). -/
theorem general_z3_eq (kp : GeneralKeyPair F n h₁ μ₁ h₂ μ₂) (x : ReeSylow F n)
    (a₁ : CoverIndex μ₁) (a₂ : CoverIndex μ₂) :
    (generalEncrypt kp.toPublicKey x a₁ a₂).z₃ = ⟨0, coverSumW kp.v₂ a₂, coverSumS kp.v₂ a₂⟩ := by
  have hv₂ : kp.v₂.evalProd a₂ = ⟨0, coverSumW kp.v₂ a₂, coverSumS kp.v₂ a₂⟩ :=
    evalProd_of_v_eq_zero kp.v₂ a₂ (fun i ↦ kp.hv₂_Q1 i (a₂ i))
  unfold generalEncrypt GeneralKeyPair.toPublicKey
  dsimp only
  rw [hv₂, ReeSylow.projWS_of_v_eq_zero rfl]

/-- Sequential key-recovery complexity (`paper.md:116`): searching `a₁` against `z₁.v` and
independently searching `a₂` against `z₃` inspects `|A₁| + |A₂| = 2 * |F|` candidates in total,
uniquely recovering `(a₁, a₂)` whenever `a₁ ↦ (v₁'(a₁)).v` and `a₂ ↦ φ(v₂'(a₂))` are injective. -/
theorem general_sequential_attack_cost [Fintype F] [DecidableEq F]
    (kp : GeneralKeyPair F n h₁ μ₁ h₂ μ₂) :
    Fintype.card (CoverIndex μ₁) + Fintype.card (CoverIndex μ₂) = 2 * Fintype.card F ∧
    (∀ (x : ReeSylow F n), x.v = 0 → ∀ (a₁ : CoverIndex μ₁) (a₂ : CoverIndex μ₂),
      let ct := generalEncrypt kp.toPublicKey x a₁ a₂
      let cand₁ := Finset.univ.filter (fun a₁' : CoverIndex μ₁ ↦ (kp.v₁.evalProd a₁').v = ct.z₁.v)
      let cand₂ := Finset.univ.filter (fun a₂' : CoverIndex μ₂ ↦
        ReeSylow.projWS (kp.v₂.evalProd a₂') = ct.z₃)
      a₁ ∈ cand₁ ∧ a₂ ∈ cand₂ ∧
      (Function.Injective (fun a₁' ↦ (kp.v₁.evalProd a₁').v) → cand₁ = {a₁}) ∧
      (Function.Injective (fun a₂' ↦ ReeSylow.projWS (kp.v₂.evalProd a₂')) → cand₂ = {a₂})) := by
  refine ⟨?_, ?_⟩
  · rw [kp.w₁.card_coverIndex_eq_card, kp.w₂.card_coverIndex_eq_card]
    ring
  · intro x hx a₁ a₂
    have hz1 : (generalEncrypt kp.toPublicKey x a₁ a₂).z₁.v = (kp.v₁.evalProd a₁).v :=
      general_z1_v_eq kp hx a₁ a₂
    have hz3 : (generalEncrypt kp.toPublicKey x a₁ a₂).z₃ = ReeSylow.projWS (kp.v₂.evalProd a₂) :=
      rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [hz1]
    · simp [hz3]
    · intro hinj
      ext a₁'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hz1]
      exact ⟨fun h ↦ hinj h, fun h ↦ congrArg (fun b ↦ (kp.v₁.evalProd b).v) h⟩
    · intro hinj
      ext a₂'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hz3]
      exact ⟨fun h ↦ hinj h, fun h ↦ congrArg (fun b ↦ ReeSylow.projWS (kp.v₂.evalProd b)) h⟩

/-- Message-space cardinality of the 2-component scheme is `|Q₁(q)| = |F|^2` (`paper.md:117`). -/
theorem general_message_space_card [Fintype F] [DecidableEq F] :
    Fintype.card (ReeSylow.derivedSubgroupQ1 F n) = Fintype.card F ^ 2 :=
  ReeSylow.card_derivedSubgroupQ1

end GeneralEncryptDecrypt

section Step1Counterexamples

local instance instFactPrimeThreeGeneral : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- Counterexample 1 to the literal Step-1 decryption equation `C* = φ(z₁)⁻¹ * C⁽¹⁾`
(`paper.md:88`) of the prior 2-component scheme: over `F_27 = GaloisField 3 3` (`n = 1`), for a
valid `IsValid` key pair with `h₁ = 1` and a message `x = U(0, 1, 0) ∈ Q₁(27)` (`x.w ≠ 0`),
`C*.w ≠ w₁(a₁)`. -/
theorem general_step1_counterexample_nonzero_x_w :
    ∃ (kp : GeneralKeyPair (GaloisField 3 3) 1 1 (fun _ ↦ 27) 3 (fun _ ↦ 3))
      (x : ReeSylow (GaloisField 3 3) 1)
      (a₁ : CoverIndex (fun _ : Fin 1 ↦ 27))
      (a₂ : CoverIndex (fun _ : Fin 3 ↦ 3)),
      kp.IsValid ∧ x ∈ ReeSylow.derivedSubgroupQ1 (GaloisField 3 3) 1 ∧
      (generalStep1Residue kp (generalEncrypt kp.toPublicKey x a₁ a₂)).w ≠ kp.w₁.evalSum a₁ := by
  classical
  let _ : Fintype (GaloisField 3 3) := Fintype.ofFinite (GaloisField 3 3)
  have hcard : Fintype.card (GaloisField 3 3) = 27 := by
    have h := GaloisField.card 3 (n := 3) (by decide : (3 : ℕ) ≠ 0)
    rw [Nat.card_eq_fintype_card] at h
    simpa using h
  let e : Fin 27 ≃ GaloisField 3 3 := (Fintype.equivFinOfCardEq hcard).symm
  let w₁ : TameLogSignature (GaloisField 3 3) 1 (fun _ ↦ 27) :=
    { blocks := fun _ j ↦ e j
      inv := fun x _ ↦ e.symm x
      left_inv := fun a ↦ by
        funext i
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        simp [e]
      right_inv := fun x ↦ by simp [e] }
  let u1 : ReeSylow (GaloisField 3 3) 1 := ⟨1, 1, 1⟩
  let u2 : ReeSylow (GaloisField 3 3) 1 := ⟨0, 1, 1⟩
  let kp : GeneralKeyPair (GaloisField 3 3) 1 1 (fun _ ↦ 27) 3 (fun _ ↦ 3) :=
    { w₁ := w₁
      w₂ := galoisFieldTameLogSignature 1
      v₁ := ⟨fun _ _ ↦ u1⟩
      v₂ := ⟨fun _ _ ↦ u2⟩
      ρ₁ := fun _ ↦ u1
      ρ₂ := fun _ ↦ u1
      hlink := rfl
      hv₂_Q1 := fun _ _ ↦ rfl }
  have hvalid : kp.IsValid := by
    refine ⟨fun _ _ ↦ ⟨one_ne_zero, one_ne_zero, one_ne_zero⟩,
            fun _ _ ↦ ⟨one_ne_zero, one_ne_zero⟩,
            fun _ ↦ ⟨?_, one_ne_zero, one_ne_zero, one_ne_zero⟩,
            fun _ ↦ ⟨?_, one_ne_zero, one_ne_zero, one_ne_zero⟩⟩
    · rw [ReeSylow.mem_center_iff]; exact fun h ↦ one_ne_zero h.1
    · rw [ReeSylow.mem_center_iff]; exact fun h ↦ one_ne_zero h.1
  let a₁ : CoverIndex (fun _ : Fin 1 ↦ 27) := fun _ ↦ (0 : Fin 27)
  let a₂ : CoverIndex (fun _ : Fin 3 ↦ 3) := fun _ ↦ (0 : Fin 3)
  refine ⟨kp, ReeSylow.beta 1, a₁, a₂, hvalid,
    (ReeSylow.mem_derivedSubgroupQ1_iff _).mpr (ReeSylow.beta_v 1), ?_⟩
  rw [general_step1_residue_w_eq kp (ReeSylow.beta_v 1) a₁ a₂]
  have hprod1 : kp.v₁.evalProd a₁ = u1 := GroupCover.evalProd_one kp.v₁ a₁
  have hsum1 : coverSumW kp.v₁ a₁ = u1.w := by
    simp [kp, coverSumW]
  rw [hprod1, hsum1, ReeSylow.beta_w]
  intro h
  have h1 : (1 : GaloisField 3 3) = 0 := by linear_combination -h
  exact one_ne_zero h1

/-- Counterexample 2 to the literal Step-1 decryption equation (`paper.md:88`) of the prior
2-component scheme: over `F_27 = GaloisField 3 3` (`n = 1`), even for central message `x = 1`
(`x.w = 0`), a valid `IsValid` multi-block key pair with `h₁ = 3` (`μ₁ = (3, 3, 3)`) violates
`C*.w = w₁(a₁)` because `φ` is not a homomorphism on `Q(27)`. -/
theorem general_step1_counterexample_h1_ge_two :
    ∃ (kp : GeneralKeyPair (GaloisField 3 3) 1 3 (fun _ ↦ 3) 3 (fun _ ↦ 3))
      (a₁ : CoverIndex (fun _ : Fin 3 ↦ 3))
      (a₂ : CoverIndex (fun _ : Fin 3 ↦ 3)),
      kp.IsValid ∧
      (generalStep1Residue kp (generalEncrypt kp.toPublicKey 1 a₁ a₂)).w ≠ kp.w₁.evalSum a₁ := by
  let u1 : ReeSylow (GaloisField 3 3) 1 := ⟨1, 1, 1⟩
  let u1Neg : ReeSylow (GaloisField 3 3) 1 := ⟨-1, 1, 1⟩
  let u2 : ReeSylow (GaloisField 3 3) 1 := ⟨0, 1, 1⟩
  let kp : GeneralKeyPair (GaloisField 3 3) 1 3 (fun _ ↦ 3) 3 (fun _ ↦ 3) :=
    { w₁ := galoisFieldTameLogSignature 1
      w₂ := galoisFieldTameLogSignature 1
      v₁ := ⟨fun i _ ↦ if i.val = 2 then u1Neg else u1⟩
      v₂ := ⟨fun _ _ ↦ u2⟩
      ρ₁ := fun _ ↦ u1
      ρ₂ := fun _ ↦ u1
      hlink := rfl
      hv₂_Q1 := fun _ _ ↦ rfl }
  have hneg1 : (-1 : GaloisField 3 3) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hvalid : kp.IsValid := by
    refine ⟨fun i _ ↦ ?_,
            fun _ _ ↦ ⟨one_ne_zero, one_ne_zero⟩,
            fun _ ↦ ⟨?_, one_ne_zero, one_ne_zero, one_ne_zero⟩,
            fun _ ↦ ⟨?_, one_ne_zero, one_ne_zero, one_ne_zero⟩⟩
    · by_cases hi : i.val = 2
      · simp [kp, hi, u1Neg, hneg1]
      · simp [kp, hi, u1]
    · rw [ReeSylow.mem_center_iff]; exact fun h ↦ one_ne_zero h.1
    · rw [ReeSylow.mem_center_iff]; exact fun h ↦ one_ne_zero h.1
  let a₁ : CoverIndex (fun _ : Fin 3 ↦ 3) := fun _ ↦ (0 : Fin 3)
  let a₂ : CoverIndex (fun _ : Fin 3 ↦ 3) := fun _ ↦ (0 : Fin 3)
  refine ⟨kp, a₁, a₂, hvalid, ?_⟩
  rw [general_step1_residue_w_eq kp ReeSylow.one_v a₁ a₂]
  have h3 : (3 : GaloisField 3 3) = 0 := by
    exact_mod_cast CharP.cast_eq_zero (GaloisField 3 3) 3
  have hprod : (kp.v₁.evalProd a₁).w = 1 := by
    rw [GroupCover.evalProd_three]
    simp only [kp, Fin.val_zero, Fin.val_one, Fin.val_two, OfNat.zero_ne_ofNat,
      OfNat.one_ne_ofNat, ite_false, ite_true, ReeSylow.mul_w, ReeSylow.mul_v, u1, u1Neg,
      one_pow, ReeSylow.neg_one_pow_reeExp]
    linear_combination h3
  have hsum : coverSumW kp.v₁ a₁ = 0 := by
    rw [coverSumW, Fin.sum_univ_three]
    simp only [kp, Fin.val_zero, Fin.val_one, Fin.val_two, OfNat.zero_ne_ofNat,
      OfNat.one_ne_ofNat, ite_false, ite_true, u1, u1Neg]
    linear_combination h3
  rw [hprod, hsum, ReeSylow.one_w]
  intro h
  have h1 : (1 : GaloisField 3 3) = 0 := by linear_combination -h
  exact one_ne_zero h1

end Step1Counterexamples

end Papers.arxiv_2504_17919
