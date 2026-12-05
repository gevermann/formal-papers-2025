module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenta Kasai, "Systematic Non-Binary
   Extension of LDPC-CSS Codes Preserving Orthogonality", arXiv:2510.25583 (v2),
   https://arxiv.org/abs/2510.25583. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25583.Defs
public import PaperLib.InformationTheory.Coding.CSSCode.HypergraphProduct
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Hypergraph-Product CSS Example and Explicit `GF(256)` Extension

Formalizes Section 3.1, Example 1 of `main.tex` (`arXiv:2510.25583v2`):

1. **General hypergraph-product Kronecker construction**: `hgpMatrixX`, `hgpMatrixZ`, CSS
   orthogonality `isCSSPair_hgpMatrix` via `Matrix.mul_kronecker_mul`, bridge to
   `QuantumCoding.CSSCode.hgpCode`, block length `hgpBlockLength_eq` (`n₁ * n₂ + r₁ * r₂`),
   and comparison with the cross-product sum `n₁ * r₂ + r₁ * n₂` (`hgpBlockLength_ne_cross_iff`,
   `hgpBlockLength_ne_cross`, `hgpBlockLength_example`).
2. **Concrete binary `6 × 13` HGP example**: `exH₁`, `exH₂`, `exHX`, `exHZ`, identification with
   reindexed Kronecker products (`exHX_eq_hgpMatrixX`, `exHZ_eq_hgpMatrixZ`), CSS orthogonality
   (`isCSSPair_exHX_exHZ`), `0/2`-overlap property (`exHX_exHZ_zeroOrTwoOverlap`), column weights
   in `{1, 2, 3}` (`ex_col_weights_one_to_three`), and all `16` overlap pairs
   (`ex_overlapSet_list`).
3. **Modulo-`255` congruences and `GF(256)` witness**: hexadecimal byte tables `exHexX`, `exHexZ`,
   decoded exponents `exExpX`, `exExpZ`, the `16` congruences mod `255`
   (`ex_congruences_mod_255`), `exHΓ`, `exHΔ`, `ex_hex_power_index_note`,
   `isSupportPreservingExtension_exH`, and `exists_ex_gf256_cssCode` on `GaloisField 2 8`.
-/

public section

namespace Papers.arxiv_2510_25583

open Finset Matrix
open scoped Kronecker

/-! ### 1. General Hypergraph-Product Kronecker Construction -/

section GeneralHGP

variable {ρ₁ ι₁ ρ₂ ι₂ : Type*}

/-- The hypergraph-product `X`-parity-check matrix `[H₁ ⊗ I_{ι₂} | I_{ρ₁} ⊗ H₂ᵀ]`. -/
def hgpMatrixX [DecidableEq ι₂] [DecidableEq ρ₁]
    (H₁ : Matrix ρ₁ ι₁ (ZMod 2)) (H₂ : Matrix ρ₂ ι₂ (ZMod 2)) :
    Matrix (ρ₁ × ι₂) ((ι₁ × ι₂) ⊕ (ρ₁ × ρ₂)) (ZMod 2) :=
  Matrix.fromCols (H₁ ⊗ₖ (1 : Matrix ι₂ ι₂ (ZMod 2))) ((1 : Matrix ρ₁ ρ₁ (ZMod 2)) ⊗ₖ H₂ᵀ)

/-- Unfolding characterization of `hgpMatrixX`. -/
theorem hgpMatrixX_def [DecidableEq ι₂] [DecidableEq ρ₁]
    (H₁ : Matrix ρ₁ ι₁ (ZMod 2)) (H₂ : Matrix ρ₂ ι₂ (ZMod 2)) :
    hgpMatrixX H₁ H₂ =
      Matrix.fromCols (H₁ ⊗ₖ (1 : Matrix ι₂ ι₂ (ZMod 2)))
        ((1 : Matrix ρ₁ ρ₁ (ZMod 2)) ⊗ₖ H₂ᵀ) := by
  unfold hgpMatrixX; rfl

/-- Left-block entry evaluation of `hgpMatrixX`. -/
@[simp, grind =]
theorem hgpMatrixX_apply_inl [DecidableEq ι₂] [DecidableEq ρ₁]
    (H₁ : Matrix ρ₁ ι₁ (ZMod 2)) (H₂ : Matrix ρ₂ ι₂ (ZMod 2))
    (i₁ : ρ₁) (j₂ : ι₂) (k₁ : ι₁) (k₂ : ι₂) :
    hgpMatrixX H₁ H₂ (i₁, j₂) (.inl (k₁, k₂)) = if j₂ = k₂ then H₁ i₁ k₁ else 0 := by
  simp [hgpMatrixX_def, Matrix.one_apply]

/-- Right-block entry evaluation of `hgpMatrixX`. -/
@[simp, grind =]
theorem hgpMatrixX_apply_inr [DecidableEq ι₂] [DecidableEq ρ₁]
    (H₁ : Matrix ρ₁ ι₁ (ZMod 2)) (H₂ : Matrix ρ₂ ι₂ (ZMod 2))
    (i₁ : ρ₁) (j₂ : ι₂) (l₁ : ρ₁) (l₂ : ρ₂) :
    hgpMatrixX H₁ H₂ (i₁, j₂) (.inr (l₁, l₂)) = if i₁ = l₁ then H₂ l₂ j₂ else 0 := by
  simp [hgpMatrixX_def, Matrix.one_apply]

/-- The hypergraph-product `Z`-parity-check matrix `[I_{ι₁} ⊗ H₂ | H₁ᵀ ⊗ I_{ρ₂}]`. -/
def hgpMatrixZ [DecidableEq ι₁] [DecidableEq ρ₂]
    (H₁ : Matrix ρ₁ ι₁ (ZMod 2)) (H₂ : Matrix ρ₂ ι₂ (ZMod 2)) :
    Matrix (ι₁ × ρ₂) ((ι₁ × ι₂) ⊕ (ρ₁ × ρ₂)) (ZMod 2) :=
  Matrix.fromCols ((1 : Matrix ι₁ ι₁ (ZMod 2)) ⊗ₖ H₂) (H₁ᵀ ⊗ₖ (1 : Matrix ρ₂ ρ₂ (ZMod 2)))

/-- Unfolding characterization of `hgpMatrixZ`. -/
theorem hgpMatrixZ_def [DecidableEq ι₁] [DecidableEq ρ₂]
    (H₁ : Matrix ρ₁ ι₁ (ZMod 2)) (H₂ : Matrix ρ₂ ι₂ (ZMod 2)) :
    hgpMatrixZ H₁ H₂ =
      Matrix.fromCols ((1 : Matrix ι₁ ι₁ (ZMod 2)) ⊗ₖ H₂)
        (H₁ᵀ ⊗ₖ (1 : Matrix ρ₂ ρ₂ (ZMod 2))) := by
  unfold hgpMatrixZ; rfl

/-- Left-block entry evaluation of `hgpMatrixZ`. -/
@[simp, grind =]
theorem hgpMatrixZ_apply_inl [DecidableEq ι₁] [DecidableEq ρ₂]
    (H₁ : Matrix ρ₁ ι₁ (ZMod 2)) (H₂ : Matrix ρ₂ ι₂ (ZMod 2))
    (k₁ : ι₁) (l₂ : ρ₂) (k'₁ : ι₁) (j₂ : ι₂) :
    hgpMatrixZ H₁ H₂ (k₁, l₂) (.inl (k'₁, j₂)) = if k₁ = k'₁ then H₂ l₂ j₂ else 0 := by
  simp [hgpMatrixZ_def, Matrix.one_apply]

/-- Right-block entry evaluation of `hgpMatrixZ`. -/
@[simp, grind =]
theorem hgpMatrixZ_apply_inr [DecidableEq ι₁] [DecidableEq ρ₂]
    (H₁ : Matrix ρ₁ ι₁ (ZMod 2)) (H₂ : Matrix ρ₂ ι₂ (ZMod 2))
    (k₁ : ι₁) (l₂ : ρ₂) (i₁ : ρ₁) (l'₂ : ρ₂) :
    hgpMatrixZ H₁ H₂ (k₁, l₂) (.inr (i₁, l'₂)) = if l₂ = l'₂ then H₁ i₁ k₁ else 0 := by
  simp [hgpMatrixZ_def, Matrix.one_apply]

/-- Binary CSS orthogonality `H_X * H_Zᵀ = 0` for the Kronecker hypergraph-product pair, proved
via the Kronecker mixed-product property over `ZMod 2`. -/
theorem isCSSPair_hgpMatrix [Fintype ρ₁] [Fintype ι₁] [Fintype ρ₂] [Fintype ι₂]
    [DecidableEq ρ₁] [DecidableEq ι₁] [DecidableEq ρ₂] [DecidableEq ι₂]
    (H₁ : Matrix ρ₁ ι₁ (ZMod 2)) (H₂ : Matrix ρ₂ ι₂ (ZMod 2)) :
    TauCeti.IsCSSPair (hgpMatrixX H₁ H₂) (hgpMatrixZ H₁ H₂) := by
  rw [TauCeti.isCSSPair_def, hgpMatrixX_def, hgpMatrixZ_def, Matrix.transpose_fromCols,
    Matrix.fromCols_mul_fromRows]
  have ht1 : ((1 : Matrix ι₁ ι₁ (ZMod 2)) ⊗ₖ H₂)ᵀ = (1 : Matrix ι₁ ι₁ (ZMod 2)) ⊗ₖ H₂ᵀ := by
    rw [← Matrix.kroneckerMap_transpose, Matrix.transpose_one]
  have ht2 : (H₁ᵀ ⊗ₖ (1 : Matrix ρ₂ ρ₂ (ZMod 2)))ᵀ = H₁ ⊗ₖ (1 : Matrix ρ₂ ρ₂ (ZMod 2)) := by
    rw [← Matrix.kroneckerMap_transpose, Matrix.transpose_transpose, Matrix.transpose_one]
  rw [ht1, ht2, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
  ext i j
  simp [CharTwo.add_self_eq_zero]

/-- Package `(hgpMatrixX H₁ H₂, hgpMatrixZ H₁ H₂)` as a `TauCeti.CSSCode` over `ZMod 2`. -/
def hgpCSSCode [Fintype ρ₁] [Fintype ι₁] [Fintype ρ₂] [Fintype ι₂]
    [DecidableEq ρ₁] [DecidableEq ι₁] [DecidableEq ρ₂] [DecidableEq ι₂]
    (H₁ : Matrix ρ₁ ι₁ (ZMod 2)) (H₂ : Matrix ρ₂ ι₂ (ZMod 2)) :
    TauCeti.CSSCode (ZMod 2) ((ι₁ × ι₂) ⊕ (ρ₁ × ρ₂)) (ρ₁ × ι₂) (ι₁ × ρ₂) where
  checkX := hgpMatrixX H₁ H₂
  checkZ := hgpMatrixZ H₁ H₂
  comm := isCSSPair_hgpMatrix H₁ H₂

/-- Unfolding characterization of `hgpCSSCode`. -/
theorem hgpCSSCode_def [Fintype ρ₁] [Fintype ι₁] [Fintype ρ₂] [Fintype ι₂]
    [DecidableEq ρ₁] [DecidableEq ι₁] [DecidableEq ρ₂] [DecidableEq ι₂]
    (H₁ : Matrix ρ₁ ι₁ (ZMod 2)) (H₂ : Matrix ρ₂ ι₂ (ZMod 2)) :
    hgpCSSCode H₁ H₂ = ⟨hgpMatrixX H₁ H₂, hgpMatrixZ H₁ H₂, isCSSPair_hgpMatrix H₁ H₂⟩ := by
  unfold hgpCSSCode; rfl

/-- The `X`-check matrix of `hgpCSSCode H₁ H₂` is `hgpMatrixX H₁ H₂`. -/
@[simp]
theorem hgpCSSCode_checkX [Fintype ρ₁] [Fintype ι₁] [Fintype ρ₂] [Fintype ι₂]
    [DecidableEq ρ₁] [DecidableEq ι₁] [DecidableEq ρ₂] [DecidableEq ι₂]
    (H₁ : Matrix ρ₁ ι₁ (ZMod 2)) (H₂ : Matrix ρ₂ ι₂ (ZMod 2)) :
    (hgpCSSCode H₁ H₂).checkX = hgpMatrixX H₁ H₂ := by
  rw [hgpCSSCode_def]

/-- The `Z`-check matrix of `hgpCSSCode H₁ H₂` is `hgpMatrixZ H₁ H₂`. -/
@[simp]
theorem hgpCSSCode_checkZ [Fintype ρ₁] [Fintype ι₁] [Fintype ρ₂] [Fintype ι₂]
    [DecidableEq ρ₁] [DecidableEq ι₁] [DecidableEq ρ₂] [DecidableEq ι₂]
    (H₁ : Matrix ρ₁ ι₁ (ZMod 2)) (H₂ : Matrix ρ₂ ι₂ (ZMod 2)) :
    (hgpCSSCode H₁ H₂).checkZ = hgpMatrixZ H₁ H₂ := by
  rw [hgpCSSCode_def]

/-- `hgpMatrixX H₁ H₂` coincides with `(QuantumCoding.CSSCode.hgpCode H₁ H₂).hZ`. -/
theorem hgpMatrixX_eq_hgpCode_hZ
    [DecidableEq ρ₁] [DecidableEq ι₁] [DecidableEq ρ₂] [DecidableEq ι₂]
    (H₁ : Matrix ρ₁ ι₁ (ZMod 2)) (H₂ : Matrix ρ₂ ι₂ (ZMod 2)) :
    hgpMatrixX H₁ H₂ = (QuantumCoding.CSSCode.hgpCode H₁ H₂).hZ := by
  ext ⟨i₁, j₂⟩ (⟨k₁, k₂⟩ | ⟨l₁, l₂⟩) <;> simp

/-- `hgpMatrixZ H₁ H₂` coincides with `(QuantumCoding.CSSCode.hgpCode H₁ H₂).hX`. -/
theorem hgpMatrixZ_eq_hgpCode_hX
    [DecidableEq ρ₁] [DecidableEq ι₁] [DecidableEq ρ₂] [DecidableEq ι₂]
    (H₁ : Matrix ρ₁ ι₁ (ZMod 2)) (H₂ : Matrix ρ₂ ι₂ (ZMod 2)) :
    hgpMatrixZ H₁ H₂ = (QuantumCoding.CSSCode.hgpCode H₁ H₂).hX := by
  ext ⟨k₁, l₂⟩ (⟨k'₁, j₂⟩ | ⟨i₁, l'₂⟩) <;> simp

/-- Under coordinate swap `Prod.swap` on each factor, `hgpMatrixX H₁ H₂` matches
`(QuantumCoding.CSSCode.hgpCode H₂ H₁).hX`. -/
theorem hgpMatrixX_eq_reindex_hgpCode_swap
    [DecidableEq ρ₁] [DecidableEq ι₁] [DecidableEq ρ₂] [DecidableEq ι₂]
    (H₁ : Matrix ρ₁ ι₁ (ZMod 2)) (H₂ : Matrix ρ₂ ι₂ (ZMod 2)) :
    hgpMatrixX H₁ H₂ =
      Matrix.reindex (Equiv.prodComm ι₂ ρ₁)
        (Equiv.sumCongr (Equiv.prodComm ι₂ ι₁) (Equiv.prodComm ρ₂ ρ₁))
        (QuantumCoding.CSSCode.hgpCode H₂ H₁).hX := by
  ext ⟨i₁, j₂⟩ (⟨k₁, k₂⟩ | ⟨l₁, l₂⟩) <;> simp

/-- Under coordinate swap `Prod.swap` on each factor, `hgpMatrixZ H₁ H₂` matches
`(QuantumCoding.CSSCode.hgpCode H₂ H₁).hZ`. -/
theorem hgpMatrixZ_eq_reindex_hgpCode_swap
    [DecidableEq ρ₁] [DecidableEq ι₁] [DecidableEq ρ₂] [DecidableEq ι₂]
    (H₁ : Matrix ρ₁ ι₁ (ZMod 2)) (H₂ : Matrix ρ₂ ι₂ (ZMod 2)) :
    hgpMatrixZ H₁ H₂ =
      Matrix.reindex (Equiv.prodComm ρ₂ ι₁)
        (Equiv.sumCongr (Equiv.prodComm ι₂ ι₁) (Equiv.prodComm ρ₂ ρ₁))
        (QuantumCoding.CSSCode.hgpCode H₂ H₁).hZ := by
  ext ⟨k₁, l₂⟩ (⟨k'₁, j₂⟩ | ⟨i₁, l'₂⟩) <;> simp

/-- The dual of `hgpCSSCode H₁ H₂` matches `QuantumCoding.CSSCode.hgpCode H₁ H₂` on both check
matrices. -/
theorem hgpCSSCode_dual_eq_hgpCode [Fintype ρ₁] [Fintype ι₁] [Fintype ρ₂] [Fintype ι₂]
    [DecidableEq ρ₁] [DecidableEq ι₁] [DecidableEq ρ₂] [DecidableEq ι₂]
    (H₁ : Matrix ρ₁ ι₁ (ZMod 2)) (H₂ : Matrix ρ₂ ι₂ (ZMod 2)) :
    (hgpCSSCode H₁ H₂).dual =
      ⟨(QuantumCoding.CSSCode.hgpCode H₁ H₂).hX,
        (QuantumCoding.CSSCode.hgpCode H₁ H₂).hZ,
        QuantumCoding.CSSCode.hgpCode_commutes H₁ H₂⟩ := by
  ext <;> simp [hgpMatrixX_eq_hgpCode_hZ, hgpMatrixZ_eq_hgpCode_hX]

/-- Block length `n₁ * n₂ + r₁ * r₂` for `r₁ × n₁` and `r₂ × n₂` seed matrices. -/
theorem hgpBlockLength_eq (r₁ n₁ r₂ n₂ : ℕ) :
    Fintype.card ((Fin n₁ × Fin n₂) ⊕ (Fin r₁ × Fin r₂)) = n₁ * n₂ + r₁ * r₂ := by
  simp

/-- Exact characterization of when the hypergraph-product block length `n₁ * n₂ + r₁ * r₂`
differs from the cross-product sum `n₁ * r₂ + r₁ * n₂`. -/
theorem hgpBlockLength_ne_cross_iff (r₁ n₁ r₂ n₂ : ℕ) :
    Fintype.card ((Fin n₁ × Fin n₂) ⊕ (Fin r₁ × Fin r₂)) ≠ n₁ * r₂ + r₁ * n₂ ↔
      n₁ ≠ r₁ ∧ n₂ ≠ r₂ := by
  rw [hgpBlockLength_eq]
  have hdiff : ((n₁ : ℤ) * n₂ + r₁ * r₂) - (n₁ * r₂ + r₁ * n₂) =
      ((n₁ : ℤ) - r₁) * (n₂ - r₂) := by ring
  constructor
  · intro hne
    constructor <;> intro heq <;> apply hne <;> subst heq <;> ring
  · rintro ⟨h₁, h₂⟩ heq
    have hmul : ((n₁ : ℤ) - r₁) * (n₂ - r₂) = 0 := by
      rw [← hdiff]
      have hcast : ((n₁ * n₂ + r₁ * r₂ : ℕ) : ℤ) = ((n₁ * r₂ + r₁ * n₂ : ℕ) : ℤ) :=
        congrArg Nat.cast heq
      push_cast at hcast; omega
    rcases mul_eq_zero.mp hmul with h1 | h2
    · exact h₁ (Nat.cast_injective (sub_eq_zero.mp h1))
    · exact h₂ (Nat.cast_injective (sub_eq_zero.mp h2))

/-- The hypergraph-product block length `n₁ * n₂ + r₁ * r₂` differs from `n₁ * r₂ + r₁ * n₂`
whenever `n₁ ≠ r₁` and `n₂ ≠ r₂`. -/
theorem hgpBlockLength_ne_cross {r₁ n₁ r₂ n₂ : ℕ} (h₁ : n₁ ≠ r₁) (h₂ : n₂ ≠ r₂) :
    Fintype.card ((Fin n₁ × Fin n₂) ⊕ (Fin r₁ × Fin r₂)) ≠ n₁ * r₂ + r₁ * n₂ :=
  (hgpBlockLength_ne_cross_iff r₁ n₁ r₂ n₂).mpr ⟨h₁, h₂⟩

/-- Explicit block-length evaluation on Example 1's parameters `(r₁, n₁, r₂, n₂) = (2, 3, 2, 3)`:
the block length is `3 * 3 + 2 * 2 = 13` (distinct from `3 * 2 + 2 * 3 = 12`). -/
theorem hgpBlockLength_example :
    Fintype.card ((Fin 3 × Fin 3) ⊕ (Fin 2 × Fin 2)) = 13 ∧
      3 * 2 + 2 * 3 = 12 ∧
      Fintype.card ((Fin 3 × Fin 3) ⊕ (Fin 2 × Fin 2)) ≠ 3 * 2 + 2 * 3 :=
  ⟨hgpBlockLength_eq 2 3 2 3, rfl, hgpBlockLength_ne_cross (by decide) (by decide)⟩

end GeneralHGP

/-! ### 2. Concrete Binary `6 × 13` Hypergraph-Product Example -/

section ConcreteBinaryExample

/-- First seed matrix `H₁ ∈ {0, 1}^{2 × 3}` of the explicit hypergraph-product example. -/
def exH₁ : Matrix (Fin 2) (Fin 3) (ZMod 2) :=
  Matrix.of fun i j ↦ (if i = 0 then ![1, 1, 1] else ![0, 1, 0]) j

/-- Unfolding characterization of `exH₁`. -/
theorem exH₁_def :
    exH₁ = Matrix.of fun i j ↦ (if i = 0 then ![1, 1, 1] else ![0, 1, 0]) j := by
  unfold exH₁; rfl

/-- Entrywise evaluation of `exH₁`. -/
@[simp]
theorem exH₁_apply (i : Fin 2) (j : Fin 3) :
    exH₁ i j = (if i = 0 then ![1, 1, 1] else ![0, 1, 0]) j := by
  rw [exH₁_def]; rfl

/-- Second seed matrix `H₂ ∈ {0, 1}^{2 × 3}` of the explicit hypergraph-product example. -/
def exH₂ : Matrix (Fin 2) (Fin 3) (ZMod 2) :=
  Matrix.of fun i j ↦ (if i = 0 then ![1, 0, 0] else ![1, 1, 1]) j

/-- Unfolding characterization of `exH₂`. -/
theorem exH₂_def :
    exH₂ = Matrix.of fun i j ↦ (if i = 0 then ![1, 0, 0] else ![1, 1, 1]) j := by
  unfold exH₂; rfl

/-- Entrywise evaluation of `exH₂`. -/
@[simp]
theorem exH₂_apply (i : Fin 2) (j : Fin 3) :
    exH₂ i j = (if i = 0 then ![1, 0, 0] else ![1, 1, 1]) j := by
  rw [exH₂_def]; rfl

/-- Explicit `6 × 13` binary `X`-parity-check matrix `H_X`. -/
def exHX : Matrix (Fin 6) (Fin 13) (ZMod 2) :=
  Matrix.of fun i j ↦
    (match i.1 with
      | 0 => ![1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0]
      | 1 => ![0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0]
      | 2 => ![0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0]
      | 3 => ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1]
      | 4 => ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1]
      | _ => ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1]) j

/-- Unfolding characterization of `exHX`. -/
theorem exHX_def :
    exHX = Matrix.of fun i j ↦
      (match i.1 with
        | 0 => ![1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0]
        | 1 => ![0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0]
        | 2 => ![0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0]
        | 3 => ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1]
        | 4 => ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1]
        | _ => ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1]) j := by
  unfold exHX; rfl

/-- Entrywise evaluation of `exHX`. -/
@[simp]
theorem exHX_apply (i : Fin 6) (j : Fin 13) :
    exHX i j =
      (match i.1 with
        | 0 => ![1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0]
        | 1 => ![0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0]
        | 2 => ![0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0]
        | 3 => ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1]
        | 4 => ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1]
        | _ => ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1]) j := by
  rw [exHX_def]; rfl

/-- Explicit `6 × 13` binary `Z`-parity-check matrix `H_Z`. -/
def exHZ : Matrix (Fin 6) (Fin 13) (ZMod 2) :=
  Matrix.of fun i j ↦
    (match i.1 with
      | 0 => ![1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]
      | 1 => ![1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]
      | 2 => ![0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0]
      | 3 => ![0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 1, 0, 1]
      | 4 => ![0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0]
      | _ => ![0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0]) j

/-- Unfolding characterization of `exHZ`. -/
theorem exHZ_def :
    exHZ = Matrix.of fun i j ↦
      (match i.1 with
        | 0 => ![1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]
        | 1 => ![1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]
        | 2 => ![0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0]
        | 3 => ![0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 1, 0, 1]
        | 4 => ![0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0]
        | _ => ![0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0]) j := by
  unfold exHZ; rfl

/-- Entrywise evaluation of `exHZ`. -/
@[simp]
theorem exHZ_apply (i : Fin 6) (j : Fin 13) :
    exHZ i j =
      (match i.1 with
        | 0 => ![1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]
        | 1 => ![1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]
        | 2 => ![0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0]
        | 3 => ![0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 1, 0, 1]
        | 4 => ![0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0]
        | _ => ![0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0]) j := by
  rw [exHZ_def]; rfl

private def exColEquiv : (Fin 3 × Fin 3) ⊕ (Fin 2 × Fin 2) ≃ Fin 13 :=
  (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv

/-- `exHX` agrees entrywise with the reindexed Kronecker matrix `hgpMatrixX exH₁ exH₂`. -/
theorem exHX_eq_hgpMatrixX :
    exHX = Matrix.reindex (finProdFinEquiv : Fin 2 × Fin 3 ≃ Fin 6)
      ((Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv)
      (hgpMatrixX exH₁ exH₂) := by
  ext i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  fin_cases i <;> fin_cases j <;> decide

/-- `exHZ` agrees entrywise with the reindexed Kronecker matrix `hgpMatrixZ exH₁ exH₂`. -/
theorem exHZ_eq_hgpMatrixZ :
    exHZ = Matrix.reindex (finProdFinEquiv : Fin 3 × Fin 2 ≃ Fin 6)
      ((Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv)
      (hgpMatrixZ exH₁ exH₂) := by
  ext i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  fin_cases i <;> fin_cases j <;> decide

private lemma isCSSPair_reindex {R ι ι' ρX ρX' ρZ ρZ' : Type*}
    [CommRing R] [Fintype ι] [Fintype ι']
    (eX : ρX ≃ ρX') (eZ : ρZ ≃ ρZ') (eC : ι ≃ ι')
    {HX : Matrix ρX ι R} {HZ : Matrix ρZ ι R} (h : TauCeti.IsCSSPair HX HZ) :
    TauCeti.IsCSSPair (Matrix.reindex eX eC HX) (Matrix.reindex eZ eC HZ) := by
  rw [TauCeti.isCSSPair_def] at h ⊢
  rw [Matrix.reindex_apply, Matrix.reindex_apply]
  have hT : (HZ.submatrix eZ.symm eC.symm)ᵀ = HZᵀ.submatrix eC.symm eZ.symm := rfl
  rw [hT, Matrix.submatrix_mul_equiv, h]
  simp [Matrix.submatrix_zero]

/-- The explicit `6 × 13` binary pair `(exHX, exHZ)` satisfies `exHX * exHZᵀ = 0` over
`ZMod 2`. -/
theorem isCSSPair_exHX_exHZ : TauCeti.IsCSSPair exHX exHZ := by
  rw [exHX_eq_hgpMatrixX, exHZ_eq_hgpMatrixZ]
  exact isCSSPair_reindex finProdFinEquiv finProdFinEquiv exColEquiv
    (isCSSPair_hgpMatrix exH₁ exH₂)

private def expectedOverlap (i i' : Fin 6) : Option (Fin 13 × Fin 13) :=
  match i.1, i'.1 with
  | 0, 0 => some (0, 9)   | 0, 1 => some (0, 10)  | 0, 2 => some (3, 9)
  | 0, 3 => some (3, 10)  | 0, 4 => some (6, 9)   | 0, 5 => some (6, 10)
  | 1, 1 => some (1, 10)  | 1, 3 => some (4, 10)  | 1, 5 => some (7, 10)
  | 2, 1 => some (2, 10)  | 2, 3 => some (5, 10)  | 2, 5 => some (8, 10)
  | 3, 2 => some (3, 11)  | 3, 3 => some (3, 12)
  | 4, 3 => some (4, 12)  | 5, 3 => some (5, 12)
  | _, _ => none

private def overlapOptionFinset : Option (Fin 13 × Fin 13) → Finset (Fin 13)
  | none => ∅
  | some (j₁, j₂) => {j₁, j₂}

private lemma exHX_exHZ_mem_expectedOverlap (i i' : Fin 6) (j : Fin 13) :
    (exHX i j ≠ 0 ∧ exHZ i' j ≠ 0) ↔ j ∈ overlapOptionFinset (expectedOverlap i i') := by
  fin_cases i <;> fin_cases i' <;> fin_cases j <;> decide

private lemma overlapSet_exHX_exHZ_eq (i i' : Fin 6) :
    overlapSet exHX exHZ i i' = overlapOptionFinset (expectedOverlap i i') := by
  ext j; rw [mem_overlapSet_iff]; exact exHX_exHZ_mem_expectedOverlap i i' j

/-- Every row pair `(i, i')` of `(exHX, exHZ)` has overlap cardinality `0` or `2`. -/
theorem exHX_exHZ_zeroOrTwoOverlap :
    ∀ i i' : Fin 6,
      (overlapSet exHX exHZ i i').card = 0 ∨ (overlapSet exHX exHZ i i').card = 2 := by
  intro i i'
  rw [overlapSet_exHX_exHZ_eq]
  revert i i'; decide

/-- Column Hamming weights of `exHX` and `exHZ` lie between `1` and `3`, and weights `1`, `2`,
and `3` are all attained in both matrices. -/
theorem ex_col_weights_one_to_three :
    (∀ j : Fin 13, 1 ≤ hammingNorm (exHX.col j) ∧ hammingNorm (exHX.col j) ≤ 3) ∧
      (∀ j : Fin 13, 1 ≤ hammingNorm (exHZ.col j) ∧ hammingNorm (exHZ.col j) ≤ 3) ∧
      (hammingNorm (exHX.col 0) = 1 ∧
        hammingNorm (exHX.col 3) = 2 ∧
        hammingNorm (exHX.col 10) = 3) ∧
      (hammingNorm (exHZ.col 1) = 1 ∧
        hammingNorm (exHZ.col 0) = 2 ∧
        hammingNorm (exHZ.col 9) = 3) := by
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, by decide, by decide⟩
  · fin_cases j <;> decide
  · fin_cases j <;> decide

/-- Exact identification of all `16` nonempty overlap sets `S_{i,i'}` for `(exHX, exHZ)`,
together with completeness showing all other row pairs have empty overlap. -/
theorem ex_overlapSet_list :
    (overlapSet exHX exHZ 0 0 = {0, 9} ∧ overlapSet exHX exHZ 0 1 = {0, 10} ∧
      overlapSet exHX exHZ 0 2 = {3, 9} ∧ overlapSet exHX exHZ 0 3 = {3, 10} ∧
      overlapSet exHX exHZ 0 4 = {6, 9} ∧ overlapSet exHX exHZ 0 5 = {6, 10} ∧
      overlapSet exHX exHZ 1 1 = {1, 10} ∧ overlapSet exHX exHZ 1 3 = {4, 10} ∧
      overlapSet exHX exHZ 1 5 = {7, 10} ∧ overlapSet exHX exHZ 2 1 = {2, 10} ∧
      overlapSet exHX exHZ 2 3 = {5, 10} ∧ overlapSet exHX exHZ 2 5 = {8, 10} ∧
      overlapSet exHX exHZ 3 2 = {3, 11} ∧ overlapSet exHX exHZ 3 3 = {3, 12} ∧
      overlapSet exHX exHZ 4 3 = {4, 12} ∧ overlapSet exHX exHZ 5 3 = {5, 12}) ∧
      (∀ i i' : Fin 6,
        (overlapSet exHX exHZ i i').Nonempty ↔
          (i, i') ∈ ({(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 1), (1, 3),
            (1, 5), (2, 1), (2, 3), (2, 5), (3, 2), (3, 3), (4, 3), (5, 3)} :
            Finset (Fin 6 × Fin 6))) := by
  simp only [overlapSet_exHX_exHZ_eq]
  decide

end ConcreteBinaryExample

/-! ### 3. Modulo-255 Congruences and Explicit `GF(256)` Witness `(H_Γ, H_Δ)` -/

section GF256Witness

/-- Hexadecimal byte table for `H_Γ` (`0x00` denotes `0`, nonzero byte `k` encodes
`α ^ (k - 1)`). -/
def exHexX : Matrix (Fin 6) (Fin 13) ℕ :=
  Matrix.of fun i j ↦
    (match i.1 with
      | 0 => ![0xE9, 0x00, 0x00, 0xF9, 0x00, 0x00, 0xA0, 0x00, 0x00, 0x51, 0xBE, 0x00, 0x00]
      | 1 => ![0x00, 0x6A, 0x00, 0x00, 0x0B, 0x00, 0x00, 0x19, 0x00, 0x00, 0xC9, 0x00, 0x00]
      | 2 => ![0x00, 0x00, 0x6D, 0x00, 0x00, 0x01, 0x00, 0x00, 0x11, 0x00, 0xDA, 0x00, 0x00]
      | 3 => ![0x00, 0x00, 0x00, 0xEF, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x54, 0x2C]
      | 4 => ![0x00, 0x00, 0x00, 0x00, 0xB0, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xE6]
      | _ => ![0x00, 0x00, 0x00, 0x00, 0x00, 0xB7, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x09]) j

/-- Unfolding characterization of `exHexX`. -/
theorem exHexX_def :
    exHexX = Matrix.of fun i j ↦ (match i.1 with
      | 0 => ![0xE9, 0x00, 0x00, 0xF9, 0x00, 0x00, 0xA0, 0x00, 0x00, 0x51, 0xBE, 0x00, 0x00]
      | 1 => ![0x00, 0x6A, 0x00, 0x00, 0x0B, 0x00, 0x00, 0x19, 0x00, 0x00, 0xC9, 0x00, 0x00]
      | 2 => ![0x00, 0x00, 0x6D, 0x00, 0x00, 0x01, 0x00, 0x00, 0x11, 0x00, 0xDA, 0x00, 0x00]
      | 3 => ![0x00, 0x00, 0x00, 0xEF, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x54, 0x2C]
      | 4 => ![0x00, 0x00, 0x00, 0x00, 0xB0, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xE6]
      | _ => ![0x00, 0x00, 0x00, 0x00, 0x00, 0xB7, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x09]
      ) j := by
  unfold exHexX; rfl

/-- Entrywise evaluation of `exHexX`. -/
@[simp]
theorem exHexX_apply (i : Fin 6) (j : Fin 13) :
    exHexX i j = (match i.1 with
      | 0 => ![0xE9, 0x00, 0x00, 0xF9, 0x00, 0x00, 0xA0, 0x00, 0x00, 0x51, 0xBE, 0x00, 0x00]
      | 1 => ![0x00, 0x6A, 0x00, 0x00, 0x0B, 0x00, 0x00, 0x19, 0x00, 0x00, 0xC9, 0x00, 0x00]
      | 2 => ![0x00, 0x00, 0x6D, 0x00, 0x00, 0x01, 0x00, 0x00, 0x11, 0x00, 0xDA, 0x00, 0x00]
      | 3 => ![0x00, 0x00, 0x00, 0xEF, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x54, 0x2C]
      | 4 => ![0x00, 0x00, 0x00, 0x00, 0xB0, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xE6]
      | _ => ![0x00, 0x00, 0x00, 0x00, 0x00, 0xB7, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x09]
      ) j := by
  rw [exHexX_def]; rfl

/-- Hexadecimal byte table for `H_Δ` (`0x00` denotes `0`, nonzero byte `k` encodes
`α ^ (k - 1)`). -/
def exHexZ : Matrix (Fin 6) (Fin 13) ℕ :=
  Matrix.of fun i j ↦
    (match i.1 with
      | 0 => ![0xE2, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x7B, 0x00, 0x00, 0x00]
      | 1 => ![0xA5, 0x30, 0x3E, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xD0, 0x00, 0x00]
      | 2 => ![0x00, 0x00, 0x00, 0x7A, 0x00, 0x00, 0x00, 0x00, 0x00, 0x23, 0x00, 0x16, 0x00]
      | 3 => ![0x00, 0x00, 0x00, 0xC6, 0xC0, 0xDB, 0x00, 0x00, 0x00, 0x00, 0x02, 0x00, 0x8A]
      | 4 => ![0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x63, 0x00, 0x00, 0xB2, 0x00, 0x00, 0x00]
      | _ => ![0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0F, 0xA1, 0xBA, 0x00, 0xF0, 0x00, 0x00]) j

/-- Unfolding characterization of `exHexZ`. -/
theorem exHexZ_def :
    exHexZ = Matrix.of fun i j ↦ (match i.1 with
      | 0 => ![0xE2, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x7B, 0x00, 0x00, 0x00]
      | 1 => ![0xA5, 0x30, 0x3E, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xD0, 0x00, 0x00]
      | 2 => ![0x00, 0x00, 0x00, 0x7A, 0x00, 0x00, 0x00, 0x00, 0x00, 0x23, 0x00, 0x16, 0x00]
      | 3 => ![0x00, 0x00, 0x00, 0xC6, 0xC0, 0xDB, 0x00, 0x00, 0x00, 0x00, 0x02, 0x00, 0x8A]
      | 4 => ![0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x63, 0x00, 0x00, 0xB2, 0x00, 0x00, 0x00]
      | _ => ![0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0F, 0xA1, 0xBA, 0x00, 0xF0, 0x00, 0x00]
      ) j := by
  unfold exHexZ; rfl

/-- Entrywise evaluation of `exHexZ`. -/
@[simp]
theorem exHexZ_apply (i : Fin 6) (j : Fin 13) :
    exHexZ i j = (match i.1 with
      | 0 => ![0xE2, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x7B, 0x00, 0x00, 0x00]
      | 1 => ![0xA5, 0x30, 0x3E, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xD0, 0x00, 0x00]
      | 2 => ![0x00, 0x00, 0x00, 0x7A, 0x00, 0x00, 0x00, 0x00, 0x00, 0x23, 0x00, 0x16, 0x00]
      | 3 => ![0x00, 0x00, 0x00, 0xC6, 0xC0, 0xDB, 0x00, 0x00, 0x00, 0x00, 0x02, 0x00, 0x8A]
      | 4 => ![0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x63, 0x00, 0x00, 0xB2, 0x00, 0x00, 0x00]
      | _ => ![0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0F, 0xA1, 0xBA, 0x00, 0xF0, 0x00, 0x00]
      ) j := by
  rw [exHexZ_def]; rfl

/-- All entries of `exHexX` and `exHexZ` are valid bytes (`≤ 255`) with the exact supports of
`exHX` and `exHZ`. -/
theorem exHex_bytes_and_support :
    (∀ i : Fin 6, ∀ j : Fin 13, exHexX i j ≤ 255 ∧ (exHexX i j = 0 ↔ exHX i j = 0)) ∧
      (∀ i : Fin 6, ∀ j : Fin 13, exHexZ i j ≤ 255 ∧ (exHexZ i j = 0 ↔ exHZ i j = 0)) := by
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> decide
  · fin_cases i <;> fin_cases j <;> decide

/-- Exponent matrix `e : Fin 6 → Fin 13 → ZMod 255` decoded from `exHexX` (`k ↦ k - 1`). -/
def exExpX : Matrix (Fin 6) (Fin 13) (ZMod 255) :=
  Matrix.of fun i j ↦ ((exHexX i j - 1 : ℕ) : ZMod 255)

/-- Unfolding characterization of `exExpX`. -/
theorem exExpX_def : exExpX = Matrix.of fun i j ↦ ((exHexX i j - 1 : ℕ) : ZMod 255) := by
  unfold exExpX; rfl

/-- Entrywise evaluation of `exExpX`. -/
@[simp]
theorem exExpX_apply (i : Fin 6) (j : Fin 13) :
    exExpX i j = ((exHexX i j - 1 : ℕ) : ZMod 255) := by
  rw [exExpX_def]; rfl

/-- Exponent matrix `f : Fin 6 → Fin 13 → ZMod 255` decoded from `exHexZ` (`k ↦ k - 1`). -/
def exExpZ : Matrix (Fin 6) (Fin 13) (ZMod 255) :=
  Matrix.of fun i j ↦ ((exHexZ i j - 1 : ℕ) : ZMod 255)

/-- Unfolding characterization of `exExpZ`. -/
theorem exExpZ_def : exExpZ = Matrix.of fun i j ↦ ((exHexZ i j - 1 : ℕ) : ZMod 255) := by
  unfold exExpZ; rfl

/-- Entrywise evaluation of `exExpZ`. -/
@[simp]
theorem exExpZ_apply (i : Fin 6) (j : Fin 13) :
    exExpZ i j = ((exHexZ i j - 1 : ℕ) : ZMod 255) := by
  rw [exExpZ_def]; rfl

/-- All `16` modulo-`255` overlap linear congruences hold for `(exExpX, exExpZ)`. -/
theorem ex_congruences_mod_255 :
    exExpX 0 0 - exExpX 0 9 + exExpZ 0 0 - exExpZ 0 9 = 0 ∧
      exExpX 0 0 - exExpX 0 10 + exExpZ 1 0 - exExpZ 1 10 = 0 ∧
      exExpX 0 3 - exExpX 0 9 + exExpZ 2 3 - exExpZ 2 9 = 0 ∧
      exExpX 0 3 - exExpX 0 10 + exExpZ 3 3 - exExpZ 3 10 = 0 ∧
      exExpX 0 6 - exExpX 0 9 + exExpZ 4 6 - exExpZ 4 9 = 0 ∧
      exExpX 0 6 - exExpX 0 10 + exExpZ 5 6 - exExpZ 5 10 = 0 ∧
      exExpX 1 1 - exExpX 1 10 + exExpZ 1 1 - exExpZ 1 10 = 0 ∧
      exExpX 1 4 - exExpX 1 10 + exExpZ 3 4 - exExpZ 3 10 = 0 ∧
      exExpX 1 7 - exExpX 1 10 + exExpZ 5 7 - exExpZ 5 10 = 0 ∧
      exExpX 2 2 - exExpX 2 10 + exExpZ 1 2 - exExpZ 1 10 = 0 ∧
      exExpX 2 5 - exExpX 2 10 + exExpZ 3 5 - exExpZ 3 10 = 0 ∧
      exExpX 2 8 - exExpX 2 10 + exExpZ 5 8 - exExpZ 5 10 = 0 ∧
      exExpX 3 3 - exExpX 3 11 + exExpZ 2 3 - exExpZ 2 11 = 0 ∧
      exExpX 3 3 - exExpX 3 12 + exExpZ 3 3 - exExpZ 3 12 = 0 ∧
      exExpX 4 4 - exExpX 4 12 + exExpZ 3 4 - exExpZ 3 12 = 0 ∧
      exExpX 5 5 - exExpX 5 12 + exExpZ 3 5 - exExpZ 3 12 = 0 := by
  decide

/-- Non-binary `X`-check extension `H_Γ = mulExtMatrix exHX α exExpX` over a field `F`. -/
def exHΓ {F : Type*} [Field F] (α : Fˣ) : Matrix (Fin 6) (Fin 13) F :=
  mulExtMatrix exHX α exExpX

/-- Unfolding characterization of `exHΓ`. -/
theorem exHΓ_def {F : Type*} [Field F] (α : Fˣ) :
    exHΓ α = mulExtMatrix exHX α exExpX := by
  unfold exHΓ; rfl

/-- Entrywise evaluation of `exHΓ`. -/
@[simp]
theorem exHΓ_apply {F : Type*} [Field F] (α : Fˣ) (i : Fin 6) (j : Fin 13) :
    exHΓ α i j = mulExtMatrix exHX α exExpX i j := by
  rw [exHΓ_def]

/-- Non-binary `Z`-check extension `H_Δ = mulExtMatrix exHZ α exExpZ` over a field `F`. -/
def exHΔ {F : Type*} [Field F] (α : Fˣ) : Matrix (Fin 6) (Fin 13) F :=
  mulExtMatrix exHZ α exExpZ

/-- Unfolding characterization of `exHΔ`. -/
theorem exHΔ_def {F : Type*} [Field F] (α : Fˣ) :
    exHΔ α = mulExtMatrix exHZ α exExpZ := by
  unfold exHΔ; rfl

/-- Entrywise evaluation of `exHΔ`. -/
@[simp]
theorem exHΔ_apply {F : Type*} [Field F] (α : Fˣ) (i : Fin 6) (j : Fin 13) :
    exHΔ α i j = mulExtMatrix exHZ α exExpZ i j := by
  rw [exHΔ_def]

/-- Verification of the paper's hexadecimal power-index convention (`01 = α⁰`, `02 = α¹`,
`10 = α¹⁵`). -/
theorem ex_hex_power_index_note {F : Type*} [Field F] (α : Fˣ) :
    unitPow α ((0x01 : ZMod 255) - 1) = 1 ∧
      unitPow α ((0x02 : ZMod 255) - 1) = α ∧
      unitPow α ((0x10 : ZMod 255) - 1) = α ^ 15 := by
  refine ⟨?_, ?_, ?_⟩
  · have h : (0x01 : ZMod 255) - 1 = 0 := by decide
    rw [h, unitPow_zero]
  · have h : (0x02 : ZMod 255) - 1 = 1 := by decide
    have hv : ((1 : ZMod 255).val) = 1 := by decide
    rw [h, unitPow_def, hv, pow_one]
  · have h : (0x10 : ZMod 255) - 1 = (15 : ZMod 255) := by decide
    have hv : ((15 : ZMod 255).val) = 15 := by decide
    rw [h, unitPow_def, hv]

private lemma mulExt_two_overlap_eq_zero_of_congr {ι ρX ρZ R S F : Type*}
    [Fintype ι] [DecidableEq ι] [Zero R] [Zero S] [DecidableEq R] [DecidableEq S]
    [Field F] [CharP F 2] {n : ℕ} [NeZero n]
    {HC : Matrix ρX ι R} {HD : Matrix ρZ ι S}
    {α : Fˣ} (hα : α ^ n = 1) (e : ρX → ι → ZMod n) (f : ρZ → ι → ZMod n)
    {i : ρX} {i' : ρZ} {j₁ j₂ : ι} (hne : j₁ ≠ j₂)
    (hS : overlapSet HC HD i i' = {j₁, j₂})
    (hcongr : e i j₁ - e i j₂ + f i' j₁ - f i' j₂ = 0) :
    ∑ j ∈ overlapSet HC HD i i', mulExtMatrix HC α e i j * mulExtMatrix HD α f i' j = 0 := by
  rw [hS, Finset.sum_pair hne]
  have hj₁ : HC i j₁ ≠ 0 ∧ HD i' j₁ ≠ 0 :=
    (mem_overlapSet_iff HC HD i i' j₁).mp (by simp [hS])
  have hj₂ : HC i j₂ ≠ 0 ∧ HD i' j₂ ≠ 0 :=
    (mem_overlapSet_iff HC HD i i' j₂).mp (by simp [hS])
  simp only [mulExtMatrix_apply_of_ne_zero _ _ hj₁.1, mulExtMatrix_apply_of_ne_zero _ _ hj₁.2,
    mulExtMatrix_apply_of_ne_zero _ _ hj₂.1, mulExtMatrix_apply_of_ne_zero _ _ hj₂.2]
  rw [char_two_add_eq_zero_iff_eq]
  norm_cast
  rw [← unitPow_add hα, ← unitPow_add hα]
  have hexp : e i j₁ + f i' j₁ = e i j₂ + f i' j₂ := by
    rw [← sub_eq_zero]
    calc e i j₁ + f i' j₁ - (e i j₂ + f i' j₂) = e i j₁ - e i j₂ + f i' j₁ - f i' j₂ := by ring
      _ = 0 := hcongr
  rw [hexp]

private lemma ex_expectedOverlap_spec :
    ∀ (i i' : Fin 6) (j₁ j₂ : Fin 13), expectedOverlap i i' = some (j₁, j₂) →
      j₁ ≠ j₂ ∧ exExpX i j₁ - exExpX i j₂ + exExpZ i' j₁ - exExpZ i' j₂ = 0 := by
  decide

/-- Over any characteristic-`2` field `F` and any unit `α : Fˣ` satisfying `α ^ 255 = 1` (in
particular, any primitive `255`-th root of unity via `hα.pow_eq_one`), `(exHΓ α, exHΔ α)` is a
support-preserving CSS extension of `(exHX, exHZ)`. -/
theorem isSupportPreservingExtension_exH {F : Type*} [Field F] [CharP F 2]
    {α : Fˣ} (hα : α ^ 255 = 1) :
    IsSupportPreservingExtension exHX exHZ (exHΓ α) (exHΔ α) := by
  rw [isSupportPreservingExtension_def]
  refine ⟨sameSupport_mulExtMatrix exHX α exExpX, sameSupport_mulExtMatrix exHZ α exExpZ, ?_⟩
  rw [exHΓ_def, exHΔ_def,
    isCSSPair_iff_sum_overlapSet_eq_zero (sameSupport_mulExtMatrix exHX α exExpX)
      (sameSupport_mulExtMatrix exHZ α exExpZ)]
  intro i i'
  have hS := overlapSet_exHX_exHZ_eq i i'
  rcases hopt : expectedOverlap i i' with _ | ⟨j₁, j₂⟩
  · rw [hopt] at hS
    simp [overlapOptionFinset] at hS
    simp [hS]
  · rw [hopt] at hS
    obtain ⟨hne, hcongr⟩ := ex_expectedOverlap_spec i i' j₁ j₂ hopt
    exact mulExt_two_overlap_eq_zero_of_congr hα exExpX exExpZ hne hS hcongr

/-- Explicit `TauCeti.CSSCode` over `F` associated to `(exHΓ α, exHΔ α)` when `CharP F 2` and
`α ^ 255 = 1`. -/
def exCSSCode {F : Type*} [Field F] [CharP F 2] {α : Fˣ} (hα : α ^ 255 = 1) :
    TauCeti.CSSCode F (Fin 13) (Fin 6) (Fin 6) :=
  toCSSCodeOfExt (isSupportPreservingExtension_exH hα)

/-- Unfolding characterization of `exCSSCode`. -/
theorem exCSSCode_def {F : Type*} [Field F] [CharP F 2] {α : Fˣ} (hα : α ^ 255 = 1) :
    exCSSCode hα = toCSSCodeOfExt (isSupportPreservingExtension_exH hα) := by
  unfold exCSSCode; rfl

/-- The `X`-check matrix of `exCSSCode hα` is `exHΓ α`. -/
@[simp]
theorem exCSSCode_checkX {F : Type*} [Field F] [CharP F 2] {α : Fˣ} (hα : α ^ 255 = 1) :
    (exCSSCode hα).checkX = exHΓ α := by
  rw [exCSSCode_def, toCSSCodeOfExt_checkX]

/-- The `Z`-check matrix of `exCSSCode hα` is `exHΔ α`. -/
@[simp]
theorem exCSSCode_checkZ {F : Type*} [Field F] [CharP F 2] {α : Fˣ} (hα : α ^ 255 = 1) :
    (exCSSCode hα).checkZ = exHΔ α := by
  rw [exCSSCode_def, toCSSCodeOfExt_checkZ]

/-- Existence of a genuine `GF(256)` (`GaloisField 2 8`) CSS code witness `(H_Γ, H_Δ)`
extending `(exHX, exHZ)` with respect to a primitive element `α` of order `255`. -/
theorem exists_ex_gf256_cssCode :
    ∃ (α : (GaloisField 2 8)ˣ)
      (Q : TauCeti.CSSCode (GaloisField 2 8) (Fin 13) (Fin 6) (Fin 6)),
      IsPrimitiveRoot α 255 ∧
      Q.checkX = exHΓ α ∧
      Q.checkZ = exHΔ α ∧
      IsSupportPreservingExtension exHX exHZ Q.checkX Q.checkZ := by
  obtain ⟨α, hα⟩ := exists_primitiveRoot_galoisField_two_pow 8
  have hα' : IsPrimitiveRoot α 255 := by simpa using hα
  refine ⟨α, exCSSCode hα'.pow_eq_one, hα', exCSSCode_checkX hα'.pow_eq_one,
    exCSSCode_checkZ hα'.pow_eq_one, ?_⟩
  rw [exCSSCode_checkX, exCSSCode_checkZ]
  exact isSupportPreservingExtension_exH hα'.pow_eq_one

end GF256Witness

end Papers.arxiv_2510_25583
