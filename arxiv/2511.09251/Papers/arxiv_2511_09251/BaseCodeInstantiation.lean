module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lan Ma, Qifu Tyler Sun, Shaoteng Liu,
   and Liyang Zhou, "Generic Construction of Optimal-Access Binary MDS Array Codes with Smaller
   Sub-packetization", arXiv:2511.09251 (v1, 2025), https://arxiv.org/abs/2511.09251.
   Original paper copyright (c) 2025 Lan Ma, Qifu Tyler Sun, Shaoteng Liu, and Liyang Zhou,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2511_09251.Preliminaries
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Binary MDS Base Codes and Coefficient Matrices over Finite Extensions of `𝔽₂`

This module constructs genuine binary (`ZMod 2`) instantiations of the `(K + r, K, m)` MDS array
base code `A` and the `m × m` full-rank coefficient matrices `Ψ₁, Ψ₂, Ψ₃, Ψ₄` over `ZMod 2` used
in Lan Ma, Qifu Tyler Sun, Shaoteng Liu, and Liyang Zhou, *"Generic Construction of
Optimal-Access Binary MDS Array Codes with Smaller Sub-packetization"* (`arXiv:2511.09251v1`),
proved under standard Lean axioms:

1. **Multiplication-matrix representation of `GaloisField 2 m` over `ZMod 2`**: fixing a canonical
   `ZMod 2`-basis `gf2Basis` of `GaloisField 2 m` (`1 ≤ m`), left multiplication by
   `α : GaloisField 2 m` yields an `m × m` matrix `gf2MulMatrix hm α` over `ZMod 2` preserving
   `0`, `1`, addition, multiplication, and powers (`gf2MulRingHom`), with full rank `m` whenever
   `α ≠ 0`.
2. **Binary coefficient matrices `Ψ₁ = Ψ₂ = Ψ₃ = 1` and `Ψ₄ = binaryPsi4 m hm`**: for `2 ≤ m`,
   `GaloisField 2 m` has cardinality `2 ^ m ≥ 4`, supplying an element `gf2Alpha hm ∉ {0, 1}`
   whose multiplication matrix `binaryPsi4 m hm` satisfies `(binaryPsi4 m hm).rank = m`,
   `(1 + binaryPsi4 m hm).rank = m`, and `(psiPairMatrix 1 1 1 (binaryPsi4 m hm)).rank = 2 * m`.
3. **Binary `(K + r, K, m)` Vandermonde MDS array base code**: for `1 ≤ m` and `K + r ≤ 2 ^ m`,
   evaluating powers of `K + r` distinct elements of `GaloisField 2 m` via `gf2MulMatrix` defines
   `binaryVandermondeBase K r m hm hKr`, whose associated array code is a `(K + r, K, m)` MDS
   array code over `ZMod 2`.

## Main declarations

- `gf2_finrank`, `gf2_natCard`, `gf2Basis`, `gf2Basis_def`.
- `gf2MulMatrix`, `gf2MulMatrix_def`, `gf2MulMatrix_mulVec_equivFun`, `gf2MulMatrix_mulVec`,
  `equivFun_symm_gf2MulMatrix_mulVec`, `gf2MulMatrix_zero`, `gf2MulMatrix_one`,
  `gf2MulMatrix_add`, `gf2MulMatrix_mul`, `gf2MulMatrix_pow`, `gf2MulRingHom`,
  `gf2MulRingHom_def`, `gf2MulRingHom_apply`, `gf2MulMatrix_injective`,
  `gf2MulMatrix_isUnit_of_ne_zero`, `gf2MulMatrix_rank_of_ne_zero`.
- `exists_gf2_ne_zero_ne_one`, `gf2Alpha`, `gf2Alpha_def`, `gf2Alpha_ne_zero`, `gf2Alpha_ne_one`,
  `one_add_gf2Alpha_ne_zero`, `binaryPsi4`, `binaryPsi4_def`, `binaryPsi4_ne_zero`,
  `binaryPsi4_ne_one`, `isUnit_binaryPsi4`, `isUnit_one_add_binaryPsi4`, `matrix_one_rank`,
  `zmod2_one_rank`, `binaryPsi4_rank`, `one_add_binaryPsi4_rank`, `psiPairMatrix_binaryPsi4_rank`.
- `gf2VandermondeBase`, `gf2VandermondeBase_def`, `gf2VandermondeBase_apply`,
  `gf2VandermondeBase_rank`, `gf2VandermondeBase_isMDSArrayCode`, `gf2Points`, `gf2Points_def`,
  `binaryVandermondeBase`, `binaryVandermondeBase_def`, `binaryVandermondeBase_apply`,
  `binaryVandermondeBase_zero_row`, `binaryVandermondeBase_rank`,
  `binaryVandermondeBase_isMDSArrayCode`.

## Source correspondence

- Compiled TeX source (`arXiv:2511.09251`):
  - Section III-A (`\eqref{eqn:Block-PC-matrix-base}`, Generic Construction 1
    `\label{G-construction1}`, lines 248–302): `(K + r, K, m)` binary MDS base code `A` and
    simplified full-rank binary coefficient choice `Ψ₁ = Ψ₂ = Ψ₃ = I_m` with `I_m + Ψ₄` full rank.
  - Section IV-A (Generic Construction 2 `\label{cons:G-cons-optrepair}`, lines 669–712): shared
    base-code and coefficient-matrix hypotheses over `𝔽₂`.
-/

public section

open scoped Matrix BigOperators

namespace Papers.arxiv_2511_09251

/-! ### 1. Multiplication-Matrix Representation of `GaloisField 2 m` over `ZMod 2` -/

section GF2MulMatrix

/-- Dimension of `GaloisField 2 m` as a vector space over `ZMod 2` when `1 ≤ m`. -/
theorem gf2_finrank {m : ℕ} (hm : 1 ≤ m) :
    Module.finrank (ZMod 2) (GaloisField 2 m) = m :=
  GaloisField.finrank 2 (Nat.one_le_iff_ne_zero.mp hm)

/-- Cardinality `2 ^ m` of `GaloisField 2 m` when `1 ≤ m`. -/
theorem gf2_natCard {m : ℕ} (hm : 1 ≤ m) :
    Nat.card (GaloisField 2 m) = 2 ^ m :=
  GaloisField.card 2 m (Nat.one_le_iff_ne_zero.mp hm)

/-- `Fintype.card` form of the cardinality `2 ^ m` of `GaloisField 2 m` when `1 ≤ m`. -/
private lemma gf2_card {m : ℕ} [Fintype (GaloisField 2 m)] (hm : 1 ≤ m) :
    Fintype.card (GaloisField 2 m) = 2 ^ m := by
  rw [← Nat.card_eq_fintype_card]
  exact gf2_natCard hm

/-- Canonical `Fin m`-indexed `ZMod 2`-basis of `GaloisField 2 m` for `1 ≤ m`. -/
noncomputable def gf2Basis (m : ℕ) (hm : 1 ≤ m) :
    Module.Basis (Fin m) (ZMod 2) (GaloisField 2 m) :=
  (Module.finBasis (ZMod 2) (GaloisField 2 m)).reindex (finCongr (gf2_finrank hm))

/-- Defining equation for `gf2Basis`. -/
theorem gf2Basis_def (m : ℕ) (hm : 1 ≤ m) :
    gf2Basis m hm =
      (Module.finBasis (ZMod 2) (GaloisField 2 m)).reindex (finCongr (gf2_finrank hm)) := by
  rfl

/-- The `m × m` matrix over `ZMod 2` representing left multiplication by `α : GaloisField 2 m`
in the basis `gf2Basis m hm`. -/
noncomputable def gf2MulMatrix {m : ℕ} (hm : 1 ≤ m) (α : GaloisField 2 m) :
    Matrix (Fin m) (Fin m) (ZMod 2) :=
  LinearMap.toMatrix (gf2Basis m hm) (gf2Basis m hm) (LinearMap.mulLeft (ZMod 2) α)

/-- Defining equation for `gf2MulMatrix`. -/
theorem gf2MulMatrix_def {m : ℕ} (hm : 1 ≤ m) (α : GaloisField 2 m) :
    gf2MulMatrix hm α =
      LinearMap.toMatrix (gf2Basis m hm) (gf2Basis m hm) (LinearMap.mulLeft (ZMod 2) α) := by
  rfl

/-- Coordinate action of `gf2MulMatrix hm α` on `(gf2Basis m hm).equivFun x`. -/
theorem gf2MulMatrix_mulVec_equivFun {m : ℕ} (hm : 1 ≤ m)
    (α x : GaloisField 2 m) :
    gf2MulMatrix hm α *ᵥ (gf2Basis m hm).equivFun x =
      (gf2Basis m hm).equivFun (α * x) := by
  rw [gf2MulMatrix_def]
  exact LinearMap.toMatrix_mulVec_repr (gf2Basis m hm) (gf2Basis m hm)
    (LinearMap.mulLeft (ZMod 2) α) x

/-- Matrix-vector multiplication by `gf2MulMatrix hm α` corresponds to left multiplication by `α`
under `(gf2Basis m hm).equivFun`. -/
theorem gf2MulMatrix_mulVec {m : ℕ} (hm : 1 ≤ m)
    (α : GaloisField 2 m) (v : Fin m → ZMod 2) :
    gf2MulMatrix hm α *ᵥ v =
      (gf2Basis m hm).equivFun (α * (gf2Basis m hm).equivFun.symm v) := by
  conv_lhs => rw [← (gf2Basis m hm).equivFun.apply_symm_apply v]
  exact gf2MulMatrix_mulVec_equivFun hm α ((gf2Basis m hm).equivFun.symm v)

/-- Transporting `gf2MulMatrix hm α *ᵥ v` back to `GaloisField 2 m` multiplies by `α`. -/
theorem equivFun_symm_gf2MulMatrix_mulVec {m : ℕ} (hm : 1 ≤ m)
    (α : GaloisField 2 m) (v : Fin m → ZMod 2) :
    (gf2Basis m hm).equivFun.symm (gf2MulMatrix hm α *ᵥ v) =
      α * (gf2Basis m hm).equivFun.symm v := by
  rw [gf2MulMatrix_mulVec, LinearEquiv.symm_apply_apply]

/-- Multiplication matrix of `0` in `GaloisField 2 m` is the zero matrix. -/
@[simp]
theorem gf2MulMatrix_zero {m : ℕ} (hm : 1 ≤ m) :
    gf2MulMatrix hm 0 = 0 := by
  rw [gf2MulMatrix_def, LinearMap.mulLeft_zero_eq_zero, map_zero]

/-- Multiplication matrix of `1` in `GaloisField 2 m` is the identity matrix. -/
@[simp]
theorem gf2MulMatrix_one {m : ℕ} (hm : 1 ≤ m) :
    gf2MulMatrix hm 1 = 1 := by
  rw [gf2MulMatrix_def, LinearMap.mulLeft_one, LinearMap.toMatrix_id]

/-- `gf2MulMatrix` preserves addition. -/
theorem gf2MulMatrix_add {m : ℕ} (hm : 1 ≤ m) (α β : GaloisField 2 m) :
    gf2MulMatrix hm (α + β) = gf2MulMatrix hm α + gf2MulMatrix hm β := by
  have hadd : LinearMap.mulLeft (ZMod 2) (α + β) =
      LinearMap.mulLeft (ZMod 2) α + LinearMap.mulLeft (ZMod 2) β := by
    ext x
    exact add_mul α β x
  rw [gf2MulMatrix_def, gf2MulMatrix_def, gf2MulMatrix_def, hadd, map_add]

/-- `gf2MulMatrix` preserves multiplication. -/
theorem gf2MulMatrix_mul {m : ℕ} (hm : 1 ≤ m) (α β : GaloisField 2 m) :
    gf2MulMatrix hm (α * β) = gf2MulMatrix hm α * gf2MulMatrix hm β := by
  rw [gf2MulMatrix_def, gf2MulMatrix_def, gf2MulMatrix_def, LinearMap.mulLeft_mul,
    LinearMap.toMatrix_comp (gf2Basis m hm) (gf2Basis m hm) (gf2Basis m hm)]

/-- `gf2MulMatrix` preserves natural-number powers. -/
theorem gf2MulMatrix_pow {m : ℕ} (hm : 1 ≤ m) (α : GaloisField 2 m) (n : ℕ) :
    gf2MulMatrix hm (α ^ n) = (gf2MulMatrix hm α) ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, gf2MulMatrix_one]
  | succ n ih => rw [pow_succ, pow_succ, gf2MulMatrix_mul, ih]

/-- Ring homomorphism embedding `GaloisField 2 m` (`1 ≤ m`) into `m × m` matrices over `ZMod 2`
via `gf2MulMatrix hm`. -/
noncomputable def gf2MulRingHom (m : ℕ) (hm : 1 ≤ m) :
    GaloisField 2 m →+* Matrix (Fin m) (Fin m) (ZMod 2) where
  toFun := gf2MulMatrix hm
  map_one' := gf2MulMatrix_one hm
  map_mul' := gf2MulMatrix_mul hm
  map_zero' := gf2MulMatrix_zero hm
  map_add' := gf2MulMatrix_add hm

/-- Underlying function of `gf2MulRingHom`. -/
theorem gf2MulRingHom_def (m : ℕ) (hm : 1 ≤ m) :
    ⇑(gf2MulRingHom m hm) = gf2MulMatrix hm := by
  rfl

/-- Pointwise evaluation of `gf2MulRingHom`. -/
@[simp, grind =]
theorem gf2MulRingHom_apply (m : ℕ) (hm : 1 ≤ m) (α : GaloisField 2 m) :
    gf2MulRingHom m hm α = gf2MulMatrix hm α := by
  rfl

/-- Left-multiplication matrix representation of `GaloisField 2 m` over `ZMod 2` is injective. -/
theorem gf2MulMatrix_injective {m : ℕ} (hm : 1 ≤ m) :
    Function.Injective (gf2MulMatrix hm) := by
  intro α β h
  have h1 := congrArg (fun M ↦ (gf2Basis m hm).equivFun.symm
    (M *ᵥ (gf2Basis m hm).equivFun 1)) h
  simpa only [equivFun_symm_gf2MulMatrix_mulVec, LinearEquiv.symm_apply_apply, mul_one] using h1

/-- Nonzero elements of `GaloisField 2 m` map to invertible `m × m` matrices over `ZMod 2`. -/
theorem gf2MulMatrix_isUnit_of_ne_zero {m : ℕ} (hm : 1 ≤ m)
    {α : GaloisField 2 m} (hα : α ≠ 0) :
    IsUnit (gf2MulMatrix hm α) := by
  refine ⟨⟨gf2MulMatrix hm α, gf2MulMatrix hm α⁻¹, ?_, ?_⟩, rfl⟩
  · rw [← gf2MulMatrix_mul, mul_inv_cancel₀ hα, gf2MulMatrix_one]
  · rw [← gf2MulMatrix_mul, inv_mul_cancel₀ hα, gf2MulMatrix_one]

/-- Every nonzero element `α : GaloisField 2 m` has full-rank `m × m` multiplication matrix
over `ZMod 2`. -/
theorem gf2MulMatrix_rank_of_ne_zero {m : ℕ} (hm : 1 ≤ m)
    {α : GaloisField 2 m} (hα : α ≠ 0) :
    (gf2MulMatrix hm α).rank = m := by
  refine (rank_eq_of_mulVec_eq_zero fun v hv ↦ ?_).trans (Fintype.card_fin m)
  have hsymm : (gf2Basis m hm).equivFun.symm (gf2MulMatrix hm α *ᵥ v) = 0 := by
    rw [hv, map_zero]
  rw [equivFun_symm_gf2MulMatrix_mulVec, mul_eq_zero] at hsymm
  rcases hsymm with h0 | hv0
  · exact absurd h0 hα
  · exact (gf2Basis m hm).equivFun.symm.injective (hv0.trans (map_zero _).symm)

end GF2MulMatrix

/-! ### 2. Full-Rank Binary Coefficient Matrices for `2 ≤ m` -/

section BinaryCoefficientMatrices

/-- When `2 ≤ m`, `GaloisField 2 m` contains at least `4` elements and hence an element distinct
from both `0` and `1`. -/
theorem exists_gf2_ne_zero_ne_one {m : ℕ} (hm : 2 ≤ m) :
    ∃ α : GaloisField 2 m, α ≠ 0 ∧ α ≠ 1 := by
  classical
  let _ : Fintype (GaloisField 2 m) := Fintype.ofFinite (GaloisField 2 m)
  by_contra h
  push Not at h
  have hsub : (Finset.univ : Finset (GaloisField 2 m)) ⊆ {0, 1} := by
    intro α _
    rcases eq_or_ne α 0 with rfl | h0
    · simp
    · simp [h α h0]
  have hcard_le : Fintype.card (GaloisField 2 m) ≤ 2 := by
    calc
      Fintype.card (GaloisField 2 m)
          = (Finset.univ : Finset (GaloisField 2 m)).card := rfl
      _ ≤ ({0, 1} : Finset (GaloisField 2 m)).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two
  have hpow : 4 ≤ 2 ^ m := by
    calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have hcard_eq : Fintype.card (GaloisField 2 m) = 2 ^ m := gf2_card (by omega)
  omega

/-- Chosen element of `GaloisField 2 m` (`2 ≤ m`) distinct from `0` and `1`. -/
noncomputable def gf2Alpha {m : ℕ} (hm : 2 ≤ m) : GaloisField 2 m :=
  Classical.choose (exists_gf2_ne_zero_ne_one hm)

/-- Defining equation for `gf2Alpha`. -/
theorem gf2Alpha_def {m : ℕ} (hm : 2 ≤ m) :
    gf2Alpha hm = Classical.choose (exists_gf2_ne_zero_ne_one hm) := by
  rfl

/-- `gf2Alpha hm` is nonzero. -/
theorem gf2Alpha_ne_zero {m : ℕ} (hm : 2 ≤ m) : gf2Alpha hm ≠ 0 :=
  (Classical.choose_spec (exists_gf2_ne_zero_ne_one hm)).1

/-- `gf2Alpha hm` is distinct from `1`. -/
theorem gf2Alpha_ne_one {m : ℕ} (hm : 2 ≤ m) : gf2Alpha hm ≠ 1 :=
  (Classical.choose_spec (exists_gf2_ne_zero_ne_one hm)).2

/-- In characteristic `2`, `1 + gf2Alpha hm` is nonzero because `gf2Alpha hm ≠ 1`. -/
theorem one_add_gf2Alpha_ne_zero {m : ℕ} (hm : 2 ≤ m) :
    1 + gf2Alpha hm ≠ 0 := by
  intro hsum
  have hone_self : (1 : GaloisField 2 m) + 1 = 0 := by
    simpa [one_add_one_eq_two] using (CharP.cast_eq_zero (GaloisField 2 m) 2)
  have heq : gf2Alpha hm = 1 := by
    calc
      gf2Alpha hm = (1 + 1) + gf2Alpha hm := by rw [hone_self, zero_add]
      _ = 1 + (1 + gf2Alpha hm) := add_assoc 1 1 (gf2Alpha hm)
      _ = 1 := by rw [hsum, add_zero]
  exact gf2Alpha_ne_one hm heq

/-- Full-rank `m × m` binary coefficient matrix `Ψ₄ = gf2MulMatrix _ (gf2Alpha hm)` for
`2 ≤ m`. -/
noncomputable def binaryPsi4 (m : ℕ) (hm : 2 ≤ m) : Matrix (Fin m) (Fin m) (ZMod 2) :=
  gf2MulMatrix (by omega) (gf2Alpha hm)

/-- Defining equation for `binaryPsi4`. -/
theorem binaryPsi4_def (m : ℕ) (hm : 2 ≤ m) :
    binaryPsi4 m hm = gf2MulMatrix (by omega) (gf2Alpha hm) := by
  rfl

/-- `binaryPsi4 m hm` is nonzero. -/
theorem binaryPsi4_ne_zero (m : ℕ) (hm : 2 ≤ m) :
    binaryPsi4 m hm ≠ 0 := by
  have hm1 : 1 ≤ m := by omega
  rw [binaryPsi4_def, ← gf2MulMatrix_zero hm1]
  exact fun h ↦ gf2Alpha_ne_zero hm (gf2MulMatrix_injective hm1 h)

/-- `binaryPsi4 m hm` is distinct from the identity matrix `1`. -/
theorem binaryPsi4_ne_one (m : ℕ) (hm : 2 ≤ m) :
    binaryPsi4 m hm ≠ 1 := by
  have hm1 : 1 ≤ m := by omega
  rw [binaryPsi4_def, ← gf2MulMatrix_one hm1]
  exact fun h ↦ gf2Alpha_ne_one hm (gf2MulMatrix_injective hm1 h)

/-- `binaryPsi4 m hm` is an invertible `m × m` matrix over `ZMod 2`. -/
theorem isUnit_binaryPsi4 (m : ℕ) (hm : 2 ≤ m) :
    IsUnit (binaryPsi4 m hm) := by
  rw [binaryPsi4_def]
  exact gf2MulMatrix_isUnit_of_ne_zero (by omega) (gf2Alpha_ne_zero hm)

/-- `1 + binaryPsi4 m hm` is an invertible `m × m` matrix over `ZMod 2`. -/
theorem isUnit_one_add_binaryPsi4 (m : ℕ) (hm : 2 ≤ m) :
    IsUnit ((1 : Matrix (Fin m) (Fin m) (ZMod 2)) + binaryPsi4 m hm) := by
  have hm1 : 1 ≤ m := by omega
  rw [binaryPsi4_def, ← gf2MulMatrix_one hm1, ← gf2MulMatrix_add]
  exact gf2MulMatrix_isUnit_of_ne_zero hm1 (one_add_gf2Alpha_ne_zero hm)

/-- The `m × m` identity matrix over any field has rank `m`. -/
theorem matrix_one_rank {F : Type*} [Field F] (m : ℕ) :
    (1 : Matrix (Fin m) (Fin m) F).rank = m := by
  refine (rank_eq_of_mulVec_eq_zero (M := (1 : Matrix (Fin m) (Fin m) F)) fun x hx ↦ ?_).trans
    (Fintype.card_fin m)
  simpa using hx

/-- The `m × m` identity matrix over `ZMod 2` has rank `m`. -/
theorem zmod2_one_rank (m : ℕ) :
    (1 : Matrix (Fin m) (Fin m) (ZMod 2)).rank = m :=
  matrix_one_rank m

/-- `binaryPsi4 m hm` has full rank `m` over `ZMod 2`. -/
@[simp]
theorem binaryPsi4_rank (m : ℕ) (hm : 2 ≤ m) :
    (binaryPsi4 m hm).rank = m := by
  rw [binaryPsi4_def]
  exact gf2MulMatrix_rank_of_ne_zero (by omega) (gf2Alpha_ne_zero hm)

/-- `1 + binaryPsi4 m hm` has full rank `m` over `ZMod 2`. -/
theorem one_add_binaryPsi4_rank (m : ℕ) (hm : 2 ≤ m) :
    ((1 : Matrix (Fin m) (Fin m) (ZMod 2)) + binaryPsi4 m hm).rank = m := by
  have hm1 : 1 ≤ m := by omega
  rw [binaryPsi4_def, ← gf2MulMatrix_one hm1, ← gf2MulMatrix_add]
  exact gf2MulMatrix_rank_of_ne_zero hm1 (one_add_gf2Alpha_ne_zero hm)

/-- With `Ψ₁ = Ψ₂ = Ψ₃ = 1` and `Ψ₄ = binaryPsi4 m hm` (`2 ≤ m`), the `2m × 2m` block matrix
`psiPairMatrix 1 1 1 (binaryPsi4 m hm)` over `ZMod 2` has full rank `2 * m`. -/
theorem psiPairMatrix_binaryPsi4_rank (m : ℕ) (hm : 2 ≤ m) :
    (psiPairMatrix (1 : Matrix (Fin m) (Fin m) (ZMod 2)) 1 1 (binaryPsi4 m hm)).rank =
      2 * m :=
  psiPairMatrix_rank_of_add_rank rfl (binaryPsi4 m hm) (one_add_binaryPsi4_rank m hm)

end BinaryCoefficientMatrices

/-! ### 3. Binary `(K + r, K, m)` Vandermonde MDS Array Base Code -/

section BinaryVandermondeBase

/-- Parametric `(K + r, K, m)` binary Vandermonde parity-check block family evaluated at an
injection `pts : Fin (K + r) ↪ GaloisField 2 m`. -/
noncomputable def gf2VandermondeBase {K r m : ℕ} (hm : 1 ≤ m)
    (pts : Fin (K + r) ↪ GaloisField 2 m) (i : Fin r) (j : Fin (K + r)) :
    Matrix (Fin m) (Fin m) (ZMod 2) :=
  gf2MulMatrix hm ((pts j) ^ i.1)

/-- Defining equation for `gf2VandermondeBase`. -/
theorem gf2VandermondeBase_def {K r m : ℕ} (hm : 1 ≤ m)
    (pts : Fin (K + r) ↪ GaloisField 2 m) :
    gf2VandermondeBase hm pts = fun i j ↦ gf2MulMatrix hm ((pts j) ^ i.1) := by
  rfl

/-- Blockwise evaluation of `gf2VandermondeBase`. -/
@[simp, grind =]
theorem gf2VandermondeBase_apply {K r m : ℕ} (hm : 1 ≤ m)
    (pts : Fin (K + r) ↪ GaloisField 2 m) (i : Fin r) (j : Fin (K + r)) :
    gf2VandermondeBase hm pts i j = gf2MulMatrix hm ((pts j) ^ i.1) := by
  rfl

/-- Block `(i, j)` of `gf2VandermondeBase hm pts` has full rank `m` whenever `pts j ≠ 0` or
`i.1 = 0`. -/
theorem gf2VandermondeBase_rank {K r m : ℕ} (hm : 1 ≤ m)
    (pts : Fin (K + r) ↪ GaloisField 2 m) (i : Fin r) (j : Fin (K + r))
    (h : pts j ≠ 0 ∨ i.1 = 0) :
    (gf2VandermondeBase hm pts i j).rank = m := by
  rw [gf2VandermondeBase_apply]
  refine gf2MulMatrix_rank_of_ne_zero hm ?_
  rcases h with hne | hi0
  · exact pow_ne_zero i.1 hne
  · rw [hi0, pow_zero]
    exact one_ne_zero

/-- For any injective family of evaluation points `pts : Fin (K + r) ↪ GaloisField 2 m` (`1 ≤ m`),
the binary array code checked by `blockMatrix (gf2VandermondeBase hm pts)` is a `(K + r, K, m)`
MDS array code over `ZMod 2`. -/
theorem gf2VandermondeBase_isMDSArrayCode {K r m : ℕ} (hm : 1 ≤ m)
    (pts : Fin (K + r) ↪ GaloisField 2 m) :
    TauCeti.IsMDSArrayCode
      (TauCeti.arrayCheckedBy (blockMatrix (gf2VandermondeBase hm pts))) K := by
  rw [prop_pre_MDS_injective]
  intro cols hcols x hx
  let z : Fin r → GaloisField 2 m := fun b ↦ (gf2Basis m hm).equivFun.symm (x b)
  have hf_inj : Function.Injective (fun b : Fin r ↦ pts (cols b)) :=
    pts.injective.comp hcols.injective
  have hz_sum : ∀ i : Fin r, ∑ b : Fin r, z b * (pts (cols b)) ^ i.1 = 0 := by
    intro i
    have hi := congrArg (gf2Basis m hm).equivFun.symm (hx i)
    rw [map_sum, map_zero] at hi
    rw [← hi]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [gf2VandermondeBase_apply, equivFun_symm_gf2MulMatrix_mulVec, mul_comm]
  have hz0 : z = 0 := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hf_inj hz_sum
  intro b
  have hzb : (gf2Basis m hm).equivFun.symm (x b) = 0 := congrFun hz0 b
  exact (gf2Basis m hm).equivFun.symm.injective (hzb.trans (map_zero _).symm)

/-- Canonical embedding of `Fin (K + r)` into `GaloisField 2 m` when `1 ≤ m` and
`K + r ≤ 2 ^ m`. -/
noncomputable def gf2Points (K r m : ℕ) (hm : 1 ≤ m) (hKr : K + r ≤ 2 ^ m) :
    Fin (K + r) ↪ GaloisField 2 m :=
  (Fin.castLEEmb hKr).trans (Finite.equivFinOfCardEq (gf2_natCard hm)).symm.toEmbedding

/-- Defining equation for `gf2Points`. -/
theorem gf2Points_def (K r m : ℕ) (hm : 1 ≤ m) (hKr : K + r ≤ 2 ^ m) :
    gf2Points K r m hm hKr =
      (Fin.castLEEmb hKr).trans (Finite.equivFinOfCardEq (gf2_natCard hm)).symm.toEmbedding := by
  rfl

/-- Canonical `(K + r, K, m)` binary Vandermonde parity-check block family over `ZMod 2` for
`1 ≤ m` and `K + r ≤ 2 ^ m`. -/
noncomputable def binaryVandermondeBase (K r m : ℕ) (hm : 1 ≤ m) (hKr : K + r ≤ 2 ^ m)
    (i : Fin r) (j : Fin (K + r)) : Matrix (Fin m) (Fin m) (ZMod 2) :=
  gf2MulMatrix hm ((gf2Points K r m hm hKr j) ^ i.1)

/-- Defining equation for `binaryVandermondeBase`. -/
theorem binaryVandermondeBase_def (K r m : ℕ) (hm : 1 ≤ m) (hKr : K + r ≤ 2 ^ m) :
    binaryVandermondeBase K r m hm hKr =
      gf2VandermondeBase hm (gf2Points K r m hm hKr) := by
  rfl

/-- Entrywise block formula for `binaryVandermondeBase`. -/
@[simp, grind =]
theorem binaryVandermondeBase_apply (K r m : ℕ) (hm : 1 ≤ m) (hKr : K + r ≤ 2 ^ m)
    (i : Fin r) (j : Fin (K + r)) :
    binaryVandermondeBase K r m hm hKr i j =
      gf2MulMatrix hm ((gf2Points K r m hm hKr j) ^ i.1) := by
  rfl

/-- At row index `i.1 = 0`, every block of `binaryVandermondeBase` is the `m × m` identity
matrix. -/
theorem binaryVandermondeBase_zero_row {K r m : ℕ} (hm : 1 ≤ m) (hKr : K + r ≤ 2 ^ m)
    {i : Fin r} (hi : i.1 = 0) (j : Fin (K + r)) :
    binaryVandermondeBase K r m hm hKr i j = 1 := by
  rw [binaryVandermondeBase_apply, hi, pow_zero, gf2MulMatrix_one]

/-- Block `(i, j)` of `binaryVandermondeBase` has full rank `m` whenever the evaluation point
`gf2Points K r m hm hKr j` is nonzero or `i.1 = 0`. -/
theorem binaryVandermondeBase_rank {K r m : ℕ} (hm : 1 ≤ m) (hKr : K + r ≤ 2 ^ m)
    (i : Fin r) (j : Fin (K + r))
    (h : gf2Points K r m hm hKr j ≠ 0 ∨ i.1 = 0) :
    (binaryVandermondeBase K r m hm hKr i j).rank = m := by
  rw [binaryVandermondeBase_def]
  exact gf2VandermondeBase_rank hm (gf2Points K r m hm hKr) i j h

/-- For any `1 ≤ m` and `K + r ≤ 2 ^ m`, the binary array code checked by
`blockMatrix (binaryVandermondeBase K r m hm hKr)` is a `(K + r, K, m)` MDS array code over
`ZMod 2`. -/
theorem binaryVandermondeBase_isMDSArrayCode (K r m : ℕ) (hm : 1 ≤ m) (hKr : K + r ≤ 2 ^ m) :
    TauCeti.IsMDSArrayCode
      (TauCeti.arrayCheckedBy (blockMatrix (binaryVandermondeBase K r m hm hKr))) K := by
  rw [binaryVandermondeBase_def]
  exact gf2VandermondeBase_isMDSArrayCode hm (gf2Points K r m hm hKr)

end BinaryVandermondeBase

end Papers.arxiv_2511_09251
