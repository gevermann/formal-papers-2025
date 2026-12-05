/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinayak Ramkumar, Xiangliang Kong, G.
   Yeswanth Sai, Myna Vajha, M. Nikhil Krishnan, "On MDS Convertible Codes in the Merge Regime",
   arXiv:2508.06219, https://arxiv.org/abs/2508.06219, DOI:
   https://doi.org/10.1109/tit.2026.3675319. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_06219.PolynomialConstructions

/-!
# Doubly-Extended GRS Convertible Codes in the Merge Regime

Formalization of the doubly-extended Generalized Reed–Solomon (GRS) convertible code construction
in Section IV.B of Ramkumar, Kong, Sai, Vajha, and Krishnan, *On MDS Convertible Codes in the
Merge Regime* (`arXiv:2508.06219`), reducing the field-size requirement for access-optimal MDS
convertible codes from `q ≥ max{k + r^I, λk + r^F}` to `q ≥ max{k + r^I, λk + r^F} - 1`:

1. `Fin`-indexed doubly-extended GRS parity blocks and MDS codes (Lemma 2).
2. General doubly-extended GRS convertible codes for `1 ≤ rF ≤ min k rI` (Theorem 5).
3. Corollary 2 `r^F = 1` counterexample (`GaloisField 2 2`), repaired primitive-element
   construction for `2 ≤ rF` (Corollary 2), and unconditional finite-field existence for all
   `rF ≤ min k rI`.

## Main declarations

* `Papers.arxiv_2508_06219.doublyExtParityMatrix`,
  `Papers.arxiv_2508_06219.isUnit_doublyExtParityMatrix`,
  `Papers.arxiv_2508_06219.finDoublyExtVandermonde`,
  `Papers.arxiv_2508_06219.finDoublyExtendedGRS`,
  `Papers.arxiv_2508_06219.finrank_finDoublyExtendedGRS`,
  `Papers.arxiv_2508_06219.isMDS_finDoublyExtendedGRS`.
* `Papers.arxiv_2508_06219.doublyExtReadIdx`,
  `Papers.arxiv_2508_06219.doublyExtElimScale`,
  `Papers.arxiv_2508_06219.doublyExt_merge_parity_eq_zero`,
  `Papers.arxiv_2508_06219.doublyExtConvertibleCode`,
  `Papers.arxiv_2508_06219.isAccessOptimal_doublyExtConvertibleCode`,
  `Papers.arxiv_2508_06219.doublyExtConvertibleCode_accessCost_eq_optimalAccessCost`.
* `Papers.arxiv_2508_06219.not_injective_primitiveLocusA_galoisField_two_two`,
  `Papers.arxiv_2508_06219.card_galoisField_two_two_and_exists_generator`,
  `Papers.arxiv_2508_06219.isAccessOptimal_doublyExtConvertibleCode_primitive`,
  `Papers.arxiv_2508_06219.exists_isAccessOptimal_parityRead_of_max_sub_one_le_card`,
  `Papers.arxiv_2508_06219.exists_isAccessOptimal_of_max_sub_one_le_card`.

## Source correspondence

* `journal.tex`: Lemma 2 (`920–937`),
  Theorem 5 (`941–1026`), Corollary 2 (`1047–1059`).

## Formalization notes

* **Formalization note 1 (`journal.tex:1048–1053`, Corollary 2 at `r^F = 1`)**: the literal formula
  `A_ℓ = {γ^{(ℓ-1)k}, ..., γ^{ℓk - 1}}`, `B^F = {0, γ^{λk}, ..., γ^{λk + r^F - 3}}` omits
  `2 ≤ r^F`. At `k = 2, r^I = 2, r^F = 1, λ = 2` over `𝔽_4 = GaloisField 2 2` (`max - 1 = 4`),
  every generator `γ` satisfies `γ^3 = 1 = γ^0`, refuting `A_1 ∩ A_2 = ∅`
  (`not_injective_primitiveLocusA_galoisField_two_two`). Repaired by `2 ≤ rF` in
  `isAccessOptimal_doublyExtConvertibleCode_primitive`;
  `exists_isAccessOptimal_of_max_sub_one_le_card` handles `rF ∈ {0, 1}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_06219

open TauCeti Coding Polynomial
open scoped Matrix

/-! ### 1. `Fin`-indexed doubly-extended GRS parity blocks and Lemma 2 -/

section DoublyExtParityAndFin

private def finSumUnitEquiv (n : ℕ) (hn : 1 ≤ n) : Fin (n - 1) ⊕ Unit ≃ Fin n where
  toFun | Sum.inl j => ⟨j.1, by omega⟩ | Sum.inr () => ⟨n - 1, by omega⟩
  invFun j := if hj : j.1 + 1 < n then Sum.inl ⟨j.1, by omega⟩ else Sum.inr ()
  left_inv
    | Sum.inl j => by simp [show j.1 + 1 < n by omega]
    | Sum.inr () => by simp [show ¬ (n - 1) + 1 < n by omega]
  right_inv j := by
    by_cases hj : j.1 + 1 < n
    · simp [hj]
    · ext; dsimp; simp only [hj, ↓reduceDIte]; omega

private lemma finSumUnitEquiv_symm_of_lt {n : ℕ} (hn : 1 ≤ n) {j : Fin n} (hj : j.1 + 1 < n) :
    (finSumUnitEquiv n hn).symm j = Sum.inl ⟨j.1, by omega⟩ := by simp [finSumUnitEquiv, hj]

private lemma finSumUnitEquiv_symm_of_last {n : ℕ} (hn : 1 ≤ n) {j : Fin n}
    (hj : ¬ j.1 + 1 < n) : (finSumUnitEquiv n hn).symm j = Sum.inr () := by
  simp [finSumUnitEquiv, hj]

/-- The `r × r` **doubly-extended Vandermonde parity block** `\tilde{V}_{B, r}` indexed by
`Fin r × Fin r` for `B : Fin (r - 1) → F`, placing `B j` at `0, ..., r - 2` and `e_{r - 1}` at
`r - 1`. -/
def doublyExtParityMatrix {F : Type*} [Semiring F] (r : ℕ) (B : Fin (r - 1) → F) :
    Matrix (Fin r) (Fin r) F :=
  Matrix.of fun (u j : Fin r) ↦
    if hj : j.1 + 1 < r then B ⟨j.1, by omega⟩ ^ (u : ℕ) else if (u : ℕ) + 1 = r then 1 else 0

/-- Definitional unfolding of `doublyExtParityMatrix`. -/
theorem doublyExtParityMatrix_def {F : Type*} [Semiring F] (r : ℕ) (B : Fin (r - 1) → F) :
    doublyExtParityMatrix r B = Matrix.of fun (u j : Fin r) ↦
      if hj : j.1 + 1 < r then B ⟨j.1, by omega⟩ ^ (u : ℕ)
      else if (u : ℕ) + 1 = r then 1 else 0 := by rfl

@[simp, grind =]
theorem doublyExtParityMatrix_apply {F : Type*} [Semiring F] (r : ℕ) (B : Fin (r - 1) → F)
    (u j : Fin r) : doublyExtParityMatrix r B u j =
      if hj : j.1 + 1 < r then B ⟨j.1, by omega⟩ ^ (u : ℕ)
      else if (u : ℕ) + 1 = r then 1 else 0 := by rfl

/-- Evaluating a finite column `j.1 + 1 < r` of `doublyExtParityMatrix r B`. -/
theorem doublyExtParityMatrix_apply_lt {F : Type*} [Semiring F] {r : ℕ} (B : Fin (r - 1) → F)
    (u : Fin r) {j : Fin r} (hj : j.1 + 1 < r) :
    doublyExtParityMatrix r B u j = B ⟨j.1, by omega⟩ ^ (u : ℕ) := by simp [hj]

/-- Evaluating the point-at-infinity column `r - 1` of `doublyExtParityMatrix r B`. -/
theorem doublyExtParityMatrix_apply_last {F : Type*} [Semiring F] {r : ℕ} (hr : 1 ≤ r)
    (B : Fin (r - 1) → F) (u : Fin r) :
    doublyExtParityMatrix r B u ⟨r - 1, by omega⟩ = if (u : ℕ) + 1 = r then 1 else 0 := by
  simp [show ¬ (r - 1) + 1 < r by omega]

private lemma doublyExtParityMatrix_eq_submatrix {F : Type*} [Semiring F] {r : ℕ} (hr : 1 ≤ r)
    (B : Fin (r - 1) → F) : doublyExtParityMatrix r B =
      (doublyExtVandermonde B r).submatrix id (finSumUnitEquiv r hr).symm := by
  ext u j; rw [Matrix.submatrix_apply, id_eq, doublyExtParityMatrix_apply]
  by_cases hj : j.1 + 1 < r
  · rw [finSumUnitEquiv_symm_of_lt hr hj, doublyExtVandermonde_apply_inl]; simp [hj]
  · rw [finSumUnitEquiv_symm_of_last hr hj, doublyExtVandermonde_apply_inr]; simp [hj]

/-- **Invertibility of the `r × r` doubly-extended parity block**: whenever `1 ≤ r` and
`B : Fin (r - 1) → F` is injective over a field `F`, `doublyExtParityMatrix r B` is invertible. -/
theorem isUnit_doublyExtParityMatrix {F : Type*} [Field F] {r : ℕ} (hr : 1 ≤ r)
    {B : Fin (r - 1) → F} (hB : Function.Injective B) : IsUnit (doublyExtParityMatrix r B) := by
  let e : Fin (r - 1) ⊕ Unit ≃ Fin r := finSumUnitEquiv r hr
  have hunit := isUnit_doublyExtVandermonde hB e; rw [Matrix.isUnit_iff_isUnit_det] at hunit ⊢
  have hsub : (doublyExtParityMatrix r B).submatrix e e =
      (doublyExtVandermonde B r).submatrix e id := by
    rw [doublyExtParityMatrix_eq_submatrix hr B, Matrix.submatrix_submatrix]; ext x y; simp [e]
  rwa [← Matrix.det_submatrix_equiv_self e (doublyExtParityMatrix r B), hsub]

/-- The `r × n` **doubly-extended Vandermonde parity-check matrix** on `Fin n` (`1 ≤ n`) for
`A : Fin (n - 1) → F`, placing `A` at `0, ..., n - 2` and `e_{r - 1}` at `n - 1`. -/
def finDoublyExtVandermonde {F : Type*} [Semiring F] (n r : ℕ) (_ : 1 ≤ n)
    (A : Fin (n - 1) → F) : Matrix (Fin r) (Fin n) F :=
  Matrix.of fun (u : Fin r) (j : Fin n) ↦
    if hj : j.1 + 1 < n then A ⟨j.1, by omega⟩ ^ (u : ℕ) else if (u : ℕ) + 1 = r then 1 else 0

/-- Definitional unfolding of `finDoublyExtVandermonde`. -/
theorem finDoublyExtVandermonde_def {F : Type*} [Semiring F] (n r : ℕ) (hn : 1 ≤ n)
    (A : Fin (n - 1) → F) : finDoublyExtVandermonde n r hn A =
      Matrix.of fun (u : Fin r) (j : Fin n) ↦
        if hj : j.1 + 1 < n then A ⟨j.1, by omega⟩ ^ (u : ℕ)
        else if (u : ℕ) + 1 = r then 1 else 0 := by rfl

@[simp, grind =]
theorem finDoublyExtVandermonde_apply {F : Type*} [Semiring F] (n r : ℕ) (hn : 1 ≤ n)
    (A : Fin (n - 1) → F) (u : Fin r) (j : Fin n) : finDoublyExtVandermonde n r hn A u j =
      if hj : j.1 + 1 < n then A ⟨j.1, by omega⟩ ^ (u : ℕ)
      else if (u : ℕ) + 1 = r then 1 else 0 := by rfl

/-- When `n = r`, `finDoublyExtVandermonde r r hr B` equals `doublyExtParityMatrix r B`. -/
theorem finDoublyExtVandermonde_self_eq_doublyExtParityMatrix {F : Type*} [Semiring F] {r : ℕ}
    (hr : 1 ≤ r) (B : Fin (r - 1) → F) :
    finDoublyExtVandermonde r r hr B = doublyExtParityMatrix r B := by ext u j; simp

/-- The `Fin n`-indexed **doubly-extended Generalized Reed–Solomon code** (`1 ≤ n`). -/
def finDoublyExtendedGRS {F : Type*} [Field F] (n r : ℕ) (hn : 1 ≤ n)
    (A : Fin (n - 1) → F) (v : Fin n → Fˣ) : LinearCode F (Fin n) :=
  (finDoublyExtVandermonde n r hn A * Matrix.diagonal (fun j ↦ (v j : F))).checkedBy

/-- Definitional unfolding of `finDoublyExtendedGRS`. -/
theorem finDoublyExtendedGRS_def {F : Type*} [Field F] (n r : ℕ) (hn : 1 ≤ n)
    (A : Fin (n - 1) → F) (v : Fin n → Fˣ) : finDoublyExtendedGRS n r hn A v =
      (finDoublyExtVandermonde n r hn A * Matrix.diagonal (fun j ↦ (v j : F))).checkedBy := by rfl

@[simp, grind =]
theorem mem_finDoublyExtendedGRS {F : Type*} [Field F] {n r : ℕ} {hn : 1 ≤ n}
    {A : Fin (n - 1) → F} {v : Fin n → Fˣ} {x : Fin n → F} :
    x ∈ finDoublyExtendedGRS n r hn A v ↔
      (finDoublyExtVandermonde n r hn A * Matrix.diagonal (fun j ↦ (v j : F))) *ᵥ x = 0 :=
  Matrix.mem_checkedBy_iff

private lemma finDoublyExtendedGRS_eq_reindex {F : Type*} [Field F] {n r : ℕ} (hn : 1 ≤ n)
    (A : Fin (n - 1) → F) (v : Fin n → Fˣ) : finDoublyExtendedGRS n r hn A v =
      TauCeti.reindex (doublyExtendedGRS A (v ∘ finSumUnitEquiv n hn) r)
        (finSumUnitEquiv n hn).symm := by
  have hmat : finDoublyExtVandermonde n r hn A * Matrix.diagonal (fun j ↦ (v j : F)) =
      (doublyExtVandermondeScaled A (v ∘ finSumUnitEquiv n hn) r).submatrix id
        (finSumUnitEquiv n hn).symm := by
    ext u j; simp only [Matrix.mul_diagonal, finDoublyExtVandermonde_apply, Matrix.submatrix_apply,
      id_eq, doublyExtVandermondeScaled_apply, Function.comp_apply, Equiv.apply_symm_apply]
    by_cases hj : j.1 + 1 < n
    · rw [finSumUnitEquiv_symm_of_lt hn hj, doublyExtVandermonde_apply_inl]; simp [hj]
    · rw [finSumUnitEquiv_symm_of_last hn hj, doublyExtVandermonde_apply_inr]; simp [hj]
  rw [finDoublyExtendedGRS_def, hmat, Matrix.checkedBy_submatrix_equiv, doublyExtendedGRS_def,
    TauCeti.reindex_def]

/-- Exact dimension `n - r` of `finDoublyExtendedGRS n r hn A v` (`A` injective, `r ≤ n`). -/
@[simp]
theorem finrank_finDoublyExtendedGRS {F : Type*} [Field F] {n r : ℕ} (hn : 1 ≤ n)
    {A : Fin (n - 1) → F} (hA : Function.Injective A) (v : Fin n → Fˣ) (hr : r ≤ n) :
    Module.finrank F (finDoublyExtendedGRS n r hn A v) = n - r := by
  rw [finDoublyExtendedGRS_eq_reindex hn A v, finrank_reindex,
    finrank_doublyExtendedGRS hA _ (by rw [Fintype.card_fin]; omega), Fintype.card_fin]; omega

/-- `finDoublyExtendedGRS n r hn A v` with injective `A` and `r ≤ n - 1` is MDS. -/
theorem isMDS_finDoublyExtendedGRS {F : Type*} [Field F] [DecidableEq F] {n r : ℕ} (hn : 1 ≤ n)
    {A : Fin (n - 1) → F} (hA : Function.Injective A) (v : Fin n → Fˣ) (hr : r ≤ n - 1) :
    IsMDS (finDoublyExtendedGRS n r hn A v) := by
  rw [finDoublyExtendedGRS_eq_reindex hn A v, isMDS_reindex_iff]
  exact isMDS_doublyExtendedGRS hA _ (by rw [Fintype.card_fin]; exact hr)

end DoublyExtParityAndFin

/-! ### 2. General doubly-extended GRS convertible codes (`1 ≤ r^F ≤ min{k, r^I}`) -/

section DoublyExtGeneralCase

variable {F : Type*} [Field F]

/-- Parity-coordinate index map selecting the first `rF - 1` finite parity coordinates
`0, ..., rF - 2` together with the point-at-infinity coordinate `rI - 1`. -/
def doublyExtReadIdx {rF rI : ℕ} (_ : 1 ≤ rF) (hrF : rF ≤ rI) (j : Fin rF) : Fin rI :=
  if hj : j.1 + 1 < rF then ⟨j.1, by omega⟩ else ⟨rI - 1, by omega⟩

/-- Definitional unfolding of `doublyExtReadIdx`. -/
theorem doublyExtReadIdx_def {rF rI : ℕ} (hrF1 : 1 ≤ rF) (hrF : rF ≤ rI) (j : Fin rF) :
    doublyExtReadIdx hrF1 hrF j =
      if hj : j.1 + 1 < rF then ⟨j.1, by omega⟩ else ⟨rI - 1, by omega⟩ := by rfl

@[simp, grind =]
theorem doublyExtReadIdx_apply {rF rI : ℕ} (hrF1 : 1 ≤ rF) (hrF : rF ≤ rI) (j : Fin rF) :
    doublyExtReadIdx hrF1 hrF j =
      if hj : j.1 + 1 < rF then ⟨j.1, by omega⟩ else ⟨rI - 1, by omega⟩ := by rfl

/-- `doublyExtReadIdx` is injective for `1 ≤ rF ≤ rI`. -/
theorem injective_doublyExtReadIdx {rF rI : ℕ} (hrF1 : 1 ≤ rF) (hrF : rF ≤ rI) :
    Function.Injective (doublyExtReadIdx hrF1 hrF) := by
  intro j₁ j₂ h12; rw [doublyExtReadIdx_apply, doublyExtReadIdx_apply] at h12
  by_cases h1 : j₁.1 + 1 < rF <;> by_cases h2 : j₂.1 + 1 < rF
  · simp only [h1, h2, ↓reduceDIte] at h12; exact Fin.ext (Fin.mk.inj h12)
  · simp only [h1, h2, ↓reduceDIte] at h12; have hv := Fin.mk.inj h12; omega
  · simp only [h1, h2, ↓reduceDIte] at h12; have hv := Fin.mk.inj h12; omega
  · simp only [h1, h2, ↓reduceDIte] at h12; exact Fin.ext (by omega)

/-- The **doubly-extended initial column-scaling vector** `Fin k ⊕ Fin rI → Fˣ`. -/
def doublyExtElimScale {k rF rI : ℕ} (hrF1 : 1 ≤ rF) (hrF : rF ≤ rI)
    {A₀ : Fin k → F} {B_I : Fin (rI - 1) → F}
    (hA₀B : Function.Injective (Sum.elim A₀ B_I)) : Fin k ⊕ Fin rI → Fˣ
  | Sum.inl i => (Units.mk0 ((polyElimPoly (by omega : rF - 1 ≤ rI - 1) B_I).eval (A₀ i))
      (eval_polyElimPoly_inl_ne_zero (by omega : rF - 1 ≤ rI - 1) hA₀B i))⁻¹
  | Sum.inr j => if hj : j.1 < rF - 1 then
      (Units.mk0 ((polyElimPoly (by omega : rF - 1 ≤ rI - 1) B_I).eval (B_I ⟨j.1, by omega⟩))
        (eval_polyElimPoly_inr_ne_zero (by omega : rF - 1 ≤ rI - 1) hA₀B (j := ⟨j.1, by omega⟩)
          hj))⁻¹ else 1

/-- Definitional unfolding of `doublyExtElimScale`. -/
theorem doublyExtElimScale_def {k rF rI : ℕ} (hrF1 : 1 ≤ rF) (hrF : rF ≤ rI)
    {A₀ : Fin k → F} {B_I : Fin (rI - 1) → F}
    (hA₀B : Function.Injective (Sum.elim A₀ B_I)) (u : Fin k ⊕ Fin rI) :
    doublyExtElimScale hrF1 hrF hA₀B u = match u with
      | Sum.inl i => (Units.mk0 ((polyElimPoly (by omega : rF - 1 ≤ rI - 1) B_I).eval (A₀ i))
          (eval_polyElimPoly_inl_ne_zero (by omega : rF - 1 ≤ rI - 1) hA₀B i))⁻¹
      | Sum.inr j => if hj : j.1 < rF - 1 then
          (Units.mk0 ((polyElimPoly (by omega : rF - 1 ≤ rI - 1) B_I).eval (B_I ⟨j.1, by omega⟩))
            (eval_polyElimPoly_inr_ne_zero (by omega : rF - 1 ≤ rI - 1) hA₀B
              (j := ⟨j.1, by omega⟩) hj))⁻¹ else 1 := by rfl

@[simp, grind =]
theorem coe_doublyExtElimScale_inl {k rF rI : ℕ} (hrF1 : 1 ≤ rF) (hrF : rF ≤ rI)
    {A₀ : Fin k → F} {B_I : Fin (rI - 1) → F} (hA₀B : Function.Injective (Sum.elim A₀ B_I))
    (i : Fin k) : (doublyExtElimScale hrF1 hrF hA₀B (Sum.inl i) : F) =
      ((polyElimPoly (by omega : rF - 1 ≤ rI - 1) B_I).eval (A₀ i))⁻¹ := by
  simp [doublyExtElimScale]

@[simp, grind =]
theorem coe_doublyExtElimScale_inr_of_lt {k rF rI : ℕ} (hrF1 : 1 ≤ rF) (hrF : rF ≤ rI)
    {A₀ : Fin k → F} {B_I : Fin (rI - 1) → F} (hA₀B : Function.Injective (Sum.elim A₀ B_I))
    {j : Fin rI} (hj : j.1 < rF - 1) : (doublyExtElimScale hrF1 hrF hA₀B (Sum.inr j) : F) =
      ((polyElimPoly (by omega : rF - 1 ≤ rI - 1) B_I).eval (B_I ⟨j.1, by omega⟩))⁻¹ := by
  simp [doublyExtElimScale, hj]

@[simp, grind =]
theorem doublyExtElimScale_inr_of_le {k rF rI : ℕ} (hrF1 : 1 ≤ rF) (hrF : rF ≤ rI)
    {A₀ : Fin k → F} {B_I : Fin (rI - 1) → F} (hA₀B : Function.Injective (Sum.elim A₀ B_I))
    {j : Fin rI} (hj : rF - 1 ≤ j.1) :
    doublyExtElimScale hrF1 hrF hA₀B (Sum.inr j) = 1 := by
  simp [doublyExtElimScale, show ¬ j.1 < rF - 1 by omega]

private def padBI {rI : ℕ} (B_I : Fin (rI - 1) → F) : Fin rI → F :=
  fun j ↦ if hj : 1 ≤ j.1 then B_I ⟨j.1 - 1, by omega⟩ else 0

private lemma polyElimPoly_padBI_eq {rF rI : ℕ} (hrF1 : 1 ≤ rF) (hrF : rF ≤ rI)
    (B_I : Fin (rI - 1) → F) :
    polyElimPoly hrF (padBI B_I) = polyElimPoly (by omega : rF - 1 ≤ rI - 1) B_I := by
  rw [polyElimPoly_def, polyElimPoly_def]
  let e : Fin (rI - rF) ≃ Fin ((rI - 1) - (rF - 1)) := finCongr (by omega)
  refine (Finset.prod_congr rfl fun j _ ↦ ?_).trans
    (e.prod_comp fun m ↦ (X - C (B_I ⟨(rF - 1) + m.1, by omega⟩)))
  simp only [padBI, show 1 ≤ rF + j.1 by omega, ↓reduceDIte, e, finCongr_apply, Fin.val_cast]
  congr 3; ext; dsimp; omega

private lemma doublyExtElim_mul_vandermonde {k rF rI : ℕ} (hrF1 : 1 ≤ rF) (hrF : rF ≤ rI)
    {A₀ : Fin k → F} {B_I : Fin (rI - 1) → F} (hA₀B : Function.Injective (Sum.elim A₀ B_I)) :
    polyElimMatrix hrF (padBI B_I) *
        (Matrix.fromCols (vandermondeParity A₀ rI) (doublyExtParityMatrix rI B_I) *
          Matrix.diagonal (fun u ↦ (doublyExtElimScale hrF1 hrF hA₀B u : F))) =
      Matrix.fromCols (vandermondeParity A₀ rF)
        (Matrix.of fun (u : Fin rF) (j : Fin rI) ↦
          if hj : j.1 < rF - 1 then B_I ⟨j.1, by omega⟩ ^ (u : ℕ)
          else if j.1 + 1 = rI then (if (u : ℕ) + 1 = rF then 1 else 0) else 0) := by
  let f := polyElimPoly (by omega : rF - 1 ≤ rI - 1) B_I
  have hf_eq : polyElimPoly hrF (padBI B_I) = f := polyElimPoly_padBI_eq hrF1 hrF B_I
  have hf_monic : f.Monic := monic_polyElimPoly _ _
  have hf_deg : f.natDegree = rI - rF := by
    rw [show f = polyElimPoly (by omega : rF - 1 ≤ rI - 1) B_I from rfl, natDegree_polyElimPoly]
    omega
  rw [← Matrix.mul_assoc, Matrix.mul_fromCols]; ext u (i | j)
  · simp only [Matrix.mul_diagonal, Matrix.fromCols_apply_inl,
      polyElimMatrix_mul_vandermondeParity_apply, hf_eq, coe_doublyExtElimScale_inl,
      vandermondeParity_apply]
    rw [mul_assoc, mul_inv_cancel₀ (eval_polyElimPoly_inl_ne_zero _ hA₀B i), mul_one]
  · simp only [Matrix.mul_diagonal, Matrix.fromCols_apply_inr, Matrix.of_apply]
    by_cases hj_last : j.1 + 1 < rI
    · have hmul : (polyElimMatrix hrF (padBI B_I) * doublyExtParityMatrix rI B_I) u j =
          B_I ⟨j.1, by omega⟩ ^ (u : ℕ) * f.eval (B_I ⟨j.1, by omega⟩) := by
        calc (polyElimMatrix hrF (padBI B_I) * doublyExtParityMatrix rI B_I) u j
            = (polyElimMatrix hrF (padBI B_I) *
                vandermondeParity (fun _ : Unit ↦ B_I ⟨j.1, by omega⟩) rI) u () := by
              simp only [Matrix.mul_apply, vandermondeParity_apply]
              exact Finset.sum_congr rfl fun w _ ↦ by
                rw [doublyExtParityMatrix_apply_lt B_I w hj_last]
          _ = B_I ⟨j.1, by omega⟩ ^ (u : ℕ) * f.eval (B_I ⟨j.1, by omega⟩) := by
              rw [polyElimMatrix_mul_vandermondeParity_apply, hf_eq]
      rw [hmul]; by_cases hj_lt : j.1 < rF - 1
      · simp only [hj_lt, ↓reduceDIte, coe_doublyExtElimScale_inr_of_lt hrF1 hrF hA₀B hj_lt]
        rw [mul_assoc, mul_inv_cancel₀ (eval_polyElimPoly_inr_ne_zero _ hA₀B
          (j := ⟨j.1, by omega⟩) hj_lt), mul_one]
      · have hzero := eval_polyElimPoly_eq_zero_of_le (by omega : rF - 1 ≤ rI - 1) B_I
          (j := ⟨j.1, by omega⟩) (by dsimp; omega)
        simp only [hj_lt, ↓reduceDIte, show j.1 + 1 ≠ rI by omega, ↓reduceIte]
        rw [show f = polyElimPoly (by omega : rF - 1 ≤ rI - 1) B_I from rfl, hzero, mul_zero,
          zero_mul]
    · have hj_eq : j.1 + 1 = rI := by omega
      rw [doublyExtElimScale_inr_of_le hrF1 hrF hA₀B (by omega), Units.val_one, mul_one]
      simp only [show ¬ j.1 < rF - 1 by omega, ↓reduceDIte, hj_eq, ↓reduceIte]
      have hu_lt : (u : ℕ) < rF := u.2
      have hlast : (polyElimMatrix hrF (padBI B_I) * doublyExtParityMatrix rI B_I) u j =
          f.coeff ((rI - 1) - u.1) := by
        rw [Matrix.mul_apply, Finset.sum_eq_single ⟨rI - 1, by omega⟩ (fun w _ hw ↦ by
          have hw_lt : w.1 + 1 ≠ rI := fun h ↦ hw (Fin.ext (by dsimp; omega))
          simp only [doublyExtParityMatrix_apply, hj_last, ↓reduceDIte, hw_lt, ↓reduceIte,
            mul_zero]) (by simp)]
        simp only [doublyExtParityMatrix_apply, hj_last, ↓reduceDIte, show (rI - 1) + 1 = rI by
          omega, ↓reduceIte, mul_one, polyElimMatrix_apply, show u.1 ≤ rI - 1 by omega, hf_eq]
      rw [hlast]; by_cases hu : (u : ℕ) + 1 = rF
      · have hdeg_eq : (rI - 1) - u.1 = f.natDegree := by rw [hf_deg]; omega
        simp only [hu, ↓reduceIte, hdeg_eq, Polynomial.coeff_natDegree, hf_monic.leadingCoeff]
      · have hdeg_lt : f.natDegree < (rI - 1) - u.1 := by rw [hf_deg]; omega
        simp only [hu, ↓reduceIte, Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_lt]

private lemma doublyExt_short_eq_zero_of_mem_checkedBy {k rF rI : ℕ} (hrF1 : 1 ≤ rF) (hrF : rF ≤ rI)
    {A₀ : Fin k → F} {B_I : Fin (rI - 1) → F} (hA₀B : Function.Injective (Sum.elim A₀ B_I))
    {x : Fin k ⊕ Fin rI → F}
    (hx : x ∈ (Matrix.fromCols (vandermondeParity A₀ rI) (doublyExtParityMatrix rI B_I) *
      Matrix.diagonal (fun u ↦ (doublyExtElimScale hrF1 hrF hA₀B u : F))).checkedBy) :
    vandermondeParity A₀ rF *ᵥ (x ∘ Sum.inl) +
      doublyExtParityMatrix rF (fun j : Fin (rF - 1) ↦ B_I (Fin.castLE (by omega) j)) *ᵥ
        (fun j : Fin rF ↦ x (Sum.inr (doublyExtReadIdx hrF1 hrF j))) = 0 := by
  rw [Matrix.mem_checkedBy_iff] at hx
  have hmul := congrArg (polyElimMatrix hrF (padBI B_I) *ᵥ ·) hx
  rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec,
    doublyExtElim_mul_vandermonde hrF1 hrF hA₀B, Matrix.fromCols_mulVec] at hmul
  suffices hshort : (Matrix.of fun (u : Fin rF) (j : Fin rI) ↦
      if hj : j.1 < rF - 1 then B_I ⟨j.1, by omega⟩ ^ (u : ℕ)
      else if j.1 + 1 = rI then (if (u : ℕ) + 1 = rF then 1 else 0) else 0) *ᵥ (x ∘ Sum.inr) =
    doublyExtParityMatrix rF (fun j : Fin (rF - 1) ↦ B_I (Fin.castLE (by omega) j)) *ᵥ
      (fun j : Fin rF ↦ x (Sum.inr (doublyExtReadIdx hrF1 hrF j))) by rwa [hshort] at hmul
  ext u; simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Function.comp_apply]
  let emb : Fin rF ↪ Fin rI := ⟨doublyExtReadIdx hrF1 hrF, injective_doublyExtReadIdx hrF1 hrF⟩
  have hmap : ∑ j : Fin rF,
      doublyExtParityMatrix rF (fun m : Fin (rF - 1) ↦ B_I (Fin.castLE (by omega) m)) u j *
        x (Sum.inr (doublyExtReadIdx hrF1 hrF j)) =
      ∑ j ∈ Finset.univ.map emb, (if hj : j.1 < rF - 1 then B_I ⟨j.1, by omega⟩ ^ (u : ℕ)
        else if j.1 + 1 = rI then (if (u : ℕ) + 1 = rF then 1 else 0) else 0) * x (Sum.inr j) := by
    rw [Finset.sum_map]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [emb, Function.Embedding.coeFn_mk, doublyExtParityMatrix_apply,
      doublyExtReadIdx_apply]
    by_cases hj : j.1 + 1 < rF
    · simp [hj, show j.1 < rF - 1 by omega]
    · simp [hj, show ¬ (rI - 1) < rF - 1 by omega, show (rI - 1) + 1 = rI by omega]
  rw [hmap]; refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not ↦ ?_).symm
  by_cases hj_lt : j.1 < rF - 1
  · exfalso; refine hj_not (Finset.mem_map.mpr ⟨⟨j.1, by omega⟩, Finset.mem_univ _, ?_⟩)
    ext; simp [emb, doublyExtReadIdx_apply, show j.1 + 1 < rF by omega]
  · by_cases hj_last : j.1 + 1 = rI
    · exfalso; refine hj_not (Finset.mem_map.mpr ⟨⟨rF - 1, by omega⟩, Finset.mem_univ _, ?_⟩)
      ext; simp [emb, doublyExtReadIdx_apply, show ¬ (rF - 1) + 1 < rF by omega]; omega
    · simp [hj_lt, hj_last]

/-- **Merged parity-check annihilation for arbitrary invertible parity blocks `HB`**: if
`vandermondeParity (A ⟨0, hlam⟩) rF *ᵥ x_inl ℓ + HB *ᵥ x_inr ℓ = 0` for each `ℓ : Fin lam` and
`vandermondeParity (A ℓ) rF = D ℓ * vandermondeParity (A ⟨0, hlam⟩) rF` with invertible `D ℓ`,
then `∑ ℓ, (HB⁻¹ * D ℓ * HB) *ᵥ x_inr ℓ` satisfies the merged parity-check equations. -/
theorem doublyExt_merge_parity_eq_zero {k rF lam : ℕ} (hlam : 1 ≤ lam)
    {HB : Matrix (Fin rF) (Fin rF) F} (hHB : IsUnit HB)
    {A : Fin lam → Fin k → F} {D : Fin lam → Matrix (Fin rF) (Fin rF) F}
    (hD : ∀ ℓ : Fin lam, IsUnit (D ℓ))
    (hDA : ∀ ℓ : Fin lam, vandermondeParity (A ℓ) rF = D ℓ * vandermondeParity (A ⟨0, hlam⟩) rF)
    {x_inl : Fin lam → Fin k → F} {x_inr : Fin lam → Fin rF → F}
    (hcheck : ∀ ℓ : Fin lam,
      vandermondeParity (A ⟨0, hlam⟩) rF *ᵥ x_inl ℓ + HB *ᵥ x_inr ℓ = 0) :
    Matrix.fromCols (vandermondeParity (fun p : Fin lam × Fin k ↦ A p.1 p.2) rF) HB *ᵥ
      Sum.elim (fun p : Fin lam × Fin k ↦ x_inl p.1 p.2)
        (∑ ℓ : Fin lam, (HB⁻¹ * D ℓ * HB) *ᵥ x_inr ℓ) = 0 := by
  have hHB_mul_inv : HB * HB⁻¹ = 1 :=
    Matrix.mul_nonsing_inv HB ((Matrix.isUnit_iff_isUnit_det HB).mp hHB)
  rw [Matrix.fromCols_mulVec]
  have hinl_eq : vandermondeParity (fun p : Fin lam × Fin k ↦ A p.1 p.2) rF *ᵥ
      (Sum.elim (fun p : Fin lam × Fin k ↦ x_inl p.1 p.2)
        (∑ ℓ : Fin lam, (HB⁻¹ * D ℓ * HB) *ᵥ x_inr ℓ) ∘ Sum.inl) =
      ∑ ℓ : Fin lam, vandermondeParity (A ℓ) rF *ᵥ x_inl ℓ := by
    ext u; simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have hinr_eq : HB *ᵥ (Sum.elim (fun p : Fin lam × Fin k ↦ x_inl p.1 p.2)
      (∑ ℓ : Fin lam, (HB⁻¹ * D ℓ * HB) *ᵥ x_inr ℓ) ∘ Sum.inr) =
      ∑ ℓ : Fin lam, D ℓ *ᵥ (HB *ᵥ x_inr ℓ) := by
    change HB *ᵥ (∑ ℓ : Fin lam, (HB⁻¹ * D ℓ * HB) *ᵥ x_inr ℓ) = _
    rw [Matrix.mulVec_sum]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hHB_mul_inv,
      Matrix.one_mul, ← Matrix.mulVec_mulVec]
  rw [hinl_eq, hinr_eq, ← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
  let U := (hD ℓ).unit; have hU_val : (U : Matrix (Fin rF) (Fin rF) F) = D ℓ := (hD ℓ).unit_spec
  have hA0_eq : vandermondeParity (A ⟨0, hlam⟩) rF =
      (↑U⁻¹ : Matrix (Fin rF) (Fin rF) F) * vandermondeParity (A ℓ) rF := by
    rw [hDA ℓ, ← hU_val, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  have hℓ := congrArg (D ℓ *ᵥ ·) (hcheck ℓ)
  rw [Matrix.mulVec_add, Matrix.mulVec_zero, hA0_eq, Matrix.mulVec_mulVec, ← hU_val,
    ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul] at hℓ
  simpa only [hU_val] using hℓ

private def doublyExtCoordEquiv (κ : Type*) (r : ℕ) (hr : 1 ≤ r) :
    κ ⊕ Fin r ≃ (κ ⊕ Fin (r - 1)) ⊕ Unit where
  toFun
    | Sum.inl x => Sum.inl (Sum.inl x)
    | Sum.inr j => if hj : j.1 + 1 < r then Sum.inl (Sum.inr ⟨j.1, by omega⟩) else Sum.inr ()
  invFun
    | Sum.inl (Sum.inl x) => Sum.inl x
    | Sum.inl (Sum.inr j) => Sum.inr ⟨j.1, by omega⟩
    | Sum.inr () => Sum.inr ⟨r - 1, by omega⟩
  left_inv
    | Sum.inl _ => rfl
    | Sum.inr j => by
        by_cases hj : j.1 + 1 < r
        · simp [hj]
        · simp only [hj, ↓reduceDIte]; congr 1; ext; dsimp; omega
  right_inv
    | Sum.inl (Sum.inl _) => rfl
    | Sum.inl (Sum.inr j) => by simp [show j.1 + 1 < r by omega]
    | Sum.inr () => by simp [show ¬ (r - 1) + 1 < r by omega]

private lemma checkedBy_fromCols_doublyExt {κ : Type*} [Fintype κ] [DecidableEq κ]
    {r : ℕ} (hr : 1 ≤ r) (α : κ → F) (B : Fin (r - 1) → F) (v : κ ⊕ Fin r → Fˣ) :
    (Matrix.fromCols (vandermondeParity α r) (doublyExtParityMatrix r B) *
        Matrix.diagonal (fun u ↦ (v u : F))).checkedBy =
      TauCeti.reindex
        (doublyExtendedGRS (Sum.elim α B) (v ∘ (doublyExtCoordEquiv κ r hr).symm) r)
        (doublyExtCoordEquiv κ r hr) := by
  have hmat :
      Matrix.fromCols (vandermondeParity α r) (doublyExtParityMatrix r B) *
          Matrix.diagonal (fun u ↦ (v u : F)) =
        (doublyExtVandermondeScaled (Sum.elim α B)
          (v ∘ (doublyExtCoordEquiv κ r hr).symm) r).submatrix id
            (doublyExtCoordEquiv κ r hr) := by
    ext u (i | j)
    · simp [Matrix.mul_diagonal, doublyExtCoordEquiv]
    · simp only [Matrix.mul_diagonal, Matrix.fromCols_apply_inr, Matrix.submatrix_apply, id_eq,
        doublyExtVandermondeScaled_apply, Function.comp_apply, Equiv.symm_apply_apply]
      by_cases hj : j.1 + 1 < r <;> simp [doublyExtCoordEquiv, hj]
  rw [hmat, Matrix.checkedBy_submatrix_equiv, doublyExtendedGRS_def, TauCeti.reindex_def]

/-- The **doubly-extended GRS convertible code**: initial code checked by
`[V_{A_0, rI} | \tilde{V}_{B_I, rI}] * diag(doublyExtElimScale ...)`, final code checked by
`[V_{A_0, rF} ... V_{A_{lam - 1}, rF} | \tilde{V}_{B_F, rF}]`, reading the first `rF - 1` parity
coordinates and `rI - 1`. -/
def doublyExtConvertibleCode {k rI rF lam : ℕ} (hlam : 1 ≤ lam) (hrF1 : 1 ≤ rF) (hrF : rF ≤ rI)
    {A : Fin lam → Fin k → F} {B_I : Fin (rI - 1) → F}
    (hA0B : Function.Injective (Sum.elim (A ⟨0, hlam⟩) B_I))
    (D : Fin lam → Matrix (Fin rF) (Fin rF) F) : ConvertibleCode F k rI rF lam :=
  let B_F : Fin (rF - 1) → F := fun j ↦ B_I (Fin.castLE (by omega) j)
  let HB := doublyExtParityMatrix rF B_F
  { initCode := (Matrix.fromCols (vandermondeParity (A ⟨0, hlam⟩) rI)
      (doublyExtParityMatrix rI B_I) *
      Matrix.diagonal (fun u ↦ (doublyExtElimScale hrF1 hrF hA0B u : F))).checkedBy
    finalCode :=
      (Matrix.fromCols (vandermondeParity (fun p : Fin lam × Fin k ↦ A p.1 p.2) rF) HB).checkedBy
    readSet := fun _ ↦ Finset.univ.image (fun j : Fin rF ↦ Sum.inr (doublyExtReadIdx hrF1 hrF j))
    reconstruct := fun rVec ↦ ∑ ℓ : Fin lam, (HB⁻¹ * D ℓ * HB) *ᵥ fun j : Fin rF ↦
      rVec ℓ ⟨Sum.inr (doublyExtReadIdx hrF1 hrF j),
        Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩ }

@[simp, grind =]
theorem doublyExtConvertibleCode_initCode {k rI rF lam : ℕ} (hlam : 1 ≤ lam) (hrF1 : 1 ≤ rF)
    (hrF : rF ≤ rI) {A : Fin lam → Fin k → F} {B_I : Fin (rI - 1) → F}
    (hA0B : Function.Injective (Sum.elim (A ⟨0, hlam⟩) B_I))
    (D : Fin lam → Matrix (Fin rF) (Fin rF) F) :
    (doublyExtConvertibleCode hlam hrF1 hrF hA0B D).initCode =
      (Matrix.fromCols (vandermondeParity (A ⟨0, hlam⟩) rI) (doublyExtParityMatrix rI B_I) *
        Matrix.diagonal (fun u ↦ (doublyExtElimScale hrF1 hrF hA0B u : F))).checkedBy := by rfl

@[simp, grind =]
theorem doublyExtConvertibleCode_finalCode {k rI rF lam : ℕ} (hlam : 1 ≤ lam) (hrF1 : 1 ≤ rF)
    (hrF : rF ≤ rI) {A : Fin lam → Fin k → F} {B_I : Fin (rI - 1) → F}
    (hA0B : Function.Injective (Sum.elim (A ⟨0, hlam⟩) B_I))
    (D : Fin lam → Matrix (Fin rF) (Fin rF) F) :
    (doublyExtConvertibleCode hlam hrF1 hrF hA0B D).finalCode = (Matrix.fromCols
      (vandermondeParity (fun p : Fin lam × Fin k ↦ A p.1 p.2) rF)
      (doublyExtParityMatrix rF fun j : Fin (rF - 1) ↦ B_I (Fin.castLE (by omega) j))).checkedBy :=
  by rfl

@[simp, grind =]
theorem doublyExtConvertibleCode_readSet {k rI rF lam : ℕ} (hlam : 1 ≤ lam) (hrF1 : 1 ≤ rF)
    (hrF : rF ≤ rI) {A : Fin lam → Fin k → F} {B_I : Fin (rI - 1) → F}
    (hA0B : Function.Injective (Sum.elim (A ⟨0, hlam⟩) B_I))
    (D : Fin lam → Matrix (Fin rF) (Fin rF) F) (ℓ : Fin lam) :
    (doublyExtConvertibleCode hlam hrF1 hrF hA0B D).readSet ℓ =
      Finset.univ.image (fun j : Fin rF ↦ Sum.inr (doublyExtReadIdx hrF1 hrF j)) := by rfl

@[simp, grind =]
theorem doublyExtConvertibleCode_readAccessCost {k rI rF lam : ℕ} (hlam : 1 ≤ lam) (hrF1 : 1 ≤ rF)
    (hrF : rF ≤ rI) {A : Fin lam → Fin k → F} {B_I : Fin (rI - 1) → F}
    (hA0B : Function.Injective (Sum.elim (A ⟨0, hlam⟩) B_I))
    (D : Fin lam → Matrix (Fin rF) (Fin rF) F) :
    (doublyExtConvertibleCode hlam hrF1 hrF hA0B D).readAccessCost = lam * rF := by
  refine (doublyExtConvertibleCode hlam hrF1 hrF hA0B D).readAccessCost_eq_mul_of_card_eq
    fun _ ↦ ?_
  have hinj : Function.Injective
      (fun j : Fin rF ↦ (Sum.inr (doublyExtReadIdx hrF1 hrF j) : Fin k ⊕ Fin rI)) :=
    Sum.inr_injective.comp (injective_doublyExtReadIdx hrF1 hrF)
  rw [doublyExtConvertibleCode_readSet, Finset.card_image_of_injective _ hinj,
    Finset.card_univ, Fintype.card_fin]

@[simp, grind =]
theorem doublyExtConvertibleCode_accessCost {k rI rF lam : ℕ} (hlam : 1 ≤ lam) (hrF1 : 1 ≤ rF)
    (hrF : rF ≤ rI) {A : Fin lam → Fin k → F} {B_I : Fin (rI - 1) → F}
    (hA0B : Function.Injective (Sum.elim (A ⟨0, hlam⟩) B_I))
    (D : Fin lam → Matrix (Fin rF) (Fin rF) F) :
    (doublyExtConvertibleCode hlam hrF1 hrF hA0B D).accessCost = lam * rF + rF := by
  rw [ConvertibleCode.accessCost_def, doublyExtConvertibleCode_readAccessCost]

/-- **Access-optimality of the general doubly-extended GRS convertible code**: for `1 ≤ k`,
`1 ≤ rF`, `rF ≤ min k rI`, `2 ≤ lam`, injective loci `Sum.elim (A ⟨0, _⟩) B_I` and
`Sum.elim (fun p ↦ A p.1 p.2) B_F`, and invertible `D ℓ` with
`vandermondeParity (A ℓ) rF = D ℓ * vandermondeParity (A ⟨0, _⟩) rF`, `doublyExtConvertibleCode`
is an access-optimal `(k + rI, k; lam * k + rF, lam * k)` MDS convertible code. -/
theorem isAccessOptimal_doublyExtConvertibleCode [DecidableEq F]
    {k rI rF lam : ℕ} (hk : 1 ≤ k) (hrF1 : 1 ≤ rF) (hrF : rF ≤ min k rI) (hlam : 2 ≤ lam)
    {A : Fin lam → Fin k → F} {B_I : Fin (rI - 1) → F}
    (hA0B : Function.Injective (Sum.elim (A ⟨0, Nat.le_of_lt hlam⟩) B_I))
    (hABF : Function.Injective
      (Sum.elim (fun p : Fin lam × Fin k ↦ A p.1 p.2)
        (fun j : Fin (rF - 1) ↦
          B_I (Fin.castLE (Nat.sub_le_sub_right (le_trans hrF (min_le_right k rI)) 1) j))))
    {D : Fin lam → Matrix (Fin rF) (Fin rF) F} (hD : ∀ ℓ : Fin lam, IsUnit (D ℓ))
    (hDA : ∀ ℓ : Fin lam,
      vandermondeParity (A ℓ) rF = D ℓ * vandermondeParity (A ⟨0, Nat.le_of_lt hlam⟩) rF) :
    (doublyExtConvertibleCode (Nat.le_of_lt hlam) hrF1 (le_trans hrF (min_le_right k rI))
      hA0B D).IsAccessOptimal := by
  set hlam1 : 1 ≤ lam := Nat.le_of_lt hlam
  set hrFk : rF ≤ k := le_trans hrF (min_le_left k rI)
  set hrF_rI : rF ≤ rI := le_trans hrF (min_le_right k rI)
  set hrI1 : 1 ≤ rI := le_trans hrF1 hrF_rI
  set B_F : Fin (rF - 1) → F := fun j ↦ B_I (Fin.castLE (by omega) j)
  have hinit_eq : (doublyExtConvertibleCode hlam1 hrF1 hrF_rI hA0B D).initCode =
      TauCeti.reindex (doublyExtendedGRS (Sum.elim (A ⟨0, hlam1⟩) B_I)
        (doublyExtElimScale hrF1 hrF_rI hA0B ∘ (doublyExtCoordEquiv (Fin k) rI hrI1).symm) rI)
        (doublyExtCoordEquiv (Fin k) rI hrI1) := by
    rw [doublyExtConvertibleCode_initCode]; exact checkedBy_fromCols_doublyExt hrI1 _ B_I _
  have hfinal_eq : (doublyExtConvertibleCode hlam1 hrF1 hrF_rI hA0B D).finalCode =
      TauCeti.reindex (doublyExtendedGRS (Sum.elim (fun p : Fin lam × Fin k ↦ A p.1 p.2) B_F)
        ((1 : (Fin lam × Fin k) ⊕ Fin rF → Fˣ) ∘
          (doublyExtCoordEquiv (Fin lam × Fin k) rF hrF1).symm) rF)
        (doublyExtCoordEquiv (Fin lam × Fin k) rF hrF1) := by
    rw [doublyExtConvertibleCode_finalCode]
    have h1 : Matrix.fromCols (vandermondeParity (fun p : Fin lam × Fin k ↦ A p.1 p.2) rF)
          (doublyExtParityMatrix rF B_F) =
        Matrix.fromCols (vandermondeParity (fun p : Fin lam × Fin k ↦ A p.1 p.2) rF)
          (doublyExtParityMatrix rF B_F) * Matrix.diagonal (fun u : (Fin lam × Fin k) ⊕ Fin rF ↦
            ((1 : (Fin lam × Fin k) ⊕ Fin rF → Fˣ) u : F)) := by ext u (x | j) <;> simp
    rw [h1]; exact checkedBy_fromCols_doublyExt hrF1 _ B_F 1
  have hrI_le : rI ≤ Fintype.card (Fin k ⊕ Fin (rI - 1)) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    have := Nat.add_le_add_right hk (rI - 1); omega
  have hrF_le : rF ≤ Fintype.card ((Fin lam × Fin k) ⊕ Fin (rF - 1)) := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    have hk_mul : k ≤ lam * k := Nat.le_mul_of_pos_left k (by omega); omega
  rw [ConvertibleCode.isAccessOptimal_def, ConvertibleCode.isMDSConvertible_def]
  refine ⟨⟨hlam, ?_, ?_, ?_, ?_, fun c ↦ ?_⟩, hrF,
    doublyExtConvertibleCode_readAccessCost hlam1 hrF1 hrF_rI hA0B D⟩
  · rw [hinit_eq, finrank_reindex, finrank_doublyExtendedGRS hA0B _ (by omega)]; simp; omega
  · rw [hinit_eq, isMDS_reindex_iff]; exact isMDS_doublyExtendedGRS hA0B _ hrI_le
  · rw [hfinal_eq, finrank_reindex, finrank_doublyExtendedGRS hABF _ (by omega)]; simp; omega
  · rw [hfinal_eq, isMDS_reindex_iff]; exact isMDS_doublyExtendedGRS hABF _ hrF_le
  · rw [doublyExtConvertibleCode_finalCode, Matrix.mem_checkedBy_iff,
      ConvertibleCode.mergedWord_def]
    exact doublyExt_merge_parity_eq_zero hlam1 (isUnit_doublyExtParityMatrix hrF1
      (hABF.comp Sum.inr_injective)) hD hDA (x_inl := fun ℓ i ↦ (c ℓ).1 (Sum.inl i))
      (x_inr := fun ℓ j ↦ (c ℓ).1 (Sum.inr (doublyExtReadIdx hrF1 hrF_rI j))) fun ℓ ↦
        doublyExt_short_eq_zero_of_mem_checkedBy hrF1 hrF_rI hA0B (c ℓ).2

/-- Under the hypotheses of `isAccessOptimal_doublyExtConvertibleCode`, the total disk access
cost of `doublyExtConvertibleCode` equals `optimalAccessCost k rI rF lam`. -/
theorem doublyExtConvertibleCode_accessCost_eq_optimalAccessCost
    {k rI rF lam : ℕ} (hk : 1 ≤ k) (hrF1 : 1 ≤ rF) (hrF : rF ≤ min k rI) (hlam : 2 ≤ lam)
    {A : Fin lam → Fin k → F} {B_I : Fin (rI - 1) → F}
    (hA0B : Function.Injective (Sum.elim (A ⟨0, Nat.le_of_lt hlam⟩) B_I))
    (hABF : Function.Injective
      (Sum.elim (fun p : Fin lam × Fin k ↦ A p.1 p.2)
        (fun j : Fin (rF - 1) ↦
          B_I (Fin.castLE (Nat.sub_le_sub_right (le_trans hrF (min_le_right k rI)) 1) j))))
    {D : Fin lam → Matrix (Fin rF) (Fin rF) F} (hD : ∀ ℓ : Fin lam, IsUnit (D ℓ))
    (hDA : ∀ ℓ : Fin lam,
      vandermondeParity (A ℓ) rF = D ℓ * vandermondeParity (A ⟨0, Nat.le_of_lt hlam⟩) rF) :
    (doublyExtConvertibleCode (Nat.le_of_lt hlam) hrF1 (le_trans hrF (min_le_right k rI))
      hA0B D).accessCost = optimalAccessCost k rI rF lam := by
  classical
  exact (isAccessOptimal_doublyExtConvertibleCode hk hrF1 hrF hlam hA0B hABF hD hDA).accessCost_eq

end DoublyExtGeneralCase

/-! ### 3. Corollary 2 `r^F = 1` counterexample, repaired Corollary 2, and finite-field existence -/

section CorollaryTwoAndExistence

/-- **Corollary 2 `r^F = 1` counterexample over `GaloisField 2 2`**: at `k = 2`, `r^I = 2`,
`r^F = 1`, `λ = 2` over `𝔽_4 = GaloisField 2 2`, for every multiplicative generator `γ` of
`(GaloisField 2 2)ˣ`, `primitiveLocusA γ 2 2` fails to be injective since `γ ^ 3 = 1 = γ ^ 0`. -/
theorem not_injective_primitiveLocusA_galoisField_two_two (γ : (GaloisField 2 2)ˣ)
    (hγ : ∀ u : (GaloisField 2 2)ˣ, u ∈ Subgroup.zpowers γ) :
    ¬ Function.Injective (fun p : Fin 2 × Fin 2 ↦ primitiveLocusA γ 2 2 p.1 p.2) := by
  classical
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  have hcard : Fintype.card (GaloisField 2 2) = 4 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 2 two_ne_zero]; norm_num
  have hord : orderOf γ = 3 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hγ, Nat.card_eq_fintype_card, Fintype.card_units,
      hcard]
  have hpow3 : (γ : GaloisField 2 2) ^ 3 = 1 := by
    have h1 : γ ^ 3 = 1 := hord ▸ pow_orderOf_eq_one γ
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using congrArg Units.val h1
  intro hinj
  have heq : (fun p : Fin 2 × Fin 2 ↦ primitiveLocusA γ 2 2 p.1 p.2) (1, 1) =
      (fun p : Fin 2 × Fin 2 ↦ primitiveLocusA γ 2 2 p.1 p.2) (0, 0) := by
    simp [primitiveLocusA_apply, hpow3]
  exact absurd (hinj heq) (by decide)

/-- Non-vacuity check accompanying `not_injective_primitiveLocusA_galoisField_two_two`. -/
theorem card_galoisField_two_two_and_exists_generator :
    Nat.card (GaloisField 2 2) = 4 ∧
      max (2 + 2) (2 * 2 + 1) - 1 = Nat.card (GaloisField 2 2) ∧
      ∃ γ : (GaloisField 2 2)ˣ, ∀ u : (GaloisField 2 2)ˣ, u ∈ Subgroup.zpowers γ := by
  have hcard : Nat.card (GaloisField 2 2) = 4 := by
    rw [GaloisField.card 2 2 two_ne_zero]; norm_num
  exact ⟨hcard, by omega, IsCyclic.exists_generator⟩

/-- **Repaired primitive-element doubly-extended MDS convertible code (`2 ≤ rF`)**. -/
theorem isAccessOptimal_doublyExtConvertibleCode_primitive {F : Type*}
    [Field F] [Fintype F] [DecidableEq F]
    {k rI rF lam : ℕ} (hk : 1 ≤ k) (hrF2 : 2 ≤ rF) (hrF : rF ≤ min k rI) (hlam : 2 ≤ lam)
    (hcard : max (k + rI) (lam * k + rF) - 1 ≤ Fintype.card F)
    {γ : Fˣ} (hγ : ∀ u : Fˣ, u ∈ Subgroup.zpowers γ)
    {B_I : Fin (rI - 1) → F} (hBI_inj : Function.Injective B_I)
    (hBI_ext : ∀ j : Fin (rF - 1),
      B_I (Fin.castLE (Nat.sub_le_sub_right (le_trans hrF (min_le_right k rI)) 1) j) =
        primitiveLocusBF γ k (rF - 1) lam j)
    (hBI_disj : ∀ (i : Fin k) (j : Fin (rI - 1)),
      primitiveLocusA γ k lam ⟨0, Nat.le_of_lt hlam⟩ i ≠ B_I j) :
    (doublyExtConvertibleCode (Nat.le_of_lt hlam) (by omega : 1 ≤ rF)
      (le_trans hrF (min_le_right k rI))
      (injective_sumElim_primitiveLocusA_ext (by omega : 1 ≤ rF - 1) hlam
        (by have := le_max_right (k + rI) (lam * k + rF); omega) hγ hBI_inj hBI_disj)
      (primitiveDiagD γ k rF lam)).IsAccessOptimal := by
  have hABF : Function.Injective (Sum.elim (fun p : Fin lam × Fin k ↦ primitiveLocusA γ k lam
      p.1 p.2) (fun j : Fin (rF - 1) ↦ B_I (Fin.castLE (Nat.sub_le_sub_right
      (le_trans hrF (min_le_right k rI)) 1) j))) := by
    rw [show (fun j : Fin (rF - 1) ↦ B_I (Fin.castLE (Nat.sub_le_sub_right (le_trans hrF
        (min_le_right k rI)) 1) j)) = primitiveLocusBF γ k (rF - 1) lam from funext hBI_ext]
    exact injective_sumElim_primitiveLocusA_primitiveLocusBF hγ (by omega : 1 ≤ rF - 1)
      (by have := le_max_right (k + rI) (lam * k + rF); omega)
  exact isAccessOptimal_doublyExtConvertibleCode hk (by omega : 1 ≤ rF) hrF hlam _ hABF
    (isUnit_primitiveDiagD γ k rF lam) (vandermondeParity_primitiveLocusA_eq γ (Nat.le_of_lt hlam))

private def sumInlRangeEquiv (α β : Type*) : α ≃ Set.range (Sum.inl : α → α ⊕ β) :=
  Equiv.ofInjective Sum.inl Sum.inl_injective

private def sumInlComplEquiv (α β : Type*) : β ≃ ↥((Set.range (Sum.inl : α → α ⊕ β))ᶜ) where
  toFun j := ⟨Sum.inr j, by rintro ⟨_, h⟩; cases h⟩
  invFun x := match x with | ⟨Sum.inl i, h⟩ => False.elim (h ⟨i, rfl⟩) | ⟨Sum.inr j, _⟩ => j
  left_inv _ := rfl
  right_inv := fun ⟨u, hu⟩ ↦ by
    rcases u with i | j
    · exact (hu ⟨i, rfl⟩).elim
    · rfl

/-- Existence of a parity-reading access-optimal `(k + rI, k; lam * k + rF, lam * k)` MDS
convertible code whenever `max (k + rI) (lam * k + rF) - 1 ≤ Fintype.card F` (`1 ≤ k`,
`rF ≤ min k rI`, `2 ≤ lam`). -/
theorem exists_isAccessOptimal_parityRead_of_max_sub_one_le_card {F : Type*}
    [Field F] [Fintype F] [DecidableEq F] {k rI rF lam : ℕ}
    (hk : 1 ≤ k) (hrF : rF ≤ min k rI) (hlam : 2 ≤ lam)
    (hcard : max (k + rI) (lam * k + rF) - 1 ≤ Fintype.card F) :
    ∃ C : ConvertibleCode F k rI rF lam,
      C.IsAccessOptimal ∧ ∀ (ℓ : Fin lam) u, u ∈ C.readSet ℓ → ∃ j : Fin rI, u = Sum.inr j := by
  have hk_rI : k + rI ≤ Fintype.card F + 1 := by
    have h1 := (Nat.sub_le_sub_right (le_max_left (k + rI) (lam * k + rF)) 1).trans hcard; omega
  by_cases hrF0 : rF = 0
  · subst hrF0
    obtain ⟨C₀, hdim₀, hmds₀⟩ :=
      exists_isMDS_fin_of_le_card_add_one hk (by omega : k ≤ k + rI) hk_rI
    let C : ConvertibleCode F k rI 0 lam :=
      { initCode := TauCeti.reindex C₀ finSumFinEquiv, finalCode := ⊤,
        readSet := fun _ ↦ ∅, reconstruct := fun _ ↦ Fin.elim0 }
    have _ : Nonempty ((Fin lam × Fin k) ⊕ Fin 0) := ⟨Sum.inl (⟨0, by omega⟩, ⟨0, hk⟩)⟩
    have hMDS : C.IsMDSConvertible := by
      rw [ConvertibleCode.isMDSConvertible_def]
      refine ⟨hlam, (finrank_reindex C₀ _).trans hdim₀, (isMDS_reindex_iff C₀ _).mpr hmds₀,
        ?_, isMDS_top, fun _ ↦ Submodule.mem_top⟩
      change Module.finrank F (⊤ : LinearCode F ((Fin lam × Fin k) ⊕ Fin 0)) = lam * k
      rw [finrank_top, Module.finrank_fintype_fun_eq_card]; simp
    exact ⟨C, (ConvertibleCode.isAccessOptimal_def C).mpr ⟨hMDS, Nat.zero_le _, by simp [C]⟩,
      fun _ u hu ↦ by simp [C] at hu⟩
  · by_cases hrF1 : rF = 1
    · subst hrF1; have hrI1 : 1 ≤ rI := le_trans (by omega) (min_le_right k rI)
      obtain ⟨C₀, hdim₀, hmds₀⟩ :=
        exists_isMDS_fin_of_le_card_add_one hk (by omega : k ≤ k + rI) hk_rI
      let C₁ := TauCeti.reindex C₀ finSumFinEquiv
      have hdim₁ : Module.finrank F C₁ = k := (finrank_reindex C₀ _).trans hdim₀
      have hmds₁ : IsMDS C₁ := (isMDS_reindex_iff C₀ _).mpr hmds₀
      have hs : IsInformationSet C₁ (Set.range Sum.inl) :=
        (isMDS_iff_forall_isInformationSet hmds₁.ne_bot).mp hmds₁ _
          (by rw [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_fin, hdim₁])
      let P_I := (hs.generatorMatrix.submatrix id Subtype.val).submatrix
        (sumInlRangeEquiv (Fin k) (Fin rI)) (sumInlComplEquiv (Fin k) (Fin rI))
      have hP_I : P_I.IsSuperregular :=
        ((isMDS_iff_isSuperregular_of_isInformationSet hs).mp hmds₁).2.submatrix
          (sumInlRangeEquiv _ _).injective (sumInlComplEquiv _ _).injective
      refine ⟨singleParityConvertibleCode hrI1 lam P_I,
        (isPerSymbolAccessOptimal_singleParityConvertibleCode hk hrI1 hlam hP_I).isAccessOptimal,
        fun _ u hu ↦ by rw [singleParityConvertibleCode_readSet] at hu; aesop⟩
    · have hrF2 : 2 ≤ rF := by omega
      have hrF_rI : rF ≤ rI := le_trans hrF (min_le_right k rI)
      have hlam1 : 1 ≤ lam := Nat.le_of_lt hlam
      obtain ⟨γ, hγ_mem⟩ := IsCyclic.exists_generator (α := Fˣ)
      let A₀ := primitiveLocusA γ k lam ⟨0, hlam1⟩
      let B_F := primitiveLocusBF γ k (rF - 1) lam
      have hA₀_BF_inj : Function.Injective (Sum.elim A₀ B_F) := injective_sumElim_first hlam1
        (injective_sumElim_primitiveLocusA_primitiveLocusBF hγ_mem (by omega : 1 ≤ rF - 1)
          (by have := le_max_right (k + rI) (lam * k + rF); omega))
      let used := Finset.univ.image (Sum.elim A₀ B_F)
      have hused_card : used.card = k + (rF - 1) := by
        rw [Finset.card_image_of_injective _ hA₀_BF_inj, Finset.card_univ, Fintype.card_sum,
          Fintype.card_fin, Fintype.card_fin]
      have hpool_card : (rI - 1) - (rF - 1) ≤ (Finset.univ \ used).card := by
        have hsdiff := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ used)
        rw [Finset.card_univ, hused_card] at hsdiff; omega
      obtain ⟨E, hE_sub, hE_card⟩ := Finset.exists_subset_card_eq hpool_card
      let eE : Fin ((rI - 1) - (rF - 1)) ≃ E :=
        Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hE_card])
      let B_I : Fin (rI - 1) → F := fun j ↦
        if hj : j.1 < rF - 1 then B_F ⟨j.1, hj⟩ else (eE ⟨j.1 - (rF - 1), by omega⟩).1
      have hBI_not_used : ∀ {j : Fin (rI - 1)}, ¬ j.1 < rF - 1 → B_I j ∉ used :=
        fun {j} hj ↦ (Finset.mem_sdiff.mp (hE_sub (by simp [B_I, hj]))).2
      have hBI_inj : Function.Injective B_I := fun j₁ j₂ h12 ↦ by
        by_cases h1 : j₁.1 < rF - 1 <;> by_cases h2 : j₂.1 < rF - 1
        · simp only [B_I, h1, h2, ↓reduceDIte] at h12
          exact Fin.ext (by simpa using congrArg Fin.val ((hA₀_BF_inj.comp Sum.inr_injective) h12))
        · exact False.elim <| hBI_not_used h2 <| by
            rw [← h12]; simp only [B_I, h1, ↓reduceDIte]
            exact Finset.mem_image.mpr ⟨Sum.inr ⟨j₁.1, h1⟩, Finset.mem_univ _, rfl⟩
        · exact False.elim <| hBI_not_used h1 <| by
            rw [h12]; simp only [B_I, h2, ↓reduceDIte]
            exact Finset.mem_image.mpr ⟨Sum.inr ⟨j₂.1, h2⟩, Finset.mem_univ _, rfl⟩
        · simp only [B_I, h1, h2, ↓reduceDIte] at h12
          have hval := congrArg Fin.val (eE.injective (Subtype.ext h12)); dsimp at hval
          exact Fin.ext (by omega)
      have hBI_disj : ∀ (i : Fin k) (j : Fin (rI - 1)), A₀ i ≠ B_I j := fun i j hij ↦ by
        by_cases hj : j.1 < rF - 1
        · simp only [B_I, hj, ↓reduceDIte] at hij
          cases hA₀_BF_inj (show Sum.elim A₀ B_F (Sum.inl i) = Sum.elim A₀ B_F (Sum.inr ⟨j.1, hj⟩)
            from hij)
        · exact hBI_not_used hj (hij ▸ Finset.mem_image.mpr ⟨Sum.inl i, Finset.mem_univ _, rfl⟩)
      refine ⟨_, isAccessOptimal_doublyExtConvertibleCode_primitive hk hrF2 hrF hlam hcard hγ_mem
        hBI_inj (fun j ↦ by simp only [B_I, Fin.val_castLE, j.2, ↓reduceDIte]; rfl) hBI_disj,
        fun ℓ u hu ↦ ?_⟩
      rw [doublyExtConvertibleCode_readSet, Finset.mem_image] at hu
      obtain ⟨j, -, rfl⟩ := hu; exact ⟨doublyExtReadIdx (by omega) hrF_rI j, rfl⟩

/-- **Unconditional existence of access-optimal MDS convertible codes
(`q ≥ max{k+rI, λk+rF}-1`)**: over any finite field `F` satisfying
`max (k + rI) (lam * k + rF) - 1 ≤ Fintype.card F` with `1 ≤ k`, `rF ≤ min k rI`, and
`2 ≤ lam`, there exists an access-optimal `(k + rI, k; lam * k + rF, lam * k)` MDS convertible
code over `F`. -/
theorem exists_isAccessOptimal_of_max_sub_one_le_card {F : Type*}
    [Field F] [Fintype F] [DecidableEq F] {k rI rF lam : ℕ}
    (hk : 1 ≤ k) (hrF : rF ≤ min k rI) (hlam : 2 ≤ lam)
    (hcard : max (k + rI) (lam * k + rF) - 1 ≤ Fintype.card F) :
    ∃ C : ConvertibleCode F k rI rF lam, C.IsAccessOptimal :=
  let ⟨C, hAO, _⟩ := exists_isAccessOptimal_parityRead_of_max_sub_one_le_card hk hrF hlam hcard
  ⟨C, hAO⟩

end CorollaryTwoAndExistence

end Papers.arxiv_2508_06219
