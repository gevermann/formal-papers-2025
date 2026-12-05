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

public import PaperLib.InformationTheory.Coding.ReedSolomon
public import Papers.arxiv_2508_06219.BlockReconstructible

import TauCeti.InformationTheory.Coding.GeneratorParityCheck

/-!
# Modified Polynomial-Based Access-Optimal MDS Convertible Codes and Kong's Merging Map

This module formalizes Section IV.A and Section IV.C of Vinayak Ramkumar, Xiangliang Kong,
G. Yeswanth Sai, Myna Vajha, and M. Nikhil Krishnan, *On MDS Convertible Codes in the Merge Regime*
(`arXiv:2508.06219`), constructing access-optimal scalar MDS convertible codes in the merge regime
for all parameters `rF ≤ min k rI` via Vandermonde parity-check matrices and establishing their
duality bridge to Kong's polynomial-merging isomorphism:

1. **Vandermonde parity-check presentations and invertibility (`vandermondeParity_sumElim`,
   `checkedBy_grsVandermonde_eq_grsCode`, `isUnit_vandermondeParity`,
   `isUnit_of_vandermondeParity_eq_mul`)**: column-block concatenation and diagonal scaling of
   `vandermondeParity`, Euclidean-dual identification of `(grsVandermonde α v r).checkedBy` with a
   Generalized Reed–Solomon code, invertibility of square Vandermonde parity matrices on injective
   loci, and automatic invertibility of row-transition matrices `D` satisfying
   `vandermondeParity A r = D * vandermondeParity A₀ r` for `r ≤ k`.
2. **Equal-redundancy Vandermonde parity-check construction (`polyEqRedundancyConvertibleCode`,
   `isAccessOptimal_polyEqRedundancyConvertibleCode`)**: parity-only conversion scheme reading all
   `r` parity symbols of each of the `lam` initial codewords and reconstructing the merged parity
   vector via `∑ ℓ, ((vandermondeParity B r)⁻¹ * D ℓ * vandermondeParity B r) *ᵥ c_inr ℓ`, achieving
   access optimality for `1 ≤ k`, `r ≤ k`, and `2 ≤ lam`.
3. **Banded Toeplitz polynomial elimination and general `r^F ≤ min{k, r^I}` construction
   (`polyElimPoly`, `polyElimScale`, `polyElimMatrix`,
   `polyElimMatrix_mul_vandermondeParity_apply`, `polyGeneralConvertibleCode`,
   `isAccessOptimal_polyGeneralConvertibleCode`)**: monic elimination polynomial
   `∏ j : Fin (rI - rF), (X - C (B_I ⟨rF + j.1, _⟩))`, unit column-scaling vector, and the `rF × rI`
   upper-banded Toeplitz matrix multiplying `vandermondeParity α rI` to `α j ^ u.1 * f(α j)`,
   eliminating the last `rI - rF` initial parity coordinates so that reading only the first `rF`
   initial parity symbols yields an access-optimal MDS convertible code.
4. **Explicit primitive-element construction and finite-field existence (`primitiveLocusA`,
   `primitiveLocusBF`, `primitiveDiagD`, `isAccessOptimal_polyGeneralConvertibleCode_primitive`,
   `exists_isAccessOptimal_of_max_le_card`, `zmodElevenConvertibleCode`,
   `isAccessOptimal_zmodElevenConvertibleCode`)**: explicit coset-like powers of a multiplicative
   generator `γ : Fˣ` together with `0` at the first parity node, unconditional existence of
   access-optimal `(k + rI, k; lam * k + rF, lam * k)` MDS convertible codes over every finite field
   satisfying `max (k + rI) (lam * k + rF) ≤ Fintype.card F`, and a concrete `(5, 2; 6, 4)` witness
   over `ZMod 11` with `rF = 2 < rI = 3`.
5. **Connection to Kong's polynomial-merging map (`kongTheta`, `kongEta`, `kongPolyMergeEquiv`,
   `kongPolyMergeEquiv_eval_A`, `kongPolyMergeEquiv_eval_B`, `kongRSGRSConvertibleCode`,
   `isAccessOptimal_kongRSGRSConvertibleCode`)**: explicit `F`-linear isomorphism
   `(Fin lam → Polynomial.degreeLT F k) ≃ₗ[F] Polynomial.degreeLT F (lam * k)` whose evaluation on
   `A` rescales `(f ℓ)(A₀ i)` by locus-determined barycentric nodal-weight ratios `kongTheta` and
   whose evaluation on `B` is an explicit `kongEta`-linear combination of `(f ℓ)(B i)`, inducing
   Kong's Reed–Solomon to Generalized Reed–Solomon access-optimal convertible code.

## Main declarations

* `Papers.arxiv_2508_06219.vandermondeParity_sumElim`,
  `Papers.arxiv_2508_06219.vandermondeParity_eq_grsVandermonde_one`,
  `Papers.arxiv_2508_06219.vandermondeParity_mul_diagonal_eq_grsVandermonde`,
  `Papers.arxiv_2508_06219.checkedBy_grsVandermonde_eq_grsCode`,
  `Papers.arxiv_2508_06219.isUnit_vandermondeParity`,
  `Papers.arxiv_2508_06219.isUnit_of_vandermondeParity_eq_mul`.
* `Papers.arxiv_2508_06219.polyEqRedundancyConvertibleCode`,
  `Papers.arxiv_2508_06219.isAccessOptimal_polyEqRedundancyConvertibleCode`,
  `Papers.arxiv_2508_06219.polyEqRedundancyConvertibleCode_accessCost_eq_optimalAccessCost`.
* `Papers.arxiv_2508_06219.polyElimPoly`, `Papers.arxiv_2508_06219.polyElimScale`,
  `Papers.arxiv_2508_06219.polyElimMatrix`,
  `Papers.arxiv_2508_06219.polyElimMatrix_mul_vandermondeParity_apply`,
  `Papers.arxiv_2508_06219.polyGeneralConvertibleCode`,
  `Papers.arxiv_2508_06219.isAccessOptimal_polyGeneralConvertibleCode`,
  `Papers.arxiv_2508_06219.polyGeneralConvertibleCode_accessCost_eq_optimalAccessCost`.
* `Papers.arxiv_2508_06219.primitiveLocusA`, `Papers.arxiv_2508_06219.primitiveLocusBF`,
  `Papers.arxiv_2508_06219.primitiveDiagD`,
  `Papers.arxiv_2508_06219.isAccessOptimal_polyGeneralConvertibleCode_primitive`,
  `Papers.arxiv_2508_06219.exists_isAccessOptimal_of_max_le_card`,
  `Papers.arxiv_2508_06219.zmodElevenConvertibleCode`,
  `Papers.arxiv_2508_06219.isAccessOptimal_zmodElevenConvertibleCode`,
  `Papers.arxiv_2508_06219.exists_isAccessOptimal_zmod_eleven`.
* `Papers.arxiv_2508_06219.kongTheta`, `Papers.arxiv_2508_06219.kongEta`,
  `Papers.arxiv_2508_06219.kongPolyMergeEquiv`,
  `Papers.arxiv_2508_06219.kongPolyMergeEquiv_eval_A`,
  `Papers.arxiv_2508_06219.kongPolyMergeEquiv_eval_B`,
  `Papers.arxiv_2508_06219.kongRSGRSConvertibleCode`,
  `Papers.arxiv_2508_06219.isAccessOptimal_kongRSGRSConvertibleCode`.

## Source correspondence

* `journal.tex`:
  * Section IV.A (`\label{constr3}`, `journal.tex:667–907`):
    `polyEqRedundancyConvertibleCode`, `isAccessOptimal_polyEqRedundancyConvertibleCode`,
    `polyElimPoly`, `polyElimScale`, `polyElimMatrix`,
    `polyElimMatrix_mul_vandermondeParity_apply`, `polyGeneralConvertibleCode`,
    `isAccessOptimal_polyGeneralConvertibleCode`, `primitiveLocusA`, `primitiveLocusBF`,
    `primitiveDiagD`, `isAccessOptimal_polyGeneralConvertibleCode_primitive`,
    `exists_isAccessOptimal_of_max_le_card`, `zmodElevenConvertibleCode`,
    `isAccessOptimal_zmodElevenConvertibleCode`.
  * Section IV.C (`journal.tex:1123–1151`): `kongTheta`, `kongEta`, `kongPolyMergeEquiv`,
    `kongPolyMergeEquiv_eval_A`, `kongPolyMergeEquiv_eval_B`, `kongRSGRSConvertibleCode`,
    `isAccessOptimal_kongRSGRSConvertibleCode`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_06219

open TauCeti Coding Polynomial
open scoped Matrix

/-! ### 1. Vandermonde parity-check presentations, GRS duality, and invertibility -/

section VandermondePresentations

/-- Restricting an injective combined locus `Sum.elim (fun p : Fin lam × Fin k ↦ A p.1 p.2) B` to
its first block `A ⟨0, hlam⟩` preserves injectivity of `Sum.elim (A ⟨0, hlam⟩) B`. -/
theorem injective_sumElim_first {α : Type*} {k r lam : ℕ} (hlam : 1 ≤ lam)
    {A : Fin lam → Fin k → α} {B : Fin r → α}
    (hAB : Function.Injective (Sum.elim (fun p : Fin lam × Fin k ↦ A p.1 p.2) B)) :
    Function.Injective (Sum.elim (A ⟨0, hlam⟩) B) := by
  have hcomp : Sum.elim (A ⟨0, hlam⟩) B =
      Sum.elim (fun p : Fin lam × Fin k ↦ A p.1 p.2) B ∘
        Sum.map (fun i : Fin k ↦ (⟨0, hlam⟩, i)) id := by ext (i | j) <;> rfl
  rw [hcomp]
  exact hAB.comp (Sum.map_injective.mpr ⟨fun _ _ h ↦ (Prod.mk.inj h).2, Function.injective_id⟩)

variable {F : Type*}

/-- Horizontal concatenation `Matrix.fromCols (vandermondeParity α₁ r) (vandermondeParity α₂ r)`
agrees with `vandermondeParity (Sum.elim α₁ α₂) r`. -/
theorem vandermondeParity_sumElim [Semiring F] {ι₁ ι₂ : Type*}
    (α₁ : ι₁ → F) (α₂ : ι₂ → F) (r : ℕ) :
    Matrix.fromCols (vandermondeParity α₁ r) (vandermondeParity α₂ r) =
      vandermondeParity (Sum.elim α₁ α₂) r := by
  ext u (i | j) <;> simp

/-- With trivial unit multipliers `1`, `grsVandermonde α 1 r` agrees with
`vandermondeParity α r`. -/
theorem vandermondeParity_eq_grsVandermonde_one [Field F] {ι : Type*} (α : ι → F) (r : ℕ) :
    vandermondeParity α r = grsVandermonde α 1 r := by
  ext u i; simp

/-- Right-multiplying `vandermondeParity α r` by a unit diagonal matrix yields the weighted
Vandermonde matrix `grsVandermonde α v r`. -/
theorem vandermondeParity_mul_diagonal_eq_grsVandermonde [Field F] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (α : ι → F) (v : ι → Fˣ) (r : ℕ) :
    vandermondeParity α r * Matrix.diagonal (fun i ↦ (v i : F)) = grsVandermonde α v r := by
  ext u i; simp [Matrix.mul_diagonal, mul_comm]

/-- By Euclidean duality of Generalized Reed–Solomon codes, the code checked by
`grsVandermonde α v r` for injective `α : ι → F` and `r ≤ Fintype.card ι` is
`grsCode α (grsDualMultiplier hα v) (Fintype.card ι - r)`. -/
theorem checkedBy_grsVandermonde_eq_grsCode [Field F] {ι : Type*} [Fintype ι]
    {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ) {r : ℕ} (hr : r ≤ Fintype.card ι) :
    (grsVandermonde α v r).checkedBy =
      grsCode α (grsDualMultiplier hα v) (Fintype.card ι - r) := by
  rw [Matrix.checkedBy_eq_euclideanDual_generatedBy, generatedBy_grsVandermonde,
    euclideanDual_grsCode hα v hr]

private lemma checkedBy_grsVandermonde_grsNodalUnit [Field F] {ι : Type*} [Fintype ι]
    {α : ι → F} (hα : Function.Injective α) {k r : ℕ} (hcard : Fintype.card ι = k + r) :
    (grsVandermonde α (grsNodalUnit hα) r).checkedBy = reedSolomonCode α k := by
  have hk : k ≤ Fintype.card ι := by omega
  have hsub : Fintype.card ι - k = r := by omega
  rw [Matrix.checkedBy_eq_euclideanDual_generatedBy, generatedBy_grsVandermonde, ← hsub,
    ← euclideanDual_reedSolomonCode hα hk, Submodule.euclideanDual_euclideanDual]

private lemma finrank_checkedBy_vandermonde [Field F] {ι : Type*} [Fintype ι]
    {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ) {k r : ℕ}
    (hcard : Fintype.card ι = k + r) :
    Module.finrank F (grsVandermonde α v r).checkedBy = k := by
  have hr : r ≤ Fintype.card ι := by omega
  have hsub : Fintype.card ι - r = k := by omega
  rw [checkedBy_grsVandermonde_eq_grsCode hα v hr, hsub, finrank_grsCode hα _ (by omega)]

private lemma isMDS_checkedBy_vandermonde [Field F] [DecidableEq F] {ι : Type*} [Fintype ι]
    {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ) {k r : ℕ}
    (hk1 : 1 ≤ k) (hcard : Fintype.card ι = k + r) :
    IsMDS (grsVandermonde α v r).checkedBy := by
  have hr : r ≤ Fintype.card ι := by omega
  have hsub : Fintype.card ι - r = k := by omega
  rw [checkedBy_grsVandermonde_eq_grsCode hα v hr, hsub]
  exact isMDS_grsCode hα _ hk1 (by omega)

/-- A square Vandermonde parity matrix `vandermondeParity B r : Matrix (Fin r) (Fin r) F` over a
field is invertible whenever `B : Fin r → F` is injective. -/
theorem isUnit_vandermondeParity [Field F] {r : ℕ} {B : Fin r → F} (hB : Function.Injective B) :
    IsUnit (vandermondeParity B r) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨w, hw0, hvec⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  have hli : LinearIndependent F (vandermondeParity B r).row := by
    rw [vandermondeParity_eq_grsVandermonde_one]
    exact linearIndependent_row_grsVandermonde hB 1 (by simp)
  rw [Matrix.vecMul_eq_sum] at hvec
  have hsum : ∑ i : Fin r, w i • (vandermondeParity B r).row i = 0 := by
    simpa [Matrix.row_apply'] using hvec
  exact hw0 (funext fun i ↦ Fintype.linearIndependent_iff.mp hli w hsum i)

/-- Any square matrix `D : Matrix (Fin r) (Fin r) F` satisfying
`vandermondeParity A r = D * vandermondeParity A₀ r` for an injective locus `A : Fin k → F` with
`r ≤ k` is automatically invertible. -/
theorem isUnit_of_vandermondeParity_eq_mul [Field F] {k r : ℕ} (hr : r ≤ k)
    {A A₀ : Fin k → F} (hA : Function.Injective A) {D : Matrix (Fin r) (Fin r) F}
    (hDA : vandermondeParity A r = D * vandermondeParity A₀ r) :
    IsUnit D := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨w, hw0, hvec⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  have hli : LinearIndependent F (vandermondeParity A r).row := by
    rw [vandermondeParity_eq_grsVandermonde_one]
    exact linearIndependent_row_grsVandermonde hA 1 (by simpa using hr)
  have hwA : w ᵥ* vandermondeParity A r = 0 := by
    rw [hDA, ← Matrix.vecMul_vecMul, hvec, Matrix.zero_vecMul]
  rw [Matrix.vecMul_eq_sum] at hwA
  have hsum : ∑ i : Fin r, w i • (vandermondeParity A r).row i = 0 := by
    simpa [Matrix.row_apply'] using hwA
  exact hw0 (funext fun i ↦ Fintype.linearIndependent_iff.mp hli w hsum i)

end VandermondePresentations

/-! ### 2. Equal-redundancy Vandermonde parity-check construction (`r^F = r^I = r`) -/

section EqualRedundancy

variable {F : Type*} [Field F]

/-- The **equal-redundancy Vandermonde parity-check convertible code**: initial code checked by
`[V_{A_0, r} | V_{B, r}]`, final code checked by `[V_{A_0, r} ... V_{A_{lam - 1}, r} | V_{B, r}]`,
reading all `r` parity symbols `Finset.univ.image Sum.inr` from each of the `lam` initial codewords
and reconstructing the merged parity vector via
`∑ ℓ, ((vandermondeParity B r)⁻¹ * D ℓ * vandermondeParity B r) *ᵥ c_inr ℓ`. -/
def polyEqRedundancyConvertibleCode {k r lam : ℕ} (hlam : 1 ≤ lam)
    (A : Fin lam → Fin k → F) (B : Fin r → F) (D : Fin lam → Matrix (Fin r) (Fin r) F) :
    ConvertibleCode F k r r lam where
  initCode :=
    (Matrix.fromCols (vandermondeParity (A ⟨0, hlam⟩) r) (vandermondeParity B r)).checkedBy
  finalCode :=
    (Matrix.fromCols (vandermondeParity (fun p : Fin lam × Fin k ↦ A p.1 p.2) r)
      (vandermondeParity B r)).checkedBy
  readSet := fun _ ↦ Finset.univ.image Sum.inr
  reconstruct := fun rVec ↦
    ∑ ℓ : Fin lam, ((vandermondeParity B r)⁻¹ * D ℓ * vandermondeParity B r) *ᵥ
      fun j : Fin r ↦ rVec ℓ ⟨Sum.inr j, Finset.mem_image_of_mem Sum.inr (Finset.mem_univ j)⟩

@[simp, grind =]
theorem polyEqRedundancyConvertibleCode_initCode {k r lam : ℕ} (hlam : 1 ≤ lam)
    (A : Fin lam → Fin k → F) (B : Fin r → F) (D : Fin lam → Matrix (Fin r) (Fin r) F) :
    (polyEqRedundancyConvertibleCode hlam A B D).initCode =
      (Matrix.fromCols (vandermondeParity (A ⟨0, hlam⟩) r) (vandermondeParity B r)).checkedBy := by
  rfl

@[simp, grind =]
theorem polyEqRedundancyConvertibleCode_finalCode {k r lam : ℕ} (hlam : 1 ≤ lam)
    (A : Fin lam → Fin k → F) (B : Fin r → F) (D : Fin lam → Matrix (Fin r) (Fin r) F) :
    (polyEqRedundancyConvertibleCode hlam A B D).finalCode =
      (Matrix.fromCols (vandermondeParity (fun p : Fin lam × Fin k ↦ A p.1 p.2) r)
        (vandermondeParity B r)).checkedBy := by rfl

@[simp, grind =]
theorem polyEqRedundancyConvertibleCode_readSet {k r lam : ℕ} (hlam : 1 ≤ lam)
    (A : Fin lam → Fin k → F) (B : Fin r → F) (D : Fin lam → Matrix (Fin r) (Fin r) F)
    (ℓ : Fin lam) :
    (polyEqRedundancyConvertibleCode hlam A B D).readSet ℓ = Finset.univ.image Sum.inr := by rfl

@[simp, grind =]
theorem polyEqRedundancyConvertibleCode_readAccessCost {k r lam : ℕ} (hlam : 1 ≤ lam)
    (A : Fin lam → Fin k → F) (B : Fin r → F) (D : Fin lam → Matrix (Fin r) (Fin r) F) :
    (polyEqRedundancyConvertibleCode hlam A B D).readAccessCost = lam * r := by
  refine (polyEqRedundancyConvertibleCode hlam A B D).readAccessCost_eq_mul_of_card_eq fun _ ↦ ?_
  rw [polyEqRedundancyConvertibleCode_readSet,
    Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]

@[simp, grind =]
theorem polyEqRedundancyConvertibleCode_accessCost {k r lam : ℕ} (hlam : 1 ≤ lam)
    (A : Fin lam → Fin k → F) (B : Fin r → F) (D : Fin lam → Matrix (Fin r) (Fin r) F) :
    (polyEqRedundancyConvertibleCode hlam A B D).accessCost = lam * r + r := by
  rw [ConvertibleCode.accessCost_def, polyEqRedundancyConvertibleCode_readAccessCost]

private lemma vandermonde_merge_parity_eq_zero {k r lam : ℕ} (hlam : 1 ≤ lam)
    {A : Fin lam → Fin k → F} {B : Fin r → F} {D : Fin lam → Matrix (Fin r) (Fin r) F}
    (hB : Function.Injective B) (hD : ∀ ℓ : Fin lam, IsUnit (D ℓ))
    (hDA : ∀ ℓ : Fin lam, vandermondeParity (A ℓ) r = D ℓ * vandermondeParity (A ⟨0, hlam⟩) r)
    {x_inl : Fin lam → Fin k → F} {x_inr : Fin lam → Fin r → F}
    (hcheck : ∀ ℓ : Fin lam,
      vandermondeParity (A ⟨0, hlam⟩) r *ᵥ x_inl ℓ + vandermondeParity B r *ᵥ x_inr ℓ = 0) :
    Matrix.fromCols (vandermondeParity (fun p : Fin lam × Fin k ↦ A p.1 p.2) r)
        (vandermondeParity B r) *ᵥ
      Sum.elim (fun p : Fin lam × Fin k ↦ x_inl p.1 p.2)
        (∑ ℓ : Fin lam, ((vandermondeParity B r)⁻¹ * D ℓ * vandermondeParity B r) *ᵥ x_inr ℓ) =
      0 := by
  set HB := vandermondeParity B r
  have hHB_mul_inv : HB * HB⁻¹ = 1 :=
    Matrix.mul_nonsing_inv HB ((Matrix.isUnit_iff_isUnit_det HB).mp (isUnit_vandermondeParity hB))
  rw [Matrix.fromCols_mulVec]
  have hinl_eq :
      vandermondeParity (fun p : Fin lam × Fin k ↦ A p.1 p.2) r *ᵥ
          (Sum.elim (fun p : Fin lam × Fin k ↦ x_inl p.1 p.2)
            (∑ ℓ : Fin lam, (HB⁻¹ * D ℓ * HB) *ᵥ x_inr ℓ) ∘ Sum.inl) =
        ∑ ℓ : Fin lam, vandermondeParity (A ℓ) r *ᵥ x_inl ℓ := by
    ext u
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Function.comp_apply,
      Sum.elim_inl, Finset.sum_apply, vandermondeParity_apply]
  have hinr_eq :
      HB *ᵥ (Sum.elim (fun p : Fin lam × Fin k ↦ x_inl p.1 p.2)
          (∑ ℓ : Fin lam, (HB⁻¹ * D ℓ * HB) *ᵥ x_inr ℓ) ∘ Sum.inr) =
        ∑ ℓ : Fin lam, D ℓ *ᵥ (HB *ᵥ x_inr ℓ) := by
    change HB *ᵥ (∑ ℓ : Fin lam, (HB⁻¹ * D ℓ * HB) *ᵥ x_inr ℓ) = _
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hHB_mul_inv,
      Matrix.one_mul, ← Matrix.mulVec_mulVec]
  rw [hinl_eq, hinr_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
  let U := (hD ℓ).unit
  have hU_val : (U : Matrix (Fin r) (Fin r) F) = D ℓ := (hD ℓ).unit_spec
  have hA0_eq : vandermondeParity (A ⟨0, hlam⟩) r =
      (↑U⁻¹ : Matrix (Fin r) (Fin r) F) * vandermondeParity (A ℓ) r := by
    rw [hDA ℓ, ← hU_val, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  have hℓ := congrArg (D ℓ *ᵥ ·) (hcheck ℓ)
  rw [Matrix.mulVec_add, Matrix.mulVec_zero, hA0_eq, Matrix.mulVec_mulVec, ← hU_val,
    ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul] at hℓ
  simpa only [hU_val] using hℓ

/-- **Access-optimality of the equal-redundancy Vandermonde parity-check convertible code**: for
`1 ≤ k`, `r ≤ k`, `2 ≤ lam`, pairwise disjoint evaluation loci `A : Fin lam → Fin k → F` and
`B : Fin r → F`, and invertible row-transition matrices `D : Fin lam → Matrix (Fin r) (Fin r) F`
satisfying `vandermondeParity (A ℓ) r = D ℓ * vandermondeParity (A ⟨0, _⟩) r`,
`polyEqRedundancyConvertibleCode` is an access-optimal `(k + r, k; lam * k + r, lam * k)` MDS
convertible code. -/
theorem isAccessOptimal_polyEqRedundancyConvertibleCode [DecidableEq F]
    {k r lam : ℕ} (hk : 1 ≤ k) (hr : r ≤ k) (hlam : 2 ≤ lam)
    {A : Fin lam → Fin k → F} {B : Fin r → F} {D : Fin lam → Matrix (Fin r) (Fin r) F}
    (hAB : Function.Injective (Sum.elim (fun p : Fin lam × Fin k ↦ A p.1 p.2) B))
    (hD : ∀ ℓ : Fin lam, IsUnit (D ℓ))
    (hDA : ∀ ℓ : Fin lam,
      vandermondeParity (A ℓ) r = D ℓ * vandermondeParity (A ⟨0, Nat.le_of_lt hlam⟩) r) :
    (polyEqRedundancyConvertibleCode (Nat.le_of_lt hlam) A B D).IsAccessOptimal := by
  set hlam1 : 1 ≤ lam := Nat.le_of_lt hlam
  have hB : Function.Injective B := hAB.comp Sum.inr_injective
  have hA0B : Function.Injective (Sum.elim (A ⟨0, hlam1⟩) B) := injective_sumElim_first hlam1 hAB
  have hHI : Matrix.fromCols (vandermondeParity (A ⟨0, hlam1⟩) r) (vandermondeParity B r) =
      grsVandermonde (Sum.elim (A ⟨0, hlam1⟩) B) 1 r :=
    (vandermondeParity_sumElim _ _ r).trans (vandermondeParity_eq_grsVandermonde_one _ r)
  have hHF :
      Matrix.fromCols (vandermondeParity (fun p : Fin lam × Fin k ↦ A p.1 p.2) r)
          (vandermondeParity B r) =
        grsVandermonde (Sum.elim (fun p : Fin lam × Fin k ↦ A p.1 p.2) B) 1 r :=
    (vandermondeParity_sumElim _ _ r).trans (vandermondeParity_eq_grsVandermonde_one _ r)
  have hcardI : Fintype.card (Fin k ⊕ Fin r) = k + r := by simp
  have hcardF : Fintype.card ((Fin lam × Fin k) ⊕ Fin r) = lam * k + r := by simp
  rw [ConvertibleCode.isAccessOptimal_def, ConvertibleCode.isMDSConvertible_def]
  refine ⟨⟨hlam, ?_, ?_, ?_, ?_, fun c ↦ ?_⟩, le_min hr le_rfl,
    polyEqRedundancyConvertibleCode_readAccessCost hlam1 A B D⟩
  · rw [polyEqRedundancyConvertibleCode_initCode, hHI]
    exact finrank_checkedBy_vandermonde hA0B 1 hcardI
  · rw [polyEqRedundancyConvertibleCode_initCode, hHI]
    exact isMDS_checkedBy_vandermonde hA0B 1 hk hcardI
  · rw [polyEqRedundancyConvertibleCode_finalCode, hHF]
    exact finrank_checkedBy_vandermonde hAB 1 hcardF
  · rw [polyEqRedundancyConvertibleCode_finalCode, hHF]
    exact isMDS_checkedBy_vandermonde hAB 1 (by nlinarith) hcardF
  · rw [polyEqRedundancyConvertibleCode_finalCode, Matrix.mem_checkedBy_iff,
      ConvertibleCode.mergedWord_def]
    change Matrix.fromCols (vandermondeParity (fun p : Fin lam × Fin k ↦ A p.1 p.2) r)
        (vandermondeParity B r) *ᵥ
      Sum.elim (fun p : Fin lam × Fin k ↦ (c p.1).1 (Sum.inl p.2))
        (∑ ℓ : Fin lam, ((vandermondeParity B r)⁻¹ * D ℓ * vandermondeParity B r) *ᵥ
          fun j : Fin r ↦ (c ℓ).1 (Sum.inr j)) = 0
    refine vandermonde_merge_parity_eq_zero hlam1 hB hD hDA
      (x_inl := fun ℓ i ↦ (c ℓ).1 (Sum.inl i)) (x_inr := fun ℓ j ↦ (c ℓ).1 (Sum.inr j)) fun ℓ ↦ ?_
    have hcℓ : (c ℓ).1 ∈
        (Matrix.fromCols (vandermondeParity (A ⟨0, hlam1⟩) r) (vandermondeParity B r)).checkedBy :=
      (c ℓ).2
    rwa [Matrix.mem_checkedBy_iff, Matrix.fromCols_mulVec] at hcℓ

/-- Under the hypotheses of `isAccessOptimal_polyEqRedundancyConvertibleCode`, the total disk
access cost of `polyEqRedundancyConvertibleCode` equals `optimalAccessCost k r r lam`. -/
theorem polyEqRedundancyConvertibleCode_accessCost_eq_optimalAccessCost
    {k r lam : ℕ} (hk : 1 ≤ k) (hr : r ≤ k) (hlam : 2 ≤ lam)
    {A : Fin lam → Fin k → F} {B : Fin r → F} {D : Fin lam → Matrix (Fin r) (Fin r) F}
    (hAB : Function.Injective (Sum.elim (fun p : Fin lam × Fin k ↦ A p.1 p.2) B))
    (hD : ∀ ℓ : Fin lam, IsUnit (D ℓ))
    (hDA : ∀ ℓ : Fin lam,
      vandermondeParity (A ℓ) r = D ℓ * vandermondeParity (A ⟨0, Nat.le_of_lt hlam⟩) r) :
    (polyEqRedundancyConvertibleCode (Nat.le_of_lt hlam) A B D).accessCost =
      optimalAccessCost k r r lam := by
  classical
  exact (isAccessOptimal_polyEqRedundancyConvertibleCode hk hr hlam hAB hD hDA).accessCost_eq

end EqualRedundancy

/-! ### 3. Banded Toeplitz polynomial elimination and general case `r^F ≤ min{k, r^I}` -/

section GeneralCase

variable {F : Type*} [Field F]

/-- The monic **parity-elimination polynomial**
`∏ j : Fin (rI - rF), (X - C (B_I ⟨rF + j.1, _⟩))` vanishing on the last `rI - rF` parity
evaluation nodes of `B_I` (and equal to `1` when `rF = rI`). -/
def polyElimPoly {rF rI : ℕ} (hrF : rF ≤ rI) (B_I : Fin rI → F) : F[X] :=
  ∏ j : Fin (rI - rF), (X - C (B_I ⟨rF + j.1, by omega⟩))

/-- Definitional unfolding of `TauCeti.polyElimPoly`. -/
theorem polyElimPoly_def {rF rI : ℕ} (hrF : rF ≤ rI) (B_I : Fin rI → F) :
    polyElimPoly hrF B_I = ∏ j : Fin (rI - rF), (X - C (B_I ⟨rF + j.1, by omega⟩)) := by rfl

@[simp, grind =]
theorem polyElimPoly_self {r : ℕ} (B_I : Fin r → F) :
    polyElimPoly (le_refl r) B_I = 1 := by
  rw [polyElimPoly_def]
  have _ : IsEmpty (Fin (r - r)) := by simp
  exact Finset.prod_of_isEmpty _

/-- `polyElimPoly hrF B_I` is monic for every `hrF : rF ≤ rI`. -/
theorem monic_polyElimPoly {rF rI : ℕ} (hrF : rF ≤ rI) (B_I : Fin rI → F) :
    (polyElimPoly hrF B_I).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _

/-- `polyElimPoly hrF B_I` has exact `natDegree` equal to `rI - rF`. -/
@[simp, grind =]
theorem natDegree_polyElimPoly {rF rI : ℕ} (hrF : rF ≤ rI) (B_I : Fin rI → F) :
    (polyElimPoly hrF B_I).natDegree = rI - rF := by
  rw [polyElimPoly_def, Polynomial.natDegree_prod_of_monic _ _
    fun _ _ ↦ Polynomial.monic_X_sub_C _]; simp

/-- Pointwise evaluation formula for `polyElimPoly hrF B_I`. -/
theorem eval_polyElimPoly {rF rI : ℕ} (hrF : rF ≤ rI) (B_I : Fin rI → F) (x : F) :
    (polyElimPoly hrF B_I).eval x = ∏ j : Fin (rI - rF), (x - B_I ⟨rF + j.1, by omega⟩) := by
  rw [polyElimPoly_def, Polynomial.eval_prod]
  exact Finset.prod_congr rfl fun _ _ ↦ by simp

/-- `polyElimPoly hrF B_I` vanishes at `B_I j` for every omitted parity index `rF ≤ j.1`. -/
theorem eval_polyElimPoly_eq_zero_of_le {rF rI : ℕ} (hrF : rF ≤ rI) (B_I : Fin rI → F)
    {j : Fin rI} (hj : rF ≤ j.1) :
    (polyElimPoly hrF B_I).eval (B_I j) = 0 := by
  rw [eval_polyElimPoly]
  refine Finset.prod_eq_zero (Finset.mem_univ (⟨j.1 - rF, by omega⟩ : Fin (rI - rF))) ?_
  have heq : (⟨rF + (j.1 - rF), by omega⟩ : Fin rI) = j := by ext; dsimp; omega
  rw [heq, sub_self]

/-- `polyElimPoly hrF B_I` is nonzero at any `x : F` distinct from the last `rI - rF` nodes of
`B_I`. -/
theorem eval_polyElimPoly_ne_zero {rF rI : ℕ} (hrF : rF ≤ rI) (B_I : Fin rI → F) {x : F}
    (hx : ∀ j : Fin (rI - rF), x ≠ B_I ⟨rF + j.1, by omega⟩) :
    (polyElimPoly hrF B_I).eval x ≠ 0 := by
  rw [eval_polyElimPoly]
  exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr (hx j)

/-- When `Sum.elim A₀ B_I` is injective, `polyElimPoly hrF B_I` does not vanish at `A₀ i`. -/
theorem eval_polyElimPoly_inl_ne_zero {k rF rI : ℕ} (hrF : rF ≤ rI)
    {A₀ : Fin k → F} {B_I : Fin rI → F} (hA₀B : Function.Injective (Sum.elim A₀ B_I))
    (i : Fin k) : (polyElimPoly hrF B_I).eval (A₀ i) ≠ 0 :=
  eval_polyElimPoly_ne_zero hrF B_I fun j heq ↦ by
    cases hA₀B (show Sum.elim A₀ B_I (Sum.inl i) = Sum.elim A₀ B_I (Sum.inr ⟨rF + j.1, by omega⟩)
      from heq)

/-- When `Sum.elim A₀ B_I` is injective, `polyElimPoly hrF B_I` does not vanish at `B_I j` for
`j.1 < rF`. -/
theorem eval_polyElimPoly_inr_ne_zero {k rF rI : ℕ} (hrF : rF ≤ rI)
    {A₀ : Fin k → F} {B_I : Fin rI → F} (hA₀B : Function.Injective (Sum.elim A₀ B_I))
    {j : Fin rI} (hj : j.1 < rF) : (polyElimPoly hrF B_I).eval (B_I j) ≠ 0 :=
  eval_polyElimPoly_ne_zero hrF B_I fun m heq ↦ by
    have hinj : j = ⟨rF + m.1, by omega⟩ := Sum.inr_injective (hA₀B (by simpa using heq))
    have hval := congrArg Fin.val hinj; dsimp at hval; omega

/-- The **initial parity-check column-scaling vector** `v : Fin k ⊕ Fin rI → Fˣ` equal to
`((polyElimPoly hrF B_I).eval (A₀ i))⁻¹` on message coordinates `Sum.inl i`,
`((polyElimPoly hrF B_I).eval (B_I j))⁻¹` on retained parity coordinates `Sum.inr j` (`j.1 < rF`),
and `1` on eliminated parity coordinates `Sum.inr j` (`rF ≤ j.1`). -/
def polyElimScale {k rF rI : ℕ} (hrF : rF ≤ rI) {A₀ : Fin k → F} {B_I : Fin rI → F}
    (hA₀B : Function.Injective (Sum.elim A₀ B_I)) : Fin k ⊕ Fin rI → Fˣ
  | Sum.inl i =>
      (Units.mk0 ((polyElimPoly hrF B_I).eval (A₀ i))
        (eval_polyElimPoly_inl_ne_zero hrF hA₀B i))⁻¹
  | Sum.inr j =>
      if hj : j.1 < rF then
        (Units.mk0 ((polyElimPoly hrF B_I).eval (B_I j))
          (eval_polyElimPoly_inr_ne_zero hrF hA₀B hj))⁻¹
      else 1

/-- Definitional unfolding of `TauCeti.polyElimScale`. -/
theorem polyElimScale_def {k rF rI : ℕ} (hrF : rF ≤ rI) {A₀ : Fin k → F} {B_I : Fin rI → F}
    (hA₀B : Function.Injective (Sum.elim A₀ B_I)) (u : Fin k ⊕ Fin rI) :
    polyElimScale hrF hA₀B u =
      match u with
      | Sum.inl i =>
          (Units.mk0 ((polyElimPoly hrF B_I).eval (A₀ i))
            (eval_polyElimPoly_inl_ne_zero hrF hA₀B i))⁻¹
      | Sum.inr j =>
          if hj : j.1 < rF then
            (Units.mk0 ((polyElimPoly hrF B_I).eval (B_I j))
              (eval_polyElimPoly_inr_ne_zero hrF hA₀B hj))⁻¹
          else 1 := by rfl

@[simp, grind =]
theorem coe_polyElimScale_inl {k rF rI : ℕ} (hrF : rF ≤ rI) {A₀ : Fin k → F} {B_I : Fin rI → F}
    (hA₀B : Function.Injective (Sum.elim A₀ B_I)) (i : Fin k) :
    (polyElimScale hrF hA₀B (Sum.inl i) : F) = ((polyElimPoly hrF B_I).eval (A₀ i))⁻¹ := by
  simp [polyElimScale]

@[simp, grind =]
theorem coe_polyElimScale_inr_of_lt {k rF rI : ℕ} (hrF : rF ≤ rI) {A₀ : Fin k → F}
    {B_I : Fin rI → F} (hA₀B : Function.Injective (Sum.elim A₀ B_I)) {j : Fin rI}
    (hj : j.1 < rF) :
    (polyElimScale hrF hA₀B (Sum.inr j) : F) = ((polyElimPoly hrF B_I).eval (B_I j))⁻¹ := by
  simp [polyElimScale, hj]

@[simp, grind =]
theorem polyElimScale_inr_of_le {k rF rI : ℕ} (hrF : rF ≤ rI) {A₀ : Fin k → F}
    {B_I : Fin rI → F} (hA₀B : Function.Injective (Sum.elim A₀ B_I)) {j : Fin rI}
    (hj : rF ≤ j.1) : polyElimScale hrF hA₀B (Sum.inr j) = 1 := by
  have hnot : ¬ j.1 < rF := by omega
  simp [polyElimScale, hnot]

/-- The `rF × rI` upper-banded **Toeplitz polynomial-elimination matrix** whose `(u, w)`-entry is
`(polyElimPoly hrF B_I).coeff (w.1 - u.1)` for `u.1 ≤ w.1` and `0` otherwise. -/
def polyElimMatrix {rF rI : ℕ} (hrF : rF ≤ rI) (B_I : Fin rI → F) :
    Matrix (Fin rF) (Fin rI) F :=
  Matrix.of fun u w ↦ if u.1 ≤ w.1 then (polyElimPoly hrF B_I).coeff (w.1 - u.1) else 0

/-- Definitional unfolding of `TauCeti.polyElimMatrix`. -/
theorem polyElimMatrix_def {rF rI : ℕ} (hrF : rF ≤ rI) (B_I : Fin rI → F) :
    polyElimMatrix hrF B_I =
      Matrix.of fun u w ↦ if u.1 ≤ w.1 then (polyElimPoly hrF B_I).coeff (w.1 - u.1) else 0 := by
  rfl

@[simp, grind =]
theorem polyElimMatrix_apply {rF rI : ℕ} (hrF : rF ≤ rI) (B_I : Fin rI → F)
    (u : Fin rF) (w : Fin rI) :
    polyElimMatrix hrF B_I u w =
      if u.1 ≤ w.1 then (polyElimPoly hrF B_I).coeff (w.1 - u.1) else 0 := by rfl

/-- When `rF = rI`, the Toeplitz elimination matrix `polyElimMatrix (le_refl r) B_I` reduces to the
`r × r` identity matrix `1`. -/
@[simp]
theorem polyElimMatrix_self {r : ℕ} (B_I : Fin r → F) :
    polyElimMatrix (le_refl r) B_I = 1 := by
  ext u w
  rw [polyElimMatrix_apply, polyElimPoly_self]
  by_cases huw : u = w
  · subst huw; simp
  · have hval : u.1 ≠ w.1 := fun h ↦ huw (Fin.ext h)
    rw [Matrix.one_apply_ne huw]
    by_cases hle : u.1 ≤ w.1
    · have hpos : w.1 - u.1 ≠ 0 := by omega
      simp [hle, Polynomial.coeff_one, hpos]
    · simp [hle]

/-- **Toeplitz–Vandermonde multiplication identity**: multiplying `vandermondeParity α rI` on the
left by `polyElimMatrix hrF B_I` evaluates `X ^ u.1 * polyElimPoly hrF B_I` at every locus point
`α j`, producing `(polyElimMatrix hrF B_I * vandermondeParity α rI) u j =
α j ^ (u : ℕ) * (polyElimPoly hrF B_I).eval (α j)`. -/
theorem polyElimMatrix_mul_vandermondeParity_apply {ι : Type*} {rF rI : ℕ}
    (hrF : rF ≤ rI) (B_I : Fin rI → F) (α : ι → F) (u : Fin rF) (j : ι) :
    (polyElimMatrix hrF B_I * vandermondeParity α rI) u j =
      α j ^ (u : ℕ) * (polyElimPoly hrF B_I).eval (α j) := by
  have hdeg : (X ^ (u : ℕ) * polyElimPoly hrF B_I).natDegree < rI := by
    rw [Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero)
      (monic_polyElimPoly hrF B_I).ne_zero, Polynomial.natDegree_X_pow,
      natDegree_polyElimPoly hrF B_I]
    omega
  calc (polyElimMatrix hrF B_I * vandermondeParity α rI) u j
      = ∑ w : Fin rI,
          (if u.1 ≤ w.1 then (polyElimPoly hrF B_I).coeff (w.1 - u.1) else 0) * α j ^ (w : ℕ) := by
          simp only [Matrix.mul_apply, polyElimMatrix_apply, vandermondeParity_apply]
    _ = ∑ w : Fin rI, (X ^ (u : ℕ) * polyElimPoly hrF B_I).coeff (w : ℕ) * α j ^ (w : ℕ) :=
          Finset.sum_congr rfl fun w _ ↦ by rw [Polynomial.coeff_X_pow_mul']
    _ = ∑ m ∈ Finset.range rI, (X ^ (u : ℕ) * polyElimPoly hrF B_I).coeff m * α j ^ m :=
          Fin.sum_univ_eq_sum_range
            (fun m ↦ (X ^ (u : ℕ) * polyElimPoly hrF B_I).coeff m * α j ^ m) rI
    _ = (X ^ (u : ℕ) * polyElimPoly hrF B_I).eval (α j) :=
          (Polynomial.eval_eq_sum_range' hdeg (α j)).symm
    _ = α j ^ (u : ℕ) * (polyElimPoly hrF B_I).eval (α j) := by simp

private lemma polyElimMatrix_mul_scaled_vandermonde {k rF rI : ℕ} (hrF : rF ≤ rI)
    {A₀ : Fin k → F} {B_I : Fin rI → F} (hA₀B : Function.Injective (Sum.elim A₀ B_I)) :
    polyElimMatrix hrF B_I *
        (Matrix.fromCols (vandermondeParity A₀ rI) (vandermondeParity B_I rI) *
          Matrix.diagonal (fun u ↦ (polyElimScale hrF hA₀B u : F))) =
      Matrix.fromCols (vandermondeParity A₀ rF)
        (Matrix.of fun (u : Fin rF) (j : Fin rI) ↦
          if j.1 < rF then B_I j ^ (u : ℕ) else 0) := by
  rw [← Matrix.mul_assoc, vandermondeParity_sumElim]
  ext u (i | j)
  · simp only [Matrix.mul_diagonal, polyElimMatrix_mul_vandermondeParity_apply, Sum.elim_inl,
      coe_polyElimScale_inl, Matrix.fromCols_apply_inl, vandermondeParity_apply]
    rw [mul_assoc, mul_inv_cancel₀ (eval_polyElimPoly_inl_ne_zero hrF hA₀B i), mul_one]
  · simp only [Matrix.mul_diagonal, polyElimMatrix_mul_vandermondeParity_apply, Sum.elim_inr,
      Matrix.fromCols_apply_inr, Matrix.of_apply]
    by_cases hj : j.1 < rF
    · simp only [hj, ↓reduceIte, coe_polyElimScale_inr_of_lt hrF hA₀B hj]
      rw [mul_assoc, mul_inv_cancel₀ (eval_polyElimPoly_inr_ne_zero hrF hA₀B hj), mul_one]
    · have hle : rF ≤ j.1 := by omega
      simp only [hj, ↓reduceIte, eval_polyElimPoly_eq_zero_of_le hrF B_I hle, mul_zero, zero_mul]

private lemma vandermondeParity_short_eq_zero_of_mem_checkedBy {k rF rI : ℕ} (hrF : rF ≤ rI)
    {A₀ : Fin k → F} {B_I : Fin rI → F} (hA₀B : Function.Injective (Sum.elim A₀ B_I))
    {x : Fin k ⊕ Fin rI → F}
    (hx : x ∈ (Matrix.fromCols (vandermondeParity A₀ rI) (vandermondeParity B_I rI) *
      Matrix.diagonal (fun u ↦ (polyElimScale hrF hA₀B u : F))).checkedBy) :
    vandermondeParity A₀ rF *ᵥ (x ∘ Sum.inl) +
      vandermondeParity (fun j : Fin rF ↦ B_I (Fin.castLE hrF j)) rF *ᵥ
        (fun j : Fin rF ↦ x (Sum.inr (Fin.castLE hrF j))) = 0 := by
  rw [Matrix.mem_checkedBy_iff] at hx
  have hmul := congrArg (polyElimMatrix hrF B_I *ᵥ ·) hx
  rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec,
    polyElimMatrix_mul_scaled_vandermonde hrF hA₀B, Matrix.fromCols_mulVec] at hmul
  suffices hshort :
      (Matrix.of fun (u : Fin rF) (j : Fin rI) ↦
          if j.1 < rF then B_I j ^ (u : ℕ) else 0) *ᵥ (x ∘ Sum.inr) =
        vandermondeParity (fun j : Fin rF ↦ B_I (Fin.castLE hrF j)) rF *ᵥ
          (fun j : Fin rF ↦ x (Sum.inr (Fin.castLE hrF j))) by rwa [hshort] at hmul
  ext u
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Function.comp_apply,
    vandermondeParity_apply]
  let emb : Fin rF ↪ Fin rI := ⟨Fin.castLE hrF, Fin.castLE_injective hrF⟩
  have hmap : ∑ j : Fin rF, B_I (Fin.castLE hrF j) ^ (u : ℕ) * x (Sum.inr (Fin.castLE hrF j)) =
      ∑ j ∈ Finset.univ.map emb, B_I j ^ (u : ℕ) * x (Sum.inr j) :=
    (Finset.sum_map Finset.univ emb (fun j : Fin rI ↦ B_I j ^ (u : ℕ) * x (Sum.inr j))).symm
  rw [hmap]
  refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not ↦ ?_).symm.trans
    (Finset.sum_congr rfl fun j hj_mem ↦ ?_)
  · have hnot : ¬ j.1 < rF := fun hj_lt ↦ hj_not <| Finset.mem_map.mpr
      ⟨⟨j.1, hj_lt⟩, Finset.mem_univ _, by ext; rfl⟩
    simp only [hnot, ↓reduceIte, zero_mul]
  · obtain ⟨j₀, -, rfl⟩ := Finset.mem_map.mp hj_mem
    simp [emb, j₀.2]

/-- The **general Vandermonde parity-check convertible code** for `rF ≤ rI`: initial code checked
by `[V_{A_0, rI} | V_{B_I, rI}] * diag(polyElimScale hrF hA0B)`, final code checked by
`[V_{A_0, rF} ... V_{A_{lam - 1}, rF} | V_{B_F, rF}]` where `B_F j = B_I (Fin.castLE hrF j)`,
reading only the first `rF` parity symbols `Finset.univ.image (fun j ↦ Sum.inr (Fin.castLE hrF j))`
from each of the `lam` initial codewords. -/
def polyGeneralConvertibleCode {k rI rF lam : ℕ} (hlam : 1 ≤ lam) (hrF : rF ≤ rI)
    {A : Fin lam → Fin k → F} {B_I : Fin rI → F}
    (hA0B : Function.Injective (Sum.elim (A ⟨0, hlam⟩) B_I))
    (D : Fin lam → Matrix (Fin rF) (Fin rF) F) :
    ConvertibleCode F k rI rF lam :=
  let B_F : Fin rF → F := fun j ↦ B_I (Fin.castLE hrF j)
  { initCode :=
      (Matrix.fromCols (vandermondeParity (A ⟨0, hlam⟩) rI) (vandermondeParity B_I rI) *
        Matrix.diagonal (fun u ↦ (polyElimScale hrF hA0B u : F))).checkedBy
    finalCode :=
      (Matrix.fromCols (vandermondeParity (fun p : Fin lam × Fin k ↦ A p.1 p.2) rF)
        (vandermondeParity B_F rF)).checkedBy
    readSet := fun _ ↦ Finset.univ.image (fun j : Fin rF ↦ Sum.inr (Fin.castLE hrF j))
    reconstruct := fun rVec ↦
      ∑ ℓ : Fin lam, ((vandermondeParity B_F rF)⁻¹ * D ℓ * vandermondeParity B_F rF) *ᵥ
        fun j : Fin rF ↦
          rVec ℓ ⟨Sum.inr (Fin.castLE hrF j), Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩ }

@[simp, grind =]
theorem polyGeneralConvertibleCode_initCode {k rI rF lam : ℕ} (hlam : 1 ≤ lam) (hrF : rF ≤ rI)
    {A : Fin lam → Fin k → F} {B_I : Fin rI → F}
    (hA0B : Function.Injective (Sum.elim (A ⟨0, hlam⟩) B_I))
    (D : Fin lam → Matrix (Fin rF) (Fin rF) F) :
    (polyGeneralConvertibleCode hlam hrF hA0B D).initCode =
      (Matrix.fromCols (vandermondeParity (A ⟨0, hlam⟩) rI) (vandermondeParity B_I rI) *
        Matrix.diagonal (fun u ↦ (polyElimScale hrF hA0B u : F))).checkedBy := by rfl

@[simp, grind =]
theorem polyGeneralConvertibleCode_finalCode {k rI rF lam : ℕ} (hlam : 1 ≤ lam) (hrF : rF ≤ rI)
    {A : Fin lam → Fin k → F} {B_I : Fin rI → F}
    (hA0B : Function.Injective (Sum.elim (A ⟨0, hlam⟩) B_I))
    (D : Fin lam → Matrix (Fin rF) (Fin rF) F) :
    (polyGeneralConvertibleCode hlam hrF hA0B D).finalCode =
      (Matrix.fromCols (vandermondeParity (fun p : Fin lam × Fin k ↦ A p.1 p.2) rF)
        (vandermondeParity (fun j : Fin rF ↦ B_I (Fin.castLE hrF j)) rF)).checkedBy := by rfl

@[simp, grind =]
theorem polyGeneralConvertibleCode_readSet {k rI rF lam : ℕ} (hlam : 1 ≤ lam) (hrF : rF ≤ rI)
    {A : Fin lam → Fin k → F} {B_I : Fin rI → F}
    (hA0B : Function.Injective (Sum.elim (A ⟨0, hlam⟩) B_I))
    (D : Fin lam → Matrix (Fin rF) (Fin rF) F) (ℓ : Fin lam) :
    (polyGeneralConvertibleCode hlam hrF hA0B D).readSet ℓ =
      Finset.univ.image (fun j : Fin rF ↦ Sum.inr (Fin.castLE hrF j)) := by rfl

@[simp, grind =]
theorem polyGeneralConvertibleCode_readAccessCost {k rI rF lam : ℕ} (hlam : 1 ≤ lam)
    (hrF : rF ≤ rI) {A : Fin lam → Fin k → F} {B_I : Fin rI → F}
    (hA0B : Function.Injective (Sum.elim (A ⟨0, hlam⟩) B_I))
    (D : Fin lam → Matrix (Fin rF) (Fin rF) F) :
    (polyGeneralConvertibleCode hlam hrF hA0B D).readAccessCost = lam * rF := by
  refine (polyGeneralConvertibleCode hlam hrF hA0B D).readAccessCost_eq_mul_of_card_eq fun _ ↦ ?_
  have hinj : Function.Injective (fun j : Fin rF ↦ (Sum.inr (Fin.castLE hrF j) : Fin k ⊕ Fin rI)) :=
    fun _ _ h ↦ Fin.castLE_injective hrF (Sum.inr_injective h)
  rw [polyGeneralConvertibleCode_readSet, Finset.card_image_of_injective _ hinj,
    Finset.card_univ, Fintype.card_fin]

@[simp, grind =]
theorem polyGeneralConvertibleCode_accessCost {k rI rF lam : ℕ} (hlam : 1 ≤ lam)
    (hrF : rF ≤ rI) {A : Fin lam → Fin k → F} {B_I : Fin rI → F}
    (hA0B : Function.Injective (Sum.elim (A ⟨0, hlam⟩) B_I))
    (D : Fin lam → Matrix (Fin rF) (Fin rF) F) :
    (polyGeneralConvertibleCode hlam hrF hA0B D).accessCost = lam * rF + rF := by
  rw [ConvertibleCode.accessCost_def, polyGeneralConvertibleCode_readAccessCost]

/-- **Access-optimality of the general Vandermonde parity-check convertible code**: for `1 ≤ k`,
`rF ≤ min k rI`, `2 ≤ lam`, evaluation loci `A : Fin lam → Fin k → F` and `B_I : Fin rI → F` such
that `Sum.elim (A ⟨0, _⟩) B_I` and `Sum.elim (fun p ↦ A p.1 p.2) (fun j ↦ B_I (Fin.castLE _ j))`
are injective, and invertible matrices `D : Fin lam → Matrix (Fin rF) (Fin rF) F` satisfying
`vandermondeParity (A ℓ) rF = D ℓ * vandermondeParity (A ⟨0, _⟩) rF`,
`polyGeneralConvertibleCode` is an access-optimal `(k + rI, k; lam * k + rF, lam * k)` MDS
convertible code. -/
theorem isAccessOptimal_polyGeneralConvertibleCode [DecidableEq F]
    {k rI rF lam : ℕ} (hk : 1 ≤ k) (hrF : rF ≤ min k rI) (hlam : 2 ≤ lam)
    {A : Fin lam → Fin k → F} {B_I : Fin rI → F}
    (hA0B : Function.Injective (Sum.elim (A ⟨0, Nat.le_of_lt hlam⟩) B_I))
    (hABF : Function.Injective
      (Sum.elim (fun p : Fin lam × Fin k ↦ A p.1 p.2)
        (fun j : Fin rF ↦ B_I (Fin.castLE (le_trans hrF (min_le_right k rI)) j))))
    {D : Fin lam → Matrix (Fin rF) (Fin rF) F} (hD : ∀ ℓ : Fin lam, IsUnit (D ℓ))
    (hDA : ∀ ℓ : Fin lam,
      vandermondeParity (A ℓ) rF = D ℓ * vandermondeParity (A ⟨0, Nat.le_of_lt hlam⟩) rF) :
    (polyGeneralConvertibleCode (Nat.le_of_lt hlam) (le_trans hrF (min_le_right k rI))
      hA0B D).IsAccessOptimal := by
  set hlam1 : 1 ≤ lam := Nat.le_of_lt hlam
  set hrF_rI : rF ≤ rI := le_trans hrF (min_le_right k rI)
  set B_F : Fin rF → F := fun j ↦ B_I (Fin.castLE hrF_rI j)
  have hHI :
      Matrix.fromCols (vandermondeParity (A ⟨0, hlam1⟩) rI) (vandermondeParity B_I rI) *
          Matrix.diagonal (fun u ↦ (polyElimScale hrF_rI hA0B u : F)) =
        grsVandermonde (Sum.elim (A ⟨0, hlam1⟩) B_I) (polyElimScale hrF_rI hA0B) rI := by
    rw [vandermondeParity_sumElim, vandermondeParity_mul_diagonal_eq_grsVandermonde]
  have hHF :
      Matrix.fromCols (vandermondeParity (fun p : Fin lam × Fin k ↦ A p.1 p.2) rF)
          (vandermondeParity B_F rF) =
        grsVandermonde (Sum.elim (fun p : Fin lam × Fin k ↦ A p.1 p.2) B_F) 1 rF :=
    (vandermondeParity_sumElim _ _ rF).trans (vandermondeParity_eq_grsVandermonde_one _ rF)
  have hcardI : Fintype.card (Fin k ⊕ Fin rI) = k + rI := by simp
  have hcardF : Fintype.card ((Fin lam × Fin k) ⊕ Fin rF) = lam * k + rF := by simp
  rw [ConvertibleCode.isAccessOptimal_def, ConvertibleCode.isMDSConvertible_def]
  refine ⟨⟨hlam, ?_, ?_, ?_, ?_, fun c ↦ ?_⟩, hrF,
    polyGeneralConvertibleCode_readAccessCost hlam1 hrF_rI hA0B D⟩
  · rw [polyGeneralConvertibleCode_initCode, hHI]
    exact finrank_checkedBy_vandermonde hA0B _ hcardI
  · rw [polyGeneralConvertibleCode_initCode, hHI]
    exact isMDS_checkedBy_vandermonde hA0B _ hk hcardI
  · rw [polyGeneralConvertibleCode_finalCode, hHF]
    exact finrank_checkedBy_vandermonde hABF 1 hcardF
  · rw [polyGeneralConvertibleCode_finalCode, hHF]
    exact isMDS_checkedBy_vandermonde hABF 1 (by nlinarith) hcardF
  · rw [polyGeneralConvertibleCode_finalCode, Matrix.mem_checkedBy_iff,
      ConvertibleCode.mergedWord_def]
    change Matrix.fromCols (vandermondeParity (fun p : Fin lam × Fin k ↦ A p.1 p.2) rF)
        (vandermondeParity B_F rF) *ᵥ
      Sum.elim (fun p : Fin lam × Fin k ↦ (c p.1).1 (Sum.inl p.2))
        (∑ ℓ : Fin lam, ((vandermondeParity B_F rF)⁻¹ * D ℓ * vandermondeParity B_F rF) *ᵥ
          fun j : Fin rF ↦ (c ℓ).1 (Sum.inr (Fin.castLE hrF_rI j))) = 0
    exact vandermonde_merge_parity_eq_zero hlam1 (hABF.comp Sum.inr_injective) hD hDA
      (x_inl := fun ℓ i ↦ (c ℓ).1 (Sum.inl i))
      (x_inr := fun ℓ j ↦ (c ℓ).1 (Sum.inr (Fin.castLE hrF_rI j))) fun ℓ ↦
        vandermondeParity_short_eq_zero_of_mem_checkedBy hrF_rI hA0B (c ℓ).2

/-- Under the hypotheses of `isAccessOptimal_polyGeneralConvertibleCode`, the total disk access
cost of `polyGeneralConvertibleCode` equals `optimalAccessCost k rI rF lam`. -/
theorem polyGeneralConvertibleCode_accessCost_eq_optimalAccessCost
    {k rI rF lam : ℕ} (hk : 1 ≤ k) (hrF : rF ≤ min k rI) (hlam : 2 ≤ lam)
    {A : Fin lam → Fin k → F} {B_I : Fin rI → F}
    (hA0B : Function.Injective (Sum.elim (A ⟨0, Nat.le_of_lt hlam⟩) B_I))
    (hABF : Function.Injective
      (Sum.elim (fun p : Fin lam × Fin k ↦ A p.1 p.2)
        (fun j : Fin rF ↦ B_I (Fin.castLE (le_trans hrF (min_le_right k rI)) j))))
    {D : Fin lam → Matrix (Fin rF) (Fin rF) F} (hD : ∀ ℓ : Fin lam, IsUnit (D ℓ))
    (hDA : ∀ ℓ : Fin lam,
      vandermondeParity (A ℓ) rF = D ℓ * vandermondeParity (A ⟨0, Nat.le_of_lt hlam⟩) rF) :
    (polyGeneralConvertibleCode (Nat.le_of_lt hlam) (le_trans hrF (min_le_right k rI))
      hA0B D).accessCost = optimalAccessCost k rI rF lam := by
  classical
  exact (isAccessOptimal_polyGeneralConvertibleCode hk hrF hlam hA0B hABF hD hDA).accessCost_eq

end GeneralCase

/-! ### 4. Explicit primitive-element construction and unconditional finite-field existence -/

section PrimitiveElementConstruction

/-- Message evaluation locus `A ℓ i = (γ : F) ^ (ℓ.1 * k + i.1)` generated by consecutive powers
of a unit `γ : Fˣ`. -/
def primitiveLocusA {F : Type*} [Field F] (γ : Fˣ) (k lam : ℕ) (ℓ : Fin lam) (i : Fin k) : F :=
  (γ : F) ^ (ℓ.1 * k + i.1)

/-- Definitional unfolding of `TauCeti.primitiveLocusA`. -/
theorem primitiveLocusA_def {F : Type*} [Field F] (γ : Fˣ) (k lam : ℕ)
    (ℓ : Fin lam) (i : Fin k) :
    primitiveLocusA γ k lam ℓ i = (γ : F) ^ (ℓ.1 * k + i.1) := by rfl

@[simp, grind =]
theorem primitiveLocusA_apply {F : Type*} [Field F] (γ : Fˣ) (k lam : ℕ)
    (ℓ : Fin lam) (i : Fin k) :
    primitiveLocusA γ k lam ℓ i = (γ : F) ^ (ℓ.1 * k + i.1) := by rfl

/-- Final parity evaluation locus `B_F` placing `0` at index `0` and
`(γ : F) ^ (lam * k + j.1 - 1)` at indices `1 ≤ j.1 < rF`. -/
def primitiveLocusBF {F : Type*} [Field F] (γ : Fˣ) (k rF lam : ℕ) (j : Fin rF) : F :=
  if j.1 = 0 then 0 else (γ : F) ^ (lam * k + (j.1 - 1))

/-- Definitional unfolding of `TauCeti.primitiveLocusBF`. -/
theorem primitiveLocusBF_def {F : Type*} [Field F] (γ : Fˣ) (k rF lam : ℕ) (j : Fin rF) :
    primitiveLocusBF γ k rF lam j =
      if j.1 = 0 then 0 else (γ : F) ^ (lam * k + (j.1 - 1)) := by rfl

@[simp, grind =]
theorem primitiveLocusBF_apply {F : Type*} [Field F] (γ : Fˣ) (k rF lam : ℕ) (j : Fin rF) :
    primitiveLocusBF γ k rF lam j =
      if j.1 = 0 then 0 else (γ : F) ^ (lam * k + (j.1 - 1)) := by rfl

/-- Diagonal Vandermonde transition matrix
`D ℓ = Matrix.diagonal (fun u : Fin rF ↦ (γ : F) ^ ((ℓ.1 * k) * u.1))`. -/
def primitiveDiagD {F : Type*} [Field F] (γ : Fˣ) (k rF lam : ℕ) (ℓ : Fin lam) :
    Matrix (Fin rF) (Fin rF) F :=
  Matrix.diagonal fun u : Fin rF ↦ (γ : F) ^ ((ℓ.1 * k) * u.1)

/-- Definitional unfolding of `TauCeti.primitiveDiagD`. -/
theorem primitiveDiagD_def {F : Type*} [Field F] (γ : Fˣ) (k rF lam : ℕ) (ℓ : Fin lam) :
    primitiveDiagD γ k rF lam ℓ =
      Matrix.diagonal fun u : Fin rF ↦ (γ : F) ^ ((ℓ.1 * k) * u.1) := by rfl

@[simp, grind =]
theorem primitiveDiagD_apply_self {F : Type*} [Field F] (γ : Fˣ) (k rF lam : ℕ)
    (ℓ : Fin lam) (u : Fin rF) :
    primitiveDiagD γ k rF lam ℓ u u = (γ : F) ^ ((ℓ.1 * k) * u.1) := by simp [primitiveDiagD]

/-- Every diagonal transition matrix `primitiveDiagD γ k rF lam ℓ` is invertible. -/
theorem isUnit_primitiveDiagD {F : Type*} [Field F] (γ : Fˣ) (k rF lam : ℕ) (ℓ : Fin lam) :
    IsUnit (primitiveDiagD γ k rF lam ℓ) := by
  rw [Matrix.isUnit_iff_isUnit_det, primitiveDiagD_def, Matrix.det_diagonal, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ γ.ne_zero

/-- Vandermonde scaling identity `V_{A_ℓ, rF} = D_ℓ * V_{A_0, rF}` for `primitiveLocusA` and
`primitiveDiagD`. -/
theorem vandermondeParity_primitiveLocusA_eq {F : Type*} [Field F] (γ : Fˣ)
    {k rF lam : ℕ} (hlam : 1 ≤ lam) (ℓ : Fin lam) :
    vandermondeParity (primitiveLocusA γ k lam ℓ) rF =
      primitiveDiagD γ k rF lam ℓ *
        vandermondeParity (primitiveLocusA γ k lam ⟨0, hlam⟩) rF := by
  ext u i
  rw [primitiveDiagD_def, Matrix.diagonal_mul, vandermondeParity_apply, vandermondeParity_apply,
    primitiveLocusA_apply, primitiveLocusA_apply, Nat.zero_mul, Nat.zero_add, ← pow_mul, ← pow_mul,
    ← pow_add, Nat.add_mul]

private lemma pow_primitive_inj {F : Type*} [Field F] [Fintype F] {γ : Fˣ}
    (hγ : ∀ u : Fˣ, u ∈ Subgroup.zpowers γ) {a b : ℕ}
    (ha : a + 1 < Fintype.card F) (hb : b + 1 < Fintype.card F)
    (heq : (γ : F) ^ a = (γ : F) ^ b) : a = b := by
  classical
  have hord : orderOf γ = Fintype.card F - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hγ, Nat.card_eq_fintype_card, Fintype.card_units]
  have hu : γ ^ a = γ ^ b := Units.ext (by simpa only [Units.val_pow_eq_pow_val] using heq)
  have hmod : a ≡ b [MOD orderOf γ] := pow_eq_pow_iff_modEq.mp hu
  rw [hord, Nat.ModEq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
  exact hmod

/-- For a generator `γ` of `Fˣ`, `1 ≤ rF`, and `lam * k + rF ≤ Fintype.card F`, the combined final
locus `Sum.elim (fun p ↦ primitiveLocusA γ k lam p.1 p.2) (primitiveLocusBF γ k rF lam)` is
injective. -/
theorem injective_sumElim_primitiveLocusA_primitiveLocusBF {F : Type*} [Field F] [Fintype F]
    {γ : Fˣ} (hγ : ∀ u : Fˣ, u ∈ Subgroup.zpowers γ)
    {k rF lam : ℕ} (hrF1 : 1 ≤ rF) (hcard : lam * k + rF ≤ Fintype.card F) :
    Function.Injective
      (Sum.elim (fun p : Fin lam × Fin k ↦ primitiveLocusA γ k lam p.1 p.2)
        (primitiveLocusBF γ k rF lam)) := by
  intro x y hxy
  rcases x with ⟨ℓ₁, i₁⟩ | j₁ <;> rcases y with ⟨ℓ₂, i₂⟩ | j₂
  · simp only [Sum.elim_inl, primitiveLocusA_apply] at hxy
    have hk_pos : 0 < k := Nat.zero_lt_of_lt i₁.2
    have h1 := rowBlock_index_lt ℓ₁ i₁
    have h2 := rowBlock_index_lt ℓ₂ i₂
    have hexp := pow_primitive_inj hγ (by omega) (by omega) hxy
    have hdiv₁ : (ℓ₁.1 * k + i₁.1) / k = ℓ₁.1 := by
      rw [Nat.mul_comm, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt i₁.2, add_zero]
    have hdiv₂ : (ℓ₂.1 * k + i₂.1) / k = ℓ₂.1 := by
      rw [Nat.mul_comm, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt i₂.2, add_zero]
    have hℓ_val : ℓ₁.1 = ℓ₂.1 := by rw [← hdiv₁, ← hdiv₂, hexp]
    rw [hℓ_val] at hexp
    exact congrArg Sum.inl (Prod.ext (Fin.ext hℓ_val) (Fin.ext (Nat.add_left_cancel hexp)))
  · simp only [Sum.elim_inl, Sum.elim_inr, primitiveLocusA_apply, primitiveLocusBF_apply] at hxy
    by_cases hj₂ : j₂.1 = 0
    · simp only [hj₂, ↓reduceIte] at hxy; exact False.elim (pow_ne_zero _ γ.ne_zero hxy)
    · simp only [hj₂, ↓reduceIte] at hxy
      have hlt₁ := rowBlock_index_lt ℓ₁ i₁
      have hexp := pow_primitive_inj hγ (by omega) (by omega) hxy; omega
  · simp only [Sum.elim_inl, Sum.elim_inr, primitiveLocusA_apply, primitiveLocusBF_apply] at hxy
    by_cases hj₁ : j₁.1 = 0
    · simp only [hj₁, ↓reduceIte] at hxy; exact False.elim (pow_ne_zero _ γ.ne_zero hxy.symm)
    · simp only [hj₁, ↓reduceIte] at hxy
      have hlt₂ := rowBlock_index_lt ℓ₂ i₂
      have hexp := pow_primitive_inj hγ (by omega) (by omega) hxy; omega
  · simp only [Sum.elim_inr, primitiveLocusBF_apply] at hxy
    by_cases hj₁ : j₁.1 = 0 <;> by_cases hj₂ : j₂.1 = 0
    · exact congrArg Sum.inr (Fin.ext (hj₁.trans hj₂.symm))
    · simp only [hj₁, hj₂, ↓reduceIte] at hxy; exact False.elim (pow_ne_zero _ γ.ne_zero hxy.symm)
    · simp only [hj₁, hj₂, ↓reduceIte] at hxy; exact False.elim (pow_ne_zero _ γ.ne_zero hxy)
    · simp only [hj₁, hj₂, ↓reduceIte] at hxy
      have hexp := pow_primitive_inj hγ (by omega) (by omega) hxy
      exact congrArg Sum.inr (Fin.ext (by omega))

/-- For a generator `γ` of `Fˣ`, `1 ≤ rF`, `2 ≤ lam`, `lam * k + rF ≤ Fintype.card F`, and any
injective locus `B_I : Fin rI → F` disjoint from `primitiveLocusA γ k lam ⟨0, _⟩`, the initial
locus `Sum.elim (primitiveLocusA γ k lam ⟨0, _⟩) B_I` is injective. -/
theorem injective_sumElim_primitiveLocusA_ext {F : Type*} [Field F] [Fintype F]
    {k rI rF lam : ℕ} (hrF1 : 1 ≤ rF) (hlam : 2 ≤ lam) (hcard : lam * k + rF ≤ Fintype.card F)
    {γ : Fˣ} (hγ : ∀ u : Fˣ, u ∈ Subgroup.zpowers γ)
    {B_I : Fin rI → F} (hBI_inj : Function.Injective B_I)
    (hBI_disj : ∀ (i : Fin k) (j : Fin rI),
      primitiveLocusA γ k lam ⟨0, Nat.le_of_lt hlam⟩ i ≠ B_I j) :
    Function.Injective (Sum.elim (primitiveLocusA γ k lam ⟨0, Nat.le_of_lt hlam⟩) B_I) := by
  have hA0_inj : Function.Injective (primitiveLocusA γ k lam ⟨0, Nat.le_of_lt hlam⟩) :=
    (injective_sumElim_first (Nat.le_of_lt hlam)
      (injective_sumElim_primitiveLocusA_primitiveLocusBF hγ hrF1 hcard)).comp Sum.inl_injective
  rintro (i₁ | j₁) (i₂ | j₂) huv
  · exact congrArg Sum.inl (hA0_inj huv)
  · exact False.elim (hBI_disj i₁ j₂ huv)
  · exact False.elim (hBI_disj i₂ j₁ huv.symm)
  · exact congrArg Sum.inr (hBI_inj huv)

/-- **Explicit primitive-element MDS convertible code construction**: over a finite field `F` with
`max (k + rI) (lam * k + rF) ≤ Fintype.card F` (`1 ≤ k`, `1 ≤ rF`, `rF ≤ min k rI`, `2 ≤ lam`),
a multiplicative generator `γ : Fˣ` of `Fˣ`, and any injective extension `B_I : Fin rI → F` of
`primitiveLocusBF γ k rF lam` disjoint from `primitiveLocusA γ k lam ⟨0, _⟩`, the convertible code
`polyGeneralConvertibleCode` with `primitiveDiagD γ k rF lam` is access-optimal. -/
theorem isAccessOptimal_polyGeneralConvertibleCode_primitive {F : Type*}
    [Field F] [Fintype F] [DecidableEq F]
    {k rI rF lam : ℕ} (hk : 1 ≤ k) (hrF1 : 1 ≤ rF) (hrF : rF ≤ min k rI) (hlam : 2 ≤ lam)
    (hcard : max (k + rI) (lam * k + rF) ≤ Fintype.card F)
    {γ : Fˣ} (hγ : ∀ u : Fˣ, u ∈ Subgroup.zpowers γ)
    {B_I : Fin rI → F} (hBI_inj : Function.Injective B_I)
    (hBI_ext : ∀ j : Fin rF,
      B_I (Fin.castLE (le_trans hrF (min_le_right k rI)) j) = primitiveLocusBF γ k rF lam j)
    (hBI_disj : ∀ (i : Fin k) (j : Fin rI),
      primitiveLocusA γ k lam ⟨0, Nat.le_of_lt hlam⟩ i ≠ B_I j) :
    (polyGeneralConvertibleCode (Nat.le_of_lt hlam) (le_trans hrF (min_le_right k rI))
      (injective_sumElim_primitiveLocusA_ext hrF1 hlam ((le_max_right _ _).trans hcard)
        hγ hBI_inj hBI_disj)
      (primitiveDiagD γ k rF lam)).IsAccessOptimal := by
  have hBF_eq : (fun j : Fin rF ↦ B_I (Fin.castLE (le_trans hrF (min_le_right k rI)) j)) =
      primitiveLocusBF γ k rF lam := funext hBI_ext
  have hABF : Function.Injective
      (Sum.elim (fun p : Fin lam × Fin k ↦ primitiveLocusA γ k lam p.1 p.2)
        (fun j : Fin rF ↦ B_I (Fin.castLE (le_trans hrF (min_le_right k rI)) j))) := by
    rw [hBF_eq]
    exact injective_sumElim_primitiveLocusA_primitiveLocusBF hγ hrF1
      ((le_max_right _ _).trans hcard)
  exact isAccessOptimal_polyGeneralConvertibleCode hk hrF hlam _ hABF
    (isUnit_primitiveDiagD γ k rF lam)
    (vandermondeParity_primitiveLocusA_eq γ (Nat.le_of_lt hlam))

/-- **Unconditional existence of access-optimal MDS convertible codes**: over any finite field `F`
satisfying `max (k + rI) (lam * k + rF) ≤ Fintype.card F` with `1 ≤ k`, `rF ≤ min k rI`, and
`2 ≤ lam`, there exists an access-optimal `(k + rI, k; lam * k + rF, lam * k)` MDS convertible code
over `F`. -/
theorem exists_isAccessOptimal_of_max_le_card {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k rI rF lam : ℕ} (hk : 1 ≤ k) (hrF : rF ≤ min k rI) (hlam : 2 ≤ lam)
    (hcard : max (k + rI) (lam * k + rF) ≤ Fintype.card F) :
    ∃ C : ConvertibleCode F k rI rF lam, C.IsAccessOptimal := by
  by_cases hrF0 : rF = 0
  · subst hrF0
    obtain ⟨αI⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin k ⊕ Fin rI) ≤ Fintype.card F by
        rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
        exact (le_max_left _ _).trans hcard)
    let C₀ : ConvertibleCode F k rI 0 lam :=
      { initCode := reedSolomonCode αI k
        finalCode := ⊤
        readSet := fun _ ↦ ∅
        reconstruct := fun _ ↦ Fin.elim0 }
    have _ : Nonempty ((Fin lam × Fin k) ⊕ Fin 0) := ⟨Sum.inl (⟨0, by omega⟩, ⟨0, hk⟩)⟩
    have hMDS : C₀.IsMDSConvertible := by
      rw [ConvertibleCode.isMDSConvertible_def]
      refine ⟨hlam, finrank_reedSolomonCode αI.injective (by simp),
        isMDS_reedSolomonCode αI.injective hk (by simp), ?_, isMDS_top, fun _ ↦ Submodule.mem_top⟩
      change Module.finrank F (⊤ : LinearCode F ((Fin lam × Fin k) ⊕ Fin 0)) = lam * k
      rw [finrank_top, Module.finrank_fintype_fun_eq_card]; simp
    exact ⟨C₀, (ConvertibleCode.isAccessOptimal_def C₀).mpr ⟨hMDS, Nat.zero_le _, by simp [C₀]⟩⟩
  · have hrF1 : 1 ≤ rF := Nat.one_le_iff_ne_zero.mpr hrF0
    have hrF_rI : rF ≤ rI := le_trans hrF (min_le_right k rI)
    have hlam1 : 1 ≤ lam := Nat.le_of_lt hlam
    obtain ⟨γ, hγ_mem⟩ := IsCyclic.exists_generator (α := Fˣ)
    let A₀ : Fin k → F := primitiveLocusA γ k lam ⟨0, hlam1⟩
    let B_F : Fin rF → F := primitiveLocusBF γ k rF lam
    have hA₀_BF_inj : Function.Injective (Sum.elim A₀ B_F) :=
      injective_sumElim_first hlam1
        (injective_sumElim_primitiveLocusA_primitiveLocusBF hγ_mem hrF1
          ((le_max_right _ _).trans hcard))
    let used : Finset F := Finset.univ.image (Sum.elim A₀ B_F)
    have hused_card : used.card = k + rF := by
      rw [Finset.card_image_of_injective _ hA₀_BF_inj, Finset.card_univ, Fintype.card_sum,
        Fintype.card_fin, Fintype.card_fin]
    have hpool_card : rI - rF ≤ (Finset.univ \ used).card := by
      have hsdiff := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ used)
      rw [Finset.card_univ, hused_card] at hsdiff
      have hk_rI : k + rI ≤ Fintype.card F := (le_max_left _ _).trans hcard
      omega
    obtain ⟨E, hE_sub, hE_card⟩ := Finset.exists_subset_card_eq hpool_card
    let eE : Fin (rI - rF) ≃ E :=
      Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hE_card])
    let B_I : Fin rI → F := fun j ↦
      if hj : j.1 < rF then B_F ⟨j.1, hj⟩ else (eE ⟨j.1 - rF, by omega⟩).1
    have hBI_not_used : ∀ {j : Fin rI} (hj : ¬ j.1 < rF), B_I j ∉ used := fun {j} hj ↦
      (Finset.mem_sdiff.mp (hE_sub (by simp [B_I, hj]))).2
    have hBI_inj : Function.Injective B_I := by
      intro j₁ j₂ h12
      by_cases h1 : j₁.1 < rF <;> by_cases h2 : j₂.1 < rF
      · simp only [B_I, h1, h2, ↓reduceDIte] at h12
        have hsub_eq := (hA₀_BF_inj.comp Sum.inr_injective) h12
        exact Fin.ext (by simpa using congrArg Fin.val hsub_eq)
      · exact False.elim <| hBI_not_used h2 <| by
          rw [← h12]; simp only [B_I, h1, ↓reduceDIte]
          exact Finset.mem_image.mpr ⟨Sum.inr ⟨j₁.1, h1⟩, Finset.mem_univ _, rfl⟩
      · exact False.elim <| hBI_not_used h1 <| by
          rw [h12]; simp only [B_I, h2, ↓reduceDIte]
          exact Finset.mem_image.mpr ⟨Sum.inr ⟨j₂.1, h2⟩, Finset.mem_univ _, rfl⟩
      · simp only [B_I, h1, h2, ↓reduceDIte] at h12
        have hval := congrArg Fin.val (eE.injective (Subtype.ext h12))
        dsimp at hval; exact Fin.ext (by omega)
    have hBI_ext : ∀ j : Fin rF, B_I (Fin.castLE hrF_rI j) = B_F j := fun j ↦ by simp [B_I, j.2]
    have hBI_disj : ∀ (i : Fin k) (j : Fin rI), A₀ i ≠ B_I j := fun i j hij ↦ by
      by_cases hj : j.1 < rF
      · simp only [B_I, hj, ↓reduceDIte] at hij
        cases hA₀_BF_inj (show Sum.elim A₀ B_F (Sum.inl i) = Sum.elim A₀ B_F (Sum.inr ⟨j.1, hj⟩)
          from hij)
      · exact hBI_not_used hj
          (hij ▸ Finset.mem_image.mpr ⟨Sum.inl i, Finset.mem_univ _, rfl⟩)
    exact ⟨_, isAccessOptimal_polyGeneralConvertibleCode_primitive hk hrF1 hrF hlam hcard
      hγ_mem hBI_inj hBI_ext hBI_disj⟩

section ZModElevenWitness

/-- Local primality instance for `11`, synthesizing `Field (ZMod 11)` for the concrete
`rF < rI` intended-domain witness without exporting a global instance. -/
local instance instFactPrimeEleven : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- The primitive root `2 ∈ (ZMod 11)ˣ` with explicit inverse `6`. -/
def zmodElevenGen : (ZMod 11)ˣ := ⟨2, 6, by decide, by decide⟩

private lemma zmodElevenGen_mem_zpowers (u : (ZMod 11)ˣ) :
    u ∈ Subgroup.zpowers zmodElevenGen := by
  have hex : ∀ v : (ZMod 11)ˣ, ∃ n : Fin 10, zmodElevenGen ^ (n : ℕ) = v := by decide
  obtain ⟨n, hn⟩ := hex u
  exact ⟨(n : ℕ), by simpa using hn⟩

/-- Injectivity of the initial evaluation locus `![1, 2] ⊔ ![0, 5, 3]` over `ZMod 11`. -/
theorem injective_zmodElevenInitLocus :
    Function.Injective
      (Sum.elim (primitiveLocusA zmodElevenGen 2 2 ⟨0, Nat.le_succ 1⟩)
        (![0, 5, 3] : Fin 3 → ZMod 11)) := by decide

/-- Concrete `(n^I = 5, k = 2; n^F = 6, k^F = 4)` convertible code over `ZMod 11` built via
`polyGeneralConvertibleCode` from the primitive root `2 : (ZMod 11)ˣ`, with `rI = 3`, `rF = 2`,
and `lam = 2` (exercising strict redundancy reduction `1 < rF < rI` and `1 < k`). -/
def zmodElevenConvertibleCode : ConvertibleCode (ZMod 11) 2 3 2 2 :=
  polyGeneralConvertibleCode (Nat.le_succ 1) (Nat.le_succ 2) injective_zmodElevenInitLocus
    (primitiveDiagD zmodElevenGen 2 2 2)

/-- Definitional unfolding of `TauCeti.zmodElevenConvertibleCode`. -/
theorem zmodElevenConvertibleCode_def :
    zmodElevenConvertibleCode =
      polyGeneralConvertibleCode (Nat.le_succ 1) (Nat.le_succ 2) injective_zmodElevenInitLocus
        (primitiveDiagD zmodElevenGen 2 2 2) := by rfl

/-- The concrete `(5, 2; 6, 4)` primitive-element code `zmodElevenConvertibleCode` over `ZMod 11`
is access-optimal and attains `optimalAccessCost 2 3 2 2 = 6`. -/
theorem isAccessOptimal_zmodElevenConvertibleCode :
    zmodElevenConvertibleCode.IsAccessOptimal ∧
      zmodElevenConvertibleCode.accessCost = optimalAccessCost 2 3 2 2 ∧
      optimalAccessCost 2 3 2 2 = 6 := by
  have hBI_inj : Function.Injective (![0, 5, 3] : Fin 3 → ZMod 11) := by decide
  have hBI_ext : ∀ j : Fin 2,
      (![0, 5, 3] : Fin 3 → ZMod 11) (Fin.castLE (Nat.le_succ 2) j) =
        primitiveLocusBF zmodElevenGen 2 2 2 j := by decide
  have hBI_disj : ∀ (i : Fin 2) (j : Fin 3),
      primitiveLocusA zmodElevenGen 2 2 ⟨0, Nat.le_succ 1⟩ i ≠
        (![0, 5, 3] : Fin 3 → ZMod 11) j := by decide
  have hcard : max (2 + 3) (2 * 2 + 2) ≤ Fintype.card (ZMod 11) := by rw [ZMod.card]; omega
  have hAO : zmodElevenConvertibleCode.IsAccessOptimal :=
    isAccessOptimal_polyGeneralConvertibleCode_primitive (Nat.le_succ 1) (Nat.le_succ 1)
      (by omega) (le_refl 2) hcard zmodElevenGen_mem_zpowers hBI_inj hBI_ext hBI_disj
  refine ⟨hAO, hAO.accessCost_eq, ?_⟩
  rw [optimalAccessCost_of_le (by omega)]

/-- Non-vacuity benchmark over `ZMod 11` with `k = 2`, `rI = 3`, `rF = 2`, `lam = 2` witnessing
strict parity reduction `rF < rI` in `polyGeneralConvertibleCode`. -/
theorem exists_isAccessOptimal_zmod_eleven :
    ∃ (F : Type) (_ : Field F) (_ : DecidableEq F) (C : ConvertibleCode F 2 3 2 2),
      Nat.card F = 11 ∧ C.IsAccessOptimal ∧ C.accessCost = 6 :=
  ⟨ZMod 11, inferInstance, inferInstance, zmodElevenConvertibleCode, Nat.card_zmod 11,
    isAccessOptimal_zmodElevenConvertibleCode.1,
    isAccessOptimal_zmodElevenConvertibleCode.2.1.trans
      isAccessOptimal_zmodElevenConvertibleCode.2.2⟩

end ZModElevenWitness

end PrimitiveElementConstruction

/-! ### 5. Connection to Kong's polynomial-merging isomorphism and RS-to-GRS conversion -/

section KongPolynomialMerge

variable {F : Type*} [Field F]

/-- Locus-determined barycentric scaling units
`θ_{ℓ, i} = w_I(Sum.inl i) * (w_F(Sum.inl (ℓ, i)))⁻¹ ∈ Fˣ` in Kong's polynomial-merging map,
where `w_I` and `w_F` are the `grsNodalUnit` weights on `A_0 ⊔ B` and `(⊔_ℓ A_ℓ) ⊔ B`. -/
def kongTheta {k r lam : ℕ} (hlam : 1 ≤ lam) {A : Fin lam → Fin k → F} {B : Fin r → F}
    (hAB : Function.Injective (Sum.elim (fun p : Fin lam × Fin k ↦ A p.1 p.2) B))
    (ℓ : Fin lam) (i : Fin k) : Fˣ :=
  grsNodalUnit (injective_sumElim_first hlam hAB) (Sum.inl i) *
    (grsNodalUnit hAB (Sum.inl (ℓ, i)))⁻¹

/-- Definitional unfolding of `TauCeti.kongTheta`. -/
theorem kongTheta_def {k r lam : ℕ} (hlam : 1 ≤ lam) {A : Fin lam → Fin k → F} {B : Fin r → F}
    (hAB : Function.Injective (Sum.elim (fun p : Fin lam × Fin k ↦ A p.1 p.2) B))
    (ℓ : Fin lam) (i : Fin k) :
    kongTheta hlam hAB ℓ i =
      grsNodalUnit (injective_sumElim_first hlam hAB) (Sum.inl i) *
        (grsNodalUnit hAB (Sum.inl (ℓ, i)))⁻¹ := by rfl

@[simp, grind =]
theorem coe_kongTheta {k r lam : ℕ} (hlam : 1 ≤ lam) {A : Fin lam → Fin k → F} {B : Fin r → F}
    (hAB : Function.Injective (Sum.elim (fun p : Fin lam × Fin k ↦ A p.1 p.2) B))
    (ℓ : Fin lam) (i : Fin k) :
    (kongTheta hlam hAB ℓ i : F) =
      (grsNodalUnit (injective_sumElim_first hlam hAB) (Sum.inl i) : F) *
        (↑(grsNodalUnit hAB (Sum.inl (ℓ, i)))⁻¹ : F) := by rfl

/-- Locus-determined parity-interpolation coefficients `η_{ℓ, i, j} ∈ F` expressing the evaluation
of Kong's merged polynomial at `B j` in terms of the evaluations `(f ℓ)(B i)`. -/
def kongEta {k r lam : ℕ} (hlam : 1 ≤ lam) {A : Fin lam → Fin k → F} {B : Fin r → F}
    (hAB : Function.Injective (Sum.elim (fun p : Fin lam × Fin k ↦ A p.1 p.2) B))
    (D : Fin lam → Matrix (Fin r) (Fin r) F) (ℓ : Fin lam) (i j : Fin r) : F :=
  (↑(grsNodalUnit hAB (Sum.inr j))⁻¹ : F) *
    ((vandermondeParity B r)⁻¹ * D ℓ * vandermondeParity B r) j i *
    (grsNodalUnit (injective_sumElim_first hlam hAB) (Sum.inr i) : F)

/-- Definitional unfolding of `TauCeti.kongEta`. -/
theorem kongEta_def {k r lam : ℕ} (hlam : 1 ≤ lam) {A : Fin lam → Fin k → F} {B : Fin r → F}
    (hAB : Function.Injective (Sum.elim (fun p : Fin lam × Fin k ↦ A p.1 p.2) B))
    (D : Fin lam → Matrix (Fin r) (Fin r) F) (ℓ : Fin lam) (i j : Fin r) :
    kongEta hlam hAB D ℓ i j =
      (↑(grsNodalUnit hAB (Sum.inr j))⁻¹ : F) *
        ((vandermondeParity B r)⁻¹ * D ℓ * vandermondeParity B r) j i *
        (grsNodalUnit (injective_sumElim_first hlam hAB) (Sum.inr i) : F) := by rfl

@[simp, grind =]
theorem kongEta_apply {k r lam : ℕ} (hlam : 1 ≤ lam) {A : Fin lam → Fin k → F} {B : Fin r → F}
    (hAB : Function.Injective (Sum.elim (fun p : Fin lam × Fin k ↦ A p.1 p.2) B))
    (D : Fin lam → Matrix (Fin r) (Fin r) F) (ℓ : Fin lam) (i j : Fin r) :
    kongEta hlam hAB D ℓ i j =
      (↑(grsNodalUnit hAB (Sum.inr j))⁻¹ : F) *
        ((vandermondeParity B r)⁻¹ * D ℓ * vandermondeParity B r) j i *
        (grsNodalUnit (injective_sumElim_first hlam hAB) (Sum.inr i) : F) := by rfl

private def polyEvalEquiv {ι : Type*} [Fintype ι] {α : ι → F} (hα : Function.Injective α)
    {d : ℕ} (hd : Fintype.card ι = d) : Polynomial.degreeLT F d ≃ₗ[F] (ι → F) :=
  LinearEquiv.ofBijective (grsEvalLinearMap α 1 d)
    ⟨injective_grsEvalLinearMap hα 1 (le_of_eq hd.symm),
      LinearMap.range_eq_top.mp
        ((grsCode_def α 1 d).symm.trans (grsCode_eq_top_of_card_le hα 1 (le_of_eq hd)))⟩

private lemma polyEvalEquiv_apply {ι : Type*} [Fintype ι] {α : ι → F}
    (hα : Function.Injective α) {d : ℕ} (hd : Fintype.card ι = d)
    (f : Polynomial.degreeLT F d) (i : ι) : polyEvalEquiv hα hd f i = f.1.eval (α i) := by
  change grsEvalLinearMap α 1 d f i = _; simp

/-- **Kong's polynomial-merging linear isomorphism**
`(Fin lam → Polynomial.degreeLT F k) ≃ₗ[F] Polynomial.degreeLT F (lam * k)`, sending each
`lam`-tuple of polynomials `f` of degree `< k` to the unique polynomial `g` of degree `< lam * k`
satisfying `g(A ℓ i) = kongTheta hlam hAB ℓ i * (f ℓ)(A ⟨0, hlam⟩ i)`. -/
def kongPolyMergeEquiv {k r lam : ℕ} (hlam : 1 ≤ lam) {A : Fin lam → Fin k → F} {B : Fin r → F}
    (hAB : Function.Injective (Sum.elim (fun p : Fin lam × Fin k ↦ A p.1 p.2) B)) :
    (Fin lam → Polynomial.degreeLT F k) ≃ₗ[F] Polynomial.degreeLT F (lam * k) :=
  let hA0 : Function.Injective (A ⟨0, hlam⟩) :=
    (injective_sumElim_first hlam hAB).comp Sum.inl_injective
  let hA_all : Function.Injective (fun p : Fin lam × Fin k ↦ A p.1 p.2) :=
    hAB.comp Sum.inl_injective
  let eI : Polynomial.degreeLT F k ≃ₗ[F] (Fin k → F) := polyEvalEquiv hA0 (Fintype.card_fin k)
  let eF : Polynomial.degreeLT F (lam * k) ≃ₗ[F] (Fin lam × Fin k → F) :=
    polyEvalEquiv hA_all (by simp)
  let scaleEquiv : (Fin lam → (Fin k → F)) ≃ₗ[F] (Fin lam × Fin k → F) :=
    { toFun := fun v p ↦ (kongTheta hlam hAB p.1 p.2 : F) * v p.1 p.2
      invFun := fun w ℓ i ↦ (↑(kongTheta hlam hAB ℓ i)⁻¹ : F) * w (ℓ, i)
      left_inv := fun v ↦ funext fun ℓ ↦ funext fun i ↦
        Units.inv_mul_cancel_left (kongTheta hlam hAB ℓ i) (v ℓ i)
      right_inv := fun w ↦ funext fun p ↦
        Units.mul_inv_cancel_left (kongTheta hlam hAB p.1 p.2) (w p)
      map_add' := fun v₁ v₂ ↦ funext fun p ↦ by simp [mul_add]
      map_smul' := fun c v ↦ funext fun p ↦ by simp [mul_left_comm] }
  (LinearEquiv.piCongrRight fun _ ↦ eI).trans (scaleEquiv.trans eF.symm)

/-- **Evaluation of Kong's merged polynomial on `A`**: for every `f : Fin lam →
Polynomial.degreeLT F k`, `ℓ : Fin lam`, and `i : Fin k`, `(kongPolyMergeEquiv hlam hAB f).1.eval
(A ℓ i) = (kongTheta hlam hAB ℓ i : F) * (f ℓ).1.eval (A ⟨0, hlam⟩ i)`. -/
theorem kongPolyMergeEquiv_eval_A {k r lam : ℕ} (hlam : 1 ≤ lam)
    {A : Fin lam → Fin k → F} {B : Fin r → F}
    (hAB : Function.Injective (Sum.elim (fun p : Fin lam × Fin k ↦ A p.1 p.2) B))
    (f : Fin lam → Polynomial.degreeLT F k) (ℓ : Fin lam) (i : Fin k) :
    (kongPolyMergeEquiv hlam hAB f).1.eval (A ℓ i) =
      (kongTheta hlam hAB ℓ i : F) * (f ℓ).1.eval (A ⟨0, hlam⟩ i) := by
  let hA0 : Function.Injective (A ⟨0, hlam⟩) :=
    (injective_sumElim_first hlam hAB).comp Sum.inl_injective
  let hA_all : Function.Injective (fun p : Fin lam × Fin k ↦ A p.1 p.2) :=
    hAB.comp Sum.inl_injective
  let target : Fin lam × Fin k → F := fun p ↦
    (kongTheta hlam hAB p.1 p.2 : F) * polyEvalEquiv hA0 (Fintype.card_fin k) (f p.1) p.2
  have hdef : kongPolyMergeEquiv hlam hAB f =
      (polyEvalEquiv hA_all (by simp : Fintype.card (Fin lam × Fin k) = lam * k)).symm target :=
    rfl
  rw [hdef]
  have hev := congrFun
    ((polyEvalEquiv hA_all
      (by simp : Fintype.card (Fin lam × Fin k) = lam * k)).apply_symm_apply target) (ℓ, i)
  rw [polyEvalEquiv_apply] at hev
  simpa only [target, polyEvalEquiv_apply] using hev

/-- Inverse evaluation of `kongPolyMergeEquiv.symm` at `A ⟨0, hlam⟩ i`. -/
theorem kongPolyMergeEquiv_symm_eval_A {k r lam : ℕ} (hlam : 1 ≤ lam)
    {A : Fin lam → Fin k → F} {B : Fin r → F}
    (hAB : Function.Injective (Sum.elim (fun p : Fin lam × Fin k ↦ A p.1 p.2) B))
    (g : Polynomial.degreeLT F (lam * k)) (ℓ : Fin lam) (i : Fin k) :
    ((kongPolyMergeEquiv hlam hAB).symm g ℓ).1.eval (A ⟨0, hlam⟩ i) =
      (↑(kongTheta hlam hAB ℓ i)⁻¹ : F) * g.1.eval (A ℓ i) := by
  have hg := kongPolyMergeEquiv_eval_A hlam hAB ((kongPolyMergeEquiv hlam hAB).symm g) ℓ i
  rw [LinearEquiv.apply_symm_apply] at hg
  rw [hg, ← mul_assoc, Units.inv_mul, one_mul]

/-- **Evaluation of Kong's merged polynomial on `B`**: when the Vandermonde transition identity
`vandermondeParity (A ℓ) r = D ℓ * vandermondeParity (A ⟨0, hlam⟩) r` holds for invertible `D ℓ`,
the merged polynomial `kongPolyMergeEquiv hlam hAB f` evaluates at each `B j` (`j : Fin r`) to
`∑ ℓ : Fin lam, ∑ i : Fin r, kongEta hlam hAB D ℓ i j * (f ℓ).1.eval (B i)`. -/
theorem kongPolyMergeEquiv_eval_B {k r lam : ℕ} (hlam : 1 ≤ lam)
    {A : Fin lam → Fin k → F} {B : Fin r → F}
    (hAB : Function.Injective (Sum.elim (fun p : Fin lam × Fin k ↦ A p.1 p.2) B))
    {D : Fin lam → Matrix (Fin r) (Fin r) F} (hD : ∀ ℓ : Fin lam, IsUnit (D ℓ))
    (hDA : ∀ ℓ : Fin lam, vandermondeParity (A ℓ) r = D ℓ * vandermondeParity (A ⟨0, hlam⟩) r)
    (f : Fin lam → Polynomial.degreeLT F k) (j : Fin r) :
    (kongPolyMergeEquiv hlam hAB f).1.eval (B j) =
      ∑ ℓ : Fin lam, ∑ i : Fin r, kongEta hlam hAB D ℓ i j * (f ℓ).1.eval (B i) := by
  have hαI : Function.Injective (Sum.elim (A ⟨0, hlam⟩) B) := injective_sumElim_first hlam hAB
  set wI := grsNodalUnit hαI
  set wF := grsNodalUnit hAB
  let x_inl : Fin lam → Fin k → F := fun ℓ i ↦ (wI (Sum.inl i) : F) * (f ℓ).1.eval (A ⟨0, hlam⟩ i)
  let x_inr : Fin lam → Fin r → F := fun ℓ i ↦ (wI (Sum.inr i) : F) * (f ℓ).1.eval (B i)
  have hcheck : ∀ ℓ : Fin lam,
      vandermondeParity (A ⟨0, hlam⟩) r *ᵥ x_inl ℓ + vandermondeParity B r *ᵥ x_inr ℓ = 0 := by
    intro ℓ
    have hmem : (fun z ↦ (f ℓ).1.eval (Sum.elim (A ⟨0, hlam⟩) B z)) ∈
        reedSolomonCode (Sum.elim (A ⟨0, hlam⟩) B) k :=
      mem_reedSolomonCode.mpr ⟨(f ℓ).1, (f ℓ).2, fun _ ↦ rfl⟩
    rw [← checkedBy_grsVandermonde_grsNodalUnit hαI (by simp : Fintype.card _ = k + r),
      Matrix.mem_checkedBy_iff] at hmem
    ext u
    have hu := congrFun hmem u
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, grsVandermonde_apply,
      Sum.elim_inl, Sum.elim_inr, Pi.zero_apply] at hu
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, vandermondeParity_apply, Pi.zero_apply,
      x_inl, x_inr, ← hu]
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun _ _ ↦ by ring) (Finset.sum_congr rfl fun _ _ ↦ by ring)
  have hmerged := vandermonde_merge_parity_eq_zero hlam (hAB.comp Sum.inr_injective) hD hDA hcheck
  set pVec : Fin r → F :=
    ∑ ℓ : Fin lam, ((vandermondeParity B r)⁻¹ * D ℓ * vandermondeParity B r) *ᵥ x_inr ℓ
  let y : (Fin lam × Fin k) ⊕ Fin r → F := fun z ↦
    (↑(wF z)⁻¹ : F) * Sum.elim (fun p : Fin lam × Fin k ↦ x_inl p.1 p.2) pVec z
  have hy_mem :
      y ∈ reedSolomonCode (Sum.elim (fun p : Fin lam × Fin k ↦ A p.1 p.2) B) (lam * k) := by
    rw [← checkedBy_grsVandermonde_grsNodalUnit hAB (by simp : Fintype.card _ = lam * k + r),
      Matrix.mem_checkedBy_iff]
    ext u
    have hu := congrFun hmerged u
    rw [Matrix.fromCols_mulVec] at hu
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      grsVandermonde_apply, vandermondeParity_apply, Function.comp_apply, Sum.elim_inl,
      Sum.elim_inr, Pi.zero_apply, y] at hu ⊢
    rw [← hu]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun q _ ↦ ?_) (Finset.sum_congr rfl fun m _ ↦ ?_)
    · change (wF (Sum.inl q) : F) * A q.1 q.2 ^ (u : ℕ) *
          ((↑(wF (Sum.inl q))⁻¹ : F) * x_inl q.1 q.2) = _
      calc (wF (Sum.inl q) : F) * A q.1 q.2 ^ (u : ℕ) *
            ((↑(wF (Sum.inl q))⁻¹ : F) * x_inl q.1 q.2)
          = ((wF (Sum.inl q) : F) * ↑(wF (Sum.inl q))⁻¹) *
              (A q.1 q.2 ^ (u : ℕ) * x_inl q.1 q.2) := by ring
        _ = A q.1 q.2 ^ (u : ℕ) * x_inl q.1 q.2 := by rw [Units.mul_inv, one_mul]
    · change (wF (Sum.inr m) : F) * B m ^ (u : ℕ) *
          ((↑(wF (Sum.inr m))⁻¹ : F) * pVec m) = _
      calc (wF (Sum.inr m) : F) * B m ^ (u : ℕ) *
            ((↑(wF (Sum.inr m))⁻¹ : F) * pVec m)
          = ((wF (Sum.inr m) : F) * ↑(wF (Sum.inr m))⁻¹) * (B m ^ (u : ℕ) * pVec m) := by ring
        _ = B m ^ (u : ℕ) * pVec m := by rw [Units.mul_inv, one_mul]
  obtain ⟨g', hg'_deg, hg'_eval⟩ := mem_reedSolomonCode.mp hy_mem
  have hg'_eq :
      (⟨g', hg'_deg⟩ : Polynomial.degreeLT F (lam * k)) = kongPolyMergeEquiv hlam hAB f := by
    let hA_all : Function.Injective (fun p : Fin lam × Fin k ↦ A p.1 p.2) :=
      hAB.comp Sum.inl_injective
    refine (polyEvalEquiv hA_all (by simp)).injective ?_
    ext ⟨ℓ, i⟩
    rw [polyEvalEquiv_apply, polyEvalEquiv_apply, kongPolyMergeEquiv_eval_A]
    have hinl := hg'_eval (Sum.inl (ℓ, i))
    simp only [Sum.elim_inl, y, x_inl] at hinl
    rw [hinl, coe_kongTheta]
    change (↑(wF (Sum.inl (ℓ, i)))⁻¹ : F) *
        ((wI (Sum.inl i) : F) * (f ℓ).1.eval (A ⟨0, hlam⟩ i)) =
      (wI (Sum.inl i) : F) * (↑(wF (Sum.inl (ℓ, i)))⁻¹ : F) * (f ℓ).1.eval (A ⟨0, hlam⟩ i)
    ring
  have hB_eval := hg'_eval (Sum.inr j)
  have hg'_val : g' = (kongPolyMergeEquiv hlam hAB f).1 := congrArg Subtype.val hg'_eq
  rw [hg'_val, Sum.elim_inr] at hB_eval
  rw [hB_eval]
  simp only [y, Sum.elim_inr, pVec, Finset.sum_apply, Finset.mul_sum, Matrix.mulVec, dotProduct,
    x_inr, kongEta_apply]
  refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  change (↑(wF (Sum.inr j))⁻¹ : F) *
      (((vandermondeParity B r)⁻¹ * D ℓ * vandermondeParity B r) j i *
        ((wI (Sum.inr i) : F) * (f ℓ).1.eval (B i))) =
    (↑(wF (Sum.inr j))⁻¹ : F) *
      ((vandermondeParity B r)⁻¹ * D ℓ * vandermondeParity B r) j i *
      (wI (Sum.inr i) : F) * (f ℓ).1.eval (B i)
  ring

/-- **Kong's Reed–Solomon to Generalized Reed–Solomon convertible code**: initial code
`reedSolomonCode (Sum.elim (A ⟨0, hlam⟩) B) k`, final code
`grsCode (Sum.elim (fun p ↦ A p.1 p.2) B) (Sum.elim (fun p ↦ (kongTheta hlam hAB p.1 p.2)⁻¹) 1)
(lam * k)`, reading only the `r` parity symbols `Finset.univ.image Sum.inr` from each initial
codeword and reconstructing the `r` final parity symbols via `kongEta`. -/
def kongRSGRSConvertibleCode {k r lam : ℕ} (hlam : 1 ≤ lam)
    {A : Fin lam → Fin k → F} {B : Fin r → F}
    (hAB : Function.Injective (Sum.elim (fun p : Fin lam × Fin k ↦ A p.1 p.2) B))
    (D : Fin lam → Matrix (Fin r) (Fin r) F) :
    ConvertibleCode F k r r lam where
  initCode := reedSolomonCode (Sum.elim (A ⟨0, hlam⟩) B) k
  finalCode :=
    grsCode (Sum.elim (fun p : Fin lam × Fin k ↦ A p.1 p.2) B)
      (Sum.elim (fun p ↦ (kongTheta hlam hAB p.1 p.2)⁻¹) (fun _ ↦ 1)) (lam * k)
  readSet := fun _ ↦ Finset.univ.image Sum.inr
  reconstruct := fun rVec j ↦
    ∑ ℓ : Fin lam, ∑ i : Fin r, kongEta hlam hAB D ℓ i j *
      rVec ℓ ⟨Sum.inr i, Finset.mem_image_of_mem Sum.inr (Finset.mem_univ i)⟩

@[simp, grind =]
theorem kongRSGRSConvertibleCode_initCode {k r lam : ℕ} (hlam : 1 ≤ lam)
    {A : Fin lam → Fin k → F} {B : Fin r → F}
    (hAB : Function.Injective (Sum.elim (fun p : Fin lam × Fin k ↦ A p.1 p.2) B))
    (D : Fin lam → Matrix (Fin r) (Fin r) F) :
    (kongRSGRSConvertibleCode hlam hAB D).initCode =
      reedSolomonCode (Sum.elim (A ⟨0, hlam⟩) B) k := by rfl

@[simp, grind =]
theorem kongRSGRSConvertibleCode_finalCode {k r lam : ℕ} (hlam : 1 ≤ lam)
    {A : Fin lam → Fin k → F} {B : Fin r → F}
    (hAB : Function.Injective (Sum.elim (fun p : Fin lam × Fin k ↦ A p.1 p.2) B))
    (D : Fin lam → Matrix (Fin r) (Fin r) F) :
    (kongRSGRSConvertibleCode hlam hAB D).finalCode =
      grsCode (Sum.elim (fun p : Fin lam × Fin k ↦ A p.1 p.2) B)
        (Sum.elim (fun p ↦ (kongTheta hlam hAB p.1 p.2)⁻¹) (fun _ ↦ 1)) (lam * k) := by rfl

@[simp, grind =]
theorem kongRSGRSConvertibleCode_readSet {k r lam : ℕ} (hlam : 1 ≤ lam)
    {A : Fin lam → Fin k → F} {B : Fin r → F}
    (hAB : Function.Injective (Sum.elim (fun p : Fin lam × Fin k ↦ A p.1 p.2) B))
    (D : Fin lam → Matrix (Fin r) (Fin r) F) (ℓ : Fin lam) :
    (kongRSGRSConvertibleCode hlam hAB D).readSet ℓ = Finset.univ.image Sum.inr := by rfl

@[simp, grind =]
theorem kongRSGRSConvertibleCode_readAccessCost {k r lam : ℕ} (hlam : 1 ≤ lam)
    {A : Fin lam → Fin k → F} {B : Fin r → F}
    (hAB : Function.Injective (Sum.elim (fun p : Fin lam × Fin k ↦ A p.1 p.2) B))
    (D : Fin lam → Matrix (Fin r) (Fin r) F) :
    (kongRSGRSConvertibleCode hlam hAB D).readAccessCost = lam * r := by
  refine (kongRSGRSConvertibleCode hlam hAB D).readAccessCost_eq_mul_of_card_eq fun _ ↦ ?_
  rw [kongRSGRSConvertibleCode_readSet,
    Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]

@[simp, grind =]
theorem kongRSGRSConvertibleCode_accessCost {k r lam : ℕ} (hlam : 1 ≤ lam)
    {A : Fin lam → Fin k → F} {B : Fin r → F}
    (hAB : Function.Injective (Sum.elim (fun p : Fin lam × Fin k ↦ A p.1 p.2) B))
    (D : Fin lam → Matrix (Fin r) (Fin r) F) :
    (kongRSGRSConvertibleCode hlam hAB D).accessCost = lam * r + r := by
  rw [ConvertibleCode.accessCost_def, kongRSGRSConvertibleCode_readAccessCost]

/-- **Access-optimality of Kong's RS-to-GRS convertible code**: under `1 ≤ k`, `r ≤ k`, `2 ≤ lam`,
pairwise disjoint evaluation loci `A : Fin lam → Fin k → F` and `B : Fin r → F`, and invertible
matrices `D : Fin lam → Matrix (Fin r) (Fin r) F` satisfying
`vandermondeParity (A ℓ) r = D ℓ * vandermondeParity (A ⟨0, _⟩) r`,
`kongRSGRSConvertibleCode` is an access-optimal `(k + r, k; lam * k + r, lam * k)` MDS convertible
code. -/
theorem isAccessOptimal_kongRSGRSConvertibleCode [DecidableEq F]
    {k r lam : ℕ} (hk : 1 ≤ k) (hr : r ≤ k) (hlam : 2 ≤ lam)
    {A : Fin lam → Fin k → F} {B : Fin r → F}
    (hAB : Function.Injective (Sum.elim (fun p : Fin lam × Fin k ↦ A p.1 p.2) B))
    {D : Fin lam → Matrix (Fin r) (Fin r) F} (hD : ∀ ℓ : Fin lam, IsUnit (D ℓ))
    (hDA : ∀ ℓ : Fin lam,
      vandermondeParity (A ℓ) r = D ℓ * vandermondeParity (A ⟨0, Nat.le_of_lt hlam⟩) r) :
    (kongRSGRSConvertibleCode (Nat.le_of_lt hlam) hAB D).IsAccessOptimal := by
  set hlam1 : 1 ≤ lam := Nat.le_of_lt hlam
  have hαI : Function.Injective (Sum.elim (A ⟨0, hlam1⟩) B) := injective_sumElim_first hlam1 hAB
  rw [ConvertibleCode.isAccessOptimal_def, ConvertibleCode.isMDSConvertible_def]
  refine ⟨⟨hlam, ?_, ?_, ?_, ?_, fun c ↦ ?_⟩, le_min hr le_rfl,
    kongRSGRSConvertibleCode_readAccessCost hlam1 hAB D⟩
  · rw [kongRSGRSConvertibleCode_initCode]; exact finrank_reedSolomonCode hαI (by simp)
  · rw [kongRSGRSConvertibleCode_initCode]; exact isMDS_reedSolomonCode hαI hk (by simp)
  · rw [kongRSGRSConvertibleCode_finalCode]; exact finrank_grsCode hAB _ (by simp)
  · rw [kongRSGRSConvertibleCode_finalCode]; exact isMDS_grsCode hAB _ (by nlinarith) (by simp)
  · rw [kongRSGRSConvertibleCode_finalCode, mem_grsCode]
    have hex : ∀ ℓ : Fin lam, ∃ f : Polynomial.degreeLT F k,
        ∀ z : Fin k ⊕ Fin r, f.1.eval (Sum.elim (A ⟨0, hlam1⟩) B z) = (c ℓ).1 z := fun ℓ ↦ by
      obtain ⟨p, hp, hp_ev⟩ := mem_reedSolomonCode.mp (c ℓ).2
      exact ⟨⟨p, hp⟩, hp_ev⟩
    choose f hf using hex
    let g := kongPolyMergeEquiv hlam1 hAB f
    refine ⟨g.1, g.2, fun z ↦ ?_⟩
    rcases z with ⟨ℓ, i⟩ | j
    · simp only [Sum.elim_inl, ConvertibleCode.mergedWord_inl]
      rw [kongPolyMergeEquiv_eval_A, Units.inv_mul_cancel_left]
      exact hf ℓ (Sum.inl i)
    · simp only [Sum.elim_inr, Units.val_one, one_mul, ConvertibleCode.mergedWord_inr]
      change g.1.eval (B j) =
        ∑ ℓ : Fin lam, ∑ i : Fin r, kongEta hlam1 hAB D ℓ i j * (c ℓ).1 (Sum.inr i)
      rw [kongPolyMergeEquiv_eval_B hlam1 hAB hD hDA f j]
      refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      have hfi := hf ℓ (Sum.inr i)
      rw [Sum.elim_inr] at hfi; rw [hfi]

end KongPolynomialMerge

end Papers.arxiv_2508_06219
