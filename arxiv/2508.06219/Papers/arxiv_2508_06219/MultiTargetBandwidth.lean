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

public import Papers.arxiv_2508_06219.ExtendedPolynomialOptimality
public import Papers.arxiv_2508_06219.PiggybackingBandwidth

/-!
# Finite-Field Existence, Examples 3–4, and Multi-Target Bandwidth-Optimal Conversion

This module formalizes Section V.A (`journal.tex:1182`, `1256–1365`) and Section V.C
(`journal.tex:1412–1422`) of Vinayak Ramkumar, Xiangliang Kong, G. Yeswanth Sai, Myna Vajha, and
M. Nikhil Krishnan, *On MDS Convertible Codes in the Merge Regime* (`arXiv:2508.06219`):

1. Unconditional finite-field existence (`exists_isBandwidthOptimal_piggyback_of_sub_one_le_card`,
   `exists_isBandwidthOptimal_all_regimes`) and the `ZMod 23` witness for Examples 3–4
   (`exists_isBandwidthOptimal_examples_three_four_zmod_twenty_three`).
2. Prefix-block-reconstructible initial parity matrices (`IsPrefixBlockReconstructible`,
   `exists_isAccessOptimal_of_isPrefixBlockReconstructible`,
   `exists_isPrefixBlockReconstructible_of_sub_one_le_card`) for `q ≥ λk^I + rMax - 1`.
3. Simultaneous multi-target piggybacking from a single shared vector MDS initial code
   (`multiPiggybackAlpha`, `exists_isBandwidthOptimal_multiTarget_of_isPrefixBlockReconstructible`,
   `exists_isBandwidthOptimal_multiTarget_of_sub_one_le_card`, and `ZMod 13` / `GaloisField 2 4`
   witnesses).

## Main declarations

* `exists_isBandwidthOptimal_piggyback_of_sub_one_le_card`, `exists_isBandwidthOptimal_all_regimes`,
  `exists_isBandwidthOptimal_examples_three_four_zmod_twenty_three`, `IsPrefixBlockReconstructible`,
  `exists_isAccessOptimal_of_isPrefixBlockReconstructible`,
  `exists_isPrefixBlockReconstructible_of_sub_one_le_card`.
* `multiPiggybackAlpha`, `multiPiggybackAlpha_pos`, `multiPiggybackAlpha_le_prod`,
  `multiPiggybackAlpha_lt_prod_of_exists`,
  `exists_isBandwidthOptimal_multiTarget_of_isPrefixBlockReconstructible`,
  `exists_isBandwidthOptimal_multiTarget_of_sub_one_le_card`,
  `exists_isPrefixBlockReconstructible_and_multiTarget_zmod_thirteen`,
  `exists_isPrefixBlockReconstructible_and_multiTarget_galoisField_sixteen`.

## Source correspondence

* `journal.tex`: Section V.A (`journal.tex:1182`, `1256–1365`) and
  Section V.C (`journal.tex:1412–1422`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_06219

open TauCeti Coding
open scoped Matrix

/-! ### 1. Finite-field existence of bandwidth-optimal vector MDS convertible codes -/

section FiniteFieldExistence

/-- **Unconditional piggybacking bandwidth-optimality over fields of size `q ≥ n^F - 1`**:
for `1 ≤ rI < rF < kI` and `2 ≤ lam`, over any finite field `F` satisfying
`lam * kI + rF - 1 ≤ Fintype.card F`, there exists a bandwidth-optimal vector MDS convertible code
with reduced sub-packetization `α = piggybackAlpha rF rI = rF / gcd(rF, rI)`. -/
theorem exists_isBandwidthOptimal_piggyback_of_sub_one_le_card {F : Type*}
    [Field F] [Fintype F] {kI rI rF lam : ℕ}
    (hrI : 1 ≤ rI) (hrF : rI < rF) (hkI : rF < kI) (hlam : 2 ≤ lam)
    (hcard : lam * kI + rF - 1 ≤ Fintype.card F) :
    ∃ C : VectorConvertibleCode F kI rI rF lam (piggybackAlpha rF rI), C.IsBandwidthOptimal := by
  classical
  obtain ⟨P, hP⟩ := exists_isBlockReconstructible_of_sub_one_le_card (by omega) hkI.le hlam hcard
  exact ⟨piggybackVectorConvertibleCode hrI hrF hP,
    isBandwidthOptimal_piggybackVectorConvertibleCode hrI hrF hkI hlam hP⟩

/-- **All-regime bandwidth-optimal existence (`q ≥ max{kI + rI, λkI + rF} - 1`)**:
for any `1 ≤ kI`, `1 ≤ rI`, `1 ≤ rF`, `2 ≤ lam`, and any finite field `F` satisfying
`max (kI + rI) (lam * kI + rF) - 1 ≤ Fintype.card F`, there exists a bandwidth-optimal vector MDS
convertible code over `F` (with `α = 1` when `rF ≤ min kI rI` or `kI ≤ rF`, and
`α = rF / gcd(rF, rI)` when `rI < rF < kI`). -/
theorem exists_isBandwidthOptimal_all_regimes {F : Type*}
    [Field F] [Fintype F] {kI rI rF lam : ℕ}
    (hkI : 1 ≤ kI) (hrI : 1 ≤ rI) (hrF : 1 ≤ rF) (hlam : 2 ≤ lam)
    (hcard : max (kI + rI) (lam * kI + rF) - 1 ≤ Fintype.card F) :
    ∃ (α : ℕ) (C : VectorConvertibleCode F kI rI rF lam α), C.IsBandwidthOptimal := by
  classical
  by_cases hle_min : rF ≤ min kI rI
  · obtain ⟨C₀, hAO⟩ := exists_isAccessOptimal_of_max_sub_one_le_card hkI hle_min hlam hcard
    exact ⟨1, scalarToVectorConvertibleCode C₀,
      isBandwidthOptimal_scalarToVectorConvertibleCode_of_isAccessOptimal hAO⟩
  · by_cases hkI_le : kI ≤ rF
    · have _ : Nonempty (Fin kI) := ⟨⟨0, hkI⟩⟩
      have _ : Nonempty (Fin lam × Fin kI) := ⟨(⟨0, by omega⟩, ⟨0, hkI⟩)⟩
      have hlamkI : 1 ≤ lam * kI := Nat.mul_pos (by omega) hkI
      have hcard_left : kI + rI - 1 ≤ Fintype.card F :=
        (Nat.sub_le_sub_right (le_max_left (kI + rI) (lam * kI + rF)) 1).trans hcard
      have hcard_right : lam * kI + rF - 1 ≤ Fintype.card F :=
        (Nat.sub_le_sub_right (le_max_right (kI + rI) (lam * kI + rF)) 1).trans hcard
      obtain ⟨αI⟩ := Function.Embedding.nonempty_of_card_le
        (show Fintype.card (Fin (kI + rI - 1)) ≤ Fintype.card F by rwa [Fintype.card_fin])
      obtain ⟨αF⟩ := Function.Embedding.nonempty_of_card_le
        (show Fintype.card (Fin (lam * kI + rF - 1)) ≤ Fintype.card F by rwa [Fintype.card_fin])
      let eI : Fin kI ⊕ Fin rI ≃ Fin (kI + rI - 1) ⊕ Unit := Fintype.equivOfCardEq
        (by
          simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
          omega)
      let eF : (Fin lam × Fin kI) ⊕ Fin rF ≃ Fin (lam * kI + rF - 1) ⊕ Unit :=
        Fintype.equivOfCardEq
          (by
            simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
            omega)
      let C_I : LinearCode F (Fin kI ⊕ Fin rI) := reindex (doublyExtendedGRS αI 1 rI) eI
      let C_F : LinearCode F ((Fin lam × Fin kI) ⊕ Fin rF) :=
        reindex (doublyExtendedGRS αF 1 rF) eF
      have hrI_card : rI ≤ Fintype.card (Fin (kI + rI - 1)) := by
        rw [Fintype.card_fin]
        omega
      have hrF_card : rF ≤ Fintype.card (Fin (lam * kI + rF - 1)) := by
        rw [Fintype.card_fin]
        omega
      have hdimI : Module.finrank F C_I = kI := by
        rw [finrank_reindex,
          finrank_doublyExtendedGRS αI.injective 1 (Nat.le_succ_of_le hrI_card), Fintype.card_fin]
        omega
      have hMDS_I : IsMDS C_I := (isMDS_reindex_iff _ eI).mpr
        (isMDS_doublyExtendedGRS αI.injective 1 hrI_card)
      have hdimF : Module.finrank F C_F = lam * kI := by
        rw [finrank_reindex,
          finrank_doublyExtendedGRS αF.injective 1 (Nat.le_succ_of_le hrF_card), Fintype.card_fin]
        omega
      have hMDS_F : IsMDS C_F := (isMDS_reindex_iff _ eF).mpr
        (isMDS_doublyExtendedGRS αF.injective 1 hrF_card)
      exact ⟨1, scalarToVectorConvertibleCode (defaultConvertibleCode C_I C_F),
        isBandwidthOptimal_scalarToVectorConvertibleCode_defaultConvertibleCode
          hlam hdimI hMDS_I hdimF hMDS_F hkI_le⟩
    · have hrI_lt : rI < rF := by omega
      have hkI_gt : rF < kI := by omega
      have hcard' : lam * kI + rF - 1 ≤ Fintype.card F :=
        (Nat.sub_le_sub_right (le_max_right (kI + rI) (lam * kI + rF)) 1).trans hcard
      obtain ⟨C, hOpt⟩ :=
        exists_isBandwidthOptimal_piggyback_of_sub_one_le_card hrI hrI_lt hkI_gt hlam hcard'
      exact ⟨piggybackAlpha rF rI, C, hOpt⟩

/-- **Concrete `ZMod 23` witness for Examples 3 and 4 (`journal.tex:1256–1365`)**:
for `(lam = 2, k^I = 8, r^I = 2, r^F = 6)` (`n^F = 22`), over the prime field `ZMod 23`
(`q = 23 ≥ n^F - 1 = 21`), there exists a `(k^I, lam * k^I, r^F)`-block-reconstructible parity
matrix `P` whose modified piggybacking construction achieves `α = 3`, `β = 1`, read bandwidth `44`,
write bandwidth `18`, total bandwidth `62`, and `IsBandwidthOptimal`. -/
theorem exists_isBandwidthOptimal_examples_three_four_zmod_twenty_three :
    ∃ (F : Type) (_ : Field F) (P : Matrix (Fin (2 * 8)) (Fin 6) F)
      (C : VectorConvertibleCode F 8 2 6 2 3),
      Nat.card F = 23 ∧ IsBlockReconstructible 8 2 6 P ∧
      C.readBandwidth = 44 ∧ C.writeBandwidth = 18 ∧ C.bandwidthCost = 62 ∧
      C.IsBandwidthOptimal := by
  have _ : Fact (Nat.Prime 23) := ⟨by decide⟩
  obtain ⟨P, hP⟩ := exists_isBlockReconstructible_of_sub_one_le_card (F := ZMod 23)
    (kI := 8) (r := 6) (lam := 2) (by decide) (by decide) (by decide)
    (by
      rw [ZMod.card]
      decide)
  have hα : piggybackAlpha 6 2 = 3 := by
    rw [piggybackAlpha_def]
    decide
  let eα : Fin (piggybackAlpha 6 2) ≃ Fin 3 := finCongr hα
  let C₀ := piggybackVectorConvertibleCode (by decide : 1 ≤ 2) (by decide : 2 < 6) hP
  let C : VectorConvertibleCode (ZMod 23) 8 2 6 2 3 := reindexVectorConvertibleCode C₀ eα
  obtain ⟨_, _, hRB₀, hWB₀, hBC₀, hOpt₀⟩ := isBandwidthOptimal_piggyback_example hP
  exact ⟨ZMod 23, inferInstance, P, C, Nat.card_zmod 23, hP,
    (readBandwidth_reindexVectorConvertibleCode C₀ eα).trans hRB₀,
    (writeBandwidth_reindexVectorConvertibleCode C₀ eα).trans hWB₀,
    (bandwidthCost_reindexVectorConvertibleCode C₀ eα).trans hBC₀,
    isBandwidthOptimal_reindexVectorConvertibleCode hOpt₀ eα⟩

end FiniteFieldExistence

/-! ### 2. Prefix-block-reconstructible initial parity matrices (`q ≥ λk^I + rMax - 1`) -/

section PrefixBlockReconstructible

/-- A `kI × rMax` initial parity matrix `P_I` is **`(kI, lam * kI, rMax)`-prefix-block-
reconstructible** (`journal.tex:1416–1419`) if `1 ≤ lam`, `P_I` is superregular, and for every
intermediate redundancy `1 ≤ r' ≤ rMax`, the `r'`-column prefix `P_I.submatrix id (Fin.castLE hr')`
right-factors every `kI`-row block of some superregular `(lam * kI) × r'` final parity matrix
`P_F`. -/
def IsPrefixBlockReconstructible {F : Type*} [CommRing F]
    (kI lam rMax : ℕ) (P_I : Matrix (Fin kI) (Fin rMax) F) : Prop :=
  1 ≤ lam ∧ P_I.IsSuperregular ∧
    ∀ (r' : ℕ), 1 ≤ r' → ∀ (hr' : r' ≤ rMax),
      ∃ P_F : Matrix (Fin (lam * kI)) (Fin r') F, P_F.IsSuperregular ∧
        ∀ ℓ : Fin lam, ∃ T : Matrix (Fin r') (Fin r') F,
          rowBlock P_F ℓ = P_I.submatrix id (Fin.castLE hr') * T

/-- Definitional unfolding of `IsPrefixBlockReconstructible`. -/
theorem isPrefixBlockReconstructible_def {F : Type*} [CommRing F]
    (kI lam rMax : ℕ) (P_I : Matrix (Fin kI) (Fin rMax) F) :
    IsPrefixBlockReconstructible kI lam rMax P_I ↔
      1 ≤ lam ∧ P_I.IsSuperregular ∧
        ∀ (r' : ℕ), 1 ≤ r' → ∀ (hr' : r' ≤ rMax),
          ∃ P_F : Matrix (Fin (lam * kI)) (Fin r') F, P_F.IsSuperregular ∧
            ∀ ℓ : Fin lam, ∃ T : Matrix (Fin r') (Fin r') F,
              rowBlock P_F ℓ = P_I.submatrix id (Fin.castLE hr') * T := by rfl

@[simp, grind =]
theorem isPrefixBlockReconstructible_iff {F : Type*} [CommRing F]
    (kI lam rMax : ℕ) (P_I : Matrix (Fin kI) (Fin rMax) F) :
    IsPrefixBlockReconstructible kI lam rMax P_I ↔
      1 ≤ lam ∧ P_I.IsSuperregular ∧
        ∀ (r' : ℕ), 1 ≤ r' → ∀ (hr' : r' ≤ rMax),
          ∃ P_F : Matrix (Fin (lam * kI)) (Fin r') F, P_F.IsSuperregular ∧
            ∀ ℓ : Fin lam, ∃ T : Matrix (Fin r') (Fin r') F,
              rowBlock P_F ℓ = P_I.submatrix id (Fin.castLE hr') * T := by rfl

namespace IsPrefixBlockReconstructible

variable {F : Type*} [CommRing F] {kI lam rMax : ℕ} {P_I : Matrix (Fin kI) (Fin rMax) F}

/-- Lower bound `1 ≤ lam` of a prefix-block-reconstructible initial parity matrix. -/
theorem one_le_lam (hP : IsPrefixBlockReconstructible kI lam rMax P_I) : 1 ≤ lam := by exact hP.1

/-- Superregularity of a prefix-block-reconstructible initial parity matrix `P_I`. -/
theorem isSuperregular (hP : IsPrefixBlockReconstructible kI lam rMax P_I) :
    P_I.IsSuperregular := by exact hP.2.1

/-- Existence of a superregular `(lam * kI) × r'` final parity matrix right-factored by the first
`r'` columns of `P_I`. -/
theorem exists_final (hP : IsPrefixBlockReconstructible kI lam rMax P_I)
    {r' : ℕ} (hr'1 : 1 ≤ r') (hr' : r' ≤ rMax) :
    ∃ P_F : Matrix (Fin (lam * kI)) (Fin r') F, P_F.IsSuperregular ∧
      ∀ ℓ : Fin lam, ∃ T : Matrix (Fin r') (Fin r') F,
        rowBlock P_F ℓ = P_I.submatrix id (Fin.castLE hr') * T := by exact hP.2.2 r' hr'1 hr'

end IsPrefixBlockReconstructible

/-- **Scalar access-optimal merging for all prefix redundancies (`journal.tex:1418`)**:
from a single `(kI, lam * kI, rMax)`-prefix-block-reconstructible initial parity matrix `P_I`,
the fixed initial `[kI + rMax, kI]` MDS code `(Matrix.fromCols 1 P_I).generatedBy` merges
access-optimally into a `[lam * kI + r', lam * kI]` MDS code for every `1 ≤ r' ≤ min kI rMax`. -/
theorem exists_isAccessOptimal_of_isPrefixBlockReconstructible {F : Type*}
    [Field F] [DecidableEq F] {kI lam rMax : ℕ} (hkI : 1 ≤ kI) (hlam : 2 ≤ lam)
    {P_I : Matrix (Fin kI) (Fin rMax) F}
    (hP : IsPrefixBlockReconstructible kI lam rMax P_I) :
    ∀ r' : ℕ, 1 ≤ r' → r' ≤ min kI rMax →
      ∃ C : ConvertibleCode F kI rMax r' lam,
        C.initCode = (Matrix.fromCols (1 : Matrix (Fin kI) (Fin kI) F) P_I).generatedBy ∧
        C.IsAccessOptimal := by
  intro r' hr'1 hr'
  have hr'_max : r' ≤ rMax := hr'.trans (min_le_right kI rMax)
  obtain ⟨P_F, hPF_sr, hPF_fac⟩ := hP.exists_final hr'1 hr'_max
  choose T hT using hPF_fac
  have _ : Nonempty (Fin kI) := ⟨⟨0, hkI⟩⟩
  have _ : Nonempty (Fin lam × Fin kI) := ⟨(⟨0, by omega⟩, ⟨0, hkI⟩)⟩
  let C : ConvertibleCode F kI rMax r' lam :=
    { initCode := (Matrix.fromCols (1 : Matrix (Fin kI) (Fin kI) F) P_I).generatedBy
      finalCode := (Matrix.fromCols (1 : Matrix (Fin lam × Fin kI) (Fin lam × Fin kI) F)
        (P_F.submatrix finProdFinEquiv id)).generatedBy
      readSet := fun _ ↦ Finset.univ.image fun u : Fin r' ↦ Sum.inr (Fin.castLE hr'_max u)
      reconstruct := fun rVec j ↦
        ∑ ℓ : Fin lam, ∑ u : Fin r',
          rVec ℓ ⟨Sum.inr (Fin.castLE hr'_max u),
            Finset.mem_image_of_mem _ (Finset.mem_univ u)⟩ * T ℓ u j }
  have hMDS : C.IsMDSConvertible := by
    rw [ConvertibleCode.isMDSConvertible_def]
    refine ⟨hlam, ?_, ?_, ?_, ?_, fun c ↦ ?_⟩
    · change Module.finrank F
        (Matrix.fromCols (1 : Matrix (Fin kI) (Fin kI) F) P_I).generatedBy = kI
      rw [finrank_generatedBy_one_fromCols, Fintype.card_fin]
    · exact (isMDS_generatedBy_one_fromCols_iff_isSuperregular P_I).mpr hP.isSuperregular
    · change Module.finrank F
        (Matrix.fromCols (1 : Matrix (Fin lam × Fin kI) (Fin lam × Fin kI) F)
          (P_F.submatrix finProdFinEquiv id)).generatedBy = lam * kI
      rw [finrank_generatedBy_one_fromCols, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    · exact (isMDS_generatedBy_one_fromCols_iff_isSuperregular _).mpr
        (hPF_sr.submatrix finProdFinEquiv.injective Function.injective_id)
    · refine Matrix.mem_generatedBy_iff.mpr
        ⟨fun p ↦ (c p.1 : Fin kI ⊕ Fin rMax → F) (Sum.inl p.2), ?_⟩
      ext (p | j)
      · simp [ConvertibleCode.mergedWord_inl]
      · rw [ConvertibleCode.mergedWord_inr]
        simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type,
          Matrix.fromCols_apply_inr, Matrix.submatrix_apply, id_eq, C]
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        have hinr := eq_vecMul_of_mem_generatedBy_one_fromCols (c ℓ).2
        calc ∑ t : Fin kI,
              (c ℓ : Fin kI ⊕ Fin rMax → F) (Sum.inl t) * P_F (finProdFinEquiv (ℓ, t)) j
            = ∑ t : Fin kI, (c ℓ : Fin kI ⊕ Fin rMax → F) (Sum.inl t) *
                (P_I.submatrix id (Fin.castLE hr'_max) * T ℓ) t j :=
              Finset.sum_congr rfl fun t _ ↦ by rw [apply_finProdFinEquiv P_F ℓ t j, hT ℓ]
          _ = ∑ u : Fin r', (∑ t : Fin kI,
                (c ℓ : Fin kI ⊕ Fin rMax → F) (Sum.inl t) * P_I t (Fin.castLE hr'_max u)) *
                T ℓ u j := by
              simp_rw [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Finset.mul_sum, ← mul_assoc]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun u _ ↦ (Finset.sum_mul _ _ _).symm
          _ = ∑ u : Fin r',
                (c ℓ : Fin kI ⊕ Fin rMax → F) (Sum.inr (Fin.castLE hr'_max u)) * T ℓ u j :=
              Finset.sum_congr rfl fun u _ ↦ by
                have hu := congrFun hinr (Fin.castLE hr'_max u)
                simpa only [Function.comp_apply, Matrix.vecMul, dotProduct] using
                  congrArg (· * T ℓ u j) hu
  refine ⟨C, rfl, hMDS.isAccessOptimal_of_card_readSet_le hr' fun _ ↦ ?_⟩
  exact Finset.card_image_le.trans (by simp)

/-- **Unconditional finite-field existence of prefix-block-reconstructible parity matrices
(`q ≥ λk^I + rMax - 1`, `journal.tex:1416–1420`)**: for `1 ≤ kI`, `1 ≤ rMax`, and `2 ≤ lam`, over
any finite field `F` satisfying `lam * kI + rMax - 1 ≤ Fintype.card F`, placing the doubly-extended
point at infinity at parity index `0` (`infZeroSysParity`) yields a
`(kI, lam * kI, rMax)`-prefix-block-reconstructible initial parity matrix `P_I`. -/
theorem exists_isPrefixBlockReconstructible_of_sub_one_le_card {F : Type*}
    [Field F] [Fintype F] {kI lam rMax : ℕ}
    (hkI : 1 ≤ kI) (hrMax : 1 ≤ rMax) (hlam : 2 ≤ lam)
    (hcard : lam * kI + rMax - 1 ≤ Fintype.card F) :
    ∃ P_I : Matrix (Fin kI) (Fin rMax) F, IsPrefixBlockReconstructible kI lam rMax P_I := by
  classical
  have hlam1 : 1 ≤ lam := by omega
  by_cases hrMax1 : rMax = 1
  · subst hrMax1
    let P_I : Matrix (Fin kI) (Fin 1) F := Matrix.of fun _ _ ↦ 1
    have hones_sr : ∀ m : ℕ, (Matrix.of fun (_ : Fin m) (_ : Fin 1) ↦ (1 : F)).IsSuperregular :=
      fun m ↦ (Matrix.isSuperregular_def _).mpr fun s f g _ hg ↦ by
        rcases s with _ | _ | s'
        · simp
        · rw [Matrix.det_fin_one]
          simp
        · exfalso
          have h01 : (0 : Fin (s' + 2)) = 1 := hg (Subsingleton.elim (g 0) (g 1))
          have hval : (0 : ℕ) = 1 := by simpa using congrArg Fin.val h01
          exact Nat.zero_ne_one hval
    refine ⟨P_I, ?_⟩
    rw [isPrefixBlockReconstructible_iff]
    refine ⟨hlam1, hones_sr kI, fun r' hr'1 hr' ↦ ?_⟩
    have hr'_eq : r' = 1 := by omega
    subst hr'_eq
    refine ⟨Matrix.of fun _ _ ↦ 1, hones_sr (lam * kI), fun ℓ ↦ ⟨1, ?_⟩⟩
    rw [Matrix.mul_one]
    ext t j
    rw [rowBlock_apply, Matrix.submatrix_apply, id_eq]
    simp [P_I]
  · have hrMax2 : 2 ≤ rMax := by omega
    have _ : Nonempty (Fin kI) := ⟨⟨0, hkI⟩⟩
    have _ : Nonempty (Fin lam × Fin kI) := ⟨(⟨0, hlam1⟩, ⟨0, hkI⟩)⟩
    obtain ⟨γ, hγ⟩ := IsCyclic.exists_generator (α := Fˣ)
    let A := primitiveLocusA γ kI lam
    let A₀ := A ⟨0, hlam1⟩
    let B := primitiveLocusBF γ kI (rMax - 1) lam
    have hAB_inj : Function.Injective (Sum.elim (fun p : Fin lam × Fin kI ↦ A p.1 p.2) B) :=
      injective_sumElim_primitiveLocusA_primitiveLocusBF hγ (by omega : 1 ≤ rMax - 1)
        (by omega : lam * kI + (rMax - 1) ≤ Fintype.card F)
    have hA₀B_inj : Function.Injective (Sum.elim A₀ B) :=
      injective_sumElim_first hlam1 hAB_inj
    let P_I : Matrix (Fin kI) (Fin rMax) F := infZeroSysParity rMax hrMax A₀ B
    have hPI_sr : P_I.IsSuperregular := isSuperregular_infZeroSysParity hrMax hA₀B_inj
    refine ⟨P_I, ?_⟩
    rw [isPrefixBlockReconstructible_iff]
    refine ⟨hlam1, hPI_sr, fun r' hr'1 hr' ↦ ?_⟩
    let f := polyElimPoly (by omega : r' - 1 ≤ rMax - 1) B
    let B' : Fin (r' - 1) → F := fun m ↦ B (Fin.castLE (by omega) m)
    have hAB'_inj : Function.Injective (Sum.elim (fun p : Fin lam × Fin kI ↦ A p.1 p.2) B') := by
      rintro (p₁ | m₁) (p₂ | m₂) h
      · exact congrArg Sum.inl (Sum.inl_injective (hAB_inj (by simpa using h)))
      · exact False.elim (Sum.inl_ne_inr (hAB_inj h))
      · exact False.elim (Sum.inr_ne_inl (hAB_inj h))
      · exact congrArg Sum.inr (Fin.castLE_injective _ (Sum.inr_injective (hAB_inj h)))
    let dRow : Fin lam × Fin kI → F := fun p ↦ f.eval (A₀ p.2)
    have hdRow_unit : ∀ p : Fin lam × Fin kI, IsUnit (dRow p) := fun p ↦
      (eval_polyElimPoly_inl_ne_zero (by omega : r' - 1 ≤ rMax - 1) hA₀B_inj p.2).isUnit
    let P_F_prod : Matrix (Fin lam × Fin kI) (Fin r') F :=
      Matrix.diagonal dRow * infZeroSysParity r' hr'1 (fun p : Fin lam × Fin kI ↦ A p.1 p.2) B'
    have hPF_prod_sr : P_F_prod.IsSuperregular :=
      (isSuperregular_infZeroSysParity hr'1 hAB'_inj).diagonal_mul hdRow_unit
    let P_F : Matrix (Fin (lam * kI)) (Fin r') F := P_F_prod.submatrix finProdFinEquiv.symm id
    have hPF_sr : P_F.IsSuperregular :=
      hPF_prod_sr.submatrix finProdFinEquiv.symm.injective Function.injective_id
    refine ⟨P_F, hPF_sr, fun ℓ ↦ ?_⟩
    let HB' := infZeroParityMatrix r' hr'1 B'
    have hHB' : IsUnit HB' := isUnit_infZeroParityMatrix hr'1 (hAB'_inj.comp Sum.inr_injective)
    have hHB'_mul_inv : HB' * HB'⁻¹ = 1 :=
      Matrix.mul_nonsing_inv HB' ((Matrix.isUnit_iff_isUnit_det HB').mp hHB')
    let S := Matrix.diagonal fun q : Fin r' ↦
      if hq : q.1 = 0 then (1 : F) else f.eval (B ⟨q.1 - 1, by omega⟩)
    let SInv := Matrix.diagonal fun q : Fin r' ↦
      (if hq : q.1 = 0 then (1 : F) else f.eval (B ⟨q.1 - 1, by omega⟩))⁻¹
    have hSInv_S : SInv * S = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext a b
      simp only [Matrix.diagonal_apply, Matrix.one_apply]
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte]
        by_cases ha0 : a.1 = 0
        · simp [ha0]
        · simp only [ha0, ↓reduceDIte]
          exact inv_mul_cancel₀ (eval_polyElimPoly_inr_ne_zero (by omega : r' - 1 ≤ rMax - 1)
            hA₀B_inj (j := ⟨a.1 - 1, by omega⟩) (by
              dsimp
              omega))
      · simp [hab]
    let Dℓ := primitiveDiagD γ kI r' lam ℓ
    let Tℓ : Matrix (Fin r') (Fin r') F := S * HB'ᵀ * Dℓ * (HB'⁻¹)ᵀ
    refine ⟨Tℓ, ?_⟩
    have hsub := submatrix_infZeroSysParity_eq hr'1 hr' hA₀B_inj
    have hHB'_tr : (HB'⁻¹)ᵀ * HB'ᵀ = 1 := by
      rw [← Matrix.transpose_mul, hHB'_mul_inv, Matrix.transpose_one]
    have hDA : (vandermondeParity (A ℓ) r')ᵀ = (vandermondeParity A₀ r')ᵀ * Dℓ := by
      have h1 := congrArg Matrix.transpose
        (vandermondeParity_primitiveLocusA_eq (k := kI) (rF := r') γ hlam1 ℓ)
      rwa [Matrix.transpose_mul, primitiveDiagD_def, Matrix.diagonal_transpose,
        ← primitiveDiagD_def] at h1
    have hrowBlock : rowBlock P_F ℓ =
        Matrix.diagonal (fun i : Fin kI ↦ f.eval (A₀ i)) * infZeroSysParity r' hr'1 (A ℓ) B' := by
      ext t q
      rw [← apply_finProdFinEquiv P_F ℓ t q]
      simp only [P_F, P_F_prod, Matrix.submatrix_apply, id_eq, Equiv.symm_apply_apply,
        Matrix.diagonal_mul, dRow]
      congr 1
      simp only [infZeroSysParity_def, Matrix.neg_apply, Matrix.mul_apply,
        Matrix.transpose_apply, vandermondeParity_apply]
    rw [hrowBlock, show P_I = infZeroSysParity rMax hrMax A₀ B from rfl, hsub]
    calc Matrix.diagonal (fun i : Fin kI ↦ f.eval (A₀ i)) * infZeroSysParity r' hr'1 (A ℓ) B'
        = Matrix.diagonal (fun i : Fin kI ↦ f.eval (A₀ i)) *
            (-((vandermondeParity A₀ r')ᵀ * Dℓ * (HB'⁻¹)ᵀ)) := by
          rw [infZeroSysParity_def, hDA]
      _ = Matrix.diagonal (fun i : Fin kI ↦ f.eval (A₀ i)) *
            (-((vandermondeParity A₀ r')ᵀ * ((HB'⁻¹)ᵀ * HB'ᵀ) * Dℓ * (HB'⁻¹)ᵀ)) := by
          rw [hHB'_tr, Matrix.mul_one]
      _ = Matrix.diagonal (fun i : Fin kI ↦ f.eval (A₀ i)) *
            infZeroSysParity r' hr'1 A₀ B' * (SInv * S) * (HB'ᵀ * Dℓ * (HB'⁻¹)ᵀ) := by
          rw [hSInv_S, Matrix.mul_one, infZeroSysParity_def]
          simp only [HB', Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = (Matrix.diagonal (fun i : Fin kI ↦ f.eval (A₀ i)) *
            infZeroSysParity r' hr'1 A₀ B' * SInv) * Tℓ := by
          simp only [Tℓ, Matrix.mul_assoc]

end PrefixBlockReconstructible

/-! ### 3. Simultaneous multi-target bandwidth-optimal piggybacking (`Section V.C`) -/

section MultiTargetBandwidth

/-- Multi-target piggybacking sub-packetization level
`α = ∏_{r ∈ rs} (r / Nat.gcd r rI)` (`journal.tex:1421`). -/
def multiPiggybackAlpha (rI : ℕ) (rs : List ℕ) : ℕ :=
  (rs.map fun r ↦ piggybackAlpha r rI).prod

/-- Definitional unfolding of `multiPiggybackAlpha`. -/
theorem multiPiggybackAlpha_def (rI : ℕ) (rs : List ℕ) :
    multiPiggybackAlpha rI rs = (rs.map fun r ↦ piggybackAlpha r rI).prod := by rfl

@[simp, grind =]
theorem multiPiggybackAlpha_nil (rI : ℕ) : multiPiggybackAlpha rI [] = 1 := by rfl

@[simp, grind =]
theorem multiPiggybackAlpha_cons (rI r : ℕ) (rs : List ℕ) :
    multiPiggybackAlpha rI (r :: rs) = piggybackAlpha r rI * multiPiggybackAlpha rI rs := by
  simp [multiPiggybackAlpha]

/-- Positivity `1 ≤ multiPiggybackAlpha rI rs` when every target redundancy `r ∈ rs` is positive. -/
theorem multiPiggybackAlpha_pos {rI : ℕ} {rs : List ℕ} (hrs : ∀ r ∈ rs, 0 < r) :
    1 ≤ multiPiggybackAlpha rI rs := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    rw [multiPiggybackAlpha_cons]
    exact Nat.mul_pos (one_le_piggybackAlpha (hrs r List.mem_cons_self))
      (ih fun r' hr' ↦ hrs r' (List.mem_cons_of_mem r hr'))

/-- Each target's single-target sub-packetization `piggybackAlpha r rI` divides
`multiPiggybackAlpha rI rs`. -/
theorem piggybackAlpha_dvd_multiPiggybackAlpha {rI r : ℕ} {rs : List ℕ} (hr : r ∈ rs) :
    piggybackAlpha r rI ∣ multiPiggybackAlpha rI rs :=
  List.dvd_prod (List.mem_map.mpr ⟨r, hr, rfl⟩)

/-- Upper bound `multiPiggybackAlpha rI rs ≤ rs.prod` comparing our sub-packetization level
`∏_{i=1}^s (r_i / gcd(r^I, r_i))` against Maturana–Rashmi's `∏_{i=1}^s r_i`. -/
theorem multiPiggybackAlpha_le_prod (rI : ℕ) (rs : List ℕ) :
    multiPiggybackAlpha rI rs ≤ rs.prod := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    rw [multiPiggybackAlpha_cons, List.prod_cons, piggybackAlpha_def]
    exact Nat.mul_le_mul (Nat.div_le_self r _) ih

/-- **Strict sub-packetization reduction over Maturana–Rashmi**: whenever every target in `rs` is
positive and at least one target `r ∈ rs` satisfies `1 < Nat.gcd r rI`,
`multiPiggybackAlpha rI rs < rs.prod`. -/
theorem multiPiggybackAlpha_lt_prod_of_exists {rI : ℕ} {rs : List ℕ}
    (hrs : ∀ r ∈ rs, 0 < r) (hex : ∃ r ∈ rs, 1 < Nat.gcd r rI) :
    multiPiggybackAlpha rI rs < rs.prod := by
  induction rs with
  | nil =>
    obtain ⟨_, h, _⟩ := hex
    cases h
  | cons r rs ih =>
    rw [multiPiggybackAlpha_cons, List.prod_cons]
    have hr_pos : 0 < r := hrs r List.mem_cons_self
    have hrs_tail : ∀ r' ∈ rs, 0 < r' := fun r' hr' ↦ hrs r' (List.mem_cons_of_mem r hr')
    rcases List.mem_cons.mp (hex.choose_spec.1) with h_eq | htail
    · have hg : 1 < Nat.gcd r rI := h_eq ▸ hex.choose_spec.2
      have hlt : piggybackAlpha r rI < r := by
        rw [piggybackAlpha_def]
        exact Nat.div_lt_self hr_pos hg
      exact Nat.mul_lt_mul_of_lt_of_le' hlt
        (multiPiggybackAlpha_le_prod rI rs) (multiPiggybackAlpha_pos hrs_tail)
    · have hlt_tail : multiPiggybackAlpha rI rs < rs.prod :=
        ih hrs_tail ⟨hex.choose, htail, hex.choose_spec.2⟩
      exact Nat.mul_lt_mul_of_le_of_lt
        (by
          rw [piggybackAlpha_def]
          exact Nat.div_le_self r _) hlt_tail hr_pos

private abbrev MultiSlice (rI : ℕ) (rs : List ℕ) : Type :=
  (t : Fin rs.length) → Fin (piggybackAlpha (rs.get t) rI)

private def multiSliceConsEquiv (rI r : ℕ) (rs : List ℕ) :
    MultiSlice rI (r :: rs) ≃ Fin (piggybackAlpha r rI) × MultiSlice rI rs where
  toFun j := (j 0, fun t ↦ j t.succ)
  invFun pq := Fin.cases pq.1 pq.2
  left_inv _j := funext fun t ↦ Fin.cases rfl (fun _ ↦ rfl) t
  right_inv _ := Prod.ext rfl rfl

private def multiSliceEquiv (rI : ℕ) : (rs : List ℕ) →
    MultiSlice rI rs ≃ Fin (multiPiggybackAlpha rI rs)
  | [] =>
    { toFun := fun _ ↦ ⟨0, Nat.zero_lt_one⟩
      invFun := fun _ t ↦ Fin.elim0 t
      left_inv := fun _ ↦ funext fun t ↦ Fin.elim0 t
      right_inv := fun idx ↦ Fin.ext (Nat.lt_one_iff.mp idx.2).symm }
  | r :: rs =>
    (multiSliceConsEquiv rI r rs).trans <|
      (Equiv.prodCongr (Equiv.refl _) (multiSliceEquiv rI rs)).trans <|
        finProdFinEquiv.trans <|
          finCongr (multiPiggybackAlpha_cons rI r rs).symm

private def updateMultiSlice {rI : ℕ} {rs : List ℕ} (j : MultiSlice rI rs)
    (t : Fin rs.length) (v : Fin (piggybackAlpha (rs.get t) rI)) : MultiSlice rI rs :=
  fun t' ↦ if h : t' = t then h ▸ v else j t'

private lemma updateMultiSlice_self {rI : ℕ} {rs : List ℕ} (j : MultiSlice rI rs)
    (t : Fin rs.length) (v : Fin (piggybackAlpha (rs.get t) rI)) :
    updateMultiSlice j t v t = v := by simp [updateMultiSlice]

private lemma updateMultiSlice_of_ne {rI : ℕ} {rs : List ℕ} (j : MultiSlice rI rs)
    {t t' : Fin rs.length} (h : t' ≠ t) (v : Fin (piggybackAlpha (rs.get t) rI)) :
    updateMultiSlice j t v t' = j t' := by simp [updateMultiSlice, h]

private lemma updateMultiSlice_updateMultiSlice {rI : ℕ} {rs : List ℕ} (j : MultiSlice rI rs)
    (t : Fin rs.length) (v₁ v₂ : Fin (piggybackAlpha (rs.get t) rI)) :
    updateMultiSlice (updateMultiSlice j t v₁) t v₂ = updateMultiSlice j t v₂ := by
  ext t'
  by_cases h : t' = t
  · subst h
    simp [updateMultiSlice]
  · simp [updateMultiSlice, h]

private lemma updateMultiSlice_eq_self {rI : ℕ} {rs : List ℕ} (j : MultiSlice rI rs)
    (t : Fin rs.length) :
    updateMultiSlice j t (j t) = j := by
  ext t'
  by_cases h : t' = t
  · subst h
    simp [updateMultiSlice]
  · simp [updateMultiSlice, h]

private lemma sum_val_updateMultiSlice_lt {rI : ℕ} {rs : List ℕ} (j : MultiSlice rI rs)
    (t : Fin rs.length) {v : Fin (piggybackAlpha (rs.get t) rI)} (hv : v.1 < (j t).1) :
    (∑ t' : Fin rs.length, (updateMultiSlice j t v t').1) < ∑ t' : Fin rs.length, (j t').1 := by
  refine Finset.sum_lt_sum (fun t' _ ↦ ?_) ⟨t, Finset.mem_univ t, ?_⟩
  · by_cases h : t' = t
    · subst h
      rw [updateMultiSlice_self]
      exact hv.le
    · rw [updateMultiSlice_of_ne j h]
  · rw [updateMultiSlice_self]
    exact hv

private lemma isVectorMDS_of_triangular_encode {F κ : Type*} [Field F] [Fintype κ] [Nonempty κ]
    {rI r : ℕ} {rs : List ℕ} (hα_pos : 1 ≤ multiPiggybackAlpha rI rs)
    {P : Matrix κ (Fin r) F} (hP : P.IsSuperregular)
    {res : (κ → MultiSlice rI rs → F) → Fin r → MultiSlice rI rs → F}
    (htri : ∀ (m : κ → MultiSlice rI rs → F) (j : MultiSlice rI rs),
      (∀ j' : MultiSlice rI rs,
        (∑ s : Fin rs.length, (j' s).1) < (∑ s : Fin rs.length, (j s).1) → ∀ x : κ, m x j' = 0) →
      ∀ u : Fin r, res m u j = 0)
    (enc : (κ → MultiSlice rI rs → F) →ₗ[F]
      (κ ⊕ Fin r → Fin (multiPiggybackAlpha rI rs) → F))
    (henc_inl : ∀ m x j, enc m (Sum.inl x) (multiSliceEquiv rI rs j) = m x j)
    (henc_inr : ∀ m u j, enc m (Sum.inr u) (multiSliceEquiv rI rs j) =
      (∑ x : κ, m x j * P x u) + res m u j) :
    IsVectorMDS (Fintype.card κ) (LinearMap.range enc) := by
  classical
  have hk_pos : 1 ≤ Fintype.card κ := Fintype.card_pos
  have hcard : Fintype.card κ ≤ Fintype.card (κ ⊕ Fin r) := by
    rw [Fintype.card_sum, Fintype.card_fin]
    omega
  have hinj : Function.Injective enc := fun m₁ m₂ h12 ↦ funext fun x ↦ funext fun j ↦ by
    simpa only [henc_inl] using congrFun (congrFun h12 (Sum.inl x)) (multiSliceEquiv rI rs j)
  have hcard_J : Fintype.card (MultiSlice rI rs) = multiPiggybackAlpha rI rs := by
    simpa using Fintype.card_congr (multiSliceEquiv rI rs)
  have hdim : Module.finrank F (LinearMap.range enc) =
      Fintype.card κ * multiPiggybackAlpha rI rs := by
    rw [← (LinearEquiv.ofInjective _ hinj).finrank_eq, Module.finrank_pi_fintype,
      Finset.sum_const, Finset.card_univ, Module.finrank_fintype_fun_eq_card, hcard_J, smul_eq_mul]
  refine isVectorMDS_of_vanish_eq_zero hα_pos hk_pos hcard hdim fun s hs c hc h0 ↦ ?_
  obtain ⟨m, rfl⟩ := LinearMap.mem_range.mp hc
  let C_sys : LinearCode F (κ ⊕ Fin r) := (Matrix.fromCols (1 : Matrix κ κ F) P).generatedBy
  have hMDS_sys : IsMDS C_sys := (isMDS_generatedBy_one_fromCols_iff_isSuperregular P).mpr hP
  have hinfo : IsInformationSet C_sys (s : Set (κ ⊕ Fin r)) :=
    (isMDS_iff_forall_isInformationSet hMDS_sys.ne_bot).mp hMDS_sys _
      (by rw [Set.ncard_coe_finset, hs, finrank_generatedBy_one_fromCols])
  have hsys_vanish : ∀ v : κ → F,
      (∀ u ∈ s, (v ᵥ* Matrix.fromCols (1 : Matrix κ κ F) P) u = 0) → v = 0 :=
    fun v hv ↦ funext fun x ↦ by
      have heq : (⟨v ᵥ* Matrix.fromCols 1 P, Matrix.mem_generatedBy_iff.mpr ⟨v, rfl⟩⟩ :
          C_sys) = 0 := hinfo.ext fun u ↦ hv u.1 u.2
      simpa using congrFun (congrArg Subtype.val heq) (Sum.inl x)
  have h_ind : ∀ (w : ℕ) (j : MultiSlice rI rs),
      (∑ t : Fin rs.length, (j t).1) = w → ∀ x : κ, m x j = 0 := by
    intro w
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      intro j hjw
      refine congrFun (hsys_vanish (fun x ↦ m x j) fun u hu ↦ ?_)
      have hcu : enc m u (multiSliceEquiv rI rs j) = 0 :=
        congrFun (h0 u hu) (multiSliceEquiv rI rs j)
      rcases u with x | i
      · rw [henc_inl] at hcu
        simpa [Matrix.vecMul_fromCols, Matrix.vecMul_one] using hcu
      · rw [henc_inr, htri m j (fun j' hj' ↦ ih _ (hjw ▸ hj') j' rfl) i, add_zero] at hcu
        simpa [Matrix.vecMul_fromCols, Matrix.vecMul, dotProduct] using hcu
  have hm0 : m = 0 := funext fun x ↦ funext fun j ↦ h_ind _ j rfl x
  rw [hm0, map_zero]

private def multiPigTerm {F : Type*} [CommRing F] {kI rI rMax : ℕ} (hrI : 1 ≤ rI)
    {rs : List ℕ} (hrs : ∀ r ∈ rs, rI < r ∧ r < kI ∧ r ≤ rMax)
    (P_I : Matrix (Fin kI) (Fin rMax) F) (t : Fin rs.length) (i : Fin rI)
    (j : MultiSlice rI rs) : (Fin kI → MultiSlice rI rs → F) →ₗ[F] F where
  toFun m :=
    if hj : piggybackBeta (rs.get t) rI ≤ (j t).1 then
      let hr_lt := (hrs (rs.get t) (List.get_mem rs t)).1
      let hr_max := (hrs (rs.get t) (List.get_mem rs t)).2.2
      let vu := piggybackIndexEquiv hrI hr_lt (i, ⟨j t, hj⟩)
      let j' := updateMultiSlice j t
        (Fin.castLE (piggybackBeta_lt_piggybackAlpha hrI hr_lt).le vu.1)
      ∑ x : Fin kI, m x j' * P_I x (Fin.castLE hr_max vu.2.1)
    else 0
  map_add' _ _ := by
    dsimp only
    split_ifs
    · simp [add_mul, Finset.sum_add_distrib]
    · simp
  map_smul' _ _ := by
    dsimp only
    split_ifs
    · simp [mul_assoc, Finset.mul_sum]
    · simp

private lemma multiPigTerm_eq_zero_of_lt {F : Type*} [CommRing F] {kI rI rMax : ℕ} (hrI : 1 ≤ rI)
    {rs : List ℕ} (hrs : ∀ r ∈ rs, rI < r ∧ r < kI ∧ r ≤ rMax)
    (P_I : Matrix (Fin kI) (Fin rMax) F)
    {m : Fin kI → MultiSlice rI rs → F} {j : MultiSlice rI rs}
    (hvan : ∀ j' : MultiSlice rI rs,
      (∑ s : Fin rs.length, (j' s).1) < (∑ s : Fin rs.length, (j s).1) → ∀ x : Fin kI, m x j' = 0)
    (t : Fin rs.length) (i : Fin rI) :
    multiPigTerm hrI hrs P_I t i j m = 0 := by
  simp only [multiPigTerm, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with hj
  · refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hr_lt := (hrs (rs.get t) (List.get_mem rs t)).1
    let vu := piggybackIndexEquiv hrI hr_lt (i, ⟨j t, hj⟩)
    have hv_lt : (Fin.castLE (piggybackBeta_lt_piggybackAlpha hrI hr_lt).le vu.1).1 < (j t).1 :=
      lt_of_lt_of_le vu.1.2 hj
    rw [hvan _ (sum_val_updateMultiSlice_lt j t hv_lt) x, zero_mul]
  · rfl

private def multiPiggybackInitEncode {F : Type*} [Field F] {kI rI rMax : ℕ}
    (hrI : 1 ≤ rI) (hrMax : rI ≤ rMax) {rs : List ℕ}
    (hrs : ∀ r ∈ rs, rI < r ∧ r < kI ∧ r ≤ rMax) (P_I : Matrix (Fin kI) (Fin rMax) F) :
    (Fin kI → MultiSlice rI rs → F) →ₗ[F]
      (Fin kI ⊕ Fin rI → Fin (multiPiggybackAlpha rI rs) → F) where
  toFun m u idx :=
    let j := (multiSliceEquiv rI rs).symm idx
    match u with
    | Sum.inl x => m x j
    | Sum.inr i =>
      (∑ x : Fin kI, m x j * P_I x (Fin.castLE hrMax i)) +
        ∑ t : Fin rs.length, multiPigTerm hrI hrs P_I t i j m
  map_add' _ _ := funext fun u ↦ funext fun _ ↦ by
    cases u with
    | inl _ => rfl
    | inr _ =>
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, map_add]
      abel
  map_smul' _ _ := funext fun u ↦ funext fun _ ↦ by
    cases u with
    | inl _ => rfl
    | inr _ =>
      simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum,
        map_smul, mul_add]

private def multiPiggybackInitCode {F : Type*} [Field F] {kI rI rMax : ℕ}
    (hrI : 1 ≤ rI) (hrMax : rI ≤ rMax) {rs : List ℕ}
    (hrs : ∀ r ∈ rs, rI < r ∧ r < kI ∧ r ≤ rMax) (P_I : Matrix (Fin kI) (Fin rMax) F) :
    VectorLinearCode F (Fin kI ⊕ Fin rI) (multiPiggybackAlpha rI rs) :=
  LinearMap.range (multiPiggybackInitEncode hrI hrMax hrs P_I)

private lemma mem_multiPiggybackInitCode_iff {F : Type*} [Field F] {kI rI rMax : ℕ}
    (hrI : 1 ≤ rI) (hrMax : rI ≤ rMax) {rs : List ℕ}
    (hrs : ∀ r ∈ rs, rI < r ∧ r < kI ∧ r ≤ rMax) (P_I : Matrix (Fin kI) (Fin rMax) F)
    {c : Fin kI ⊕ Fin rI → Fin (multiPiggybackAlpha rI rs) → F} :
    c ∈ multiPiggybackInitCode hrI hrMax hrs P_I ↔
      multiPiggybackInitEncode hrI hrMax hrs P_I
        (fun x j ↦ c (Sum.inl x) (multiSliceEquiv rI rs j)) = c := by
  rw [multiPiggybackInitCode, LinearMap.mem_range]
  refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun h ↦ ⟨fun x j ↦ c (Sum.inl x) (multiSliceEquiv rI rs j), h⟩⟩
  subst hm
  congr 1
  ext x j
  simp [multiPiggybackInitEncode]

private lemma isVectorMDS_multiPiggybackInitCode {F : Type*} [Field F] {kI rI rMax : ℕ}
    (hkI : 1 ≤ kI) (hrI : 1 ≤ rI) (hrMax : rI ≤ rMax) {rs : List ℕ}
    (hrs : ∀ r ∈ rs, rI < r ∧ r < kI ∧ r ≤ rMax)
    {P_I : Matrix (Fin kI) (Fin rMax) F} (hP_I : P_I.IsSuperregular) :
    IsVectorMDS kI (multiPiggybackInitCode hrI hrMax hrs P_I) := by
  have _ : Nonempty (Fin kI) := ⟨⟨0, hkI⟩⟩
  have hα_pos : 1 ≤ multiPiggybackAlpha rI rs := multiPiggybackAlpha_pos fun r hr ↦ by
    have := (hrs r hr).1
    omega
  simpa [multiPiggybackInitCode] using isVectorMDS_of_triangular_encode hα_pos
    (P := P_I.submatrix id (Fin.castLE hrMax))
    (hP_I.submatrix Function.injective_id (Fin.castLE_injective hrMax))
    (res := fun m i j ↦ ∑ t : Fin rs.length, multiPigTerm hrI hrs P_I t i j m)
    (fun _ _ hvan i ↦ Finset.sum_eq_zero fun t _ ↦ multiPigTerm_eq_zero_of_lt hrI hrs P_I hvan t i)
    (multiPiggybackInitEncode hrI hrMax hrs P_I)
    (fun m x j ↦ by simp [multiPiggybackInitEncode])
    (fun m i j ↦ by simp [multiPiggybackInitEncode])

private def multiResParity {F : Type*} [CommRing F] {kI rI lam rMax : ℕ}
    (hrI : 1 ≤ rI) {rs : List ℕ} (hrs : ∀ r ∈ rs, rI < r ∧ r < kI ∧ r ≤ rMax)
    (P_I : Matrix (Fin kI) (Fin rMax) F) (t₀ : Fin rs.length)
    (T : Fin lam → Matrix (Fin (rs.get t₀)) (Fin (rs.get t₀)) F)
    (w : Fin (rs.get t₀)) (j : MultiSlice rI rs) :
    ((Fin lam × Fin kI) → MultiSlice rI rs → F) →ₗ[F] F where
  toFun M :=
    if (j t₀).1 < piggybackBeta (rs.get t₀) rI then
      let hr₀_lt := (hrs (rs.get t₀) (List.get_mem rs t₀)).1
      ∑ ℓ : Fin lam, ∑ i : Fin rI,
        (∑ t ∈ Finset.univ.erase t₀,
          multiPigTerm hrI hrs P_I t i j (fun x ↦ M (ℓ, x))) *
          T ℓ (Fin.castLE hr₀_lt.le i) w
    else 0
  map_add' M₁ M₂ := by
    dsimp only
    split_ifs
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← add_mul, ← Finset.sum_add_distrib]
      exact congrArg (· * _) (Finset.sum_congr rfl fun t _ ↦
        (multiPigTerm hrI hrs P_I t i j).map_add (fun x ↦ M₁ (ℓ, x)) (fun x ↦ M₂ (ℓ, x)))
    · simp
  map_smul' a M := by
    dsimp only
    split_ifs
    · rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_assoc, Finset.mul_sum]
      exact congrArg (· * _) (Finset.sum_congr rfl fun t _ ↦
        (multiPigTerm hrI hrs P_I t i j).map_smul a (fun x ↦ M (ℓ, x)))
    · simp

private lemma multiResParity_eq_zero_of_lt {F : Type*} [CommRing F] {kI rI lam rMax : ℕ}
    (hrI : 1 ≤ rI) {rs : List ℕ} (hrs : ∀ r ∈ rs, rI < r ∧ r < kI ∧ r ≤ rMax)
    (P_I : Matrix (Fin kI) (Fin rMax) F) (t₀ : Fin rs.length)
    (T : Fin lam → Matrix (Fin (rs.get t₀)) (Fin (rs.get t₀)) F)
    {M : (Fin lam × Fin kI) → MultiSlice rI rs → F} {j : MultiSlice rI rs}
    (hvan : ∀ j' : MultiSlice rI rs,
      (∑ s : Fin rs.length, (j' s).1) < (∑ s : Fin rs.length, (j s).1) →
        ∀ p : Fin lam × Fin kI, M p j' = 0)
    (w : Fin (rs.get t₀)) :
    multiResParity hrI hrs P_I t₀ T w j M = 0 := by
  simp only [multiResParity, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs
  · refine Finset.sum_eq_zero fun ℓ _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
    have hinner : (∑ t ∈ Finset.univ.erase t₀,
        multiPigTerm hrI hrs P_I t i j (fun x ↦ M (ℓ, x))) = 0 :=
      Finset.sum_eq_zero fun t _ ↦
        multiPigTerm_eq_zero_of_lt hrI hrs P_I (fun j' hj' x ↦ hvan j' hj' (ℓ, x)) t i
    rw [hinner, zero_mul]
  · rfl

private def multiPiggybackFinalEncode {F : Type*} [Field F] {kI rI lam rMax : ℕ}
    (hrI : 1 ≤ rI) {rs : List ℕ} (hrs : ∀ r ∈ rs, rI < r ∧ r < kI ∧ r ≤ rMax)
    (P_I : Matrix (Fin kI) (Fin rMax) F) (t₀ : Fin rs.length)
    (P_F : Matrix (Fin (lam * kI)) (Fin (rs.get t₀)) F)
    (T : Fin lam → Matrix (Fin (rs.get t₀)) (Fin (rs.get t₀)) F) :
    ((Fin lam × Fin kI) → MultiSlice rI rs → F) →ₗ[F]
      (((Fin lam × Fin kI) ⊕ Fin (rs.get t₀)) → Fin (multiPiggybackAlpha rI rs) → F) where
  toFun M z idx :=
    let j := (multiSliceEquiv rI rs).symm idx
    match z with
    | Sum.inl p => M p j
    | Sum.inr w =>
      (∑ p : Fin lam × Fin kI, M p j * P_F (finProdFinEquiv p) w) +
        multiResParity hrI hrs P_I t₀ T w j M
  map_add' _ _ := funext fun z ↦ funext fun _ ↦ by
    cases z with
    | inl _ => rfl
    | inr _ =>
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, map_add]
      abel
  map_smul' _ _ := funext fun z ↦ funext fun _ ↦ by
    cases z with
    | inl _ => rfl
    | inr _ =>
      simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum,
        map_smul, mul_add]

private def multiPiggybackFinalCode {F : Type*} [Field F] {kI rI lam rMax : ℕ}
    (hrI : 1 ≤ rI) {rs : List ℕ} (hrs : ∀ r ∈ rs, rI < r ∧ r < kI ∧ r ≤ rMax)
    (P_I : Matrix (Fin kI) (Fin rMax) F) (t₀ : Fin rs.length)
    (P_F : Matrix (Fin (lam * kI)) (Fin (rs.get t₀)) F)
    (T : Fin lam → Matrix (Fin (rs.get t₀)) (Fin (rs.get t₀)) F) :
    VectorLinearCode F ((Fin lam × Fin kI) ⊕ Fin (rs.get t₀)) (multiPiggybackAlpha rI rs) :=
  LinearMap.range (multiPiggybackFinalEncode hrI hrs P_I t₀ P_F T)

private lemma isVectorMDS_multiPiggybackFinalCode {F : Type*} [Field F] {kI rI lam rMax : ℕ}
    (hkI : 1 ≤ kI) (hrI : 1 ≤ rI) (hlam : 1 ≤ lam) {rs : List ℕ}
    (hrs : ∀ r ∈ rs, rI < r ∧ r < kI ∧ r ≤ rMax)
    (P_I : Matrix (Fin kI) (Fin rMax) F) (t₀ : Fin rs.length)
    {P_F : Matrix (Fin (lam * kI)) (Fin (rs.get t₀)) F} (hP_F : P_F.IsSuperregular)
    (T : Fin lam → Matrix (Fin (rs.get t₀)) (Fin (rs.get t₀)) F) :
    IsVectorMDS (lam * kI) (multiPiggybackFinalCode hrI hrs P_I t₀ P_F T) := by
  have _ : Nonempty (Fin lam × Fin kI) := ⟨(⟨0, hlam⟩, ⟨0, hkI⟩)⟩
  have hα_pos : 1 ≤ multiPiggybackAlpha rI rs := multiPiggybackAlpha_pos fun r hr ↦ by
    have := (hrs r hr).1
    omega
  simpa [multiPiggybackFinalCode] using isVectorMDS_of_triangular_encode hα_pos
    (P := P_F.submatrix finProdFinEquiv id)
    (hP_F.submatrix finProdFinEquiv.injective Function.injective_id)
    (res := fun M w j ↦ multiResParity hrI hrs P_I t₀ T w j M)
    (fun _ _ hvan w ↦ multiResParity_eq_zero_of_lt hrI hrs P_I t₀ T hvan w)
    (multiPiggybackFinalEncode hrI hrs P_I t₀ P_F T)
    (fun M p j ↦ by simp [multiPiggybackFinalEncode])
    (fun M w j ↦ by simp [multiPiggybackFinalEncode])

private lemma card_multiSlice_split {rI : ℕ} {rs : List ℕ} (t₀ : Fin rs.length) :
    multiPiggybackAlpha rI rs = piggybackAlpha (rs.get t₀) rI *
      Fintype.card
        ((t : {t : Fin rs.length // t ≠ t₀}) → Fin (piggybackAlpha (rs.get t.1) rI)) ∧
    (Finset.univ.filter fun idx : Fin (multiPiggybackAlpha rI rs) ↦
      piggybackBeta (rs.get t₀) rI ≤ ((multiSliceEquiv rI rs).symm idx t₀).1).card =
      (piggybackAlpha (rs.get t₀) rI - piggybackBeta (rs.get t₀) rI) *
      Fintype.card
        ((t : {t : Fin rs.length // t ≠ t₀}) → Fin (piggybackAlpha (rs.get t.1) rI)) := by
  classical
  set α₀ := piggybackAlpha (rs.get t₀) rI
  set β₀ := piggybackBeta (rs.get t₀) rI
  let Rest := (t : {t : Fin rs.length // t ≠ t₀}) → Fin (piggybackAlpha (rs.get t.1) rI)
  let splitEquiv : MultiSlice rI rs ≃ Fin α₀ × Rest :=
    { toFun := fun j ↦ (j t₀, fun t ↦ j t.1)
      invFun := fun p t ↦ if h : t = t₀ then h ▸ p.1 else p.2 ⟨t, h⟩
      left_inv := fun j ↦ by
        ext t
        by_cases h : t = t₀
        · subst h
          simp
        · simp [h]
      right_inv := fun ⟨q, g⟩ ↦ by
        refine Prod.ext (by simp) (funext fun ⟨t, ht⟩ ↦ ?_)
        simp [ht] }
  have hcard_tot : multiPiggybackAlpha rI rs = α₀ * Fintype.card Rest := by
    calc multiPiggybackAlpha rI rs
        = Fintype.card (Fin (multiPiggybackAlpha rI rs)) := (Fintype.card_fin _).symm
      _ = Fintype.card (MultiSlice rI rs) := Fintype.card_congr (multiSliceEquiv rI rs).symm
      _ = Fintype.card (Fin α₀ × Rest) := Fintype.card_congr splitEquiv
      _ = α₀ * Fintype.card Rest := by rw [Fintype.card_prod, Fintype.card_fin]
  let S_hi : Finset (Fin α₀) := Finset.univ.filter fun q : Fin α₀ ↦ β₀ ≤ q.1
  have hS_hi_card : S_hi.card = α₀ - β₀ := by
    by_cases hle : β₀ ≤ α₀
    · have heq : S_hi = (Finset.univ : Finset (Fin (α₀ - β₀))).map
          ⟨fun k ↦ (⟨β₀ + k.1, by omega⟩ : Fin α₀), fun k₁ k₂ hk ↦ by
            ext
            have hv := congrArg Fin.val hk
            dsimp only at hv
            omega⟩ := by
        ext q
        simp only [S_hi, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        exact ⟨fun hq ↦ ⟨⟨q.1 - β₀, by omega⟩, Fin.ext (Nat.add_sub_of_le hq)⟩,
          fun ⟨k, hk⟩ ↦ hk ▸ Nat.le_add_right β₀ k.1⟩
      rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    · have hempty : S_hi = ∅ := Finset.filter_eq_empty_iff.mpr fun q _ hq ↦ hle (hq.trans q.2.le)
      rw [hempty, Finset.card_empty, Nat.sub_eq_zero_of_le (by omega)]
  let emb : Fin α₀ × Rest ↪ Fin (multiPiggybackAlpha rI rs) :=
    splitEquiv.symm.toEmbedding.trans (multiSliceEquiv rI rs).toEmbedding
  have hfilt_eq : (Finset.univ.filter fun idx : Fin (multiPiggybackAlpha rI rs) ↦
      β₀ ≤ ((multiSliceEquiv rI rs).symm idx t₀).1) =
      (S_hi ×ˢ (Finset.univ : Finset Rest)).map emb := by
    ext idx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_product,
      S_hi, emb, Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
    refine ⟨fun hidx ↦ ⟨splitEquiv ((multiSliceEquiv rI rs).symm idx), ⟨hidx, trivial⟩, ?_⟩, ?_⟩
    · rw [splitEquiv.symm_apply_apply, (multiSliceEquiv rI rs).apply_symm_apply]
    · rintro ⟨⟨q, g⟩, ⟨hq, -⟩, rfl⟩
      rw [(multiSliceEquiv rI rs).symm_apply_apply]
      simpa [splitEquiv] using hq
  rw [hfilt_eq, Finset.card_map, Finset.card_product, hS_hi_card, Finset.card_univ]
  exact ⟨hcard_tot, rfl⟩

private def multiReadSub (kI rI lam : ℕ) (rs : List ℕ) (t₀ : Fin rs.length)
    (_ : Fin lam) : (Fin kI ⊕ Fin rI) → Finset (Fin (multiPiggybackAlpha rI rs))
  | Sum.inl _ =>
    Finset.univ.filter fun idx : Fin (multiPiggybackAlpha rI rs) ↦
      piggybackBeta (rs.get t₀) rI ≤ ((multiSliceEquiv rI rs).symm idx t₀).1
  | Sum.inr _ => Finset.univ

private def multiReadPig {F : Type*} [CommRing F] {kI rI lam rMax : ℕ} (hrI : 1 ≤ rI)
    {rs : List ℕ} (hrs : ∀ r ∈ rs, rI < r ∧ r < kI ∧ r ≤ rMax)
    (P_I : Matrix (Fin kI) (Fin rMax) F) (t₀ : Fin rs.length)
    (ℓ : Fin lam) (t : {t : Fin rs.length // t ≠ t₀}) (i : Fin rI)
    (j : MultiSlice rI rs) (hj₀ : piggybackBeta (rs.get t₀) rI ≤ (j t₀).1) :
    ((ℓ : Fin lam) → (u : Fin kI ⊕ Fin rI) → (multiReadSub kI rI lam rs t₀ ℓ u → F)) →ₗ[F] F where
  toFun r :=
    if hj : piggybackBeta (rs.get t.1) rI ≤ (j t.1).1 then
      let hr_lt := (hrs (rs.get t.1) (List.get_mem rs t.1)).1
      let hr_max := (hrs (rs.get t.1) (List.get_mem rs t.1)).2.2
      let vu := piggybackIndexEquiv hrI hr_lt (i, ⟨j t.1, hj⟩)
      let j' := updateMultiSlice j t.1
        (Fin.castLE (piggybackBeta_lt_piggybackAlpha hrI hr_lt).le vu.1)
      let eJ := multiSliceEquiv rI rs
      have hj'₀ : piggybackBeta (rs.get t₀) rI ≤ (eJ.symm (eJ j') t₀).1 := by
        rw [eJ.symm_apply_apply]
        dsimp only [j']
        rw [updateMultiSlice_of_ne j t.2.symm]
        exact hj₀
      ∑ x : Fin kI,
        r ℓ (Sum.inl x) ⟨eJ j', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'₀⟩⟩ *
          P_I x (Fin.castLE hr_max vu.2.1)
    else 0
  map_add' _ _ := by
    dsimp only
    split_ifs
    · simp [add_mul, Finset.sum_add_distrib]
    · simp
  map_smul' _ _ := by
    dsimp only
    split_ifs
    · simp [mul_assoc, Finset.mul_sum]
    · simp

private def multiBaseParity {F : Type*} [Field F] {kI rI lam rMax : ℕ}
    (hrI : 1 ≤ rI) (hrMax : rI ≤ rMax) {rs : List ℕ}
    (hrs : ∀ r ∈ rs, rI < r ∧ r < kI ∧ r ≤ rMax)
    (P_I : Matrix (Fin kI) (Fin rMax) F) (t₀ : Fin rs.length) :
    ((ℓ : Fin lam) → (u : Fin kI ⊕ Fin rI) → (multiReadSub kI rI lam rs t₀ ℓ u → F)) →ₗ[F]
      (Fin lam → Fin (rs.get t₀) → Fin (multiPiggybackAlpha rI rs) → F) where
  toFun r ℓ u idx :=
    let eJ := multiSliceEquiv rI rs
    let j := eJ.symm idx
    let hr₀_lt := (hrs (rs.get t₀) (List.get_mem rs t₀)).1
    let hr₀_max := (hrs (rs.get t₀) (List.get_mem rs t₀)).2.2
    if hj₀ : piggybackBeta (rs.get t₀) rI ≤ (j t₀).1 then
      ∑ x : Fin kI,
        r ℓ (Sum.inl x) ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ idx, hj₀⟩⟩ *
          P_I x (Fin.castLE hr₀_max u)
    else if hu : u.1 < rI then
      r ℓ (Sum.inr ⟨u.1, hu⟩) ⟨idx, Finset.mem_univ idx⟩
    else
      let ij := (piggybackIndexEquiv hrI hr₀_lt).symm
        (⟨(j t₀).1, Nat.lt_of_not_ge hj₀⟩, ⟨u, Nat.le_of_not_lt hu⟩)
      let j_tilde := updateMultiSlice j t₀ ij.2.1
      have hjt_mem : piggybackBeta (rs.get t₀) rI ≤ (eJ.symm (eJ j_tilde) t₀).1 := by
        rw [eJ.symm_apply_apply]
        dsimp only [j_tilde]
        rw [updateMultiSlice_self]
        exact ij.2.2
      have hjt₀ : piggybackBeta (rs.get t₀) rI ≤ (j_tilde t₀).1 := by
        dsimp only [j_tilde]
        rw [updateMultiSlice_self]
        exact ij.2.2
      r ℓ (Sum.inr ij.1) ⟨eJ j_tilde, Finset.mem_univ _⟩ -
        (∑ x : Fin kI,
          r ℓ (Sum.inl x) ⟨eJ j_tilde, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjt_mem⟩⟩ *
            P_I x (Fin.castLE hrMax ij.1)) -
        (∑ t : {t : Fin rs.length // t ≠ t₀},
          multiReadPig hrI hrs P_I t₀ ℓ t ij.1 j_tilde hjt₀ r)
  map_add' _ _ := funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ by
    simp only [Pi.add_apply]
    split_ifs
    · simp [add_mul, Finset.sum_add_distrib]
    · rfl
    · simp only [map_add, add_mul, Finset.sum_add_distrib]
      abel
  map_smul' _ _ := funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ by
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs
    · simp [mul_assoc, Finset.mul_sum]
    · rfl
    · simp only [map_smul, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
      ring

private lemma multiBaseParity_codeword_eq {F : Type*} [Field F] {kI rI lam rMax : ℕ}
    (hrI : 1 ≤ rI) (hrMax : rI ≤ rMax) {rs : List ℕ}
    (hrs : ∀ r ∈ rs, rI < r ∧ r < kI ∧ r ≤ rMax)
    (P_I : Matrix (Fin kI) (Fin rMax) F) (t₀ : Fin rs.length)
    (c : Fin lam → multiPiggybackInitCode hrI hrMax hrs P_I)
    (ℓ : Fin lam) (u : Fin (rs.get t₀)) (idx : Fin (multiPiggybackAlpha rI rs)) :
    multiBaseParity hrI hrMax hrs P_I t₀
        (fun ℓ' u' q ↦ (c ℓ' : Fin kI ⊕ Fin rI → _ → F) u' q.1) ℓ u idx =
      (∑ x : Fin kI,
          (c ℓ : Fin kI ⊕ Fin rI → _ → F) (Sum.inl x) idx *
            P_I x (Fin.castLE (hrs (rs.get t₀) (List.get_mem rs t₀)).2.2 u)) +
        if (((multiSliceEquiv rI rs).symm idx) t₀).1 < piggybackBeta (rs.get t₀) rI then
          if hu : u.1 < rI then
            ∑ t ∈ Finset.univ.erase t₀,
              multiPigTerm hrI hrs P_I t ⟨u.1, hu⟩ ((multiSliceEquiv rI rs).symm idx)
                (fun x q ↦
                  (c ℓ : Fin kI ⊕ Fin rI → _ → F) (Sum.inl x) (multiSliceEquiv rI rs q))
          else 0
        else 0 := by
  classical
  let eJ := multiSliceEquiv rI rs
  set j := eJ.symm idx
  have hj_eq : eJ j = idx := eJ.apply_symm_apply idx
  have hr₀_lt : rI < rs.get t₀ := (hrs (rs.get t₀) (List.get_mem rs t₀)).1
  have hr₀_max : rs.get t₀ ≤ rMax := (hrs (rs.get t₀) (List.get_mem rs t₀)).2.2
  set mℓ : Fin kI → MultiSlice rI rs → F :=
    fun x q ↦ (c ℓ : Fin kI ⊕ Fin rI → _ → F) (Sum.inl x) (eJ q)
  have hcℓ : multiPiggybackInitEncode hrI hrMax hrs P_I mℓ = (c ℓ).1 :=
    (mem_multiPiggybackInitCode_iff hrI hrMax hrs P_I).mp (c ℓ).2
  dsimp only [multiBaseParity, LinearMap.coe_mk, AddHom.coe_mk]
  change (if hj₀ : piggybackBeta (rs.get t₀) rI ≤ (j t₀).1 then _ else _) = _
  by_cases hj₀ : piggybackBeta (rs.get t₀) rI ≤ (j t₀).1
  · have hnot_lt : ¬ (j t₀).1 < piggybackBeta (rs.get t₀) rI := Nat.not_lt.mpr hj₀
    simp only [hj₀, ↓reduceDIte, hnot_lt, ↓reduceIte, add_zero]
  · have hj₀_lt : (j t₀).1 < piggybackBeta (rs.get t₀) rI := Nat.lt_of_not_ge hj₀
    simp only [hj₀, ↓reduceDIte, hj₀_lt, ↓reduceIte]
    by_cases hu : u.1 < rI
    · simp only [hu, ↓reduceDIte]
      rw [← hcℓ, ← hj_eq]
      dsimp only [eJ]
      simp only [multiPiggybackInitEncode, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply]
      have hcast_eq : Fin.castLE hrMax (⟨u.1, hu⟩ : Fin rI) = Fin.castLE hr₀_max u := Fin.ext rfl
      have hsplit_t : (∑ t : Fin rs.length, multiPigTerm hrI hrs P_I t ⟨u.1, hu⟩ j mℓ) =
          multiPigTerm hrI hrs P_I t₀ ⟨u.1, hu⟩ j mℓ +
            ∑ t ∈ Finset.univ.erase t₀, multiPigTerm hrI hrs P_I t ⟨u.1, hu⟩ j mℓ :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ t₀)).symm
      have ht₀_zero : multiPigTerm hrI hrs P_I t₀ ⟨u.1, hu⟩ j mℓ = 0 := by
        simp only [multiPigTerm, LinearMap.coe_mk, AddHom.coe_mk, hj₀, ↓reduceDIte]
      rw [hcast_eq, hsplit_t, ht₀_zero, zero_add]
    · simp only [hu, ↓reduceDIte, add_zero]
      set ij := (piggybackIndexEquiv hrI hr₀_lt).symm
        (⟨(j t₀).1, hj₀_lt⟩, ⟨u, Nat.le_of_not_lt hu⟩)
      set j_tilde := updateMultiSlice j t₀ ij.2.1
      have hc_inr : (c ℓ : Fin kI ⊕ Fin rI → _ → F) (Sum.inr ij.1) (eJ j_tilde) =
          (∑ x : Fin kI, mℓ x j_tilde * P_I x (Fin.castLE hrMax ij.1)) +
            multiPigTerm hrI hrs P_I t₀ ij.1 j_tilde mℓ +
            ∑ t ∈ Finset.univ.erase t₀, multiPigTerm hrI hrs P_I t ij.1 j_tilde mℓ := by
        rw [← hcℓ]
        dsimp only [eJ]
        simp only [multiPiggybackInitEncode, LinearMap.coe_mk, AddHom.coe_mk,
          Equiv.symm_apply_apply]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t₀), add_assoc]
      have hsub_sum :
          (∑ t : {t : Fin rs.length // t ≠ t₀},
            multiReadPig hrI hrs P_I t₀ ℓ t ij.1 j_tilde (by
              dsimp only [j_tilde]
              rw [updateMultiSlice_self]
              exact ij.2.2) (fun ℓ' u' q ↦ (c ℓ' : Fin kI ⊕ Fin rI → _ → F) u' q.1)) =
          ∑ t ∈ Finset.univ.erase t₀, multiPigTerm hrI hrs P_I t ij.1 j_tilde mℓ :=
        Finset.sum_bij (fun t _ ↦ t.1)
          (fun t _ ↦ Finset.mem_erase.mpr ⟨t.2, Finset.mem_univ t.1⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun t ht ↦ ⟨⟨t, (Finset.mem_erase.mp ht).1⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)
      have ht₀_val : multiPigTerm hrI hrs P_I t₀ ij.1 j_tilde mℓ =
          ∑ x : Fin kI,
            (c ℓ : Fin kI ⊕ Fin rI → _ → F) (Sum.inl x) idx * P_I x (Fin.castLE hr₀_max u) := by
        have hjt₀ : piggybackBeta (rs.get t₀) rI ≤ (j_tilde t₀).1 := by
          dsimp only [j_tilde]
          rw [updateMultiSlice_self]
          exact ij.2.2
        simp only [multiPigTerm, LinearMap.coe_mk, AddHom.coe_mk, hjt₀, ↓reduceDIte]
        have hsub_eq : (⟨j_tilde t₀, hjt₀⟩ :
            {q : Fin (piggybackAlpha (rs.get t₀) rI) //
              piggybackBeta (rs.get t₀) rI ≤ q.1}) = ij.2 :=
          Subtype.ext (updateMultiSlice_self j t₀ ij.2.1)
        have hev : piggybackIndexEquiv hrI hr₀_lt (ij.1, ⟨j_tilde t₀, hjt₀⟩) =
            (⟨(j t₀).1, hj₀_lt⟩, ⟨u, Nat.le_of_not_lt hu⟩) := by
          rw [hsub_eq]
          exact (piggybackIndexEquiv hrI hr₀_lt).apply_symm_apply _
        have hv1 : Fin.castLE (piggybackBeta_lt_piggybackAlpha hrI hr₀_lt).le
            (piggybackIndexEquiv hrI hr₀_lt (ij.1, ⟨j_tilde t₀, hjt₀⟩)).1 = j t₀ :=
          Fin.ext (congrArg (fun p ↦ (p.1 : ℕ)) hev)
        have hv2 : (piggybackIndexEquiv hrI hr₀_lt (ij.1, ⟨j_tilde t₀, hjt₀⟩)).2.1 = u :=
          congrArg (fun p ↦ p.2.1) hev
        have hupd : updateMultiSlice j_tilde t₀ (j t₀) = j := by
          dsimp only [j_tilde]
          rw [updateMultiSlice_updateMultiSlice, updateMultiSlice_eq_self]
        exact Finset.sum_congr rfl fun x _ ↦ by
          rw [hv1, hupd, hv2]
          simp [mℓ, hj_eq]
      rw [hc_inr, hsub_sum, ht₀_val]
      have hm_tilde : (∑ x : Fin kI,
          (c ℓ : Fin kI ⊕ Fin rI → _ → F) (Sum.inl x) (eJ j_tilde) *
            P_I x (Fin.castLE hrMax ij.1)) =
          ∑ x : Fin kI, mℓ x j_tilde * P_I x (Fin.castLE hrMax ij.1) := rfl
      rw [hm_tilde]
      ring

private def multiPiggybackConvertibleCode {F : Type*} [Field F] {kI rI lam rMax : ℕ}
    (hrI : 1 ≤ rI) (hrMax : rI ≤ rMax) {rs : List ℕ}
    (hrs : ∀ r ∈ rs, rI < r ∧ r < kI ∧ r ≤ rMax)
    (P_I : Matrix (Fin kI) (Fin rMax) F) (t₀ : Fin rs.length)
    (P_F : Matrix (Fin (lam * kI)) (Fin (rs.get t₀)) F)
    (T : Fin lam → Matrix (Fin (rs.get t₀)) (Fin (rs.get t₀)) F) :
    VectorConvertibleCode F kI rI (rs.get t₀) lam (multiPiggybackAlpha rI rs) where
  initCode := multiPiggybackInitCode hrI hrMax hrs P_I
  finalCode := multiPiggybackFinalCode hrI hrs P_I t₀ P_F T
  unchangedFinal := Finset.univ.image Sum.inl
  unchangedOrigin := fun ⟨z, hz⟩ ↦ match z, hz with
    | Sum.inl p, _ => (p.1, Sum.inl p.2)
    | Sum.inr _, hz => False.elim (by
        obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hz
        cases hEq)
  readSub := multiReadSub kI rI lam rs t₀
  reconstruct :=
    { toFun := fun r z idx ↦
        ∑ ℓ : Fin lam, ∑ u : Fin (rs.get t₀),
          multiBaseParity hrI hrMax hrs P_I t₀ r ℓ u idx * T ℓ u
            (match z.1, z.2 with
              | Sum.inr w, _ => w
              | Sum.inl p, hz =>
                False.elim (hz (Finset.mem_image_of_mem Sum.inl (Finset.mem_univ p))))
      map_add' := fun _ _ ↦ funext fun _ ↦ funext fun _ ↦ by
        simp [map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ funext fun _ ↦ funext fun _ ↦ by
        simp [map_smul, mul_assoc, Finset.mul_sum] }

private lemma isBandwidthOptimal_multiPiggybackConvertibleCode {F : Type*} [Field F]
    {kI rI lam rMax : ℕ} (hkI : 1 ≤ kI) (hrI : 1 ≤ rI) (hrMax : rI ≤ rMax) (hlam : 2 ≤ lam)
    {rs : List ℕ} (hrs : ∀ r ∈ rs, rI < r ∧ r < kI ∧ r ≤ rMax)
    {P_I : Matrix (Fin kI) (Fin rMax) F} (hP_I : P_I.IsSuperregular)
    (t₀ : Fin rs.length)
    {P_F : Matrix (Fin (lam * kI)) (Fin (rs.get t₀)) F} (hP_F : P_F.IsSuperregular)
    {T : Fin lam → Matrix (Fin (rs.get t₀)) (Fin (rs.get t₀)) F}
    (hT : ∀ ℓ : Fin lam,
      rowBlock P_F ℓ =
        P_I.submatrix id (Fin.castLE (hrs (rs.get t₀) (List.get_mem rs t₀)).2.2) * T ℓ) :
    (multiPiggybackConvertibleCode hrI hrMax hrs P_I t₀ P_F T).IsBandwidthOptimal := by
  classical
  let C := multiPiggybackConvertibleCode hrI hrMax hrs P_I t₀ P_F T
  let r₀ := rs.get t₀
  have hr₀_mem : r₀ ∈ rs := List.get_mem rs t₀
  have hr₀_lt : rI < r₀ := (hrs r₀ hr₀_mem).1
  have hr₀_kI : r₀ < kI := (hrs r₀ hr₀_mem).2.1
  have hr₀_max : r₀ ≤ rMax := (hrs r₀ hr₀_mem).2.2
  let eJ := multiSliceEquiv rI rs
  rw [VectorConvertibleCode.isBandwidthOptimal_def]
  refine ⟨?_, ?_⟩
  · refine VectorConvertibleCode.isVectorMDSConvertible_of_systematic hlam
      (isVectorMDS_multiPiggybackInitCode hkI hrI hrMax hrs hP_I)
      (isVectorMDS_multiPiggybackFinalCode hkI hrI (by omega) hrs P_I t₀ hP_F T)
      rfl (fun _ _ ↦ rfl) fun c ↦ ?_
    let M : Fin lam × Fin kI → MultiSlice rI rs → F :=
      fun p j ↦ (c p.1 : Fin kI ⊕ Fin rI → _ → F) (Sum.inl p.2) (eJ j)
    refine LinearMap.mem_range.mpr ⟨M, ?_⟩
    ext (p | w) idx
    · have hp : Sum.inl p ∈ C.unchangedFinal :=
        Finset.mem_image_of_mem Sum.inl (Finset.mem_univ p)
      rw [VectorConvertibleCode.mergedWord_of_mem C c hp]
      simp [C, multiPiggybackConvertibleCode, multiPiggybackFinalEncode, M, eJ]
    · have hw : Sum.inr w ∉ C.unchangedFinal := fun h ↦ by
        obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp h
        cases hEq
      rw [VectorConvertibleCode.mergedWord_of_notMem C c hw]
      set j := eJ.symm idx
      have hj_eq : eJ j = idx := eJ.apply_symm_apply idx
      change (∑ p : Fin lam × Fin kI, M p j * P_F (finProdFinEquiv p) w) +
          multiResParity hrI hrs P_I t₀ T w j M =
        ∑ ℓ : Fin lam, ∑ u : Fin r₀,
          multiBaseParity hrI hrMax hrs P_I t₀
            (fun ℓ' u' q ↦ (c ℓ' : Fin kI ⊕ Fin rI → _ → F) u' q.1) ℓ u idx * T ℓ u w
      rw [Fintype.sum_prod_type]
      symm
      have hterm_ℓ : ∀ ℓ : Fin lam,
          (∑ u : Fin r₀,
            multiBaseParity hrI hrMax hrs P_I t₀
              (fun ℓ' u' q ↦ (c ℓ' : Fin kI ⊕ Fin rI → _ → F) u' q.1) ℓ u idx * T ℓ u w) =
          (∑ x : Fin kI, M (ℓ, x) j * P_F (finProdFinEquiv (ℓ, x)) w) +
            if (j t₀).1 < piggybackBeta r₀ rI then
              ∑ i : Fin rI,
                (∑ t ∈ Finset.univ.erase t₀,
                  multiPigTerm hrI hrs P_I t i j (fun x ↦ M (ℓ, x))) *
                  T ℓ (Fin.castLE hr₀_lt.le i) w
            else 0 := fun ℓ ↦ by
        have hbase_sum : (∑ u : Fin r₀,
            (∑ x : Fin kI, M (ℓ, x) j * P_I x (Fin.castLE hr₀_max u)) * T ℓ u w) =
            ∑ x : Fin kI, M (ℓ, x) j * P_F (finProdFinEquiv (ℓ, x)) w := by
          calc (∑ u : Fin r₀, (∑ x : Fin kI, M (ℓ, x) j * P_I x (Fin.castLE hr₀_max u)) * T ℓ u w)
              = ∑ x : Fin kI, M (ℓ, x) j *
                  (∑ u : Fin r₀, P_I.submatrix id (Fin.castLE hr₀_max) x u * T ℓ u w) := by
                simp_rw [Matrix.submatrix_apply, id_eq, Finset.sum_mul, mul_assoc]
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm
            _ = ∑ x : Fin kI, M (ℓ, x) j * P_F (finProdFinEquiv (ℓ, x)) w :=
                Finset.sum_congr rfl fun x _ ↦ by
                  rw [← Matrix.mul_apply, ← hT ℓ, apply_finProdFinEquiv P_F ℓ x w]
        have hstep1 : (∑ u : Fin r₀,
            multiBaseParity hrI hrMax hrs P_I t₀
              (fun ℓ' u' q ↦ (c ℓ' : Fin kI ⊕ Fin rI → _ → F) u' q.1) ℓ u idx * T ℓ u w) =
            ∑ u : Fin r₀,
              ((∑ x : Fin kI, M (ℓ, x) j * P_I x (Fin.castLE hr₀_max u)) +
                if (j t₀).1 < piggybackBeta r₀ rI then
                  if hu : u.1 < rI then
                    ∑ t ∈ Finset.univ.erase t₀,
                      multiPigTerm hrI hrs P_I t ⟨u.1, hu⟩ j (fun x ↦ M (ℓ, x))
                  else 0
                else 0) * T ℓ u w :=
          Finset.sum_congr rfl fun u _ ↦ by
            rw [multiBaseParity_codeword_eq hrI hrMax hrs P_I t₀ c ℓ u idx]
            simp only [M, hj_eq, j, eJ, r₀]
        rw [hstep1]
        simp_rw [add_mul]
        rw [Finset.sum_add_distrib, hbase_sum]
        congr 1
        by_cases hj₀_lt : (j t₀).1 < piggybackBeta r₀ rI
        · simp only [hj₀_lt, ↓reduceIte]
          let embI : Fin rI ↪ Fin r₀ := ⟨Fin.castLE hr₀_lt.le, Fin.castLE_injective hr₀_lt.le⟩
          have hmapI : (∑ i : Fin rI,
              (∑ t ∈ Finset.univ.erase t₀,
                multiPigTerm hrI hrs P_I t i j (fun x ↦ M (ℓ, x))) *
                T ℓ (Fin.castLE hr₀_lt.le i) w) =
              ∑ u ∈ Finset.univ.map embI,
                (if hu : u.1 < rI then
                  ∑ t ∈ Finset.univ.erase t₀,
                    multiPigTerm hrI hrs P_I t ⟨u.1, hu⟩ j (fun x ↦ M (ℓ, x))
                else 0) * T ℓ u w := by
            rw [Finset.sum_map]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [embI, i.2]
          rw [hmapI]
          refine (Finset.sum_subset (Finset.subset_univ _) fun u _ hu_not ↦ ?_).symm
          by_cases hu : u.1 < rI
          · exfalso
            exact hu_not (Finset.mem_map.mpr ⟨⟨u.1, hu⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          · simp [hu]
        · simp [hj₀_lt]
      calc (∑ ℓ : Fin lam, ∑ u : Fin r₀,
            multiBaseParity hrI hrMax hrs P_I t₀
              (fun ℓ' u' q ↦ (c ℓ' : Fin kI ⊕ Fin rI → _ → F) u' q.1) ℓ u idx * T ℓ u w)
          = ∑ ℓ : Fin lam, ((∑ x : Fin kI, M (ℓ, x) j * P_F (finProdFinEquiv (ℓ, x)) w) +
              if (j t₀).1 < piggybackBeta r₀ rI then
                ∑ i : Fin rI,
                  (∑ t ∈ Finset.univ.erase t₀,
                    multiPigTerm hrI hrs P_I t i j (fun x ↦ M (ℓ, x))) *
                    T ℓ (Fin.castLE hr₀_lt.le i) w
              else 0) := Finset.sum_congr rfl fun ℓ _ ↦ hterm_ℓ ℓ
        _ = (∑ ℓ : Fin lam, ∑ x : Fin kI, M (ℓ, x) j * P_F (finProdFinEquiv (ℓ, x)) w) +
            multiResParity hrI hrs P_I t₀ T w j M := by
              rw [Finset.sum_add_distrib]
              congr 1
              simp only [multiResParity, LinearMap.coe_mk, AddHom.coe_mk, r₀]
              split_ifs
              · rfl
              · simp
  · obtain ⟨hα_eq, hfilt_card⟩ := card_multiSlice_split (rI := rI) t₀
    set α₀ := piggybackAlpha r₀ rI
    set β₀ := piggybackBeta r₀ rI
    set M_rest :=
      Fintype.card ((t : {t : Fin rs.length // t ≠ t₀}) → Fin (piggybackAlpha (rs.get t.1) rI))
    have hRB : C.readBandwidth = lam * (kI * ((α₀ - β₀) * M_rest) + rI * (α₀ * M_rest)) := by
      rw [VectorConvertibleCode.readBandwidth_def]
      calc (∑ ℓ : Fin lam, ∑ u : Fin kI ⊕ Fin rI, (C.readSub ℓ u).card)
          = ∑ _ : Fin lam, (kI * ((α₀ - β₀) * M_rest) + rI * (α₀ * M_rest)) :=
            Finset.sum_congr rfl fun _ _ ↦ by
              rw [Fintype.sum_sum_type]
              dsimp only [C, multiPiggybackConvertibleCode, multiReadSub]
              simp only [Finset.card_univ, Fintype.card_fin]
              rw [hfilt_card, hα_eq]
              simp [α₀, β₀, r₀]
        _ = _ := by simp
    have hND : C.newDisks.card = r₀ := by
      have hsum := C.card_unchangedFinal_add_card_newDisks
      have hUF : C.unchangedFinal.card = lam * kI := by
        change (Finset.univ.image
          (Sum.inl : Fin lam × Fin kI → (Fin lam × Fin kI) ⊕ Fin r₀)).card = _
        rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ,
          Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      omega
    have hWB : C.writeBandwidth = r₀ * (α₀ * M_rest) := by
      rw [VectorConvertibleCode.writeBandwidth_def, hND, hα_eq]
    change ((C.bandwidthCost : ℕ) : ℚ) =
      optimalBandwidthCost kI rI r₀ lam (multiPiggybackAlpha rI rs)
    rw [VectorConvertibleCode.bandwidthCost_def, hRB, hWB,
      optimalBandwidthCost_of_lt hr₀_lt hr₀_kI, hα_eq]
    set g := Nat.gcd r₀ rI
    have hr₀_eq : (r₀ : ℚ) = (g : ℚ) * (α₀ : ℚ) :=
      by exact_mod_cast (gcd_mul_piggybackAlpha r₀ rI).symm
    have hrI_eq : (rI : ℚ) = (g : ℚ) * (β₀ : ℚ) :=
      by exact_mod_cast (gcd_mul_piggybackBeta r₀ rI).symm
    have hg_ne : (g : ℚ) ≠ 0 := by exact_mod_cast (Nat.gcd_pos_of_pos_right r₀ hrI).ne'
    have hα₀_pos : 1 ≤ α₀ := one_le_piggybackAlpha (by omega : 0 < r₀)
    have hα₀_ne : (α₀ : ℚ) ≠ 0 := by exact_mod_cast (by omega : α₀ ≠ 0)
    have hsub : ((α₀ - β₀ : ℕ) : ℚ) = (α₀ : ℚ) - (β₀ : ℚ) :=
      Nat.cast_sub (piggybackBeta_lt_piggybackAlpha hrI hr₀_lt).le
    push_cast [hsub]
    rw [hr₀_eq, hrI_eq]
    field_simp [hg_ne, hα₀_ne]
    ring

/-- **Simultaneous multi-target bandwidth-optimal conversion (`Section V.C`)**:
from any `(kI, lam * kI, rMax)`-prefix-block-reconstructible initial parity matrix `P_I` and
nonempty target list `rs` (`rI < r < kI`, `r ≤ rMax`), there exists a single shared `[kI + rI, kI,
α]` vector MDS initial code `initCode` at `α = multiPiggybackAlpha rI rs` supporting
bandwidth-optimal conversion to every `r ∈ rs`. -/
theorem exists_isBandwidthOptimal_multiTarget_of_isPrefixBlockReconstructible
    {F : Type*} [Field F] {kI rI lam rMax : ℕ}
    (hrI : 1 ≤ rI) (hlam : 2 ≤ lam) {rs : List ℕ} (hrs_ne : rs ≠ [])
    (hrs : ∀ r ∈ rs, rI < r ∧ r < kI ∧ r ≤ rMax)
    {P_I : Matrix (Fin kI) (Fin rMax) F} (hP : IsPrefixBlockReconstructible kI lam rMax P_I) :
    ∃ initCode : VectorLinearCode F (Fin kI ⊕ Fin rI) (multiPiggybackAlpha rI rs),
      IsVectorMDS kI initCode ∧
      ∀ r ∈ rs, ∃ C : VectorConvertibleCode F kI rI r lam (multiPiggybackAlpha rI rs),
        C.initCode = initCode ∧ C.IsBandwidthOptimal := by
  obtain ⟨r₁, hr₁⟩ := List.exists_mem_of_ne_nil rs hrs_ne
  obtain ⟨hrI_lt₁, hkI_gt₁, hr₁_max⟩ := hrs r₁ hr₁
  have hkI : 1 ≤ kI := by omega
  have hrMax : rI ≤ rMax := by omega
  refine ⟨multiPiggybackInitCode hrI hrMax hrs P_I,
    isVectorMDS_multiPiggybackInitCode hkI hrI hrMax hrs hP.isSuperregular, fun r hr ↦ ?_⟩
  obtain ⟨t₀, rfl⟩ := List.mem_iff_get.mp hr
  have hr₀_lt : 1 ≤ rs.get t₀ := by
    have := (hrs (rs.get t₀) (List.get_mem rs t₀)).1
    omega
  obtain ⟨P_F, hPF_sr, hPF_fac⟩ := hP.exists_final hr₀_lt (hrs (rs.get t₀) (List.get_mem rs t₀)).2.2
  choose T hT using hPF_fac
  exact ⟨multiPiggybackConvertibleCode hrI hrMax hrs P_I t₀ P_F T, rfl,
    isBandwidthOptimal_multiPiggybackConvertibleCode hkI hrI hrMax hlam hrs
      hP.isSuperregular t₀ hPF_sr hT⟩

/-- **Unconditional finite-field simultaneous multi-target bandwidth-optimal conversion
(`q ≥ λk^I + rMax - 1`, `journal.tex:1414–1422`)**: over any finite field `F` with
`lam * kI + rMax - 1 ≤ Fintype.card F`, there exists a single shared `[kI + rI, kI, α]` vector MDS
initial code at `α = multiPiggybackAlpha rI rs` supporting bandwidth-optimal conversion to every
target `r ∈ rs`. -/
theorem exists_isBandwidthOptimal_multiTarget_of_sub_one_le_card
    {F : Type*} [Field F] [Fintype F] {kI rI lam rMax : ℕ}
    (hrI : 1 ≤ rI) (hlam : 2 ≤ lam) {rs : List ℕ} (hrs_ne : rs ≠ [])
    (hrs : ∀ r ∈ rs, rI < r ∧ r < kI ∧ r ≤ rMax) (hcard : lam * kI + rMax - 1 ≤ Fintype.card F) :
    ∃ initCode : VectorLinearCode F (Fin kI ⊕ Fin rI) (multiPiggybackAlpha rI rs),
      IsVectorMDS kI initCode ∧
      ∀ r ∈ rs, ∃ C : VectorConvertibleCode F kI rI r lam (multiPiggybackAlpha rI rs),
        C.initCode = initCode ∧ C.IsBandwidthOptimal := by
  obtain ⟨r₁, hr₁⟩ := List.exists_mem_of_ne_nil rs hrs_ne
  obtain ⟨hrI_lt₁, hkI_gt₁, hr₁_max⟩ := hrs r₁ hr₁
  obtain ⟨P_I, hP⟩ := exists_isPrefixBlockReconstructible_of_sub_one_le_card
    (by omega : 1 ≤ kI) (by omega : 1 ≤ rMax) hlam hcard
  exact exists_isBandwidthOptimal_multiTarget_of_isPrefixBlockReconstructible
    hrI hlam hrs_ne hrs hP

/-- **Sharp prime-field ground witness over `ZMod 13` (`q = 13 = λk^I + rMax - 1`)**:
witnesses `IsPrefixBlockReconstructible 5 2 4 P_I`, `multiPiggybackAlpha 2 [3, 4] = 6 < 12`, and a
single shared `[7, 5, 6]` vector MDS initial code converting bandwidth-optimally to `r ∈ [3, 4]`. -/
theorem exists_isPrefixBlockReconstructible_and_multiTarget_zmod_thirteen :
    ∃ (F : Type) (_ : Field F) (P_I : Matrix (Fin 5) (Fin 4) F)
      (initCode : VectorLinearCode F (Fin 5 ⊕ Fin 2) 6)
      (C₃ : VectorConvertibleCode F 5 2 3 2 6) (C₄ : VectorConvertibleCode F 5 2 4 2 6),
      Nat.card F = 13 ∧ 2 * 5 + 4 - 1 = Nat.card F ∧ IsPrefixBlockReconstructible 5 2 4 P_I ∧
      multiPiggybackAlpha 2 [3, 4] = 6 ∧ multiPiggybackAlpha 2 [3, 4] < [3, 4].prod ∧
      IsVectorMDS 5 initCode ∧ C₃.initCode = initCode ∧ C₃.IsBandwidthOptimal ∧
      C₄.initCode = initCode ∧ C₄.IsBandwidthOptimal := by
  have _ : Fact (Nat.Prime 13) := ⟨by decide⟩
  obtain ⟨P_I, hP⟩ := exists_isPrefixBlockReconstructible_of_sub_one_le_card (F := ZMod 13)
    (kI := 5) (lam := 2) (rMax := 4) (by decide) (by decide) (by decide) (by rw [ZMod.card])
  have hrs : ∀ r ∈ ([3, 4] : List ℕ), 2 < r ∧ r < 5 ∧ r ≤ 4 := by decide
  obtain ⟨init₀, hMDS₀, hTargets⟩ :=
    exists_isBandwidthOptimal_multiTarget_of_isPrefixBlockReconstructible
      (by decide : 1 ≤ 2) (by decide : 2 ≤ 2) (by decide : ([3, 4] : List ℕ) ≠ []) hrs hP
  obtain ⟨C₃₀, hC₃_init, hC₃_opt⟩ := hTargets 3 (by decide)
  obtain ⟨C₄₀, hC₄_init, hC₄_opt⟩ := hTargets 4 (by decide)
  have hα : multiPiggybackAlpha 2 [3, 4] = 6 := by simp [multiPiggybackAlpha, piggybackAlpha_def]
  let eα : Fin (multiPiggybackAlpha 2 [3, 4]) ≃ Fin 6 := finCongr hα
  refine ⟨ZMod 13, inferInstance, P_I, reindexVectorCode init₀ eα,
    reindexVectorConvertibleCode C₃₀ eα, reindexVectorConvertibleCode C₄₀ eα,
    Nat.card_zmod 13, by rw [Nat.card_zmod], hP, hα,
    multiPiggybackAlpha_lt_prod_of_exists (by decide) ⟨4, by decide, by decide⟩,
    isVectorMDS_reindexVectorCode hMDS₀ eα, by simp [hC₃_init],
    isBandwidthOptimal_reindexVectorConvertibleCode hC₃_opt eα, by simp [hC₄_init],
    isBandwidthOptimal_reindexVectorConvertibleCode hC₄_opt eα⟩

/-- **Sharp characteristic-`2` extension-field ground witness over `GaloisField 2 4`
(`q = 16 = λk^I + rMax - 1`)**: witnesses `IsPrefixBlockReconstructible 6 2 5 P_I`,
`multiPiggybackAlpha 2 [4, 5] = 10 < 20`, and a single shared `[8, 6, 10]` vector MDS initial code
converting bandwidth-optimally to `r ∈ [4, 5]`. -/
theorem exists_isPrefixBlockReconstructible_and_multiTarget_galoisField_sixteen :
    ∃ (F : Type) (_ : Field F) (P_I : Matrix (Fin 6) (Fin 5) F)
      (initCode : VectorLinearCode F (Fin 6 ⊕ Fin 2) 10)
      (C₄ : VectorConvertibleCode F 6 2 4 2 10) (C₅ : VectorConvertibleCode F 6 2 5 2 10),
      Nat.card F = 16 ∧ ringChar F = 2 ∧ 2 * 6 + 5 - 1 = Nat.card F ∧
      IsPrefixBlockReconstructible 6 2 5 P_I ∧
      multiPiggybackAlpha 2 [4, 5] = 10 ∧ multiPiggybackAlpha 2 [4, 5] < [4, 5].prod ∧
      IsVectorMDS 6 initCode ∧ C₄.initCode = initCode ∧ C₄.IsBandwidthOptimal ∧
      C₅.initCode = initCode ∧ C₅.IsBandwidthOptimal := by
  let _ : Fintype (GaloisField 2 4) := Fintype.ofFinite (GaloisField 2 4)
  have hcard_nat : Nat.card (GaloisField 2 4) = 16 := by
    rw [GaloisField.card 2 4 (by decide)]
    norm_num
  have hcard_fin : Fintype.card (GaloisField 2 4) = 16 := by rwa [Fintype.card_eq_nat_card]
  obtain ⟨P_I, hP⟩ := exists_isPrefixBlockReconstructible_of_sub_one_le_card
    (F := GaloisField 2 4) (kI := 6) (lam := 2) (rMax := 5)
    (by decide) (by decide) (by decide) (by rw [hcard_fin])
  have hrs : ∀ r ∈ ([4, 5] : List ℕ), 2 < r ∧ r < 6 ∧ r ≤ 5 := by decide
  obtain ⟨init₀, hMDS₀, hTargets⟩ :=
    exists_isBandwidthOptimal_multiTarget_of_isPrefixBlockReconstructible
      (by decide : 1 ≤ 2) (by decide : 2 ≤ 2) (by decide : ([4, 5] : List ℕ) ≠ []) hrs hP
  obtain ⟨C₄₀, hC₄_init, hC₄_opt⟩ := hTargets 4 (by decide)
  obtain ⟨C₅₀, hC₅_init, hC₅_opt⟩ := hTargets 5 (by decide)
  have hα : multiPiggybackAlpha 2 [4, 5] = 10 := by simp [multiPiggybackAlpha, piggybackAlpha_def]
  let eα : Fin (multiPiggybackAlpha 2 [4, 5]) ≃ Fin 10 := finCongr hα
  refine ⟨GaloisField 2 4, inferInstance, P_I, reindexVectorCode init₀ eα,
    reindexVectorConvertibleCode C₄₀ eα, reindexVectorConvertibleCode C₅₀ eα,
    hcard_nat, ringChar.eq (GaloisField 2 4) 2, by rw [hcard_nat], hP, hα,
    multiPiggybackAlpha_lt_prod_of_exists (by decide) ⟨4, by decide, by decide⟩,
    isVectorMDS_reindexVectorCode hMDS₀ eα, by simp [hC₄_init],
    isBandwidthOptimal_reindexVectorConvertibleCode hC₄_opt eα, by simp [hC₅_init],
    isBandwidthOptimal_reindexVectorConvertibleCode hC₅_opt eα⟩

end MultiTargetBandwidth

end Papers.arxiv_2508_06219
