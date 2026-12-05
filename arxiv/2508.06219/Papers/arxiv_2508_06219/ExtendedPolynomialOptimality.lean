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

public import Papers.arxiv_2508_06219.ExtendedPolynomial

/-!
# Block-Reconstructible Extraction, Conditional Field-Size Optimality, and Triply-Extended GRS Codes

Formalization of systematic block-reconstructible matrix extraction, conditional field-size
optimality under Segre's MDS Conjecture, Remark 5 counterexample, Remark 6 triply-extended GRS
convertible codes in characteristic `2`, and point-at-infinity-first doubly-extended systematic
parity matrices from Section IV.B and Section V.C of Ramkumar, Kong, Sai, Vajha, and Krishnan,
*On MDS Convertible Codes in the Merge Regime* (`arXiv:2508.06219`):

1. Systematic `IsBlockReconstructible` parity-matrix extraction from parity-reading MDS
   convertible codes (`exists_isBlockReconstructible_of_parityRead`,
   `exists_isBlockReconstructible_of_sub_one_le_card`).
2. Remark 5 counterexample (`GaloisField 2 3`) and repaired conditional field-size optimality
   under `Coding.MDSConjecture` (`max_sub_one_le_card_of_mdsConjecture`).
3. Triply-extended GRS convertible codes in characteristic `2` for `r^I = r^F = 3` (Remark 6).
4. Point-at-infinity-first doubly-extended parity blocks (`infZeroParityMatrix`,
   `infZeroSysParity`, `submatrix_infZeroSysParity_eq`) supporting prefix block-reconstructibility.

## Main declarations

* `Papers.arxiv_2508_06219.exists_isBlockReconstructible_of_parityRead`,
  `Papers.arxiv_2508_06219.exists_isBlockReconstructible_of_sub_one_le_card`.
* `Papers.arxiv_2508_06219.exists_isAccessOptimal_galoisField_two_three_counterexample`,
  `Papers.arxiv_2508_06219.max_sub_one_le_card_of_mdsConjecture`.
* `Papers.arxiv_2508_06219.triplyExtParityMatrix`,
  `Papers.arxiv_2508_06219.det_triplyExtParityMatrix`,
  `Papers.arxiv_2508_06219.isUnit_triplyExtParityMatrix`,
  `Papers.arxiv_2508_06219.triplyExtConvertibleCode`,
  `Papers.arxiv_2508_06219.isAccessOptimal_triplyExtConvertibleCode`,
  `Papers.arxiv_2508_06219.exists_isAccessOptimal_char_two_three`.
* `Papers.arxiv_2508_06219.infZeroParityMatrix`,
  `Papers.arxiv_2508_06219.isUnit_infZeroParityMatrix`,
  `Papers.arxiv_2508_06219.infZeroSysParity`,
  `Papers.arxiv_2508_06219.isSuperregular_infZeroSysParity`,
  `Papers.arxiv_2508_06219.submatrix_infZeroSysParity_eq`.

## Source correspondence

* `journal.tex`: Corollary 2
  (`1047–1059`), conditional optimality (`1062`), Remark 6 (`1065–1071`), Section V.C (`1416–1420`).

## Formalization notes

* **Note 1b (`journal.tex:1062`, conditional optimality for `r^I, r^F ≠ 3`)**: the claim that
  `Coding.MDSConjecture` forces `q ≥ max{k + r^I, λk + r^F} - 1` whenever `r^I, r^F ≠ 3` misses
  the characteristic-`2` hyperoval exception `k = 3` when `k + r^I > λk + r^F`. At
  `k = 3, r^I = 7, r^F = 2, λ = 2` over `𝔽_8 = GaloisField 2 3`, an access-optimal `(10, 3; 8, 6)`
  code exists with `q = 8 < 9` (`exists_isAccessOptimal_galoisField_two_three_counterexample`).
  Repaired by `ringChar F ≠ 2 ∨ k ≠ 3 ∨ k + rI ≤ lam * k + rF` in
  `max_sub_one_le_card_of_mdsConjecture`.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_06219

open TauCeti Coding Polynomial
open scoped Matrix

/-! ### 1. Systematic `IsBlockReconstructible` extraction (`q ≥ λk_I + r - 1`) -/

section BlockReconstructibleExtraction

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

/-- **Systematic `IsBlockReconstructible` extraction from parity-reading MDS convertible codes**:
if `C : ConvertibleCode F kI r r lam` is an MDS convertible code with `r ≤ kI` whose conversion
procedure reads only parity coordinates (`Sum.inr j`) from every initial codeword, then
`C.finalCode` has a systematic `(lam * kI) × r` parity matrix `P` satisfying
`IsBlockReconstructible kI lam r P`. -/
theorem exists_isBlockReconstructible_of_parityRead {F : Type*} [Field F] [DecidableEq F]
    {kI r lam : ℕ} {C : ConvertibleCode F kI r r lam} (hC : C.IsMDSConvertible) (hr : r ≤ kI)
    (hread : ∀ (ℓ : Fin lam) u, u ∈ C.readSet ℓ → ∃ j : Fin r, u = Sum.inr j) :
    ∃ P : Matrix (Fin (lam * kI)) (Fin r) F, IsBlockReconstructible kI lam r P := by
  classical
  have hlam : 1 ≤ lam := hC.one_le_lam
  have hinfoI := hC.isInformationSet_initCode; have hinfoF := hC.isInformationSet_finalCode
  let eI_s := sumInlRangeEquiv (Fin kI) (Fin r); let eI_c := sumInlComplEquiv (Fin kI) (Fin r)
  let P_I := (hinfoI.generatorMatrix.submatrix id Subtype.val).submatrix eI_s eI_c
  let eF_s := sumInlRangeEquiv (Fin lam × Fin kI) (Fin r)
  let eF_c := sumInlComplEquiv (Fin lam × Fin kI) (Fin r)
  let P_mat := (hinfoF.generatorMatrix.submatrix id Subtype.val).submatrix eF_s eF_c
  let P := P_mat.submatrix finProdFinEquiv.symm id
  have hP : P.IsSuperregular :=
    (((isMDS_iff_isSuperregular_of_isInformationSet hinfoF).mp hC.isMDS_finalCode).2.submatrix
      eF_s.injective eF_c.injective).submatrix finProdFinEquiv.symm.injective Function.injective_id
  let cwI : (Fin kI → F) → C.initCode := fun m ↦ hinfoI.equiv.symm (m ∘ eI_s.symm)
  have hcwI_inl : ∀ m (t : Fin kI), (cwI m : Fin kI ⊕ Fin r → F) (Sum.inl t) = m t := fun m t ↦ by
    simpa [cwI, eI_s, sumInlRangeEquiv] using hinfoI.equiv_symm_apply (m ∘ eI_s.symm) (eI_s t)
  have hcwI_inr : ∀ m (j : Fin r), (cwI m : Fin kI ⊕ Fin r → F) (Sum.inr j) = (m ᵥ* P_I) j := by
    intro m j; have hv := congrFun (hinfoI.vecMul_generatorMatrix (m ∘ eI_s.symm)) (Sum.inr j)
    rw [← hv, Matrix.vecMul_eq_sum]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.vecMul, dotProduct, P_I, Matrix.submatrix_apply, id_eq, eI_c, sumInlComplEquiv]
    exact (eI_s.sum_comp fun x ↦ m (eI_s.symm x) * hinfoI.generatorMatrix x (Sum.inr j)).symm.trans
      (Finset.sum_congr rfl fun t _ ↦ by simp)
  have hfactor : ∀ ℓ : Fin lam, ∃ T : Matrix (Fin r) (Fin r) F, rowBlock P ℓ = P_I * T := by
    intro ℓ
    have hker : LinearMap.ker P_I.vecMulLinear ≤ LinearMap.ker (rowBlock P ℓ).vecMulLinear := by
      intro m hm; rw [LinearMap.mem_ker, Matrix.vecMulLinear_apply] at hm ⊢
      let c : Fin lam → C.initCode := Pi.single ℓ (cwI m)
      have hread_zero : (fun (ℓ' : Fin lam) (u : C.readSet ℓ') ↦
          (c ℓ' : Fin kI ⊕ Fin r → F) u.1) = 0 := by
        ext ℓ' ⟨u, hu⟩; by_cases hℓ : ℓ' = ℓ
        · subst hℓ; obtain ⟨j, rfl⟩ := hread ℓ' u hu; simp [c, hcwI_inr, hm]
        · simp [c, Pi.single_eq_of_ne hℓ]
      let mF : Fin lam × Fin kI → F := fun p ↦ if p.1 = ℓ then m p.2 else 0
      have hy_eq : (⟨C.mergedWord c, hC.mergedWord_mem c⟩ : C.finalCode) =
          hinfoF.equiv.symm (mF ∘ eF_s.symm) := by
        refine hinfoF.ext fun ⟨u, hu⟩ ↦ ?_; obtain ⟨p, rfl⟩ := hu; rw [hinfoF.equiv_symm_apply]
        have heq_p : eF_s.symm ⟨Sum.inl p, ⟨p, rfl⟩⟩ = p := eF_s.symm_apply_eq.mpr rfl
        simp only [Function.comp_apply, ConvertibleCode.mergedWord_inl, heq_p, mF]
        by_cases hp : p.1 = ℓ
        · subst hp; simp [c, hcwI_inl]
        · simp [c, hp]
      ext j
      have hmerged : C.mergedWord c (Sum.inr j) = 0 := by
        rw [ConvertibleCode.mergedWord_inr, hread_zero, hC.reconstruct_zero, Pi.zero_apply]
      have hv := congrFun (hinfoF.vecMul_generatorMatrix (mF ∘ eF_s.symm)) (Sum.inr j)
      have hval : C.mergedWord c (Sum.inr j) =
          (hinfoF.equiv.symm (mF ∘ eF_s.symm) : (Fin lam × Fin kI) ⊕ Fin r → F) (Sum.inr j) :=
        congrFun (congrArg Subtype.val hy_eq) (Sum.inr j)
      rw [hval, ← hv, Matrix.vecMul_eq_sum] at hmerged
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply] at hmerged
      rw [← (eF_s.sum_comp fun x ↦ mF (eF_s.symm x) * hinfoF.generatorMatrix x (Sum.inr j))]
        at hmerged
      have hj0 : (∑ p : Fin lam × Fin kI, mF p * P_mat p j) = 0 := by
        simpa [P_mat, eF_c, sumInlComplEquiv] using hmerged
      simp only [Fintype.sum_prod_type, mF, ite_mul, zero_mul] at hj0
      rw [Finset.sum_eq_single ℓ (fun x _ hx ↦ by simp [hx]) (by simp)] at hj0
      have hsum_eq : (∑ x_1 : Fin kI, m x_1 * rowBlock P ℓ x_1 j) =
          ∑ x_1 : Fin kI, if ℓ = ℓ then m x_1 * P_mat (ℓ, x_1) j else 0 :=
        Finset.sum_congr rfl fun x_1 _ ↦ by
          simp only [↓reduceIte, ← apply_finProdFinEquiv P ℓ x_1 j]; simp [P]
      exact hsum_eq.trans hj0
    let ψ_q := Submodule.liftQ (LinearMap.ker P_I.vecMulLinear) (rowBlock P ℓ).vecMulLinear hker
    let ψ_r := ψ_q.comp P_I.vecMulLinear.quotKerEquivRange.symm.toLinearMap
    obtain ⟨K, hK⟩ := Submodule.exists_isCompl (LinearMap.range P_I.vecMulLinear)
    let f := ψ_r.comp ((LinearMap.range P_I.vecMulLinear).projectionOnto K hK)
    have hf_apply : ∀ m : Fin kI → F, f (m ᵥ* P_I) = m ᵥ* rowBlock P ℓ := fun m ↦ by
      have hmem : P_I.vecMulLinear m ∈ LinearMap.range P_I.vecMulLinear := ⟨m, rfl⟩
      change ψ_r ((LinearMap.range P_I.vecMulLinear).projectionOnto K hK (P_I.vecMulLinear m)) = _
      rw [Submodule.projectionOnto_apply_left hK ⟨P_I.vecMulLinear m, hmem⟩]
      change ψ_q (P_I.vecMulLinear.quotKerEquivRange.symm ⟨P_I.vecMulLinear m, hmem⟩) = _
      rw [LinearMap.quotKerEquivRange_symm_apply_image]; rfl
    let T : Matrix (Fin r) (Fin r) F := Matrix.of fun i j ↦ f (Pi.single i 1) j
    have hT_vec : ∀ v : Fin r → F, v ᵥ* T = f v := fun v ↦ by
      have hv : v = ∑ i : Fin r, v i • Pi.single i (1 : F) := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hv]
      rw [map_sum]; ext j; simp [Matrix.vecMul, dotProduct, T, map_smul, Finset.sum_apply]
    refine ⟨T, Matrix.ext fun t j ↦ ?_⟩
    have hm := congrFun ((hT_vec (Pi.single t 1 ᵥ* P_I)).trans (hf_apply (Pi.single t 1))) j
    rw [Matrix.vecMul_vecMul] at hm
    simpa [Matrix.vecMul, dotProduct, Pi.single_apply] using hm.symm
  choose T hT using hfactor; let T₀ := T ⟨0, hlam⟩
  have hT₀_unit : IsUnit T₀ := by
    let f₀ : Fin r → Fin kI := Fin.castLE hr
    have hsub : (rowBlock P ⟨0, hlam⟩).submatrix f₀ id = (P_I.submatrix f₀ id) * T₀ := by
      ext i j; simp [T₀, hT ⟨0, hlam⟩, Matrix.mul_apply]
    have hu_lhs := (rowBlock_isSuperregular hP ⟨0, hlam⟩).isUnit_det_submatrix
      (Fin.castLE_injective hr) Function.injective_id
    rw [hsub, Matrix.det_mul] at hu_lhs
    exact (Matrix.isUnit_iff_isUnit_det T₀).mpr (isUnit_of_mul_isUnit_right hu_lhs)
  let U₀ := hT₀_unit.unit; have hU₀ : (U₀ : Matrix (Fin r) (Fin r) F) = T₀ := hT₀_unit.unit_spec
  refine ⟨P, (isBlockReconstructible_iff_exists_mul kI lam r P).mpr
    ⟨hlam, hP, fun h0 ℓ ↦ ⟨(↑(U₀⁻¹) : Matrix (Fin r) (Fin r) F) * T ℓ, ?_⟩⟩⟩
  rw [show (⟨0, h0⟩ : Fin lam) = ⟨0, hlam⟩ from rfl, hT ℓ, hT ⟨0, hlam⟩, Matrix.mul_assoc,
    show T ⟨0, hlam⟩ = (U₀ : Matrix (Fin r) (Fin r) F) from hU₀.symm,
    ← Matrix.mul_assoc (U₀ : Matrix (Fin r) (Fin r) F), Units.mul_inv, Matrix.one_mul]

/-- **Systematic `IsBlockReconstructible` existence (`q ≥ λkI + r - 1`)**. -/
theorem exists_isBlockReconstructible_of_sub_one_le_card {F : Type*} [Field F] [Fintype F]
    {kI r lam : ℕ} (hkI : 1 ≤ kI) (hr : r ≤ kI) (hlam : 2 ≤ lam)
    (hcard : lam * kI + r - 1 ≤ Fintype.card F) :
    ∃ P : Matrix (Fin (lam * kI)) (Fin r) F, IsBlockReconstructible kI lam r P := by
  classical
  have hmax : max (kI + r) (lam * kI + r) - 1 ≤ Fintype.card F := by
    have hk_le : kI ≤ lam * kI := Nat.le_mul_of_pos_left kI (by omega)
    rwa [max_eq_right (by omega)]
  obtain ⟨C, hAO, hread⟩ := exists_isAccessOptimal_parityRead_of_max_sub_one_le_card hkI
    (le_min hr le_rfl) hlam hmax
  exact exists_isBlockReconstructible_of_parityRead hAO.isMDSConvertible hr hread

end BlockReconstructibleExtraction

/-! ### 2. Conditional field-size optimality and Remark 5 counterexample over `GaloisField 2 3` -/

section ConditionalOptimalityAndCounterexample

private lemma linearIndepOn_of_forall_isUnit_submatrix {F ι : Type*} [Field F] [Finite ι]
    {G : Matrix (Fin 3) ι F} (hunit : ∀ g : Fin 3 → ι, Function.Injective g →
      IsUnit (G.submatrix id g)) {s : Set ι} (hs : s.ncard = 3) : LinearIndepOn F G.col s := by
  classical
  let _ := Fintype.ofFinite ι; let _ := Fintype.ofFinite s
  let e_s : Fin 3 ≃ s := Fintype.equivOfCardEq (by simp [Set.fintypeCard_eq_ncard, hs])
  let g := Subtype.val ∘ e_s; obtain ⟨U, hU⟩ := hunit g (Subtype.val_injective.comp e_s.injective)
  rw [linearIndepOn_iff']; intro t c hts hsum k hk
  let c' : s → F := fun x ↦ if hx : x.1 ∈ t then c x.1 else 0
  have hsum_s : ∑ x : s, c' x • G.col x.1 = 0 := by
    have h1 : ∑ x : s, c' x • G.col x.1 =
        ∑ x ∈ Finset.univ.filter (fun x : s ↦ x.1 ∈ t), c x.1 • G.col x.1 := by
      simp [c', Finset.sum_filter]
    let emb : t ↪ s := ⟨fun x ↦ ⟨x.1, hts x.2⟩,
      fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : s → ι) h)⟩
    have hfilt : Finset.univ.filter (fun x : s ↦ x.1 ∈ t) = (Finset.univ : Finset t).map emb := by
      ext ⟨x, hx⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun h ↦ ⟨⟨x, h⟩, rfl⟩, fun ⟨⟨a, ha_t⟩, ha⟩ ↦ by
        have ha' : a = x := congrArg (Subtype.val : s → ι) ha; exact ha' ▸ ha_t⟩
    rw [h1, hfilt, Finset.sum_map]
    exact (Finset.sum_congr rfl fun _ _ ↦ rfl).trans
      ((Finset.sum_coe_sort t (fun x ↦ c x • G.col x)).trans hsum)
  have hmul : (G.submatrix id g) *ᵥ (c' ∘ e_s) = 0 := by
    ext r; have hr := congrFun hsum_s r; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.col_apply, Pi.zero_apply] at hr; simp only [Matrix.mulVec, dotProduct,
      Matrix.submatrix_apply, id_eq, Function.comp_apply, Pi.zero_apply, g]; rw [← hr]
    exact (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _).trans (e_s.sum_comp fun x ↦ c' x * G r x.1)
  have hcz := congrArg ((↑(U⁻¹) : Matrix (Fin 3) (Fin 3) F) *ᵥ ·) hmul
  rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, ← hU, Units.inv_mul, Matrix.one_mulVec] at hcz
  simpa only [Function.comp_apply, Equiv.apply_symm_apply, c', hk, ↓reduceDIte, Pi.zero_apply]
    using congrFun hcz (e_s.symm ⟨k, hts hk⟩)

private lemma isUnit_submatrix_of_linearIndepOn_col {F ι : Type*} [Field F]
    {M : Matrix (Fin 3) ι F} (hli : ∀ t : Set ι, t.ncard = 3 → LinearIndepOn F M.col t)
    {g : Fin 3 → ι} (hg : Function.Injective g) : IsUnit (M.submatrix id g) := by
  classical
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]; intro hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let t := Set.range g; have ht := hli t (by rw [Set.ncard_range_of_injective hg, Nat.card_fin])
  rw [linearIndepOn_iff'] at ht
  let c_t : ι → F := fun x ↦ if hx : x ∈ t then v ((Equiv.ofInjective g hg).symm ⟨x, hx⟩) else 0
  let tf := Finset.univ.image g
  have htf_sub : (tf : Set ι) ⊆ t := fun x hx ↦ by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx; exact Set.mem_range_self k
  have hsum : ∑ x ∈ tf, c_t x • M.col x = 0 := by
    rw [Finset.sum_image (fun _ _ _ _ hab ↦ hg hab)]; ext r; have hvr := congrFun hv r
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply, Pi.zero_apply,
      Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq] at hvr ⊢; rw [← hvr]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk_mem : g k ∈ t := Set.mem_range_self k
    have hsym : (Equiv.ofInjective g hg).symm ⟨g k, hk_mem⟩ = k :=
      (Equiv.ofInjective g hg).symm_apply_eq.mpr rfl
    simp only [c_t, hk_mem, ↓reduceDIte, hsym, mul_comm]
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hv0
  have hzero := ht tf c_t htf_sub hsum (g k₀) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hk0_mem : g k₀ ∈ t := Set.mem_range_self k₀
  have hsym0 : (Equiv.ofInjective g hg).symm ⟨g k₀, hk0_mem⟩ = k₀ :=
    (Equiv.ofInjective g hg).symm_apply_eq.mpr rfl
  simp only [c_t, hk0_mem, ↓reduceDIte, hsym0] at hzero; exact hk₀ hzero

private def fin37To55 : Fin 3 ⊕ Fin 7 ≃ Fin 5 ⊕ Fin 5 where
  toFun
    | Sum.inl i => Sum.inl ⟨i.1, by omega⟩
    | Sum.inr j => if hj : j.1 < 2 then Sum.inl ⟨3 + j.1, by omega⟩ else Sum.inr ⟨j.1 - 2, by omega⟩
  invFun
    | Sum.inl m => if hm : m.1 < 3 then Sum.inl ⟨m.1, hm⟩ else Sum.inr ⟨m.1 - 3, by omega⟩
    | Sum.inr n => Sum.inr ⟨n.1 + 2, by omega⟩
  left_inv
    | Sum.inl i => by simp [i.2]
    | Sum.inr j => by
        by_cases hj : j.1 < 2
        · simp [hj, show ¬ 3 + j.1 < 3 by omega]
        · simp only [hj, ↓reduceDIte]; congr 1; ext; dsimp; omega
  right_inv
    | Sum.inl m => by
        by_cases hm : m.1 < 3
        · simp [hm]
        · simp only [hm, ↓reduceDIte, show m.1 - 3 < 2 by omega, ↓reduceDIte]
          apply congrArg Sum.inl; ext; dsimp; omega
    | Sum.inr n => by simp [show ¬ n.1 + 2 < 2 by omega]

private lemma exists_superregular_ext_of_char_two_card_eight {F : Type*}
    [Field F] [CharP F 2] [Fintype F] (hcard : Fintype.card F = 8)
    (Q : Matrix (Fin 3) (Fin 2) F) (hQ : Q.IsSuperregular) :
    ∃ P_I : Matrix (Fin 3) (Fin 7) F, P_I.IsSuperregular ∧
      ∀ (i : Fin 3) (j : Fin 2), P_I i (Fin.castLE (by omega) j) = Q i j := by
  classical
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hadd_ne : ∀ {x y : F}, x ≠ y → x + y ≠ 0 := fun {x y} hne hadd ↦ hne (by
    calc x = x + 2 * y := by simp [h2]
      _ = (x + y) + y := by ring
      _ = y := by rw [hadd, zero_add])
  let a : Fin 3 → F := fun i ↦ Q i 0; let c : Fin 3 → F := fun i ↦ Q i 1 * (a i)⁻¹
  have ha_ne : ∀ i, a i ≠ 0 := fun i ↦ hQ.entry_ne_zero i 0
  have hc_ne : ∀ i, c i ≠ 0 := fun i ↦ mul_ne_zero (hQ.entry_ne_zero i 1) (inv_ne_zero (ha_ne i))
  have hc_inj : Function.Injective c := fun i₁ i₂ h12 ↦ by
    by_contra hne
    have hdet := hQ.det_submatrix_ne_zero (f := ![i₁, i₂]) (g := ![0, 1])
      (fun x y h ↦ by fin_cases x <;> fin_cases y <;> simp_all [Ne.symm hne])
      (fun x y h ↦ by fin_cases x <;> fin_cases y <;> simp_all)
    rw [Matrix.det_fin_two] at hdet; simp only [Matrix.submatrix_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at hdet
    have hmul2 := congrArg (· * (a i₁ * a i₂)) h12
    have ha1 := ha_ne i₁; have ha2 := ha_ne i₂
    have h1 : Q i₁ 1 * (a i₁)⁻¹ * (a i₁ * a i₂) = Q i₁ 1 * a i₂ := by field_simp
    have h2' : Q i₂ 1 * (a i₂)⁻¹ * (a i₁ * a i₂) = Q i₂ 1 * a i₁ := by field_simp
    rw [h1, h2'] at hmul2; exact hdet (by
      calc Q i₁ 0 * Q i₂ 1 - Q i₁ 1 * Q i₂ 0 = a i₁ * Q i₂ 1 - Q i₁ 1 * a i₂ := rfl
        _ = 0 := by linear_combination -hmul2)
  let α₀ := c 0 * (c 1 + c 2); let α₁ := c 1 * (c 0 + c 2); let α₂ := c 2 * (c 0 + c 1)
  have hα₀ : α₀ ≠ 0 := mul_ne_zero (hc_ne 0) (hadd_ne (hc_inj.ne (by decide)))
  have hα₁ : α₁ ≠ 0 := mul_ne_zero (hc_ne 1) (hadd_ne (hc_inj.ne (by decide)))
  have hα₂ : α₂ ≠ 0 := mul_ne_zero (hc_ne 2) (hadd_ne (hc_inj.ne (by decide)))
  have hα_sum : α₀ + α₁ + α₂ = 0 := by
    calc α₀ + α₁ + α₂ = 2 * (c 0 * c 1 + c 0 * c 2 + c 1 * c 2) := by simp only [α₀, α₁, α₂]; ring
      _ = 0 := by simp [h2]
  let L : Matrix (Fin 3) (Fin 3) F := Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => α₀ | 0, 1 => α₀ | 1, 1 => α₁ | 1, 2 => α₁ | 2, 1 => α₂ | _, _ => 0
  have hL_unit : IsUnit L := (Matrix.isUnit_iff_isUnit_det L).mpr <| isUnit_iff_ne_zero.mpr <| by
    rw [Matrix.det_fin_three]; dsimp only [L, Matrix.of_apply]
    simpa using neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hα₀ hα₁) hα₂)
  let eF : Fin 8 ≃ F := Fintype.equivOfCardEq (by simp [hcard])
  let H := L * triplyExtVandermonde eF
  have hC_tri := isMDS_triplyExtendedGRS eF.injective 1 (by simp)
  have htri_indep : ∀ t : Set (Fin 8 ⊕ Fin 2), t.ncard = 3 →
      LinearIndepOn F (triplyExtVandermonde eF).col t := fun t ht ↦ by
    have hH_chk : (triplyExtendedGRS eF 1).IsParityCheckMatrix
        (triplyExtVandermondeScaled eF 1) := by
      rw [triplyExtendedGRS_def]; exact Matrix.isParityCheckMatrix_checkedBy _
    have htri := (LinearCode.isMDS_iff_linearIndepOn_col_of_isParityCheckMatrix hC_tri.ne_bot
      hH_chk).mp hC_tri t (by
        rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, finrank_triplyExtendedGRS,
          Fintype.card_fin]; exact ht)
    rwa [show triplyExtVandermondeScaled eF 1 = triplyExtVandermonde eF from by ext; simp] at htri
  let t₁ := α₀ * α₁⁻¹; let t₂ := (c 1 * α₀) * (c 0 * α₁)⁻¹
  let s₃ := α₀ * α₁⁻¹ * α₂; let s₄ := (c 1 * α₀ * α₂) * (c 0 * c 2 * α₁)⁻¹
  have hs₃ : s₃ ≠ 0 := mul_ne_zero (mul_ne_zero hα₀ (inv_ne_zero hα₁)) hα₂
  have hs₄ : s₄ ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (hc_ne 1) hα₀) hα₂)
    (inv_ne_zero (mul_ne_zero (mul_ne_zero (hc_ne 0) (hc_ne 2)) hα₁))
  have ht₁_0 : t₁ ≠ 0 := mul_ne_zero hα₀ (inv_ne_zero hα₁)
  have ht₁_1 : t₁ ≠ 1 := fun h ↦ hα₂ (by
    have h01 : α₀ = α₁ := by simpa [t₁, inv_mul_cancel_right₀ hα₁] using congrArg (· * α₁) h
    calc α₂ = α₀ + α₁ + α₂ - 2 * α₀ := by rw [h01]; ring
      _ = 0 := by simp [hα_sum, h2])
  have ht₂_0 : t₂ ≠ 0 := mul_ne_zero (mul_ne_zero (hc_ne 1) hα₀)
    (inv_ne_zero (mul_ne_zero (hc_ne 0) hα₁))
  have ht₂_1 : t₂ ≠ 1 := fun h ↦ by
    have heq : c 1 * α₀ = c 0 * α₁ := by
      have hm := congrArg (· * (c 0 * α₁)) h
      rw [show t₂ = (c 1 * α₀) * (c 0 * α₁)⁻¹ from rfl, mul_assoc,
        inv_mul_cancel₀ (mul_ne_zero (hc_ne 0) hα₁), mul_one, one_mul] at hm; exact hm
    exact mul_ne_zero (mul_ne_zero hα₂ (hc_ne 0)) (hc_ne 1) (by
      calc α₂ * c 0 * c 1 = c 2 * (c 0 * α₁ + c 1 * α₀) - 2 * (c 0 * c 1 * c 2 ^ 2) := by
              simp only [α₀, α₁, α₂]; ring
        _ = 0 := by rw [← heq, ← two_mul]; simp [h2])
  have ht₂_t₁ : t₂ ≠ t₁ := fun h ↦ hc_inj.ne (by decide : (1 : Fin 3) ≠ 0) (by
    have h0 := hα₀; have h1 := hα₁; have hc0 := hc_ne 0
    calc c 1 = t₂ * (c 0 * α₁) * α₀⁻¹ := by simp only [t₂]; field_simp
      _ = t₁ * (c 0 * α₁) * α₀⁻¹ := by rw [h]
      _ = c 0 := by simp only [t₁]; field_simp)
  let uVec : Fin 5 → Fin 8 ⊕ Fin 2 := ![Sum.inl (eF.symm 0), Sum.inr 1,
    Sum.inl (eF.symm 1), Sum.inl (eF.symm t₁), Sum.inl (eF.symm t₂)]
  have hu_inj : Function.Injective uVec := fun x y hxy ↦ by
    fin_cases x <;> fin_cases y <;> dsimp [uVec] at hxy
    all_goals try rfl
    all_goals try cases hxy
    all_goals
      have h := eF.symm.injective (Sum.inl.inj hxy)
      exact False.elim (by
        first
        | exact zero_ne_one h | exact zero_ne_one h.symm
        | exact ht₁_0 h | exact ht₁_0.symm h | exact ht₁_1 h | exact ht₁_1.symm h
        | exact ht₂_0 h | exact ht₂_0.symm h | exact ht₂_1 h | exact ht₂_1.symm h
        | exact ht₂_t₁ h | exact ht₂_t₁.symm h)
  have hsUc_card : Fintype.card ↥((Set.range uVec)ᶜ) = 5 := by
    have hsum := Set.ncard_add_ncard_compl (Set.range uVec)
    rw [Nat.card_eq_fintype_card, Set.ncard_range_of_injective hu_inj, Nat.card_fin,
      ← Set.fintypeCard_eq_ncard] at hsum; simp only [Fintype.card_sum, Fintype.card_fin] at hsum
    omega
  let e_five_pair : Fin 5 ⊕ Fin 5 ≃ Fin 8 ⊕ Fin 2 := ((Equiv.ofInjective uVec hu_inj).sumCongr
    (Fintype.equivOfCardEq (by simp [hsUc_card]))).trans (Equiv.Set.sumCompl (Set.range uVec))
  let e_perm := fin37To55.trans e_five_pair
  let D_row := Matrix.diagonal a
  have hD_row_unit : IsUnit D_row := (Matrix.isUnit_iff_isUnit_det _).mpr <| by
    rw [Matrix.det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ ha_ne i
  let dVec : Fin 3 ⊕ Fin 7 → Fˣ := Sum.elim
    ![Units.mk0 (a 0 * α₀) (mul_ne_zero (ha_ne 0) hα₀),
      Units.mk0 (a 1 * α₁) (mul_ne_zero (ha_ne 1) hα₁),
      Units.mk0 (a 2 * α₂) (mul_ne_zero (ha_ne 2) hα₂)]⁻¹
    (fun j ↦ if j.1 = 0 then (Units.mk0 s₃ hs₃)⁻¹ else if j.1 = 1 then (Units.mk0 s₄ hs₄)⁻¹ else 1)
  let G := (D_row * H * Matrix.diagonal (fun x ↦ (dVec (e_perm.symm x) : F))).submatrix id e_perm
  have hep_inl : ∀ k : Fin 3, e_perm (Sum.inl k) = uVec (Fin.castLE (by omega) k) := fun k ↦ by
    fin_cases k <;> simp [e_perm, e_five_pair, fin37To55]
  have hep0 : e_perm (Sum.inr (Fin.castLE (by omega) (0 : Fin 2))) = uVec 3 := by
    simp [e_perm, e_five_pair, fin37To55]
  have hep1 : e_perm (Sum.inr (Fin.castLE (by omega) (1 : Fin 2))) = uVec 4 := by
    simp [e_perm, e_five_pair, fin37To55]
  have hG_entry : ∀ r z,
      G r z = (a r * ∑ k : Fin 3, L r k * triplyExtVandermonde eF k (e_perm z)) * (dVec z : F) := by
    intro r z; rw [show G r z = (D_row * H * Matrix.diagonal (fun x ↦
      (dVec (e_perm.symm x) : F))) r (e_perm z) from rfl, Matrix.mul_diagonal,
      Equiv.symm_apply_apply]
    simp only [Matrix.mul_apply, D_row, Matrix.diagonal_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, H]
  have hG_inl : G.submatrix id Sum.inl = 1 := by
    ext r i; rw [Matrix.submatrix_apply, id_eq, hG_entry, hep_inl]
    fin_cases i <;> fin_cases r <;> simp [L, uVec, dVec, triplyExtVandermonde_apply_inl,
      triplyExtVandermonde_apply_inr, Fin.sum_univ_three, h2, ← two_mul] <;>
      field_simp [ha_ne, hα₀, hα₁, hα₂]
  let P_I := G.submatrix id Sum.inr
  have hG_eq : G = Matrix.fromCols (1 : Matrix (Fin 3) (Fin 3) F) P_I := by
    ext r (i | j); exacts [congrFun (congrFun hG_inl r) i, rfl]
  have hP_I_Q : ∀ (i : Fin 3) (j : Fin 2), P_I i (Fin.castLE (by omega) j) = Q i j := fun i j ↦ by
    have h10 : α₀ + α₁ = α₂ := by
      calc α₀ + α₁ = (α₀ + α₁ + α₂) - α₂ := by ring
        _ = -α₂ := by rw [hα_sum, zero_sub]
        _ = α₂ := by linear_combination -α₂ * h2
    have h1t2 : 1 + t₂ = (c 1 * α₂) * (c 2 * α₁)⁻¹ := by
      have hc0 := hc_ne 0; have hc2 := hc_ne 2; have h1 := hα₁
      have h0 : c 2 * (c 0 * α₁ + c 1 * α₀) = c 0 * c 1 * α₂ := by
        calc c 2 * (c 0 * α₁ + c 1 * α₀) = c 0 * c 1 * (c 2 * (c 0 + c 1)) +
              2 * (c 0 * c 1 * c 2 ^ 2) := by simp only [α₀, α₁]; ring
          _ = c 0 * c 1 * α₂ := by simp [α₂, h2]
      calc 1 + t₂ = (c 0 * α₁ + c 1 * α₀) * (c 0 * α₁)⁻¹ := by simp [t₂]; field_simp
        _ = (c 2 * (c 0 * α₁ + c 1 * α₀)) * (c 2 * c 0 * α₁)⁻¹ := by field_simp
        _ = (c 1 * α₂) * (c 2 * α₁)⁻¹ := by rw [h0]; field_simp
    have hu3 : uVec 3 = Sum.inl (eF.symm t₁) := rfl; have hu4 : uVec 4 = Sum.inl (eF.symm t₂) := rfl
    fin_cases j
    · change G i (Sum.inr (Fin.castLE (by omega) (0 : Fin 2))) = Q i 0
      rw [hG_entry, hep0, hu3, show (dVec (Sum.inr (Fin.castLE (by omega) (0 : Fin 2))) : F) =
        s₃⁻¹ by simp [dVec]]
      have hsum_i : ∑ k : Fin 3, L i k * triplyExtVandermonde eF k (Sum.inl (eF.symm t₁)) = s₃ := by
        rw [Fin.sum_univ_three]; fin_cases i <;> simp only [L, Matrix.of_apply,
          triplyExtVandermonde_apply_inl, Equiv.apply_symm_apply, zero_mul, add_zero, zero_add]
        · calc α₀ * t₁ ^ 0 + α₀ * t₁ ^ 1 = α₀ * α₁⁻¹ * (α₀ + α₁) := by
                simp [t₁]; field_simp [hα₁]; ring
            _ = s₃ := by rw [h10]
        · calc α₁ * t₁ ^ 1 + α₁ * t₁ ^ 2 = α₀ * α₁⁻¹ * (α₀ + α₁) := by
                simp [t₁]; field_simp [hα₁]; ring
            _ = s₃ := by rw [h10]
        · simp [s₃, t₁]; ring
      rw [hsum_i, mul_assoc, mul_inv_cancel₀ hs₃, mul_one]
    · change G i (Sum.inr (Fin.castLE (by omega) (1 : Fin 2))) = Q i 1
      rw [hG_entry, hep1, hu4, show (dVec (Sum.inr (Fin.castLE (by omega) (1 : Fin 2))) : F) =
        s₄⁻¹ by simp [dVec]]
      have hsum_i :
          ∑ k : Fin 3, L i k * triplyExtVandermonde eF k (Sum.inl (eF.symm t₂)) = s₄ * c i := by
        rw [Fin.sum_univ_three]; fin_cases i <;> simp only [L, Matrix.of_apply,
          triplyExtVandermonde_apply_inl, Equiv.apply_symm_apply, zero_mul, add_zero, zero_add]
        · calc α₀ * t₂ ^ 0 + α₀ * t₂ ^ 1 = α₀ * (1 + t₂) := by ring
            _ = α₀ * ((c 1 * α₂) * (c 2 * α₁)⁻¹) := by rw [h1t2]
            _ = s₄ * c 0 := by simp [s₄]; field_simp [hc_ne 0, hc_ne 2, hα₁]
        · calc α₁ * t₂ ^ 1 + α₁ * t₂ ^ 2 = α₁ * t₂ * (1 + t₂) := by ring
            _ = α₁ * ((c 1 * α₀) * (c 0 * α₁)⁻¹) * ((c 1 * α₂) * (c 2 * α₁)⁻¹) := by rw [h1t2]
            _ = s₄ * c 1 := by simp [s₄]; field_simp [hc_ne 0, hc_ne 2, hα₁]
        · simp [s₄, t₂]; field_simp [hc_ne 0, hc_ne 2, hα₁]
      rw [hsum_i]; have hai := ha_ne i; simp only [c]; field_simp [hs₄]
  have hG_unit : ∀ g : Fin 3 → Fin 3 ⊕ Fin 7, Function.Injective g → IsUnit (G.submatrix id g) := by
    intro g hg
    have htri_unit := isUnit_submatrix_of_linearIndepOn_col htri_indep (e_perm.injective.comp hg)
    have hsub_eq : G.submatrix id g = D_row * L * ((triplyExtVandermonde eF).submatrix id
        (e_perm ∘ g)) * Matrix.diagonal (fun k ↦ (dVec (g k) : F)) := by
      ext r k; rw [Matrix.submatrix_apply, id_eq, hG_entry, Matrix.mul_diagonal, Matrix.mul_apply]
      simp only [Matrix.mul_apply, D_row, Matrix.diagonal_apply, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.submatrix_apply, id_eq,
        Function.comp_apply, Finset.mul_sum]
      exact congrArg (· * (dVec (g k) : F)) (Finset.sum_congr rfl fun j _ ↦ (mul_assoc _ _ _).symm)
    have hdiag_unit : IsUnit (Matrix.diagonal (fun k : Fin 3 ↦ (dVec (g k) : F))) := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero]
      exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ (dVec (g k)).ne_zero
    rw [hsub_eq]; exact ((hD_row_unit.mul hL_unit).mul htri_unit).mul hdiag_unit
  have hG_mds : IsMDS G.generatedBy := by
    have hli : LinearIndependent F G.row := by
      rw [hG_eq]; exact Matrix.linearIndependent_row_one_fromCols P_I
    have hG_gen := Matrix.isGeneratorMatrix_generatedBy G
    have hdim : Module.finrank F G.generatedBy = 3 := by
      simpa using (LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
        hG_gen hli).symm
    have hne : G.generatedBy ≠ ⊥ := fun h0 ↦ by rw [h0, finrank_bot] at hdim; omega
    rw [LinearCode.isMDS_iff_linearIndepOn_col_of_isGeneratorMatrix hne hG_gen hli]
    intro s hs; rw [hdim] at hs; exact linearIndepOn_of_forall_isUnit_submatrix hG_unit hs
  rw [hG_eq] at hG_mds
  exact ⟨P_I, (isMDS_generatedBy_one_fromCols_iff_isSuperregular P_I).mp hG_mds, hP_I_Q⟩

section GaloisFieldEightWitness

/-- Local `Fintype` instance on `GaloisField 2 3` (`𝔽_8`) for the Remark 5 witness. -/
local instance instFintypeGaloisFieldTwoThree : Fintype (GaloisField 2 3) := Fintype.ofFinite _

/-- Local `DecidableEq` instance on `GaloisField 2 3` (`𝔽_8`) for the Remark 5 witness. -/
local instance instDecidableEqGaloisFieldTwoThree : DecidableEq (GaloisField 2 3) :=
  Classical.decEq _

/-- **Remark 5 counterexample (`(10, 3; 8, 6)` access-optimal MDS convertible code over
`GaloisField 2 3`)**. -/
theorem exists_isAccessOptimal_galoisField_two_three_counterexample :
    (∃ C : ConvertibleCode (GaloisField 2 3) 3 7 2 2, C.IsAccessOptimal) ∧
      Fintype.card (GaloisField 2 3) = 8 ∧
      Fintype.card (GaloisField 2 3) < max (3 + 7) (2 * 3 + 2) - 1 := by
  have hcard : Fintype.card (GaloisField 2 3) = 8 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 3 (by decide)]; norm_num
  obtain ⟨P_F, hPF⟩ := exists_isBlockReconstructible_of_sub_one_le_card (F := GaloisField 2 3)
    (kI := 3) (r := 2) (lam := 2) (by omega) (by omega) (by omega) (by rw [hcard]; omega)
  let Q := rowBlock P_F ⟨0, by omega⟩
  obtain ⟨P_I, hPI, hPI_Q⟩ := exists_superregular_ext_of_char_two_card_eight hcard Q
    (rowBlock_isSuperregular hPF.isSuperregular ⟨0, by omega⟩)
  let T ℓ := Classical.choose (hPF.exists_mul ℓ)
  have hT : ∀ ℓ : Fin 2, rowBlock P_F ℓ = Q * T ℓ :=
    fun ℓ ↦ Classical.choose_spec (hPF.exists_mul ℓ)
  let C : ConvertibleCode (GaloisField 2 3) 3 7 2 2 :=
    { initCode := (Matrix.fromCols (1 : Matrix (Fin 3) (Fin 3) _) P_I).generatedBy
      finalCode := (Matrix.fromCols (1 : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) _)
        (P_F.submatrix finProdFinEquiv id)).generatedBy
      readSet := fun _ ↦ Finset.univ.image (fun j : Fin 2 ↦ Sum.inr (Fin.castLE (by omega) j))
      reconstruct := fun rVec j ↦ ∑ ℓ : Fin 2, ∑ u : Fin 2, rVec ℓ ⟨Sum.inr
        (Fin.castLE (by omega) u), Finset.mem_image_of_mem _ (Finset.mem_univ u)⟩ * T ℓ u j }
  have hMDS : C.IsMDSConvertible := by
    rw [ConvertibleCode.isMDSConvertible_def]
    refine ⟨le_refl 2, ?_, ?_, ?_, ?_, fun c ↦ ?_⟩
    · change Module.finrank _ (Matrix.fromCols (1 : Matrix (Fin 3) (Fin 3) _) P_I).generatedBy = 3
      rw [Matrix.finrank_generatedBy, (Matrix.linearIndependent_row_one_fromCols P_I).rank_matrix,
        Fintype.card_fin]
    · exact (isMDS_generatedBy_one_fromCols_iff_isSuperregular P_I).mpr hPI
    · change Module.finrank _ (Matrix.fromCols (1 : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) _)
          (P_F.submatrix finProdFinEquiv id)).generatedBy = 2 * 3
      rw [Matrix.finrank_generatedBy, (Matrix.linearIndependent_row_one_fromCols _).rank_matrix,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    · exact (isMDS_generatedBy_one_fromCols_iff_isSuperregular _).mpr
        (hPF.isSuperregular.submatrix finProdFinEquiv.injective Function.injective_id)
    · refine Matrix.mem_generatedBy_iff.mpr
        ⟨fun p ↦ (c p.1 : Fin 3 ⊕ Fin 7 → GaloisField 2 3) (Sum.inl p.2), ?_⟩
      ext (p | j)
      · simp [ConvertibleCode.mergedWord_inl]
      · rw [ConvertibleCode.mergedWord_inr]
        simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, Matrix.fromCols_apply_inr,
          Matrix.submatrix_apply, id_eq, C]
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        obtain ⟨a, ha⟩ := Matrix.mem_generatedBy_iff.mp (c ℓ).2
        have ha_inl : ∀ t, a t = (c ℓ : Fin 3 ⊕ Fin 7 → GaloisField 2 3) (Sum.inl t) :=
          fun t ↦ by simpa using congrFun ha (Sum.inl t)
        have ha_inr : ∀ u : Fin 2, (c ℓ : Fin 3 ⊕ Fin 7 → GaloisField 2 3)
            (Sum.inr (Fin.castLE (by omega) u)) = ∑ t : Fin 3,
              (c ℓ : Fin 3 ⊕ Fin 7 → GaloisField 2 3) (Sum.inl t) * Q t u := fun u ↦ by
          have hu := (congrFun ha (Sum.inr (Fin.castLE (by omega) u))).symm
          simp only [Matrix.vecMul, dotProduct, Matrix.fromCols_apply_inr] at hu
          exact hu.trans (Finset.sum_congr rfl fun t _ ↦ by rw [ha_inl t, hPI_Q t u])
        calc ∑ t : Fin 3, (c ℓ : Fin 3 ⊕ Fin 7 → GaloisField 2 3) (Sum.inl t) *
                P_F (finProdFinEquiv (ℓ, t)) j
            = ∑ t : Fin 3, (c ℓ : Fin 3 ⊕ Fin 7 → GaloisField 2 3) (Sum.inl t) * (Q * T ℓ) t j :=
              Finset.sum_congr rfl fun t _ ↦ by rw [apply_finProdFinEquiv P_F ℓ t j, hT ℓ]
          _ = ∑ u : Fin 2, (∑ t : Fin 3, (c ℓ : Fin 3 ⊕ Fin 7 → GaloisField 2 3) (Sum.inl t) *
                Q t u) * T ℓ u j := by
              simp_rw [Matrix.mul_apply, Finset.mul_sum, ← mul_assoc]
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun u _ ↦ (Finset.sum_mul _ _ _).symm
          _ = ∑ u : Fin 2, (c ℓ : Fin 3 ⊕ Fin 7 → GaloisField 2 3)
                (Sum.inr (Fin.castLE (by omega) u)) * T ℓ u j :=
              Finset.sum_congr rfl fun u _ ↦ congrArg (· * T ℓ u j) (ha_inr u).symm
  exact ⟨⟨C, hMDS.isAccessOptimal_of_card_readSet_le (by omega) fun _ ↦
    Finset.card_image_le.trans (by simp)⟩, hcard, by omega⟩

end GaloisFieldEightWitness

/-- **Repaired conditional field-size optimality under `Coding.MDSConjecture`**: assuming Segre's
MDS Conjecture (`Coding.MDSConjecture`), if `2 ≤ k`, `2 ≤ rF`, `rF ≤ min k rI`, `2 ≤ lam`,
`rI ≠ 3`, `rF ≠ 3`, and `ringChar F ≠ 2 ∨ k ≠ 3 ∨ k + rI ≤ lam * k + rF`, then every MDS
convertible code `C : ConvertibleCode F k rI rF lam` over a finite field `F` requires
`max (k + rI) (lam * k + rF) - 1 ≤ Fintype.card F`. -/
theorem max_sub_one_le_card_of_mdsConjecture (hMDS : Coding.MDSConjecture)
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k rI rF lam : ℕ} (hk : 2 ≤ k) (hrF2 : 2 ≤ rF) (hrF : rF ≤ min k rI)
    (hlam : 2 ≤ lam) (hrI3 : rI ≠ 3) (hrF3 : rF ≠ 3)
    (hexc : ringChar F ≠ 2 ∨ k ≠ 3 ∨ k + rI ≤ lam * k + rF)
    {C : ConvertibleCode F k rI rF lam} (hC : C.IsMDSConvertible) :
    max (k + rI) (lam * k + rF) - 1 ≤ Fintype.card F := by
  have hrI2 : 2 ≤ rI := le_trans hrF2 (le_trans hrF (min_le_right k rI))
  let eF : Fin (lam * k + rF) ≃ (Fin lam × Fin k) ⊕ Fin rF :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr finProdFinEquiv.symm (Equiv.refl (Fin rF)))
  have hF_conj := (mdsConjectureFor_iff F (lam * k + rF) (lam * k)).mp
    (hMDS.mdsConjectureFor F (lam * k + rF) (lam * k)) (by nlinarith) (by omega)
    ⟨TauCeti.reindex C.finalCode eF,
      (finrank_reindex C.finalCode eF).trans hC.finrank_finalCode,
      (isMDS_reindex_iff C.finalCode eF).mpr hC.isMDS_finalCode⟩
  have hF_bound : lam * k + rF - 1 ≤ Fintype.card F := by
    rcases hF_conj with hq | ⟨_, hdk, _⟩
    · exact hq
    · exfalso; rcases hdk with hk3 | hk3
      · nlinarith
      · exact hrF3 (by omega)
  let eI : Fin (k + rI) ≃ Fin k ⊕ Fin rI := finSumFinEquiv.symm
  have hI_conj := (mdsConjectureFor_iff F (k + rI) k).mp (hMDS.mdsConjectureFor F (k + rI) k)
    hk (by omega) ⟨TauCeti.reindex C.initCode eI,
      (finrank_reindex C.initCode eI).trans hC.finrank_initCode,
      (isMDS_reindex_iff C.initCode eI).mpr hC.isMDS_initCode⟩
  have hI_bound : k + rI - 1 ≤ Fintype.card F := by
    rcases hI_conj with hq | ⟨hchar, hdk, _⟩
    · exact hq
    · rcases hdk with rfl | h3
      · rcases hexc with hne2 | hne3 | hle
        · exact (hne2 hchar).elim
        · exact (hne3 rfl).elim
        · omega
      · exact (hrI3 (by omega)).elim
  rcases max_choice (k + rI) (lam * k + rF) with hmax | hmax <;> rw [hmax]
  exacts [hI_bound, hF_bound]

end ConditionalOptimalityAndCounterexample

/-! ### 3. Remark 6: triply-extended GRS convertible codes in characteristic `2` -/

section TriplyExtRemarkSix

/-- The `3 × 3` **triply-extended parity block** `[ (1, b₀, b₀^2)^T | e_1 | e_2 ]`. -/
def triplyExtParityMatrix {F : Type*} [Semiring F] (b₀ : F) : Matrix (Fin 3) (Fin 3) F :=
  Matrix.of fun i j ↦ match j with
    | 0 => b₀ ^ (i : ℕ) | 1 => if i = 1 then 1 else 0 | 2 => if i = 2 then 1 else 0

/-- Definitional unfolding of `triplyExtParityMatrix`. -/
theorem triplyExtParityMatrix_def {F : Type*} [Semiring F] (b₀ : F) :
    triplyExtParityMatrix b₀ = Matrix.of fun i j ↦ match j with
      | 0 => b₀ ^ (i : ℕ) | 1 => if i = 1 then 1 else 0 | 2 => if i = 2 then 1 else 0 := by rfl

@[simp, grind =]
theorem triplyExtParityMatrix_apply {F : Type*} [Semiring F] (b₀ : F) (i j : Fin 3) :
    triplyExtParityMatrix b₀ i j = match j with
      | 0 => b₀ ^ (i : ℕ) | 1 => if i = 1 then 1 else 0 | 2 => if i = 2 then 1 else 0 := by rfl

/-- `triplyExtParityMatrix b₀` has determinant `1`. -/
@[simp] theorem det_triplyExtParityMatrix {R : Type*} [CommRing R] (b₀ : R) :
    (triplyExtParityMatrix b₀).det = 1 := by
  rw [Matrix.det_fin_three]; simp [triplyExtParityMatrix_apply]

/-- `triplyExtParityMatrix b₀` is invertible over every commutative ring. -/
theorem isUnit_triplyExtParityMatrix {R : Type*} [CommRing R] (b₀ : R) :
    IsUnit (triplyExtParityMatrix b₀) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [det_triplyExtParityMatrix]; exact isUnit_one)

private def triplyExtCoordEquiv (κ : Type*) : κ ⊕ Fin 3 ≃ (κ ⊕ Unit) ⊕ Fin 2 where
  toFun
    | Sum.inl x => Sum.inl (Sum.inl x)
    | Sum.inr 0 => Sum.inl (Sum.inr ())
    | Sum.inr 1 => Sum.inr 0
    | Sum.inr 2 => Sum.inr 1
  invFun
    | Sum.inl (Sum.inl x) => Sum.inl x
    | Sum.inl (Sum.inr ()) => Sum.inr 0
    | Sum.inr 0 => Sum.inr 1
    | Sum.inr 1 => Sum.inr 2
  left_inv | Sum.inl _ | Sum.inr 0 | Sum.inr 1 | Sum.inr 2 => rfl
  right_inv | Sum.inl (Sum.inl _) | Sum.inl (Sum.inr ()) | Sum.inr 0 | Sum.inr 1 => rfl

private lemma checkedBy_fromCols_triplyExt {F : Type*} [Field F] {κ : Type*} [Fintype κ]
    (α : κ → F) (b₀ : F) :
    (Matrix.fromCols (vandermondeParity α 3) (triplyExtParityMatrix b₀)).checkedBy =
      TauCeti.reindex (triplyExtendedGRS (Sum.elim α (fun _ : Unit ↦ b₀)) 1)
        (triplyExtCoordEquiv κ) := by
  have hmat : Matrix.fromCols (vandermondeParity α 3) (triplyExtParityMatrix b₀) =
      (triplyExtVandermondeScaled (Sum.elim α (fun _ : Unit ↦ b₀)) 1).submatrix id
        (triplyExtCoordEquiv κ) := by
    ext i (x | j)
    · simp [triplyExtCoordEquiv]
    · fin_cases j <;> fin_cases i <;> simp [triplyExtCoordEquiv, triplyExtParityMatrix_apply]
  rw [hmat, Matrix.checkedBy_submatrix_equiv, triplyExtendedGRS_def, TauCeti.reindex_def]

/-- The **triply-extended GRS convertible code** (`rI = rF = 3`) in characteristic `2`. -/
def triplyExtConvertibleCode {F : Type*} [Field F] {k lam : ℕ} (hlam : 1 ≤ lam)
    (A : Fin lam → Fin k → F) (b₀ : F) (D : Fin lam → Matrix (Fin 3) (Fin 3) F) :
    ConvertibleCode F k 3 3 lam where
  initCode := (Matrix.fromCols (vandermondeParity (A ⟨0, hlam⟩) 3)
    (triplyExtParityMatrix b₀)).checkedBy
  finalCode := (Matrix.fromCols (vandermondeParity (fun p : Fin lam × Fin k ↦ A p.1 p.2) 3)
    (triplyExtParityMatrix b₀)).checkedBy
  readSet := fun _ ↦ Finset.univ.image Sum.inr
  reconstruct := fun rVec ↦ ∑ ℓ : Fin lam,
    ((triplyExtParityMatrix b₀)⁻¹ * D ℓ * triplyExtParityMatrix b₀) *ᵥ
      fun j : Fin 3 ↦ rVec ℓ ⟨Sum.inr j, Finset.mem_image_of_mem Sum.inr (Finset.mem_univ j)⟩

@[simp, grind =] theorem triplyExtConvertibleCode_initCode {F : Type*} [Field F] {k lam : ℕ}
    (hlam : 1 ≤ lam) (A : Fin lam → Fin k → F) (b₀ : F) (D : Fin lam → Matrix (Fin 3) (Fin 3) F) :
    (triplyExtConvertibleCode hlam A b₀ D).initCode = (Matrix.fromCols
      (vandermondeParity (A ⟨0, hlam⟩) 3) (triplyExtParityMatrix b₀)).checkedBy := by rfl

@[simp, grind =] theorem triplyExtConvertibleCode_finalCode {F : Type*} [Field F] {k lam : ℕ}
    (hlam : 1 ≤ lam) (A : Fin lam → Fin k → F) (b₀ : F) (D : Fin lam → Matrix (Fin 3) (Fin 3) F) :
    (triplyExtConvertibleCode hlam A b₀ D).finalCode = (Matrix.fromCols
      (vandermondeParity (fun p : Fin lam × Fin k ↦ A p.1 p.2) 3)
      (triplyExtParityMatrix b₀)).checkedBy := by rfl

@[simp, grind =] theorem triplyExtConvertibleCode_readSet {F : Type*} [Field F] {k lam : ℕ}
    (hlam : 1 ≤ lam) (A : Fin lam → Fin k → F) (b₀ : F)
    (D : Fin lam → Matrix (Fin 3) (Fin 3) F) (ℓ : Fin lam) :
    (triplyExtConvertibleCode hlam A b₀ D).readSet ℓ = Finset.univ.image Sum.inr := by rfl

@[simp, grind =] theorem triplyExtConvertibleCode_readAccessCost {F : Type*} [Field F] {k lam : ℕ}
    (hlam : 1 ≤ lam) (A : Fin lam → Fin k → F) (b₀ : F) (D : Fin lam → Matrix (Fin 3) (Fin 3) F) :
    (triplyExtConvertibleCode hlam A b₀ D).readAccessCost = lam * 3 := by
  refine (triplyExtConvertibleCode hlam A b₀ D).readAccessCost_eq_mul_of_card_eq fun _ ↦ ?_
  rw [triplyExtConvertibleCode_readSet, Finset.card_image_of_injective _ Sum.inr_injective,
    Finset.card_univ, Fintype.card_fin]

@[simp, grind =] theorem triplyExtConvertibleCode_accessCost {F : Type*} [Field F] {k lam : ℕ}
    (hlam : 1 ≤ lam) (A : Fin lam → Fin k → F) (b₀ : F) (D : Fin lam → Matrix (Fin 3) (Fin 3) F) :
    (triplyExtConvertibleCode hlam A b₀ D).accessCost = lam * 3 + 3 := by
  rw [ConvertibleCode.accessCost_def, triplyExtConvertibleCode_readAccessCost]

/-- **Access-optimality of triply-extended GRS convertible codes in characteristic `2`**. -/
theorem isAccessOptimal_triplyExtConvertibleCode {F : Type*} [Field F] [CharP F 2] [DecidableEq F]
    {k lam : ℕ} (hk : 3 ≤ k) (hlam : 2 ≤ lam) {A : Fin lam → Fin k → F} {b₀ : F}
    (hAb : Function.Injective (Sum.elim (fun p : Fin lam × Fin k ↦ A p.1 p.2) (fun _ : Unit ↦ b₀)))
    {D : Fin lam → Matrix (Fin 3) (Fin 3) F} (hD : ∀ ℓ : Fin lam, IsUnit (D ℓ))
    (hDA : ∀ ℓ : Fin lam,
      vandermondeParity (A ℓ) 3 = D ℓ * vandermondeParity (A ⟨0, Nat.le_of_lt hlam⟩) 3) :
    (triplyExtConvertibleCode (Nat.le_of_lt hlam) A b₀ D).IsAccessOptimal := by
  set hlam1 : 1 ≤ lam := Nat.le_of_lt hlam
  have hA0b : Function.Injective (Sum.elim (A ⟨0, hlam1⟩) (fun _ : Unit ↦ b₀)) := by
    have hcomp : Sum.elim (A ⟨0, hlam1⟩) (fun _ : Unit ↦ b₀) = Sum.elim
        (fun p : Fin lam × Fin k ↦ A p.1 p.2) (fun _ : Unit ↦ b₀) ∘
        Sum.map (fun i : Fin k ↦ (⟨0, hlam1⟩, i)) id := by ext (i | ⟨⟩) <;> rfl
    rw [hcomp]
    exact hAb.comp (Sum.map_injective.mpr ⟨fun _ _ h ↦ (Prod.mk.inj h).2, Function.injective_id⟩)
  rw [ConvertibleCode.isAccessOptimal_def, ConvertibleCode.isMDSConvertible_def]
  refine ⟨⟨hlam, ?_, ?_, ?_, ?_, fun c ↦ ?_⟩, le_min hk le_rfl,
    triplyExtConvertibleCode_readAccessCost hlam1 A b₀ D⟩
  · rw [triplyExtConvertibleCode_initCode, checkedBy_fromCols_triplyExt, finrank_reindex]; simp
  · rw [triplyExtConvertibleCode_initCode, checkedBy_fromCols_triplyExt, isMDS_reindex_iff]
    exact isMDS_triplyExtendedGRS hA0b 1 (by simp; omega)
  · rw [triplyExtConvertibleCode_finalCode, checkedBy_fromCols_triplyExt, finrank_reindex]; simp
  · rw [triplyExtConvertibleCode_finalCode, checkedBy_fromCols_triplyExt, isMDS_reindex_iff]
    exact isMDS_triplyExtendedGRS hAb 1 (by simp; nlinarith)
  · rw [triplyExtConvertibleCode_finalCode, Matrix.mem_checkedBy_iff,
      ConvertibleCode.mergedWord_def]
    refine doublyExt_merge_parity_eq_zero hlam1 (isUnit_triplyExtParityMatrix b₀) hD hDA
      (x_inl := fun ℓ i ↦ (c ℓ).1 (Sum.inl i)) (x_inr := fun ℓ j ↦ (c ℓ).1 (Sum.inr j)) fun ℓ ↦ ?_
    have hcℓ : (c ℓ).1 ∈ (Matrix.fromCols (vandermondeParity (A ⟨0, hlam1⟩) 3)
      (triplyExtParityMatrix b₀)).checkedBy := (c ℓ).2
    rwa [Matrix.mem_checkedBy_iff, Matrix.fromCols_mulVec] at hcℓ

/-- **Unconditional existence of access-optimal `(k + 3, k; lam * k + 3, lam * k)` MDS
convertible codes in characteristic `2` (`q ≥ lam * k + 1`)**. -/
theorem exists_isAccessOptimal_char_two_three {F : Type*} [Field F] [CharP F 2] [Fintype F]
    [DecidableEq F] {k lam : ℕ} (hk : 3 ≤ k) (hlam : 2 ≤ lam)
    (hcard : lam * k + 1 ≤ Fintype.card F) :
    ∃ C : ConvertibleCode F k 3 3 lam, C.IsAccessOptimal := by
  obtain ⟨γ, hγ⟩ := IsCyclic.exists_generator (α := Fˣ)
  let eU : Unit ≃ Fin 1 :=
    { toFun := fun _ ↦ 0, invFun := fun _ ↦ (), left_inv := fun _ ↦ rfl
      right_inv := fun j ↦ Subsingleton.elim _ j }
  have hAb : Function.Injective (Sum.elim (fun p : Fin lam × Fin k ↦
      primitiveLocusA γ k lam p.1 p.2) (fun _ : Unit ↦ (0 : F))) := by
    rw [show Sum.elim (fun p : Fin lam × Fin k ↦ primitiveLocusA γ k lam p.1 p.2)
        (fun _ : Unit ↦ (0 : F)) = Sum.elim (fun p : Fin lam × Fin k ↦
        primitiveLocusA γ k lam p.1 p.2) (primitiveLocusBF γ k 1 lam) ∘
        Equiv.sumCongr (Equiv.refl _) eU from funext fun
      | Sum.inl _ => rfl | Sum.inr ⟨⟩ => by simp [eU, primitiveLocusBF_apply]]
    exact (injective_sumElim_primitiveLocusA_primitiveLocusBF hγ (le_refl 1) (k := k) hcard).comp
      (Equiv.injective _)
  exact ⟨_, isAccessOptimal_triplyExtConvertibleCode hk hlam hAb (isUnit_primitiveDiagD γ k 3 lam)
    (vandermondeParity_primitiveLocusA_eq γ (Nat.le_of_lt hlam))⟩

end TriplyExtRemarkSix

/-! ### 4. Point-at-infinity-first doubly-extended parity blocks (`Section V.C`) -/

section InfZeroDoublyExt

private def shiftInfZero (r : ℕ) (hr : 1 ≤ r) : Fin r ≃ Fin r where
  toFun j := if j.1 = 0 then ⟨r - 1, by omega⟩ else ⟨j.1 - 1, by omega⟩
  invFun j := if h : j.1 + 1 < r then ⟨j.1 + 1, h⟩ else ⟨0, hr⟩
  left_inv j := by
    have hj_lt := j.2
    by_cases hj : j.1 = 0
    · have hnot : ¬ ((⟨r - 1, by omega⟩ : Fin r).1 + 1 < r) := by
        dsimp
        omega
      simp only [hj, ↓reduceIte, hnot, ↓reduceDIte]
      exact Fin.ext hj.symm
    · have hlt : (⟨j.1 - 1, by omega⟩ : Fin r).1 + 1 < r := by
        dsimp
        omega
      simp only [hj, ↓reduceIte, hlt, ↓reduceDIte]
      apply Fin.ext
      dsimp
      omega
  right_inv j := by
    have hj_lt := j.2
    by_cases hj : j.1 + 1 < r
    · have hne : (⟨j.1 + 1, hj⟩ : Fin r).1 ≠ 0 := by
        dsimp
        omega
      simp only [hj, ↓reduceDIte, hne, ↓reduceIte]
      rfl
    · simp only [hj, ↓reduceDIte]
      apply Fin.ext
      dsimp
      omega

/-- The `r × r` **doubly-extended parity block with point at infinity at index `0`**, placing
`e_{r - 1}` at column `0` and `B ⟨j - 1, _⟩` at columns `1, ..., r - 1`. -/
def infZeroParityMatrix {F : Type*} [Semiring F] (r : ℕ) (_ : 1 ≤ r)
    (B : Fin (r - 1) → F) : Matrix (Fin r) (Fin r) F :=
  Matrix.of fun (u j : Fin r) ↦
    if hj : j.1 = 0 then (if (u : ℕ) + 1 = r then 1 else 0)
    else B ⟨j.1 - 1, by omega⟩ ^ (u : ℕ)

/-- Definitional unfolding of `infZeroParityMatrix`. -/
theorem infZeroParityMatrix_def {F : Type*} [Semiring F] (r : ℕ) (hr : 1 ≤ r)
    (B : Fin (r - 1) → F) :
    infZeroParityMatrix r hr B = Matrix.of fun (u j : Fin r) ↦
      if hj : j.1 = 0 then (if (u : ℕ) + 1 = r then 1 else 0)
      else B ⟨j.1 - 1, by omega⟩ ^ (u : ℕ) := by rfl

@[simp, grind =]
theorem infZeroParityMatrix_apply {F : Type*} [Semiring F] (r : ℕ) (hr : 1 ≤ r)
    (B : Fin (r - 1) → F) (u j : Fin r) :
    infZeroParityMatrix r hr B u j =
      if hj : j.1 = 0 then (if (u : ℕ) + 1 = r then 1 else 0)
      else B ⟨j.1 - 1, by omega⟩ ^ (u : ℕ) := by rfl

private lemma infZeroParityMatrix_eq_submatrix {F : Type*} [Semiring F] {r : ℕ} (hr : 1 ≤ r)
    (B : Fin (r - 1) → F) :
    infZeroParityMatrix r hr B = (doublyExtParityMatrix r B).submatrix id (shiftInfZero r hr) := by
  ext u j
  rw [infZeroParityMatrix_apply, Matrix.submatrix_apply, id_eq]
  by_cases hj : j.1 = 0
  · have hs : shiftInfZero r hr j = ⟨r - 1, by omega⟩ := by simp [shiftInfZero, hj]
    simp only [hj, ↓reduceDIte, hs, doublyExtParityMatrix_apply_last hr B u]
  · have hs : shiftInfZero r hr j = ⟨j.1 - 1, by omega⟩ := by simp [shiftInfZero, hj]
    have hlt : (⟨j.1 - 1, by omega⟩ : Fin r).1 + 1 < r := by
      dsimp
      have := j.2
      omega
    simp only [hj, ↓reduceDIte, hs, doublyExtParityMatrix_apply_lt B u hlt]

/-- **Invertibility of `infZeroParityMatrix`**: whenever `1 ≤ r` and `B : Fin (r - 1) → F` is
injective over a field `F`, `infZeroParityMatrix r hr B` is invertible. -/
theorem isUnit_infZeroParityMatrix {F : Type*} [Field F] {r : ℕ} (hr : 1 ≤ r)
    {B : Fin (r - 1) → F} (hB : Function.Injective B) :
    IsUnit (infZeroParityMatrix r hr B) := by
  let e := shiftInfZero r hr
  let Q : Matrix (Fin r) (Fin r) F := (1 : Matrix (Fin r) (Fin r) F).submatrix id e
  have hQQ : Q * Qᵀ = 1 := by
    ext a b
    simp only [Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply]
    by_cases hab : a = b
    · subst hab
      rw [Finset.sum_eq_single (e.symm a)]
      · simp
      · intro k _ hk
        have hne : a ≠ e k := fun h ↦ hk (e.symm_apply_eq.mpr h).symm
        simp [hne]
      · simp
    · simp only [hab, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases ha : a = e k
      · have hb : b ≠ e k := fun hb' ↦ hab (ha.trans hb'.symm)
        simp [ha, hb]
      · simp [ha]
  have hQ_unit : IsUnit Q := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_of_mul_isUnit_left (y := Qᵀ.det)
      (by
        rw [← Matrix.det_mul, hQQ, Matrix.det_one]
        exact isUnit_one)
  have hmul : infZeroParityMatrix r hr B = doublyExtParityMatrix r B * Q := by
    ext u j
    rw [infZeroParityMatrix_eq_submatrix hr B, Matrix.submatrix_apply, id_eq, Matrix.mul_apply,
      Finset.sum_eq_single (e j)]
    · simp [Q, e, Matrix.one_apply]
    · intro k _ hk
      simp [Q, hk]
    · simp
  rw [hmul]
  exact (isUnit_doublyExtParityMatrix hr hB).mul hQ_unit

private def infZeroCoordEquiv (κ : Type*) (r : ℕ) (hr : 1 ≤ r) :
    κ ⊕ Fin r ≃ (κ ⊕ Fin (r - 1)) ⊕ Unit where
  toFun
    | Sum.inl x => Sum.inl (Sum.inl x)
    | Sum.inr j => if hj : j.1 = 0 then Sum.inr () else Sum.inl (Sum.inr ⟨j.1 - 1, by omega⟩)
  invFun
    | Sum.inl (Sum.inl x) => Sum.inl x
    | Sum.inl (Sum.inr j) => Sum.inr ⟨j.1 + 1, by omega⟩
    | Sum.inr () => Sum.inr ⟨0, hr⟩
  left_inv
    | Sum.inl _ => rfl
    | Sum.inr j => by
        by_cases hj : j.1 = 0
        · simp only [hj, ↓reduceDIte]
          exact congrArg Sum.inr (Fin.ext hj.symm)
        · simp only [hj, ↓reduceDIte]
          apply congrArg Sum.inr
          apply Fin.ext
          dsimp
          omega
  right_inv
    | Sum.inl (Sum.inl _) => rfl
    | Sum.inl (Sum.inr _) => by simp
    | Sum.inr () => by simp

/-- Systematic `κ × r` parity matrix extracted from `[V_{α, r} | infZeroParityMatrix r hr B]`. -/
def infZeroSysParity {F κ : Type*} [Field F] (r : ℕ) (hr : 1 ≤ r)
    (α : κ → F) (B : Fin (r - 1) → F) : Matrix κ (Fin r) F :=
  -((vandermondeParity α r)ᵀ * ((infZeroParityMatrix r hr B)⁻¹)ᵀ)

/-- Definitional unfolding of `infZeroSysParity`. -/
theorem infZeroSysParity_def {F κ : Type*} [Field F] (r : ℕ) (hr : 1 ≤ r)
    (α : κ → F) (B : Fin (r - 1) → F) :
    infZeroSysParity r hr α B =
      -((vandermondeParity α r)ᵀ * ((infZeroParityMatrix r hr B)⁻¹)ᵀ) := by rfl

/-- Superregularity of `infZeroSysParity` whenever `Sum.elim α B` is injective over nonempty `κ`. -/
theorem isSuperregular_infZeroSysParity {F κ : Type*} [Field F] [Finite κ] [Nonempty κ]
    {r : ℕ} (hr : 1 ≤ r) {α : κ → F} {B : Fin (r - 1) → F}
    (hαB : Function.Injective (Sum.elim α B)) :
    (infZeroSysParity r hr α B).IsSuperregular := by
  classical
  let _ : Fintype κ := Fintype.ofFinite κ
  let HB := infZeroParityMatrix r hr B
  have hHB : IsUnit HB := isUnit_infZeroParityMatrix hr (hαB.comp Sum.inr_injective)
  have hHB_mul_inv : HB * HB⁻¹ = 1 :=
    Matrix.mul_nonsing_inv HB ((Matrix.isUnit_iff_isUnit_det HB).mp hHB)
  let P := infZeroSysParity r hr α B
  let G : Matrix κ (κ ⊕ Fin r) F := Matrix.fromCols (1 : Matrix κ κ F) P
  let H : Matrix (Fin r) (κ ⊕ Fin r) F := Matrix.fromCols (vandermondeParity α r) HB
  have hle : G.generatedBy ≤ H.checkedBy := by
    intro x hx
    obtain ⟨m, rfl⟩ := Matrix.mem_generatedBy_iff.mp hx
    rw [Matrix.mem_checkedBy_iff]
    have hmG : m ᵥ* G = Sum.elim m (m ᵥ* P) := by
      ext (i | j)
      · simp [G, Matrix.vecMul_fromCols, Matrix.vecMul_one]
      · simp [G, Matrix.vecMul_fromCols]
    have hmP : m ᵥ* P = -(HB⁻¹ *ᵥ (vandermondeParity α r *ᵥ m)) := by
      change m ᵥ* (-((vandermondeParity α r)ᵀ * (HB⁻¹)ᵀ)) = _
      rw [Matrix.vecMul_neg, ← Matrix.vecMul_vecMul, Matrix.vecMul_transpose,
        Matrix.vecMul_transpose]
    rw [hmG, Matrix.fromCols_mulVec]
    change vandermondeParity α r *ᵥ m + HB *ᵥ (m ᵥ* P) = 0
    rw [hmP, Matrix.mulVec_neg, Matrix.mulVec_mulVec, hHB_mul_inv, Matrix.one_mulVec,
      add_neg_cancel]
  have hH_mat : H =
      (doublyExtVandermondeScaled (Sum.elim α B) 1 r).submatrix id (infZeroCoordEquiv κ r hr) := by
    ext u (i | j)
    · simp [H, infZeroCoordEquiv, doublyExtVandermondeScaled_apply]
    · simp only [H, HB, Matrix.fromCols_apply_inr, Matrix.submatrix_apply, id_eq,
        doublyExtVandermondeScaled_apply, Pi.one_apply, Units.val_one, mul_one,
        infZeroParityMatrix_apply]
      by_cases hj : j.1 = 0
      · simp [infZeroCoordEquiv, hj]
      · simp [infZeroCoordEquiv, hj]
  have hH_code : H.checkedBy =
      TauCeti.reindex (doublyExtendedGRS (Sum.elim α B) 1 r) (infZeroCoordEquiv κ r hr) := by
    rw [hH_mat, Matrix.checkedBy_submatrix_equiv, doublyExtendedGRS_def, TauCeti.reindex_def]
  have hr_card : r ≤ Fintype.card (κ ⊕ Fin (r - 1)) := by
    rw [Fintype.card_sum, Fintype.card_fin]
    have hpos : 0 < Fintype.card κ := Fintype.card_pos
    omega
  have hdimH : Module.finrank F H.checkedBy = Fintype.card κ := by
    rw [hH_code, finrank_reindex,
      finrank_doublyExtendedGRS hαB 1 (Nat.le_succ_of_le hr_card),
      Fintype.card_sum, Fintype.card_fin]
    omega
  have hdimG : Module.finrank F G.generatedBy = Fintype.card κ :=
    finrank_generatedBy_one_fromCols P
  have hGH : G.generatedBy = H.checkedBy :=
    Submodule.eq_of_le_of_finrank_eq hle (hdimG.trans hdimH.symm)
  have hMDS_H : IsMDS H.checkedBy := by
    rw [hH_code, isMDS_reindex_iff]
    exact isMDS_doublyExtendedGRS hαB 1 hr_card
  have hMDS_G : IsMDS G.generatedBy := hGH.symm ▸ hMDS_H
  exact (isMDS_generatedBy_one_fromCols_iff_isSuperregular P).mp hMDS_G

private def padLocusB {F : Type*} [Zero F] {r : ℕ} (B : Fin (r - 1) → F) : Fin r → F :=
  fun j ↦ if hj : 1 ≤ j.1 then B ⟨j.1 - 1, by omega⟩ else 0

private lemma polyElimPoly_padLocusB_eq {F : Type*} [Field F] {r' r : ℕ}
    (hr'1 : 1 ≤ r') (hr' : r' ≤ r) (B : Fin (r - 1) → F) :
    polyElimPoly hr' (padLocusB B) = polyElimPoly (by omega : r' - 1 ≤ r - 1) B := by
  rw [polyElimPoly_def, polyElimPoly_def]
  let e : Fin (r - r') ≃ Fin ((r - 1) - (r' - 1)) := finCongr (by omega)
  refine (Finset.prod_congr rfl fun j _ ↦ ?_).trans
    (e.prod_comp fun m ↦ (X - C (B ⟨(r' - 1) + m.1, by omega⟩)))
  simp only [padLocusB, show 1 ≤ r' + j.1 by omega, ↓reduceDIte, e, finCongr_apply, Fin.val_cast]
  congr 3
  ext
  dsimp
  omega

private lemma polyElimMatrix_mul_infZeroParityMatrix {F : Type*} [Field F] {r' r : ℕ}
    (hr'1 : 1 ≤ r') (hr' : r' ≤ r) (B : Fin (r - 1) → F) :
    polyElimMatrix hr' (padLocusB B) * infZeroParityMatrix r (hr'1.trans hr') B =
      Matrix.of fun (u : Fin r') (j : Fin r) ↦
        if hj : j.1 < r' then
          (infZeroParityMatrix r' hr'1 (fun m : Fin (r' - 1) ↦ B (Fin.castLE (by omega) m)) *
            Matrix.diagonal fun q : Fin r' ↦
              if hq : q.1 = 0 then (1 : F)
              else (polyElimPoly (by omega : r' - 1 ≤ r - 1) B).eval
                (B ⟨q.1 - 1, by omega⟩)) u ⟨j.1, hj⟩
        else 0 := by
  set hr1 : 1 ≤ r := hr'1.trans hr'
  let f := polyElimPoly (by omega : r' - 1 ≤ r - 1) B
  have hf_eq : polyElimPoly hr' (padLocusB B) = f := polyElimPoly_padLocusB_eq hr'1 hr' B
  have hf_monic : f.Monic := monic_polyElimPoly (by omega : r' - 1 ≤ r - 1) B
  have hf_deg : f.natDegree = r - r' := by
    rw [show f = polyElimPoly (by omega : r' - 1 ≤ r - 1) B from rfl, natDegree_polyElimPoly]
    omega
  ext u j
  rw [Matrix.of_apply]
  by_cases hj0 : j.1 = 0
  · have hj_eq : j = ⟨0, hr1⟩ := Fin.ext hj0
    have hr'0 : (⟨0, hr1⟩ : Fin r).1 < r' := by
      dsimp
      omega
    rw [hj_eq]
    simp only [hr'0, ↓reduceDIte, Matrix.mul_diagonal, infZeroParityMatrix_apply, mul_one]
    rw [Matrix.mul_apply, Finset.sum_eq_single ⟨r - 1, by omega⟩]
    · have hup1 : ((⟨r - 1, by omega⟩ : Fin r) : ℕ) + 1 = r := by
        dsimp
        omega
      simp only [infZeroParityMatrix_apply, ↓reduceDIte, hup1, ↓reduceIte, mul_one,
        polyElimMatrix_apply, show u.1 ≤ r - 1 by omega, hf_eq]
      by_cases hu : (u : ℕ) + 1 = r'
      · have hdeg_eq : (r - 1) - u.1 = f.natDegree := by
          rw [hf_deg]
          omega
        simp only [hu, ↓reduceIte, hdeg_eq, Polynomial.coeff_natDegree, hf_monic.leadingCoeff]
      · have hdeg_lt : f.natDegree < (r - 1) - u.1 := by
          rw [hf_deg]
          omega
        simp only [hu, ↓reduceIte, Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_lt]
    · intro w _ hw
      have hw_ne : (w : ℕ) + 1 ≠ r := fun h ↦ hw <| Fin.ext <| by
        dsimp
        omega
      simp [infZeroParityMatrix_apply, hw_ne]
    · simp
  · have hmul : (polyElimMatrix hr' (padLocusB B) * infZeroParityMatrix r hr1 B) u j =
        B ⟨j.1 - 1, by omega⟩ ^ (u : ℕ) * f.eval (B ⟨j.1 - 1, by omega⟩) := by
      calc (polyElimMatrix hr' (padLocusB B) * infZeroParityMatrix r hr1 B) u j
          = (polyElimMatrix hr' (padLocusB B) *
              vandermondeParity (fun _ : Unit ↦ B ⟨j.1 - 1, by omega⟩) r) u () := by
            simp only [Matrix.mul_apply, vandermondeParity_apply]
            exact Finset.sum_congr rfl fun w _ ↦ by
              simp [infZeroParityMatrix_apply, hj0]
        _ = B ⟨j.1 - 1, by omega⟩ ^ (u : ℕ) * f.eval (B ⟨j.1 - 1, by omega⟩) := by
            rw [polyElimMatrix_mul_vandermondeParity_apply, hf_eq]
    rw [hmul]
    by_cases hj_lt : j.1 < r'
    · simp [hj_lt, hj0, Matrix.mul_diagonal, infZeroParityMatrix_apply, f]
    · simp only [hj_lt, ↓reduceDIte]
      have hzero := eval_polyElimPoly_eq_zero_of_le (by omega : r' - 1 ≤ r - 1) B
        (j := ⟨j.1 - 1, by omega⟩) (by
          dsimp
          omega)
      rw [show f = polyElimPoly (by omega : r' - 1 ≤ r - 1) B from rfl, hzero, mul_zero]

/-- **Column-prefix factorization of `infZeroSysParity`**: restricting `infZeroSysParity` to its
first `r'` columns (`1 ≤ r' ≤ r`) factors as a left row-scaling by `polyElimPoly` on `A₀`,
`infZeroSysParity` at `r'`, and an invertible diagonal parity-column scaling. -/
theorem submatrix_infZeroSysParity_eq {F : Type*} [Field F] {kI r' r : ℕ}
    (hr'1 : 1 ≤ r') (hr' : r' ≤ r) {A₀ : Fin kI → F} {B : Fin (r - 1) → F}
    (hA₀B : Function.Injective (Sum.elim A₀ B)) :
    (infZeroSysParity r (hr'1.trans hr') A₀ B).submatrix id (Fin.castLE hr') =
      Matrix.diagonal (fun i : Fin kI ↦
        (polyElimPoly (by omega : r' - 1 ≤ r - 1) B).eval (A₀ i)) *
        infZeroSysParity r' hr'1 A₀ (fun m : Fin (r' - 1) ↦ B (Fin.castLE (by omega) m)) *
        (Matrix.diagonal fun q : Fin r' ↦
          (if hq : q.1 = 0 then (1 : F)
            else (polyElimPoly (by omega : r' - 1 ≤ r - 1) B).eval
              (B ⟨q.1 - 1, by omega⟩))⁻¹) := by
  set hr1 : 1 ≤ r := hr'1.trans hr'
  let f := polyElimPoly (by omega : r' - 1 ≤ r - 1) B
  have hf_eq : polyElimPoly hr' (padLocusB B) = f := polyElimPoly_padLocusB_eq hr'1 hr' B
  let B' : Fin (r' - 1) → F := fun m ↦ B (Fin.castLE (by omega) m)
  have hB_inj : Function.Injective B := hA₀B.comp Sum.inr_injective
  have hB'_inj : Function.Injective B' := hB_inj.comp (Fin.castLE_injective _)
  let HB := infZeroParityMatrix r hr1 B
  let HB' := infZeroParityMatrix r' hr'1 B'
  have hHB : IsUnit HB := isUnit_infZeroParityMatrix hr1 hB_inj
  have hHB' : IsUnit HB' := isUnit_infZeroParityMatrix hr'1 hB'_inj
  have hHB_mul_inv : HB * HB⁻¹ = 1 :=
    Matrix.mul_nonsing_inv HB ((Matrix.isUnit_iff_isUnit_det HB).mp hHB)
  have hHB'_inv_mul : HB'⁻¹ * HB' = 1 :=
    Matrix.nonsing_inv_mul HB' ((Matrix.isUnit_iff_isUnit_det HB').mp hHB')
  let sVec : Fin r' → F := fun q ↦ if hq : q.1 = 0 then 1 else f.eval (B ⟨q.1 - 1, by omega⟩)
  let sInvVec : Fin r' → F := fun q ↦ (sVec q)⁻¹
  have hs_ne : ∀ q : Fin r', sVec q ≠ 0 := fun q ↦ by
    by_cases hq : q.1 = 0
    · simp [sVec, hq]
    · simp only [sVec, hq, ↓reduceDIte]
      exact eval_polyElimPoly_inr_ne_zero (by omega : r' - 1 ≤ r - 1) hA₀B
        (j := ⟨q.1 - 1, by omega⟩) (by
          dsimp
          omega)
  let S := Matrix.diagonal sVec
  let SInv := Matrix.diagonal sInvVec
  have hSInv_mul : SInv * S = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext a b
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab
      simp [sInvVec, inv_mul_cancel₀ (hs_ne a)]
    · simp [hab]
  let E := polyElimMatrix hr' (padLocusB B)
  let Q := (infZeroSysParity r hr1 A₀ B)ᵀ
  have hQ_eq : Q = -(HB⁻¹ * vandermondeParity A₀ r) := by
    simp [Q, infZeroSysParity_def, HB, Matrix.transpose_neg, Matrix.transpose_mul]
  have hpad_mul : (Matrix.of fun (u : Fin r') (j : Fin r) ↦
      if hj : j.1 < r' then (HB' * S) u ⟨j.1, hj⟩ else 0) * Q =
      (HB' * S) * (Q.submatrix (Fin.castLE hr') id) := by
    ext u i
    rw [Matrix.mul_apply, Matrix.mul_apply]
    let emb : Fin r' ↪ Fin r := ⟨Fin.castLE hr', Fin.castLE_injective hr'⟩
    have hmap : (∑ q : Fin r', (HB' * S) u q * Q.submatrix (Fin.castLE hr') id q i) =
        ∑ j ∈ Finset.univ.map emb,
          (if hj : j.1 < r' then (HB' * S) u ⟨j.1, hj⟩ else 0) * Q j i := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp [emb, q.2]
    rw [hmap]
    refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not ↦ ?_).symm
    by_cases hj : j.1 < r'
    · exfalso
      exact hj_not (Finset.mem_map.mpr ⟨⟨j.1, hj⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    · simp [hj]
  have hEV : E * vandermondeParity A₀ r =
      vandermondeParity A₀ r' * Matrix.diagonal (fun i : Fin kI ↦ f.eval (A₀ i)) := by
    ext u i
    rw [polyElimMatrix_mul_vandermondeParity_apply, Matrix.mul_diagonal, vandermondeParity_apply,
      hf_eq]
  have hlhs : (E * HB) * Q =
      -(vandermondeParity A₀ r' * Matrix.diagonal (fun i : Fin kI ↦ f.eval (A₀ i))) := by
    rw [hQ_eq, Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.mul_assoc E HB HB⁻¹, hHB_mul_inv,
      Matrix.mul_one, hEV]
  rw [polyElimMatrix_mul_infZeroParityMatrix hr'1 hr' B, hpad_mul] at hlhs
  have hinv_prod : (SInv * HB'⁻¹) * (HB' * S) = 1 := by
    calc (SInv * HB'⁻¹) * (HB' * S)
        = SInv * (HB'⁻¹ * HB') * S := by simp only [Matrix.mul_assoc]
      _ = SInv * S := by rw [hHB'_inv_mul, Matrix.mul_one]
      _ = 1 := hSInv_mul
  have hsolve : Q.submatrix (Fin.castLE hr') id =
      -(SInv * (HB'⁻¹ * (vandermondeParity A₀ r' *
        Matrix.diagonal (fun i : Fin kI ↦ f.eval (A₀ i))))) := by
    have h1 := congrArg ((SInv * HB'⁻¹) * ·) hlhs
    rw [← Matrix.mul_assoc (SInv * HB'⁻¹) (HB' * S), hinv_prod, Matrix.one_mul, Matrix.mul_neg,
      Matrix.mul_assoc] at h1
    exact h1
  have htr := congrArg Matrix.transpose hsolve
  have htr_lhs : (Q.submatrix (Fin.castLE hr') id)ᵀ =
      (infZeroSysParity r hr1 A₀ B).submatrix id (Fin.castLE hr') := by
    ext i q
    rfl
  rw [htr_lhs, Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.diagonal_transpose] at htr
  rw [htr]
  simp only [infZeroSysParity_def, HB', sInvVec, sVec, f, B', Matrix.neg_mul, Matrix.mul_neg]
  simp only [Matrix.mul_assoc]

end InfZeroDoublyExt

end Papers.arxiv_2508_06219
