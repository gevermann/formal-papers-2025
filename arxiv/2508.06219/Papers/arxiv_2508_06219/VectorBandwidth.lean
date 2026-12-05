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

public import Papers.arxiv_2508_06219.BlockReconstructible

/-!
# Vector MDS Convertible Codes and Bandwidth Lower Bound

This module formalizes Section II.C of Vinayak Ramkumar, Xiangliang
Kong, G. Yeswanth Sai, Myna Vajha, and M. Nikhil Krishnan, *On MDS Convertible Codes in the Merge
Regime* (`arXiv:2508.06219`): vector linear and vector MDS codes, parallel copies and scalar
embedding, the central-coordinator `VectorConvertibleCode` model and bandwidth cost, the
Maturana–Rashmi bandwidth lower bound (`optimalReadBandwidth`, `optimalBandwidthCost`), and
disk-count rigidity lemmas for `IsBandwidthOptimal`.

## Main declarations

* `Papers.arxiv_2508_06219.VectorLinearCode`,
  `Papers.arxiv_2508_06219.IsVectorMDS`,
  `Papers.arxiv_2508_06219.parallelCopies`,
  `Papers.arxiv_2508_06219.isVectorMDS_parallelCopies_iff`,
  `Papers.arxiv_2508_06219.scalarToVectorCode`,
  `Papers.arxiv_2508_06219.isVectorMDS_scalarToVectorCode_iff`.
* `Papers.arxiv_2508_06219.VectorConvertibleCode`,
  `Papers.arxiv_2508_06219.VectorConvertibleCode.mergedWord`,
  `Papers.arxiv_2508_06219.VectorConvertibleCode.unchangedDisks`,
  `Papers.arxiv_2508_06219.VectorConvertibleCode.retiredDisks`,
  `Papers.arxiv_2508_06219.VectorConvertibleCode.newDisks`,
  `Papers.arxiv_2508_06219.VectorConvertibleCode.bandwidthCost`,
  `Papers.arxiv_2508_06219.VectorConvertibleCode.IsVectorMDSConvertible`.
* `Papers.arxiv_2508_06219.optimalReadBandwidth`,
  `Papers.arxiv_2508_06219.optimalBandwidthCost`,
  `Papers.arxiv_2508_06219.VectorConvertibleCode.IsBandwidthOptimal`,
  `VectorConvertibleCode.IsVectorMDSConvertible.optimalBandwidthCost_le_bandwidthCost`.

## Source correspondence

* `journal.tex`:
  * Section I & II.C (`journal.tex:207–218, 427–445`): `IsVectorMDS`, `VectorConvertibleCode`,
    `VectorConvertibleCode.IsVectorMDSConvertible`, `optimalReadBandwidth`,
    `optimalBandwidthCost`, `VectorConvertibleCode.IsBandwidthOptimal`,
    `VectorConvertibleCode.IsVectorMDSConvertible.optimalBandwidthCost_le_bandwidthCost`.
  * Section V.B (`journal.tex:1406–1411`):
    `VectorConvertibleCode.IsBandwidthOptimal.card_unchangedDisks_eq`,
    `VectorConvertibleCode.IsBandwidthOptimal.card_retiredDisks_eq`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_06219

open TauCeti Coding
open scoped Matrix

/-! ### 1. Vector linear codes, `IsVectorMDS`, parallel copies, and scalar equivalence -/

/-- A **vector linear code** over `F` on coordinates `ι` with sub-packetization `α`. -/
abbrev VectorLinearCode (F : Type*) [Semiring F] (ι : Type*) (α : ℕ) := Submodule F (ι → Fin α → F)

section VectorMDS

variable {F ι : Type*} [Field F] [Fintype ι]

/-- An **`[n, k, α]` vector MDS code** (`Module.finrank F C = k * α`, `k`-restrictions biject). -/
def IsVectorMDS (k : ℕ) {α : ℕ} (C : VectorLinearCode F ι α) : Prop :=
  1 ≤ α ∧ 1 ≤ k ∧ k ≤ Fintype.card ι ∧ Module.finrank F C = k * α ∧
    ∀ s : Finset ι, s.card = k → Function.Bijective (fun (c : C) (i : s) ↦ (c : ι → Fin α → F) i.1)

theorem isVectorMDS_def (k : ℕ) {α : ℕ} (C : VectorLinearCode F ι α) :
    IsVectorMDS k C ↔ 1 ≤ α ∧ 1 ≤ k ∧ k ≤ Fintype.card ι ∧ Module.finrank F C = k * α ∧
      ∀ s : Finset ι, s.card = k →
        Function.Bijective (fun (c : C) (i : s) ↦ (c : ι → Fin α → F) i.1) := by rfl
@[simp, grind =] theorem isVectorMDS_iff (k : ℕ) {α : ℕ} (C : VectorLinearCode F ι α) :
    IsVectorMDS k C ↔ 1 ≤ α ∧ 1 ≤ k ∧ k ≤ Fintype.card ι ∧ Module.finrank F C = k * α ∧
      ∀ s : Finset ι, s.card = k →
        Function.Bijective (fun (c : C) (i : s) ↦ (c : ι → Fin α → F) i.1) := by rfl

namespace IsVectorMDS
variable {k α : ℕ} {C : VectorLinearCode F ι α}
theorem one_le_alpha (hC : IsVectorMDS k C) : 1 ≤ α := hC.1
theorem one_le_k (hC : IsVectorMDS k C) : 1 ≤ k := hC.2.1
theorem le_card (hC : IsVectorMDS k C) : k ≤ Fintype.card ι := hC.2.2.1
theorem finrank_eq (hC : IsVectorMDS k C) : Module.finrank F C = k * α := hC.2.2.2.1
theorem bijective_restrict (hC : IsVectorMDS k C) {s : Finset ι} (hs : s.card = k) :
    Function.Bijective (fun (c : C) (i : s) ↦ (c : ι → Fin α → F) i.1) := hC.2.2.2.2 s hs
/-- Bundled `F`-linear equivalence `C ≃ₗ[F] (s → Fin α → F)` on any `k`-subset `s : Finset ι`. -/
def restrictLinearEquiv (hC : IsVectorMDS k C) {s : Finset ι} (hs : s.card = k) :
    C ≃ₗ[F] (s → Fin α → F) := LinearEquiv.ofBijective
  { toFun := fun (c : C) (i : s) ↦ (c : ι → Fin α → F) i.1
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl } (hC.bijective_restrict hs)
@[simp, grind =] theorem restrictLinearEquiv_apply (hC : IsVectorMDS k C) {s : Finset ι}
    (hs : s.card = k) (c : C) (i : s) :
    hC.restrictLinearEquiv hs c i = (c : ι → Fin α → F) i.1 := by rfl
/-- Any codeword in a vector MDS code `C` vanishing on at least `k` coordinates is `0`. -/
theorem eq_zero_of_card_le (hC : IsVectorMDS k C) {s : Finset ι} (hs : k ≤ s.card)
    {x : ι → Fin α → F} (hx : x ∈ C) (h0 : ∀ i ∈ s, x i = 0) : x = 0 := by
  obtain ⟨t, hts, ht_card⟩ := Finset.exists_subset_card_eq hs
  have heq : (⟨x, hx⟩ : C) = 0 := (hC.restrictLinearEquiv ht_card).injective <| funext fun i ↦ by
    rw [restrictLinearEquiv_apply, map_zero, Pi.zero_apply]; exact h0 i.1 (hts i.2)
  exact congrArg Subtype.val heq
/-- Restricting a vector MDS code `C` to any subset `s : Finset ι` of size `≤ k` is surjective. -/
theorem surjective_restrict_of_card_le (hC : IsVectorMDS k C) {s : Finset ι} (hs : s.card ≤ k) :
    Function.Surjective (fun (c : C) (i : s) ↦ (c : ι → Fin α → F) i.1) := by
  classical
  obtain ⟨t, hst, ht_card⟩ := Finset.exists_superset_card_eq hs hC.le_card
  intro y; let y' : t → Fin α → F := fun i ↦ if hi : i.1 ∈ s then y ⟨i.1, hi⟩ else 0
  exact ⟨(hC.restrictLinearEquiv ht_card).symm y', funext fun i ↦ by
    simpa [y', i.2] using
      congrFun ((hC.restrictLinearEquiv ht_card).apply_symm_apply y') ⟨i.1, hst i.2⟩⟩
end IsVectorMDS

/-- Equal-dimension vanishing criterion for `IsVectorMDS`. -/
theorem isVectorMDS_of_vanish_eq_zero {k α : ℕ} {C : VectorLinearCode F ι α} (hα : 1 ≤ α)
    (hk : 1 ≤ k) (hcard : k ≤ Fintype.card ι) (hdim : Module.finrank F C = k * α)
    (hker : ∀ s : Finset ι, s.card = k → ∀ x ∈ C, (∀ i ∈ s, x i = 0) → x = 0) :
    IsVectorMDS k C := by
  refine ⟨hα, hk, hcard, hdim, fun s hs ↦ ?_⟩
  let res : C →ₗ[F] (s → Fin α → F) :=
    { toFun := fun (c : C) (i : s) ↦ (c : ι → Fin α → F) i.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective res := fun c₁ c₂ h12 ↦ Subtype.ext <| sub_eq_zero.mp <|
    hker s hs (c₁.1 - c₂.1) (C.sub_mem c₁.2 c₂.2) fun i hi ↦ sub_eq_zero.mpr (congrFun h12 ⟨i, hi⟩)
  have hfin : Module.finrank F C = Module.finrank F (s → Fin α → F) := by
    rw [hdim, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe, hs,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin, smul_eq_mul]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩
end VectorMDS

section ParallelAndScalar
/-- The **`α`-fold parallel-copies vector linear code** formed from `C : LinearCode R ι`. -/
def parallelCopies {R ι : Type*} [Semiring R] (α : ℕ) (C : LinearCode R ι) :
    VectorLinearCode R ι α where
  carrier := {w : ι → Fin α → R | ∀ j : Fin α, (fun i ↦ w i j) ∈ C}
  add_mem' ha hb j := C.add_mem (ha j) (hb j); zero_mem' _ := C.zero_mem
  smul_mem' r _ hx j := C.smul_mem r (hx j)
theorem parallelCopies_def {R ι : Type*} [Semiring R] (α : ℕ) (C : LinearCode R ι) :
    parallelCopies α C =
      { carrier := {w : ι → Fin α → R | ∀ j : Fin α, (fun i ↦ w i j) ∈ C}
        add_mem' := fun ha hb j ↦ C.add_mem (ha j) (hb j)
        zero_mem' := fun _ ↦ C.zero_mem
        smul_mem' := fun r _ hx j ↦ C.smul_mem r (hx j) } := by rfl
@[simp, grind =] theorem mem_parallelCopies {R ι : Type*} [Semiring R] {α : ℕ} {C : LinearCode R ι}
    {w : ι → Fin α → R} : w ∈ parallelCopies α C ↔ ∀ j : Fin α, (fun i ↦ w i j) ∈ C := by rfl
/-- Canonical `R`-linear isomorphism `(Fin α → C) ≃ₗ[R] parallelCopies α C`. -/
def parallelCopiesEquiv {R ι : Type*} [Semiring R] (α : ℕ) (C : LinearCode R ι) :
    (Fin α → C) ≃ₗ[R] parallelCopies α C where
  toFun c := ⟨fun i j ↦ (c j : ι → R) i, fun j ↦ (c j).2⟩; invFun w j := ⟨fun i ↦ w.1 i j, w.2 j⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl
/-- Scalar `F`-dimension of `parallelCopies α C` over a field `F` and finite coordinate set `ι`. -/
theorem finrank_parallelCopies {F ι : Type*} [Field F] [Finite ι] (α : ℕ) (C : LinearCode F ι) :
    Module.finrank F (parallelCopies α C) = Module.finrank F C * α := by
  let _ := Fintype.ofFinite ι
  rw [(parallelCopiesEquiv α C).symm.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
/-- **Parallel-copies MDS equivalence** (`1 ≤ α`). -/
theorem isVectorMDS_parallelCopies_iff {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]
    {α : ℕ} (hα : 1 ≤ α) (k : ℕ) (C : LinearCode F ι) :
    IsVectorMDS k (parallelCopies α C) ↔ Module.finrank F C = k ∧ IsMDS C := by
  refine ⟨fun hV ↦ ?_, fun ⟨hdimC, hMDS⟩ ↦ ?_⟩
  · have hdimC : Module.finrank F C = k :=
      Nat.mul_right_cancel hV.one_le_alpha ((finrank_parallelCopies α C).symm.trans hV.finrank_eq)
    have hC_ne : C ≠ ⊥ := fun hbot ↦ by
      have hk := hV.one_le_k; rw [← hdimC, hbot, finrank_bot] at hk; omega
    refine ⟨hdimC, (isMDS_iff_forall_isInformationSet hC_ne).mpr fun s hs ↦ ?_⟩
    rw [hdimC] at hs; classical
    have hs'_card : s.toFinset.card = k := by rw [← Set.ncard_eq_toFinset_card']; exact hs
    let res : C →ₗ[F] (s → F) := (LinearMap.funLeft F F (Subtype.val : s → ι)).domRestrict C
    have hinj : Function.Injective res := fun x₁ x₂ h12 ↦ Subtype.ext <| sub_eq_zero.mp <| by
      set d : ι → F := x₁.1 - x₂.1; let w : ι → Fin α → F := fun i j ↦ if j.1 = 0 then d i else 0
      have hw : w ∈ parallelCopies α C := mem_parallelCopies.mpr fun j ↦ by
        by_cases hj : j.1 = 0
        · simpa [w, hj] using C.sub_mem x₁.2 x₂.2
        · simp only [w, hj, ↓reduceIte]; exact C.zero_mem
      have hw0 : w = 0 := hV.eq_zero_of_card_le hs'_card.ge hw fun i hi ↦ funext fun j ↦ by
        by_cases hj : j.1 = 0
        · have hdi : d i = 0 := sub_eq_zero.mpr (congrFun h12 ⟨i, Set.mem_toFinset.mp hi⟩)
          simp [w, hj, hdi]
        · simp [w, hj]
      ext i; simpa [w] using congrFun (congrFun hw0 i) ⟨0, hα⟩
    have hfin : Module.finrank F C = Module.finrank F (s → F) := by
      rw [hdimC, Module.finrank_fintype_fun_eq_card, Set.fintypeCard_eq_ncard, hs]
    exact (isInformationSet_def C s).mpr
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩
  · have _ : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hMDS.ne_bot
    have hk : 1 ≤ k := by have hpos : 0 < Module.finrank F C := Module.finrank_pos; omega
    have hle : k ≤ Fintype.card ι := by
      rw [← hdimC]; simpa only [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
    refine isVectorMDS_of_vanish_eq_zero hα hk hle
      (by rw [finrank_parallelCopies, hdimC]) fun s hs x hx h0 ↦ ?_
    have hinfo : IsInformationSet C (s : Set ι) :=
      (isMDS_iff_forall_isInformationSet hMDS.ne_bot).mp hMDS (s : Set ι)
        (by rw [Set.ncard_coe_finset, hs, hdimC])
    ext i j; exact congrFun (congrArg Subtype.val
      (hinfo.ext fun u ↦ congrFun (h0 u.1 u.2) j : (⟨fun u ↦ x u j, hx j⟩ : C) = 0)) i
/-- `α` independent copies (`1 ≤ α`) of a scalar `[n, k]` MDS code form a vector MDS code. -/
theorem isVectorMDS_parallelCopies {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]
    {α k : ℕ} (hα : 1 ≤ α) {C : LinearCode F ι} (hdim : Module.finrank F C = k) (hMDS : IsMDS C) :
    IsVectorMDS k (parallelCopies α C) := (isVectorMDS_parallelCopies_iff hα k C).mpr ⟨hdim, hMDS⟩
/-- View a scalar linear code `C : LinearCode R ι` as a sub-packetization-`1` vector code. -/
def scalarToVectorCode {R ι : Type*} [Semiring R] (C : LinearCode R ι) : VectorLinearCode R ι 1 :=
  parallelCopies 1 C
theorem scalarToVectorCode_def {R ι : Type*} [Semiring R] (C : LinearCode R ι) :
    scalarToVectorCode C = parallelCopies 1 C := by rfl
@[simp, grind =] theorem mem_scalarToVectorCode {R ι : Type*} [Semiring R] {C : LinearCode R ι}
    {v : ι → Fin 1 → R} : v ∈ scalarToVectorCode C ↔ (fun i ↦ v i 0) ∈ C := by
  rw [scalarToVectorCode_def, mem_parallelCopies, Fin.forall_fin_one]
/-- **Scalar-to-vector (`α = 1`) MDS equivalence**. -/
theorem isVectorMDS_scalarToVectorCode_iff {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]
    (k : ℕ) (C : LinearCode F ι) :
    IsVectorMDS k (scalarToVectorCode C) ↔ Module.finrank F C = k ∧ IsMDS C :=
  isVectorMDS_parallelCopies_iff le_rfl k C
/-- Parallel copies (`1 ≤ α`) of `[1 | P]` over nonempty `ρ` are MDS when `P` is superregular. -/
theorem isVectorMDS_parallelCopies_generatedBy_one_fromCols {F ρ τ : Type*} [Field F]
    [Fintype ρ] [Fintype τ] [DecidableEq ρ] [Nonempty ρ] {α : ℕ} (hα : 1 ≤ α)
    {P : Matrix ρ τ F} (hP : P.IsSuperregular) :
    IsVectorMDS (Fintype.card ρ)
      (parallelCopies α (Matrix.fromCols (1 : Matrix ρ ρ F) P).generatedBy) := by
  classical
  exact isVectorMDS_parallelCopies hα
    (LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
      (Matrix.isGeneratorMatrix_generatedBy _) (Matrix.linearIndependent_row_one_fromCols P)).symm
    ((isMDS_generatedBy_one_fromCols_iff_isSuperregular P).mpr hP)
end ParallelAndScalar

/-! ### 2. Coordinator-model `VectorConvertibleCode`, disk classification, and bandwidth cost -/

/-- A **merge-regime vector convertible code** in the central-coordinator network model over `F`. -/
structure VectorConvertibleCode (F : Type*) [Semiring F] (kI rI rF lam α : ℕ) where
  /-- Initial `[kI + rI, kI, α]` vector linear code. -/
  initCode : VectorLinearCode F (Fin kI ⊕ Fin rI) α
  /-- Final `[lam * kI + rF, lam * kI, α]` vector linear code. -/
  finalCode : VectorLinearCode F ((Fin lam × Fin kI) ⊕ Fin rF) α
  /-- Final disks whose vector symbols are retained unchanged from initial disks. -/
  unchangedFinal : Finset ((Fin lam × Fin kI) ⊕ Fin rF)
  /-- Source initial disk `(ℓ, u)` of each unchanged final disk in `unchangedFinal`. -/
  unchangedOrigin : unchangedFinal → Fin lam × (Fin kI ⊕ Fin rI)
  /-- Sub-symbol indices in `Fin α` downloaded from initial disk `(ℓ, u)` to the coordinator. -/
  readSub : Fin lam → (Fin kI ⊕ Fin rI) → Finset (Fin α)
  /-- `F`-linear coordinator map computing the vector symbols for all new disks. -/
  reconstruct : ((ℓ : Fin lam) → (u : Fin kI ⊕ Fin rI) → (readSub ℓ u → F)) →ₗ[F]
    ({z : (Fin lam × Fin kI) ⊕ Fin rF // z ∉ unchangedFinal} → Fin α → F)

namespace VectorConvertibleCode

section Semiring

variable {F : Type*} [Semiring F] {kI rI rF lam α : ℕ}

/-- The merged vector word produced from `c : Fin lam → C.initCode`. -/
def mergedWord (C : VectorConvertibleCode F kI rI rF lam α) (c : Fin lam → C.initCode) :
    (Fin lam × Fin kI) ⊕ Fin rF → Fin α → F := fun z ↦
  if hz : z ∈ C.unchangedFinal then
    (c (C.unchangedOrigin ⟨z, hz⟩).1 : Fin kI ⊕ Fin rI → Fin α → F) (C.unchangedOrigin ⟨z, hz⟩).2
  else C.reconstruct (fun ℓ u j ↦ (c ℓ : Fin kI ⊕ Fin rI → Fin α → F) u j.1) ⟨z, hz⟩
theorem mergedWord_def (C : VectorConvertibleCode F kI rI rF lam α) (c : Fin lam → C.initCode) :
    C.mergedWord c = fun z ↦ if hz : z ∈ C.unchangedFinal then
      (c (C.unchangedOrigin ⟨z, hz⟩).1 : Fin kI ⊕ Fin rI → Fin α → F) (C.unchangedOrigin ⟨z, hz⟩).2
    else C.reconstruct (fun ℓ u j ↦ (c ℓ : Fin kI ⊕ Fin rI → Fin α → F) u j.1) ⟨z, hz⟩ := by rfl
@[simp, grind =] theorem mergedWord_of_mem (C : VectorConvertibleCode F kI rI rF lam α)
    (c : Fin lam → C.initCode) {z : (Fin lam × Fin kI) ⊕ Fin rF} (hz : z ∈ C.unchangedFinal) :
    C.mergedWord c z = (c (C.unchangedOrigin ⟨z, hz⟩).1 : Fin kI ⊕ Fin rI → Fin α → F)
      (C.unchangedOrigin ⟨z, hz⟩).2 := by simp [mergedWord_def, hz]
@[simp, grind =] theorem mergedWord_of_notMem (C : VectorConvertibleCode F kI rI rF lam α)
    (c : Fin lam → C.initCode) {z : (Fin lam × Fin kI) ⊕ Fin rF} (hz : z ∉ C.unchangedFinal) :
    C.mergedWord c z =
      C.reconstruct (fun ℓ u j ↦ (c ℓ : Fin kI ⊕ Fin rI → Fin α → F) u j.1) ⟨z, hz⟩ := by
  simp [mergedWord_def, hz]
/-- `F`-linear map packaging `VectorConvertibleCode.mergedWord`. -/
def mergedWordLinearMap (C : VectorConvertibleCode F kI rI rF lam α) :
    (Fin lam → C.initCode) →ₗ[F] ((Fin lam × Fin kI) ⊕ Fin rF → Fin α → F) where
  toFun := C.mergedWord
  map_add' c₁ c₂ := funext fun z ↦ by
    by_cases hz : z ∈ C.unchangedFinal
    · simp [hz]
    · rw [Pi.add_apply, mergedWord_of_notMem _ _ hz, mergedWord_of_notMem _ _ hz,
        mergedWord_of_notMem _ _ hz]
      exact congrFun (C.reconstruct.map_add (fun ℓ u j ↦ (c₁ ℓ : _ → _ → F) u j.1)
        (fun ℓ u j ↦ (c₂ ℓ : _ → _ → F) u j.1)) ⟨z, hz⟩
  map_smul' a c := funext fun z ↦ by
    by_cases hz : z ∈ C.unchangedFinal
    · simp [hz]
    · rw [RingHom.id_apply, Pi.smul_apply, mergedWord_of_notMem _ _ hz, mergedWord_of_notMem _ _ hz]
      exact congrFun (C.reconstruct.map_smul a (fun ℓ u j ↦ (c ℓ : _ → _ → F) u j.1)) ⟨z, hz⟩
@[simp] theorem mergedWord_zero (C : VectorConvertibleCode F kI rI rF lam α) :
    C.mergedWord 0 = 0 := C.mergedWordLinearMap.map_zero
/-- **Unchanged disks**: initial disks `(ℓ, u)` retained unchanged in the final codeword. -/
def unchangedDisks (C : VectorConvertibleCode F kI rI rF lam α) :
    Finset (Fin lam × (Fin kI ⊕ Fin rI)) := C.unchangedFinal.attach.image C.unchangedOrigin
theorem unchangedDisks_def (C : VectorConvertibleCode F kI rI rF lam α) :
    C.unchangedDisks = C.unchangedFinal.attach.image C.unchangedOrigin := by rfl
@[simp, grind =] theorem mem_unchangedDisks (C : VectorConvertibleCode F kI rI rF lam α)
    {w : Fin lam × (Fin kI ⊕ Fin rI)} :
    w ∈ C.unchangedDisks ↔ ∃ z : C.unchangedFinal, C.unchangedOrigin z = w := by
  simp [unchangedDisks_def]
theorem card_unchangedDisks_of_injective {C : VectorConvertibleCode F kI rI rF lam α}
    (hinj : Function.Injective C.unchangedOrigin) :
    C.unchangedDisks.card = C.unchangedFinal.card := by
  rw [unchangedDisks_def, Finset.card_image_of_injective _ hinj, Finset.card_attach]
/-- **Retired disks**: initial disks `(ℓ, u)` not retained in the final codeword. -/
def retiredDisks (C : VectorConvertibleCode F kI rI rF lam α) :
    Finset (Fin lam × (Fin kI ⊕ Fin rI)) := Finset.univ \ C.unchangedDisks
theorem retiredDisks_def (C : VectorConvertibleCode F kI rI rF lam α) :
    C.retiredDisks = Finset.univ \ C.unchangedDisks := by rfl
@[simp, grind =] theorem mem_retiredDisks (C : VectorConvertibleCode F kI rI rF lam α)
    {w : Fin lam × (Fin kI ⊕ Fin rI)} :
    w ∈ C.retiredDisks ↔ w ∉ C.unchangedDisks := by simp [retiredDisks_def]
theorem card_unchangedDisks_add_card_retiredDisks (C : VectorConvertibleCode F kI rI rF lam α) :
    C.unchangedDisks.card + C.retiredDisks.card = lam * (kI + rI) := by
  rw [retiredDisks_def, add_comm,
    Finset.card_sdiff_add_card_eq_card (Finset.subset_univ C.unchangedDisks), Finset.card_univ,
    Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
/-- **New disks**: final disks newly generated and written by the coordinator during conversion. -/
def newDisks (C : VectorConvertibleCode F kI rI rF lam α) :
    Finset ((Fin lam × Fin kI) ⊕ Fin rF) := Finset.univ \ C.unchangedFinal
theorem newDisks_def (C : VectorConvertibleCode F kI rI rF lam α) :
    C.newDisks = Finset.univ \ C.unchangedFinal := by rfl
@[simp, grind =] theorem mem_newDisks (C : VectorConvertibleCode F kI rI rF lam α)
    {z : (Fin lam × Fin kI) ⊕ Fin rF} :
    z ∈ C.newDisks ↔ z ∉ C.unchangedFinal := by simp [newDisks_def]
theorem card_unchangedFinal_add_card_newDisks (C : VectorConvertibleCode F kI rI rF lam α) :
    C.unchangedFinal.card + C.newDisks.card = lam * kI + rF := by
  rw [newDisks_def, add_comm,
    Finset.card_sdiff_add_card_eq_card (Finset.subset_univ C.unchangedFinal), Finset.card_univ,
    Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
/-- Unchanged initial disks belonging to the `ℓ`-th initial codeword. -/
def unchangedInitDisks (C : VectorConvertibleCode F kI rI rF lam α) (ℓ : Fin lam) :
    Finset (Fin kI ⊕ Fin rI) := Finset.univ.filter fun u ↦ (ℓ, u) ∈ C.unchangedDisks
theorem unchangedInitDisks_def (C : VectorConvertibleCode F kI rI rF lam α) (ℓ : Fin lam) :
    C.unchangedInitDisks ℓ = Finset.univ.filter fun u ↦ (ℓ, u) ∈ C.unchangedDisks := by rfl
@[simp, grind =] theorem mem_unchangedInitDisks (C : VectorConvertibleCode F kI rI rF lam α)
    (ℓ : Fin lam) {u : Fin kI ⊕ Fin rI} :
    u ∈ C.unchangedInitDisks ℓ ↔ (ℓ, u) ∈ C.unchangedDisks := by simp [unchangedInitDisks_def]
theorem sum_card_unchangedInitDisks (C : VectorConvertibleCode F kI rI rF lam α) :
    (∑ ℓ : Fin lam, (C.unchangedInitDisks ℓ).card) = C.unchangedDisks.card := by
  have h1 : C.unchangedDisks.card =
      ∑ x : Fin lam × (Fin kI ⊕ Fin rI), if x ∈ C.unchangedDisks then 1 else 0 := by
    rw [← Finset.card_filter]; congr 1; ext _; simp
  rw [h1, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [unchangedInitDisks_def, Finset.card_filter]
/-- **Read bandwidth**: total `F`-sub-symbols downloaded from all initial disks to coordinator. -/
def readBandwidth (C : VectorConvertibleCode F kI rI rF lam α) : ℕ :=
  ∑ ℓ : Fin lam, ∑ u : Fin kI ⊕ Fin rI, (C.readSub ℓ u).card
theorem readBandwidth_def (C : VectorConvertibleCode F kI rI rF lam α) :
    C.readBandwidth = ∑ ℓ : Fin lam, ∑ u : Fin kI ⊕ Fin rI, (C.readSub ℓ u).card := by rfl
theorem readBandwidth_eq_sum_unchangedDisks_add_sum_retiredDisks
    (C : VectorConvertibleCode F kI rI rF lam α) :
    C.readBandwidth = (∑ z ∈ C.unchangedDisks, (C.readSub z.1 z.2).card) +
      (∑ z ∈ C.retiredDisks, (C.readSub z.1 z.2).card) := by
  rw [readBandwidth_def, ← Fintype.sum_prod_type', retiredDisks_def,
    ← Finset.sum_union disjoint_sdiff_self_right,
    Finset.union_sdiff_of_subset (Finset.subset_univ C.unchangedDisks)]
/-- **Write bandwidth**: total `F`-sub-symbols (`C.newDisks.card * α`) written to new disks. -/
def writeBandwidth (C : VectorConvertibleCode F kI rI rF lam α) : ℕ := C.newDisks.card * α
theorem writeBandwidth_def (C : VectorConvertibleCode F kI rI rF lam α) :
    C.writeBandwidth = C.newDisks.card * α := by rfl
/-- **Bandwidth cost**: total `F`-sub-symbols `C.readBandwidth + C.writeBandwidth` transferred. -/
def bandwidthCost (C : VectorConvertibleCode F kI rI rF lam α) : ℕ :=
  C.readBandwidth + C.writeBandwidth
theorem bandwidthCost_def (C : VectorConvertibleCode F kI rI rF lam α) :
    C.bandwidthCost = C.readBandwidth + C.writeBandwidth := by rfl

end Semiring

section Field

variable {F : Type*} [Field F] {kI rI rF lam α : ℕ}

/-- **Merge-regime vector MDS convertible code**. -/
def IsVectorMDSConvertible (C : VectorConvertibleCode F kI rI rF lam α) : Prop :=
  2 ≤ lam ∧ IsVectorMDS kI C.initCode ∧ IsVectorMDS (lam * kI) C.finalCode ∧
    Function.Injective C.unchangedOrigin ∧
    ∃ hmem : ∀ c : Fin lam → C.initCode, C.mergedWord c ∈ C.finalCode,
      Function.Bijective (fun c : Fin lam → C.initCode ↦ (⟨C.mergedWord c, hmem c⟩ : C.finalCode))

theorem isVectorMDSConvertible_def (C : VectorConvertibleCode F kI rI rF lam α) :
    C.IsVectorMDSConvertible ↔ 2 ≤ lam ∧ IsVectorMDS kI C.initCode ∧
      IsVectorMDS (lam * kI) C.finalCode ∧ Function.Injective C.unchangedOrigin ∧
      ∃ hmem : ∀ c : Fin lam → C.initCode, C.mergedWord c ∈ C.finalCode,
        Function.Bijective (fun c ↦ (⟨C.mergedWord c, hmem c⟩ : C.finalCode)) := by rfl

@[simp, grind =] theorem isVectorMDSConvertible_iff (C : VectorConvertibleCode F kI rI rF lam α) :
    C.IsVectorMDSConvertible ↔ 2 ≤ lam ∧ IsVectorMDS kI C.initCode ∧
      IsVectorMDS (lam * kI) C.finalCode ∧ Function.Injective C.unchangedOrigin ∧
      ∃ hmem : ∀ c : Fin lam → C.initCode, C.mergedWord c ∈ C.finalCode,
        Function.Bijective (fun c ↦ (⟨C.mergedWord c, hmem c⟩ : C.finalCode)) := by rfl

/-- **Automatic bijectivity under systematic message retention**. -/
theorem isVectorMDSConvertible_of_systematic {C : VectorConvertibleCode F kI rI rF lam α}
    (hlam : 2 ≤ lam) (hInit : IsVectorMDS kI C.initCode)
    (hFinal : IsVectorMDS (lam * kI) C.finalCode)
    (hUF : C.unchangedFinal = Finset.univ.image Sum.inl)
    (hOrig : ∀ (p : Fin lam × Fin kI) (hp : Sum.inl p ∈ C.unchangedFinal),
      C.unchangedOrigin ⟨Sum.inl p, hp⟩ = (p.1, Sum.inl p.2))
    (hmem : ∀ c : Fin lam → C.initCode, C.mergedWord c ∈ C.finalCode) :
    C.IsVectorMDSConvertible := by
  have hp_mem : ∀ p : Fin lam × Fin kI, Sum.inl p ∈ C.unchangedFinal := fun p ↦ by
    rw [hUF]; exact Finset.mem_image_of_mem Sum.inl (Finset.mem_univ p)
  have hinj_orig : Function.Injective C.unchangedOrigin := by
    rintro ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ heq
    obtain ⟨p₁, _, rfl⟩ := Finset.mem_image.mp (hUF ▸ hz₁)
    obtain ⟨p₂, _, rfl⟩ := Finset.mem_image.mp (hUF ▸ hz₂)
    rw [hOrig p₁ hz₁, hOrig p₂ hz₂] at heq; rcases Prod.mk.inj heq with ⟨hℓ, hu⟩
    have hp : p₁ = p₂ := Prod.ext hℓ (Sum.inl.inj hu); subst hp; rfl
  let conv : (Fin lam → C.initCode) →ₗ[F] C.finalCode :=
    C.mergedWordLinearMap.codRestrict C.finalCode hmem
  have hconv_inj : Function.Injective conv := fun c₁ c₂ h12 ↦ funext fun ℓ ↦ by
    have hs : (Finset.univ.image (Sum.inl : Fin kI → Fin kI ⊕ Fin rI)).card = kI := by
      rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
    refine (hInit.restrictLinearEquiv hs).injective (funext fun ⟨u, hu⟩ ↦ ?_)
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hu
    have hval : C.mergedWord c₁ (Sum.inl (ℓ, t)) = C.mergedWord c₂ (Sum.inl (ℓ, t)) :=
      congrFun (congrArg Subtype.val h12) (Sum.inl (ℓ, t))
    rw [mergedWord_of_mem _ _ (hp_mem (ℓ, t)), mergedWord_of_mem _ _ (hp_mem (ℓ, t)),
      hOrig (ℓ, t) (hp_mem (ℓ, t))] at hval
    simpa only [IsVectorMDS.restrictLinearEquiv_apply] using hval
  have hfin : Module.finrank F (Fin lam → C.initCode) = Module.finrank F C.finalCode := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, hInit.finrank_eq, hFinal.finrank_eq, Nat.mul_assoc]
  exact ⟨hlam, hInit, hFinal, hinj_orig, hmem, hconv_inj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hconv_inj⟩

namespace IsVectorMDSConvertible

variable {C : VectorConvertibleCode F kI rI rF lam α}

theorem two_le_lam (hC : C.IsVectorMDSConvertible) : 2 ≤ lam := hC.1
theorem lam_pos (hC : C.IsVectorMDSConvertible) : 0 < lam := by have := hC.two_le_lam; omega
theorem isVectorMDS_initCode (hC : C.IsVectorMDSConvertible) : IsVectorMDS kI C.initCode := hC.2.1
theorem isVectorMDS_finalCode (hC : C.IsVectorMDSConvertible) :
    IsVectorMDS (lam * kI) C.finalCode := hC.2.2.1
theorem injective_unchangedOrigin (hC : C.IsVectorMDSConvertible) :
    Function.Injective C.unchangedOrigin := hC.2.2.2.1
theorem mergedWord_mem (hC : C.IsVectorMDSConvertible) (c : Fin lam → C.initCode) :
    C.mergedWord c ∈ C.finalCode := hC.2.2.2.2.choose c
theorem one_le_kI (hC : C.IsVectorMDSConvertible) : 1 ≤ kI := hC.isVectorMDS_initCode.one_le_k
theorem one_le_alpha (hC : C.IsVectorMDSConvertible) : 1 ≤ α :=
  hC.isVectorMDS_initCode.one_le_alpha

/-- Bundled `F`-linear isomorphism `(Fin lam → C.initCode) ≃ₗ[F] C.finalCode` from conversion. -/
def convertLinearEquiv (hC : C.IsVectorMDSConvertible) :
    (Fin lam → C.initCode) ≃ₗ[F] C.finalCode :=
  LinearEquiv.ofBijective (C.mergedWordLinearMap.codRestrict C.finalCode hC.mergedWord_mem)
    hC.2.2.2.2.choose_spec

@[simp, grind =] theorem coe_convertLinearEquiv_apply (hC : C.IsVectorMDSConvertible)
    (c : Fin lam → C.initCode) :
    (hC.convertLinearEquiv c : (Fin lam × Fin kI) ⊕ Fin rF → Fin α → F) = C.mergedWord c := by rfl

end IsVectorMDSConvertible

end Field

end VectorConvertibleCode

/-! ### 3. Maturana–Rashmi bandwidth lower bound and rigidity -/

/-- **Maturana–Rashmi optimal read bandwidth** (over `ℚ`) in the merge regime. -/
def optimalReadBandwidth (kI rI rF lam α : ℕ) : ℚ :=
  if rF ≤ rI ∨ kI ≤ rF then ((lam * α * min kI rF : ℕ) : ℚ)
  else (lam * α : ℚ) * ((rI : ℚ) + (kI : ℚ) * (1 - (rI : ℚ) / (rF : ℚ)))

theorem optimalReadBandwidth_def (kI rI rF lam α : ℕ) : optimalReadBandwidth kI rI rF lam α =
    if rF ≤ rI ∨ kI ≤ rF then ((lam * α * min kI rF : ℕ) : ℚ)
    else (lam * α : ℚ) * ((rI : ℚ) + (kI : ℚ) * (1 - (rI : ℚ) / (rF : ℚ))) := by rfl

theorem optimalReadBandwidth_of_le {kI rI rF lam α : ℕ} (h : rF ≤ rI ∨ kI ≤ rF) :
    optimalReadBandwidth kI rI rF lam α = ((lam * α * min kI rF : ℕ) : ℚ) := by
  simp [optimalReadBandwidth, h]

theorem optimalReadBandwidth_of_lt {kI rI rF lam α : ℕ} (hrF : rI < rF) (hkI : rF < kI) :
    optimalReadBandwidth kI rI rF lam α =
      (lam * α : ℚ) * ((rI : ℚ) + (kI : ℚ) * (1 - (rI : ℚ) / (rF : ℚ))) := by
  have h : ¬ (rF ≤ rI ∨ kI ≤ rF) := by omega
  simp [optimalReadBandwidth, h]

/-- **Maturana–Rashmi optimal total bandwidth cost** (over `ℚ`) in the merge regime. -/
def optimalBandwidthCost (kI rI rF lam α : ℕ) : ℚ :=
  optimalReadBandwidth kI rI rF lam α + ((rF * α : ℕ) : ℚ)

theorem optimalBandwidthCost_def (kI rI rF lam α : ℕ) : optimalBandwidthCost kI rI rF lam α =
    optimalReadBandwidth kI rI rF lam α + ((rF * α : ℕ) : ℚ) := by rfl

theorem optimalBandwidthCost_of_le {kI rI rF lam α : ℕ} (h : rF ≤ rI ∨ kI ≤ rF) :
    optimalBandwidthCost kI rI rF lam α = ((lam * α * min kI rF + rF * α : ℕ) : ℚ) := by
  rw [optimalBandwidthCost_def, optimalReadBandwidth_of_le h, Nat.cast_add]

theorem optimalBandwidthCost_of_lt {kI rI rF lam α : ℕ} (hrF : rI < rF) (hkI : rF < kI) :
    optimalBandwidthCost kI rI rF lam α =
      (lam * α : ℚ) * ((rI : ℚ) + (kI : ℚ) * (1 - (rI : ℚ) / (rF : ℚ))) + ((rF * α : ℕ) : ℚ) := by
  rw [optimalBandwidthCost_def, optimalReadBandwidth_of_lt hrF hkI]

private lemma sum_powersetCard_sum {ι : Type*} (U : Finset ι) (m : ℕ) (f : ι → ℕ) :
    (∑ Z ∈ U.powersetCard (m + 1), ∑ v ∈ Z, f v) = (U.card - 1).choose m * ∑ v ∈ U, f v := by
  classical
  calc (∑ Z ∈ U.powersetCard (m + 1), ∑ v ∈ Z, f v)
      = ∑ Z ∈ U.powersetCard (m + 1), ∑ v ∈ U, if v ∈ Z then f v else 0 :=
        Finset.sum_congr rfl fun Z hZ ↦ by
          rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.mem_powersetCard.mp hZ).1]
    _ = ∑ v ∈ U, ∑ Z ∈ U.powersetCard (m + 1), if v ∈ Z then f v else 0 := Finset.sum_comm
    _ = ∑ v ∈ U, (U.card - 1).choose m * f v := Finset.sum_congr rfl fun v hvU ↦ by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        have hflt : (U.powersetCard (m + 1)).filter (v ∈ ·) =
            (U.powersetCard (m + 1)).filter ({v} ⊆ ·) := by simp [Finset.singleton_subset_iff]
        rw [hflt, Finset.card_filter_powersetCard_subset {v} U (m + 1)
          (Finset.singleton_subset_iff.mpr hvU) (by simp), Finset.card_singleton,
          Nat.add_sub_cancel]
    _ = (U.card - 1).choose m * ∑ v ∈ U, f v := (Finset.mul_sum _ _ _).symm

namespace VectorConvertibleCode

namespace IsVectorMDSConvertible

section LowerBound

variable {F : Type*} [Field F] {kI rI rF lam α : ℕ} {C : VectorConvertibleCode F kI rI rF lam α}

/-- At most `kI` disks from any single initial codeword `ℓ` can be retained unchanged. -/
theorem card_unchangedInitDisks_le (hC : C.IsVectorMDSConvertible) (ℓ : Fin lam) :
    (C.unchangedInitDisks ℓ).card ≤ kI := by
  by_contra hgt
  let Fℓ : Finset ((Fin lam × Fin kI) ⊕ Fin rF) :=
    (C.unchangedFinal.attach.filter fun z ↦ (C.unchangedOrigin z).1 = ℓ).map
      ⟨Subtype.val, Subtype.val_injective⟩
  have hFℓ_card : Fℓ.card = (C.unchangedInitDisks ℓ).card := by
    rw [Finset.card_map]
    exact Finset.card_bij (fun z _ ↦ (C.unchangedOrigin z).2)
      (fun z hz ↦ (mem_unchangedInitDisks C ℓ).mpr
        ((mem_unchangedDisks C).mpr ⟨z, Prod.ext (Finset.mem_filter.mp hz).2 rfl⟩))
      (fun z₁ hz₁ z₂ hz₂ heq ↦ hC.injective_unchangedOrigin
        (Prod.ext ((Finset.mem_filter.mp hz₁).2.trans (Finset.mem_filter.mp hz₂).2.symm) heq))
      (fun u hu ↦ by
        obtain ⟨z, hz⟩ := (mem_unchangedDisks C).mp ((mem_unchangedInitDisks C ℓ).mp hu)
        exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_attach _ z, congrArg Prod.fst hz⟩,
          congrArg Prod.snd hz⟩)
  obtain ⟨T, hTFℓ, hT_card⟩ := Finset.exists_subset_card_eq (by omega : kI + 1 ≤ Fℓ.card)
  have hkI1_le : T.card ≤ lam * kI := by
    have := hC.two_le_lam; have := hC.one_le_kI
    exact hT_card ▸ (by omega : kI + 1 ≤ 2 * kI).trans (Nat.mul_le_mul_right kI hC.two_le_lam)
  have hsurjF := hC.isVectorMDS_finalCode.surjective_restrict_of_card_le hkI1_le
  have hzUF : ∀ z : T, z.1 ∈ C.unchangedFinal := fun z ↦ by
    obtain ⟨w, _, hw_eq⟩ := Finset.mem_map.mp (hTFℓ z.2); exact hw_eq ▸ w.2
  have hzℓ : ∀ z : T, (C.unchangedOrigin ⟨z.1, hzUF z⟩).1 = ℓ := fun z ↦ by
    obtain ⟨w, hw, hw_eq⟩ := Finset.mem_map.mp (hTFℓ z.2)
    exact (Subtype.ext hw_eq.symm : (⟨z.1, hzUF z⟩ : C.unchangedFinal) = w) ▸
      (Finset.mem_filter.mp hw).2
  let g : C.initCode →ₗ[F] (T → Fin α → F) :=
    { toFun := fun x z ↦ (x : Fin kI ⊕ Fin rI → Fin α → F) (C.unchangedOrigin ⟨z.1, hzUF z⟩).2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hg_surj : Function.Surjective g := fun y ↦ by
    obtain ⟨d, hd⟩ := hsurjF y; refine ⟨hC.convertLinearEquiv.symm d ℓ, funext fun z ↦ ?_⟩
    have hcd : C.mergedWord (hC.convertLinearEquiv.symm d) z.1 = (d : _ → Fin α → F) z.1 :=
      congrFun (congrArg Subtype.val (hC.convertLinearEquiv.apply_symm_apply d)) z.1
    rw [mergedWord_of_mem _ _ (hzUF z)] at hcd; simpa [g, hzℓ z] using hcd.trans (congrFun hd z)
  have hle_dim : Module.finrank F (T → Fin α → F) ≤ Module.finrank F C.initCode := by
    rw [← finrank_top, ← LinearMap.range_eq_top.mpr hg_surj]; exact g.finrank_range_le
  rw [hC.isVectorMDS_initCode.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const,
    Finset.card_univ, Fintype.card_coe, hT_card, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin, smul_eq_mul] at hle_dim
  exact Nat.not_succ_le_self kI (Nat.le_of_mul_le_mul_right hle_dim hC.one_le_alpha)

/-- Total number of unchanged final disks is at most `lam * kI`. -/
theorem card_unchangedFinal_le (hC : C.IsVectorMDSConvertible) :
    C.unchangedFinal.card ≤ lam * kI := by
  rw [← card_unchangedDisks_of_injective hC.injective_unchangedOrigin,
    ← C.sum_card_unchangedInitDisks]
  exact (Finset.sum_le_sum fun ℓ _ ↦ hC.card_unchangedInitDisks_le ℓ).trans (by simp)

theorem le_card_newDisks (hC : C.IsVectorMDSConvertible) : rF ≤ C.newDisks.card := by
  have := C.card_unchangedFinal_add_card_newDisks; have := hC.card_unchangedFinal_le; omega

/-- **Maturana–Rashmi write-bandwidth lower bound**: `rF * α ≤ C.writeBandwidth`. -/
theorem mul_le_writeBandwidth (hC : C.IsVectorMDSConvertible) : rF * α ≤ C.writeBandwidth :=
  Nat.mul_le_mul_right α hC.le_card_newDisks

private lemma eq_zero_of_vanish_unchanged_and_readSub (hC : C.IsVectorMDSConvertible) (ℓ : Fin lam)
    {Z : Finset (Fin kI ⊕ Fin rI)} (hZ : Z ⊆ C.unchangedInitDisks ℓ)
    (hrem : (C.unchangedInitDisks ℓ \ Z).card ≤ rF) {x : C.initCode}
    (hxZ : ∀ v ∈ Z, (x : Fin kI ⊕ Fin rI → Fin α → F) v = 0)
    (hxR : ∀ v ∉ Z, ∀ j ∈ C.readSub ℓ v, (x : Fin kI ⊕ Fin rI → Fin α → F) v j = 0) :
    x = 0 := by
  let c : Fin lam → C.initCode := Pi.single ℓ x
  have hdl_zero : (fun m v (j : C.readSub m v) ↦
      (c m : Fin kI ⊕ Fin rI → Fin α → F) v j.1) = 0 := by
    ext m v j; by_cases hm : m = ℓ
    · subst hm; by_cases hvZ : v ∈ Z
      · simpa [c] using congrFun (hxZ v hvZ) j.1
      · simpa [c] using hxR v hvZ j.1 j.2
    · simp [c, Pi.single_eq_of_ne hm]
  let bad : Finset ((Fin lam × Fin kI) ⊕ Fin rF) :=
    (C.unchangedFinal.attach.filter fun z ↦
      (C.unchangedOrigin z).1 = ℓ ∧ (C.unchangedOrigin z).2 ∉ Z).map
      ⟨Subtype.val, Subtype.val_injective⟩
  have hbad_le : bad.card ≤ (C.unchangedInitDisks ℓ \ Z).card := by
    rw [Finset.card_map]
    exact Finset.card_le_card_of_injOn (fun z ↦ (C.unchangedOrigin z).2)
      (fun z hz ↦ Finset.mem_sdiff.mpr ⟨(mem_unchangedInitDisks C ℓ).mpr
        ((mem_unchangedDisks C).mpr ⟨z, Prod.ext (Finset.mem_filter.mp hz).2.1 rfl⟩),
        (Finset.mem_filter.mp hz).2.2⟩)
      (fun z₁ hz₁ z₂ hz₂ heq ↦ hC.injective_unchangedOrigin (Prod.ext
        ((Finset.mem_filter.mp hz₁).2.1.trans (Finset.mem_filter.mp hz₂).2.1.symm) heq))
  have hvanish : ∀ w ∈ (Finset.univ \ bad), C.mergedWord c w = 0 := fun w hw ↦ by
    by_cases hwUF : w ∈ C.unchangedFinal
    · rw [mergedWord_of_mem _ _ hwUF]
      by_cases hℓ : (C.unchangedOrigin ⟨w, hwUF⟩).1 = ℓ
      · by_cases hvZ : (C.unchangedOrigin ⟨w, hwUF⟩).2 ∈ Z
        · simpa [c, hℓ] using hxZ _ hvZ
        · exact False.elim <| (Finset.mem_sdiff.mp hw).2 <| Finset.mem_map.mpr
            ⟨⟨w, hwUF⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hℓ, hvZ⟩, rfl⟩
      · simp [c, Pi.single_eq_of_ne hℓ]
    · rw [mergedWord_of_notMem _ _ hwUF, hdl_zero, map_zero, Pi.zero_apply]
  have hgood_card : lam * kI ≤ (Finset.univ \ bad).card := by
    have hsum := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ bad)
    rw [Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fin] at hsum; have := hbad_le.trans hrem; have := hZ; omega
  have hmw0 : C.mergedWord c = 0 :=
    hC.isVectorMDS_finalCode.eq_zero_of_card_le hgood_card (hC.mergedWord_mem c) hvanish
  simpa [c] using congrFun (hC.convertLinearEquiv.injective
    (Subtype.ext (hmw0.trans C.mergedWord_zero.symm))) ℓ

private lemma finrank_bound_of_subset_unchangedInitDisks (hC : C.IsVectorMDSConvertible)
    (ℓ : Fin lam) {Z : Finset (Fin kI ⊕ Fin rI)} (hZ : Z ⊆ C.unchangedInitDisks ℓ)
    (hrem : (C.unchangedInitDisks ℓ \ Z).card ≤ rF) :
    kI * α + ∑ v ∈ Z, (C.readSub ℓ v).card ≤
      Z.card * α + ∑ v : Fin kI ⊕ Fin rI, (C.readSub ℓ v).card := by
  let evalMap : C.initCode →ₗ[F]
      ((Z → Fin α → F) × ((v : {v : Fin kI ⊕ Fin rI // v ∉ Z}) → C.readSub ℓ v.1 → F)) :=
    { toFun := fun x ↦ (fun v j ↦ (x : Fin kI ⊕ Fin rI → Fin α → F) v.1 j,
        fun v j ↦ (x : Fin kI ⊕ Fin rI → Fin α → F) v.1 j.1)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective evalMap := fun x₁ x₂ h12 ↦ sub_eq_zero.mp <| by
    have h0 : evalMap (x₁ - x₂) = 0 := by rw [map_sub, h12, sub_self]
    exact hC.eq_zero_of_vanish_unchanged_and_readSub ℓ hZ hrem
      (fun v hv ↦ funext fun j ↦ congrFun (congrFun (congrArg Prod.fst h0) ⟨v, hv⟩) j)
      (fun v hv j hj ↦ congrFun (congrFun (congrArg Prod.snd h0) ⟨v, hv⟩) ⟨j, hj⟩)
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [hC.isVectorMDS_initCode.finrank_eq, Module.finrank_prod, Module.finrank_pi_fintype,
    Finset.sum_const, Finset.card_univ, Fintype.card_coe, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin, smul_eq_mul, Module.finrank_pi_fintype] at hle
  have hcod : (∑ v : {v : Fin kI ⊕ Fin rI // v ∉ Z}, Module.finrank F (C.readSub ℓ v.1 → F)) =
      ∑ v ∈ Finset.univ \ Z, (C.readSub ℓ v).card := by
    rw [Finset.sum_congr rfl fun (v : {v : Fin kI ⊕ Fin rI // v ∉ Z}) _ ↦ by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]]
    exact Finset.sum_bij (fun v _ ↦ v.1) (fun v _ ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, v.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun v hv ↦ ⟨⟨v, (Finset.mem_sdiff.mp hv).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  have hsplit : (∑ v ∈ Z, (C.readSub ℓ v).card) + (∑ v ∈ Finset.univ \ Z, (C.readSub ℓ v).card) =
      ∑ v : Fin kI ⊕ Fin rI, (C.readSub ℓ v).card := by
    rw [← Finset.sum_union disjoint_sdiff_self_right,
      Finset.union_sdiff_of_subset (Finset.subset_univ Z)]
  rw [hcod] at hle; omega

/-- For every initial codeword `ℓ`, at least `min kI rF * α` sub-symbols are downloaded from `ℓ`. -/
theorem mul_min_le_sum_card_readSub (hC : C.IsVectorMDSConvertible) (ℓ : Fin lam) :
    min kI rF * α ≤ ∑ v : Fin kI ⊕ Fin rI, (C.readSub ℓ v).card := by
  set U := C.unchangedInitDisks ℓ; by_cases hU : U.card ≤ rF
  · have h0 := hC.finrank_bound_of_subset_unchangedInitDisks ℓ (Finset.empty_subset U)
      (by simpa using hU)
    simp only [Finset.sum_empty, Finset.card_empty, zero_mul, zero_add, add_zero] at h0
    exact (Nat.mul_le_mul_right α (min_le_left kI rF)).trans h0
  · obtain ⟨Z, hZU, hZcard⟩ := Finset.exists_subset_card_eq (by omega : U.card - rF ≤ U.card)
    have hrem : (U \ Z).card ≤ rF := by have := Finset.card_sdiff_add_card_eq_card hZU; omega
    have h1 := hC.finrank_bound_of_subset_unchangedInitDisks ℓ hZU hrem
    have hUk : U.card ≤ kI := hC.card_unchangedInitDisks_le ℓ
    have hdecomp : rF * α + (U.card - rF) * α ≤ kI * α := by
      rw [← Nat.add_mul]; exact Nat.mul_le_mul_right α (by omega)
    rw [hZcard] at h1; exact (Nat.mul_le_mul_right α (min_le_right kI rF)).trans (by omega)

private lemma mul_le_rF_mul_sum_card_readSub_of_lt (hC : C.IsVectorMDSConvertible)
    (hrF : rI < rF) (hkI : rF < kI) (ℓ : Fin lam) :
    (rF * rI + kI * (rF - rI)) * α ≤ rF * ∑ v : Fin kI ⊕ Fin rI, (C.readSub ℓ v).card := by
  set U := C.unchangedInitDisks ℓ; set Rℓ := ∑ v : Fin kI ⊕ Fin rI, (C.readSub ℓ v).card
  have hUk : U.card ≤ kI := hC.card_unchangedInitDisks_le ℓ
  have hident : (rF * rI + kI * (rF - rI)) + (kI - rF) * rI = rF * kI := by
    exact_mod_cast (by push_cast [Nat.cast_sub hrF.le, Nat.cast_sub hkI.le]; ring :
      (((rF * rI + kI * (rF - rI)) + (kI - rF) * rI : ℕ) : ℚ) = ((rF * kI : ℕ) : ℚ))
  by_cases hU : U.card ≤ rF
  · have h0 := hC.finrank_bound_of_subset_unchangedInitDisks ℓ (Finset.empty_subset U)
      (by simpa using hU)
    simp only [Finset.sum_empty, Finset.card_empty, zero_mul, zero_add, add_zero] at h0
    calc (rF * rI + kI * (rF - rI)) * α
        ≤ ((rF * rI + kI * (rF - rI)) + (kI - rF) * rI) * α :=
          Nat.mul_le_mul_right α (Nat.le_add_right _ _)
      _ = rF * (kI * α) := by rw [hident, Nat.mul_assoc]
      _ ≤ rF * Rℓ := Nat.mul_le_mul_left rF h0
  · obtain ⟨m, hm_eq⟩ : ∃ m, U.card - rF = m + 1 := ⟨U.card - rF - 1, by omega⟩
    obtain ⟨n, hn_eq⟩ : ∃ n, U.card = n + 1 := ⟨U.card - 1, by omega⟩
    have hagg := Finset.sum_le_sum fun Z (hZ : Z ∈ U.powersetCard (m + 1)) ↦ by
      rcases Finset.mem_powersetCard.mp hZ with ⟨hZU, hZcard⟩
      have hrem : (U \ Z).card ≤ rF := by have := Finset.card_sdiff_add_card_eq_card hZU; omega
      have hb := hC.finrank_bound_of_subset_unchangedInitDisks ℓ hZU hrem; rwa [hZcard] at hb
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, Finset.card_powersetCard,
      smul_eq_mul, smul_eq_mul, sum_powersetCard_sum U m] at hagg
    set N := U.card.choose (m + 1)
    have habsorb : U.card * (U.card - 1).choose m = N * (m + 1) := by
      simpa [N, hn_eq] using Nat.add_one_mul_choose_eq n m
    have hmulU := Nat.mul_le_mul_left U.card hagg
    have hlhs : U.card * (N * (kI * α) + (U.card - 1).choose m * ∑ v ∈ U, (C.readSub ℓ v).card) =
        N * (U.card * kI * α + (m + 1) * ∑ v ∈ U, (C.readSub ℓ v).card) := by
      rw [Nat.mul_add, ← Nat.mul_assoc U.card ((U.card - 1).choose m) _, habsorb]; ring
    have hrhs : U.card * (N * ((m + 1) * α + Rℓ)) = N * (U.card * (m + 1) * α + U.card * Rℓ) := by
      ring
    rw [hlhs, hrhs] at hmulU
    have hcancelN := Nat.le_of_mul_le_mul_left hmulU (Nat.choose_pos (by omega : m + 1 ≤ U.card))
    set R_U := ∑ v ∈ U, (C.readSub ℓ v).card
    set R_ret := ∑ v ∈ Finset.univ \ U, (C.readSub ℓ v).card
    have hR_split : R_U + R_ret = Rℓ := by
      rw [← Finset.sum_union disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset (Finset.subset_univ U)]
    have hR_ret_le : R_ret ≤ (kI + rI - U.card) * α := by
      calc R_ret ≤ ∑ _ ∈ Finset.univ \ U, α := Finset.sum_le_sum fun v _ ↦ by
            simpa using Finset.card_le_card (Finset.subset_univ (C.readSub ℓ v))
        _ = (kI + rI - U.card) * α := by
            rw [Finset.sum_const, smul_eq_mul]; congr 1
            have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
            rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hs; omega
    have hU_eq_rF : U.card = rF + (m + 1) := by omega
    have hstep1 : U.card * kI * α + (m + 1) * Rℓ ≤
        U.card * (m + 1) * α + ((m + 1) * Rℓ + rF * Rℓ) + (m + 1) * R_ret := by
      have hUR : U.card * Rℓ = (m + 1) * Rℓ + rF * Rℓ := by rw [hU_eq_rF]; ring
      rw [← hUR]; calc U.card * kI * α + (m + 1) * Rℓ
          = U.card * kI * α + (m + 1) * R_U + (m + 1) * R_ret := by rw [← hR_split]; ring
        _ ≤ U.card * (m + 1) * α + U.card * Rℓ + (m + 1) * R_ret := Nat.add_le_add_right hcancelN _
    have hcomb : U.card * (m + 1) * α + (m + 1) * ((kI + rI - U.card) * α) =
        (m + 1) * kI * α + (m + 1) * rI * α := by
      have hku : U.card + (kI + rI - U.card) = kI + rI := by omega
      calc U.card * (m + 1) * α + (m + 1) * ((kI + rI - U.card) * α)
          = (m + 1) * (U.card + (kI + rI - U.card)) * α := by ring
        _ = (m + 1) * kI * α + (m + 1) * rI * α := by rw [hku]; ring
    have h1 : U.card * kI * α = rF * kI * α + (m + 1) * kI * α := by rw [hU_eq_rF]; ring
    have h2 := Nat.mul_le_mul_left (m + 1) hR_ret_le
    have hstep5 : rF * kI * α ≤ (kI - rF) * rI * α + rF * Rℓ :=
      (by omega : rF * kI * α ≤ (m + 1) * rI * α + rF * Rℓ).trans (Nat.add_le_add_right
        (Nat.mul_le_mul_right α (Nat.mul_le_mul_right rI (by omega : m + 1 ≤ kI - rF))) _)
    have hstep6 : (rF * rI + kI * (rF - rI)) * α + (kI - rF) * rI * α ≤
        (kI - rF) * rI * α + rF * Rℓ := by rwa [← Nat.add_mul, hident]
    omega

/-- **Maturana–Rashmi read-bandwidth lower bound**: `optimalReadBandwidth ≤ C.readBandwidth`. -/
theorem optimalReadBandwidth_le_readBandwidth (hC : C.IsVectorMDSConvertible) :
    optimalReadBandwidth kI rI rF lam α ≤ (C.readBandwidth : ℚ) := by
  rw [optimalReadBandwidth_def]; split_ifs with hreg
  · exact_mod_cast (by
      rw [readBandwidth_def, Nat.mul_right_comm lam α (min kI rF)]
      calc lam * min kI rF * α = ∑ _ : Fin lam, min kI rF * α := by simp [Nat.mul_assoc]
        _ ≤ _ := Finset.sum_le_sum fun ℓ _ ↦ hC.mul_min_le_sum_card_readSub ℓ :
      lam * α * min kI rF ≤ C.readBandwidth)
  · have hrF : rI < rF := by omega
    have hkI : rF < kI := by omega
    have hrF_pos : (0 : ℚ) < (rF : ℚ) := by exact_mod_cast (by omega : 0 < rF)
    have hnat : lam * ((rF * rI + kI * (rF - rI)) * α) ≤ C.readBandwidth * rF := by
      rw [mul_comm C.readBandwidth rF, readBandwidth_def, Finset.mul_sum]
      calc lam * ((rF * rI + kI * (rF - rI)) * α)
          = ∑ _ : Fin lam, (rF * rI + kI * (rF - rI)) * α := by simp
        _ ≤ _ := Finset.sum_le_sum fun ℓ _ ↦ hC.mul_le_rF_mul_sum_card_readSub_of_lt hrF hkI ℓ
    have hrat : ((lam * ((rF * rI + kI * (rF - rI)) * α) : ℕ) : ℚ) ≤
        (C.readBandwidth : ℚ) * (rF : ℚ) := by exact_mod_cast hnat
    rw [← div_le_iff₀ hrF_pos] at hrat; refine le_trans ?_ hrat
    have hrF_ne : (rF : ℚ) ≠ 0 := hrF_pos.ne'
    push_cast [Nat.cast_sub hrF.le]; field_simp [hrF_ne]; exact le_rfl

/-- **Maturana–Rashmi total-bandwidth lower bound**: `optimalBandwidthCost ≤ C.bandwidthCost`. -/
theorem optimalBandwidthCost_le_bandwidthCost (hC : C.IsVectorMDSConvertible) :
    optimalBandwidthCost kI rI rF lam α ≤ (C.bandwidthCost : ℚ) := by
  rw [optimalBandwidthCost_def, bandwidthCost_def, Nat.cast_add]
  exact add_le_add hC.optimalReadBandwidth_le_readBandwidth
    (by exact_mod_cast hC.mul_le_writeBandwidth)

end LowerBound

end IsVectorMDSConvertible

section BandwidthOptimal

variable {F : Type*} [Field F] {kI rI rF lam α : ℕ}

/-- A vector convertible code `C` is **bandwidth-optimal** if it is a vector MDS convertible code
whose total bandwidth cost attains `optimalBandwidthCost kI rI rF lam α`. -/
def IsBandwidthOptimal (C : VectorConvertibleCode F kI rI rF lam α) : Prop :=
  C.IsVectorMDSConvertible ∧ (C.bandwidthCost : ℚ) = optimalBandwidthCost kI rI rF lam α

theorem isBandwidthOptimal_def (C : VectorConvertibleCode F kI rI rF lam α) :
    C.IsBandwidthOptimal ↔
      C.IsVectorMDSConvertible ∧ (C.bandwidthCost : ℚ) = optimalBandwidthCost kI rI rF lam α := by
  rfl

@[simp, grind =] theorem isBandwidthOptimal_iff (C : VectorConvertibleCode F kI rI rF lam α) :
    C.IsBandwidthOptimal ↔
      C.IsVectorMDSConvertible ∧ (C.bandwidthCost : ℚ) = optimalBandwidthCost kI rI rF lam α := by
  rfl

namespace IsBandwidthOptimal

variable {C : VectorConvertibleCode F kI rI rF lam α}

theorem isVectorMDSConvertible (h : C.IsBandwidthOptimal) : C.IsVectorMDSConvertible := h.1

theorem bandwidthCost_eq (h : C.IsBandwidthOptimal) :
    (C.bandwidthCost : ℚ) = optimalBandwidthCost kI rI rF lam α := h.2

/-- **Read-bandwidth optimality**: `(C.readBandwidth : ℚ) = optimalReadBandwidth kI rI rF lam α`. -/
theorem readBandwidth_eq_optimalReadBandwidth (h : C.IsBandwidthOptimal) :
    (C.readBandwidth : ℚ) = optimalReadBandwidth kI rI rF lam α := by
  have hsum := h.bandwidthCost_eq
  rw [bandwidthCost_def, Nat.cast_add, optimalBandwidthCost_def] at hsum
  have hr := h.isVectorMDSConvertible.optimalReadBandwidth_le_readBandwidth
  have hw : ((rF * α : ℕ) : ℚ) ≤ (C.writeBandwidth : ℚ) := by
    exact_mod_cast h.isVectorMDSConvertible.mul_le_writeBandwidth
  linarith

/-- **Write-bandwidth rigidity**: `C.writeBandwidth = rF * α`. -/
theorem writeBandwidth_eq (h : C.IsBandwidthOptimal) : C.writeBandwidth = rF * α := by
  have hsum := h.bandwidthCost_eq
  rw [bandwidthCost_def, Nat.cast_add, optimalBandwidthCost_def,
    h.readBandwidth_eq_optimalReadBandwidth] at hsum
  exact_mod_cast add_left_cancel hsum

/-- **Unchanged final-disk rigidity**: `C.unchangedFinal.card = lam * kI`. -/
theorem card_unchangedFinal_eq (h : C.IsBandwidthOptimal) : C.unchangedFinal.card = lam * kI := by
  have hw := h.writeBandwidth_eq; rw [writeBandwidth_def] at hw
  have hnew : C.newDisks.card = rF := Nat.mul_right_cancel h.isVectorMDSConvertible.one_le_alpha hw
  have h1 := C.card_unchangedFinal_add_card_newDisks; omega

/-- **Unchanged initial-disk rigidity**: `C.unchangedDisks.card = lam * kI`. -/
theorem card_unchangedDisks_eq (h : C.IsBandwidthOptimal) : C.unchangedDisks.card = lam * kI := by
  rw [card_unchangedDisks_of_injective h.isVectorMDSConvertible.injective_unchangedOrigin,
    h.card_unchangedFinal_eq]

/-- **Retired-disk rigidity**: `C.retiredDisks.card = lam * rI`. -/
theorem card_retiredDisks_eq (h : C.IsBandwidthOptimal) : C.retiredDisks.card = lam * rI := by
  have h1 := C.card_unchangedDisks_add_card_retiredDisks
  rw [h.card_unchangedDisks_eq, Nat.mul_add] at h1; omega

end IsBandwidthOptimal

end BandwidthOptimal

end VectorConvertibleCode

/-! ### 4. Sub-packetization reindexing of vector codes and vector convertible codes -/

section ReindexSubpacketization

/-- Coordinate-wise linear equivalence reindexing sub-packetization slices via `Fin α₀ ≃ Fin α₁`. -/
def reindexVectorEquiv (F ι : Type*) [Field F] {α₀ α₁ : ℕ} (e : Fin α₀ ≃ Fin α₁) :
    (ι → Fin α₀ → F) ≃ₗ[F] (ι → Fin α₁ → F) :=
  LinearEquiv.piCongrRight fun _ ↦ LinearEquiv.piCongrLeft' F (fun _ ↦ F) e

private lemma reindexVectorEquiv_apply {F ι : Type*} [Field F] {α₀ α₁ : ℕ} (e : Fin α₀ ≃ Fin α₁)
    (f : ι → Fin α₀ → F) (i : ι) (j : Fin α₁) :
    reindexVectorEquiv F ι e f i j = f i (e.symm j) := by rfl

/-- Reindexing the sub-packetization coordinates `Fin α₀ ≃ Fin α₁` of a vector linear code. -/
def reindexVectorCode {F ι : Type*} [Field F] {α₀ α₁ : ℕ}
    (C : VectorLinearCode F ι α₀) (e : Fin α₀ ≃ Fin α₁) : VectorLinearCode F ι α₁ :=
  C.map (reindexVectorEquiv F ι e).toLinearMap

/-- Definitional unfolding of `reindexVectorCode`. -/
theorem reindexVectorCode_def {F ι : Type*} [Field F] {α₀ α₁ : ℕ}
    (C : VectorLinearCode F ι α₀) (e : Fin α₀ ≃ Fin α₁) :
    reindexVectorCode C e = C.map (reindexVectorEquiv F ι e).toLinearMap := by rfl

private lemma finrank_reindexVectorCode {F ι : Type*} [Field F] {α₀ α₁ : ℕ}
    (C : VectorLinearCode F ι α₀) (e : Fin α₀ ≃ Fin α₁) :
    Module.finrank F (reindexVectorCode C e) = Module.finrank F C :=
  LinearEquiv.finrank_map_eq (reindexVectorEquiv F ι e) C

/-- Reindexing sub-packetization coordinates via `e : Fin α₀ ≃ Fin α₁` preserves `IsVectorMDS k`. -/
theorem isVectorMDS_reindexVectorCode {F ι : Type*} [Field F] [Fintype ι] {k α₀ α₁ : ℕ}
    {C : VectorLinearCode F ι α₀} (hMDS : IsVectorMDS k C) (e : Fin α₀ ≃ Fin α₁) :
    IsVectorMDS k (reindexVectorCode C e) := by
  have hα₁ : 1 ≤ α₁ := by
    have hpos : 0 < Fintype.card (Fin α₁) := Fintype.card_pos_iff.mpr ⟨e ⟨0, hMDS.one_le_alpha⟩⟩
    exact Nat.succ_le_of_lt (by simpa using hpos)
  have hcard_eq : α₀ = α₁ := by simpa using Fintype.card_congr e
  let φ := reindexVectorEquiv F ι e
  rw [isVectorMDS_def]
  refine ⟨hα₁, hMDS.one_le_k, hMDS.le_card, ?_, fun s hs ↦ ?_⟩
  · rw [finrank_reindexVectorCode, hMDS.finrank_eq, hcard_eq]
  · have hbij₀ := hMDS.bijective_restrict hs
    let ψs : (s → Fin α₀ → F) ≃ (s → Fin α₁ → F) :=
      Equiv.piCongrRight fun _ ↦ Equiv.piCongrLeft' (fun _ ↦ F) e
    let ψC : C ≃ reindexVectorCode C e :=
      { toFun := fun x ↦ ⟨φ x.1, Submodule.mem_map_of_mem x.2⟩
        invFun := fun y ↦ ⟨φ.symm y.1, by
          obtain ⟨x, hx, hxy⟩ := Submodule.mem_map.mp y.2
          simpa [φ, ← hxy] using hx⟩
        left_inv := fun x ↦ Subtype.ext (φ.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (φ.apply_symm_apply y.1) }
    have hcomp : ((fun (c : reindexVectorCode C e) (i : s) ↦ (c : ι → Fin α₁ → F) i.1) ∘ ψC) =
        ψs ∘ (fun (c : C) (i : s) ↦ (c : ι → Fin α₀ → F) i.1) := by
      ext c i j
      rfl
    exact (Function.Bijective.of_comp_iff _ ψC.bijective).mp (hcomp ▸ ψs.bijective.comp hbij₀)

/-- Reindexing the sub-packetization coordinates `Fin α₀ ≃ Fin α₁` of a `VectorConvertibleCode`. -/
def reindexVectorConvertibleCode {F : Type*} [Field F] {kI rI rF lam α₀ α₁ : ℕ}
    (C : VectorConvertibleCode F kI rI rF lam α₀) (e : Fin α₀ ≃ Fin α₁) :
    VectorConvertibleCode F kI rI rF lam α₁ where
  initCode := reindexVectorCode C.initCode e
  finalCode := reindexVectorCode C.finalCode e
  unchangedFinal := C.unchangedFinal
  unchangedOrigin := C.unchangedOrigin
  readSub ℓ u := (C.readSub ℓ u).map e.toEmbedding
  reconstruct :=
    { toFun := fun r z j ↦
        C.reconstruct (fun ℓ u j₀ ↦ r ℓ u ⟨e j₀, Finset.mem_map_of_mem _ j₀.2⟩) z (e.symm j)
      map_add' := fun r₁ r₂ ↦ funext fun z ↦ funext fun j ↦
        congrFun (congrFun (C.reconstruct.map_add
          (fun ℓ u j₀ ↦ r₁ ℓ u ⟨e j₀, Finset.mem_map_of_mem _ j₀.2⟩)
          (fun ℓ u j₀ ↦ r₂ ℓ u ⟨e j₀, Finset.mem_map_of_mem _ j₀.2⟩)) z) (e.symm j)
      map_smul' := fun a r ↦ funext fun z ↦ funext fun j ↦
        congrFun (congrFun (C.reconstruct.map_smul a
          (fun ℓ u j₀ ↦ r ℓ u ⟨e j₀, Finset.mem_map_of_mem _ j₀.2⟩)) z) (e.symm j) }

@[simp, grind =]
theorem reindexVectorConvertibleCode_initCode {F : Type*} [Field F] {kI rI rF lam α₀ α₁ : ℕ}
    (C : VectorConvertibleCode F kI rI rF lam α₀) (e : Fin α₀ ≃ Fin α₁) :
    (reindexVectorConvertibleCode C e).initCode = reindexVectorCode C.initCode e := by rfl

/-- Read bandwidth is invariant under sub-packetization reindexing. -/
theorem readBandwidth_reindexVectorConvertibleCode {F : Type*} [Field F]
    {kI rI rF lam α₀ α₁ : ℕ} (C : VectorConvertibleCode F kI rI rF lam α₀) (e : Fin α₀ ≃ Fin α₁) :
    (reindexVectorConvertibleCode C e).readBandwidth = C.readBandwidth := by
  rw [VectorConvertibleCode.readBandwidth_def, VectorConvertibleCode.readBandwidth_def]
  simp [reindexVectorConvertibleCode, Finset.card_map]

/-- Write bandwidth is invariant under sub-packetization reindexing. -/
theorem writeBandwidth_reindexVectorConvertibleCode {F : Type*} [Field F]
    {kI rI rF lam α₀ α₁ : ℕ} (C : VectorConvertibleCode F kI rI rF lam α₀) (e : Fin α₀ ≃ Fin α₁) :
    (reindexVectorConvertibleCode C e).writeBandwidth = C.writeBandwidth := by
  have hcard_eq : α₀ = α₁ := by simpa using Fintype.card_congr e
  have hnew : (reindexVectorConvertibleCode C e).newDisks = C.newDisks := by
    rw [VectorConvertibleCode.newDisks_def, VectorConvertibleCode.newDisks_def]
    rfl
  rw [VectorConvertibleCode.writeBandwidth_def, VectorConvertibleCode.writeBandwidth_def, hnew]
  exact congrArg (fun x ↦ C.newDisks.card * x) hcard_eq.symm

/-- Total bandwidth cost is invariant under sub-packetization reindexing. -/
theorem bandwidthCost_reindexVectorConvertibleCode {F : Type*} [Field F]
    {kI rI rF lam α₀ α₁ : ℕ} (C : VectorConvertibleCode F kI rI rF lam α₀) (e : Fin α₀ ≃ Fin α₁) :
    (reindexVectorConvertibleCode C e).bandwidthCost = C.bandwidthCost := by
  rw [VectorConvertibleCode.bandwidthCost_def, VectorConvertibleCode.bandwidthCost_def,
    readBandwidth_reindexVectorConvertibleCode, writeBandwidth_reindexVectorConvertibleCode]

/-- Bandwidth-optimality is preserved under sub-packetization reindexing. -/
theorem isBandwidthOptimal_reindexVectorConvertibleCode {F : Type*} [Field F]
    {kI rI rF lam α₀ α₁ : ℕ} {C : VectorConvertibleCode F kI rI rF lam α₀}
    (hOpt : C.IsBandwidthOptimal) (e : Fin α₀ ≃ Fin α₁) :
    (reindexVectorConvertibleCode C e).IsBandwidthOptimal := by
  have hcard_eq : α₀ = α₁ := by simpa using Fintype.card_congr e
  rw [VectorConvertibleCode.isBandwidthOptimal_def]
  have hConv := hOpt.isVectorMDSConvertible
  let φI := reindexVectorEquiv F (Fin kI ⊕ Fin rI) e
  let φF := reindexVectorEquiv F ((Fin lam × Fin kI) ⊕ Fin rF) e
  let ψI : (Fin lam → C.initCode) ≃ (Fin lam → (reindexVectorConvertibleCode C e).initCode) :=
    Equiv.piCongrRight fun _ ↦
      { toFun := fun x ↦ ⟨φI x.1, Submodule.mem_map_of_mem x.2⟩
        invFun := fun y ↦ ⟨φI.symm y.1, by
          obtain ⟨x, hx, hxy⟩ := Submodule.mem_map.mp y.2
          simpa [φI, ← hxy] using hx⟩
        left_inv := fun x ↦ Subtype.ext (φI.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (φI.apply_symm_apply y.1) }
  let ψF : C.finalCode ≃ (reindexVectorConvertibleCode C e).finalCode :=
    { toFun := fun x ↦ ⟨φF x.1, Submodule.mem_map_of_mem x.2⟩
      invFun := fun y ↦ ⟨φF.symm y.1, by
        obtain ⟨x, hx, hxy⟩ := Submodule.mem_map.mp y.2
        simpa [φF, ← hxy] using hx⟩
      left_inv := fun x ↦ Subtype.ext (φF.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (φF.apply_symm_apply y.1) }
  have hφI_apply : ∀ w u j₁, φI w u j₁ = w u (e.symm j₁) := fun _ _ _ ↦ rfl
  have hφI_symm : ∀ w u j₀, φI.symm w u j₀ = w u (e j₀) :=
    fun _ _ _ ↦ by simp [φI, reindexVectorEquiv]
  have hψI_apply : ∀ c ℓ, (ψI c ℓ).1 = φI (c ℓ).1 := fun _ _ ↦ rfl
  have hψI_symm : ∀ c ℓ, (ψI.symm c ℓ).1 = φI.symm (c ℓ).1 := fun _ _ ↦ rfl
  have hmem' : ∀ c : Fin lam → (reindexVectorConvertibleCode C e).initCode,
      (reindexVectorConvertibleCode C e).mergedWord c ∈
        (reindexVectorConvertibleCode C e).finalCode := fun c ↦ by
    refine Submodule.mem_map.mpr ⟨C.mergedWord (ψI.symm c), hConv.mergedWord_mem _, ?_⟩
    ext z j
    change reindexVectorEquiv F ((Fin lam × Fin kI) ⊕ Fin rF) e (C.mergedWord (ψI.symm c)) z j =
      (reindexVectorConvertibleCode C e).mergedWord c z j
    rw [reindexVectorEquiv_apply]
    by_cases hz : z ∈ C.unchangedFinal
    · rw [VectorConvertibleCode.mergedWord_of_mem (reindexVectorConvertibleCode C e) c hz,
        VectorConvertibleCode.mergedWord_of_mem C (ψI.symm c) hz, hψI_symm, hφI_symm,
        e.apply_symm_apply]
      rfl
    · rw [VectorConvertibleCode.mergedWord_of_notMem (reindexVectorConvertibleCode C e) c hz,
        VectorConvertibleCode.mergedWord_of_notMem C (ψI.symm c) hz]
      simp only [hψI_symm, hφI_symm]
      rfl
  refine ⟨?_, ?_⟩
  · rw [VectorConvertibleCode.isVectorMDSConvertible_def]
    refine ⟨hConv.two_le_lam, isVectorMDS_reindexVectorCode hConv.isVectorMDS_initCode e,
      isVectorMDS_reindexVectorCode hConv.isVectorMDS_finalCode e,
      hConv.injective_unchangedOrigin, hmem', ?_⟩
    have hbij₀ : Function.Bijective
        (fun c : Fin lam → C.initCode ↦
          (⟨C.mergedWord c, hConv.mergedWord_mem c⟩ : C.finalCode)) := by
      have heq : (fun c : Fin lam → C.initCode ↦
          (⟨C.mergedWord c, hConv.mergedWord_mem c⟩ : C.finalCode)) = hConv.convertLinearEquiv :=
        funext fun c ↦ Subtype.ext (hConv.coe_convertLinearEquiv_apply c).symm
      rw [heq]
      exact hConv.convertLinearEquiv.bijective
    have hcomp : ((fun c : Fin lam → (reindexVectorConvertibleCode C e).initCode ↦
        (⟨(reindexVectorConvertibleCode C e).mergedWord c, hmem' c⟩ :
          (reindexVectorConvertibleCode C e).finalCode)) ∘ ψI) =
        ψF ∘ (fun c : Fin lam → C.initCode ↦
          (⟨C.mergedWord c, hConv.mergedWord_mem c⟩ : C.finalCode)) := by
      ext c z j
      change (reindexVectorConvertibleCode C e).mergedWord (ψI c) z j =
        reindexVectorEquiv F ((Fin lam × Fin kI) ⊕ Fin rF) e (C.mergedWord c) z j
      rw [reindexVectorEquiv_apply]
      by_cases hz : z ∈ C.unchangedFinal
      · rw [VectorConvertibleCode.mergedWord_of_mem (reindexVectorConvertibleCode C e) (ψI c) hz,
          VectorConvertibleCode.mergedWord_of_mem C c hz]
        rfl
      · rw [VectorConvertibleCode.mergedWord_of_notMem (reindexVectorConvertibleCode C e) (ψI c) hz,
          VectorConvertibleCode.mergedWord_of_notMem C c hz]
        change C.reconstruct (fun ℓ u j₀ ↦ (ψI c ℓ).1 u (e j₀.1)) ⟨z, hz⟩ (e.symm j) =
          C.reconstruct (fun ℓ u j₀ ↦ (c ℓ).1 u j₀.1) ⟨z, hz⟩ (e.symm j)
        simp only [hψI_apply, hφI_apply, e.symm_apply_apply]
    exact (Function.Bijective.of_comp_iff _ ψI.bijective).mp (hcomp ▸ ψF.bijective.comp hbij₀)
  · rw [bandwidthCost_reindexVectorConvertibleCode, hOpt.bandwidthCost_eq]
    exact congrArg (fun x ↦ optimalBandwidthCost kI rI rF lam x) hcard_eq

end ReindexSubpacketization

end Papers.arxiv_2508_06219
