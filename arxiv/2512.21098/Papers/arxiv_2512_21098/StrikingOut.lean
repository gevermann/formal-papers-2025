/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Guterman, Andrey Yurkov, "Linear
   varieties and matroids with applications to the Cullis' determinant", arXiv:2512.21098,
   https://arxiv.org/abs/2512.21098. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_21098.MatroidCobase
public import Papers.arxiv_2512_21098.PrelimCullis

/-!
# Row–Column Striking-Out Lifting and the General Codimension Lower Bound

Formalization of Section 7, lines 1327–1477 (`ins`, `lem:InsPresRowCol`,
`lem:StrikingOutLifting`, `cor:LetASLcodimStrikingOutIfColumnPrecise`,
`cor:LetASLcodimStrikingOutIfColumnAtLeastOne`, `thm:ALSDetNKZeroCodimGEK`, and
`lem:ALSDetNKZeroCapLE1`) of Alexander Guterman and Andrey Yurkov, *Linear varieties and matroids
with applications to the Cullis' determinant* (`arXiv:2512.21098`,
`LinearSpacesCullistoArXiV.tex`).

## Main declarations

All paper declarations below live inside `namespace Papers.arxiv_2512_21098`.

* **Insertion embedding & striking-out linear map**:
  `cullisIns`, `cullisIns_def`, `cullisIns_apply`,
  `cullisIns_fst_eq_iff`, `cullisIns_snd_eq_iff`, `cullisIns_range`,
  `cullisIns_preimage_col_eq_empty`, `strikeLinearMap`,
  `strikeLinearMap_apply`, `map_prodFunLinearEquiv_strike`.
* **Striking-out lifting (`lem:StrikingOutLifting`)**:
  `strikeVariety`, `strikeVariety_def`,
  `mem_strikeVariety_iff`, `strikeVariety_nonempty`,
  `strikeVariety_affineCodim_add_ncard_le`,
  `strikeVariety_affineCodim_le_sub`,
  `strikeVariety_coindep_lift`,
  `strikeVariety_forall_cullisDet_eq_zero`,
  `strikingOutLifting`.
* **Corollaries & codimension lower bound**:
  `exists_strikeVariety_codim_le_sub`,
  `exists_strikeVariety_codim_le_sub_one`,
  `affineCodim_ge_of_forall_cullisDet_eq_zero`,
  `cobase_row_ncard_le_one_of_affineCodim_eq`.

## Source correspondence

`LinearSpacesCullistoArXiV.tex`, Section `\label{sec:linvarsann}`
(lines 1327–1477):
* Definition of `ins_{n\,k}^{(i,j)}` (line 1327): `cullisIns`, `cullisIns_range`.
* Lemma `\label{lem:InsPresRowCol}` (line 1339): `cullisIns_fst_eq_iff`,
  `cullisIns_snd_eq_iff`.
* Lemma `\label{lem:StrikingOutLifting}` (lines 1349–1358): `strikeVariety`,
  `strikeVariety_nonempty`, `strikeVariety_affineCodim_le_sub`,
  `strikeVariety_coindep_lift`,
  `strikeVariety_forall_cullisDet_eq_zero`, `strikingOutLifting`.
* Corollary `\label{cor:LetASLcodimStrikingOutIfColumnPrecise}` (line 1444):
  `exists_strikeVariety_codim_le_sub`.
* Corollary `\label{cor:LetASLcodimStrikingOutIfColumnAtLeastOne}` (line 1447):
  `exists_strikeVariety_codim_le_sub_one`.
* Theorem `\label{thm:ALSDetNKZeroCodimGEK}` (line 1452):
  `affineCodim_ge_of_forall_cullisDet_eq_zero`.
* Lemma `\label{lem:ALSDetNKZeroCapLE1}` (line 1469):
  `cobase_row_ncard_le_one_of_affineCodim_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_21098

open AffineSubspace Matrix Submodule Matroid
open scoped Affine Matrix Matroid

/-! ### 1. Insertion Embedding and Striking-Out Map -/


/-- Order-preserving index insertion `ins^{(i, j)} : Fin n × Fin k ↪ Fin (n + 1) × Fin (k + 1)`
avoiding row `i` and column `j`. -/
def cullisIns {n k : ℕ} (i : Fin (n + 1)) (j : Fin (k + 1)) :
    Fin n × Fin k ↪ Fin (n + 1) × Fin (k + 1) where
  toFun := Prod.map i.succAbove j.succAbove
  inj' := Fin.succAbove_right_injective.prodMap Fin.succAbove_right_injective

/-- Definitional unfolding of `cullisIns`. -/
theorem cullisIns_def {n k : ℕ} (i : Fin (n + 1)) (j : Fin (k + 1)) :
    cullisIns i j =
      ⟨Prod.map i.succAbove j.succAbove,
        Fin.succAbove_right_injective.prodMap Fin.succAbove_right_injective⟩ :=
  rfl

/-- Coordinatewise evaluation of `cullisIns`. -/
@[simp, grind =]
theorem cullisIns_apply {n k : ℕ} (i : Fin (n + 1)) (j : Fin (k + 1)) (p : Fin n × Fin k) :
    cullisIns i j p = (i.succAbove p.1, j.succAbove p.2) :=
  rfl

/-- `cullisIns` preserves and reflects sharing the same row (`lem:InsPresRowCol`). -/
theorem cullisIns_fst_eq_iff {n k : ℕ} (i : Fin (n + 1)) (j : Fin (k + 1))
    (p₁ p₂ : Fin n × Fin k) :
    (cullisIns i j p₁).1 = (cullisIns i j p₂).1 ↔ p₁.1 = p₂.1 :=
  Fin.succAbove_right_injective.eq_iff

/-- `cullisIns` preserves and reflects sharing the same column (`lem:InsPresRowCol`). -/
theorem cullisIns_snd_eq_iff {n k : ℕ} (i : Fin (n + 1)) (j : Fin (k + 1))
    (p₁ p₂ : Fin n × Fin k) :
    (cullisIns i j p₁).2 = (cullisIns i j p₂).2 ↔ p₁.2 = p₂.2 :=
  Fin.succAbove_right_injective.eq_iff

/-- Exact image of `cullisIns i j` inside `Fin (n + 1) × Fin (k + 1)`: the complement of
row `i` and column `j`. -/
theorem cullisIns_range {n k : ℕ} (i : Fin (n + 1)) (j : Fin (k + 1)) :
    Set.range (cullisIns i j) =
      Set.univ \ (({i} ×ˢ (Set.univ : Set (Fin (k + 1)))) ∪
        ((Set.univ : Set (Fin (n + 1))) ×ˢ {j})) := by
  ext ⟨r, c⟩
  simp only [Set.mem_range, cullisIns_apply, Prod.mk.injEq, Set.mem_sdiff, Set.mem_univ,
    Set.mem_union, Set.mem_prod, Set.mem_singleton_iff, and_true, true_and, not_or, Prod.exists]
  constructor
  · rintro ⟨a, b, rfl, rfl⟩
    exact ⟨i.succAbove_ne a, j.succAbove_ne b⟩
  · rintro ⟨hri, hcj⟩
    obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hri
    obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hcj
    exact ⟨a, b, rfl, rfl⟩

/-- The preimage of column `j` under `cullisIns i j` is empty. -/
@[simp]
theorem cullisIns_preimage_col_eq_empty {n k : ℕ} (i : Fin (n + 1)) (j : Fin (k + 1)) :
    cullisIns i j ⁻¹' ((Set.univ : Set (Fin (n + 1))) ×ˢ {j}) = ∅ := by
  ext ⟨a, b⟩
  simp [j.succAbove_ne b]

/-- The linear map deleting row `i'` and column `j'` of an `(n + 1) × (k + 1)` matrix. -/
def strikeLinearMap {n k : ℕ} (F : Type*) [Semiring F] (i' : Fin (n + 1)) (j' : Fin (k + 1)) :
    Matrix (Fin (n + 1)) (Fin (k + 1)) F →ₗ[F] Matrix (Fin n) (Fin k) F where
  toFun X := X.submatrix i'.succAbove j'.succAbove
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of `strikeLinearMap`. -/
@[simp, grind =]
theorem strikeLinearMap_apply {n k : ℕ} (F : Type*) [Semiring F]
    (i' : Fin (n + 1)) (j' : Fin (k + 1)) (X : Matrix (Fin (n + 1)) (Fin (k + 1)) F) :
    strikeLinearMap F i' j' X = X.submatrix i'.succAbove j'.succAbove :=
  rfl



/-- Mapping an affine subspace of `Matrix (Fin (n + 1)) (Fin (k + 1)) F` along
`strikeLinearMap` commutes with `prodFunLinearEquiv` and `affineCoordProj`
along `cullisIns`. -/
theorem map_prodFunLinearEquiv_strike {n k : ℕ} {F : Type*} [Field F]
    (L : AffineSubspace F (Matrix (Fin (n + 1)) (Fin (k + 1)) F))
    (i' : Fin (n + 1)) (j' : Fin (k + 1)) :
    (L.map (strikeLinearMap F i' j').toAffineMap).map
        (prodFunLinearEquiv (Fin n) (Fin k) F).toAffineMap =
      (L.map (prodFunLinearEquiv (Fin (n + 1)) (Fin (k + 1)) F).toAffineMap).map
        (affineCoordProj F (cullisIns i' j')) := by
  ext f
  simp only [AffineSubspace.mem_map, LinearMap.coe_toAffineMap, strikeLinearMap_apply]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨X, hX, rfl⟩, rfl⟩
    refine ⟨prodFunLinearEquiv (Fin (n + 1)) (Fin (k + 1)) F X, ⟨X, hX, rfl⟩, ?_⟩
    ext ⟨a, b⟩
    rfl
  · rintro ⟨_, ⟨X, hX, rfl⟩, rfl⟩
    refine ⟨X.submatrix i'.succAbove j'.succAbove, ⟨X, hX, rfl⟩, ?_⟩
    ext ⟨a, b⟩
    rfl


/-! ### 2. Striking-Out Lifting (`lem:StrikingOutLifting`) -/


section StrikingOutLifting

variable {n k : ℕ} {F : Type*} [Field F]

/-- The struck-out affine subspace obtained by slicing column `j'` of `K` to `c` and deleting row
`i'` and column `j'`. -/
def strikeVariety (K : AffineSubspace F (Matrix (Fin (n + 1)) (Fin (k + 1)) F))
    (i' : Fin (n + 1)) (j' : Fin (k + 1)) (c : Fin (n + 1) → F) :
    AffineSubspace F (Matrix (Fin n) (Fin k) F) :=
  (K ⊓ matrixColSlice j' c).map (strikeLinearMap F i' j').toAffineMap

/-- Definitional unfolding of `strikeVariety`. -/
theorem strikeVariety_def (K : AffineSubspace F (Matrix (Fin (n + 1)) (Fin (k + 1)) F))
    (i' : Fin (n + 1)) (j' : Fin (k + 1)) (c : Fin (n + 1) → F) :
    strikeVariety K i' j' c =
      (K ⊓ matrixColSlice j' c).map (strikeLinearMap F i' j').toAffineMap :=
  rfl

/-- Membership characterization for `strikeVariety`. -/
@[simp, grind =]
theorem mem_strikeVariety_iff (K : AffineSubspace F (Matrix (Fin (n + 1)) (Fin (k + 1)) F))
    (i' : Fin (n + 1)) (j' : Fin (k + 1)) (c : Fin (n + 1) → F)
    (X' : Matrix (Fin n) (Fin k) F) :
    X' ∈ strikeVariety K i' j' c ↔
      ∃ X ∈ K, (∀ i, X i j' = c i) ∧ X.submatrix i'.succAbove j'.succAbove = X' := by
  simp only [strikeVariety_def, AffineSubspace.mem_map, LinearMap.coe_toAffineMap,
    strikeLinearMap_apply]
  constructor
  · rintro ⟨X, hX, rfl⟩
    rw [← SetLike.mem_coe, AffineSubspace.coe_inf, Set.mem_inter_iff] at hX
    exact ⟨X, hX.1, hX.2, rfl⟩
  · rintro ⟨X, hXK, hXc, rfl⟩
    refine ⟨X, ?_, rfl⟩
    rw [← SetLike.mem_coe, AffineSubspace.coe_inf, Set.mem_inter_iff]
    exact ⟨hXK, hXc⟩

private lemma col_indep_of_disjoint_cobase
    {K : AffineSubspace F (Matrix (Fin (n + 1)) (Fin (k + 1)) F)}
    {Bstar : Set (Fin (n + 1) × Fin (k + 1))} (hBstar : (matrixMatroid K)✶.IsBase Bstar)
    {j' : Fin (k + 1)} (hdj : Disjoint Bstar ((Set.univ : Set (Fin (n + 1))) ×ˢ {j'})) :
    (matrixMatroid K).Indep ((Set.univ : Set (Fin (n + 1))) ×ˢ {j'}) := by
  have hbase : (matrixMatroid K).IsBase (Set.univ \ Bstar) := hBstar.compl_isBase_of_dual
  refine hbase.indep.subset ?_
  intro p hp
  exact ⟨Set.mem_univ p, fun hpB ↦ Set.disjoint_left.mp hdj hpB hp⟩

private noncomputable def strikeVarietyMatroidIso
    {K : AffineSubspace F (Matrix (Fin (n + 1)) (Fin (k + 1)) F)}
    (hne : (K : Set (Matrix (Fin (n + 1)) (Fin (k + 1)) F)).Nonempty)
    {Bstar : Set (Fin (n + 1) × Fin (k + 1))} (hBstar : (matrixMatroid K)✶.IsBase Bstar)
    (i' : Fin (n + 1)) {j' : Fin (k + 1)}
    (hdj : Disjoint Bstar ((Set.univ : Set (Fin (n + 1))) ×ˢ {j'})) (c : Fin (n + 1) → F) :
    (matrixMatroid (strikeVariety K i' j' c)).Iso
      ((matrixMatroid K ／ ((Set.univ : Set (Fin (n + 1))) ×ˢ {j'})) ↾
        Set.range (cullisIns i' j')) := by
  let I : Set (Fin (n + 1) × Fin (k + 1)) := (Set.univ : Set (Fin (n + 1))) ×ˢ {j'}
  let e := prodFunLinearEquiv (Fin (n + 1)) (Fin (k + 1)) F
  let K_flat := K.map e.toAffineMap
  have hne_flat : (K_flat : Set (Fin (n + 1) × Fin (k + 1) → F)).Nonempty :=
    nonempty_map_toAffineMap K e.toLinearMap hne
  have hI : K_flat.direction.realizedMatroid.Indep I := col_indep_of_disjoint_cobase hBstar hdj
  let cI : I → F := fun p ↦ c p.1.1
  let eSlice := realizedMatroidMapCoordProjSliceIso K_flat hne_flat hI cI
    (cullisIns i' j').injective
  have hmat_eq : matrixMatroid (strikeVariety K i' j' c) =
      ((K_flat ⊓ coordSlice I cI).map
        (affineCoordProj F (cullisIns i' j'))).direction.realizedMatroid ＼
        (cullisIns i' j' ⁻¹' I) := by
    rw [cullisIns_preimage_col_eq_empty, Matroid.delete_empty,
      matrixMatroid_def, strikeVariety_def, map_prodFunLinearEquiv_strike,
      map_prodFunLinearEquiv_inf, map_prodFunLinearEquiv_matrixColSlice]
  have hdj_range : Disjoint (Set.range (cullisIns i' j')) I := by
    rw [Set.disjoint_left]
    rintro _ ⟨⟨a, b⟩, rfl⟩ ⟨_, hj⟩
    exact j'.succAbove_ne b (Set.mem_singleton_iff.mp hj)
  have hrhs : Set.range (cullisIns i' j') \ I = Set.range (cullisIns i' j') :=
    hdj_range.sdiff_eq_left
  let g : (matrixMatroid (strikeVariety K i' j' c)).E ≃
      ((matrixMatroid K ／ I) ↾ Set.range (cullisIns i' j')).E :=
    { toFun := fun x ↦ ⟨cullisIns i' j' x.1, Set.mem_range_self x.1⟩
      invFun := fun y ↦ ⟨y.2.choose, Set.mem_univ _⟩
      left_inv := fun x ↦ Subtype.ext ((cullisIns i' j').injective
        (Set.mem_range_self x.1).choose_spec)
      right_inv := fun y ↦ Subtype.ext y.2.choose_spec }
  refine Matroid.Iso.ofForallIndep g fun J ↦ ?_
  have h1 := eSlice.indep_image_iff (I := (↑) '' J) fun p ⟨x, _, hx⟩ ↦ by
    rw [← hx]
    exact ⟨Set.mem_univ _, fun hpI ↦ j'.succAbove_ne x.1.2 (Set.mem_singleton_iff.mp hpI.2)⟩
  have himg1 : eSlice.image ((↑) '' J) = cullisIns i' j' '' ((↑) '' J) := by
    rw [realizedMatroidMapCoordProjSliceIso_image]
    exact (hdj_range.mono_left (Set.image_subset_range _ _)).sdiff_eq_left
  have himg2 : ((↑) '' (g '' J) : Set (Fin (n + 1) × Fin (k + 1))) =
      cullisIns i' j' '' ((↑) '' J) := by
    ext p
    simp only [Set.mem_image, g, Equiv.coe_fn_mk]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨x, hxJ, rfl⟩, rfl⟩
      exact ⟨x.1, ⟨x, hxJ, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hxJ, rfl⟩, rfl⟩
      exact ⟨⟨cullisIns i' j' x.1, Set.mem_range_self x.1⟩, ⟨x, hxJ, rfl⟩, rfl⟩
  have hL : (matrixMatroid (strikeVariety K i' j' c)).Indep ((↑) '' J) =
      (((K_flat ⊓ coordSlice I cI).map
        (affineCoordProj F (cullisIns i' j'))).direction.realizedMatroid ＼
        (cullisIns i' j' ⁻¹' I)).Indep ((↑) '' J) :=
    congrArg (fun M : Matroid _ ↦ M.Indep ((↑) '' J)) hmat_eq
  rw [hL, ← h1, himg1, ← himg2]
  simp only [Matroid.restrict_indep_iff, hrhs]
  rfl

private lemma strikeVarietyMatroidIso_toEquiv_val
    {K : AffineSubspace F (Matrix (Fin (n + 1)) (Fin (k + 1)) F)}
    (hne : (K : Set (Matrix (Fin (n + 1)) (Fin (k + 1)) F)).Nonempty)
    {Bstar : Set (Fin (n + 1) × Fin (k + 1))} (hBstar : (matrixMatroid K)✶.IsBase Bstar)
    (i' : Fin (n + 1)) {j' : Fin (k + 1)}
    (hdj : Disjoint Bstar ((Set.univ : Set (Fin (n + 1))) ×ˢ {j'})) (c : Fin (n + 1) → F)
    (x : (matrixMatroid (strikeVariety K i' j' c)).E) :
    ((strikeVarietyMatroidIso hne hBstar i' hdj c).toEquiv x : Fin (n + 1) × Fin (k + 1)) =
      cullisIns i' j' x.1 :=
  rfl

/-- **Striking-out lifting part (a)**: `strikeVariety K i' j' c` is nonempty (hence
a linear variety). -/
theorem strikeVariety_nonempty
    {K : AffineSubspace F (Matrix (Fin (n + 1)) (Fin (k + 1)) F)}
    (hne : (K : Set (Matrix (Fin (n + 1)) (Fin (k + 1)) F)).Nonempty)
    {Bstar : Set (Fin (n + 1) × Fin (k + 1))} (hBstar : (matrixMatroid K)✶.IsBase Bstar)
    (i' : Fin (n + 1)) {j' : Fin (k + 1)}
    (hdj : Disjoint Bstar ((Set.univ : Set (Fin (n + 1))) ×ˢ {j'})) (c : Fin (n + 1) → F) :
    (strikeVariety K i' j' c : Set (Matrix (Fin n) (Fin k) F)).Nonempty := by
  have hI : (matrixMatroid K).Indep ((Set.univ : Set (Fin (n + 1))) ×ˢ {j'}) :=
    col_indep_of_disjoint_cobase hBstar hdj
  obtain ⟨X, hXK, hXc⟩ := (matrixMatroid_indep_iff_forall_exists_eqOn hne _).mp hI
    (fun p ↦ c p.1.1)
  refine ⟨X.submatrix i'.succAbove j'.succAbove, (mem_strikeVariety_iff K i' j' c _).mpr ?_⟩
  exact ⟨X, hXK, fun i ↦ hXc ⟨(i, j'), Set.mem_univ i, Set.mem_singleton j'⟩, rfl⟩

private lemma sdiff_col_sdiff_cullisIns_eq
    {Bstar : Set (Fin (n + 1) × Fin (k + 1))} {i' : Fin (n + 1)} {j' : Fin (k + 1)}
    (hdj : Disjoint Bstar ((Set.univ : Set (Fin (n + 1))) ×ˢ {j'})) :
    (Bstar \ ((Set.univ : Set (Fin (n + 1))) ×ˢ {j'})) \ Set.range (cullisIns i' j') =
      Bstar ∩ ({i'} ×ˢ (Set.univ : Set (Fin (k + 1)))) := by
  rw [hdj.sdiff_eq_left, cullisIns_range]
  ext ⟨r, c⟩
  simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_union, Set.mem_prod, Set.mem_singleton_iff,
    and_true, true_and, not_not, Set.mem_inter_iff]
  constructor
  · rintro ⟨hB, rfl | rfl⟩
    · exact ⟨hB, rfl⟩
    · exact absurd ⟨Set.mem_univ r, Set.mem_singleton c⟩ (Set.disjoint_left.mp hdj hB)
  · rintro ⟨hB, rfl⟩
    exact ⟨hB, Or.inl rfl⟩

/-- **Striking-out lifting part (b), subtraction-free form**:
`affineCodim (strikeVariety K i' j' c) + (Bstar ∩ ({i'} ×ˢ Set.univ)).ncard ≤ affineCodim K`. -/
theorem strikeVariety_affineCodim_add_ncard_le
    {K : AffineSubspace F (Matrix (Fin (n + 1)) (Fin (k + 1)) F)}
    (hne : (K : Set (Matrix (Fin (n + 1)) (Fin (k + 1)) F)).Nonempty)
    {Bstar : Set (Fin (n + 1) × Fin (k + 1))} (hBstar : (matrixMatroid K)✶.IsBase Bstar)
    (i' : Fin (n + 1)) {j' : Fin (k + 1)}
    (hdj : Disjoint Bstar ((Set.univ : Set (Fin (n + 1))) ×ˢ {j'})) (c : Fin (n + 1) → F) :
    affineCodim (strikeVariety K i' j' c) +
        (Bstar ∩ ({i'} ×ˢ (Set.univ : Set (Fin (k + 1))))).ncard ≤
      affineCodim K := by
  let I : Set (Fin (n + 1) × Fin (k + 1)) := (Set.univ : Set (Fin (n + 1))) ×ˢ {j'}
  let S : Set (Fin (n + 1) × Fin (k + 1)) := Set.range (cullisIns i' j')
  have hS : S ⊆ (matrixMatroid K).E \ I := by
    intro p hp
    rw [matrixMatroid_ground]
    refine ⟨Set.mem_univ p, fun hpI ↦ ?_⟩
    obtain ⟨⟨a, b⟩, rfl⟩ := hp
    exact j'.succAbove_ne b (Set.mem_singleton_iff.mp hpI.2)
  have hle := dual_rank_contract_restrict_add_ncard_le (M := matrixMatroid K)
    hS hBstar.indep
  have heIso := strikeVarietyMatroidIso hne hBstar i' hdj c
  have hrank : affineCodim (strikeVariety K i' j' c) = ((matrixMatroid K ／ I) ↾ S)✶.rank := by
    rw [← dual_matrixMatroid_rank_eq_affineCodim]
    exact heIso.dual.rank_eq
  rw [← hrank, dual_matrixMatroid_rank_eq_affineCodim,
    sdiff_col_sdiff_cullisIns_eq hdj] at hle
  exact hle

/-- **Striking-out lifting part (b)**:
`affineCodim (strikeVariety K i' j' c) ≤ affineCodim K - (Bstar ∩ ({i'} ×ˢ Set.univ)).ncard`. -/
theorem strikeVariety_affineCodim_le_sub
    {K : AffineSubspace F (Matrix (Fin (n + 1)) (Fin (k + 1)) F)}
    (hne : (K : Set (Matrix (Fin (n + 1)) (Fin (k + 1)) F)).Nonempty)
    {Bstar : Set (Fin (n + 1) × Fin (k + 1))} (hBstar : (matrixMatroid K)✶.IsBase Bstar)
    (i' : Fin (n + 1)) {j' : Fin (k + 1)}
    (hdj : Disjoint Bstar ((Set.univ : Set (Fin (n + 1))) ×ˢ {j'})) (c : Fin (n + 1) → F) :
    affineCodim (strikeVariety K i' j' c) ≤
      affineCodim K - (Bstar ∩ ({i'} ×ˢ (Set.univ : Set (Fin (k + 1))))).ncard :=
  Nat.le_sub_of_add_le (strikeVariety_affineCodim_add_ncard_le hne hBstar i' hdj c)

/-- **Striking-out lifting part (c)**: if `B'` is a cobase of
`matrixMatroid (strikeVariety K i' j' c)`, then `(Bstar ∩ ({i'} ×ˢ Set.univ)) ∪`
`cullisIns i' j' '' B'` is coindependent in `matrixMatroid K`. -/
theorem strikeVariety_coindep_lift
    {K : AffineSubspace F (Matrix (Fin (n + 1)) (Fin (k + 1)) F)}
    (hne : (K : Set (Matrix (Fin (n + 1)) (Fin (k + 1)) F)).Nonempty)
    {Bstar : Set (Fin (n + 1) × Fin (k + 1))} (hBstar : (matrixMatroid K)✶.IsBase Bstar)
    (i' : Fin (n + 1)) {j' : Fin (k + 1)}
    (hdj : Disjoint Bstar ((Set.univ : Set (Fin (n + 1))) ×ˢ {j'})) (c : Fin (n + 1) → F)
    {B' : Set (Fin n × Fin k)} (hB' : (matrixMatroid (strikeVariety K i' j' c))✶.IsBase B') :
    (matrixMatroid K)✶.Indep
      ((Bstar ∩ ({i'} ×ˢ (Set.univ : Set (Fin (k + 1))))) ∪
        (cullisIns i' j' '' B')) := by
  let I : Set (Fin (n + 1) × Fin (k + 1)) := (Set.univ : Set (Fin (n + 1))) ×ˢ {j'}
  let S : Set (Fin (n + 1) × Fin (k + 1)) := Set.range (cullisIns i' j')
  have hS : S ⊆ (matrixMatroid K).E \ I := by
    intro p hp
    rw [matrixMatroid_ground]
    refine ⟨Set.mem_univ p, fun hpI ↦ ?_⟩
    obtain ⟨⟨a, b⟩, rfl⟩ := hp
    exact j'.succAbove_ne b (Set.mem_singleton_iff.mp hpI.2)
  let eIso := strikeVarietyMatroidIso hne hBstar i' hdj c
  have heB' : ((matrixMatroid K ／ I) ↾ S)✶.IsBase (eIso.dual.image B') :=
    (eIso.dual.isBase_image_iff (B := B') (by simp)).mpr hB'
  have himg : eIso.dual.image B' = cullisIns i' j' '' B' := by
    rw [Matroid.Iso.dual_image, Matroid.Iso.image_def]
    ext p
    simp only [Set.mem_image, Set.mem_preimage]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨x, hxB', rfl⟩, rfl⟩
      exact ⟨x.1, hxB', strikeVarietyMatroidIso_toEquiv_val hne hBstar i' hdj c x⟩
    · rintro ⟨a, haB', rfl⟩
      exact ⟨_, ⟨⟨a, Set.mem_univ a⟩, haB', rfl⟩,
        (strikeVarietyMatroidIso_toEquiv_val hne hBstar i' hdj c ⟨a, Set.mem_univ a⟩).symm⟩
  have hcoind := coindep_sdiff_union_of_contract_restrict_cobase hS hBstar.indep heB'
  rw [sdiff_col_sdiff_cullisIns_eq hdj, himg] at hcoind
  exact hcoind

/-- **Striking-out lifting part (d)**: if `cullisDet` vanishes on `K` and column `j'` is sliced
to the `i'`-th standard basis vector `fun i ↦ if i = i' then 1 else 0`, then `cullisDet` vanishes
on `strikeVariety K i' j' c`. -/
theorem strikeVariety_forall_cullisDet_eq_zero
    {K : AffineSubspace F (Matrix (Fin (n + 1)) (Fin (k + 1)) F)}
    (hdet : ∀ X ∈ K, X.cullisDet = 0) (i' : Fin (n + 1)) (j' : Fin (k + 1)) :
    ∀ X' ∈ strikeVariety K i' j' (fun i ↦ if i = i' then 1 else 0), X'.cullisDet = 0 := by
  intro X' hX'
  obtain ⟨X, hXK, hXcol, rfl⟩ := (mem_strikeVariety_iff K i' j' _ X').mp hX'
  have hlap := Matrix.cullisDet_eq_laplace_col X j'
  have h0 : X.cullisDet = 0 := hdet X hXK
  rw [hlap] at h0
  have hsum :
      (∑ i : Fin (n + 1), (-1 : F) ^ ((i : ℕ) + (j' : ℕ)) * X i j' *
        (X.submatrix i.succAbove j'.succAbove).cullisDet) =
      (-1 : F) ^ ((i' : ℕ) + (j' : ℕ)) *
        (X.submatrix i'.succAbove j'.succAbove).cullisDet := by
    rw [Finset.sum_eq_single i'
      (fun i _ hii' ↦ by rw [hXcol i, ite_eq_right hii', mul_zero, zero_mul])
      (fun h ↦ (h (Finset.mem_univ i')).elim)]
    rw [hXcol i', ite_eq_left rfl, mul_one]
  rw [hsum] at h0
  exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

/-- **Combined striking-out lifting (`lem:StrikingOutLifting`)**: slicing column `j'` to `c` and
deleting `(i', j')` yields a nonempty affine subspace `K'` satisfying parts (a)–(d). -/
theorem strikingOutLifting
    {K : AffineSubspace F (Matrix (Fin (n + 1)) (Fin (k + 1)) F)}
    (hne : (K : Set (Matrix (Fin (n + 1)) (Fin (k + 1)) F)).Nonempty)
    {Bstar : Set (Fin (n + 1) × Fin (k + 1))} (hBstar : (matrixMatroid K)✶.IsBase Bstar)
    (i' : Fin (n + 1)) {j' : Fin (k + 1)}
    (hdj : Disjoint Bstar ((Set.univ : Set (Fin (n + 1))) ×ˢ {j'})) (c : Fin (n + 1) → F) :
    let K' := strikeVariety K i' j' c
    (K' : Set (Matrix (Fin n) (Fin k) F)).Nonempty ∧
      affineCodim K' ≤
        affineCodim K - (Bstar ∩ ({i'} ×ˢ (Set.univ : Set (Fin (k + 1))))).ncard ∧
      (∀ B', (matrixMatroid K')✶.IsBase B' →
        (matrixMatroid K)✶.Indep
          ((Bstar ∩ ({i'} ×ˢ (Set.univ : Set (Fin (k + 1))))) ∪
            (cullisIns i' j' '' B'))) ∧
      ((∀ X ∈ K, X.cullisDet = 0) →
        (∀ i, c i = if i = i' then 1 else 0) →
        ∀ X' ∈ K', X'.cullisDet = 0) := by
  refine ⟨strikeVariety_nonempty hne hBstar i' hdj c,
    strikeVariety_affineCodim_le_sub hne hBstar i' hdj c,
    fun B' hB' ↦ strikeVariety_coindep_lift hne hBstar i' hdj c hB',
    fun hdet hc ↦ ?_⟩
  have hceq : c = fun i ↦ if i = i' then 1 else 0 := funext hc
  subst hceq
  exact strikeVariety_forall_cullisDet_eq_zero hdet i' j'

end StrikingOutLifting

/-! ### 3. Codimension Reduction Corollaries and General Codimension Bound -/

section CodimensionBound

variable {F : Type*} [Field F]

/-- **Row-count codimension drop (`cor:LetASLcodimStrikingOutIfColumnPrecise`)**: if `Bstar` is a
cobase missing column `j'` and meeting row `i'` in `l` entries, then striking out `(i', j')`
yields a linear variety in `M_{n × k}(F)` annihilating `cullisDet` of codimension at most
`affineCodim K - l`. -/
theorem exists_strikeVariety_codim_le_sub {n k : ℕ}
    {K : AffineSubspace F (Matrix (Fin (n + 1)) (Fin (k + 1)) F)}
    (hne : (K : Set (Matrix (Fin (n + 1)) (Fin (k + 1)) F)).Nonempty)
    (hdet : ∀ X ∈ K, X.cullisDet = 0)
    {Bstar : Set (Fin (n + 1) × Fin (k + 1))} (hBstar : (matrixMatroid K)✶.IsBase Bstar)
    (i' : Fin (n + 1)) {j' : Fin (k + 1)}
    (hdj : Disjoint Bstar ((Set.univ : Set (Fin (n + 1))) ×ˢ {j'})) {l : ℕ}
    (hl : (Bstar ∩ ({i'} ×ˢ (Set.univ : Set (Fin (k + 1))))).ncard = l) :
    ∃ K' : AffineSubspace F (Matrix (Fin n) (Fin k) F),
      (K' : Set (Matrix (Fin n) (Fin k) F)).Nonempty ∧
      affineCodim K' ≤ affineCodim K - l ∧
      ∀ X' ∈ K', X'.cullisDet = 0 := by
  let c : Fin (n + 1) → F := fun i ↦ if i = i' then 1 else 0
  refine ⟨strikeVariety K i' j' c, strikeVariety_nonempty hne hBstar i' hdj c, ?_,
    strikeVariety_forall_cullisDet_eq_zero hdet i' j'⟩
  simpa only [hl] using strikeVariety_affineCodim_le_sub hne hBstar i' hdj c

/-- **At-least-one codimension drop (`cor:LetASLcodimStrikingOutIfColumnAtLeastOne`)**: under the
standing domain `k ≤ n` (`k + 1 ≤ n + 1`), if a cobase `Bstar` misses column `j'`, then striking
out a row `i'` occupied by `Bstar` together with column `j'` yields a linear variety in
`M_{n × k}(F)` annihilating `cullisDet` of codimension at most `affineCodim K - 1`. -/
theorem exists_strikeVariety_codim_le_sub_one {n k : ℕ} (hkn : k ≤ n)
    {K : AffineSubspace F (Matrix (Fin (n + 1)) (Fin (k + 1)) F)}
    (hne : (K : Set (Matrix (Fin (n + 1)) (Fin (k + 1)) F)).Nonempty)
    (hdet : ∀ X ∈ K, X.cullisDet = 0)
    {Bstar : Set (Fin (n + 1) × Fin (k + 1))} (hBstar : (matrixMatroid K)✶.IsBase Bstar)
    {j' : Fin (k + 1)} (hdj : Disjoint Bstar ((Set.univ : Set (Fin (n + 1))) ×ˢ {j'})) :
    ∃ K' : AffineSubspace F (Matrix (Fin n) (Fin k) F),
      (K' : Set (Matrix (Fin n) (Fin k) F)).Nonempty ∧
      affineCodim K' ≤ affineCodim K - 1 ∧
      ∀ X' ∈ K', X'.cullisDet = 0 := by
  have hpos : 0 < affineCodim K := by
    by_contra h0
    have hcod0 : affineCodim K = 0 := Nat.eq_zero_of_not_pos h0
    have htop : K = ⊤ := eq_of_le_of_affineCodim_eq hne le_top (hcod0.trans affineCodim_top.symm)
    have hstd := hdet (Matrix.stdInjectiveMatrix F (n + 1) (k + 1)) (htop ▸ mem_top F _ _)
    rw [Matrix.cullisDet_stdInjective_eq_one (Nat.succ_le_succ hkn)] at hstd
    exact one_ne_zero hstd
  have hcard : Bstar.ncard = affineCodim K := by
    rw [hBstar.ncard_eq_rank, dual_matrixMatroid_rank_eq_affineCodim K]
  have hBne : Bstar.Nonempty := (Set.ncard_pos (Set.toFinite Bstar)).mp (hcard.symm ▸ hpos)
  obtain ⟨⟨i', j₀⟩, hij⟩ := hBne
  let c : Fin (n + 1) → F := fun i ↦ if i = i' then 1 else 0
  have hmem : (i', j₀) ∈ Bstar ∩ ({i'} ×ˢ (Set.univ : Set (Fin (k + 1)))) :=
    ⟨hij, Set.mem_singleton i', Set.mem_univ j₀⟩
  have h1 : 1 ≤ (Bstar ∩ ({i'} ×ˢ (Set.univ : Set (Fin (k + 1))))).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨(i', j₀), hmem⟩
  have hle := strikeVariety_affineCodim_le_sub hne hBstar i' hdj c
  refine ⟨strikeVariety K i' j' c, strikeVariety_nonempty hne hBstar i' hdj c,
    hle.trans (Nat.sub_le_sub_left h1 _), strikeVariety_forall_cullisDet_eq_zero hdet i' j'⟩

private lemma exists_col_disjoint_of_ncard_lt {n k : ℕ}
    {B : Set (Fin n × Fin k)} (hlt : B.ncard < k) :
    ∃ j' : Fin k, Disjoint B ((Set.univ : Set (Fin n)) ×ˢ {j'}) := by
  classical
  by_contra h
  push Not at h
  have hex : ∀ j : Fin k, ∃ p ∈ B, p.2 = j := fun j ↦ by
    obtain ⟨p, hpB, hpcol⟩ := Set.not_disjoint_iff.mp (h j)
    exact ⟨p, hpB, Set.mem_singleton_iff.mp hpcol.2⟩
  choose f hfB hfj using hex
  have hinj : Function.Injective f := fun j₁ j₂ heq ↦ by
    rw [← hfj j₁, ← hfj j₂, heq]
  have hcard := Set.ncard_le_ncard (Set.range_subset_iff.mpr hfB) (Set.toFinite B)
  rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin] at hcard
  omega

/-- **General codimension lower bound (`thm:ALSDetNKZeroCodimGEK`)**: under `k ≤ n`, every
nonempty affine subspace `K` of `Matrix (Fin n) (Fin k) F` whose elements all satisfy
`X.cullisDet = 0` has `k ≤ affineCodim K`. -/
theorem affineCodim_ge_of_forall_cullisDet_eq_zero :
    ∀ {k n : ℕ}, k ≤ n →
      ∀ (K : AffineSubspace F (Matrix (Fin n) (Fin k) F)),
        (K : Set (Matrix (Fin n) (Fin k) F)).Nonempty →
        (∀ X ∈ K, X.cullisDet = 0) →
        k ≤ affineCodim K
  | 0, _, _, _, _, _ => Nat.zero_le _
  | 1, n, hn, K, hne, hdet => by
    have hle : K ≤ ((altRowSumZeroSubmodule n 1 F :
        Submodule F (Matrix (Fin n) (Fin 1) F)) : AffineSubspace F (Matrix (Fin n) (Fin 1) F)) := by
      intro X hXK
      rw [Submodule.mem_toAffineSubspace, mem_altRowSumZeroSubmodule_iff]
      ext j
      rw [Fin.eq_zero j, altRowSum_apply, Pi.zero_apply, ← Matrix.cullisDet_one_col]
      exact hdet X hXK
    have hcod := affineCodim_le_affineCodim_of_le hle
    rwa [affineCodim_altRowSumZeroSubmodule hn F] at hcod
  | k' + 2, n, hkn, K, hne, hdet => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    by_contra! hlt
    obtain ⟨Bstar, hBstar⟩ := (matrixMatroid K)✶.exists_isBase
    have hBcard : Bstar.ncard < k' + 2 := by
      rwa [hBstar.ncard_eq_rank, dual_matrixMatroid_rank_eq_affineCodim K]
    obtain ⟨j', hdj⟩ := exists_col_disjoint_of_ncard_lt hBcard
    obtain ⟨K', hK'ne, hK'cod, hK'det⟩ :=
      exists_strikeVariety_codim_le_sub_one (by omega : k' + 1 ≤ m) hne hdet hBstar hdj
    have hIH := affineCodim_ge_of_forall_cullisDet_eq_zero (by omega : k' + 1 ≤ m) K' hK'ne hK'det
    omega

/-- **Single-entry-per-row bound for cobases (`lem:ALSDetNKZeroCapLE1`)**: for `2 ≤ k ≤ n`, if `K`
has codimension `k`, annihilates `cullisDet`, and `Bstar` is a cobase missing column `j'`, then
`Bstar` contains at most one element in each row `i : Fin n`. -/
theorem cobase_row_ncard_le_one_of_affineCodim_eq {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    {K : AffineSubspace F (Matrix (Fin n) (Fin k) F)}
    (hne : (K : Set (Matrix (Fin n) (Fin k) F)).Nonempty)
    (hcod : affineCodim K = k) (hdet : ∀ X ∈ K, X.cullisDet = 0)
    {Bstar : Set (Fin n × Fin k)} (hBstar : (matrixMatroid K)✶.IsBase Bstar)
    {j' : Fin k} (hdj : Disjoint Bstar ((Set.univ : Set (Fin n)) ×ˢ {j'})) :
    ∀ i : Fin n, (Bstar ∩ ({i} ×ˢ (Set.univ : Set (Fin k)))).ncard ≤ 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  intro i'
  by_contra! hgt
  obtain ⟨K', hK'ne, hK'cod, hK'det⟩ :=
    exists_strikeVariety_codim_le_sub hne hdet hBstar i' hdj rfl
  have hge := affineCodim_ge_of_forall_cullisDet_eq_zero (by omega : p ≤ m) K' hK'ne hK'det
  omega

end CodimensionBound


end Papers.arxiv_2512_21098
