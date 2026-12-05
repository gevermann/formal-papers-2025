module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, "Abundancy of $z$-\v
   Solt\'es' digraphs", arXiv:2501.00102 (v1), https://arxiv.org/abs/2501.00102v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00102.Circulant3306Base

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Order-3306 Sandwich Wiener Difference and Automorphism Rigidity

This module establishes the universal Wiener difference formula and automorphism rigidity theorem
for **any** digraph `D` on `ZMod 3306` sandwiched between `circulantDigraph 3306 circulantMin3306`
and `circulantDigraph 3306 circulantMax3306`, corresponding to Appendix C (`sec:app3`, lines
373–390) of Stijn Cambie, *"Abundancy of $z$-\v Solt\'es' digraphs"* (`arXiv:2501.00102v1`), under
standard Lean axioms:

1. **Universal sandwich Wiener difference**:
   for every digraph `D` on `ZMod 3306` with `circulantDigraph 3306 circulantMin3306 ≤ D ≤
   circulantDigraph 3306 circulantMax3306` and every vertex `v : ZMod 3306`,
   `(W(D) : ℤ) - (W(deleteVert D v) : ℤ) = 2 - (extraOutDeg3306 D v + extraInDeg3306 D v)`,
   yielding `IsSoltesDigraph D` whenever `extraOutDeg3306 D v + extraInDeg3306 D v = 2` for all
   `v` (`totalDist_sub_deleteVert_sandwich3306`, `isSoltesDigraph_of_sandwich3306_extra`).
2. **Automorphism rigidity**:
   every automorphism `φ : D.Iso D` of any such sandwich digraph is an additive translation
   `φ u = φ 0 + u` (`iso_eq_add_const_of_sandwich3306`).

## Main declarations

- `Papers.arxiv_2501_00102.extraOutDeg3306`
- `Papers.arxiv_2501_00102.extraInDeg3306`
- `Papers.arxiv_2501_00102.totalDist_sub_deleteVert_sandwich3306`
- `Papers.arxiv_2501_00102.isSoltesDigraph_of_sandwich3306_extra`
- `Papers.arxiv_2501_00102.iso_eq_add_const_of_sandwich3306`

## Source correspondence

- `SD.tex`:
  - Section 1 (lines 160–164) & Appendix C (lines 373–390).

## Formalization Notes

None in the scope of this module; see `Papers/arxiv_2501_00102/AsymmetricExample.lean` and
`Papers/arxiv_2501_00102/RepairedAsymmetric3306.lean` for the vertex-dependent constructions.
-/

@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_2501_00102

section SandwichFormulaAndRigidity3306

private lemma mem_circulantMin3306_lt {k : ℕ} (hk : k ∈ circulantMin3306) : k < 3306 := by
  decide +revert

private lemma mem_circulantMax3306_le {k : ℕ} (hk : k ∈ circulantMax3306) : k ≤ 23 := by
  decide +revert

private lemma mem_circulantMax3306_lt {k : ℕ} (hk : k ∈ circulantMax3306) : k < 3306 := by
  have := mem_circulantMax3306_le hk; omega

private lemma mem_circulantMax3306_sdiff_min {k : ℕ} (hk : k ∈ circulantMax3306)
    (hnot : k ∉ circulantMin3306) : k ∈ ({7, 9, 11} : Finset ℕ) := by
  decide +revert

private lemma mem_circulantMin3306_not_mem_gap {k : ℕ} (hk : k ∈ circulantMin3306) :
    k ∉ ({7, 9, 11} : Finset ℕ) := by
  decide +revert

private lemma mem_circulantMax3306_add_one_ne_one {k : ℕ} (hk : k ∈ circulantMax3306) :
    k + 1 ≠ 1 := by
  decide +revert

private lemma mem_circulantMax3306_add_one_ne_two {k : ℕ} (hk : k ∈ circulantMax3306) :
    k + 1 ≠ 2 := by
  decide +revert

private lemma mem_circulantMax3306_add_one_eq_three {k : ℕ} (h3 : k + 1 = 3) : k = 2 := by
  omega

private lemma mem_pool_not_gap_iff {x : ℕ} (hpool : x ∈ circulantCapPool3306)
    (hgap : x ∉ ({7, 9, 11} : Finset ℕ)) : x ∈ ({1, 3, 5} : Finset ℕ) := by
  decide +revert

private lemma mem_135_pool {x : ℕ} (h : x ∈ ({1, 3, 5} : Finset ℕ)) :
    x ∈ circulantCapPool3306 := by
  decide +revert

private lemma mem_gap_pool {x : ℕ} (h : x ∈ ({7, 9, 11} : Finset ℕ)) :
    x ∈ circulantCapPool3306 := by
  decide +revert

private lemma ne_3305_of_mem_gap {x : ℕ} (h : x ∈ ({7, 9, 11} : Finset ℕ)) : x ≠ 3305 := by
  decide +revert

/-- The upper order-`3306` sandwich circulant `circulantDigraph 3306 circulantMax3306` is oriented.
-/
lemma isOriented_circulantMax3306 :
    (circulantDigraph 3306 circulantMax3306).IsOriented :=
  isOriented_circulantDigraph (by omega) (by decide) (by decide) (by decide)

private lemma dist_circulantMinMax_eq_off_gap (u w : ZMod 3306)
    (hgap : (w - u).val ∉ ({7, 9, 11} : Finset ℕ)) :
    (circulantDigraph 3306 circulantMin3306).dist u w =
      (circulantDigraph 3306 circulantMax3306).dist u w := by
  rw [circulantMin3306_eq_sdiff, circulantMax3306_eq_sdiff]
  by_cases hpool : (w - u).val ∈ circulantCapPool3306
  · have h135 := mem_pool_not_gap_iff hpool hgap
    have hsh1 := (circulantShiftIso 3306
      (circulantBaseSet 23 8 \ circulantCapPool3306) (-u)).dist_eq u w
    have hsh2 := (circulantShiftIso 3306 (circulantBaseSet 23 8 \ {1, 3, 5}) (-u)).dist_eq u w
    simp only [circulantShiftIso_apply, add_neg_cancel, ← sub_eq_add_neg] at hsh1 hsh2
    rw [← hsh1, ← hsh2, ← ZMod.natCast_zmod_val (w - u)]
    rw [(dist_circulant_3306_sdiff_of_mem (by decide) hpool).1,
      (dist_circulant_3306_sdiff_of_mem (by decide) h135).1]
  · have hn' : (w - u).val ∉ ({1, 3, 5} : Finset ℕ) := fun h ↦ hpool (mem_135_pool h)
    rw [dist_circulant_3306_sdiff (by decide) u w hpool,
      dist_circulant_3306_sdiff (by decide) u w hn']

private lemma dist_circulantMinMax_gap_two (u w : ZMod 3306)
    (hgap : (w - u).val ∈ ({7, 9, 11} : Finset ℕ)) :
    (circulantDigraph 3306 circulantMin3306).dist u w = 2 := by
  rw [circulantMin3306_eq_sdiff]
  have hpool := mem_gap_pool hgap
  have hsh := (circulantShiftIso 3306 (circulantBaseSet 23 8 \ circulantCapPool3306) (-u)).dist_eq
    u w
  simp only [circulantShiftIso_apply, add_neg_cancel, ← sub_eq_add_neg] at hsh
  rw [← hsh, ← ZMod.natCast_zmod_val (w - u)]
  exact (dist_circulant_3306_sdiff_of_mem (by decide) hpool).1

private lemma deleteVert_circulantShift_dist_eq (S : Finset ℕ) (v : ZMod 3306)
    (u w : {x : ZMod 3306 // x ≠ v}) :
    (deleteVert (circulantDigraph 3306 S) v).dist u w =
      (deleteVert (circulantDigraph 3306 S) 0).dist
        ⟨u.1 - v, sub_ne_zero.mpr u.2⟩ ⟨w.1 - v, sub_ne_zero.mpr w.2⟩ := by
  let φ : (deleteVert (circulantDigraph 3306 S) v).Iso
      (deleteVert (circulantDigraph 3306 S) 0) :=
    { toFun := fun x ↦ ⟨x.1 - v, sub_ne_zero.mpr x.2⟩
      invFun := fun y ↦ ⟨y.1 + v, fun h ↦ y.2 (add_eq_right.mp h)⟩
      left_inv := fun x ↦ Subtype.ext (by ring)
      right_inv := fun y ↦ Subtype.ext (by ring)
      map_rel_iff' := by
        intro a b
        rw [deleteVert_adj, deleteVert_adj]
        change (circulantDigraph 3306 S).Adj (a.1 - v) (b.1 - v) ↔
          (circulantDigraph 3306 S).Adj a.1 b.1
        simpa only [circulantShiftIso_apply, ← sub_eq_add_neg] using
          (circulantShiftIso 3306 S (-v)).map_rel_iff (a := a.1) (b := b.1) }
  exact (φ.dist_eq u w).symm

private lemma dist_deleteVert_circulantMinMax_eq_off_gap (v : ZMod 3306)
    (u w : {x : ZMod 3306 // x ≠ v}) (hgap : (w.1 - u.1).val ∉ ({7, 9, 11} : Finset ℕ)) :
    (deleteVert (circulantDigraph 3306 circulantMin3306) v).dist u w =
      (deleteVert (circulantDigraph 3306 circulantMax3306) v).dist u w := by
  rw [deleteVert_circulantShift_dist_eq circulantMin3306 v u w,
    deleteVert_circulantShift_dist_eq circulantMax3306 v u w]
  let u' : {x : ZMod 3306 // x ≠ 0} := ⟨u.1 - v, sub_ne_zero.mpr u.2⟩
  let w' : {x : ZMod 3306 // x ≠ 0} := ⟨w.1 - v, sub_ne_zero.mpr w.2⟩
  have hdiff : w'.1 - u'.1 = w.1 - u.1 := by dsimp only [u', w']; ring
  rw [circulantMin3306_eq_sdiff, circulantMax3306_eq_sdiff]
  by_cases hpool : (w'.1 - u'.1).val ∈ circulantCapPool3306
  · have h135 : (w'.1 - u'.1).val ∈ ({1, 3, 5} : Finset ℕ) :=
      mem_pool_not_gap_iff hpool (hdiff ▸ hgap)
    have hs1 := (dist_deleteVert_circulant_3306_sdiff_of_mem (by decide) u' w' hpool
      (ZMod.natCast_zmod_val (w'.1 - u'.1)).symm).1
    have hs2 := (dist_deleteVert_circulant_3306_sdiff_of_mem (by decide) u' w' h135
      (ZMod.natCast_zmod_val (w'.1 - u'.1)).symm).1
    exact hs1.trans hs2.symm
  · have hn' : (w'.1 - u'.1).val ∉ ({1, 3, 5} : Finset ℕ) := fun h ↦ hpool (mem_135_pool h)
    rw [dist_deleteVert_circulant_3306_sdiff (by decide) u' w' hpool,
      dist_deleteVert_circulant_3306_sdiff (by decide) u' w' hn']

private lemma dist_deleteVert_circulantMinMax_gap_two (v : ZMod 3306)
    (u w : {x : ZMod 3306 // x ≠ v}) (hgap : (w.1 - u.1).val ∈ ({7, 9, 11} : Finset ℕ)) :
    (deleteVert (circulantDigraph 3306 circulantMin3306) v).dist u w = 2 := by
  rw [deleteVert_circulantShift_dist_eq circulantMin3306 v u w, circulantMin3306_eq_sdiff]
  let u' : {x : ZMod 3306 // x ≠ 0} := ⟨u.1 - v, sub_ne_zero.mpr u.2⟩
  let w' : {x : ZMod 3306 // x ≠ 0} := ⟨w.1 - v, sub_ne_zero.mpr w.2⟩
  have hpool : (w'.1 - u'.1).val ∈ circulantCapPool3306 := by
    have hdiff : w'.1 - u'.1 = w.1 - u.1 := by dsimp only [u', w']; ring
    exact mem_gap_pool (hdiff ▸ hgap)
  exact (dist_deleteVert_circulant_3306_sdiff_of_mem (by decide) u' w' hpool
    (ZMod.natCast_zmod_val (w'.1 - u'.1)).symm).1

/-- Any digraph on `ZMod 3306` containing `circulantDigraph 3306 circulantMin3306` is strongly
connected. -/
lemma isStronglyConnected_sandwich3306 {D : Digraph (ZMod 3306)}
    (hlo : circulantDigraph 3306 circulantMin3306 ≤ D) :
    D.IsStronglyConnected :=
  (isStronglyConnected_circulantDigraph 3306 circulantMin3306).mono hlo

/-- Deleting any vertex from a digraph containing `circulantDigraph 3306 circulantMin3306`
leaves a strongly connected digraph. -/
lemma isStronglyConnected_deleteVert_sandwich3306 {D : Digraph (ZMod 3306)}
    (hlo : circulantDigraph 3306 circulantMin3306 ≤ D) (v : ZMod 3306) :
    (deleteVert D v).IsStronglyConnected := by
  have hmin_bounds : ∀ k ∈ circulantMin3306, 1 ≤ k ∧ k ≤ 3304 := by decide
  have hsc_min : (deleteVert (circulantDigraph 3306 circulantMin3306) v).IsStronglyConnected :=
    isStronglyConnected_deleteVert_circulantDigraph (by omega) ⟨23, by decide⟩ hmin_bounds v
  exact hsc_min.mono fun a b h ↦ by
    rw [deleteVert_adj] at h ⊢
    exact hlo h

private lemma dist_sandwich3306_eq {D : Digraph (ZMod 3306)}
    (hlo : circulantDigraph 3306 circulantMin3306 ≤ D)
    (hhi : D ≤ circulantDigraph 3306 circulantMax3306)
    [DecidableRel D.Adj] (u w : ZMod 3306) :
    (D.dist u w : ℤ) =
      ((circulantDigraph 3306 circulantMin3306).dist u w : ℤ) -
        if D.Adj u w ∧ ¬ (circulantDigraph 3306 circulantMin3306).Adj u w then 1 else 0 := by
  have hscMin := isStronglyConnected_circulantDigraph 3306 circulantMin3306
  have hscD := isStronglyConnected_sandwich3306 hlo
  have hle_min : D.dist u w ≤ (circulantDigraph 3306 circulantMin3306).dist u w := by
    let φ : (circulantDigraph 3306 circulantMin3306).Hom D :=
      { toFun := id, map_rel' := fun h ↦ hlo h }
    have he := Digraph.Hom.edist_le φ u w
    rw [Digraph.dist_def, Digraph.dist_def]
    exact ENat.toNat_le_toNat he (hscMin.edist_ne_top u w)
  have hge_max : (circulantDigraph 3306 circulantMax3306).dist u w ≤ D.dist u w := by
    let φ : D.Hom (circulantDigraph 3306 circulantMax3306) :=
      { toFun := id, map_rel' := fun h ↦ hhi h }
    have he := Digraph.Hom.edist_le φ u w
    rw [Digraph.dist_def, Digraph.dist_def]
    exact ENat.toNat_le_toNat he (hscD.edist_ne_top u w)
  by_cases hadj : D.Adj u w ∧ ¬ (circulantDigraph 3306 circulantMin3306).Adj u w
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hadj h)]
    have hmax_adj := hhi hadj.1
    rw [circulantDigraph_adj_iff_sub] at hmax_adj
    have hmin_nadj := hadj.2
    rw [circulantDigraph_adj_iff_sub] at hmin_nadj
    have hgap : (w - u).val ∈ ({7, 9, 11} : Finset ℕ) := by
      rcases hmax_adj with hneg1 | ⟨k, hkMax, hk⟩
      · exact absurd (.inl hneg1) hmin_nadj
      · have hkn := mem_circulantMax3306_lt hkMax
        have hk_val : (w - u).val = k := by rw [hk, ZMod.val_natCast_of_lt hkn]
        by_cases hkMin : k ∈ circulantMin3306
        · exact absurd (.inr ⟨k, hkMin, hk⟩) hmin_nadj
        · rw [hk_val]; exact mem_circulantMax3306_sdiff_min hkMax hkMin
    have hmin2 := dist_circulantMinMax_gap_two u w hgap
    have hne : u ≠ w := by
      rintro rfl
      exact isOriented_circulantMax3306.isLoopless u (hhi hadj.1)
    have hD1 : D.dist u w = 1 := le_antisymm (hscD.dist_le_of_adj hadj.1) (hscD.dist_pos_of_ne hne)
    rw [hmin2, hD1]; norm_num
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hadj), sub_zero]
    by_cases hgap : (w - u).val ∈ ({7, 9, 11} : Finset ℕ)
    · have hmin2 := dist_circulantMinMax_gap_two u w hgap
      have hnD : ¬ D.Adj u w := fun hD ↦ hadj ⟨hD, fun hMin ↦ by
        rw [circulantDigraph_adj_iff_sub] at hMin
        rcases hMin with hneg1 | ⟨k, hkMin, hk⟩
        · have hv : (w - u).val = (-1 : ZMod 3306).val := congrArg ZMod.val hneg1
          have h3305 : (-1 : ZMod 3306).val = 3305 := by decide
          rw [h3305] at hv; exact ne_3305_of_mem_gap hgap hv
        · have hkn := mem_circulantMin3306_lt hkMin
          have hv : (w - u).val = k := by rw [hk, ZMod.val_natCast_of_lt hkn]
          rw [hv] at hgap; exact mem_circulantMin3306_not_mem_gap hkMin hgap⟩
      have hge2 : 2 ≤ D.dist u w := by
        by_contra hlt
        have hne : u ≠ w := fun heq ↦ by
          subst heq; rw [sub_self, ZMod.val_zero] at hgap; revert hgap; decide
        have hpos := hscD.dist_pos_of_ne hne
        have hd1 : D.dist u w = 1 := by omega
        exact hnD (hscD.dist_eq_one_iff.mp hd1).1
      have hd2 : D.dist u w = 2 := le_antisymm (hle_min.trans (le_of_eq hmin2)) hge2
      rw [hd2, hmin2]
    · have heq := dist_circulantMinMax_eq_off_gap u w hgap
      have hdeq : D.dist u w = (circulantDigraph 3306 circulantMin3306).dist u w := by omega
      rw [hdeq]

private lemma dist_deleteVert_sandwich3306_eq {D : Digraph (ZMod 3306)}
    (hlo : circulantDigraph 3306 circulantMin3306 ≤ D)
    (hhi : D ≤ circulantDigraph 3306 circulantMax3306)
    [DecidableRel D.Adj] (v : ZMod 3306) (u w : {x : ZMod 3306 // x ≠ v}) :
    ((deleteVert D v).dist u w : ℤ) =
      ((deleteVert (circulantDigraph 3306 circulantMin3306) v).dist u w : ℤ) -
        if D.Adj u.1 w.1 ∧ ¬ (circulantDigraph 3306 circulantMin3306).Adj u.1 w.1 then
          1 else 0 := by
  have hscMin := isStronglyConnected_deleteVert_sandwich3306 le_rfl v
  have hscD := isStronglyConnected_deleteVert_sandwich3306 hlo v
  have hle_min : (deleteVert D v).dist u w ≤
      (deleteVert (circulantDigraph 3306 circulantMin3306) v).dist u w := by
    let φ : (deleteVert (circulantDigraph 3306 circulantMin3306) v).Hom (deleteVert D v) :=
      { toFun := id
        map_rel' := fun h ↦ by rw [deleteVert_adj] at h ⊢; exact hlo h }
    have he := Digraph.Hom.edist_le φ u w
    rw [Digraph.dist_def, Digraph.dist_def]
    exact ENat.toNat_le_toNat he (hscMin.edist_ne_top u w)
  have hge_max : (deleteVert (circulantDigraph 3306 circulantMax3306) v).dist u w ≤
      (deleteVert D v).dist u w := by
    let φ : (deleteVert D v).Hom (deleteVert (circulantDigraph 3306 circulantMax3306) v) :=
      { toFun := id, map_rel' := fun h ↦ by rw [deleteVert_adj] at h ⊢; exact hhi h }
    have he := Digraph.Hom.edist_le φ u w
    rw [Digraph.dist_def, Digraph.dist_def]
    exact ENat.toNat_le_toNat he (hscD.edist_ne_top u w)
  by_cases hadj : D.Adj u.1 w.1 ∧ ¬ (circulantDigraph 3306 circulantMin3306).Adj u.1 w.1
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hadj h)]
    have hmax_adj := hhi hadj.1
    rw [circulantDigraph_adj_iff_sub] at hmax_adj
    have hmin_nadj := hadj.2
    rw [circulantDigraph_adj_iff_sub] at hmin_nadj
    have hgap : (w.1 - u.1).val ∈ ({7, 9, 11} : Finset ℕ) := by
      rcases hmax_adj with hneg1 | ⟨k, hkMax, hk⟩
      · exact absurd (.inl hneg1) hmin_nadj
      · have hkn := mem_circulantMax3306_lt hkMax
        have hk_val : (w.1 - u.1).val = k := by rw [hk, ZMod.val_natCast_of_lt hkn]
        by_cases hkMin : k ∈ circulantMin3306
        · exact absurd (.inr ⟨k, hkMin, hk⟩) hmin_nadj
        · rw [hk_val]; exact mem_circulantMax3306_sdiff_min hkMax hkMin
    have hmin2 := dist_deleteVert_circulantMinMax_gap_two v u w hgap
    have hne : u ≠ w := by
      rintro rfl
      exact isOriented_circulantMax3306.isLoopless u.1 (hhi hadj.1)
    have hD1 : (deleteVert D v).dist u w = 1 :=
      le_antisymm (hscD.dist_le_of_adj ((deleteVert_adj D v u w).mpr hadj.1))
        (hscD.dist_pos_of_ne hne)
    rw [hmin2, hD1]; norm_num
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hadj), sub_zero]
    by_cases hgap : (w.1 - u.1).val ∈ ({7, 9, 11} : Finset ℕ)
    · have hmin2 := dist_deleteVert_circulantMinMax_gap_two v u w hgap
      have hnD : ¬ (deleteVert D v).Adj u w := fun hD ↦
          hadj ⟨(deleteVert_adj D v u w).mp hD, fun hMin ↦ by
        rw [circulantDigraph_adj_iff_sub] at hMin
        rcases hMin with hneg1 | ⟨k, hkMin, hk⟩
        · have hv : (w.1 - u.1).val = (-1 : ZMod 3306).val := congrArg ZMod.val hneg1
          have h3305 : (-1 : ZMod 3306).val = 3305 := by decide
          rw [h3305] at hv; exact ne_3305_of_mem_gap hgap hv
        · have hkn := mem_circulantMin3306_lt hkMin
          have hv : (w.1 - u.1).val = k := by rw [hk, ZMod.val_natCast_of_lt hkn]
          rw [hv] at hgap; exact mem_circulantMin3306_not_mem_gap hkMin hgap⟩
      have hge2 : 2 ≤ (deleteVert D v).dist u w := by
        by_contra hlt
        have hne : u ≠ w := fun heq ↦ by
          have : u.1 = w.1 := congrArg Subtype.val heq
          rw [this, sub_self, ZMod.val_zero] at hgap; revert hgap; decide
        have hpos := hscD.dist_pos_of_ne hne
        have hd1 : (deleteVert D v).dist u w = 1 := by omega
        exact hnD (hscD.dist_eq_one_iff.mp hd1).1
      have hd2 : (deleteVert D v).dist u w = 2 := le_antisymm (hle_min.trans (le_of_eq hmin2)) hge2
      rw [hd2, hmin2]
    · have heq := dist_deleteVert_circulantMinMax_eq_off_gap v u w hgap
      have hdeq : (deleteVert D v).dist u w =
          (deleteVert (circulantDigraph 3306 circulantMin3306) v).dist u w := by omega
      rw [hdeq]

private lemma totalDist_sub_deleteVert_circulantMin3306 (v : ZMod 3306) :
    (totalDist (circulantDigraph 3306 circulantMin3306) : ℤ) -
      (totalDist (deleteVert (circulantDigraph 3306 circulantMin3306) v) : ℤ) = 2 := by
  rw [circulantMin3306_eq_sdiff]
  have h := totalDist_sub_deleteVert_3306_sdiff (T := circulantCapPool3306) (by decide) v
  have hcard : circulantCapPool3306.card = 6 := by decide
  rw [hcard] at h
  omega

/-- Number of extra outgoing arcs from `v` in `D` outside `circulantDigraph 3306 circulantMin3306`.
-/
def extraOutDeg3306 (D : Digraph (ZMod 3306)) [DecidableRel D.Adj] (v : ZMod 3306) : ℕ :=
  (Finset.univ.filter fun w : ZMod 3306 ↦
    D.Adj v w ∧ ¬ (circulantDigraph 3306 circulantMin3306).Adj v w).card

/-- Definitional unfolding of `extraOutDeg3306`. -/
lemma extraOutDeg3306_def (D : Digraph (ZMod 3306)) [DecidableRel D.Adj] (v : ZMod 3306) :
    extraOutDeg3306 D v = (Finset.univ.filter fun w : ZMod 3306 ↦
      D.Adj v w ∧ ¬ (circulantDigraph 3306 circulantMin3306).Adj v w).card := rfl

/-- Number of extra incoming arcs into `v` in `D` outside `circulantDigraph 3306 circulantMin3306`.
-/
def extraInDeg3306 (D : Digraph (ZMod 3306)) [DecidableRel D.Adj] (v : ZMod 3306) : ℕ :=
  (Finset.univ.filter fun u : ZMod 3306 ↦
    D.Adj u v ∧ ¬ (circulantDigraph 3306 circulantMin3306).Adj u v).card

/-- Definitional unfolding of `extraInDeg3306`. -/
lemma extraInDeg3306_def (D : Digraph (ZMod 3306)) [DecidableRel D.Adj] (v : ZMod 3306) :
    extraInDeg3306 D v = (Finset.univ.filter fun u : ZMod 3306 ↦
      D.Adj u v ∧ ¬ (circulantDigraph 3306 circulantMin3306).Adj u v).card := rfl

/-- **Universal order-3306 sandwich Wiener difference theorem**: for **any** digraph `D` on
`ZMod 3306` sandwiched between `circulantDigraph 3306 circulantMin3306` and
`circulantDigraph 3306 circulantMax3306`,
`W(D) - W(D \ v) = 2 - (extraOutDeg3306 D v + extraInDeg3306 D v)`. -/
theorem totalDist_sub_deleteVert_sandwich3306 {D : Digraph (ZMod 3306)}
    (hlo : circulantDigraph 3306 circulantMin3306 ≤ D)
    (hhi : D ≤ circulantDigraph 3306 circulantMax3306)
    [DecidableRel D.Adj] (v : ZMod 3306) :
    (totalDist D : ℤ) - (totalDist (deleteVert D v) : ℤ) =
      2 - ((extraOutDeg3306 D v : ℤ) + (extraInDeg3306 D v : ℤ)) := by
  let P : ZMod 3306 × ZMod 3306 → Prop := fun p ↦
    D.Adj p.1 p.2 ∧ ¬ (circulantDigraph 3306 circulantMin3306).Adj p.1 p.2
  have hP_irrefl : ∀ x : ZMod 3306, ¬ P (x, x) := fun x hx ↦
    isOriented_circulantMax3306.isLoopless x (hhi hx.1)
  let e : ZMod 3306 × ZMod 3306 → ℤ := fun p ↦ if P p then 1 else 0
  have hW_D : (totalDist D : ℤ) =
      (totalDist (circulantDigraph 3306 circulantMin3306) : ℤ) -
        ∑ p : ZMod 3306 × ZMod 3306, e p := by
    rw [totalDist_def, totalDist_def]
    push_cast
    calc ∑ p : ZMod 3306 × ZMod 3306, (D.dist p.1 p.2 : ℤ)
        = ∑ p : ZMod 3306 × ZMod 3306,
            (((circulantDigraph 3306 circulantMin3306).dist p.1 p.2 : ℤ) - e p) :=
          Finset.sum_congr rfl fun p _ ↦ dist_sandwich3306_eq hlo hhi p.1 p.2
      _ = (∑ p : ZMod 3306 × ZMod 3306,
            ((circulantDigraph 3306 circulantMin3306).dist p.1 p.2 : ℤ)) -
          ∑ p : ZMod 3306 × ZMod 3306, e p := by
          rw [Finset.sum_sub_distrib]
  have hW_del : (totalDist (deleteVert D v) : ℤ) =
      (totalDist (deleteVert (circulantDigraph 3306 circulantMin3306) v) : ℤ) -
        ∑ u : {x : ZMod 3306 // x ≠ v}, ∑ w : {x : ZMod 3306 // x ≠ v}, e (u.1, w.1) := by
    rw [totalDist_def, totalDist_def, Fintype.sum_prod_type, Fintype.sum_prod_type]
    push_cast
    calc ∑ u : {x : ZMod 3306 // x ≠ v}, ∑ w : {x : ZMod 3306 // x ≠ v},
            ((deleteVert D v).dist u w : ℤ)
        = ∑ u : {x : ZMod 3306 // x ≠ v}, ∑ w : {x : ZMod 3306 // x ≠ v},
            (((deleteVert (circulantDigraph 3306 circulantMin3306) v).dist u w : ℤ) -
              e (u.1, w.1)) :=
          Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦
            dist_deleteVert_sandwich3306_eq hlo hhi v u w
      _ = (∑ u : {x : ZMod 3306 // x ≠ v}, ∑ w : {x : ZMod 3306 // x ≠ v},
            ((deleteVert (circulantDigraph 3306 circulantMin3306) v).dist u w : ℤ)) -
          ∑ u : {x : ZMod 3306 // x ≠ v}, ∑ w : {x : ZMod 3306 // x ≠ v}, e (u.1, w.1) := by
          simp_rw [Finset.sum_sub_distrib]
  have hsplit_sum : (∑ p : ZMod 3306 × ZMod 3306, e p) -
      (∑ u : {x : ZMod 3306 // x ≠ v}, ∑ w : {x : ZMod 3306 // x ≠ v}, e (u.1, w.1)) =
      (extraOutDeg3306 D v : ℤ) + (extraInDeg3306 D v : ℤ) := by
    have hsum_all : (∑ p : ZMod 3306 × ZMod 3306, e p) =
        ∑ u : ZMod 3306, ∑ w : ZMod 3306, e (u, w) := Fintype.sum_prod_type _
    have hrow : ∀ u : ZMod 3306,
        (∑ w : ZMod 3306, e (u, w)) =
          e (u, v) + ∑ w : {x : ZMod 3306 // x ≠ v}, e (u, w.1) := fun u ↦ by
      rw [← Finset.add_sum_erase Finset.univ (fun w ↦ e (u, w)) (Finset.mem_univ v),
        Finset.sum_subtype (Finset.univ.erase v) (p := fun x ↦ x ≠ v)
          (fun _ ↦ by simp) (fun w ↦ e (u, w))]
    have hcol : (∑ u : ZMod 3306, ∑ w : {x : ZMod 3306 // x ≠ v}, e (u, w.1)) =
        (∑ w : {x : ZMod 3306 // x ≠ v}, e (v, w.1)) +
          ∑ u : {x : ZMod 3306 // x ≠ v}, ∑ w : {x : ZMod 3306 // x ≠ v}, e (u.1, w.1) := by
      rw [← Finset.add_sum_erase Finset.univ
        (fun u ↦ ∑ w : {x : ZMod 3306 // x ≠ v}, e (u, w.1)) (Finset.mem_univ v),
        Finset.sum_subtype (Finset.univ.erase v) (p := fun x ↦ x ≠ v)
          (fun _ ↦ by simp) (fun u ↦ ∑ w : {x : ZMod 3306 // x ≠ v}, e (u, w.1))]
    rw [hsum_all]
    have hsum_rows : (∑ u : ZMod 3306, ∑ w : ZMod 3306, e (u, w)) =
        (∑ u : ZMod 3306, e (u, v)) +
          ∑ u : ZMod 3306, ∑ w : {x : ZMod 3306 // x ≠ v}, e (u, w.1) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ ↦ hrow u
    rw [hsum_rows, hcol]
    have hout : (∑ w : {x : ZMod 3306 // x ≠ v}, e (v, w.1)) = (extraOutDeg3306 D v : ℤ) := by
      have he0 : e (v, v) = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h (hP_irrefl v)
      have hvw : (∑ w : ZMod 3306, e (v, w)) =
          e (v, v) + ∑ w : {x : ZMod 3306 // x ≠ v}, e (v, w.1) := hrow v
      rw [he0, zero_add] at hvw
      rw [← hvw]
      dsimp only [extraOutDeg3306, e, P]
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      rfl
    have hin : (∑ u : ZMod 3306, e (u, v)) = (extraInDeg3306 D v : ℤ) := by
      dsimp only [extraInDeg3306, e, P]
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      rfl
    rw [hout, hin]
    ring
  have hmin := totalDist_sub_deleteVert_circulantMin3306 v
  linarith

/-- Any order-`3306` sandwich digraph with `extraOutDeg3306 D v + extraInDeg3306 D v = 2` for all
`v : ZMod 3306` is an oriented Šoltés' digraph. -/
theorem isSoltesDigraph_of_sandwich3306_extra {D : Digraph (ZMod 3306)}
    (hlo : circulantDigraph 3306 circulantMin3306 ≤ D)
    (hhi : D ≤ circulantDigraph 3306 circulantMax3306)
    [DecidableRel D.Adj]
    (hbal : ∀ v : ZMod 3306, extraOutDeg3306 D v + extraInDeg3306 D v = 2) :
    IsSoltesDigraph D := by
  refine ⟨fun v h ↦ isOriented_circulantMax3306.isLoopless v (hhi h),
    isStronglyConnected_sandwich3306 hlo,
    isStronglyConnected_deleteVert_sandwich3306 hlo, fun v ↦ ?_⟩
  rw [totalDist_sub_deleteVert_sandwich3306 hlo hhi v,
    show (extraOutDeg3306 D v : ℤ) + (extraInDeg3306 D v : ℤ) = 2 by exact_mod_cast hbal v]
  ring

private lemma neg_one_step_two_paths_aux {D : Digraph (ZMod 3306)}
    (hhi : D ≤ circulantDigraph 3306 circulantMax3306) {z₁ v u : ZMod 3306}
    (hza : D.Adj v z₁) (hzb : D.Adj z₁ u) (hv2 : v = u + 2)
    (hnot : z₁ - v ≠ -1) : False := by
  have hstep_set : ∀ {a b : ZMod 3306}, D.Adj a b →
      (b - a = -1 ∨ (b - a).val ∈ circulantMax3306) := fun {a b} h ↦ by
    have hm := hhi h
    rw [circulantDigraph_adj_iff_sub] at hm
    rcases hm with heq | ⟨k, hk, heq⟩
    · exact .inl heq
    · have hkn := mem_circulantMax3306_lt hk
      rw [heq, ZMod.val_natCast_of_lt hkn]
      exact .inr hk
  have hM : (z₁ - v).val ∈ circulantMax3306 := (hstep_set hza).resolve_left hnot
  have hb1 := hstep_set hzb
  have hmax : (z₁ - v).val ≤ 23 := mem_circulantMax3306_le hM
  have ha_pos : 3 ≤ (z₁ - v + 1).val := by
    have hno0 : (z₁ - v + 1).val ≠ 0 := fun hz ↦ by
      have h0 : z₁ - v + 1 = 0 := ZMod.val_injective 3306 (hz.trans ZMod.val_zero.symm)
      have heq : z₁ - v = -1 := eq_neg_of_add_eq_zero_left h0
      exact hnot heq
    have heq1 : z₁ - v + 1 = (((z₁ - v).val + 1 : ℕ) : ZMod 3306) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
    have hv1 : (z₁ - v + 1).val = (z₁ - v).val + 1 := by
      rw [heq1, ZMod.val_natCast_of_lt (by omega)]
    have hno1 : (z₁ - v + 1).val ≠ 1 := fun h1 ↦
      mem_circulantMax3306_add_one_ne_one hM (hv1.symm.trans h1)
    have hno2 : (z₁ - v + 1).val ≠ 2 := fun h2 ↦
      mem_circulantMax3306_add_one_ne_two hM (hv1.symm.trans h2)
    omega
  have hsum_val : (z₁ - v + 1).val + (u - z₁ + 1).val < 3306 := by
    have e1 : z₁ - v + 1 = (((z₁ - v).val + 1 : ℕ) : ZMod 3306) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
    rw [e1, ZMod.val_natCast_of_lt (by omega)]
    rcases hb1 with heq | hbM
    · rw [heq]; simp; omega
    · have h2 := mem_circulantMax3306_le hbM
      have e2 : u - z₁ + 1 = (((u - z₁).val + 1 : ℕ) : ZMod 3306) := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
      rw [e2, ZMod.val_natCast_of_lt (by omega)]
      omega
  have hcast0 : (((z₁ - v + 1).val + (u - z₁ + 1).val : ℕ) : ZMod 3306) = 0 := by
    push_cast; simp only [ZMod.natCast_zmod_val]
    rw [hv2]; ring
  have hv0 := congrArg ZMod.val hcast0
  rw [ZMod.val_natCast_of_lt hsum_val, ZMod.val_zero] at hv0
  omega

private lemma neg_one_step_two_paths {D : Digraph (ZMod 3306)}
    (hlo : circulantDigraph 3306 circulantMin3306 ≤ D)
    (hhi : D ≤ circulantDigraph 3306 circulantMax3306) (u v : ZMod 3306) (hadj : D.Adj u v) :
    (v = u - 1 ↔ ∃ z₁ z₂ : ZMod 3306, z₁ ≠ z₂ ∧
      D.Adj v z₁ ∧ D.Adj z₁ u ∧ D.Adj v z₂ ∧ D.Adj z₂ u) := by
  constructor
  · rintro rfl
    refine ⟨u + 1, u - 2, fun h ↦ ?_, hlo ?_, hlo ?_, hlo ?_, hlo ?_⟩
    · have h3 : (3 : ZMod 3306) = 0 := calc
        (3 : ZMod 3306) = (u + 1) - (u - 2) := by ring
        _ = 0 := sub_eq_zero.mpr h
      have hdvd : 3306 ∣ 3 := (ZMod.natCast_eq_zero_iff 3 3306).mp h3
      exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
    · exact .inr ⟨2, by decide, by ring⟩
    · exact .inl (by ring)
    · exact .inl (by ring)
    · exact .inr ⟨2, by decide, by ring⟩
  · rintro ⟨z₁, z₂, hne, h1a, h1b, h2a, h2b⟩
    have hstep_set : ∀ {a b : ZMod 3306}, D.Adj a b →
        (b - a = -1 ∨ (b - a).val ∈ circulantMax3306) := fun {a b} h ↦ by
      have hm := hhi h
      rw [circulantDigraph_adj_iff_sub] at hm
      rcases hm with heq | ⟨k, hk, heq⟩
      · exact .inl heq
      · have hkn := mem_circulantMax3306_lt hk
        rw [heq, ZMod.val_natCast_of_lt hkn]
        exact .inr hk
    have htri_back : ∀ z : ZMod 3306, D.Adj v z → D.Adj z u → v = u - 1 ∨ v = u + 2 := by
      intro z hza hzb
      have ha := hstep_set hza
      have hb := hstep_set hzb
      have hc := hstep_set hadj
      have hc_val : ∀ d : ZMod 3306, d = -1 ∨ d.val ∈ circulantMax3306 →
          (d + 1).val ≤ 24 := fun d hd ↦ by
        rcases hd with rfl | hmem
        · simp
        · have hmax := mem_circulantMax3306_le hmem
          have heq : d + 1 = ((d.val + 1 : ℕ) : ZMod 3306) := by
            rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
          rw [heq, ZMod.val_natCast_of_lt (by omega)]
          omega
      have ha1 := hc_val (z - v) ha
      have hb1 := hc_val (u - z) hb
      have hc1 := hc_val (v - u) hc
      have hsum3 : (v - u + 1) + (z - v + 1) + (u - z + 1) = (3 : ZMod 3306) := by ring
      have hsum_val : (v - u + 1).val + (z - v + 1).val + (u - z + 1).val < 3306 := by omega
      have hcast_eq : (((v - u + 1).val + (z - v + 1).val + (u - z + 1).val : ℕ) : ZMod 3306) =
          ((3 : ℕ) : ZMod 3306) := by
        push_cast; simp only [ZMod.natCast_zmod_val]; exact hsum3
      have hval_sum3 := congrArg ZMod.val hcast_eq
      rw [ZMod.val_natCast_of_lt hsum_val, ZMod.val_natCast_of_lt (by omega : 3 < 3306)]
        at hval_sum3
      have hzero_case : ∀ d : ZMod 3306, (d + 1).val = 0 → d = -1 := fun d hz ↦
        eq_neg_of_add_eq_zero_left (ZMod.val_injective 3306 (hz.trans ZMod.val_zero.symm))
      have hnot1 : ∀ d : ZMod 3306, d.val ∈ circulantMax3306 → (d + 1).val ≠ 1 := fun d hd h1 ↦ by
        have hmax := mem_circulantMax3306_le hd
        have heq : d + 1 = ((d.val + 1 : ℕ) : ZMod 3306) := by
          rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
        rw [heq, ZMod.val_natCast_of_lt (by omega)] at h1
        exact mem_circulantMax3306_add_one_ne_one hd h1
      have hnot2 : ∀ d : ZMod 3306, d.val ∈ circulantMax3306 → (d + 1).val ≠ 2 := fun d hd h2 ↦ by
        have hmax := mem_circulantMax3306_le hd
        have heq : d + 1 = ((d.val + 1 : ℕ) : ZMod 3306) := by
          rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
        rw [heq, ZMod.val_natCast_of_lt (by omega)] at h2
        exact mem_circulantMax3306_add_one_ne_two hd h2
      have hval_eq3 : ∀ d : ZMod 3306, d.val ∈ circulantMax3306 → (d + 1).val = 3 →
          d = 2 := fun d hd h3 ↦ by
        have hmax := mem_circulantMax3306_le hd
        have heq : d + 1 = ((d.val + 1 : ℕ) : ZMod 3306) := by
          rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
        rw [heq, ZMod.val_natCast_of_lt (by omega)] at h3
        have hd2 := mem_circulantMax3306_add_one_eq_three h3
        exact ZMod.val_injective 3306
          (hd2.trans (ZMod.val_natCast_of_lt (by omega : 2 < 3306)).symm)
      have hc_eq : (v - u + 1).val = 0 ∨ (v - u + 1).val = 3 := by
        rcases hc with hcneg | hcM
        · left; rw [hcneg]; simp
        · have hno1 := hnot1 (v - u) hcM
          have hno2 := hnot2 (v - u) hcM
          have hno0 : (v - u + 1).val ≠ 0 := fun hz ↦ by
            have h := hzero_case (v - u) hz
            have hv : (v - u).val = (-1 : ZMod 3306).val := congrArg ZMod.val h
            have h3305 : (-1 : ZMod 3306).val = 3305 := by decide
            rw [h3305] at hv
            have hmax := mem_circulantMax3306_le hcM
            omega
          omega
      rcases hc_eq with hc0 | hc3
      · left
        have hneg : v - u = -1 := hzero_case (v - u) hc0
        calc v = (v - u) + u := by ring
          _ = -1 + u := by rw [hneg]
          _ = u - 1 := by ring
      · right
        have hvu2 : v - u = 2 := hval_eq3 (v - u) (hc.resolve_left fun h ↦ by
          have : (v - u + 1).val = 0 := by rw [h]; simp
          omega) hc3
        calc v = (v - u) + u := by ring
          _ = 2 + u := by rw [hvu2]
          _ = u + 2 := by ring
    rcases htri_back z₁ h1a h1b with hvu | hv2
    · exact hvu
    · rcases htri_back z₂ h2a h2b with hvu | _
      · exact hvu
      · have h1z : z₁ - v = -1 := by
          by_contra hnot
          exact neg_one_step_two_paths_aux hhi h1a h1b hv2 hnot
        have h2z : z₂ - v = -1 := by
          by_contra hnot
          exact neg_one_step_two_paths_aux hhi h2a h2b hv2 hnot
        exact absurd (calc z₁ = v + (z₁ - v) := by ring
          _ = v + (z₂ - v) := by rw [h1z, h2z]
          _ = z₂ := by ring) hne

/-- **Universal automorphism rigidity for order-3306 sandwich digraphs**:
for any digraph `D` with `circulantDigraph 3306 circulantMin3306 ≤ D ≤ circulantDigraph 3306
circulantMax3306`, every automorphism `φ : D.Iso D` is an additive translation `u ↦ φ 0 + u`. -/
theorem iso_eq_add_const_of_sandwich3306 {D : Digraph (ZMod 3306)}
    (hlo : circulantDigraph 3306 circulantMin3306 ≤ D)
    (hhi : D ≤ circulantDigraph 3306 circulantMax3306)
    (φ : D.Iso D) (u : ZMod 3306) : φ u = φ 0 + u := by
  have hsub_one : ∀ x : ZMod 3306, φ (x - 1) = φ x - 1 := fun x ↦ by
    have hadj : D.Adj x (x - 1) := hlo (.inl rfl)
    have hadj' : D.Adj (φ x) (φ (x - 1)) := (φ.map_rel_iff).mpr hadj
    obtain ⟨z₁, z₂, hne, h1a, h1b, h2a, h2b⟩ :=
      (neg_one_step_two_paths hlo hhi x (x - 1) hadj).mp rfl
    exact (neg_one_step_two_paths hlo hhi (φ x) (φ (x - 1)) hadj').mpr
      ⟨φ z₁, φ z₂, fun h ↦ hne (φ.injective h),
        (φ.map_rel_iff).mpr h1a, (φ.map_rel_iff).mpr h1b,
        (φ.map_rel_iff).mpr h2a, (φ.map_rel_iff).mpr h2b⟩
  have hadd_one : ∀ x : ZMod 3306, φ (x + 1) = φ x + 1 := fun x ↦ by
    have h := hsub_one (x + 1)
    rw [add_sub_cancel_right] at h
    calc φ (x + 1) = (φ (x + 1) - 1) + 1 := by ring
      _ = φ x + 1 := by rw [← h]
  have hnat : ∀ k : ℕ, φ (k : ZMod 3306) = φ 0 + (k : ZMod 3306) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      push_cast
      rw [← add_assoc, hadd_one, ih]
  have hval := hnat u.val
  rwa [ZMod.natCast_zmod_val] at hval

end SandwichFormulaAndRigidity3306

end Papers.arxiv_2501_00102
