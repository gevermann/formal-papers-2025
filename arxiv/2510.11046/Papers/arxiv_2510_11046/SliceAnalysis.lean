module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaxia Guan, Xian'an Jin, Weiling Yang, "A
   recursive definition for the polymatroid Tutte polynomial", arXiv:2510.11046,
   https://arxiv.org/abs/2510.11046. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_11046.Defs

/-!
# Coordinate Bounds and Slice Characterizations for Two-Step Recursions

Coordinate interval bounds and structural slice identities from Section 2 of Guan, Jin, and Yang,
*A recursive definition for the polymatroid Tutte polynomial* (`arXiv:2510.11046`):

- Coordinate extrema `minCoord` and `maxCoord` of single-element deletions, contractions, and
  projected slices `P.eraseSlice ht hj`.
- Degeneracy propagation in Case 1 (`|T_t| = |T_s| = 1`) and Case 2 (`|T_t| = 1`, `|T_s| ≥ 2`),
  including Claim 1 (`(\widehat{P}^s_i) \setminus t = (\widehat{P \setminus t})^s_i`).
- Boundary coordinate formulas (`\alpha^{t \alpha_t}_s`, `\beta^{t \alpha_t}_s`,
  `\alpha^{t \beta_t}_s`, `\beta^{t \beta_t}_s`), Claim 2 and Claim 3 characterizing when
  `|T^{tj}_s| = 1` or `|T^{si}_t| = 1`, and Subcase (3-2-1) identifications.

## Main declarations

- `Papers.arxiv_2510_11046.delete_singleton_minCoord`,
  `Papers.arxiv_2510_11046.delete_singleton_maxCoord`,
  `Papers.arxiv_2510_11046.contract_singleton_minCoord`,
  `Papers.arxiv_2510_11046.contract_singleton_maxCoord`: minor coordinate extrema.
- `Papers.arxiv_2510_11046.maxCoord_delete_eq_minCoord_of_deg`: Case 1 degeneracy preservation.
- `Papers.arxiv_2510_11046.coordRange_delete_eq_of_deg`,
  `Papers.arxiv_2510_11046.eraseSlice_maxCoord_eq_minCoord_of_deg`,
  `Papers.arxiv_2510_11046.eraseSlice_delete_comm`: Case 2 and Claim 1.
- `Papers.arxiv_2510_11046.eraseSlice_minCoord_other`,
  `Papers.arxiv_2510_11046.eraseSlice_maxCoord_other`: coordinate extrema of projected slices.
- `Papers.arxiv_2510_11046.eraseSlice_maxCoord_eq_minCoord_iff`,
  `Papers.arxiv_2510_11046.card_coordRange_eraseSlice_eq_one_iff`: Claim 2 / Claim 3
  characterization of degenerate slice intervals.

## Source correspondence

In `arXiv:2510.11046` (`arXiv:2510.11046`,
`An_independent_recursive_definition_of_the_polymatroid_Tutte_polynomial.tex`):
- Section 2, Case 1: `maxCoord_delete_eq_minCoord_of_deg`.
- Section 2, Case 2 & Claim 1: `coordRange_delete_eq_of_deg`,
  `eraseSlice_maxCoord_eq_minCoord_of_deg`, `eraseSlice_delete_comm`.
- Section 2, Case 3 & Claims 2–3: `eraseSlice_minCoord_other`, `eraseSlice_maxCoord_other`,
  `eraseSlice_maxCoord_eq_minCoord_iff`, `card_coordRange_eraseSlice_eq_one_iff`,
  `subcase_3_2_1_props`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_11046

open scoped BigOperators

section SubmodHelpers
variable {α : Type*}

private lemma submod_four_ineqs [DecidableEq α] (P : BasePolymatroid α) {s t : α}
    (hst : s ≠ t) (hs : s ∈ P.E) (ht : t ∈ P.E) :
    P.rk {s, t} ≤ P.rk {s} + P.rk {t} ∧
      P.rk P.E + P.rk (P.E \ {s, t}) ≤ P.rk (P.E \ {s}) + P.rk (P.E \ {t}) ∧
      P.rk P.E + P.rk {t} ≤ P.rk (P.E \ {s}) + P.rk {s, t} ∧
      P.rk (P.E \ {t}) ≤ P.rk (P.E \ {s, t}) + P.rk {s} := by
  have h1 : P.rk {s, t} ≤ P.rk {s} + P.rk {t} := by
    have h := P.rk_submod {s} {t}
    have hInt : ({s} : Finset α) ∩ {t} = ∅ := Finset.disjoint_iff_inter_eq_empty.mp
      (Finset.disjoint_singleton.mpr hst)
    have hU : ({s} : Finset α) ∪ {t} = {s, t} := by ext x; simp
    rw [hInt, P.rk_empty, zero_add, hU] at h
    exact h
  have h2 : P.rk P.E + P.rk (P.E \ {s, t}) ≤ P.rk (P.E \ {s}) + P.rk (P.E \ {t}) := by
    have h := P.rk_submod (P.E \ {s}) (P.E \ {t})
    have hInt : (P.E \ {s}) ∩ (P.E \ {t}) = P.E \ {s, t} := by
      ext x; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      tauto
    have hU : (P.E \ {s}) ∪ (P.E \ {t}) = P.E := by
      ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · rintro (⟨hxE, _⟩ | ⟨hxE, _⟩) <;> exact hxE
      · intro hxE
        by_cases hxs : x = s
        · exact Or.inr ⟨hxE, hxs ▸ hst⟩
        · exact Or.inl ⟨hxE, hxs⟩
    rw [hInt, hU] at h
    omega
  have h3 : P.rk P.E + P.rk {t} ≤ P.rk (P.E \ {s}) + P.rk {s, t} := by
    have h := P.rk_submod (P.E \ {s}) {s, t}
    have hInt : (P.E \ {s}) ∩ ({s, t} : Finset α) = {t} := by
      ext x; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨_, hxs⟩, rfl | rfl⟩
        · exact (hxs rfl).elim
        · rfl
      · rintro rfl
        exact ⟨⟨ht, hst.symm⟩, Or.inr rfl⟩
    have hU : (P.E \ {s}) ∪ ({s, t} : Finset α) = P.E := by
      ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (⟨hxE, _⟩ | (rfl | rfl))
        · exact hxE
        · exact hs
        · exact ht
      · intro hxE
        by_cases hxs : x = s
        · exact Or.inr (Or.inl hxs)
        · exact Or.inl ⟨hxE, hxs⟩
    rw [hInt, hU] at h
    omega
  have h4 : P.rk (P.E \ {t}) ≤ P.rk (P.E \ {s, t}) + P.rk {s} := by
    have h := P.rk_submod (P.E \ {s, t}) {s}
    have hInt : (P.E \ {s, t}) ∩ {s} = ∅ := by ext x; simp
    have hU : (P.E \ {s, t}) ∪ {s} = P.E \ {t} := by
      ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (⟨hxE, hnot⟩ | rfl)
        · exact ⟨hxE, fun hxt ↦ hnot (Or.inr hxt)⟩
        · exact ⟨hs, hst⟩
      · rintro ⟨hxE, hxt⟩
        by_cases hxs : x = s
        · exact Or.inr hxs
        · exact Or.inl ⟨hxE, not_or.mpr ⟨hxs, hxt⟩⟩
    rw [hInt, P.rk_empty, zero_add, hU] at h
    exact h
  exact ⟨h1, h2, h3, h4⟩

end SubmodHelpers

section MinorCoords
variable {α : Type*}

/-- Lower coordinate bound of `P \ {t}` at `s ≠ t`:
`(P \ {t}).minCoord s = P.rk (P.E \ {t}) - P.rk (P.E \ {s, t})`. -/
theorem delete_singleton_minCoord [DecidableEq α] (P : BasePolymatroid α) {s t : α} :
    (P.delete {t}).minCoord s = P.rk (P.E \ {t}) - P.rk (P.E \ {s, t}) := by
  rw [BasePolymatroid.minCoord_eq, BasePolymatroid.delete_E, BasePolymatroid.delete_rk,
    BasePolymatroid.delete_rk, Finset.sdiff_idem]
  congr 2
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- Upper coordinate bound of `P \ {t}` at `s ≠ t`: `(P \ {t}).maxCoord s = P.maxCoord s`. -/
theorem delete_singleton_maxCoord (P : BasePolymatroid α) {s t : α} (hst : s ≠ t) :
    (P.delete {t}).maxCoord s = P.maxCoord s := by
  classical
  rw [BasePolymatroid.maxCoord_def, BasePolymatroid.maxCoord_def, BasePolymatroid.delete_rk]
  congr 1
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_singleton, and_iff_left_iff_imp]
  rintro rfl
  exact hst

/-- Lower coordinate bound of `P / {t}` at `s ≠ t`: `(P / {t}).minCoord s = P.minCoord s`. -/
theorem contract_singleton_minCoord (P : BasePolymatroid α) {s t : α} (hst : s ≠ t)
    (ht : t ∈ P.E) :
    (P.contract {t}).minCoord s = P.minCoord s := by
  classical
  rw [BasePolymatroid.minCoord_eq, BasePolymatroid.minCoord_eq, BasePolymatroid.contract_E,
    BasePolymatroid.contract_rk, BasePolymatroid.contract_rk]
  have h1 : (P.E \ {t}) ∪ {t} = P.E :=
    Finset.sdiff_union_of_subset (Finset.singleton_subset_iff.mpr ht)
  have h2 : ((P.E \ {t}).erase s) ∪ {t} = P.E.erase s := by
    ext x
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro (⟨hxs, hxE, _⟩ | rfl)
      · exact ⟨hxs, hxE⟩
      · exact ⟨hst.symm, ht⟩
    · rintro ⟨hxs, hxE⟩
      by_cases hxt : x = t
      · exact Or.inr hxt
      · exact Or.inl ⟨hxs, hxE, hxt⟩
  rw [h1, h2]
  omega

/-- Upper coordinate bound of `P / {t}` at `s ≠ t`:
`(P / {t}).maxCoord s = P.rk {s, t} - P.rk {t}`. -/
theorem contract_singleton_maxCoord [DecidableEq α] (P : BasePolymatroid α) (s t : α) :
    (P.contract {t}).maxCoord s = P.rk {s, t} - P.rk {t} := by
  rw [BasePolymatroid.maxCoord_def, BasePolymatroid.contract_rk]
  rfl

/-- Projected coordinate slices commute with disjoint single-element deletions:
`(\widehat{P}^s_i) \setminus \{t\} = (\widehat{P \setminus \{t\}})^s_i`. -/
theorem eraseSlice_delete_comm (P : BasePolymatroid α) {s t : α}
    (hsD : s ∈ (P.delete {t}).E) (hs : s ∈ P.E) {i : ℤ}
    (hiD : i ∈ (P.delete {t}).coordRange s) (hiP : i ∈ P.coordRange s) :
    (P.eraseSlice hs hiP).delete {t} = (P.delete {t}).eraseSlice hsD hiD :=
  (P.slice_delete_singleton hsD hs hiD hiP).symm

end MinorCoords

section Case1AndCase2
variable {α : Type*}

private lemma rk_sdiff_singleton_eq_of_deg [DecidableEq α] {P : BasePolymatroid α} {s t : α}
    (hst : s ≠ t) (hs : s ∈ P.E) (ht : t ∈ P.E) (hdeg : P.maxCoord t = P.minCoord t) :
    P.rk (P.E \ {s}) = P.rk (P.E \ {s, t}) + P.rk {t} := by
  obtain ⟨_, h2, _, _⟩ := submod_four_ineqs P hst hs ht
  obtain ⟨_, _, _, h4_sw⟩ := submod_four_ineqs P hst.symm ht hs
  rw [Finset.pair_comm] at h4_sw
  rw [BasePolymatroid.maxCoord_def, BasePolymatroid.minCoord_eq,
    ← Finset.sdiff_singleton_eq_erase] at hdeg
  omega

private lemma rk_pair_eq_of_deg [DecidableEq α] {P : BasePolymatroid α} {s t : α}
    (hst : s ≠ t) (hs : s ∈ P.E) (ht : t ∈ P.E) (hdeg : P.maxCoord t = P.minCoord t) :
    P.rk {s, t} = P.rk {s} + P.rk {t} := by
  obtain ⟨h1, _, _, _⟩ := submod_four_ineqs P hst hs ht
  obtain ⟨_, _, h3_sw, _⟩ := submod_four_ineqs P hst.symm ht hs
  rw [Finset.pair_comm] at h3_sw
  rw [BasePolymatroid.maxCoord_def, BasePolymatroid.minCoord_eq,
    ← Finset.sdiff_singleton_eq_erase] at hdeg
  omega

/-- **Case 1**: If `|T_t| = |T_s| = 1` for distinct `s, t ∈ P.E`, then `|T^t_s| = 1` in
`P \ {t}`. -/
theorem maxCoord_delete_eq_minCoord_of_deg {P : BasePolymatroid α} {s t : α}
    (hst : s ≠ t) (hs : s ∈ P.E) (ht : t ∈ P.E)
    (hdegt : P.maxCoord t = P.minCoord t) (hdegs : P.maxCoord s = P.minCoord s) :
    (P.delete {t}).maxCoord s = (P.delete {t}).minCoord s := by
  classical
  have hst_rk := rk_sdiff_singleton_eq_of_deg hst hs ht hdegt
  have ht_rk : P.rk P.E = P.rk (P.E \ {t}) + P.rk {t} := by
    rw [BasePolymatroid.maxCoord_def, BasePolymatroid.minCoord_eq,
      ← Finset.sdiff_singleton_eq_erase] at hdegt
    omega
  rw [delete_singleton_maxCoord P hst, delete_singleton_minCoord P, hdegs,
    BasePolymatroid.minCoord_eq, ← Finset.sdiff_singleton_eq_erase]
  omega

/-- **Case 2 coordinate range preservation**: If `|T_t| = 1` for distinct `s, t ∈ P.E`, then
`(P \ {t}).minCoord s = P.minCoord s`, `(P \ {t}).maxCoord s = P.maxCoord s`, and
`(P \ {t}).coordRange s = P.coordRange s`. -/
theorem coordRange_delete_eq_of_deg {P : BasePolymatroid α} {s t : α}
    (hst : s ≠ t) (hs : s ∈ P.E) (ht : t ∈ P.E) (hdegt : P.maxCoord t = P.minCoord t) :
    (P.delete {t}).minCoord s = P.minCoord s ∧
      (P.delete {t}).maxCoord s = P.maxCoord s ∧
      (P.delete {t}).coordRange s = P.coordRange s := by
  classical
  have hst_rk := rk_sdiff_singleton_eq_of_deg hst hs ht hdegt
  have ht_rk : P.rk P.E = P.rk (P.E \ {t}) + P.rk {t} := by
    rw [BasePolymatroid.maxCoord_def, BasePolymatroid.minCoord_eq,
      ← Finset.sdiff_singleton_eq_erase] at hdegt
    omega
  have hmin : (P.delete {t}).minCoord s = P.minCoord s := by
    rw [delete_singleton_minCoord P, BasePolymatroid.minCoord_eq,
      ← Finset.sdiff_singleton_eq_erase]
    omega
  have hmax : (P.delete {t}).maxCoord s = P.maxCoord s := delete_singleton_maxCoord P hst
  exact ⟨hmin, hmax, by rw [BasePolymatroid.coordRange_def, BasePolymatroid.coordRange_def,
    hmin, hmax]⟩

/-- **Case 2 slice degeneracy**: If `|T_t| = 1` for distinct `s, t ∈ P.E`, then for every
`i ∈ P.coordRange s`, `|T^{si}_t| = 1` in `\widehat{P}^s_i`. -/
theorem eraseSlice_maxCoord_eq_minCoord_of_deg {P : BasePolymatroid α} {s t : α}
    (hst : s ≠ t) (hs : s ∈ P.E) (ht : t ∈ P.E) (hdegt : P.maxCoord t = P.minCoord t)
    {i : ℤ} (hi : i ∈ P.coordRange s) :
    (P.eraseSlice hs hi).maxCoord t = (P.eraseSlice hs hi).minCoord t := by
  classical
  obtain ⟨_, _, _, h4⟩ := submod_four_ineqs P hst hs ht
  have hst_rk := rk_sdiff_singleton_eq_of_deg hst hs ht hdegt
  have hpair := rk_pair_eq_of_deg hst hs ht hdegt
  have ht_rk : P.rk P.E = P.rk (P.E \ {t}) + P.rk {t} := by
    rw [BasePolymatroid.maxCoord_def, BasePolymatroid.minCoord_eq,
      ← Finset.sdiff_singleton_eq_erase] at hdegt
    omega
  have hi_bounds := BasePolymatroid.mem_coordRange_iff.mp hi
  rw [BasePolymatroid.maxCoord_def, BasePolymatroid.minCoord_eq,
    ← Finset.sdiff_singleton_eq_erase] at hi_bounds
  have hmax_s : (P.eraseSlice hs hi).maxCoord t = P.rk {t} := by
    rw [BasePolymatroid.maxCoord_def, eraseSlice_rank_formula P hs hi
      (by simp [ht, hst.symm]), Finset.singleton_union, Finset.pair_comm]
    omega
  have hmin_s : (P.eraseSlice hs hi).minCoord t = P.rk {t} := by
    rw [BasePolymatroid.minCoord_eq, ← Finset.sdiff_singleton_eq_erase,
      BasePolymatroid.eraseSlice_E, ← Finset.sdiff_singleton_eq_erase]
    rw [eraseSlice_rank_formula P hs hi Finset.Subset.rfl,
      eraseSlice_rank_formula P hs hi Finset.sdiff_subset]
    have hu1 : (P.E \ {s}) ∪ {s} = P.E :=
      Finset.sdiff_union_of_subset (Finset.singleton_subset_iff.mpr hs)
    have hu2 : ((P.E \ {s}) \ {t}) ∪ {s} = P.E \ {t} := by
      ext x
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · rintro (⟨⟨hxE, _⟩, hxt⟩ | rfl)
        · exact ⟨hxE, hxt⟩
        · exact ⟨hs, hst⟩
      · rintro ⟨hxE, hxt⟩
        by_cases hxs : x = s
        · exact Or.inr hxs
        · exact Or.inl ⟨⟨hxE, hxs⟩, hxt⟩
    have hsdiff : (P.E \ {s}) \ {t} = P.E \ {s, t} := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert]; tauto
    rw [hu1, hu2, hsdiff]
    omega
  rw [hmax_s, hmin_s]

end Case1AndCase2

section Case3CoordsAndClaims
variable {α : Type*}

/-- Upper coordinate bound `\beta^{tj}_s` of `\widehat{P}^t_j` at `s ≠ t`:
`(\widehat{P}^t_j).maxCoord s = min (P.maxCoord s) (P.rk {s, t} - j)`. -/
theorem eraseSlice_maxCoord_other [DecidableEq α] (P : BasePolymatroid α) {s t : α}
    (hst : s ≠ t) (hs : s ∈ P.E) (ht : t ∈ P.E) {j : ℤ} (hj : j ∈ P.coordRange t) :
    (P.eraseSlice ht hj).maxCoord s = min (P.maxCoord s) (P.rk {s, t} - j) := by
  rw [BasePolymatroid.maxCoord_def, BasePolymatroid.maxCoord_def,
    eraseSlice_rank_formula P ht hj (by simp [hs, hst])]
  rfl

/-- Lower coordinate bound `\alpha^{tj}_s` of `\widehat{P}^t_j` at `s ≠ t`:
`(\widehat{P}^t_j).minCoord s = max (P.rk P.E - P.rk (P.E \ {s, t}) - j) (P.minCoord s)`. -/
theorem eraseSlice_minCoord_other [DecidableEq α] (P : BasePolymatroid α) {s t : α}
    (hst : s ≠ t) (ht : t ∈ P.E) {j : ℤ} (hj : j ∈ P.coordRange t) :
    (P.eraseSlice ht hj).minCoord s =
      max (P.rk P.E - P.rk (P.E \ {s, t}) - j) (P.minCoord s) := by
  have hj_bounds := BasePolymatroid.mem_coordRange_iff.mp hj
  rw [BasePolymatroid.minCoord_eq, ← Finset.sdiff_singleton_eq_erase] at hj_bounds
  rw [BasePolymatroid.minCoord_eq, BasePolymatroid.minCoord_eq,
    ← Finset.sdiff_singleton_eq_erase, ← Finset.sdiff_singleton_eq_erase,
    BasePolymatroid.eraseSlice_E, ← Finset.sdiff_singleton_eq_erase]
  rw [eraseSlice_rank_formula P ht hj Finset.Subset.rfl,
    eraseSlice_rank_formula P ht hj Finset.sdiff_subset]
  have hu1 : (P.E \ {t}) ∪ {t} = P.E :=
    Finset.sdiff_union_of_subset (Finset.singleton_subset_iff.mpr ht)
  have hu2 : ((P.E \ {t}) \ {s}) ∪ {t} = P.E \ {s} := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro (⟨⟨hxE, _⟩, hxs⟩ | rfl)
      · exact ⟨hxE, hxs⟩
      · exact ⟨ht, hst.symm⟩
    · rintro ⟨hxE, hxs⟩
      by_cases hxt : x = t
      · exact Or.inr hxt
      · exact Or.inl ⟨⟨hxE, hxt⟩, hxs⟩
  have hsdiff : (P.E \ {t}) \ {s} = P.E \ {s, t} := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert]
    tauto
  rw [hu1, hu2, hsdiff]
  omega

/-- Boundary formulas at `j = \alpha_t` and `j = \beta_t` for `(\widehat{P}^t_j)` at `s ≠ t`. -/
theorem eraseSlice_endpoint_coords [DecidableEq α] (P : BasePolymatroid α) {s t : α}
    (hst : s ≠ t) (ht : t ∈ P.E) :
    (P.eraseSlice ht (P.minCoord_mem_coordRange ht)).minCoord s =
        P.rk (P.E \ {t}) - P.rk (P.E \ {s, t}) ∧
      (P.eraseSlice ht (P.minCoord_mem_coordRange ht)).maxCoord s = P.maxCoord s ∧
      (P.eraseSlice ht (P.maxCoord_mem_coordRange ht)).minCoord s = P.minCoord s ∧
      (P.eraseSlice ht (P.maxCoord_mem_coordRange ht)).maxCoord s =
        P.rk {s, t} - P.rk {t} := by
  rw [P.eraseSlice_minCoord_eq_delete ht, P.eraseSlice_maxCoord_eq_contract ht]
  exact ⟨delete_singleton_minCoord P, delete_singleton_maxCoord P hst,
    contract_singleton_minCoord P hst ht, contract_singleton_maxCoord P s t⟩

/-- **Claims 2 and 3**: Assuming `|T_s| ≥ 2` and `s ≠ t`, the projected slice `\widehat{P}^t_j`
(`j ∈ T_t`) satisfies `|T^{tj}_s| = 1` if and only if one of the three structural equalities holds:
(i) `f(E \ {s}) + f({s, t}) = f(E) + f({t})` and `j = \beta_t`,
(ii) `f({s, t}) + f(E \ {s, t}) = f(E)` (for arbitrary `j ∈ T_t`), or
(iii) `f(E \ {s, t}) + f({s}) = f(E \ {t})` and `j = \alpha_t`. -/
theorem eraseSlice_maxCoord_eq_minCoord_iff [DecidableEq α] (P : BasePolymatroid α) {s t : α}
    (hst : s ≠ t) (hs : s ∈ P.E) (ht : t ∈ P.E)
    (hs2 : P.minCoord s < P.maxCoord s) {j : ℤ} (hj : j ∈ P.coordRange t) :
    (P.eraseSlice ht hj).maxCoord s = (P.eraseSlice ht hj).minCoord s ↔
      (P.rk (P.E \ {s}) + P.rk {s, t} = P.rk P.E + P.rk {t} ∧ j = P.maxCoord t) ∨
        (P.rk {s, t} + P.rk (P.E \ {s, t}) = P.rk P.E) ∨
        (P.rk (P.E \ {s, t}) + P.rk {s} = P.rk (P.E \ {t}) ∧ j = P.minCoord t) := by
  have hj_bounds := BasePolymatroid.mem_coordRange_iff.mp hj
  rw [BasePolymatroid.minCoord_eq, ← Finset.sdiff_singleton_eq_erase] at hj_bounds
  rw [eraseSlice_maxCoord_other P hst hs ht hj, eraseSlice_minCoord_other P hst ht hj]
  obtain ⟨hsub_st, hsub_compl, hsub_cross1, hsub_cross2⟩ := submod_four_ineqs P hst hs ht
  obtain ⟨_, _, hsub_cross1_sw, hsub_cross2_sw⟩ := submod_four_ineqs P hst.symm ht hs
  rw [Finset.pair_comm t s] at hsub_cross1_sw hsub_cross2_sw
  have hmax_s : P.maxCoord s = P.rk {s} := rfl
  have hmin_s : P.minCoord s = P.rk P.E - P.rk (P.E \ {s}) := by
    rw [BasePolymatroid.minCoord_eq, ← Finset.sdiff_singleton_eq_erase]
  have hmax_t : P.maxCoord t = P.rk {t} := rfl
  have hmin_t : P.minCoord t = P.rk P.E - P.rk (P.E \ {t}) := by
    rw [BasePolymatroid.minCoord_eq, ← Finset.sdiff_singleton_eq_erase]
  simp only [min_def, max_def]
  split_ifs <;> omega

/-- **Claims 2 and 3 (cardinality form)**: under `|T_s| ≥ 2` and `s ≠ t`, the projected slice
`\widehat{P}^t_j` (`j ∈ T_t`) satisfies `|T^{tj}_s| = 1` if and only if one of the three
structural equalities (i)–(iii) holds. -/
theorem card_coordRange_eraseSlice_eq_one_iff [DecidableEq α] (P : BasePolymatroid α) {s t : α}
    (hst : s ≠ t) (hs : s ∈ P.E) (ht : t ∈ P.E)
    (hs2 : 2 ≤ (P.coordRange s).card) {j : ℤ} (hj : j ∈ P.coordRange t) :
    ((P.eraseSlice ht hj).coordRange s).card = 1 ↔
      (P.rk (P.E \ {s}) + P.rk {s, t} = P.rk P.E + P.rk {t} ∧ j = P.maxCoord t) ∨
        (P.rk {s, t} + P.rk (P.E \ {s, t}) = P.rk P.E) ∨
        (P.rk (P.E \ {s, t}) + P.rk {s} = P.rk (P.E \ {t}) ∧ j = P.minCoord t) := by
  have hs_er : s ∈ (P.eraseSlice ht hj).E := by simp [BasePolymatroid.eraseSlice_E, hs, hst]
  rw [card_coordRange_eq_one_iff hs_er]
  exact eraseSlice_maxCoord_eq_minCoord_iff P hst hs ht ((two_le_card_coordRange_iff hs).mp hs2) hj

/-- **Subcase (3-2-1) consequences**: When `f({s, t}) + f(E \ {s, t}) = f(E)` for distinct
`s, t ∈ P.E`, we have `|T_t| = |T_s|` (i.e. `\beta_t - \alpha_t = \beta_s - \alpha_s`), and for
every `j ∈ T_t`, `(\widehat{P}^t_j) \setminus \{s\} = (P \setminus \{t\}) \setminus \{s\}`. -/
theorem subcase_3_2_1_props [DecidableEq α] (P : BasePolymatroid α) {s t : α}
    (hst : s ≠ t) (hs : s ∈ P.E) (ht : t ∈ P.E)
    (h321 : P.rk {s, t} + P.rk (P.E \ {s, t}) = P.rk P.E) :
    P.maxCoord t - P.minCoord t = P.maxCoord s - P.minCoord s ∧
      ∀ {j : ℤ} (hj : j ∈ P.coordRange t),
        (P.eraseSlice ht hj).delete {s} = (P.delete {t}).delete {s} := by
  obtain ⟨hsub1, hsub2, hsub3, hsub4⟩ := submod_four_ineqs P hst hs ht
  obtain ⟨_, _, hsub3_sw, hsub4_sw⟩ := submod_four_ineqs P hst.symm ht hs
  have hpc : ({t, s} : Finset α) = {s, t} := Finset.pair_comm t s
  rw [hpc] at hsub3_sw hsub4_sw
  have hj_le : ∀ {j : ℤ}, j ∈ P.coordRange t →
      j ≤ P.rk (P.E \ {s}) - P.rk (P.E \ {s, t}) := by
    intro j hj
    have hjb := BasePolymatroid.mem_coordRange_iff.mp hj
    have hmax_t : P.maxCoord t = P.rk {t} := rfl
    omega
  refine ⟨?_, fun {j} hj ↦ ?_⟩
  · have hmax_t : P.maxCoord t = P.rk {t} := rfl
    have hmax_s : P.maxCoord s = P.rk {s} := rfl
    have hmin_t : P.minCoord t = P.rk P.E - P.rk (P.E \ {t}) := by
      rw [BasePolymatroid.minCoord_eq, ← Finset.sdiff_singleton_eq_erase]
    have hmin_s : P.minCoord s = P.rk P.E - P.rk (P.E \ {s}) := by
      rw [BasePolymatroid.minCoord_eq, ← Finset.sdiff_singleton_eq_erase]
    omega
  · have hj_hi := hj_le hj
    refine BasePolymatroid.ext ?_ fun I hI ↦ ?_
    · rw [BasePolymatroid.delete_E, BasePolymatroid.eraseSlice_E, BasePolymatroid.delete_E,
        BasePolymatroid.delete_E, ← Finset.sdiff_singleton_eq_erase]
    · rw [BasePolymatroid.delete_E, BasePolymatroid.eraseSlice_E,
        ← Finset.sdiff_singleton_eq_erase] at hI
      have hI_er : I ⊆ P.E \ {t} := hI.trans Finset.sdiff_subset
      rw [BasePolymatroid.delete_rk, BasePolymatroid.delete_rk, BasePolymatroid.delete_rk,
        eraseSlice_rank_formula P ht hj (Finset.sdiff_subset.trans hI_er)]
      have hIs : I \ {s} ⊆ P.E \ {s, t} := by
        intro x hx
        obtain ⟨hxI, hxs⟩ := Finset.mem_sdiff.mp hx
        obtain ⟨hxt_mem, _⟩ := Finset.mem_sdiff.mp (hI hxI)
        obtain ⟨hxE, hxt⟩ := Finset.mem_sdiff.mp hxt_mem
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hxs hxt ⊢
        exact ⟨hxE, not_or.mpr ⟨hxs, hxt⟩⟩
      have hsub3' : P.rk (I \ {s}) + P.rk (P.E \ {s}) ≤
          P.rk ((I \ {s}) ∪ {t}) + P.rk (P.E \ {s, t}) := by
        have h := P.rk_submod ((I \ {s}) ∪ {t}) (P.E \ {s, t})
        have hInt : ((I \ {s}) ∪ {t}) ∩ (P.E \ {s, t}) = I \ {s} := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨hx | rfl, _, hnot⟩
            · exact hx
            · exact (hnot (Or.inr rfl)).elim
          · intro hx
            have hx2 := hIs (Finset.mem_sdiff.mpr ⟨hx.1, Finset.notMem_singleton.mpr hx.2⟩)
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hx2
            exact ⟨Or.inl hx, hx2⟩
        have hU : ((I \ {s}) ∪ {t}) ∪ (P.E \ {s, t}) = P.E \ {s} := by
          ext x
          simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ((hx | rfl) | ⟨hxE, hnot⟩)
            · have hx2 := hIs (Finset.mem_sdiff.mpr ⟨hx.1, Finset.notMem_singleton.mpr hx.2⟩)
              simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hx2
              exact ⟨hx2.1, fun hxs ↦ hx2.2 (Or.inl hxs)⟩
            · exact ⟨ht, hst.symm⟩
            · exact ⟨hxE, fun hxs ↦ hnot (Or.inl hxs)⟩
          · rintro ⟨hxE, hxs⟩
            by_cases hxt : x = t
            · exact Or.inl (Or.inr hxt)
            · exact Or.inr ⟨hxE, not_or.mpr ⟨hxs, hxt⟩⟩
        rw [hInt, hU] at h
        omega
      have ht_not : t ∉ I \ {s} := fun hm ↦ by
        have hx2 := hIs hm
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hx2
        exact hx2.2 (Or.inr trivial)
      have hsdiff_t : (I \ {s}) \ {t} = I \ {s} :=
        (Finset.sdiff_singleton_eq_erase t (I \ {s})).trans (Finset.erase_eq_of_notMem ht_not)
      rw [hsdiff_t]
      omega

end Case3CoordsAndClaims

end Papers.arxiv_2510_11046
