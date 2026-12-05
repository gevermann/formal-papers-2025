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

public import Papers.arxiv_2510_11046.SliceAnalysis

/-!
# Case 3 Fiber Bijections and Double-Slice Identities

Fiber bijection identities from Case 3 (Sub-Case 3.1 and Sub-Case 3.2) of Section 2 of Guan, Jin,
and Yang, *A recursive definition for the polymatroid Tutte polynomial* (`arXiv:2510.11046`):

- Endpoint and interior slice identifications for deletions `(I-i)`–`(I-vi)`, contractions
  `(II-i)`–`(II-vi)`, and mixed deletion–contractions `(III-i)`–`(III-iv)`.
- Exact sum identities for single-element deletions (`sum_eraseSlice_delete_eq`), single-element
  contractions (`sum_eraseSlice_contract_eq`, deduced via base-polymatroid negation duality),
  and double projected slices (`sum_double_eraseSlice_eq`).
- Interior degeneracy sum symmetry (`sum_interior_deg_indicator_eq`) across all subcases
  `(3-2-1)`–`(3-2-9)`.

## Main declarations

- `Papers.arxiv_2510_11046.eraseSlice_delete_eq_delete_delete`: identification
  `(\widehat{P}^t_j) \setminus \{s\} = (P \setminus \{t\}) \setminus \{s\}` for
  `j ≤ \alpha^{s\alpha_s}_t`.
- `Papers.arxiv_2510_11046.double_eraseSlice_eq`: commutativity of iterated coordinate slice
  projections `(\widehat{\widehat{P}^t_j})^s_i = (\widehat{\widehat{P}^s_i})^t_j`.
- `Papers.arxiv_2510_11046.sum_eraseSlice_delete_eq`: exact symmetry of the deletion-slice
  sum in Case 3.
- `Papers.arxiv_2510_11046.sum_eraseSlice_contract_eq`: exact symmetry of the contraction-slice
  sum in Case 3.
- `Papers.arxiv_2510_11046.sum_double_eraseSlice_eq`: exact symmetry of the double-slice sum in
  Case 3.
- `Papers.arxiv_2510_11046.sum_interior_deg_indicator_eq`: exact symmetry of the interior slice
  degeneracy correction in Case 3.

## Source correspondence

In `arXiv:2510.11046` (`arXiv:2510.11046`,
`An_independent_recursive_definition_of_the_polymatroid_Tutte_polynomial.tex`):
- Section 2, Sub-Case 3.1 `(I-i)`–`(I-vi)` and Sub-Case 3.2 `(3-2-1)`–`(3-2-9)`:
  `eraseSlice_delete_eq_delete_delete`, `sum_eraseSlice_delete_eq`.
- Section 2, Sub-Case 3.1 `(II-i)`–`(II-vi)` and `(III-i)`–`(III-iv)`:
  `sum_eraseSlice_contract_eq`.
- Section 2, Case 3 constant-term double sum: `double_eraseSlice_eq`,
  `sum_double_eraseSlice_eq`.
- Section 2, Claims 2–3 and Sub-Case 3.2: `sum_interior_deg_indicator_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_11046

open scoped BigOperators

section DeletionFibers
variable {α : Type*}

/-- Low-range and boundary identification `(I-iv)`: if `j ∈ P.coordRange t` satisfies
`j ≤ (P.delete {s}).minCoord t`, then
`(\widehat{P}^t_j) \setminus \{s\} = (P \setminus \{t\}) \setminus \{s\}`. -/
theorem eraseSlice_delete_eq_delete_delete (P : BasePolymatroid α) {s t : α}
    (hst : s ≠ t) (ht : t ∈ P.E) {j : ℤ} (hj : j ∈ P.coordRange t)
    (hj_le : j ≤ (P.delete {s}).minCoord t) :
    (P.eraseSlice ht hj).delete {s} = (P.delete {t}).delete {s} := by
  classical
  rw [delete_singleton_minCoord P, Finset.pair_comm t s] at hj_le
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
    have hsub : P.rk (I \ {s}) + P.rk (P.E \ {s}) ≤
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

private lemma delete_minCoord_diff_eq (P : BasePolymatroid α) (s t : α) :
    (P.delete {s}).minCoord t - P.minCoord t = (P.delete {t}).minCoord s - P.minCoord s := by
  classical
  rw [delete_singleton_minCoord P, delete_singleton_minCoord P,
    BasePolymatroid.minCoord_eq, BasePolymatroid.minCoord_eq,
    ← Finset.sdiff_singleton_eq_erase, ← Finset.sdiff_singleton_eq_erase, Finset.pair_comm t s]
  omega

private lemma one_sided_delete_sum_eval
    (F : BasePolymatroid α → MvPolynomial (Fin 2) ℤ)
    (P : BasePolymatroid α) {s t : α} (hst : s ≠ t) (_hs : s ∈ P.E) (ht : t ∈ P.E)
    (ht2 : P.minCoord t < P.maxCoord t) :
    have htD : t ∈ (P.delete {s}).E := by classical simp [ht, hst.symm]
    ∑ j ∈ (Finset.Ioo (P.minCoord t) (P.maxCoord t)).attach,
        F ((P.eraseSlice ht (P.mem_coordRange_of_mem_Ioo j.2)).delete {s}) =
      (((P.delete {s}).minCoord t - P.minCoord t -
          if (P.delete {s}).minCoord t = P.maxCoord t then 1 else 0) : ℤ) •
        F ((P.delete {t}).delete {s}) +
        ∑ j ∈ (Finset.Ioo ((P.delete {s}).minCoord t) ((P.delete {s}).maxCoord t)).attach,
          F ((P.delete {s}).eraseSlice htD
            ((P.delete {s}).mem_coordRange_of_mem_Ioo j.2)) := by
  classical
  intro htD
  have hsub : P.rk P.E + P.rk (P.E \ {s, t}) ≤ P.rk (P.E \ {s}) + P.rk (P.E \ {t}) := by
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
  have hmin_le : P.minCoord t ≤ (P.delete {s}).minCoord t := by
    rw [delete_singleton_minCoord P, BasePolymatroid.minCoord_eq,
      ← Finset.sdiff_singleton_eq_erase, Finset.pair_comm t s]
    omega
  have hmax_eq : (P.delete {s}).maxCoord t = P.maxCoord t := delete_singleton_maxCoord P hst.symm
  have hmin_le_max : (P.delete {s}).minCoord t ≤ P.maxCoord t := by
    rw [← hmax_eq]
    exact (P.delete {s}).minCoord_le_maxCoord htD
  have hattach_s :
      ∑ j ∈ (Finset.Ioo ((P.delete {s}).minCoord t) ((P.delete {s}).maxCoord t)).attach,
        F ((P.delete {s}).eraseSlice htD ((P.delete {s}).mem_coordRange_of_mem_Ioo j.2)) =
      ∑ j ∈ Finset.Ioo ((P.delete {s}).minCoord t) ((P.delete {s}).maxCoord t),
        if hj : j ∈ (P.delete {s}).coordRange t then F ((P.delete {s}).eraseSlice htD hj)
        else 0 := by
    rw [← Finset.sum_attach (Finset.Ioo ((P.delete {s}).minCoord t) ((P.delete {s}).maxCoord t))
      (fun j ↦ if hj : j ∈ (P.delete {s}).coordRange t then F ((P.delete {s}).eraseSlice htD hj)
        else 0)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with h
    · rfl
    · exact (h ((P.delete {s}).mem_coordRange_of_mem_Ioo j.2)).elim
  rw [hattach_s, hmax_eq]
  rcases eq_or_lt_of_le hmin_le with heq | hlt
  · have hntop : ¬ ((P.delete {s}).minCoord t = P.maxCoord t) := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ (hntop h).elim, ← heq, sub_zero, sub_self, zero_zsmul,
      zero_add, ← Finset.sum_attach (Finset.Ioo (P.minCoord t) (P.maxCoord t))
        (fun j ↦ if hj : j ∈ (P.delete {s}).coordRange t then F ((P.delete {s}).eraseSlice htD hj)
          else 0)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hjD : j.1 ∈ (P.delete {s}).coordRange t := by
      rw [BasePolymatroid.mem_coordRange_iff, hmax_eq]
      have := Finset.mem_Ioo.mp j.2
      omega
    split_ifs
    congr 1
    exact eraseSlice_delete_comm P htD ht hjD (P.mem_coordRange_of_mem_Ioo j.2)
  · rcases eq_or_lt_of_le hmin_le_max with heq_top | hlt_top
    · have hemp : Finset.Ioo ((P.delete {s}).minCoord t) (P.maxCoord t) = ∅ := by
        ext j; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]; omega
      rw [ite_eq_left_iff.mpr fun h ↦ (h heq_top).elim, hemp, Finset.sum_empty, add_zero, heq_top]
      have hconst : ∑ j ∈ (Finset.Ioo (P.minCoord t) (P.maxCoord t)).attach,
          F ((P.eraseSlice ht (P.mem_coordRange_of_mem_Ioo j.2)).delete {s}) =
          ∑ _j ∈ (Finset.Ioo (P.minCoord t) (P.maxCoord t)).attach,
            F ((P.delete {t}).delete {s}) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        congr 1
        refine eraseSlice_delete_eq_delete_delete P hst ht _ ?_
        have := (Finset.mem_Ioo.mp j.2).2
        omega
      rw [hconst, Finset.sum_const, Finset.card_attach, Int.card_Ioo]
      have hpos : (0 : ℤ) ≤ P.maxCoord t - P.minCoord t - 1 := by omega
      have hcast : ((P.maxCoord t - P.minCoord t - 1).toNat : ℤ) =
          P.maxCoord t - P.minCoord t - 1 := Int.toNat_of_nonneg hpos
      rw [← natCast_zsmul, hcast]
    · have hntop : ¬ ((P.delete {s}).minCoord t = P.maxCoord t) := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ (hntop h).elim, sub_zero]
      let m := (P.delete {s}).minCoord t
      have hsplit : Finset.Ioo (P.minCoord t) (P.maxCoord t) =
          Finset.Ioo (P.minCoord t) m ∪
            insert m (Finset.Ioo m (P.maxCoord t)) := by
        ext j
        simp only [Finset.mem_Ioo, Finset.mem_union, Finset.mem_insert]
        omega
      have hdisj : Disjoint (Finset.Ioo (P.minCoord t) m)
          (insert m (Finset.Ioo m (P.maxCoord t))) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [Finset.mem_Ioo, Finset.mem_insert] at hj1 hj2
        omega
      have hm_not : m ∉ Finset.Ioo m (P.maxCoord t) := by simp
      have hattach_t : ∑ j ∈ (Finset.Ioo (P.minCoord t) (P.maxCoord t)).attach,
          F ((P.eraseSlice ht (P.mem_coordRange_of_mem_Ioo j.2)).delete {s}) =
          ∑ j ∈ Finset.Ioo (P.minCoord t) (P.maxCoord t),
            if hj : j ∈ P.coordRange t then F ((P.eraseSlice ht hj).delete {s}) else 0 := by
        rw [← Finset.sum_attach (Finset.Ioo (P.minCoord t) (P.maxCoord t))
          (fun j ↦ if hj : j ∈ P.coordRange t then F ((P.eraseSlice ht hj).delete {s}) else 0)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs with h
        · rfl
        · exact (h (P.mem_coordRange_of_mem_Ioo j.2)).elim
      rw [hattach_t, hsplit, Finset.sum_union hdisj, Finset.sum_insert hm_not]
      have hlow : ∑ j ∈ Finset.Ioo (P.minCoord t) m,
          (if hj : j ∈ P.coordRange t then F ((P.eraseSlice ht hj).delete {s}) else 0) =
          ∑ _j ∈ Finset.Ioo (P.minCoord t) m, F ((P.delete {t}).delete {s}) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_ioo := Finset.mem_Ioo.mp hj
        have hjP : j ∈ P.coordRange t :=
          P.mem_coordRange_of_mem_Ioo (Finset.mem_Ioo.mpr ⟨hj_ioo.1, hj_ioo.2.trans hlt_top⟩)
        split_ifs
        congr 1
        exact eraseSlice_delete_eq_delete_delete P hst ht hjP hj_ioo.2.le
      have hmP : m ∈ P.coordRange t :=
        P.mem_coordRange_of_mem_Ioo (Finset.mem_Ioo.mpr ⟨hlt, hlt_top⟩)
      have hmid : (if hj : m ∈ P.coordRange t then F ((P.eraseSlice ht hj).delete {s}) else 0) =
          F ((P.delete {t}).delete {s}) := by
        split_ifs
        congr 1
        exact eraseSlice_delete_eq_delete_delete P hst ht hmP le_rfl
      have hhigh : ∑ j ∈ Finset.Ioo m (P.maxCoord t),
          (if hj : j ∈ P.coordRange t then F ((P.eraseSlice ht hj).delete {s}) else 0) =
          ∑ j ∈ Finset.Ioo m (P.maxCoord t),
            (if hj : j ∈ (P.delete {s}).coordRange t then
              F ((P.delete {s}).eraseSlice htD hj) else 0) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_ioo := Finset.mem_Ioo.mp hj
        have hjP : j ∈ P.coordRange t :=
          P.mem_coordRange_of_mem_Ioo (Finset.mem_Ioo.mpr ⟨hlt.trans hj_ioo.1, hj_ioo.2⟩)
        have hjD : j ∈ (P.delete {s}).coordRange t := by
          rw [BasePolymatroid.mem_coordRange_iff, hmax_eq]
          exact ⟨hj_ioo.1.le, hj_ioo.2.le⟩
        split_ifs
        congr 1
        exact eraseSlice_delete_comm P htD ht hjD hjP
      rw [hlow, hmid, hhigh, Finset.sum_const, Int.card_Ioo]
      have hpos : (0 : ℤ) ≤ m - P.minCoord t - 1 := by omega
      have hcast : ((m - P.minCoord t - 1).toNat : ℤ) = m - P.minCoord t - 1 :=
        Int.toNat_of_nonneg hpos
      rw [← natCast_zsmul, hcast]
      have hadd1 : (m - P.minCoord t - 1) • F ((P.delete {t}).delete {s}) +
          F ((P.delete {t}).delete {s}) =
          (m - P.minCoord t) • F ((P.delete {t}).delete {s}) := by
        have := add_smul (m - P.minCoord t - 1) 1 (F ((P.delete {t}).delete {s}))
        rw [one_zsmul] at this
        rw [← this]
        congr 1
        omega
      rw [← add_assoc, hadd1]

/-- **Case 3 deletion-slice sum identity**: for any
`F : BasePolymatroid α → MvPolynomial (Fin 2) ℤ` and distinct `s, t ∈ P.E` with `|T_t| ≥ 2` and
`|T_s| ≥ 2`, the deletion-slice sums including endpoint degeneracy corrections are symmetric in `s`
and `t`. -/
theorem sum_eraseSlice_delete_eq
    (F : BasePolymatroid α → MvPolynomial (Fin 2) ℤ)
    (P : BasePolymatroid α) {s t : α} (hst : s ≠ t) (hs : s ∈ P.E) (ht : t ∈ P.E)
    (ht2 : P.minCoord t < P.maxCoord t) (hs2 : P.minCoord s < P.maxCoord s) :
    have htD : t ∈ (P.delete {s}).E := by classical simp [ht, hst.symm]
    have hsD : s ∈ (P.delete {t}).E := by classical simp [hs, hst]
    ∑ j ∈ (Finset.Ioo (P.minCoord t) (P.maxCoord t)).attach,
        F ((P.eraseSlice ht (P.mem_coordRange_of_mem_Ioo j.2)).delete {s}) +
      ∑ i ∈ (Finset.Ioo ((P.delete {t}).minCoord s) ((P.delete {t}).maxCoord s)).attach,
        F ((P.delete {t}).eraseSlice hsD ((P.delete {t}).mem_coordRange_of_mem_Ioo i.2)) -
      (if (P.delete {t}).maxCoord s = (P.delete {t}).minCoord s then
        F ((P.delete {t}).delete {s}) else 0) =
    ∑ i ∈ (Finset.Ioo (P.minCoord s) (P.maxCoord s)).attach,
        F ((P.eraseSlice hs (P.mem_coordRange_of_mem_Ioo i.2)).delete {t}) +
      ∑ j ∈ (Finset.Ioo ((P.delete {s}).minCoord t) ((P.delete {s}).maxCoord t)).attach,
        F ((P.delete {s}).eraseSlice htD ((P.delete {s}).mem_coordRange_of_mem_Ioo j.2)) -
      (if (P.delete {s}).maxCoord t = (P.delete {s}).minCoord t then
        F ((P.delete {s}).delete {t}) else 0) := by
  classical
  intro htD hsD
  have h1 := one_sided_delete_sum_eval F P hst hs ht ht2
  have h2 := one_sided_delete_sum_eval F P hst.symm ht hs hs2
  have hdel_comm : (P.delete {t}).delete {s} = (P.delete {s}).delete {t} :=
    delete_delete_comm P t s
  have hdiff : (P.delete {s}).minCoord t - P.minCoord t =
      (P.delete {t}).minCoord s - P.minCoord s := delete_minCoord_diff_eq P s t
  have hmax_s : (P.delete {t}).maxCoord s = P.maxCoord s := delete_singleton_maxCoord P hst
  have hmax_t : (P.delete {s}).maxCoord t = P.maxCoord t := delete_singleton_maxCoord P hst.symm
  have hite_t : (if (P.delete {s}).maxCoord t = (P.delete {s}).minCoord t then
      F ((P.delete {s}).delete {t}) else 0) =
      ((if (P.delete {s}).minCoord t = P.maxCoord t then (1 : ℤ) else 0) : ℤ) •
        F ((P.delete {s}).delete {t}) := by
    rw [hmax_t]
    simp only [eq_comm]
    split_ifs <;> simp
  have hite_s : (if (P.delete {t}).maxCoord s = (P.delete {t}).minCoord s then
      F ((P.delete {t}).delete {s}) else 0) =
      ((if (P.delete {t}).minCoord s = P.maxCoord s then (1 : ℤ) else 0) : ℤ) •
        F ((P.delete {t}).delete {s}) := by
    rw [hmax_s]
    simp only [eq_comm]
    split_ifs <;> simp
  rw [h1, h2, hite_t, hite_s, hdiff, hdel_comm,
    sub_smul ((P.delete {t}).minCoord s - P.minCoord s),
    sub_smul ((P.delete {t}).minCoord s - P.minCoord s)]
  abel_nf

end DeletionFibers

section ContractionFibersByDuality
variable {α : Type*}

private lemma neg_eraseSlice (P : BasePolymatroid α) {t : α} (ht : t ∈ P.E) {j : ℤ}
    (hj : j ∈ P.coordRange t) :
    have ht' : t ∈ (-P).E := by simpa using ht
    have hj' : -j ∈ (-P).coordRange t := by
      have h := BasePolymatroid.mem_coordRange_iff.mp hj
      rw [BasePolymatroid.mem_coordRange_iff, BasePolymatroid.neg_minCoord P ht,
        BasePolymatroid.neg_maxCoord P t]
      omega
    Neg.neg (P.eraseSlice ht hj) = (-P).eraseSlice ht' hj' := by
  intro ht' hj'
  classical
  refine BasePolymatroid.ext (by simp) fun I hI ↦ ?_
  rw [BasePolymatroid.neg_E, BasePolymatroid.eraseSlice_E] at hI
  rw [BasePolymatroid.neg_rk (P.eraseSlice ht hj) I, BasePolymatroid.eraseSlice_E,
    BasePolymatroid.eraseSlice_rk_of_subset _ ht' hj' hI,
    BasePolymatroid.eraseSlice_rk_of_subset P ht hj Finset.sdiff_subset]
  have hsdiff1 : P.E.erase t \ I = (P.E \ I).erase t := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_erase]; tauto
  rw [hsdiff1, BasePolymatroid.neg_rk, BasePolymatroid.neg_rk,
    BasePolymatroid.eraseSlice_rk_of_subset P ht hj Finset.Subset.rfl]
  have hins1 : insert t ((P.E \ I).erase t) = P.E \ I := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_sdiff]
    constructor
    · rintro (rfl | ⟨_, hxE, hxI⟩)
      · exact ⟨ht, fun htI ↦ (Finset.mem_erase.mp (hI htI)).1 rfl⟩
      · exact ⟨hxE, hxI⟩
    · rintro ⟨hxE, hxI⟩
      by_cases hxt : x = t
      · exact Or.inl hxt
      · exact Or.inr ⟨hxt, hxE, hxI⟩
  have hins2 : insert t (P.E.erase t) = P.E := Finset.insert_erase ht
  have hsdiff2 : P.E \ insert t I = (P.E \ I).erase t := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
  have hj_ge : P.minCoord t ≤ j := (BasePolymatroid.mem_coordRange_iff.mp hj).1
  rw [BasePolymatroid.minCoord_eq] at hj_ge
  rw [hins1, hins2, hsdiff2]
  omega

/-- **Case 3 contraction-slice sum identity**: for any
`F : BasePolymatroid α → MvPolynomial (Fin 2) ℤ` and distinct `s, t ∈ P.E` with `|T_t| ≥ 2` and
`|T_s| ≥ 2`, the contraction-slice sums including endpoint degeneracy corrections are symmetric
in `s` and `t`. -/
theorem sum_eraseSlice_contract_eq
    (F : BasePolymatroid α → MvPolynomial (Fin 2) ℤ)
    (P : BasePolymatroid α) {s t : α} (hst : s ≠ t) (hs : s ∈ P.E) (ht : t ∈ P.E)
    (ht2 : P.minCoord t < P.maxCoord t) (hs2 : P.minCoord s < P.maxCoord s) :
    have htC : t ∈ (P.contract {s}).E := by classical simp [ht, hst.symm]
    have hsC : s ∈ (P.contract {t}).E := by classical simp [hs, hst]
    ∑ j ∈ (Finset.Ioo (P.minCoord t) (P.maxCoord t)).attach,
        F ((P.eraseSlice ht (P.mem_coordRange_of_mem_Ioo j.2)).contract {s}) +
      ∑ i ∈ (Finset.Ioo ((P.contract {t}).minCoord s) ((P.contract {t}).maxCoord s)).attach,
        F ((P.contract {t}).eraseSlice hsC ((P.contract {t}).mem_coordRange_of_mem_Ioo i.2)) -
      (if (P.contract {t}).maxCoord s = (P.contract {t}).minCoord s then
        F ((P.contract {t}).delete {s}) else 0) =
    ∑ i ∈ (Finset.Ioo (P.minCoord s) (P.maxCoord s)).attach,
        F ((P.eraseSlice hs (P.mem_coordRange_of_mem_Ioo i.2)).contract {t}) +
      ∑ j ∈ (Finset.Ioo ((P.contract {s}).minCoord t) ((P.contract {s}).maxCoord t)).attach,
        F ((P.contract {s}).eraseSlice htC ((P.contract {s}).mem_coordRange_of_mem_Ioo j.2)) -
      (if (P.contract {s}).maxCoord t = (P.contract {s}).minCoord t then
        F ((P.contract {s}).delete {t}) else 0) := by
  classical
  intro htC hsC
  have hs' : s ∈ (-P).E := by simpa using hs
  have ht' : t ∈ (-P).E := by simpa using ht
  have ht2' : (-P).minCoord t < (-P).maxCoord t := by
    rw [BasePolymatroid.neg_minCoord P ht, BasePolymatroid.neg_maxCoord P t]; omega
  have hs2' : (-P).minCoord s < (-P).maxCoord s := by
    rw [BasePolymatroid.neg_minCoord P hs, BasePolymatroid.neg_maxCoord P s]; omega
  have hdual := sum_eraseSlice_delete_eq (fun Q ↦ F (-Q)) (-P) hst hs' ht' ht2' hs2'
  dsimp only at hdual
  have sum_Ioo_neg_congr : ∀ {a₁ b₁ a₂ b₂ : ℤ}, a₁ = -b₂ → b₁ = -a₂ →
      ∀ (f : ∀ x ∈ Finset.Ioo a₁ b₁, MvPolynomial (Fin 2) ℤ)
        (g : ∀ y ∈ Finset.Ioo a₂ b₂, MvPolynomial (Fin 2) ℤ),
        (∀ (y : ℤ) (hy : y ∈ Finset.Ioo a₂ b₂)
          (hy' : -y ∈ Finset.Ioo a₁ b₁), f (-y) hy' = g y hy) →
        (∑ x ∈ (Finset.Ioo a₁ b₁).attach, f x.1 x.2) =
          ∑ y ∈ (Finset.Ioo a₂ b₂).attach, g y.1 y.2 := by
    intro a₁ b₁ a₂ b₂ ha hb f g hfg
    subst ha hb
    refine Finset.sum_bij
      (fun x _ ↦ ⟨-x.1, by have := Finset.mem_Ioo.mp x.2; simp only [Finset.mem_Ioo]; omega⟩)
      (fun _ _ ↦ Finset.mem_attach _ _)
      (fun _ _ _ _ h ↦ Subtype.ext (neg_injective (Subtype.mk.inj h)))
      (fun y _ ↦ ⟨⟨-y.1, by have := Finset.mem_Ioo.mp y.2; simp only [Finset.mem_Ioo]; omega⟩,
        Finset.mem_attach _ _, Subtype.ext (neg_neg y.1)⟩)
      (fun x _ ↦ by
        have hy : -x.1 ∈ Finset.Ioo a₂ b₂ := by
          have := Finset.mem_Ioo.mp x.2; simp only [Finset.mem_Ioo]; omega
        have h := hfg (-x.1) hy (by simp only [neg_neg]; exact x.2)
        simp only [neg_neg] at h
        exact h)
  have hneg_del_t : (-P).delete {t} = -(P.contract {t}) := (BasePolymatroid.neg_contract P {t}).symm
  have hneg_del_s : (-P).delete {s} = -(P.contract {s}) := (BasePolymatroid.neg_contract P {s}).symm
  have hcoord_t : (-P).minCoord t = -P.maxCoord t ∧ (-P).maxCoord t = -P.minCoord t :=
    ⟨BasePolymatroid.neg_minCoord P ht, BasePolymatroid.neg_maxCoord P t⟩
  have hcoord_s : (-P).minCoord s = -P.maxCoord s ∧ (-P).maxCoord s = -P.minCoord s :=
    ⟨BasePolymatroid.neg_minCoord P hs, BasePolymatroid.neg_maxCoord P s⟩
  have hcoord_Ct : ((-P).delete {t}).minCoord s = -(P.contract {t}).maxCoord s ∧
      ((-P).delete {t}).maxCoord s = -(P.contract {t}).minCoord s := by
    rw [hneg_del_t, BasePolymatroid.neg_minCoord (P.contract {t}) hsC,
      BasePolymatroid.neg_maxCoord (P.contract {t}) s]
    exact ⟨rfl, rfl⟩
  have hcoord_Cs : ((-P).delete {s}).minCoord t = -(P.contract {s}).maxCoord t ∧
      ((-P).delete {s}).maxCoord t = -(P.contract {s}).minCoord t := by
    rw [hneg_del_s, BasePolymatroid.neg_minCoord (P.contract {s}) htC,
      BasePolymatroid.neg_maxCoord (P.contract {s}) t]
    exact ⟨rfl, rfl⟩
  have h_part1 :
      ∑ j ∈ (Finset.Ioo ((-P).minCoord t) ((-P).maxCoord t)).attach,
        F (-(((-P).eraseSlice ht' ((-P).mem_coordRange_of_mem_Ioo j.2)).delete {s})) =
      ∑ j ∈ (Finset.Ioo (P.minCoord t) (P.maxCoord t)).attach,
        F ((P.eraseSlice ht (P.mem_coordRange_of_mem_Ioo j.2)).contract {s}) := by
    refine sum_Ioo_neg_congr hcoord_t.1 hcoord_t.2
      (fun j hj ↦ F (-(((-P).eraseSlice ht' ((-P).mem_coordRange_of_mem_Ioo hj)).delete {s})))
      (fun j hj ↦ F ((P.eraseSlice ht (P.mem_coordRange_of_mem_Ioo hj)).contract {s}))
      fun j hj hj' ↦ ?_
    congr 1
    have hj_mem : j ∈ P.coordRange t := P.mem_coordRange_of_mem_Ioo hj
    have h1 := neg_eraseSlice P ht hj_mem
    have h2 : (-P).eraseSlice ht' ((-P).mem_coordRange_of_mem_Ioo hj') =
        -(P.eraseSlice ht hj_mem) := h1.symm
    rw [h2, BasePolymatroid.neg_delete, neg_neg]
  have eraseSlice_congr_P : ∀ {Q₁ Q₂ : BasePolymatroid α} (hQ : Q₁ = Q₂)
      {u : α} (hu₁ : u ∈ Q₁.E) (hu₂ : u ∈ Q₂.E)
      {k : ℤ} (hk₁ : k ∈ Q₁.coordRange u) (hk₂ : k ∈ Q₂.coordRange u),
      Q₁.eraseSlice hu₁ hk₁ = Q₂.eraseSlice hu₂ hk₂ := by
    intro Q₁ Q₂ hQ u hu₁ hu₂ k hk₁ hk₂
    subst hQ
    rfl
  have h_part2 :
      ∑ i ∈ (Finset.Ioo (((-P).delete {t}).minCoord s) (((-P).delete {t}).maxCoord s)).attach,
        F (-(((-P).delete {t}).eraseSlice (by simp [hs, hst])
          (((-P).delete {t}).mem_coordRange_of_mem_Ioo i.2))) =
      ∑ i ∈ (Finset.Ioo ((P.contract {t}).minCoord s) ((P.contract {t}).maxCoord s)).attach,
        F ((P.contract {t}).eraseSlice hsC ((P.contract {t}).mem_coordRange_of_mem_Ioo i.2)) := by
    refine sum_Ioo_neg_congr hcoord_Ct.1 hcoord_Ct.2
      (fun i hi ↦ F (-(((-P).delete {t}).eraseSlice (by simp [hs, hst])
        (((-P).delete {t}).mem_coordRange_of_mem_Ioo hi))))
      (fun i hi ↦ F ((P.contract {t}).eraseSlice hsC
        ((P.contract {t}).mem_coordRange_of_mem_Ioo hi)))
      fun i hi hi' ↦ ?_
    congr 1
    have hi_mem : i ∈ (P.contract {t}).coordRange s :=
      (P.contract {t}).mem_coordRange_of_mem_Ioo hi
    have h1 := neg_eraseSlice (P.contract {t}) hsC hi_mem
    have h3 : (((-P).delete {t}).eraseSlice (by simp [hs, hst])
        (((-P).delete {t}).mem_coordRange_of_mem_Ioo hi')) =
        -(P.contract {t}).eraseSlice hsC hi_mem :=
      (eraseSlice_congr_P hneg_del_t _ _ _ _).trans h1.symm
    rw [h3, neg_neg]
  have h_part3 :
      (if ((-P).delete {t}).maxCoord s = ((-P).delete {t}).minCoord s then
        F (-(((-P).delete {t}).delete {s})) else 0) =
      (if (P.contract {t}).maxCoord s = (P.contract {t}).minCoord s then
        F ((P.contract {t}).delete {s}) else 0) := by
    rw [hcoord_Ct.1, hcoord_Ct.2, hneg_del_t, BasePolymatroid.neg_delete, neg_neg]
    have hiff : -(P.contract {t}).minCoord s = -(P.contract {t}).maxCoord s ↔
        (P.contract {t}).maxCoord s = (P.contract {t}).minCoord s := by omega
    by_cases h : (P.contract {t}).maxCoord s = (P.contract {t}).minCoord s
    · rw [ite_eq_left_iff.mpr fun hn ↦ (hn (hiff.mpr h)).elim,
        ite_eq_left_iff.mpr fun hn ↦ (hn h).elim,
        BasePolymatroid.delete_singleton_eq_contract_singleton_of_maxCoord_eq_minCoord
          (P := P.contract {t}) hsC h]
    · rw [ite_eq_right_iff.mpr fun hn ↦ (h (hiff.mp hn)).elim,
        ite_eq_right_iff.mpr fun hn ↦ (h hn).elim]
  have h_part1_sw :
      ∑ i ∈ (Finset.Ioo ((-P).minCoord s) ((-P).maxCoord s)).attach,
        F (-(((-P).eraseSlice hs' ((-P).mem_coordRange_of_mem_Ioo i.2)).delete {t})) =
      ∑ i ∈ (Finset.Ioo (P.minCoord s) (P.maxCoord s)).attach,
        F ((P.eraseSlice hs (P.mem_coordRange_of_mem_Ioo i.2)).contract {t}) := by
    refine sum_Ioo_neg_congr hcoord_s.1 hcoord_s.2
      (fun i hi ↦ F (-(((-P).eraseSlice hs' ((-P).mem_coordRange_of_mem_Ioo hi)).delete {t})))
      (fun i hi ↦ F ((P.eraseSlice hs (P.mem_coordRange_of_mem_Ioo hi)).contract {t}))
      fun i hi hi' ↦ ?_
    congr 1
    have hi_mem : i ∈ P.coordRange s := P.mem_coordRange_of_mem_Ioo hi
    have h1 := neg_eraseSlice P hs hi_mem
    have h2 : (-P).eraseSlice hs' ((-P).mem_coordRange_of_mem_Ioo hi') =
        -(P.eraseSlice hs hi_mem) := h1.symm
    rw [h2, BasePolymatroid.neg_delete, neg_neg]
  have h_part2_sw :
      ∑ j ∈ (Finset.Ioo (((-P).delete {s}).minCoord t) (((-P).delete {s}).maxCoord t)).attach,
        F (-(((-P).delete {s}).eraseSlice (by simp [ht, hst.symm])
          (((-P).delete {s}).mem_coordRange_of_mem_Ioo j.2))) =
      ∑ j ∈ (Finset.Ioo ((P.contract {s}).minCoord t) ((P.contract {s}).maxCoord t)).attach,
        F ((P.contract {s}).eraseSlice htC ((P.contract {s}).mem_coordRange_of_mem_Ioo j.2)) := by
    refine sum_Ioo_neg_congr hcoord_Cs.1 hcoord_Cs.2
      (fun j hj ↦ F (-(((-P).delete {s}).eraseSlice (by simp [ht, hst.symm])
        (((-P).delete {s}).mem_coordRange_of_mem_Ioo hj))))
      (fun j hj ↦ F ((P.contract {s}).eraseSlice htC
        ((P.contract {s}).mem_coordRange_of_mem_Ioo hj)))
      fun j hj hj' ↦ ?_
    congr 1
    have hj_mem : j ∈ (P.contract {s}).coordRange t :=
      (P.contract {s}).mem_coordRange_of_mem_Ioo hj
    have h1 := neg_eraseSlice (P.contract {s}) htC hj_mem
    have h3 : (((-P).delete {s}).eraseSlice (by simp [ht, hst.symm])
        (((-P).delete {s}).mem_coordRange_of_mem_Ioo hj')) =
        -(P.contract {s}).eraseSlice htC hj_mem :=
      (eraseSlice_congr_P hneg_del_s _ _ _ _).trans h1.symm
    rw [h3, neg_neg]
  have h_part3_sw :
      (if ((-P).delete {s}).maxCoord t = ((-P).delete {s}).minCoord t then
        F (-(((-P).delete {s}).delete {t})) else 0) =
      (if (P.contract {s}).maxCoord t = (P.contract {s}).minCoord t then
        F ((P.contract {s}).delete {t}) else 0) := by
    rw [hcoord_Cs.1, hcoord_Cs.2, hneg_del_s, BasePolymatroid.neg_delete, neg_neg]
    have hiff : -(P.contract {s}).minCoord t = -(P.contract {s}).maxCoord t ↔
        (P.contract {s}).maxCoord t = (P.contract {s}).minCoord t := by omega
    by_cases h : (P.contract {s}).maxCoord t = (P.contract {s}).minCoord t
    · rw [ite_eq_left_iff.mpr fun hn ↦ (hn (hiff.mpr h)).elim,
        ite_eq_left_iff.mpr fun hn ↦ (hn h).elim,
        BasePolymatroid.delete_singleton_eq_contract_singleton_of_maxCoord_eq_minCoord
          (P := P.contract {s}) htC h]
    · rw [ite_eq_right_iff.mpr fun hn ↦ (h (hiff.mp hn)).elim,
        ite_eq_right_iff.mpr fun hn ↦ (h hn).elim]
  rw [h_part1, h_part2, h_part3, h_part1_sw, h_part2_sw, h_part3_sw] at hdual
  exact hdual

end ContractionFibersByDuality

section DoubleSliceFibers
variable {α : Type*}

/-- **Commutativity of iterated coordinate slice projections**: for distinct `s, t ∈ P.E` and
compatible coordinates `j ∈ P.coordRange t`, `i ∈ (\widehat{P}^t_j).coordRange s`,
`i' ∈ P.coordRange s`, `j' ∈ (\widehat{P}^s_{i'}).coordRange t`,
`(\widehat{\widehat{P}^t_j})^s_i = (\widehat{\widehat{P}^s_i})^t_j`. -/
theorem double_eraseSlice_eq (P : BasePolymatroid α) {s t : α}
    (hst : s ≠ t) (hs : s ∈ P.E) (ht : t ∈ P.E)
    {j : ℤ} (hj : j ∈ P.coordRange t) {i : ℤ}
    (hs_er : s ∈ (P.eraseSlice ht hj).E) (hi_er : i ∈ (P.eraseSlice ht hj).coordRange s)
    (hi : i ∈ P.coordRange s)
    (ht_er : t ∈ (P.eraseSlice hs hi).E) (hj_er : j ∈ (P.eraseSlice hs hi).coordRange t) :
    (P.eraseSlice ht hj).eraseSlice hs_er hi_er =
      (P.eraseSlice hs hi).eraseSlice ht_er hj_er := by
  classical
  refine BasePolymatroid.ext ?_ fun I hI ↦ ?_
  · rw [BasePolymatroid.eraseSlice_E, BasePolymatroid.eraseSlice_E,
      BasePolymatroid.eraseSlice_E, BasePolymatroid.eraseSlice_E, Finset.erase_right_comm]
  · rw [BasePolymatroid.eraseSlice_E, BasePolymatroid.eraseSlice_E,
      ← Finset.sdiff_singleton_eq_erase, ← Finset.sdiff_singleton_eq_erase] at hI
    have hI_s : I ⊆ (P.eraseSlice ht hj).E \ {s} := by
      rwa [BasePolymatroid.eraseSlice_E, ← Finset.sdiff_singleton_eq_erase]
    have hI_t : I ⊆ (P.eraseSlice hs hi).E \ {t} := by
      rw [BasePolymatroid.eraseSlice_E, ← Finset.sdiff_singleton_eq_erase]
      intro x hx
      have hx' := hI hx
      simp only [Finset.mem_sdiff, Finset.mem_singleton] at hx' ⊢
      exact ⟨⟨hx'.1.1, hx'.2⟩, hx'.1.2⟩
    have hIs_t : I ∪ {s} ⊆ P.E \ {t} := by
      intro x hx
      rcases Finset.mem_union.mp hx with hxI | hxs
      · exact (Finset.mem_sdiff.mp (hI hxI)).1
      · rw [Finset.mem_singleton.mp hxs]
        exact Finset.mem_sdiff.mpr ⟨hs, Finset.notMem_singleton.mpr hst⟩
    have hIt_s : I ∪ {t} ⊆ P.E \ {s} := by
      intro x hx
      rcases Finset.mem_union.mp hx with hxI | hxt
      · have hx' := hI hxI
        simp only [Finset.mem_sdiff, Finset.mem_singleton] at hx' ⊢
        exact ⟨hx'.1.1, hx'.2⟩
      · rw [Finset.mem_singleton.mp hxt]
        exact Finset.mem_sdiff.mpr ⟨ht, Finset.notMem_singleton.mpr hst.symm⟩
    rw [eraseSlice_rank_formula _ hs_er hi_er hI_s,
      eraseSlice_rank_formula _ ht_er hj_er hI_t,
      eraseSlice_rank_formula P ht hj (hI.trans Finset.sdiff_subset),
      eraseSlice_rank_formula P ht hj hIs_t,
      eraseSlice_rank_formula P hs hi (by
        intro x hx
        have hx' := hI hx
        simp only [Finset.mem_sdiff, Finset.mem_singleton] at hx' ⊢
        exact ⟨hx'.1.1, hx'.2⟩),
      eraseSlice_rank_formula P hs hi hIt_s]
    have hu : (I ∪ {s}) ∪ {t} = (I ∪ {t}) ∪ {s} := by
      ext x; simp only [Finset.mem_union, Finset.mem_singleton]; tauto
    rw [hu]
    omega

/-- **Case 3 double-slice sum identity**: for any `F : BasePolymatroid α → MvPolynomial (Fin 2) ℤ`
and distinct `s, t ∈ P.E`, the double sums over interior slice pairs are equal. -/
theorem sum_double_eraseSlice_eq
    (F : BasePolymatroid α → MvPolynomial (Fin 2) ℤ)
    (P : BasePolymatroid α) {s t : α} (hst : s ≠ t) (hs : s ∈ P.E) (ht : t ∈ P.E) :
    have hs_er : ∀ {j : ℤ} (hj : j ∈ P.coordRange t), s ∈ (P.eraseSlice ht hj).E := by
      intro j _; classical simp [BasePolymatroid.eraseSlice_E, hs, hst]
    have ht_er : ∀ {i : ℤ} (hi : i ∈ P.coordRange s), t ∈ (P.eraseSlice hs hi).E := by
      intro i _; classical simp [BasePolymatroid.eraseSlice_E, ht, hst.symm]
    ∑ j ∈ (Finset.Ioo (P.minCoord t) (P.maxCoord t)).attach,
      ∑ i ∈ (Finset.Ioo ((P.eraseSlice ht (P.mem_coordRange_of_mem_Ioo j.2)).minCoord s)
        ((P.eraseSlice ht (P.mem_coordRange_of_mem_Ioo j.2)).maxCoord s)).attach,
        F ((P.eraseSlice ht (P.mem_coordRange_of_mem_Ioo j.2)).eraseSlice
          (hs_er (P.mem_coordRange_of_mem_Ioo j.2))
          ((P.eraseSlice ht (P.mem_coordRange_of_mem_Ioo j.2)).mem_coordRange_of_mem_Ioo i.2)) =
    ∑ i ∈ (Finset.Ioo (P.minCoord s) (P.maxCoord s)).attach,
      ∑ j ∈ (Finset.Ioo ((P.eraseSlice hs (P.mem_coordRange_of_mem_Ioo i.2)).minCoord t)
        ((P.eraseSlice hs (P.mem_coordRange_of_mem_Ioo i.2)).maxCoord t)).attach,
        F ((P.eraseSlice hs (P.mem_coordRange_of_mem_Ioo i.2)).eraseSlice
          (ht_er (P.mem_coordRange_of_mem_Ioo i.2))
          ((P.eraseSlice hs (P.mem_coordRange_of_mem_Ioo i.2)).mem_coordRange_of_mem_Ioo j.2)) := by
  classical
  intro hs_er ht_er
  let valid : Finset (ℤ × ℤ) :=
    (Finset.Ioo (P.minCoord t) (P.maxCoord t) ×ˢ Finset.Ioo (P.minCoord s) (P.maxCoord s)).filter
      fun ji ↦ P.rk P.E - P.rk (P.E \ {s, t}) < ji.2 + ji.1 ∧ ji.2 + ji.1 < P.rk {s, t}
  have hmem_valid_t (j i : ℤ) (hj : j ∈ Finset.Ioo (P.minCoord t) (P.maxCoord t)) :
      (j, i) ∈ valid ↔
        i ∈ Finset.Ioo ((P.eraseSlice ht (P.mem_coordRange_of_mem_Ioo hj)).minCoord s)
          ((P.eraseSlice ht (P.mem_coordRange_of_mem_Ioo hj)).maxCoord s) := by
    simp only [valid, Finset.mem_filter, Finset.mem_product, hj, true_and, Finset.mem_Ioo]
    rw [eraseSlice_minCoord_other P hst ht (P.mem_coordRange_of_mem_Ioo hj),
      eraseSlice_maxCoord_other P hst hs ht (P.mem_coordRange_of_mem_Ioo hj)]
    omega
  have hmem_valid_s (j i : ℤ) (hi : i ∈ Finset.Ioo (P.minCoord s) (P.maxCoord s)) :
      (j, i) ∈ valid ↔
        j ∈ Finset.Ioo ((P.eraseSlice hs (P.mem_coordRange_of_mem_Ioo hi)).minCoord t)
          ((P.eraseSlice hs (P.mem_coordRange_of_mem_Ioo hi)).maxCoord t) := by
    simp only [valid, Finset.mem_filter, Finset.mem_product, hi, and_true, Finset.mem_Ioo]
    rw [eraseSlice_minCoord_other P hst.symm hs (P.mem_coordRange_of_mem_Ioo hi),
      eraseSlice_maxCoord_other P hst.symm ht hs (P.mem_coordRange_of_mem_Ioo hi),
      Finset.pair_comm t s]
    omega
  let evalPair (ji : ℤ × ℤ) : MvPolynomial (Fin 2) ℤ :=
    if h : ji ∈ valid then
      have hj : ji.1 ∈ P.coordRange t :=
        P.mem_coordRange_of_mem_Ioo (Finset.mem_product.mp (Finset.mem_filter.mp h).1).1
      have hi : ji.2 ∈ (P.eraseSlice ht hj).coordRange s :=
        (P.eraseSlice ht hj).mem_coordRange_of_mem_Ioo
          ((hmem_valid_t ji.1 ji.2 (Finset.mem_product.mp (Finset.mem_filter.mp h).1).1).mp h)
      F ((P.eraseSlice ht hj).eraseSlice (hs_er hj) hi)
    else 0
  have hsum_t : ∑ j ∈ (Finset.Ioo (P.minCoord t) (P.maxCoord t)).attach,
      ∑ i ∈ (Finset.Ioo ((P.eraseSlice ht (P.mem_coordRange_of_mem_Ioo j.2)).minCoord s)
        ((P.eraseSlice ht (P.mem_coordRange_of_mem_Ioo j.2)).maxCoord s)).attach,
        F ((P.eraseSlice ht (P.mem_coordRange_of_mem_Ioo j.2)).eraseSlice
          (hs_er (P.mem_coordRange_of_mem_Ioo j.2))
          ((P.eraseSlice ht (P.mem_coordRange_of_mem_Ioo j.2)).mem_coordRange_of_mem_Ioo i.2)) =
      ∑ ji ∈ valid, evalPair ji := by
    have hsig := Finset.sum_sigma
      (Finset.Ioo (P.minCoord t) (P.maxCoord t)).attach
      (fun j ↦ (Finset.Ioo ((P.eraseSlice ht (P.mem_coordRange_of_mem_Ioo j.2)).minCoord s)
        ((P.eraseSlice ht (P.mem_coordRange_of_mem_Ioo j.2)).maxCoord s)).attach)
      (fun p ↦ F ((P.eraseSlice ht (P.mem_coordRange_of_mem_Ioo p.1.2)).eraseSlice
        (hs_er (P.mem_coordRange_of_mem_Ioo p.1.2))
        ((P.eraseSlice ht (P.mem_coordRange_of_mem_Ioo p.1.2)).mem_coordRange_of_mem_Ioo p.2.2)))
    rw [← hsig]
    refine Finset.sum_bij (fun p _ ↦ (p.1.1, p.2.1))
      (fun p _ ↦ (hmem_valid_t p.1.1 p.2.1 p.1.2).mpr p.2.2)
      (fun p₁ _ p₂ _ h ↦ by
        obtain ⟨hj_eq, hi_eq⟩ := Prod.mk.inj h
        have hj' : p₁.1 = p₂.1 := Subtype.ext hj_eq
        cases p₁ with | mk j₁ i₁ =>
        cases p₂ with | mk j₂ i₂ =>
        dsimp at hj' hi_eq
        subst hj'
        exact Sigma.ext rfl (heq_of_eq (Subtype.ext hi_eq)))
      (fun ji hji ↦ by
        have hj_mem := (Finset.mem_product.mp (Finset.mem_filter.mp hji).1).1
        refine ⟨⟨⟨ji.1, hj_mem⟩, ⟨ji.2, (hmem_valid_t ji.1 ji.2 hj_mem).mp hji⟩⟩,
          Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, Finset.mem_attach _ _⟩, rfl⟩)
      (fun p _ ↦ by
        have hji_v : (p.1.1, p.2.1) ∈ valid := (hmem_valid_t p.1.1 p.2.1 p.1.2).mpr p.2.2
        dsimp only [evalPair]
        rw [dite_eq_left hji_v])
  have hsum_s : ∑ i ∈ (Finset.Ioo (P.minCoord s) (P.maxCoord s)).attach,
      ∑ j ∈ (Finset.Ioo ((P.eraseSlice hs (P.mem_coordRange_of_mem_Ioo i.2)).minCoord t)
        ((P.eraseSlice hs (P.mem_coordRange_of_mem_Ioo i.2)).maxCoord t)).attach,
        F ((P.eraseSlice hs (P.mem_coordRange_of_mem_Ioo i.2)).eraseSlice
          (ht_er (P.mem_coordRange_of_mem_Ioo i.2))
          ((P.eraseSlice hs (P.mem_coordRange_of_mem_Ioo i.2)).mem_coordRange_of_mem_Ioo j.2)) =
      ∑ ji ∈ valid, evalPair ji := by
    have hsig := Finset.sum_sigma
      (Finset.Ioo (P.minCoord s) (P.maxCoord s)).attach
      (fun i ↦ (Finset.Ioo ((P.eraseSlice hs (P.mem_coordRange_of_mem_Ioo i.2)).minCoord t)
        ((P.eraseSlice hs (P.mem_coordRange_of_mem_Ioo i.2)).maxCoord t)).attach)
      (fun p ↦ F ((P.eraseSlice hs (P.mem_coordRange_of_mem_Ioo p.1.2)).eraseSlice
        (ht_er (P.mem_coordRange_of_mem_Ioo p.1.2))
        ((P.eraseSlice hs (P.mem_coordRange_of_mem_Ioo p.1.2)).mem_coordRange_of_mem_Ioo p.2.2)))
    rw [← hsig]
    refine Finset.sum_bij (fun p _ ↦ (p.2.1, p.1.1))
      (fun p _ ↦ (hmem_valid_s p.2.1 p.1.1 p.1.2).mpr p.2.2)
      (fun p₁ _ p₂ _ h ↦ by
        obtain ⟨hj_eq, hi_eq⟩ := Prod.mk.inj h
        have hi' : p₁.1 = p₂.1 := Subtype.ext hi_eq
        cases p₁ with | mk i₁ j₁ =>
        cases p₂ with | mk i₂ j₂ =>
        dsimp at hi' hj_eq
        subst hi'
        exact Sigma.ext rfl (heq_of_eq (Subtype.ext hj_eq)))
      (fun ji hji ↦ by
        have hi_mem := (Finset.mem_product.mp (Finset.mem_filter.mp hji).1).2
        refine ⟨⟨⟨ji.2, hi_mem⟩, ⟨ji.1, (hmem_valid_s ji.1 ji.2 hi_mem).mp hji⟩⟩,
          Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, Finset.mem_attach _ _⟩, rfl⟩)
      (fun p _ ↦ by
        have hji_v : (p.2.1, p.1.1) ∈ valid := (hmem_valid_s p.2.1 p.1.1 p.1.2).mpr p.2.2
        dsimp only [evalPair]
        rw [dite_eq_left hji_v]
        congr 1
        have hj_val := P.mem_coordRange_of_mem_Ioo
          (Finset.mem_product.mp (Finset.mem_filter.mp hji_v).1).1
        have hi_val := (P.eraseSlice ht hj_val).mem_coordRange_of_mem_Ioo
          ((hmem_valid_t p.2.1 p.1.1
            (Finset.mem_product.mp (Finset.mem_filter.mp hji_v).1).1).mp hji_v)
        have hi_s := P.mem_coordRange_of_mem_Ioo p.1.2
        have hj_s := (P.eraseSlice hs hi_s).mem_coordRange_of_mem_Ioo p.2.2
        exact (double_eraseSlice_eq P hst hs ht hj_val (hs_er hj_val) hi_val
          hi_s (ht_er hi_s) hj_s).symm)
  rw [hsum_t, hsum_s]

/-- **Case 3 interior degeneracy correction symmetry**: across all subcases `(3-2-1)`–`(3-2-9)`
and Sub-Case 3.1, the sum of interior slice degeneracy indicators is symmetric in `s` and `t`. -/
theorem sum_interior_deg_indicator_eq
    (F : BasePolymatroid α → MvPolynomial (Fin 2) ℤ)
    (P : BasePolymatroid α) {s t : α} (hst : s ≠ t) (hs : s ∈ P.E) (ht : t ∈ P.E)
    (ht2 : P.minCoord t < P.maxCoord t) (hs2 : P.minCoord s < P.maxCoord s) :
    ∑ j ∈ (Finset.Ioo (P.minCoord t) (P.maxCoord t)).attach,
      (if (P.eraseSlice ht (P.mem_coordRange_of_mem_Ioo j.2)).maxCoord s =
          (P.eraseSlice ht (P.mem_coordRange_of_mem_Ioo j.2)).minCoord s then
        F ((P.eraseSlice ht (P.mem_coordRange_of_mem_Ioo j.2)).delete {s}) else 0) =
    ∑ i ∈ (Finset.Ioo (P.minCoord s) (P.maxCoord s)).attach,
      (if (P.eraseSlice hs (P.mem_coordRange_of_mem_Ioo i.2)).maxCoord t =
          (P.eraseSlice hs (P.mem_coordRange_of_mem_Ioo i.2)).minCoord t then
        F ((P.eraseSlice hs (P.mem_coordRange_of_mem_Ioo i.2)).delete {t}) else 0) := by
  classical
  by_cases h321 : P.rk {s, t} + P.rk (P.E \ {s, t}) = P.rk P.E
  · obtain ⟨hspan, hdel_t⟩ := subcase_3_2_1_props P hst hs ht h321
    have h321_sw : P.rk {t, s} + P.rk (P.E \ {t, s}) = P.rk P.E := by
      rw [Finset.pair_comm t s]
      exact h321
    obtain ⟨_, hdel_s⟩ := subcase_3_2_1_props P hst.symm ht hs h321_sw
    have hlhs : ∑ j ∈ (Finset.Ioo (P.minCoord t) (P.maxCoord t)).attach,
        (if (P.eraseSlice ht (P.mem_coordRange_of_mem_Ioo j.2)).maxCoord s =
            (P.eraseSlice ht (P.mem_coordRange_of_mem_Ioo j.2)).minCoord s then
          F ((P.eraseSlice ht (P.mem_coordRange_of_mem_Ioo j.2)).delete {s}) else 0) =
        ∑ _j ∈ (Finset.Ioo (P.minCoord t) (P.maxCoord t)).attach,
          F ((P.delete {t}).delete {s}) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hdeg := (eraseSlice_maxCoord_eq_minCoord_iff P hst hs ht hs2
        (P.mem_coordRange_of_mem_Ioo j.2)).mpr (Or.inr (Or.inl h321))
      rw [ite_eq_left_iff.mpr fun h ↦ (h hdeg).elim, hdel_t]
    have hrhs : ∑ i ∈ (Finset.Ioo (P.minCoord s) (P.maxCoord s)).attach,
        (if (P.eraseSlice hs (P.mem_coordRange_of_mem_Ioo i.2)).maxCoord t =
            (P.eraseSlice hs (P.mem_coordRange_of_mem_Ioo i.2)).minCoord t then
          F ((P.eraseSlice hs (P.mem_coordRange_of_mem_Ioo i.2)).delete {t}) else 0) =
        ∑ _i ∈ (Finset.Ioo (P.minCoord s) (P.maxCoord s)).attach,
          F ((P.delete {s}).delete {t}) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hdeg := (eraseSlice_maxCoord_eq_minCoord_iff P hst.symm ht hs ht2
        (P.mem_coordRange_of_mem_Ioo i.2)).mpr (Or.inr (Or.inl h321_sw))
      rw [ite_eq_left_iff.mpr fun h ↦ (h hdeg).elim, hdel_s]
    rw [hlhs, hrhs, Finset.sum_const, Finset.sum_const, Finset.card_attach, Finset.card_attach,
      Int.card_Ioo, Int.card_Ioo, delete_delete_comm P t s]
    congr 2
    omega
  · have hlhs : ∑ j ∈ (Finset.Ioo (P.minCoord t) (P.maxCoord t)).attach,
        (if (P.eraseSlice ht (P.mem_coordRange_of_mem_Ioo j.2)).maxCoord s =
            (P.eraseSlice ht (P.mem_coordRange_of_mem_Ioo j.2)).minCoord s then
          F ((P.eraseSlice ht (P.mem_coordRange_of_mem_Ioo j.2)).delete {s}) else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hndeg : ¬ ((P.eraseSlice ht (P.mem_coordRange_of_mem_Ioo j.2)).maxCoord s =
          (P.eraseSlice ht (P.mem_coordRange_of_mem_Ioo j.2)).minCoord s) := by
        rw [eraseSlice_maxCoord_eq_minCoord_iff P hst hs ht hs2]
        have hj_ioo := Finset.mem_Ioo.mp j.2
        rintro (⟨_, hmax⟩ | h3 | ⟨_, hmin⟩)
        · omega
        · exact h321 h3
        · omega
      exact ite_eq_right_iff.mpr fun h ↦ (hndeg h).elim
    have hrhs : ∑ i ∈ (Finset.Ioo (P.minCoord s) (P.maxCoord s)).attach,
        (if (P.eraseSlice hs (P.mem_coordRange_of_mem_Ioo i.2)).maxCoord t =
            (P.eraseSlice hs (P.mem_coordRange_of_mem_Ioo i.2)).minCoord t then
          F ((P.eraseSlice hs (P.mem_coordRange_of_mem_Ioo i.2)).delete {t}) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hndeg : ¬ ((P.eraseSlice hs (P.mem_coordRange_of_mem_Ioo i.2)).maxCoord t =
          (P.eraseSlice hs (P.mem_coordRange_of_mem_Ioo i.2)).minCoord t) := by
        rw [eraseSlice_maxCoord_eq_minCoord_iff P hst.symm ht hs ht2]
        have hi_ioo := Finset.mem_Ioo.mp i.2
        rintro (⟨_, hmax⟩ | h3 | ⟨_, hmin⟩)
        · omega
        · rw [Finset.pair_comm t s] at h3
          exact h321 h3
        · omega
      exact ite_eq_right_iff.mpr fun h ↦ (hndeg h).elim
    rw [hlhs, hrhs]

end DoubleSliceFibers

end Papers.arxiv_2510_11046
