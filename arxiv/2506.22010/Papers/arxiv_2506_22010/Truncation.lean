module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Bentert, Fedor V. Fomin, Petr A.
   Golovach, Laure Morelle, "Fault-Tolerant Matroid Bases", arXiv:2506.22010,
   https://arxiv.org/abs/2506.22010. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Matroid.IndepAxioms
public import PaperLib.Combinatorics.Matroid.Rank

/-!
# Matroid Rank Truncation

Self-contained rank-`s` truncation `truncateMatroid M s` of a matroid `M : Matroid α`, used in
`PartitionMatroid` (Proposition 2 greedy optimality) and `ParameterizedHardness` (Proposition 1
reduction from `Rank h-Reduction`).

## Main definitions

- `truncateMatroid`: rank-`s` truncation of `M`, whose independent sets are the `M`-independent
  sets of `ℕ∞`-cardinality at most `s`.

## Main results

- `truncateMatroid_ground`, `truncateMatroid_indep_iff`: ground set and independence
  characterizations.
- `truncateMatroid_eRk_eq`, `truncateMatroid_eRank_eq`, `truncateMatroid_rk_eq`,
  `truncateMatroid_rank_eq`, `truncateMatroid_delete`: rank and deletion formulas.
-/

public section

open Set
open scoped Matroid

namespace Papers.arxiv_2506_22010

section Truncation

variable {α : Type*} {M : Matroid α} {I X D : Set α} {s : ℕ}

/-- The rank-`s` truncation of a matroid `M : Matroid α`: ground set `M.E`, independent sets
`{I | M.Indep I ∧ I.encard ≤ s}`. -/
def truncateMatroid (M : Matroid α) (s : ℕ) : Matroid α :=
  (IndepMatroid.ofBddAugment M.E (fun I ↦ M.Indep I ∧ I.encard ≤ s)
    ⟨M.empty_indep, by simp⟩
    (fun _ _ hJ hIJ ↦ ⟨hJ.1.subset hIJ, (encard_le_encard hIJ).trans hJ.2⟩)
    (fun {I J} hI hJ hIJ ↦ by
      obtain ⟨e, ⟨heJ, heI⟩, hins⟩ := hI.1.exists_insert_of_encard_lt hJ.1 hIJ
      exact ⟨e, heJ, heI, hins,
        (encard_insert_of_notMem heI).trans_le (Order.add_one_le_of_lt (hIJ.trans_le hJ.2))⟩)
    ⟨s, fun _ hI ↦ hI.2⟩ (fun _ hI ↦ hI.1.subset_ground)).matroid

/-- Ground set of `truncateMatroid M s`. -/
@[simp] theorem truncateMatroid_ground (M : Matroid α) (s : ℕ) :
    (truncateMatroid M s).E = M.E := by
  rfl

/-- Independence characterization of `truncateMatroid M s`. -/
theorem truncateMatroid_indep_iff :
    (truncateMatroid M s).Indep I ↔ M.Indep I ∧ I.encard ≤ s := by
  rfl

/-- Every rank-`s` truncation `truncateMatroid M s` has finite rank. -/
theorem truncateMatroid_rankFinite (M : Matroid α) (s : ℕ) : (truncateMatroid M s).RankFinite := by
  dsimp [truncateMatroid]
  infer_instance

/-- The rank-`s` truncation of a finite matroid is finite. -/
theorem truncateMatroid_finite (M : Matroid α) [M.Finite] (s : ℕ) :
    (truncateMatroid M s).Finite :=
  ⟨M.ground_finite⟩

/-- Extended subset rank formula: `(truncateMatroid M s).eRk X = min (M.eRk X) s`. -/
theorem truncateMatroid_eRk_eq (M : Matroid α) (s : ℕ) (X : Set α) :
    (truncateMatroid M s).eRk X = min (M.eRk X) s := by
  refine le_antisymm
    (le_min (Matroid.eRk_le_iff.mpr fun I hIX hI ↦
        (truncateMatroid_indep_iff.mp hI).1.encard_le_eRk_of_subset hIX)
      (Matroid.eRk_le_iff.mpr fun _ _ hI ↦ (truncateMatroid_indep_iff.mp hI).2)) ?_
  obtain ⟨I, hIX, hI, hIcard⟩ := Matroid.le_eRk_iff.mp (min_le_left (M.eRk X) (s : ℕ∞))
  exact Matroid.le_eRk_iff.mpr
    ⟨I, hIX, truncateMatroid_indep_iff.mpr ⟨hI, hIcard.trans_le (min_le_right _ _)⟩, hIcard⟩

/-- Extended ambient rank formula: `(truncateMatroid M s).eRank = min M.eRank s`. -/
theorem truncateMatroid_eRank_eq (M : Matroid α) (s : ℕ) :
    (truncateMatroid M s).eRank = min M.eRank s := by
  rw [Matroid.eRank_def, truncateMatroid_ground, truncateMatroid_eRk_eq, Matroid.eRk_ground]

/-- Natural-number subset rank formula for `truncateMatroid` in a finite-rank matroid. -/
theorem truncateMatroid_rk_eq (M : Matroid α) [M.RankFinite] (s : ℕ) (X : Set α) :
    (truncateMatroid M s).rk X = min (M.rk X) s := by
  rw [Matroid.rk_def, truncateMatroid_eRk_eq, ← M.cast_rk_eq (M.isRkFinite_set X)]
  rcases le_total (M.rk X) s with hle | hle
  · rw [min_eq_left (Nat.cast_le.mpr hle), min_eq_left hle, ENat.toNat_natCast]
  · rw [min_eq_right (Nat.cast_le.mpr hle), min_eq_right hle, ENat.toNat_natCast]

/-- Natural-number ambient rank formula for `truncateMatroid` in a finite-rank matroid. -/
theorem truncateMatroid_rank_eq (M : Matroid α) [M.RankFinite] (s : ℕ) :
    (truncateMatroid M s).rank = min M.rank s := by
  rw [Matroid.rank_def, truncateMatroid_eRank_eq, ← M.cast_rank_eq]
  rcases le_total M.rank s with hle | hle
  · rw [min_eq_left (Nat.cast_le.mpr hle), min_eq_left hle, ENat.toNat_natCast]
  · rw [min_eq_right (Nat.cast_le.mpr hle), min_eq_right hle, ENat.toNat_natCast]

/-- Deletion commutes with rank truncation:
`(truncateMatroid M s) ＼ D = truncateMatroid (M ＼ D) s`. -/
theorem truncateMatroid_delete (M : Matroid α) (s : ℕ) (D : Set α) :
    (truncateMatroid M s) ＼ D = truncateMatroid (M ＼ D) s := by
  refine Matroid.ext_indep (by simp) fun I _ ↦ ?_
  simp only [Matroid.delete_indep_iff, truncateMatroid_indep_iff]
  tauto

end Truncation

end Papers.arxiv_2506_22010
