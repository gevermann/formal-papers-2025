module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaimei Huang, Sherry H. F. Yan, "Further
   results on $r$-Euler-Mahonian statistics", arXiv:2501.12083,
   https://arxiv.org/abs/2501.12083v1, DOI: https://doi.org/10.1016/j.aam.2025.102882. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_12083.ListPermHelpers

/-!
# The Map $\gamma_{n,g,\ell}$ and Its Excedance Preservation for `arxiv-2501.12083`

This module constructs the bijection component $\gamma_{m+1,g,\ell}$ (`gammaMap`) on
`InDomainZ g ℓ hg hℓ hn` via its four-step decomposition (`gammaStep1`, `gammaStep2`,
`gammaStep3`, `gammaAt`), reusing `permOfListPerm`, `moveIdxPerm`, `leftAddExcl`, and
`rotDownPerm` from `ListPermHelpers`, establishes Facts $1''$--$5''$ and the Step 3--4
invariance lemmas, and proves the excedance-preservation half of Lemma 3.6
(`gapLevelExc_gammaMap`). The Denert-increment half (`gapLevelDen_gammaMap`) is proved in
`GammaDen`.

## Main declarations

* `gammaStep1`, `gammaIList`, `gammaJList`, `gammaL1`, `gammaL2`, `gammaStep2Perm`,
  `gammaStep2`, `gammaKList`, `gammaStep3Target`, `gammaStep3Perm`, `gammaStep3`, `gammaAt`,
  `gammaMap`: four-step construction of $\gamma_{m+1,g,\ell}$.
* `gammaStep2_apply_Iext_val`, `gammaStep2_apply_Iext_not_excp`, `gammaStep2_map_J`: Step 2
  evaluation API.
* `gammaStep2_fact1`, `gammaStep2_fact2`, `gammaStep2_fact3`, `gammaStep2_fact4`,
  `gapLevelExcp_gammaStep2`, `mem_gapLevelExcp_add_gammaStep2_iff`, `gammaStep2_fact5`:
  Facts $1''$--$5''$ and excedance characterizations for Step 2.
* `gapLevelExcp_gammaStep3`, `gapLevelExcp_add_gammaStep3`, `gapLevelExcl_add_gammaStep3`,
  `gapLevelExcp_gammaAt`, `gapLevelExcp_add_gammaAt`, `gapLevelExcl_add_gammaAt`,
  `leftAddExcl_gammaAt`, `gammaAt_apply_step3Target`, `gapLevelExc_gammaMap`: Step 3--4
  preservation and excedance preservation along $\gamma_{m+1,g,\ell}$.

## Source correspondence

- `main.tex` (`arXiv:2501.12083v1`):
  - L903--938: definition of $\gamma_{n,g,\ell}$ (Steps 1--4).
  - L966--976, L1014--1061: Facts $1''$--$5''$
    and `gapLevelExc_gammaMap` (`\label{gammare2}` is in `GammaDen`).

## Formalization Notes

None for the definitions and theorems in this module (see `Step1Counting` for the level-bound
note on `\label{lemgamma2}`).
-/

public section

namespace Papers.arxiv_2501_12083

open Equiv

/-! ### Section 1: Construction of $\gamma_{m+1,g,\ell}$ (Steps 1--4) -/

section GammaDef

variable {m : ℕ}

/-- Step 1 intermediate permutation on `Fin (m + 1)`: inserts `minAddLevelLetter π g ℓ` at
position `⟨ℓ - 1, _⟩` and places `shiftAddLevelVal π g ℓ` at all other positions. -/
noncomputable def gammaStep1 (π : Perm (Fin m)) (g ℓ : ℕ) (hg : 1 ≤ g)
    (hn : g + ℓ ≤ m + 1) : Perm (Fin (m + 1)) :=
  (shiftAddLevelCycle π g ℓ) * (Perm.insertMaxPerm ⟨ℓ - 1, by omega⟩ π)

theorem gammaStep1_def (π : Perm (Fin m)) (g ℓ : ℕ) (hg : 1 ≤ g) (hn : g + ℓ ≤ m + 1) :
    gammaStep1 π g ℓ hg hn =
      (shiftAddLevelCycle π g ℓ) * (Perm.insertMaxPerm ⟨ℓ - 1, by omega⟩ π) := by rfl

@[simp, grind =]
theorem gammaStep1_apply_ell0 (π : Perm (Fin m)) (g ℓ : ℕ) (hg : 1 ≤ g)
    (hn : g + ℓ ≤ m + 1) :
    gammaStep1 π g ℓ hg hn ⟨ℓ - 1, by omega⟩ = minAddLevelLetter π g ℓ := by
  rw [gammaStep1_def, Perm.mul_apply, Perm.insertMaxPerm_apply_self, minAddLevelLetter_def]

theorem gammaStep1_apply_castSucc (π : Perm (Fin m)) (g ℓ : ℕ) (hg : 1 ≤ g)
    (hn : g + ℓ ≤ m + 1) {i : Fin m} (hi : i.val < ℓ - 1) :
    gammaStep1 π g ℓ hg hn i.castSucc = shiftAddLevelVal π g ℓ i := by
  have hlt : i.castSucc < (⟨ℓ - 1, by omega⟩ : Fin (m + 1)) := hi
  rw [gammaStep1_def, Perm.mul_apply, ← Fin.succAbove_of_castSucc_lt _ i hlt,
    Perm.insertMaxPerm_apply_succAbove, shiftAddLevelVal_def]

theorem gammaStep1_apply_succ (π : Perm (Fin m)) (g ℓ : ℕ) (hg : 1 ≤ g)
    (hn : g + ℓ ≤ m + 1) {i : Fin m} (hi : ℓ - 1 ≤ i.val) :
    gammaStep1 π g ℓ hg hn i.succ = shiftAddLevelVal π g ℓ i := by
  have hle : (⟨ℓ - 1, by omega⟩ : Fin (m + 1)) ≤ i.castSucc := hi
  rw [gammaStep1_def, Perm.mul_apply, ← Fin.succAbove_of_le_castSucc _ i hle,
    Perm.insertMaxPerm_apply_succAbove, shiftAddLevelVal_def]

theorem gammaStep1_apply_succAbove (π : Perm (Fin m)) (g ℓ : ℕ) (hg : 1 ≤ g)
    (hn : g + ℓ ≤ m + 1) (i : Fin m) :
    gammaStep1 π g ℓ hg hn ((⟨ℓ - 1, by omega⟩ : Fin (m + 1)).succAbove i) =
      shiftAddLevelVal π g ℓ i := by
  rw [gammaStep1_def, Perm.mul_apply, Perm.insertMaxPerm_apply_succAbove, shiftAddLevelVal_def]

/-- Decreasing list `I = [i_1, ..., i_k]` of non-`(g, ℓ)`-excedance indices `i : Fin m` with
`(π x).val + 1 - g ≤ i.val < ℓ - 1`. -/
def gammaIList (π : Perm (Fin m)) (g ℓ : ℕ) (x : Fin m) : List (Fin m) :=
  ((Finset.univ.filter fun i : Fin m ↦
    (π x).val + 1 - g ≤ i.val ∧ i.val < ℓ - 1 ∧
      i ∉ π.gGapLevelExcedanceLetterPos g ℓ).sort (· ≤ ·)).reverse

theorem gammaIList_def (π : Perm (Fin m)) (g ℓ : ℕ) (x : Fin m) :
    gammaIList π g ℓ x =
      ((Finset.univ.filter fun i : Fin m ↦
        (π x).val + 1 - g ≤ i.val ∧ i.val < ℓ - 1 ∧
          i ∉ π.gGapLevelExcedanceLetterPos g ℓ).sort (· ≤ ·)).reverse := by rfl

@[grind =]
theorem mem_gammaIList_iff (π : Perm (Fin m)) (g ℓ : ℕ) (x i : Fin m) :
    i ∈ gammaIList π g ℓ x ↔
      (π x).val + 1 - g ≤ i.val ∧ i.val < ℓ - 1 ∧
        i ∉ π.gGapLevelExcedanceLetterPos g ℓ := by
  simp only [gammaIList_def, List.mem_reverse, Finset.mem_sort, Finset.mem_filter,
    Finset.mem_univ, true_and]

theorem nodup_gammaIList (π : Perm (Fin m)) (g ℓ : ℕ) (x : Fin m) :
    (gammaIList π g ℓ x).Nodup := by
  rw [gammaIList_def, List.nodup_reverse]; exact (Finset.sortedLT_sort _).nodup

theorem pairwise_gt_gammaIList (π : Perm (Fin m)) (g ℓ : ℕ) (x : Fin m) :
    (gammaIList π g ℓ x).Pairwise (· > ·) := by
  rw [gammaIList_def, List.pairwise_reverse]; exact (Finset.sortedLT_sort _).pairwise

/-- Increasing list `J = [j_1, ..., j_a]` of `(g, ℓ)`-excedance indices `j : Fin m` with
`j.val < (π x).val + 1 - g`, `(π x).val ≤ (π j).val`, and `(π j).val + 1 < g + ℓ`. -/
def gammaJList (π : Perm (Fin m)) (g ℓ : ℕ) (x : Fin m) : List (Fin m) :=
  (Finset.univ.filter fun j : Fin m ↦
    j.val < (π x).val + 1 - g ∧ j ∈ π.gGapLevelExcedanceLetterPos g ℓ ∧
      (π x).val ≤ (π j).val ∧ (π j).val + 1 < g + ℓ).sort (· ≤ ·)

theorem gammaJList_def (π : Perm (Fin m)) (g ℓ : ℕ) (x : Fin m) :
    gammaJList π g ℓ x =
      (Finset.univ.filter fun j : Fin m ↦
        j.val < (π x).val + 1 - g ∧ j ∈ π.gGapLevelExcedanceLetterPos g ℓ ∧
          (π x).val ≤ (π j).val ∧ (π j).val + 1 < g + ℓ).sort (· ≤ ·) := by rfl

@[grind =]
theorem mem_gammaJList_iff (π : Perm (Fin m)) (g ℓ : ℕ) (x j : Fin m) :
    j ∈ gammaJList π g ℓ x ↔
      j.val < (π x).val + 1 - g ∧ j ∈ π.gGapLevelExcedanceLetterPos g ℓ ∧
        (π x).val ≤ (π j).val ∧ (π j).val + 1 < g + ℓ := by
  simp only [gammaJList_def, Finset.mem_sort, Finset.mem_filter, Finset.mem_univ, true_and]

theorem nodup_gammaJList (π : Perm (Fin m)) (g ℓ : ℕ) (x : Fin m) :
    (gammaJList π g ℓ x).Nodup := by
  rw [gammaJList_def]; exact (Finset.sortedLT_sort _).nodup

theorem sortedLT_gammaJList (π : Perm (Fin m)) (g ℓ : ℕ) (x : Fin m) :
    (gammaJList π g ℓ x).SortedLT := by
  rw [gammaJList_def]; exact Finset.sortedLT_sort _

theorem mem_gammaJList_self {π : Perm (Fin m)} {g ℓ : ℕ} (_hg : 1 ≤ g) {x : Fin m}
    (hx : x ∈ prefixC π g ℓ) : x ∈ gammaJList π g ℓ x := by
  rw [mem_prefixC_iff, Perm.mem_gGapLevelExcedanceLetterPos_iff] at hx
  rw [mem_gammaJList_iff, Perm.mem_gGapLevelExcedanceLetterPos_iff]
  exact ⟨by omega, hx.1, le_rfl, hx.2.1⟩

/-- Source list `ℓ₀ :: I.map Fin.castSucc ++ J.map Fin.castSucc` for Step 2. -/
def gammaL1 (π : Perm (Fin m)) (g ℓ : ℕ) (hg : 1 ≤ g) (hn : g + ℓ ≤ m + 1)
    (x : Fin m) : List (Fin (m + 1)) :=
  (⟨ℓ - 1, by omega⟩ : Fin (m + 1)) ::
    ((gammaIList π g ℓ x).map Fin.castSucc ++ (gammaJList π g ℓ x).map Fin.castSucc)

theorem gammaL1_def (π : Perm (Fin m)) (g ℓ : ℕ) (hg : 1 ≤ g) (hn : g + ℓ ≤ m + 1)
    (x : Fin m) :
    gammaL1 π g ℓ hg hn x =
      (⟨ℓ - 1, by omega⟩ : Fin (m + 1)) ::
        ((gammaIList π g ℓ x).map Fin.castSucc ++ (gammaJList π g ℓ x).map Fin.castSucc) := by
  rfl

/-- Target list `I.map Fin.castSucc ++ [x.castSucc] ++ ((J.map Fin.castSucc).eraseIdx p).insertIdx
(a - 1 - p) ℓ₀` for Step 2, where `p = J.idxOf x` and `a = J.length`. -/
def gammaL2 (π : Perm (Fin m)) (g ℓ : ℕ) (hg : 1 ≤ g) (hn : g + ℓ ≤ m + 1)
    (x : Fin m) : List (Fin (m + 1)) :=
  let J := gammaJList π g ℓ x
  (gammaIList π g ℓ x).map Fin.castSucc ++ [x.castSucc] ++
    (((J.map Fin.castSucc).eraseIdx (J.idxOf x)).insertIdx
      (J.length - 1 - J.idxOf x) ⟨ℓ - 1, by omega⟩)

theorem gammaL2_def (π : Perm (Fin m)) (g ℓ : ℕ) (hg : 1 ≤ g) (hn : g + ℓ ≤ m + 1)
    (x : Fin m) :
    gammaL2 π g ℓ hg hn x =
      let J := gammaJList π g ℓ x
      (gammaIList π g ℓ x).map Fin.castSucc ++ [x.castSucc] ++
        (((J.map Fin.castSucc).eraseIdx (J.idxOf x)).insertIdx
          (J.length - 1 - J.idxOf x) ⟨ℓ - 1, by omega⟩) := by
  rfl

theorem gammaL1_nodup (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g) (hn : g + ℓ ≤ m + 1)
    {x : Fin m} (hx : x ∈ prefixC π g ℓ) : (gammaL1 π g ℓ hg hn x).Nodup := by
  have hxC := (mem_prefixC_iff π g ℓ x).mp hx
  have hI : ((gammaIList π g ℓ x).map Fin.castSucc).Nodup :=
    (nodup_gammaIList π g ℓ x).map (Fin.castSucc_injective _)
  have hJ : ((gammaJList π g ℓ x).map Fin.castSucc).Nodup :=
    (nodup_gammaJList π g ℓ x).map (Fin.castSucc_injective _)
  have hd : ((gammaIList π g ℓ x).map Fin.castSucc).Disjoint
      ((gammaJList π g ℓ x).map Fin.castSucc) := by
    intro z hzI hzJ; rw [List.mem_map] at hzI hzJ
    obtain ⟨i, hi, rfl⟩ := hzI; obtain ⟨j, hj, heq⟩ := hzJ
    rw [mem_gammaIList_iff] at hi; rw [mem_gammaJList_iff] at hj
    have hv := Fin.castSucc_inj.mp heq; subst hv; omega
  rw [gammaL1_def, List.nodup_cons]
  refine ⟨fun hm ↦ ?_, hI.append hJ hd⟩
  rw [List.mem_append, List.mem_map, List.mem_map] at hm
  rcases hm with ⟨i, hi, heq⟩ | ⟨j, hj, heq⟩
  · rw [mem_gammaIList_iff] at hi
    have hv := congrArg Fin.val heq; simp only [Fin.val_castSucc] at hv; omega
  · rw [mem_gammaJList_iff] at hj
    have hv := congrArg Fin.val heq; simp only [Fin.val_castSucc] at hv; omega

theorem gammaL1_perm_gammaL2 (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g)
    (hn : g + ℓ ≤ m + 1) {x : Fin m} (hx : x ∈ prefixC π g ℓ) :
    (gammaL1 π g ℓ hg hn x).Perm (gammaL2 π g ℓ hg hn x) := by
  let J := gammaJList π g ℓ x; let p := J.idxOf x; let a := J.length
  let ℓ₀ : Fin (m + 1) := ⟨ℓ - 1, by omega⟩
  have hp : p < a := List.idxOf_lt_length_of_mem (mem_gammaJList_self hg hx)
  have hJp : p < (J.map Fin.castSucc).length := by rw [List.length_map]; exact hp
  have hJgp : (J.map Fin.castSucc)[p] = x.castSucc := by simp [List.getElem_idxOf hp, p]
  have hle : a - 1 - p ≤ ((J.map Fin.castSucc).eraseIdx p).length := by
    rw [List.length_eraseIdx, List.length_map, ite_eq_left hp]; omega
  have h1 : (((J.map Fin.castSucc).eraseIdx p).insertIdx (a - 1 - p) ℓ₀).Perm
      (ℓ₀ :: (J.map Fin.castSucc).eraseIdx p) := List.perm_insertIdx _ _ hle
  have h2 : (J.map Fin.castSucc).Perm (x.castSucc :: (J.map Fin.castSucc).eraseIdx p) := by
    have hnd : (J.map Fin.castSucc).Nodup :=
      (nodup_gammaJList π g ℓ x).map (Fin.castSucc_injective _)
    rw [← hnd.erase_getElem p hJp, hJgp]
    exact List.perm_cons_erase (hJgp ▸ List.getElem_mem hJp)
  have h3 : (ℓ₀ :: ((gammaIList π g ℓ x).map Fin.castSucc ++
      (x.castSucc :: (J.map Fin.castSucc).eraseIdx p))).Perm
      ((gammaIList π g ℓ x).map Fin.castSucc ++ [x.castSucc] ++
        (ℓ₀ :: (J.map Fin.castSucc).eraseIdx p)) := by
    simpa [List.append_assoc] using
      (List.perm_middle (a := ℓ₀)
        (l₁ := (gammaIList π g ℓ x).map Fin.castSucc ++ [x.castSucc])
        (l₂ := (J.map Fin.castSucc).eraseIdx p)).symm
  rw [gammaL1_def, gammaL2_def]
  exact ((List.Perm.cons ℓ₀ ((List.Perm.refl _).append h2)).trans h3).trans
    ((List.Perm.refl _).append h1.symm)

/-- Step 2 permutation factor $P_2 \in \mathfrak{S}_{m+1}$. -/
def gammaStep2Perm (π : Perm (Fin m)) (g ℓ : ℕ) (hg : 1 ≤ g) (hn : g + ℓ ≤ m + 1)
    (x : Fin m) (hx : x ∈ prefixC π g ℓ) : Perm (Fin (m + 1)) :=
  permOfListPerm (gammaL1 π g ℓ hg hn x) (gammaL2 π g ℓ hg hn x)
    (gammaL1_nodup π hg hn hx) (gammaL1_perm_gammaL2 π hg hn hx)

theorem gammaStep2Perm_def (π : Perm (Fin m)) (g ℓ : ℕ) (hg : 1 ≤ g) (hn : g + ℓ ≤ m + 1)
    (x : Fin m) (hx : x ∈ prefixC π g ℓ) :
    gammaStep2Perm π g ℓ hg hn x hx =
      permOfListPerm (gammaL1 π g ℓ hg hn x) (gammaL2 π g ℓ hg hn x)
        (gammaL1_nodup π hg hn hx) (gammaL1_perm_gammaL2 π hg hn hx) := by rfl

/-- Step 2 permutation $\theta = \tau_0 \cdot P_2 \in \mathfrak{S}_{m+1}$. -/
noncomputable def gammaStep2 (π : Perm (Fin m)) (g ℓ : ℕ) (hg : 1 ≤ g)
    (hn : g + ℓ ≤ m + 1) (x : Fin m) (hx : x ∈ prefixC π g ℓ) : Perm (Fin (m + 1)) :=
  gammaStep1 π g ℓ hg hn * gammaStep2Perm π g ℓ hg hn x hx

theorem gammaStep2_def (π : Perm (Fin m)) (g ℓ : ℕ) (hg : 1 ≤ g) (hn : g + ℓ ≤ m + 1)
    (x : Fin m) (hx : x ∈ prefixC π g ℓ) :
    gammaStep2 π g ℓ hg hn x hx =
      gammaStep1 π g ℓ hg hn * gammaStep2Perm π g ℓ hg hn x hx := by rfl

private lemma mem_gammaL1_iff (π : Perm (Fin m)) (g ℓ : ℕ) (hg : 1 ≤ g)
    (hn : g + ℓ ≤ m + 1) (x : Fin m) (z : Fin (m + 1)) :
    z ∈ gammaL1 π g ℓ hg hn x ↔
      z = ⟨ℓ - 1, by omega⟩ ∨
        ∃ i : Fin m, i.castSucc = z ∧ (i ∈ gammaIList π g ℓ x ∨ i ∈ gammaJList π g ℓ x) := by
  simp only [gammaL1_def, List.mem_cons, List.mem_append, List.mem_map]
  constructor
  · rintro (rfl | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨i, rfl, Or.inl hi⟩
    · exact Or.inr ⟨j, rfl, Or.inr hj⟩
  · rintro (rfl | ⟨i, rfl, hi | hj⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨i, hi, rfl⟩)
    · exact Or.inr (Or.inr ⟨i, hj, rfl⟩)

theorem gammaStep2_apply_Iext (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g)
    (hn : g + ℓ ≤ m + 1) {x : Fin m} (hx : x ∈ prefixC π g ℓ) {r : ℕ}
    (hr : r < (gammaIList π g ℓ x).length + 1) :
    gammaStep2 π g ℓ hg hn x hx
      (((⟨ℓ - 1, by omega⟩ : Fin (m + 1)) ::
        (gammaIList π g ℓ x).map Fin.castSucc)[r]'(by
          simp only [List.length_cons, List.length_map]; omega)) =
      gammaStep1 π g ℓ hg hn
        (((gammaIList π g ℓ x).map Fin.castSucc ++ [x.castSucc])[r]'(by
          simp only [List.length_append, List.length_map, List.length_cons]; omega)) := by
  have hr1 : r < (gammaL1 π g ℓ hg hn x).length := by
    simp only [gammaL1_def, List.length_cons, List.length_append, List.length_map]; omega
  have hL1 : (gammaL1 π g ℓ hg hn x)[r]'hr1 =
      ((⟨ℓ - 1, by omega⟩ : Fin (m + 1)) :: (gammaIList π g ℓ x).map Fin.castSucc)[r]'(by
        simp only [List.length_cons, List.length_map]; omega) := by
    rw [← Option.some.injEq, ← List.getElem?_eq_getElem hr1,
      ← List.getElem?_eq_getElem (by simp only [List.length_cons, List.length_map]; omega)]
    cases r with
    | zero => simp [gammaL1_def]
    | succ r =>
      have hr' : r < ((gammaIList π g ℓ x).map Fin.castSucc).length := by
        rw [List.length_map]; omega
      simp only [gammaL1_def, List.getElem?_cons_succ]
      rw [List.getElem?_append_left hr']
  have hL2 : (gammaL2 π g ℓ hg hn x)[r]'((gammaL1_perm_gammaL2 π hg hn hx).length_eq ▸ hr1) =
      ((gammaIList π g ℓ x).map Fin.castSucc ++ [x.castSucc])[r]'(by
        simp only [List.length_append, List.length_map, List.length_cons]; omega) := by
    have hr2 : r < ((gammaIList π g ℓ x).map Fin.castSucc ++ [x.castSucc]).length := by
      simp only [List.length_append, List.length_map, List.length_cons]; omega
    rw [← Option.some.injEq,
      ← List.getElem?_eq_getElem ((gammaL1_perm_gammaL2 π hg hn hx).length_eq ▸ hr1),
      ← List.getElem?_eq_getElem hr2, gammaL2_def, List.getElem?_append_left hr2]
  rw [gammaStep2_def, Perm.mul_apply, gammaStep2Perm_def, ← hL1,
    permOfListPerm_apply_getElem _ _ _ _ hr1, hL2]

theorem gammaStep2_apply_Iext_val (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g)
    (hn : g + ℓ ≤ m + 1) {x : Fin m} (hx : x ∈ prefixC π g ℓ) {r : ℕ}
    (hr : r < (gammaIList π g ℓ x).length + 1) :
    let I := gammaIList π g ℓ x
    let z : Fin (m + 1) :=
      ((⟨ℓ - 1, by omega⟩ : Fin (m + 1)) :: I.map Fin.castSucc)[r]'(by
        simp only [List.length_cons, List.length_map, I]; omega)
    gammaStep2 π g ℓ hg hn x hx z =
      if h : r < I.length then (π (I[r]'h)).castSucc else (π x).castSucc := by
  intro I z
  have hxC := (mem_prefixC_iff π g ℓ x).mp hx
  rw [gammaStep2_apply_Iext π hg hn hx hr]
  split_ifs with hrI
  · have hlt_len : r < (I.map Fin.castSucc).length := by simpa using hrI
    rw [List.getElem_append_left hlt_len, List.getElem_map]
    have hiI := (mem_gammaIList_iff π g ℓ x _).mp (List.getElem_mem hrI)
    rw [gammaStep1_apply_castSucc π g ℓ hg hn hiI.2.1, shiftAddLevelVal_of_not_excp]
    intro hm; rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at hm; exact hiI.2.2
      ((Perm.mem_gGapLevelExcedanceLetterPos_iff π g ℓ _).mpr ⟨hm.1, by omega⟩)
  · have hIlen : I.length = (gammaIList π g ℓ x).length := rfl
    have hreq : r = I.length := by omega
    subst hreq
    have hlen_m : ((gammaIList π g ℓ x).map Fin.castSucc).length = I.length := by simp [I]
    rw [List.getElem_append_right hlen_m.le]
    simp only [hlen_m, Nat.sub_self, List.getElem_singleton]
    rw [gammaStep1_apply_castSucc π g ℓ hg hn (by omega), shiftAddLevelVal_of_not_excp]
    intro hm; rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at hm; omega

theorem gammaStep2_apply_Iext_not_excp (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g)
    (hn : g + ℓ ≤ m + 1) {x : Fin m} (hx : x ∈ prefixC π g ℓ) {r : ℕ}
    (hr : r < (gammaIList π g ℓ x).length + 1) :
    let I := gammaIList π g ℓ x
    let z : Fin (m + 1) :=
      ((⟨ℓ - 1, by omega⟩ : Fin (m + 1)) :: I.map Fin.castSucc)[r]'(by
        simp only [List.length_cons, List.length_map, I]; omega)
    z ∉ (gammaStep2 π g ℓ hg hn x hx).gGapLevelExcedanceLetterPos g ℓ := by
  intro I z
  have hxC := (mem_prefixC_iff π g ℓ x).mp hx
  have hxE := (Perm.mem_gGapLevelExcedanceLetterPos_iff π g ℓ x).mp hxC.1
  rw [Perm.mem_gGapLevelExcedanceLetterPos_iff, gammaStep2_apply_Iext_val π hg hn hx hr]
  split_ifs with hrI
  · have hiI := (mem_gammaIList_iff π g ℓ x _).mp (List.getElem_mem hrI)
    have hnot := hiI.2.2; rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at hnot
    have hzval : (I[r]'hrI).val < z.val := by
      cases r with
      | zero => dsimp only [z]; simp only [List.getElem_cons_zero]; exact hiI.2.1
      | succ k =>
        have hk : k < (gammaIList π g ℓ x).length := by omega
        have hgt := List.pairwise_iff_getElem.mp (pairwise_gt_gammaIList π g ℓ x) k (k + 1)
          hk hrI (Nat.lt_succ_self k)
        dsimp only [z, I]
        rw [List.getElem_cons_succ, List.getElem_map, Fin.val_castSucc]
        exact hgt
    dsimp only [I] at hzval ⊢; rw [Fin.val_castSucc]; omega
  · have hIlen : I.length = (gammaIList π g ℓ x).length := rfl
    have hreq : r = I.length := by omega
    have hz_ge : (π x).val + 1 - g ≤ z.val := by
      cases r with
      | zero => simp only [List.getElem_cons_zero, z]; omega
      | succ k =>
        have hk : k < I.length := by omega
        simpa [z] using ((mem_gammaIList_iff π g ℓ x _).mp (List.getElem_mem hk)).1
    rw [Fin.val_castSucc]; omega

theorem gammaStep2_apply_J (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g)
    (hn : g + ℓ ≤ m + 1) {x : Fin m} (hx : x ∈ prefixC π g ℓ) {r : ℕ}
    (hr : r < (gammaJList π g ℓ x).length) :
    gammaStep2 π g ℓ hg hn x hx ((gammaJList π g ℓ x)[r]).castSucc =
      gammaStep1 π g ℓ hg hn
        ((((((gammaJList π g ℓ x).map Fin.castSucc).eraseIdx
          ((gammaJList π g ℓ x).idxOf x)).insertIdx
            ((gammaJList π g ℓ x).length - 1 - (gammaJList π g ℓ x).idxOf x)
            ⟨ℓ - 1, by omega⟩)[r]'(by
          have hp := List.idxOf_lt_length_of_mem (mem_gammaJList_self hg hx)
          rw [List.length_insertIdx, List.length_eraseIdx, List.length_map]
          split_ifs <;> omega))) := by
  let I := gammaIList π g ℓ x; let J := gammaJList π g ℓ x; let idx := I.length + 1 + r
  have hidx1 : idx < (gammaL1 π g ℓ hg hn x).length := by
    simp only [gammaL1_def, List.length_cons, List.length_append, List.length_map, I, idx]; omega
  have hL1 : (gammaL1 π g ℓ hg hn x)[idx]'hidx1 = (J[r]).castSucc := by
    have h1 : idx = (I.length + r) + 1 := by omega
    rw [← Option.some.injEq, ← List.getElem?_eq_getElem hidx1, gammaL1_def, h1,
      List.getElem?_cons_succ]
    have hI_len : (I.map Fin.castSucc).length ≤ I.length + r := by simp [I]
    have hlen_app : I.length + r < (I.map Fin.castSucc ++ J.map Fin.castSucc).length := by
      simp [I, J, hr]
    rw [List.getElem?_eq_getElem hlen_app, List.getElem_append_right hI_len]
    simp [I, J]
  have hr2 : r < (((J.map Fin.castSucc).eraseIdx (J.idxOf x)).insertIdx
      (J.length - 1 - J.idxOf x) ⟨ℓ - 1, by omega⟩).length := by
    have hp := List.idxOf_lt_length_of_mem (mem_gammaJList_self hg hx)
    rw [List.length_insertIdx, List.length_eraseIdx, List.length_map]
    have hJ : J.length = (gammaJList π g ℓ x).length := rfl
    split_ifs <;> omega
  have hL2 : (gammaL2 π g ℓ hg hn x)[idx]'((gammaL1_perm_gammaL2 π hg hn hx).length_eq ▸ hidx1) =
      (((J.map Fin.castSucc).eraseIdx (J.idxOf x)).insertIdx (J.length - 1 - J.idxOf x)
        ⟨ℓ - 1, by omega⟩)[r]'hr2 := by
    have hlen : ((I.map Fin.castSucc) ++ [x.castSucc]).length = I.length + 1 := by simp [I]
    have hlen_le : ((I.map Fin.castSucc) ++ [x.castSucc]).length ≤ idx := by omega
    rw [← Option.some.injEq,
      ← List.getElem?_eq_getElem ((gammaL1_perm_gammaL2 π hg hn hx).length_eq ▸ hidx1),
      ← List.getElem?_eq_getElem hr2, gammaL2_def, List.getElem?_append_right hlen_le, hlen]
    simp [idx, I, J]
  rw [gammaStep2_def, Perm.mul_apply, gammaStep2Perm_def, ← hL1,
    permOfListPerm_apply_getElem _ _ _ _ hidx1, hL2]

theorem gammaStep2_apply_J_target (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g)
    (hn : g + ℓ ≤ m + 1) {x : Fin m} (hx : x ∈ prefixC π g ℓ) :
    let J := gammaJList π g ℓ x
    let q := J.length - 1 - J.idxOf x
    have hq : q < J.length := by
      have hp := List.idxOf_lt_length_of_mem (mem_gammaJList_self hg hx)
      have hJ : J.length = (gammaJList π g ℓ x).length := rfl
      omega
    gammaStep2 π g ℓ hg hn x hx (J[q]'hq).castSucc = minAddLevelLetter π g ℓ := by
  intro J q hq
  rw [gammaStep2_apply_J π hg hn hx hq, List.getElem_insertIdx_self, gammaStep1_apply_ell0]

theorem gammaStep2_map_J (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g)
    (hn : g + ℓ ≤ m + 1) {x : Fin m} (hx : x ∈ prefixC π g ℓ) :
    let J := gammaJList π g ℓ x
    let p := J.idxOf x
    J.map (fun j ↦ gammaStep2 π g ℓ hg hn x hx j.castSucc) =
      (((J.map fun j ↦ (π j).castSucc).eraseIdx p).insertIdx
        (J.length - 1 - p) (minAddLevelLetter π g ℓ)) := by
  intro J p
  have hxC := (mem_prefixC_iff π g ℓ x).mp hx
  have hp : p < J.length := List.idxOf_lt_length_of_mem (mem_gammaJList_self hg hx)
  have hlen : ((((J.map fun j ↦ (π j).castSucc).eraseIdx p).insertIdx
      (J.length - 1 - p) (minAddLevelLetter π g ℓ))).length = J.length := by
    rw [List.length_insertIdx, List.length_eraseIdx, List.length_map]
    split_ifs <;> omega
  have hstep1 : ∀ j ∈ J, gammaStep1 π g ℓ hg hn j.castSucc = (π j).castSucc := fun j hj ↦ by
    have hjm := (mem_gammaJList_iff π g ℓ x j).mp hj
    have hj_not : j ∉ π.gGapLevelExcedanceLetterPos g (g + ℓ) := fun hm ↦ by
      rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at hm; omega
    rw [gammaStep1_apply_castSucc π g ℓ hg hn (by omega), shiftAddLevelVal_of_not_excp π g ℓ hj_not]
  refine List.ext_getElem (by rw [List.length_map, hlen]) fun r hr _ ↦ ?_
  have hrJ : r < J.length := by simpa using hr
  have hr_er : J.length - 1 - p ≤ ((J.map Fin.castSucc).eraseIdx p).length := by
    rw [List.length_eraseIdx, List.length_map, ite_eq_left hp]; omega
  have hr_er' : J.length - 1 - p ≤ ((J.map fun j ↦ (π j).castSucc).eraseIdx p).length := by
    rw [List.length_eraseIdx, List.length_map, ite_eq_left hp]; omega
  rw [List.getElem_map, gammaStep2_apply_J π hg hn hx hrJ, List.getElem_insertIdx,
    List.getElem_insertIdx]
  split_ifs with h1 h2
  · rw [List.getElem_eraseIdx, List.getElem_eraseIdx]
    split_ifs with hlt
    · rw [List.getElem_map, List.getElem_map]; exact hstep1 _ (List.getElem_mem _)
    · rw [List.getElem_map, List.getElem_map]; exact hstep1 _ (List.getElem_mem _)
  · exact gammaStep1_apply_ell0 π g ℓ hg hn
  · rw [List.getElem_eraseIdx, List.getElem_eraseIdx]
    split_ifs with hlt
    · rw [List.getElem_map, List.getElem_map]; exact hstep1 _ (List.getElem_mem _)
    · rw [List.getElem_map, List.getElem_map]; exact hstep1 _ (List.getElem_mem _)

theorem gammaStep2_apply_succ (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g)
    (hn : g + ℓ ≤ m + 1) {x : Fin m} (hx : x ∈ prefixC π g ℓ) {i : Fin m}
    (hi : ℓ - 1 ≤ i.val) :
    gammaStep2 π g ℓ hg hn x hx i.succ = shiftAddLevelVal π g ℓ i := by
  have hxC := (mem_prefixC_iff π g ℓ x).mp hx
  have hnot : i.succ ∉ gammaL1 π g ℓ hg hn x := by
    rw [mem_gammaL1_iff]; rintro (heq | ⟨j, heq, hj⟩)
    · have hv := congrArg Fin.val heq; simp only [Fin.val_succ] at hv; omega
    · have hv := congrArg Fin.val heq; simp only [Fin.val_castSucc, Fin.val_succ] at hv
      rcases hj with hjI | hjJ
      · rw [mem_gammaIList_iff] at hjI; omega
      · rw [mem_gammaJList_iff] at hjJ; omega
  rw [gammaStep2_def, Perm.mul_apply, gammaStep2Perm_def,
    permOfListPerm_apply_of_notMem _ _ _ _ hnot, gammaStep1_apply_succ π g ℓ hg hn hi]

theorem gammaStep2_apply_castSucc_of_notMem (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g)
    (hn : g + ℓ ≤ m + 1) {x : Fin m} (hx : x ∈ prefixC π g ℓ) {i : Fin m}
    (hi_lt : i.val < ℓ - 1) (hiI : i ∉ gammaIList π g ℓ x) (hiJ : i ∉ gammaJList π g ℓ x) :
    gammaStep2 π g ℓ hg hn x hx i.castSucc = shiftAddLevelVal π g ℓ i := by
  have hnot : i.castSucc ∉ gammaL1 π g ℓ hg hn x := by
    rw [mem_gammaL1_iff]; rintro (heq | ⟨j, heq, hj⟩)
    · have hv := congrArg Fin.val heq; simp only [Fin.val_castSucc] at hv; omega
    · rw [Fin.castSucc_inj.mp heq] at hj; exact hj.elim hiI hiJ
  rw [gammaStep2_def, Perm.mul_apply, gammaStep2Perm_def,
    permOfListPerm_apply_of_notMem _ _ _ _ hnot, gammaStep1_apply_castSucc π g ℓ hg hn hi_lt]

/-- Step 3 list `K` of `(g, g + ℓ)`-excedance positions of `θ` strictly left of
`(π x).val + 1 - g`. -/
noncomputable def gammaKList (π : Perm (Fin m)) (g ℓ : ℕ) (hg : 1 ≤ g) (hn : g + ℓ ≤ m + 1)
    (x : Fin m) (hx : x ∈ prefixC π g ℓ) : List (Fin (m + 1)) :=
  let θ := gammaStep2 π g ℓ hg hn x hx
  (Finset.univ.filter fun i : Fin (m + 1) ↦
    i.val < (π x).val + 1 - g ∧ i ∈ θ.gGapLevelExcedanceLetterPos g (g + ℓ)).sort (· ≤ ·)

theorem gammaKList_def (π : Perm (Fin m)) (g ℓ : ℕ) (hg : 1 ≤ g) (hn : g + ℓ ≤ m + 1)
    (x : Fin m) (hx : x ∈ prefixC π g ℓ) :
    gammaKList π g ℓ hg hn x hx =
      (Finset.univ.filter fun i : Fin (m + 1) ↦
        i.val < (π x).val + 1 - g ∧
          i ∈ (gammaStep2 π g ℓ hg hn x hx).gGapLevelExcedanceLetterPos g (g + ℓ)).sort
            (· ≤ ·) := by rfl

@[grind =]
theorem mem_gammaKList_iff (π : Perm (Fin m)) (g ℓ : ℕ) (hg : 1 ≤ g) (hn : g + ℓ ≤ m + 1)
    (x : Fin m) (hx : x ∈ prefixC π g ℓ) (i : Fin (m + 1)) :
    i ∈ gammaKList π g ℓ hg hn x hx ↔
      i.val < (π x).val + 1 - g ∧
        i ∈ (gammaStep2 π g ℓ hg hn x hx).gGapLevelExcedanceLetterPos g (g + ℓ) := by
  simp only [gammaKList_def, Finset.mem_sort, Finset.mem_filter, Finset.mem_univ, true_and]

theorem nodup_gammaKList (π : Perm (Fin m)) (g ℓ : ℕ) (hg : 1 ≤ g) (hn : g + ℓ ≤ m + 1)
    (x : Fin m) (hx : x ∈ prefixC π g ℓ) : (gammaKList π g ℓ hg hn x hx).Nodup := by
  rw [gammaKList_def]; exact (Finset.sortedLT_sort _).nodup

theorem sortedLT_gammaKList (π : Perm (Fin m)) (g ℓ : ℕ) (hg : 1 ≤ g) (hn : g + ℓ ≤ m + 1)
    (x : Fin m) (hx : x ∈ prefixC π g ℓ) : (gammaKList π g ℓ hg hn x hx).SortedLT := by
  rw [gammaKList_def]; exact Finset.sortedLT_sort _

/-- The designated position in `K` where `θ` attains `minAddLevelLetter π g ℓ`. -/
def gammaStep3Target (π : Perm (Fin m)) (g ℓ : ℕ) (hg : 1 ≤ g) {x : Fin m}
    (hx : x ∈ prefixC π g ℓ) : Fin (m + 1) :=
  let J := gammaJList π g ℓ x
  have hq : J.length - 1 - J.idxOf x < J.length := by
    have := List.idxOf_lt_length_of_mem (mem_gammaJList_self hg hx)
    have hJ : J.length = (gammaJList π g ℓ x).length := rfl
    omega
  (J[J.length - 1 - J.idxOf x]'hq).castSucc

theorem gammaStep3Target_def (π : Perm (Fin m)) (g ℓ : ℕ) (hg : 1 ≤ g) {x : Fin m}
    (hx : x ∈ prefixC π g ℓ) :
    gammaStep3Target π g ℓ hg hx =
      let J := gammaJList π g ℓ x
      have hq : J.length - 1 - J.idxOf x < J.length := by
        have := List.idxOf_lt_length_of_mem (mem_gammaJList_self hg hx)
        have hJ : J.length = (gammaJList π g ℓ x).length := rfl
        omega
      (J[J.length - 1 - J.idxOf x]'hq).castSucc := by rfl

theorem gammaStep3Target_mem_K (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g)
    (hn : g + ℓ ≤ m + 1) {x : Fin m} (hx : x ∈ prefixC π g ℓ) :
    gammaStep3Target π g ℓ hg hx ∈ gammaKList π g ℓ hg hn x hx := by
  let J := gammaJList π g ℓ x
  have hq : J.length - 1 - J.idxOf x < J.length := by
    have := List.idxOf_lt_length_of_mem (mem_gammaJList_self hg hx)
    have hJ : J.length = (gammaJList π g ℓ x).length := rfl
    omega
  have hj := (mem_gammaJList_iff π g ℓ x _).mp (List.getElem_mem hq)
  dsimp only [J] at hj
  have hxC := (mem_prefixC_iff π g ℓ x).mp hx
  have het := add_le_minAddLevelLetter_val_succ π hn
  rw [mem_gammaKList_iff, Perm.mem_gGapLevelExcedanceLetterPos_iff, gammaStep3Target_def]
  refine ⟨hj.1, ?_⟩
  change _ + g ≤ (gammaStep2 π g ℓ hg hn x hx (J[J.length - 1 - J.idxOf x]'hq).castSucc).val ∧ _
  rw [gammaStep2_apply_J_target π hg hn hx]; exact ⟨by dsimp; omega, het⟩

theorem gammaStep2_apply_step3Target (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g)
    (hn : g + ℓ ≤ m + 1) {x : Fin m} (hx : x ∈ prefixC π g ℓ) :
    gammaStep2 π g ℓ hg hn x hx (gammaStep3Target π g ℓ hg hx) = minAddLevelLetter π g ℓ := by
  rw [gammaStep3Target_def]; exact gammaStep2_apply_J_target π hg hn hx

/-- Step 3 permutation factor $P_3 \in \mathfrak{S}_{m+1}$. -/
noncomputable def gammaStep3Perm (π : Perm (Fin m)) (g ℓ : ℕ) (hg : 1 ≤ g)
    (hn : g + ℓ ≤ m + 1) (x : Fin m) (hx : x ∈ prefixC π g ℓ) : Perm (Fin (m + 1)) :=
  let K := gammaKList π g ℓ hg hn x hx
  let q := K.idxOf (gammaStep3Target π g ℓ hg hx)
  have hq : q < K.length := List.idxOf_lt_length_of_mem (gammaStep3Target_mem_K π hg hn hx)
  moveIdxPerm K (nodup_gammaKList π g ℓ hg hn x hx) q (K.length - 1 - q) hq (by omega)

theorem gammaStep3Perm_def (π : Perm (Fin m)) (g ℓ : ℕ) (hg : 1 ≤ g) (hn : g + ℓ ≤ m + 1)
    (x : Fin m) (hx : x ∈ prefixC π g ℓ) :
    gammaStep3Perm π g ℓ hg hn x hx =
      let K := gammaKList π g ℓ hg hn x hx
      let q := K.idxOf (gammaStep3Target π g ℓ hg hx)
      have hq : q < K.length := List.idxOf_lt_length_of_mem (gammaStep3Target_mem_K π hg hn hx)
      moveIdxPerm K (nodup_gammaKList π g ℓ hg hn x hx) q (K.length - 1 - q) hq (by omega) := by
  rfl

/-- Step 3 permutation $\tau = \theta \cdot P_3 \in \mathfrak{S}_{m+1}$. -/
noncomputable def gammaStep3 (π : Perm (Fin m)) (g ℓ : ℕ) (hg : 1 ≤ g)
    (hn : g + ℓ ≤ m + 1) (x : Fin m) (hx : x ∈ prefixC π g ℓ) : Perm (Fin (m + 1)) :=
  gammaStep2 π g ℓ hg hn x hx * gammaStep3Perm π g ℓ hg hn x hx

theorem gammaStep3_def (π : Perm (Fin m)) (g ℓ : ℕ) (hg : 1 ≤ g) (hn : g + ℓ ≤ m + 1)
    (x : Fin m) (hx : x ∈ prefixC π g ℓ) :
    gammaStep3 π g ℓ hg hn x hx =
      gammaStep2 π g ℓ hg hn x hx * gammaStep3Perm π g ℓ hg hn x hx := by rfl

/-- Step 4 permutation $\tau' = \gamma_{m+1,g,\ell}(\pi, c)$ at explicit `x ∈ prefixC π g ℓ`. -/
noncomputable def gammaAt (π : Perm (Fin m)) (g ℓ : ℕ) (hg : 1 ≤ g)
    (hn : g + ℓ ≤ m + 1) (x : Fin m) (hx : x ∈ prefixC π g ℓ) : Perm (Fin (m + 1)) :=
  let τ := gammaStep3 π g ℓ hg hn x hx
  rotDownPerm τ g ℓ * τ

theorem gammaAt_def (π : Perm (Fin m)) (g ℓ : ℕ) (hg : 1 ≤ g) (hn : g + ℓ ≤ m + 1)
    (x : Fin m) (hx : x ∈ prefixC π g ℓ) :
    gammaAt π g ℓ hg hn x hx =
      rotDownPerm (gammaStep3 π g ℓ hg hn x hx) g ℓ * gammaStep3 π g ℓ hg hn x hx := by rfl

/-- The map $\gamma_{m+1,g,\ell} : \mathcal{Z}_{m+1,g,\ell} \to \mathfrak{S}^{(3)}_{m+1,g,\ell}$
(totalized outside $\mathcal{Z}_{m+1,g,\ell}$). -/
noncomputable def gammaMap (g ℓ : ℕ) (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1)
    (π : Perm (Fin m)) (c : Fin (m + 1)) : Perm (Fin (m + 1)) :=
  let x₀ := (denLabel π g ℓ hg hℓ hn).symm c
  if hx : ∃ hlt : x₀.val < m, (⟨x₀.val, hlt⟩ : Fin m) ∈ prefixC π g ℓ then
    gammaAt π g ℓ hg hn ⟨x₀.val, hx.1⟩ hx.2
  else 1

theorem gammaMap_def (g ℓ : ℕ) (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1)
    (π : Perm (Fin m)) (c : Fin (m + 1)) :
    gammaMap g ℓ hg hℓ hn π c =
      let x₀ := (denLabel π g ℓ hg hℓ hn).symm c
      if hx : ∃ hlt : x₀.val < m, (⟨x₀.val, hlt⟩ : Fin m) ∈ prefixC π g ℓ then
        gammaAt π g ℓ hg hn ⟨x₀.val, hx.1⟩ hx.2
      else 1 := by rfl

theorem gammaMap_eq_gammaAt {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1)
    {π : Perm (Fin m)} {c : Fin (m + 1)} {x : Fin m} (hx : x ∈ prefixC π g ℓ)
    (hcx : denLabel π g ℓ hg hℓ hn x.castSucc = c) :
    gammaMap g ℓ hg hℓ hn π c = gammaAt π g ℓ hg hn x hx := by
  have hx₀ : (denLabel π g ℓ hg hℓ hn).symm c = x.castSucc :=
    (Equiv.symm_apply_eq _).mpr hcx.symm
  have hlt_x : ((denLabel π g ℓ hg hℓ hn).symm c).val < m := by
    rw [hx₀]; exact x.isLt
  have hx_eq₀ : (⟨((denLabel π g ℓ hg hℓ hn).symm c).val, hlt_x⟩ : Fin m) = x :=
    Fin.ext (by simpa using congrArg Fin.val hx₀)
  have hcond : ∃ hlt : ((denLabel π g ℓ hg hℓ hn).symm c).val < m,
      (⟨((denLabel π g ℓ hg hℓ hn).symm c).val, hlt⟩ : Fin m) ∈ prefixC π g ℓ :=
    ⟨hlt_x, hx_eq₀ ▸ hx⟩
  rw [gammaMap_def, dite_eq_left hcond]
  have hxeq : (⟨((denLabel π g ℓ hg hℓ hn).symm c).val, hcond.1⟩ : Fin m) = x :=
    Fin.ext (by simpa using congrArg Fin.val hx₀)
  subst hxeq; rfl

end GammaDef

/-! ### Section 2: Step 1--2 Invariants and Facts $1''$--$5''$ -/

section Facts

variable {m : ℕ}

/-- **Fact $1''$**: the non-`(g, ℓ)`-excedance positions of `θ` in `[(π x).val + 1 - g, ℓ - 1]`
are precisely `ℓ₀ :: (gammaIList π g ℓ x).map Fin.castSucc`. -/
theorem gammaStep2_fact1 (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g)
    (hn : g + ℓ ≤ m + 1) {x : Fin m} (hx : x ∈ prefixC π g ℓ) (z : Fin (m + 1)) :
    ((π x).val + 1 - g ≤ z.val ∧ z.val ≤ ℓ - 1 ∧
        z ∉ (gammaStep2 π g ℓ hg hn x hx).gGapLevelExcedanceLetterPos g ℓ) ↔
      z ∈ (⟨ℓ - 1, by omega⟩ : Fin (m + 1)) :: (gammaIList π g ℓ x).map Fin.castSucc := by
  have hxC := (mem_prefixC_iff π g ℓ x).mp hx
  constructor
  · rintro ⟨hzy, hzℓ, hzN⟩
    rcases eq_or_lt_of_le hzℓ with hzeq | hzlt
    · exact List.mem_cons.mpr (Or.inl (Fin.ext hzeq))
    · refine List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨⟨z.val, by omega⟩, ?_, Fin.ext rfl⟩))
      rw [mem_gammaIList_iff]; refine ⟨hzy, hzlt, fun hE ↦ hzN ?_⟩
      let i : Fin m := ⟨z.val, by omega⟩
      have hiI : i ∉ gammaIList π g ℓ x := fun hm ↦ ((mem_gammaIList_iff π g ℓ x i).mp hm).2.2 hE
      have hiJ : i ∉ gammaJList π g ℓ x := fun hm ↦ by
        have := ((mem_gammaJList_iff π g ℓ x i).mp hm).1; dsimp [i] at this; omega
      have hzeq : i.castSucc = z := Fin.ext rfl
      rw [← hzeq, Perm.mem_gGapLevelExcedanceLetterPos_iff,
        gammaStep2_apply_castSucc_of_notMem π hg hn hx (by dsimp [i]; exact hzlt) hiI hiJ,
        Fin.val_castSucc, mem_excp_shiftAddLevelVal_iff]
      exact hE
  · intro hz
    obtain ⟨r, hr, hzeq⟩ := List.getElem_of_mem hz
    have hnot := gammaStep2_apply_Iext_not_excp π hg hn hx (r := r) (by simpa using hr)
    dsimp only at hnot; rw [hzeq] at hnot
    refine ⟨?_, ?_, hnot⟩
    · rcases List.mem_cons.mp hz with rfl | hm
      · dsimp; omega
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
        exact ((mem_gammaIList_iff π g ℓ x i).mp hi).1
    · rcases List.mem_cons.mp hz with rfl | hm
      · dsimp; omega
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
        exact (((mem_gammaIList_iff π g ℓ x i).mp hi).2.1).le

/-- **Fact $2''$**: the `(g, ℓ)`-excedance positions of `θ` strictly left of `(π x).val + 1 - g`
with `(π x).val < (θ z).val ≤ (minAddLevelLetter π g ℓ).val` are precisely `gammaJList.map
Fin.castSucc`. -/
theorem gammaStep2_fact2 (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g)
    (hn : g + ℓ ≤ m + 1) {x : Fin m} (hx : x ∈ prefixC π g ℓ) (z : Fin (m + 1)) :
    (z.val < (π x).val + 1 - g ∧
        z ∈ (gammaStep2 π g ℓ hg hn x hx).gGapLevelExcedanceLetterPos g ℓ ∧
        (π x).val < (gammaStep2 π g ℓ hg hn x hx z).val ∧
        (gammaStep2 π g ℓ hg hn x hx z).val ≤ (minAddLevelLetter π g ℓ).val) ↔
      z ∈ (gammaJList π g ℓ x).map Fin.castSucc := by
  have hxC := (mem_prefixC_iff π g ℓ x).mp hx
  have het := add_le_minAddLevelLetter_val_succ π hn
  constructor
  · rintro ⟨hzy, hzE, hgt, hle⟩
    refine List.mem_map.mpr ⟨⟨z.val, by omega⟩, ?_, Fin.ext rfl⟩
    let j : Fin m := ⟨z.val, by omega⟩; by_contra hjJ
    have hjI : j ∉ gammaIList π g ℓ x := fun hm ↦ by
      have := ((mem_gammaIList_iff π g ℓ x j).mp hm).1; dsimp [j] at this; omega
    have hθz := gammaStep2_apply_castSucc_of_notMem π hg hn hx (by dsimp [j]; omega) hjI hjJ
    rw [show j.castSucc = z from Fin.ext rfl] at hθz
    rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at hzE
    rw [hθz] at hzE hgt hle
    have hjE : j ∈ π.gGapLevelExcedanceLetterPos g ℓ := by
      rw [← mem_excp_shiftAddLevelVal_iff]
      exact ⟨by simpa [j] using hzE.1, hzE.2⟩
    have hj_lt := (shiftAddLevelVal_lt_min_iff hn hjE).mp
      (lt_of_le_of_ne hle (shiftAddLevelVal_ne_minAddLevelLetter π g ℓ j))
    have hj_not_add : j ∉ π.gGapLevelExcedanceLetterPos g (g + ℓ) := fun hm ↦ by
      rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at hm; omega
    rw [shiftAddLevelVal_of_not_excp π g ℓ hj_not_add, Fin.val_castSucc] at hgt
    exact hjJ ((mem_gammaJList_iff π g ℓ x j).mpr ⟨hzy, hjE, hgt.le, hj_lt⟩)
  · intro hz
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hz
    obtain ⟨r, hr, hjeq⟩ := List.getElem_of_mem hj
    have hj_mem := (mem_gammaJList_iff π g ℓ x j).mp hj
    let J := gammaJList π g ℓ x
    have hp : J.idxOf x < J.length := List.idxOf_lt_length_of_mem (mem_gammaJList_self hg hx)
    have hmap := gammaStep2_map_J π hg hn hx
    have hval : gammaStep2 π g ℓ hg hn x hx j.castSucc =
        (((J.map fun u ↦ (π u).castSucc).eraseIdx (J.idxOf x)).insertIdx
          (J.length - 1 - J.idxOf x) (minAddLevelLetter π g ℓ))[r]'(by
          have hJ : J.length = (gammaJList π g ℓ x).length := rfl
          rw [List.length_insertIdx, List.length_eraseIdx, List.length_map]
          split_ifs <;> omega) := by
      have hget_opt := congrArg (fun l : List (Fin (m + 1)) ↦ l[r]?) hmap
      have hr_map : r < (J.map fun u ↦ gammaStep2 π g ℓ hg hn x hx u.castSucc).length := by
        simpa [J] using hr
      have hr_ins : r < (((J.map fun u ↦ (π u).castSucc).eraseIdx (J.idxOf x)).insertIdx
          (J.length - 1 - J.idxOf x) (minAddLevelLetter π g ℓ)).length := by
        have hJ : J.length = (gammaJList π g ℓ x).length := rfl
        rw [List.length_insertIdx, List.length_eraseIdx, List.length_map]
        split_ifs <;> omega
      rw [List.getElem?_eq_getElem hr_map, List.getElem?_eq_getElem hr_ins,
        Option.some.injEq, List.getElem_map, hjeq] at hget_opt
      exact hget_opt
    have hle_ins : J.length - 1 - J.idxOf x ≤
        ((J.map fun u ↦ (π u).castSucc).eraseIdx (J.idxOf x)).length := by
      rw [List.length_eraseIdx, List.length_map, ite_eq_left hp]; omega
    have hmem_ins : gammaStep2 π g ℓ hg hn x hx j.castSucc ∈
        ((J.map fun u ↦ (π u).castSucc).eraseIdx (J.idxOf x)).insertIdx
          (J.length - 1 - J.idxOf x) (minAddLevelLetter π g ℓ) := by
      rw [hval]; exact List.getElem_mem _
    rw [Perm.mem_gGapLevelExcedanceLetterPos_iff]
    rcases (List.mem_insertIdx hle_ins).mp hmem_ins with hlast | hm
    · rw [hlast]; exact ⟨hj_mem.1, ⟨by dsimp; omega, by omega⟩, by omega, le_rfl⟩
    · obtain ⟨k, hk, hkne, hkeq⟩ := List.mem_eraseIdx_iff_getElem.mp hm
      have hk' : k < J.length := by simpa using hk
      rw [List.getElem_map] at hkeq
      have hj'm := (mem_gammaJList_iff π g ℓ x J[k]).mp (List.getElem_mem hk')
      have hj'E := (Perm.mem_gGapLevelExcedanceLetterPos_iff π g ℓ J[k]).mp hj'm.2.1
      have hj'ne : J[k] ≠ x := fun h ↦ hkne <|
        ((nodup_gammaJList π g ℓ x).getElem_inj_iff (hi := hk') (hj := hp)).mp
          (h.trans (List.getElem_idxOf hp).symm)
      have hgt_px : (π x).val < (π J[k]).val := lt_of_le_of_ne hj'm.2.2.1
        fun h ↦ hj'ne (π.injective (Fin.ext h.symm))
      rw [← hkeq]; simp only [Fin.val_castSucc]
      exact ⟨hj_mem.1, ⟨by omega, by omega⟩, hgt_px, by omega⟩

/-- **Fact $3''$**: `θ` preserves `(g, ℓ)`-excedance places strictly left of `ℓ - 1`, and
`ℓ₀ ∉ θ.gGapLevelExcedanceLetterPos g ℓ`. -/
theorem gammaStep2_fact3 (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g)
    (hn : g + ℓ ≤ m + 1) {x : Fin m} (hx : x ∈ prefixC π g ℓ) :
    (∀ i : Fin m, i.val < ℓ - 1 →
      (i.castSucc ∈ (gammaStep2 π g ℓ hg hn x hx).gGapLevelExcedanceLetterPos g ℓ ↔
        i ∈ π.gGapLevelExcedanceLetterPos g ℓ)) ∧
    (⟨ℓ - 1, by omega⟩ : Fin (m + 1)) ∉
      (gammaStep2 π g ℓ hg hn x hx).gGapLevelExcedanceLetterPos g ℓ := by
  have hxC := (mem_prefixC_iff π g ℓ x).mp hx
  have hℓ0 : (⟨ℓ - 1, by omega⟩ : Fin (m + 1)) ∉
      (gammaStep2 π g ℓ hg hn x hx).gGapLevelExcedanceLetterPos g ℓ := by
    simpa using gammaStep2_apply_Iext_not_excp π hg hn hx (r := 0) (Nat.zero_lt_succ _)
  refine ⟨fun i hi_lt ↦ ?_, hℓ0⟩
  by_cases hiI : i ∈ gammaIList π g ℓ x
  · have hmI := (mem_gammaIList_iff π g ℓ x i).mp hiI
    have hnot := ((gammaStep2_fact1 π hg hn hx i.castSucc).mpr
      (List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨i, hiI, rfl⟩)))).2.2
    exact iff_of_false hnot hmI.2.2
  · by_cases hiJ : i ∈ gammaJList π g ℓ x
    · have hmJ := (mem_gammaJList_iff π g ℓ x i).mp hiJ
      have hmE := ((gammaStep2_fact2 π hg hn hx i.castSucc).mpr
        (List.mem_map.mpr ⟨i, hiJ, rfl⟩)).2.1
      exact iff_of_true hmE hmJ.2.1
    · rw [Perm.mem_gGapLevelExcedanceLetterPos_iff,
        gammaStep2_apply_castSucc_of_notMem π hg hn hx hi_lt hiI hiJ]
      exact mem_excp_shiftAddLevelVal_iff π g ℓ i

/-- **Fact $4''$**: for `ℓ - 1 ≤ i.val`, `i.succ` is a `(g, ℓ)`-excedance (resp. `(g, g + ℓ)`)
place of `θ` iff `i` is a `(g, ℓ)`-excedance (resp. `(g, g + ℓ)`) place of `π`. -/
theorem gammaStep2_fact4 (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g)
    (hn : g + ℓ ≤ m + 1) {x : Fin m} (hx : x ∈ prefixC π g ℓ) {i : Fin m}
    (hi : ℓ - 1 ≤ i.val) :
    (i.succ ∈ (gammaStep2 π g ℓ hg hn x hx).gGapLevelExcedanceLetterPos g ℓ ↔
      i ∈ π.gGapLevelExcedanceLetterPos g ℓ) ∧
    (i.succ ∈ (gammaStep2 π g ℓ hg hn x hx).gGapLevelExcedanceLetterPos g (g + ℓ) ↔
      i ∈ π.gGapLevelExcedanceLetterPos g (g + ℓ)) := by
  have hθ := gammaStep2_apply_succ π hg hn hx hi
  have h1 := mem_excp_shiftAddLevelVal_iff π g ℓ i
  have h2 := mem_excp_add_shiftAddLevelVal_iff π g ℓ i
  rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at h1 h2
  constructor
  · rw [Perm.mem_gGapLevelExcedanceLetterPos_iff, Perm.mem_gGapLevelExcedanceLetterPos_iff,
      hθ, Fin.val_succ]
    constructor
    · intro ⟨hgap, hlev⟩; exact h1.mp ⟨by omega, hlev⟩
    · intro ⟨hgap, hlev⟩
      have hi2 : i ∈ π.gGapLevelExcedanceLetterPos g (g + ℓ) :=
        (Perm.mem_gGapLevelExcedanceLetterPos_iff _ _ _ _).mpr ⟨hgap, by omega⟩
      have hv : π i ∈ π.gGapLevelExcl g (g + ℓ) :=
        (Perm.mem_gGapLevelExcl_iff _ _ _ _).mpr ⟨i, hi2, rfl⟩
      have hgt : (π i).val < (shiftAddLevelVal π g ℓ i).val := by
        rw [shiftAddLevelVal_def]; exact castSucc_lt_shiftAddLevelCycle_of_mem π g ℓ hv
      have h1' := h1.mpr ⟨hgap, hlev⟩
      exact ⟨by omega, by omega⟩
  · rw [Perm.mem_gGapLevelExcedanceLetterPos_iff, Perm.mem_gGapLevelExcedanceLetterPos_iff,
      hθ, Fin.val_succ]
    constructor
    · intro ⟨hgap, hlev⟩; exact h2.mp ⟨by omega, hlev⟩
    · intro ⟨hgap, hlev⟩
      have hi2 : i ∈ π.gGapLevelExcedanceLetterPos g (g + ℓ) :=
        (Perm.mem_gGapLevelExcedanceLetterPos_iff _ _ _ _).mpr ⟨hgap, hlev⟩
      have hv : π i ∈ π.gGapLevelExcl g (g + ℓ) :=
        (Perm.mem_gGapLevelExcl_iff _ _ _ _).mpr ⟨i, hi2, rfl⟩
      have hgt : (π i).val < (shiftAddLevelVal π g ℓ i).val := by
        rw [shiftAddLevelVal_def]; exact castSucc_lt_shiftAddLevelCycle_of_mem π g ℓ hv
      have h2' := h2.mpr ⟨hgap, hlev⟩
      exact ⟨by omega, h2'.2⟩

theorem gapLevelExcp_gammaStep2 (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g)
    (hn : g + ℓ ≤ m + 1) {x : Fin m} (hx : x ∈ prefixC π g ℓ) :
    (gammaStep2 π g ℓ hg hn x hx).gGapLevelExcedanceLetterPos g ℓ =
      (π.gGapLevelExcedanceLetterPos g ℓ).map
        (⟨ℓ - 1, by omega⟩ : Fin (m + 1)).succAboveEmb := by
  let ℓ₀ : Fin (m + 1) := ⟨ℓ - 1, by omega⟩
  ext z; simp only [Finset.mem_map, Fin.succAboveEmb_apply]
  refine Fin.succAboveCases ℓ₀ ?_ ?_ z
  · refine ⟨fun hz ↦ absurd hz (gammaStep2_fact3 π hg hn hx).2, ?_⟩
    rintro ⟨i, _, hi⟩; exact absurd hi (ℓ₀.succAbove_ne i)
  · intro i
    have hinj : (∃ a ∈ π.gGapLevelExcedanceLetterPos g ℓ, ℓ₀.succAbove a = ℓ₀.succAbove i) ↔
        i ∈ π.gGapLevelExcedanceLetterPos g ℓ :=
      ⟨fun ⟨a, ha, haeq⟩ ↦ ℓ₀.succAbove_right_injective haeq ▸ ha, fun hi ↦ ⟨i, hi, rfl⟩⟩
    rw [hinj]
    rcases lt_or_ge i.castSucc ℓ₀ with hlt | hle
    · rw [Fin.succAbove_of_castSucc_lt ℓ₀ i hlt]
      exact (gammaStep2_fact3 π hg hn hx).1 i (by dsimp [ℓ₀] at hlt; exact Fin.lt_def.mp hlt)
    · rw [Fin.succAbove_of_le_castSucc ℓ₀ i hle]
      exact (gammaStep2_fact4 π hg hn hx (by dsimp [ℓ₀] at hle; exact Fin.le_def.mp hle)).1

theorem mem_gapLevelExcp_add_gammaStep2_iff (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g)
    (hn : g + ℓ ≤ m + 1) {x : Fin m} (hx : x ∈ prefixC π g ℓ) (z : Fin (m + 1)) :
    z ∈ (gammaStep2 π g ℓ hg hn x hx).gGapLevelExcedanceLetterPos g (g + ℓ) ↔
      z = gammaStep3Target π g ℓ hg hx ∨
        ∃ i ∈ π.gGapLevelExcedanceLetterPos g (g + ℓ),
          (⟨ℓ - 1, by omega⟩ : Fin (m + 1)).succAbove i = z := by
  let θ := gammaStep2 π g ℓ hg hn x hx
  let ℓ₀ : Fin (m + 1) := ⟨ℓ - 1, by omega⟩
  constructor
  · intro hz
    have hz_lt : z ∈ θ.gGapLevelExcedanceLetterPos g ℓ := by
      rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at hz ⊢
      dsimp only [θ]; exact ⟨hz.1, by omega⟩
    dsimp only [θ] at hz_lt
    rw [gapLevelExcp_gammaStep2 π hg hn hx] at hz_lt
    simp only [Finset.mem_map, Fin.succAboveEmb_apply] at hz_lt
    obtain ⟨i, hiE, rfl⟩ := hz_lt
    rcases lt_or_ge i.castSucc ℓ₀ with hlt | hle
    · rw [Fin.succAbove_of_castSucc_lt ℓ₀ i hlt] at hz ⊢
      by_cases hiJ : i ∈ gammaJList π g ℓ x
      · left; obtain ⟨r, hr, hieq⟩ := List.getElem_of_mem hiJ
        let J := gammaJList π g ℓ x; let p := J.idxOf x
        have hp : p < J.length := List.idxOf_lt_length_of_mem (mem_gammaJList_self hg hx)
        by_cases hrt : r = J.length - 1 - p
        · dsimp only [J, p] at hrt
          rw [gammaStep3Target_def]; dsimp only
          subst hrt; exact congrArg Fin.castSucc hieq.symm
        · exfalso
          have hval : θ i.castSucc =
              (((J.map fun u ↦ (π u).castSucc).eraseIdx p).insertIdx
                (J.length - 1 - p) (minAddLevelLetter π g ℓ))[r]'(by
                have hJ : J.length = (gammaJList π g ℓ x).length := rfl
                rw [List.length_insertIdx, List.length_eraseIdx, List.length_map]
                split_ifs <;> omega) := by
            have hget_opt := congrArg (fun l : List (Fin (m + 1)) ↦ l[r]?)
              (gammaStep2_map_J π hg hn hx)
            have hr_map : r < (J.map fun u ↦ gammaStep2 π g ℓ hg hn x hx u.castSucc).length := by
              simpa [J] using hr
            have hr_ins : r < (((J.map fun u ↦ (π u).castSucc).eraseIdx p).insertIdx
                (J.length - 1 - p) (minAddLevelLetter π g ℓ)).length := by
              have hJ : J.length = (gammaJList π g ℓ x).length := rfl
              rw [List.length_insertIdx, List.length_eraseIdx, List.length_map]
              split_ifs <;> omega
            rw [List.getElem?_eq_getElem hr_map, List.getElem?_eq_getElem hr_ins,
              Option.some.injEq, List.getElem_map, hieq] at hget_opt
            exact hget_opt
          have hmem : θ i.castSucc ∈
              ((J.map fun u ↦ (π u).castSucc).eraseIdx p).insertIdx
                (J.length - 1 - p) (minAddLevelLetter π g ℓ) := by
            rw [hval]; exact List.getElem_mem _
          have hle_ins : J.length - 1 - p ≤
              ((J.map fun u ↦ (π u).castSucc).eraseIdx p).length := by
            rw [List.length_eraseIdx, List.length_map, ite_eq_left hp]; omega
          rcases (List.mem_insertIdx hle_ins).mp hmem with hlast | hm
          · rw [← gammaStep2_apply_step3Target π hg hn hx] at hlast
            have h3 := (Fin.castSucc_inj.mp (θ.injective hlast)).symm
            rw [← hieq] at h3
            have hp' : (gammaJList π g ℓ x).idxOf x < (gammaJList π g ℓ x).length := hp
            exact hrt (((nodup_gammaJList π g ℓ x).getElem_inj_iff
              (hi := by omega) (hj := hr)).mp h3).symm
          · obtain ⟨k, hk, _, hkeq⟩ := List.mem_eraseIdx_iff_getElem.mp hm
            have hk' : k < J.length := by simpa using hk
            rw [List.getElem_map] at hkeq
            have hk_lt := ((mem_gammaJList_iff π g ℓ x J[k]).mp (List.getElem_mem hk')).2.2.2
            rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at hz; rw [← hkeq] at hz
            simp only [Fin.val_castSucc] at hz; omega
      · have hiI : i ∉ gammaIList π g ℓ x := fun hm ↦
          ((mem_gammaIList_iff π g ℓ x i).mp hm).2.2 hiE
        have hlt' : i.val < ℓ - 1 := by dsimp [ℓ₀] at hlt; exact Fin.lt_def.mp hlt
        rw [Perm.mem_gGapLevelExcedanceLetterPos_iff,
          gammaStep2_apply_castSucc_of_notMem π hg hn hx hlt' hiI hiJ] at hz
        exact Or.inr ⟨i, (mem_excp_add_shiftAddLevelVal_iff π g ℓ i).mp (by simpa using hz),
          Fin.succAbove_of_castSucc_lt ℓ₀ i hlt⟩
    · have hle' : ℓ - 1 ≤ i.val := by dsimp [ℓ₀] at hle; exact Fin.le_def.mp hle
      have hsucc : (⟨ℓ - 1, by omega⟩ : Fin (m + 1)).succAbove i = i.succ :=
        Fin.succAbove_of_le_castSucc ℓ₀ i hle
      rw [hsucc] at hz
      exact Or.inr ⟨i, (gammaStep2_fact4 π hg hn hx hle').2.mp hz, rfl⟩
  · rintro (rfl | ⟨i, hiE, rfl⟩)
    · exact ((mem_gammaKList_iff π g ℓ hg hn x hx _).mp (gammaStep3Target_mem_K π hg hn hx)).2
    · rcases lt_or_ge i.castSucc ℓ₀ with hlt | hle
      · have hiE' := (Perm.mem_gGapLevelExcedanceLetterPos_iff π g (g + ℓ) i).mp hiE
        have hiI : i ∉ gammaIList π g ℓ x := fun hm ↦
          ((mem_gammaIList_iff π g ℓ x i).mp hm).2.2
            ((Perm.mem_gGapLevelExcedanceLetterPos_iff π g ℓ i).mpr ⟨hiE'.1, by omega⟩)
        have hiJ : i ∉ gammaJList π g ℓ x := fun hm ↦ by
          have := ((mem_gammaJList_iff π g ℓ x i).mp hm).2.2.2; omega
        have hlt' : i.val < ℓ - 1 := by dsimp [ℓ₀] at hlt; exact Fin.lt_def.mp hlt
        rw [Fin.succAbove_of_castSucc_lt ℓ₀ i hlt, Perm.mem_gGapLevelExcedanceLetterPos_iff,
          gammaStep2_apply_castSucc_of_notMem π hg hn hx hlt' hiI hiJ]
        exact (mem_excp_add_shiftAddLevelVal_iff π g ℓ i).mpr hiE
      · have hle' : ℓ - 1 ≤ i.val := by dsimp [ℓ₀] at hle; exact Fin.le_def.mp hle
        rw [Fin.succAbove_of_le_castSucc ℓ₀ i hle]
        exact (gammaStep2_fact4 π hg hn hx hle').2.mpr hiE

/-- **Fact $5''$**: `θ.gGapLevelExcl g (g + ℓ)` equals `{e_t, ..., e_s, Fin.last m}`. -/
theorem gammaStep2_fact5 (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g)
    (hn : g + ℓ ≤ m + 1) {x : Fin m} (hx : x ∈ prefixC π g ℓ) :
    (gammaStep2 π g ℓ hg hn x hx).gGapLevelExcl g (g + ℓ) =
      insert (Fin.last m) ((π.gGapLevelExcl g (g + ℓ)).map Fin.castSuccEmb) := by
  let θ := gammaStep2 π g ℓ hg hn x hx
  let ℓ₀ : Fin (m + 1) := ⟨ℓ - 1, by omega⟩
  let T := insert (Fin.last m) ((π.gGapLevelExcl g (g + ℓ)).map Fin.castSuccEmb)
  have hθ_excp : ∀ i ∈ π.gGapLevelExcedanceLetterPos g (g + ℓ),
      θ (ℓ₀.succAbove i) = shiftAddLevelVal π g ℓ i := fun i hiE ↦ by
    have hiE' := (Perm.mem_gGapLevelExcedanceLetterPos_iff π g (g + ℓ) i).mp hiE
    rcases lt_or_ge i.castSucc ℓ₀ with hlt | hle
    · rw [Fin.succAbove_of_castSucc_lt ℓ₀ i hlt]
      have hiI : i ∉ gammaIList π g ℓ x := fun hm ↦
        ((mem_gammaIList_iff π g ℓ x i).mp hm).2.2
          ((Perm.mem_gGapLevelExcedanceLetterPos_iff π g ℓ i).mpr ⟨hiE'.1, by omega⟩)
      have hiJ : i ∉ gammaJList π g ℓ x := fun hm ↦ by
        have := ((mem_gammaJList_iff π g ℓ x i).mp hm).2.2.2; omega
      have hlt' : i.val < ℓ - 1 := by dsimp [ℓ₀] at hlt; exact Fin.lt_def.mp hlt
      exact gammaStep2_apply_castSucc_of_notMem π hg hn hx hlt' hiI hiJ
    · have hle' : ℓ - 1 ≤ i.val := by dsimp [ℓ₀] at hle; exact Fin.le_def.mp hle
      rw [Fin.succAbove_of_le_castSucc ℓ₀ i hle]; exact gammaStep2_apply_succ π hg hn hx hle'
  have hpre : (θ.gGapLevelExcedanceLetterPos g (g + ℓ)).image θ =
      T.image (shiftAddLevelCycle π g ℓ) := by
    ext w
    have hmem_add : ∀ z, z ∈ θ.gGapLevelExcedanceLetterPos g (g + ℓ) ↔
        z = gammaStep3Target π g ℓ hg hx ∨
          ∃ i ∈ π.gGapLevelExcedanceLetterPos g (g + ℓ), ℓ₀.succAbove i = z :=
      mem_gapLevelExcp_add_gammaStep2_iff π hg hn hx
    simp only [Finset.mem_image, hmem_add]
    constructor
    · rintro ⟨z, rfl | ⟨i, hiE, rfl⟩, rfl⟩
      · exact ⟨Fin.last m, Finset.mem_insert_self _ _, by
          rw [gammaStep2_apply_step3Target π hg hn hx, minAddLevelLetter_def]⟩
      · refine ⟨(π i).castSucc, Finset.mem_insert_of_mem (Finset.mem_map.mpr
          ⟨π i, (Perm.mem_gGapLevelExcl_iff _ _ _ _).mpr ⟨i, hiE, rfl⟩, rfl⟩), ?_⟩
        rw [hθ_excp i hiE, shiftAddLevelVal_def]
    · rintro ⟨u, huT, rfl⟩
      rcases Finset.mem_insert.mp huT with rfl | huM
      · exact ⟨gammaStep3Target π g ℓ hg hx, Or.inl rfl, by
          rw [gammaStep2_apply_step3Target π hg hn hx, minAddLevelLetter_def]⟩
      · obtain ⟨v, hvE, rfl⟩ := Finset.mem_map.mp huM
        obtain ⟨i, hiE, rfl⟩ := (Perm.mem_gGapLevelExcl_iff _ _ _ _).mp hvE
        exact ⟨ℓ₀.succAbove i, Or.inr ⟨i, hiE, rfl⟩, by
          rw [hθ_excp i hiE, shiftAddLevelVal_def, Fin.castSuccEmb_apply]⟩
  rw [Perm.gGapLevelExcl_def, hpre, shiftAddLevelCycle_image_excl_add]

end Facts

/-! ### Section 3: Step 3--4 Preservation and `gapLevelExc_gammaMap` -/

section Step3And4

variable {m : ℕ}

theorem gammaStep3_apply_of_notMem_K (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g)
    (hn : g + ℓ ≤ m + 1) {x : Fin m} (hx : x ∈ prefixC π g ℓ) {z : Fin (m + 1)}
    (hz : z ∉ gammaKList π g ℓ hg hn x hx) :
    gammaStep3 π g ℓ hg hn x hx z = gammaStep2 π g ℓ hg hn x hx z := by
  rw [gammaStep3_def, Perm.mul_apply, gammaStep3Perm_def,
    moveIdxPerm_apply_of_notMem _ _ _ _ hz]

theorem gammaStep3_apply_of_ge_y (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g)
    (hn : g + ℓ ≤ m + 1) {x : Fin m} (hx : x ∈ prefixC π g ℓ) {z : Fin (m + 1)}
    (hz : (π x).val + 1 - g ≤ z.val) :
    gammaStep3 π g ℓ hg hn x hx z = gammaStep2 π g ℓ hg hn x hx z := by
  apply gammaStep3_apply_of_notMem_K; rw [mem_gammaKList_iff]; intro ⟨h, _⟩; omega

theorem gammaStep3_apply_target (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g)
    (hn : g + ℓ ≤ m + 1) {x : Fin m} (hx : x ∈ prefixC π g ℓ) :
    let K := gammaKList π g ℓ hg hn x hx
    let q := K.idxOf (gammaStep3Target π g ℓ hg hx)
    have hq : K.length - 1 - q < K.length := by
      have hK : K.length = (gammaKList π g ℓ hg hn x hx).length := rfl
      have := List.idxOf_lt_length_of_mem (gammaStep3Target_mem_K π hg hn hx)
      dsimp [q]; omega
    gammaStep3 π g ℓ hg hn x hx (K[K.length - 1 - q]'hq) = minAddLevelLetter π g ℓ := by
  intro K q hq
  have hq0 : q < K.length := List.idxOf_lt_length_of_mem (gammaStep3Target_mem_K π hg hn hx)
  rw [gammaStep3_def, Perm.mul_apply, gammaStep3Perm_def,
    moveIdxPerm_apply_target K _ hq0 hq, List.getElem_idxOf hq0,
    gammaStep2_apply_step3Target π hg hn hx]

theorem minAddLevelLetter_le_of_mem_K (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g)
    (hn : g + ℓ ≤ m + 1) {x : Fin m} (hx : x ∈ prefixC π g ℓ) {z : Fin (m + 1)}
    (hz : z ∈ gammaKList π g ℓ hg hn x hx) :
    minAddLevelLetter π g ℓ ≤ gammaStep2 π g ℓ hg hn x hx z := by
  have hzE := ((mem_gammaKList_iff π g ℓ hg hn x hx z).mp hz).2
  have hval : gammaStep2 π g ℓ hg hn x hx z ∈
      (gammaStep2 π g ℓ hg hn x hx).gGapLevelExcl g (g + ℓ) :=
    (Perm.mem_gGapLevelExcl_iff _ g (g + ℓ) _).mpr ⟨z, hzE, rfl⟩
  rw [gammaStep2_fact5 π hg hn hx, Finset.mem_insert, Finset.mem_map] at hval
  rcases hval with hlast | ⟨v, hvE, hveq⟩
  · rw [hlast]; exact Fin.le_last _
  · rw [← hveq, Fin.castSuccEmb_apply, minAddLevelLetter_eq_min' π ⟨v, hvE⟩,
      Fin.castSucc_le_castSucc_iff]
    exact Finset.min'_le _ v hvE

private lemma gapLevelExcp_gammaStep3_level (π : Perm (Fin m)) {g ℓ L : ℕ} (hg : 1 ≤ g)
    (hn : g + ℓ ≤ m + 1) {x : Fin m} (hx : x ∈ prefixC π g ℓ) (hL₂ : L ≤ g + ℓ) :
    (gammaStep3 π g ℓ hg hn x hx).gGapLevelExcedanceLetterPos g L =
      (gammaStep2 π g ℓ hg hn x hx).gGapLevelExcedanceLetterPos g L := by
  let K := gammaKList π g ℓ hg hn x hx
  have het := add_le_minAddLevelLetter_val_succ π hn
  have hxC := (mem_prefixC_iff π g ℓ x).mp hx
  ext z; by_cases hz : z ∈ K
  · obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hz
    have hq0 : (gammaKList π g ℓ hg hn x hx).idxOf (gammaStep3Target π g ℓ hg hx) <
        (gammaKList π g ℓ hg hn x hx).length :=
      List.idxOf_lt_length_of_mem (gammaStep3Target_mem_K π hg hn hx)
    have hz' : gammaStep3Perm π g ℓ hg hn x hx K[r] ∈ K := by
      have hp := perm_moveIdxList (gammaKList π g ℓ hg hn x hx)
        (nodup_gammaKList π g ℓ hg hn x hx) hq0
        (show (gammaKList π g ℓ hg hn x hx).length - 1 -
            (gammaKList π g ℓ hg hn x hx).idxOf (gammaStep3Target π g ℓ hg hx) <
          (gammaKList π g ℓ hg hn x hx).length by omega)
      rw [gammaStep3Perm_def, moveIdxPerm_apply_getElem]
      exact hp.symm.mem_iff.mp (List.getElem_mem (hp.length_eq ▸ hr))
    have hmin : (minAddLevelLetter π g ℓ).val ≤
        (gammaStep2 π g ℓ hg hn x hx (gammaStep3Perm π g ℓ hg hn x hx K[r])).val :=
      minAddLevelLetter_le_of_mem_K π hg hn hx hz'
    have hzr := (mem_gammaKList_iff π g ℓ hg hn x hx K[r]).mp hz
    have hzrE := (Perm.mem_gGapLevelExcedanceLetterPos_iff _ _ _ _).mp hzr.2
    rw [Perm.mem_gGapLevelExcedanceLetterPos_iff, Perm.mem_gGapLevelExcedanceLetterPos_iff,
      gammaStep3_def, Perm.mul_apply]
    exact ⟨fun _ ↦ ⟨hzrE.1, le_trans hL₂ hzrE.2⟩,
      fun _ ↦ ⟨by omega, by omega⟩⟩
  · rw [Perm.mem_gGapLevelExcedanceLetterPos_iff, Perm.mem_gGapLevelExcedanceLetterPos_iff,
      gammaStep3_apply_of_notMem_K π hg hn hx hz]

theorem gapLevelExcp_gammaStep3 (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g)
    (hn : g + ℓ ≤ m + 1) {x : Fin m} (hx : x ∈ prefixC π g ℓ) :
    (gammaStep3 π g ℓ hg hn x hx).gGapLevelExcedanceLetterPos g ℓ =
      (gammaStep2 π g ℓ hg hn x hx).gGapLevelExcedanceLetterPos g ℓ :=
  gapLevelExcp_gammaStep3_level π hg hn hx (by omega)

theorem gapLevelExcp_add_gammaStep3 (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g)
    (hn : g + ℓ ≤ m + 1) {x : Fin m} (hx : x ∈ prefixC π g ℓ) :
    (gammaStep3 π g ℓ hg hn x hx).gGapLevelExcedanceLetterPos g (g + ℓ) =
      (gammaStep2 π g ℓ hg hn x hx).gGapLevelExcedanceLetterPos g (g + ℓ) :=
  gapLevelExcp_gammaStep3_level π hg hn hx le_rfl

theorem gapLevelExcl_add_gammaStep3 (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g)
    (hn : g + ℓ ≤ m + 1) {x : Fin m} (hx : x ∈ prefixC π g ℓ) :
    (gammaStep3 π g ℓ hg hn x hx).gGapLevelExcl g (g + ℓ) =
      (gammaStep2 π g ℓ hg hn x hx).gGapLevelExcl g (g + ℓ) := by
  let K := gammaKList π g ℓ hg hn x hx
  ext w; simp only [Perm.mem_gGapLevelExcl_iff, gapLevelExcp_add_gammaStep3 π hg hn hx]
  constructor
  · rintro ⟨z, hzE, rfl⟩
    by_cases hzK : z ∈ K
    · refine ⟨gammaStep3Perm π g ℓ hg hn x hx z, ?_, rfl⟩
      obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hzK
      have hq0 := List.idxOf_lt_length_of_mem (gammaStep3Target_mem_K π hg hn hx)
      have hp := perm_moveIdxList (gammaKList π g ℓ hg hn x hx)
        (nodup_gammaKList π g ℓ hg hn x hx) hq0
        (show (gammaKList π g ℓ hg hn x hx).length - 1 -
            (gammaKList π g ℓ hg hn x hx).idxOf (gammaStep3Target π g ℓ hg hx) <
          (gammaKList π g ℓ hg hn x hx).length by omega)
      rw [gammaStep3Perm_def, moveIdxPerm_apply_getElem]
      exact ((mem_gammaKList_iff π g ℓ hg hn x hx _).mp
        (hp.symm.mem_iff.mp (List.getElem_mem (hp.length_eq ▸ hr)))).2
    · exact ⟨z, hzE, (gammaStep3_apply_of_notMem_K π hg hn hx hzK).symm⟩
  · rintro ⟨z, hzE, rfl⟩
    by_cases hzK : z ∈ K
    · refine ⟨(gammaStep3Perm π g ℓ hg hn x hx).symm z, ?_, ?_⟩
      · have hq0 := List.idxOf_lt_length_of_mem (gammaStep3Target_mem_K π hg hn hx)
        rw [gammaStep3Perm_def, moveIdxPerm_symm]
        obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hzK
        have hp := perm_moveIdxList (gammaKList π g ℓ hg hn x hx)
          (nodup_gammaKList π g ℓ hg hn x hx)
          (show (gammaKList π g ℓ hg hn x hx).length - 1 -
              (gammaKList π g ℓ hg hn x hx).idxOf (gammaStep3Target π g ℓ hg hx) <
            (gammaKList π g ℓ hg hn x hx).length by omega) hq0
        rw [moveIdxPerm_apply_getElem]
        exact ((mem_gammaKList_iff π g ℓ hg hn x hx _).mp
          (hp.symm.mem_iff.mp (List.getElem_mem (hp.length_eq ▸ hr)))).2
      · simp [gammaStep3_def]
    · exact ⟨z, hzE, gammaStep3_apply_of_notMem_K π hg hn hx hzK⟩

theorem gammaAt_apply_of_not_excp (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g)
    (hn : g + ℓ ≤ m + 1) {x : Fin m} (hx : x ∈ prefixC π g ℓ) {z : Fin (m + 1)}
    (hz : z ∉ (gammaStep3 π g ℓ hg hn x hx).gGapLevelExcedanceLetterPos g ℓ) :
    gammaAt π g ℓ hg hn x hx z = gammaStep3 π g ℓ hg hn x hx z := by
  let τ := gammaStep3 π g ℓ hg hn x hx
  have hnot : τ z ∉ leftAddExcl τ g ℓ := by
    rw [mem_leftAddExcl_iff]; rintro ⟨i, ⟨_, hiE⟩, heq⟩
    have hieq := τ.injective heq
    rw [← hieq] at hz
    rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at hiE
    exact hz ((Perm.mem_gGapLevelExcedanceLetterPos_iff τ g ℓ i).mpr ⟨hiE.1, by omega⟩)
  rw [gammaAt_def, Perm.mul_apply, rotDownPerm_apply_of_notMem τ g ℓ hnot]

theorem gammaAt_apply_of_ge (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g)
    (hn : g + ℓ ≤ m + 1) {x : Fin m} (hx : x ∈ prefixC π g ℓ) {z : Fin (m + 1)}
    (hz : ℓ - 1 ≤ z.val) :
    gammaAt π g ℓ hg hn x hx z = gammaStep2 π g ℓ hg hn x hx z := by
  let τ := gammaStep3 π g ℓ hg hn x hx
  have hxC := (mem_prefixC_iff π g ℓ x).mp hx
  have hnot : τ z ∉ leftAddExcl τ g ℓ := by
    rw [mem_leftAddExcl_iff]; rintro ⟨i, ⟨hi_lt, _⟩, heq⟩
    have := congrArg Fin.val (τ.injective heq); omega
  rw [gammaAt_def, Perm.mul_apply, rotDownPerm_apply_of_notMem τ g ℓ hnot,
    gammaStep3_apply_of_ge_y π hg hn hx (by omega)]

theorem minAddLevelLetter_mem_leftAddExcl (π : Perm (Fin m)) {g ℓ : ℕ}
    (hg : 1 ≤ g) (hn : g + ℓ ≤ m + 1) {x : Fin m} (hx : x ∈ prefixC π g ℓ) :
    minAddLevelLetter π g ℓ ∈ leftAddExcl (gammaStep3 π g ℓ hg hn x hx) g ℓ := by
  let K := gammaKList π g ℓ hg hn x hx
  let q := K.idxOf (gammaStep3Target π g ℓ hg hx)
  have hq0 : q < K.length := List.idxOf_lt_length_of_mem (gammaStep3Target_mem_K π hg hn hx)
  have hq : K.length - 1 - q < K.length := by omega
  have hzK := (mem_gammaKList_iff π g ℓ hg hn x hx (K[K.length - 1 - q]'hq)).mp
    (List.getElem_mem hq)
  have hxC := (mem_prefixC_iff π g ℓ x).mp hx
  have hlt_ℓ : (K[K.length - 1 - q]'hq).val + 1 < ℓ := by
    dsimp only [K, q]; dsimp only [K, q] at hzK; omega
  rw [mem_leftAddExcl_iff]
  refine ⟨K[K.length - 1 - q]'hq, ⟨hlt_ℓ, ?_⟩, gammaStep3_apply_target π hg hn hx⟩
  rw [gapLevelExcp_add_gammaStep3 π hg hn hx]; exact hzK.2

theorem minAddLevelLetter_le_of_mem_leftAddExcl (π : Perm (Fin m)) {g ℓ : ℕ}
    (hg : 1 ≤ g) (hn : g + ℓ ≤ m + 1) {x : Fin m} (hx : x ∈ prefixC π g ℓ)
    {v : Fin (m + 1)} (hv : v ∈ leftAddExcl (gammaStep3 π g ℓ hg hn x hx) g ℓ) :
    minAddLevelLetter π g ℓ ≤ v := by
  rw [mem_leftAddExcl_iff] at hv
  obtain ⟨i, ⟨_, hiE⟩, rfl⟩ := hv
  have hvE : gammaStep3 π g ℓ hg hn x hx i ∈
      (gammaStep3 π g ℓ hg hn x hx).gGapLevelExcl g (g + ℓ) :=
    (Perm.mem_gGapLevelExcl_iff _ g (g + ℓ) _).mpr ⟨i, hiE, rfl⟩
  rw [gapLevelExcl_add_gammaStep3 π hg hn hx, gammaStep2_fact5 π hg hn hx,
    Finset.mem_insert, Finset.mem_map] at hvE
  rcases hvE with hlast | ⟨w, hwE, hweq⟩
  · rw [hlast]; exact Fin.le_last _
  · rw [← hweq, Fin.castSuccEmb_apply, minAddLevelLetter_eq_min' π ⟨w, hwE⟩,
      Fin.castSucc_le_castSucc_iff]
    exact Finset.min'_le _ w hwE

theorem gapLevelExcp_add_gammaAt (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g)
    (hn : g + ℓ ≤ m + 1) {x : Fin m} (hx : x ∈ prefixC π g ℓ) :
    (gammaAt π g ℓ hg hn x hx).gGapLevelExcedanceLetterPos g (g + ℓ) =
      (gammaStep3 π g ℓ hg hn x hx).gGapLevelExcedanceLetterPos g (g + ℓ) := by
  rw [gammaAt_def]; exact gapLevelExcp_rotDownPerm_mul _ (by omega) le_rfl

theorem gapLevelExcp_gammaAt (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g)
    (hn : g + ℓ ≤ m + 1) {x : Fin m} (hx : x ∈ prefixC π g ℓ) :
    (gammaAt π g ℓ hg hn x hx).gGapLevelExcedanceLetterPos g ℓ =
      (gammaStep3 π g ℓ hg hn x hx).gGapLevelExcedanceLetterPos g ℓ := by
  rw [gammaAt_def]; exact gapLevelExcp_rotDownPerm_mul _ le_rfl (by omega)

theorem gapLevelExcl_add_gammaAt (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g)
    (hn : g + ℓ ≤ m + 1) {x : Fin m} (hx : x ∈ prefixC π g ℓ) :
    (gammaAt π g ℓ hg hn x hx).gGapLevelExcl g (g + ℓ) =
      (gammaStep3 π g ℓ hg hn x hx).gGapLevelExcl g (g + ℓ) := by
  let τ := gammaStep3 π g ℓ hg hn x hx
  ext w; simp only [Perm.mem_gGapLevelExcl_iff, gapLevelExcp_add_gammaAt π hg hn hx]
  constructor
  · rintro ⟨z, hzE, rfl⟩
    by_cases hzℓ : z.val + 1 < ℓ
    · have hw : gammaAt π g ℓ hg hn x hx z ∈ leftAddExcl τ g ℓ := by
        rw [gammaAt_def, Perm.mul_apply]
        exact rotDownPerm_apply_mem τ g ℓ ((mem_leftAddExcl_iff τ g ℓ _).mpr ⟨z, ⟨hzℓ, hzE⟩, rfl⟩)
      obtain ⟨i, ⟨_, hiE⟩, hieq⟩ := (mem_leftAddExcl_iff τ g ℓ _).mp hw
      exact ⟨i, hiE, hieq⟩
    · have hnot : τ z ∉ leftAddExcl τ g ℓ := by
        rw [mem_leftAddExcl_iff]; rintro ⟨i, ⟨hi_lt, _⟩, heq⟩
        have := congrArg Fin.val (τ.injective heq); omega
      exact ⟨z, hzE, by rw [gammaAt_def, Perm.mul_apply, rotDownPerm_apply_of_notMem τ g ℓ hnot]⟩
  · rintro ⟨z, hzE, rfl⟩
    by_cases hzℓ : z.val + 1 < ℓ
    · have hz_mem : τ z ∈ leftAddExcl τ g ℓ :=
        (mem_leftAddExcl_iff τ g ℓ _).mpr ⟨z, ⟨hzℓ, hzE⟩, rfl⟩
      rw [← rotDownPerm_image_leftAddExcl τ g ℓ, Finset.mem_image] at hz_mem
      obtain ⟨u, hu, hueq⟩ := hz_mem
      obtain ⟨i, ⟨_, hiE⟩, hieq⟩ := (mem_leftAddExcl_iff τ g ℓ u).mp hu
      exact ⟨i, hiE, by rw [gammaAt_def, Perm.mul_apply, hieq, hueq]⟩
    · have hnot : τ z ∉ leftAddExcl τ g ℓ := by
        rw [mem_leftAddExcl_iff]; rintro ⟨i, ⟨hi_lt, _⟩, heq⟩
        have := congrArg Fin.val (τ.injective heq); omega
      exact ⟨z, hzE, by rw [gammaAt_def, Perm.mul_apply, rotDownPerm_apply_of_notMem τ g ℓ hnot]⟩

theorem leftAddExcl_gammaAt (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g)
    (hn : g + ℓ ≤ m + 1) {x : Fin m} (hx : x ∈ prefixC π g ℓ) :
    leftAddExcl (gammaAt π g ℓ hg hn x hx) g ℓ =
      leftAddExcl (gammaStep3 π g ℓ hg hn x hx) g ℓ := by
  let τ := gammaStep3 π g ℓ hg hn x hx
  ext w; simp only [mem_leftAddExcl_iff, gapLevelExcp_add_gammaAt π hg hn hx]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [gammaAt_def, Perm.mul_apply]
    exact (mem_leftAddExcl_iff τ g ℓ _).mp
      (rotDownPerm_apply_mem τ g ℓ ((mem_leftAddExcl_iff τ g ℓ _).mpr ⟨i, hi, rfl⟩))
  · rintro ⟨i, hi, hieq⟩
    have hw : w ∈ leftAddExcl τ g ℓ := (mem_leftAddExcl_iff τ g ℓ _).mpr ⟨i, hi, hieq⟩
    rw [← rotDownPerm_image_leftAddExcl τ g ℓ, Finset.mem_image] at hw
    obtain ⟨u, hu, hueq⟩ := hw
    obtain ⟨j, hj, hjeq⟩ := (mem_leftAddExcl_iff τ g ℓ u).mp hu
    exact ⟨j, hj, by rw [gammaAt_def, Perm.mul_apply, hjeq, hueq]⟩

theorem gammaAt_apply_step3Target (π : Perm (Fin m)) {g ℓ : ℕ} (hg : 1 ≤ g)
    (hn : g + ℓ ≤ m + 1) {x : Fin m} (hx : x ∈ prefixC π g ℓ) :
    let K := gammaKList π g ℓ hg hn x hx
    let q := K.idxOf (gammaStep3Target π g ℓ hg hx)
    have hq : K.length - 1 - q < K.length := by
      have hK : K.length = (gammaKList π g ℓ hg hn x hx).length := rfl
      have := List.idxOf_lt_length_of_mem (gammaStep3Target_mem_K π hg hn hx)
      dsimp [q]; omega
    let τ' := gammaAt π g ℓ hg hn x hx
    have hne : (leftAddExcl τ' g ℓ).Nonempty := by
      rw [leftAddExcl_gammaAt π hg hn hx]
      exact ⟨_, minAddLevelLetter_mem_leftAddExcl π hg hn hx⟩
    τ' (K[K.length - 1 - q]'hq) = (leftAddExcl τ' g ℓ).max' hne := by
  intro K q hq τ' hne
  let τ := gammaStep3 π g ℓ hg hn x hx
  have hneτ : (leftAddExcl τ g ℓ).Nonempty :=
    ⟨_, minAddLevelLetter_mem_leftAddExcl π hg hn hx⟩
  have hmin : minAddLevelLetter π g ℓ = (leftAddExcl τ g ℓ).min' hneτ :=
    le_antisymm (Finset.le_min' _ _ _ fun _ hv ↦ minAddLevelLetter_le_of_mem_leftAddExcl π hg hn hx
      hv) (Finset.min'_le _ _ (minAddLevelLetter_mem_leftAddExcl π hg hn hx))
  have hmax_eq : (leftAddExcl τ g ℓ).max' hneτ = (leftAddExcl τ' g ℓ).max' hne := by
    have heqS : leftAddExcl τ g ℓ = leftAddExcl τ' g ℓ := (leftAddExcl_gammaAt π hg hn hx).symm
    refine le_antisymm ?_ ?_
    · exact Finset.le_max' _ _ (heqS ▸ Finset.max'_mem _ hneτ)
    · exact Finset.le_max' _ _ (heqS.symm ▸ Finset.max'_mem _ hne)
  dsimp only [τ']
  rw [← hmax_eq, gammaAt_def, Perm.mul_apply, gammaStep3_apply_target π hg hn hx, hmin,
    rotDownPerm_apply_min' τ g ℓ hneτ]

/-- **Lemma 3.6**: $\gamma_{m+1,g,\ell}$ preserves
`gGapLevelExcedanceCount g ℓ` on $\mathcal{Z}_{m+1,g,\ell}$. -/
theorem gapLevelExc_gammaMap {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ) (hn : g + ℓ ≤ m + 1)
    {π : Perm (Fin m)} {c : Fin (m + 1)} (hZ : InDomainZ g ℓ hg hℓ hn π c) :
    (gammaMap g ℓ hg hℓ hn π c).gGapLevelExcedanceCount g ℓ =
      π.gGapLevelExcedanceCount g ℓ := by
  rw [inDomainZ_iff] at hZ
  obtain ⟨x, hx, hcx⟩ := hZ
  rw [gammaMap_eq_gammaAt hg hℓ hn hx hcx]
  let ℓ₀ : Fin (m + 1) := ⟨ℓ - 1, by omega⟩
  rw [Perm.gGapLevelExcedanceCount_eq_card_filter_excedanceLetterPos,
    Perm.gGapLevelExcedanceCount_eq_card_filter_excedanceLetterPos,
    gapLevelExcp_gammaAt π hg hn hx, gapLevelExcp_gammaStep3 π hg hn hx,
    gapLevelExcp_gammaStep2 π hg hn hx]
  refine Finset.card_bij (fun z _ ↦ (⟨z.val - 1, by omega⟩ : Fin m)) ?_ ?_ ?_
  · intro z hz
    obtain ⟨hzM, hzℓ⟩ := Finset.mem_filter.mp hz
    obtain ⟨i, hiE, rfl⟩ := Finset.mem_map.mp hzM
    rcases lt_or_ge i.castSucc ℓ₀ with hlt | hle
    · rw [Fin.succAboveEmb_apply, Fin.succAbove_of_castSucc_lt ℓ₀ i hlt, Fin.val_castSucc] at hzℓ
      have : i.val < ℓ - 1 := hlt; omega
    · have hsucc_eq : ℓ₀.succAboveEmb i = i.succ := by
        rw [Fin.succAboveEmb_apply, Fin.succAbove_of_le_castSucc ℓ₀ i hle]
      have hieq : (⟨(ℓ₀.succAboveEmb i).val - 1, by
          have : (ℓ₀.succAboveEmb i).val < m + 1 := (ℓ₀.succAboveEmb i).isLt; omega⟩ : Fin m) =
          i := Fin.ext (by dsimp only; rw [hsucc_eq, Fin.val_succ]; omega)
      rw [hieq]; exact Finset.mem_filter.mpr ⟨hiE, by have : ℓ - 1 ≤ i.val := hle; omega⟩
  · intro z₁ hz₁ z₂ hz₂ heq
    obtain ⟨hzM₁, hzℓ₁⟩ := Finset.mem_filter.mp hz₁
    obtain ⟨hzM₂, hzℓ₂⟩ := Finset.mem_filter.mp hz₂
    obtain ⟨i₁, _, rfl⟩ := Finset.mem_map.mp hzM₁
    obtain ⟨i₂, _, rfl⟩ := Finset.mem_map.mp hzM₂
    have hge1 : ℓ₀ ≤ i₁.castSucc := by
      by_contra hnot
      rw [Fin.succAboveEmb_apply, Fin.succAbove_of_castSucc_lt ℓ₀ i₁ (not_le.mp hnot),
        Fin.val_castSucc] at hzℓ₁
      have : i₁.val < ℓ₀.val := not_le.mp hnot; dsimp [ℓ₀] at this; omega
    have hge2 : ℓ₀ ≤ i₂.castSucc := by
      by_contra hnot
      rw [Fin.succAboveEmb_apply, Fin.succAbove_of_castSucc_lt ℓ₀ i₂ (not_le.mp hnot),
        Fin.val_castSucc] at hzℓ₂
      have : i₂.val < ℓ₀.val := not_le.mp hnot; dsimp [ℓ₀] at this; omega
    rw [Fin.succAboveEmb_apply, Fin.succAbove_of_le_castSucc ℓ₀ i₁ hge1] at heq ⊢
    rw [Fin.succAboveEmb_apply, Fin.succAbove_of_le_castSucc ℓ₀ i₂ hge2] at heq ⊢
    have hv := congrArg Fin.val heq; simp only [Fin.val_succ] at hv
    exact congrArg Fin.succ (Fin.ext (by omega))
  · intro i hi
    obtain ⟨hiE, hiℓ⟩ := Finset.mem_filter.mp hi
    have hle : ℓ₀ ≤ i.castSucc := Fin.le_def.mpr (by dsimp [ℓ₀]; omega)
    refine ⟨i.succ, Finset.mem_filter.mpr ⟨Finset.mem_map.mpr
        ⟨i, hiE, by rw [Fin.succAboveEmb_apply]; exact Fin.succAbove_of_le_castSucc ℓ₀ i hle⟩,
      by simp only [Fin.val_succ]; omega⟩, Fin.ext (by simp)⟩

end Step3And4

end Papers.arxiv_2501_12083
