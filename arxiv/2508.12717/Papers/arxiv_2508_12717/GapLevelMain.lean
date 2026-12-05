module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shao-Hua Liu, "New $r$-Euler-Mahonian
   Statistics Involving Denert's Statistic", arXiv:2508.12717, https://arxiv.org/abs/2508.12717,
   DOI: https://doi.org/10.37236/15094. Original paper copyright (c) 2025-2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_12717.GapLevelInverse

/-!
# Generalized $(g, \ell, h)$-Gap Level Euler--Mahonian Theorems and Corollaries

This module establishes the step update of `gGapLevelExcedanceSet` (both in the intermediate
$B_{g,h,\ell}$-threshold form and in the simplified $(g + \ell - 1)$-threshold form) and
`gGapLevelExcedanceCount` under `phiGapLevelDen`, proving the main $(g + \ell - 1)$-Euler--Mahonian
theorems and classical / $r$-gap / $r$-level specialization corollaries of `arXiv:2508.12717`
(`New_r_Euler_Mahonian_statistics.tex`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_12717.gGapLevelExcedanceSet_eq_filter_gGapLevelExcedanceLetterPos`,
  `Papers.arxiv_2508_12717.gGapLevelExcedanceSet_subset_gGapLevelExcedanceLetterPos`:
  characterization and inclusion of `gGapLevelExcedanceSet g l` inside
  `gGapLevelExcedanceLetterPos g h` when `h ≤ g + l`.
* `Papers.arxiv_2508_12717.gGapLevelA`, `Papers.arxiv_2508_12717.gGapLevelA_def`,
  `Papers.arxiv_2508_12717.mem_gGapLevelA_iff`, `Papers.arxiv_2508_12717.gGapLevelB`,
  `Papers.arxiv_2508_12717.gGapLevelB_def`, `Papers.arxiv_2508_12717.mem_gGapLevelB_iff`:
  auxiliary low-position sets $A_{g,h,\ell}(\sigma)$ and $B_{g,h,\ell}(\sigma)$ in `Fin n`, with
  membership APIs.
* `Papers.arxiv_2508_12717.gGapLevelExcedanceCount_add_card_gGapLevelA`,
  `Papers.arxiv_2508_12717.card_gGapLevelA_add_card_gGapLevelB`,
  `Papers.arxiv_2508_12717.card_gGapLevelExcedanceLetterPos_add_card_gGapLevelB`,
  `Papers.arxiv_2508_12717.mem_gGapLevelB_sortedPosList_getElem_iff`: partition identities and
  initial-segment characterization of `gGapLevelB` in `sortedPosList`.
* `Papers.arxiv_2508_12717.gGapLevelExcedanceSet_phiGapLevelDen_b`,
  `Papers.arxiv_2508_12717.gGapLevelExcedanceSet_phiGapLevelDen`,
  `Papers.arxiv_2508_12717.gGapLevelExcedanceCount_phiGapLevelDen`: step update of
  `gGapLevelExcedanceSet` and `gGapLevelExcedanceCount` under `phiGapLevelDen`.
* `Papers.arxiv_2508_12717.gGapLevelExcedanceCount_gGapLevelDenert_isREulerMahonian`:
  $(g\mathrm{exc}_\ell, g\mathrm{den}_h)$ is $(g + \ell - 1)$-Euler--Mahonian for `1 ≤ g`,
  `1 ≤ l`, `1 ≤ h ≤ g + l`.
* `Papers.arxiv_2508_12717.rLevelExcedanceCount_rLevelDenert_isREulerMahonian_of_le`,
  `Papers.arxiv_2508_12717.rLevelExcedanceCount_rLevelDenert_isREulerMahonian`,
  `Papers.arxiv_2508_12717.gGapLevelExcedanceCount_gGapLevelDenert_self_isREulerMahonian`,
  `Papers.arxiv_2508_12717.gGapLevelExcedanceCount_gGapLevelDenert_add_isREulerMahonian`:
  level and gap-level specialization corollaries (`g = 1`, Huang--Lin--Yan, and Huang--Yan).
* `Papers.arxiv_2508_12717.rExcedanceCount_rDenert_isREulerMahonian`,
  `Papers.arxiv_2508_12717.rExcedanceCount_isREulerian`,
  `Papers.arxiv_2508_12717.excedanceCount_isEulerian`: $r$-gap Euler--Mahonian specialization
  $(r\mathrm{exc}, r\mathrm{den})$ (`l = 1`), $r$-Eulerianity of $r\mathrm{exc}$, and Eulerianity
  of $\mathrm{exc}$.

## Source correspondence

- `New_r_Euler_Mahonian_statistics.tex` (`arXiv:2508.12717v1`):
  - Section 1.2 (lines 234--235, 262, 336--338):
    `rExcedanceCount_rDenert_isREulerMahonian`, `rExcedanceCount_isREulerian`,
    `excedanceCount_isEulerian`.
  - Section 1.2, Theorem 1.1 (lines 305--307):
    `rLevelExcedanceCount_rLevelDenert_isREulerMahonian`.
  - Section 1.2, Theorem 1.2 (lines 340--346):
    `gGapLevelExcedanceCount_gGapLevelDenert_self_isREulerMahonian`,
    `gGapLevelExcedanceCount_gGapLevelDenert_add_isREulerMahonian`.
  - Section 1.3, Theorem 1.4 (lines 363--367) and Section 4:
    `gGapLevelExcedanceCount_gGapLevelDenert_isREulerMahonian`.
  - Section 1.3, Corollary 1.1 (lines 378--381):
    `rLevelExcedanceCount_rLevelDenert_isREulerMahonian_of_le`.
  - Section 4, Lemma 4.1:
    `gGapLevelExcedanceSet_eq_filter_gGapLevelExcedanceLetterPos`,
    `gGapLevelExcedanceSet_subset_gGapLevelExcedanceLetterPos`.
  - Section 4, Eq. (4.8) (lines 1385--1415):
    `gGapLevelA`, `gGapLevelB`, `gGapLevelExcedanceCount_add_card_gGapLevelA`,
    `card_gGapLevelA_add_card_gGapLevelB`,
    `card_gGapLevelExcedanceLetterPos_add_card_gGapLevelB`,
    `mem_gGapLevelB_sortedPosList_getElem_iff`, `gGapLevelExcedanceSet_phiGapLevelDen_b`,
    `gGapLevelExcedanceSet_phiGapLevelDen`, `gGapLevelExcedanceCount_phiGapLevelDen`.
-/

@[expose] public section

namespace Papers.arxiv_2508_12717

open Equiv Equiv.Perm

/-! ### Step update of `gGapLevelExcedanceSet` and `gGapLevelExcedanceCount` -/

section StepExcedanceUpdate

/-- When `h ≤ g + l`, `σ.gGapLevelExcedanceSet g l` consists precisely of those positions `i` in
`σ.gGapLevelExcedanceLetterPos g h` satisfying `l ≤ (i : ℕ) + 1` (in $0$-indexed coordinates). -/
theorem gGapLevelExcedanceSet_eq_filter_gGapLevelExcedanceLetterPos {n : ℕ} (σ : Perm (Fin n))
    {g l h : ℕ} (hh : h ≤ g + l) :
    σ.gGapLevelExcedanceSet g l =
      (σ.gGapLevelExcedanceLetterPos g h).filter fun i : Fin n ↦ l ≤ (i : ℕ) + 1 := by
  ext i
  simp only [mem_gGapLevelExcedanceSet_iff, Finset.mem_filter, mem_gGapLevelExcedanceLetterPos_iff]
  exact ⟨fun ⟨hig, hli⟩ ↦ ⟨⟨hig, by omega⟩, hli⟩, fun ⟨⟨hig, _⟩, hli⟩ ↦ ⟨hig, hli⟩⟩

/-- When `h ≤ g + l`, `σ.gGapLevelExcedanceSet g l` is a subset of
`σ.gGapLevelExcedanceLetterPos g h`. -/
theorem gGapLevelExcedanceSet_subset_gGapLevelExcedanceLetterPos {n : ℕ} (σ : Perm (Fin n))
    {g l h : ℕ} (hh : h ≤ g + l) :
    σ.gGapLevelExcedanceSet g l ⊆ σ.gGapLevelExcedanceLetterPos g h := by
  rw [gGapLevelExcedanceSet_eq_filter_gGapLevelExcedanceLetterPos σ hh]
  exact Finset.filter_subset _ _

/-- The auxiliary finset $A_{g,h,\ell}(\sigma) = \{i \in g\mathrm{Exclp}_h(\sigma) \mid
i + 1 < \ell\}$ of $g$-gap $h$-level excedance-letter positions strictly before level $\ell$
(in $0$-indexed coordinates). -/
def gGapLevelA {n : ℕ} (σ : Perm (Fin n)) (g h l : ℕ) : Finset (Fin n) :=
  (σ.gGapLevelExcedanceLetterPos g h).filter fun i : Fin n ↦ (i : ℕ) + 1 < l

/-- Definitional expansion of `gGapLevelA`. -/
lemma gGapLevelA_def {n : ℕ} (σ : Perm (Fin n)) (g h l : ℕ) :
    gGapLevelA σ g h l =
      (σ.gGapLevelExcedanceLetterPos g h).filter fun i : Fin n ↦ (i : ℕ) + 1 < l := rfl

/-- Membership characterization of `gGapLevelA`. -/
@[simp, grind =]
theorem mem_gGapLevelA_iff {n : ℕ} (σ : Perm (Fin n)) (g h l : ℕ) (i : Fin n) :
    i ∈ gGapLevelA σ g h l ↔
      ((i : ℕ) + g ≤ (σ i : ℕ) ∧ h ≤ (σ i : ℕ) + 1) ∧ (i : ℕ) + 1 < l := by
  simp [gGapLevelA_def]

/-- The auxiliary finset $B_{g,h,\ell}(\sigma) = \{i \notin g\mathrm{Exclp}_h(\sigma) \mid
i + 1 < \ell\}$ of non-$g$-gap $h$-level excedance-letter positions strictly before level $\ell$
(in $0$-indexed coordinates). -/
def gGapLevelB {n : ℕ} (σ : Perm (Fin n)) (g h l : ℕ) : Finset (Fin n) :=
  (σ.gGapLevelExcedanceLetterPos g h)ᶜ.filter fun i : Fin n ↦ (i : ℕ) + 1 < l

/-- Definitional expansion of `gGapLevelB`. -/
lemma gGapLevelB_def {n : ℕ} (σ : Perm (Fin n)) (g h l : ℕ) :
    gGapLevelB σ g h l =
      (σ.gGapLevelExcedanceLetterPos g h)ᶜ.filter fun i : Fin n ↦ (i : ℕ) + 1 < l := rfl

/-- Membership characterization of `gGapLevelB`. -/
@[simp, grind =]
theorem mem_gGapLevelB_iff {n : ℕ} (σ : Perm (Fin n)) (g h l : ℕ) (i : Fin n) :
    i ∈ gGapLevelB σ g h l ↔
      ((σ i : ℕ) < (i : ℕ) + g ∨ (σ i : ℕ) + 1 < h) ∧ (i : ℕ) + 1 < l := by
  simp only [gGapLevelB_def, Finset.mem_filter, Finset.mem_compl,
    mem_gGapLevelExcedanceLetterPos_iff, not_and, not_le, imp_iff_not_or]

/-- When `h ≤ g + l`, `gGapLevelExcedanceLetterPos g h` splits into `gGapLevelExcedanceSet g l`
and `gGapLevelA σ g h l`, giving `σ.gGapLevelExcedanceCount g l + (gGapLevelA σ g h l).card =
(σ.gGapLevelExcedanceLetterPos g h).card`. -/
theorem gGapLevelExcedanceCount_add_card_gGapLevelA {n : ℕ} (σ : Perm (Fin n)) {g l h : ℕ}
    (hh : h ≤ g + l) :
    σ.gGapLevelExcedanceCount g l + (gGapLevelA σ g h l).card =
      (σ.gGapLevelExcedanceLetterPos g h).card := by
  let P := σ.gGapLevelExcedanceLetterPos g h
  have hsplit := Finset.card_filter_add_card_filter_not (s := P) (fun i : Fin n ↦ (i : ℕ) + 1 < l)
  have hge : (P.filter fun i : Fin n ↦ ¬ (i : ℕ) + 1 < l) = σ.gGapLevelExcedanceSet g l := by
    rw [gGapLevelExcedanceSet_eq_filter_gGapLevelExcedanceLetterPos σ hh]
    exact Finset.filter_congr fun i _ ↦ not_lt
  rw [hge, ← gGapLevelExcedanceCount_def, ← gGapLevelA_def, add_comm] at hsplit
  exact hsplit

/-- For `1 ≤ l` and `l ≤ n + 1`, the cardinalities of `gGapLevelA σ g h l` and
`gGapLevelB σ g h l` sum to `l - 1`. -/
theorem card_gGapLevelA_add_card_gGapLevelB {n : ℕ} (σ : Perm (Fin n)) {g h l : ℕ}
    (hl : 1 ≤ l) (hln : l ≤ n + 1) :
    (gGapLevelA σ g h l).card + (gGapLevelB σ g h l).card = l - 1 := by
  let L : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ (i : ℕ) + 1 < l
  have hdisj : Disjoint (gGapLevelA σ g h l) (gGapLevelB σ g h l) := by
    rw [Finset.disjoint_left]
    intro i hA hB
    rw [gGapLevelA_def, Finset.mem_filter] at hA
    rw [gGapLevelB_def, Finset.mem_filter, Finset.mem_compl] at hB
    exact hB.1 hA.1
  have hunion : gGapLevelA σ g h l ∪ gGapLevelB σ g h l = L := by
    ext i
    simp only [Finset.mem_union, gGapLevelA_def, gGapLevelB_def, L, Finset.mem_filter,
      Finset.mem_compl, Finset.mem_univ, true_and]
    tauto
  have hL_eq : L = Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < l - 1 := by
    refine Finset.filter_congr fun i _ ↦ ?_
    omega
  have hL_card : L.card = l - 1 := by
    rw [hL_eq, Fin.card_filter_val_lt, Nat.min_eq_right (by omega)]
  rw [← Finset.card_union_of_disjoint hdisj, hunion, hL_card]

/-- For `1 ≤ l`, `l ≤ n + 1`, and `h ≤ g + l`, `(σ.gGapLevelExcedanceLetterPos g h).card +
(gGapLevelB σ g h l).card = σ.gGapLevelExcedanceCount g l + (l - 1)`. -/
theorem card_gGapLevelExcedanceLetterPos_add_card_gGapLevelB {n : ℕ} (σ : Perm (Fin n))
    {g l h : ℕ} (hl : 1 ≤ l) (hln : l ≤ n + 1) (hh : h ≤ g + l) :
    (σ.gGapLevelExcedanceLetterPos g h).card + (gGapLevelB σ g h l).card =
      σ.gGapLevelExcedanceCount g l + (l - 1) := by
  rw [← gGapLevelExcedanceCount_add_card_gGapLevelA σ hh, add_assoc,
    card_gGapLevelA_add_card_gGapLevelB σ hl hln]

/-- The elements of `gGapLevelB σ g h l` form an initial prefix of
`sortedPosList (σ.gGapLevelExcedanceLetterPos g h)ᶜ`: the `d0`-th entry belongs to
`gGapLevelB σ g h l` if and only if `d0 < (gGapLevelB σ g h l).card`. -/
theorem mem_gGapLevelB_sortedPosList_getElem_iff {n : ℕ} (σ : Perm (Fin n)) (g h l : ℕ)
    {d0 : ℕ} (hd0 : d0 < (sortedPosList (σ.gGapLevelExcedanceLetterPos g h)ᶜ).length) :
    (sortedPosList (σ.gGapLevelExcedanceLetterPos g h)ᶜ)[d0] ∈ gGapLevelB σ g h l ↔
      d0 < (gGapLevelB σ g h l).card := by
  let P := σ.gGapLevelExcedanceLetterPos g h
  let Q := sortedPosList Pᶜ
  have hd0' : d0 < Q.length := hd0
  have hpw : ∀ (i j : ℕ) (hi : i < Q.length) (hj : j < Q.length),
      i < j → Q[i]'hi < Q[j]'hj :=
    List.pairwise_iff_getElem.mp (pairwise_lt_sortedPosList Pᶜ)
  have hnd : Q.Nodup := nodup_sortedPosList Pᶜ
  constructor
  · intro hmem
    rw [gGapLevelB_def, Finset.mem_filter] at hmem
    have hmem_lt : (Q[d0]'hd0' : ℕ) + 1 < l := hmem.2
    have hsub : (Finset.univ.image fun k : Fin (d0 + 1) ↦
        Q[k.val]'(lt_of_lt_of_le k.isLt (Nat.succ_le_of_lt hd0'))) ⊆ gGapLevelB σ g h l := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
      have hk_len : k.val < Q.length := lt_of_lt_of_le k.isLt (Nat.succ_le_of_lt hd0')
      have hxPc : Q[k.val]'hk_len ∈ Pᶜ := (mem_sortedPosList_iff Pᶜ _).mp (List.getElem_mem _)
      have hle_val : (Q[k.val]'hk_len : ℕ) ≤ (Q[d0]'hd0' : ℕ) := by
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ k.isLt) with hlt | heq
        · exact (Fin.lt_def.mp (hpw k.val d0 hk_len hd0' hlt)).le
        · simp [heq]
      rw [gGapLevelB_def, Finset.mem_filter]
      exact ⟨hxPc, by omega⟩
    have hcard_img : (Finset.univ.image fun k : Fin (d0 + 1) ↦
        Q[k.val]'(lt_of_lt_of_le k.isLt (Nat.succ_le_of_lt hd0'))).card = d0 + 1 := by
      rw [Finset.card_image_of_injective _ (fun a b hab ↦ Fin.ext ((hnd.getElem_inj_iff).mp hab)),
        Finset.card_univ, Fintype.card_fin]
    have hle := (Finset.card_le_card hsub).trans_eq' hcard_img
    omega
  · intro hlt_card
    by_contra hnot_mem
    have hmem_Pc : Q[d0]'hd0' ∈ Pᶜ := (mem_sortedPosList_iff Pᶜ _).mp (List.getElem_mem _)
    have hl_le : l ≤ (Q[d0]'hd0' : ℕ) + 1 := by
      rw [gGapLevelB_def, Finset.mem_filter] at hnot_mem
      exact not_lt.mp fun hlt ↦ hnot_mem ⟨hmem_Pc, hlt⟩
    have hsub : gGapLevelB σ g h l ⊆ (Finset.univ.image fun k : Fin d0 ↦
        Q[k.val]'(k.isLt.trans hd0')) := by
      intro x hx
      rw [gGapLevelB_def, Finset.mem_filter] at hx
      have hxQ : x ∈ Q := (mem_sortedPosList_iff Pᶜ x).mpr hx.1
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hxQ
      have hj_lt_l : (Q[j]'hj : ℕ) + 1 < l := hx.2
      have hj_lt : j < d0 := by
        by_contra hge
        rcases lt_or_eq_of_le (not_lt.mp hge) with hdj | rfl
        · have hlt_nat : (Q[d0]'hd0' : ℕ) < (Q[j]'hj : ℕ) := Fin.lt_def.mp (hpw d0 j hd0' hj hdj)
          omega
        · omega
      exact Finset.mem_image.mpr ⟨⟨j, hj_lt⟩, Finset.mem_univ _, rfl⟩
    have hcard_img : (Finset.univ.image fun k : Fin d0 ↦
        Q[k.val]'(k.isLt.trans hd0')).card ≤ d0 := by
      exact (Finset.card_image_le).trans_eq (by simp)
    have hle : (gGapLevelB σ g h l).card ≤ d0 := (Finset.card_le_card hsub).trans hcard_img
    omega

/-- Intermediate $B_{g,h,\ell}$-threshold step update of the $g$-gap $\ell$-level excedance finset
under `phiGapLevelDen` for `1 ≤ g`, `1 ≤ l`, `h ≤ g + l`, and `g + l - 1 ≤ m`. -/
theorem gGapLevelExcedanceSet_phiGapLevelDen_b {g l h m : ℕ} (hg : 1 ≤ g) (hl : 1 ≤ l)
    (hh : h ≤ g + l) (hm : g + l - 1 ≤ m) (σ : Perm (Fin m)) (c : Fin (m + 1)) :
    (phiGapLevelDen g h m σ c).gGapLevelExcedanceSet g l =
      if hc : (c : ℕ) <
          (σ.gGapLevelExcedanceLetterPos g h).card + g + (gGapLevelB σ g h l).card then
        (σ.gGapLevelExcedanceSet g l).map Fin.castSuccEmb
      else
        insert ((sortedPosList (σ.gGapLevelExcedanceLetterPos g h)ᶜ)[(c : ℕ) -
          (σ.gGapLevelExcedanceLetterPos g h).card - g]'(by
            rw [length_sortedPosList, Finset.card_compl, Fintype.card_fin]
            have := Nat.le_of_lt_succ c.isLt
            omega)).castSucc
          ((σ.gGapLevelExcedanceSet g l).map Fin.castSuccEmb) := by
  let P := σ.gGapLevelExcedanceLetterPos g h
  let w := phiGapLevelDen g h m σ c
  have hhm : h ≤ m + 1 := by omega
  have hw_exc : w.gGapLevelExcedanceSet g l =
      (w.gGapLevelExcedanceLetterPos g h).filter fun i : Fin (m + 1) ↦ l ≤ (i : ℕ) + 1 :=
    gGapLevelExcedanceSet_eq_filter_gGapLevelExcedanceLetterPos w hh
  have hmap_filter : ((P.map Fin.castSuccEmb).filter fun i : Fin (m + 1) ↦ l ≤ (i : ℕ) + 1) =
      (σ.gGapLevelExcedanceSet g l).map Fin.castSuccEmb := by
    rw [gGapLevelExcedanceSet_eq_filter_gGapLevelExcedanceLetterPos σ hh]
    ext k
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · simp only [Finset.mem_filter, Finset.mem_map, Fin.coe_castSuccEmb]
      constructor
      · rintro ⟨⟨a, _, ha⟩, _⟩; exact absurd ha (Fin.castSucc_lt_last a).ne
      · rintro ⟨a, _, ha⟩; exact absurd ha (Fin.castSucc_lt_last a).ne
    · simp only [Finset.mem_filter, Finset.mem_map, Fin.coe_castSuccEmb, Fin.castSucc_inj,
        exists_eq_right, Fin.val_castSucc, P]
  have hPcard : P.card = (σ.gGapLevelExcedanceLetterPos g h).card := rfl
  by_cases hc : (c : ℕ) < P.card + g + (gGapLevelB σ g h l).card
  · rw [dite_eq_left hc]
    by_cases hcs : (c : ℕ) < P.card + g
    · rw [hw_exc, gGapLevelExcedanceLetterPos_phiGapLevelDen_lt hg hhm σ hcs, hmap_filter]
    · have hcs' : P.card + g ≤ (c : ℕ) := not_lt.mp hcs
      have hd0 : (c : ℕ) - P.card - g < (sortedPosList Pᶜ).length := by
        rw [length_sortedPosList, Finset.card_compl, Fintype.card_fin]
        have := Nat.le_of_lt_succ c.isLt
        omega
      have hz_B : (sortedPosList Pᶜ)[(c : ℕ) - P.card - g]'hd0 ∈ gGapLevelB σ g h l :=
        (mem_gGapLevelB_sortedPosList_getElem_iff σ g h l hd0).mpr (by omega)
      have hz_lt_l : ¬ l ≤ (((sortedPosList Pᶜ)[(c : ℕ) - P.card - g]'hd0).castSucc : ℕ) + 1 := by
        rw [gGapLevelB_def, Finset.mem_filter] at hz_B
        rw [Fin.val_castSucc]
        omega
      rw [hw_exc, gGapLevelExcedanceLetterPos_phiGapLevelDen_ge hg hhm σ hcs',
        Finset.filter_insert, ite_eq_right hz_lt_l, hmap_filter]
  · rw [dite_eq_right hc]
    have hcs' : P.card + g ≤ (c : ℕ) := by omega
    have hd0 : (c : ℕ) - P.card - g < (sortedPosList Pᶜ).length := by
      rw [length_sortedPosList, Finset.card_compl, Fintype.card_fin]
      have := Nat.le_of_lt_succ c.isLt
      omega
    have hz_notB : (sortedPosList Pᶜ)[(c : ℕ) - P.card - g]'hd0 ∉ gGapLevelB σ g h l :=
      fun hmB ↦ by
        have := (mem_gGapLevelB_sortedPosList_getElem_iff σ g h l hd0).mp hmB
        omega
    have hz_Pc : (sortedPosList Pᶜ)[(c : ℕ) - P.card - g]'hd0 ∈ Pᶜ :=
      (mem_sortedPosList_iff Pᶜ _).mp (List.getElem_mem _)
    have hz_ge_l : l ≤ (((sortedPosList Pᶜ)[(c : ℕ) - P.card - g]'hd0).castSucc : ℕ) + 1 := by
      rw [gGapLevelB_def, Finset.mem_filter] at hz_notB
      rw [Fin.val_castSucc]
      by_contra hlt
      exact hz_notB ⟨hz_Pc, not_le.mp hlt⟩
    rw [hw_exc, gGapLevelExcedanceLetterPos_phiGapLevelDen_ge hg hhm σ hcs',
      Finset.filter_insert, ite_eq_left hz_ge_l, hmap_filter]

/-- Step update of the $g$-gap $\ell$-level excedance finset under `phiGapLevelDen` for `1 ≤ g`,
`1 ≤ l`, `h ≤ g + l`, and `g + l - 1 ≤ m`. -/
theorem gGapLevelExcedanceSet_phiGapLevelDen {g l h m : ℕ} (hg : 1 ≤ g) (hl : 1 ≤ l)
    (hh : h ≤ g + l) (hm : g + l - 1 ≤ m) (σ : Perm (Fin m)) (c : Fin (m + 1)) :
    (phiGapLevelDen g h m σ c).gGapLevelExcedanceSet g l =
      if hc : (c : ℕ) < σ.gGapLevelExcedanceCount g l + (g + l - 1) then
        (σ.gGapLevelExcedanceSet g l).map Fin.castSuccEmb
      else
        insert ((sortedPosList (σ.gGapLevelExcedanceLetterPos g h)ᶜ)[(c : ℕ) -
          (σ.gGapLevelExcedanceLetterPos g h).card - g]'(by
            have hsum := card_gGapLevelExcedanceLetterPos_add_card_gGapLevelB σ hl
              (by omega) hh
            rw [length_sortedPosList, Finset.card_compl, Fintype.card_fin]
            have := Nat.le_of_lt_succ c.isLt
            omega)).castSucc
          ((σ.gGapLevelExcedanceSet g l).map Fin.castSuccEmb) := by
  have hsum := card_gGapLevelExcedanceLetterPos_add_card_gGapLevelB σ hl (by omega) hh
  rw [gGapLevelExcedanceSet_phiGapLevelDen_b hg hl hh hm σ c]
  split_ifs with hc1 hc2
  · rfl
  · omega
  · omega
  · rfl

/-- Step update of the $g$-gap $\ell$-level excedance count under `phiGapLevelDen` for `1 ≤ g`,
`1 ≤ l`, `h ≤ g + l`, and `g + l - 1 ≤ m`. -/
theorem gGapLevelExcedanceCount_phiGapLevelDen {g l h m : ℕ} (hg : 1 ≤ g) (hl : 1 ≤ l)
    (hh : h ≤ g + l) (hm : g + l - 1 ≤ m) (σ : Perm (Fin m)) (c : Fin (m + 1)) :
    (phiGapLevelDen g h m σ c).gGapLevelExcedanceCount g l =
      if (c : ℕ) < σ.gGapLevelExcedanceCount g l + (g + l - 1) then
        σ.gGapLevelExcedanceCount g l
      else
        σ.gGapLevelExcedanceCount g l + 1 := by
  rw [gGapLevelExcedanceCount_def, gGapLevelExcedanceSet_phiGapLevelDen hg hl hh hm σ c]
  split_ifs with hc
  · rw [Finset.card_map, gGapLevelExcedanceCount_def]
  · have hz_not :
        ((sortedPosList (σ.gGapLevelExcedanceLetterPos g h)ᶜ)[(c : ℕ) -
          (σ.gGapLevelExcedanceLetterPos g h).card - g]'(by
            have hsum := card_gGapLevelExcedanceLetterPos_add_card_gGapLevelB σ hl
              (by omega) hh
            rw [length_sortedPosList, Finset.card_compl, Fintype.card_fin]
            have := Nat.le_of_lt_succ c.isLt
            omega)).castSucc ∉
          (σ.gGapLevelExcedanceSet g l).map Fin.castSuccEmb := by
      rw [Finset.mem_map]
      rintro ⟨i, hi, heq⟩
      have hiP := gGapLevelExcedanceSet_subset_gGapLevelExcedanceLetterPos σ hh hi
      have hz_compl :
          (sortedPosList (σ.gGapLevelExcedanceLetterPos g h)ᶜ)[(c : ℕ) -
            (σ.gGapLevelExcedanceLetterPos g h).card - g]'(by
              have hsum := card_gGapLevelExcedanceLetterPos_add_card_gGapLevelB σ hl
                (by omega) hh
              rw [length_sortedPosList, Finset.card_compl, Fintype.card_fin]
              have := Nat.le_of_lt_succ c.isLt
              omega) ∈ (σ.gGapLevelExcedanceLetterPos g h)ᶜ :=
        (mem_sortedPosList_iff _ _).mp (List.getElem_mem _)
      have heq' : i =
          (sortedPosList (σ.gGapLevelExcedanceLetterPos g h)ᶜ)[(c : ℕ) -
            (σ.gGapLevelExcedanceLetterPos g h).card - g]'(by
              have hsum := card_gGapLevelExcedanceLetterPos_add_card_gGapLevelB σ hl
                (by omega) hh
              rw [length_sortedPosList, Finset.card_compl, Fintype.card_fin]
              have := Nat.le_of_lt_succ c.isLt
              omega) :=
        Fin.castSucc_inj.mp (by simpa only [Fin.coe_castSuccEmb] using heq)
      exact Finset.mem_compl.mp hz_compl (heq' ▸ hiP)
    rw [Finset.card_insert_of_notMem hz_not, Finset.card_map, gGapLevelExcedanceCount_def]

end StepExcedanceUpdate

/-! ### Main $(g + \ell - 1)$-Euler--Mahonian theorems and corollaries -/

section MainTheorems

/-- For `1 ≤ g`, `1 ≤ l`, and `1 ≤ h ≤ g + l`, the pair
`(gGapLevelExcedanceCount g l, gGapLevelDenert g h)` is `(g + l - 1)`-Euler--Mahonian. -/
theorem gGapLevelExcedanceCount_gGapLevelDenert_isREulerMahonian {g l h : ℕ} (hg : 1 ≤ g)
    (hl : 1 ≤ l) (hh1 : 1 ≤ h) (hh2 : h ≤ g + l) :
    IsREulerMahonian (g + l - 1)
      (fun _ σ ↦ (σ.gGapLevelExcedanceCount g l, σ.gGapLevelDenert g h)) := by
  refine isREulerMahonian_of_step_bijection (by omega : 1 ≤ g + l - 1)
    (fun _ σ ↦ (σ.gGapLevelExcedanceCount g l, σ.gGapLevelDenert g h)) (fun n hn ↦ ?_)
    (fun m hm ↦ ?_)
  · have hlt : n < g + l := by omega
    have hzero : (fun σ : Perm (Fin n) ↦
        (σ.gGapLevelExcedanceCount g l, σ.gGapLevelDenert g h)) =
        fun σ : Perm (Fin n) ↦ (0, σ.gGapLevelDenert g h) := by
      ext σ
      · exact gGapLevelExcedanceCount_eq_zero_of_lt σ hlt
      · rfl
    rw [hzero]
    have hmah := (isStatEquidistributed_def _ _).mp
      ((isMahonian_def _).mp (gGapLevelDenert_isMahonian hg hh1)) n
    exact hmah.comp (fun x ↦ (0, x))
  · have hhm : h ≤ m + 1 := by omega
    refine ⟨phiGapLevelDenEquiv hg hhm, fun σ c ↦ ?_⟩
    rw [phiGapLevelDenEquiv_apply]
    exact ⟨gGapLevelExcedanceCount_phiGapLevelDen hg hl hh2 hm σ c,
      gGapLevelDenert_phiGapLevelDen hg hhm σ c⟩

/-- For `1 ≤ r` and `1 ≤ h ≤ r + 1`, the pair `(rLevelExcedanceCount r, rLevelDenert h)` is
`r`-Euler--Mahonian. -/
theorem rLevelExcedanceCount_rLevelDenert_isREulerMahonian_of_le {r h : ℕ} (hr : 1 ≤ r)
    (hh1 : 1 ≤ h) (hh2 : h ≤ r + 1) :
    IsREulerMahonian r (fun _ σ ↦ (σ.rLevelExcedanceCount r, σ.rLevelDenert h)) := by
  have hmain := gGapLevelExcedanceCount_gGapLevelDenert_isREulerMahonian (g := 1) (l := r)
    (h := h) le_rfl hr hh1 (by omega)
  simpa only [gGapLevelExcedanceCount_one_left, gGapLevelDenert_one_left,
    show 1 + r - 1 = r by omega] using hmain

/-- For `1 ≤ r`, the pair `(rLevelExcedanceCount r, rLevelDenert r)` is `r`-Euler--Mahonian. -/
theorem rLevelExcedanceCount_rLevelDenert_isREulerMahonian {r : ℕ} (hr : 1 ≤ r) :
    IsREulerMahonian r (fun _ σ ↦ (σ.rLevelExcedanceCount r, σ.rLevelDenert r)) :=
  rLevelExcedanceCount_rLevelDenert_isREulerMahonian_of_le hr hr (Nat.le_succ r)

/-- For `1 ≤ g` and `1 ≤ l`, `(gGapLevelExcedanceCount g l, gGapLevelDenert g l)` is
`(g + l - 1)`-Euler--Mahonian. -/
theorem gGapLevelExcedanceCount_gGapLevelDenert_self_isREulerMahonian {g l : ℕ} (hg : 1 ≤ g)
    (hl : 1 ≤ l) :
    IsREulerMahonian (g + l - 1)
      (fun _ σ ↦ (σ.gGapLevelExcedanceCount g l, σ.gGapLevelDenert g l)) :=
  gGapLevelExcedanceCount_gGapLevelDenert_isREulerMahonian hg hl hl (Nat.le_add_left l g)

/-- For `1 ≤ g` and `1 ≤ l`, `(gGapLevelExcedanceCount g l, gGapLevelDenert g (g + l))` is
`(g + l - 1)`-Euler--Mahonian. -/
theorem gGapLevelExcedanceCount_gGapLevelDenert_add_isREulerMahonian {g l : ℕ} (hg : 1 ≤ g)
    (hl : 1 ≤ l) :
    IsREulerMahonian (g + l - 1)
      (fun _ σ ↦ (σ.gGapLevelExcedanceCount g l, σ.gGapLevelDenert g (g + l))) :=
  gGapLevelExcedanceCount_gGapLevelDenert_isREulerMahonian hg hl (by omega) le_rfl

/-- For `1 ≤ r`, the pair `(rExcedanceCount r, rDenert r)` is `r`-Euler--Mahonian. -/
theorem rExcedanceCount_rDenert_isREulerMahonian {r : ℕ} (hr : 1 ≤ r) :
    IsREulerMahonian r (fun _ σ ↦ (σ.rExcedanceCount r, σ.rDenert r)) := by
  have h := gGapLevelExcedanceCount_gGapLevelDenert_self_isREulerMahonian hr le_rfl
  simpa only [Nat.add_sub_cancel, gGapLevelExcedanceCount_one_right,
    gGapLevelDenert_one_right] using h

/-- For `1 ≤ r`, the $r$-excedance statistic `rExcedanceCount r` is `r`-Eulerian. -/
theorem rExcedanceCount_isREulerian {r : ℕ} (hr : 1 ≤ r) :
    IsREulerian r (fun _ σ ↦ σ.rExcedanceCount r) := by
  rw [isREulerian_def, isStatEquidistributed_def]
  intro n
  have h := (isStatEquidistributed_def _ _).mp
    ((isREulerMahonian_def _ _).mp (rExcedanceCount_rDenert_isREulerMahonian hr)) n
  exact h.comp Prod.fst

/-- The classical excedance statistic `excedanceCount` is Eulerian. -/
theorem excedanceCount_isEulerian : IsEulerian (fun _ σ ↦ σ.excedanceCount) := by
  rw [← isREulerian_one_iff]
  simpa only [rExcedanceCount_one] using rExcedanceCount_isREulerian le_rfl

end MainTheorems

end Papers.arxiv_2508_12717
