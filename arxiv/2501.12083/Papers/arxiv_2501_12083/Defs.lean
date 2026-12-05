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

public import PaperLib.Combinatorics.Enumerative.EulerMahonian.LiuDenert

import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort

/-!
# Prefix Index Sets and Codomain Partition Predicates for `arxiv-2501.12083`

This module defines the prefix index partition sets ($\mathcal{A}(\pi)$, $\mathcal{B}(\pi)$,
$\mathcal{C}(\pi)$, $\mathcal{B}^*(\pi)$) and the codomain permutation subsets
($\mathfrak{S}_{m+1, g, \ell}$, $\mathfrak{S}^{(1)}_{m+1, g, \ell}$, proper permutations,
$\mathfrak{S}^{(2)}_{m+1, g, \ell}$, $\mathfrak{S}^{(3)}_{m+1, g, \ell}$) for the formalization
of Kaimei Huang and Sherry H. F. Yan, *Further results on $r$-Euler-Mahonian statistics*
(`arXiv:2501.12083v1`), under standard Lean axioms on canonical
`PaperLib.Combinatorics.Enumerative.EulerMahonian` carriers.

## Main declarations

* Prefix index sets: `prefixA`, `prefixB`, `prefixC`, `prefixBStar`, disjointness, union,
  and cardinality identities.
* Codomain partition predicates: `InPermSet`, `InPermSet1`, `leftExcpSet`, `maxLeftExcpPos`,
  `betweenNexcpDesc`, `IsProperPerm`, `InPermSet2`, `InPermSet3`, with mutual disjointness and
  exhaustiveness.

## Source correspondence

- `main.tex` (`arXiv:2501.12083v1`):
  - L389--402, L1515--1523: prefix sets $\mathcal{A}(\pi)$, $\mathcal{B}(\pi)$,
    $\mathcal{C}(\pi)$, $\mathcal{B}^*(\pi)$ and cardinality identities.
  - L484--495: codomain sets $\mathfrak{S}_{n,g,\ell}$ and
    $\mathfrak{S}^{(1),(2),(3)}_{n,g,\ell}$ and proper permutations.

## Formalization Notes

None for the definitions in this module.
-/

public section

open Equiv

namespace Papers.arxiv_2501_12083

/-! ### Section 1: Prefix Index Sets -/

section PrefixSets

variable {m : ℕ}

/-- The prefix set $\mathcal{A}(\pi)$ of indices `i : Fin m` with
`i ∈ π.gGapLevelExcedanceLetterPos g ℓ`, `g + ℓ ≤ (π i).val + 1`, and `i.val + 1 < ℓ`. -/
def prefixA (π : Perm (Fin m)) (g ℓ : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun i : Fin m ↦
    i ∈ π.gGapLevelExcedanceLetterPos g ℓ ∧ g + ℓ ≤ (π i).val + 1 ∧ i.val + 1 < ℓ

theorem prefixA_def (π : Perm (Fin m)) (g ℓ : ℕ) :
    prefixA π g ℓ = Finset.univ.filter fun i : Fin m ↦
      i ∈ π.gGapLevelExcedanceLetterPos g ℓ ∧ g + ℓ ≤ (π i).val + 1 ∧ i.val + 1 < ℓ := by
  rfl

@[simp, grind =]
theorem mem_prefixA_iff (π : Perm (Fin m)) (g ℓ : ℕ) (i : Fin m) :
    i ∈ prefixA π g ℓ ↔ g + ℓ ≤ (π i).val + 1 ∧ i.val + 1 < ℓ := by
  simp only [prefixA_def, Finset.mem_filter, Finset.mem_univ, true_and,
    Perm.mem_gGapLevelExcedanceLetterPos_iff]
  omega

/-- Equivalent characterization of `prefixA` via `gGapLevelExcedanceLetterPos g (g + ℓ)`. -/
theorem mem_prefixA_iff_excp_add (π : Perm (Fin m)) (g ℓ : ℕ) (i : Fin m) :
    i ∈ prefixA π g ℓ ↔ i ∈ π.gGapLevelExcedanceLetterPos g (g + ℓ) ∧ i.val + 1 < ℓ := by
  rw [mem_prefixA_iff, Perm.mem_gGapLevelExcedanceLetterPos_iff]; omega

/-- The prefix set $\mathcal{B}(\pi)$ of indices `i : Fin m` with
`i ∉ π.gGapLevelExcedanceLetterPos g ℓ` and `i.val + 1 < ℓ`. -/
def prefixB (π : Perm (Fin m)) (g ℓ : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun i : Fin m ↦ i ∉ π.gGapLevelExcedanceLetterPos g ℓ ∧ i.val + 1 < ℓ

theorem prefixB_def (π : Perm (Fin m)) (g ℓ : ℕ) :
    prefixB π g ℓ = Finset.univ.filter fun i : Fin m ↦
      i ∉ π.gGapLevelExcedanceLetterPos g ℓ ∧ i.val + 1 < ℓ := by rfl

@[grind =]
theorem mem_prefixB_iff (π : Perm (Fin m)) (g ℓ : ℕ) (i : Fin m) :
    i ∈ prefixB π g ℓ ↔ i ∉ π.gGapLevelExcedanceLetterPos g ℓ ∧ i.val + 1 < ℓ := by
  simp only [prefixB_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The prefix set $\mathcal{C}(\pi)$ of indices `i : Fin m` with
`i ∈ π.gGapLevelExcedanceLetterPos g ℓ`, `(π i).val + 1 < g + ℓ`, and `i.val + 1 < ℓ`. -/
def prefixC (π : Perm (Fin m)) (g ℓ : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun i : Fin m ↦
    i ∈ π.gGapLevelExcedanceLetterPos g ℓ ∧ (π i).val + 1 < g + ℓ ∧ i.val + 1 < ℓ

theorem prefixC_def (π : Perm (Fin m)) (g ℓ : ℕ) :
    prefixC π g ℓ = Finset.univ.filter fun i : Fin m ↦
      i ∈ π.gGapLevelExcedanceLetterPos g ℓ ∧ (π i).val + 1 < g + ℓ ∧ i.val + 1 < ℓ := by rfl

@[grind =]
theorem mem_prefixC_iff (π : Perm (Fin m)) (g ℓ : ℕ) (i : Fin m) :
    i ∈ prefixC π g ℓ ↔
      i ∈ π.gGapLevelExcedanceLetterPos g ℓ ∧ (π i).val + 1 < g + ℓ ∧ i.val + 1 < ℓ := by
  simp only [prefixC_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The prefix set $\mathcal{B}^*(\pi)$ of indices `i : Fin m` with `(π i).val + 1 < g + ℓ`
and `i.val + 1 < ℓ`. -/
def prefixBStar (π : Perm (Fin m)) (g ℓ : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun i : Fin m ↦ (π i).val + 1 < g + ℓ ∧ i.val + 1 < ℓ

theorem prefixBStar_def (π : Perm (Fin m)) (g ℓ : ℕ) :
    prefixBStar π g ℓ = Finset.univ.filter fun i : Fin m ↦
      (π i).val + 1 < g + ℓ ∧ i.val + 1 < ℓ := by rfl

@[simp, grind =]
theorem mem_prefixBStar_iff (π : Perm (Fin m)) (g ℓ : ℕ) (i : Fin m) :
    i ∈ prefixBStar π g ℓ ↔ (π i).val + 1 < g + ℓ ∧ i.val + 1 < ℓ := by
  simp [prefixBStar_def]

/-- Equivalent characterization of `prefixBStar` via
`gGapLevelExcedanceLetterPos g (g + ℓ)`. -/
theorem mem_prefixBStar_iff_not_excp_add (π : Perm (Fin m)) (g ℓ : ℕ) (i : Fin m) :
    i ∈ prefixBStar π g ℓ ↔ i ∉ π.gGapLevelExcedanceLetterPos g (g + ℓ) ∧ i.val + 1 < ℓ := by
  rw [mem_prefixBStar_iff, Perm.mem_gGapLevelExcedanceLetterPos_iff]; omega

theorem disjoint_prefixA_prefixB (π : Perm (Fin m)) (g ℓ : ℕ) :
    Disjoint (prefixA π g ℓ) (prefixB π g ℓ) := by
  rw [Finset.disjoint_left]; intro i hiA hiB
  rw [mem_prefixA_iff] at hiA
  rw [mem_prefixB_iff, Perm.mem_gGapLevelExcedanceLetterPos_iff] at hiB; omega

theorem disjoint_prefixA_prefixC (π : Perm (Fin m)) (g ℓ : ℕ) :
    Disjoint (prefixA π g ℓ) (prefixC π g ℓ) := by
  rw [Finset.disjoint_left]; intro i hiA hiC
  rw [mem_prefixA_iff] at hiA; rw [mem_prefixC_iff] at hiC; omega

theorem disjoint_prefixB_prefixC (π : Perm (Fin m)) (g ℓ : ℕ) :
    Disjoint (prefixB π g ℓ) (prefixC π g ℓ) := by
  rw [Finset.disjoint_left]; intro i hiB hiC
  rw [mem_prefixB_iff] at hiB; rw [mem_prefixC_iff] at hiC; exact hiB.1 hiC.1

theorem disjoint_prefixA_prefixBStar (π : Perm (Fin m)) (g ℓ : ℕ) :
    Disjoint (prefixA π g ℓ) (prefixBStar π g ℓ) := by
  rw [Finset.disjoint_left]; intro i hiA hiBS
  rw [mem_prefixA_iff] at hiA; rw [mem_prefixBStar_iff] at hiBS; omega

theorem prefixBStar_eq_union (π : Perm (Fin m)) (g ℓ : ℕ) :
    prefixBStar π g ℓ = prefixB π g ℓ ∪ prefixC π g ℓ := by
  ext i; simp only [mem_prefixBStar_iff, Finset.mem_union, mem_prefixB_iff, mem_prefixC_iff,
    Perm.mem_gGapLevelExcedanceLetterPos_iff]
  by_cases h : (i : ℕ) + g ≤ (π i).val ∧ ℓ ≤ (π i).val + 1 <;> omega

theorem card_prefixBStar (π : Perm (Fin m)) (g ℓ : ℕ) :
    (prefixBStar π g ℓ).card = (prefixB π g ℓ).card + (prefixC π g ℓ).card := by
  rw [prefixBStar_eq_union, Finset.card_union_of_disjoint (disjoint_prefixB_prefixC π g ℓ)]

/-- Every `(g, g + ℓ)`-excedance letter is a `(g, ℓ)`-excedance letter. -/
theorem gapLevelExcl_add_subset (π : Perm (Fin m)) (g ℓ : ℕ) :
    π.gGapLevelExcl g (g + ℓ) ⊆ π.gGapLevelExcl g ℓ := by
  intro v hv; rw [Perm.mem_gGapLevelExcl_iff_symm] at hv ⊢; omega

/-- A `(g, ℓ)`-excedance letter `v` with `v.val + 1 < g + ℓ` has preimage in `prefixC`. -/
theorem symm_mem_prefixC_of_mem_excl_lt (π : Perm (Fin m)) (g ℓ : ℕ) {v : Fin m}
    (hv : v ∈ π.gGapLevelExcl g ℓ) (hlt : v.val + 1 < g + ℓ) :
    π.symm v ∈ prefixC π g ℓ := by
  rw [Perm.mem_gGapLevelExcl_iff_symm] at hv
  rw [mem_prefixC_iff, Perm.mem_gGapLevelExcedanceLetterPos_iff, Equiv.apply_symm_apply]; omega

/-- Partition of `π.gGapLevelExcl g ℓ` into `gGapLevelExcl g (g + ℓ)` and
`(prefixC π g ℓ).image π`. -/
theorem gapLevelExcl_eq_union_image_prefixC (π : Perm (Fin m)) (g ℓ : ℕ) :
    π.gGapLevelExcl g ℓ = π.gGapLevelExcl g (g + ℓ) ∪ (prefixC π g ℓ).image π := by
  ext v; simp only [Finset.mem_union, Finset.mem_image, mem_prefixC_iff,
    Perm.mem_gGapLevelExcl_iff_symm, Perm.mem_gGapLevelExcedanceLetterPos_iff]
  constructor
  · intro hv
    by_cases hgl : g + ℓ ≤ v.val + 1
    · exact Or.inl ⟨hv.1, hgl⟩
    · exact Or.inr ⟨π.symm v, ⟨⟨by simpa using hv.1, by simpa using hv.2⟩,
        by simpa using Nat.lt_of_not_ge hgl, by omega⟩, Equiv.apply_symm_apply π v⟩
  · rintro (⟨h1, h2⟩ | ⟨i, ⟨hi, _, _⟩, rfl⟩)
    · exact ⟨h1, by omega⟩
    · simpa using hi

theorem card_prefixA_add_gapLevelExc (π : Perm (Fin m)) (g ℓ : ℕ) :
    (prefixA π g ℓ).card + π.gGapLevelExcedanceCount g ℓ = (π.gGapLevelExcl g (g + ℓ)).card := by
  rw [Perm.card_gGapLevelExcl, Perm.gGapLevelExcedanceCount_def]
  have hdisj : Disjoint (prefixA π g ℓ) (π.gGapLevelExcedanceSet g ℓ) := by
    rw [Finset.disjoint_left]; intro i hiA hiE
    rw [mem_prefixA_iff] at hiA
    rw [Perm.mem_gGapLevelExcedanceSet_iff] at hiE
    omega
  rw [← Finset.card_union_of_disjoint hdisj]; congr 1; ext i
  simp only [Finset.mem_union, mem_prefixA_iff, Perm.mem_gGapLevelExcedanceSet_iff,
    Perm.mem_gGapLevelExcedanceLetterPos_iff]
  omega

theorem card_prefixA_add_card_prefixC_add_gapLevelExc (π : Perm (Fin m)) (g ℓ : ℕ) :
    (prefixA π g ℓ).card + (prefixC π g ℓ).card + π.gGapLevelExcedanceCount g ℓ =
      (π.gGapLevelExcl g ℓ).card := by
  have hdisj : Disjoint (π.gGapLevelExcl g (g + ℓ)) ((prefixC π g ℓ).image π) := by
    rw [Finset.disjoint_left]; intro v hv1 hv2
    rw [Perm.mem_gGapLevelExcl_iff_symm] at hv1
    rcases Finset.mem_image.mp hv2 with ⟨i, hiC, rfl⟩
    rw [mem_prefixC_iff] at hiC; omega
  rw [gapLevelExcl_eq_union_image_prefixC π g ℓ, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ π.injective, ← card_prefixA_add_gapLevelExc π g ℓ]
  omega

theorem card_prefixA_add_card_prefixBStar (π : Perm (Fin m)) {g ℓ : ℕ}
    (_hg : 1 ≤ g) (hn : g + ℓ ≤ m + 1) :
    (prefixA π g ℓ).card + (prefixBStar π g ℓ).card = ℓ - 1 := by
  rw [← Finset.card_union_of_disjoint (disjoint_prefixA_prefixBStar π g ℓ)]
  have hunion : prefixA π g ℓ ∪ prefixBStar π g ℓ =
      Finset.univ.filter fun i : Fin m ↦ i.val < ℓ - 1 := by
    ext i; simp only [Finset.mem_union, mem_prefixA_iff, mem_prefixBStar_iff,
      Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [hunion]
  have hcard : (Finset.univ.filter fun i : Fin m ↦ i.val < ℓ - 1).card =
      (Finset.univ : Finset (Fin (ℓ - 1))).card :=
    Finset.card_bij (fun i hi ↦ (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin (ℓ - 1)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (ℓ - 1) → ℕ) h))
      (fun b _ ↦ ⟨⟨b.val, by omega⟩, by simp, Fin.ext rfl⟩)
  simpa using hcard

theorem card_prefixA_add_card_prefixB_add_card_prefixC (π : Perm (Fin m)) {g ℓ : ℕ}
    (hg : 1 ≤ g) (hn : g + ℓ ≤ m + 1) :
    (prefixA π g ℓ).card + (prefixB π g ℓ).card + (prefixC π g ℓ).card = ℓ - 1 := by
  have h := card_prefixA_add_card_prefixBStar π hg hn; rw [card_prefixBStar] at h; omega

theorem card_prefixB_add_card_gapLevelExcl (π : Perm (Fin m)) {g ℓ : ℕ}
    (hg : 1 ≤ g) (hn : g + ℓ ≤ m + 1) :
    (prefixB π g ℓ).card + (π.gGapLevelExcl g ℓ).card =
      π.gGapLevelExcedanceCount g ℓ + (ℓ - 1) := by
  have h1 := card_prefixA_add_card_prefixC_add_gapLevelExc π g ℓ
  have h2 := card_prefixA_add_card_prefixB_add_card_prefixC π hg hn; omega

theorem card_prefixBStar_add_card_gapLevelExcl_add (π : Perm (Fin m)) {g ℓ : ℕ}
    (hg : 1 ≤ g) (hn : g + ℓ ≤ m + 1) :
    (prefixBStar π g ℓ).card + (π.gGapLevelExcl g (g + ℓ)).card =
      π.gGapLevelExcedanceCount g ℓ + (ℓ - 1) := by
  have h1 := card_prefixA_add_gapLevelExc π g ℓ
  have h2 := card_prefixA_add_card_prefixBStar π hg hn; omega

end PrefixSets

/-! ### Section 2: Codomain Partition Predicates -/

section CodomainPartition

variable {m : ℕ}

/-- Codomain subset $\mathfrak{S}_{m+1, g, \ell}$: permutations `τ : Perm (Fin (m + 1))` having
no $g$-gap $(g+\ell)$-level grande-fixed place `z` with `ℓ - 1 ≤ z.val`. -/
def InPermSet (g ℓ : ℕ) (τ : Perm (Fin (m + 1))) : Prop :=
  ∀ z : Fin (m + 1), ℓ - 1 ≤ z.val → ¬ τ.IsGapLevelGrandeFixedAt g (g + ℓ) z

@[simp, grind =]
theorem inPermSet_iff (g ℓ : ℕ) (τ : Perm (Fin (m + 1))) :
    InPermSet g ℓ τ ↔
      ∀ z : Fin (m + 1), ℓ - 1 ≤ z.val → ¬ τ.IsGapLevelGrandeFixedAt g (g + ℓ) z := Iff.rfl

/-- Codomain subset $\mathfrak{S}^{(1)}_{m+1, g, \ell}$: permutations in `InPermSet g ℓ` with
`g + ℓ ≤ (τ ⟨ℓ - 1, _⟩).val + 1`. -/
def InPermSet1 (g ℓ : ℕ) (hn : g + ℓ ≤ m + 1) (τ : Perm (Fin (m + 1))) : Prop :=
  InPermSet g ℓ τ ∧ g + ℓ ≤ (τ ⟨ℓ - 1, by omega⟩).val + 1

@[simp, grind =]
theorem inPermSet1_iff (g ℓ : ℕ) (hn : g + ℓ ≤ m + 1) (τ : Perm (Fin (m + 1))) :
    InPermSet1 g ℓ hn τ ↔ InPermSet g ℓ τ ∧ g + ℓ ≤ (τ ⟨ℓ - 1, by omega⟩).val + 1 := Iff.rfl

/-- The finset of $g$-gap $\ell$-level excedance places of `τ` strictly to the left of `ℓ - 1`. -/
def leftExcpSet (g ℓ : ℕ) (τ : Perm (Fin (m + 1))) : Finset (Fin (m + 1)) :=
  (τ.gGapLevelExcedanceLetterPos g ℓ).filter fun i : Fin (m + 1) ↦ i.val + 1 < ℓ

theorem leftExcpSet_def (g ℓ : ℕ) (τ : Perm (Fin (m + 1))) :
    leftExcpSet g ℓ τ =
      (τ.gGapLevelExcedanceLetterPos g ℓ).filter fun i : Fin (m + 1) ↦ i.val + 1 < ℓ := by rfl

@[grind =]
theorem mem_leftExcpSet_iff (g ℓ : ℕ) (τ : Perm (Fin (m + 1))) (i : Fin (m + 1)) :
    i ∈ leftExcpSet g ℓ τ ↔ i ∈ τ.gGapLevelExcedanceLetterPos g ℓ ∧ i.val + 1 < ℓ := by
  simp only [leftExcpSet_def, Finset.mem_filter]

/-- If `τ ∈ InPermSet g ℓ` and `¬ InPermSet1 g ℓ hn τ`, then `leftExcpSet g ℓ τ` is nonempty
(indeed, the preimage of `min' (τ.gGapLevelExcl g (g + ℓ))` lies strictly to the left of `ℓ - 1`).
-/
theorem leftExcpSet_nonempty_of_inPermSet_not_inPermSet1 {g ℓ : ℕ} (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ)
    (hn : g + ℓ ≤ m + 1) {τ : Perm (Fin (m + 1))} (hS : InPermSet g ℓ τ)
    (hnot1 : ¬ InPermSet1 g ℓ hn τ) : (leftExcpSet g ℓ τ).Nonempty := by
  have hlt_at : (τ ⟨ℓ - 1, by omega⟩).val + 1 < g + ℓ := by
    by_contra hge; exact hnot1 ⟨hS, Nat.le_of_not_lt hge⟩
  have hlast_mem : Fin.last m ∈ τ.gGapLevelExcl g (g + ℓ) := by
    rw [Perm.mem_gGapLevelExcl_iff_symm]
    refine ⟨?_, by simp only [Fin.val_last]; omega⟩
    by_contra hlt
    have hge : m + 1 - g ≤ (τ.symm (Fin.last m)).val := by
      simp only [Fin.val_last] at hlt; omega
    exact hS (τ.symm (Fin.last m)) (by omega)
      ((Perm.isGapLevelGrandeFixedAt_iff _ _ _ _).mpr
        (Or.inl ⟨by simp only [Equiv.apply_symm_apply, Fin.val_last], by omega⟩))
  have hne : (τ.gGapLevelExcl g (g + ℓ)).Nonempty := ⟨Fin.last m, hlast_mem⟩
  let w : Fin (m + 1) := (τ.gGapLevelExcl g (g + ℓ)).min' hne
  have hw_mem := Finset.min'_mem _ hne
  let x₀ : Fin (m + 1) := τ.symm w
  have hx₀_excp : x₀ ∈ τ.gGapLevelExcedanceLetterPos g (g + ℓ) := by
    rw [Perm.mem_gGapLevelExcedanceLetterPos_iff, Equiv.apply_symm_apply]
    exact (Perm.mem_gGapLevelExcl_iff_symm τ g (g + ℓ) w).mp hw_mem
  have hx₀_lt : x₀.val + 1 < ℓ := by
    by_contra hge
    have hgf : τ.IsGapLevelGrandeFixedAt g (g + ℓ) x₀ :=
      (Perm.isGapLevelGrandeFixedAt_iff _ _ _ _).mpr
        (Or.inr (Or.inr ⟨hx₀_excp, fun u hu ⟨_, hult⟩ ↦ by
          rw [Equiv.apply_symm_apply] at hult
          exact not_le_of_gt hult (Finset.min'_le _ u hu)⟩))
    exact hS x₀ (by omega) hgf
  refine ⟨x₀, (mem_leftExcpSet_iff g ℓ τ x₀).mpr ⟨?_, hx₀_lt⟩⟩
  rw [Perm.mem_gGapLevelExcedanceLetterPos_iff] at hx₀_excp ⊢; omega

/-- Position `x` in `leftExcpSet g ℓ τ` maximizing `τ x`, given a nonemptiness proof. -/
def maxLeftExcpPos (g ℓ : ℕ) (τ : Perm (Fin (m + 1))) (hne : (leftExcpSet g ℓ τ).Nonempty) :
    Fin (m + 1) :=
  τ.symm (((leftExcpSet g ℓ τ).image τ).max' (hne.image τ))

theorem maxLeftExcpPos_def (g ℓ : ℕ) (τ : Perm (Fin (m + 1)))
    (hne : (leftExcpSet g ℓ τ).Nonempty) :
    maxLeftExcpPos g ℓ τ hne = τ.symm (((leftExcpSet g ℓ τ).image τ).max' (hne.image τ)) := by rfl

theorem maxLeftExcpPos_mem (g ℓ : ℕ) (τ : Perm (Fin (m + 1)))
    (hne : (leftExcpSet g ℓ τ).Nonempty) :
    maxLeftExcpPos g ℓ τ hne ∈ leftExcpSet g ℓ τ := by
  rw [maxLeftExcpPos_def]
  rcases Finset.mem_image.mp (Finset.max'_mem ((leftExcpSet g ℓ τ).image τ) (hne.image τ)) with
    ⟨i, hi, heq⟩
  rw [← heq, Equiv.symm_apply_apply]; exact hi

theorem le_apply_maxLeftExcpPos (g ℓ : ℕ) (τ : Perm (Fin (m + 1)))
    (hne : (leftExcpSet g ℓ τ).Nonempty) {i : Fin (m + 1)} (hi : i ∈ leftExcpSet g ℓ τ) :
    τ i ≤ τ (maxLeftExcpPos g ℓ τ hne) := by
  rw [maxLeftExcpPos_def, Equiv.apply_symm_apply]
  exact Finset.le_max' ((leftExcpSet g ℓ τ).image τ) (τ i) (Finset.mem_image_of_mem τ hi)

/-- Decreasing list of non-$g$-gap-$\ell$-level excedance places `i` with
`x.val < i.val ≤ ℓ - 1`, used to define properness. -/
def betweenNexcpDesc (g ℓ : ℕ) (τ : Perm (Fin (m + 1))) (x : Fin (m + 1)) : List (Fin (m + 1)) :=
  ((Finset.univ.filter fun i : Fin (m + 1) ↦
      x.val < i.val ∧ i.val ≤ ℓ - 1 ∧ i ∉ τ.gGapLevelExcedanceLetterPos g ℓ).sort
    (· ≤ ·)).reverse

theorem betweenNexcpDesc_def (g ℓ : ℕ) (τ : Perm (Fin (m + 1))) (x : Fin (m + 1)) :
    betweenNexcpDesc g ℓ τ x =
      ((Finset.univ.filter fun i : Fin (m + 1) ↦
        x.val < i.val ∧ i.val ≤ ℓ - 1 ∧ i ∉ τ.gGapLevelExcedanceLetterPos g ℓ).sort
        (· ≤ ·)).reverse := by rfl

@[grind =]
theorem mem_betweenNexcpDesc_iff (g ℓ : ℕ) (τ : Perm (Fin (m + 1))) (x i : Fin (m + 1)) :
    i ∈ betweenNexcpDesc g ℓ τ x ↔
      x.val < i.val ∧ i.val ≤ ℓ - 1 ∧ i ∉ τ.gGapLevelExcedanceLetterPos g ℓ := by
  simp only [betweenNexcpDesc_def, List.mem_reverse, Finset.mem_sort, Finset.mem_filter,
    Finset.mem_univ, true_and]

/-- Properness predicate for `τ`: with `x = maxLeftExcpPos` and `L = betweenNexcpDesc g ℓ τ x`,
every `0 ≤ j < L.length` satisfies `(τ L[j]).val + 1 < ℓ ∨ (τ L[j]).val < nextPos.val + g`
where `nextPos = L[j + 1]` (or `x` for the last element). -/
def IsProperPerm (g ℓ : ℕ) (τ : Perm (Fin (m + 1))) : Prop :=
  ∃ hne : (leftExcpSet g ℓ τ).Nonempty,
    let x := maxLeftExcpPos g ℓ τ hne
    let L := betweenNexcpDesc g ℓ τ x
    ∀ (j : ℕ) (hj : j < L.length),
      let nextPos : Fin (m + 1) := if h : j + 1 < L.length then L[j + 1] else x
      (τ L[j]).val + 1 < ℓ ∨ (τ L[j]).val < nextPos.val + g

@[simp, grind =]
theorem isProperPerm_iff (g ℓ : ℕ) (τ : Perm (Fin (m + 1))) :
    IsProperPerm g ℓ τ ↔
      ∃ hne : (leftExcpSet g ℓ τ).Nonempty,
        let x := maxLeftExcpPos g ℓ τ hne
        let L := betweenNexcpDesc g ℓ τ x
        ∀ (j : ℕ) (hj : j < L.length),
          let nextPos : Fin (m + 1) := if h : j + 1 < L.length then L[j + 1] else x
          (τ L[j]).val + 1 < ℓ ∨ (τ L[j]).val < nextPos.val + g := Iff.rfl

/-- Codomain subset $\mathfrak{S}^{(2)}_{m+1, g, \ell}$ of proper permutations in
$\mathfrak{S}_{m+1, g, \ell} \setminus \mathfrak{S}^{(1)}_{m+1, g, \ell}$. -/
def InPermSet2 (g ℓ : ℕ) (hn : g + ℓ ≤ m + 1) (τ : Perm (Fin (m + 1))) : Prop :=
  InPermSet g ℓ τ ∧ ¬ InPermSet1 g ℓ hn τ ∧ IsProperPerm g ℓ τ

@[simp, grind =]
theorem inPermSet2_iff (g ℓ : ℕ) (hn : g + ℓ ≤ m + 1) (τ : Perm (Fin (m + 1))) :
    InPermSet2 g ℓ hn τ ↔ InPermSet g ℓ τ ∧ ¬ InPermSet1 g ℓ hn τ ∧ IsProperPerm g ℓ τ := Iff.rfl

/-- Codomain subset $\mathfrak{S}^{(3)}_{m+1, g, \ell}$ of improper permutations in
$\mathfrak{S}_{m+1, g, \ell} \setminus \mathfrak{S}^{(1)}_{m+1, g, \ell}$. -/
def InPermSet3 (g ℓ : ℕ) (hn : g + ℓ ≤ m + 1) (τ : Perm (Fin (m + 1))) : Prop :=
  InPermSet g ℓ τ ∧ ¬ InPermSet1 g ℓ hn τ ∧ ¬ IsProperPerm g ℓ τ

@[simp, grind =]
theorem inPermSet3_iff (g ℓ : ℕ) (hn : g + ℓ ≤ m + 1) (τ : Perm (Fin (m + 1))) :
    InPermSet3 g ℓ hn τ ↔ InPermSet g ℓ τ ∧ ¬ InPermSet1 g ℓ hn τ ∧ ¬ IsProperPerm g ℓ τ := Iff.rfl

/-- Exhaustiveness of the four-way codomain partition of `Perm (Fin (m + 1))`. -/
theorem inPermSet_four_exhaustive (g ℓ : ℕ) (hn : g + ℓ ≤ m + 1) (τ : Perm (Fin (m + 1))) :
    InPermSet1 g ℓ hn τ ∨ InPermSet2 g ℓ hn τ ∨ InPermSet3 g ℓ hn τ ∨ ¬ InPermSet g ℓ τ := by
  by_cases hS : InPermSet g ℓ τ
  · by_cases h1 : InPermSet1 g ℓ hn τ
    · exact Or.inl h1
    · by_cases hp : IsProperPerm g ℓ τ
      · exact Or.inr (Or.inl ⟨hS, h1, hp⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hS, h1, hp⟩))
  · exact Or.inr (Or.inr (Or.inr hS))

theorem not_inPermSet1_and_inPermSet2 {g ℓ : ℕ} {hn : g + ℓ ≤ m + 1} {τ : Perm (Fin (m + 1))} :
    ¬ (InPermSet1 g ℓ hn τ ∧ InPermSet2 g ℓ hn τ) := fun ⟨h1, h2⟩ ↦ h2.2.1 h1

theorem not_inPermSet1_and_inPermSet3 {g ℓ : ℕ} {hn : g + ℓ ≤ m + 1} {τ : Perm (Fin (m + 1))} :
    ¬ (InPermSet1 g ℓ hn τ ∧ InPermSet3 g ℓ hn τ) := fun ⟨h1, h3⟩ ↦ h3.2.1 h1

theorem not_inPermSet2_and_inPermSet3 {g ℓ : ℕ} {hn : g + ℓ ≤ m + 1} {τ : Perm (Fin (m + 1))} :
    ¬ (InPermSet2 g ℓ hn τ ∧ InPermSet3 g ℓ hn τ) := fun ⟨h2, h3⟩ ↦ h3.2.2 h2.2.2

theorem not_inPermSet1_and_not_inPermSet {g ℓ : ℕ} {hn : g + ℓ ≤ m + 1} {τ : Perm (Fin (m + 1))} :
    ¬ (InPermSet1 g ℓ hn τ ∧ ¬ InPermSet g ℓ τ) := fun ⟨h1, hnot⟩ ↦ hnot h1.1

theorem not_inPermSet2_and_not_inPermSet {g ℓ : ℕ} {hn : g + ℓ ≤ m + 1} {τ : Perm (Fin (m + 1))} :
    ¬ (InPermSet2 g ℓ hn τ ∧ ¬ InPermSet g ℓ τ) := fun ⟨h2, hnot⟩ ↦ hnot h2.1

theorem not_inPermSet3_and_not_inPermSet {g ℓ : ℕ} {hn : g + ℓ ≤ m + 1} {τ : Perm (Fin (m + 1))} :
    ¬ (InPermSet3 g ℓ hn τ ∧ ¬ InPermSet g ℓ τ) := fun ⟨h3, hnot⟩ ↦ hnot h3.1

end CodomainPartition

end Papers.arxiv_2501_12083
