module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongjiang Wu, Zhiyi Liu, Lihua Feng,
   Yongtao Li, "Two results on set families: Sturdiness and intersection", arXiv:2508.19723,
   https://arxiv.org/abs/2508.19723 (DOI: https://doi.org/10.1016/j.jcta.2025.106153).
   Original paper copyright (c) 2025-2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.UpwardShift
public import PaperLib.Combinatorics.SetFamily.Trace
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cross $t$-Intersecting Families, Shifting, and Necessary Intersection Points

Formalization of the shifting lemma from Section 3.1 and all of Section 3.2
(necessary intersection points, Lemmas `\label{34}`–`\label{35}`, and Theorem `\label{n1}`)
of Yongjiang Wu, Zhiyi Liu, Lihua Feng, and Yongtao Li,
*Two results on set families: Sturdiness and intersection* (`arXiv:2508.19723`,
`Frankl_sProblem.tex`).

## Main declarations

- **Cross $t$-intersection and shifting (`Papers.arxiv_2508_19723`)**:
  `IsCrossTIntersecting`, `IsCrossTIntersecting.coordShift`,
  `IsCrossTIntersecting.coordShift_of_lt`, `sum_weight_coordShift`,
  `exists_leftCompressed_pair` (using canonical `Finset.IsLeftCompressed` and
  `Finset.familyCoordSum` from `PaperLib.Combinatorics.SetFamily.UpwardShift`).
- **Necessary intersection points (`Papers.arxiv_2508_19723`)**:
  `necPoints`, `maxNecPoint`, `le_card_initSeg_pred_of_maxNecPoint`,
  `maxNecPoint_coordShift_le`, `necSlice`, `IsNonincreasingWeight`, `familyWeight`,
  `exists_shifted_pair_necPoint_lt`, `intersectPrefix`, `containPrefix`,
  `weight_add_le_max_prefix` (using canonical `Finset.finInitialSegment`).

## Source correspondence

- `Frankl_sProblem.tex` Section 1 & Section 3.1 (`lines 85–87, 358–372`):
  `IsCrossTIntersecting`, Lemma `\label{G23}`, `Finset.IsLeftCompressed`, and
  `exists_leftCompressed_pair`.
- `Frankl_sProblem.tex` Section 3.2 (`lines 413–623`): `necPoints`, `maxNecPoint`,
  Lemma `\label{34}`, Lemma `\label{35}`, and Theorem `\label{n1}` (generalized by omitting
  the unused hypothesis $\ell \le k$).

## Formalization Notes

None for Section 3.2 (the section label typo $[n]$ vs $[k]$ in the Definition of necessary
intersection points is treated as an obvious notational convention).
-/

public section

namespace Papers.arxiv_2508_19723

open Finset

/-! ### 1. Cross $t$-intersecting families and coordinate shifting -/

section CrossTIntersecting

variable {α : Type*} [DecidableEq α] {t t₁ t₂ : ℕ} {ℱ ℱ₁ ℱ₂ 𝒢 𝒢₁ 𝒢₂ : Set (Finset α)}

/-- Two families $\mathcal{F}, \mathcal{G}$ of finite sets are *cross $t$-intersecting* if
$|F \cap G| \ge t$ for all $F \in \mathcal{F}$ and $G \in \mathcal{G}$. -/
def IsCrossTIntersecting (t : ℕ) (ℱ 𝒢 : Set (Finset α)) : Prop :=
  ∀ ⦃F⦄, F ∈ ℱ → ∀ ⦃G⦄, G ∈ 𝒢 → t ≤ #(F ∩ G)

/-- Definitional unfolding of `IsCrossTIntersecting`. -/
lemma isCrossTIntersecting_def (t : ℕ) (ℱ 𝒢 : Set (Finset α)) :
    IsCrossTIntersecting t ℱ 𝒢 = (∀ ⦃F⦄, F ∈ ℱ → ∀ ⦃G⦄, G ∈ 𝒢 → t ≤ #(F ∩ G)) := by rfl

/-- Characterization of `IsCrossTIntersecting`. -/
@[simp, grind =] lemma isCrossTIntersecting_iff :
    IsCrossTIntersecting t ℱ 𝒢 ↔ ∀ ⦃F⦄, F ∈ ℱ → ∀ ⦃G⦄, G ∈ 𝒢 → t ≤ #(F ∩ G) := Iff.rfl

/-- Every pair of families is cross $0$-intersecting. -/
lemma isCrossTIntersecting_zero (ℱ 𝒢 : Set (Finset α)) : IsCrossTIntersecting 0 ℱ 𝒢 :=
  fun _ _ _ _ ↦ Nat.zero_le _

/-- Cross $1$-intersection coincides with `Set.CrossIntersecting`. -/
lemma isCrossTIntersecting_one_iff :
    IsCrossTIntersecting 1 ℱ 𝒢 ↔ Set.CrossIntersecting ℱ 𝒢 :=
  forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦
    Nat.one_le_iff_ne_zero.trans
      (Finset.card_ne_zero.trans Finset.not_disjoint_iff_nonempty_inter.symm)

/-- A family is cross $t$-intersecting with itself iff it is $t$-intersecting. -/
lemma isCrossTIntersecting_self_iff :
    IsCrossTIntersecting t ℱ ℱ ↔ ℱ.IsTIntersecting t := Iff.rfl

/-- Symmetry of `IsCrossTIntersecting`. -/
lemma IsCrossTIntersecting.symm (h : IsCrossTIntersecting t ℱ 𝒢) :
    IsCrossTIntersecting t 𝒢 ℱ := fun G hG F hF ↦ by
  simpa only [Finset.inter_comm] using h hF hG

/-- Commutativity of `IsCrossTIntersecting`. -/
lemma isCrossTIntersecting_comm : IsCrossTIntersecting t ℱ 𝒢 ↔ IsCrossTIntersecting t 𝒢 ℱ :=
  ⟨IsCrossTIntersecting.symm, IsCrossTIntersecting.symm⟩

/-- Antitonicity of `IsCrossTIntersecting` in the threshold $t$. -/
lemma IsCrossTIntersecting.anti_left (ht : t₁ ≤ t₂) (h : IsCrossTIntersecting t₂ ℱ 𝒢) :
    IsCrossTIntersecting t₁ ℱ 𝒢 := fun _ hF _ hG ↦ ht.trans (h hF hG)

/-- Simultaneous downward monotonicity of `IsCrossTIntersecting`. -/
lemma IsCrossTIntersecting.mono (hℱ : ℱ₁ ⊆ ℱ₂) (h𝒢 : 𝒢₁ ⊆ 𝒢₂) (h : IsCrossTIntersecting t ℱ₂ 𝒢₂) :
    IsCrossTIntersecting t ℱ₁ 𝒢₁ := fun _ hF _ hG ↦ h (hℱ hF) (h𝒢 hG)

/-- Shifting preserves cross $t$-intersection: for any $i \ne j$, if $\mathcal{F}$ and
$\mathcal{G}$ are cross $t$-intersecting, then $s_{ij}(\mathcal{F})$ and $s_{ij}(\mathcal{G})$
are cross $t$-intersecting. -/
theorem IsCrossTIntersecting.coordShift {i j : α} (hij : i ≠ j) {ℱ 𝒢 : Finset (Finset α)}
    (h : IsCrossTIntersecting t (ℱ : Set (Finset α)) (𝒢 : Set (Finset α))) :
    IsCrossTIntersecting t (Finset.coordShift i j ℱ : Set (Finset α))
      (Finset.coordShift i j 𝒢 : Set (Finset α)) :=
  fun _ hF _ hG ↦ Finset.le_card_inter_of_mem_coordShift hij h hF hG

end CrossTIntersecting

section CrossTIntersectingOrder

/-- Ordered shifting preservation: for $i < j$, if $\mathcal{F}$ and $\mathcal{G}$ are cross
$t$-intersecting, then $s_{ij}(\mathcal{F})$ and $s_{ij}(\mathcal{G})$ are cross
$t$-intersecting. -/
theorem IsCrossTIntersecting.coordShift_of_lt {α : Type*} [LinearOrder α] {t : ℕ} {i j : α}
    (hij : i < j) {ℱ 𝒢 : Finset (Finset α)}
    (h : IsCrossTIntersecting t (ℱ : Set (Finset α)) (𝒢 : Set (Finset α))) :
    IsCrossTIntersecting t (Finset.coordShift i j ℱ : Set (Finset α))
      (Finset.coordShift i j 𝒢 : Set (Finset α)) :=
  h.coordShift hij.ne

end CrossTIntersectingOrder

section ShiftingProperties

/-- Elementwise map underlying `Finset.coordShift`. -/
def shiftMoveMap {α : Type*} [DecidableEq α] (i j : α) (ℱ : Finset (Finset α))
    (A : Finset α) : Finset α :=
  if i ∉ A ∧ j ∈ A ∧ insert i (A.erase j) ∉ ℱ then insert i (A.erase j) else A

/-- Definitional unfolding of `shiftMoveMap`. -/
lemma shiftMoveMap_def {α : Type*} [DecidableEq α] (i j : α) (ℱ : Finset (Finset α))
    (A : Finset α) :
    shiftMoveMap i j ℱ A =
      if i ∉ A ∧ j ∈ A ∧ insert i (A.erase j) ∉ ℱ then insert i (A.erase j) else A := by rfl

/-- `shiftMoveMap` preserves set cardinality. -/
lemma card_shiftMoveMap {α : Type*} [DecidableEq α] (i j : α)
    (ℱ : Finset (Finset α)) (A : Finset α) : #(shiftMoveMap i j ℱ A) = #A := by
  rw [shiftMoveMap_def]
  split_ifs with h
  · have hi_er : i ∉ A.erase j := mt mem_of_mem_erase h.1
    rw [card_insert_of_notMem hi_er, card_erase_add_one h.2.1]
  · rfl

/-- `coordShift i j ℱ` equals `ℱ.image (shiftMoveMap i j ℱ)` whenever $i \ne j$. -/
lemma coordShift_eq_image_shiftMoveMap {α : Type*} [DecidableEq α] {i j : α}
    (hij : i ≠ j) (ℱ : Finset (Finset α)) :
    coordShift i j ℱ = ℱ.image (shiftMoveMap i j ℱ) := by
  have himg_sub : ℱ.image (shiftMoveMap i j ℱ) ⊆ coordShift i j ℱ := by
    intro B hB
    rcases mem_image.mp hB with ⟨A, hA, rfl⟩
    rw [shiftMoveMap_def]
    split_ifs with h
    · exact mem_coordShift.mpr (Or.inr ⟨h.2.2, mem_insert_self i _,
        fun hj ↦ (mem_insert.mp hj).elim hij.symm (notMem_erase j A),
        by rwa [erase_insert (mt mem_of_mem_erase h.1), insert_erase h.2.1]⟩)
    · refine mem_coordShift.mpr (Or.inl ⟨hA, fun hi hj ↦ ?_⟩)
      by_contra hnot
      exact h ⟨hi, hj, hnot⟩
  have hinj : Set.InjOn (shiftMoveMap i j ℱ) (ℱ : Set (Finset α)) := by
    intro A₁ hA₁ A₂ hA₂ hEq
    simp only [shiftMoveMap_def] at hEq
    split_ifs at hEq with h₁ h₂ h₂
    · have hi₁ : i ∉ A₁.erase j := mt mem_of_mem_erase h₁.1
      have hi₂ : i ∉ A₂.erase j := mt mem_of_mem_erase h₂.1
      have her := congrArg (fun S ↦ S.erase i) hEq
      rw [erase_insert hi₁, erase_insert hi₂] at her
      have hins := congrArg (insert j) her
      rwa [insert_erase h₁.2.1, insert_erase h₂.2.1] at hins
    · exact (h₁.2.2 (hEq ▸ mem_coe.mp hA₂)).elim
    · exact (h₂.2.2 (hEq.symm ▸ mem_coe.mp hA₁)).elim
    · exact hEq
  refine (eq_of_subset_of_card_le himg_sub ?_).symm
  rw [card_image_of_injOn hinj, card_coordShift]

/-- Injectivity of `shiftMoveMap i j ℱ` on `ℱ` when $i \ne j$. -/
lemma injOn_shiftMoveMap {α : Type*} [DecidableEq α] {i j : α} (hij : i ≠ j)
    (ℱ : Finset (Finset α)) : Set.InjOn (shiftMoveMap i j ℱ) (ℱ : Set (Finset α)) := by
  have hcard : #(ℱ.image (shiftMoveMap i j ℱ)) = #ℱ := by
    rw [← coordShift_eq_image_shiftMoveMap hij ℱ, card_coordShift]
  exact card_image_iff.mp hcard

/-- For any $i \ne j$ and any cardinality-only weight $\omega : \mathbb{N} \to \mathbb{R}$,
coordinate shifting preserves $\sum_{A \in \mathcal{F}} \omega(|A|)$. -/
lemma sum_weight_coordShift {α : Type*} [DecidableEq α] {i j : α} (hij : i ≠ j) (ω : ℕ → ℝ)
    (ℱ : Finset (Finset α)) : ∑ A ∈ coordShift i j ℱ, ω #A = ∑ A ∈ ℱ, ω #A := by
  rw [coordShift_eq_image_shiftMoveMap hij ℱ, sum_image (injOn_shiftMoveMap hij ℱ)]
  exact sum_congr rfl fun A _ ↦ congrArg ω (card_shiftMoveMap i j ℱ A)

/-- Coordinate shifting preserves the cardinality upper bound $\mathcal{F} \subseteq
\binom{X}{\le \ell}$. -/
lemma coordShift_subset_powersetCardLe {α : Type*} [DecidableEq α] [Fintype α] {i j : α}
    (hij : i ≠ j) {ℓ : ℕ} {ℱ : Finset (Finset α)}
    (hsub : ℱ ⊆ powersetCardLe ℓ Finset.univ) :
    coordShift i j ℱ ⊆ powersetCardLe ℓ Finset.univ := by
  intro B hB
  rw [coordShift_eq_image_shiftMoveMap hij ℱ, mem_image] at hB
  rcases hB with ⟨A, hA, rfl⟩
  rw [mem_powersetCardLe, card_shiftMoveMap i j ℱ A]
  exact ⟨subset_univ _, (mem_powersetCardLe.mp (hsub hA)).2⟩

/-- **Simultaneous shifting termination**: any pair of families $\mathcal{F}, \mathcal{G}
\subseteq 2^{\mathrm{Fin}\,k}$ can be shifted simultaneously to left-compressed families
$\mathcal{F}', \mathcal{G}'$ preserving cardinalities, cardinality bounds, cross
$t$-intersection, and all cardinality-only weights. -/
theorem exists_leftCompressed_pair {k : ℕ} (ℱ 𝒢 : Finset (Finset (Fin k))) :
    ∃ ℱ' 𝒢' : Finset (Finset (Fin k)),
      IsLeftCompressed ℱ' ∧ IsLeftCompressed 𝒢' ∧ #ℱ' = #ℱ ∧ #𝒢' = #𝒢 ∧
        (∀ ℓ, ℱ ⊆ powersetCardLe ℓ Finset.univ → ℱ' ⊆ powersetCardLe ℓ Finset.univ) ∧
        (∀ ℓ', 𝒢 ⊆ powersetCardLe ℓ' Finset.univ → 𝒢' ⊆ powersetCardLe ℓ' Finset.univ) ∧
        (∀ t, IsCrossTIntersecting t (ℱ : Set (Finset (Fin k))) (𝒢 : Set (Finset (Fin k))) →
          IsCrossTIntersecting t (ℱ' : Set (Finset (Fin k))) (𝒢' : Set (Finset (Fin k)))) ∧
        (∀ ω : ℕ → ℝ, ∑ F ∈ ℱ', ω #F = ∑ F ∈ ℱ, ω #F) ∧
        (∀ ω : ℕ → ℝ, ∑ G ∈ 𝒢', ω #G = ∑ G ∈ 𝒢, ω #G) := by
  let w := familyCoordSum ℱ + familyCoordSum 𝒢
  have hw : familyCoordSum ℱ + familyCoordSum 𝒢 = w := rfl
  clear_value w
  induction w using Nat.strong_induction_on generalizing ℱ 𝒢 with
  | ind w ih =>
    by_cases hF : IsLeftCompressed ℱ
    · by_cases hG : IsLeftCompressed 𝒢
      · exact ⟨ℱ, 𝒢, hF, hG, rfl, rfl, fun _ h ↦ h, fun _ h ↦ h, fun _ h ↦ h,
          fun _ ↦ rfl, fun _ ↦ rfl⟩
      · obtain ⟨i, j, hij, hltG⟩ := not_isLeftCompressed_iff_exists_coordShift_lt.mp hG
        have hlt : familyCoordSum (coordShift i j ℱ) + familyCoordSum (coordShift i j 𝒢) < w := by
          have hleF := familyCoordSum_coordShift_le hij ℱ
          omega
        obtain ⟨ℱ', 𝒢', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
          ih _ hlt (coordShift i j ℱ) (coordShift i j 𝒢) rfl
        exact ⟨ℱ', 𝒢', h1, h2, h3.trans (card_coordShift i j ℱ),
          h4.trans (card_coordShift i j 𝒢),
          fun ℓ hsub ↦ h5 ℓ (coordShift_subset_powersetCardLe hij.ne hsub),
          fun ℓ' hsub ↦ h6 ℓ' (coordShift_subset_powersetCardLe hij.ne hsub),
          fun t hc ↦ h7 t (hc.coordShift_of_lt hij),
          fun ω ↦ (h8 ω).trans (sum_weight_coordShift hij.ne ω ℱ),
          fun ω ↦ (h9 ω).trans (sum_weight_coordShift hij.ne ω 𝒢)⟩
    · obtain ⟨i, j, hij, hltF⟩ := not_isLeftCompressed_iff_exists_coordShift_lt.mp hF
      have hlt : familyCoordSum (coordShift i j ℱ) + familyCoordSum (coordShift i j 𝒢) < w := by
        have hleG := familyCoordSum_coordShift_le hij 𝒢
        omega
      obtain ⟨ℱ', 𝒢', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
        ih _ hlt (coordShift i j ℱ) (coordShift i j 𝒢) rfl
      exact ⟨ℱ', 𝒢', h1, h2, h3.trans (card_coordShift i j ℱ),
        h4.trans (card_coordShift i j 𝒢),
        fun ℓ hsub ↦ h5 ℓ (coordShift_subset_powersetCardLe hij.ne hsub),
        fun ℓ' hsub ↦ h6 ℓ' (coordShift_subset_powersetCardLe hij.ne hsub),
        fun t hc ↦ h7 t (hc.coordShift_of_lt hij),
        fun ω ↦ (h8 ω).trans (sum_weight_coordShift hij.ne ω ℱ),
        fun ω ↦ (h9 ω).trans (sum_weight_coordShift hij.ne ω 𝒢)⟩

end ShiftingProperties

/-! ### 2. Necessary intersection points and Theorem `\label{n1}` -/

section NecessaryIntersectionPoints

/-- Inductive step for `finInitialSegment k (m + 1)` when $m < k$. -/
lemma finInitialSegment_succ {k m : ℕ} (hm : m < k) :
    finInitialSegment k (m + 1) = insert ⟨m, hm⟩ (finInitialSegment k m) := by
  ext x
  simp only [mem_finInitialSegment, mem_insert, Fin.ext_iff]
  omega

/-- The set of necessary intersection points of $\mathcal{F}, \mathcal{G} \subseteq
2^{\mathrm{Fin}\,k}$ at threshold $t$ (stored as 0-based coordinates $x$ representing $a = x + 1
\in [k]$). -/
def necPoints {k : ℕ} (ℱ 𝒢 : Finset (Finset (Fin k))) (t : ℕ) : Finset (Fin k) :=
  Finset.univ.filter fun x : Fin k ↦
    ∃ F ∈ ℱ, ∃ G ∈ 𝒢, #(finInitialSegment k (x.val + 1) ∩ (F ∩ G)) = t ∧ x ∈ F ∩ G

/-- Definitional unfolding of `necPoints`. -/
lemma necPoints_def {k : ℕ} (ℱ 𝒢 : Finset (Finset (Fin k))) (t : ℕ) :
    necPoints ℱ 𝒢 t = Finset.univ.filter fun x : Fin k ↦
      ∃ F ∈ ℱ, ∃ G ∈ 𝒢, #(finInitialSegment k (x.val + 1) ∩ (F ∩ G)) = t ∧ x ∈ F ∩ G := by rfl

/-- Membership characterization for `necPoints`. -/
@[simp, grind =] lemma mem_necPoints {k : ℕ} {ℱ 𝒢 : Finset (Finset (Fin k))} {t : ℕ} {x : Fin k} :
    x ∈ necPoints ℱ 𝒢 t ↔
      ∃ F ∈ ℱ, ∃ G ∈ 𝒢, #(finInitialSegment k (x.val + 1) ∩ (F ∩ G)) = t ∧ x ∈ F ∩ G := by
  simp [necPoints_def]

/-- The maximal necessary intersection point (in 1-based $[k]$ indexing) of $\mathcal{F}$ and
$\mathcal{G}$, equal to $0$ when no necessary intersection point exists. -/
def maxNecPoint {k : ℕ} (ℱ 𝒢 : Finset (Finset (Fin k))) (t : ℕ) : ℕ :=
  (necPoints ℱ 𝒢 t).sup fun x ↦ x.val + 1

/-- Definitional unfolding of `maxNecPoint`. -/
lemma maxNecPoint_def {k : ℕ} (ℱ 𝒢 : Finset (Finset (Fin k))) (t : ℕ) :
    maxNecPoint ℱ 𝒢 t = (necPoints ℱ 𝒢 t).sup fun x ↦ x.val + 1 := by rfl

private lemma maxNecPoint_comm {k : ℕ} (ℱ 𝒢 : Finset (Finset (Fin k))) (t : ℕ) :
    maxNecPoint 𝒢 ℱ t = maxNecPoint ℱ 𝒢 t := by
  simp only [maxNecPoint_def, necPoints_def]
  congr 1; ext x; simp only [mem_filter, mem_univ, true_and]
  constructor <;> rintro ⟨A, hA, B, hB, hc, hx⟩ <;>
    exact ⟨B, hB, A, hA, by rwa [inter_comm B A], by rwa [inter_comm B A]⟩

private lemma exists_necPoint_gt_of_lt {k t m : ℕ} (ht : 1 ≤ t) {F G : Finset (Fin k)}
    (hinter : t ≤ #(F ∩ G)) (hlt : #(finInitialSegment k m ∩ (F ∩ G)) < t) :
    ∃ x : Fin k, m < x.val + 1 ∧ #(finInitialSegment k (x.val + 1) ∩ (F ∩ G)) = t ∧ x ∈ F ∩ G := by
  let S : Finset (Fin k) := Finset.univ.filter fun y : Fin k ↦
    t ≤ #(finInitialSegment k (y.val + 1) ∩ (F ∩ G))
  have hkpos : 0 < k := by
    have hle : #(F ∩ G) ≤ k := by simpa using card_le_univ (F ∩ G)
    omega
  have hS_ne : S.Nonempty := by
    refine ⟨⟨k - 1, Nat.sub_lt hkpos Nat.one_pos⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    have hsucc : k - 1 + 1 = k := Nat.sub_add_cancel hkpos
    simpa [hsucc, finInitialSegment_eq_univ le_rfl] using hinter
  let x := S.min' hS_ne
  have hxS : x ∈ S := min'_mem S hS_ne
  have hx_ge : t ≤ #(finInitialSegment k (x.val + 1) ∩ (F ∩ G)) := (mem_filter.mp hxS).2
  have hx_gt : m < x.val + 1 := by
    by_contra hm_le
    push Not at hm_le
    have hsub : finInitialSegment k (x.val + 1) ∩ (F ∩ G) ⊆
        finInitialSegment k m ∩ (F ∩ G) := fun z hz ↦
      mem_inter.mpr ⟨finInitialSegment_mono hm_le (mem_inter.mp hz).1, (mem_inter.mp hz).2⟩
    have hcard := (card_le_card hsub).trans_lt hlt
    omega
  have hprev_lt : #(finInitialSegment k x.val ∩ (F ∩ G)) < t := by
    cases hxv : x.val with
    | zero => simpa [finInitialSegment_zero] using Nat.pos_of_ne_zero (by omega)
    | succ p =>
      have hp_lt : p < k := by omega
      let y : Fin k := ⟨p, hp_lt⟩
      have hy_lt : y < x := Fin.lt_def.mpr (by simp [y, hxv])
      have hy_not : y ∉ S := fun hyS ↦ (not_le_of_gt hy_lt) (min'_le S y hyS)
      rw [mem_filter] at hy_not
      simp only [mem_univ, true_and, not_le, y] at hy_not
      simpa [hxv] using hy_not
  have hx_succ : finInitialSegment k (x.val + 1) = insert x (finInitialSegment k x.val) := by
    simpa using finInitialSegment_succ x.isLt
  have hx_not_seg : x ∉ finInitialSegment k x.val := by simp [mem_finInitialSegment]
  have hxFG : x ∈ F ∩ G := by
    by_contra hnot
    have hEq : finInitialSegment k (x.val + 1) ∩ (F ∩ G) = finInitialSegment k x.val ∩ (F ∩ G) := by
      rw [hx_succ, insert_inter_of_notMem hnot]
    rw [hEq] at hx_ge
    omega
  have hcard_eq : #(finInitialSegment k (x.val + 1) ∩ (F ∩ G)) =
      #(finInitialSegment k x.val ∩ (F ∩ G)) + 1 := by
    rw [hx_succ, insert_inter_of_mem hxFG, card_insert_of_notMem]
    exact fun hm ↦ hx_not_seg (mem_inter.mp hm).1
  exact ⟨x, hx_gt, by omega, hxFG⟩

/-- Whenever $\mathcal{F}, \mathcal{G} \subseteq 2^{\mathrm{Fin}\,k}$ are nonempty and cross
$t$-intersecting ($t \ge 1$), `necPoints ℱ 𝒢 t` is nonempty and its maximum lies in
$[t, k]$. -/
lemma necPoints_nonempty_and_bounds {k t : ℕ} (ht : 1 ≤ t) {ℱ 𝒢 : Finset (Finset (Fin k))}
    (hℱ : ℱ.Nonempty) (h𝒢 : 𝒢.Nonempty)
    (hcross : IsCrossTIntersecting t (ℱ : Set (Finset (Fin k))) (𝒢 : Set (Finset (Fin k)))) :
    (necPoints ℱ 𝒢 t).Nonempty ∧ t ≤ maxNecPoint ℱ 𝒢 t ∧ maxNecPoint ℱ 𝒢 t ≤ k := by
  obtain ⟨F, hF⟩ := hℱ
  obtain ⟨G, hG⟩ := h𝒢
  obtain ⟨x, _, hcard, hxFG⟩ := exists_necPoint_gt_of_lt ht (hcross hF hG)
    (by rw [finInitialSegment_zero, empty_inter, card_empty]; exact ht)
  have hx_mem : x ∈ necPoints ℱ 𝒢 t := mem_necPoints.mpr ⟨F, hF, G, hG, hcard, hxFG⟩
  have hne : (necPoints ℱ 𝒢 t).Nonempty := ⟨x, hx_mem⟩
  have hge_t : t ≤ maxNecPoint ℱ 𝒢 t := by
    have hx_le : x.val + 1 ≤ maxNecPoint ℱ 𝒢 t :=
      Finset.le_sup (f := fun y : Fin k ↦ y.val + 1) hx_mem
    have hcard_le : #(finInitialSegment k (x.val + 1) ∩ (F ∩ G)) ≤
        #(finInitialSegment k (x.val + 1)) :=
      card_le_card inter_subset_left
    have hseg_le : #(finInitialSegment k (x.val + 1)) = x.val + 1 :=
      card_finInitialSegment_of_le x.isLt
    omega
  have hle_k : maxNecPoint ℱ 𝒢 t ≤ k :=
    Finset.sup_le fun y _ ↦ y.isLt
  exact ⟨hne, hge_t, hle_k⟩

/-- For any $F \in \mathcal{F}$ and $G \in \mathcal{G}$, if $a =
\mathrm{maxNecPoint}\,\mathcal{F}\,\mathcal{G}\,t$, then $|[a] \cap F \cap G| \ge t$. -/
lemma le_card_initSeg_maxNecPoint {k t : ℕ} (ht : 1 ≤ t) {ℱ 𝒢 : Finset (Finset (Fin k))}
    (hcross : IsCrossTIntersecting t (ℱ : Set (Finset (Fin k))) (𝒢 : Set (Finset (Fin k))))
    {F G : Finset (Fin k)} (hF : F ∈ ℱ) (hG : G ∈ 𝒢) :
    t ≤ #(finInitialSegment k (maxNecPoint ℱ 𝒢 t) ∩ (F ∩ G)) := by
  by_contra hlt
  push Not at hlt
  obtain ⟨x, hx_gt, hcard, hxFG⟩ := exists_necPoint_gt_of_lt ht (hcross hF hG) hlt
  have hx_mem : x ∈ necPoints ℱ 𝒢 t := mem_necPoints.mpr ⟨F, hF, G, hG, hcard, hxFG⟩
  have hx_le : x.val + 1 ≤ maxNecPoint ℱ 𝒢 t :=
    Finset.le_sup (f := fun y : Fin k ↦ y.val + 1) hx_mem
  omega

/-- If $\mathcal{F}, \mathcal{G}$ are cross $t$-intersecting ($t \ge 1$) with maximal necessary
intersection point $a$, then $|[a - 1] \cap F \cap G| \ge t - 1$ for all $F \in \mathcal{F}$ and
$G \in \mathcal{G}$. -/
theorem le_card_initSeg_pred_of_maxNecPoint {k t : ℕ} (ht : 1 ≤ t)
    {ℱ 𝒢 : Finset (Finset (Fin k))}
    (hcross : IsCrossTIntersecting t (ℱ : Set (Finset (Fin k))) (𝒢 : Set (Finset (Fin k))))
    {F G : Finset (Fin k)} (hF : F ∈ ℱ) (hG : G ∈ 𝒢) :
    t - 1 ≤ #(finInitialSegment k (maxNecPoint ℱ 𝒢 t - 1) ∩ (F ∩ G)) := by
  have hge := le_card_initSeg_maxNecPoint ht hcross hF hG
  set a := maxNecPoint ℱ 𝒢 t
  have ⟨_, hge_t, ha_le⟩ := necPoints_nonempty_and_bounds ht ⟨F, hF⟩ ⟨G, hG⟩ hcross
  have ha0 : 1 ≤ a := ht.trans hge_t
  have hpred_lt : a - 1 < k := by omega
  have hsucc : finInitialSegment k a = insert ⟨a - 1, hpred_lt⟩ (finInitialSegment k (a - 1)) := by
    have h := finInitialSegment_succ hpred_lt
    rwa [Nat.sub_add_cancel ha0] at h
  have hcard_le : #(finInitialSegment k a ∩ (F ∩ G)) ≤
      #(finInitialSegment k (a - 1) ∩ (F ∩ G)) + 1 := by
    rw [hsucc]
    by_cases hm : (⟨a - 1, hpred_lt⟩ : Fin k) ∈ F ∩ G
    · rw [insert_inter_of_mem hm]
      exact card_insert_le _ _
    · rw [insert_inter_of_notMem hm]
      omega
  omega

private lemma maxNecPoint_coordShift_witness_absurd {k t : ℕ} (ht : 1 ≤ t) {i j : Fin k}
    (hij : i < j) {ℱ 𝒢 : Finset (Finset (Fin k))}
    (hcross : IsCrossTIntersecting t (ℱ : Set (Finset (Fin k))) (𝒢 : Set (Finset (Fin k))))
    {F' G' : Finset (Fin k)} (hF' : F' ∈ coordShift i j ℱ) (hF'_not : F' ∉ ℱ)
    (hG' : G' ∈ coordShift i j 𝒢)
    (hlt : #(finInitialSegment k (maxNecPoint ℱ 𝒢 t) ∩ (F' ∩ G')) < t) : False := by
  rcases mem_coordShift.mp hF' with ⟨hF'in, _⟩ | ⟨_, hiF', hjF', hF⟩
  · exact hF'_not hF'in
  let F : Finset (Fin k) := insert j (F'.erase i)
  have hF_mem : F ∈ ℱ := hF
  set a := maxNecPoint ℱ 𝒢 t
  have hle_a : ∀ G ∈ 𝒢, t ≤ #(finInitialSegment k a ∩ (F ∩ G)) := fun G hG ↦
    le_card_initSeg_maxNecPoint ht hcross hF_mem hG
  by_cases hG'_mem : G' ∈ 𝒢
  · by_cases hiG' : i ∈ G'
    · have hinj_card : #(finInitialSegment k a ∩ (F ∩ G')) ≤
          #(finInitialSegment k a ∩ (F' ∩ G')) := by
        refine Finset.card_le_card_of_injOn (fun x ↦ if x = j then i else x) ?_ ?_
        · intro x hx
          obtain ⟨hxa, hxFG⟩ := mem_inter.mp (mem_coe.mp hx)
          obtain ⟨hxF, hxG'⟩ := mem_inter.mp hxFG
          dsimp only
          split_ifs with hxj
          · subst hxj
            have hia : i ∈ finInitialSegment k a :=
              mem_finInitialSegment.mpr (lt_trans hij (mem_finInitialSegment.mp hxa))
            exact mem_coe.mpr (mem_inter.mpr ⟨hia, mem_inter.mpr ⟨hiF', hiG'⟩⟩)
          · have hxFer : x ∈ F'.erase i := (mem_insert.mp hxF).resolve_left hxj
            exact mem_coe.mpr (mem_inter.mpr ⟨hxa, mem_inter.mpr ⟨mem_of_mem_erase hxFer, hxG'⟩⟩)
        · intro x₁ hx₁ x₂ hx₂ hEq
          have hx₁F := (mem_inter.mp (mem_inter.mp (mem_coe.mp hx₁)).2).1
          have hx₂F := (mem_inter.mp (mem_inter.mp (mem_coe.mp hx₂)).2).1
          dsimp only [F] at hx₁F hx₂F
          have hi₁ : x₁ ≠ i := fun heq ↦
            (mem_insert.mp (heq ▸ hx₁F)).elim hij.ne (notMem_erase i F')
          have hi₂ : x₂ ≠ i := fun heq ↦
            (mem_insert.mp (heq ▸ hx₂F)).elim hij.ne (notMem_erase i F')
          dsimp only at hEq
          split_ifs at hEq with h1 h2
          · rw [h1, h2]
          · exact (hi₂ hEq.symm).elim
          · exact (hi₁ hEq).elim
          · exact hEq
      have hge := hle_a G' hG'_mem
      omega
    · by_cases hjG' : j ∈ G'
      · have hG_mem : insert i (G'.erase j) ∈ 𝒢 := by
          rcases mem_coordShift.mp hG' with ⟨_, himp⟩ | ⟨_, hi', _⟩
          · exact himp hiG' hjG'
          · exact (hiG' hi').elim
        have hinter_eq : F ∩ insert i (G'.erase j) = F' ∩ G' := by
          ext x
          simp only [F, mem_inter, mem_insert, mem_erase]
          by_cases hxi : x = i
          · subst hxi; simp [hij.ne, hiG']
          · by_cases hxj : x = j
            · subst hxj; simp [hij.ne.symm, hjF']
            · simp [hxi, hxj]
        have hge := hle_a (insert i (G'.erase j)) hG_mem
        rw [hinter_eq] at hge
        omega
      · have hsub : finInitialSegment k a ∩ (F ∩ G') ⊆ finInitialSegment k a ∩ (F' ∩ G') := by
          intro x hx
          obtain ⟨hxa, hxFG⟩ := mem_inter.mp hx
          obtain ⟨hxF, hxG'⟩ := mem_inter.mp hxFG
          rcases mem_insert.mp hxF with rfl | hxer
          · exact (hjG' hxG').elim
          · exact mem_inter.mpr ⟨hxa, mem_inter.mpr ⟨mem_of_mem_erase hxer, hxG'⟩⟩
        have hcard := (card_le_card hsub).trans_lt hlt
        have hge := hle_a G' hG'_mem
        omega
  · rcases mem_coordShift.mp hG' with ⟨hG'in, _⟩ | ⟨_, hiG', hjG', hG⟩
    · exact hG'_mem hG'in
    let G : Finset (Fin k) := insert j (G'.erase i)
    have hG_mem : G ∈ 𝒢 := hG
    have hge := hle_a G hG_mem
    by_cases hja : j ∈ finInitialSegment k a
    · have hia : i ∈ finInitialSegment k a :=
        mem_finInitialSegment.mpr (lt_trans hij (mem_finInitialSegment.mp hja))
      have hinj_eq : (finInitialSegment k a ∩ (F ∩ G)).erase j =
          (finInitialSegment k a ∩ (F' ∩ G')).erase i := by
        ext x
        simp only [F, G, mem_erase, mem_inter, mem_insert]
        by_cases hxi : x = i
        · subst hxi; simp [hij.ne]
        · by_cases hxj : x = j
          · subst hxj; simp [hij.ne.symm, hjF']
          · simp [hxi, hxj]
      have hj_mem : j ∈ finInitialSegment k a ∩ (F ∩ G) :=
        mem_inter.mpr ⟨hja, mem_inter.mpr ⟨mem_insert_self _ _, mem_insert_self _ _⟩⟩
      have hi_mem : i ∈ finInitialSegment k a ∩ (F' ∩ G') :=
        mem_inter.mpr ⟨hia, mem_inter.mpr ⟨hiF', hiG'⟩⟩
      have hcard_eq : #(finInitialSegment k a ∩ (F ∩ G)) =
          #(finInitialSegment k a ∩ (F' ∩ G')) := by
        have h1 := card_erase_add_one hj_mem
        have h2 := card_erase_add_one hi_mem
        rw [hinj_eq] at h1
        omega
      omega
    · have hsub : finInitialSegment k a ∩ (F ∩ G) ⊆ finInitialSegment k a ∩ (F' ∩ G') := by
        intro x hx
        obtain ⟨hxa, hxFG⟩ := mem_inter.mp hx
        obtain ⟨hxF, hxG⟩ := mem_inter.mp hxFG
        have hxj : x ≠ j := fun hEq ↦ hja (hEq ▸ hxa)
        have hxF' := mem_of_mem_erase ((mem_insert.mp hxF).resolve_left hxj)
        have hxG' := mem_of_mem_erase ((mem_insert.mp hxG).resolve_left hxj)
        exact mem_inter.mpr ⟨hxa, mem_inter.mpr ⟨hxF', hxG'⟩⟩
      have hcard := (card_le_card hsub).trans_lt hlt
      omega

/-- For $i < j$ and cross $t$-intersecting $\mathcal{F}, \mathcal{G} \subseteq
2^{\mathrm{Fin}\,k}$ ($t \ge 1$), the maximal necessary intersection point of $s_{ij}(\mathcal{F})$
and $s_{ij}(\mathcal{G})$ is at most $\mathrm{maxNecPoint}\,\mathcal{F}\,\mathcal{G}\,t$. -/
theorem maxNecPoint_coordShift_le {k t : ℕ} (ht : 1 ≤ t) {i j : Fin k} (hij : i < j)
    {ℱ 𝒢 : Finset (Finset (Fin k))}
    (hcross : IsCrossTIntersecting t (ℱ : Set (Finset (Fin k))) (𝒢 : Set (Finset (Fin k)))) :
    maxNecPoint (coordShift i j ℱ) (coordShift i j 𝒢) t ≤ maxNecPoint ℱ 𝒢 t := by
  rw [maxNecPoint_def]
  refine Finset.sup_le fun b hb ↦ ?_
  rcases mem_necPoints.mp hb with ⟨F', hF', G', hG', hcard, hbFG⟩
  by_contra hgt
  push Not at hgt
  have hlt_a : #(finInitialSegment k (maxNecPoint ℱ 𝒢 t) ∩ (F' ∩ G')) < t := by
    have hsub : finInitialSegment k (maxNecPoint ℱ 𝒢 t) ∩ (F' ∩ G') ⊆
        (finInitialSegment k (b.val + 1) ∩ (F' ∩ G')).erase b := by
      intro x hx
      rcases mem_inter.mp hx with ⟨hxa, hxFG⟩
      refine mem_erase.mpr ⟨?_, mem_inter.mpr
        ⟨mem_finInitialSegment.mpr ((mem_finInitialSegment.mp hxa).trans hgt), hxFG⟩⟩
      intro hxb
      subst hxb
      have hlt_b : x.val < maxNecPoint ℱ 𝒢 t := mem_finInitialSegment.mp hxa
      omega
    have hcard_er : #((finInitialSegment k (b.val + 1) ∩ (F' ∩ G')).erase b) = t - 1 := by
      rw [card_erase_of_mem
        (mem_inter.mpr ⟨mem_finInitialSegment.mpr (Nat.lt_succ_self _), hbFG⟩), hcard]
    have hle := (card_le_card hsub).trans_eq hcard_er
    omega
  by_cases hF'_mem : F' ∈ ℱ
  · by_cases hG'_mem : G' ∈ 𝒢
    · exact absurd (le_card_initSeg_maxNecPoint ht hcross hF'_mem hG'_mem) (not_le_of_gt hlt_a)
    · have hlt_comm : #(finInitialSegment k (maxNecPoint 𝒢 ℱ t) ∩ (G' ∩ F')) < t := by
        rw [maxNecPoint_comm, inter_comm G' F']
        exact hlt_a
      exact maxNecPoint_coordShift_witness_absurd ht hij hcross.symm hG' hG'_mem hF' hlt_comm
  · exact maxNecPoint_coordShift_witness_absurd ht hij hcross hF' hF'_mem hG' hlt_a

/-- The boundary subfamily $\mathcal{F}^a = \{F \in \mathcal{F} \mid \exists G \in \mathcal{G},\,
|[a] \cap F \cap G| = t \land a \in F \cap G\}$. -/
def necSlice {k : ℕ} (ℱ 𝒢 : Finset (Finset (Fin k))) (t a : ℕ) : Finset (Finset (Fin k)) :=
  ℱ.filter fun F ↦ ∃ G ∈ 𝒢,
    #(finInitialSegment k a ∩ (F ∩ G)) = t ∧ ∃ x : Fin k, x.val + 1 = a ∧ x ∈ F ∩ G

/-- Definitional unfolding of `necSlice`. -/
lemma necSlice_def {k : ℕ} (ℱ 𝒢 : Finset (Finset (Fin k))) (t a : ℕ) :
    necSlice ℱ 𝒢 t a = ℱ.filter fun F ↦ ∃ G ∈ 𝒢,
      #(finInitialSegment k a ∩ (F ∩ G)) = t ∧ ∃ x : Fin k, x.val + 1 = a ∧ x ∈ F ∩ G := by rfl

/-- Membership characterization for `necSlice`. -/
@[simp, grind =] lemma mem_necSlice {k : ℕ} {ℱ 𝒢 : Finset (Finset (Fin k))} {t a : ℕ}
    {F : Finset (Fin k)} :
    F ∈ necSlice ℱ 𝒢 t a ↔ F ∈ ℱ ∧ ∃ G ∈ 𝒢,
      #(finInitialSegment k a ∩ (F ∩ G)) = t ∧ ∃ x : Fin k, x.val + 1 = a ∧ x ∈ F ∩ G :=
  mem_filter

/-- A cardinality weight $\omega : [0, k] \to \mathbb{R}_{\ge 0}$ is non-increasing if
$0 \le \omega(i)$ for $i \le k$ and $\omega(j) \le \omega(i)$ whenever $i \le j \le k$. -/
def IsNonincreasingWeight (k : ℕ) (ω : ℕ → ℝ) : Prop :=
  (∀ i ≤ k, 0 ≤ ω i) ∧ ∀ ⦃i j⦄, i ≤ j → j ≤ k → ω j ≤ ω i

/-- Definitional unfolding of `IsNonincreasingWeight`. -/
lemma isNonincreasingWeight_def (k : ℕ) (ω : ℕ → ℝ) :
    IsNonincreasingWeight k ω =
      ((∀ i ≤ k, 0 ≤ ω i) ∧ ∀ ⦃i j⦄, i ≤ j → j ≤ k → ω j ≤ ω i) := by rfl

/-- Characterization of `IsNonincreasingWeight`. -/
@[simp, grind =] lemma isNonincreasingWeight_iff {k : ℕ} {ω : ℕ → ℝ} :
    IsNonincreasingWeight k ω ↔
      (∀ i ≤ k, 0 ≤ ω i) ∧ ∀ ⦃i j⦄, i ≤ j → j ≤ k → ω j ≤ ω i := Iff.rfl

/-- Total $\omega$-weight $\omega(\mathcal{F}) = \sum_{F \in \mathcal{F}} \omega(|F|)$. -/
def familyWeight {α : Type*} (ω : ℕ → ℝ) (ℱ : Finset (Finset α)) : ℝ :=
  ∑ F ∈ ℱ, ω #F

/-- Definitional unfolding of `familyWeight`. -/
lemma familyWeight_def {α : Type*} (ω : ℕ → ℝ) (ℱ : Finset (Finset α)) :
    familyWeight ω ℱ = ∑ F ∈ ℱ, ω #F := by rfl

/-- Monotonicity of `familyWeight` under family inclusion when $\omega \ge 0$. -/
lemma familyWeight_mono {k : ℕ} {ω : ℕ → ℝ} (hω : IsNonincreasingWeight k ω)
    {ℱ 𝒢 : Finset (Finset (Fin k))} (hsub : ℱ ⊆ 𝒢) :
    familyWeight ω ℱ ≤ familyWeight ω 𝒢 := by
  rw [familyWeight_def, familyWeight_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun F _ _ ↦
    hω.1 #F (by simpa using card_le_univ F)

private lemma exists_leftCompressed_pair_maxNecPoint_le {k t : ℕ} (ht : 1 ≤ t)
    (ℱ 𝒢 : Finset (Finset (Fin k)))
    (hcross : IsCrossTIntersecting t (ℱ : Set (Finset (Fin k))) (𝒢 : Set (Finset (Fin k)))) :
    ∃ ℱ' 𝒢' : Finset (Finset (Fin k)),
      IsLeftCompressed ℱ' ∧ IsLeftCompressed 𝒢' ∧ #ℱ' = #ℱ ∧ #𝒢' = #𝒢 ∧
        (∀ ℓ, ℱ ⊆ powersetCardLe ℓ Finset.univ → ℱ' ⊆ powersetCardLe ℓ Finset.univ) ∧
        (∀ ℓ', 𝒢 ⊆ powersetCardLe ℓ' Finset.univ → 𝒢' ⊆ powersetCardLe ℓ' Finset.univ) ∧
        IsCrossTIntersecting t (ℱ' : Set (Finset (Fin k))) (𝒢' : Set (Finset (Fin k))) ∧
        (∀ ω : ℕ → ℝ, familyWeight ω ℱ' = familyWeight ω ℱ) ∧
        (∀ ω : ℕ → ℝ, familyWeight ω 𝒢' = familyWeight ω 𝒢) ∧
        maxNecPoint ℱ' 𝒢' t ≤ maxNecPoint ℱ 𝒢 t := by
  let w := familyCoordSum ℱ + familyCoordSum 𝒢
  have hw : familyCoordSum ℱ + familyCoordSum 𝒢 = w := rfl
  clear_value w
  induction w using Nat.strong_induction_on generalizing ℱ 𝒢 with
  | ind w ih =>
    by_cases hF : IsLeftCompressed ℱ
    · by_cases hG : IsLeftCompressed 𝒢
      · exact ⟨ℱ, 𝒢, hF, hG, rfl, rfl, fun _ h ↦ h, fun _ h ↦ h, hcross,
          fun _ ↦ rfl, fun _ ↦ rfl, le_rfl⟩
      · obtain ⟨i, j, hij, hltG⟩ := not_isLeftCompressed_iff_exists_coordShift_lt.mp hG
        have hlt : familyCoordSum (coordShift i j ℱ) + familyCoordSum (coordShift i j 𝒢) < w := by
          have hleF := familyCoordSum_coordShift_le hij ℱ
          omega
        obtain ⟨ℱ', 𝒢', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
          ih _ hlt (coordShift i j ℱ) (coordShift i j 𝒢) (hcross.coordShift_of_lt hij) rfl
        exact ⟨ℱ', 𝒢', h1, h2, h3.trans (card_coordShift i j ℱ),
          h4.trans (card_coordShift i j 𝒢),
          fun ℓ hsub ↦ h5 ℓ (coordShift_subset_powersetCardLe hij.ne hsub),
          fun ℓ' hsub ↦ h6 ℓ' (coordShift_subset_powersetCardLe hij.ne hsub),
          h7, fun ω ↦ (h8 ω).trans (sum_weight_coordShift hij.ne ω ℱ),
          fun ω ↦ (h9 ω).trans (sum_weight_coordShift hij.ne ω 𝒢),
          h10.trans (maxNecPoint_coordShift_le ht hij hcross)⟩
    · obtain ⟨i, j, hij, hltF⟩ := not_isLeftCompressed_iff_exists_coordShift_lt.mp hF
      have hlt : familyCoordSum (coordShift i j ℱ) + familyCoordSum (coordShift i j 𝒢) < w := by
        have hleG := familyCoordSum_coordShift_le hij 𝒢
        omega
      obtain ⟨ℱ', 𝒢', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
        ih _ hlt (coordShift i j ℱ) (coordShift i j 𝒢) (hcross.coordShift_of_lt hij) rfl
      exact ⟨ℱ', 𝒢', h1, h2, h3.trans (card_coordShift i j ℱ),
        h4.trans (card_coordShift i j 𝒢),
        fun ℓ hsub ↦ h5 ℓ (coordShift_subset_powersetCardLe hij.ne hsub),
        fun ℓ' hsub ↦ h6 ℓ' (coordShift_subset_powersetCardLe hij.ne hsub),
        h7, fun ω ↦ (h8 ω).trans (sum_weight_coordShift hij.ne ω ℱ),
        fun ω ↦ (h9 ω).trans (sum_weight_coordShift hij.ne ω 𝒢),
        h10.trans (maxNecPoint_coordShift_le ht hij hcross)⟩

private lemma disjoint_necSlice_erase {k t a : ℕ} (ht : 1 ≤ t) (ha : 1 ≤ a) (hak : a ≤ k)
    {ℱ 𝒢 : Finset (Finset (Fin k))}
    (hcross : IsCrossTIntersecting t (ℱ : Set (Finset (Fin k))) (𝒢 : Set (Finset (Fin k))))
    (ha_eq : a = maxNecPoint ℱ 𝒢 t) :
    let a₀ : Fin k := ⟨a - 1, by omega⟩
    Disjoint ℱ ((necSlice ℱ 𝒢 t a).image (·.erase a₀)) := by
  intro a₀
  rw [Finset.disjoint_left]
  rintro F hF hadd
  rcases mem_image.mp hadd with ⟨F₀, hF₀, rfl⟩
  rcases mem_necSlice.mp hF₀ with ⟨-, G, hG, hcard, x, hxval, hxFG⟩
  have hxa : x = a₀ := Fin.ext (by simp [a₀]; omega)
  subst hxa
  have hlt : #(finInitialSegment k a ∩ (F₀.erase a₀ ∩ G)) < t := by
    have hsub : finInitialSegment k a ∩ (F₀.erase a₀ ∩ G) ⊆
        (finInitialSegment k a ∩ (F₀ ∩ G)).erase a₀ := by
      intro z hz
      rcases mem_inter.mp hz with ⟨hza, hzFG⟩
      rcases mem_inter.mp hzFG with ⟨hzFer, hzG⟩
      exact mem_erase.mpr ⟨(mem_erase.mp hzFer).1,
        mem_inter.mpr ⟨hza, mem_inter.mpr ⟨mem_of_mem_erase hzFer, hzG⟩⟩⟩
    have hx_mem : a₀ ∈ finInitialSegment k a ∩ (F₀ ∩ G) :=
      mem_inter.mpr ⟨mem_finInitialSegment.mpr (by dsimp [a₀]; omega), hxFG⟩
    have hcard_er : #((finInitialSegment k a ∩ (F₀ ∩ G)).erase a₀) = t - 1 := by
      rw [card_erase_of_mem hx_mem, hcard]
    have hle := (card_le_card hsub).trans_eq hcard_er
    omega
  have hge := le_card_initSeg_maxNecPoint ht hcross hF hG
  rw [← ha_eq] at hge
  omega

private lemma le_card_initSeg_pred_add_erase {k t a : ℕ} (ht : 1 ≤ t) (ha : t + 1 ≤ a) (hak : a ≤ k)
    {ℱ 𝒢 : Finset (Finset (Fin k))}
    (hcross : IsCrossTIntersecting t (ℱ : Set (Finset (Fin k))) (𝒢 : Set (Finset (Fin k))))
    (ha_eq : a = maxNecPoint ℱ 𝒢 t) :
    let a₀ : Fin k := ⟨a - 1, by omega⟩
    let ℱadd := (necSlice ℱ 𝒢 t a).image (·.erase a₀)
    ∀ Fplus ∈ ℱ ∪ ℱadd, ∀ Gminus ∈ 𝒢 \ necSlice 𝒢 ℱ t a,
      t ≤ #(finInitialSegment k (a - 1) ∩ (Fplus ∩ Gminus)) := by
  intro a₀ ℱadd Fplus hFp Gminus hGm
  rcases mem_sdiff.mp hGm with ⟨hG, hGnot⟩
  by_contra hlt
  push Not at hlt
  have hstep : ∀ F ∈ ℱ, #(finInitialSegment k (a - 1) ∩ (F ∩ Gminus)) < t → False := by
    intro F hF hltF
    have h34 := le_card_initSeg_pred_of_maxNecPoint ht hcross hF hG
    rw [← ha_eq] at h34
    have hpred_eq : #(finInitialSegment k (a - 1) ∩ (F ∩ Gminus)) = t - 1 := by omega
    have hge_a := le_card_initSeg_maxNecPoint ht hcross hF hG
    rw [← ha_eq] at hge_a
    have ha₀_lt : a - 1 < k := by omega
    have hsucc : finInitialSegment k a = insert a₀ (finInitialSegment k (a - 1)) := by
      have h := finInitialSegment_succ ha₀_lt
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ a)] at h
    have ha₀_not : a₀ ∉ finInitialSegment k (a - 1) := by simp [a₀]
    have ha₀_mem : a₀ ∈ F ∩ Gminus := by
      by_contra hnot
      have hEq : finInitialSegment k a ∩ (F ∩ Gminus) =
          finInitialSegment k (a - 1) ∩ (F ∩ Gminus) := by
        rw [hsucc, insert_inter_of_notMem hnot]
      rw [hEq] at hge_a
      omega
    have ha_card : #(finInitialSegment k a ∩ (F ∩ Gminus)) = t := by
      rw [hsucc, insert_inter_of_mem ha₀_mem, card_insert_of_notMem
        fun hm ↦ ha₀_not (mem_inter.mp hm).1, hpred_eq]
      exact Nat.sub_add_cancel ht
    exact hGnot (mem_necSlice.mpr ⟨hG, F, hF, by rw [inter_comm Gminus F]; exact ha_card, a₀,
      Nat.sub_add_cancel (by omega : 1 ≤ a), by rw [inter_comm Gminus F]; exact ha₀_mem⟩)
  rcases mem_union.mp hFp with hF | hFadd
  · exact hstep Fplus hF hlt
  · rcases mem_image.mp hFadd with ⟨F₀, hFslice, rfl⟩
    have hF₀ : F₀ ∈ ℱ := (mem_necSlice.mp hFslice).1
    have hinter_eq : finInitialSegment k (a - 1) ∩ (F₀.erase a₀ ∩ Gminus) =
        finInitialSegment k (a - 1) ∩ (F₀ ∩ Gminus) := by
      ext x
      simp only [mem_inter, mem_erase, mem_finInitialSegment, a₀]
      constructor
      · rintro ⟨hxa, ⟨_, hxF⟩, hxG⟩; exact ⟨hxa, hxF, hxG⟩
      · rintro ⟨hxa, hxF, hxG⟩
        refine ⟨hxa, ⟨fun hEq ↦ ?_, hxF⟩, hxG⟩
        have hv := congrArg Fin.val hEq
        dsimp at hv
        omega
    rw [hinter_eq] at hlt
    exact hstep F₀ hF₀ hlt

private lemma familyWeight_necSlice_le_erase {k a : ℕ} (ha : 1 ≤ a) (hak : a ≤ k)
    {ω : ℕ → ℝ} (hω : IsNonincreasingWeight k ω)
    {ℱ 𝒢 : Finset (Finset (Fin k))} {t : ℕ} :
    let a₀ : Fin k := ⟨a - 1, by omega⟩
    familyWeight ω (necSlice ℱ 𝒢 t a) ≤
      familyWeight ω ((necSlice ℱ 𝒢 t a).image (·.erase a₀)) := by
  intro a₀
  have hinj : Set.InjOn (·.erase a₀) (necSlice ℱ 𝒢 t a : Set (Finset (Fin k))) := by
    intro F₁ hF₁ F₂ hF₂ hEq
    rcases mem_necSlice.mp (mem_coe.mp hF₁) with ⟨-, _, _, _, x₁, hx₁, hx₁FG⟩
    rcases mem_necSlice.mp (mem_coe.mp hF₂) with ⟨-, _, _, _, x₂, hx₂, hx₂FG⟩
    have hx₁eq : x₁ = a₀ := Fin.ext (by simp [a₀]; omega)
    have hx₂eq : x₂ = a₀ := Fin.ext (by simp [a₀]; omega)
    have h1 := (mem_inter.mp hx₁FG).1
    have h2 := (mem_inter.mp hx₂FG).1
    rw [hx₁eq] at h1
    rw [hx₂eq] at h2
    dsimp only at hEq
    rw [← insert_erase h1, ← insert_erase h2, hEq]
  rw [familyWeight_def, familyWeight_def, sum_image hinj]
  refine Finset.sum_le_sum fun F hF ↦ ?_
  rcases mem_necSlice.mp hF with ⟨-, _, _, _, x, hx, hxFG⟩
  have hxeq : x = a₀ := Fin.ext (by simp [a₀]; omega)
  rw [card_erase_of_mem (hxeq ▸ (mem_inter.mp hxFG).1)]
  exact hω.2 (Nat.sub_le _ _) (by simpa using card_le_univ F)

/-- Let $k, \ell, \ell' \in \mathbb{N}$ and $t \ge 1$, let $\omega_1, \omega_2 : [0, k] \to
\mathbb{R}_{\ge 0}$ be non-increasing on $[0, k]$, and let $\mathcal{F} \subseteq
\binom{\mathrm{Fin}\,k}{\le \ell}$ and $\mathcal{G} \subseteq \binom{\mathrm{Fin}\,k}{\le \ell'}$
be cross $t$-intersecting families with maximal necessary intersection point $a \ge t + 1$. If
$\mathcal{F} \setminus \mathcal{F}^a \ne \emptyset$ and
$\mathcal{G} \setminus \mathcal{G}^a \ne \emptyset$, then there exist shifted nonempty cross
$t$-intersecting families $\mathcal{F}^* \subseteq \binom{\mathrm{Fin}\,k}{\le \ell}$ and
$\mathcal{G}^* \subseteq \binom{\mathrm{Fin}\,k}{\le \ell'}$ with
$\omega_1(\mathcal{F}^*) + \omega_2(\mathcal{G}^*) \ge \omega_1(\mathcal{F}) +
\omega_2(\mathcal{G})$ and $\mathrm{maxNecPoint}\,\mathcal{F}^*\,\mathcal{G}^*\,t < a$. -/
theorem exists_shifted_pair_necPoint_lt {k ℓ ℓ' t : ℕ} (ht : 1 ≤ t)
    {ω₁ ω₂ : ℕ → ℝ} (hω₁ : IsNonincreasingWeight k ω₁) (hω₂ : IsNonincreasingWeight k ω₂)
    {ℱ 𝒢 : Finset (Finset (Fin k))}
    (hℱsub : ℱ ⊆ powersetCardLe ℓ Finset.univ)
    (h𝒢sub : 𝒢 ⊆ powersetCardLe ℓ' Finset.univ)
    (hcross : IsCrossTIntersecting t (ℱ : Set (Finset (Fin k))) (𝒢 : Set (Finset (Fin k))))
    (ha_ge : t + 1 ≤ maxNecPoint ℱ 𝒢 t)
    (hℱdiff : (ℱ \ necSlice ℱ 𝒢 t (maxNecPoint ℱ 𝒢 t)).Nonempty)
    (h𝒢diff : (𝒢 \ necSlice 𝒢 ℱ t (maxNecPoint ℱ 𝒢 t)).Nonempty) :
    ∃ ℱstar 𝒢star : Finset (Finset (Fin k)),
      ℱstar ⊆ powersetCardLe ℓ Finset.univ ∧ 𝒢star ⊆ powersetCardLe ℓ' Finset.univ ∧
        ℱstar.Nonempty ∧ 𝒢star.Nonempty ∧
        IsCrossTIntersecting t (ℱstar : Set (Finset (Fin k))) (𝒢star : Set (Finset (Fin k))) ∧
        familyWeight ω₁ ℱ + familyWeight ω₂ 𝒢 ≤
          familyWeight ω₁ ℱstar + familyWeight ω₂ 𝒢star ∧
        maxNecPoint ℱstar 𝒢star t < maxNecPoint ℱ 𝒢 t ∧
        IsLeftCompressed ℱstar ∧ IsLeftCompressed 𝒢star := by
  set a := maxNecPoint ℱ 𝒢 t
  have hℱne : ℱ.Nonempty := ⟨hℱdiff.choose, (mem_sdiff.mp hℱdiff.choose_spec).1⟩
  have h𝒢ne : 𝒢.Nonempty := ⟨h𝒢diff.choose, (mem_sdiff.mp h𝒢diff.choose_spec).1⟩
  have hak : a ≤ k := (necPoints_nonempty_and_bounds ht hℱne h𝒢ne hcross).2.2
  have ha1 : 1 ≤ a := by omega
  let a₀ : Fin k := ⟨a - 1, by omega⟩
  let ℱa := necSlice ℱ 𝒢 t a
  let 𝒢a := necSlice 𝒢 ℱ t a
  let ℱadd := ℱa.image (·.erase a₀)
  let 𝒢add := 𝒢a.image (·.erase a₀)
  let ℱplus := ℱ ∪ ℱadd
  let 𝒢plus := 𝒢 ∪ 𝒢add
  let ℱminus := ℱ \ ℱa
  let 𝒢minus := 𝒢 \ 𝒢a
  have hdisjF : Disjoint ℱ ℱadd := disjoint_necSlice_erase ht ha1 hak hcross rfl
  have hdisjG : Disjoint 𝒢 𝒢add :=
    disjoint_necSlice_erase ht ha1 hak hcross.symm (maxNecPoint_comm ℱ 𝒢 t).symm
  have hsubFadd : ℱadd ⊆ powersetCardLe ℓ Finset.univ := by
    intro F' hF'
    rcases mem_image.mp hF' with ⟨F, hF, rfl⟩
    have hFl := (mem_powersetCardLe.mp (hℱsub (mem_necSlice.mp hF).1)).2
    exact mem_powersetCardLe.mpr ⟨subset_univ _, (card_erase_le.trans hFl)⟩
  have hsubGadd : 𝒢add ⊆ powersetCardLe ℓ' Finset.univ := by
    intro G' hG'
    rcases mem_image.mp hG' with ⟨G, hG, rfl⟩
    have hGl := (mem_powersetCardLe.mp (h𝒢sub (mem_necSlice.mp hG).1)).2
    exact mem_powersetCardLe.mpr ⟨subset_univ _, (card_erase_le.trans hGl)⟩
  have hwF_add : familyWeight ω₁ ℱa ≤ familyWeight ω₁ ℱadd :=
    familyWeight_necSlice_le_erase ha1 hak hω₁
  have hwG_add : familyWeight ω₂ 𝒢a ≤ familyWeight ω₂ 𝒢add :=
    familyWeight_necSlice_le_erase ha1 hak hω₂
  have hsumFplus : familyWeight ω₁ ℱplus = familyWeight ω₁ ℱ + familyWeight ω₁ ℱadd := by
    rw [familyWeight_def, familyWeight_def, familyWeight_def, sum_union hdisjF]
  have hsumGplus : familyWeight ω₂ 𝒢plus = familyWeight ω₂ 𝒢 + familyWeight ω₂ 𝒢add := by
    rw [familyWeight_def, familyWeight_def, familyWeight_def, sum_union hdisjG]
  have hsumFminus : familyWeight ω₁ ℱminus + familyWeight ω₁ ℱa = familyWeight ω₁ ℱ := by
    have hFa_sub : ℱa ⊆ ℱ := filter_subset _ _
    have hEq := sum_sdiff hFa_sub (f := fun F : Finset (Fin k) ↦ ω₁ #F)
    simpa [familyWeight_def, ℱminus, add_comm] using hEq
  have hsumGminus : familyWeight ω₂ 𝒢minus + familyWeight ω₂ 𝒢a = familyWeight ω₂ 𝒢 := by
    have hGa_sub : 𝒢a ⊆ 𝒢 := filter_subset _ _
    have hEq := sum_sdiff hGa_sub (f := fun G : Finset (Fin k) ↦ ω₂ #G)
    simpa [familyWeight_def, 𝒢minus, add_comm] using hEq
  have hstep : ∀ ℱ₀ 𝒢₀ : Finset (Finset (Fin k)),
      ℱ₀ ⊆ powersetCardLe ℓ Finset.univ → 𝒢₀ ⊆ powersetCardLe ℓ' Finset.univ →
      ℱ₀.Nonempty → 𝒢₀.Nonempty →
      IsCrossTIntersecting t (ℱ₀ : Set (Finset (Fin k))) (𝒢₀ : Set (Finset (Fin k))) →
      familyWeight ω₁ ℱ + familyWeight ω₂ 𝒢 ≤ familyWeight ω₁ ℱ₀ + familyWeight ω₂ 𝒢₀ →
      (∀ F ∈ ℱ₀, ∀ G ∈ 𝒢₀, t ≤ #(finInitialSegment k (a - 1) ∩ (F ∩ G))) →
      ∃ ℱstar 𝒢star : Finset (Finset (Fin k)),
        ℱstar ⊆ powersetCardLe ℓ Finset.univ ∧ 𝒢star ⊆ powersetCardLe ℓ' Finset.univ ∧
          ℱstar.Nonempty ∧ 𝒢star.Nonempty ∧
          IsCrossTIntersecting t (ℱstar : Set (Finset (Fin k))) (𝒢star : Set (Finset (Fin k))) ∧
          familyWeight ω₁ ℱ + familyWeight ω₂ 𝒢 ≤
            familyWeight ω₁ ℱstar + familyWeight ω₂ 𝒢star ∧
          maxNecPoint ℱstar 𝒢star t < a ∧
          IsLeftCompressed ℱstar ∧ IsLeftCompressed 𝒢star := by
    intro ℱ₀ 𝒢₀ hsub₀F hsub₀G hne₀F hne₀G hc₀ hw₀ hpred
    have hmax₀ : maxNecPoint ℱ₀ 𝒢₀ t < a := by
      rw [maxNecPoint_def]
      by_contra hnot
      push Not at hnot
      obtain ⟨hne_nec, -⟩ := necPoints_nonempty_and_bounds ht hne₀F hne₀G hc₀
      obtain ⟨x, hx_mem, hsup⟩ :=
        exists_mem_eq_sup (necPoints ℱ₀ 𝒢₀ t) hne_nec fun y : Fin k ↦ y.val + 1
      have hx_ge : a ≤ x.val + 1 := by omega
      rcases mem_necPoints.mp hx_mem with ⟨F, hF, G, hG, hcard, hxFG⟩
      have hsub_er : finInitialSegment k (a - 1) ∩ (F ∩ G) ⊆
          (finInitialSegment k (x.val + 1) ∩ (F ∩ G)).erase x := by
        intro z hz
        rcases mem_inter.mp hz with ⟨hza, hzFG⟩
        refine mem_erase.mpr ⟨fun hzx ↦ ?_, mem_inter.mpr ⟨mem_finInitialSegment.mpr
          ((mem_finInitialSegment.mp hza).trans_le (by omega)), hzFG⟩⟩
        subst hzx
        have := mem_finInitialSegment.mp hza
        omega
      have hx_seg : x ∈ finInitialSegment k (x.val + 1) ∩ (F ∩ G) :=
        mem_inter.mpr ⟨mem_finInitialSegment.mpr (Nat.lt_succ_self _), hxFG⟩
      have hcard_er : #((finInitialSegment k (x.val + 1) ∩ (F ∩ G)).erase x) = t - 1 := by
        rw [card_erase_of_mem hx_seg, hcard]
      have hle_pred := (card_le_card hsub_er).trans_eq hcard_er
      have hge_pred := hpred F hF G hG
      omega
    obtain ⟨ℱstar, 𝒢star, hsF, hsG, hcardF, hcardG, hpowF, hpowG, hcrossStar, hwF, hwG, hmax_le⟩ :=
      exists_leftCompressed_pair_maxNecPoint_le ht ℱ₀ 𝒢₀ hc₀
    have hneStarF : ℱstar.Nonempty := card_pos.mp (hcardF.symm ▸ hne₀F.card_pos)
    have hneStarG : 𝒢star.Nonempty := card_pos.mp (hcardG.symm ▸ hne₀G.card_pos)
    exact ⟨ℱstar, 𝒢star, hpowF ℓ hsub₀F, hpowG ℓ' hsub₀G, hneStarF, hneStarG, hcrossStar,
      by rw [hwF ω₁, hwG ω₂]; exact hw₀, lt_of_le_of_lt hmax_le hmax₀, hsF, hsG⟩
  by_cases hcmp : familyWeight ω₂ 𝒢a ≤ familyWeight ω₁ ℱa
  · refine hstep ℱplus 𝒢minus (union_subset hℱsub hsubFadd) (sdiff_subset.trans h𝒢sub)
      (hℱne.mono subset_union_left) h𝒢diff ?_ ?_ ?_
    · intro F hF G hG
      have hge := le_card_initSeg_pred_add_erase ht ha_ge hak hcross rfl F hF G hG
      exact hge.trans (card_le_card inter_subset_right)
    · calc familyWeight ω₁ ℱ + familyWeight ω₂ 𝒢
          = familyWeight ω₁ ℱ + (familyWeight ω₂ 𝒢minus + familyWeight ω₂ 𝒢a) := by rw [hsumGminus]
        _ ≤ familyWeight ω₁ ℱ + (familyWeight ω₂ 𝒢minus + familyWeight ω₁ ℱa) := by gcongr
        _ ≤ familyWeight ω₁ ℱ + (familyWeight ω₂ 𝒢minus + familyWeight ω₁ ℱadd) := by gcongr
        _ = familyWeight ω₁ ℱplus + familyWeight ω₂ 𝒢minus := by rw [hsumFplus]; ring
    · exact le_card_initSeg_pred_add_erase ht ha_ge hak hcross rfl
  · have hcmp' : familyWeight ω₁ ℱa ≤ familyWeight ω₂ 𝒢a := le_of_not_ge hcmp
    refine hstep ℱminus 𝒢plus (sdiff_subset.trans hℱsub) (union_subset h𝒢sub hsubGadd)
      hℱdiff (h𝒢ne.mono subset_union_left) ?_ ?_ ?_
    · intro F hF G hG
      have hge := le_card_initSeg_pred_add_erase ht (by omega) hak hcross.symm
        (maxNecPoint_comm ℱ 𝒢 t).symm G hG F hF
      rw [inter_comm G F] at hge
      exact hge.trans (card_le_card inter_subset_right)
    · calc familyWeight ω₁ ℱ + familyWeight ω₂ 𝒢
          = (familyWeight ω₁ ℱminus + familyWeight ω₁ ℱa) + familyWeight ω₂ 𝒢 := by rw [hsumFminus]
        _ ≤ (familyWeight ω₁ ℱminus + familyWeight ω₂ 𝒢a) + familyWeight ω₂ 𝒢 := by gcongr
        _ ≤ (familyWeight ω₁ ℱminus + familyWeight ω₂ 𝒢add) + familyWeight ω₂ 𝒢 := by gcongr
        _ = familyWeight ω₁ ℱminus + familyWeight ω₂ 𝒢plus := by rw [hsumGplus]; ring
    · intro F hF G hG
      have hge := le_card_initSeg_pred_add_erase ht (by omega) hak hcross.symm
        (maxNecPoint_comm ℱ 𝒢 t).symm G hG F hF
      simpa only [inter_comm] using hge

/-- The extremal family $\mathcal{K}_k(a, \ell, t) = \{K \in \binom{\mathrm{Fin}\,k}{\le \ell}
\mid |K \cap [a]| \ge t\}$. -/
def intersectPrefix (k a ℓ t : ℕ) : Finset (Finset (Fin k)) :=
  (powersetCardLe ℓ Finset.univ).filter fun K ↦ t ≤ #(K ∩ finInitialSegment k a)

/-- Definitional unfolding of `intersectPrefix`. -/
lemma intersectPrefix_def (k a ℓ t : ℕ) :
    intersectPrefix k a ℓ t =
      (powersetCardLe ℓ Finset.univ).filter fun K ↦ t ≤ #(K ∩ finInitialSegment k a) := by rfl

/-- Membership characterization for `intersectPrefix`. -/
@[simp, grind =] lemma mem_intersectPrefix {k a ℓ t : ℕ} {K : Finset (Fin k)} :
    K ∈ intersectPrefix k a ℓ t ↔ #K ≤ ℓ ∧ t ≤ #(K ∩ finInitialSegment k a) := by
  simp [intersectPrefix_def, mem_powersetCardLe]

/-- The extremal star family $\mathcal{S}_k(a, \ell) = \{S \in
\binom{\mathrm{Fin}\,k}{\le \ell} \mid [a] \subseteq S\}$. -/
def containPrefix (k a ℓ : ℕ) : Finset (Finset (Fin k)) :=
  (powersetCardLe ℓ Finset.univ).filter fun S ↦ finInitialSegment k a ⊆ S

/-- Definitional unfolding of `containPrefix`. -/
lemma containPrefix_def (k a ℓ : ℕ) :
    containPrefix k a ℓ =
      (powersetCardLe ℓ Finset.univ).filter fun S ↦ finInitialSegment k a ⊆ S := by rfl

/-- Membership characterization for `containPrefix`. -/
@[simp, grind =] lemma mem_containPrefix {k a ℓ : ℕ} {S : Finset (Fin k)} :
    S ∈ containPrefix k a ℓ ↔ #S ≤ ℓ ∧ finInitialSegment k a ⊆ S := by
  simp [containPrefix_def, mem_powersetCardLe]

private lemma initSeg_subset_of_isLeftCompressed_of_mem_necSlice {k t a : ℕ}
    {ℱ 𝒢 : Finset (Finset (Fin k))} (hℱsh : IsLeftCompressed ℱ)
    (hslice : ℱ ⊆ necSlice ℱ 𝒢 t a) {F : Finset (Fin k)} (hF : F ∈ ℱ) :
    finInitialSegment k a ⊆ F := by
  intro y hy
  have hy_lt : y.val < a := mem_finInitialSegment.mp hy
  rcases mem_necSlice.mp (hslice hF) with ⟨-, _, _, _, x, hxval, hxFG⟩
  have hx_mem : x ∈ F := (mem_inter.mp hxFG).1
  by_cases hyx : y = x
  · exact hyx ▸ hx_mem
  · have hlt : y < x := Fin.lt_def.mpr (by omega)
    by_contra hy_not
    have hmem' : insert y (F.erase x) ∈ ℱ := hℱsh.insert_erase_mem hlt hF hx_mem hy_not
    rcases mem_necSlice.mp (hslice hmem') with ⟨-, _, _, _, x', hx'val, hx'FG⟩
    have hx'eq : x' = x := Fin.ext (by omega)
    have hx'F : x ∈ insert y (F.erase x) := hx'eq ▸ (mem_inter.mp hx'FG).1
    rcases mem_insert.mp hx'F with hxy | hxer
    · exact hyx hxy.symm
    · exact notMem_erase x F hxer

private lemma weight_add_le_max_prefix_shifted {k ℓ ℓ' t : ℕ} (ht : 1 ≤ t) (hℓ't : t ≤ ℓ')
    (hℓℓ' : ℓ' ≤ ℓ) {ω₁ ω₂ : ℕ → ℝ}
    (hω₁ : IsNonincreasingWeight k ω₁) (hω₂ : IsNonincreasingWeight k ω₂) :
    ∀ (a : ℕ) {ℱ 𝒢 : Finset (Finset (Fin k))},
      maxNecPoint ℱ 𝒢 t = a →
      ℱ.Nonempty → 𝒢.Nonempty →
      ℱ ⊆ powersetCardLe ℓ Finset.univ →
      𝒢 ⊆ powersetCardLe ℓ' Finset.univ →
      IsCrossTIntersecting t (ℱ : Set (Finset (Fin k))) (𝒢 : Set (Finset (Fin k))) →
      IsLeftCompressed ℱ → IsLeftCompressed 𝒢 →
      familyWeight ω₁ ℱ + familyWeight ω₂ 𝒢 ≤
        max
          ((Finset.Icc t ℓ').sup' (Finset.nonempty_Icc.mpr hℓ't) fun a ↦
            familyWeight ω₁ (intersectPrefix k a ℓ t) + familyWeight ω₂ (containPrefix k a ℓ'))
          ((Finset.Icc t ℓ).sup' (Finset.nonempty_Icc.mpr (hℓ't.trans hℓℓ')) fun a ↦
            familyWeight ω₁ (containPrefix k a ℓ) +
              familyWeight ω₂ (intersectPrefix k a ℓ' t)) := by
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro ℱ 𝒢 ha_eq hℱne h𝒢ne hℱsub h𝒢sub hcross hℱsh h𝒢sh
    have ⟨_, hge_t, hak⟩ := necPoints_nonempty_and_bounds ht hℱne h𝒢ne hcross
    rw [ha_eq] at hge_t hak
    by_cases hat : a = t
    · have hFsub : ℱ ⊆ containPrefix k a ℓ := fun F hF ↦ mem_containPrefix.mpr
        ⟨(mem_powersetCardLe.mp (hℱsub hF)).2, fun x hx ↦ by
          by_contra hxF
          obtain ⟨G, hG⟩ := h𝒢ne
          have hge := le_card_initSeg_maxNecPoint ht hcross hF hG
          rw [ha_eq] at hge
          have hsub_er : finInitialSegment k a ∩ (F ∩ G) ⊆
              (finInitialSegment k a).erase x := fun z hz ↦
            mem_erase.mpr ⟨fun hzx ↦ hxF (hzx ▸ (mem_inter.mp (mem_inter.mp hz).2).1),
              (mem_inter.mp hz).1⟩
          have hcard_er : #((finInitialSegment k a).erase x) = a - 1 := by
            rw [card_erase_of_mem hx, card_finInitialSegment_of_le hak]
          have hle := (card_le_card hsub_er).trans_eq hcard_er
          omega⟩
      have hGsub : 𝒢 ⊆ intersectPrefix k a ℓ' t := fun G hG ↦ mem_intersectPrefix.mpr
        ⟨(mem_powersetCardLe.mp (h𝒢sub hG)).2, by
          obtain ⟨F, hF⟩ := hℱne
          have hge := le_card_initSeg_maxNecPoint ht hcross hF hG
          rw [ha_eq] at hge
          exact hge.trans (card_le_card (fun z hz ↦
            mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hz).2).2, (mem_inter.mp hz).1⟩))⟩
      have hle_rhs : familyWeight ω₁ (containPrefix k a ℓ) +
          familyWeight ω₂ (intersectPrefix k a ℓ' t) ≤
          ((Finset.Icc t ℓ).sup' (Finset.nonempty_Icc.mpr (hℓ't.trans hℓℓ')) fun b ↦
            familyWeight ω₁ (containPrefix k b ℓ) + familyWeight ω₂ (intersectPrefix k b ℓ' t)) :=
        Finset.le_sup' (f := fun b ↦
          familyWeight ω₁ (containPrefix k b ℓ) + familyWeight ω₂ (intersectPrefix k b ℓ' t))
          (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      exact (add_le_add (familyWeight_mono hω₁ hFsub) (familyWeight_mono hω₂ hGsub)).trans
        (hle_rhs.trans (le_max_right _ _))
    · have ha_ge : t + 1 ≤ a := by omega
      by_cases hℱdiff : (ℱ \ necSlice ℱ 𝒢 t a).Nonempty
      · by_cases h𝒢diff : (𝒢 \ necSlice 𝒢 ℱ t a).Nonempty
        · obtain ⟨ℱstar, 𝒢star, hsF, hsG, hneF, hneG, hcs, hwle, hmax_lt, hshF, hshG⟩ :=
            exists_shifted_pair_necPoint_lt ht hω₁ hω₂ hℱsub h𝒢sub hcross
              (ha_eq.symm ▸ ha_ge) (ha_eq.symm ▸ hℱdiff) (ha_eq.symm ▸ h𝒢diff)
          rw [ha_eq] at hmax_lt
          exact hwle.trans (ih (maxNecPoint ℱstar 𝒢star t) hmax_lt rfl hneF hneG hsF hsG hcs
            hshF hshG)
        · rw [Finset.not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at h𝒢diff
          have hGinit : ∀ G ∈ 𝒢, finInitialSegment k a ⊆ G := fun G hG ↦
            initSeg_subset_of_isLeftCompressed_of_mem_necSlice h𝒢sh h𝒢diff hG
          obtain ⟨G₀, hG₀⟩ := h𝒢ne
          have ha_le_ℓ' : a ≤ ℓ' := by
            have h1 := card_finInitialSegment_of_le hak
            have h2 := card_le_card (hGinit G₀ hG₀)
            have h3 := (mem_powersetCardLe.mp (h𝒢sub hG₀)).2
            omega
          have hGsub : 𝒢 ⊆ containPrefix k a ℓ' := fun G hG ↦
            mem_containPrefix.mpr ⟨(mem_powersetCardLe.mp (h𝒢sub hG)).2, hGinit G hG⟩
          have hFsub : ℱ ⊆ intersectPrefix k a ℓ t := fun F hF ↦ mem_intersectPrefix.mpr
            ⟨(mem_powersetCardLe.mp (hℱsub hF)).2, by
              have hge := le_card_initSeg_maxNecPoint ht hcross hF hG₀
              rw [ha_eq] at hge
              exact hge.trans (card_le_card (fun z hz ↦
                mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hz).2).1, (mem_inter.mp hz).1⟩))⟩
          have hle_rhs : familyWeight ω₁ (intersectPrefix k a ℓ t) +
              familyWeight ω₂ (containPrefix k a ℓ') ≤
              ((Finset.Icc t ℓ').sup' (Finset.nonempty_Icc.mpr hℓ't) fun b ↦
                familyWeight ω₁ (intersectPrefix k b ℓ t) +
                  familyWeight ω₂ (containPrefix k b ℓ')) :=
            Finset.le_sup' (f := fun b ↦
              familyWeight ω₁ (intersectPrefix k b ℓ t) + familyWeight ω₂ (containPrefix k b ℓ'))
              (Finset.mem_Icc.mpr ⟨hge_t, ha_le_ℓ'⟩)
          exact (add_le_add (familyWeight_mono hω₁ hFsub) (familyWeight_mono hω₂ hGsub)).trans
            (hle_rhs.trans (le_max_left _ _))
      · rw [Finset.not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hℱdiff
        have hFinit : ∀ F ∈ ℱ, finInitialSegment k a ⊆ F := fun F hF ↦
          initSeg_subset_of_isLeftCompressed_of_mem_necSlice hℱsh hℱdiff hF
        obtain ⟨F₀, hF₀⟩ := hℱne
        have ha_le_ℓ : a ≤ ℓ := by
          have h1 := card_finInitialSegment_of_le hak
          have h2 := card_le_card (hFinit F₀ hF₀)
          have h3 := (mem_powersetCardLe.mp (hℱsub hF₀)).2
          omega
        have hFsub : ℱ ⊆ containPrefix k a ℓ := fun F hF ↦
          mem_containPrefix.mpr ⟨(mem_powersetCardLe.mp (hℱsub hF)).2, hFinit F hF⟩
        have hGsub : 𝒢 ⊆ intersectPrefix k a ℓ' t := fun G hG ↦ mem_intersectPrefix.mpr
          ⟨(mem_powersetCardLe.mp (h𝒢sub hG)).2, by
            have hge := le_card_initSeg_maxNecPoint ht hcross hF₀ hG
            rw [ha_eq] at hge
            exact hge.trans (card_le_card (fun z hz ↦
              mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hz).2).2, (mem_inter.mp hz).1⟩))⟩
        have hle_rhs : familyWeight ω₁ (containPrefix k a ℓ) +
            familyWeight ω₂ (intersectPrefix k a ℓ' t) ≤
            ((Finset.Icc t ℓ).sup' (Finset.nonempty_Icc.mpr (hℓ't.trans hℓℓ')) fun b ↦
              familyWeight ω₁ (containPrefix k b ℓ) +
                familyWeight ω₂ (intersectPrefix k b ℓ' t)) :=
          Finset.le_sup' (f := fun b ↦
            familyWeight ω₁ (containPrefix k b ℓ) + familyWeight ω₂ (intersectPrefix k b ℓ' t))
            (Finset.mem_Icc.mpr ⟨hge_t, ha_le_ℓ⟩)
        exact (add_le_add (familyWeight_mono hω₁ hFsub) (familyWeight_mono hω₂ hGsub)).trans
          (hle_rhs.trans (le_max_right _ _))

/-- Weighted extremal bound via necessary intersection points: for any $k \in \mathbb{N}$ and
integers $\ell \ge \ell' \ge t \ge 1$ (without requiring $\ell \le k$), non-increasing weights
$\omega_1, \omega_2 : [0, k] \to \mathbb{R}_{\ge 0}$, and nonempty cross $t$-intersecting families
$\mathcal{F} \subseteq \binom{\mathrm{Fin}\,k}{\le \ell}$ and
$\mathcal{G} \subseteq \binom{\mathrm{Fin}\,k}{\le \ell'}$,
$$
\omega_1(\mathcal{F}) + \omega_2(\mathcal{G}) \le \max\left\{
  \max_{a \in [t, \ell']} \bigl(\omega_1(\mathcal{K}_k(a, \ell, t)) +
    \omega_2(\mathcal{S}_k(a, \ell'))\bigr),\;
  \max_{a \in [t, \ell]} \bigl(\omega_1(\mathcal{S}_k(a, \ell)) +
    \omega_2(\mathcal{K}_k(a, \ell', t))\bigr)\right\}.
$$ -/
theorem weight_add_le_max_prefix {k ℓ ℓ' t : ℕ} (ht : 1 ≤ t) (hℓ't : t ≤ ℓ') (hℓℓ' : ℓ' ≤ ℓ)
    {ω₁ ω₂ : ℕ → ℝ} (hω₁ : IsNonincreasingWeight k ω₁)
    (hω₂ : IsNonincreasingWeight k ω₂) {ℱ 𝒢 : Finset (Finset (Fin k))}
    (hℱne : ℱ.Nonempty) (h𝒢ne : 𝒢.Nonempty)
    (hℱsub : ℱ ⊆ powersetCardLe ℓ Finset.univ)
    (h𝒢sub : 𝒢 ⊆ powersetCardLe ℓ' Finset.univ)
    (hcross : IsCrossTIntersecting t (ℱ : Set (Finset (Fin k))) (𝒢 : Set (Finset (Fin k)))) :
    familyWeight ω₁ ℱ + familyWeight ω₂ 𝒢 ≤
      max
        ((Finset.Icc t ℓ').sup' (Finset.nonempty_Icc.mpr hℓ't) fun a ↦
          familyWeight ω₁ (intersectPrefix k a ℓ t) + familyWeight ω₂ (containPrefix k a ℓ'))
        ((Finset.Icc t ℓ).sup' (Finset.nonempty_Icc.mpr (hℓ't.trans hℓℓ')) fun a ↦
          familyWeight ω₁ (containPrefix k a ℓ) + familyWeight ω₂ (intersectPrefix k a ℓ' t)) := by
  obtain ⟨ℱ', 𝒢', hshF, hshG, hcardF, hcardG, hpowF, hpowG, hcross', hwF, hwG, -⟩ :=
    exists_leftCompressed_pair_maxNecPoint_le ht ℱ 𝒢 hcross
  have hneF' : ℱ'.Nonempty := card_pos.mp (hcardF.symm ▸ hℱne.card_pos)
  have hneG' : 𝒢'.Nonempty := card_pos.mp (hcardG.symm ▸ h𝒢ne.card_pos)
  rw [← hwF ω₁, ← hwG ω₂]
  exact weight_add_le_max_prefix_shifted ht hℓ't hℓℓ' hω₁ hω₂
    (maxNecPoint ℱ' 𝒢' t) rfl hneF' hneG' (hpowF ℓ hℱsub) (hpowG ℓ' h𝒢sub) hcross' hshF hshG

end NecessaryIntersectionPoints

end Papers.arxiv_2508_19723
