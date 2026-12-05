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

public import PaperLib.Combinatorics.BooleanFunction.ProductMeasure
public import PaperLib.Combinatorics.SetFamily.KupavskiiZakharov

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SetFamily.FourFunctions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sturdiness of IU-Families and Cross-Sperner Product-Measure Inequality

Formalization of Sections 1.1 and 2 of Yongjiang Wu, Zhiyi Liu, Lihua Feng, and Yongtao Li,
*Two results on set families: Sturdiness and intersection* (`arXiv:2508.19723`,
`Frankl_sProblem.tex`).

## Main declarations

- **Set-family notions (`Papers.arxiv_2508_19723`)**:
  `IsSUnion`, `avoid`, `linkAvoid`, `distinctPairs`, `sturdiness`, `IsIU`, `IsCrossSperner`,
  together with Section 1 characterizations on the canonical carriers `Finset.linkAt`,
  `Finset.maxDegreeAt`, and `Finset.diversity` (`mem_linkAt_singleton`,
  `maxDegreeAt_one_eq_sup_linkAt`, `diversity_eq_inf'_avoid`).
- **Correlation inequality**:
  `pBiasedMeasure_inter_le_mul`.
- **Cross-Sperner $p$-biased inequality**:
  `sqrt_pBiasedMeasure_add_sqrt_le_one`.
- **IU-Theorem (Section 1.1)**:
  `four_mul_card_le_two_pow_of_isIU`, `card_le_two_pow_zpow_of_isIU`,
  `card_le_two_pow_sub_two_of_isIU`, `card_le_two_pow_sub_two_of_isIU_fin`.
- **Sturdiness bound for IU-families (`\label{t1}`, resolving Conjecture `\label{cj1}`)**:
  `sturdiness_le_two_pow_zpow_of_isIU`, `sixteen_mul_sturdiness_le_two_pow_of_isIU`,
  `sturdiness_le_two_pow_sub_four_of_isIU`, `sturdiness_le_two_pow_sub_four_of_isIU_fin`,
  `sturdiness_eq_zero_of_isIU_of_card_le_three`, and the non-degenerate `Fin 6` witness
  `exists_isIU_sturdiness_pos_fin_six`.

## Source correspondence

- `Frankl_sProblem.tex` Section 1 (`lines 88–99`): `IsSUnion`, `avoid`, and the characterizations
  `mem_linkAt_singleton`, `maxDegreeAt_one_eq_sup_linkAt`, `diversity_eq_inf'_avoid` linking the
  paper's notation to canonical `Finset.linkAt`, `Finset.maxDegreeAt`, and `Finset.diversity`.
- `Frankl_sProblem.tex` Section 1.1 (`lines 113–138, 150–170`): `linkAvoid`, `sturdiness`,
  `IsIU`, IU-Theorem, and Theorem `\label{t1}` (resolving Conjecture `\label{cj1}`).
- `Frankl_sProblem.tex` Section 2 (`lines 263–352`): `IsCrossSperner`, Lemma `\label{S12}`,
  Theorem `\label{t2}`, and proof of Theorem `\label{t1}`.

## Formalization Notes

None for Sections 1.1 and 2.
-/

public section

namespace Papers.arxiv_2508_19723

open Finset

/-! ### 1. Basic set-family notions: unions, links, diversity, sturdiness, IU, cross-Sperner -/

section BasicDefs

variable {α : Type*}

/-- A set family $\mathcal{F}$ is $s$-union if $|F \cup F'| \le s$ for all $F, F' \in
\mathcal{F}$. -/
def IsSUnion [DecidableEq α] (s : ℕ) (ℱ : Set (Finset α)) : Prop :=
  ∀ ⦃F⦄, F ∈ ℱ → ∀ ⦃F'⦄, F' ∈ ℱ → #(F ∪ F') ≤ s

/-- Definitional unfolding of `IsSUnion`. -/
lemma isSUnion_def [DecidableEq α] (s : ℕ) (ℱ : Set (Finset α)) :
    IsSUnion s ℱ = (∀ ⦃F⦄, F ∈ ℱ → ∀ ⦃F'⦄, F' ∈ ℱ → #(F ∪ F') ≤ s) := by rfl

/-- Pairwise cardinality characterization of `IsSUnion`. -/
@[simp, grind =] lemma isSUnion_iff [DecidableEq α] {s : ℕ} {ℱ : Set (Finset α)} :
    IsSUnion s ℱ ↔ ∀ ⦃F⦄, F ∈ ℱ → ∀ ⦃F'⦄, F' ∈ ℱ → #(F ∪ F') ≤ s := Iff.rfl

/-- Downward monotonicity of `IsSUnion` in the set family. -/
lemma IsSUnion.mono [DecidableEq α] {s : ℕ} {ℱ 𝒢 : Set (Finset α)} (hsub : ℱ ⊆ 𝒢)
    (h𝒢 : IsSUnion s 𝒢) : IsSUnion s ℱ :=
  fun _ hF _ hF' ↦ h𝒢 (hsub hF) (hsub hF')

/-- Membership in the singleton link `ℱ.linkAt {i}` means $i \notin A$ and
`insert i A ∈ ℱ`. -/
lemma mem_linkAt_singleton [DecidableEq α] {i : α} {ℱ : Finset (Finset α)} {A : Finset α} :
    A ∈ ℱ.linkAt {i} ↔ i ∉ A ∧ insert i A ∈ ℱ := by
  rw [Finset.mem_linkAt, Finset.disjoint_singleton_right, Finset.union_singleton]

/-- The avoiding subfamily $\mathcal{F}(\bar{i}) = \{F \in \mathcal{F} \mid i \notin F\}$. -/
def avoid [DecidableEq α] (i : α) (ℱ : Finset (Finset α)) : Finset (Finset α) :=
  ℱ.filter (i ∉ ·)

/-- Definitional unfolding of `avoid`. -/
lemma avoid_def [DecidableEq α] (i : α) (ℱ : Finset (Finset α)) :
    avoid i ℱ = ℱ.filter (i ∉ ·) := by rfl

/-- Membership characterization for `avoid`. -/
@[simp, grind =] lemma mem_avoid [DecidableEq α] {i : α} {ℱ : Finset (Finset α)}
    {A : Finset α} : A ∈ avoid i ℱ ↔ A ∈ ℱ ∧ i ∉ A := mem_filter

/-- The link-avoid family $\mathcal{F}(i, \bar{j}) = \{F \setminus \{i\} \mid F \in \mathcal{F},\,
F \cap \{i, j\} = \{i\}\}$. -/
def linkAvoid [DecidableEq α] (i j : α) (ℱ : Finset (Finset α)) : Finset (Finset α) :=
  (ℱ.filter fun F ↦ F ∩ {i, j} = {i}).image (·.erase i)

/-- Definitional unfolding of `linkAvoid`. -/
lemma linkAvoid_def [DecidableEq α] (i j : α) (ℱ : Finset (Finset α)) :
    linkAvoid i j ℱ = (ℱ.filter fun F ↦ F ∩ {i, j} = {i}).image (·.erase i) := by rfl

/-- When $i \ne j$, membership in `linkAvoid i j ℱ` means $i \notin A$, $j \notin A$, and
`insert i A ∈ ℱ`. -/
@[simp, grind =] lemma mem_linkAvoid_of_ne [DecidableEq α] {i j : α} (hij : i ≠ j)
    {ℱ : Finset (Finset α)} {A : Finset α} :
    A ∈ linkAvoid i j ℱ ↔ i ∉ A ∧ j ∉ A ∧ insert i A ∈ ℱ := by
  simp only [linkAvoid, mem_image, mem_filter]
  constructor
  · rintro ⟨F, ⟨hF, hInter⟩, rfl⟩
    have hiF : i ∈ F := (mem_inter.mp ((Finset.ext_iff.mp hInter i).mpr (mem_singleton_self i))).1
    have hjF : j ∉ F := fun hj ↦ by
      have hmem : j ∈ ({i} : Finset α) := hInter ▸ mem_inter.mpr ⟨hj, by simp⟩
      exact hij (mem_singleton.mp hmem).symm
    exact ⟨notMem_erase i F, mt mem_of_mem_erase hjF, by rwa [insert_erase hiF]⟩
  · rintro ⟨hiA, hjA, hins⟩
    refine ⟨insert i A, ⟨hins, ?_⟩, erase_insert hiA⟩
    ext x
    simp only [mem_inter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hx, rfl | rfl⟩
      · rfl
      · exact (hjA (hx.elim (fun h ↦ (hij h.symm).elim) id)).elim
    · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩

/-- When $i \ne j$, $|\mathcal{F}(i, \bar{j})| = |\{F \in \mathcal{F} \mid i \in F \land j \notin
F\}|$. -/
lemma card_linkAvoid_of_ne [DecidableEq α] {i j : α} (hij : i ≠ j) (ℱ : Finset (Finset α)) :
    #(linkAvoid i j ℱ) = #{F ∈ ℱ | i ∈ F ∧ j ∉ F} := by
  have hflt : (ℱ.filter fun F ↦ F ∩ {i, j} = {i}) = ℱ.filter fun F ↦ i ∈ F ∧ j ∉ F := by
    ext F; simp only [mem_filter, Finset.ext_iff, mem_inter, mem_insert, mem_singleton]
    refine and_congr_right fun _ ↦
      ⟨fun h ↦ ⟨((h i).mpr rfl).1, fun hj ↦ ?_⟩, ?_⟩
    · exact hij ((h j).mp ⟨hj, Or.inr rfl⟩).symm
    · rintro ⟨hi, hj⟩ x
      refine ⟨?_, ?_⟩
      · rintro ⟨hx, rfl | rfl⟩
        · rfl
        · exact (hj hx).elim
      · rintro rfl; exact ⟨hi, Or.inl rfl⟩
  rw [linkAvoid_def, hflt]
  refine card_image_of_injOn fun F₁ hF₁ F₂ hF₂ hEq ↦ ?_
  have hi₁ : i ∈ F₁ := (mem_filter.mp (mem_coe.mp hF₁)).2.1
  have hi₂ : i ∈ F₂ := (mem_filter.mp (mem_coe.mp hF₂)).2.1
  rw [← insert_erase hi₁, ← insert_erase hi₂, hEq]

/-- Every member of $\mathcal{F}(i, \bar{j})$ ($i \ne j$) is disjoint from $\{i, j\}$. -/
lemma subset_sdiff_pair_of_mem_linkAvoid [Fintype α] [DecidableEq α] {i j : α} (hij : i ≠ j)
    {ℱ : Finset (Finset α)} {A : Finset α} (hA : A ∈ linkAvoid i j ℱ) :
    A ⊆ Finset.univ \ {i, j} := by
  obtain ⟨hi, hj, -⟩ := (mem_linkAvoid_of_ne hij).mp hA
  intro x hx
  refine mem_sdiff.mpr ⟨mem_univ x, fun hmem ↦ ?_⟩
  rcases mem_insert.mp hmem with rfl | hxj
  · exact hi hx
  · exact hj (mem_singleton.mp hxj ▸ hx)

/-- The canonical maximum degree `ℱ.maxDegreeAt 1` equals the maximum singleton-link size
$\Delta(\mathcal{F}) = \max_{i \in X} |\mathcal{F}(i)|$. -/
theorem maxDegreeAt_one_eq_sup_linkAt [Fintype α] [DecidableEq α] (ℱ : Finset (Finset α)) :
    ℱ.maxDegreeAt 1 = Finset.univ.sup fun i ↦ #(ℱ.linkAt {i}) := by
  have hpow : (Finset.univ : Finset α).powersetCard 1 = Finset.univ.image singleton := by
    ext X
    simp only [mem_powersetCard, subset_univ, true_and, card_eq_one, mem_image, mem_univ, eq_comm]
  rw [Finset.maxDegreeAt_def, hpow, Finset.sup_image]
  refine Finset.sup_congr rfl fun i _ ↦ ?_
  exact (Finset.card_linkAt ℱ {i}).symm

/-- On a nonempty finite ground type, the canonical diversity `ℱ.diversity` (which satisfies
`ℱ.diversity = #ℱ - ℱ.maxDegreeAt 1` by `Finset.diversity_def`) equals the minimum avoiding
subfamily size $\gamma(\mathcal{F}) = \min_{i \in X} |\mathcal{F}(\bar{i})|$. -/
theorem diversity_eq_inf'_avoid [Fintype α] [DecidableEq α] [Nonempty α]
    (ℱ : Finset (Finset α)) :
    ℱ.diversity = Finset.univ.inf' Finset.univ_nonempty fun i ↦ #(avoid i ℱ) := by
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' _ _ fun i _ ↦ ?_
    rw [avoid_def]
    exact Finset.diversity_le_card_filter_notMem ℱ i
  · obtain ⟨i₀, hi₀⟩ := Finset.exists_card_filter_notMem_eq_diversity ℱ
    rw [← hi₀, ← avoid_def]
    exact Finset.inf'_le (f := fun i ↦ #(avoid i ℱ)) (mem_univ i₀)

/-- All ordered distinct pairs $(i, j) \in X \times X$ with $i \ne j$. -/
def distinctPairs (α : Type*) [Fintype α] [DecidableEq α] : Finset (α × α) :=
  Finset.univ.filter fun p ↦ p.1 ≠ p.2

/-- Definitional unfolding of `distinctPairs`. -/
lemma distinctPairs_def (α : Type*) [Fintype α] [DecidableEq α] :
    distinctPairs α = Finset.univ.filter fun p ↦ p.1 ≠ p.2 := by rfl

/-- Membership characterization for `distinctPairs`. -/
@[simp, grind =] lemma mem_distinctPairs {α : Type*} [Fintype α] [DecidableEq α] {p : α × α} :
    p ∈ distinctPairs α ↔ p.1 ≠ p.2 := by
  simp [distinctPairs_def]

/-- When `α` has at least two elements, `distinctPairs α` is nonempty. -/
lemma distinctPairs_nonempty {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α] :
    (distinctPairs α).Nonempty := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne α
  exact ⟨(i, j), mem_distinctPairs.mpr hij⟩

/-- The sturdiness $\beta(\mathcal{F}) = \min_{i \ne j} |\mathcal{F}(i, \bar{j})|$ on a finite
ground type with at least two elements. -/
def sturdiness [Fintype α] [DecidableEq α] [Nontrivial α] (ℱ : Finset (Finset α)) : ℕ :=
  (distinctPairs α).inf' distinctPairs_nonempty fun p ↦ #(linkAvoid p.1 p.2 ℱ)

/-- Definitional unfolding of `sturdiness`. -/
lemma sturdiness_def [Fintype α] [DecidableEq α] [Nontrivial α] (ℱ : Finset (Finset α)) :
    sturdiness ℱ = (distinctPairs α).inf' distinctPairs_nonempty fun p ↦
      #(linkAvoid p.1 p.2 ℱ) := by rfl

/-- Sturdiness is bounded above by every link-avoid cardinality $|\mathcal{F}(i, \bar{j})|$ with
$i \ne j$. -/
lemma sturdiness_le_card_linkAvoid [Fintype α] [DecidableEq α] [Nontrivial α]
    (ℱ : Finset (Finset α)) {i j : α} (hij : i ≠ j) : sturdiness ℱ ≤ #(linkAvoid i j ℱ) := by
  rw [sturdiness_def]
  exact Finset.inf'_le (f := fun p : α × α ↦ #(linkAvoid p.1 p.2 ℱ)) (b := (i, j))
    (mem_distinctPairs.mpr hij)

/-- Some distinct pair $(i, j)$ attains `sturdiness ℱ`. -/
lemma exists_ne_card_linkAvoid_eq_sturdiness [Fintype α] [DecidableEq α] [Nontrivial α]
    (ℱ : Finset (Finset α)) : ∃ i j : α, i ≠ j ∧ #(linkAvoid i j ℱ) = sturdiness ℱ := by
  obtain ⟨⟨i, j⟩, hij, hEq⟩ := Finset.exists_mem_eq_inf' distinctPairs_nonempty
    fun p : α × α ↦ #(linkAvoid p.1 p.2 ℱ)
  exact ⟨i, j, mem_distinctPairs.mp hij, hEq.symm⟩

/-- An *IU-family* $\mathcal{F} \subseteq 2^X$ satisfies both $F \cap F' \ne \emptyset$ and
$F \cup F' \ne X$ for all $F, F' \in \mathcal{F}$. -/
def IsIU [Fintype α] [DecidableEq α] (ℱ : Set (Finset α)) : Prop :=
  (∀ ⦃F⦄, F ∈ ℱ → ∀ ⦃F'⦄, F' ∈ ℱ → (F ∩ F').Nonempty) ∧
    (∀ ⦃F⦄, F ∈ ℱ → ∀ ⦃F'⦄, F' ∈ ℱ → F ∪ F' ≠ Finset.univ)

/-- Definitional unfolding of `IsIU`. -/
lemma isIU_def [Fintype α] [DecidableEq α] (ℱ : Set (Finset α)) :
    IsIU ℱ = ((∀ ⦃F⦄, F ∈ ℱ → ∀ ⦃F'⦄, F' ∈ ℱ → (F ∩ F').Nonempty) ∧
      (∀ ⦃F⦄, F ∈ ℱ → ∀ ⦃F'⦄, F' ∈ ℱ → F ∪ F' ≠ Finset.univ)) := by rfl

/-- Characterization of `IsIU`. -/
@[simp, grind =] lemma isIU_iff [Fintype α] [DecidableEq α] {ℱ : Set (Finset α)} :
    IsIU ℱ ↔ (∀ ⦃F⦄, F ∈ ℱ → ∀ ⦃F'⦄, F' ∈ ℱ → (F ∩ F').Nonempty) ∧
      (∀ ⦃F⦄, F ∈ ℱ → ∀ ⦃F'⦄, F' ∈ ℱ → F ∪ F' ≠ Finset.univ) := Iff.rfl

/-- Downward monotonicity of `IsIU`. -/
lemma IsIU.mono [Fintype α] [DecidableEq α] {ℱ 𝒢 : Set (Finset α)} (hsub : ℱ ⊆ 𝒢)
    (h𝒢 : IsIU 𝒢) : IsIU ℱ :=
  ⟨fun _ hF _ hF' ↦ h𝒢.1 (hsub hF) (hsub hF'), fun _ hF _ hF' ↦ h𝒢.2 (hsub hF) (hsub hF')⟩

/-- Every IU-family is intersecting (`Set.Intersecting`). -/
lemma IsIU.intersecting [Fintype α] [DecidableEq α] {ℱ : Set (Finset α)} (hℱ : IsIU ℱ) :
    ℱ.Intersecting :=
  fun _ hF _ hF' ↦ not_disjoint_iff_nonempty_inter.mpr (hℱ.1 hF hF')

/-- On a finite ground type, every IU-family is $(|X| - 1)$-union. -/
lemma IsIU.sUnion [Fintype α] [DecidableEq α] {ℱ : Set (Finset α)} (hℱ : IsIU ℱ) :
    IsSUnion (Fintype.card α - 1) ℱ := fun F hF F' hF' ↦ by
  have hlt : #(F ∪ F') < Fintype.card α := by
    rw [← Finset.card_univ]
    exact Finset.card_lt_card ((Finset.subset_univ (F ∪ F')).ssubset_of_ne (hℱ.2 hF hF'))
  omega

/-- Two families $\mathcal{F}, \mathcal{G}$ are *cross-Sperner* if neither $F \subseteq G$ nor
$G \subseteq F$ holds for any $F \in \mathcal{F}$ and $G \in \mathcal{G}$. -/
def IsCrossSperner (ℱ 𝒢 : Set (Finset α)) : Prop :=
  ∀ ⦃F⦄, F ∈ ℱ → ∀ ⦃G⦄, G ∈ 𝒢 → ¬ F ⊆ G ∧ ¬ G ⊆ F

/-- Definitional unfolding of `IsCrossSperner`. -/
lemma isCrossSperner_def (ℱ 𝒢 : Set (Finset α)) :
    IsCrossSperner ℱ 𝒢 = (∀ ⦃F⦄, F ∈ ℱ → ∀ ⦃G⦄, G ∈ 𝒢 → ¬ F ⊆ G ∧ ¬ G ⊆ F) := by rfl

/-- Characterization of `IsCrossSperner`. -/
@[simp, grind =] lemma isCrossSperner_iff {ℱ 𝒢 : Set (Finset α)} :
    IsCrossSperner ℱ 𝒢 ↔ ∀ ⦃F⦄, F ∈ ℱ → ∀ ⦃G⦄, G ∈ 𝒢 → ¬ F ⊆ G ∧ ¬ G ⊆ F := Iff.rfl

/-- Symmetry of `IsCrossSperner`. -/
lemma IsCrossSperner.symm {ℱ 𝒢 : Set (Finset α)} (h : IsCrossSperner ℱ 𝒢) :
    IsCrossSperner 𝒢 ℱ :=
  fun _ hG _ hF ↦ ⟨(h hF hG).2, (h hF hG).1⟩

/-- Commutativity of `IsCrossSperner`. -/
lemma isCrossSperner_comm {ℱ 𝒢 : Set (Finset α)} : IsCrossSperner ℱ 𝒢 ↔ IsCrossSperner 𝒢 ℱ :=
  ⟨IsCrossSperner.symm, IsCrossSperner.symm⟩

/-- Downward monotonicity of `IsCrossSperner`. -/
lemma IsCrossSperner.mono {ℱ₁ ℱ₂ 𝒢₁ 𝒢₂ : Set (Finset α)} (hℱ : ℱ₁ ⊆ ℱ₂) (h𝒢 : 𝒢₁ ⊆ 𝒢₂)
    (h : IsCrossSperner ℱ₂ 𝒢₂) : IsCrossSperner ℱ₁ 𝒢₁ :=
  fun _ hF _ hG ↦ h (hℱ hF) (h𝒢 hG)

end BasicDefs

/-! ### 2. Siggers–Tokushige correlation inequality and cross-Sperner theorem -/

section CorrelationAndCrossSperner

open BooleanFunction

private lemma pBiasedWeight_inter_mul_union {X : Type*} [Fintype X] [DecidableEq X] (p : ℝ)
    (A B : Finset X) :
    pBiasedWeight p A * pBiasedWeight p B =
      pBiasedWeight p (A ∩ B) * pBiasedWeight p (A ∪ B) := by
  simp only [pBiasedWeight_def]
  have hcard : #A + #B = #(A ∩ B) + #(A ∪ B) := (card_inter_add_card_union A B).symm
  have hleA : #A ≤ Fintype.card X := card_le_univ A
  have hleB : #B ≤ Fintype.card X := card_le_univ B
  have hleI : #(A ∩ B) ≤ Fintype.card X := card_le_univ (A ∩ B)
  have hleU : #(A ∪ B) ≤ Fintype.card X := card_le_univ (A ∪ B)
  have hsub : (Fintype.card X - #A) + (Fintype.card X - #B) =
      (Fintype.card X - #(A ∩ B)) + (Fintype.card X - #(A ∪ B)) := by omega
  calc
    p ^ #A * (1 - p) ^ (Fintype.card X - #A) * (p ^ #B * (1 - p) ^ (Fintype.card X - #B))
        = (p ^ #A * p ^ #B) * ((1 - p) ^ (Fintype.card X - #A) *
            (1 - p) ^ (Fintype.card X - #B)) := by ring
    _ = p ^ (#A + #B) * (1 - p) ^ ((Fintype.card X - #A) + (Fintype.card X - #B)) := by
          rw [← pow_add, ← pow_add]
    _ = p ^ (#(A ∩ B) + #(A ∪ B)) *
          (1 - p) ^ ((Fintype.card X - #(A ∩ B)) + (Fintype.card X - #(A ∪ B))) := by
          rw [hcard, hsub]
    _ = p ^ #(A ∩ B) * (1 - p) ^ (Fintype.card X - #(A ∩ B)) *
          (p ^ #(A ∪ B) * (1 - p) ^ (Fintype.card X - #(A ∪ B))) := by
          rw [pow_add, pow_add]; ring

/-- Correlation inequality for $p$-biased product measure: for any downset $\mathcal{F} \subseteq
2^X$, upset $\mathcal{G} \subseteq 2^X$, and $p \in [0, 1]$,
$\mu_p(\mathcal{F} \cap \mathcal{G}) \le \mu_p(\mathcal{F})\,\mu_p(\mathcal{G})$. -/
theorem pBiasedMeasure_inter_le_mul {X : Type*} [Fintype X] {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {ℱ 𝒢 : Set (Finset X)} (hℱ : IsLowerSet ℱ) (h𝒢 : IsUpperSet 𝒢) :
    pBiasedMeasure p (ℱ ∩ 𝒢) ≤ pBiasedMeasure p ℱ * pBiasedMeasure p 𝒢 := by
  classical
  let f : Finset X → ℝ := fun A ↦ if A ∈ ℱᶜ then 1 else 0
  let g : Finset X → ℝ := fun A ↦ if A ∈ 𝒢 then 1 else 0
  have hf₀ : 0 ≤ f := fun A ↦ by dsimp [f]; split_ifs <;> norm_num
  have hg₀ : 0 ≤ g := fun A ↦ by dsimp [g]; split_ifs <;> norm_num
  have hfMono : Monotone f := fun A B hAB ↦ by
    dsimp [f]; split_ifs with hA hB
    · rfl
    · exact (hB (mt (fun h ↦ hℱ hAB h) hA)).elim
    · exact zero_le_one
    · rfl
  have hgMono : Monotone g := fun A B hAB ↦ by
    dsimp [g]; split_ifs with hA hB
    · rfl
    · exact (hB (h𝒢 hAB hA)).elim
    · exact zero_le_one
    · rfl
  have hfkg := fkg (μ := pBiasedWeight p) (f := f) (g := g)
    (fun A ↦ pBiasedWeight_nonneg hp A) hf₀ hg₀ hfMono hgMono
    (fun A B ↦ (pBiasedWeight_inter_mul_union p A B).le)
  have hsumF : ∑ A : Finset X, pBiasedWeight p A * f A = pBiasedMeasure p ℱᶜ := by
    rw [pBiasedMeasure_def]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    dsimp [f]; split_ifs <;> simp
  have hsumG : ∑ A : Finset X, pBiasedWeight p A * g A = pBiasedMeasure p 𝒢 := by
    rw [pBiasedMeasure_def]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    dsimp [g]; split_ifs <;> simp
  have hsumFG : ∑ A : Finset X, pBiasedWeight p A * (f A * g A) = pBiasedMeasure p (ℱᶜ ∩ 𝒢) := by
    rw [pBiasedMeasure_def]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    by_cases hAc : A ∈ ℱ <;> by_cases hAg : A ∈ 𝒢 <;> simp [f, g, hAc, hAg]
  have hcompl : pBiasedMeasure p ℱᶜ = 1 - pBiasedMeasure p ℱ := pBiasedMeasure_compl p ℱ
  have hpart : pBiasedMeasure p (ℱ ∩ 𝒢) + pBiasedMeasure p (ℱᶜ ∩ 𝒢) = pBiasedMeasure p 𝒢 := by
    have hU : (ℱ ∩ 𝒢) ∪ (ℱᶜ ∩ 𝒢) = 𝒢 := by
      ext A; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]; tauto
    have hI : (ℱ ∩ 𝒢) ∩ (ℱᶜ ∩ 𝒢) = ∅ := by
      ext A; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_empty_iff_false]; tauto
    have hpie := pBiasedMeasure_union_add_inter p (ℱ ∩ 𝒢) (ℱᶜ ∩ 𝒢)
    rw [hU, hI, pBiasedMeasure_empty, add_zero] at hpie
    exact hpie.symm
  rw [hsumF, hsumG, hsumFG, sum_pBiasedWeight_eq_one, one_mul, hcompl] at hfkg
  linarith

private lemma pBiasedMeasure_union_disjoint {X : Type*} [Fintype X] (p : ℝ)
    {𝒜 ℬ : Set (Finset X)} (hdisj : Disjoint 𝒜 ℬ) :
    pBiasedMeasure p (𝒜 ∪ ℬ) = pBiasedMeasure p 𝒜 + pBiasedMeasure p ℬ := by
  have hI : 𝒜 ∩ ℬ = ∅ := Set.disjoint_iff_inter_eq_empty.mp hdisj
  have hpie := pBiasedMeasure_union_add_inter p 𝒜 ℬ
  rw [hI, pBiasedMeasure_empty, add_zero] at hpie
  exact hpie

/-- Cross-Sperner $p$-biased inequality: for any cross-Sperner families $\mathcal{F}, \mathcal{G}
\subseteq 2^X$ and $p \in [0, 1]$, $\mu_p(\mathcal{F})^{1/2} + \mu_p(\mathcal{G})^{1/2} \le 1$. -/
theorem sqrt_pBiasedMeasure_add_sqrt_le_one {X : Type*} [Fintype X] {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) {ℱ 𝒢 : Set (Finset X)} (hcs : IsCrossSperner ℱ 𝒢) :
    Real.sqrt (pBiasedMeasure p ℱ) + Real.sqrt (pBiasedMeasure p 𝒢) ≤ 1 := by
  let upF : Set (Finset X) := {A | ∃ F ∈ ℱ, F ⊆ A}
  let upG : Set (Finset X) := {A | ∃ G ∈ 𝒢, G ⊆ A}
  let 𝒜 : Set (Finset X) := upF ∩ upG
  let ℬ : Set (Finset X) := upF \ upG
  let 𝒞 : Set (Finset X) := upG \ upF
  let 𝒟 : Set (Finset X) := (upF ∪ upG)ᶜ
  have hupAB : IsUpperSet (𝒜 ∪ ℬ) := by
    intro A B hAB hmem
    have hFA : A ∈ upF := hmem.elim And.left And.left
    have hFB : B ∈ upF := let ⟨F, hF, hFA'⟩ := hFA; ⟨F, hF, hFA'.trans hAB⟩
    by_cases hG : B ∈ upG
    · exact Or.inl ⟨hFB, hG⟩
    · exact Or.inr ⟨hFB, hG⟩
  have hdownBD : IsLowerSet (ℬ ∪ 𝒟) := by
    intro A B hBA hmem
    have hnotG : B ∉ upG := by
      rcases hmem with ⟨_, hnG⟩ | hD
      · exact fun ⟨G, hG, hGB⟩ ↦ hnG ⟨G, hG, hGB.trans hBA⟩
      · exact fun ⟨G, hG, hGB⟩ ↦ hD (Or.inr ⟨G, hG, hGB.trans hBA⟩)
    rcases em (B ∈ upF) with hF | hF
    · exact Or.inl ⟨hF, hnotG⟩
    · exact Or.inr fun hU ↦ hU.elim hF hnotG
  have hinter : (ℬ ∪ 𝒟) ∩ (𝒜 ∪ ℬ) = ℬ := by
    ext X
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_sdiff, Set.mem_compl_iff, 𝒜, ℬ, 𝒟]
    tauto
  have hcorr := pBiasedMeasure_inter_le_mul hp hdownBD hupAB
  rw [hinter] at hcorr
  have hAB_disj : Disjoint 𝒜 ℬ :=
    Set.disjoint_left.mpr fun _ hA hB ↦ hB.2 hA.2
  have hBD_disj : Disjoint ℬ 𝒟 :=
    Set.disjoint_left.mpr fun _ hB hD ↦ hD (Or.inl hB.1)
  have hAC_disj : Disjoint 𝒜 𝒞 :=
    Set.disjoint_left.mpr fun _ hA hC ↦ hC.2 hA.1
  have hBC_disj : Disjoint ℬ 𝒞 :=
    Set.disjoint_left.mpr fun _ hB hC ↦ hC.2 hB.1
  have hD_disj : Disjoint (𝒜 ∪ ℬ ∪ 𝒞) 𝒟 :=
    Set.disjoint_left.mpr fun _ hABC hD ↦ by
      rcases hABC with (hA | hB) | hC
      · exact hD (Or.inl hA.1)
      · exact hD (Or.inl hB.1)
      · exact hD (Or.inr hC.1)
  have hUniv : (𝒜 ∪ ℬ ∪ 𝒞) ∪ 𝒟 = Set.univ := by
    ext X
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_compl_iff,
      Set.mem_univ, iff_true, 𝒜, ℬ, 𝒞, 𝒟]
    tauto
  have hmAB : pBiasedMeasure p (𝒜 ∪ ℬ) = pBiasedMeasure p 𝒜 + pBiasedMeasure p ℬ :=
    pBiasedMeasure_union_disjoint p hAB_disj
  have hmBD : pBiasedMeasure p (ℬ ∪ 𝒟) = pBiasedMeasure p ℬ + pBiasedMeasure p 𝒟 :=
    pBiasedMeasure_union_disjoint p hBD_disj
  have hmUniv : pBiasedMeasure p 𝒜 + pBiasedMeasure p ℬ + pBiasedMeasure p 𝒞 +
      pBiasedMeasure p 𝒟 = 1 := by
    have h1 := pBiasedMeasure_union_disjoint p hD_disj
    have h2 := pBiasedMeasure_union_disjoint p
      (Set.disjoint_union_left.mpr ⟨hAC_disj, hBC_disj⟩)
    rw [hUniv, pBiasedMeasure_univ] at h1
    linarith [hmAB, h1, h2]
  rw [hmAB, hmBD] at hcorr
  set a := pBiasedMeasure p 𝒜
  set b := pBiasedMeasure p ℬ
  set c := pBiasedMeasure p 𝒞
  set d := pBiasedMeasure p 𝒟
  have ha0 : 0 ≤ a := pBiasedMeasure_nonneg hp 𝒜
  have hb0 : 0 ≤ b := pBiasedMeasure_nonneg hp ℬ
  have hc0 : 0 ≤ c := pBiasedMeasure_nonneg hp 𝒞
  have hd0 : 0 ≤ d := pBiasedMeasure_nonneg hp 𝒟
  have hbc_le_ad : b * c ≤ a * d := by nlinarith
  have h4bc : 4 * b * c ≤ (1 - b - c) ^ 2 := by
    have had : 4 * (a * d) ≤ (a + d) ^ 2 := by nlinarith [sq_nonneg (a - d)]
    have had_eq : a + d = 1 - b - c := by linarith
    rw [had_eq] at had
    linarith
  have h1bc : 0 ≤ 1 - b - c := by linarith
  have h2sqrt : 2 * Real.sqrt (b * c) ≤ 1 - b - c := by
    have hsq : (2 * Real.sqrt (b * c)) ^ 2 ≤ (1 - b - c) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hb0 hc0)]
      linarith
    exact le_of_sq_le_sq hsq h1bc
  have hsqrt_bc : Real.sqrt b + Real.sqrt c ≤ 1 := by
    have hsq1 : (Real.sqrt b + Real.sqrt c) ^ 2 ≤ 1 ^ 2 := by
      calc
        (Real.sqrt b + Real.sqrt c) ^ 2
            = Real.sqrt b ^ 2 + Real.sqrt c ^ 2 + 2 * (Real.sqrt b * Real.sqrt c) := by ring
        _ = b + c + 2 * Real.sqrt (b * c) := by
            rw [Real.sq_sqrt hb0, Real.sq_sqrt hc0, ← Real.sqrt_mul hb0]
        _ ≤ b + c + (1 - b - c) := by linarith
        _ = 1 ^ 2 := by ring
    exact le_of_sq_le_sq hsq1 zero_le_one
  have hFB : ℱ ⊆ ℬ := fun F hF ↦
    ⟨⟨F, hF, Subset.rfl⟩, fun ⟨G, hG, hGF⟩ ↦ (hcs hF hG).2 hGF⟩
  have hGC : 𝒢 ⊆ 𝒞 := fun G hG ↦
    ⟨⟨G, hG, Subset.rfl⟩, fun ⟨F, hF, hFG⟩ ↦ (hcs hF hG).1 hFG⟩
  have hmF : pBiasedMeasure p ℱ ≤ b := pBiasedMeasure_mono hp hFB
  have hmG : pBiasedMeasure p 𝒢 ≤ c := pBiasedMeasure_mono hp hGC
  exact (add_le_add (Real.sqrt_le_sqrt hmF) (Real.sqrt_le_sqrt hmG)).trans hsqrt_bc

end CorrelationAndCrossSperner

/-! ### 3. IU-Theorem and Sturdiness of IU-Families -/

section IUTheoremAndSturdiness

open BooleanFunction

private lemma isCrossSperner_compl_of_isIU {α : Type*} [Fintype α] [DecidableEq α]
    {𝒢 : Set (Finset α)} (h𝒢 : IsIU 𝒢) :
    IsCrossSperner 𝒢 (compl '' 𝒢) := by
  rintro F hF _ ⟨G, hG, rfl⟩
  constructor
  · intro hsub
    obtain ⟨x, hx⟩ := h𝒢.1 hF hG
    have hxF : x ∈ F := (mem_inter.mp hx).1
    have hxG : x ∈ G := (mem_inter.mp hx).2
    exact (Finset.mem_compl.mp (hsub hxF)) hxG
  · intro hsub
    have hne : F ∪ G ≠ Finset.univ := h𝒢.2 hF hG
    obtain ⟨x, -, hxFG⟩ := Finset.not_subset.mp fun hu ↦
      hne (Finset.eq_univ_of_forall fun y ↦ hu (mem_univ y))
    have hxGc : x ∈ Gᶜ := Finset.mem_compl.mpr fun hxG ↦ hxFG (mem_union_right F hxG)
    exact hxFG (mem_union_left G (hsub hxGc))

private lemma pBiasedMeasure_half_coe_finset {X : Type*} [Fintype X]
    (𝒜 : Finset (Finset X)) :
    pBiasedMeasure (1 / 2 : ℝ) (𝒜 : Set (Finset X)) = (#𝒜 : ℝ) / 2 ^ Fintype.card X := by
  classical
  rw [pBiasedMeasure_half (𝒜 : Set (Finset X)),
    show Finset.univ.filter (· ∈ (𝒜 : Set (Finset X))) = 𝒜 by ext A; simp]

/-- **IU-Theorem** (cardinality multiplier form): every IU-family $\mathcal{G} \subseteq 2^X$
satisfies $4|\mathcal{G}| \le 2^{|X|}$. -/
theorem four_mul_card_le_two_pow_of_isIU {α : Type*} [Fintype α] [DecidableEq α]
    {𝒢 : Finset (Finset α)} (h𝒢 : IsIU (𝒢 : Set (Finset α))) :
    4 * #𝒢 ≤ 2 ^ Fintype.card α := by
  let 𝒢c : Finset (Finset α) := 𝒢.image compl
  have hcard : #𝒢c = #𝒢 := card_image_of_injective 𝒢 compl_injective
  have hcs : IsCrossSperner (𝒢 : Set (Finset α)) (𝒢c : Set (Finset α)) := by
    simpa [𝒢c, coe_image] using isCrossSperner_compl_of_isIU h𝒢
  have hp : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hcs_ineq := sqrt_pBiasedMeasure_add_sqrt_le_one hp hcs
  rw [pBiasedMeasure_half_coe_finset, pBiasedMeasure_half_coe_finset, hcard] at hcs_ineq
  have hsqrt2 : 2 * Real.sqrt ((#𝒢 : ℝ) / 2 ^ Fintype.card α) ≤ 1 := by linarith
  have hsq : (2 * Real.sqrt ((#𝒢 : ℝ) / 2 ^ Fintype.card α)) ^ 2 ≤ 1 ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsqrt2 2
  rw [mul_pow, Real.sq_sqrt (by positivity), one_pow] at hsq
  have hpow : (0 : ℝ) < 2 ^ Fintype.card α := by positivity
  have hreal : (4 * (#𝒢 : ℝ)) ≤ (2 : ℝ) ^ Fintype.card α := by
    nlinarith [mul_le_mul_of_nonneg_right hsq hpow.le,
      show ((#𝒢 : ℝ) / 2 ^ Fintype.card α) * 2 ^ Fintype.card α = (#𝒢 : ℝ) by
        field_simp]
  exact_mod_cast hreal

/-- Real `zpow` form of the IU-Theorem: every IU-family $\mathcal{G} \subseteq 2^X$ satisfies
$|\mathcal{G}| \le 2^{|X| - 2}$. -/
theorem card_le_two_pow_zpow_of_isIU {α : Type*} [Fintype α] [DecidableEq α]
    {𝒢 : Finset (Finset α)} (h𝒢 : IsIU (𝒢 : Set (Finset α))) :
    (#𝒢 : ℝ) ≤ (2 : ℝ) ^ ((Fintype.card α : ℤ) - 2) := by
  have h4 : (4 : ℝ) * (#𝒢 : ℝ) ≤ (2 : ℝ) ^ (Fintype.card α : ℤ) := by
    exact_mod_cast four_mul_card_le_two_pow_of_isIU h𝒢
  have hpow : (2 : ℝ) ^ (Fintype.card α : ℤ) =
      (4 : ℝ) * (2 : ℝ) ^ ((Fintype.card α : ℤ) - 2) := by
    have hz : ((Fintype.card α : ℤ) : ℤ) = 2 + ((Fintype.card α : ℤ) - 2) := by ring
    conv_lhs => rw [hz, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
  linarith

/-- Natural-number form of the IU-Theorem: every IU-family $\mathcal{G} \subseteq 2^X$ has size at
most $2^{|X| - 2}$. -/
theorem card_le_two_pow_sub_two_of_isIU {α : Type*} [Fintype α] [DecidableEq α]
    {𝒢 : Finset (Finset α)} (h𝒢 : IsIU (𝒢 : Set (Finset α))) :
    #𝒢 ≤ 2 ^ (Fintype.card α - 2) := by
  have h4 := four_mul_card_le_two_pow_of_isIU h𝒢
  by_cases hcard : 2 ≤ Fintype.card α
  · have hpow : 2 ^ Fintype.card α = 4 * 2 ^ (Fintype.card α - 2) := by
      calc
        2 ^ Fintype.card α = 2 ^ (2 + (Fintype.card α - 2)) := by
          congr 1; omega
        _ = 2 ^ 2 * 2 ^ (Fintype.card α - 2) := pow_add 2 2 (Fintype.card α - 2)
        _ = 4 * 2 ^ (Fintype.card α - 2) := by norm_num
    omega
  · have hle : 2 ^ Fintype.card α ≤ 2 := by
      have : Fintype.card α ≤ 1 := by omega
      exact Nat.pow_le_pow_right (by decide) this
    have hzero : #𝒢 = 0 := by omega
    rw [hzero]
    exact Nat.zero_le _

/-- IU-Theorem on `Fin n`: every IU-family $\mathcal{G} \subseteq 2^{\mathrm{Fin}\,n}$ has
cardinality at most $2^{n - 2}$. -/
theorem card_le_two_pow_sub_two_of_isIU_fin {n : ℕ} {𝒢 : Finset (Finset (Fin n))}
    (h𝒢 : IsIU (𝒢 : Set (Finset (Fin n)))) : #𝒢 ≤ 2 ^ (n - 2) := by
  simpa using card_le_two_pow_sub_two_of_isIU h𝒢

private lemma injOn_subtype_of_subset_sdiff {α : Type*} [Fintype α] [DecidableEq α]
    {x y : α} (𝒮 : Finset (Finset α)) (hsub : ∀ A ∈ 𝒮, A ⊆ Finset.univ \ {x, y}) :
    Set.InjOn (Finset.subtype (fun z : α ↦ z ≠ x ∧ z ≠ y)) (𝒮 : Set (Finset α)) := by
  intro A₁ hA₁ A₂ hA₂ hEq
  have hs₁ := hsub A₁ (mem_coe.mp hA₁)
  have hs₂ := hsub A₂ (mem_coe.mp hA₂)
  ext z
  by_cases hz : z ≠ x ∧ z ≠ y
  · have hmem := Finset.ext_iff.mp hEq ⟨z, hz⟩
    simpa [Finset.mem_subtype] using hmem
  · have hzx : z = x ∨ z = y := by tauto
    have hn₁ : z ∉ A₁ := fun hzA ↦ by
      have hmem := (Finset.mem_sdiff.mp (hs₁ hzA)).2
      rcases hzx with rfl | rfl <;> simp at hmem
    have hn₂ : z ∉ A₂ := fun hzA ↦ by
      have hmem := (Finset.mem_sdiff.mp (hs₂ hzA)).2
      rcases hzx with rfl | rfl <;> simp at hmem
    simp [hn₁, hn₂]

private lemma crossSperner_linkAvoid_on_compl {α : Type*} [Fintype α] [DecidableEq α]
    {𝒢 : Finset (Finset α)} (h𝒢 : IsIU (𝒢 : Set (Finset α))) {x y : α} (hxy : x ≠ y) :
    let Y := {z : α // z ≠ x ∧ z ≠ y};
    let sub : Finset α → Finset Y := Finset.subtype (fun z : α ↦ z ≠ x ∧ z ≠ y);
    let 𝒜' : Finset (Finset Y) := (linkAvoid x y 𝒢).image sub;
    let ℬ' : Finset (Finset Y) := ((linkAvoid y x 𝒢).image sub).image compl;
    #𝒜' = #(linkAvoid x y 𝒢) ∧ #ℬ' = #(linkAvoid y x 𝒢) ∧
      IsCrossSperner (𝒜' : Set (Finset Y)) (ℬ' : Set (Finset Y)) := by
  intro Y sub 𝒜' ℬ'
  have hinjA : Set.InjOn sub (linkAvoid x y 𝒢 : Set (Finset α)) :=
    injOn_subtype_of_subset_sdiff (linkAvoid x y 𝒢) fun A hA ↦
      subset_sdiff_pair_of_mem_linkAvoid hxy hA
  have hinjB : Set.InjOn sub (linkAvoid y x 𝒢 : Set (Finset α)) :=
    injOn_subtype_of_subset_sdiff (linkAvoid y x 𝒢) fun B hB ↦ by
      simpa only [Finset.pair_comm] using subset_sdiff_pair_of_mem_linkAvoid hxy.symm hB
  have hcardA : #𝒜' = #(linkAvoid x y 𝒢) := card_image_of_injOn hinjA
  have hcardB : #ℬ' = #(linkAvoid y x 𝒢) := by
    rw [show #ℬ' = #((linkAvoid y x 𝒢).image sub) from
      card_image_of_injective _ compl_injective]
    exact card_image_of_injOn hinjB
  refine ⟨hcardA, hcardB, ?_⟩
  rintro A' hA' B' hB'
  simp only [𝒜', ℬ', mem_coe, mem_image] at hA' hB'
  rcases hA' with ⟨A, hA, rfl⟩
  rcases hB' with ⟨C, ⟨B, hB, rfl⟩, rfl⟩
  obtain ⟨hxA, hyA, hAx⟩ := (mem_linkAvoid_of_ne hxy).mp hA
  obtain ⟨hyB, hxB, hBy⟩ := (mem_linkAvoid_of_ne hxy.symm).mp hB
  constructor
  · intro hsub
    obtain ⟨z, hz⟩ := h𝒢.1 (mem_coe.mpr hAx) (mem_coe.mpr hBy)
    obtain ⟨hz1, hz2⟩ := mem_inter.mp hz
    have hzx : z ≠ x := fun heq ↦ by
      rw [heq] at hz2
      rcases mem_insert.mp hz2 with hxy' | hxB'
      · exact hxy hxy'
      · exact hxB hxB'
    have hzy : z ≠ y := fun heq ↦ by
      rw [heq] at hz1
      rcases mem_insert.mp hz1 with hyx' | hyA'
      · exact hxy.symm hyx'
      · exact hyA hyA'
    have hzA : z ∈ A := (mem_insert.mp hz1).resolve_left hzx
    have hzB : z ∈ B := (mem_insert.mp hz2).resolve_left hzy
    have hzsubA : (⟨z, hzx, hzy⟩ : Y) ∈ sub A := Finset.mem_subtype.mpr hzA
    have hzsubB : (⟨z, hzx, hzy⟩ : Y) ∈ sub B := Finset.mem_subtype.mpr hzB
    exact (Finset.mem_compl.mp (hsub hzsubA)) hzsubB
  · intro hsub
    have hne : insert x A ∪ insert y B ≠ Finset.univ :=
      h𝒢.2 (mem_coe.mpr hAx) (mem_coe.mpr hBy)
    obtain ⟨z, -, hznot⟩ := Finset.not_subset.mp fun hu ↦
      hne (Finset.eq_univ_of_forall fun w ↦ hu (mem_univ w))
    have hzx : z ≠ x := fun heq ↦ hznot (mem_union_left _ (heq ▸ mem_insert_self x A))
    have hzy : z ≠ y := fun heq ↦ hznot (mem_union_right _ (heq ▸ mem_insert_self y B))
    have hzA : z ∉ A := fun h ↦ hznot (mem_union_left _ (mem_insert_of_mem h))
    have hzB : z ∉ B := fun h ↦ hznot (mem_union_right _ (mem_insert_of_mem h))
    have hzComp : (⟨z, hzx, hzy⟩ : Y) ∈ (sub B)ᶜ :=
      Finset.mem_compl.mpr fun hmem ↦ hzB (Finset.mem_subtype.mp hmem)
    exact hzA (Finset.mem_subtype.mp (hsub hzComp))

/-- Sturdiness upper bound for IU-families, multiplier form: for any finite ground type $X$ with
$|X| \ge 2$ and any IU-family $\mathcal{G} \subseteq 2^X$, $16\,\beta(\mathcal{G}) \le 2^{|X|}$. -/
theorem sixteen_mul_sturdiness_le_two_pow_of_isIU {α : Type*} [Fintype α] [DecidableEq α]
    [Nontrivial α] {𝒢 : Finset (Finset α)} (h𝒢 : IsIU (𝒢 : Set (Finset α))) :
    16 * sturdiness 𝒢 ≤ 2 ^ Fintype.card α := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne α
  let Y := {z : α // z ≠ x ∧ z ≠ y}
  let sub : Finset α → Finset Y := Finset.subtype (fun z : α ↦ z ≠ x ∧ z ≠ y)
  let 𝒜' : Finset (Finset Y) := (linkAvoid x y 𝒢).image sub
  let ℬ' : Finset (Finset Y) := ((linkAvoid y x 𝒢).image sub).image compl
  obtain ⟨hcardA, hcardB, hcs⟩ := crossSperner_linkAvoid_on_compl h𝒢 hxy
  have hp : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hineq := sqrt_pBiasedMeasure_add_sqrt_le_one hp hcs
  rw [pBiasedMeasure_half_coe_finset, pBiasedMeasure_half_coe_finset, hcardA, hcardB] at hineq
  set m : ℕ := min (#(linkAvoid x y 𝒢)) (#(linkAvoid y x 𝒢))
  have hmA : (m : ℝ) ≤ #(linkAvoid x y 𝒢) := by exact_mod_cast min_le_left _ _
  have hmB : (m : ℝ) ≤ #(linkAvoid y x 𝒢) := by exact_mod_cast min_le_right _ _
  have hpowY : (0 : ℝ) < 2 ^ Fintype.card Y := by positivity
  have hsqrtm : 2 * Real.sqrt ((m : ℝ) / 2 ^ Fintype.card Y) ≤ 1 := by
    have h1 := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hmA hpowY.le)
    have h2 := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hmB hpowY.le)
    linarith
  have hsq : (2 * Real.sqrt ((m : ℝ) / 2 ^ Fintype.card Y)) ^ 2 ≤ 1 ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsqrtm 2
  rw [mul_pow, Real.sq_sqrt (by positivity), one_pow] at hsq
  have h4m_real : (4 * (m : ℝ)) ≤ (2 : ℝ) ^ Fintype.card Y := by
    nlinarith [mul_le_mul_of_nonneg_right hsq hpowY.le,
      show ((m : ℝ) / 2 ^ Fintype.card Y) * 2 ^ Fintype.card Y = (m : ℝ) by field_simp]
  have h4m : 4 * m ≤ 2 ^ Fintype.card Y := by exact_mod_cast h4m_real
  have hcardY : Fintype.card Y + 2 = Fintype.card α := by
    have hflt : (Finset.univ.filter fun z : α ↦ z ≠ x ∧ z ≠ y) = Finset.univ \ {x, y} := by
      ext z; simp [not_or]
    have hsub : ({x, y} : Finset α) ⊆ Finset.univ := Finset.subset_univ _
    have hcard_pair : #({x, y} : Finset α) = 2 := Finset.card_pair hxy
    have hYeq : Fintype.card Y = #(Finset.univ \ {x, y}) := by
      rw [Fintype.card_subtype, hflt]
    rw [hYeq, Finset.card_sdiff_of_subset hsub, Finset.card_univ, hcard_pair]
    have h2le : 2 ≤ Fintype.card α := Fintype.one_lt_card
    omega
  have h16m : 16 * m ≤ 2 ^ Fintype.card α := by
    calc
      16 * m = 4 * (4 * m) := by ring
      _ ≤ 4 * 2 ^ Fintype.card Y := Nat.mul_le_mul_left 4 h4m
      _ = 2 ^ 2 * 2 ^ Fintype.card Y := by norm_num
      _ = 2 ^ (2 + Fintype.card Y) := (pow_add 2 2 _).symm
      _ = 2 ^ Fintype.card α := by rw [add_comm, hcardY]
  have hle_m : sturdiness 𝒢 ≤ m :=
    le_min (sturdiness_le_card_linkAvoid 𝒢 hxy) (sturdiness_le_card_linkAvoid 𝒢 hxy.symm)
  exact (Nat.mul_le_mul_left 16 hle_m).trans h16m

/-- Sturdiness upper bound for IU-families, real `zpow` form: for any finite ground type $X$
with $|X| \ge 2$ and any IU-family $\mathcal{G} \subseteq 2^X$,
$\beta(\mathcal{G}) \le 2^{|X| - 4}$. -/
theorem sturdiness_le_two_pow_zpow_of_isIU {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    {𝒢 : Finset (Finset α)} (h𝒢 : IsIU (𝒢 : Set (Finset α))) :
    (sturdiness 𝒢 : ℝ) ≤ (2 : ℝ) ^ ((Fintype.card α : ℤ) - 4) := by
  have h16 : (16 : ℝ) * (sturdiness 𝒢 : ℝ) ≤ (2 : ℝ) ^ (Fintype.card α : ℤ) := by
    exact_mod_cast sixteen_mul_sturdiness_le_two_pow_of_isIU h𝒢
  have hpow : (2 : ℝ) ^ (Fintype.card α : ℤ) =
      (16 : ℝ) * (2 : ℝ) ^ ((Fintype.card α : ℤ) - 4) := by
    have hz : ((Fintype.card α : ℤ) : ℤ) = 4 + ((Fintype.card α : ℤ) - 4) := by ring
    conv_lhs => rw [hz, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
  linarith

/-- Small-universe IU sturdiness bound: for $|X| \in \{2, 3\}$, every IU-family
$\mathcal{G} \subseteq 2^X$ has sturdiness $\beta(\mathcal{G}) = 0$. -/
theorem sturdiness_eq_zero_of_isIU_of_card_le_three {α : Type*} [Fintype α] [DecidableEq α]
    [Nontrivial α] {𝒢 : Finset (Finset α)} (h𝒢 : IsIU (𝒢 : Set (Finset α)))
    (hle : Fintype.card α ≤ 3) : sturdiness 𝒢 = 0 := by
  have h16 := sixteen_mul_sturdiness_le_two_pow_of_isIU h𝒢
  have hpow : 2 ^ Fintype.card α ≤ 8 :=
    (Nat.pow_le_pow_right (by decide) hle).trans_eq (by decide)
  omega

/-- Sturdiness upper bound for IU-families, natural-number form: for any finite ground type $X$
with $|X| \ge 2$ and any IU-family $\mathcal{G} \subseteq 2^X$,
$\beta(\mathcal{G}) \le 2^{|X| - 4}$. -/
theorem sturdiness_le_two_pow_sub_four_of_isIU {α : Type*} [Fintype α] [DecidableEq α]
    [Nontrivial α] {𝒢 : Finset (Finset α)} (h𝒢 : IsIU (𝒢 : Set (Finset α))) :
    sturdiness 𝒢 ≤ 2 ^ (Fintype.card α - 4) := by
  by_cases hcard : 4 ≤ Fintype.card α
  · have h16 := sixteen_mul_sturdiness_le_two_pow_of_isIU h𝒢
    have hpow : 2 ^ Fintype.card α = 16 * 2 ^ (Fintype.card α - 4) := by
      calc
        2 ^ Fintype.card α = 2 ^ (4 + (Fintype.card α - 4)) := by congr 1; omega
        _ = 2 ^ 4 * 2 ^ (Fintype.card α - 4) := pow_add 2 4 _
        _ = 16 * 2 ^ (Fintype.card α - 4) := by norm_num
    omega
  · rw [sturdiness_eq_zero_of_isIU_of_card_le_three h𝒢 (by omega)]
    exact Nat.zero_le _

/-- Sturdiness upper bound for IU-families on `Fin n` ($n \ge 2$): every IU-family
$\mathcal{G} \subseteq 2^{\mathrm{Fin}\,n}$ satisfies $\beta(\mathcal{G}) \le 2^{n - 4}$. -/
theorem sturdiness_le_two_pow_sub_four_of_isIU_fin {n : ℕ} [Nontrivial (Fin n)]
    {𝒢 : Finset (Finset (Fin n))} (h𝒢 : IsIU (𝒢 : Set (Finset (Fin n)))) :
    sturdiness 𝒢 ≤ 2 ^ (n - 4) := by
  simpa using sturdiness_le_two_pow_sub_four_of_isIU h𝒢

/-- Concrete non-degenerate witness on `Fin 6`: the IU-family
$\mathcal{G} = \{F \subseteq \mathrm{Fin}\,6 \mid |F \cap \{0,1,2\}| \ge 2 \land
|F \cap \{3,4,5\}| \le 1\}$ has positive sturdiness $\beta(\mathcal{G}) = 1 \le 2^{6-4}$. -/
theorem exists_isIU_sturdiness_pos_fin_six :
    ∃ 𝒢 : Finset (Finset (Fin 6)), IsIU (𝒢 : Set (Finset (Fin 6))) ∧ 0 < sturdiness 𝒢 ∧
      sturdiness 𝒢 = 1 := by
  let A : Finset (Fin 6) := {0, 1, 2}
  let B : Finset (Fin 6) := {3, 4, 5}
  let 𝒢 : Finset (Finset (Fin 6)) :=
    Finset.univ.filter fun F ↦ 2 ≤ #(F ∩ A) ∧ #(F ∩ B) ≤ 1
  have hAB_disj : Disjoint A B := by decide
  have hAB_union : A ∪ B = Finset.univ := by decide
  have hA_card : #A = 3 := by decide
  have hB_card : #B = 3 := by decide
  have hIU : IsIU (𝒢 : Set (Finset (Fin 6))) := by
    refine ⟨fun F hF F' hF' ↦ ?_, fun F hF F' hF' hU ↦ ?_⟩
    · simp only [𝒢, mem_coe, mem_filter, mem_univ, true_and] at hF hF'
      have hsub : (F ∩ A) ∪ (F' ∩ A) ⊆ A :=
        Finset.union_subset inter_subset_right inter_subset_right
      have hcardU : #((F ∩ A) ∪ (F' ∩ A)) ≤ 3 := (Finset.card_le_card hsub).trans_eq hA_card
      have hpie := card_inter_add_card_union (F ∩ A) (F' ∩ A)
      have hpos : 0 < #((F ∩ A) ∩ (F' ∩ A)) := by omega
      obtain ⟨x, hx⟩ := card_pos.mp hpos
      exact ⟨x, mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hx).1).1,
        (mem_inter.mp (mem_inter.mp hx).2).1⟩⟩
    · simp only [𝒢, mem_coe, mem_filter, mem_univ, true_and] at hF hF'
      have hBsub : B ⊆ (F ∩ B) ∪ (F' ∩ B) := by
        intro x hx
        have hxU : x ∈ F ∪ F' := hU ▸ mem_univ x
        rcases mem_union.mp hxU with hxF | hxF'
        · exact mem_union_left _ (mem_inter.mpr ⟨hxF, hx⟩)
        · exact mem_union_right _ (mem_inter.mpr ⟨hxF', hx⟩)
      have hleU : #((F ∩ B) ∪ (F' ∩ B)) ≤ #(F ∩ B) + #(F' ∩ B) := card_union_le _ _
      have hBcard : #B ≤ #((F ∩ B) ∪ (F' ∩ B)) := card_le_card hBsub
      omega
  have hge1 : 1 ≤ sturdiness 𝒢 := by
    rw [sturdiness_def]
    refine Finset.le_inf' distinctPairs_nonempty _ fun p hp ↦ ?_
    obtain ⟨i, j⟩ := p
    have hij : i ≠ j := mem_distinctPairs.mp hp
    rw [card_linkAvoid_of_ne hij]
    refine Finset.card_pos.mpr ?_
    by_cases hiA : i ∈ A <;> by_cases hjA : j ∈ A
    · refine ⟨A.erase j, mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, mem_erase.mpr ⟨hij, hiA⟩, notMem_erase _ _⟩⟩
      have hFA : (A.erase j) ∩ A = A.erase j := inter_eq_left.mpr (erase_subset _ _)
      have hFB : (A.erase j) ∩ B = ∅ :=
        disjoint_iff_inter_eq_empty.mp (hAB_disj.mono_left (erase_subset _ _))
      rw [hFA, hFB, card_erase_of_mem hjA, hA_card, card_empty]
      omega
    · refine ⟨A, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, hiA, hjA⟩⟩
      rw [inter_self, disjoint_iff_inter_eq_empty.mp hAB_disj, hA_card, card_empty]
      omega
    · have hiB : i ∈ B := (mem_union.mp (hAB_union ▸ mem_univ i)).resolve_left hiA
      refine ⟨insert i (A.erase j), mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, mem_insert_self _ _, ?_⟩⟩
      · have hFA : insert i (A.erase j) ∩ A = A.erase j := by
          rw [insert_inter_of_notMem hiA, inter_eq_left.mpr (erase_subset _ _)]
        have hFB : insert i (A.erase j) ∩ B = {i} := by
          rw [insert_inter_of_mem hiB, disjoint_iff_inter_eq_empty.mp
            (hAB_disj.mono_left (erase_subset _ _)), insert_empty_eq]
        rw [hFA, hFB, card_erase_of_mem hjA, hA_card, card_singleton]
        omega
      · intro hmem
        rcases mem_insert.mp hmem with rfl | hmem'
        · exact hij rfl
        · exact notMem_erase j A hmem'
    · have hiB : i ∈ B := (mem_union.mp (hAB_union ▸ mem_univ i)).resolve_left hiA
      refine ⟨insert i A, mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, mem_insert_self _ _, ?_⟩⟩
      · have hFA : insert i A ∩ A = A := by rw [insert_inter_of_notMem hiA, inter_self]
        have hFB : insert i A ∩ B = {i} := by
          rw [insert_inter_of_mem hiB, disjoint_iff_inter_eq_empty.mp hAB_disj, insert_empty_eq]
        rw [hFA, hFB, hA_card, card_singleton]
        omega
      · intro hmem
        rcases mem_insert.mp hmem with rfl | hmem'
        · exact hij rfl
        · exact hjA hmem'
  have hle1 : sturdiness 𝒢 ≤ 1 := by
    have h30 := sturdiness_le_card_linkAvoid 𝒢 (by decide : (3 : Fin 6) ≠ 0)
    rw [card_linkAvoid_of_ne (by decide : (3 : Fin 6) ≠ 0)] at h30
    have hsub : {F ∈ 𝒢 | (3 : Fin 6) ∈ F ∧ (0 : Fin 6) ∉ F} ⊆ {{1, 2, 3}} := by
      intro F hF
      simp only [mem_filter, 𝒢, mem_univ, true_and] at hF
      rcases hF with ⟨⟨h2, h1⟩, h3F, h0F⟩
      have hFA_sub : F ∩ A ⊆ ({1, 2} : Finset (Fin 6)) := by
        intro x hx
        have hxF := (mem_inter.mp hx).1
        have hxA := (mem_inter.mp hx).2
        have h0x : x ≠ 0 := fun h ↦ h0F (h ▸ hxF)
        have hxA' : x = 0 ∨ x = 1 ∨ x = 2 := by simpa [A] using hxA
        rcases hxA' with rfl | rfl | rfl
        · exact (h0x rfl).elim
        · simp
        · simp
      have hFA_eq : F ∩ A = {1, 2} :=
        eq_of_subset_of_card_le hFA_sub (by simpa using h2)
      have h3B : (3 : Fin 6) ∈ F ∩ B := mem_inter.mpr ⟨h3F, by decide⟩
      have hFB_sub : ({3} : Finset (Fin 6)) ⊆ F ∩ B := singleton_subset_iff.mpr h3B
      have hFB_eq : F ∩ B = {3} :=
        (eq_of_subset_of_card_le hFB_sub (by simpa using h1)).symm
      have hFeq : F = {1, 2, 3} := by
        calc
          F = F ∩ Finset.univ := (inter_univ F).symm
          _ = F ∩ (A ∪ B) := by rw [hAB_union]
          _ = (F ∩ A) ∪ (F ∩ B) := inter_union_distrib_left F A B
          _ = {1, 2} ∪ {3} := by rw [hFA_eq, hFB_eq]
          _ = {1, 2, 3} := by decide
      simp [hFeq]
    exact h30.trans ((card_le_card hsub).trans (by simp))
  exact ⟨𝒢, hIU, by omega, by omega⟩

end IUTheoremAndSturdiness

end Papers.arxiv_2508_19723
