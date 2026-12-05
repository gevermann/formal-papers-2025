module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sophie Huczynska, Christopher Jefferson,
   Struan McCartney, "Digraph-defined external difference families and new circular external
   difference families", arXiv:2504.20959, https://arxiv.org/abs/2504.20959v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_20959.CompleteBipartite
public import Papers.arxiv_2504_20959.Cyclotomic

import Mathlib.Tactic.FinCases

/-!
# Complete-Bipartite EDF Constructions, Quadratic-Residue SEDFs, and Cyclic Group Families

This module formalizes the explicit generalised strong external difference family (`GSEDF`), strong
external difference family (`SEDF`), and oriented/undirected complete-bipartite (`K_{a,b}^*` and
`K_{a,b}`) external difference family constructions and examples from Section 6 (lines 705–742) of
Huczynska, Jefferson, and McCartney (`arXiv:2504.20959`), in Lean under standard Lean axioms.

## Main declarations

- Two-set `GSEDF` and oriented `K_{a,b}^*` cyclic constructions: `hucPatGSEDFBlocks`,
  `isGSEDF_hucPatGSEDFBlocks`, `isDigraphEDF_orientedCompleteBipartite_of_partition_zmod`,
  `orientedBipartiteZModBlocks`, `isDigraphEDF_orientedBipartiteZModBlocks`,
  `exists_isDigraphEDF_orientedCompleteBipartite_zmod`.
- Concrete `ZMod 37`, finite-field quadratic-residue, and `ZMod 13` constructions:
  `zmod37BipartiteBlocks`, `zmod37BipartiteBlocks_eq`, `isDigraphEDF_zmod37BipartiteBlocks`,
  `isSEDF_cyclotomicBlocks_two_of_mod_four_eq_one`, `quadraticResiduesBlocks`,
  `cyclotomicBlocks_two_eq_quadraticResiduesBlocks`,
  `isSEDF_quadraticResiduesBlocks_of_mod_four_eq_one`, `zmod13SEDFBlocks`,
  `zmod13SEDFBlocks_eq_quadraticResiduesBlocks`, `isSEDF_zmod13SEDFBlocks`,
  `zmod13BipartiteBlocks`, `isDigraphEDF_zmod13BipartiteBlocks`.
- Undirected `K_{a,b}` cyclic construction and ambient-group erratum counterexamples:
  `not_isDigraphEDF_completeBipartite_small_zmod`, `not_isDigraphEDF_completeBipartite_same_zmod`,
  `undirectedBipartiteZModBlocks`, `isDigraphEDF_undirectedBipartiteZModBlocks`,
  `exists_isDigraphEDF_completeBipartite_zmod`,
  `not_isDigraphEDF_oriented_undirectedBipartiteZModBlocks`.

## Source correspondence

- `HucJefMcCPaper_revArxiv.tex` (Section 6, lines 705–742):
  - Two-set `(k₁ k₂ + 1, 2; k₁, k₂; 1, 1)`-GSEDF from Construction 3.10 of Huczynska–Paterson
    (line 705): `hucPatGSEDFBlocks`, `isGSEDF_hucPatGSEDFBlocks`.
  - `\label{cor:Kab*}` (lines 707–712): `isDigraphEDF_orientedCompleteBipartite_of_partition_zmod`,
    `orientedBipartiteZModBlocks`, `isDigraphEDF_orientedBipartiteZModBlocks`,
    `exists_isDigraphEDF_orientedCompleteBipartite_zmod`.
  - Concrete `K_{3,3}^*` examples in `ZMod 37`, `GF(q)` (`q ≡ 1 (mod 4)`), and `ZMod 13`
    (lines 714–721): `zmod37BipartiteBlocks`, `isDigraphEDF_zmod37BipartiteBlocks`,
    `isSEDF_cyclotomicBlocks_two_of_mod_four_eq_one`,
    `isSEDF_quadraticResiduesBlocks_of_mod_four_eq_one`, `isSEDF_zmod13SEDFBlocks`,
    `isDigraphEDF_zmod13BipartiteBlocks`.
  - Undirected `K_{a,b}` corollary and non-`K_{a,b}^*` property (lines 734–741):
    `undirectedBipartiteZModBlocks`, `isDigraphEDF_undirectedBipartiteZModBlocks`,
    `exists_isDigraphEDF_completeBipartite_zmod`,
    `not_isDigraphEDF_oriented_undirectedBipartiteZModBlocks`.

## Formalization Notes

- In Section 6 (line 737 of `arXiv:2504.20959`), the undirected complete-bipartite corollary states
  that there exists a `(2l^2 ab + 1, a + b, l, 1; K_{a,b})`-EDF in `\mathbb{Z}_{l^2 ab + 1}` for
  `a, b, l ∈ \mathbb{N}`, whereas the preceding sentence (line 734) and the proof (line 740)
  construct the family in `\mathbb{Z}_{2l^2 ab + 1}` by viewing the integer blocks from
  `\label{cor:Kab*}` inside `\mathbb{Z}_{2l^2 ab + 1}` so that forward differences cover
  `[1, l^2 ab]` and reverse differences cover `-[1, l^2 ab] = [l^2 ab + 1, 2l^2 ab]`. For all
  `0 < a`, `0 < b`, `0 < l`, `\mathbb{Z}_{l^2 ab + 1}` has cardinality `l^2 ab + 1 ≠ 2l^2 ab + 1`
  (`not_isDigraphEDF_completeBipartite_small_zmod`), and no `(l^2 ab + 1, a + b, l, 1; K_{a,b})`-EDF
  exists in `\mathbb{Z}_{l^2 ab + 1}` either because `K_{a,b}` has `2ab` directed arcs giving
  `2 l^2 ab ≠ l^2 ab` differences (`not_isDigraphEDF_completeBipartite_same_zmod`). The intended
  construction in `ZMod (2 * l ^ 2 * a * b + 1)` holds for all `0 < a`, `0 < b`, `0 < l`
  (`isDigraphEDF_undirectedBipartiteZModBlocks`, `exists_isDigraphEDF_completeBipartite_zmod`).
-/

@[expose] public section

namespace Papers.arxiv_2504_20959

open Finset

/-! ### 1. Arithmetic-Progression Two-Set `GSEDF` and Oriented `K_{a,b}^*` Constructions -/

section OrientedConstructions

private lemma multiset_eq_of_le_of_card_le {α : Type*} {N M : Multiset α} (hle : N ≤ M)
    (hcard : Multiset.card M ≤ Multiset.card N) : M = N := by
  obtain ⟨K, rfl⟩ := Multiset.le_iff_exists_add.mp hle
  have hc : Multiset.card K = 0 := by rw [Multiset.card_add] at hcard; omega
  rw [Multiset.card_eq_zero.mp hc, add_zero]

private lemma card_image_natCast_Icc {n a b : ℕ} (hbn : b < n) :
    #((Finset.Icc a b).image (Nat.cast : ℕ → ZMod n)) = b + 1 - a := by
  rw [Finset.card_image_of_injOn, Nat.card_Icc]
  intro d₁ hd₁ d₂ hd₂ heq; rw [Finset.mem_coe, Finset.mem_Icc] at hd₁ hd₂
  have hv := congrArg ZMod.val heq
  rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv

private lemma card_and_disjoint_range_multiples_zmod {n k₁ k₂ : ℕ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hlt : k₁ * k₂ < n) :
    #((Finset.range k₁).image (Nat.cast : ℕ → ZMod n)) = k₁ ∧
      #((Finset.Icc 1 k₂).image fun j ↦ ((k₁ * j : ℕ) : ZMod n)) = k₂ ∧
      Disjoint ((Finset.range k₁).image (Nat.cast : ℕ → ZMod n))
        ((Finset.Icc 1 k₂).image fun j ↦ ((k₁ * j : ℕ) : ZMod n)) := by
  have hk₁_le : k₁ ≤ k₁ * k₂ := Nat.le_mul_of_pos_right k₁ hk₂
  refine ⟨?_, ?_, Finset.disjoint_left.mpr fun x hx₀ hx₁ ↦ ?_⟩
  · rw [Finset.card_image_of_injOn, Finset.card_range]
    intro r₁ hr₁ r₂ hr₂ heq; rw [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
    have hv := congrArg ZMod.val heq
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
  · rw [Finset.card_image_of_injOn, Nat.card_Icc, Nat.add_sub_cancel]
    intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_coe, Finset.mem_Icc] at hj₁ hj₂
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (lt_of_le_of_lt (Nat.mul_le_mul_left k₁ hj₁.2) hlt),
      ZMod.val_natCast_of_lt (lt_of_le_of_lt (Nat.mul_le_mul_left k₁ hj₂.2) hlt)] at hv
    exact Nat.eq_of_mul_eq_mul_left hk₁ hv
  · rcases Finset.mem_image.mp hx₀ with ⟨r, hr, rfl⟩
    rcases Finset.mem_image.mp hx₁ with ⟨j, hj, heq⟩
    rw [Finset.mem_range] at hr; rw [Finset.mem_Icc] at hj
    have hj_ge : k₁ ≤ k₁ * j := Nat.le_mul_of_pos_right k₁ hj.1
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (lt_of_le_of_lt (Nat.mul_le_mul_left k₁ hj.2) hlt),
      ZMod.val_natCast_of_lt (by omega)] at hv
    omega

private lemma addDiffMultiset_multiples_range_zmod {n k₁ k₂ : ℕ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hlt : k₁ * k₂ < n) :
    addDiffMultiset ((Finset.Icc 1 k₂).image fun j ↦ ((k₁ * j : ℕ) : ZMod n))
        ((Finset.range k₁).image (Nat.cast : ℕ → ZMod n)) =
      ((Finset.Icc 1 (k₁ * k₂)).image (Nat.cast : ℕ → ZMod n)).val := by
  obtain ⟨hc₀, hc₁, _⟩ := card_and_disjoint_range_multiples_zmod hk₁ hk₂ hlt
  let I : Finset (ZMod n) := (Finset.Icc 1 (k₁ * k₂)).image Nat.cast
  have hI_card : #I = k₁ * k₂ := by rw [card_image_natCast_Icc hlt, Nat.add_sub_cancel]
  refine multiset_eq_of_le_of_card_le ?_
    (by rw [card_addDiffMultiset, hc₁, hc₀, Finset.card_val, hI_card, mul_comm])
  rw [Multiset.le_iff_count]; intro g; rw [Multiset.count_eq_of_nodup I.nodup]
  split_ifs with hg
  · rw [Multiset.one_le_count_iff_mem, mem_addDiffMultiset_iff]
    rcases Finset.mem_image.mp (Finset.mem_val.mp hg) with ⟨d, hd, rfl⟩
    rw [Finset.mem_Icc] at hd
    let q := (d - 1) / k₁; let s := (d - 1) % k₁
    have hq_lt : q < k₂ := (Nat.div_lt_iff_lt_mul hk₁).mpr (by rw [mul_comm]; omega)
    have hs_lt : s < k₁ := Nat.mod_lt (d - 1) hk₁
    have hdiv : k₁ * q + s = d - 1 := Nat.div_add_mod (d - 1) k₁
    have hkq : k₁ * (q + 1) = k₁ * q + k₁ := by ring
    have hr_le : k₁ - 1 - s ≤ k₁ * (q + 1) := by rw [hkq]; omega
    have hsub : k₁ * (q + 1) - (k₁ - 1 - s) = d := by rw [hkq]; omega
    refine ⟨((k₁ * (q + 1) : ℕ) : ZMod n),
      Finset.mem_image.mpr ⟨q + 1, Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 q, hq_lt⟩, rfl⟩,
      ((k₁ - 1 - s : ℕ) : ZMod n),
      Finset.mem_image.mpr ⟨k₁ - 1 - s, Finset.mem_range.mpr (by omega), rfl⟩, ?_⟩
    rw [← sub_eq_add_neg, ← Nat.cast_sub hr_le, hsub]
  · exact Nat.zero_le _

private lemma image_Icc_eq_univ_erase_zero_zmod {n M : ℕ} [NeZero n] (hn : n = M + 1) :
    (Finset.Icc 1 M).image (Nat.cast : ℕ → ZMod n) = (Finset.univ : Finset (ZMod n)).erase 0 := by
  ext x; simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_erase, Finset.mem_univ, and_true]
  refine ⟨fun ⟨d, hd, hx⟩ ↦ hx ▸ fun hd0 ↦ ?_, fun hx0 ↦ ?_⟩
  · have hv := congrArg ZMod.val hd0
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv; omega
  · have hv_pos : 0 < x.val := Nat.pos_of_ne_zero fun hv0 ↦ hx0 ((ZMod.val_eq_zero x).mp hv0)
    have hv_lt := ZMod.val_lt x
    exact ⟨x.val, ⟨by omega, by omega⟩, ZMod.natCast_zmod_val x⟩

private lemma isGSEDF_range_and_multiples_zmod {n k₁ k₂ : ℕ} [NeZero n] (hn : n = k₁ * k₂ + 1)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    IsGSEDF n 2 ![k₁, k₂] ![1, 1]
      ![(Finset.range k₁).image (Nat.cast : ℕ → ZMod n),
        (Finset.Icc 1 k₂).image fun j ↦ ((k₁ * j : ℕ) : ZMod n)] := by
  have hlt : k₁ * k₂ < n := by omega
  obtain ⟨hc₀, hc₁, hdisj⟩ := card_and_disjoint_range_multiples_zmod hk₁ hk₂ hlt
  have hdiff₁₀ : addDiffMultiset ((Finset.Icc 1 k₂).image fun j ↦ ((k₁ * j : ℕ) : ZMod n))
      ((Finset.range k₁).image (Nat.cast : ℕ → ZMod n)) = nonZeroMultiset (ZMod n) := by
    rw [addDiffMultiset_multiples_range_zmod hk₁ hk₂ hlt, image_Icc_eq_univ_erase_zero_zmod hn,
      nonZeroMultiset_def]
  have hdiff₀₁ : addDiffMultiset ((Finset.range k₁).image (Nat.cast : ℕ → ZMod n))
      ((Finset.Icc 1 k₂).image fun j ↦ ((k₁ * j : ℕ) : ZMod n)) = nonZeroMultiset (ZMod n) := by
    rw [← addDiffMultiset_map_neg, hdiff₁₀, nonZeroMultiset_map_neg]
  rw [isGSEDF_iff]
  refine ⟨by decide, ZMod.card n, fun i ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i; exacts [hc₀, hc₁]
  · fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, hdisj, hdisj.symm, absurd rfl hij]
  · have h0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    have h1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
    · rw [h0, Finset.sum_singleton]; simpa only [Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, one_smul] using hdiff₀₁
    · rw [h1, Finset.sum_singleton]; simpa only [Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, one_smul] using hdiff₁₀

/-- The Huczynska–Paterson two-set family `({0, ..., k₁ - 1}, {k₁, 2k₁, ..., k₁ k₂})` in
`ZMod (k₁ * k₂ + 1)`. -/
def hucPatGSEDFBlocks (k₁ k₂ : ℕ) : Fin 2 → Finset (ZMod (k₁ * k₂ + 1)) :=
  ![(Finset.range k₁).image Nat.cast,
    (Finset.Icc 1 k₂).image fun j ↦ ((k₁ * j : ℕ) : ZMod (k₁ * k₂ + 1))]

/-- Definitional unfolding of `hucPatGSEDFBlocks`. -/
lemma hucPatGSEDFBlocks_def (k₁ k₂ : ℕ) :
    hucPatGSEDFBlocks k₁ k₂ =
      ![(Finset.range k₁).image Nat.cast,
        (Finset.Icc 1 k₂).image fun j ↦ ((k₁ * j : ℕ) : ZMod (k₁ * k₂ + 1))] := rfl

@[simp] lemma hucPatGSEDFBlocks_zero (k₁ k₂ : ℕ) :
    hucPatGSEDFBlocks k₁ k₂ 0 = (Finset.range k₁).image Nat.cast := rfl

@[simp] lemma hucPatGSEDFBlocks_one (k₁ k₂ : ℕ) :
    hucPatGSEDFBlocks k₁ k₂ 1 =
      (Finset.Icc 1 k₂).image fun j ↦ ((k₁ * j : ℕ) : ZMod (k₁ * k₂ + 1)) := rfl

/-- For `0 < k₁` and `0 < k₂`, `hucPatGSEDFBlocks k₁ k₂` forms a
`(k₁ * k₂ + 1, 2; k₁, k₂; 1, 1)`-generalised strong external difference family in
`ZMod (k₁ * k₂ + 1)`. -/
theorem isGSEDF_hucPatGSEDFBlocks {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    IsGSEDF (k₁ * k₂ + 1) 2 ![k₁, k₂] ![1, 1] (hucPatGSEDFBlocks k₁ k₂) :=
  isGSEDF_range_and_multiples_zmod rfl hk₁ hk₂

/-- Partitioning `{0, ..., l * a - 1}` into `a` pairwise-disjoint blocks of size `l` and
`{l * a, 2 * l * a, ..., l^2 * a * b}` into `b` pairwise-disjoint blocks of size `l` in
`ZMod (l ^ 2 * a * b + 1)` yields an `(l^2 ab + 1, a + b, l, 1; K_{a,b}^*)`-EDF. -/
theorem isDigraphEDF_orientedCompleteBipartite_of_partition_zmod {a b l : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hl : 0 < l)
    {B₁ : Fin a → Finset (ZMod (l ^ 2 * a * b + 1))}
    {B₂ : Fin b → Finset (ZMod (l ^ 2 * a * b + 1))}
    (hB₁_card : ∀ i : Fin a, #(B₁ i) = l)
    (hB₁_disj : Pairwise fun i j ↦ Disjoint (B₁ i) (B₁ j))
    (hB₁_uni : Finset.univ.biUnion B₁ = (Finset.range (l * a)).image Nat.cast)
    (hB₂_card : ∀ j : Fin b, #(B₂ j) = l)
    (hB₂_disj : Pairwise fun i j ↦ Disjoint (B₂ i) (B₂ j))
    (hB₂_uni : Finset.univ.biUnion B₂ =
      (Finset.Icc 1 (l * b)).image fun j ↦ ((l * a * j : ℕ) : ZMod (l ^ 2 * a * b + 1))) :
    IsDigraphEDF (l ^ 2 * a * b + 1) (a + b) l 1 (orientedCompleteBipartiteDigraph a b)
      (bipartiteBlocks B₁ B₂) :=
  isDigraphEDF_orientedCompleteBipartite_of_isGSEDF
    (isGSEDF_range_and_multiples_zmod (by ring) (Nat.mul_pos hl ha) (Nat.mul_pos hl hb))
    hB₁_card hB₁_disj hB₁_uni hB₂_card hB₂_disj hB₂_uni

private def leftBipartiteZModBlocks (n a l : ℕ) : Fin a → Finset (ZMod n) :=
  fun i ↦ (Finset.range l).image fun r ↦ ((l * i.val + r : ℕ) : ZMod n)

private def rightBipartiteZModBlocks (n a b l : ℕ) : Fin b → Finset (ZMod n) :=
  fun j ↦ (Finset.range l).image fun r ↦ ((l * a * (l * j.val + r + 1) : ℕ) : ZMod n)

private lemma leftBipartiteZModBlocks_partition {n a b l : ℕ}
    (hb : 0 < b) (hl : 0 < l) (hlt : l ^ 2 * a * b < n) :
    (∀ i : Fin a, #(leftBipartiteZModBlocks n a l i) = l) ∧
      Pairwise (fun i₁ i₂ ↦
        Disjoint (leftBipartiteZModBlocks n a l i₁) (leftBipartiteZModBlocks n a l i₂)) ∧
      Finset.univ.biUnion (leftBipartiteZModBlocks n a l) =
        (Finset.range (l * a)).image Nat.cast := by
  have hla_lt : l * a < n := by
    have h1 := Nat.le_mul_of_pos_right (l * a) (Nat.mul_pos hl hb)
    have h2 : (l * a) * (l * b) = l ^ 2 * a * b := by ring
    omega
  have hval_lt : ∀ (i : Fin a) {r : ℕ}, r < l → l * i.val + r < l * a := fun i {r} hr ↦ calc
    l * i.val + r < l * (i.val + 1) := by rw [Nat.mul_add, mul_one]; omega
    _ ≤ l * a := Nat.mul_le_mul_left l i.isLt
  refine ⟨fun i ↦ ?_, fun i₁ i₂ hij ↦ Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_, ?_⟩
  · rw [leftBipartiteZModBlocks, Finset.card_image_of_injOn, Finset.card_range]
    intro r₁ hr₁ r₂ hr₂ heq; rw [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (lt_trans (hval_lt i hr₁) hla_lt),
      ZMod.val_natCast_of_lt (lt_trans (hval_lt i hr₂) hla_lt)] at hv; omega
  · rcases Finset.mem_image.mp hx₁ with ⟨r₁, hr₁, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨r₂, hr₂, heq⟩
    rw [Finset.mem_range] at hr₁ hr₂
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (lt_trans (hval_lt i₂ hr₂) hla_lt),
      ZMod.val_natCast_of_lt (lt_trans (hval_lt i₁ hr₁) hla_lt)] at hv
    have hdiv := congrArg (· / l) hv
    rw [Nat.mul_add_div hl, Nat.div_eq_of_lt hr₂, Nat.mul_add_div hl,
      Nat.div_eq_of_lt hr₁] at hdiv
    exact hij (Fin.ext (by omega))
  · ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, leftBipartiteZModBlocks,
      Finset.mem_image, Finset.mem_range]
    refine ⟨fun ⟨i, r, hr, hx⟩ ↦ ⟨l * i.val + r, hval_lt i hr, hx⟩, fun ⟨m, hm, hx⟩ ↦ ?_⟩
    exact ⟨⟨m / l, (Nat.div_lt_iff_lt_mul hl).mpr (mul_comm l a ▸ hm)⟩,
      m % l, Nat.mod_lt m hl, by simpa [Nat.div_add_mod] using hx⟩

private lemma rightBipartiteZModBlocks_partition {n a b l : ℕ}
    (ha : 0 < a) (hl : 0 < l) (hlt : l ^ 2 * a * b < n) :
    (∀ j : Fin b, #(rightBipartiteZModBlocks n a b l j) = l) ∧
      Pairwise (fun j₁ j₂ ↦
        Disjoint (rightBipartiteZModBlocks n a b l j₁) (rightBipartiteZModBlocks n a b l j₂)) ∧
      Finset.univ.biUnion (rightBipartiteZModBlocks n a b l) =
        (Finset.Icc 1 (l * b)).image fun t ↦ ((l * a * t : ℕ) : ZMod n) := by
  have hla_pos : 0 < l * a := Nat.mul_pos hl ha
  have ht_le : ∀ (j : Fin b) {r : ℕ}, r < l → l * j.val + r + 1 ≤ l * b := fun j {r} hr ↦ calc
    l * j.val + r + 1 ≤ l * (j.val + 1) := by rw [Nat.mul_add, mul_one]; omega
    _ ≤ l * b := Nat.mul_le_mul_left l j.isLt
  have hprod_lt : ∀ (j : Fin b) {r : ℕ}, r < l → l * a * (l * j.val + r + 1) < n :=
    fun j {r} hr ↦ by
      have h1 := Nat.mul_le_mul_left (l * a) (ht_le j hr)
      have h2 : l * a * (l * b) = l ^ 2 * a * b := by ring
      omega
  refine ⟨fun j ↦ ?_, fun j₁ j₂ hjj ↦ Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_, ?_⟩
  · rw [rightBipartiteZModBlocks, Finset.card_image_of_injOn, Finset.card_range]
    intro r₁ hr₁ r₂ hr₂ heq; rw [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (hprod_lt j hr₁), ZMod.val_natCast_of_lt (hprod_lt j hr₂)] at hv
    have hm := Nat.eq_of_mul_eq_mul_left hla_pos hv; omega
  · rcases Finset.mem_image.mp hx₁ with ⟨r₁, hr₁, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨r₂, hr₂, heq⟩
    rw [Finset.mem_range] at hr₁ hr₂
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (hprod_lt j₂ hr₂), ZMod.val_natCast_of_lt (hprod_lt j₁ hr₁)] at hv
    have hm : l * j₂.val + r₂ = l * j₁.val + r₁ := by
      have := Nat.eq_of_mul_eq_mul_left hla_pos hv; omega
    have hdiv := congrArg (· / l) hm
    rw [Nat.mul_add_div hl, Nat.div_eq_of_lt hr₂, Nat.mul_add_div hl,
      Nat.div_eq_of_lt hr₁] at hdiv
    exact hjj (Fin.ext (by omega))
  · ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, rightBipartiteZModBlocks,
      Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
    refine ⟨fun ⟨j, r, hr, hx⟩ ↦ ⟨l * j.val + r + 1, ⟨by omega, ht_le j hr⟩, hx⟩, ?_⟩
    rintro ⟨t, ⟨ht₁, ht₂⟩, rfl⟩
    have hdm : l * ((t - 1) / l) + (t - 1) % l + 1 = t := by
      have := Nat.div_add_mod (t - 1) l; omega
    exact ⟨⟨(t - 1) / l, (Nat.div_lt_iff_lt_mul hl).mpr (by rw [mul_comm]; omega)⟩,
      (t - 1) % l, Nat.mod_lt (t - 1) hl, by simp [hdm]⟩

/-- Canonical consecutive-chunk `(l^2 ab + 1, a + b, l, 1; K_{a,b}^*)`-EDF family in
`ZMod (l ^ 2 * a * b + 1)` partitioning `{0, ..., l * a - 1}` into `a` blocks `{l * i + r}` and
`{l * a, ..., l^2 * a * b}` into `b` blocks `{l * a * (l * j + r + 1)}`. -/
def orientedBipartiteZModBlocks (a b l : ℕ) :
    Fin (a + b) → Finset (ZMod (l ^ 2 * a * b + 1)) :=
  bipartiteBlocks
    (fun i ↦ (Finset.range l).image fun r ↦ ((l * i.val + r : ℕ) : ZMod (l ^ 2 * a * b + 1)))
    (fun j ↦ (Finset.range l).image
      fun r ↦ ((l * a * (l * j.val + r + 1) : ℕ) : ZMod (l ^ 2 * a * b + 1)))

lemma orientedBipartiteZModBlocks_def (a b l : ℕ) :
    orientedBipartiteZModBlocks a b l =
      bipartiteBlocks
        (fun i ↦ (Finset.range l).image fun r ↦ ((l * i.val + r : ℕ) : ZMod (l ^ 2 * a * b + 1)))
        (fun j ↦ (Finset.range l).image
          fun r ↦ ((l * a * (l * j.val + r + 1) : ℕ) : ZMod (l ^ 2 * a * b + 1))) := rfl

/-- For all `0 < a`, `0 < b`, and `0 < l`, `orientedBipartiteZModBlocks a b l` forms an
`(l^2 ab + 1, a + b, l, 1; K_{a,b}^*)`-EDF in `ZMod (l ^ 2 * a * b + 1)`. -/
theorem isDigraphEDF_orientedBipartiteZModBlocks {a b l : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hl : 0 < l) :
    IsDigraphEDF (l ^ 2 * a * b + 1) (a + b) l 1 (orientedCompleteBipartiteDigraph a b)
      (orientedBipartiteZModBlocks a b l) := by
  obtain ⟨hB₁_card, hB₁_disj, hB₁_uni⟩ :=
    leftBipartiteZModBlocks_partition (n := l ^ 2 * a * b + 1) (a := a) hb hl (by omega)
  obtain ⟨hB₂_card, hB₂_disj, hB₂_uni⟩ :=
    rightBipartiteZModBlocks_partition (n := l ^ 2 * a * b + 1) (b := b) ha hl (by omega)
  exact isDigraphEDF_orientedCompleteBipartite_of_partition_zmod ha hb hl
    hB₁_card hB₁_disj hB₁_uni hB₂_card hB₂_disj hB₂_uni

/-- Existence of an `(l^2 ab + 1, a + b, l, 1; K_{a,b}^*)`-EDF in `ZMod (l ^ 2 * a * b + 1)` for
all `0 < a`, `0 < b`, and `0 < l`. -/
theorem exists_isDigraphEDF_orientedCompleteBipartite_zmod {a b l : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hl : 0 < l) :
    ∃ A : Fin (a + b) → Finset (ZMod (l ^ 2 * a * b + 1)),
      IsDigraphEDF (l ^ 2 * a * b + 1) (a + b) l 1 (orientedCompleteBipartiteDigraph a b) A :=
  ⟨orientedBipartiteZModBlocks a b l, isDigraphEDF_orientedBipartiteZModBlocks ha hb hl⟩

/-- Concrete `(37, 6, 2, 1; K_{3,3}^*)`-EDF `({0, 1}, {2, 3}, {4, 5}; {6, 12}, {18, 24}, {30, 36})`
in `ZMod 37`. -/
def zmod37BipartiteBlocks : Fin 6 → Finset (ZMod 37) :=
  ![{0, 1}, {2, 3}, {4, 5}, {6, 12}, {18, 24}, {30, 36}]

lemma zmod37BipartiteBlocks_def :
    zmod37BipartiteBlocks =
      ![({0, 1} : Finset (ZMod 37)), {2, 3}, {4, 5}, {6, 12}, {18, 24}, {30, 36}] := rfl

/-- `zmod37BipartiteBlocks` coincides with `orientedBipartiteZModBlocks 3 3 2`. -/
theorem zmod37BipartiteBlocks_eq :
    zmod37BipartiteBlocks = orientedBipartiteZModBlocks 3 3 2 := by
  funext i; revert i; decide

/-- `zmod37BipartiteBlocks` forms a `(37, 6, 2, 1; K_{3,3}^*)`-EDF in `ZMod 37`. -/
theorem isDigraphEDF_zmod37BipartiteBlocks :
    IsDigraphEDF 37 6 2 1 (orientedCompleteBipartiteDigraph 3 3) zmod37BipartiteBlocks := by
  rw [zmod37BipartiteBlocks_eq]
  exact isDigraphEDF_orientedBipartiteZModBlocks (a := 3) (b := 3) (l := 2)
    (by decide) (by decide) (by decide)

end OrientedConstructions

/-! ### 2. Quadratic-Residue Two-Set `SEDF`s for `q ≡ 1 (mod 4)` and `ZMod 13` Example -/

section QuadraticResidueSEDF

/-- In any finite field `F` of order `q` with `q ≡ 1 (mod 4)` and primitive element `α : Fˣ`, the
two cyclotomic classes `(C_0^2, C_1^2)` of order `2` form a
`(q, 2, (q - 1) / 2, (q - 1) / 4)`-strong external difference family. -/
theorem isSEDF_cyclotomicBlocks_two_of_mod_four_eq_one {F : Type*} [Field F] [Fintype F]
    {q : ℕ} {α : Fˣ} (hq_card : Fintype.card F = q) (hmod : q % 4 = 1)
    (hα : IsPrimitiveElement α) :
    IsSEDF q 2 ((q - 1) / 2) ((q - 1) / 4) (cyclotomicBlocks 2 ((q - 1) / 2) α) := by
  classical
  have hq_gt : 1 < q := hq_card ▸ Fintype.one_lt_card
  have hq : q = 2 * ((q - 1) / 2) + 1 := by omega
  have hq' : Fintype.card F = 2 * ((q - 1) / 2) + 1 := hq_card.trans hq
  have hf_eq : (q - 1) / 2 = 2 * ((q - 1) / 4) := by omega
  rcases isCEDF_iff.mp (isCEDF_cyclotomicBlocks hq_card hq (by decide : 1 < 2) hα) with
    ⟨_, _, _, _, hl, hdisj, hsum⟩
  have hneg := neg_one_mem_cyclotomicClass_zero hq_card hq hα (Or.inr ⟨⟨1, rfl⟩, hmod⟩)
  have hcomm : addDiffMultiset (cyclotomicBlocks 2 ((q - 1) / 2) α 0)
      (cyclotomicBlocks 2 ((q - 1) / 2) α 1) =
      addDiffMultiset (cyclotomicBlocks 2 ((q - 1) / 2) α 1)
        (cyclotomicBlocks 2 ((q - 1) / 2) α 0) :=
    addDiffMultiset_comm_of_isNegClosed
      (isNegClosed_cyclotomicClass_of_neg_one_mem hq' hα hneg 0)
      (isNegClosed_cyclotomicClass_of_neg_one_mem hq' hα hneg 1)
  have hs0 : finShift 1 (0 : Fin 2) = 1 := by decide
  have hs1 : finShift 1 (1 : Fin 2) = 0 := by decide
  rw [Fin.sum_univ_two, hs0, hs1, ← hcomm, ← two_smul ℕ] at hsum
  conv_rhs at hsum => rw [hf_eq, mul_smul]
  have h01 : addDiffMultiset (cyclotomicBlocks 2 ((q - 1) / 2) α 0)
      (cyclotomicBlocks 2 ((q - 1) / 2) α 1) = ((q - 1) / 4) • nonZeroMultiset F := by
    ext g
    have hcnt := congrArg (fun M : Multiset F ↦ M.count g) hsum
    simp only [Multiset.count_nsmul] at hcnt ⊢; omega
  rw [isSEDF_iff]
  refine ⟨by decide, hq_card, hl, hdisj, fun i ↦ ?_⟩
  fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
  · have he0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    rw [he0, Finset.sum_singleton]; exact h01
  · have he1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    rw [he1, Finset.sum_singleton, ← hcomm]; exact h01

/-- The two-block family `(quadraticResidues F, quadraticNonResidues F)` of nonzero squares and
nonsquares in a finite field `F`. -/
def quadraticResiduesBlocks (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    Fin 2 → Finset F :=
  ![FiniteField.quadraticResidues F, FiniteField.quadraticNonResidues F]

lemma quadraticResiduesBlocks_def (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    quadraticResiduesBlocks F =
      ![FiniteField.quadraticResidues F, FiniteField.quadraticNonResidues F] := rfl

@[simp] lemma quadraticResiduesBlocks_zero (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    quadraticResiduesBlocks F 0 = FiniteField.quadraticResidues F := rfl

@[simp] lemma quadraticResiduesBlocks_one (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    quadraticResiduesBlocks F 1 = FiniteField.quadraticNonResidues F := rfl

/-- In a finite field `F` of odd order `|F| = 2 * m + 1`, the cyclotomic blocks `(C_0^2, C_1^2)` of
order `2` equal `quadraticResiduesBlocks F` for every primitive element `α : Fˣ`. -/
theorem cyclotomicBlocks_two_eq_quadraticResiduesBlocks {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {m : ℕ} {α : Fˣ} (hq : Fintype.card F = 2 * m + 1)
    (hα : IsPrimitiveElement α) :
    cyclotomicBlocks 2 m α = quadraticResiduesBlocks F := by
  have h0 : cyclotomicBlocks 2 m α 0 = FiniteField.quadraticResidues F := by
    rw [cyclotomicBlocks_apply]; exact cyclotomicClass_two_zero_eq_quadraticResidues hq hα
  have hunion_cyc : cyclotomicBlocks 2 m α 0 ∪ cyclotomicBlocks 2 m α 1 =
      (Finset.univ : Finset F).erase 0 := by
    have hbi := biUnion_cyclotomicBlocks hq hα
    have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    rwa [huniv, Finset.biUnion_insert, Finset.singleton_biUnion] at hbi
  have hdisj_cyc : Disjoint (cyclotomicBlocks 2 m α 0) (cyclotomicBlocks 2 m α 1) :=
    pairwise_disjoint_cyclotomicBlocks hq hα (by decide)
  funext i; fin_cases i
  · exact h0
  · simp only [Fin.mk_one, Fin.isValue, quadraticResiduesBlocks_one]; ext x
    have hmem_u : x ∈ cyclotomicBlocks 2 m α 0 ∪ cyclotomicBlocks 2 m α 1 ↔
        x ∈ FiniteField.quadraticResidues F ∪ FiniteField.quadraticNonResidues F := by
      rw [hunion_cyc, FiniteField.union_quadraticResidues_quadraticNonResidues]
    rw [Finset.mem_union, Finset.mem_union, h0] at hmem_u
    have hn_cyc : x ∈ cyclotomicBlocks 2 m α 1 → x ∉ FiniteField.quadraticResidues F :=
      fun hx ↦ h0 ▸ Finset.disjoint_right.mp hdisj_cyc hx
    have hn_qr : x ∈ FiniteField.quadraticNonResidues F → x ∉ FiniteField.quadraticResidues F :=
      fun hx ↦
        Finset.disjoint_right.mp FiniteField.disjoint_quadraticResidues_quadraticNonResidues hx
    tauto

/-- In any finite field `F` of order `q` with `q ≡ 1 (mod 4)`, the nonzero squares and nonsquares
`quadraticResiduesBlocks F` form a `(q, 2, (q - 1) / 2, (q - 1) / 4)`-SEDF. -/
theorem isSEDF_quadraticResiduesBlocks_of_mod_four_eq_one {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {q : ℕ} (hq_card : Fintype.card F = q) (hmod : q % 4 = 1) :
    IsSEDF q 2 ((q - 1) / 2) ((q - 1) / 4) (quadraticResiduesBlocks F) := by
  have hq_gt : 1 < q := hq_card ▸ Fintype.one_lt_card
  have hq' : Fintype.card F = 2 * ((q - 1) / 2) + 1 := by omega
  obtain ⟨α, hα⟩ := exists_isPrimitiveElement F
  rw [← cyclotomicBlocks_two_eq_quadraticResiduesBlocks hq' hα]
  exact isSEDF_cyclotomicBlocks_two_of_mod_four_eq_one hq_card hmod hα

/-- The two `6`-subsets `{1, 3, 4, 9, 10, 12}` (nonzero squares) and `{2, 5, 6, 7, 8, 11}`
(nonsquares) in `ZMod 13`. -/
def zmod13SEDFBlocks : Fin 2 → Finset (ZMod 13) :=
  ![{1, 3, 4, 9, 10, 12}, {2, 5, 6, 7, 8, 11}]

lemma zmod13SEDFBlocks_def :
    zmod13SEDFBlocks =
      ![({1, 3, 4, 9, 10, 12} : Finset (ZMod 13)), {2, 5, 6, 7, 8, 11}] := rfl

/-- `zmod13SEDFBlocks` agrees with `quadraticResiduesBlocks (ZMod 13)`. -/
theorem zmod13SEDFBlocks_eq_quadraticResiduesBlocks :
    zmod13SEDFBlocks = quadraticResiduesBlocks (ZMod 13) := by
  have hcard : Fintype.card (ZMod 13) = 2 * 6 + 1 := ZMod.card 13
  rw [← cyclotomicBlocks_two_eq_quadraticResiduesBlocks hcard isPrimitiveElement_primElemZMod13]
  funext i; rw [cyclotomicBlocks_apply, cyclotomicClass_def]; revert i; decide

/-- `zmod13SEDFBlocks` forms a `(13, 2, 6, 3)`-SEDF in `ZMod 13`. -/
theorem isSEDF_zmod13SEDFBlocks : IsSEDF 13 2 6 3 zmod13SEDFBlocks := by
  rw [zmod13SEDFBlocks_eq_quadraticResiduesBlocks]
  exact isSEDF_quadraticResiduesBlocks_of_mod_four_eq_one (ZMod.card 13) (by decide)

/-- The six `2`-subsets `({1, 3}, {4, 9}, {10, 12}; {2, 5}, {6, 7}, {8, 11})` in `ZMod 13`
obtained by partitioning `zmod13SEDFBlocks`. -/
def zmod13BipartiteBlocks : Fin 6 → Finset (ZMod 13) :=
  ![{1, 3}, {4, 9}, {10, 12}, {2, 5}, {6, 7}, {8, 11}]

lemma zmod13BipartiteBlocks_def :
    zmod13BipartiteBlocks =
      ![({1, 3} : Finset (ZMod 13)), {4, 9}, {10, 12}, {2, 5}, {6, 7}, {8, 11}] := rfl

/-- `zmod13BipartiteBlocks` forms a `(13, 6, 2, 3; K_{3,3}^*)`-EDF in `ZMod 13`. -/
theorem isDigraphEDF_zmod13BipartiteBlocks :
    IsDigraphEDF 13 6 2 3 (orientedCompleteBipartiteDigraph 3 3) zmod13BipartiteBlocks := by
  have hX : IsGSEDF 13 2 ![2 * 3, 2 * 3] ![3, 3] zmod13SEDFBlocks := by
    have hk : (fun _ : Fin 2 ↦ 6) = ![2 * 3, 2 * 3] := by decide
    have hlam : (fun _ : Fin 2 ↦ 3) = ![3, 3] := by decide
    rw [← hk, ← hlam, ← isSEDF_iff_isGSEDF_const]; exact isSEDF_zmod13SEDFBlocks
  let B₁ : Fin 3 → Finset (ZMod 13) := ![{1, 3}, {4, 9}, {10, 12}]
  let B₂ : Fin 3 → Finset (ZMod 13) := ![{2, 5}, {6, 7}, {8, 11}]
  have heq : zmod13BipartiteBlocks = bipartiteBlocks B₁ B₂ := by funext i; revert i; decide
  rw [heq]
  exact isDigraphEDF_orientedCompleteBipartite_of_isGSEDF hX (by decide)
    (fun i j hij ↦ by revert i j hij; decide) (by decide) (by decide)
    (fun i j hij ↦ by revert i j hij; decide) (by decide)

end QuadraticResidueSEDF

/-! ### 3. Undirected `K_{a,b}` Construction in `ZMod (2 l^2 ab + 1)` and Counterexamples -/

section UndirectedConstructions

/-- For `0 < a`, `0 < b`, and `0 < l`, no family in `ZMod (l ^ 2 * a * b + 1)` can be a
`(2 * l ^ 2 * a * b + 1, a + b, l, 1; K_{a,b})`-EDF because
`|ZMod (l^2 ab + 1)| = l^2 ab + 1 ≠ 2 l^2 ab + 1`. -/
theorem not_isDigraphEDF_completeBipartite_small_zmod {a b l : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hl : 0 < l)
    (A : Fin (a + b) → Finset (ZMod (l ^ 2 * a * b + 1))) :
    ¬ IsDigraphEDF (2 * l ^ 2 * a * b + 1) (a + b) l 1 (completeBipartiteDigraph a b) A := by
  intro h
  have hcard := h.1; rw [ZMod.card] at hcard
  have hpos : 0 < l ^ 2 * a * b := Nat.mul_pos (Nat.mul_pos (pow_pos hl 2) ha) hb
  have hdbl : 2 * l ^ 2 * a * b = 2 * (l ^ 2 * a * b) := by ring
  omega

/-- For `0 < a`, `0 < b`, and `0 < l`, no family in `ZMod (l ^ 2 * a * b + 1)` can be an
`(l ^ 2 * a * b + 1, a + b, l, 1; K_{a,b})`-EDF because the `2 * a * b` directed arcs of `K_{a,b}`
produce `2 * l ^ 2 * a * b ≠ l ^ 2 * a * b` differences. -/
theorem not_isDigraphEDF_completeBipartite_same_zmod {a b l : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hl : 0 < l)
    (A : Fin (a + b) → Finset (ZMod (l ^ 2 * a * b + 1))) :
    ¬ IsDigraphEDF (l ^ 2 * a * b + 1) (a + b) l 1 (completeBipartiteDigraph a b) A := by
  intro h
  obtain ⟨X, hX⟩ := isDigraphEDF_completeBipartite_iff_exists_isGEDF.mp ⟨A, h⟩
  rcases isGEDF_iff.mp hX with ⟨_, _, hk, _, hsum⟩
  have h0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have h1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  rw [Fin.sum_univ_two, h0, h1, Finset.sum_singleton, Finset.sum_singleton, one_smul] at hsum
  have hc := congrArg Multiset.card hsum
  rw [Multiset.card_add, card_addDiffMultiset, card_addDiffMultiset, hk 0, hk 1,
    card_nonZeroMultiset, ZMod.card] at hc
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.add_sub_cancel] at hc
  have hpos : 0 < l ^ 2 * a * b := Nat.mul_pos (Nat.mul_pos (pow_pos hl 2) ha) hb
  have hlhs : l * a * (l * b) + l * b * (l * a) = 2 * (l ^ 2 * a * b) := by ring
  omega

private lemma isGEDF_range_and_multiples_double_zmod {n k₁ k₂ : ℕ} [NeZero n]
    (hn : n = 2 * (k₁ * k₂) + 1) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    IsGEDF n 2 ![k₁, k₂] 1
      ![(Finset.range k₁).image (Nat.cast : ℕ → ZMod n),
        (Finset.Icc 1 k₂).image fun j ↦ ((k₁ * j : ℕ) : ZMod n)] := by
  let M := k₁ * k₂
  have hlt : k₁ * k₂ < n := by omega
  obtain ⟨hc₀, hc₁, hdisj⟩ := card_and_disjoint_range_multiples_zmod hk₁ hk₂ hlt
  let I₁ : Finset (ZMod n) := (Finset.Icc 1 M).image Nat.cast
  let I₂ : Finset (ZMod n) := (Finset.Icc (M + 1) (2 * M)).image Nat.cast
  have hI₁_card : #I₁ = M := by rw [card_image_natCast_Icc hlt, Nat.add_sub_cancel]
  have hI₂_card : #I₂ = M := by rw [card_image_natCast_Icc (by omega)]; omega
  have hfwd : addDiffMultiset ((Finset.Icc 1 k₂).image fun j ↦ ((k₁ * j : ℕ) : ZMod n))
      ((Finset.range k₁).image (Nat.cast : ℕ → ZMod n)) = I₁.val :=
    addDiffMultiset_multiples_range_zmod hk₁ hk₂ hlt
  have hrev : addDiffMultiset ((Finset.range k₁).image (Nat.cast : ℕ → ZMod n))
      ((Finset.Icc 1 k₂).image fun j ↦ ((k₁ * j : ℕ) : ZMod n)) = I₂.val := by
    rw [← addDiffMultiset_map_neg, hfwd]
    refine multiset_eq_of_le_of_card_le ?_ (by simp [hI₁_card, hI₂_card])
    rw [Multiset.le_iff_count]; intro y; rw [Multiset.count_eq_of_nodup I₂.nodup]
    split_ifs with hy
    · rw [Multiset.one_le_count_iff_mem, Multiset.mem_map]
      rcases Finset.mem_image.mp (Finset.mem_val.mp hy) with ⟨t, ht, rfl⟩
      rw [Finset.mem_Icc] at ht
      refine ⟨((2 * M + 1 - t : ℕ) : ZMod n), Finset.mem_val.mpr
        (Finset.mem_image.mpr ⟨2 * M + 1 - t, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩),
        neg_eq_iff_add_eq_zero.mpr ?_⟩
      rw [← Nat.cast_add, show 2 * M + 1 - t + t = n by omega, ZMod.natCast_self]
    · exact Nat.zero_le _
  have hI_disj : Disjoint I₁ I₂ := by
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    rcases Finset.mem_image.mp hx₁ with ⟨d₁, hd₁, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨d₂, hd₂, heq⟩
    rw [Finset.mem_Icc] at hd₁ hd₂
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv; omega
  have hI_union : I₁ ∪ I₂ = (Finset.univ : Finset (ZMod n)).erase 0 := by
    rw [← image_Icc_eq_univ_erase_zero_zmod hn, ← Finset.image_union]
    congr 1; ext d; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  rw [isGEDF_iff]
  refine ⟨by decide, ZMod.card n, fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩
  · fin_cases i; exacts [hc₀, hc₁]
  · fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, hdisj, hdisj.symm, absurd rfl hij]
  · have h0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    have h1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    rw [Fin.sum_univ_two, h0, h1, Finset.sum_singleton, Finset.sum_singleton]
    dsimp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hrev, hfwd, add_comm, ← Finset.disjUnion_val _ _ hI_disj, Finset.disjUnion_eq_union,
      hI_union, one_smul, nonZeroMultiset_def]

/-- Undirected complete-bipartite `(2 l^2 ab + 1, a + b, l, 1; K_{a,b})`-EDF family in
`ZMod (2 * l ^ 2 * a * b + 1)` using the integer blocks `{l * i + r}` and
`{l * a * (l * j + r + 1)}`. -/
def undirectedBipartiteZModBlocks (a b l : ℕ) :
    Fin (a + b) → Finset (ZMod (2 * l ^ 2 * a * b + 1)) :=
  bipartiteBlocks
    (fun i ↦ (Finset.range l).image fun r ↦ ((l * i.val + r : ℕ) : ZMod (2 * l ^ 2 * a * b + 1)))
    (fun j ↦ (Finset.range l).image
      fun r ↦ ((l * a * (l * j.val + r + 1) : ℕ) : ZMod (2 * l ^ 2 * a * b + 1)))

lemma undirectedBipartiteZModBlocks_def (a b l : ℕ) :
    undirectedBipartiteZModBlocks a b l =
      bipartiteBlocks
        (fun i ↦ (Finset.range l).image
          fun r ↦ ((l * i.val + r : ℕ) : ZMod (2 * l ^ 2 * a * b + 1)))
        (fun j ↦ (Finset.range l).image
          fun r ↦ ((l * a * (l * j.val + r + 1) : ℕ) : ZMod (2 * l ^ 2 * a * b + 1))) := rfl

/-- For all `0 < a`, `0 < b`, and `0 < l`, `undirectedBipartiteZModBlocks a b l` forms a
`(2 l^2 ab + 1, a + b, l, 1; K_{a,b})`-EDF in `ZMod (2 * l ^ 2 * a * b + 1)`. -/
theorem isDigraphEDF_undirectedBipartiteZModBlocks {a b l : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hl : 0 < l) :
    IsDigraphEDF (2 * l ^ 2 * a * b + 1) (a + b) l 1 (completeBipartiteDigraph a b)
      (undirectedBipartiteZModBlocks a b l) := by
  have hlt : l ^ 2 * a * b < 2 * l ^ 2 * a * b + 1 := by
    have hdbl : 2 * l ^ 2 * a * b = 2 * (l ^ 2 * a * b) := by ring
    omega
  obtain ⟨hB₁_card, hB₁_disj, hB₁_uni⟩ :=
    leftBipartiteZModBlocks_partition (n := 2 * l ^ 2 * a * b + 1) (a := a) hb hl hlt
  obtain ⟨hB₂_card, hB₂_disj, hB₂_uni⟩ :=
    rightBipartiteZModBlocks_partition (n := 2 * l ^ 2 * a * b + 1) (b := b) ha hl hlt
  exact isDigraphEDF_completeBipartite_of_isGEDF
    (isGEDF_range_and_multiples_double_zmod (by ring) (Nat.mul_pos hl ha) (Nat.mul_pos hl hb))
    hB₁_card hB₁_disj hB₁_uni hB₂_card hB₂_disj hB₂_uni

/-- Existence of a `(2 l^2 ab + 1, a + b, l, 1; K_{a,b})`-EDF in `ZMod (2 * l ^ 2 * a * b + 1)`
for all `0 < a`, `0 < b`, and `0 < l`. -/
theorem exists_isDigraphEDF_completeBipartite_zmod {a b l : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hl : 0 < l) :
    ∃ A : Fin (a + b) → Finset (ZMod (2 * l ^ 2 * a * b + 1)),
      IsDigraphEDF (2 * l ^ 2 * a * b + 1) (a + b) l 1 (completeBipartiteDigraph a b) A :=
  ⟨undirectedBipartiteZModBlocks a b l, isDigraphEDF_undirectedBipartiteZModBlocks ha hb hl⟩

/-- For `0 < a`, `0 < b`, `0 < l`, and every `lam : ℕ`, `undirectedBipartiteZModBlocks a b l` is
not an oriented `(2 l^2 ab + 1, a + b, l, lam; K_{a,b}^*)`-EDF in `ZMod (2 * l ^ 2 * a * b + 1)`.
-/
theorem not_isDigraphEDF_oriented_undirectedBipartiteZModBlocks {a b l : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hl : 0 < l) (lam : ℕ) :
    ¬ IsDigraphEDF (2 * l ^ 2 * a * b + 1) (a + b) l lam
        (orientedCompleteBipartiteDigraph a b) (undirectedBipartiteZModBlocks a b l) := by
  intro h
  obtain ⟨X, hX⟩ := isDigraphEDF_orientedCompleteBipartite_iff_exists_isGSEDF.mp ⟨_, h⟩
  rcases isGSEDF_iff.mp hX with ⟨_, _, hk, _, hgse⟩
  have h1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  have h01 := hgse 1; rw [h1, Finset.sum_singleton] at h01
  have hc := congrArg Multiset.card h01
  rw [card_addDiffMultiset, hk 1, hk 0, Multiset.card_nsmul, card_nonZeroMultiset,
    ZMod.card] at hc
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.add_sub_cancel] at hc
  have hpos : 0 < l ^ 2 * a * b := Nat.mul_pos (Nat.mul_pos (pow_pos hl 2) ha) hb
  have hlhs : l * b * (l * a) = 1 * (l ^ 2 * a * b) := by ring
  have hrhs : lam * (2 * l ^ 2 * a * b) = (2 * lam) * (l ^ 2 * a * b) := by ring
  rw [hlhs, hrhs] at hc
  have htwo : 1 = 2 * lam := Nat.eq_of_mul_eq_mul_right hpos hc
  omega

end UndirectedConstructions

end Papers.arxiv_2504_20959
