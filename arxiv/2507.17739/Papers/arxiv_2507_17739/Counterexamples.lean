module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenchong Chen, Mingyuan Rong, Zixiang Xu,
   "Optimal stability results on color-biased Hamilton cycles", arXiv:2507.17739 (v2),
   https://arxiv.org/abs/2507.17739. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_17739.Defs
public import Papers.arxiv_2507_17739.ExtremalConstructions
public import Papers.arxiv_2507_17739.LocalStructure
public import Papers.arxiv_2507_17739.Witnesses

import PaperLib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Source-Discrepancy Counterexamples on Genuine Graph Carriers

This module formalizes compiling counterexamples on genuine `SimpleGraph (Fin n)` carriers
satisfying all standing hypotheses of `arXiv:2507.17739v2` for arbitrarily large `n`:

1. **Proposition 2.3 (`\label{local'}`, line 455)**: without `k ≠ ℓ` in branch (2), mutual
   exclusivity fails (`errata_prop_local_not_unique` via `B(1, 1) ⊆ C(1)`).
2. **Proposition 2.4 (`\label{main-structure}`, lines 487 and 496)**: the literal `B(k, ℓ)` union
   inverts the color arguments of `typeB` (`errata_prop_main_structure_swapped_typeB`).
3. **Theorem 1.3 (`\label{thm:3-colorable}`, lines 246–266)**: without a large-`n` bound relative
   to `s = 900 m`, mutual exclusivity fails for `n = 600 m`
   (`errata_thm_three_colorable_both_hold`).
4. **Section 2.4 proof inequality (lines 555–558)**: on the shifted balanced tripartite graph
   `shiftedTripartiteGraph q m` (`n = 64800 * q * m`, `m ≥ 3`), every Hamilton cycle has
   `colorBias = 2 < m`, `minDegree = n / 2 + 54 m`, and `V₀ = ∅` (zero bad bowties), yet
   `2(|A(1,2,3)| - 2|V₀|) = 2n/3 + 2 > 2n/3 - 1 = n - |A(1,2,3)| - |V₀|`
   (`errata_sec24_cross_edge_bound`).
5. **Section 1 `r = 2` error-term minimum degree (line 275)**: `minDegree_errorOptimalityGraph`
   is `(n + t) / 2 - 1` rather than `(n + t) / 2` (`errata_error_optimality_minDegree_lt`).

## Main declarations

- `Papers.arxiv_2507_17739.errata_prop_local_not_unique`,
  `Papers.arxiv_2507_17739.errata_prop_main_structure_swapped_typeB`,
  `Papers.arxiv_2507_17739.errata_thm_three_colorable_both_hold`,
  `Papers.arxiv_2507_17739.shiftedPartIdx`,
  `Papers.arxiv_2507_17739.shiftedTripartiteGraph`,
  `Papers.arxiv_2507_17739.shiftedTripartiteColoring`,
  `Papers.arxiv_2507_17739.errata_sec24_cross_edge_bound`,
  `Papers.arxiv_2507_17739.errata_error_optimality_minDegree_lt`.

## Source correspondence

Corresponds to `arxiv_V2.tex`, Section 1 (lines 246–266, 275),
Section 2.3 (lines 451–458, 482–499), and Section 2.4 (lines 551–562).

## Formalization Notes

Provides the compiling Lean counterexamples cited in `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2507_17739

open Finset Function

private def finIcoC (n a b : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun x : Fin n ↦ a ≤ x.val ∧ x.val < b

private lemma mem_finIcoC {n a b : ℕ} {x : Fin n} :
    x ∈ finIcoC n a b ↔ a ≤ x.val ∧ x.val < b := by simp [finIcoC]

private lemma card_finIcoC {n a b : ℕ} (hb : b ≤ n) : #(finIcoC n a b) = b - a := by
  rw [← Finset.card_range (b - a)]; symm
  refine Finset.card_bij (fun (k : ℕ) (hk : k ∈ Finset.range (b - a)) ↦
      (⟨a + k, by rw [Finset.mem_range] at hk; omega⟩ : Fin n))
    (fun k hk ↦ by
      rw [Finset.mem_range] at hk; exact mem_finIcoC.mpr ⟨by dsimp; omega, by dsimp; omega⟩)
    (fun k₁ _ k₂ _ heq ↦ by have := congrArg Fin.val heq; dsimp at this; omega) (fun x hx ↦ ?_)
  rw [mem_finIcoC] at hx
  exact ⟨x.val - a, Finset.mem_range.mpr (by omega), Fin.ext (by dsimp; omega)⟩

private lemma ncard_set_IcoC_fin {n a b : ℕ} (hb : b ≤ n) :
    {x : Fin n | a ≤ x.val ∧ x.val < b}.ncard = b - a := by
  rw [show {x : Fin n | a ≤ x.val ∧ x.val < b} = (finIcoC n a b : Set (Fin n)) by
      ext x; simp [finIcoC], Set.ncard_coe_finset, card_finIcoC hb]

/-! ### 1. Discrepancies in Section 2.3 and Theorem 1.3 -/

private lemma not_isBad_induce_prunedGeneral {q m : ℕ} (U : Set (Fin (400 * q * m)))
    (B : Bowtie ((prunedGeneralGraph q m).induce U)) :
    ¬ B.IsBad (inducedColoring (prunedGeneralColoring q m) U) := by
  have hind : ∀ {u w : U} (h : ((prunedGeneralGraph q m).induce U).Adj u w) (c : Fin 2),
      colorInd (inducedColoring (prunedGeneralColoring q m) U) c u w h =
        colorInd (prunedGeneralColoring q m) c u.1 w.1 h := fun {u w} h c ↦ by
    by_cases hk : (prunedGeneralColoring q m).get u.1 w.1 h = c
    · rw [colorInd_eq_one_of_eq ((inducedColoring_get _ _ _ _ _).trans hk),
        colorInd_eq_one_of_eq hk]
    · rw [colorInd_eq_zero_of_ne (fun h' ↦ hk ((inducedColoring_get _ _ _ _ _).symm.trans h')),
        colorInd_eq_zero_of_ne hk]
  rintro ⟨c, hc⟩
  refine not_isBad_prunedGeneralColoring q m
    { v₁ := B.v₁.1, v₂ := B.v₂.1, v₃ := B.v₃.1, v₄ := B.v₄.1, v₅ := B.v₅.1
      nodup := by simpa using B.nodup.map Subtype.val_injective
      adj₁₂ := B.adj₁₂, adj₁₃ := B.adj₁₃, adj₁₄ := B.adj₁₄
      adj₁₅ := B.adj₁₅, adj₂₃ := B.adj₂₃, adj₄₅ := B.adj₄₅ } ⟨c, ?_⟩
  rwa [Bowtie.isColorBad_iff, Bowtie.colorCount_def, ← hind B.adj₁₂, ← hind B.adj₁₃,
    ← hind B.adj₄₅, ← hind B.adj₁₄, ← hind B.adj₁₅, ← hind B.adj₂₃, ← Bowtie.colorCount_def]

private lemma ncard_prunedGeneralCore {q m : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) :
    {x : Fin (400 * q * m) | 100 * q * m + 20 * m + 1 ≤ x.val ∧
      x.val < (300 * q + 44) * m + 1}.ncard = (200 * q + 24) * m := by
  rw [ncard_set_IcoC_fin (by nlinarith),
    show (300 * q + 44) * m + 1 = (100 * q * m + 20 * m + 1) + (200 * q + 24) * m by ring]; omega

/-- **Erratum 1 counterexample (`r = 2`, arbitrarily large `n = 400 * q * m`).** For every `U`
deleting at most `20 m` vertices of `prunedGeneralGraph q m`, `G.induce U` has no bad bowties yet
contains a vertex belonging simultaneously to `typeB χ' 1 1` and `typeC χ' 1`. -/
theorem errata_prop_local_not_unique (q m : ℕ) (hq : 1 ≤ q) (hm : 1 ≤ m)
    (U : Set (Fin (400 * q * m))) (hU : (Set.univ \ U).ncard ≤ 10 * 2 * m) :
    let G := prunedGeneralGraph q m; let χ' := inducedColoring (prunedGeneralColoring q m) U
    (∀ B : Bowtie (G.induce U), ¬ B.IsBad χ') ∧
      ∃ v : U, v ∈ typeB χ' 1 1 ∧ v ∈ typeC χ' 1 := by
  refine ⟨not_isBad_induce_prunedGeneral U, ?_⟩
  let S : Set (Fin (400 * q * m)) := {x | 100 * q * m ≤ x.val ∧ x.val < 100 * q * m + 20 * m + 1}
  have hS_card : S.ncard = 20 * m + 1 := by rw [ncard_set_IcoC_fin (by nlinarith)]; omega
  have hCore_card := ncard_prunedGeneralCore hq hm
  obtain ⟨v₀, hv₀S, hv₀not⟩ :=
    Set.sdiff_nonempty_of_ncard_lt_ncard (t := S) (s := Set.univ \ U) (by omega)
  obtain ⟨y₀, hy₀C, hy₀not⟩ := Set.sdiff_nonempty_of_ncard_lt_ncard
    (t := {x : Fin (400 * q * m) | 100 * q * m + 20 * m + 1 ≤ x.val ∧
      x.val < (300 * q + 44) * m + 1}) (s := Set.univ \ U) (by nlinarith)
  let v : U := ⟨v₀, by by_contra h; exact hv₀not ⟨Set.mem_univ _, h⟩⟩
  let y : U := ⟨y₀, by by_contra h; exact hy₀not ⟨Set.mem_univ _, h⟩⟩
  have hvB : v ∈ typeB (inducedColoring (prunedGeneralColoring q m) U) 1 1 := by
    rw [mem_typeB_iff]
    have hvS' : 100 * q * m ≤ v₀.val ∧ v₀.val < 100 * q * m + 20 * m + 1 := hv₀S
    have hyC' : 100 * q * m + 20 * m + 1 ≤ y₀.val ∧ y₀.val < (300 * q + 44) * m + 1 := hy₀C
    have hvy : ((prunedGeneralGraph q m).induce U).Adj v y :=
      show (prunedGeneralGraph q m).Adj v₀ y₀ from
        ⟨fun heq ↦ by subst heq; omega, Or.inr (Or.inl ⟨hvS'.2, hyC'.1, hyC'.2⟩)⟩
    have hv_col : ∀ {u : U} (hvu : ((prunedGeneralGraph q m).induce U).Adj v u),
        (inducedColoring (prunedGeneralColoring q m) U).get v u hvu = 1 := fun {u} hvu ↦ by
      have hvuG : (prunedGeneralGraph q m).Adj v₀ u.1 := hvu
      change (prunedGeneralColoring q m).get v₀ u.1 hvuG = 1
      rw [prunedGeneralColoring_get]; have := hvuG.2
      simp [show ¬ (v₀.val < 100 * q * m ∨ u.1.val < 100 * q * m) by omega]
    refine ⟨?_, fun u w ⟨hvu, _⟩ ⟨hvw, _⟩ huw ↦ ?_⟩
    · ext c; simp only [mem_incidentColors_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨u, hvu, hc⟩ ↦ hc.symm.trans (hv_col hvu), fun hc ↦ ⟨y, hvy, hc ▸ hv_col hvy⟩⟩
    · have huwG : (prunedGeneralGraph q m).Adj u.1 w.1 := huw
      have hvuG : (prunedGeneralGraph q m).Adj v₀ u.1 := hvu
      have hvwG : (prunedGeneralGraph q m).Adj v₀ w.1 := hvw
      change (prunedGeneralColoring q m).get u.1 w.1 huwG = 1
      rw [prunedGeneralColoring_get]; have := hvuG.2; have := hvwG.2
      simp [show ¬ (u.1.val < 100 * q * m ∨ w.1.val < 100 * q * m) by omega]
  exact ⟨v, hvB, typeB_self_subset_typeC _ 1 hvB⟩

/-- **Erratum 2 counterexample (`r = 2`, arbitrarily large `n = 400 * q * m`).** The literal
swapped-index decomposition `(⋃_{ℓ ≠ k} typeB χ' k ℓ) ∪ typeC χ' k` fails for every `k : Fin 2`
and every `U` deleting at most `20 m` vertices of `prunedGeneralGraph q m`. -/
theorem errata_prop_main_structure_swapped_typeB (q m : ℕ) (hq : 1 ≤ q) (hm : 1 ≤ m)
    (U : Set (Fin (400 * q * m))) (hU : (Set.univ \ U).ncard ≤ 10 * 2 * m) :
    let χ' := inducedColoring (prunedGeneralColoring q m) U
    ¬ ∃ k : Fin 2, (Set.univ : Set U) =
      (⋃ (ℓ : Fin 2) (_ : ℓ ≠ k), typeB χ' k ℓ) ∪ typeC χ' k := by
  dsimp only; let χ' := inducedColoring (prunedGeneralColoring q m) U
  let V₁ : Set (Fin (400 * q * m)) := {x | 0 ≤ x.val ∧ x.val < 100 * q * m}
  let Core : Set (Fin (400 * q * m)) :=
    {x | 100 * q * m + 20 * m + 1 ≤ x.val ∧ x.val < (300 * q + 44) * m + 1}
  have hV₁_card : V₁.ncard = 100 * q * m := by rw [ncard_set_IcoC_fin (by nlinarith), Nat.sub_zero]
  have hCore_card : Core.ncard = (200 * q + 24) * m := ncard_prunedGeneralCore hq hm
  obtain ⟨x₁, hx₁V₁, hx₁not⟩ :=
    Set.sdiff_nonempty_of_ncard_lt_ncard (t := V₁) (s := Set.univ \ U) (by nlinarith)
  obtain ⟨y₁, hy₁C, hy₁not⟩ :=
    Set.sdiff_nonempty_of_ncard_lt_ncard (t := Core) (s := Set.univ \ U) (by nlinarith)
  have hins_le := (Set.ncard_insert_le y₁ (Set.univ \ U)).trans (show _ ≤ 20 * m + 1 by omega)
  obtain ⟨y₂, hy₂C, hy₂not⟩ :=
    Set.sdiff_nonempty_of_ncard_lt_ncard (t := Core) (s := insert y₁ (Set.univ \ U)) (by nlinarith)
  have hy₂ne : y₂ ≠ y₁ := by rintro rfl; exact hy₂not (Set.mem_insert y₂ _)
  let u₁ : U := ⟨x₁, by by_contra h; exact hx₁not ⟨Set.mem_univ _, h⟩⟩
  let w₁ : U := ⟨y₁, by by_contra h; exact hy₁not ⟨Set.mem_univ _, h⟩⟩
  let w₂ : U := ⟨y₂, by by_contra h; exact hy₂not (Set.mem_insert_of_mem y₁ ⟨Set.mem_univ _, h⟩)⟩
  have hx₁' : x₁.val < 100 * q * m := hx₁V₁.2
  have hy₁' : 100 * q * m + 20 * m + 1 ≤ y₁.val ∧ y₁.val < (300 * q + 44) * m + 1 := hy₁C
  have hy₂' : 100 * q * m + 20 * m + 1 ≤ y₂.val ∧ y₂.val < (300 * q + 44) * m + 1 := hy₂C
  have hu₁w₁G : (prunedGeneralGraph q m).Adj x₁ y₁ :=
    ⟨fun heq ↦ by subst heq; omega, Or.inr (Or.inl ⟨by omega, hy₁'.1, hy₁'.2⟩)⟩
  have hu₁w₂G : (prunedGeneralGraph q m).Adj x₁ y₂ :=
    ⟨fun heq ↦ by subst heq; omega, Or.inr (Or.inl ⟨by omega, hy₂'.1, hy₂'.2⟩)⟩
  have hw₁w₂G : (prunedGeneralGraph q m).Adj y₁ y₂ := ⟨hy₂ne.symm, Or.inl ⟨hy₁'.1, hy₂'.1⟩⟩
  have hu₁w₁ : ((prunedGeneralGraph q m).induce U).Adj u₁ w₁ := hu₁w₁G
  have hu₁w₂ : ((prunedGeneralGraph q m).induce U).Adj u₁ w₂ := hu₁w₂G
  have hw₁w₂ : ((prunedGeneralGraph q m).induce U).Adj w₁ w₂ := hw₁w₂G
  have hcol_u₁w₁ : χ'.get u₁ w₁ hu₁w₁ = 0 := by
    change (prunedGeneralColoring q m).get x₁ y₁ hu₁w₁G = 0
    rw [prunedGeneralColoring_get]; simp [hx₁']
  have hcol_u₁w₂ : χ'.get u₁ w₂ hu₁w₂ = 0 := by
    change (prunedGeneralColoring q m).get x₁ y₂ hu₁w₂G = 0
    rw [prunedGeneralColoring_get]; simp [hx₁']
  have hcol_w₁w₂ : χ'.get w₁ w₂ hw₁w₂ = 1 := by
    change (prunedGeneralColoring q m).get y₁ y₂ hw₁w₂G = 1; rw [prunedGeneralColoring_get]
    simp [show ¬ (y₁.val < 100 * q * m ∨ y₂.val < 100 * q * m) by omega]
  rintro ⟨k, hcov⟩; rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl
  · rcases (hcov ▸ Set.mem_univ w₁) with hB | hC
    · rcases Set.mem_iUnion₂.mp hB with ⟨_, _, hwB⟩
      have h1 : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) :=
        (mem_typeB_iff.mp hwB).1 ▸ ⟨w₂, hw₁w₂, hcol_w₁w₂⟩
      simp at h1
    · have hbad := (mem_typeC_iff.mp hC).2.2 1 ⟨⟨w₂, hw₁w₂, hcol_w₁w₂⟩, by simp⟩
        ⟨hu₁w₁.symm, (χ'.get_comm _ _ _).trans hcol_u₁w₁⟩ ⟨hw₁w₂, hcol_w₁w₂⟩ hu₁w₂
      exact absurd (hcol_u₁w₂.symm.trans hbad) (by decide)
  · rcases (hcov ▸ Set.mem_univ u₁) with hB | hC
    · rcases Set.mem_iUnion₂.mp hB with ⟨_, _, huB⟩
      have h0 : (0 : Fin 2) ∈ ({1} : Set (Fin 2)) :=
        (mem_typeB_iff.mp huB).1 ▸ ⟨w₁, hu₁w₁, hcol_u₁w₁⟩
      simp at h0
    · exact (mem_typeC_iff.mp hC).2.1
        ⟨hu₁w₁, by rw [hcol_u₁w₁]; decide⟩ ⟨hu₁w₂, by rw [hcol_u₁w₂]; decide⟩ hw₁w₂.ne hw₁w₂

/-- **Erratum 3 counterexample (`r = 3`, arbitrarily large `n = 600 * m`).** When `n < 2 s`
(`n = 600 m`, `s = 900 m`), the literal hypotheses of Theorem 1.3 hold while both
`HasSymmetricTripartiteStability` and `HasDominantColorStability` hold simultaneously. -/
theorem errata_thm_three_colorable_both_hold (m : ℕ) (hm : 1 ≤ m) :
    let n := 600 * m; let G := prunedDominantThreeGraph n (100 * m) (54 * m)
    let χ := prunedDominantThreeColoring n (100 * m) (54 * m)
    6 ∣ n ∧ (m : ℝ) < (2 : ℝ) ^ (-6 : ℤ) * (3 : ℝ) ^ 2 * (n : ℝ) ∧
      (G.minDegree : ℝ) = (n : ℝ) / 2 + 6 * (3 : ℝ) ^ 2 * (m : ℝ) ∧
      G.IsHamiltonian ∧ (∀ H : G.Subgraph, IsHamiltonCycle G H → colorBias χ H < (m : ℝ)) ∧
      HasSymmetricTripartiteStability G χ (900 * m) ∧
      HasDominantColorStability G χ (900 * m) := by
  dsimp only
  obtain ⟨hmin, hham, hbias, hdom⟩ :=
    props_prunedDominantThree (n := 600 * m) (a := 100 * m) (b := 54 * m) (s := 900 * m)
      (by ring) (by omega) (by omega) (by omega)
  have hall_empty : ∀ F : (prunedDominantThreeGraph (600 * m) (100 * m) (54 * m)).Subgraph,
      IsNearlyEmpty F (900 * m) := fun _ ↦
    isNearlyEmpty_of_vertexCover Set.finite_univ (fun _ _ _ ↦ Or.inl (Set.mem_univ _))
      (by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]; omega)
  refine ⟨⟨100 * m, by ring⟩, ?_, by rw [hmin]; push_cast; ring, hham,
    fun H hH ↦ by rw [hbias H hH]; exact_mod_cast hm, ?_, hdom⟩
  · have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    push_cast; norm_num; linarith
  · rw [hasSymmetricTripartiteStability_iff]
    refine ⟨extremalThreePart (600 * m), isIndexedPartition_extremalThreePart _, fun i ↦ ?_,
      fun _ ↦ hall_empty _, fun _ _ _ _ _ _ ↦ hall_empty _⟩
    rw [ncard_extremalThreePart ⟨200 * m, by ring⟩ i, Fintype.card_fin,
      show 600 * m / 3 = 200 * m by omega]
    have hcast : ((200 * m : ℕ) : ℝ) - ((600 * m : ℕ) : ℝ) / 3 = 0 := by push_cast; ring
    rw [hcast, abs_zero]; exact zero_lt_one

/-! ### 2. Section 2.4 Cross-Edge Inequality Counterexample and Section 1 Degree Note -/

private lemma minDegree_eq_of_forall_le_of_exists_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hle : ∀ v : V, d ≤ G.degree v) (hex : ∃ v₀ : V, G.degree v₀ = d) : G.minDegree = d := by
  rcases hex with ⟨v₀, hv₀⟩; have : Nonempty V := ⟨v₀⟩
  exact le_antisymm ((G.minDegree_le_degree v₀).trans_eq hv₀)
    (G.le_minDegree_of_forall_le_degree d hle)

/-- Part index `0, 1, 2` for `shiftedTripartiteGraph q m` splitting `64800 * q * m` into
intervals of lengths `a + 1`, `a`, and `a - 1` (`a = 21600 * q * m`). -/
def shiftedPartIdx (q m x : ℕ) : Fin 3 :=
  let a := 21600 * q * m
  if x < a + 1 then 0 else if x < 2 * a + 1 then 1 else 2

/-- Unfolding characterization of `shiftedPartIdx`. -/
theorem shiftedPartIdx_def (q m x : ℕ) :
    shiftedPartIdx q m x =
      if x < 21600 * q * m + 1 then 0 else if x < 2 * (21600 * q * m) + 1 then 1 else 2 := rfl

/-- Shifted balanced `3`-partite graph on `Fin (64800 * q * m)` with parts of size `a + 1`, `a`,
`a - 1` (`a = 21600 * q * m`) and vertex `0` pruned so `minDegree = 32400 * q * m + 54 * m`. -/
def shiftedTripartiteGraph (q m : ℕ) : SimpleGraph (Fin (64800 * q * m)) where
  Adj x y :=
    let a := 21600 * q * m
    let k := 10800 * q * m + 54 * m + 1
    shiftedPartIdx q m x.val ≠ shiftedPartIdx q m y.val ∧
      ¬ (x.val = 0 ∧ a + 1 + k ≤ y.val ∧ y.val < 2 * a + 1) ∧
      ¬ (y.val = 0 ∧ a + 1 + k ≤ x.val ∧ x.val < 2 * a + 1)
  symm := ⟨fun _ _ ⟨h1, h2, h3⟩ ↦ ⟨h1.symm, h3, h2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Unfolding characterization of adjacency in `shiftedTripartiteGraph`. -/
theorem shiftedTripartiteGraph_def (q m : ℕ) (x y : Fin (64800 * q * m)) :
    (shiftedTripartiteGraph q m).Adj x y ↔
      shiftedPartIdx q m x.val ≠ shiftedPartIdx q m y.val ∧
        ¬ (x.val = 0 ∧ 21600 * q * m + 1 + (10800 * q * m + 54 * m + 1) ≤ y.val ∧
          y.val < 2 * (21600 * q * m) + 1) ∧
        ¬ (y.val = 0 ∧ 21600 * q * m + 1 + (10800 * q * m + 54 * m + 1) ≤ x.val ∧
          x.val < 2 * (21600 * q * m) + 1) := Iff.rfl

@[simp, grind =]
theorem shiftedTripartiteGraph_adj {q m : ℕ} {x y : Fin (64800 * q * m)} :
    (shiftedTripartiteGraph q m).Adj x y ↔
      shiftedPartIdx q m x.val ≠ shiftedPartIdx q m y.val ∧
        ¬ (x.val = 0 ∧ 21600 * q * m + 1 + (10800 * q * m + 54 * m + 1) ≤ y.val ∧
          y.val < 2 * (21600 * q * m) + 1) ∧
        ¬ (y.val = 0 ∧ 21600 * q * m + 1 + (10800 * q * m + 54 * m + 1) ≤ x.val ∧
          x.val < 2 * (21600 * q * m) + 1) := Iff.rfl

/-- Decidable adjacency instance for `shiftedTripartiteGraph`. -/
instance instDecidableRelShiftedTripartiteGraph (q m : ℕ) :
    DecidableRel (shiftedTripartiteGraph q m).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Proper tripartite `3`-coloring of `shiftedTripartiteGraph q m`. -/
def shiftedTripartiteColoring (q m : ℕ) :
    (shiftedTripartiteGraph q m).EdgeLabeling (Fin 3) :=
  SimpleGraph.EdgeLabeling.mk
    (fun x y _ ↦
      ⟨(6 - (shiftedPartIdx q m x.val).val - (shiftedPartIdx q m y.val).val) % 3,
        Nat.mod_lt _ (by omega)⟩)
    (fun x y _ ↦ by
      ext; dsimp only
      have := (shiftedPartIdx q m x.val).isLt; have := (shiftedPartIdx q m y.val).isLt; omega)

/-- Unfolding characterization of `shiftedTripartiteColoring`. -/
theorem shiftedTripartiteColoring_get {q m : ℕ} {x y : Fin (64800 * q * m)}
    (h : (shiftedTripartiteGraph q m).Adj x y) :
    (shiftedTripartiteColoring q m).get x y h =
      ⟨(6 - (shiftedPartIdx q m x.val).val - (shiftedPartIdx q m y.val).val) % 3,
        Nat.mod_lt _ (by omega)⟩ := rfl

private lemma shiftedTripartiteColoring_eq_iff {q m : ℕ} (i : Fin 3)
    {x y : Fin (64800 * q * m)} (h : (shiftedTripartiteGraph q m).Adj x y) :
    (shiftedTripartiteColoring q m).get x y h = i ↔
      shiftedPartIdx q m x.val ≠ i ∧ shiftedPartIdx q m y.val ≠ i := by
  rw [shiftedTripartiteColoring_get, Fin.ext_iff, ne_eq, ne_eq, Fin.ext_iff, Fin.ext_iff]
  have hx := (shiftedPartIdx q m x.val).isLt
  have hy := (shiftedPartIdx q m y.val).isLt
  have hi := i.isLt
  have hne : (shiftedPartIdx q m x.val).val ≠ (shiftedPartIdx q m y.val).val :=
    Fin.val_ne_of_ne h.1
  dsimp; omega

private lemma minDegree_shiftedTripartiteGraph {q m : ℕ} (hq : 1 ≤ q) (hm : 3 ≤ m) :
    (shiftedTripartiteGraph q m).minDegree = 32400 * q * m + 54 * m := by
  let N := 64800 * q * m
  let a := 21600 * q * m
  let b := 10800 * q * m
  let k := b + 54 * m + 1
  have ha_b : a = 2 * b := by dsimp [a, b]; ring
  have hN_b : N = 6 * b := by dsimp [N, b]; ring
  have h3b : 32400 * q * m = 3 * b := by dsimp [b]; ring
  have hb_pos : 10800 * m ≤ b := by dsimp [b]; nlinarith
  have h54b : 54 * m + 1 ≤ b := by omega
  have hka : k ≤ a := by omega
  let z0 : Fin N := ⟨0, by dsimp [N]; nlinarith⟩
  have hdeg0 : (shiftedTripartiteGraph q m).degree z0 = 32400 * q * m + 54 * m := by
    let F := finIcoC N (a + 1) (a + 1 + k) ∪ finIcoC N (2 * a + 1) N
    have hdisj : Disjoint (finIcoC N (a + 1) (a + 1 + k)) (finIcoC N (2 * a + 1) N) :=
      Finset.disjoint_left.mpr fun y h1 h2 ↦ by rw [mem_finIcoC] at h1 h2; omega
    have hnf : (shiftedTripartiteGraph q m).neighborFinset z0 = F := by
      ext y; rw [SimpleGraph.mem_neighborFinset, shiftedTripartiteGraph_adj, Finset.mem_union,
        mem_finIcoC, mem_finIcoC]
      change (shiftedPartIdx q m 0 ≠ shiftedPartIdx q m y.val ∧
        ¬ (0 = 0 ∧ a + 1 + k ≤ y.val ∧ y.val < 2 * a + 1) ∧
        ¬ (y.val = 0 ∧ a + 1 + k ≤ 0 ∧ 0 < 2 * a + 1)) ↔
        (a + 1 ≤ y.val ∧ y.val < a + 1 + k) ∨ (2 * a + 1 ≤ y.val ∧ y.val < N)
      have hp0 : shiftedPartIdx q m 0 = 0 := by simp [shiftedPartIdx]
      have hyN : y.val < N := y.isLt
      rw [hp0]; simp only [shiftedPartIdx]
      split_ifs with hy1 hy2
      · refine ⟨fun h ↦ (h.1 rfl).elim, fun h ↦ ?_⟩
        exfalso; rcases h with ⟨h1, _⟩ | ⟨h2, _⟩ <;> omega
      · refine ⟨fun h ↦ Or.inl ⟨by omega, by by_contra hge; exact h.2.1 (by simp; omega)⟩,
          fun h ↦ ⟨by decide, fun ⟨_, h1, _⟩ ↦ by rcases h with ⟨_, hlt⟩ | ⟨hge, _⟩ <;> omega,
            fun ⟨h0, _⟩ ↦ by omega⟩⟩
      · refine ⟨fun _ ↦ Or.inr ⟨by omega, hyN⟩,
          fun _ ↦ ⟨by decide, fun ⟨_, _, hlt⟩ ↦ hy2 hlt, fun ⟨h0, _⟩ ↦ by omega⟩⟩
    have hc1 : #(finIcoC N (a + 1) (a + 1 + k)) = k := by
      rw [card_finIcoC (by omega), Nat.add_sub_cancel_left]
    have hc2 : #(finIcoC N (2 * a + 1) N) = N - (2 * a + 1) := card_finIcoC le_rfl
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf,
      Finset.card_union_of_disjoint hdisj, hc1, hc2]
    omega
  refine minDegree_eq_of_forall_le_of_exists_eq (fun x ↦ ?_) ⟨z0, hdeg0⟩
  by_cases hx0 : x = z0; · rw [hx0, hdeg0]
  have hx_val : x.val ≠ 0 := fun h ↦ hx0 (Fin.ext h)
  have hle_deg : ∀ S : Finset (Fin N), S ⊆ (shiftedTripartiteGraph q m).neighborFinset x →
      S.card ≤ (shiftedTripartiteGraph q m).degree x := fun S hS ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_le_card hS
  have h1 : x.val < a + 1 → (shiftedTripartiteGraph q m).degree x ≥ 2 * a - 1 := fun hx ↦ by
    refine (hle_deg (finIcoC N (a + 1) N) fun y hy ↦ ?_).trans_eq' ?_
    · rw [mem_finIcoC] at hy; rw [SimpleGraph.mem_neighborFinset, shiftedTripartiteGraph_adj]
      have hpx : shiftedPartIdx q m x.val = 0 := by
        simp [shiftedPartIdx, show x.val < 21600 * q * m + 1 from hx]
      have hpy : shiftedPartIdx q m y.val = 1 ∨ shiftedPartIdx q m y.val = 2 := by
        simp only [shiftedPartIdx]; split_ifs with hy1
        · exfalso; dsimp [a] at hy; omega
        · exact Or.inl rfl
        · exact Or.inr rfl
      refine ⟨?_, fun ⟨h, _⟩ ↦ hx_val h, fun ⟨h, _⟩ ↦ by omega⟩
      rcases hpy with h | h <;> rw [hpx, h] <;> decide
    · rw [card_finIcoC le_rfl]; omega
  have h2 : a + 1 ≤ x.val ∧ x.val < 2 * a + 1 →
      (shiftedTripartiteGraph q m).degree x ≥ 2 * a - 1 := fun hx ↦ by
    let S := finIcoC N 1 (a + 1) ∪ finIcoC N (2 * a + 1) N
    have hdisj : Disjoint (finIcoC N 1 (a + 1)) (finIcoC N (2 * a + 1) N) :=
      Finset.disjoint_left.mpr fun y h1 h2 ↦ by rw [mem_finIcoC] at h1 h2; omega
    refine (hle_deg S fun y hy ↦ ?_).trans_eq' ?_
    · rw [Finset.mem_union, mem_finIcoC, mem_finIcoC] at hy
      rw [SimpleGraph.mem_neighborFinset, shiftedTripartiteGraph_adj]
      have hpx : shiftedPartIdx q m x.val = 1 := by
        simp [shiftedPartIdx, show ¬ x.val < 21600 * q * m + 1 by dsimp [a] at hx; omega,
          show x.val < 2 * (21600 * q * m) + 1 by dsimp [a] at hx; omega]
      refine ⟨?_, fun ⟨h, _⟩ ↦ by omega, fun ⟨h, _⟩ ↦ by rcases hy with hy | hy <;> omega⟩
      rcases hy with hy | hy
      · have hpy : shiftedPartIdx q m y.val = 0 := by
          simp [shiftedPartIdx, show y.val < 21600 * q * m + 1 by dsimp [a] at hy; omega]
        rw [hpx, hpy]; decide
      · have hpy : shiftedPartIdx q m y.val = 2 := by
          simp [shiftedPartIdx, show ¬ y.val < 21600 * q * m + 1 by dsimp [a] at hy; omega,
            show ¬ y.val < 2 * (21600 * q * m) + 1 by dsimp [a] at hy; omega]
        rw [hpx, hpy]; decide
    · rw [Finset.card_union_of_disjoint hdisj, card_finIcoC (by omega), card_finIcoC le_rfl]; omega
  have h3 : 2 * a + 1 ≤ x.val → (shiftedTripartiteGraph q m).degree x ≥ 2 * a + 1 := fun hx ↦ by
    refine (hle_deg (finIcoC N 0 (2 * a + 1)) fun y hy ↦ ?_).trans_eq' ?_
    · rw [mem_finIcoC] at hy; rw [SimpleGraph.mem_neighborFinset, shiftedTripartiteGraph_adj]
      have hpx : shiftedPartIdx q m x.val = 2 := by
        simp [shiftedPartIdx, show ¬ x.val < 21600 * q * m + 1 by dsimp [a] at hx; omega,
          show ¬ x.val < 2 * (21600 * q * m) + 1 by dsimp [a] at hx; omega]
      refine ⟨?_, fun ⟨h, _⟩ ↦ by omega, fun ⟨h, _⟩ ↦ by omega⟩
      by_cases hy1 : y.val < 21600 * q * m + 1
      · have hpy : shiftedPartIdx q m y.val = 0 := by simp [shiftedPartIdx, hy1]
        rw [hpx, hpy]; decide
      · have hpy : shiftedPartIdx q m y.val = 1 := by
          simp [shiftedPartIdx, hy1, show y.val < 2 * (21600 * q * m) + 1 by dsimp [a] at hy; omega]
        rw [hpx, hpy]; decide
    · rw [card_finIcoC (by omega)]; omega
  have hge : 32400 * q * m + 54 * m ≤ 2 * a - 1 := by omega
  by_cases c1 : x.val < a + 1
  · exact hge.trans (h1 c1)
  · by_cases c2 : x.val < 2 * a + 1
    · exact hge.trans (h2 ⟨Nat.le_of_not_lt c1, c2⟩)
    · have := h3 (Nat.le_of_not_lt c2); omega

private lemma wingVec_tripartite (pv pu pw c : Fin 3)
    (hp1 : pv ≠ pu) (hp2 : pv ≠ pw) (hp3 : pu ≠ pw) :
    (if pv ≠ c ∧ pu ≠ c then (1 : ℤ) else 0) + (if pv ≠ c ∧ pw ≠ c then 1 else 0) -
      (if pu ≠ c ∧ pw ≠ c then 1 else 0) = if c = pv then -1 else 1 := by
  fin_cases pv <;> fin_cases pu <;> fin_cases pw <;> fin_cases c <;>
    first | exact (hp1 rfl).elim | exact (hp2 rfl).elim | exact (hp3 rfl).elim | decide

private lemma fin3_next_ne (p : Fin 3) :
    p ≠ ⟨(p.val + 1) % 3, Nat.mod_lt _ (by omega)⟩ ∧
      p ≠ ⟨(p.val + 2) % 3, Nat.mod_lt _ (by omega)⟩ ∧
      (⟨(p.val + 1) % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3) ≠
        ⟨(p.val + 2) % 3, Nat.mod_lt _ (by omega)⟩ := by
  fin_cases p <;> decide

private lemma fin3_tripartite_color_mp (p q' c : Fin 3) :
    q' ≠ p → p ≠ c → q' ≠ c →
      c = ⟨(p.val + 1) % 3, Nat.mod_lt _ (by omega)⟩ ∨
        c = ⟨(p.val + 2) % 3, Nat.mod_lt _ (by omega)⟩ := by
  fin_cases p <;> fin_cases q' <;> fin_cases c <;> decide

private lemma fin3_tripartite_other_fst (p q' : Fin 3) :
    p ≠ q' → q' ≠ ⟨(p.val + 1) % 3, Nat.mod_lt _ (by omega)⟩ →
      q' = ⟨(p.val + 2) % 3, Nat.mod_lt _ (by omega)⟩ := by
  fin_cases p <;> fin_cases q' <;> decide

private lemma fin3_tripartite_other_snd (p q' : Fin 3) :
    p ≠ q' → q' ≠ ⟨(p.val + 2) % 3, Nat.mod_lt _ (by omega)⟩ →
      q' = ⟨(p.val + 1) % 3, Nat.mod_lt _ (by omega)⟩ := by
  fin_cases p <;> fin_cases q' <;> decide

/-- **Erratum 4 counterexample (Section 2.4 lines 555–558, arbitrarily large `n = 64800 * q * m`).**
On `shiftedTripartiteGraph q m` (`q ≥ 1`, `m ≥ 3`), every standing hypothesis holds with exact
equality `G.minDegree = n / 2 + 54 m`, every Hamilton cycle has `colorBias ≤ 2 < m`, `G` has zero
bad bowties (`V₀ = ∅`, `U = Set.univ`), and yet `2 * (|APart χ Set.univ 0| - 2 * |V₀|) > n -
|APart χ Set.univ 0| - |V₀|`, refuting the factor-of-2-missing inequality of lines 555–558. -/
theorem errata_sec24_cross_edge_bound (q m : ℕ) (hq : 1 ≤ q) (hm : 3 ≤ m) :
    let n := 64800 * q * m
    let G := shiftedTripartiteGraph q m
    let χ := shiftedTripartiteColoring q m
    let V₀ : Set (Fin n) := Set.univ \ Set.univ
    6 ∣ n ∧ (m : ℝ) < (2 : ℝ) ^ (-6 : ℤ) * (3 : ℝ) ^ 2 * (n : ℝ) ∧
      (G.minDegree : ℝ) = (n : ℝ) / 2 + 6 * (3 : ℝ) ^ 2 * (m : ℝ) ∧
      G.IsHamiltonian ∧
      (∀ H : G.Subgraph, IsHamiltonCycle G H → colorBias χ H < (m : ℝ)) ∧
      (∀ B : Bowtie G, ¬ B.IsBad χ) ∧
      (Set.univ : Set (Set.univ : Set (Fin n))) =
        typeA (inducedColoring χ Set.univ) 0 1 2 ∪
          typeA (inducedColoring χ Set.univ) 1 2 0 ∪
          typeA (inducedColoring χ Set.univ) 2 0 1 ∧
      ((n - (APart χ Set.univ 0).ncard - V₀.ncard : ℕ) : ℤ) <
        2 * (((APart χ Set.univ 0).ncard : ℤ) - 2 * (V₀.ncard : ℤ)) := by
  dsimp only
  let b := 10800 * q * m
  let a := 21600 * q * m
  let N := 64800 * q * m
  let G := shiftedTripartiteGraph q m
  let χ := shiftedTripartiteColoring q m
  have hb_ge : 32400 ≤ b := by dsimp [b]; nlinarith
  have ha_2b : a = 2 * b := by dsimp [a, b]; ring
  have hN_6b : N = 6 * b := by dsimp [N, b]; ring
  have h324_3b : 32400 * q * m = 3 * b := by dsimp [b]; ring
  have ha_pos : 1 ≤ a := by omega
  have hNa_nat : N = 3 * a := by omega
  have ha1_lt : a + 1 < N := by omega
  have h2a1_lt : 2 * a + 1 < N := by omega
  have hmin : G.minDegree = 32400 * q * m + 54 * m := minDegree_shiftedTripartiteGraph hq hm
  have hham : G.IsHamiltonian := G.isHamiltonian_of_dirac
    (by rw [Fintype.card_fin]; change 3 ≤ N; omega) fun v ↦ by
      have := G.minDegree_le_degree v; rw [Fintype.card_fin]; change N ≤ 2 * G.degree v; omega
  let P (i : Fin 3) : Set (Fin N) := {x | shiftedPartIdx q m x.val = i}
  have hP0_eq : P 0 = {x : Fin N | 0 ≤ x.val ∧ x.val < a + 1} := by
    ext x; simp only [P, shiftedPartIdx, Set.mem_ofPred_eq]; dsimp only [a]
    split_ifs with h1 h2
    · exact ⟨fun _ ↦ ⟨Nat.zero_le _, h1⟩, fun _ ↦ rfl⟩
    · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ by omega⟩
    · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ by omega⟩
  have hP1_eq : P 1 = {x : Fin N | a + 1 ≤ x.val ∧ x.val < 2 * a + 1} := by
    ext x; simp only [P, shiftedPartIdx, Set.mem_ofPred_eq]; dsimp only [a]
    split_ifs with h1 h2
    · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ by omega⟩
    · exact ⟨fun _ ↦ ⟨Nat.le_of_not_lt h1, h2⟩, fun _ ↦ rfl⟩
    · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ by omega⟩
  have hP2_eq : P 2 = {x : Fin N | 2 * a + 1 ≤ x.val ∧ x.val < N} := by
    ext x; simp only [P, shiftedPartIdx, Set.mem_ofPred_eq]; dsimp only [a]; have := x.isLt
    split_ifs with h1 h2
    · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ by omega⟩
    · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ by omega⟩
    · exact ⟨fun _ ↦ ⟨Nat.le_of_not_lt h2, this⟩, fun _ ↦ rfl⟩
  have hP0_card : (P 0).ncard = a + 1 := by
    rw [hP0_eq, ncard_set_IcoC_fin (by omega), Nat.sub_zero]
  have hP1_card : (P 1).ncard = a := by
    rw [hP1_eq, ncard_set_IcoC_fin (by omega)]; omega
  have hP2_card : (P 2).ncard = a - 1 := by
    rw [hP2_eq, ncard_set_IcoC_fin le_rfl]; omega
  have hP_ind : ∀ i : Fin 3, G.IsIndepSet (P i) :=
    fun i x hx y hy _ hadj ↦ hadj.1 (hx.trans hy.symm)
  have hbias : ∀ H : G.Subgraph, IsHamiltonCycle G H → colorBias χ H < (m : ℝ) := by
    intro H hH
    have hcount : ∀ i : Fin 3, colorEdgeCount χ H i + 2 * (P i).ncard = N := fun i ↦ by
      let Ei := H.edgeSet ∩ (χ.labelGraph i).edgeSet
      let Ri := H.edgeSet ∩ {e : Sym2 (Fin N) | ∃ v ∈ P i, v ∈ e}
      have hunion : Ei ∪ Ri = H.edgeSet := by
        ext e; induction e using Sym2.ind with | _ u w =>
        rw [Set.mem_union, mem_edgeSet_inter_labelGraph_iff]
        simp only [Ri, Set.mem_inter_iff, SimpleGraph.Subgraph.mem_edgeSet]
        refine ⟨fun h ↦ by rcases h with ⟨hHuw, -⟩ | ⟨hHuw, -⟩ <;> exact hHuw, fun hHuw ↦ ?_⟩
        by_cases hci : χ.get u w hHuw.adj_sub = i; · exact Or.inl ⟨hHuw, hci⟩
        have hnot : ¬ (shiftedPartIdx q m u.val ≠ i ∧ shiftedPartIdx q m w.val ≠ i) :=
          fun h ↦ hci ((shiftedTripartiteColoring_eq_iff i hHuw.adj_sub).mpr h)
        rw [not_and_or, not_not, not_not] at hnot
        exact hnot.elim (fun hu ↦ Or.inr ⟨hHuw, u, hu, Sym2.mem_mk_left u w⟩)
          (fun hw ↦ Or.inr ⟨hHuw, w, hw, Sym2.mem_mk_right u w⟩)
      have hdisj : Disjoint Ei Ri := Set.disjoint_left.mpr fun e heEi heRi ↦ by
        induction e using Sym2.ind with | _ u w =>
        rcases mem_edgeSet_inter_labelGraph_iff.mp heEi with ⟨hHuw, hci⟩
        obtain ⟨hu_not, hw_not⟩ := (shiftedTripartiteColoring_eq_iff i hHuw.adj_sub).mp hci
        rcases heRi.2 with ⟨v, hvP, hve⟩
        exact (Sym2.mem_iff.mp hve).elim (fun h ↦ hu_not (h ▸ hvP)) (fun h ↦ hw_not (h ▸ hvP))
      have hadd := Set.ncard_union_eq hdisj (Set.toFinite Ei) (Set.toFinite Ri)
      rw [hunion, hH.ncard_edgeSet, Fintype.card_fin,
        ncard_edgeSet_incident_eq_two_mul hH (hP_ind i), ← colorEdgeCount_def] at hadd
      exact hadd.symm
    rw [colorBias_lt_iff]; intro i
    have hi_bounds : (colorEdgeCount χ H i : ℝ) = (N : ℝ) - 2 * ((P i).ncard : ℝ) := by
      have hR : (colorEdgeCount χ H i : ℝ) + 2 * ((P i).ncard : ℝ) = (N : ℝ) := by
        exact_mod_cast hcount i
      linarith
    have hdiv3 : (Fintype.card (Fin (64800 * q * m)) : ℝ) / ((3 : ℕ) : ℝ) = (a : ℝ) := by
      rw [Fintype.card_fin]; dsimp [a]; push_cast; ring
    rw [hi_bounds, hdiv3]
    have hm_R : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hNa : (N : ℝ) = 3 * (a : ℝ) := by exact_mod_cast hNa_nat
    rw [hNa]
    have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := fun x ↦ by fin_cases x <;> simp
    rcases hfin3 i with rfl | rfl | rfl
    · have hc : ((P 0).ncard : ℝ) = (a : ℝ) + 1 := by rw [hP0_card]; push_cast; ring
      rw [hc, abs_lt]; constructor <;> linarith
    · have hc : ((P 1).ncard : ℝ) = (a : ℝ) := by rw [hP1_card]
      rw [hc, abs_lt]; constructor <;> linarith
    · have hc : ((P 2).ncard : ℝ) = (a : ℝ) - 1 := by
        rw [hP2_card, Nat.cast_sub ha_pos]; push_cast; ring
      rw [hc, abs_lt]; constructor <;> linarith
  have hwing : ∀ {v u w : Fin N} (hvu : G.Adj v u) (hvw : G.Adj v w) (huw : G.Adj u w) (c : Fin 3),
      wingVec χ v u w hvu hvw huw c = if c = shiftedPartIdx q m v.val then -1 else 1 := by
    intro v u w hvu hvw huw c
    rw [wingVec_def, colorInd_def, colorInd_def, colorInd_def]
    dsimp only [χ]
    simp only [shiftedTripartiteColoring_eq_iff]
    exact wingVec_tripartite _ _ _ c hvu.1 hvw.1 huw.1
  have hgood : ∀ B : Bowtie G, ¬ B.IsBad χ := fun B ↦ by
    rw [B.not_isBad_iff_wingVec_eq]; ext c
    rw [hwing B.adj₁₂ B.adj₁₃ B.adj₂₃ c, hwing B.adj₁₄ B.adj₁₅ B.adj₄₅ c]
  have hp0 : shiftedPartIdx q m 0 = 0 := by simp [shiftedPartIdx]
  have hp1 : shiftedPartIdx q m 1 = 0 := by
    have : 1 < 21600 * q * m + 1 := by change 1 < a + 1; omega
    simp [shiftedPartIdx, this]
  have hpa1 : shiftedPartIdx q m (a + 1) = 1 := by
    have h1 : ¬ a + 1 < 21600 * q * m + 1 := by change ¬ a + 1 < a + 1; omega
    have h2 : a + 1 < 2 * (21600 * q * m) + 1 := by change a + 1 < 2 * a + 1; omega
    simp [shiftedPartIdx, h1, h2]
  have hp2a1 : shiftedPartIdx q m (2 * a + 1) = 2 := by
    have h1 : ¬ 2 * a + 1 < 21600 * q * m + 1 := by change ¬ 2 * a + 1 < a + 1; omega
    have h2 : ¬ 2 * a + 1 < 2 * (21600 * q * m) + 1 := by change ¬ 2 * a + 1 < 2 * a + 1; omega
    simp [shiftedPartIdx, h1, h2]
  have fin3_cases : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := fun x ↦ by fin_cases x <;> simp
  have hcol_ind : ∀ {u w : (Set.univ : Set (Fin N))}
      (h : (G.induce Set.univ).Adj u w) (c : Fin 3),
      (inducedColoring χ Set.univ).get u w h = c ↔
        shiftedPartIdx q m u.1.val ≠ c ∧ shiftedPartIdx q m w.1.val ≠ c := by
    intro u w h c
    have h' : G.Adj u.1 w.1 := h
    rw [inducedColoring_get]; exact shiftedTripartiteColoring_eq_iff c h'
  have hcov_set : (Set.univ : Set (Set.univ : Set (Fin N))) =
      typeA (inducedColoring χ Set.univ) 0 1 2 ∪
        typeA (inducedColoring χ Set.univ) 1 2 0 ∪
        typeA (inducedColoring χ Set.univ) 2 0 1 := by
    have hv_in_A : ∀ v : (Set.univ : Set (Fin N)), v ∈ typeA (inducedColoring χ Set.univ)
        (⟨((shiftedPartIdx q m v.1.val).val + 1) % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3)
        (⟨((shiftedPartIdx q m v.1.val).val + 2) % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3)
        (shiftedPartIdx q m v.1.val) := by
      intro v
      let p := shiftedPartIdx q m v.1.val
      let j : Fin 3 := ⟨(p.val + 1) % 3, Nat.mod_lt _ (by omega)⟩
      let k : Fin 3 := ⟨(p.val + 2) % 3, Nat.mod_lt _ (by omega)⟩
      obtain ⟨hne_pj, hne_pk, hne_jk⟩ := fin3_next_ne p
      have hex_nbr : ∀ q' : Fin 3, q' ≠ p → ∃ u : (Set.univ : Set (Fin N)),
          (G.induce Set.univ).Adj v u ∧ shiftedPartIdx q m u.1.val = q' := by
        intro q' hq'
        by_cases hv0 : v.1.val = 0
        · have hp_zero : p = 0 := by dsimp [p]; rw [hv0, hp0]
          fin_cases q'
          · exact (hq' hp_zero.symm).elim
          · refine ⟨⟨⟨a + 1, ha1_lt⟩, Set.mem_univ _⟩, ?_, hpa1⟩
            rw [SimpleGraph.induce_adj, shiftedTripartiteGraph_adj]
            exact ⟨by rw [hv0, hp0, hpa1]; decide,
              fun ⟨_, h1, _⟩ ↦ by change a + 1 + (b + 54 * m + 1) ≤ a + 1 at h1; omega,
              fun ⟨h, _⟩ ↦ by dsimp at h; omega⟩
          · refine ⟨⟨⟨2 * a + 1, h2a1_lt⟩, Set.mem_univ _⟩, ?_, hp2a1⟩
            rw [SimpleGraph.induce_adj, shiftedTripartiteGraph_adj]
            exact ⟨by rw [hv0, hp0, hp2a1]; decide,
              fun ⟨_, _, h2⟩ ↦ by change 2 * a + 1 < 2 * a + 1 at h2; omega,
              fun ⟨h, _⟩ ↦ by dsimp at h; omega⟩
        · fin_cases q'
          · refine ⟨⟨⟨1, by omega⟩, Set.mem_univ _⟩, ?_, hp1⟩
            rw [SimpleGraph.induce_adj, shiftedTripartiteGraph_adj]
            exact ⟨hp1 ▸ hq'.symm, fun ⟨h, _⟩ ↦ hv0 h, fun ⟨h, _⟩ ↦ by dsimp at h; omega⟩
          · refine ⟨⟨⟨a + 1, ha1_lt⟩, Set.mem_univ _⟩, ?_, hpa1⟩
            rw [SimpleGraph.induce_adj, shiftedTripartiteGraph_adj]
            exact ⟨hpa1 ▸ hq'.symm, fun ⟨h, _⟩ ↦ hv0 h, fun ⟨h, _⟩ ↦ by dsimp at h; omega⟩
          · refine ⟨⟨⟨2 * a + 1, h2a1_lt⟩, Set.mem_univ _⟩, ?_, hp2a1⟩
            rw [SimpleGraph.induce_adj, shiftedTripartiteGraph_adj]
            exact ⟨hp2a1 ▸ hq'.symm, fun ⟨h, _⟩ ↦ hv0 h, fun ⟨h, _⟩ ↦ by dsimp at h; omega⟩
      rw [mem_typeA_iff]; refine ⟨?_, ?_, ?_, ?_⟩
      · ext c; simp only [mem_incidentColors_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨u, hvu, hcol⟩
          rw [hcol_ind] at hcol
          exact fin3_tripartite_color_mp p (shiftedPartIdx q m u.1.val) c hvu.1.symm hcol.1 hcol.2
        · rintro (rfl | rfl)
          · obtain ⟨u, hvu, hpu⟩ := hex_nbr k hne_pk.symm
            exact ⟨u, hvu, (hcol_ind hvu j).mpr ⟨hne_pj, hpu ▸ hne_jk.symm⟩⟩
          · obtain ⟨u, hvu, hpu⟩ := hex_nbr j hne_pj.symm
            exact ⟨u, hvu, (hcol_ind hvu k).mpr ⟨hne_pk, hpu ▸ hne_jk⟩⟩
      · intro u ⟨hvu, hcol_u⟩ w ⟨hvw, hcol_w⟩ _ huw
        rw [hcol_ind] at hcol_u hcol_w
        have hu' : shiftedPartIdx q m u.1.val = k :=
          fin3_tripartite_other_fst p _ hvu.1 hcol_u.2
        have hw' : shiftedPartIdx q m w.1.val = k :=
          fin3_tripartite_other_fst p _ hvw.1 hcol_w.2
        exact huw.1 (hu'.trans hw'.symm)
      · intro u ⟨hvu, hcol_u⟩ w ⟨hvw, hcol_w⟩ _ huw
        rw [hcol_ind] at hcol_u hcol_w
        have hu' : shiftedPartIdx q m u.1.val = j :=
          fin3_tripartite_other_snd p _ hvu.1 hcol_u.2
        have hw' : shiftedPartIdx q m w.1.val = j :=
          fin3_tripartite_other_snd p _ hvw.1 hcol_w.2
        exact huw.1 (hu'.trans hw'.symm)
      · intro u w hu hw huw
        have hpu : shiftedPartIdx q m u.1.val ≠ p := by
          rcases hu with ⟨hvu, -⟩ | ⟨hvu, -⟩ <;> exact hvu.1.symm
        have hpw : shiftedPartIdx q m w.1.val ≠ p := by
          rcases hw with ⟨hvw, -⟩ | ⟨hvw, -⟩ <;> exact hvw.1.symm
        exact (hcol_ind huw p).mpr ⟨hpu, hpw⟩
    ext v; simp only [Set.mem_univ, Set.mem_union, true_iff]
    have hv := hv_in_A v
    rcases fin3_cases (shiftedPartIdx q m v.1.val) with h | h | h
    · rw [h] at hv; change v ∈ typeA _ 1 2 0 at hv; exact Or.inl (Or.inr hv)
    · rw [h] at hv; change v ∈ typeA _ 2 0 1 at hv; exact Or.inr hv
    · rw [h] at hv; change v ∈ typeA _ 0 1 2 at hv; exact Or.inl (Or.inl hv)
  have hA0_eq : APart χ Set.univ 0 = P 0 := by
    ext x; constructor
    · intro hx; by_contra hnot
      obtain ⟨j, hjP⟩ : ∃ j : Fin 3, x ∈ P j := ⟨shiftedPartIdx q m x.val, rfl⟩
      have hj0 : j ≠ 0 := fun h ↦ hnot (h ▸ hjP)
      rcases hx with ⟨x', hx', rfl⟩
      rcases fin3_cases j with rfl | rfl | rfl
      · exact (hj0 rfl).elim
      · have h0 : (0 : Fin 3) ∈ ({1, 2} : Set (Fin 3)) := by
          rw [← (mem_typeA_iff.mp hx').1, mem_incidentColors_iff]
          refine ⟨⟨⟨2 * a + 1, h2a1_lt⟩, Set.mem_univ _⟩, ?_, ?_⟩
          · rw [SimpleGraph.induce_adj, shiftedTripartiteGraph_adj]
            have hx1' : shiftedPartIdx q m x'.1.val = 1 := hjP
            exact ⟨by rw [hx1', hp2a1]; decide,
              fun ⟨h, _⟩ ↦ by rw [h, hp0] at hx1'; exact absurd hx1' (by decide),
              fun ⟨h, _⟩ ↦ by dsimp at h; omega⟩
          · rw [hcol_ind]
            have hx1' : shiftedPartIdx q m x'.1.val = 1 := hjP
            exact ⟨by rw [hx1']; decide, by rw [hp2a1]; decide⟩
        simp at h0
      · have h0 : (0 : Fin 3) ∈ ({1, 2} : Set (Fin 3)) := by
          rw [← (mem_typeA_iff.mp hx').1, mem_incidentColors_iff]
          refine ⟨⟨⟨a + 1, ha1_lt⟩, Set.mem_univ _⟩, ?_, ?_⟩
          · rw [SimpleGraph.induce_adj, shiftedTripartiteGraph_adj]
            have hx2' : shiftedPartIdx q m x'.1.val = 2 := hjP
            exact ⟨by rw [hx2', hpa1]; decide,
              fun ⟨h, _⟩ ↦ by rw [h, hp0] at hx2'; exact absurd hx2' (by decide),
              fun ⟨h, _⟩ ↦ by dsimp at h; omega⟩
          · rw [hcol_ind]
            have hx2' : shiftedPartIdx q m x'.1.val = 2 := hjP
            exact ⟨by rw [hx2']; decide, by rw [hpa1]; decide⟩
        simp at h0
    · intro hxP0
      have hx_in := (Set.ext_iff.mp hcov_set ⟨x, Set.mem_univ x⟩).mp (Set.mem_univ _)
      rcases hx_in with (hA2 | hA0) | hA1
      · have h2 : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := by
          rw [← (mem_typeA_iff.mp hA2).1, mem_incidentColors_iff]
          refine ⟨⟨⟨a + 1, ha1_lt⟩, Set.mem_univ _⟩, ?_, ?_⟩
          · rw [SimpleGraph.induce_adj, shiftedTripartiteGraph_adj]
            have hx0' : shiftedPartIdx q m x.val = 0 := hxP0
            exact ⟨by rw [hx0', hpa1]; decide,
              fun ⟨_, h1, _⟩ ↦ by change a + 1 + (b + 54 * m + 1) ≤ a + 1 at h1; omega,
              fun ⟨h, _⟩ ↦ by dsimp at h; omega⟩
          · rw [hcol_ind]
            have hx0' : shiftedPartIdx q m x.val = 0 := hxP0
            exact ⟨by rw [hx0']; decide, by rw [hpa1]; decide⟩
        simp at h2
      · exact ⟨⟨x, Set.mem_univ x⟩, hA0, rfl⟩
      · have h1 : (1 : Fin 3) ∈ ({2, 0} : Set (Fin 3)) := by
          rw [← (mem_typeA_iff.mp hA1).1, mem_incidentColors_iff]
          refine ⟨⟨⟨2 * a + 1, h2a1_lt⟩, Set.mem_univ _⟩, ?_, ?_⟩
          · rw [SimpleGraph.induce_adj, shiftedTripartiteGraph_adj]
            have hx0' : shiftedPartIdx q m x.val = 0 := hxP0
            exact ⟨by rw [hx0', hp2a1]; decide,
              fun ⟨_, _, h2⟩ ↦ by change 2 * a + 1 < 2 * a + 1 at h2; omega,
              fun ⟨h, _⟩ ↦ by dsimp at h; omega⟩
          · rw [hcol_ind]
            have hx0' : shiftedPartIdx q m x.val = 0 := hxP0
            exact ⟨by rw [hx0']; decide, by rw [hp2a1]; decide⟩
        simp at h1
  refine ⟨⟨10800 * q * m, by ring⟩, ?_, by rw [hmin]; push_cast; ring, hham,
    hbias, hgood, hcov_set, ?_⟩
  · have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    push_cast; norm_num; nlinarith
  · have hV0 : (Set.univ \ (Set.univ : Set (Fin N))).ncard = 0 := by simp
    have h64 : 64800 * q * m = 3 * a := hNa_nat
    rw [hA0_eq, hP0_card, hV0, h64]
    omega

/-- **Erratum 5 minimum-degree witness (Section 1, line 275).** For `4 ≤ n - t` and `2 ∣ (n - t)`,
`(errorOptimalityGraph n t).minDegree = (n + t) / 2 - 1 < (n + t) / 2`. -/
theorem errata_error_optimality_minDegree_lt {n t : ℕ} (hnt : 4 ≤ n - t) (hdvd : 2 ∣ (n - t)) :
    (errorOptimalityGraph n t).minDegree = (n + t) / 2 - 1 ∧
      (errorOptimalityGraph n t).minDegree < (n + t) / 2 := by
  have hmin := minDegree_errorOptimalityGraph hnt hdvd
  rcases hdvd with ⟨k, hnt_eq⟩; exact ⟨hmin, by omega⟩

end Papers.arxiv_2507_17739
