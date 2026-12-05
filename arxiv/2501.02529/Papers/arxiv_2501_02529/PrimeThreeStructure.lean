module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shamik Ghosh, "Prime Multiple Missing Graphs", arXiv:2501.02529,
https://arxiv.org/abs/2501.02529 (published in Intelligent Computing, CompCom 2025, LNNS vol. 1423,
Springer, 2025, DOI: 10.1007/978-3-031-92602-0_11). Original paper copyright (c) 2025 Shamik Ghosh,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.SmallInducedCycle
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2501_02529.Defs

/-!
# Partition Structure and Biadjacency Matrix of `G(3, n)`

Formalization of Section 3 (`\label{thmg3n}` and the biadjacency block decomposition) of
Shamik Ghosh, *Prime Multiple Missing Graphs* (`arXiv:2501.02529`,
`PMMG_ArXive_new.tex`).

## Main declarations

* `Papers.arxiv_2501_02529.g3V1`, `Papers.arxiv_2501_02529.g3V2`,
  `Papers.arxiv_2501_02529.g3V3`: canonical tripartition of `evenVertexSet n` for `G(3, n)`.
* `Papers.arxiv_2501_02529.g3V1_union_g3V2_isIndepSet`,
  `Papers.arxiv_2501_02529.g3V3PathIsoAux`,
  `Papers.arxiv_2501_02529.induce_g3V3_iso_pathGraph`,
  `Papers.arxiv_2501_02529.g3_adj_v3_v1`, `Papers.arxiv_2501_02529.g3_not_adj_v3_v1`,
  `Papers.arxiv_2501_02529.g3_adj_v3_v2`, `Papers.arxiv_2501_02529.g3_not_adj_v3_v2`,
  `Papers.arxiv_2501_02529.structure_primeMultipleMissingGraph_three`:
  structure theorem for `G(3, n)` (`6 ≤ n`).
* `Papers.arxiv_2501_02529.g3_one_iso_completeGraph`,
  `Papers.arxiv_2501_02529.g3_two_iso_completeGraph`,
  `Papers.arxiv_2501_02529.g3_three_iso_pathGraph`,
  `Papers.arxiv_2501_02529.g3_four_iso_cycleGraph`,
  `Papers.arxiv_2501_02529.g3_five_cycle_plus_pendant`:
  explicit descriptions of `G(3, n)` for `1 ≤ n ≤ 5`.
* `Papers.arxiv_2501_02529.biadjMatrix_primeMultipleMissingGraph_three`,
  `Papers.arxiv_2501_02529.table1RowG318`, `Papers.arxiv_2501_02529.table1ColG318`,
  `Papers.arxiv_2501_02529.table1MatrixG318`,
  `Papers.arxiv_2501_02529.table1_biadjMatrix_g3_18`:
  block biadjacency matrix of `G(3, n)` and explicit `9 × 9` biadjacency matrix of `G(3, 18)`.

## Source correspondence

* `\label{thmg3n}`: `g3V1`, `g3V2`, `g3V3`, `g3V1_union_g3V2_isIndepSet`,
  `induce_g3V3_iso_pathGraph`, `g3_adj_v3_v1`, `g3_not_adj_v3_v1`, `g3_adj_v3_v2`,
  `g3_not_adj_v3_v2`, `structure_primeMultipleMissingGraph_three`, `g3_one_iso_completeGraph`,
  `g3_two_iso_completeGraph`, `g3_three_iso_pathGraph`, `g3_four_iso_cycleGraph`,
  `g3_five_cycle_plus_pendant`.
* Table 1 (`\label{tabg318}`, lines 328–345): `table1RowG318`, `table1ColG318`,
  `table1MatrixG318`, `table1_biadjMatrix_g3_18`.
* Section 3 (line 347): `biadjMatrix_primeMultipleMissingGraph_three`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_02529

open SimpleGraph

section PartitionThree

private lemma pmmg_adj_of_not_dvd {p n : ℕ} (hp : 0 < p) {a b : evenVertexSet n}
    (hmod : (a.1 + b.1) % 4 = 2)
    (hs : ¬ p ∣ (a.1 + b.1) / 2) (hd : ¬ p ∣ Nat.dist a.1 b.1 / 2) :
    (primeMultipleMissingGraph p n).Adj a b := by
  rw [primeMultipleMissingGraph_adj_iff_mod4]
  refine ⟨hmod, ?_, ?_⟩ <;> rw [isNonTrivialMultiple_iff_dvd_and_lt hp]
  · exact fun h ↦ hs h.1
  · exact fun h ↦ hd h.1

/-- The set `V₁ = { x ∈ evenVertexSet n | x % 12 = 0 }` of multiples of `12` in `G(3, n)`. -/
def g3V1 (n : ℕ) : Set (evenVertexSet n) := { x | x.1 % 12 = 0 }

/-- Definitional expansion of `g3V1`. -/
theorem g3V1_def (n : ℕ) : g3V1 n = { x : evenVertexSet n | x.1 % 12 = 0 } := rfl

/-- Membership characterization for `g3V1`. -/
@[simp, grind =]
theorem mem_g3V1_iff (n : ℕ) (x : evenVertexSet n) : x ∈ g3V1 n ↔ x.1 % 12 = 0 := Iff.rfl

/-- Decidable membership predicate for `g3V1`. -/
instance instDecidablePredMemG3V1 (n : ℕ) : DecidablePred (· ∈ g3V1 n) :=
  fun _ ↦ inferInstanceAs (Decidable (_ = _))

/-- The set `V₂ = { x ∈ evenVertexSet n | x % 12 = 6 }` of odd multiples of `6` in `G(3, n)`. -/
def g3V2 (n : ℕ) : Set (evenVertexSet n) := { x | x.1 % 12 = 6 }

/-- Definitional expansion of `g3V2`. -/
theorem g3V2_def (n : ℕ) : g3V2 n = { x : evenVertexSet n | x.1 % 12 = 6 } := rfl

/-- Membership characterization for `g3V2`. -/
@[simp, grind =]
theorem mem_g3V2_iff (n : ℕ) (x : evenVertexSet n) : x ∈ g3V2 n ↔ x.1 % 12 = 6 := Iff.rfl

/-- Decidable membership predicate for `g3V2`. -/
instance instDecidablePredMemG3V2 (n : ℕ) : DecidablePred (· ∈ g3V2 n) :=
  fun _ ↦ inferInstanceAs (Decidable (_ = _))

/-- The set `V₃ = { x ∈ evenVertexSet n | x % 6 ≠ 0 }` of non-multiples of `6` in `G(3, n)`. -/
def g3V3 (n : ℕ) : Set (evenVertexSet n) := { x | x.1 % 6 ≠ 0 }

/-- Definitional expansion of `g3V3`. -/
theorem g3V3_def (n : ℕ) : g3V3 n = { x : evenVertexSet n | x.1 % 6 ≠ 0 } := rfl

/-- Membership characterization for `g3V3`. -/
@[simp, grind =]
theorem mem_g3V3_iff (n : ℕ) (x : evenVertexSet n) : x ∈ g3V3 n ↔ x.1 % 6 ≠ 0 := Iff.rfl

/-- Decidable membership predicate for `g3V3`. -/
instance instDecidablePredMemG3V3 (n : ℕ) : DecidablePred (· ∈ g3V3 n) :=
  fun _ ↦ inferInstanceAs (Decidable (_ ≠ _))

/-- `g3V1 n` is a subset of `evenPartX n`. -/
theorem g3V1_subset_evenPartX (n : ℕ) : g3V1 n ⊆ evenPartX n := fun _ hx ↦ by
  rw [mem_g3V1_iff] at hx; rw [mem_evenPartX_iff]; omega

/-- `g3V2 n` is a subset of `evenPartY n`. -/
theorem g3V2_subset_evenPartY (n : ℕ) : g3V2 n ⊆ evenPartY n := fun _ hy ↦ by
  rw [mem_g3V2_iff] at hy; rw [mem_evenPartY_iff]; omega

/-- `g3V1 n` and `g3V2 n` are disjoint. -/
theorem disjoint_g3V1_g3V2 (n : ℕ) : Disjoint (g3V1 n) (g3V2 n) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ by
    rw [mem_g3V1_iff] at h1; rw [mem_g3V2_iff] at h2; omega

/-- `g3V1 n` and `g3V3 n` are disjoint. -/
theorem disjoint_g3V1_g3V3 (n : ℕ) : Disjoint (g3V1 n) (g3V3 n) :=
  Set.disjoint_left.mpr fun _ h1 h3 ↦ by
    rw [mem_g3V1_iff] at h1; rw [mem_g3V3_iff] at h3; omega

/-- `g3V2 n` and `g3V3 n` are disjoint. -/
theorem disjoint_g3V2_g3V3 (n : ℕ) : Disjoint (g3V2 n) (g3V3 n) :=
  Set.disjoint_left.mpr fun _ h2 h3 ↦ by
    rw [mem_g3V2_iff] at h2; rw [mem_g3V3_iff] at h3; omega

/-- `g3V1 n`, `g3V2 n`, and `g3V3 n` cover all vertices of `evenVertexSet n`. -/
theorem g3V1_union_g3V2_union_g3V3 (n : ℕ) : g3V1 n ∪ g3V2 n ∪ g3V3 n = Set.univ := by
  ext x
  have hx := Nat.even_iff.mp ((mem_evenVertexSet_iff n x.1).mp x.2).1
  simp only [Set.mem_union, mem_g3V1_iff, mem_g3V2_iff, mem_g3V3_iff, Set.mem_univ, iff_true]
  omega

/-- For `6 ≤ n`, `g3V1 n` is nonempty (containing `12`). -/
theorem g3V1_nonempty {n : ℕ} (hn : 6 ≤ n) : (g3V1 n).Nonempty :=
  ⟨⟨12, (mem_evenVertexSet_iff n 12).mpr ⟨by decide, by omega, by omega⟩⟩,
    by rw [mem_g3V1_iff]; dsimp⟩

/-- For `3 ≤ n`, `g3V2 n` is nonempty (containing `6`). -/
theorem g3V2_nonempty {n : ℕ} (hn : 3 ≤ n) : (g3V2 n).Nonempty :=
  ⟨⟨6, (mem_evenVertexSet_iff n 6).mpr ⟨by decide, by omega, by omega⟩⟩,
    by rw [mem_g3V2_iff]; dsimp⟩

/-- For `1 ≤ n`, `g3V3 n` is nonempty (containing `2`). -/
theorem g3V3_nonempty {n : ℕ} (hn : 1 ≤ n) : (g3V3 n).Nonempty :=
  ⟨⟨2, (mem_evenVertexSet_iff n 2).mpr ⟨by decide, by omega, by omega⟩⟩,
    by rw [mem_g3V3_iff]; dsimp; decide⟩

/-- For `2 ≤ n`, `g3V3 n ∩ evenPartX n` is nonempty (containing `4`). -/
theorem g3V3_inter_evenPartX_nonempty {n : ℕ} (hn : 2 ≤ n) :
    (g3V3 n ∩ evenPartX n).Nonempty :=
  ⟨⟨4, (mem_evenVertexSet_iff n 4).mpr ⟨by decide, by omega, by omega⟩⟩,
    by rw [mem_g3V3_iff]; dsimp; decide, by rw [mem_evenPartX_iff]; dsimp⟩

/-- For `1 ≤ n`, `g3V3 n ∩ evenPartY n` is nonempty (containing `2`). -/
theorem g3V3_inter_evenPartY_nonempty {n : ℕ} (hn : 1 ≤ n) :
    (g3V3 n ∩ evenPartY n).Nonempty :=
  ⟨⟨2, (mem_evenVertexSet_iff n 2).mpr ⟨by decide, by omega, by omega⟩⟩,
    by rw [mem_g3V3_iff]; dsimp; decide, by rw [mem_evenPartY_iff]; dsimp⟩

/-- The set `g3V1 n ∪ g3V2 n` is an independent set in `G(3, n)`. -/
theorem g3V1_union_g3V2_isIndepSet (n : ℕ) :
    (primeMultipleMissingGraph 3 n).IsIndepSet (g3V1 n ∪ g3V2 n) := by
  intro a ha b hb _ hadj
  rw [primeMultipleMissingGraph_adj_iff_mod4] at hadj
  have ha_ge := (mem_evenVertexSet_iff n a.1).mp a.2 |>.2.1
  have hb_ge := (mem_evenVertexSet_iff n b.1).mp b.2 |>.2.1
  simp only [Set.mem_union, mem_g3V1_iff, mem_g3V2_iff] at ha hb
  have hsum : 3 < (a.1 + b.1) / 2 ∧ 3 ∣ (a.1 + b.1) / 2 := by omega
  exact hadj.2.1 ((isNonTrivialMultiple_iff_dvd_and_lt (by decide : 0 < 3)).mpr ⟨hsum.2, hsum.1⟩)

/-- Explicit path vertex enumeration `Fin ((n + 1) / 3 + (n + 2) / 3) → ℕ` for `g3V3 n`. -/
def g3PathFun (n : ℕ) (i : Fin ((n + 1) / 3 + (n + 2) / 3)) : ℕ :=
  if i.val < (n + 1) / 3 then 6 * ((n + 1) / 3 - 1 - i.val) + 4
  else 6 * (i.val - (n + 1) / 3) + 2

/-- Explicit equivalence between `g3V3 n` and `Fin ((n + 1) / 3 + (n + 2) / 3)`. -/
def g3V3PathEquiv (n : ℕ) : g3V3 n ≃ Fin ((n + 1) / 3 + (n + 2) / 3) where
  toFun x :=
    ⟨if x.1.1 % 6 = 4 then (n + 1) / 3 - 1 - x.1.1 / 6 else (n + 1) / 3 + x.1.1 / 6, by
      have hx_ev := (mem_evenVertexSet_iff n x.1.1).mp x.1.2
      have hx2 := Nat.even_iff.mp hx_ev.1
      have hx3 := (mem_g3V3_iff n x.1).mp x.2
      by_cases h : x.1.1 % 6 = 4 <;> simp only [h, ↓reduceIte] <;> omega⟩
  invFun i :=
    ⟨⟨g3PathFun n i, by
      rw [mem_evenVertexSet_iff, Nat.even_iff]
      dsimp only [g3PathFun]
      split_ifs with hi <;> omega⟩, by
      rw [mem_g3V3_iff]; dsimp only [g3PathFun]
      split_ifs with hi <;> omega⟩
  left_inv x := by
    apply Subtype.ext; apply Subtype.ext
    dsimp only [g3PathFun]
    have hx_ev := (mem_evenVertexSet_iff n x.1.1).mp x.1.2
    have hx2 := Nat.even_iff.mp hx_ev.1
    have hx3 := (mem_g3V3_iff n x.1).mp x.2
    by_cases h : x.1.1 % 6 = 4
    · have hsub : (n + 1) / 3 - 1 - x.1.1 / 6 < (n + 1) / 3 := by omega
      simp only [h, ↓reduceIte, hsub]; omega
    · have hge : ¬ (n + 1) / 3 + x.1.1 / 6 < (n + 1) / 3 := by omega
      simp only [h, ↓reduceIte, hge]; omega
  right_inv i := by
    apply Fin.ext; dsimp only [g3PathFun]
    by_cases hi : i.val < (n + 1) / 3
    · have hmod : (6 * ((n + 1) / 3 - 1 - i.val) + 4) % 6 = 4 := by omega
      simp only [hi, ↓reduceIte, hmod]; omega
    · have hne : (6 * (i.val - (n + 1) / 3) + 2) % 6 ≠ 4 := by omega
      simp only [hi, ↓reduceIte, hne]; omega

private lemma g3V3Path_adj_iff (n : ℕ) (i j : Fin ((n + 1) / 3 + (n + 2) / 3)) :
    (primeMultipleMissingGraph 3 n).Adj ((g3V3PathEquiv n).symm i).1
        ((g3V3PathEquiv n).symm j).1 ↔
      (pathGraph ((n + 1) / 3 + (n + 2) / 3)).Adj i j := by
  have hu : ((g3V3PathEquiv n).symm i).1.1 = g3PathFun n i := rfl
  have hv : ((g3V3PathEquiv n).symm j).1.1 = g3PathFun n j := rfl
  rw [primeMultipleMissingGraph_adj_iff_mod4, isNonTrivialMultiple_iff_dvd_and_lt (by decide),
    isNonTrivialMultiple_iff_dvd_and_lt (by decide), pathGraph_adj, hu, hv]
  dsimp only [g3PathFun]
  split_ifs with hi hj hj
  · rcases le_total i.val j.val with hij | hji
    · rw [Nat.dist_eq_sub_of_le_right (by omega)]; omega
    · rw [Nat.dist_eq_sub_of_le (by omega)]; omega
  · rcases le_total (6 * ((n + 1) / 3 - 1 - i.val) + 4) (6 * (j.val - (n + 1) / 3) + 2) with h | h
    · rw [Nat.dist_eq_sub_of_le h]; omega
    · rw [Nat.dist_eq_sub_of_le_right h]; omega
  · rcases le_total (6 * (i.val - (n + 1) / 3) + 2) (6 * ((n + 1) / 3 - 1 - j.val) + 4) with h | h
    · rw [Nat.dist_eq_sub_of_le h]; omega
    · rw [Nat.dist_eq_sub_of_le_right h]; omega
  · rcases le_total i.val j.val with hij | hji
    · rw [Nat.dist_eq_sub_of_le (by omega)]; omega
    · rw [Nat.dist_eq_sub_of_le_right (by omega)]; omega

/-- Explicit graph isomorphism between `(primeMultipleMissingGraph 3 n).induce (g3V3 n)` and
`pathGraph ((n + 1) / 3 + (n + 2) / 3)`. -/
def g3V3PathIsoAux (n : ℕ) :
    (primeMultipleMissingGraph 3 n).induce (g3V3 n) ≃g
      pathGraph ((n + 1) / 3 + (n + 2) / 3) where
  toEquiv := g3V3PathEquiv n
  map_rel_iff' {x y} := by
    have h := (g3V3Path_adj_iff n (g3V3PathEquiv n x) (g3V3PathEquiv n y)).symm
    change (pathGraph _).Adj (g3V3PathEquiv n x) (g3V3PathEquiv n y) ↔
      (primeMultipleMissingGraph 3 n).Adj x.1 y.1
    rw [h, (g3V3PathEquiv n).symm_apply_apply x, (g3V3PathEquiv n).symm_apply_apply y]

/-- Cardinality of `g3V3 n`. -/
theorem ncard_g3V3 (n : ℕ) : (g3V3 n).ncard = (n + 1) / 3 + (n + 2) / 3 := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (g3V3PathIsoAux n).toEquiv, Nat.card_fin]

/-- The induced subgraph of `G(3, n)` on `g3V3 n` is isomorphic to `pathGraph (g3V3 n).ncard`. -/
theorem induce_g3V3_iso_pathGraph (n : ℕ) :
    Nonempty ((primeMultipleMissingGraph 3 n).induce (g3V3 n) ≃g pathGraph (g3V3 n).ncard) :=
  ⟨{ toEquiv := (g3V3PathIsoAux n).toEquiv.trans (finCongr (ncard_g3V3 n).symm)
     map_rel_iff' {x y} := by
       simp only [Equiv.trans_apply, finCongr_apply, pathGraph_adj, Fin.val_cast]
       rw [← pathGraph_adj]
       exact (g3V3PathIsoAux n).map_rel_iff' }⟩

/-- Every vertex in `g3V3 n ∩ evenPartY n` is adjacent in `G(3, n)` to every vertex in
`g3V1 n`. -/
theorem g3_adj_v3_v1 {n : ℕ} {y x : evenVertexSet n}
    (hy : y ∈ g3V3 n ∩ evenPartY n) (hx : x ∈ g3V1 n) :
    (primeMultipleMissingGraph 3 n).Adj y x := by
  have hy3 : y.1 % 6 ≠ 0 := (mem_g3V3_iff n y).mp hy.1
  have hy4 : y.1 % 4 = 2 := (mem_evenPartY_iff n y).mp hy.2
  have hx12 : x.1 % 12 = 0 := (mem_g3V1_iff n x).mp hx
  have hy_ev := Nat.even_iff.mp ((mem_evenVertexSet_iff n y.1).mp y.2).1
  refine pmmg_adj_of_not_dvd (by decide : 0 < 3) (by omega) (fun ⟨k, hk⟩ ↦ by omega) ?_
  rintro ⟨k, hk⟩
  rcases le_total y.1 x.1 with h | h
  · rw [Nat.dist_eq_sub_of_le h] at hk; omega
  · rw [Nat.dist_eq_sub_of_le_right h] at hk; omega

/-- No vertex in `g3V3 n ∩ evenPartX n` is adjacent in `G(3, n)` to any vertex in `g3V1 n`. -/
theorem g3_not_adj_v3_v1 {n : ℕ} {x' x : evenVertexSet n}
    (hx' : x' ∈ g3V3 n ∩ evenPartX n) (hx : x ∈ g3V1 n) :
    ¬ (primeMultipleMissingGraph 3 n).Adj x' x := fun hadj ↦
  have hbip := isBipartiteWith_primeMultipleMissingGraph 3 n
  Set.disjoint_left.mp hbip.disjoint (g3V1_subset_evenPartX n hx) (hbip.mem_of_mem_adj hx'.2 hadj)

/-- Every vertex in `g3V3 n ∩ evenPartX n` is adjacent in `G(3, n)` to every vertex in
`g3V2 n`. -/
theorem g3_adj_v3_v2 {n : ℕ} {x y : evenVertexSet n}
    (hx : x ∈ g3V3 n ∩ evenPartX n) (hy : y ∈ g3V2 n) :
    (primeMultipleMissingGraph 3 n).Adj x y := by
  have hx3 : x.1 % 6 ≠ 0 := (mem_g3V3_iff n x).mp hx.1
  have hx4 : x.1 % 4 = 0 := (mem_evenPartX_iff n x).mp hx.2
  have hy12 : y.1 % 12 = 6 := (mem_g3V2_iff n y).mp hy
  have hx_ev := Nat.even_iff.mp ((mem_evenVertexSet_iff n x.1).mp x.2).1
  refine pmmg_adj_of_not_dvd (by decide : 0 < 3) (by omega) (fun ⟨k, hk⟩ ↦ by omega) ?_
  rintro ⟨k, hk⟩
  rcases le_total x.1 y.1 with h | h
  · rw [Nat.dist_eq_sub_of_le h] at hk; omega
  · rw [Nat.dist_eq_sub_of_le_right h] at hk; omega

/-- No vertex in `g3V3 n ∩ evenPartY n` is adjacent in `G(3, n)` to any vertex in `g3V2 n`. -/
theorem g3_not_adj_v3_v2 {n : ℕ} {y' y : evenVertexSet n}
    (hy' : y' ∈ g3V3 n ∩ evenPartY n) (hy : y ∈ g3V2 n) :
    ¬ (primeMultipleMissingGraph 3 n).Adj y' y := fun hadj ↦
  have hbip := isBipartiteWith_primeMultipleMissingGraph 3 n
  Set.disjoint_right.mp hbip.disjoint (g3V2_subset_evenPartY n hy)
    (hbip.symm.mem_of_mem_adj hy'.2 hadj)

/-- **Structure of `G(3, n)` for `6 ≤ n`**: `G(3, n)` is bipartite with parts `evenPartX n` and
`evenPartY n`, partitioned into the nonempty independent set `g3V1 n ∪ g3V2 n` (`g3V1 n ⊆ X`,
`g3V2 n ⊆ Y`) and the nonempty induced path `g3V3 n`, whose consecutive vertices lie in opposite
partite sets and are completely adjacent to `g3V2 n` (when in `X`) or `g3V1 n` (when in `Y`). -/
theorem structure_primeMultipleMissingGraph_three {n : ℕ} (hn : 6 ≤ n) :
    (primeMultipleMissingGraph 3 n).IsBipartiteWith (evenPartX n) (evenPartY n) ∧
      (g3V1 n).Nonempty ∧ (g3V2 n).Nonempty ∧ (g3V3 n).Nonempty ∧
      g3V1 n ∪ g3V2 n ∪ g3V3 n = Set.univ ∧
      Disjoint (g3V1 n ∪ g3V2 n) (g3V3 n) ∧ Disjoint (g3V1 n) (g3V2 n) ∧
      g3V1 n ⊆ evenPartX n ∧ g3V2 n ⊆ evenPartY n ∧
      (primeMultipleMissingGraph 3 n).IsIndepSet (g3V1 n ∪ g3V2 n) ∧
      ∃ e : pathGraph (g3V3 n).ncard ≃g (primeMultipleMissingGraph 3 n).induce (g3V3 n),
        (∀ i : Fin (g3V3 n).ncard,
          ((e i).1 ∈ evenPartX n ∧
            (∀ y ∈ g3V2 n, (primeMultipleMissingGraph 3 n).Adj (e i).1 y) ∧
            (∀ x ∈ g3V1 n, ¬ (primeMultipleMissingGraph 3 n).Adj (e i).1 x)) ∨
          ((e i).1 ∈ evenPartY n ∧
            (∀ x ∈ g3V1 n, (primeMultipleMissingGraph 3 n).Adj (e i).1 x) ∧
            (∀ y ∈ g3V2 n, ¬ (primeMultipleMissingGraph 3 n).Adj (e i).1 y))) ∧
        (∀ i : Fin (g3V3 n).ncard, ∀ hi : i.val + 1 < (g3V3 n).ncard,
          ((e i).1 ∈ evenPartX n ∧ (e ⟨i.val + 1, hi⟩).1 ∈ evenPartY n) ∨
          ((e i).1 ∈ evenPartY n ∧ (e ⟨i.val + 1, hi⟩).1 ∈ evenPartX n)) := by
  obtain ⟨e₀⟩ := induce_g3V3_iso_pathGraph n
  let e := e₀.symm
  have hbip := isBipartiteWith_primeMultipleMissingGraph 3 n
  refine ⟨hbip, g3V1_nonempty (by omega), g3V2_nonempty (by omega), g3V3_nonempty (by omega),
    g3V1_union_g3V2_union_g3V3 n,
    Set.disjoint_union_left.mpr ⟨disjoint_g3V1_g3V3 n, disjoint_g3V2_g3V3 n⟩,
    disjoint_g3V1_g3V2 n, g3V1_subset_evenPartX n, g3V2_subset_evenPartY n,
    g3V1_union_g3V2_isIndepSet n, e, fun i ↦ ?_, fun i hi ↦ ?_⟩
  · have hcov := Set.ext_iff.mp (evenPartX_union_evenPartY n) (e i).1
    rcases (Set.mem_union _ _ _).mp (hcov.mpr trivial) with hX | hY
    · exact Or.inl ⟨hX, fun y hy ↦ g3_adj_v3_v2 ⟨(e i).2, hX⟩ hy,
        fun x hx ↦ g3_not_adj_v3_v1 ⟨(e i).2, hX⟩ hx⟩
    · exact Or.inr ⟨hY, fun x hx ↦ g3_adj_v3_v1 ⟨(e i).2, hY⟩ hx,
        fun y hy ↦ g3_not_adj_v3_v2 ⟨(e i).2, hY⟩ hy⟩
  · exact hbip.mem_of_adj (e.map_adj_iff.mpr ((pathGraph_adj).mpr (Or.inl rfl)))

/-- `G(3, 1)` is isomorphic to `K₁`. -/
theorem g3_one_iso_completeGraph :
    Nonempty (primeMultipleMissingGraph 3 1 ≃g (⊤ : SimpleGraph (Fin 1))) :=
  ⟨{ toEquiv := evenVertexEquivFin 1
     map_rel_iff' {a b} := by
       have : Subsingleton (evenVertexSet 1) := (evenVertexEquivFin 1).subsingleton
       simp [Subsingleton.elim a b] }⟩

/-- `G(3, 2)` is isomorphic to `K₂`. -/
theorem g3_two_iso_completeGraph :
    Nonempty (primeMultipleMissingGraph 3 2 ≃g (⊤ : SimpleGraph (Fin 2))) :=
  ⟨{ toEquiv := evenVertexEquivFin 2
     map_rel_iff' {a b} := by
       obtain ⟨i, rfl⟩ := (evenVertexEquivFin 2).symm.surjective a
       obtain ⟨j, rfl⟩ := (evenVertexEquivFin 2).symm.surjective b
       revert i j; decide }⟩

/-- `G(3, 3)` is isomorphic to the `3`-vertex path `P₃`. -/
theorem g3_three_iso_pathGraph :
    Nonempty (primeMultipleMissingGraph 3 3 ≃g pathGraph 3) :=
  ⟨{ toEquiv := evenVertexEquivFin 3
     map_rel_iff' {a b} := by
       obtain ⟨i, rfl⟩ := (evenVertexEquivFin 3).symm.surjective a
       obtain ⟨j, rfl⟩ := (evenVertexEquivFin 3).symm.surjective b
       revert i j; decide }⟩

/-- `G(3, 4)` is isomorphic to the `4`-cycle `C₄`. -/
theorem g3_four_iso_cycleGraph :
    Nonempty (primeMultipleMissingGraph 3 4 ≃g cycleGraph 4) :=
  ⟨{ toEquiv := evenVertexEquivFin 4
     map_rel_iff' {a b} := by
       obtain ⟨i, rfl⟩ := (evenVertexEquivFin 4).symm.surjective a
       obtain ⟨j, rfl⟩ := (evenVertexEquivFin 4).symm.surjective b
       revert i j; decide }⟩

/-- `G(3, 5)` consists of an induced `4`-cycle on `{2, 4, 6, 8}` together with the pendant vertex
`10` whose unique neighbor is `4`. -/
theorem g3_five_cycle_plus_pendant :
    Nonempty ((primeMultipleMissingGraph 3 5).induce { v : evenVertexSet 5 | v.1 ≤ 8 } ≃g
      cycleGraph 4) ∧
    (∀ v : evenVertexSet 5, v ∉ { v : evenVertexSet 5 | v.1 ≤ 8 } ↔ v.1 = 10) ∧
    (primeMultipleMissingGraph 3 5).neighborSet ⟨10, by decide⟩ = {⟨4, by decide⟩} ∧
    (primeMultipleMissingGraph 3 5).degree ⟨10, by decide⟩ = 1 := by
  have he4 : Nonempty (primeMultipleMissingGraph 3 4 ≃g
      (primeMultipleMissingGraph 3 5).induce { v : evenVertexSet 5 | v.1 ≤ 8 }) := by
    refine ⟨{
      toEquiv := {
        toFun := fun v ↦ ⟨evenVertexSetIncl (by decide : 4 ≤ 5) v,
          ((mem_evenVertexSet_iff 4 v.1).mp v.2).2.2⟩
        invFun := fun v ↦ ⟨v.1.1, (mem_evenVertexSet_iff 4 v.1.1).mpr
          ⟨((mem_evenVertexSet_iff 5 v.1.1).mp v.1.2).1,
            ((mem_evenVertexSet_iff 5 v.1.1).mp v.1.2).2.1, v.2⟩⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
      map_rel_iff' := fun {a b} ↦
        (primeMultipleMissingGraphInducedEmb (p := 3) (by decide : 4 ≤ 5)).map_adj_iff }⟩
  obtain ⟨e4⟩ := g3_four_iso_cycleGraph
  obtain ⟨e45⟩ := he4
  refine ⟨⟨e45.symm.trans e4⟩, fun v ↦ ?_, ?_, by decide⟩
  · have hv := (mem_evenVertexSet_iff 5 v.1).mp v.2
    have hv2 : v.1 % 2 = 0 := Nat.even_iff.mp hv.1
    change ¬ v.1 ≤ 8 ↔ v.1 = 10; omega
  · ext w
    rw [mem_neighborSet, Set.mem_singleton_iff]
    obtain ⟨j, rfl⟩ := (evenVertexEquivFin 5).symm.surjective w
    revert j; decide

end PartitionThree

section BiadjacencyThree

private lemma path_bipartite_parity {V : Type*} {G : SimpleGraph V} {X Y : Set V}
    (hB : G.IsBipartiteWith X Y) {m : ℕ} {s : Set V}
    (e : pathGraph m ≃g G.induce s) (hm : 0 < m) :
    ((e ⟨0, hm⟩).1 ∈ X → ∀ k : Fin m, (k.val % 2 = 0 → (e k).1 ∈ X) ∧
      (k.val % 2 = 1 → (e k).1 ∈ Y)) ∧
    ((e ⟨0, hm⟩).1 ∈ Y → ∀ k : Fin m, (k.val % 2 = 0 → (e k).1 ∈ Y) ∧
      (k.val % 2 = 1 → (e k).1 ∈ X)) := by
  have step : ∀ k (hk : k < m),
      ((e ⟨0, hm⟩).1 ∈ X → (k % 2 = 0 → (e ⟨k, hk⟩).1 ∈ X) ∧
        (k % 2 = 1 → (e ⟨k, hk⟩).1 ∈ Y)) ∧
      ((e ⟨0, hm⟩).1 ∈ Y → (k % 2 = 0 → (e ⟨k, hk⟩).1 ∈ Y) ∧
        (k % 2 = 1 → (e ⟨k, hk⟩).1 ∈ X)) := by
    intro k
    induction k with
    | zero =>
      intro hk
      exact ⟨fun hX ↦ ⟨fun _ ↦ hX, fun h1 ↦ by omega⟩,
        fun hY ↦ ⟨fun _ ↦ hY, fun h1 ↦ by omega⟩⟩
    | succ k ih =>
      intro hk
      obtain ⟨ihX, ihY⟩ := ih (by omega)
      have hadj : G.Adj (e ⟨k, by omega⟩).1 (e ⟨k + 1, hk⟩).1 :=
        e.map_adj_iff.mpr ((pathGraph_adj).mpr (Or.inl rfl))
      refine ⟨fun h0 ↦ ⟨fun _ ↦ hB.mem_of_mem_adj' ((ihX h0).2 (by omega)) hadj.symm,
        fun _ ↦ hB.mem_of_mem_adj ((ihX h0).1 (by omega)) hadj⟩,
        fun h0 ↦ ⟨fun _ ↦ hB.mem_of_mem_adj ((ihY h0).2 (by omega)) hadj,
        fun _ ↦ hB.mem_of_mem_adj' ((ihY h0).1 (by omega)) hadj.symm⟩⟩
  exact ⟨fun hX k ↦ (step k.val k.isLt).1 hX, fun hY k ↦ (step k.val k.isLt).2 hY⟩

private noncomputable def g3ParityPartEquiv {n m k : ℕ}
    (e : pathGraph m ≃g (primeMultipleMissingGraph 3 n).induce (g3V3 n))
    (P : Set (evenVertexSet n))
    (f : Fin k → Fin m) (hf_inj : Function.Injective f) (hf_mem : ∀ i, (e (f i)).1 ∈ P)
    (hf_surj : ∀ y : (g3V3 n ∩ P : Set (evenVertexSet n)),
      ∃ i, f i = e.symm ⟨y.1, y.2.1⟩) :
    Fin k ≃ (g3V3 n ∩ P : Set (evenVertexSet n)) :=
  Equiv.ofBijective (fun i ↦ ⟨(e (f i)).1, (e (f i)).2, hf_mem i⟩)
    ⟨fun i₁ i₂ h ↦ hf_inj (e.injective (Subtype.ext
        (congrArg (fun z : (g3V3 n ∩ P : Set (evenVertexSet n)) ↦ z.1) h))),
      fun y ↦ by
        obtain ⟨i, hi⟩ := hf_surj y
        refine ⟨i, Subtype.ext ?_⟩
        change (e (f i)).1 = y.1
        rw [hi, RelIso.apply_symm_apply]⟩

private theorem g3RowColEquiv (n : ℕ) :
    let r₀ := (g3V2 n).ncard
    let r₁ := (g3V3 n ∩ evenPartY n).ncard
    let c₀ := (g3V1 n).ncard
    let c₁ := (g3V3 n ∩ evenPartX n).ncard
    ∃ (row : Fin r₀ ⊕ Fin r₁ ≃ evenPartY n) (col : Fin c₀ ⊕ Fin c₁ ≃ evenPartX n),
      (∀ i, (row (.inl i)).1 ∈ g3V2 n) ∧ (∀ i, (row (.inr i)).1 ∈ g3V3 n) ∧
      (∀ j, (col (.inl j)).1 ∈ g3V1 n) ∧ (∀ j, (col (.inr j)).1 ∈ g3V3 n) ∧
      ((r₁ = c₁ ∨ r₁ = c₁ + 1) ∧
        (∀ i j, (primeMultipleMissingGraph 3 n).Adj (row (.inr i)).1 (col (.inr j)).1 ↔
          i.val = j.val ∨ i.val = j.val + 1) ∨
       (c₁ = r₁ ∨ c₁ = r₁ + 1) ∧
        (∀ i j, (primeMultipleMissingGraph 3 n).Adj (row (.inr i)).1 (col (.inr j)).1 ↔
          j.val = i.val ∨ j.val = i.val + 1)) := by
  classical
  set m := (n + 1) / 3 + (n + 2) / 3
  let e : pathGraph m ≃g (primeMultipleMissingGraph 3 n).induce (g3V3 n) :=
    (g3V3PathIsoAux n).symm
  let eV2 : Fin (g3V2 n).ncard ≃ g3V2 n :=
    (Fintype.equivFinOfCardEq (by rw [Set.fintypeCard_eq_ncard])).symm
  let eV1 : Fin (g3V1 n).ncard ≃ g3V1 n :=
    (Fintype.equivFinOfCardEq (by rw [Set.fintypeCard_eq_ncard])).symm
  have hY_part : ∀ y : evenPartY n, y.1 ∈ g3V2 n ↔ y.1 ∉ g3V3 n := fun y ↦ by
    have hcov := (Set.ext_iff.mp (g3V1_union_g3V2_union_g3V3 n) y.1).mpr trivial
    have h1 : y.1 ∉ g3V1 n := fun h ↦
      Set.disjoint_left.mp (disjoint_evenPartX_evenPartY n) (g3V1_subset_evenPartX n h) y.2
    have h23 := Set.disjoint_left.mp (disjoint_g3V2_g3V3 n)
    rcases (Set.mem_union _ _ _).mp hcov with (hV1 | hV2) | hV3
    · exact (h1 hV1).elim
    · exact ⟨fun _ h3 ↦ h23 hV2 h3, fun _ ↦ hV2⟩
    · exact ⟨fun h2 ↦ (h23 h2 hV3).elim, fun hn3 ↦ (hn3 hV3).elim⟩
  have hX_part : ∀ x : evenPartX n, x.1 ∈ g3V1 n ↔ x.1 ∉ g3V3 n := fun x ↦ by
    have hcov := (Set.ext_iff.mp (g3V1_union_g3V2_union_g3V3 n) x.1).mpr trivial
    have h2 : x.1 ∉ g3V2 n := fun h ↦
      Set.disjoint_left.mp (disjoint_evenPartX_evenPartY n) x.2 (g3V2_subset_evenPartY n h)
    have h13 := Set.disjoint_left.mp (disjoint_g3V1_g3V3 n)
    rcases (Set.mem_union _ _ _).mp hcov with (hV1 | hV2) | hV3
    · exact ⟨fun _ h3 ↦ h13 hV1 h3, fun _ ↦ hV1⟩
    · exact (h2 hV2).elim
    · exact ⟨fun h1 ↦ (h13 h1 hV3).elim, fun hn3 ↦ (hn3 hV3).elim⟩
  have mkRowCol : ∀ {r₁ c₁ : ℕ}
      (eY : Fin r₁ ≃ (g3V3 n ∩ evenPartY n : Set (evenVertexSet n)))
      (eX : Fin c₁ ≃ (g3V3 n ∩ evenPartX n : Set (evenVertexSet n)))
      (hr₁ : r₁ = (g3V3 n ∩ evenPartY n).ncard) (hc₁ : c₁ = (g3V3 n ∩ evenPartX n).ncard),
      ∃ (row : Fin (g3V2 n).ncard ⊕ Fin (g3V3 n ∩ evenPartY n).ncard ≃ evenPartY n)
        (col : Fin (g3V1 n).ncard ⊕ Fin (g3V3 n ∩ evenPartX n).ncard ≃ evenPartX n),
        (∀ i, (row (.inl i)).1 ∈ g3V2 n) ∧ (∀ i, (row (.inr i)).1 ∈ g3V3 n) ∧
        (∀ j, (col (.inl j)).1 ∈ g3V1 n) ∧ (∀ j, (col (.inr j)).1 ∈ g3V3 n) ∧
        (∀ i j, (row (.inr i)).1 = (eY (finCongr hr₁.symm i)).1 ∧
          (col (.inr j)).1 = (eX (finCongr hc₁.symm j)).1) := by
    intro r₁ c₁ eY eX hr₁ hc₁
    let eV3Y := (finCongr hr₁.symm).trans eY
    let eV3X := (finCongr hc₁.symm).trans eX
    let row : Fin (g3V2 n).ncard ⊕ Fin (g3V3 n ∩ evenPartY n).ncard ≃ evenPartY n :=
      { toFun := Sum.elim (fun i ↦ ⟨(eV2 i).1, g3V2_subset_evenPartY n (eV2 i).2⟩)
          (fun i ↦ ⟨(eV3Y i).1, (eV3Y i).2.2⟩)
        invFun := fun y ↦ if hy : y.1 ∈ g3V2 n then Sum.inl (eV2.symm ⟨y.1, hy⟩)
          else Sum.inr (eV3Y.symm ⟨y.1, (not_not.mp ((hY_part y).not.mp hy)), y.2⟩)
        left_inv := fun s ↦ by
          rcases s with i | i
          · simp [(eV2 i).2]
          · have hnot : (eV3Y i).1 ∉ g3V2 n :=
              (hY_part ⟨(eV3Y i).1, (eV3Y i).2.2⟩).not.mpr (not_not.mpr (eV3Y i).2.1)
            simp [hnot]
        right_inv := fun y ↦ by by_cases hy : y.1 ∈ g3V2 n <;> simp [hy] }
    let col : Fin (g3V1 n).ncard ⊕ Fin (g3V3 n ∩ evenPartX n).ncard ≃ evenPartX n :=
      { toFun := Sum.elim (fun j ↦ ⟨(eV1 j).1, g3V1_subset_evenPartX n (eV1 j).2⟩)
          (fun j ↦ ⟨(eV3X j).1, (eV3X j).2.2⟩)
        invFun := fun x ↦ if hx : x.1 ∈ g3V1 n then Sum.inl (eV1.symm ⟨x.1, hx⟩)
          else Sum.inr (eV3X.symm ⟨x.1, (not_not.mp ((hX_part x).not.mp hx)), x.2⟩)
        left_inv := fun s ↦ by
          rcases s with j | j
          · simp [(eV1 j).2]
          · have hnot : (eV3X j).1 ∉ g3V1 n :=
              (hX_part ⟨(eV3X j).1, (eV3X j).2.2⟩).not.mpr (not_not.mpr (eV3X j).2.1)
            simp [hnot]
        right_inv := fun x ↦ by by_cases hx : x.1 ∈ g3V1 n <;> simp [hx] }
    exact ⟨row, col, fun i ↦ (eV2 i).2, fun i ↦ (eV3Y i).2.1, fun j ↦ (eV1 j).2,
      fun j ↦ (eV3X j).2.1, fun _ _ ↦ ⟨rfl, rfl⟩⟩
  by_cases hm : m = 0
  · have hV3Y0 : (g3V3 n ∩ evenPartY n).ncard = 0 := by
      rw [Set.ncard_eq_zero]
      exact Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ Fin.elim0 (hm ▸ e.symm ⟨y, hy.1⟩)
    have hV3X0 : (g3V3 n ∩ evenPartX n).ncard = 0 := by
      rw [Set.ncard_eq_zero]
      exact Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ Fin.elim0 (hm ▸ e.symm ⟨x, hx.1⟩)
    obtain ⟨row, col, h1, h2, h3, h4, _⟩ := mkRowCol
      ⟨fun i ↦ Fin.elim0 i, fun y ↦ Fin.elim0 (hm ▸ e.symm ⟨y.1, y.2.1⟩),
        fun i ↦ Fin.elim0 i, fun y ↦ Fin.elim0 (hm ▸ e.symm ⟨y.1, y.2.1⟩)⟩
      ⟨fun j ↦ Fin.elim0 j, fun x ↦ Fin.elim0 (hm ▸ e.symm ⟨x.1, x.2.1⟩),
        fun j ↦ Fin.elim0 j, fun x ↦ Fin.elim0 (hm ▸ e.symm ⟨x.1, x.2.1⟩)⟩
      hV3Y0.symm hV3X0.symm
    refine ⟨row, col, h1, h2, h3, h4, Or.inl ⟨by omega, fun i ↦ Fin.elim0 (hV3Y0 ▸ i)⟩⟩
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    have hpar := path_bipartite_parity (isBipartiteWith_primeMultipleMissingGraph 3 n) e hm_pos
    have h0cov := (Set.ext_iff.mp (evenPartX_union_evenPartY n) (e ⟨0, hm_pos⟩).1).mpr trivial
    rcases (Set.mem_union _ _ _).mp h0cov with h0X | h0Y
    · have hparX := hpar.1 h0X
      let eY := g3ParityPartEquiv e (evenPartY n)
        (fun i : Fin (m / 2) ↦ ⟨2 * i.val + 1, by omega⟩)
        (fun i₁ i₂ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun i ↦ (hparX _).2 (by dsimp; omega))
        (fun y ↦ by
          have hk := (e.symm ⟨y.1, y.2.1⟩).isLt
          have hmod : (e.symm ⟨y.1, y.2.1⟩).val % 2 = 1 := by
            by_contra h0
            have hmem := (hparX (e.symm ⟨y.1, y.2.1⟩)).1 (by omega)
            simp only [RelIso.apply_symm_apply] at hmem
            exact Set.disjoint_left.mp (disjoint_evenPartX_evenPartY n) hmem y.2.2
          exact ⟨⟨(e.symm ⟨y.1, y.2.1⟩).val / 2, by omega⟩, Fin.ext (by dsimp; omega)⟩)
      let eX := g3ParityPartEquiv e (evenPartX n)
        (fun j : Fin ((m + 1) / 2) ↦ ⟨2 * j.val, by omega⟩)
        (fun j₁ j₂ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun j ↦ (hparX _).1 (by dsimp; omega))
        (fun x ↦ by
          have hk := (e.symm ⟨x.1, x.2.1⟩).isLt
          have hmod : (e.symm ⟨x.1, x.2.1⟩).val % 2 = 0 := by
            by_contra h1
            have hmem := (hparX (e.symm ⟨x.1, x.2.1⟩)).2 (by omega)
            simp only [RelIso.apply_symm_apply] at hmem
            exact Set.disjoint_right.mp (disjoint_evenPartX_evenPartY n) hmem x.2.2
          exact ⟨⟨(e.symm ⟨x.1, x.2.1⟩).val / 2, by omega⟩, Fin.ext (by dsimp; omega)⟩)
      have hr₁ : m / 2 = (g3V3 n ∩ evenPartY n).ncard := by
        rw [← Nat.card_coe_set_eq, ← Nat.card_congr eY, Nat.card_fin]
      have hc₁ : (m + 1) / 2 = (g3V3 n ∩ evenPartX n).ncard := by
        rw [← Nat.card_coe_set_eq, ← Nat.card_congr eX, Nat.card_fin]
      obtain ⟨row, col, h1, h2, h3, h4, hrc⟩ := mkRowCol eY eX hr₁ hc₁
      refine ⟨row, col, h1, h2, h3, h4, Or.inr ⟨by omega, fun i j ↦ ?_⟩⟩
      rw [(hrc i j).1, (hrc i j).2]
      have hadj := e.map_adj_iff (v := ⟨2 * (finCongr hr₁.symm i).val + 1, by omega⟩)
        (w := ⟨2 * (finCongr hc₁.symm j).val, by omega⟩)
      change (primeMultipleMissingGraph 3 n).Adj (e _).1 (e _).1 ↔ _
      rw [← (induce_adj : ((primeMultipleMissingGraph 3 n).induce (g3V3 n)).Adj _ _ ↔ _),
        hadj, pathGraph_adj]
      simp only [finCongr_apply, Fin.val_cast]; omega
    · have hparY := hpar.2 h0Y
      let eY := g3ParityPartEquiv e (evenPartY n)
        (fun i : Fin ((m + 1) / 2) ↦ ⟨2 * i.val, by omega⟩)
        (fun i₁ i₂ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun i ↦ (hparY _).1 (by dsimp; omega))
        (fun y ↦ by
          have hk := (e.symm ⟨y.1, y.2.1⟩).isLt
          have hmod : (e.symm ⟨y.1, y.2.1⟩).val % 2 = 0 := by
            by_contra h1
            have hmem := (hparY (e.symm ⟨y.1, y.2.1⟩)).2 (by omega)
            simp only [RelIso.apply_symm_apply] at hmem
            exact Set.disjoint_left.mp (disjoint_evenPartX_evenPartY n) hmem y.2.2
          exact ⟨⟨(e.symm ⟨y.1, y.2.1⟩).val / 2, by omega⟩, Fin.ext (by dsimp; omega)⟩)
      let eX := g3ParityPartEquiv e (evenPartX n)
        (fun j : Fin (m / 2) ↦ ⟨2 * j.val + 1, by omega⟩)
        (fun j₁ j₂ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun j ↦ (hparY _).2 (by dsimp; omega))
        (fun x ↦ by
          have hk := (e.symm ⟨x.1, x.2.1⟩).isLt
          have hmod : (e.symm ⟨x.1, x.2.1⟩).val % 2 = 1 := by
            by_contra h0
            have hmem := (hparY (e.symm ⟨x.1, x.2.1⟩)).1 (by omega)
            simp only [RelIso.apply_symm_apply] at hmem
            exact Set.disjoint_right.mp (disjoint_evenPartX_evenPartY n) hmem x.2.2
          exact ⟨⟨(e.symm ⟨x.1, x.2.1⟩).val / 2, by omega⟩, Fin.ext (by dsimp; omega)⟩)
      have hr₁ : (m + 1) / 2 = (g3V3 n ∩ evenPartY n).ncard := by
        rw [← Nat.card_coe_set_eq, ← Nat.card_congr eY, Nat.card_fin]
      have hc₁ : m / 2 = (g3V3 n ∩ evenPartX n).ncard := by
        rw [← Nat.card_coe_set_eq, ← Nat.card_congr eX, Nat.card_fin]
      obtain ⟨row, col, h1, h2, h3, h4, hrc⟩ := mkRowCol eY eX hr₁ hc₁
      refine ⟨row, col, h1, h2, h3, h4, Or.inl ⟨by omega, fun i j ↦ ?_⟩⟩
      rw [(hrc i j).1, (hrc i j).2]
      have hadj := e.map_adj_iff (v := ⟨2 * (finCongr hr₁.symm i).val, by omega⟩)
        (w := ⟨2 * (finCongr hc₁.symm j).val + 1, by omega⟩)
      change (primeMultipleMissingGraph 3 n).Adj (e _).1 (e _).1 ↔ _
      rw [← (induce_adj : ((primeMultipleMissingGraph 3 n).induce (g3V3 n)).Adj _ _ ↔ _),
        hadj, pathGraph_adj]
      simp only [finCongr_apply, Fin.val_cast]; omega

/-- **Biadjacency matrix of `G(3, n)`** (`6 ≤ n`): the vertices of `evenPartY n` and `evenPartX n`
can be ordered in blocks `(g3V2 n, g3V3 n ∩ evenPartY n)` and `(g3V1 n, g3V3 n ∩ evenPartX n)`
(all nonempty) so that the biadjacency matrix has block form `[[0, 1], [1, A₁]]` where `A₁` is a
path matrix. -/
theorem biadjMatrix_primeMultipleMissingGraph_three {n : ℕ} (hn : 6 ≤ n) :
    let r₀ := (g3V2 n).ncard
    let r₁ := (g3V3 n ∩ evenPartY n).ncard
    let c₀ := (g3V1 n).ncard
    let c₁ := (g3V3 n ∩ evenPartX n).ncard
    ∃ (row : Fin r₀ ⊕ Fin r₁ ≃ evenPartY n) (col : Fin c₀ ⊕ Fin c₁ ≃ evenPartX n),
      0 < r₀ ∧ 0 < r₁ ∧ 0 < c₀ ∧ 0 < c₁ ∧
      (∀ i, (row (.inl i)).1 ∈ g3V2 n) ∧ (∀ i, (row (.inr i)).1 ∈ g3V3 n) ∧
      (∀ j, (col (.inl j)).1 ∈ g3V1 n) ∧ (∀ j, (col (.inr j)).1 ∈ g3V3 n) ∧
      let B := biadjMatrix (primeMultipleMissingGraph 3 n)
        (Subtype.val ∘ row ∘ finSumFinEquiv.symm)
        (Subtype.val ∘ col ∘ finSumFinEquiv.symm)
      (∀ i j, B (finSumFinEquiv (.inl i)) (finSumFinEquiv (.inl j)) = 0) ∧
      (∀ i j, B (finSumFinEquiv (.inl i)) (finSumFinEquiv (.inr j)) = 1) ∧
      (∀ i j, B (finSumFinEquiv (.inr i)) (finSumFinEquiv (.inl j)) = 1) ∧
      IsPathMatrix (Matrix.of fun i j ↦ B (finSumFinEquiv (.inr i)) (finSumFinEquiv (.inr j))) := by
  obtain ⟨row, col, hrV2, hrV3, hcV1, hcV3, hpath⟩ := g3RowColEquiv n
  refine ⟨row, col,
    (Set.ncard_pos (Set.toFinite _)).mpr (g3V2_nonempty (by omega)),
    (Set.ncard_pos (Set.toFinite _)).mpr (g3V3_inter_evenPartY_nonempty (by omega)),
    (Set.ncard_pos (Set.toFinite _)).mpr (g3V1_nonempty (by omega)),
    (Set.ncard_pos (Set.toFinite _)).mpr (g3V3_inter_evenPartX_nonempty (by omega)),
    hrV2, hrV3, hcV1, hcV3, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, ?_⟩
  · simp only [biadjMatrix_apply, Function.comp_apply, Equiv.symm_apply_apply]
    have hnot : ¬ (primeMultipleMissingGraph 3 n).Adj (row (.inl i)).1 (col (.inl j)).1 :=
      g3V1_union_g3V2_isIndepSet n (Set.mem_union_right _ (hrV2 i))
        (Set.mem_union_left _ (hcV1 j)) fun heq ↦ Set.disjoint_left.mp
          (disjoint_evenPartX_evenPartY n) (g3V1_subset_evenPartX n (hcV1 j))
          (heq ▸ (row (.inl i)).2)
    simp only [hnot, ↓reduceIte]
  · simp only [biadjMatrix_apply, Function.comp_apply, Equiv.symm_apply_apply]
    simp only [(g3_adj_v3_v2 ⟨hcV3 j, (col (.inr j)).2⟩ (hrV2 i)).symm, ↓reduceIte]
  · simp only [biadjMatrix_apply, Function.comp_apply, Equiv.symm_apply_apply]
    simp only [g3_adj_v3_v1 ⟨hrV3 i, (row (.inr i)).2⟩ (hcV1 j), ↓reduceIte]
  · rw [isPathMatrix_iff]
    rcases hpath with ⟨hsz, hadj⟩ | ⟨hsz, hadj⟩
    · exact Or.inl ⟨hsz, fun i j ↦ by
        simp only [Matrix.of_apply, biadjMatrix_apply, Function.comp_apply,
          Equiv.symm_apply_apply, hadj i j]⟩
    · exact Or.inr ⟨hsz, fun i j ↦ by
        simp only [Matrix.of_apply, biadjMatrix_apply, Function.comp_apply,
          Equiv.symm_apply_apply, hadj i j]⟩

/-- Explicit row ordering `[6, 18, 30, 34, 22, 10, 2, 14, 26]` of `evenPartY 18` for `G(3, 18)`. -/
def table1RowG318 (i : Fin 9) : evenVertexSet 18 :=
  match i.val with
  | 0 => ⟨6, by decide⟩  | 1 => ⟨18, by decide⟩ | 2 => ⟨30, by decide⟩
  | 3 => ⟨34, by decide⟩ | 4 => ⟨22, by decide⟩ | 5 => ⟨10, by decide⟩
  | 6 => ⟨2, by decide⟩  | 7 => ⟨14, by decide⟩ | _ => ⟨26, by decide⟩

/-- Definitional expansion of `table1RowG318`. -/
theorem table1RowG318_def (i : Fin 9) :
    table1RowG318 i =
      match i.val with
      | 0 => ⟨6, by decide⟩  | 1 => ⟨18, by decide⟩ | 2 => ⟨30, by decide⟩
      | 3 => ⟨34, by decide⟩ | 4 => ⟨22, by decide⟩ | 5 => ⟨10, by decide⟩
      | 6 => ⟨2, by decide⟩  | 7 => ⟨14, by decide⟩ | _ => ⟨26, by decide⟩ :=
  rfl

/-- Explicit column ordering `[12, 24, 36, 28, 16, 4, 8, 20, 32]` of `evenPartX 18` for
`G(3, 18)`. -/
def table1ColG318 (j : Fin 9) : evenVertexSet 18 :=
  match j.val with
  | 0 => ⟨12, by decide⟩ | 1 => ⟨24, by decide⟩ | 2 => ⟨36, by decide⟩
  | 3 => ⟨28, by decide⟩ | 4 => ⟨16, by decide⟩ | 5 => ⟨4, by decide⟩
  | 6 => ⟨8, by decide⟩  | 7 => ⟨20, by decide⟩ | _ => ⟨32, by decide⟩

/-- Definitional expansion of `table1ColG318`. -/
theorem table1ColG318_def (j : Fin 9) :
    table1ColG318 j =
      match j.val with
      | 0 => ⟨12, by decide⟩ | 1 => ⟨24, by decide⟩ | 2 => ⟨36, by decide⟩
      | 3 => ⟨28, by decide⟩ | 4 => ⟨16, by decide⟩ | 5 => ⟨4, by decide⟩
      | 6 => ⟨8, by decide⟩  | 7 => ⟨20, by decide⟩ | _ => ⟨32, by decide⟩ :=
  rfl

/-- Row list of the `9 × 9` biadjacency matrix of `G(3, 18)`. -/
def table1RowsList : List (List ℕ) :=
  [[0, 0, 0, 1, 1, 1, 1, 1, 1],
   [0, 0, 0, 1, 1, 1, 1, 1, 1],
   [0, 0, 0, 1, 1, 1, 1, 1, 1],
   [1, 1, 1, 1, 0, 0, 0, 0, 0],
   [1, 1, 1, 1, 1, 0, 0, 0, 0],
   [1, 1, 1, 0, 1, 1, 0, 0, 0],
   [1, 1, 1, 0, 0, 1, 1, 0, 0],
   [1, 1, 1, 0, 0, 0, 1, 1, 0],
   [1, 1, 1, 0, 0, 0, 0, 1, 1]]

/-- The explicit `9 × 9` biadjacency matrix of `G(3, 18)` with respect to `table1RowG318` and
`table1ColG318`. -/
def table1MatrixG318 : Matrix (Fin 9) (Fin 9) ℕ :=
  Matrix.of fun i j ↦ (table1RowsList.getD i.val []).getD j.val 0

/-- Entrywise evaluation of `table1MatrixG318`. -/
@[simp]
theorem table1MatrixG318_apply (i j : Fin 9) :
    table1MatrixG318 i j = (table1RowsList.getD i.val []).getD j.val 0 :=
  rfl

/-- Concrete verification of the `9 × 9` biadjacency matrix of `G(3, 18)`: `table1RowG318` and
`table1ColG318` biject `Fin 9` onto `evenPartY 18` and `evenPartX 18`, the biadjacency matrix equals
`table1MatrixG318`, and its bottom-right `6 × 6` block is a path matrix. -/
theorem table1_biadjMatrix_g3_18 :
    Function.Injective table1RowG318 ∧ Set.range table1RowG318 = evenPartY 18 ∧
      Function.Injective table1ColG318 ∧ Set.range table1ColG318 = evenPartX 18 ∧
      biadjMatrix (primeMultipleMissingGraph 3 18) table1RowG318 table1ColG318 =
        table1MatrixG318 ∧
      IsPathMatrix (Matrix.of fun (i j : Fin 6) ↦
        table1MatrixG318 ⟨i.val + 3, by omega⟩ ⟨j.val + 3, by omega⟩) := by
  have hinjR : Function.Injective table1RowG318 := fun i j h ↦ by revert i j h; decide
  have hinjC : Function.Injective table1ColG318 := fun i j h ↦ by revert i j h; decide
  have hsubR : Set.range table1RowG318 ⊆ evenPartY 18 := by
    rintro _ ⟨i, rfl⟩; rw [mem_evenPartY_iff]; revert i; decide
  have hsubC : Set.range table1ColG318 ⊆ evenPartX 18 := by
    rintro _ ⟨j, rfl⟩; rw [mem_evenPartX_iff]; revert j; decide
  refine ⟨hinjR,
    Set.eq_of_subset_of_ncard_le hsubR
      (by rw [Set.ncard_range_of_injective hinjR, Nat.card_fin, ncard_evenPartY]),
    hinjC,
    Set.eq_of_subset_of_ncard_le hsubC
      (by rw [Set.ncard_range_of_injective hinjC, Nat.card_fin, ncard_evenPartX]),
    Matrix.ext fun i j ↦ by rw [biadjMatrix_apply, table1MatrixG318_apply]; revert i j; decide, ?_⟩
  rw [isPathMatrix_iff]
  exact Or.inl ⟨Or.inl rfl, fun i j ↦ by
    rw [Matrix.of_apply, table1MatrixG318_apply]; revert i j; decide⟩

end BiadjacencyThree

end Papers.arxiv_2501_02529
