module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shamik Ghosh, "Prime Multiple Missing Graphs", arXiv:2501.02529,
https://arxiv.org/abs/2501.02529 (published in Intelligent Computing, CompCom 2025, LNNS vol. 1423,
Springer, 2025, DOI: 10.1007/978-3-031-92602-0_11). Original paper copyright (c) 2025 Shamik Ghosh,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Papers.arxiv_2501_02529.GeneralPrimeProperties

/-!
# Structure, Biadjacency, Diameter, and Hamiltonicity of `G(5, n)`

Formalization of Section 5 (`PMMG_ArXive_new.tex`, lines 527–675) and Appendix Table 6
(`\label{thamcycleg5n}`, lines 1037–1069) of Shamik Ghosh, *Prime Multiple Missing Graphs*
(`arXiv:2501.02529`).

## Main declarations

* `Papers.arxiv_2501_02529.g5A`, `Papers.arxiv_2501_02529.g5D`,
  `Papers.arxiv_2501_02529.g5E`, `Papers.arxiv_2501_02529.g5F`,
  `Papers.arxiv_2501_02529.g5B`, `Papers.arxiv_2501_02529.g5C`,
  `Papers.arxiv_2501_02529.g5_structure_of_ten_le`,
  `Papers.arxiv_2501_02529.g5_one_iso_completeGraph`,
  `Papers.arxiv_2501_02529.g5_two_iso_completeGraph`,
  `Papers.arxiv_2501_02529.g5_three_iso_pathGraph`,
  `Papers.arxiv_2501_02529.g5_four_iso_cycleGraph`,
  `Papers.arxiv_2501_02529.g5_five_iso_completeBipartite`,
  `Papers.arxiv_2501_02529.g5_six_iso_completeBipartite`,
  `Papers.arxiv_2501_02529.not_iso_g5_seven_k33`,
  `Papers.arxiv_2501_02529.g5_seven_iso_completeBipartite`,
  `Papers.arxiv_2501_02529.g5_eight_eq_completeBipartite_sdiff_one_edge`,
  `Papers.arxiv_2501_02529.g5_nine_eq_completeBipartite_sdiff_two_disjoint_edges`:
  structure of `G(5, n)` for `n ≥ 10`, small-graph classifications (`1 ≤ n ≤ 9`), and
  counterexample/repair for `G(5, 7)`.
* `Papers.arxiv_2501_02529.ex530_pmmgOddSet_eq`,
  `Papers.arxiv_2501_02529.g5_biadjMatrix_block_form`,
  `Papers.arxiv_2501_02529.table2RowG530`, `Papers.arxiv_2501_02529.table2ColG530`,
  `Papers.arxiv_2501_02529.table2MatrixG530`,
  `Papers.arxiv_2501_02529.table2_biadjMatrix_g5_30`:
  odd set of `G(5, 30)`, `3 × 3` block form of the biadjacency matrix of `G(5, n)`, and explicit
  `15 × 15` biadjacency matrix of `G(5, 30)`.
* `Papers.arxiv_2501_02529.connected_primeMultipleMissingGraph_five`,
  `Papers.arxiv_2501_02529.ediam_primeMultipleMissingGraph_five_le`,
  `Papers.arxiv_2501_02529.diam_primeMultipleMissingGraph_five_le`,
  `Papers.arxiv_2501_02529.ediam_primeMultipleMissingGraph_five_six`,
  `Papers.arxiv_2501_02529.ediam_primeMultipleMissingGraph_five_seven`,
  `Papers.arxiv_2501_02529.ediam_primeMultipleMissingGraph_five_eq_three`,
  `Papers.arxiv_2501_02529.isHamiltonian_primeMultipleMissingGraph_five`,
  `Papers.arxiv_2501_02529.hasHamiltonianPath_primeMultipleMissingGraph_five`,
  `Papers.arxiv_2501_02529.not_valid_printed_table6_g5_four`,
  `Papers.arxiv_2501_02529.table6ClosedCycleG5`,
  `Papers.arxiv_2501_02529.checkClosedHamCyclePmmg_table6ClosedCycleG5`:
  connectedness, exact diameter threshold, Hamiltonicity, and explicit cycle verification
  (`4 ≤ n ≤ 38`) for `G(5, n)`.

## Source correspondence

* Section 5, Example (lines 534–536): `ex530_pmmgOddSet_eq`.
* `\label{thmg5n}` (Section 5, line 545): `g5_structure_of_ten_le`,
  `g5_one_iso_completeGraph` through `g5_nine_eq_completeBipartite_sdiff_two_disjoint_edges`.
* Section 5, line 565: `g5_biadjMatrix_block_form`.
* Table 2 (`\label{tgd530}`, lines 585–610): `table2RowG530`, `table2ColG530`,
  `table2MatrixG530`, `table2_biadjMatrix_g5_30`.
* Section 5, line 613: `connected_primeMultipleMissingGraph_five`,
  `ediam_primeMultipleMissingGraph_five_le`, `diam_primeMultipleMissingGraph_five_le`,
  `ediam_primeMultipleMissingGraph_five_six`, `ediam_primeMultipleMissingGraph_five_seven`,
  `ediam_primeMultipleMissingGraph_five_eq_three`.
* `\label{thmham5}` (Section 5, line 623) and Appendix Table 6 (`\label{thamcycleg5n}`,
  lines 1037–1069): `isHamiltonian_primeMultipleMissingGraph_five`,
  `hasHamiltonianPath_primeMultipleMissingGraph_five`, `not_valid_printed_table6_g5_four`,
  `table6ClosedCycleG5`, `checkClosedHamCyclePmmg_table6ClosedCycleG5`.

## Formalization Notes

* Line 546 asserts `G(5, 7) ≅ K_{3, 3}`. Since `G(5, 7)` has `7` vertices
  and `K_{3, 3}` has `6` vertices, this is impossible (`not_iso_g5_seven_k33`);
  in fact `G(5, 7) ≅ K_{3, 4}` (`g5_seven_iso_completeBipartite`).
* Line 620 remarks that the diameter of `G(5, n)` is `3` for `n ≥ 6` via `(10, 4, 2, 20)`.
  Since `20` lies outside `G(5, 6)` and `G(5, 7)`, and `G(5, 6) ≅ K_{3, 3}`,
  `G(5, 7) ≅ K_{3, 4}`, both have extended diameter `2`
  (`ediam_primeMultipleMissingGraph_five_six`, `ediam_primeMultipleMissingGraph_five_seven`),
  while `ediam (G(5, n)) = 3` holds for all `n ≥ 8`
  (`ediam_primeMultipleMissingGraph_five_eq_three`).
* In Appendix Table 6 (`\label{thamcycleg5n}`, line 1040), the `n = 4` entry prints
  `(2, 4, 6, 8, 10)` with `10 ∉ evenVertexSet 4` (`not_valid_printed_table6_g5_four`) rather
  than closing at `2` via `(2, 4, 6, 8, 2)`.
-/

@[expose] public section

namespace Papers.arxiv_2501_02529

open SimpleGraph

section SectionFiveG5

/-- The independent block `A = { x ∈ X | x % 5 = 0 }` of `G(5, n)`. -/
def g5A (n : ℕ) : Set (evenVertexSet n) := pmmgIndepX 5 n

theorem g5A_def (n : ℕ) : g5A n = pmmgIndepX 5 n := rfl

@[simp, grind =]
theorem mem_g5A_iff (n : ℕ) (v : evenVertexSet n) : v ∈ g5A n ↔ v.1 % 5 = 0 ∧ v.1 % 4 = 0 := Iff.rfl

/-- The independent block `F = { y ∈ Y | y % 5 = 0 }` of `G(5, n)`. -/
def g5F (n : ℕ) : Set (evenVertexSet n) := pmmgIndepY 5 n

theorem g5F_def (n : ℕ) : g5F n = pmmgIndepY 5 n := rfl

@[simp, grind =]
theorem mem_g5F_iff (n : ℕ) (v : evenVertexSet n) : v ∈ g5F n ↔ v.1 % 5 = 0 ∧ v.1 % 4 = 2 := Iff.rfl

/-- The `X`-slice `D = { x ∈ X | x % 5 = 1 ∨ x % 5 = 4 }` of the first special path in `G(5, n)`. -/
def g5D (n : ℕ) : Set (evenVertexSet n) := pmmgSpecialPathSet 5 n 1 ∩ evenPartX n

theorem g5D_def (n : ℕ) : g5D n = pmmgSpecialPathSet 5 n 1 ∩ evenPartX n := rfl

@[simp, grind =]
theorem mem_g5D_iff (n : ℕ) (v : evenVertexSet n) :
    v ∈ g5D n ↔ (v.1 % 5 = 1 ∨ v.1 % 5 = 4) ∧ v.1 % 4 = 0 := Iff.rfl

/-- The `Y`-slice `B = { y ∈ Y | y % 5 = 1 ∨ y % 5 = 4 }` of the first special path in `G(5, n)`. -/
def g5B (n : ℕ) : Set (evenVertexSet n) := pmmgSpecialPathSet 5 n 1 ∩ evenPartY n

theorem g5B_def (n : ℕ) : g5B n = pmmgSpecialPathSet 5 n 1 ∩ evenPartY n := rfl

@[simp, grind =]
theorem mem_g5B_iff (n : ℕ) (v : evenVertexSet n) :
    v ∈ g5B n ↔ (v.1 % 5 = 1 ∨ v.1 % 5 = 4) ∧ v.1 % 4 = 2 := Iff.rfl

/-- The `X`-slice `E = { x ∈ X | x % 5 = 2 ∨ x % 5 = 3 }` of the second special path in
`G(5, n)`. -/
def g5E (n : ℕ) : Set (evenVertexSet n) := pmmgSpecialPathSet 5 n 2 ∩ evenPartX n

theorem g5E_def (n : ℕ) : g5E n = pmmgSpecialPathSet 5 n 2 ∩ evenPartX n := rfl

@[simp, grind =]
theorem mem_g5E_iff (n : ℕ) (v : evenVertexSet n) :
    v ∈ g5E n ↔ (v.1 % 5 = 2 ∨ v.1 % 5 = 3) ∧ v.1 % 4 = 0 := Iff.rfl

/-- The `Y`-slice `C = { y ∈ Y | y % 5 = 2 ∨ y % 5 = 3 }` of the second special path in
`G(5, n)`. -/
def g5C (n : ℕ) : Set (evenVertexSet n) := pmmgSpecialPathSet 5 n 2 ∩ evenPartY n

theorem g5C_def (n : ℕ) : g5C n = pmmgSpecialPathSet 5 n 2 ∩ evenPartY n := rfl

@[simp, grind =]
theorem mem_g5C_iff (n : ℕ) (v : evenVertexSet n) :
    v ∈ g5C n ↔ (v.1 % 5 = 2 ∨ v.1 % 5 = 3) ∧ v.1 % 4 = 2 := Iff.rfl

private lemma g5_part_sets (n : ℕ) :
    evenPartX n = g5A n ∪ g5D n ∪ g5E n ∧ evenPartY n = g5F n ∪ g5B n ∪ g5C n ∧
      Disjoint (g5A n) (g5D n) ∧ Disjoint (g5A n) (g5E n) ∧ Disjoint (g5D n) (g5E n) ∧
      Disjoint (g5F n) (g5B n) ∧ Disjoint (g5F n) (g5C n) ∧ Disjoint (g5B n) (g5C n) ∧
      g5B n ∪ g5D n = pmmgSpecialPathSet 5 n 1 ∧ g5C n ∪ g5E n = pmmgSpecialPathSet 5 n 2 ∧
      g5A n ∪ g5F n = pmmgIndepSet 5 n := by
  have hdisj : ∀ {S T : Set (evenVertexSet n)},
      (∀ v, v ∈ S → v ∈ T → False) → Disjoint S T := fun h ↦ Set.disjoint_left.mpr h
  refine ⟨?_, ?_,
    hdisj fun v h1 h2 ↦ by rw [mem_g5A_iff] at h1; rw [mem_g5D_iff] at h2; omega,
    hdisj fun v h1 h2 ↦ by rw [mem_g5A_iff] at h1; rw [mem_g5E_iff] at h2; omega,
    hdisj fun v h1 h2 ↦ by rw [mem_g5D_iff] at h1; rw [mem_g5E_iff] at h2; omega,
    hdisj fun v h1 h2 ↦ by rw [mem_g5F_iff] at h1; rw [mem_g5B_iff] at h2; omega,
    hdisj fun v h1 h2 ↦ by rw [mem_g5F_iff] at h1; rw [mem_g5C_iff] at h2; omega,
    hdisj fun v h1 h2 ↦ by rw [mem_g5B_iff] at h1; rw [mem_g5C_iff] at h2; omega,
    ?_, ?_, ?_⟩
  · ext v; simp only [Set.mem_union, mem_evenPartX_iff, mem_g5A_iff, mem_g5D_iff, mem_g5E_iff]
    omega
  · ext v; simp only [Set.mem_union, mem_evenPartY_iff, mem_g5F_iff, mem_g5B_iff, mem_g5C_iff]
    omega
  · ext v; have hv := Nat.even_iff.mp ((mem_evenVertexSet_iff n v.1).mp v.2).1
    simp only [Set.mem_union, mem_g5B_iff, mem_g5D_iff, mem_pmmgSpecialPathSet_iff]; omega
  · ext v; have hv := Nat.even_iff.mp ((mem_evenVertexSet_iff n v.1).mp v.2).1
    simp only [Set.mem_union, mem_g5C_iff, mem_g5E_iff, mem_pmmgSpecialPathSet_iff]; omega
  · rw [g5A_def, g5F_def, pmmgIndepX_union_pmmgIndepY]

/-- Structural decomposition of `G(5, n)` for `n ≥ 10`: `G(5, n)` is bipartite with nonempty
tripartitions `X = A ∪ D ∪ E` and `Y = F ∪ B ∪ C`, independent set `A ∪ F`, two induced paths
`B ∪ D` and `C ∪ E`, and complete bipartite adjacency across `{A, B}`, `{A, C}`, `{D, C}`,
`{D, F}`, `{E, F}`, and `{B, E}`. -/
theorem g5_structure_of_ten_le {n : ℕ} (hn : 10 ≤ n) :
    (primeMultipleMissingGraph 5 n).IsBipartiteWith (evenPartX n) (evenPartY n) ∧
      (g5A n).Nonempty ∧ (g5B n).Nonempty ∧ (g5C n).Nonempty ∧
      (g5D n).Nonempty ∧ (g5E n).Nonempty ∧ (g5F n).Nonempty ∧
      evenPartX n = g5A n ∪ g5D n ∪ g5E n ∧ evenPartY n = g5F n ∪ g5B n ∪ g5C n ∧
      (primeMultipleMissingGraph 5 n).IsIndepSet (g5A n ∪ g5F n) ∧
      Nonempty (((primeMultipleMissingGraph 5 n).induce (g5B n ∪ g5D n)) ≃g
        pathGraph (g5B n ∪ g5D n).ncard) ∧
      Nonempty (((primeMultipleMissingGraph 5 n).induce (g5C n ∪ g5E n)) ≃g
        pathGraph (g5C n ∪ g5E n).ncard) ∧
      (∀ a ∈ g5A n, ∀ b ∈ g5B n, (primeMultipleMissingGraph 5 n).Adj a b) ∧
      (∀ a ∈ g5A n, ∀ c ∈ g5C n, (primeMultipleMissingGraph 5 n).Adj a c) ∧
      (∀ d ∈ g5D n, ∀ c ∈ g5C n, (primeMultipleMissingGraph 5 n).Adj d c) ∧
      (∀ d ∈ g5D n, ∀ f ∈ g5F n, (primeMultipleMissingGraph 5 n).Adj d f) ∧
      (∀ e ∈ g5E n, ∀ f ∈ g5F n, (primeMultipleMissingGraph 5 n).Adj e f) ∧
      (∀ b ∈ g5B n, ∀ e ∈ g5E n, (primeMultipleMissingGraph 5 n).Adj b e) := by
  have hp5 := Nat.prime_five
  have hodd5 : Odd 5 := by decide
  obtain ⟨hX, hY, _, _, _, _, _, _, hBD, hCE, hAF⟩ := g5_part_sets n
  refine ⟨isBipartiteWith_primeMultipleMissingGraph 5 n,
    ⟨⟨20, ⟨by decide, by decide, by omega⟩⟩, (mem_g5A_iff n _).mpr (by dsimp; decide)⟩,
    ⟨⟨6, ⟨by decide, by decide, by omega⟩⟩, (mem_g5B_iff n _).mpr (by dsimp; decide)⟩,
    ⟨⟨2, ⟨by decide, by decide, by omega⟩⟩, (mem_g5C_iff n _).mpr (by dsimp; decide)⟩,
    ⟨⟨4, ⟨by decide, by decide, by omega⟩⟩, (mem_g5D_iff n _).mpr (by dsimp; decide)⟩,
    ⟨⟨8, ⟨by decide, by decide, by omega⟩⟩, (mem_g5E_iff n _).mpr (by dsimp; decide)⟩,
    ⟨⟨10, ⟨by decide, by decide, by omega⟩⟩, (mem_g5F_iff n _).mpr (by dsimp; decide)⟩, hX, hY,
    hAF ▸ isIndepSet_pmmgIndepSet hp5 hodd5 n,
    hBD ▸ induce_pmmgSpecialPathSet_iso_pathGraph hp5 hodd5 n 1 (by decide) (by decide),
    hCE ▸ induce_pmmgSpecialPathSet_iso_pathGraph hp5 hodd5 n 2 (by decide) (by decide),
    fun a ha b hb ↦ adj_of_mem_pmmgIndepSet_of_mem_pmmgSpecialPathSet hp5 hodd5 (by decide)
      (by decide) (hAF ▸ .inl ha) hb.1 (.inl ⟨ha.2, hb.2⟩),
    fun a ha c hc ↦ adj_of_mem_pmmgIndepSet_of_mem_pmmgSpecialPathSet hp5 hodd5 (by decide)
      (by decide) (hAF ▸ .inl ha) hc.1 (.inl ⟨ha.2, hc.2⟩),
    fun d hd c hc ↦ adj_of_mem_pmmgSpecialPathSet_of_ne hp5 hodd5 (by decide) (by decide)
      (by decide) (by decide) (by decide) hd.1 hc.1 (.inl ⟨hd.2, hc.2⟩),
    fun d hd f hf ↦ (adj_of_mem_pmmgIndepSet_of_mem_pmmgSpecialPathSet hp5 hodd5 (by decide)
      (by decide) (hAF ▸ .inr hf) hd.1 (.inr ⟨hf.2, hd.2⟩)).symm,
    fun e he f hf ↦ (adj_of_mem_pmmgIndepSet_of_mem_pmmgSpecialPathSet hp5 hodd5 (by decide)
      (by decide) (hAF ▸ .inr hf) he.1 (.inr ⟨hf.2, he.2⟩)).symm,
    fun b hb e he ↦ adj_of_mem_pmmgSpecialPathSet_of_ne hp5 hodd5 (by decide) (by decide)
      (by decide) (by decide) (by decide) hb.1 he.1 (.inr ⟨hb.2, he.2⟩)⟩

/-- `G(5, 1)` is isomorphic to `K₁`. -/
theorem g5_one_iso_completeGraph :
    Nonempty (primeMultipleMissingGraph 5 1 ≃g (⊤ : SimpleGraph (Fin 1))) :=
  ⟨{ toEquiv := evenVertexEquivFin 1
     map_rel_iff' {a b} := by
       have : Subsingleton (evenVertexSet 1) := (evenVertexEquivFin 1).subsingleton
       simp [Subsingleton.elim a b] }⟩

/-- `G(5, 2)` is isomorphic to `K₂`. -/
theorem g5_two_iso_completeGraph :
    Nonempty (primeMultipleMissingGraph 5 2 ≃g (⊤ : SimpleGraph (Fin 2))) :=
  ⟨{ toEquiv := evenVertexEquivFin 2
     map_rel_iff' {a b} := by
       obtain ⟨i, rfl⟩ := (evenVertexEquivFin 2).symm.surjective a
       obtain ⟨j, rfl⟩ := (evenVertexEquivFin 2).symm.surjective b
       revert i j; decide }⟩

/-- `G(5, 3)` is isomorphic to `P₃`. -/
theorem g5_three_iso_pathGraph :
    Nonempty (primeMultipleMissingGraph 5 3 ≃g pathGraph 3) :=
  ⟨{ toEquiv := evenVertexEquivFin 3
     map_rel_iff' {a b} := by
       obtain ⟨i, rfl⟩ := (evenVertexEquivFin 3).symm.surjective a
       obtain ⟨j, rfl⟩ := (evenVertexEquivFin 3).symm.surjective b
       revert i j; decide }⟩

/-- `G(5, 4)` is isomorphic to `C₄`. -/
theorem g5_four_iso_cycleGraph :
    Nonempty (primeMultipleMissingGraph 5 4 ≃g cycleGraph 4) :=
  ⟨{ toEquiv := evenVertexEquivFin 4
     map_rel_iff' {a b} := by
       obtain ⟨i, rfl⟩ := (evenVertexEquivFin 4).symm.surjective a
       obtain ⟨j, rfl⟩ := (evenVertexEquivFin 4).symm.surjective b
       revert i j; decide }⟩

/-- `G(5, 5)` is isomorphic to `K_{2, 3}`. -/
theorem g5_five_iso_completeBipartite :
    Nonempty (primeMultipleMissingGraph 5 5 ≃g completeBipartiteGraph (Fin 2) (Fin 3)) :=
  ⟨(primeMultipleMissingGraph_eq_completeBipartiteEvenGraph (p := 5) (n := 5) (by decide)
    (by decide)).symm ▸ completeBipartiteEvenGraphIsoFin 5⟩

/-- `G(5, 6)` is isomorphic to `K_{3, 3}`. -/
theorem g5_six_iso_completeBipartite :
    Nonempty (primeMultipleMissingGraph 5 6 ≃g completeBipartiteGraph (Fin 3) (Fin 3)) :=
  ⟨(primeMultipleMissingGraph_eq_completeBipartiteEvenGraph (p := 5) (n := 6) (by decide)
    (by decide)).symm ▸ completeBipartiteEvenGraphIsoFin 6⟩

/-- `G(5, 7)` is not isomorphic to `K_{3, 3}` because `G(5, 7)` has `7` vertices whereas
`K_{3, 3}` has `6`. -/
theorem not_iso_g5_seven_k33 :
    IsEmpty (primeMultipleMissingGraph 5 7 ≃g completeBipartiteGraph (Fin 3) (Fin 3)) :=
  ⟨fun e ↦ by
    have hcard := Fintype.card_congr e.toEquiv
    rw [card_evenVertexSet, Fintype.card_sum, Fintype.card_fin] at hcard
    omega⟩

/-- Repaired classification: `G(5, 7)` is isomorphic to `K_{3, 4}`. -/
theorem g5_seven_iso_completeBipartite :
    Nonempty (primeMultipleMissingGraph 5 7 ≃g completeBipartiteGraph (Fin 3) (Fin 4)) :=
  ⟨(primeMultipleMissingGraph_eq_completeBipartiteEvenGraph (p := 5) (n := 7) (by decide)
    (by decide)).symm ▸ completeBipartiteEvenGraphIsoFin 7⟩

/-- `G(5, 8)` equals `K_{4, 4}` (modeled on `evenVertexSet 8`) minus the single edge `{16, 14}`. -/
theorem g5_eight_eq_completeBipartite_sdiff_one_edge :
    primeMultipleMissingGraph 5 8 =
      (completeBipartiteEvenGraph 8).deleteEdges {s(⟨16, by decide⟩, ⟨14, by decide⟩)} ∧
    s(⟨16, by decide⟩, ⟨14, by decide⟩) ∈ (completeBipartiteEvenGraph 8).edgeSet ∧
    Nonempty (completeBipartiteEvenGraph 8 ≃g completeBipartiteGraph (Fin 4) (Fin 4)) := by
  refine ⟨?_, by decide, ⟨completeBipartiteEvenGraphIsoFin 8⟩⟩
  ext u v
  obtain ⟨i, rfl⟩ := (evenVertexEquivFin 8).symm.surjective u
  obtain ⟨j, rfl⟩ := (evenVertexEquivFin 8).symm.surjective v
  revert i j; decide

/-- `G(5, 9)` equals `K_{4, 5}` (modeled on `evenVertexSet 9`) minus the two vertex-disjoint edges
`{12, 18}` and `{16, 14}`. -/
theorem g5_nine_eq_completeBipartite_sdiff_two_disjoint_edges :
    primeMultipleMissingGraph 5 9 = (completeBipartiteEvenGraph 9).deleteEdges
      {s(⟨12, by decide⟩, ⟨18, by decide⟩), s(⟨16, by decide⟩, ⟨14, by decide⟩)} ∧
    s(⟨12, by decide⟩, ⟨18, by decide⟩) ∈ (completeBipartiteEvenGraph 9).edgeSet ∧
    s(⟨16, by decide⟩, ⟨14, by decide⟩) ∈ (completeBipartiteEvenGraph 9).edgeSet ∧
    Disjoint ({⟨12, by decide⟩, ⟨18, by decide⟩} : Finset (evenVertexSet 9))
      {⟨16, by decide⟩, ⟨14, by decide⟩} ∧
    Nonempty (completeBipartiteEvenGraph 9 ≃g completeBipartiteGraph (Fin 4) (Fin 5)) := by
  refine ⟨?_, by decide, by decide, by decide, ⟨completeBipartiteEvenGraphIsoFin 9⟩⟩
  ext u v
  obtain ⟨i, rfl⟩ := (evenVertexEquivFin 9).symm.surjective u
  obtain ⟨j, rfl⟩ := (evenVertexEquivFin 9).symm.surjective v
  revert i j; decide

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
    intro k; induction k with
    | zero => exact fun _ ↦ ⟨fun hX ↦ ⟨fun _ ↦ hX, fun h1 ↦ by omega⟩,
        fun hY ↦ ⟨fun _ ↦ hY, fun h1 ↦ by omega⟩⟩
    | succ k ih =>
      intro hk; obtain ⟨ihX, ihY⟩ := ih (by omega)
      have hadj : G.Adj (e ⟨k, by omega⟩).1 (e ⟨k + 1, hk⟩).1 :=
        e.map_adj_iff.mpr ((pathGraph_adj).mpr (.inl rfl))
      exact ⟨fun h0 ↦ ⟨fun _ ↦ hB.mem_of_mem_adj' ((ihX h0).2 (by omega)) hadj.symm,
          fun _ ↦ hB.mem_of_mem_adj ((ihX h0).1 (by omega)) hadj⟩,
        fun h0 ↦ ⟨fun _ ↦ hB.mem_of_mem_adj ((ihY h0).2 (by omega)) hadj,
          fun _ ↦ hB.mem_of_mem_adj' ((ihY h0).1 (by omega)) hadj.symm⟩⟩
  exact ⟨fun hX k ↦ (step k.val k.isLt).1 hX, fun hY k ↦ (step k.val k.isLt).2 hY⟩

private lemma g5PathSliceEquiv (n r : ℕ) (hr1 : 1 ≤ r) (hr2 : 2 * r < 5) :
    let P := pmmgSpecialPathSet 5 n r
    let PY := P ∩ evenPartY n
    let PX := P ∩ evenPartX n
    ∃ (eY : Fin PY.ncard ≃ PY) (eX : Fin PX.ncard ≃ PX),
      ((PY.ncard = PX.ncard ∨ PY.ncard = PX.ncard + 1) ∧
        ∀ i j, (primeMultipleMissingGraph 5 n).Adj (eY i).1 (eX j).1 ↔
          i.val = j.val ∨ i.val = j.val + 1) ∨
      ((PX.ncard = PY.ncard ∨ PX.ncard = PY.ncard + 1) ∧
        ∀ i j, (primeMultipleMissingGraph 5 n).Adj (eY i).1 (eX j).1 ↔
          j.val = i.val ∨ j.val = i.val + 1) := by
  classical
  set P := pmmgSpecialPathSet 5 n r; set PY := P ∩ evenPartY n; set PX := P ∩ evenPartX n
  obtain ⟨e₀⟩ := induce_pmmgSpecialPathSet_iso_pathGraph Nat.prime_five (by decide) n r hr1 hr2
  let e : pathGraph P.ncard ≃g (primeMultipleMissingGraph 5 n).induce P := e₀.symm
  set m := P.ncard
  by_cases hm : m = 0
  · have hm0 : P = ∅ := (Set.ncard_eq_zero P.toFinite).mp hm
    have hY0 : PY.ncard = 0 := by
      rw [Set.ncard_eq_zero, Set.eq_empty_iff_forall_notMem]; simp [PY, hm0]
    have hX0 : PX.ncard = 0 := by
      rw [Set.ncard_eq_zero, Set.eq_empty_iff_forall_notMem]; simp [PX, hm0]
    exact ⟨⟨fun i ↦ Fin.elim0 (hY0 ▸ i), fun y ↦ Fin.elim0 (hm ▸ e.symm ⟨y.1, y.2.1⟩),
        fun i ↦ Fin.elim0 (hY0 ▸ i), fun y ↦ Fin.elim0 (hm ▸ e.symm ⟨y.1, y.2.1⟩)⟩,
      ⟨fun j ↦ Fin.elim0 (hX0 ▸ j), fun x ↦ Fin.elim0 (hm ▸ e.symm ⟨x.1, x.2.1⟩),
        fun j ↦ Fin.elim0 (hX0 ▸ j), fun x ↦ Fin.elim0 (hm ▸ e.symm ⟨x.1, x.2.1⟩)⟩,
      .inl ⟨.inl (hY0.trans hX0.symm), fun i ↦ Fin.elim0 (hY0 ▸ i)⟩⟩
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    have hpar := path_bipartite_parity (isBipartiteWith_primeMultipleMissingGraph 5 n) e hm_pos
    have mkSlice : ∀ (Q : Set (evenVertexSet n)) (k : ℕ) (f : Fin k → Fin m),
        Function.Injective f → (∀ i, (e (f i)).1 ∈ Q) →
        (∀ y : (P ∩ Q : Set (evenVertexSet n)), ∃ i, f i = e.symm ⟨y.1, y.2.1⟩) →
        ∃ (hk : k = (P ∩ Q).ncard) (eQ : Fin (P ∩ Q).ncard ≃ (P ∩ Q : Set (evenVertexSet n))),
          ∀ i, (eQ i).1 = (e (f (finCongr hk.symm i))).1 := by
      intro Q k f hf_inj hf_mem hf_surj
      let e₁ : Fin k ≃ (P ∩ Q : Set (evenVertexSet n)) := Equiv.ofBijective
        (fun i ↦ ⟨(e (f i)).1, (e (f i)).2, hf_mem i⟩)
        ⟨fun i₁ i₂ h ↦ hf_inj (e.injective (Subtype.ext
            (congrArg (fun z : (P ∩ Q : Set (evenVertexSet n)) ↦ z.1) h))),
          fun y ↦ by
            obtain ⟨i, hi⟩ := hf_surj y
            exact ⟨i, Subtype.ext (by change (e (f i)).1 = y.1; rw [hi, RelIso.apply_symm_apply])⟩⟩
      have hk : k = (P ∩ Q).ncard := by
        rw [← Nat.card_coe_set_eq, ← Nat.card_congr e₁, Nat.card_fin]
      exact ⟨hk, (finCongr hk.symm).trans e₁, fun i ↦ rfl⟩
    have hcov0 := Set.mem_union _ _ _ |>.mp
      ((evenPartX_union_evenPartY n).symm ▸ Set.mem_univ (e ⟨0, hm_pos⟩).1)
    rcases hcov0 with h0X | h0Y
    · have hparX := hpar.1 h0X
      obtain ⟨hY_eq, eY, heY⟩ := mkSlice (evenPartY n) (m / 2)
        (fun i ↦ ⟨2 * i.val + 1, by omega⟩)
        (fun i₁ i₂ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun i ↦ (hparX _).2 (by dsimp; omega))
        (fun y ↦ by
          have hk := (e.symm ⟨y.1, y.2.1⟩).isLt
          have hmod : (e.symm ⟨y.1, y.2.1⟩).val % 2 = 1 := by
            by_contra h0; have hm1 := (hparX (e.symm ⟨y.1, y.2.1⟩)).1 (by omega)
            rw [RelIso.apply_symm_apply] at hm1
            exact Set.disjoint_left.mp (disjoint_evenPartX_evenPartY n) hm1 y.2.2
          exact ⟨⟨(e.symm ⟨y.1, y.2.1⟩).val / 2, by omega⟩, Fin.ext (by dsimp; omega)⟩)
      obtain ⟨hX_eq, eX, heX⟩ := mkSlice (evenPartX n) ((m + 1) / 2)
        (fun j ↦ ⟨2 * j.val, by omega⟩)
        (fun j₁ j₂ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun j ↦ (hparX _).1 (by dsimp; omega))
        (fun x ↦ by
          have hk := (e.symm ⟨x.1, x.2.1⟩).isLt
          have hmod : (e.symm ⟨x.1, x.2.1⟩).val % 2 = 0 := by
            by_contra h1; have hm1 := (hparX (e.symm ⟨x.1, x.2.1⟩)).2 (by omega)
            rw [RelIso.apply_symm_apply] at hm1
            exact Set.disjoint_right.mp (disjoint_evenPartX_evenPartY n) hm1 x.2.2
          exact ⟨⟨(e.symm ⟨x.1, x.2.1⟩).val / 2, by omega⟩, Fin.ext (by dsimp; omega)⟩)
      refine ⟨eY, eX, .inr ⟨by omega, fun i j ↦ ?_⟩⟩
      rw [heY i, heX j]
      have hadj := e.map_adj_iff (v := ⟨2 * (finCongr hY_eq.symm i).val + 1, by omega⟩)
        (w := ⟨2 * (finCongr hX_eq.symm j).val, by omega⟩)
      change (primeMultipleMissingGraph 5 n).Adj (e _).1 (e _).1 ↔ _
      rw [← (induce_adj : ((primeMultipleMissingGraph 5 n).induce P).Adj _ _ ↔ _), hadj,
        pathGraph_adj]
      simp only [finCongr_apply, Fin.val_cast]; omega
    · have hparY := hpar.2 h0Y
      obtain ⟨hY_eq, eY, heY⟩ := mkSlice (evenPartY n) ((m + 1) / 2)
        (fun i ↦ ⟨2 * i.val, by omega⟩)
        (fun i₁ i₂ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun i ↦ (hparY _).1 (by dsimp; omega))
        (fun y ↦ by
          have hk := (e.symm ⟨y.1, y.2.1⟩).isLt
          have hmod : (e.symm ⟨y.1, y.2.1⟩).val % 2 = 0 := by
            by_contra h1; have hm1 := (hparY (e.symm ⟨y.1, y.2.1⟩)).2 (by omega)
            rw [RelIso.apply_symm_apply] at hm1
            exact Set.disjoint_left.mp (disjoint_evenPartX_evenPartY n) hm1 y.2.2
          exact ⟨⟨(e.symm ⟨y.1, y.2.1⟩).val / 2, by omega⟩, Fin.ext (by dsimp; omega)⟩)
      obtain ⟨hX_eq, eX, heX⟩ := mkSlice (evenPartX n) (m / 2)
        (fun j ↦ ⟨2 * j.val + 1, by omega⟩)
        (fun j₁ j₂ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun j ↦ (hparY _).2 (by dsimp; omega))
        (fun x ↦ by
          have hk := (e.symm ⟨x.1, x.2.1⟩).isLt
          have hmod : (e.symm ⟨x.1, x.2.1⟩).val % 2 = 1 := by
            by_contra h0; have hm1 := (hparY (e.symm ⟨x.1, x.2.1⟩)).1 (by omega)
            rw [RelIso.apply_symm_apply] at hm1
            exact Set.disjoint_right.mp (disjoint_evenPartX_evenPartY n) hm1 x.2.2
          exact ⟨⟨(e.symm ⟨x.1, x.2.1⟩).val / 2, by omega⟩, Fin.ext (by dsimp; omega)⟩)
      refine ⟨eY, eX, .inl ⟨by omega, fun i j ↦ ?_⟩⟩
      rw [heY i, heX j]
      have hadj := e.map_adj_iff (v := ⟨2 * (finCongr hY_eq.symm i).val, by omega⟩)
        (w := ⟨2 * (finCongr hX_eq.symm j).val + 1, by omega⟩)
      change (primeMultipleMissingGraph 5 n).Adj (e _).1 (e _).1 ↔ _
      rw [← (induce_adj : ((primeMultipleMissingGraph 5 n).induce P).Adj _ _ ↔ _), hadj,
        pathGraph_adj]
      simp only [finCongr_apply, Fin.val_cast]; omega

/-- **Biadjacency matrix of `G(5, n)`**: the vertices of `evenPartY n` and `evenPartX n` admit
ordered 3-block partitions `(F, B, C)` and `(A, D, E)` so that the biadjacency matrix takes the
block form `[[0, 1, 1], [1, A₁, 1], [1, 1, A₂]]` where `A₁` and `A₂` are path matrices. -/
theorem g5_biadjMatrix_block_form (n : ℕ) :
    let rF := (g5F n).ncard; let rB := (g5B n).ncard; let rC := (g5C n).ncard
    let cA := (g5A n).ncard; let cD := (g5D n).ncard; let cE := (g5E n).ncard
    let eRow : Fin rF ⊕ Fin rB ⊕ Fin rC ≃ Fin (rF + (rB + rC)) :=
      (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv
    let eCol : Fin cA ⊕ Fin cD ⊕ Fin cE ≃ Fin (cA + (cD + cE)) :=
      (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv
    ∃ (row : Fin rF ⊕ Fin rB ⊕ Fin rC ≃ evenPartY n)
      (col : Fin cA ⊕ Fin cD ⊕ Fin cE ≃ evenPartX n),
      (∀ i, (row (.inl i)).1 ∈ g5F n) ∧ (∀ i, (row (.inr (.inl i))).1 ∈ g5B n) ∧
      (∀ i, (row (.inr (.inr i))).1 ∈ g5C n) ∧
      (∀ j, (col (.inl j)).1 ∈ g5A n) ∧ (∀ j, (col (.inr (.inl j))).1 ∈ g5D n) ∧
      (∀ j, (col (.inr (.inr j))).1 ∈ g5E n) ∧
      let M := biadjMatrix (primeMultipleMissingGraph 5 n)
        (Subtype.val ∘ row ∘ eRow.symm) (Subtype.val ∘ col ∘ eCol.symm)
      (∀ i j, M (eRow (.inl i)) (eCol (.inl j)) = 0) ∧
      (∀ i j, M (eRow (.inl i)) (eCol (.inr (.inl j))) = 1) ∧
      (∀ i j, M (eRow (.inl i)) (eCol (.inr (.inr j))) = 1) ∧
      (∀ i j, M (eRow (.inr (.inl i))) (eCol (.inl j)) = 1) ∧
      (∀ i j, M (eRow (.inr (.inl i))) (eCol (.inr (.inr j))) = 1) ∧
      (∀ i j, M (eRow (.inr (.inr i))) (eCol (.inl j)) = 1) ∧
      (∀ i j, M (eRow (.inr (.inr i))) (eCol (.inr (.inl j))) = 1) ∧
      IsPathMatrix (Matrix.of fun i j ↦ M (eRow (.inr (.inl i))) (eCol (.inr (.inl j)))) ∧
      IsPathMatrix (Matrix.of fun i j ↦ M (eRow (.inr (.inr i))) (eCol (.inr (.inr j)))) := by
  classical
  obtain ⟨eB, eD, hBD⟩ := g5PathSliceEquiv n 1 (by decide) (by decide)
  obtain ⟨eC, eE, hCE⟩ := g5PathSliceEquiv n 2 (by decide) (by decide)
  let eF : Fin (g5F n).ncard ≃ g5F n :=
    (Fintype.equivFinOfCardEq (by rw [Set.fintypeCard_eq_ncard])).symm
  let eA : Fin (g5A n).ncard ≃ g5A n :=
    (Fintype.equivFinOfCardEq (by rw [Set.fintypeCard_eq_ncard])).symm
  obtain ⟨hX, hY, hAD, hAE, hDE, hFB, hFC, hBC, _, _, hAF⟩ := g5_part_sets n
  have hp5 := Nat.prime_five
  have hodd5 : Odd 5 := by decide
  let row : Fin (g5F n).ncard ⊕ Fin (g5B n).ncard ⊕ Fin (g5C n).ncard ≃ evenPartY n :=
    { toFun := Sum.elim
        (fun i ↦ ⟨(eF i).1, (mem_evenPartY_iff n _).mpr ((mem_g5F_iff n _).mp (eF i).2).2⟩)
        (Sum.elim (fun i ↦ ⟨(eB i).1, (eB i).2.2⟩) (fun i ↦ ⟨(eC i).1, (eC i).2.2⟩))
      invFun := fun y ↦
        if hyF : y.1 ∈ g5F n then .inl (eF.symm ⟨y.1, hyF⟩)
        else if hyB : y.1 ∈ g5B n then .inr (.inl (eB.symm ⟨y.1, hyB⟩))
        else .inr (.inr (eC.symm ⟨y.1, by
          rcases (Set.ext_iff.mp hY y.1).mp y.2 with (hF | hB) | hC
          · exact absurd hF hyF
          · exact absurd hB hyB
          · exact hC⟩))
      left_inv := fun s ↦ by
        rcases s with i | (i | i)
        · have hf : (eF i).1 ∈ g5F n := (eF i).2
          simp only [Sum.elim_inl, hf, ↓reduceDIte]
          exact congrArg Sum.inl (eF.symm_apply_apply i)
        · have hnf : (eB i).1 ∉ g5F n := Set.disjoint_right.mp hFB (eB i).2
          have hb : (eB i).1 ∈ g5B n := (eB i).2
          simp only [Sum.elim_inr, Sum.elim_inl, hnf, hb, ↓reduceDIte]
          exact congrArg (Sum.inr ∘ Sum.inl) (eB.symm_apply_apply i)
        · have hnf : (eC i).1 ∉ g5F n := Set.disjoint_right.mp hFC (eC i).2
          have hnb : (eC i).1 ∉ g5B n := Set.disjoint_right.mp hBC (eC i).2
          simp only [Sum.elim_inr, hnf, hnb, ↓reduceDIte]
          exact congrArg (Sum.inr ∘ Sum.inr) (eC.symm_apply_apply i)
      right_inv := fun y ↦ Subtype.ext (by
        by_cases hyF : y.1 ∈ g5F n
        · simp only [hyF, ↓reduceDIte]
          have h := congrArg Subtype.val (eF.apply_symm_apply ⟨y.1, hyF⟩); exact h
        · by_cases hyB : y.1 ∈ g5B n
          · simp only [hyF, hyB, ↓reduceDIte]
            have h := congrArg Subtype.val (eB.apply_symm_apply ⟨y.1, hyB⟩); exact h
          · have hyC : y.1 ∈ g5C n := by
              rcases (Set.ext_iff.mp hY y.1).mp y.2 with (hF | hB) | hC
              exacts [absurd hF hyF, absurd hB hyB, hC]
            simp only [hyF, hyB, ↓reduceDIte]
            have h := congrArg Subtype.val (eC.apply_symm_apply ⟨y.1, hyC⟩); exact h) }
  let col : Fin (g5A n).ncard ⊕ Fin (g5D n).ncard ⊕ Fin (g5E n).ncard ≃ evenPartX n :=
    { toFun := Sum.elim
        (fun j ↦ ⟨(eA j).1, (mem_evenPartX_iff n _).mpr ((mem_g5A_iff n _).mp (eA j).2).2⟩)
        (Sum.elim (fun j ↦ ⟨(eD j).1, (eD j).2.2⟩) (fun j ↦ ⟨(eE j).1, (eE j).2.2⟩))
      invFun := fun x ↦
        if hxA : x.1 ∈ g5A n then .inl (eA.symm ⟨x.1, hxA⟩)
        else if hxD : x.1 ∈ g5D n then .inr (.inl (eD.symm ⟨x.1, hxD⟩))
        else .inr (.inr (eE.symm ⟨x.1, by
          rcases (Set.ext_iff.mp hX x.1).mp x.2 with (hA | hD) | hE
          · exact absurd hA hxA
          · exact absurd hD hxD
          · exact hE⟩))
      left_inv := fun s ↦ by
        rcases s with j | (j | j)
        · have ha : (eA j).1 ∈ g5A n := (eA j).2
          simp only [Sum.elim_inl, ha, ↓reduceDIte]
          exact congrArg Sum.inl (eA.symm_apply_apply j)
        · have hna : (eD j).1 ∉ g5A n := Set.disjoint_right.mp hAD (eD j).2
          have hd : (eD j).1 ∈ g5D n := (eD j).2
          simp only [Sum.elim_inr, Sum.elim_inl, hna, hd, ↓reduceDIte]
          exact congrArg (Sum.inr ∘ Sum.inl) (eD.symm_apply_apply j)
        · have hna : (eE j).1 ∉ g5A n := Set.disjoint_right.mp hAE (eE j).2
          have hnd : (eE j).1 ∉ g5D n := Set.disjoint_right.mp hDE (eE j).2
          simp only [Sum.elim_inr, hna, hnd, ↓reduceDIte]
          exact congrArg (Sum.inr ∘ Sum.inr) (eE.symm_apply_apply j)
      right_inv := fun x ↦ Subtype.ext (by
        by_cases hxA : x.1 ∈ g5A n
        · simp only [hxA, ↓reduceDIte]
          have h := congrArg Subtype.val (eA.apply_symm_apply ⟨x.1, hxA⟩); exact h
        · by_cases hxD : x.1 ∈ g5D n
          · simp only [hxA, hxD, ↓reduceDIte]
            have h := congrArg Subtype.val (eD.apply_symm_apply ⟨x.1, hxD⟩); exact h
          · have hxE : x.1 ∈ g5E n := by
              rcases (Set.ext_iff.mp hX x.1).mp x.2 with (hA | hD) | hE
              exacts [absurd hA hxA, absurd hD hxD, hE]
            simp only [hxA, hxD, ↓reduceDIte]
            have h := congrArg Subtype.val (eE.apply_symm_apply ⟨x.1, hxE⟩); exact h) }
  refine ⟨row, col, fun i ↦ (eF i).2, fun i ↦ (eB i).2, fun i ↦ (eC i).2,
    fun j ↦ (eA j).2, fun j ↦ (eD j).2, fun j ↦ (eE j).2,
    fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_,
    fun i j ↦ ?_, fun i j ↦ ?_, ?_, ?_⟩
  · simp only [biadjMatrix_apply, Function.comp_apply, Equiv.symm_apply_apply]
    have hnot : ¬ (primeMultipleMissingGraph 5 n).Adj (eF i).1 (eA j).1 :=
      isIndepSet_pmmgIndepSet hp5 hodd5 n (hAF ▸ .inr (eF i).2) (hAF ▸ .inl (eA j).2) fun heq ↦
        Set.disjoint_left.mp (disjoint_evenPartX_evenPartY n)
          ((mem_g5A_iff n _).mp (eA j).2).2 (heq ▸ ((mem_g5F_iff n _).mp (eF i).2).2)
    simp only [row, col, Equiv.coe_fn_mk, Sum.elim_inl, hnot, ↓reduceIte]
  · simp only [biadjMatrix_apply, Function.comp_apply, Equiv.symm_apply_apply]
    have hadj := adj_of_mem_pmmgIndepSet_of_mem_pmmgSpecialPathSet hp5 hodd5 (by decide)
      (by decide) (hAF ▸ .inr (eF i).2) (eD j).2.1
      (.inr ⟨(mem_evenPartY_iff n _).mpr ((mem_g5F_iff n _).mp (eF i).2).2, (eD j).2.2⟩)
    simp only [row, col, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, hadj, ↓reduceIte]
  · simp only [biadjMatrix_apply, Function.comp_apply, Equiv.symm_apply_apply]
    have hadj := adj_of_mem_pmmgIndepSet_of_mem_pmmgSpecialPathSet hp5 hodd5 (by decide)
      (by decide) (hAF ▸ .inr (eF i).2) (eE j).2.1
      (.inr ⟨(mem_evenPartY_iff n _).mpr ((mem_g5F_iff n _).mp (eF i).2).2, (eE j).2.2⟩)
    simp only [row, col, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, hadj, ↓reduceIte]
  · simp only [biadjMatrix_apply, Function.comp_apply, Equiv.symm_apply_apply]
    have hadj := (adj_of_mem_pmmgIndepSet_of_mem_pmmgSpecialPathSet hp5 hodd5 (by decide)
      (by decide) (hAF ▸ .inl (eA j).2) (eB i).2.1
      (.inl ⟨(mem_evenPartX_iff n _).mpr ((mem_g5A_iff n _).mp (eA j).2).2, (eB i).2.2⟩)).symm
    simp only [row, col, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, hadj, ↓reduceIte]
  · simp only [biadjMatrix_apply, Function.comp_apply, Equiv.symm_apply_apply]
    have hadj := adj_of_mem_pmmgSpecialPathSet_of_ne hp5 hodd5 (by decide) (by decide)
      (by decide) (by decide) (by decide) (eB i).2.1 (eE j).2.1 (.inr ⟨(eB i).2.2, (eE j).2.2⟩)
    simp only [row, col, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, hadj, ↓reduceIte]
  · simp only [biadjMatrix_apply, Function.comp_apply, Equiv.symm_apply_apply]
    have hadj := (adj_of_mem_pmmgIndepSet_of_mem_pmmgSpecialPathSet hp5 hodd5 (by decide)
      (by decide) (hAF ▸ .inl (eA j).2) (eC i).2.1
      (.inl ⟨(mem_evenPartX_iff n _).mpr ((mem_g5A_iff n _).mp (eA j).2).2, (eC i).2.2⟩)).symm
    simp only [row, col, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, hadj, ↓reduceIte]
  · simp only [biadjMatrix_apply, Function.comp_apply, Equiv.symm_apply_apply]
    have hadj := adj_of_mem_pmmgSpecialPathSet_of_ne hp5 hodd5 (by decide) (by decide)
      (by decide) (by decide) (by decide) (eC i).2.1 (eD j).2.1 (.inr ⟨(eC i).2.2, (eD j).2.2⟩)
    simp only [row, col, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, hadj, ↓reduceIte]
  · rw [isPathMatrix_iff]
    exact hBD.imp
      (fun ⟨hr, ha⟩ ↦ ⟨hr, fun i j ↦ by
        simp only [Matrix.of_apply, biadjMatrix_apply, Function.comp_apply,
          Equiv.symm_apply_apply, row, col, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, ha i j]⟩)
      (fun ⟨hc, ha⟩ ↦ ⟨hc, fun i j ↦ by
        simp only [Matrix.of_apply, biadjMatrix_apply, Function.comp_apply,
          Equiv.symm_apply_apply, row, col, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, ha i j]⟩)
  · rw [isPathMatrix_iff]
    exact hCE.imp
      (fun ⟨hr, ha⟩ ↦ ⟨hr, fun i j ↦ by
        simp only [Matrix.of_apply, biadjMatrix_apply, Function.comp_apply,
          Equiv.symm_apply_apply, row, col, Equiv.coe_fn_mk, Sum.elim_inr, ha i j]⟩)
      (fun ⟨hc, ha⟩ ↦ ⟨hc, fun i j ↦ by
        simp only [Matrix.of_apply, biadjMatrix_apply, Function.comp_apply,
          Equiv.symm_apply_apply, row, col, Equiv.coe_fn_mk, Sum.elim_inr, ha i j]⟩)

/-- For every `1 ≤ n`, `G(5, n)` is connected. -/
theorem connected_primeMultipleMissingGraph_five {n : ℕ} (hn : 1 ≤ n) :
    (primeMultipleMissingGraph 5 n).Connected :=
  connected_primeMultipleMissingGraph Nat.prime_five (by decide) hn

/-- For every `n : ℕ`, the extended diameter of `G(5, n)` is at most `3`. -/
theorem ediam_primeMultipleMissingGraph_five_le (n : ℕ) :
    (primeMultipleMissingGraph 5 n).ediam ≤ 3 :=
  ediam_primeMultipleMissingGraph_le_three Nat.prime_five (by decide) n

/-- For every `n : ℕ`, the diameter of `G(5, n)` is at most `3`. -/
theorem diam_primeMultipleMissingGraph_five_le (n : ℕ) :
    (primeMultipleMissingGraph 5 n).diam ≤ 3 :=
  diam_primeMultipleMissingGraph_le_three Nat.prime_five (by decide) n

private lemma walk_parity_bipartite {V : Type*} {G : SimpleGraph V} {X Y : Set V}
    (hB : G.IsBipartiteWith X Y) {u v : V} (p : G.Walk u v) :
    (u ∈ X → v ∈ Y → Odd p.length) ∧ (u ∈ Y → v ∈ X → Odd p.length) ∧
      (u ∈ X → v ∈ X → Even p.length) ∧ (u ∈ Y → v ∈ Y → Even p.length) := by
  induction p with
  | nil =>
    exact ⟨fun hu hv ↦ absurd hv (Set.disjoint_left.mp hB.disjoint hu),
      fun hu hv ↦ absurd hu (Set.disjoint_left.mp hB.disjoint hv),
      fun _ _ ↦ Even.zero, fun _ _ ↦ Even.zero⟩
  | @cons a b c hab _ ih =>
    refine ⟨fun ha hc ↦ ?_, fun ha hc ↦ ?_, fun ha hc ↦ ?_, fun ha hc ↦ ?_⟩
    · have hb := hB.mem_of_mem_adj ha hab
      simpa [Walk.length_cons] using (ih.2.2.2 hb hc).add_one
    · have hb := hB.mem_of_mem_adj' ha hab.symm
      simpa [Walk.length_cons] using (ih.2.2.1 hb hc).add_one
    · have hb := hB.mem_of_mem_adj ha hab
      simpa [Walk.length_cons] using (ih.2.1 hb hc).add_one
    · have hb := hB.mem_of_mem_adj' ha hab.symm
      simpa [Walk.length_cons] using (ih.1 hb hc).add_one

/-- Counterexample for the claim that `diam (G(5, n)) = 3` for all `n ≥ 6`: `G(5, 6)` has
extended diameter `2`. -/
theorem ediam_primeMultipleMissingGraph_five_six :
    (primeMultipleMissingGraph 5 6).ediam = 2 := by
  have hle : (primeMultipleMissingGraph 5 6).ediam ≤ 2 := by
    rw [primeMultipleMissingGraph_eq_completeBipartiteEvenGraph (p := 5) (n := 6) (by decide)
      (by decide)]
    exact ediam_completeBipartiteEvenGraph_le_two 6
  have hge : (2 : ℕ∞) ≤ (primeMultipleMissingGraph 5 6).ediam := by
    refine le_trans ?_ (edist_le_ediam (G := primeMultipleMissingGraph 5 6)
      (u := ⟨4, by decide⟩) (v := ⟨8, by decide⟩))
    by_contra! hlt
    have hle1 : (primeMultipleMissingGraph 5 6).edist ⟨4, by decide⟩ ⟨8, by decide⟩ ≤ 1 :=
      Order.le_of_lt_add_one hlt
    obtain ⟨w, hw⟩ := exists_walk_of_edist_ne_top
      (fun ht ↦ by rw [ht] at hlt; exact (by decide : ¬ (⊤ : ℕ∞) < 2) hlt)
    have hlen : w.length ≤ 1 := Nat.cast_le.mp (hw ▸ hle1)
    rcases (by omega : w.length = 0 ∨ w.length = 1) with hw0 | hw1
    · exact absurd (congrArg Subtype.val (w.eq_of_length_eq_zero hw0)) (by decide)
    · exact (by decide : ¬ (primeMultipleMissingGraph 5 6).Adj ⟨4, by decide⟩ ⟨8, by decide⟩)
        (w.adj_of_length_eq_one hw1)
  exact le_antisymm hle hge

/-- Counterexample for the claim that `diam (G(5, n)) = 3` for all `n ≥ 6`: `G(5, 7)` has
extended diameter `2`. -/
theorem ediam_primeMultipleMissingGraph_five_seven :
    (primeMultipleMissingGraph 5 7).ediam = 2 := by
  have hle : (primeMultipleMissingGraph 5 7).ediam ≤ 2 := by
    rw [primeMultipleMissingGraph_eq_completeBipartiteEvenGraph (p := 5) (n := 7) (by decide)
      (by decide)]
    exact ediam_completeBipartiteEvenGraph_le_two 7
  have hge : (2 : ℕ∞) ≤ (primeMultipleMissingGraph 5 7).ediam := by
    refine le_trans ?_ (edist_le_ediam (G := primeMultipleMissingGraph 5 7)
      (u := ⟨4, by decide⟩) (v := ⟨8, by decide⟩))
    by_contra! hlt
    have hle1 : (primeMultipleMissingGraph 5 7).edist ⟨4, by decide⟩ ⟨8, by decide⟩ ≤ 1 :=
      Order.le_of_lt_add_one hlt
    obtain ⟨w, hw⟩ := exists_walk_of_edist_ne_top
      (fun ht ↦ by rw [ht] at hlt; exact (by decide : ¬ (⊤ : ℕ∞) < 2) hlt)
    have hlen : w.length ≤ 1 := Nat.cast_le.mp (hw ▸ hle1)
    rcases (by omega : w.length = 0 ∨ w.length = 1) with hw0 | hw1
    · exact absurd (congrArg Subtype.val (w.eq_of_length_eq_zero hw0)) (by decide)
    · exact (by decide : ¬ (primeMultipleMissingGraph 5 7).Adj ⟨4, by decide⟩ ⟨8, by decide⟩)
        (w.adj_of_length_eq_one hw1)
  exact le_antisymm hle hge

/-- Sharp diameter threshold for `G(5, n)`: for all `n ≥ 8`, `ediam (G(5, n)) = 3`. -/
theorem ediam_primeMultipleMissingGraph_five_eq_three {n : ℕ} (hn : 8 ≤ n) :
    (primeMultipleMissingGraph 5 n).ediam = 3 := by
  refine le_antisymm (ediam_primeMultipleMissingGraph_five_le n) ?_
  let v16 : evenVertexSet n := ⟨16, ⟨by decide, by decide, by omega⟩⟩
  let v14 : evenVertexSet n := ⟨14, ⟨by decide, by decide, by omega⟩⟩
  refine le_trans ?_ (edist_le_ediam (G := primeMultipleMissingGraph 5 n) (u := v16) (v := v14))
  by_contra! hlt
  have hle2 : (primeMultipleMissingGraph 5 n).edist v16 v14 ≤ 2 := Order.le_of_lt_add_one hlt
  obtain ⟨w, hw⟩ := exists_walk_of_edist_ne_top
    (fun ht ↦ by rw [ht] at hlt; exact (by decide : ¬ (⊤ : ℕ∞) < 3) hlt)
  have hodd_len : Odd w.length :=
    (walk_parity_bipartite (isBipartiteWith_primeMultipleMissingGraph 5 n) w).1
      ((mem_evenPartX_iff n v16).mpr (by dsimp [v16]))
      ((mem_evenPartY_iff n v14).mpr (by dsimp [v14]))
  have hlen : w.length ≤ 2 := Nat.cast_le.mp (hw ▸ hle2)
  obtain ⟨k, hk⟩ := hodd_len
  have hadj := w.adj_of_length_eq_one (by omega)
  rw [primeMultipleMissingGraph_adj_iff_mod4] at hadj
  exact hadj.2.1 ⟨3, by decide, by dsimp [v16, v14]⟩

/-- For every even `n > 2`, `G(5, n)` is Hamiltonian. -/
theorem isHamiltonian_primeMultipleMissingGraph_five {n : ℕ} (heven : Even n) (hn : 2 < n) :
    (primeMultipleMissingGraph 5 n).IsHamiltonian :=
  isHamiltonian_primeMultipleMissingGraph_of_five_le Nat.prime_five (by decide) heven hn

/-- For every `1 ≤ n`, `G(5, n)` admits a Hamiltonian path. -/
theorem hasHamiltonianPath_primeMultipleMissingGraph_five {n : ℕ} (hn : 1 ≤ n) :
    (primeMultipleMissingGraph 5 n).HasHamiltonianPath :=
  hasHamiltonianPath_primeMultipleMissingGraph_of_five_le Nat.prime_five (by decide) hn

/-- The odd set of `G(5, 30)` equals the `25`-element set
`{1, 3, 5, 7, 9, 11, 13, 17, 19, 21, 23, 27, 29, 31, 33, 37, 39, 41, 43, 47, 49, 51, 53, 57, 59}`.
-/
theorem ex530_pmmgOddSet_eq :
    pmmgOddSet 5 30 =
      {1, 3, 5, 7, 9, 11, 13, 17, 19, 21, 23, 27, 29, 31, 33,
       37, 39, 41, 43, 47, 49, 51, 53, 57, 59} := by
  ext y
  simp only [mem_pmmgOddSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hy_odd, hy1, hy_le, hnm⟩
    have hmod2 : y % 2 = 1 := Nat.odd_iff.mp hy_odd
    have hnot5 : ¬ (5 ∣ y ∧ 5 < y) := by
      rwa [← isNonTrivialMultiple_iff_dvd_and_lt (by decide : 0 < 5)]
    omega
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> decide

/-- Explicit row ordering `[10, 30, 50, 46, 26, 6, 14, 34, 54, 42, 22, 2, 18, 38, 58]` of
`evenPartY 30` for `G(5, 30)`. -/
def table2RowG530 (i : Fin 15) : evenVertexSet 30 :=
  match i.val with
  | 0 => ⟨10, by decide⟩  | 1 => ⟨30, by decide⟩  | 2 => ⟨50, by decide⟩
  | 3 => ⟨46, by decide⟩  | 4 => ⟨26, by decide⟩  | 5 => ⟨6, by decide⟩
  | 6 => ⟨14, by decide⟩  | 7 => ⟨34, by decide⟩  | 8 => ⟨54, by decide⟩
  | 9 => ⟨42, by decide⟩  | 10 => ⟨22, by decide⟩ | 11 => ⟨2, by decide⟩
  | 12 => ⟨18, by decide⟩ | 13 => ⟨38, by decide⟩ | _ => ⟨58, by decide⟩

/-- Definitional expansion of `table2RowG530`. -/
theorem table2RowG530_def (i : Fin 15) :
    table2RowG530 i =
      match i.val with
      | 0 => ⟨10, by decide⟩  | 1 => ⟨30, by decide⟩  | 2 => ⟨50, by decide⟩
      | 3 => ⟨46, by decide⟩  | 4 => ⟨26, by decide⟩  | 5 => ⟨6, by decide⟩
      | 6 => ⟨14, by decide⟩  | 7 => ⟨34, by decide⟩  | 8 => ⟨54, by decide⟩
      | 9 => ⟨42, by decide⟩  | 10 => ⟨22, by decide⟩ | 11 => ⟨2, by decide⟩
      | 12 => ⟨18, by decide⟩ | 13 => ⟨38, by decide⟩ | _ => ⟨58, by decide⟩ :=
  rfl

/-- Explicit column ordering `[20, 40, 60, 56, 36, 16, 4, 24, 44, 52, 32, 12, 8, 28, 48]` of
`evenPartX 30` for `G(5, 30)`. -/
def table2ColG530 (j : Fin 15) : evenVertexSet 30 :=
  match j.val with
  | 0 => ⟨20, by decide⟩  | 1 => ⟨40, by decide⟩  | 2 => ⟨60, by decide⟩
  | 3 => ⟨56, by decide⟩  | 4 => ⟨36, by decide⟩  | 5 => ⟨16, by decide⟩
  | 6 => ⟨4, by decide⟩   | 7 => ⟨24, by decide⟩  | 8 => ⟨44, by decide⟩
  | 9 => ⟨52, by decide⟩  | 10 => ⟨32, by decide⟩ | 11 => ⟨12, by decide⟩
  | 12 => ⟨8, by decide⟩  | 13 => ⟨28, by decide⟩ | _ => ⟨48, by decide⟩

/-- Definitional expansion of `table2ColG530`. -/
theorem table2ColG530_def (j : Fin 15) :
    table2ColG530 j =
      match j.val with
      | 0 => ⟨20, by decide⟩  | 1 => ⟨40, by decide⟩  | 2 => ⟨60, by decide⟩
      | 3 => ⟨56, by decide⟩  | 4 => ⟨36, by decide⟩  | 5 => ⟨16, by decide⟩
      | 6 => ⟨4, by decide⟩   | 7 => ⟨24, by decide⟩  | 8 => ⟨44, by decide⟩
      | 9 => ⟨52, by decide⟩  | 10 => ⟨32, by decide⟩ | 11 => ⟨12, by decide⟩
      | 12 => ⟨8, by decide⟩  | 13 => ⟨28, by decide⟩ | _ => ⟨48, by decide⟩ :=
  rfl

/-- Row list of the `15 × 15` biadjacency matrix of `G(5, 30)`. -/
def table2RowsList : List (List ℕ) :=
  [[0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
   [0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
   [0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
   [1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1],
   [1, 1, 1, 0, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1],
   [1, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1],
   [1, 1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1],
   [1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1],
   [1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1],
   [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0],
   [1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 0, 0],
   [1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0],
   [1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1, 0],
   [1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1],
   [1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1]]

/-- The explicit `15 × 15` biadjacency matrix of `G(5, 30)` with respect to `table2RowG530` and
`table2ColG530`. -/
def table2MatrixG530 : Matrix (Fin 15) (Fin 15) ℕ :=
  Matrix.of fun i j ↦ (table2RowsList.getD i.val []).getD j.val 0

/-- Entrywise evaluation of `table2MatrixG530`. -/
@[simp]
theorem table2MatrixG530_apply (i j : Fin 15) :
    table2MatrixG530 i j = (table2RowsList.getD i.val []).getD j.val 0 :=
  rfl

/-- Concrete verification of the `15 × 15` biadjacency matrix of `G(5, 30)`: `table2RowG530` and
`table2ColG530` biject `Fin 15` onto `evenPartY 30` and `evenPartX 30`, the biadjacency matrix
equals `table2MatrixG530`, and both `6 × 6` diagonal subblocks are path matrices. -/
theorem table2_biadjMatrix_g5_30 :
    Function.Injective table2RowG530 ∧ Set.range table2RowG530 = evenPartY 30 ∧
      Function.Injective table2ColG530 ∧ Set.range table2ColG530 = evenPartX 30 ∧
      biadjMatrix (primeMultipleMissingGraph 5 30) table2RowG530 table2ColG530 =
        table2MatrixG530 ∧
      IsPathMatrix (Matrix.of fun (i j : Fin 6) ↦
        table2MatrixG530 ⟨i.val + 3, by omega⟩ ⟨j.val + 3, by omega⟩) ∧
      IsPathMatrix (Matrix.of fun (i j : Fin 6) ↦
        table2MatrixG530 ⟨i.val + 9, by omega⟩ ⟨j.val + 9, by omega⟩) := by
  have hinjR : Function.Injective table2RowG530 := fun i j h ↦ by revert i j h; decide
  have hinjC : Function.Injective table2ColG530 := fun i j h ↦ by revert i j h; decide
  have hsubR : Set.range table2RowG530 ⊆ evenPartY 30 := by
    rintro _ ⟨i, rfl⟩; rw [mem_evenPartY_iff]; revert i; decide
  have hsubC : Set.range table2ColG530 ⊆ evenPartX 30 := by
    rintro _ ⟨j, rfl⟩; rw [mem_evenPartX_iff]; revert j; decide
  refine ⟨hinjR,
    Set.eq_of_subset_of_ncard_le hsubR
      (by rw [Set.ncard_range_of_injective hinjR, Nat.card_fin, ncard_evenPartY]),
    hinjC,
    Set.eq_of_subset_of_ncard_le hsubC
      (by rw [Set.ncard_range_of_injective hinjC, Nat.card_fin, ncard_evenPartX]),
    Matrix.ext fun i j ↦ by
      rw [biadjMatrix_apply, table2MatrixG530_apply]; revert i j; decide, ?_, ?_⟩
  · rw [isPathMatrix_iff]
    exact Or.inr ⟨Or.inl rfl, fun i j ↦ by
      rw [Matrix.of_apply, table2MatrixG530_apply]; revert i j; decide⟩
  · rw [isPathMatrix_iff]
    exact Or.inr ⟨Or.inl rfl, fun i j ↦ by
      rw [Matrix.of_apply, table2MatrixG530_apply]; revert i j; decide⟩

/-- For `n = 4`, the vertex `10` lies outside `evenVertexSet 4 = {2, 4, 6, 8}`, so
`[2, 4, 6, 8, 10]` fails `checkClosedHamCyclePmmg 5 4`. -/
theorem not_valid_printed_table6_g5_four :
    (10 : ℕ) ∉ evenVertexSet 4 ∧ checkClosedHamCyclePmmg 5 4 [2, 4, 6, 8, 10] = false :=
  ⟨by decide, by decide⟩

/-- Explicit closed Hamiltonian cycle listings `(2, ..., 2)` for `G(5, n)` over all even
`4 ≤ n ≤ 38` (using the repaired cycle `[2, 4, 6, 8, 2]` at `n = 4`). -/
def table6ClosedCycleG5 : ℕ → List ℕ
  | 4 => [2, 4, 6, 8, 2]
  | 6 => [2, 4, 6, 8, 10, 12, 2]
  | 8 => [2, 4, 6, 8, 14, 12, 10, 16, 2]
  | 10 => [2, 4, 6, 8, 10, 12, 14, 20, 18, 16, 2]
  | 12 => [2, 4, 6, 8, 10, 12, 14, 24, 22, 20, 18, 16, 2]
  | 14 => [2, 4, 6, 8, 10, 12, 14, 24, 22, 20, 18, 28, 26, 16, 2]
  | 16 => [2, 4, 6, 8, 10, 12, 14, 24, 22, 32, 30, 28, 26, 16, 18, 20, 2]
  | 18 => [2, 4, 6, 8, 10, 12, 14, 24, 22, 20, 18, 16, 26, 28, 34, 32, 30, 36, 2]
  | 20 => [2, 4, 6, 8, 10, 12, 14, 24, 22, 20, 18, 16, 26, 28, 30, 32, 34, 40, 38, 36, 2]
  | 22 => [2, 4, 6, 8, 10, 12, 14, 24, 22, 20, 18, 16, 26, 28, 30, 32, 34, 44, 42, 40, 38, 36, 2]
  | 24 => [2, 4, 6, 8, 10, 12, 14, 24, 22, 20, 18, 16, 26, 28, 30, 32, 34, 44, 42, 40, 38, 48, 46,
           36, 2]
  | 26 => [2, 4, 6, 8, 10, 12, 14, 24, 22, 20, 18, 16, 26, 28, 30, 32, 34, 44, 42, 52, 50, 48, 46,
           36, 38, 40, 2]
  | 28 => [2, 4, 6, 8, 10, 12, 14, 24, 22, 20, 18, 16, 26, 28, 30, 32, 34, 44, 42, 40, 38, 36, 46,
           48, 54, 52, 50, 56, 2]
  | 30 => [2, 4, 6, 8, 10, 12, 14, 24, 22, 20, 18, 16, 26, 28, 30, 32, 34, 44, 42, 40, 38, 36, 46,
           48, 50, 52, 54, 60, 58, 56, 2]
  | 32 => [2, 4, 6, 8, 10, 12, 14, 24, 22, 20, 18, 16, 26, 28, 30, 32, 34, 44, 42, 40, 38, 36, 46,
           48, 50, 52, 54, 64, 62, 60, 58, 56, 2]
  | 34 => [2, 4, 6, 8, 10, 12, 14, 24, 22, 20, 18, 16, 26, 28, 30, 32, 34, 44, 42, 40, 38, 36, 46,
           48, 50, 52, 54, 64, 62, 60, 58, 68, 66, 56, 2]
  | 36 => [2, 4, 6, 8, 10, 12, 14, 24, 22, 20, 18, 16, 26, 28, 30, 32, 34, 44, 42, 40, 38, 36, 46,
           48, 50, 52, 54, 64, 62, 72, 70, 68, 66, 56, 58, 60, 2]
  | 38 => [2, 4, 6, 8, 10, 12, 14, 24, 22, 20, 18, 16, 26, 28, 30, 32, 34, 44, 42, 40, 38, 36, 46,
           48, 50, 52, 54, 64, 62, 60, 58, 56, 66, 68, 74, 72, 70, 76, 2]
  | _ => []

/-- Every closed cycle `table6ClosedCycleG5 n` (`n = 2 * k + 4`, `k < 18`, i.e. even `4 ≤ n ≤ 38`)
passes `checkClosedHamCyclePmmg 5 n` and therefore witnesses Hamiltonicity of `G(5, n)`. -/
theorem checkClosedHamCyclePmmg_table6ClosedCycleG5 (k : Fin 18) :
    checkClosedHamCyclePmmg 5 (2 * k.val + 4) (table6ClosedCycleG5 (2 * k.val + 4)) = true ∧
      (primeMultipleMissingGraph 5 (2 * k.val + 4)).IsHamiltonian := by
  have hchk :
      checkClosedHamCyclePmmg 5 (2 * k.val + 4) (table6ClosedCycleG5 (2 * k.val + 4)) = true := by
    revert k; decide
  exact ⟨hchk, isHamiltonian_of_checkClosedHamCyclePmmg_eq_true (by decide) hchk⟩

end SectionFiveG5

end Papers.arxiv_2501_02529
