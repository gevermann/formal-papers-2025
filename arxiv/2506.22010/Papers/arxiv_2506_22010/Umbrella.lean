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

public import Papers.arxiv_2506_22010.Defs
public import Papers.arxiv_2506_22010.BasicObservations
public import Papers.arxiv_2506_22010.UniformReplacement
public import Papers.arxiv_2506_22010.ImportantSet
public import Papers.arxiv_2506_22010.FPTAlgorithm
public import Papers.arxiv_2506_22010.Truncation
public import Papers.arxiv_2506_22010.PartitionMatroid
public import Papers.arxiv_2506_22010.RankTwoMatroid
public import Papers.arxiv_2506_22010.GraphicBridge
public import Papers.arxiv_2506_22010.GraphicGadget
public import Papers.arxiv_2506_22010.GraphicHardness
public import Papers.arxiv_2506_22010.GPSSConstruction
public import Papers.arxiv_2506_22010.GPSSHardness
public import Papers.arxiv_2506_22010.LinearRankHardness
public import Papers.arxiv_2506_22010.LinearTruncation
public import Papers.arxiv_2506_22010.BinaryRREF
public import Papers.arxiv_2506_22010.BinaryRankReduction
public import Papers.arxiv_2506_22010.ParameterizedHardness

import Mathlib.Tactic.NormNum

/-!
# Fault-Tolerant Matroid Bases (`arXiv:2506.22010`)

Root export module for the Lean 4 formalization of Matthias Bentert, Fedor V. Fomin, Petr A.
Golovach, and Laure Morelle, *Fault-Tolerant Matroid Bases* (`arXiv:2506.22010`).

All theorems and reductions are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Module overview

- `Defs`: `IsFaultTolerantSpanning`, `IsFaultTolerantBasis`, `HasFaultTolerantBasis`,
  `IsWeightedFaultTolerantBasis`, `IsRankAtLeastFaultTolerant`,
  `IsMinWeightRankAtLeastFaultTolerant`, and `IsUniformSet`.
- `BasicObservations`: Proposition 3 (`prop:bounds`), lower/upper bound tightness, and
  Observation 2 (`obs:minbase`).
- `UniformReplacement`: Lemma 1 (`lem:uniform`).
- `ImportantSet`: Claim 1 (`cl:main`) and Lemma 2 (`lem:important`).
- `FPTAlgorithm`: Theorem 1 (`thm:fpt`, FPT algorithm in the independence-oracle model).
- `Truncation`: Rank-`s` matroid truncation `truncateMatroid` and its rank/deletion API.
- `PartitionMatroid`: Lemma 3 (`lem:partition`) and Proposition 2 (`thm:poly-part`).
- `RankTwoMatroid`: Corollary 1 (`cor:poly-rank`, `O(n^2)` weighted algorithm for rank `≤ 2`).
- `GraphicBridge`, `GraphicGadget`, `GraphicHardness`: Observation 1 (`obs:hard-k`, `NP`-hardness
  for graphic matroids for every fixed `k ≥ 1`).
- `GPSSConstruction`, `GPSSHardness`, `LinearRankHardness`: self-contained rational `GPSS`
  `NP`-hardness and Theorem 2 (`thm:hard-r`, rank dichotomy: `O(n^2)` for `r ≤ 2`, `NP`-hard on
  rational linear matroids of rank `r` for all `r ≥ 3`).
- `LinearTruncation`, `BinaryRREF`, `BinaryRankReduction`, `ParameterizedHardness`: explicit
  deterministic binary extension-field truncation, binary RREF rank/kernel duality, `W[1]`- and
  `NP`-hardness of binary `Rank h-Reduction`, Proposition 1 (`prop:hardtodecide`, `coW[1]`-hardness
  and `W[1] = FPT` collapse), `coNP`-hardness (`main.tex:473`), and the `XP` independence-oracle
  decision algorithm (`main.tex:474`).
-/

public section

namespace Papers.arxiv_2506_22010

section NonDegenerateWitnesses

open Set Cslib Cslib.Complexity Cslib.Logic.PL

/-- Non-degenerate witness for `IsFaultTolerantBasis` and `IsUniformSet` on the uniform matroid
`U_{2, 5}` (`rank = 2`, `k = 2`, `|B| = 4`). -/
theorem witness_uniform_ftb :
    let M : Matroid (Fin 5) := Matroid.unif 2 5
    M.rank = 2 ∧ ∃ B : Set (Fin 5),
      IsFaultTolerantBasis M 2 B ∧ IsUniformSet M 2 B ∧ B.ncard = 4 := by
  obtain ⟨hr, B, hB, hcard⟩ := bounds_lower_tight (r := 2) (k := 2) (n := 5) (by omega) (by omega)
  refine ⟨hr, B, hB, ?_, hcard⟩
  have hobs := (isFaultTolerantBasis_iff_isUniformSet_of_card_eq (M := Matroid.unif 2 5) (k := 2)
    (by omega) hB.subset_ground (by omega)).mp hB
  rwa [hr] at hobs

/-- Non-degenerate witness for `GraphicFTB 1` on a nontrivial connected graph constructed from a
satisfiable 1-clause formula. -/
theorem witness_graphicFTB_nondegenerate :
    satToGraphicFTB 1 [[(0, true)]] ∈ GraphicFTB 1 := by
  rw [← satToGraphicFTB_mem_iff 1 (le_refl 1)]
  exact ⟨fun _ ↦ true, by simp [CNF.eval, Clause.eval, Literal.eval]⟩

/-- Non-degenerate witness for `RatLinearMatroidFTB 3` on four points in general position in `ℚ²`
(`rank = 3`, `k = 1`, `b = 4`). -/
theorem witness_ratLinearMatroidFTB_nondegenerate :
    gpssToRatLinearFTB 3 ([(0, 0), (1, 0), (0, 1), (1, 1)], 4) ∈ RatLinearMatroidFTB 3 := by
  rw [← gpssToRatLinearFTB_mem_iff 3 (le_refl 3), mem_GPSS_iff]
  refine ⟨by decide, {(0, 0), (1, 0), (0, 1), (1, 1)}, fun q hq ↦ by simpa using hq, by decide, ?_⟩
  intro a ha b hb c hc hab hac hbc
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at ha hb hc
  rcases ha with rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl hbc
    | (rw [collinearRat_iff]; norm_num)

/-- Non-degenerate witness for `BinaryRankReduction` (from `K₃` via `cliqueToBinaryRankRed`) and
for `LinearMatroidHasFTBᶜ` via `binaryRankRedToBinExtFTB`. -/
theorem witness_binaryRankRed_and_binExtFTB_compl :
    let K3 : CliqueInstance :=
      { graph := { vertices := [0, 1, 2], edges := [(0, 1), (1, 2), (0, 2)] }, m := 3 }
    cliqueToBinaryRankRed K3 ∈ BinaryRankReduction ∧
      binaryRankRedToBinExtFTB (cliqueToBinaryRankRed K3) ∈ LinearMatroidHasFTBᶜ := by
  intro K3
  have hcl : K3 ∈ Clique := by
    rw [mem_Clique_iff]
    refine ⟨{0, 1, 2}, fun v hv ↦ by simp [K3] at hv ⊢; tauto, ?_, by decide⟩
    intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    all_goals first | exact absurd rfl hab | exact ⟨by decide, by simp [K3]⟩
  have hbr : cliqueToBinaryRankRed K3 ∈ BinaryRankReduction :=
    (cliqueToBinaryRankRed_mem_iff K3).mp hcl
  exact ⟨hbr, (binaryRankRedToBinExtFTB_mem_iff _).mp hbr⟩

/-- Non-degenerate witness for `LinearMatroidHasFTB` on a `4`-element rank-`2` binary extension
matroid (via `binaryRankRedToBinExtFTB` on a `4`-element rank-`2` matrix with `h = 1, k = 1`). -/
theorem witness_linearMatroidHasFTB_nondegenerate :
    let cols : List (List Bool) := [[true, false], [true, false], [false, true], [false, true]]
    let I : BinaryRankRedInstance := ((2, cols), (1, 1))
    I ∉ BinaryRankReduction ∧ binaryRankRedToBinExtFTB I ∈ LinearMatroidHasFTB := by
  intro cols I
  have hnot : I ∉ BinaryRankReduction := by
    rw [mem_binaryRankReduction_iff]
    rintro ⟨X, hXcard, hdrop⟩
    dsimp only [I] at hXcard hdrop
    set M := Matroid.vectorMatroid (ZMod 2) (binaryColVec 2 cols) Set.univ
    have hsp : ∀ F : Finset (Fin cols.length), F.card ≤ 1 →
        M.rk (Set.univ \ (F : Set (Fin cols.length))) = M.rank := by
      intro F hF
      have hex0 : ∃ i ∈ (Set.univ \ (F : Set (Fin cols.length))), i = ⟨0, by decide⟩ ∨
          i = ⟨1, by decide⟩ := by
        by_contra h
        push Not at h
        have h0 : (⟨0, by decide⟩ : Fin cols.length) ∈ F := by
          by_contra hm; exact (h ⟨0, by decide⟩ ⟨trivial, hm⟩).1 rfl
        have h1 : (⟨1, by decide⟩ : Fin cols.length) ∈ F := by
          by_contra hm; exact (h ⟨1, by decide⟩ ⟨trivial, hm⟩).2 rfl
        have hsub : ({⟨0, by decide⟩, ⟨1, by decide⟩} : Finset (Fin cols.length)) ⊆ F := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have h2 : 2 ≤ F.card := by
          have := Finset.card_le_card hsub
          have hne : (⟨0, by decide⟩ : Fin cols.length) ≠ ⟨1, by decide⟩ := by decide
          rwa [Finset.card_pair hne] at this
        omega
      have hex1 : ∃ j ∈ (Set.univ \ (F : Set (Fin cols.length))), j = ⟨2, by decide⟩ ∨
          j = ⟨3, by decide⟩ := by
        by_contra h
        push Not at h
        have h2 : (⟨2, by decide⟩ : Fin cols.length) ∈ F := by
          by_contra hm; exact (h ⟨2, by decide⟩ ⟨trivial, hm⟩).1 rfl
        have h3 : (⟨3, by decide⟩ : Fin cols.length) ∈ F := by
          by_contra hm; exact (h ⟨3, by decide⟩ ⟨trivial, hm⟩).2 rfl
        have hsub : ({⟨2, by decide⟩, ⟨3, by decide⟩} : Finset (Fin cols.length)) ⊆ F := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hc : 2 ≤ F.card := by
          have := Finset.card_le_card hsub
          have hne : (⟨2, by decide⟩ : Fin cols.length) ≠ ⟨3, by decide⟩ := by decide
          rwa [Finset.card_pair hne] at this
        omega
      obtain ⟨i, hi, hi_eq⟩ := hex0
      obtain ⟨j, hj, hj_eq⟩ := hex1
      have hspan_eq :
          Submodule.span (ZMod 2)
            (binaryColVec 2 cols '' (Set.univ \ (F : Set (Fin cols.length)))) =
          Submodule.span (ZMod 2) (binaryColVec 2 cols '' Set.univ) := by
        refine le_antisymm (Submodule.span_mono (Set.image_mono (Set.subset_univ _))) ?_
        rw [Submodule.span_le]
        rintro _ ⟨e, _, rfl⟩
        have hv_i : binaryColVec 2 cols i = binaryColVec 2 cols ⟨0, by decide⟩ := by
          rcases hi_eq with rfl | rfl <;> rfl
        have hv_j : binaryColVec 2 cols j = binaryColVec 2 cols ⟨2, by decide⟩ := by
          rcases hj_eq with rfl | rfl <;> rfl
        fin_cases e
        · rw [← hv_i]; exact Submodule.subset_span ⟨i, hi, rfl⟩
        · change binaryColVec 2 cols ⟨0, by decide⟩ ∈ _
          rw [← hv_i]; exact Submodule.subset_span ⟨i, hi, rfl⟩
        · rw [← hv_j]; exact Submodule.subset_span ⟨j, hj, rfl⟩
        · change binaryColVec 2 cols ⟨2, by decide⟩ ∈ _
          rw [← hv_j]; exact Submodule.subset_span ⟨j, hj, rfl⟩
      rw [Matroid.vectorMatroid_rk_eq_finrank (ZMod 2) _ Set.univ _,
        Matroid.vectorMatroid_rank_eq_finrank, Set.inter_univ, hspan_eq]
    rw [hsp X hXcard] at hdrop
    omega
  have hmem : binaryRankRedToBinExtFTB I ∈ LinearMatroidHasFTB := by
    have hiff := binaryRankRedToBinExtFTB_mem_iff I
    rw [Set.mem_compl_iff] at hiff
    exact not_not.mp (hiff.not.mp hnot)
  exact ⟨hnot, hmem⟩

end NonDegenerateWitnesses

end Papers.arxiv_2506_22010
