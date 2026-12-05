module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junqing Cai, Guanghui Wang, Yun Wang,
   Zhiwei Zhang, "Ore-type condition for antidirected Hamilton cycles in oriented graphs",
   arXiv:2511.11302, https://arxiv.org/abs/2511.11302. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.HypergraphRegularity.AbsorbingHamiltonicity
public import Papers.arxiv_2511_11302.Extremal
public import Papers.arxiv_2511_11302.Prep

import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nice Partitions of Non-Expanders (Lemma 4.2)

Formalizes Lemma 4.2 of
*Ore-type condition for antidirected Hamilton cycles in oriented graphs* (`arXiv:2511.11302`),
together with an explicit counterexample family to the un-reversed partition claim:

1. **Nice partition existence (`exists_nicePartition_of_not_isRobustOutExpander`)**:
   if an `n`-vertex oriented graph `D` with `σ_{+-}(D) ≥ 3n/4 - c₀ ε n` is not a robust
   `(ν, τ)`-outexpander in `0 < 1/n ≪ ν ≪ τ ≪ ε ≪ 1`, then either `D` or `D.reverse` admits an
   `(ε, 2 * c₀ + 12)`-nice partition.
2. **Counterexample to un-reversed statement (`nonExpanderAsymmetricGraph`,
   `exists_not_nicePartition_of_not_isRobustOutExpander`)**:
   infinite oriented family on `4 * m + 2` vertices satisfying `σ_{+-}(D) ≥ (3n + 2) / 4` and
   failing `(ν, τ)`-out-expansion that admits no `(ε, K)`-nice partition in `D`, while
   `D.reverse` does.

## Main declarations

- `Papers.arxiv_2511_11302.exists_nicePartition_of_not_isRobustOutExpander`
- `Papers.arxiv_2511_11302.nonExpanderAsymmetricGraph`
- `Papers.arxiv_2511_11302.nonExpanderAsymmetricGraph_isOriented`
- `Papers.arxiv_2511_11302.oreSum_nonExpanderAsymmetricGraph`
- `Papers.arxiv_2511_11302.not_isRobustOutExpander_nonExpanderAsymmetricGraph`
- `Papers.arxiv_2511_11302.not_isNicePartition_nonExpanderAsymmetricGraph`
- `Papers.arxiv_2511_11302.nicePartition_nonExpanderAsymmetricGraph_reverse`
- `Papers.arxiv_2511_11302.exists_not_nicePartition_of_not_isRobustOutExpander`

## Source correspondence

- `arXiv:2511.11302`
  `Ore-type_condition_for_antidirected_Hamilton_cycles_in_oriented_graphs.tex`:
  - Section 4 (`\label{LEM:non-expander-case}`,
    lines 349–421): `exists_nicePartition_of_not_isRobustOutExpander` and the counterexample
    family `nonExpanderAsymmetricGraph` / `exists_not_nicePartition_of_not_isRobustOutExpander`.

## Formalization Notes

- Lemma 4.2 (`\label{LEM:non-expander-case}`, Section 4 line 350) states that `G` itself has an
  `ε`-nice partition, whereas its proof (line 359) reverses all arcs of `G` and swaps `A` and `C`
  when `|C| < |A|`, producing a nice partition of `G.reverse`. The theorem
  `exists_not_nicePartition_of_not_isRobustOutExpander` constructs arbitrarily large oriented
  graphs `nonExpanderAsymmetricGraph m` on `4 * m + 2` vertices satisfying
  `σ_{+-}(D) ≥ (3n + 2) / 4` and failing `(ν, τ)`-out-expansion that have no `(ε, K)`-nice
  partition, while `D.reverse` admits `(∅, B, C, D)`.
-/

@[expose] public section

open Finset Function

namespace Papers.arxiv_2511_11302

section NonExpanderPartition

private lemma outDegree_le_part_bounds {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    {A B C D_part : Finset V} (hP : IsPartition4 A B C D_part) (v : V) :
    D.outDegree v ≤ outDegreeIn D v A + #B + outDegreeIn D v (C ∪ D_part) := by
  have h1 : D.outDegree v = outDegreeIn D v (A ∪ B ∪ (C ∪ D_part)) := by
    have huniv : A ∪ B ∪ (C ∪ D_part) = univ := by
      rw [← hP.union_eq]; ext x; simp only [mem_union]; tauto
    rw [huniv, outDegreeIn_univ]
  have hd1 : Disjoint A B := hP.disj_AB
  have hd2 : Disjoint (A ∪ B) (C ∪ D_part) :=
    disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hP.disj_AC, hP.disj_AD⟩,
      disjoint_union_right.mpr ⟨hP.disj_BC, hP.disj_BD⟩⟩
  rw [h1, outDegreeIn_union_of_disjoint D v hd2, outDegreeIn_union_of_disjoint D v hd1]
  have hB := outDegreeIn_le_card D v B
  omega

private lemma inDegree_le_part_bounds {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    {A B C D_part : Finset V} (hP : IsPartition4 A B C D_part) (v : V) :
    D.inDegree v ≤ #B + inDegreeIn D v C + inDegreeIn D v (A ∪ D_part) := by
  have h1 := outDegree_le_part_bounds D.reverse hP.swapAC v
  simpa [add_comm, add_left_comm, add_assoc] using h1

private lemma totalDegree_le_part_bounds {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    (hD : D.IsOriented) {A B C D_part : Finset V} (hP : IsPartition4 A B C D_part) (v : V) :
    D.outDegree v + D.inDegree v ≤
      #A + #B + #C + outDegreeIn D v (C ∪ D_part) + inDegreeIn D v (A ∪ D_part) := by
  have ho : D.outDegree v =
      outDegreeIn D v A + outDegreeIn D v B + outDegreeIn D v (C ∪ D_part) := by
    have huniv : A ∪ B ∪ (C ∪ D_part) = univ := by
      rw [← hP.union_eq]; ext x; simp only [mem_union]; tauto
    have hd2 : Disjoint (A ∪ B) (C ∪ D_part) :=
      disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hP.disj_AC, hP.disj_AD⟩,
        disjoint_union_right.mpr ⟨hP.disj_BC, hP.disj_BD⟩⟩
    rw [← outDegreeIn_univ, ← huniv, outDegreeIn_union_of_disjoint D v hd2,
      outDegreeIn_union_of_disjoint D v hP.disj_AB]
  have hi : D.inDegree v =
      inDegreeIn D v B + inDegreeIn D v C + inDegreeIn D v (A ∪ D_part) := by
    have huniv : B ∪ C ∪ (A ∪ D_part) = univ := by
      rw [← hP.union_eq]; ext x; simp only [mem_union]; tauto
    have hd2 : Disjoint (B ∪ C) (A ∪ D_part) :=
      disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hP.disj_AB.symm, hP.disj_BD⟩,
        disjoint_union_right.mpr ⟨hP.disj_AC.symm, hP.disj_CD⟩⟩
    rw [← inDegreeIn_univ, ← huniv, inDegreeIn_union_of_disjoint D v hd2,
      inDegreeIn_union_of_disjoint D v hP.disj_BC]
  have hA := outDegreeIn_le_card D v A
  have hC := inDegreeIn_le_card D v C
  have hB := outDegreeIn_add_inDegreeIn_le hD v B
  omega

private lemma exists_low_outDegree_in_subset {V : Type*} [DecidableEq V] {D : Digraph V}
    (hD : D.IsOriented) {U Excl : Finset V} (hne : (U \ Excl).Nonempty) :
    ∃ u ∈ U \ Excl, (outDegreeIn D u U : ℝ) ≤ (#U : ℝ) / 2 + (#Excl : ℝ) := by
  obtain ⟨u, hu, hle⟩ := exists_outDegreeIn_le_half hD hne
  refine ⟨u, hu, ?_⟩
  have hout : outDegreeIn D u U ≤ outDegreeIn D u (U \ Excl) + #Excl :=
    outDegreeIn_sdiff_le D u U Excl
  have hcard_le : #(U \ Excl) ≤ #U := card_le_card sdiff_subset
  have hnat : 2 * outDegreeIn D u U ≤ #U + 2 * #Excl := by omega
  have hreal : 2 * (outDegreeIn D u U : ℝ) ≤ (#U : ℝ) + 2 * (#Excl : ℝ) := by exact_mod_cast hnat
  linarith

private lemma exists_low_inDegree_in_subset {V : Type*} [DecidableEq V] {D : Digraph V}
    (hD : D.IsOriented) {U Excl : Finset V} (hne : (U \ Excl).Nonempty) :
    ∃ u ∈ U \ Excl, (inDegreeIn D u U : ℝ) ≤ (#U : ℝ) / 2 + (#Excl : ℝ) := by
  obtain ⟨u, hu, hle⟩ :=
    exists_low_outDegree_in_subset (D := D.reverse) (fun _ _ huv hvu ↦ hD hvu huv) hne
  exact ⟨u, hu, by simpa using hle⟩

private lemma exists_nicePartition_with_card_le {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V}
    (hD : D.IsOriented) {c₀ ε τ ν : ℝ} (hc₀ : 0 ≤ c₀) (hε0 : 0 < ε) (hτ0 : 0 < τ) (hν0 : 0 < ν)
    (hε_small : ε ≤ 1 / (16 * (c₀ + 1))) (hτ_le_ε : τ ≤ ε ^ 2) (hν_le_τ : ν ≤ (τ / 20) ^ 2)
    (hn_large : 20 / Real.sqrt ν + 4 ≤ (Fintype.card V : ℝ))
    (hore : (3 / 4 - c₀ * ε) * (Fintype.card V : ℝ) ≤ (oreSum D : ℝ))
    {A B C D_part : Finset V} (hP : IsPartition4 A B C D_part) (hAC : #A ≤ #C)
    (hBD : (#B : ℝ) < (#D_part : ℝ) + ν * (Fintype.card V : ℝ))
    (hA_add_D_lb : (5 / 6) * τ * (Fintype.card V : ℝ) ≤ (#A : ℝ) + (#D_part : ℝ))
    (hAD_CD : (D.arcCountBetween (A ∪ D_part) (C ∪ D_part) : ℝ) ≤
      ν * (Fintype.card V : ℝ) ^ 2) :
    IsNicePartition D ε (2 * c₀ + 12) A B C D_part := by
  classical
  suffices hgoals :
      |((#A : ℝ) + (#C : ℝ)) - (Fintype.card V : ℝ) / 2| ≤
        (2 * c₀ + 12) * ε * (Fintype.card V : ℝ) ∧
      |(#B : ℝ) - (Fintype.card V : ℝ) / 4| ≤ (2 * c₀ + 12) * ε * (Fintype.card V : ℝ) ∧
      |(#D_part : ℝ) - (Fintype.card V : ℝ) / 4| ≤ (2 * c₀ + 12) * ε * (Fintype.card V : ℝ) ∧
      (D.arcCountBetween (A ∪ D_part) (C ∪ D_part) : ℝ) ≤
        ε ^ 2 * (Fintype.card V : ℝ) ^ 2 from
    { part := hP
      card_A_le_C := hAC
      card_AC_close := hgoals.1
      card_B_close := hgoals.2.1
      card_D_close := hgoals.2.2.1
      arcCount_AD_CD_le := hgoals.2.2.2 }
  obtain ⟨n, hn_eq⟩ : ∃ n : ℝ, (Fintype.card V : ℝ) = n := ⟨_, rfl⟩
  rw [hn_eq] at hn_large hore hBD hA_add_D_lb hAD_CD ⊢
  let rν : ℝ := Real.sqrt ν
  have hrν_pos : 0 < rν := Real.sqrt_pos.mpr hν0
  have hrν_sq : rν ^ 2 = ν := Real.sq_sqrt hν0.le
  have hrν_le_τ : rν ≤ τ / 20 := by
    have h1 : Real.sqrt ν ≤ Real.sqrt ((τ / 20) ^ 2) := Real.sqrt_le_sqrt hν_le_τ
    rwa [Real.sqrt_sq (by positivity)] at h1
  have hε_le_116 : ε ≤ 1 / 16 := hε_small.trans (by
    have : (16 : ℝ) ≤ 16 * (c₀ + 1) := by linarith
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) this)
  have hτ_le_1 : τ ≤ 1 := hτ_le_ε.trans (by nlinarith)
  have hτ_le_eps : τ ≤ ε := hτ_le_ε.trans (by nlinarith)
  have hrν_le_1 : rν ≤ 1 := hrν_le_τ.trans (by linarith)
  have hν_le_rν : ν ≤ rν := by nlinarith
  have hν_le_τ2 : ν ≤ τ / 20 := hν_le_τ.trans (by nlinarith)
  have hrν_n_gt : 20 < rν * n := by
    have h1 : 20 / rν < n := by linarith
    exact ((div_lt_iff₀ hrν_pos).mp h1).trans_eq (mul_comm _ _)
  have hn_pos : 0 < n := by
    have hdiv : 0 < 20 / rν := div_pos (by norm_num) hrν_pos
    linarith only [hn_large, hdiv]
  have hn_card_pos : 0 < (Fintype.card V : ℝ) := hn_eq.symm ▸ hn_pos
  have htot : (#A : ℝ) + (#B : ℝ) + (#C : ℝ) + (#D_part : ℝ) = n := by
    have h : ((#A + #B + #C + #D_part : ℕ) : ℝ) = (Fintype.card V : ℝ) :=
      Nat.cast_inj.mpr hP.card_sum
    push_cast at h; rwa [hn_eq] at h
  have hν_div_rν : ν / rν = rν := by rw [← hrν_sq]; field_simp [hrν_pos.ne']
  let AL : Finset V := A.filter (fun a ↦ rν * n ≤ (outDegreeIn D a (C ∪ D_part) : ℝ))
  let CL : Finset V := C.filter (fun c ↦ rν * n ≤ (inDegreeIn D c (A ∪ D_part) : ℝ))
  let DL : Finset V :=
    D_part.filter (fun d ↦ rν * n ≤ (outDegreeIn D d (C ∪ D_part) : ℝ)) ∪
    D_part.filter (fun d ↦ rν * n ≤ (inDegreeIn D d (A ∪ D_part) : ℝ))
  have hAL_card : (#AL : ℝ) ≤ rν * n := by
    have hsub : AL ⊆ (A ∪ D_part).filter (fun a ↦ rν * n ≤ (outDegreeIn D a (C ∪ D_part) : ℝ)) :=
      filter_subset_filter _ subset_union_left
    have h1 := card_outDegreeIn_ge_of_arcCountBetween_le D (A ∪ D_part) (C ∪ D_part) hrν_pos
      hn_card_pos (by rw [hn_eq]; exact hAD_CD)
    rw [hn_eq, hν_div_rν] at h1
    exact (Nat.cast_le.mpr (card_le_card hsub)).trans h1
  have hCL_card : (#CL : ℝ) ≤ rν * n := by
    have hsub : CL ⊆ (C ∪ D_part).filter (fun c ↦ rν * n ≤ (inDegreeIn D c (A ∪ D_part) : ℝ)) :=
      filter_subset_filter _ subset_union_left
    have h1 := card_inDegreeIn_ge_of_arcCountBetween_le D (A ∪ D_part) (C ∪ D_part) hrν_pos
      hn_card_pos (by rw [hn_eq]; exact hAD_CD)
    rw [hn_eq, hν_div_rν] at h1
    exact (Nat.cast_le.mpr (card_le_card hsub)).trans h1
  have hDL_card : (#DL : ℝ) ≤ 2 * rν * n := by
    have hsub1 : D_part.filter (fun d ↦ rν * n ≤ (outDegreeIn D d (C ∪ D_part) : ℝ)) ⊆
        (A ∪ D_part).filter (fun d ↦ rν * n ≤ (outDegreeIn D d (C ∪ D_part) : ℝ)) :=
      filter_subset_filter _ subset_union_right
    have hsub2 : D_part.filter (fun d ↦ rν * n ≤ (inDegreeIn D d (A ∪ D_part) : ℝ)) ⊆
        (C ∪ D_part).filter (fun d ↦ rν * n ≤ (inDegreeIn D d (A ∪ D_part) : ℝ)) :=
      filter_subset_filter _ subset_union_right
    have h1 := card_outDegreeIn_ge_of_arcCountBetween_le D (A ∪ D_part) (C ∪ D_part) hrν_pos
      hn_card_pos (by rw [hn_eq]; exact hAD_CD)
    have h2 := card_inDegreeIn_ge_of_arcCountBetween_le D (A ∪ D_part) (C ∪ D_part) hrν_pos
      hn_card_pos (by rw [hn_eq]; exact hAD_CD)
    rw [hn_eq, hν_div_rν] at h1 h2
    have hu : (#DL : ℝ) ≤
        (#(D_part.filter (fun d ↦ rν * n ≤ (outDegreeIn D d (C ∪ D_part) : ℝ))) : ℝ) +
        (#(D_part.filter (fun d ↦ rν * n ≤ (inDegreeIn D d (A ∪ D_part) : ℝ))) : ℝ) := by
      exact_mod_cast card_union_le _ _
    have h1' : (#(D_part.filter (fun d ↦ rν * n ≤ (outDegreeIn D d (C ∪ D_part) : ℝ))) : ℝ) ≤
        rν * n := (Nat.cast_le.mpr (card_le_card hsub1)).trans h1
    have h2' : (#(D_part.filter (fun d ↦ rν * n ≤ (inDegreeIn D d (A ∪ D_part) : ℝ))) : ℝ) ≤
        rν * n := (Nat.cast_le.mpr (card_le_card hsub2)).trans h2
    linarith
  have hACr : (#A : ℝ) ≤ (#C : ℝ) := Nat.cast_le.mpr hAC
  have hτn_pos : 0 < τ * n := mul_pos hτ0 hn_pos
  have h2rν_assoc : 2 * rν * n = 2 * (rν * n) := by ring
  have h3rν_assoc : 3 * rν * n = 3 * (rν * n) := by ring
  -- Claim 1 (part 1): `τ * n / 2 < #D_part`
  have hD_lb1 : τ * n / 2 < (#D_part : ℝ) := by
    by_contra hle; push Not at hle
    have hB_small : (#B : ℝ) ≤ 2 * (τ * n) / 3 := by
      have : ν * n ≤ τ * n / 20 := by
        calc ν * n ≤ (τ / 20) * n := mul_le_mul_of_nonneg_right hν_le_τ2 hn_pos.le
          _ = τ * n / 20 := by ring
      linarith only [hBD, hle, this, hτn_pos]
    have hA_ge : τ * n / 3 ≤ (#A : ℝ) := by
      have hassoc : (5 / 6) * τ * n = 5 * (τ * n) / 6 := by ring
      linarith only [hA_add_D_lb, hle, hassoc]
    have hC_ge : τ * n / 3 ≤ (#C : ℝ) := hA_ge.trans hACr
    have hA_rem : (A \ AL).Nonempty := by
      rw [← card_pos]
      have h1 : #A ≤ #(A \ AL) + #AL := by
        have := card_sdiff_add_card_inter A AL
        have h2 : #(A ∩ AL) ≤ #AL := card_le_card inter_subset_right
        omega
      have h1r : (#A : ℝ) ≤ (#(A \ AL) : ℝ) + (#AL : ℝ) := by exact_mod_cast h1
      have h2 : rν * n ≤ τ * n / 20 := by
        calc rν * n ≤ (τ / 20) * n := mul_le_mul_of_nonneg_right hrν_le_τ hn_pos.le
          _ = τ * n / 20 := by ring
      exact Nat.cast_pos (α := ℝ).mp (by linarith only [hA_ge, hAL_card, h1r, h2, hτn_pos])
    obtain ⟨a, ha_mem, ha_degA⟩ := exists_low_outDegree_in_subset hD hA_rem
    have haA : a ∈ A := (mem_sdiff.mp ha_mem).1
    have ha_not_AL : a ∉ AL := (mem_sdiff.mp ha_mem).2
    have ha_CD : (outDegreeIn D a (C ∪ D_part) : ℝ) < rν * n := by
      by_contra hge; push Not at hge
      exact ha_not_AL (mem_filter.mpr ⟨haA, hge⟩)
    let ExclC : Finset V := CL ∪ outNeighborsIn D a C
    have hExclC_card : (#ExclC : ℝ) ≤ 2 * rν * n := by
      have hu : (#ExclC : ℝ) ≤ (#CL : ℝ) + (outDegreeIn D a C : ℝ) := by
        exact_mod_cast card_union_le CL (outNeighborsIn D a C)
      have houtC : (outDegreeIn D a C : ℝ) ≤ (outDegreeIn D a (C ∪ D_part) : ℝ) :=
        Nat.cast_le.mpr (outDegreeIn_mono a subset_union_left)
      linarith only [hu, hCL_card, houtC, ha_CD, h2rν_assoc]
    have hC_rem : (C \ ExclC).Nonempty := by
      rw [← card_pos]
      have h1 : #C ≤ #(C \ ExclC) + #ExclC := by
        have := card_sdiff_add_card_inter C ExclC
        have h2 : #(C ∩ ExclC) ≤ #ExclC := card_le_card inter_subset_right
        omega
      have h1r : (#C : ℝ) ≤ (#(C \ ExclC) : ℝ) + (#ExclC : ℝ) := by exact_mod_cast h1
      have h2 : 2 * rν * n ≤ τ * n / 10 := by
        have hmul := mul_le_mul_of_nonneg_right hrν_le_τ hn_pos.le
        calc 2 * rν * n = 2 * (rν * n) := by ring
          _ ≤ 2 * ((τ / 20) * n) := by linarith only [hmul]
          _ = τ * n / 10 := by ring
      exact Nat.cast_pos (α := ℝ).mp (by linarith only [h1r, hExclC_card, hC_ge, h2, hτn_pos])
    obtain ⟨c, hc_mem, hc_degC⟩ := exists_low_inDegree_in_subset hD hC_rem
    have hcC : c ∈ C := (mem_sdiff.mp hc_mem).1
    have hc_not_ExclC : c ∉ ExclC := (mem_sdiff.mp hc_mem).2
    have hc_not_CL : c ∉ CL := fun h ↦ hc_not_ExclC (mem_union_left _ h)
    have hac_not : ¬ D.Adj a c := fun hadj ↦
      hc_not_ExclC (mem_union_right _ (mem_outNeighborsIn_iff.mpr ⟨hcC, hadj⟩))
    have hc_AD : (inDegreeIn D c (A ∪ D_part) : ℝ) < rν * n := by
      by_contra hge; push Not at hge
      exact hc_not_CL (mem_filter.mpr ⟨hcC, hge⟩)
    have hac_ne : a ≠ c := fun h ↦ disjoint_left.mp hP.disj_AC haA (h ▸ hcC)
    have hore_ac : (oreSum D : ℝ) ≤ (D.outDegree a : ℝ) + (D.inDegree c : ℝ) := by
      exact_mod_cast oreSum_le hac_ne hac_not
    have ha_out_tot : (D.outDegree a : ℝ) ≤ (#A : ℝ) / 2 + (#B : ℝ) + 2 * rν * n := by
      have h1 : (D.outDegree a : ℝ) ≤
          (outDegreeIn D a A : ℝ) + (#B : ℝ) + (outDegreeIn D a (C ∪ D_part) : ℝ) := by
        exact_mod_cast outDegree_le_part_bounds D hP a
      linarith only [h1, ha_degA, hAL_card, ha_CD, h2rν_assoc]
    have hc_in_tot : (D.inDegree c : ℝ) ≤ (#B : ℝ) + (#C : ℝ) / 2 + 3 * rν * n := by
      have h1 : (D.inDegree c : ℝ) ≤
          (#B : ℝ) + (inDegreeIn D c C : ℝ) + (inDegreeIn D c (A ∪ D_part) : ℝ) := by
        exact_mod_cast inDegree_le_part_bounds D hP c
      linarith only [h1, hc_degC, hExclC_card, hc_AD, h2rν_assoc, h3rν_assoc]
    have hAC_half : (#A : ℝ) / 2 + (#C : ℝ) / 2 ≤ n / 2 := by
      have hB0 : 0 ≤ (#B : ℝ) := Nat.cast_nonneg _
      have hD0 : 0 ≤ (#D_part : ℝ) := Nat.cast_nonneg _
      linarith only [htot, hB0, hD0]
    have hrν_τ_n : 5 * rν * n ≤ τ * n / 4 := by
      have hmul := mul_le_mul_of_nonneg_right hrν_le_τ hn_pos.le
      calc 5 * rν * n = 5 * (rν * n) := by ring
        _ ≤ 5 * ((τ / 20) * n) := by linarith only [hmul]
        _ = τ * n / 4 := by ring
    have hc₀_eps : c₀ * ε ≤ 1 / 16 := by
      have : c₀ * ε ≤ c₀ * (1 / (16 * (c₀ + 1))) :=
        mul_le_mul_of_nonneg_left hε_small hc₀
      have hdiv : c₀ * (1 / (16 * (c₀ + 1))) ≤ 1 / 16 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith only [hc₀]
      linarith only [this, hdiv]
    have hc₀_eps_n : c₀ * ε * n ≤ n / 16 :=
      (mul_le_mul_of_nonneg_right hc₀_eps hn_pos.le).trans_eq (by ring)
    have hτ_eps_n : τ * n ≤ ε * n := mul_le_mul_of_nonneg_right hτ_le_eps hn_pos.le
    have heps_n : ε * n ≤ n / 16 :=
      (mul_le_mul_of_nonneg_right hε_le_116 hn_pos.le).trans_eq (by ring)
    have hmul_assoc : (3 / 4 - c₀ * ε) * n = 3 * n / 4 - c₀ * ε * n := by ring
    have h5rν_assoc : 5 * rν * n = 2 * rν * n + 3 * rν * n := by ring
    linarith only [hore, hore_ac, ha_out_tot, hc_in_tot, hAC_half, hB_small,
      hrν_τ_n, hc₀_eps_n, hτ_eps_n, heps_n, hmul_assoc, h5rν_assoc, hn_pos]
  -- Claim 1 (part 2): `#D_part ≤ n / 4 + (c₀ + 1) * ε * n`
  have hD_ub : (#D_part : ℝ) ≤ n / 4 + (c₀ + 1) * ε * n := by
    let D' : Finset V := D_part \ DL
    have hD'_lb : τ * n / 3 < (#D' : ℝ) := by
      have h1 : #D_part ≤ #D' + #DL := by
        have := card_sdiff_add_card_inter D_part DL
        have h2 : #(D_part ∩ DL) ≤ #DL := card_le_card inter_subset_right
        dsimp [D']; omega
      have h1r : (#D_part : ℝ) ≤ (#D' : ℝ) + (#DL : ℝ) := by exact_mod_cast h1
      have h2 : 2 * rν * n ≤ τ * n / 10 := by
        have hmul := mul_le_mul_of_nonneg_right hrν_le_τ hn_pos.le
        calc 2 * rν * n = 2 * (rν * n) := by ring
          _ ≤ 2 * ((τ / 20) * n) := by linarith only [hmul]
          _ = τ * n / 10 := by ring
      linarith only [hD_lb1, h1r, hDL_card, h2, hτn_pos]
    have hnot_tourn : ∃ d₁ ∈ D', ∃ d₂ ∈ D', d₁ ≠ d₂ ∧ ¬ D.Adj d₁ d₂ ∧ ¬ D.Adj d₂ d₁ := by
      by_contra h_all; push Not at h_all
      have hadj_pair : ∀ x ∈ D', ∀ y ∈ D', x ≠ y → D.Adj x y ∨ D.Adj y x := by
        intro x hx y hy hxy
        by_cases h1 : D.Adj x y
        · exact Or.inl h1
        · exact Or.inr (h_all x hx y hy hxy h1)
      have hcard_ge2 : 2 ≤ #D' := by
        have hD'_gt1 : (1 : ℝ) < (#D' : ℝ) := by
          have h4 : (4 : ℝ) ≤ τ * n := by
            have hrν_τ : rν * n ≤ τ * n :=
              mul_le_mul_of_nonneg_right (hrν_le_τ.trans (by linarith only [hτ0])) hn_pos.le
            linarith only [hrν_n_gt, hrν_τ]
          linarith only [hD'_lb, h4]
        exact Nat.cast_lt (α := ℝ).mp (by simp only [Nat.cast_one]; exact hD'_gt1)
      have h2 : 2 * D.arcCountBetween D' D' = #D' * (#D' - 1) := by
        rw [Digraph.arcCountBetween_eq_card_filter, Nat.mul_sub_one, ← offDiag_card]
        have heq : (D' ×ˢ D').filter (fun p ↦ D.Adj p.1 p.2) ∪
            ((D' ×ˢ D').filter (fun p ↦ D.Adj p.1 p.2)).map
              ⟨Prod.swap, Prod.swap_injective⟩ = D'.offDiag := by
          ext ⟨x, y⟩
          simp only [mem_union, mem_filter, mem_product, mem_map, Function.Embedding.coeFn_mk,
            Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq, mem_offDiag]
          constructor
          · rintro (⟨⟨hx, hy⟩, hadj⟩ | ⟨b, a, ⟨⟨hb, ha⟩, hadj⟩, rfl, rfl⟩)
            · exact ⟨hx, hy, fun h ↦ hD.isLoopless x (h ▸ hadj)⟩
            · exact ⟨ha, hb, fun h ↦ hD.isLoopless b (h ▸ hadj)⟩
          · rintro ⟨hx, hy, hxy⟩
            rcases hadj_pair x hx y hy hxy with h | h
            · exact Or.inl ⟨⟨hx, hy⟩, h⟩
            · exact Or.inr ⟨y, x, ⟨⟨hy, hx⟩, h⟩, rfl, rfl⟩
        have hdisj : Disjoint ((D' ×ˢ D').filter (fun p ↦ D.Adj p.1 p.2))
            (((D' ×ˢ D').filter (fun p ↦ D.Adj p.1 p.2)).map
              ⟨Prod.swap, Prod.swap_injective⟩) := by
          rw [disjoint_left]
          rintro ⟨x, y⟩ h1 h2
          simp only [mem_filter, mem_product, mem_map, Function.Embedding.coeFn_mk,
            Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq] at h1 h2
          rcases h2 with ⟨b, a, ⟨_, hadj2⟩, rfl, rfl⟩
          exact hD h1.2 hadj2
        have hc := card_union_of_disjoint hdisj
        rw [heq, card_map] at hc
        omega
      have harc_D' : D.arcCountBetween D' D' ≤ D.arcCountBetween (A ∪ D_part) (C ∪ D_part) :=
        (D.arcCountBetween_mono_left (sdiff_subset.trans subset_union_right) _).trans
          (D.arcCountBetween_mono_right _ (sdiff_subset.trans subset_union_right))
      have hquad : (#D' : ℝ) * ((#D' : ℝ) - 1) ≤ 2 * ν * n ^ 2 := by
        have h1 : #D' * (#D' - 1) ≤ 2 * D.arcCountBetween D' D' := h2.ge
        have h1r : (#D' : ℝ) * ((#D' : ℝ) - 1) ≤ 2 * (D.arcCountBetween D' D' : ℝ) := by
          have : ((#D' * (#D' - 1) : ℕ) : ℝ) ≤ (2 * D.arcCountBetween D' D' : ℝ) := by
            exact_mod_cast h1
          rwa [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one] at this
        have h2r : (D.arcCountBetween D' D' : ℝ) ≤ ν * n ^ 2 :=
          (Nat.cast_le.mpr harc_D').trans hAD_CD
        linarith only [h1r, h2r]
      have hτn_gt : 60 < τ * n := by
        have : rν * n ≤ τ * n / 20 := by
          calc rν * n ≤ (τ / 20) * n := mul_le_mul_of_nonneg_right hrν_le_τ hn_pos.le
            _ = τ * n / 20 := by ring
        linarith only [hrν_n_gt, this]
      have hD'_gt20 : 20 < (#D' : ℝ) := by linarith only [hD'_lb, hτn_gt]
      have hsq_lb : (τ * n / 3) * (τ * n / 3 - 1) < 2 * ν * n ^ 2 := by
        have h1 : (τ * n / 3) * (τ * n / 3 - 1) < (#D' : ℝ) * ((#D' : ℝ) - 1) := by
          nlinarith only [hD'_lb, hD'_gt20, hτn_gt]
        linarith only [h1, hquad]
      have hν_bound : 2 * ν * n ^ 2 ≤ (τ * n) ^ 2 / 200 := by
        have h1 : ν ≤ τ ^ 2 / 400 := by
          linarith only [hν_le_τ, show (τ / 20) ^ 2 = τ ^ 2 / 400 by ring]
        nlinarith only [h1, sq_nonneg n, show (τ * n) ^ 2 = τ ^ 2 * n ^ 2 by ring]
      nlinarith only [hsq_lb, hν_bound, hτn_gt]
    obtain ⟨d₁, hd₁, d₂, hd₂, hd₁₂_ne, hd₁₂_not, hd₂₁_not⟩ := hnot_tourn
    have hd₁D : d₁ ∈ D_part := (mem_sdiff.mp hd₁).1
    have hd₂D : d₂ ∈ D_part := (mem_sdiff.mp hd₂).1
    have hd₁_not_DL : d₁ ∉ DL := (mem_sdiff.mp hd₁).2
    have hd₂_not_DL : d₂ ∉ DL := (mem_sdiff.mp hd₂).2
    have hd₁_out_CD : (outDegreeIn D d₁ (C ∪ D_part) : ℝ) < rν * n := by
      by_contra hge; push Not at hge
      exact hd₁_not_DL (mem_union_left _ (mem_filter.mpr ⟨hd₁D, hge⟩))
    have hd₁_in_AD : (inDegreeIn D d₁ (A ∪ D_part) : ℝ) < rν * n := by
      by_contra hge; push Not at hge
      exact hd₁_not_DL (mem_union_right _ (mem_filter.mpr ⟨hd₁D, hge⟩))
    have hd₂_out_CD : (outDegreeIn D d₂ (C ∪ D_part) : ℝ) < rν * n := by
      by_contra hge; push Not at hge
      exact hd₂_not_DL (mem_union_left _ (mem_filter.mpr ⟨hd₂D, hge⟩))
    have hd₂_in_AD : (inDegreeIn D d₂ (A ∪ D_part) : ℝ) < rν * n := by
      by_contra hge; push Not at hge
      exact hd₂_not_DL (mem_union_right _ (mem_filter.mpr ⟨hd₂D, hge⟩))
    have hore1 : (oreSum D : ℝ) ≤ (D.outDegree d₁ : ℝ) + (D.inDegree d₂ : ℝ) := by
      exact_mod_cast oreSum_le hd₁₂_ne hd₁₂_not
    have hore2 : (oreSum D : ℝ) ≤ (D.outDegree d₂ : ℝ) + (D.inDegree d₁ : ℝ) := by
      exact_mod_cast oreSum_le hd₁₂_ne.symm hd₂₁_not
    have hdeg_d₁ : (D.outDegree d₁ : ℝ) + (D.inDegree d₁ : ℝ) ≤
        n - (#D_part : ℝ) + 2 * rν * n := by
      have h1 : (D.outDegree d₁ : ℝ) + (D.inDegree d₁ : ℝ) ≤
          (#A : ℝ) + (#B : ℝ) + (#C : ℝ) +
          (outDegreeIn D d₁ (C ∪ D_part) : ℝ) + (inDegreeIn D d₁ (A ∪ D_part) : ℝ) := by
        exact_mod_cast totalDegree_le_part_bounds hD hP d₁
      linarith only [h1, hd₁_out_CD, hd₁_in_AD, htot, h2rν_assoc]
    have hdeg_d₂ : (D.outDegree d₂ : ℝ) + (D.inDegree d₂ : ℝ) ≤
        n - (#D_part : ℝ) + 2 * rν * n := by
      have h1 : (D.outDegree d₂ : ℝ) + (D.inDegree d₂ : ℝ) ≤
          (#A : ℝ) + (#B : ℝ) + (#C : ℝ) +
          (outDegreeIn D d₂ (C ∪ D_part) : ℝ) + (inDegreeIn D d₂ (A ∪ D_part) : ℝ) := by
        exact_mod_cast totalDegree_le_part_bounds hD hP d₂
      linarith only [h1, hd₂_out_CD, hd₂_in_AD, htot, h2rν_assoc]
    have h2rν_eps_n : 2 * rν * n ≤ ε * n := by
      have h1 : 2 * rν ≤ ε := by linarith only [hrν_le_τ, hτ0, hτ_le_eps]
      exact mul_le_mul_of_nonneg_right h1 hn_pos.le
    have hmul_assoc : (3 / 4 - c₀ * ε) * n = 3 * n / 4 - c₀ * ε * n := by ring
    have hmul_c1 : (c₀ + 1) * ε * n = c₀ * ε * n + ε * n := by ring
    linarith only [hore, hore1, hore2, hdeg_d₁, hdeg_d₂, h2rν_eps_n, hmul_assoc, hmul_c1]
  -- Claim 2: `n / 4 - (c₀ + 4) * ε * n ≤ #B ≤ n / 4 + (c₀ + 2) * ε * n`
  have hB_ub : (#B : ℝ) ≤ n / 4 + (c₀ + 2) * ε * n := by
    have hν_eps_n : ν * n ≤ ε * n :=
      mul_le_mul_of_nonneg_right
        (hν_le_rν.trans (hrν_le_τ.trans (by linarith only [hτ0, hτ_le_eps]))) hn_pos.le
    have hm1 : (c₀ + 1) * ε * n = c₀ * ε * n + ε * n := by ring
    have hm2 : (c₀ + 2) * ε * n = c₀ * ε * n + 2 * ε * n := by ring
    linarith only [hBD, hD_ub, hν_eps_n, hm1, hm2]
  have hB_lb : n / 4 - (c₀ + 4) * ε * n ≤ (#B : ℝ) := by
    by_cases hA_case : (#A : ℝ) ≤ τ * n / 2
    · -- Case 1: `#A ≤ τ * n / 2`
      have hD_rem : (D_part \ DL).Nonempty := by
        rw [← card_pos]
        have h1 : #D_part ≤ #(D_part \ DL) + #DL := by
          have := card_sdiff_add_card_inter D_part DL
          have h2 : #(D_part ∩ DL) ≤ #DL := card_le_card inter_subset_right
          omega
        have h1r : (#D_part : ℝ) ≤ (#(D_part \ DL) : ℝ) + (#DL : ℝ) := by exact_mod_cast h1
        have h2 : 2 * rν * n ≤ τ * n / 10 := by
          have hmul := mul_le_mul_of_nonneg_right hrν_le_τ hn_pos.le
          calc 2 * rν * n = 2 * (rν * n) := by ring
            _ ≤ 2 * ((τ / 20) * n) := by linarith only [hmul]
            _ = τ * n / 10 := by ring
        have h10_2 : τ * n / 10 < τ * n / 2 := by linarith only [hτn_pos]
        exact Nat.cast_pos (α := ℝ).mp (by linarith only [hD_lb1, h1r, hDL_card, h2, h10_2])
      obtain ⟨d, hd_mem⟩ := hD_rem
      have hdD : d ∈ D_part := (mem_sdiff.mp hd_mem).1
      have hd_not_DL : d ∉ DL := (mem_sdiff.mp hd_mem).2
      have hd_out_CD : (outDegreeIn D d (C ∪ D_part) : ℝ) < rν * n := by
        by_contra hge; push Not at hge
        exact hd_not_DL (mem_union_left _ (mem_filter.mpr ⟨hdD, hge⟩))
      let ExclC : Finset V := CL ∪ outNeighborsIn D d C
      have hExclC_card : (#ExclC : ℝ) ≤ 2 * rν * n := by
        have hu : (#ExclC : ℝ) ≤ (#CL : ℝ) + (outDegreeIn D d C : ℝ) := by
          exact_mod_cast card_union_le CL (outNeighborsIn D d C)
        have houtC : (outDegreeIn D d C : ℝ) ≤ (outDegreeIn D d (C ∪ D_part) : ℝ) :=
          Nat.cast_le.mpr (outDegreeIn_mono d subset_union_left)
        linarith only [hu, hCL_card, houtC, hd_out_CD, h2rν_assoc]
      have hC_rem : (C \ ExclC).Nonempty := by
        rw [← card_pos]
        have h1 : #C ≤ #(C \ ExclC) + #ExclC := by
          have := card_sdiff_add_card_inter C ExclC
          have h2 : #(C ∩ ExclC) ≤ #ExclC := card_le_card inter_subset_right
          omega
        have h1r : (#C : ℝ) ≤ (#(C \ ExclC) : ℝ) + (#ExclC : ℝ) := by exact_mod_cast h1
        have hc₀_eps : c₀ * ε ≤ 1 / 16 := by
          have : c₀ * ε ≤ c₀ * (1 / (16 * (c₀ + 1))) := mul_le_mul_of_nonneg_left hε_small hc₀
          have hdiv : c₀ * (1 / (16 * (c₀ + 1))) ≤ 1 / 16 := by
            rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith only [hc₀]
          linarith only [this, hdiv]
        have hc₀_eps_n : c₀ * ε * n ≤ n / 16 :=
          (mul_le_mul_of_nonneg_right hc₀_eps hn_pos.le).trans_eq (by ring)
        have heps_n : ε * n ≤ n / 16 :=
          (mul_le_mul_of_nonneg_right hε_le_116 hn_pos.le).trans_eq (by ring)
        have hτ_n : τ * n ≤ n / 16 :=
          (mul_le_mul_of_nonneg_right hτ_le_eps hn_pos.le).trans heps_n
        have hrν_n : 2 * rν * n ≤ n / 16 := by
          have h2rν : 2 * rν * n ≤ τ * n := by
            have hmul := mul_le_mul_of_nonneg_right hrν_le_τ hn_pos.le
            calc 2 * rν * n = 2 * (rν * n) := by ring
              _ ≤ 2 * ((τ / 20) * n) := by linarith only [hmul]
              _ ≤ τ * n := by linarith only [hτn_pos]
          linarith only [h2rν, hτ_n]
        have hm2 : (c₀ + 2) * ε * n = c₀ * ε * n + 2 * (ε * n) := by ring
        have hm1 : (c₀ + 1) * ε * n = c₀ * ε * n + ε * n := by ring
        have hτ_half : τ * n / 2 ≤ n / 32 := by linarith only [hτ_n]
        have hquarter : n / 4 + n / 16 + n / 16 + n / 4 + n / 16 + n / 32 + n / 16 < n := by
          linarith only [hn_pos]
        exact Nat.cast_pos (α := ℝ).mp (by linarith [htot, hB_ub, hD_ub, hA_case, h1r, hExclC_card,
          hc₀_eps_n, heps_n, hrν_n, hm2, hm1, hτ_half, hquarter])
      obtain ⟨c, hc_mem, hc_degC⟩ := exists_low_inDegree_in_subset hD hC_rem
      have hcC : c ∈ C := (mem_sdiff.mp hc_mem).1
      have hc_not_ExclC : c ∉ ExclC := (mem_sdiff.mp hc_mem).2
      have hc_not_CL : c ∉ CL := fun h ↦ hc_not_ExclC (mem_union_left _ h)
      have hdc_not : ¬ D.Adj d c := fun hadj ↦
        hc_not_ExclC (mem_union_right _ (mem_outNeighborsIn_iff.mpr ⟨hcC, hadj⟩))
      have hc_AD : (inDegreeIn D c (A ∪ D_part) : ℝ) < rν * n := by
        by_contra hge; push Not at hge
        exact hc_not_CL (mem_filter.mpr ⟨hcC, hge⟩)
      have hdc_ne : d ≠ c := fun h ↦ disjoint_left.mp hP.disj_CD hcC (h ▸ hdD)
      have hore_dc : (oreSum D : ℝ) ≤ (D.outDegree d : ℝ) + (D.inDegree c : ℝ) := by
        exact_mod_cast oreSum_le hdc_ne hdc_not
      have hd_out_tot : (D.outDegree d : ℝ) ≤ (#A : ℝ) + (#B : ℝ) + rν * n := by
        have h1 : (D.outDegree d : ℝ) ≤
            (outDegreeIn D d A : ℝ) + (#B : ℝ) + (outDegreeIn D d (C ∪ D_part) : ℝ) := by
          exact_mod_cast outDegree_le_part_bounds D hP d
        have h2 : (outDegreeIn D d A : ℝ) ≤ (#A : ℝ) := Nat.cast_le.mpr (outDegreeIn_le_card D d A)
        linarith only [h1, h2, hd_out_CD]
      have hc_in_tot : (D.inDegree c : ℝ) ≤ (#B : ℝ) + (#C : ℝ) / 2 + 3 * rν * n := by
        have h1 : (D.inDegree c : ℝ) ≤
            (#B : ℝ) + (inDegreeIn D c C : ℝ) + (inDegreeIn D c (A ∪ D_part) : ℝ) := by
          exact_mod_cast inDegree_le_part_bounds D hP c
        linarith only [h1, hc_degC, hExclC_card, hc_AD, h2rν_assoc, h3rν_assoc]
      have hτ_eps_n : τ * n ≤ ε * n := mul_le_mul_of_nonneg_right hτ_le_eps hn_pos.le
      have hrν_eps_n : rν * n ≤ ε * n / 20 := by
        have h1 : rν ≤ ε / 20 := hrν_le_τ.trans
          (div_le_div_of_nonneg_right hτ_le_eps (by norm_num))
        calc rν * n ≤ (ε / 20) * n := mul_le_mul_of_nonneg_right h1 hn_pos.le
          _ = ε * n / 20 := by ring
      have hν_eps_n : ν * n ≤ ε * n :=
        mul_le_mul_of_nonneg_right
          (hν_le_rν.trans (hrν_le_τ.trans (by linarith only [hτ0, hτ_le_eps]))) hn_pos.le
      have hmul_assoc : (3 / 4 - c₀ * ε) * n = 3 * n / 4 - c₀ * ε * n := by ring
      have hmul_c4 : (c₀ + 4) * ε * n = c₀ * ε * n + 4 * (ε * n) := by ring
      have hhalf_sum : (#A : ℝ) + (#B : ℝ) + (#C : ℝ) / 2 + (#D_part : ℝ) / 2 =
          n / 2 + (#A : ℝ) / 2 + (#B : ℝ) / 2 := by linarith only [htot]
      have h34 : 3 * n / 4 - n / 2 = n / 4 := by ring
      have hrem_eps : 4 * (rν * n) + ν * n / 2 + τ * n / 4 ≤ 4 * (ε * n) := by
        have heps_nn : 0 ≤ ε * n := mul_nonneg hε0.le hn_pos.le
        linarith only [hrν_eps_n, hν_eps_n, hτ_eps_n, heps_nn]
      linarith only [hore, hore_dc, hd_out_tot, hc_in_tot, hhalf_sum, hBD, hA_case,
        h34, hrem_eps, hmul_assoc, hmul_c4, h2rν_assoc, h3rν_assoc]
    · -- Case 2: `τ * n / 2 < #A`
      push Not at hA_case
      have hA_rem : (A \ AL).Nonempty := by
        rw [← card_pos]
        have h1 : #A ≤ #(A \ AL) + #AL := by
          have := card_sdiff_add_card_inter A AL
          have h2 : #(A ∩ AL) ≤ #AL := card_le_card inter_subset_right
          omega
        have h1r : (#A : ℝ) ≤ (#(A \ AL) : ℝ) + (#AL : ℝ) := by exact_mod_cast h1
        have h2 : rν * n ≤ τ * n / 20 := by
          calc rν * n ≤ (τ / 20) * n := mul_le_mul_of_nonneg_right hrν_le_τ hn_pos.le
            _ = τ * n / 20 := by ring
        have h20_2 : τ * n / 20 < τ * n / 2 := by linarith only [hτn_pos]
        exact Nat.cast_pos (α := ℝ).mp (by linarith only [hA_case, hAL_card, h1r, h2, h20_2])
      obtain ⟨a, ha_mem, ha_degA⟩ := exists_low_outDegree_in_subset hD hA_rem
      have haA : a ∈ A := (mem_sdiff.mp ha_mem).1
      have ha_not_AL : a ∉ AL := (mem_sdiff.mp ha_mem).2
      have ha_CD : (outDegreeIn D a (C ∪ D_part) : ℝ) < rν * n := by
        by_contra hge; push Not at hge
        exact ha_not_AL (mem_filter.mpr ⟨haA, hge⟩)
      let ExclC : Finset V := CL ∪ outNeighborsIn D a C
      have hExclC_card : (#ExclC : ℝ) ≤ 2 * rν * n := by
        have hu : (#ExclC : ℝ) ≤ (#CL : ℝ) + (outDegreeIn D a C : ℝ) := by
          exact_mod_cast card_union_le CL (outNeighborsIn D a C)
        have houtC : (outDegreeIn D a C : ℝ) ≤ (outDegreeIn D a (C ∪ D_part) : ℝ) :=
          Nat.cast_le.mpr (outDegreeIn_mono a subset_union_left)
        linarith only [hu, hCL_card, houtC, ha_CD, h2rν_assoc]
      have hC_rem : (C \ ExclC).Nonempty := by
        rw [← card_pos]
        have h1 : #C ≤ #(C \ ExclC) + #ExclC := by
          have := card_sdiff_add_card_inter C ExclC
          have h2 : #(C ∩ ExclC) ≤ #ExclC := card_le_card inter_subset_right
          omega
        have h1r : (#C : ℝ) ≤ (#(C \ ExclC) : ℝ) + (#ExclC : ℝ) := by exact_mod_cast h1
        have h2 : 2 * rν * n ≤ τ * n / 10 := by
          have hmul := mul_le_mul_of_nonneg_right hrν_le_τ hn_pos.le
          calc 2 * rν * n = 2 * (rν * n) := by ring
            _ ≤ 2 * ((τ / 20) * n) := by linarith only [hmul]
            _ = τ * n / 10 := by ring
        have h10_2 : τ * n / 10 < τ * n / 2 := by linarith only [hτn_pos]
        exact Nat.cast_pos (α := ℝ).mp
          (by linarith only [h1r, hExclC_card, hACr, hA_case, h2, h10_2])
      obtain ⟨c, hc_mem, hc_degC⟩ := exists_low_inDegree_in_subset hD hC_rem
      have hcC : c ∈ C := (mem_sdiff.mp hc_mem).1
      have hc_not_ExclC : c ∉ ExclC := (mem_sdiff.mp hc_mem).2
      have hc_not_CL : c ∉ CL := fun h ↦ hc_not_ExclC (mem_union_left _ h)
      have hac_not : ¬ D.Adj a c := fun hadj ↦
        hc_not_ExclC (mem_union_right _ (mem_outNeighborsIn_iff.mpr ⟨hcC, hadj⟩))
      have hc_AD : (inDegreeIn D c (A ∪ D_part) : ℝ) < rν * n := by
        by_contra hge; push Not at hge
        exact hc_not_CL (mem_filter.mpr ⟨hcC, hge⟩)
      have hac_ne : a ≠ c := fun h ↦ disjoint_left.mp hP.disj_AC haA (h ▸ hcC)
      have hore_ac : (oreSum D : ℝ) ≤ (D.outDegree a : ℝ) + (D.inDegree c : ℝ) := by
        exact_mod_cast oreSum_le hac_ne hac_not
      have ha_out_tot : (D.outDegree a : ℝ) ≤ (#A : ℝ) / 2 + (#B : ℝ) + 2 * rν * n := by
        have h1 : (D.outDegree a : ℝ) ≤
            (outDegreeIn D a A : ℝ) + (#B : ℝ) + (outDegreeIn D a (C ∪ D_part) : ℝ) := by
          exact_mod_cast outDegree_le_part_bounds D hP a
        linarith only [h1, ha_degA, hAL_card, ha_CD, h2rν_assoc]
      have hc_in_tot : (D.inDegree c : ℝ) ≤ (#B : ℝ) + (#C : ℝ) / 2 + 3 * rν * n := by
        have h1 : (D.inDegree c : ℝ) ≤
            (#B : ℝ) + (inDegreeIn D c C : ℝ) + (inDegreeIn D c (A ∪ D_part) : ℝ) := by
          exact_mod_cast inDegree_le_part_bounds D hP c
        linarith only [h1, hc_degC, hExclC_card, hc_AD, h2rν_assoc, h3rν_assoc]
      have hrν_eps_n : rν * n ≤ ε * n / 20 := by
        have h1 : rν ≤ ε / 20 := hrν_le_τ.trans
          (div_le_div_of_nonneg_right hτ_le_eps (by norm_num))
        calc rν * n ≤ (ε / 20) * n := mul_le_mul_of_nonneg_right h1 hn_pos.le
          _ = ε * n / 20 := by ring
      have hν_eps_n : ν * n ≤ ε * n :=
        mul_le_mul_of_nonneg_right
          (hν_le_rν.trans (hrν_le_τ.trans (by linarith only [hτ0, hτ_le_eps]))) hn_pos.le
      have hmul_assoc : (3 / 4 - c₀ * ε) * n = 3 * n / 4 - c₀ * ε * n := by ring
      have hmul_c4 : (c₀ + 4) * ε * n = c₀ * ε * n + 4 * (ε * n) := by ring
      have hhalf_sum : (#A : ℝ) / 2 + (#B : ℝ) + (#C : ℝ) / 2 + (#D_part : ℝ) / 2 =
          n / 2 + (#B : ℝ) / 2 := by linarith only [htot]
      have hD_half : τ * n / 4 < (#D_part : ℝ) / 2 := by linarith only [hD_lb1]
      have h34 : 3 * n / 4 - n / 2 = n / 4 := by ring
      have h5rν_ν : 5 * (rν * n) + ν * n / 2 ≤ 4 * (ε * n) := by
        have heps_nn : 0 ≤ ε * n := mul_nonneg hε0.le hn_pos.le
        linarith only [hrν_eps_n, hν_eps_n, heps_nn]
      linarith only [hore, hore_ac, ha_out_tot, hc_in_tot, hhalf_sum, hBD,
        h5rν_ν, hmul_assoc, hmul_c4, h2rν_assoc, h3rν_assoc]
  have hD_lb2 : n / 4 - (c₀ + 5) * ε * n ≤ (#D_part : ℝ) := by
    have hν_eps_n : ν * n ≤ ε * n :=
      mul_le_mul_of_nonneg_right
        (hν_le_rν.trans (hrν_le_τ.trans (by linarith only [hτ0, hτ_le_eps]))) hn_pos.le
    have hm1 : (c₀ + 4) * ε * n = c₀ * ε * n + 4 * ε * n := by ring
    have hm2 : (c₀ + 5) * ε * n = c₀ * ε * n + 5 * ε * n := by ring
    linarith only [hBD, hB_lb, hν_eps_n, hm1, hm2]
  have hν_le_εsq : ν ≤ ε ^ 2 :=
    (hν_le_rν.trans (hrν_le_τ.trans (by linarith only [hτ0]))).trans hτ_le_ε
  have heps_n : 0 ≤ ε * n := mul_nonneg hε0.le hn_pos.le
  have hc₀_n : 0 ≤ c₀ * ε * n := mul_nonneg (mul_nonneg hc₀ hε0.le) hn_pos.le
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [abs_le]
    have hm0 : 2 * c₀ * ε * n = 2 * (c₀ * ε * n) := by ring
    have hm1 : (2 * c₀ + 12) * ε * n = 2 * c₀ * ε * n + 12 * ε * n := by ring
    have hm2 : (c₀ + 1) * ε * n = c₀ * ε * n + ε * n := by ring
    have hm3 : (c₀ + 2) * ε * n = c₀ * ε * n + 2 * ε * n := by ring
    have hm4 : (c₀ + 4) * ε * n = c₀ * ε * n + 4 * ε * n := by ring
    have hm5 : (c₀ + 5) * ε * n = c₀ * ε * n + 5 * ε * n := by ring
    constructor <;>
      linarith [htot, hD_ub, hB_ub, hB_lb, hD_lb2, hm0, hm1, hm2, hm3, hm4, hm5, heps_n]
  · rw [abs_le]
    have hm0 : 2 * c₀ * ε * n = 2 * (c₀ * ε * n) := by ring
    have hm1 : (2 * c₀ + 12) * ε * n = 2 * c₀ * ε * n + 12 * ε * n := by ring
    have hm3 : (c₀ + 2) * ε * n = c₀ * ε * n + 2 * ε * n := by ring
    have hm4 : (c₀ + 4) * ε * n = c₀ * ε * n + 4 * ε * n := by ring
    constructor <;> linarith [hB_ub, hB_lb, hm0, hm1, hm3, hm4, heps_n, hc₀_n]
  · rw [abs_le]
    have hm0 : 2 * c₀ * ε * n = 2 * (c₀ * ε * n) := by ring
    have hm1 : (2 * c₀ + 12) * ε * n = 2 * c₀ * ε * n + 12 * ε * n := by ring
    have hm2 : (c₀ + 1) * ε * n = c₀ * ε * n + ε * n := by ring
    have hm5 : (c₀ + 5) * ε * n = c₀ * ε * n + 5 * ε * n := by ring
    constructor <;> linarith [hD_ub, hD_lb2, hm0, hm1, hm2, hm5, heps_n, hc₀_n]
  · exact hAD_CD.trans (mul_le_mul_of_nonneg_right hν_le_εsq (sq_nonneg n))

/-- **Existence of a nice partition in non-expanders (Lemma 4.2)**:
given `c₀ ≥ 0`, for sufficiently small `ε > 0`, `τ > 0`, `ν > 0` (`ν ≪ τ ≪ ε ≪ 1`) and
sufficiently large `n`, any `n`-vertex oriented graph `D` with `σ_{+-}(D) ≥ (3/4 - c₀ ε) n` that is
not a robust `(ν, τ)`-outexpander admits an `(ε, 2 * c₀ + 12)`-nice partition `(A, B, C, D_part)`
either in `D` or in `D.reverse` (obtained by reversing all arcs and swapping `A` and `C` when
`|C| < |A|`). -/
theorem exists_nicePartition_of_not_isRobustOutExpander {c₀ : ℝ} (hc₀ : 0 ≤ c₀) :
    ∃ ε₀ > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
      ∃ τ₀ > 0, ∀ {τ : ℝ}, 0 < τ → τ ≤ τ₀ →
        ∃ ν₀ > 0, ∀ {ν : ℝ}, 0 < ν → ν ≤ ν₀ →
          ∃ n₀ : ℕ, 3 ≤ n₀ ∧
            ∀ {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V),
              D.IsOriented → n₀ ≤ Fintype.card V → ¬ D.IsRobustOutExpander ν τ →
              (3 / 4 - c₀ * ε) * (Fintype.card V : ℝ) ≤ (oreSum D : ℝ) →
              ∃ A B C D_part : Finset V,
                IsNicePartition D ε (2 * c₀ + 12) A B C D_part ∨
                IsNicePartition D.reverse ε (2 * c₀ + 12) A B C D_part := by
  let ε₀ : ℝ := 1 / (16 * (c₀ + 1))
  refine ⟨ε₀, by positivity, fun {ε} hε0 hεε₀ ↦ ?_⟩
  let τ₀ : ℝ := ε ^ 2
  refine ⟨τ₀, by positivity, fun {τ} hτ0 hττ₀ ↦ ?_⟩
  let ν₀ : ℝ := (τ / 20) ^ 2
  refine ⟨ν₀, by positivity, fun {ν} hν0 hνν₀ ↦ ?_⟩
  let n₀ : ℕ := Nat.ceil (20 / Real.sqrt ν) + 4
  refine ⟨n₀, by omega, fun {V} _ _ D hD hn₀ hnot_exp hore ↦ ?_⟩
  let n : ℝ := (Fintype.card V : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr (by omega)
  have hn_large : 20 / Real.sqrt ν + 4 ≤ n := by
    have h1 : 20 / Real.sqrt ν ≤ (Nat.ceil (20 / Real.sqrt ν) : ℝ) := Nat.le_ceil _
    have h2 : ((Nat.ceil (20 / Real.sqrt ν) + 4 : ℕ) : ℝ) ≤ n := Nat.cast_le.mpr hn₀
    push_cast at h2; linarith
  rw [Digraph.isRobustOutExpander_iff] at hnot_exp
  push Not at hnot_exp
  obtain ⟨S, hS_low, hS_high, hR_lt⟩ := hnot_exp
  let R : Finset V := D.robustOutNeighborhood ν S
  let A₀ : Finset V := R ∩ S
  let B₀ : Finset V := R \ S
  let C₀ : Finset V := univ \ (R ∪ S)
  let D₀ : Finset V := S \ R
  have hP₀ : IsPartition4 A₀ B₀ C₀ D₀ :=
    { disj_AB := disjoint_inf_sdiff
      disj_AC := disjoint_left.mpr fun x hxA hxC ↦
        (mem_sdiff.mp hxC).2 (mem_union_left _ (mem_inter.mp hxA).1)
      disj_AD := disjoint_left.mpr fun x hxA hxD ↦
        (mem_sdiff.mp hxD).2 (mem_inter.mp hxA).1
      disj_BC := disjoint_left.mpr fun x hxB hxC ↦
        (mem_sdiff.mp hxC).2 (mem_union_left _ (mem_sdiff.mp hxB).1)
      disj_BD := disjoint_sdiff_sdiff
      disj_CD := disjoint_left.mpr fun x hxC hxD ↦
        (mem_sdiff.mp hxC).2 (mem_union_right _ (mem_sdiff.mp hxD).1)
      union_eq := by
        ext x; simp only [A₀, B₀, C₀, D₀, mem_union, mem_sdiff, mem_inter, mem_univ, true_and]
        tauto }
  have hA₀B₀ : #A₀ + #B₀ = #R := card_inter_add_card_sdiff R S
  have hA₀D₀ : #A₀ + #D₀ = #S := by
    dsimp only [A₀, D₀]; rw [inter_comm]; exact card_inter_add_card_sdiff S R
  have hA₀B₀r : (#A₀ : ℝ) + (#B₀ : ℝ) = (#R : ℝ) := by exact_mod_cast hA₀B₀
  have hA₀D₀r : (#A₀ : ℝ) + (#D₀ : ℝ) = (#S : ℝ) := by exact_mod_cast hA₀D₀
  have hBD₀ : (#B₀ : ℝ) < (#D₀ : ℝ) + ν * (Fintype.card V : ℝ) := by linarith
  have hA₀D₀_lb : (5 / 6) * τ * (Fintype.card V : ℝ) ≤ (#A₀ : ℝ) + (#D₀ : ℝ) := by
    have hτn_nn : 0 ≤ τ * (Fintype.card V : ℝ) := mul_nonneg hτ0.le hn_pos.le
    linarith
  have hAD_CD₀ :
      (D.arcCountBetween (A₀ ∪ D₀) (C₀ ∪ D₀) : ℝ) ≤ ν * (Fintype.card V : ℝ) ^ 2 := by
    have hsub1 : A₀ ∪ D₀ ⊆ S := by
      intro x hx; rcases mem_union.mp hx with hx | hx
      · exact (mem_inter.mp hx).2
      · exact (mem_sdiff.mp hx).1
    have hsub2 : C₀ ∪ D₀ ⊆ univ \ R := by
      intro x hx; rcases mem_union.mp hx with hx | hx
      · exact mem_sdiff.mpr ⟨mem_univ x, fun hxR ↦ (mem_sdiff.mp hx).2 (mem_union_left _ hxR)⟩
      · exact mem_sdiff.mpr ⟨mem_univ x, (mem_sdiff.mp hx).2⟩
    have harc_le : D.arcCountBetween (A₀ ∪ D₀) (C₀ ∪ D₀) ≤
        D.arcCountBetween S (univ \ R) :=
      (D.arcCountBetween_mono_left hsub1 _).trans (D.arcCountBetween_mono_right _ hsub2)
    have hsum_le : ∑ v ∈ univ \ R, inDegreeIn D v S ≤ ∑ _v ∈ univ \ R, Nat.floor (ν * n) := by
      refine sum_le_sum fun v hv ↦ ?_
      have hv_not : v ∉ D.robustOutNeighborhood ν S := (mem_sdiff.mp hv).2
      rw [Digraph.mem_robustOutNeighborhood_iff, not_le] at hv_not
      have hcard_eq : (D.inNeighborSet v ∩ (S : Set V)).ncard = inDegreeIn D v S := by
        classical
        have hnc : ((inNeighborsIn D v S : Set V)).ncard = #(inNeighborsIn D v S) :=
          Set.ncard_coe_finset (inNeighborsIn D v S)
        refine Eq.trans ?_ hnc
        congr 1; ext u; simp [mem_inNeighborsIn_iff, and_comm]
      rw [hcard_eq] at hv_not
      exact Nat.le_floor hv_not.le
    rw [sum_const, nsmul_eq_mul] at hsum_le
    have harc_eq := arcCountBetween_eq_sum_inDegreeIn D S (univ \ R)
    have harc_r : (D.arcCountBetween (A₀ ∪ D₀) (C₀ ∪ D₀) : ℝ) ≤
        (#(univ \ R) : ℝ) * (Nat.floor (ν * n) : ℝ) := by
      exact_mod_cast harc_le.trans (harc_eq.le.trans hsum_le)
    have hfl : (Nat.floor (ν * n) : ℝ) ≤ ν * n := Nat.floor_le (by positivity)
    have hunivR_le : (#(univ \ R) : ℝ) ≤ n := Nat.cast_le.mpr (card_le_univ _)
    have hunivR_nonneg : 0 ≤ (#(univ \ R) : ℝ) := Nat.cast_nonneg _
    dsimp [n] at harc_r hfl hunivR_le hunivR_nonneg
    nlinarith [sq_nonneg (Fintype.card V : ℝ)]
  by_cases hAC : #A₀ ≤ #C₀
  · exact ⟨A₀, B₀, C₀, D₀, Or.inl
      (exists_nicePartition_with_card_le hD hc₀ hε0 hτ0 hν0 hεε₀ hττ₀ hνν₀ hn_large hore hP₀ hAC
        hBD₀ hA₀D₀_lb hAD_CD₀)⟩
  · push Not at hAC
    have hD_rev : D.reverse.IsOriented := fun _ _ huv hvu ↦ hD hvu huv
    have hAD_CD_rev :
        (D.reverse.arcCountBetween (C₀ ∪ D₀) (A₀ ∪ D₀) : ℝ) ≤ ν * (Fintype.card V : ℝ) ^ 2 := by
      rw [D.arcCountBetween_reverse]; exact hAD_CD₀
    have hsum1 : (#C₀ : ℝ) + (#B₀ : ℝ) + (#A₀ : ℝ) + (#D₀ : ℝ) = (Fintype.card V : ℝ) := by
      have h : ((#C₀ + #B₀ + #A₀ + #D₀ : ℕ) : ℝ) = (Fintype.card V : ℝ) :=
        Nat.cast_inj.mpr hP₀.swapAC.card_sum
      push_cast at h; exact h
    have hC₀D₀_lb : (5 / 6) * τ * (Fintype.card V : ℝ) ≤ (#C₀ : ℝ) + (#D₀ : ℝ) := by
      have hε_le_1 : ε ≤ 1 := hεε₀.trans (by
        have : (1 : ℝ) ≤ 16 * (c₀ + 1) := by linarith
        exact div_le_one_of_le₀ this (by positivity))
      have hτ_le_1 : τ ≤ 1 := by
        dsimp only [τ₀] at hττ₀; nlinarith only [hττ₀, hε0, hε_le_1]
      have hν_le_τ6 : ν ≤ τ / 6 := by
        dsimp only [ν₀] at hνν₀; nlinarith only [hνν₀, hτ0, hτ_le_1]
      have hνn_le : ν * (Fintype.card V : ℝ) ≤ (τ / 6) * (Fintype.card V : ℝ) :=
        mul_le_mul_of_nonneg_right hν_le_τ6 hn_pos.le
      have hmul1 : (1 - τ) * (Fintype.card V : ℝ) =
          (Fintype.card V : ℝ) - τ * (Fintype.card V : ℝ) := by ring
      have hmul2 : (τ / 6) * (Fintype.card V : ℝ) = τ * (Fintype.card V : ℝ) / 6 := by ring
      have hmul3 : (5 / 6) * τ * (Fintype.card V : ℝ) = 5 * (τ * (Fintype.card V : ℝ)) / 6 := by
        ring
      linarith only [hsum1, hA₀B₀r, hR_lt, hS_high, hνn_le, hmul1, hmul2, hmul3]
    have hrev := exists_nicePartition_with_card_le hD_rev hc₀ hε0 hτ0 hν0 hεε₀ hττ₀ hνν₀
      hn_large (by simpa using hore) hP₀.swapAC hAC.le
      (by
        have hsum2 : (#A₀ : ℝ) + (#B₀ : ℝ) + (#C₀ : ℝ) + (#D₀ : ℝ) = (Fintype.card V : ℝ) := by
          have h : ((#A₀ + #B₀ + #C₀ + #D₀ : ℕ) : ℝ) = (Fintype.card V : ℝ) :=
            Nat.cast_inj.mpr hP₀.card_sum
          push_cast at h; exact h
        linarith only [hBD₀, hsum1, hsum2])
      hC₀D₀_lb
      hAD_CD_rev
    exact ⟨C₀, B₀, A₀, D₀, Or.inr hrev⟩

end NonExpanderPartition

/-! ### Section 2: Counterexample to Un-Reversed Nice-Partition Statement -/

section Lemma42Counterexample

attribute [local instance] Classical.propDecidable

/-- Asymmetric `3`-part oriented graph on `4 * m + 2` vertices with parts `B` (`m + 1`),
`C` (`2 * m + 1`), and `D` (`m`), almost-regular tournaments on `B` and `C`, independent `D`,
and complete directed joins `C → B`, `B → D`, and `D → C`. -/
def nonExpanderAsymmetricGraph (m : ℕ) :
    Digraph (Fin (m + 1) ⊕ Fin (2 * m + 1) ⊕ Fin m) where
  Adj u v := match u, v with
    | .inl b₁, .inl b₂ => (almostRegularTournament (m + 1)).Adj b₁ b₂
    | .inr (.inl c₁), .inr (.inl c₂) => (almostRegularTournament (2 * m + 1)).Adj c₁ c₂
    | .inr (.inl _), .inl _ => True
    | .inl _, .inr (.inr _) => True
    | .inr (.inr _), .inr (.inl _) => True
    | _, _ => False

private def partB (m : ℕ) : Finset (Fin (m + 1) ⊕ Fin (2 * m + 1) ⊕ Fin m) :=
  univ.image Sum.inl

private def partC (m : ℕ) : Finset (Fin (m + 1) ⊕ Fin (2 * m + 1) ⊕ Fin m) :=
  univ.image (Sum.inr ∘ Sum.inl)

private def partD (m : ℕ) : Finset (Fin (m + 1) ⊕ Fin (2 * m + 1) ⊕ Fin m) :=
  univ.image (Sum.inr ∘ Sum.inr)

private lemma mem_partB_iff {m : ℕ} {u : Fin (m + 1) ⊕ Fin (2 * m + 1) ⊕ Fin m} :
    u ∈ partB m ↔ ∃ b, u = .inl b := by
  simp [partB, eq_comm]

private lemma mem_partC_iff {m : ℕ} {u : Fin (m + 1) ⊕ Fin (2 * m + 1) ⊕ Fin m} :
    u ∈ partC m ↔ ∃ c, u = .inr (.inl c) := by
  simp [partC, eq_comm]

private lemma mem_partD_iff {m : ℕ} {u : Fin (m + 1) ⊕ Fin (2 * m + 1) ⊕ Fin m} :
    u ∈ partD m ↔ ∃ d, u = .inr (.inr d) := by
  simp [partD, eq_comm]

private lemma card_partB (m : ℕ) : #(partB m) = m + 1 := by
  rw [partB, card_image_of_injective _ Sum.inl_injective, card_univ, Fintype.card_fin]

private lemma card_partC (m : ℕ) : #(partC m) = 2 * m + 1 := by
  have hinj : Injective (Sum.inr ∘ Sum.inl : Fin (2 * m + 1) →
      Fin (m + 1) ⊕ Fin (2 * m + 1) ⊕ Fin m) :=
    Sum.inr_injective.comp Sum.inl_injective
  rw [partC, card_image_of_injective _ hinj, card_univ, Fintype.card_fin]

private lemma card_partD (m : ℕ) : #(partD m) = m := by
  have hinj : Injective (Sum.inr ∘ Sum.inr : Fin m →
      Fin (m + 1) ⊕ Fin (2 * m + 1) ⊕ Fin m) :=
    Sum.inr_injective.comp Sum.inr_injective
  rw [partD, card_image_of_injective _ hinj, card_univ, Fintype.card_fin]

private lemma isPartition4_empty_BCD (m : ℕ) :
    IsPartition4 (∅ : Finset (Fin (m + 1) ⊕ Fin (2 * m + 1) ⊕ Fin m))
      (partB m) (partC m) (partD m) where
  disj_AB := disjoint_empty_left _
  disj_AC := disjoint_empty_left _
  disj_AD := disjoint_empty_left _
  disj_BC := disjoint_left.mpr fun x hxB hxC ↦ by
    rcases mem_partB_iff.mp hxB with ⟨b, rfl⟩
    rcases mem_partC_iff.mp hxC with ⟨c, h⟩; cases h
  disj_BD := disjoint_left.mpr fun x hxB hxD ↦ by
    rcases mem_partB_iff.mp hxB with ⟨b, rfl⟩
    rcases mem_partD_iff.mp hxD with ⟨d, h⟩; cases h
  disj_CD := disjoint_left.mpr fun x hxC hxD ↦ by
    rcases mem_partC_iff.mp hxC with ⟨c, rfl⟩
    rcases mem_partD_iff.mp hxD with ⟨d, h⟩; cases h
  union_eq := by
    ext x; rcases x with b | c | d <;> simp [partB, partC, partD]

private lemma ce_card_eq (m : ℕ) :
    Fintype.card (Fin (m + 1) ⊕ Fin (2 * m + 1) ⊕ Fin m) = 4 * m + 2 := by
  simp; omega

private lemma card_filter_image_eq {α V : Type*} [Fintype α] [DecidableEq V]
    (f : α → V) (hf : Injective f) (P : α → Prop) (Q : V → Prop)
    (hPQ : ∀ a, Q (f a) ↔ P a) :
    #((univ.image f).filter Q) = #(univ.filter P) := by
  refine card_bij (fun v hv ↦ (mem_image.mp (mem_filter.mp hv).1).choose) ?_ ?_ ?_
  · intro v hv
    have hmem := mem_image.mp (mem_filter.mp hv).1
    have hvQ : Q v := (mem_filter.mp hv).2
    rw [← hmem.choose_spec.2, hPQ] at hvQ
    exact mem_filter.mpr ⟨mem_univ _, hvQ⟩
  · intro v₁ hv₁ v₂ hv₂ h
    have h1 := (mem_image.mp (mem_filter.mp hv₁).1).choose_spec.2
    have h2 := (mem_image.mp (mem_filter.mp hv₂).1).choose_spec.2
    rw [← h1, ← h2, h]
  · intro a ha
    have haP : P a := (mem_filter.mp ha).2
    have hm : f a ∈ (univ.image f).filter Q :=
      mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ a), (hPQ a).mpr haP⟩
    exact ⟨f a, hm, hf (mem_image.mp (mem_filter.mp hm).1).choose_spec.2⟩

private lemma ce_outDegree_split (m : ℕ) (u : Fin (m + 1) ⊕ Fin (2 * m + 1) ⊕ Fin m) :
    (nonExpanderAsymmetricGraph m).outDegree u =
      outDegreeIn (nonExpanderAsymmetricGraph m) u (partB m) +
      outDegreeIn (nonExpanderAsymmetricGraph m) u (partC m) +
      outDegreeIn (nonExpanderAsymmetricGraph m) u (partD m) := by
  have hP := isPartition4_empty_BCD m
  have huniv : partB m ∪ partC m ∪ partD m = univ := by
    have h := hP.union_eq; rwa [empty_union] at h
  have hdBCD : Disjoint (partB m ∪ partC m) (partD m) :=
    disjoint_union_left.mpr ⟨hP.disj_BD, hP.disj_CD⟩
  rw [← outDegreeIn_univ, ← huniv, outDegreeIn_union_of_disjoint _ _ hdBCD,
    outDegreeIn_union_of_disjoint _ _ hP.disj_BC]

private lemma ce_inDegree_split (m : ℕ) (v : Fin (m + 1) ⊕ Fin (2 * m + 1) ⊕ Fin m) :
    (nonExpanderAsymmetricGraph m).inDegree v =
      inDegreeIn (nonExpanderAsymmetricGraph m) v (partB m) +
      inDegreeIn (nonExpanderAsymmetricGraph m) v (partC m) +
      inDegreeIn (nonExpanderAsymmetricGraph m) v (partD m) := by
  have hP := isPartition4_empty_BCD m
  have huniv : partB m ∪ partC m ∪ partD m = univ := by
    have h := hP.union_eq; rwa [empty_union] at h
  have hdBCD : Disjoint (partB m ∪ partC m) (partD m) :=
    disjoint_union_left.mpr ⟨hP.disj_BD, hP.disj_CD⟩
  rw [← inDegreeIn_univ, ← huniv, inDegreeIn_union_of_disjoint _ _ hdBCD,
    inDegreeIn_union_of_disjoint _ _ hP.disj_BC]

private lemma filter_card_eq_zero_of {V : Type*} (S : Finset V) (P : V → Prop)
    (h : ∀ x ∈ S, ¬ P x) : #(S.filter P) = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff]; exact h

private lemma ce_outDegree_ge (m : ℕ) (u : Fin (m + 1) ⊕ Fin (2 * m + 1) ⊕ Fin m) :
    (match u with
      | .inl _ => m / 2 + m
      | .inr (.inl _) => 2 * m + 1
      | .inr (.inr _) => 2 * m + 1) ≤ (nonExpanderAsymmetricGraph m).outDegree u := by
  rw [ce_outDegree_split]
  change (match u with | .inl _ => _ | .inr (.inl _) => _ | .inr (.inr _) => _) ≤
    #((partB m).filter _) + #((partC m).filter _) + #((partD m).filter _)
  have hinjC : Injective (Sum.inr ∘ Sum.inl : Fin (2 * m + 1) →
      Fin (m + 1) ⊕ Fin (2 * m + 1) ⊕ Fin m) := Sum.inr_injective.comp Sum.inl_injective
  rcases u with b | c | d <;> dsimp only
  · have h1 := card_filter_image_eq Sum.inl Sum.inl_injective
      (fun b' ↦ (almostRegularTournament (m + 1)).Adj b b')
      (fun w ↦ (nonExpanderAsymmetricGraph m).Adj (.inl b) w) (fun _ ↦ .rfl)
    change #((partB m).filter _) = _ at h1
    have h2 := filter_card_eq_zero_of (partC m)
      (fun w ↦ (nonExpanderAsymmetricGraph m).Adj (.inl b) w) fun w hw ↦ by
      rcases mem_partC_iff.mp hw with ⟨_, rfl⟩; exact fun h ↦ h
    have h3 : #((partD m).filter fun w ↦ (nonExpanderAsymmetricGraph m).Adj (.inl b) w) = m := by
      rw [filter_true_of_mem fun w hw ↦ by
        rcases mem_partD_iff.mp hw with ⟨_, rfl⟩; trivial, card_partD]
    have hdeg := half_sub_one_le_almostRegularTournament_outDegree (m + 1) b
    rw [Digraph.outDegree_eq_card_filter] at hdeg
    change _ ≤ #(univ.filter fun b' ↦ (almostRegularTournament (m + 1)).Adj b b') at hdeg
    omega
  · have h1 : #((partB m).filter fun w ↦
        (nonExpanderAsymmetricGraph m).Adj (.inr (.inl c)) w) = m + 1 := by
      rw [filter_true_of_mem fun w hw ↦ by
        rcases mem_partB_iff.mp hw with ⟨_, rfl⟩; trivial, card_partB]
    have h2 := card_filter_image_eq (Sum.inr ∘ Sum.inl) hinjC
      (fun c' ↦ (almostRegularTournament (2 * m + 1)).Adj c c')
      (fun w ↦ (nonExpanderAsymmetricGraph m).Adj (.inr (.inl c)) w) (fun _ ↦ .rfl)
    change #((partC m).filter _) = _ at h2
    have h3 := filter_card_eq_zero_of (partD m)
      (fun w ↦ (nonExpanderAsymmetricGraph m).Adj (.inr (.inl c)) w) fun w hw ↦ by
      rcases mem_partD_iff.mp hw with ⟨_, rfl⟩; exact fun h ↦ h
    have hC := almostRegularTournament_outDegree_of_odd m c
    rw [Digraph.outDegree_eq_card_filter] at hC
    change #(univ.filter fun c' ↦ (almostRegularTournament (2 * m + 1)).Adj c c') = m at hC
    omega
  · have h1 := filter_card_eq_zero_of (partB m)
      (fun w ↦ (nonExpanderAsymmetricGraph m).Adj (.inr (.inr d)) w) fun w hw ↦ by
      rcases mem_partB_iff.mp hw with ⟨_, rfl⟩; exact fun h ↦ h
    have h2 : #((partC m).filter fun w ↦
        (nonExpanderAsymmetricGraph m).Adj (.inr (.inr d)) w) = 2 * m + 1 := by
      rw [filter_true_of_mem fun w hw ↦ by
        rcases mem_partC_iff.mp hw with ⟨_, rfl⟩; trivial, card_partC]
    have h3 := filter_card_eq_zero_of (partD m)
      (fun w ↦ (nonExpanderAsymmetricGraph m).Adj (.inr (.inr d)) w) fun w hw ↦ by
      rcases mem_partD_iff.mp hw with ⟨_, rfl⟩; exact fun h ↦ h
    omega

private lemma ce_inDegree_ge (m : ℕ) (v : Fin (m + 1) ⊕ Fin (2 * m + 1) ⊕ Fin m) :
    (match v with
      | .inl _ => m / 2 + (2 * m + 1)
      | .inr (.inl _) => 2 * m
      | .inr (.inr _) => m + 1) ≤ (nonExpanderAsymmetricGraph m).inDegree v := by
  rw [ce_inDegree_split]
  change (match v with | .inl _ => _ | .inr (.inl _) => _ | .inr (.inr _) => _) ≤
    #((partB m).filter _) + #((partC m).filter _) + #((partD m).filter _)
  have hinjC : Injective (Sum.inr ∘ Sum.inl : Fin (2 * m + 1) →
      Fin (m + 1) ⊕ Fin (2 * m + 1) ⊕ Fin m) := Sum.inr_injective.comp Sum.inl_injective
  rcases v with b | c | d <;> dsimp only
  · have h1 := card_filter_image_eq Sum.inl Sum.inl_injective
      (fun b' ↦ (almostRegularTournament (m + 1)).Adj b' b)
      (fun w ↦ (nonExpanderAsymmetricGraph m).Adj w (.inl b)) (fun _ ↦ .rfl)
    change #((partB m).filter _) = _ at h1
    have h2 : #((partC m).filter fun w ↦
        (nonExpanderAsymmetricGraph m).Adj w (.inl b)) = 2 * m + 1 := by
      rw [filter_true_of_mem fun w hw ↦ by
        rcases mem_partC_iff.mp hw with ⟨_, rfl⟩; trivial, card_partC]
    have h3 := filter_card_eq_zero_of (partD m)
      (fun w ↦ (nonExpanderAsymmetricGraph m).Adj w (.inl b)) fun w hw ↦ by
      rcases mem_partD_iff.mp hw with ⟨_, rfl⟩; exact fun h ↦ h
    have hdeg := half_sub_one_le_almostRegularTournament_inDegree (m + 1) b
    rw [Digraph.inDegree_eq_card_filter] at hdeg
    change _ ≤ #(univ.filter fun b' ↦ (almostRegularTournament (m + 1)).Adj b' b) at hdeg
    omega
  · have h1 := filter_card_eq_zero_of (partB m)
      (fun w ↦ (nonExpanderAsymmetricGraph m).Adj w (.inr (.inl c))) fun w hw ↦ by
      rcases mem_partB_iff.mp hw with ⟨_, rfl⟩; exact fun h ↦ h
    have h2 := card_filter_image_eq (Sum.inr ∘ Sum.inl) hinjC
      (fun c' ↦ (almostRegularTournament (2 * m + 1)).Adj c' c)
      (fun w ↦ (nonExpanderAsymmetricGraph m).Adj w (.inr (.inl c))) (fun _ ↦ .rfl)
    change #((partC m).filter _) = _ at h2
    have h3 : #((partD m).filter fun w ↦
        (nonExpanderAsymmetricGraph m).Adj w (.inr (.inl c))) = m := by
      rw [filter_true_of_mem fun w hw ↦ by
        rcases mem_partD_iff.mp hw with ⟨_, rfl⟩; trivial, card_partD]
    have hC := almostRegularTournament_inDegree_of_odd m c
    rw [Digraph.inDegree_eq_card_filter] at hC
    change #(univ.filter fun c' ↦ (almostRegularTournament (2 * m + 1)).Adj c' c) = m at hC
    omega
  · have h1 : #((partB m).filter fun w ↦
        (nonExpanderAsymmetricGraph m).Adj w (.inr (.inr d))) = m + 1 := by
      rw [filter_true_of_mem fun w hw ↦ by
        rcases mem_partB_iff.mp hw with ⟨_, rfl⟩; trivial, card_partB]
    have h2 := filter_card_eq_zero_of (partC m)
      (fun w ↦ (nonExpanderAsymmetricGraph m).Adj w (.inr (.inr d))) fun w hw ↦ by
      rcases mem_partC_iff.mp hw with ⟨_, rfl⟩; exact fun h ↦ h
    have h3 := filter_card_eq_zero_of (partD m)
      (fun w ↦ (nonExpanderAsymmetricGraph m).Adj w (.inr (.inr d))) fun w hw ↦ by
      rcases mem_partD_iff.mp hw with ⟨_, rfl⟩; exact fun h ↦ h
    omega

/-- `nonExpanderAsymmetricGraph m` is an oriented digraph for every `m`. -/
theorem nonExpanderAsymmetricGraph_isOriented (m : ℕ) :
    (nonExpanderAsymmetricGraph m).IsOriented := by
  intro u v huv hvu
  rcases u with b₁ | c₁ | d₁ <;> rcases v with b₂ | c₂ | d₂ <;>
    simp only [nonExpanderAsymmetricGraph] at huv hvu
  · exact almostRegularTournament_isOriented (m + 1) huv hvu
  · exact almostRegularTournament_isOriented (2 * m + 1) huv hvu

/-- For `4 ≤ m`, `nonExpanderAsymmetricGraph m` satisfies `3 * m + 2 ≤ oreSum`. -/
theorem oreSum_nonExpanderAsymmetricGraph {m : ℕ} (hm : 4 ≤ m) :
    3 * m + 2 ≤ oreSum (nonExpanderAsymmetricGraph m) := by
  have hex := exists_non_adj_of_isOriented (nonExpanderAsymmetricGraph_isOriented m)
    (by rw [ce_card_eq]; omega)
  rw [le_oreSum_iff hex]
  intro x y _ hadj
  have hx := ce_outDegree_ge m x
  have hy := ce_inDegree_ge m y
  rcases x with b₁ | c₁ | d₁ <;> rcases y with b₂ | c₂ | d₂ <;> dsimp only at hx hy
  · omega
  · omega
  · exact absurd (by trivial : (nonExpanderAsymmetricGraph m).Adj (.inl b₁) (.inr (.inr d₂))) hadj
  · exact absurd (by trivial : (nonExpanderAsymmetricGraph m).Adj (.inr (.inl c₁)) (.inl b₂)) hadj
  · omega
  · omega
  · omega
  · exact absurd (by trivial : (nonExpanderAsymmetricGraph m).Adj (.inr (.inr d₁)) (.inr (.inl c₂)))
      hadj
  · omega

/-- `nonExpanderAsymmetricGraph m` fails to be a robust `(ν, τ)`-out-expander whenever `5 ≤ m`,
`τ ≤ 1 / 5`, and `1 < ν * (4 * m + 2)`. -/
theorem not_isRobustOutExpander_nonExpanderAsymmetricGraph {m : ℕ} (hm : 5 ≤ m) {τ ν : ℝ}
    (hτ : τ ≤ 1 / 5) (hν : 1 < ν * (4 * (m : ℝ) + 2)) :
    ¬ (nonExpanderAsymmetricGraph m).IsRobustOutExpander ν τ := by
  let D_g := nonExpanderAsymmetricGraph m
  let S := partC m ∪ partD m
  have hCD_disj : Disjoint (partC m) (partD m) := (isPartition4_empty_BCD m).disj_CD
  have hS_card : #S = 3 * m + 1 := by
    dsimp only [S]
    rw [card_union_of_disjoint hCD_disj, card_partC, card_partD]; omega
  have hcard_eq : (Fintype.card (Fin (m + 1) ⊕ Fin (2 * m + 1) ⊕ Fin m) : ℝ) =
      4 * (m : ℝ) + 2 := by
    rw [ce_card_eq]; push_cast; ring
  have hS_cardR : (#S : ℝ) = 3 * (m : ℝ) + 1 := by
    rw [hS_card]; push_cast; ring
  have hmR : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  rw [Digraph.isRobustOutExpander_iff]
  push Not
  refine ⟨S, ?_, ?_, ?_⟩
  · have hmul : τ * (4 * (m : ℝ) + 2) ≤ (1 / 5) * (4 * (m : ℝ) + 2) :=
      mul_le_mul_of_nonneg_right hτ (by positivity)
    rw [hcard_eq, hS_cardR]
    linarith only [hmR, hmul]
  · have h45 : (4 / 5 : ℝ) ≤ 1 - τ := by linarith only [hτ]
    have hmul : (4 / 5 : ℝ) * (4 * (m : ℝ) + 2) ≤ (1 - τ) * (4 * (m : ℝ) + 2) :=
      mul_le_mul_of_nonneg_right h45 (by positivity)
    rw [hcard_eq, hS_cardR]
    linarith only [hmR, hmul]
  · have hR_sub : D_g.robustOutNeighborhood ν S ⊆ partB m ∪ partC m := by
      intro v hv
      by_contra hv_not
      have hvD : v ∈ partD m := by
        rcases (isPartition4_empty_BCD m).mem_cases v with h | h | h | h
        · exact (notMem_empty v h).elim
        · exact (hv_not (mem_union_left _ h)).elim
        · exact (hv_not (mem_union_right _ h)).elim
        · exact h
      rcases mem_partD_iff.mp hvD with ⟨d, rfl⟩
      rw [Digraph.mem_robustOutNeighborhood_iff] at hv
      have hinter : D_g.inNeighborSet (.inr (.inr d)) ∩ (S : Set _) = ∅ := by
        ext u; simp only [Set.mem_inter_iff, Digraph.mem_inNeighborSet_iff,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro hadj huS
        rcases u with b | c | d'
        · rcases mem_union.mp (Finset.mem_coe.mp huS) with huC | huD
          · rcases mem_partC_iff.mp huC with ⟨_, h⟩; cases h
          · rcases mem_partD_iff.mp huD with ⟨_, h⟩; cases h
        · exact absurd hadj (by dsimp [D_g, nonExpanderAsymmetricGraph]; exact not_false)
        · exact absurd hadj (by dsimp [D_g, nonExpanderAsymmetricGraph]; exact not_false)
      rw [hinter, Set.ncard_empty, Nat.cast_zero, hcard_eq] at hv
      linarith only [hv, hν]
    have hR_le : #(D_g.robustOutNeighborhood ν S) ≤ #S + 1 := by
      have h1 : #(D_g.robustOutNeighborhood ν S) ≤ #(partB m ∪ partC m) := card_le_card hR_sub
      have h2 : #(partB m ∪ partC m) ≤ #(partB m) + #(partC m) := card_union_le _ _
      rw [card_partB, card_partC] at h2
      omega
    have hR_leR : (#(D_g.robustOutNeighborhood ν S) : ℝ) ≤ (#S : ℝ) + 1 := by
      exact_mod_cast hR_le
    rw [hcard_eq]
    linarith only [hR_leR, hν]

private lemma card_le_of_tournament_arcCount_le {V : Type*}
    {D : Digraph V} {X : Finset V} {ε n : ℝ} (hε : 0 < ε) (hn : 0 < n)
    (htourn : ∀ u ∈ X, ∀ v ∈ X, u ≠ v → D.Adj u v ∨ D.Adj v u)
    (harc : (D.arcCountBetween X X : ℝ) ≤ ε ^ 2 * n ^ 2) :
    (#X : ℝ) ≤ 2 * ε * n + 1 := by
  classical
  have hsum : #X * (#X - 1) ≤ 2 * D.arcCountBetween X X := by
    have hdeg : ∀ u ∈ X, #X - 1 ≤ outDegreeIn D u X + inDegreeIn D u X := fun u hu ↦ by
      have hsub : X \ {u} ⊆ outNeighborsIn D u X ∪ inNeighborsIn D u X := by
        intro v hv
        obtain ⟨hvX, hvu⟩ := mem_sdiff.mp hv
        have hne : u ≠ v := fun h ↦ hvu (mem_singleton.mpr h.symm)
        rcases htourn u hu v hvX hne with h | h
        · exact mem_union_left _ (mem_outNeighborsIn_iff.mpr ⟨hvX, h⟩)
        · exact mem_union_right _ (mem_inNeighborsIn_iff.mpr ⟨hvX, h⟩)
      have hc1 : #(X \ {u}) = #X - 1 := by
        rw [card_sdiff_of_subset (singleton_subset_iff.mpr hu), card_singleton]
      exact hc1 ▸ (card_le_card hsub).trans (card_union_le _ _)
    calc #X * (#X - 1) = ∑ _u ∈ X, (#X - 1) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ u ∈ X, (outDegreeIn D u X + inDegreeIn D u X) := sum_le_sum hdeg
      _ = 2 * D.arcCountBetween X X := by
        rw [sum_add_distrib, ← arcCountBetween_eq_sum_outDegreeIn,
          ← arcCountBetween_eq_sum_inDegreeIn]; omega
  by_contra hlt
  push Not at hlt
  have hεn : 0 < ε * n := mul_pos hε hn
  have hX1 : 1 ≤ #X := Nat.cast_pos (α := ℝ).mp (by linarith only [hlt, hεn])
  have hprod : (#X : ℝ) * ((#X : ℝ) - 1) ≤ 2 * ε ^ 2 * n ^ 2 := by
    have hr : ((#X * (#X - 1) : ℕ) : ℝ) ≤ 2 * (D.arcCountBetween X X : ℝ) := by
      exact_mod_cast hsum
    rw [Nat.cast_mul, Nat.cast_sub hX1, Nat.cast_one] at hr
    linarith only [hr, harc]
  have hgt : 4 * ε ^ 2 * n ^ 2 < (#X : ℝ) * ((#X : ℝ) - 1) := by nlinarith only [hlt, hεn]
  nlinarith only [hprod, hgt, sq_nonneg (ε * n), show ε ^ 2 * n ^ 2 = (ε * n) ^ 2 by ring]

private lemma arcCountBetween_eq_mul_of_forall_adj {V : Type*}
    (D : Digraph V) {X Y : Finset V} (hadj : ∀ x ∈ X, ∀ y ∈ Y, D.Adj x y) :
    D.arcCountBetween X Y = #X * #Y := by
  classical
  rw [Digraph.arcCountBetween_eq_card_filter]
  have heq : (X ×ˢ Y).filter (fun p ↦ D.Adj p.1 p.2) = X ×ˢ Y :=
    filter_true_of_mem fun p hp ↦ hadj p.1 (mem_product.mp hp).1 p.2 (mem_product.mp hp).2
  rw [heq, card_product]

/-- For `20 ≤ m`, `0 < ε`, `0 ≤ K`, and `(K + 8) * ε ≤ 1 / 40`, `nonExpanderAsymmetricGraph m`
admits no `(ε, K)`-nice partition. -/
theorem not_isNicePartition_nonExpanderAsymmetricGraph {m : ℕ} (hm : 20 ≤ m) {ε K : ℝ}
    (hε : 0 < ε) (hK : 0 ≤ K) (hKε : (K + 8) * ε ≤ 1 / 40)
    (A₁ B₁ C₁ D₁ : Finset (Fin (m + 1) ⊕ Fin (2 * m + 1) ⊕ Fin m)) :
    ¬ IsNicePartition (nonExpanderAsymmetricGraph m) ε K A₁ B₁ C₁ D₁ := by
  intro hN
  let D_g := nonExpanderAsymmetricGraph m
  let B := partB m
  let C := partC m
  let D := partD m
  let n : ℝ := (Fintype.card (Fin (m + 1) ⊕ Fin (2 * m + 1) ⊕ Fin m) : ℝ)
  have hn_eq : n = 4 * (m : ℝ) + 2 := by
    dsimp only [n]; rw [ce_card_eq]; push_cast; ring
  have hn82 : (82 : ℝ) ≤ n := by
    have hmR : (20 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith only [hn_eq, hmR]
  have hn_pos : 0 < n := by linarith only [hn82]
  have hB_cardR : (#B : ℝ) = n / 4 + 1 / 2 := by
    have h1 : (#B : ℝ) = (m : ℝ) + 1 := by dsimp [B]; rw [card_partB]; push_cast; ring
    linarith only [h1, hn_eq]
  have hD_cardR : (#D : ℝ) = n / 4 - 1 / 2 := by
    have h1 : (#D : ℝ) = (m : ℝ) := by dsimp [D]; rw [card_partD]
    linarith only [h1, hn_eq]
  have hAC_lb : n / 2 - K * ε * n ≤ (#A₁ : ℝ) + (#C₁ : ℝ) :=
    (abs_le.mp hN.card_AC_close).1 |> fun h ↦ by dsimp [n]; linarith
  have hD₁_lb : n / 4 - K * ε * n ≤ (#D₁ : ℝ) :=
    (abs_le.mp hN.card_D_close).1 |> fun h ↦ by dsimp [n]; linarith
  have hAC_le : (#A₁ : ℝ) ≤ (#C₁ : ℝ) := Nat.cast_le.mpr hN.card_A_le_C
  have harc_tot : (D_g.arcCountBetween (A₁ ∪ D₁) (C₁ ∪ D₁) : ℝ) ≤ ε ^ 2 * n ^ 2 :=
    hN.arcCount_AD_CD_le
  have hD₁_arc : ∀ U, (D_g.arcCountBetween (D₁ ∩ U) (D₁ ∩ U) : ℝ) ≤ ε ^ 2 * n ^ 2 := fun U ↦ by
    have hle : D_g.arcCountBetween (D₁ ∩ U) (D₁ ∩ U) ≤ D_g.arcCountBetween (A₁ ∪ D₁) (C₁ ∪ D₁) :=
      (D_g.arcCountBetween_mono_left (inter_subset_left.trans subset_union_right) _).trans
        (D_g.arcCountBetween_mono_right _ (inter_subset_left.trans subset_union_right))
    exact (Nat.cast_le.mpr hle).trans harc_tot
  have hD₁B_ub : (#(D₁ ∩ B) : ℝ) ≤ 2 * ε * n + 1 := by
    refine card_le_of_tournament_arcCount_le hε hn_pos (fun u hu v hv huv ↦ ?_) (hD₁_arc B)
    rcases mem_partB_iff.mp (mem_inter.mp hu).2 with ⟨b₁, rfl⟩
    rcases mem_partB_iff.mp (mem_inter.mp hv).2 with ⟨b₂, rfl⟩
    have hT := (Digraph.isTournament_iff_isLoopless_and_forall_ne.mp
      (almostRegularTournament_isTournament (m + 1))).2 fun h ↦ huv (congrArg Sum.inl h)
    exact by_cases Or.inl fun h1 ↦ Or.inr (by_contra fun h2 ↦ h1 (hT.mpr h2))
  have hD₁C_ub : (#(D₁ ∩ C) : ℝ) ≤ 2 * ε * n + 1 := by
    refine card_le_of_tournament_arcCount_le hε hn_pos (fun u hu v hv huv ↦ ?_) (hD₁_arc C)
    rcases mem_partC_iff.mp (mem_inter.mp hu).2 with ⟨c₁, rfl⟩
    rcases mem_partC_iff.mp (mem_inter.mp hv).2 with ⟨c₂, rfl⟩
    have hT := (Digraph.isTournament_iff_isLoopless_and_forall_ne.mp
      (almostRegularTournament_isTournament (2 * m + 1))).2
      fun h ↦ huv (congrArg (Sum.inr ∘ Sum.inl) h)
    exact by_cases Or.inl fun h1 ↦ Or.inr (by_contra fun h2 ↦ h1 (hT.mpr h2))
  have hsplit_le : ∀ X : Finset (Fin (m + 1) ⊕ Fin (2 * m + 1) ⊕ Fin m),
      (#X : ℝ) ≤ (#(X ∩ B) : ℝ) + (#(X ∩ C) : ℝ) + (#(X ∩ D) : ℝ) := fun X ↦ by
    have hsub : X ⊆ (X ∩ B) ∪ (X ∩ C) ∪ (X ∩ D) := by
      intro x hx
      rcases (isPartition4_empty_BCD m).mem_cases x with h | h | h | h
      · exact (notMem_empty x h).elim
      · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hx, h⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hx, h⟩))
      · exact mem_union_right _ (mem_inter.mpr ⟨hx, h⟩)
    have hnat : #X ≤ #(X ∩ B) + #(X ∩ C) + #(X ∩ D) := by
      calc #X ≤ #((X ∩ B) ∪ (X ∩ C) ∪ (X ∩ D)) := card_le_card hsub
        _ ≤ #((X ∩ B) ∪ (X ∩ C)) + #(X ∩ D) := card_union_le _ _
        _ ≤ #(X ∩ B) + #(X ∩ C) + #(X ∩ D) := by have := card_union_le (X ∩ B) (X ∩ C); omega
    exact_mod_cast hnat
  have hD₁D_lb : n / 4 - (K + 4) * ε * n - 2 ≤ (#(D₁ ∩ D) : ℝ) := by
    have hs := hsplit_le D₁
    have hm_eq : (K + 4) * ε * n = K * ε * n + 4 * ε * n := by ring
    linarith only [hD₁_lb, hs, hD₁B_ub, hD₁C_ub, hm_eq]
  have hdisj_sum : ∀ {P₁ P₂ U : Finset (Fin (m + 1) ⊕ Fin (2 * m + 1) ⊕ Fin m)},
      Disjoint P₁ P₂ → (#(P₁ ∩ U) : ℝ) + (#(P₂ ∩ U) : ℝ) ≤ (#U : ℝ) := fun {P₁ P₂ U} hdisj ↦ by
    have hd : Disjoint (P₁ ∩ U) (P₂ ∩ U) :=
      disjoint_left.mpr fun x h1 h2 ↦
        disjoint_left.mp hdisj (mem_inter.mp h1).1 (mem_inter.mp h2).1
    have hnat : #(P₁ ∩ U) + #(P₂ ∩ U) ≤ #U := by
      rw [← card_union_of_disjoint hd]
      exact card_le_card (union_subset inter_subset_right inter_subset_right)
    exact_mod_cast hnat
  have hA₁D_ub : (#(A₁ ∩ D) : ℝ) ≤ (K + 4) * ε * n + 3 / 2 := by
    have h := hdisj_sum (U := D) hN.part.disj_AD
    linarith only [h, hD_cardR, hD₁D_lb]
  have hC₁D_ub : (#(C₁ ∩ D) : ℝ) ≤ (K + 4) * ε * n + 3 / 2 := by
    have h := hdisj_sum (U := D) hN.part.disj_CD
    linarith only [h, hD_cardR, hD₁D_lb]
  have hK4_ub : (K + 4) * ε ≤ 1 / 40 := by linarith only [hKε, hε]
  have hD₁D_n8 : n / 8 ≤ (#(D₁ ∩ D) : ℝ) := by
    have hmul : (K + 4) * ε * n ≤ (1 / 40) * n := mul_le_mul_of_nonneg_right hK4_ub hn_pos.le
    linarith only [hD₁D_lb, hmul, hn82]
  have h8ε_ub : 8 * ε ≤ 1 / 40 := by
    have h1 : 0 ≤ K * ε := mul_nonneg hK hε.le
    linarith only [hKε, h1]
  have hC₁C_ub : (#(C₁ ∩ C) : ℝ) ≤ ε * n := by
    have harc_eq : D_g.arcCountBetween (D₁ ∩ D) (C₁ ∩ C) = #(D₁ ∩ D) * #(C₁ ∩ C) :=
      arcCountBetween_eq_mul_of_forall_adj D_g fun d hd c hc ↦ by
        rcases mem_partD_iff.mp (mem_inter.mp hd).2 with ⟨d', rfl⟩
        rcases mem_partC_iff.mp (mem_inter.mp hc).2 with ⟨c', rfl⟩
        trivial
    have hsub1 : D₁ ∩ D ⊆ A₁ ∪ D₁ := inter_subset_left.trans subset_union_right
    have hsub2 : C₁ ∩ C ⊆ C₁ ∪ D₁ := inter_subset_left.trans subset_union_left
    have hle : D_g.arcCountBetween (D₁ ∩ D) (C₁ ∩ C) ≤ D_g.arcCountBetween (A₁ ∪ D₁) (C₁ ∪ D₁) :=
      (D_g.arcCountBetween_mono_left hsub1 _).trans (D_g.arcCountBetween_mono_right _ hsub2)
    have hprod : (#(D₁ ∩ D) : ℝ) * (#(C₁ ∩ C) : ℝ) ≤ ε ^ 2 * n ^ 2 := by
      have h1 : ((#(D₁ ∩ D) * #(C₁ ∩ C) : ℕ) : ℝ) ≤
          (D_g.arcCountBetween (A₁ ∪ D₁) (C₁ ∪ D₁) : ℝ) := by
        exact_mod_cast harc_eq ▸ hle
      push_cast at h1; exact h1.trans harc_tot
    have hnn : 0 ≤ (#(C₁ ∩ C) : ℝ) := Nat.cast_nonneg _
    have hmul : (n / 8) * (#(C₁ ∩ C) : ℝ) ≤ (#(D₁ ∩ D) : ℝ) * (#(C₁ ∩ C) : ℝ) :=
      mul_le_mul_of_nonneg_right hD₁D_n8 hnn
    by_contra hlt
    push Not at hlt
    have h1 : (n / 8) * (ε * n) < (n / 8) * (#(C₁ ∩ C) : ℝ) := by nlinarith only [hlt, hn_pos]
    have h2 : (n / 8) * (ε * n) < ε ^ 2 * n ^ 2 := lt_of_lt_of_le h1 (hmul.trans hprod)
    have hneg : ε * n ^ 2 * (ε - 1 / 8) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos hε (sq_pos_of_pos hn_pos)) (by linarith only [h8ε_ub])
    have hdiff : ε * n ^ 2 * (ε - 1 / 8) = ε ^ 2 * n ^ 2 - (n / 8) * (ε * n) := by ring
    linarith only [h2, hneg, hdiff]
  have hC₁_lb : n / 4 - (K / 2) * ε * n ≤ (#C₁ : ℝ) := by linarith only [hAC_lb, hAC_le]
  have hC₁B_ub : (#(C₁ ∩ B) : ℝ) ≤ n / 4 + 1 / 2 := by
    have h1 : (#(C₁ ∩ B) : ℝ) ≤ (#B : ℝ) := Nat.cast_le.mpr (card_le_card inter_subset_right)
    linarith only [h1, hB_cardR]
  have hC₁_ub : (#C₁ : ℝ) ≤ n / 4 + (K + 5) * ε * n + 2 := by
    have hs := hsplit_le C₁
    have hm : (K + 5) * ε * n = ε * n + (K + 4) * ε * n := by ring
    linarith only [hs, hC₁B_ub, hC₁C_ub, hC₁D_ub, hm]
  have hA₁_lb : n / 4 - (2 * K + 5) * ε * n - 2 ≤ (#A₁ : ℝ) := by
    have hm : (2 * K + 5) * ε * n = K * ε * n + (K + 5) * ε * n := by ring
    linarith only [hAC_lb, hC₁_ub, hm]
  have hC₁B_lb : n / 4 - ((3 / 2) * K + 5) * ε * n - 3 / 2 ≤ (#(C₁ ∩ B) : ℝ) := by
    have hs := hsplit_le C₁
    have hm : ((3 / 2) * K + 5) * ε * n = (K / 2) * ε * n + ε * n + (K + 4) * ε * n := by ring
    linarith only [hC₁_lb, hs, hC₁C_ub, hC₁D_ub, hm]
  have hA₁B_ub : (#(A₁ ∩ B) : ℝ) ≤ ((3 / 2) * K + 5) * ε * n + 2 := by
    have h := hdisj_sum (U := B) hN.part.disj_AC
    linarith only [h, hB_cardR, hC₁B_lb]
  have hA₁C_lb : n / 4 - ((9 / 2) * K + 14) * ε * n - 11 / 2 ≤ (#(A₁ ∩ C) : ℝ) := by
    have hs := hsplit_le A₁
    have hm : ((9 / 2) * K + 14) * ε * n =
        (2 * K + 5) * ε * n + ((3 / 2) * K + 5) * ε * n + (K + 4) * ε * n := by ring
    linarith only [hA₁_lb, hs, hA₁B_ub, hA₁D_ub, hm]
  have hC₁B_n8 : n / 8 ≤ (#(C₁ ∩ B) : ℝ) := by
    have h1 : ((3 / 2) * K + 5) * ε ≤ (3 / 2) * ((K + 8) * ε) := by linarith only [hε]
    have h2 : ((3 / 2) * K + 5) * ε ≤ 3 / 80 := by linarith only [h1, hKε]
    have hmul : ((3 / 2) * K + 5) * ε * n ≤ (3 / 80) * n := mul_le_mul_of_nonneg_right h2 hn_pos.le
    linarith only [hC₁B_lb, hmul, hn82]
  have hA₁C_n16 : n / 16 ≤ (#(A₁ ∩ C) : ℝ) := by
    have h1 : ((9 / 2) * K + 14) * ε ≤ (9 / 2) * ((K + 8) * ε) := by linarith only [hε]
    have h2 : ((9 / 2) * K + 14) * ε ≤ 9 / 80 := by linarith only [h1, hKε]
    have hmul : ((9 / 2) * K + 14) * ε * n ≤ (9 / 80) * n := mul_le_mul_of_nonneg_right h2 hn_pos.le
    linarith only [hA₁C_lb, hmul, hn82]
  have harc_eq2 : D_g.arcCountBetween (A₁ ∩ C) (C₁ ∩ B) = #(A₁ ∩ C) * #(C₁ ∩ B) :=
    arcCountBetween_eq_mul_of_forall_adj D_g fun c hc b hb ↦ by
      rcases mem_partC_iff.mp (mem_inter.mp hc).2 with ⟨c', rfl⟩
      rcases mem_partB_iff.mp (mem_inter.mp hb).2 with ⟨b', rfl⟩
      trivial
  have hsub1 : A₁ ∩ C ⊆ A₁ ∪ D₁ := inter_subset_left.trans subset_union_left
  have hsub2 : C₁ ∩ B ⊆ C₁ ∪ D₁ := inter_subset_left.trans subset_union_left
  have hle2 : D_g.arcCountBetween (A₁ ∩ C) (C₁ ∩ B) ≤ D_g.arcCountBetween (A₁ ∪ D₁) (C₁ ∪ D₁) :=
    (D_g.arcCountBetween_mono_left hsub1 _).trans (D_g.arcCountBetween_mono_right _ hsub2)
  have hprod2 : (#(A₁ ∩ C) : ℝ) * (#(C₁ ∩ B) : ℝ) ≤ ε ^ 2 * n ^ 2 := by
    have h1 : ((#(A₁ ∩ C) * #(C₁ ∩ B) : ℕ) : ℝ) ≤
        (D_g.arcCountBetween (A₁ ∪ D₁) (C₁ ∪ D₁) : ℝ) := by
      exact_mod_cast harc_eq2 ▸ hle2
    push_cast at h1; exact h1.trans harc_tot
  have hlb2 : (n / 16) * (n / 8) ≤ (#(A₁ ∩ C) : ℝ) * (#(C₁ ∩ B) : ℝ) :=
    mul_le_mul hA₁C_n16 hC₁B_n8 (by linarith only [hn_pos]) (Nat.cast_nonneg _)
  have hε_sq : ε ^ 2 ≤ (1 / 320 : ℝ) ^ 2 := by
    have h1 : ε ≤ 1 / 320 := by linarith only [h8ε_ub]
    nlinarith only [hε, h1]
  have hεn_ub : ε ^ 2 * n ^ 2 ≤ (1 / 320 : ℝ) ^ 2 * n ^ 2 :=
    mul_le_mul_of_nonneg_right hε_sq (sq_nonneg n)
  nlinarith only [hlb2, hprod2, hεn_ub, hn_pos]

/-- `(∅, B, C, D)` is an `(ε, K)`-nice partition of `(nonExpanderAsymmetricGraph m).reverse`
whenever `0 ≤ ε` and `1 / 2 ≤ K * ε * (4 * m + 2)`. -/
theorem nicePartition_nonExpanderAsymmetricGraph_reverse (m : ℕ) {ε K : ℝ} (_hε : 0 ≤ ε)
    (hKε : 1 / 2 ≤ K * ε * (4 * (m : ℝ) + 2)) :
    IsNicePartition (nonExpanderAsymmetricGraph m).reverse ε K ∅
      (Finset.univ.image Sum.inl)
      (Finset.univ.image (Sum.inr ∘ Sum.inl))
      (Finset.univ.image (Sum.inr ∘ Sum.inr)) := by
  have hn_eq : (Fintype.card (Fin (m + 1) ⊕ Fin (2 * m + 1) ⊕ Fin m) : ℝ) =
      4 * (m : ℝ) + 2 := by
    rw [ce_card_eq]; push_cast; ring
  have hC : (#(Finset.univ.image (Sum.inr ∘ Sum.inl : Fin (2 * m + 1) →
      Fin (m + 1) ⊕ Fin (2 * m + 1) ⊕ Fin m)) : ℝ) = 2 * (m : ℝ) + 1 := by
    change (#(partC m) : ℝ) = _; rw [card_partC]; push_cast; ring
  have hB : (#(Finset.univ.image (Sum.inl : Fin (m + 1) →
      Fin (m + 1) ⊕ Fin (2 * m + 1) ⊕ Fin m)) : ℝ) = (m : ℝ) + 1 := by
    change (#(partB m) : ℝ) = _; rw [card_partB]; push_cast; ring
  have hD : (#(Finset.univ.image (Sum.inr ∘ Sum.inr : Fin m →
      Fin (m + 1) ⊕ Fin (2 * m + 1) ⊕ Fin m)) : ℝ) = (m : ℝ) := by
    change (#(partD m) : ℝ) = _; rw [card_partD]
  refine
    { part := isPartition4_empty_BCD m
      card_A_le_C := Nat.zero_le _
      card_AC_close := by
        rw [hn_eq, card_empty, Nat.cast_zero, hC, abs_le]
        constructor <;> linarith only [hKε]
      card_B_close := by
        rw [hn_eq, hB, abs_le]
        constructor <;> linarith only [hKε]
      card_D_close := by
        rw [hn_eq, hD, abs_le]
        constructor <;> linarith only [hKε]
      arcCount_AD_CD_le := ?_ }
  rw [Digraph.arcCountBetween_reverse]
  have harc0 : (nonExpanderAsymmetricGraph m).arcCountBetween
      (Finset.univ.image (Sum.inr ∘ Sum.inl) ∪ Finset.univ.image (Sum.inr ∘ Sum.inr))
      (∅ ∪ Finset.univ.image (Sum.inr ∘ Sum.inr)) = 0 := by
    rw [Digraph.arcCountBetween_eq_card_filter, card_eq_zero, filter_eq_empty_iff]
    rintro ⟨x, y⟩ hp hadj
    obtain ⟨_, hy⟩ := mem_product.mp hp
    rw [empty_union] at hy
    rcases mem_partD_iff.mp hy with ⟨d, rfl⟩
    rcases x with b | c | d'
    · obtain ⟨hx, _⟩ := mem_product.mp hp
      rcases mem_union.mp hx with hxC | hxD
      · rcases mem_partC_iff.mp hxC with ⟨_, h⟩; cases h
      · rcases mem_partD_iff.mp hxD with ⟨_, h⟩; cases h
    · simp [nonExpanderAsymmetricGraph] at hadj
    · simp [nonExpanderAsymmetricGraph] at hadj
  rw [harc0, Nat.cast_zero]
  positivity

/-- Asymptotic counterexample refuting the un-reversed non-expander nice-partition claim: for any
`K ≥ 0`, any `0 < ε` with `(K + 8) * ε ≤ 1 / 40`, any `0 < ν ≤ τ ≤ 1 / 5`, and any `n₀ : ℕ`,
there is an oriented graph `D` of even order `n ≥ n₀` with `σ_{+-}(D) ≥ (3 * n + 2) / 4` that is
not a robust `(ν, τ)`-out-expander and admits no `(ε, K)`-nice partition, whereas `D.reverse`
admits an `(ε, max K 1)`-nice partition. -/
theorem exists_not_nicePartition_of_not_isRobustOutExpander :
    ∀ {K : ℝ}, 0 ≤ K → ∀ {ε : ℝ}, 0 < ε → (K + 8) * ε ≤ 1 / 40 →
      ∀ {τ : ℝ}, 0 < τ → τ ≤ 1 / 5 → ∀ {ν : ℝ}, 0 < ν → ν ≤ τ → ∀ n₀ : ℕ,
        ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (D : Digraph V),
          D.IsOriented ∧ n₀ ≤ Fintype.card V ∧ Even (Fintype.card V) ∧
          ¬ D.IsRobustOutExpander ν τ ∧
          (3 * (Fintype.card V : ℝ) + 2) / 4 ≤ (oreSum D : ℝ) ∧
          (∀ A B C D_part : Finset V, ¬ IsNicePartition D ε K A B C D_part) ∧
          (∃ A B C D_part : Finset V, IsNicePartition D.reverse ε (max K 1) A B C D_part) := by
  intro K hK ε hε hKε τ _hτ0 hτ ν hν _hντ n₀
  let m : ℕ := max 20 (max n₀ (max (Nat.ceil (1 / ν) + 1) (Nat.ceil (1 / ε) + 1)))
  have hm20 : 20 ≤ m := le_max_left _ _
  have hmn₀ : n₀ ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have hmν : Nat.ceil (1 / ν) + 1 ≤ m :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hmε : Nat.ceil (1 / ε) + 1 ≤ m :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hmR_ν : 1 / ν < 4 * (m : ℝ) + 2 := by
    have h1 : 1 / ν ≤ (Nat.ceil (1 / ν) : ℝ) := Nat.le_ceil _
    have h2 : ((Nat.ceil (1 / ν) + 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hmν
    push_cast at h2; linarith only [h1, h2]
  have hmR_ε : 1 / ε < 4 * (m : ℝ) + 2 := by
    have h1 : 1 / ε ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil _
    have h2 : ((Nat.ceil (1 / ε) + 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hmε
    push_cast at h2; linarith only [h1, h2]
  have hν_lb : 1 < ν * (4 * (m : ℝ) + 2) :=
    ((div_lt_iff₀ hν).mp hmR_ν).trans_eq (mul_comm _ _)
  have hε_lb : 1 < ε * (4 * (m : ℝ) + 2) :=
    ((div_lt_iff₀ hε).mp hmR_ε).trans_eq (mul_comm _ _)
  have hmax_lb : 1 / 2 ≤ max K 1 * ε * (4 * (m : ℝ) + 2) := by
    have h1 : 1 ≤ max K 1 := le_max_right K 1
    have h2 : ε * (4 * (m : ℝ) + 2) ≤ max K 1 * (ε * (4 * (m : ℝ) + 2)) :=
      le_mul_of_one_le_left (by positivity) h1
    linarith only [hε_lb, h2]
  refine ⟨Fin (m + 1) ⊕ Fin (2 * m + 1) ⊕ Fin m, inferInstance, inferInstance,
    nonExpanderAsymmetricGraph m, nonExpanderAsymmetricGraph_isOriented m,
    by rw [ce_card_eq]; exact hmn₀.trans (by omega),
    by rw [ce_card_eq]; exact ⟨2 * m + 1, by omega⟩,
    not_isRobustOutExpander_nonExpanderAsymmetricGraph (by omega) hτ hν_lb,
    ?_,
    not_isNicePartition_nonExpanderAsymmetricGraph hm20 hε hK hKε,
    ⟨_, _, _, _, nicePartition_nonExpanderAsymmetricGraph_reverse m hε.le hmax_lb⟩⟩
  have hore : (3 * m + 2 : ℝ) ≤ (oreSum (nonExpanderAsymmetricGraph m) : ℝ) := by
    exact_mod_cast oreSum_nonExpanderAsymmetricGraph (by omega : 4 ≤ m)
  rw [ce_card_eq]; push_cast; linarith only [hore]

end Lemma42Counterexample

end Papers.arxiv_2511_11302
