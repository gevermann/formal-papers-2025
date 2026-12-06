module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junqing Cai, Guanghui Wang, Yun Wang,
   Zhiwei Zhang, "Ore-type condition for antidirected Hamilton cycles in oriented graphs",
   arXiv:2511.11302 (v2), https://arxiv.org/abs/2511.11302. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2511_11302.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2511_11302.Prep

/-!
# Bad-Vertex Counting Bound for Nice Partitions (Lemma 4.3)

Formalizes Lemma 4.3 of
*Ore-type condition for antidirected Hamilton cycles in oriented graphs* (`arXiv:2511.11302`):
for any `c₀ ≥ 0`, `K ≥ 0`, and sufficiently small `ε > 0`, there exist `δ` with
`ε ≤ δ ≤ 1 / 1000` and `n₀ ≥ 10` such that in every `n ≥ n₀`-vertex oriented graph `D` with
`σ_{+-}(D) ≥ (3 / 4 - c₀ ε) n` and every `(ε, K)`-nice partition `(A, B, C, D_part)`, at most
`δ * n` vertices of `V(D)` are `δ`-bad (`IsBadVertex D δ A B C D_part v`).

## Main declarations

- `Papers.arxiv_2511_11302.badVertices_in_A_and_arcCount_AB`
- `Papers.arxiv_2511_11302.exists_badVertices_bound_of_nicePartition_le`
- `Papers.arxiv_2511_11302.exists_badVertices_bound_of_nicePartition`

## Source correspondence

- `arXiv:2511.11302`
  `Ore-type_condition_for_antidirected_Hamilton_cycles_in_oriented_graphs.tex`:
  - Section 4: `badVertices_in_A_and_arcCount_AB`,
    `exists_badVertices_bound_of_nicePartition`.

## Formalization Notes

None.
-/

public section

open Finset Function

namespace Papers.arxiv_2511_11302

/-! ### Section 1: Symmetric Partition Data and Exceptional Degree Sets -/

section BadVertexHelpers

private structure NicePartSym {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (ε K : ℝ) (A B C D_part : Finset V) : Prop where
  part : IsPartition4 A B C D_part
  card_AC_close :
    |((#A : ℝ) + (#C : ℝ)) - (Fintype.card V : ℝ) / 2| ≤ K * ε * (Fintype.card V : ℝ)
  card_B_close :
    |(#B : ℝ) - (Fintype.card V : ℝ) / 4| ≤ K * ε * (Fintype.card V : ℝ)
  card_D_close :
    |(#D_part : ℝ) - (Fintype.card V : ℝ) / 4| ≤ K * ε * (Fintype.card V : ℝ)
  arcCount_AD_CD_le :
    (D.arcCountBetween (A ∪ D_part) (C ∪ D_part) : ℝ) ≤
      ε ^ 2 * (Fintype.card V : ℝ) ^ 2

private lemma NicePartSym.of_isNicePartition {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {ε K : ℝ} {A B C D_part : Finset V}
    (hN : IsNicePartition D ε K A B C D_part) :
    NicePartSym D ε K A B C D_part where
  part := hN.part
  card_AC_close := hN.card_AC_close
  card_B_close := hN.card_B_close
  card_D_close := hN.card_D_close
  arcCount_AD_CD_le := hN.arcCount_AD_CD_le

private lemma NicePartSym.reverse_swapAC {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {ε K : ℝ} {A B C D_part : Finset V}
    (hS : NicePartSym D ε K A B C D_part) :
    NicePartSym D.reverse ε K C B A D_part where
  part := hS.part.swapAC
  card_AC_close := by simpa [add_comm] using hS.card_AC_close
  card_B_close := hS.card_B_close
  card_D_close := hS.card_D_close
  arcCount_AD_CD_le := by
    rw [D.arcCountBetween_reverse]
    exact hS.arcCount_AD_CD_le

private structure ScaleHierarchy (c₀ K ε : ℝ) : Prop where
  hc₀ : 0 ≤ c₀
  hK : 0 ≤ K
  hε0 : 0 < ε
  hε_small : ε ≤ (1 / (320000 * (c₀ + K + 1))) ^ 8

private noncomputable def scaleRoot (ε : ℝ) : ℝ :=
  Real.sqrt (Real.sqrt (Real.sqrt ε))

private lemma scaleRoot_pos {c₀ K ε : ℝ} (hp : ScaleHierarchy c₀ K ε) : 0 < scaleRoot ε :=
  Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hp.hε0))

private lemma scaleRoot_pow_eight {c₀ K ε : ℝ} (hp : ScaleHierarchy c₀ K ε) :
    scaleRoot ε ^ 8 = ε := by
  have hs2 : scaleRoot ε ^ 2 = Real.sqrt (Real.sqrt ε) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hs4 : scaleRoot ε ^ 4 = Real.sqrt ε := by
    calc scaleRoot ε ^ 4 = (scaleRoot ε ^ 2) ^ 2 := by ring
      _ = Real.sqrt ε := by rw [hs2, Real.sq_sqrt (Real.sqrt_nonneg _)]
  calc scaleRoot ε ^ 8 = (scaleRoot ε ^ 4) ^ 2 := by ring
    _ = ε := by rw [hs4, Real.sq_sqrt hp.hε0.le]

private lemma scaleRoot_bounds {c₀ K ε : ℝ} (hp : ScaleHierarchy c₀ K ε) :
    0 < scaleRoot ε ∧ scaleRoot ε ≤ 1 / 320000 ∧
    scaleRoot ε ^ 4 ≤ scaleRoot ε ^ 2 ∧ scaleRoot ε ^ 2 ≤ scaleRoot ε ∧
    ε ≤ scaleRoot ε ^ 4 ∧ c₀ * ε ≤ scaleRoot ε ^ 4 ∧ K * ε ≤ scaleRoot ε ^ 4 := by
  have hs_pos : 0 < scaleRoot ε := scaleRoot_pos hp
  have hs8 : scaleRoot ε ^ 8 = ε := scaleRoot_pow_eight hp
  obtain ⟨s, hs_eq⟩ : ∃ s : ℝ, scaleRoot ε = s := ⟨_, rfl⟩
  simp only [hs_eq] at hs_pos hs8 ⊢
  have hc₀ := hp.hc₀
  have hK := hp.hK
  let b : ℝ := 1 / (320000 * (c₀ + K + 1))
  have hb_nonneg : 0 ≤ b := by dsimp [b]; positivity
  have h1 : Real.sqrt ε ≤ b ^ 4 := by
    calc Real.sqrt ε ≤ Real.sqrt ((b ^ 4) ^ 2) :=
          Real.sqrt_le_sqrt (by linarith [hp.hε_small, show (b ^ 4) ^ 2 = b ^ 8 by ring])
      _ = b ^ 4 := Real.sqrt_sq (by positivity)
  have h2 : Real.sqrt (Real.sqrt ε) ≤ b ^ 2 := by
    calc Real.sqrt (Real.sqrt ε) ≤ Real.sqrt ((b ^ 2) ^ 2) :=
          Real.sqrt_le_sqrt (by linarith [h1, show (b ^ 2) ^ 2 = b ^ 4 by ring])
      _ = b ^ 2 := Real.sqrt_sq (by positivity)
  have hs_le_b : s ≤ b := by
    rw [← hs_eq]
    calc scaleRoot ε ≤ Real.sqrt (b ^ 2) := Real.sqrt_le_sqrt h2
      _ = b := Real.sqrt_sq hb_nonneg
  have hprod : 320000 * (c₀ + K + 1) * s ≤ 1 := by
    have hmul := (le_div_iff₀ (by positivity)).mp hs_le_b
    linarith
  have hs_le : s ≤ 1 / 320000 := by
    have : 320000 * s ≤ 320000 * (c₀ + K + 1) * s := by nlinarith
    linarith
  have hs_le_1 : s ≤ 1 := by linarith
  have hs2_le : s ^ 2 ≤ s := by nlinarith
  have hs4_le : s ^ 4 ≤ s ^ 2 := by
    have : s ^ 4 = (s ^ 2) ^ 2 := by ring
    nlinarith
  have hs7_le : s ^ 7 ≤ s ^ 4 := by
    have : s ^ 7 = s ^ 3 * s ^ 4 := by ring
    have : s ^ 3 ≤ 1 := by nlinarith
    nlinarith [pow_nonneg hs_pos.le 4]
  have hε_le : ε ≤ s ^ 4 := by
    have : s ^ 8 = s ^ 4 * s ^ 4 := by ring
    nlinarith [pow_nonneg hs_pos.le 4]
  have hc₀_eps : c₀ * ε ≤ s ^ 4 := by
    have h1' : c₀ * s ≤ 1 := by nlinarith
    have h2' : c₀ * ε = (c₀ * s) * s ^ 7 := by rw [← hs8]; ring
    nlinarith [pow_nonneg hs_pos.le 4, pow_nonneg hs_pos.le 7]
  have hK_eps : K * ε ≤ s ^ 4 := by
    have h1' : K * s ≤ 1 := by nlinarith
    have h2' : K * ε = (K * s) * s ^ 7 := by rw [← hs8]; ring
    nlinarith [pow_nonneg hs_pos.le 4, pow_nonneg hs_pos.le 7]
  exact ⟨hs_pos, hs_le, hs4_le, hs2_le, hε_le, hc₀_eps, hK_eps⟩

private lemma card_sdiff_real_ge {α : Type*} [DecidableEq α] (S T : Finset α) :
    (#T : ℝ) - (#S : ℝ) ≤ (#(T \ S) : ℝ) := by
  have hnat : #T ≤ #(T \ S) + #S := by
    have h1 := Finset.le_card_sdiff S T
    omega
  have hreal : (#T : ℝ) ≤ (#(T \ S) : ℝ) + (#S : ℝ) := by exact_mod_cast hnat
  linarith

private lemma outDegree_le_part_bounds {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    {A B C D_part : Finset V} (hP : IsPartition4 A B C D_part) (v : V) :
    D.outDegree v ≤ outDegreeIn D v A + #B + outDegreeIn D v (C ∪ D_part) := by
  have huniv : A ∪ B ∪ (C ∪ D_part) = univ := by
    rw [← hP.union_eq]; ext x; simp only [mem_union]; tauto
  have h1 : D.outDegree v = outDegreeIn D v (A ∪ B ∪ (C ∪ D_part)) := by
    rw [huniv, outDegreeIn_univ]
  have hd2 : Disjoint (A ∪ B) (C ∪ D_part) :=
    disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hP.disj_AC, hP.disj_AD⟩,
      disjoint_union_right.mpr ⟨hP.disj_BC, hP.disj_BD⟩⟩
  rw [h1, outDegreeIn_union_of_disjoint D v hd2, outDegreeIn_union_of_disjoint D v hP.disj_AB]
  have hB := outDegreeIn_le_card D v B
  omega

private lemma inDegree_eq_part_sum {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    {A B C D_part : Finset V} (hP : IsPartition4 A B C D_part) (v : V) :
    D.inDegree v = inDegreeIn D v B + inDegreeIn D v C + inDegreeIn D v (A ∪ D_part) := by
  have huniv : B ∪ C ∪ (A ∪ D_part) = univ := by
    rw [← hP.union_eq]; ext x; simp only [mem_union]; tauto
  have h1 : D.inDegree v = inDegreeIn D v (B ∪ C ∪ (A ∪ D_part)) := by
    rw [huniv, inDegreeIn_univ]
  have hd2 : Disjoint (B ∪ C) (A ∪ D_part) :=
    disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hP.disj_AB.symm, hP.disj_BD⟩,
      disjoint_union_right.mpr ⟨hP.disj_AC.symm, hP.disj_CD⟩⟩
  rw [h1, inDegreeIn_union_of_disjoint D v hd2, inDegreeIn_union_of_disjoint D v hP.disj_BC]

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

private lemma exists_exceptional_sets {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {ε K : ℝ} (hε : 0 < ε) (hn_pos : 0 < (Fintype.card V : ℝ))
    {A B C D_part : Finset V} (hS : NicePartSym D ε K A B C D_part) :
    ∃ AL CL DL : Finset V,
      AL ⊆ A ∧ CL ⊆ C ∧ DL ⊆ D_part ∧
      (#AL : ℝ) ≤ ε * (Fintype.card V : ℝ) ∧
      (#CL : ℝ) ≤ ε * (Fintype.card V : ℝ) ∧
      (#DL : ℝ) ≤ 2 * ε * (Fintype.card V : ℝ) ∧
      (∀ u ∈ (A \ AL) ∪ (D_part \ DL),
        (outDegreeIn D u (C ∪ D_part) : ℝ) < ε * (Fintype.card V : ℝ)) ∧
      (∀ v ∈ (C \ CL) ∪ (D_part \ DL),
        (inDegreeIn D v (A ∪ D_part) : ℝ) < ε * (Fintype.card V : ℝ)) := by
  let AL := A.filter (fun a ↦ ε * (Fintype.card V : ℝ) ≤ (outDegreeIn D a (C ∪ D_part) : ℝ))
  let CL := C.filter (fun c ↦ ε * (Fintype.card V : ℝ) ≤ (inDegreeIn D c (A ∪ D_part) : ℝ))
  let DL := D_part.filter (fun d ↦ ε * (Fintype.card V : ℝ) ≤ (outDegreeIn D d (C ∪ D_part) : ℝ)) ∪
    D_part.filter (fun d ↦ ε * (Fintype.card V : ℝ) ≤ (inDegreeIn D d (A ∪ D_part) : ℝ))
  have hdiv : ε ^ 2 / ε = ε := by field_simp [hε.ne']
  have hout := card_outDegreeIn_ge_of_arcCountBetween_le D (A ∪ D_part) (C ∪ D_part) hε hn_pos
    hS.arcCount_AD_CD_le
  have hin := card_inDegreeIn_ge_of_arcCountBetween_le D (A ∪ D_part) (C ∪ D_part) hε hn_pos
    hS.arcCount_AD_CD_le
  rw [hdiv] at hout hin
  refine ⟨AL, CL, DL, filter_subset _ _, filter_subset _ _,
    union_subset (filter_subset _ _) (filter_subset _ _), ?_, ?_, ?_, ?_, ?_⟩
  · exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ subset_union_left))).trans hout
  · exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ subset_union_left))).trans hin
  · have hu : (#DL : ℝ) ≤
        (#(D_part.filter (fun d ↦
          ε * (Fintype.card V : ℝ) ≤ (outDegreeIn D d (C ∪ D_part) : ℝ))) : ℝ) +
        (#(D_part.filter (fun d ↦
          ε * (Fintype.card V : ℝ) ≤ (inDegreeIn D d (A ∪ D_part) : ℝ))) : ℝ) := by
      exact_mod_cast card_union_le _ _
    have h1 : (#(D_part.filter (fun d ↦
          ε * (Fintype.card V : ℝ) ≤ (outDegreeIn D d (C ∪ D_part) : ℝ))) : ℝ) ≤
        ε * (Fintype.card V : ℝ) :=
      (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ subset_union_right))).trans hout
    have h2 : (#(D_part.filter (fun d ↦
          ε * (Fintype.card V : ℝ) ≤ (inDegreeIn D d (A ∪ D_part) : ℝ))) : ℝ) ≤
        ε * (Fintype.card V : ℝ) :=
      (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ subset_union_right))).trans hin
    linarith
  · intro u hu
    rcases mem_union.mp hu with huA | huD
    · have hnot : ¬ ε * (Fintype.card V : ℝ) ≤ (outDegreeIn D u (C ∪ D_part) : ℝ) :=
        fun hle ↦ (mem_sdiff.mp huA).2 (mem_filter.mpr ⟨(mem_sdiff.mp huA).1, hle⟩)
      linarith
    · have hnot : ¬ ε * (Fintype.card V : ℝ) ≤ (outDegreeIn D u (C ∪ D_part) : ℝ) := by
        have hd := (mem_sdiff.mp huD).2
        simp only [DL, mem_union, mem_filter, not_or, not_and] at hd
        exact hd.1 (mem_sdiff.mp huD).1
      linarith
  · intro v hv
    rcases mem_union.mp hv with hvC | hvD
    · have hnot : ¬ ε * (Fintype.card V : ℝ) ≤ (inDegreeIn D v (A ∪ D_part) : ℝ) :=
        fun hle ↦ (mem_sdiff.mp hvC).2 (mem_filter.mpr ⟨(mem_sdiff.mp hvC).1, hle⟩)
      linarith
    · have hnot : ¬ ε * (Fintype.card V : ℝ) ≤ (inDegreeIn D v (A ∪ D_part) : ℝ) := by
        have hd := (mem_sdiff.mp hvD).2
        simp only [DL, mem_union, mem_filter, not_or, not_and] at hd
        exact hd.2 (mem_sdiff.mp hvD).1
      linarith

private lemma card_B_ub_and_D_lb {V : Type*} {B D_part : Finset V} {K ε s n : ℝ}
    (hn_pos : 0 ≤ n) (hK_eps : K * ε ≤ s ^ 4)
    (hB_close : |(#B : ℝ) - n / 4| ≤ K * ε * n)
    (hD_close : |(#D_part : ℝ) - n / 4| ≤ K * ε * n) :
    (#B : ℝ) ≤ n / 4 + s ^ 4 * n ∧ n / 4 - s ^ 4 * n ≤ (#D_part : ℝ) := by
  have h2 : K * ε * n ≤ s ^ 4 * n := mul_le_mul_of_nonneg_right hK_eps hn_pos
  exact ⟨by linarith only [(abs_le.mp hB_close).2, h2],
    by linarith only [(abs_le.mp hD_close).1, h2]⟩

end BadVertexHelpers

/-! ### Section 2: Good Vertices in `D_part` (Claim 1) -/

section DPartGood

private lemma outDegree_A_and_inDegree_C_of_mem_D_sdiff {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsOriented) {c₀ K ε : ℝ} (hp : ScaleHierarchy c₀ K ε)
    (hn_large : 100 / scaleRoot ε ^ 4 + 10 ≤ (Fintype.card V : ℝ))
    (hore : (3 / 4 - c₀ * ε) * (Fintype.card V : ℝ) ≤ (oreSum D : ℝ))
    {A B C D_part DL : Finset V} (hS : NicePartSym D ε K A B C D_part)
    (hDL_card : (#DL : ℝ) ≤ 2 * ε * (Fintype.card V : ℝ))
    (hDL_out : ∀ d ∈ D_part \ DL, (outDegreeIn D d (C ∪ D_part) : ℝ) < ε * (Fintype.card V : ℝ))
    (hDL_in : ∀ d ∈ D_part \ DL, (inDegreeIn D d (A ∪ D_part) : ℝ) < ε * (Fintype.card V : ℝ))
    {d : V} (hd : d ∈ D_part \ DL) :
    (#A : ℝ) - 11 * scaleRoot ε ^ 4 * (Fintype.card V : ℝ) ≤ (outDegreeIn D d A : ℝ) ∧
    (#C : ℝ) - 11 * scaleRoot ε ^ 4 * (Fintype.card V : ℝ) ≤ (inDegreeIn D d C : ℝ) := by
  have hsum_nat := hS.part.card_sum
  have hAC_close := hS.card_AC_close
  have hB_close := hS.card_B_close
  have hD_close := hS.card_D_close
  obtain ⟨hs_pos, hs_le, hs4_le, hs2_le, hε_le, hc₀_eps, hK_eps⟩ := scaleRoot_bounds hp
  obtain ⟨s, hs_eq⟩ : ∃ s : ℝ, scaleRoot ε = s := ⟨_, rfl⟩
  obtain ⟨n, hn_eq⟩ : ∃ n : ℝ, (Fintype.card V : ℝ) = n := ⟨_, rfl⟩
  simp only [hs_eq, hn_eq] at hn_large hore hDL_card hDL_out hDL_in ⊢
  simp only [hs_eq, hn_eq] at hAC_close hB_close hD_close hs_pos hs_le
  simp only [hs_eq] at hs4_le hs2_le hε_le hc₀_eps hK_eps
  have hs4_pos : 0 < s ^ 4 := pow_pos hs_pos 4
  have h100 : 100 < s ^ 4 * n := by
    have h1 : 100 / s ^ 4 < n := by linarith only [hn_large]
    exact ((div_lt_iff₀ hs4_pos).mp h1).trans_eq (mul_comm _ _)
  have hn_pos : 0 < n := by
    have hdiv : 0 < 100 / s ^ 4 := div_pos (by norm_num) hs4_pos
    linarith only [hn_large, hdiv]
  have hsum : (#A : ℝ) + (#B : ℝ) + (#C : ℝ) + (#D_part : ℝ) = n := by
    have h : ((#A + #B + #C + #D_part : ℕ) : ℝ) = n := hn_eq ▸ Nat.cast_inj.mpr hsum_nat
    push_cast at h; exact h
  have hAC_ub : (#A : ℝ) + (#C : ℝ) ≤ n / 2 + s ^ 4 * n := by
    have h1 := (abs_le.mp hAC_close).2
    have h2 : K * ε * n ≤ s ^ 4 * n := mul_le_mul_of_nonneg_right hK_eps hn_pos.le
    linarith only [h1, h2]
  obtain ⟨hB_ub, hD_lb⟩ := card_B_ub_and_D_lb hn_pos.le hK_eps hB_close hD_close
  let Excl := DL ∪ {d} ∪ outNeighborsIn D d D_part ∪ inNeighborsIn D d D_part
  have hExcl_card : (#Excl : ℝ) ≤ 4 * s ^ 4 * n + 1 := by
    have hnat : #Excl ≤
        #DL + #({d} : Finset V) + outDegreeIn D d D_part + inDegreeIn D d D_part := by
      have h1 := card_union_le (DL ∪ {d} ∪ outNeighborsIn D d D_part) (inNeighborsIn D d D_part)
      have h2 := card_union_le (DL ∪ {d}) (outNeighborsIn D d D_part)
      have h3 := card_union_le DL ({d} : Finset V)
      change #(DL ∪ {d} ∪ outNeighborsIn D d D_part ∪ inNeighborsIn D d D_part) ≤
        #DL + #({d} : Finset V) + #(outNeighborsIn D d D_part) + #(inNeighborsIn D d D_part)
      omega
    have h1 : (#Excl : ℝ) ≤ (#DL : ℝ) + (#({d} : Finset V) : ℝ) +
        (outDegreeIn D d D_part : ℝ) + (inDegreeIn D d D_part : ℝ) := by exact_mod_cast hnat
    have ho : (outDegreeIn D d D_part : ℝ) ≤ (outDegreeIn D d (C ∪ D_part) : ℝ) :=
      Nat.cast_le.mpr (outDegreeIn_mono d subset_union_right)
    have hi : (inDegreeIn D d D_part : ℝ) ≤ (inDegreeIn D d (A ∪ D_part) : ℝ) :=
      Nat.cast_le.mpr (inDegreeIn_mono d subset_union_right)
    have ho' := hDL_out d hd
    have hi' := hDL_in d hd
    have hεn : ε * n ≤ s ^ 4 * n := mul_le_mul_of_nonneg_right hε_le hn_pos.le
    simp only [card_singleton, Nat.cast_one] at h1
    linarith only [h1, hDL_card, ho, hi, ho', hi', hεn]
  have hdiff_ne : (D_part \ Excl).Nonempty := by
    rw [← card_pos]
    have hcard_r : (0 : ℝ) < (#(D_part \ Excl) : ℝ) := by
      have hge := card_sdiff_real_ge Excl D_part
      have hs4_small : s ^ 4 ≤ 1 / 100 := by
        have hs_nn : 0 ≤ s := hs_eq ▸ hs_pos.le
        have h1 : s ≤ 1 / 10 := by linarith only [hs_le]
        have h2 : s ^ 2 ≤ 1 / 100 := by nlinarith only [hs_nn, h1]
        have hsq : 0 ≤ s ^ 2 := sq_nonneg s
        have h3 : s ^ 4 = s ^ 2 * s ^ 2 := by ring
        nlinarith only [hsq, h2, h3]
      have h5s4 : 5 * (s ^ 4 * n) ≤ n / 20 := by
        have : s ^ 4 * n ≤ (1 / 100) * n := mul_le_mul_of_nonneg_right hs4_small hn_pos.le
        linarith only [this]
      linarith only [hge, hD_lb, hExcl_card, h5s4, h100, hn_pos]
    exact Nat.cast_pos (α := ℝ).mp hcard_r
  obtain ⟨d', hd'⟩ := hdiff_ne
  simp only [Excl, mem_sdiff, mem_union, mem_singleton, mem_outNeighborsIn_iff,
    mem_inNeighborsIn_iff, not_or, not_and] at hd'
  obtain ⟨hd'D, ⟨⟨⟨hd'DL, hd'ne⟩, hndd'⟩, hnd'd⟩⟩ := hd'
  have hd'_mem : d' ∈ D_part \ DL := mem_sdiff.mpr ⟨hd'D, hd'DL⟩
  have hmul_assoc : (3 / 4 - s ^ 4) * n = 3 * n / 4 - s ^ 4 * n := by ring
  have hore_mono : (3 / 4 - s ^ 4) * n ≤ (3 / 4 - c₀ * ε) * n := by
    have : c₀ * ε * n ≤ s ^ 4 * n := mul_le_mul_of_nonneg_right hc₀_eps hn_pos.le
    have h2 : (3 / 4 - c₀ * ε) * n = 3 * n / 4 - c₀ * ε * n := by ring
    linarith only [this, hmul_assoc, h2]
  have hore1 : (3 / 4 - s ^ 4) * n ≤ (D.outDegree d : ℝ) + (D.inDegree d' : ℝ) := by
    have h1 : (oreSum D : ℝ) ≤ (D.outDegree d : ℝ) + (D.inDegree d' : ℝ) := by
      exact_mod_cast oreSum_le (Ne.symm hd'ne) (hndd' hd'D)
    linarith only [hore, hore_mono, h1]
  have hore2 : (3 / 4 - s ^ 4) * n ≤ (D.outDegree d' : ℝ) + (D.inDegree d : ℝ) := by
    have h1 : (oreSum D : ℝ) ≤ (D.outDegree d' : ℝ) + (D.inDegree d : ℝ) := by
      exact_mod_cast oreSum_le hd'ne (hnd'd hd'D)
    linarith only [hore, hore_mono, h1]
  have hdeg_bound : ∀ x ∈ D_part \ DL,
      (D.outDegree x : ℝ) + (D.inDegree x : ℝ) ≤
        (outDegreeIn D x A : ℝ) + (inDegreeIn D x C : ℝ) + (#B : ℝ) + 2 * s ^ 4 * n := by
    intro x hx
    have ho : (D.outDegree x : ℝ) =
        (outDegreeIn D x A : ℝ) + (outDegreeIn D x B : ℝ) +
        (outDegreeIn D x (C ∪ D_part) : ℝ) := by
      have h1 := inDegree_eq_part_sum D.reverse hS.part.swapAC x
      simp only [Digraph.inDegree_reverse, inDegreeIn_reverse] at h1
      exact_mod_cast (show D.outDegree x = outDegreeIn D x A + outDegreeIn D x B +
        outDegreeIn D x (C ∪ D_part) by omega)
    have hi : (D.inDegree x : ℝ) =
        (inDegreeIn D x B : ℝ) + (inDegreeIn D x C : ℝ) + (inDegreeIn D x (A ∪ D_part) : ℝ) := by
      exact_mod_cast inDegree_eq_part_sum D hS.part x
    have hB_deg : (outDegreeIn D x B : ℝ) + (inDegreeIn D x B : ℝ) ≤ (#B : ℝ) := by
      exact_mod_cast outDegreeIn_add_inDegreeIn_le hD x B
    have ho' := hDL_out x hx
    have hi' := hDL_in x hx
    have hεn : ε * n ≤ s ^ 4 * n := mul_le_mul_of_nonneg_right hε_le hn_pos.le
    linarith only [ho, hi, hB_deg, ho', hi', hεn]
  have hb1 := hdeg_bound d hd
  have hb2 := hdeg_bound d' hd'_mem
  have hdA_ub : (outDegreeIn D d A : ℝ) ≤ (#A : ℝ) := Nat.cast_le.mpr (outDegreeIn_le_card D d A)
  have hdC_ub : (inDegreeIn D d C : ℝ) ≤ (#C : ℝ) := Nat.cast_le.mpr (inDegreeIn_le_card D d C)
  have hd'A_ub : (outDegreeIn D d' A : ℝ) ≤ (#A : ℝ) :=
    Nat.cast_le.mpr (outDegreeIn_le_card D d' A)
  have hd'C_ub : (inDegreeIn D d' C : ℝ) ≤ (#C : ℝ) :=
    Nat.cast_le.mpr (inDegreeIn_le_card D d' C)
  have hs4n_nn : 0 ≤ s ^ 4 * n := mul_nonneg hs4_pos.le hn_pos.le
  have h2 : 2 * s ^ 4 * n = 2 * (s ^ 4 * n) := by ring
  have h11 : 11 * s ^ 4 * n = 11 * (s ^ 4 * n) := by ring
  exact ⟨by linarith only [hore1, hore2, hb1, hb2, hB_ub, hAC_ub, hdC_ub, hd'A_ub, hd'C_ub,
      hmul_assoc, hs4n_nn, h2, h11],
    by linarith only [hore1, hore2, hb1, hb2, hB_ub, hAC_ub, hdA_ub, hd'A_ub, hd'C_ub,
      hmul_assoc, hs4n_nn, h2, h11]⟩

private lemma inDegree_B_of_mem_D_sdiff {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsOriented) {c₀ K ε : ℝ} (hp : ScaleHierarchy c₀ K ε)
    (hn_large : 100 / scaleRoot ε ^ 4 + 10 ≤ (Fintype.card V : ℝ))
    (hore : (3 / 4 - c₀ * ε) * (Fintype.card V : ℝ) ≤ (oreSum D : ℝ))
    {A B C D_part AL DL : Finset V} (hS : NicePartSym D ε K A B C D_part)
    (hAL_card : (#AL : ℝ) ≤ ε * (Fintype.card V : ℝ))
    (hAL_out : ∀ a ∈ A \ AL, (outDegreeIn D a (C ∪ D_part) : ℝ) < ε * (Fintype.card V : ℝ))
    (hDL_in : ∀ d ∈ D_part \ DL, (inDegreeIn D d (A ∪ D_part) : ℝ) < ε * (Fintype.card V : ℝ))
    {d : V} (hd : d ∈ D_part \ DL)
    (hdA : (#A : ℝ) - 11 * scaleRoot ε ^ 4 * (Fintype.card V : ℝ) ≤ (outDegreeIn D d A : ℝ)) :
    (#A : ℝ) / 2 - 16 * scaleRoot ε ^ 4 * (Fintype.card V : ℝ) ≤ (inDegreeIn D d B : ℝ) := by
  classical
  have hsum_nat := hS.part.card_sum
  have hD_close := hS.card_D_close
  obtain ⟨hs_pos, _, _, _, hε_le, hc₀_eps, hK_eps⟩ := scaleRoot_bounds hp
  obtain ⟨s, hs_eq⟩ : ∃ s : ℝ, scaleRoot ε = s := ⟨_, rfl⟩
  obtain ⟨n, hn_eq⟩ : ∃ n : ℝ, (Fintype.card V : ℝ) = n := ⟨_, rfl⟩
  simp only [hs_eq, hn_eq] at hn_large hore hAL_card hAL_out hDL_in hdA ⊢
  simp only [hs_eq, hn_eq] at hD_close hs_pos hε_le hc₀_eps hK_eps
  have hs4_pos : 0 < s ^ 4 := pow_pos hs_pos 4
  have hn_pos : 0 < n := by
    have hdiv : 0 < 100 / s ^ 4 := div_pos (by norm_num) hs4_pos
    linarith only [hn_large, hdiv]
  by_cases hA_small : (#A : ℝ) / 2 ≤ 16 * s ^ 4 * n
  · have hnonneg : (0 : ℝ) ≤ (inDegreeIn D d B : ℝ) := Nat.cast_nonneg _
    linarith only [hA_small, hnonneg]
  push Not at hA_small
  have hεn : ε * n ≤ s ^ 4 * n := mul_le_mul_of_nonneg_right hε_le hn_pos.le
  let Excl := AL ∪ (A \ outNeighborsIn D d A)
  have hExcl_card : (#Excl : ℝ) ≤ 12 * s ^ 4 * n := by
    have h1 : (#Excl : ℝ) ≤ (#AL : ℝ) + (#(A \ outNeighborsIn D d A) : ℝ) := by
      exact_mod_cast card_union_le _ _
    have hsub : outNeighborsIn D d A ⊆ A := filter_subset _ _
    have h2 : (#(A \ outNeighborsIn D d A) : ℝ) = (#A : ℝ) - (outDegreeIn D d A : ℝ) := by
      have hnat : #(A \ outNeighborsIn D d A) + outDegreeIn D d A = #A :=
        card_sdiff_add_card_eq_card hsub
      have hreal : (#(A \ outNeighborsIn D d A) : ℝ) + (outDegreeIn D d A : ℝ) = (#A : ℝ) := by
        exact_mod_cast hnat
      linarith only [hreal]
    linarith only [h1, h2, hAL_card, hdA, hεn]
  have hne : (A \ Excl).Nonempty := by
    rw [← card_pos]
    have hcard_r : (0 : ℝ) < (#(A \ Excl) : ℝ) := by
      have hge := card_sdiff_real_ge Excl A
      linarith only [hge, hA_small, hExcl_card]
    exact Nat.cast_pos (α := ℝ).mp hcard_r
  obtain ⟨a, ha_mem, ha_outA⟩ := exists_low_outDegree_in_subset hD hne
  simp only [Excl, mem_sdiff, mem_union, mem_outNeighborsIn_iff, not_or, not_and] at ha_mem
  obtain ⟨haA, haAL, hda_imp⟩ := ha_mem
  have hda : D.Adj d a := by tauto
  have hne_ad : a ≠ d := fun h ↦ disjoint_left.mp hS.part.disj_AD haA (h ▸ (mem_sdiff.mp hd).1)
  have hmul_assoc : (3 / 4 - s ^ 4) * n = 3 * n / 4 - s ^ 4 * n := by ring
  have hore_ad : (3 / 4 - s ^ 4) * n ≤ (D.outDegree a : ℝ) + (D.inDegree d : ℝ) := by
    have h1 : (oreSum D : ℝ) ≤ (D.outDegree a : ℝ) + (D.inDegree d : ℝ) := by
      exact_mod_cast oreSum_le hne_ad (hD.not_adj_symm hda)
    have h2 : c₀ * ε * n ≤ s ^ 4 * n := mul_le_mul_of_nonneg_right hc₀_eps hn_pos.le
    have h3 : (3 / 4 - c₀ * ε) * n = 3 * n / 4 - c₀ * ε * n := by ring
    linarith only [hore, h1, h2, h3, hmul_assoc]
  have ha_out : (D.outDegree a : ℝ) ≤
      (outDegreeIn D a A : ℝ) + (#B : ℝ) + (outDegreeIn D a (C ∪ D_part) : ℝ) := by
    exact_mod_cast outDegree_le_part_bounds D hS.part a
  have ha_outCD : (outDegreeIn D a (C ∪ D_part) : ℝ) < s ^ 4 * n := by
    have := hAL_out a (mem_sdiff.mpr ⟨haA, haAL⟩)
    linarith only [this, hεn]
  have hd_in : (D.inDegree d : ℝ) =
      (inDegreeIn D d B : ℝ) + (inDegreeIn D d C : ℝ) + (inDegreeIn D d (A ∪ D_part) : ℝ) := by
    exact_mod_cast inDegree_eq_part_sum D hS.part d
  have hd_inC : (inDegreeIn D d C : ℝ) ≤ (#C : ℝ) := Nat.cast_le.mpr (inDegreeIn_le_card D d C)
  have hd_inAD : (inDegreeIn D d (A ∪ D_part) : ℝ) < s ^ 4 * n := by
    have := hDL_in d hd
    linarith only [this, hεn]
  have hsum : (#A : ℝ) + (#B : ℝ) + (#C : ℝ) + (#D_part : ℝ) = n := by
    have h : ((#A + #B + #C + #D_part : ℕ) : ℝ) = n := hn_eq ▸ Nat.cast_inj.mpr hsum_nat
    push_cast at h; exact h
  have hD_lb : n / 4 - s ^ 4 * n ≤ (#D_part : ℝ) := by
    have h1 := (abs_le.mp hD_close).1
    have h2 : K * ε * n ≤ s ^ 4 * n := mul_le_mul_of_nonneg_right hK_eps hn_pos.le
    linarith only [h1, h2]
  linarith only [hore_ad, ha_out, ha_outA, hExcl_card, ha_outCD, hd_in, hd_inC, hd_inAD,
    hsum, hD_lb, hmul_assoc]

private lemma card_badVertices_in_D_le {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsOriented) {c₀ K ε : ℝ} (hp : ScaleHierarchy c₀ K ε)
    (hn_large : 100 / scaleRoot ε ^ 4 + 10 ≤ (Fintype.card V : ℝ))
    (hore : (3 / 4 - c₀ * ε) * (Fintype.card V : ℝ) ≤ (oreSum D : ℝ))
    {A B C D_part : Finset V} (hS : NicePartSym D ε K A B C D_part)
    [DecidablePred fun v ↦ IsBadVertex D (320 * scaleRoot ε) A B C D_part v] :
    (#(D_part.filter fun v ↦ IsBadVertex D (320 * scaleRoot ε) A B C D_part v) : ℝ) ≤
      (320 * scaleRoot ε / 4) * (Fintype.card V : ℝ) := by
  classical
  obtain ⟨hs_pos, _, hs4_le, hs2_le, hε_le, _, _⟩ := scaleRoot_bounds hp
  have hs4_pos : 0 < scaleRoot ε ^ 4 := pow_pos hs_pos 4
  have hn_pos : 0 < (Fintype.card V : ℝ) := by
    have hdiv : 0 < 100 / scaleRoot ε ^ 4 := div_pos (by norm_num) hs4_pos
    linarith only [hn_large, hdiv]
  obtain ⟨AL, CL, DL, _, _, _, hAL_card, hCL_card, hDL_card, h_out, h_in⟩ :=
    exists_exceptional_sets hp.hε0 hn_pos hS
  have hAL_out : ∀ a ∈ A \ AL, (outDegreeIn D a (C ∪ D_part) : ℝ) < ε * (Fintype.card V : ℝ) :=
    fun a ha ↦ h_out a (mem_union_left _ ha)
  have hCL_in : ∀ c ∈ C \ CL, (inDegreeIn D c (A ∪ D_part) : ℝ) < ε * (Fintype.card V : ℝ) :=
    fun c hc ↦ h_in c (mem_union_left _ hc)
  have hDL_out : ∀ d ∈ D_part \ DL, (outDegreeIn D d (C ∪ D_part) : ℝ) < ε * (Fintype.card V : ℝ) :=
    fun d hd ↦ h_out d (mem_union_right _ hd)
  have hDL_in : ∀ d ∈ D_part \ DL, (inDegreeIn D d (A ∪ D_part) : ℝ) < ε * (Fintype.card V : ℝ) :=
    fun d hd ↦ h_in d (mem_union_right _ hd)
  have hD_rev : D.reverse.IsOriented := fun _ _ huv hvu ↦ hD hvu huv
  have hore_rev : (3 / 4 - c₀ * ε) * (Fintype.card V : ℝ) ≤ (oreSum D.reverse : ℝ) := by
    simpa using hore
  have hsub : D_part.filter (fun v ↦ IsBadVertex D (320 * scaleRoot ε) A B C D_part v) ⊆ DL := by
    intro d hd
    simp only [mem_filter] at hd
    by_contra hdDL
    have hd_mem : d ∈ D_part \ DL := mem_sdiff.mpr ⟨hd.1, hdDL⟩
    obtain ⟨hdA, hdC⟩ := outDegree_A_and_inDegree_C_of_mem_D_sdiff hD hp hn_large hore hS
      hDL_card hDL_out hDL_in hd_mem
    have hB_in := inDegree_B_of_mem_D_sdiff hD hp hn_large hore hS
      hAL_card hAL_out hDL_in hd_mem hdA
    have hB_out : (#C : ℝ) / 2 - 16 * scaleRoot ε ^ 4 * (Fintype.card V : ℝ) ≤
        (outDegreeIn D d B : ℝ) := by
      have h1 := inDegree_B_of_mem_D_sdiff hD_rev hp hn_large hore_rev hS.reverse_swapAC
        hCL_card (by simpa using hCL_in) (by simpa using hDL_out) hd_mem (by simpa using hdC)
      simpa using h1
    apply hd.2
    refine ⟨fun ha ↦ (disjoint_left.mp hS.part.disj_AD ha hd.1).elim,
      fun hb ↦ (disjoint_left.mp hS.part.disj_BD hb hd.1).elim,
      fun hc ↦ (disjoint_left.mp hS.part.disj_CD hc hd.1).elim, fun _ ↦ ?_⟩
    have hs4_le_s : scaleRoot ε ^ 4 ≤ scaleRoot ε := hs4_le.trans hs2_le
    obtain ⟨s, hs_eq⟩ : ∃ s : ℝ, scaleRoot ε = s := ⟨_, rfl⟩
    obtain ⟨n, hn_eq⟩ : ∃ n : ℝ, (Fintype.card V : ℝ) = n := ⟨_, rfl⟩
    simp only [hs_eq, hn_eq] at hB_out hB_in hdA hdC hs4_le_s hn_pos ⊢
    have hs4n : s ^ 4 * n ≤ s * n := mul_le_mul_of_nonneg_right hs4_le_s hn_pos.le
    have hs4n_nn : 0 ≤ s ^ 4 * n := by positivity
    have h11 : 11 * s ^ 4 * n = 11 * (s ^ 4 * n) := by ring
    have h16 : 16 * s ^ 4 * n = 16 * (s ^ 4 * n) := by ring
    have h320 : 320 * s * n = 320 * (s * n) := by ring
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      linarith only [hB_out, hB_in, hdA, hdC, hs4n, hs4n_nn, h11, h16, h320]
  have hcard1 : (#(D_part.filter fun v ↦ IsBadVertex D (320 * scaleRoot ε) A B C D_part v) : ℝ) ≤
      (#DL : ℝ) := Nat.cast_le.mpr (card_le_card hsub)
  have hs4_le_s : scaleRoot ε ^ 4 ≤ scaleRoot ε := hs4_le.trans hs2_le
  obtain ⟨s, hs_eq⟩ : ∃ s : ℝ, scaleRoot ε = s := ⟨_, rfl⟩
  obtain ⟨n, hn_eq⟩ : ∃ n : ℝ, (Fintype.card V : ℝ) = n := ⟨_, rfl⟩
  simp only [hs_eq, hn_eq] at hcard1 hDL_card hε_le hs4_le_s hn_pos ⊢
  have hεn : ε * n ≤ s * n := mul_le_mul_of_nonneg_right (hε_le.trans hs4_le_s) hn_pos.le
  linarith only [hcard1, hDL_card, hεn]

end DPartGood

/-! ### Section 3: Bad Vertices in `A`, `C`, `B` and Total Count (Claim 2 & Lemma 4.3) -/

section ABadAndMain

attribute [local instance] Classical.propDecidable

private lemma degreeIn_A_of_outNeighbor_dstar {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsOriented) {c₀ K ε : ℝ} (hp : ScaleHierarchy c₀ K ε)
    (hn_large : 100 / scaleRoot ε ^ 4 + 10 ≤ (Fintype.card V : ℝ))
    (hore : (3 / 4 - c₀ * ε) * (Fintype.card V : ℝ) ≤ (oreSum D : ℝ))
    {A B C D_part AL : Finset V} (hS : NicePartSym D ε K A B C D_part)
    (hAL_out : ∀ a ∈ A \ AL, (outDegreeIn D a (C ∪ D_part) : ℝ) < ε * (Fintype.card V : ℝ))
    {d : V}
    (_hdC : (#C : ℝ) - 11 * scaleRoot ε ^ 4 * (Fintype.card V : ℝ) ≤ (inDegreeIn D d C : ℝ))
    (hd_inAD : (inDegreeIn D d (A ∪ D_part) : ℝ) < ε * (Fintype.card V : ℝ))
    (hd_outB : (#C : ℝ) / 2 - 16 * scaleRoot ε ^ 4 * (Fintype.card V : ℝ) ≤ (outDegreeIn D d B : ℝ))
    {a : V} (ha : a ∈ outNeighborsIn D d A \ AL) :
    (#A : ℝ) / 2 - 21 * scaleRoot ε ^ 4 * (Fintype.card V : ℝ) ≤ (outDegreeIn D a A : ℝ) ∧
    (inDegreeIn D a A : ℝ) ≤ (#A : ℝ) / 2 + 21 * scaleRoot ε ^ 4 * (Fintype.card V : ℝ) := by
  have hsum_nat := hS.part.card_sum
  have hB_close := hS.card_B_close
  have hD_close := hS.card_D_close
  obtain ⟨hs_pos, _, _, _, hε_le, hc₀_eps, hK_eps⟩ := scaleRoot_bounds hp
  obtain ⟨s, hs_eq⟩ : ∃ s : ℝ, scaleRoot ε = s := ⟨_, rfl⟩
  obtain ⟨n, hn_eq⟩ : ∃ n : ℝ, (Fintype.card V : ℝ) = n := ⟨_, rfl⟩
  simp only [hs_eq, hn_eq] at hn_large hore hAL_out hd_inAD hd_outB ⊢
  simp only [hs_eq, hn_eq] at hB_close hD_close hs_pos hε_le hc₀_eps hK_eps
  have hs4_pos : 0 < s ^ 4 := pow_pos hs_pos 4
  have hn_pos : 0 < n := by
    have hdiv : 0 < 100 / s ^ 4 := div_pos (by norm_num) hs4_pos
    linarith only [hn_large, hdiv]
  have hεn : ε * n ≤ s ^ 4 * n := mul_le_mul_of_nonneg_right hε_le hn_pos.le
  simp only [mem_sdiff, mem_outNeighborsIn_iff] at ha
  obtain ⟨⟨haA, hda⟩, haAL⟩ := ha
  have hne_ad : a ≠ d := fun h ↦ hD.isLoopless a (h ▸ hda)
  have hmul_assoc : (3 / 4 - s ^ 4) * n = 3 * n / 4 - s ^ 4 * n := by ring
  have hore_ad : (3 / 4 - s ^ 4) * n ≤ (D.outDegree a : ℝ) + (D.inDegree d : ℝ) := by
    have h1 : (oreSum D : ℝ) ≤ (D.outDegree a : ℝ) + (D.inDegree d : ℝ) := by
      exact_mod_cast oreSum_le hne_ad (hD.not_adj_symm hda)
    have h2 : c₀ * ε * n ≤ s ^ 4 * n := mul_le_mul_of_nonneg_right hc₀_eps hn_pos.le
    have h3 : (3 / 4 - c₀ * ε) * n = 3 * n / 4 - c₀ * ε * n := by ring
    linarith only [hore, h1, h2, h3, hmul_assoc]
  have ha_out : (D.outDegree a : ℝ) ≤
      (outDegreeIn D a A : ℝ) + (#B : ℝ) + (outDegreeIn D a (C ∪ D_part) : ℝ) := by
    exact_mod_cast outDegree_le_part_bounds D hS.part a
  have ha_outCD : (outDegreeIn D a (C ∪ D_part) : ℝ) < s ^ 4 * n := by
    have := hAL_out a (mem_sdiff.mpr ⟨haA, haAL⟩)
    linarith only [this, hεn]
  have hd_inB_ub : (inDegreeIn D d B : ℝ) ≤ (#B : ℝ) - (#C : ℝ) / 2 + 16 * s ^ 4 * n := by
    have h1 : (outDegreeIn D d B : ℝ) + (inDegreeIn D d B : ℝ) ≤ (#B : ℝ) := by
      exact_mod_cast outDegreeIn_add_inDegreeIn_le hD d B
    linarith only [h1, hd_outB]
  have hd_in : (D.inDegree d : ℝ) =
      (inDegreeIn D d B : ℝ) + (inDegreeIn D d C : ℝ) + (inDegreeIn D d (A ∪ D_part) : ℝ) := by
    exact_mod_cast inDegree_eq_part_sum D hS.part d
  have hd_inC : (inDegreeIn D d C : ℝ) ≤ (#C : ℝ) := Nat.cast_le.mpr (inDegreeIn_le_card D d C)
  have hsum : (#A : ℝ) + (#B : ℝ) + (#C : ℝ) + (#D_part : ℝ) = n := by
    have h : ((#A + #B + #C + #D_part : ℕ) : ℝ) = n := hn_eq ▸ Nat.cast_inj.mpr hsum_nat
    push_cast at h; exact h
  have hB_ub : (#B : ℝ) ≤ n / 4 + s ^ 4 * n := by
    have h1 := (abs_le.mp hB_close).2
    have h2 : K * ε * n ≤ s ^ 4 * n := mul_le_mul_of_nonneg_right hK_eps hn_pos.le
    linarith only [h1, h2]
  have hD_lb : n / 4 - s ^ 4 * n ≤ (#D_part : ℝ) := by
    have h1 := (abs_le.mp hD_close).1
    have h2 : K * ε * n ≤ s ^ 4 * n := mul_le_mul_of_nonneg_right hK_eps hn_pos.le
    linarith only [h1, h2]
  have houtA_lb : (#A : ℝ) / 2 - 21 * s ^ 4 * n ≤ (outDegreeIn D a A : ℝ) := by
    linarith only [hore_ad, ha_out, ha_outCD, hd_in, hd_inB_ub, hd_inC, hd_inAD, hsum,
      hB_ub, hD_lb, hεn, hmul_assoc]
  have hinA_ub : (inDegreeIn D a A : ℝ) ≤ (#A : ℝ) / 2 + 21 * s ^ 4 * n := by
    have h1 : (outDegreeIn D a A : ℝ) + (inDegreeIn D a A : ℝ) ≤ (#A : ℝ) := by
      exact_mod_cast outDegreeIn_add_inDegreeIn_le hD a A
    linarith only [h1, houtA_lb]
  exact ⟨houtA_lb, hinA_ub⟩

private lemma card_small_inDegree_A_le {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {s : ℝ} (hs_pos : 0 < s) (hs_le : s ≤ 1 / 320000)
    (hn_pos : 0 < (Fintype.card V : ℝ))
    {A U : Finset V} (hUA : U ⊆ A)
    (hAU_card : (#(A \ U) : ℝ) ≤ 12 * s ^ 4 * (Fintype.card V : ℝ))
    (hA_large : 80 * s * (Fintype.card V : ℝ) < (#A : ℝ))
    (hU_out : ∀ a ∈ U, (#A : ℝ) / 2 - 21 * s ^ 4 * (Fintype.card V : ℝ) ≤ (outDegreeIn D a A : ℝ))
    (hU_in : ∀ a ∈ U, (inDegreeIn D a A : ℝ) ≤ (#A : ℝ) / 2 + 21 * s ^ 4 * (Fintype.card V : ℝ)) :
    (#(A.filter fun a ↦ (inDegreeIn D a A : ℝ) < (#A : ℝ) / 2 - s ^ 2 * (Fintype.card V : ℝ)) : ℝ) ≤
      60 * s ^ 2 * (Fintype.card V : ℝ) := by
  have hA_le_n : (#A : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_le.mpr (card_le_univ A)
  obtain ⟨n, hn_eq⟩ : ∃ n : ℝ, (Fintype.card V : ℝ) = n := ⟨_, rfl⟩
  simp only [hn_eq] at hn_pos hAU_card hA_large hU_out hU_in hA_le_n ⊢
  let A₁ := A.filter (fun a ↦ (inDegreeIn D a A : ℝ) < (#A : ℝ) / 2 - s ^ 2 * n)
  have hs4_pos : 0 < s ^ 4 := pow_pos hs_pos 4
  have hs_le_1 : s ≤ 1 := by linarith only [hs_le]
  have hs2_le_1 : s ^ 2 ≤ 1 := by nlinarith only [hs_pos, hs_le_1]
  have hs4_le_s : s ^ 4 ≤ s := by
    have h4 : s ^ 4 = s ^ 2 * s ^ 2 := by ring
    nlinarith only [hs_pos, hs_le_1, hs2_le_1, h4]
  have hU_card : (#A : ℝ) - 12 * s ^ 4 * n ≤ (#U : ℝ) := by
    have h1 : #(A \ U) + #U = #A := card_sdiff_add_card_eq_card hUA
    have h2 : (#(A \ U) : ℝ) + (#U : ℝ) = (#A : ℝ) := by exact_mod_cast h1
    linarith only [h2, hAU_card]
  have harc_lb : (#A : ℝ) ^ 2 / 2 - 27 * s ^ 4 * n ^ 2 ≤ (D.arcCountBetween A A : ℝ) := by
    have h1 : ∑ u ∈ U, ((#A : ℝ) / 2 - 21 * s ^ 4 * n) ≤ ∑ a ∈ A, (outDegreeIn D a A : ℝ) :=
      (sum_le_sum hU_out).trans (sum_le_sum_of_subset_of_nonneg hUA fun _ _ _ ↦ Nat.cast_nonneg _)
    have harc_eq : (D.arcCountBetween A A : ℝ) = ∑ a ∈ A, (outDegreeIn D a A : ℝ) := by
      exact_mod_cast arcCountBetween_eq_sum_outDegreeIn D A A
    rw [sum_const, nsmul_eq_mul] at h1
    have hfac2 : 0 ≤ (#A : ℝ) / 2 - 21 * s ^ 4 * n := by
      have : s ^ 4 * n ≤ s * n := mul_le_mul_of_nonneg_right hs4_le_s hn_pos.le
      linarith only [hA_large, this]
    have hmul : ((#A : ℝ) - 12 * s ^ 4 * n) * ((#A : ℝ) / 2 - 21 * s ^ 4 * n) ≤
        (#U : ℝ) * ((#A : ℝ) / 2 - 21 * s ^ 4 * n) :=
      mul_le_mul_of_nonneg_right hU_card hfac2
    have hexp : ((#A : ℝ) - 12 * s ^ 4 * n) * ((#A : ℝ) / 2 - 21 * s ^ 4 * n) =
        (#A : ℝ) ^ 2 / 2 - 27 * (s ^ 4 * n) * (#A : ℝ) + 252 * (s ^ 4 * n) ^ 2 := by ring
    have hprod : (s ^ 4 * n) * (#A : ℝ) ≤ s ^ 4 * n ^ 2 :=
      (mul_le_mul_of_nonneg_left hA_le_n (by positivity)).trans_eq (by ring)
    have hsq : 0 ≤ (s ^ 4 * n) ^ 2 := sq_nonneg _
    linarith only [h1, harc_eq, hmul, hexp, hprod, hsq]
  by_contra hgt
  push Not at hgt
  let P2 := U \ A₁
  let P3 := A \ (U ∪ A₁)
  have hd1 : Disjoint A₁ P2 := disjoint_sdiff
  have hd2 : Disjoint (A₁ ∪ P2) P3 := disjoint_left.mpr fun x hx1 hx3 ↦ by
    simp only [P2, P3, mem_union, mem_sdiff] at hx1 hx3
    tauto
  have hunion : A₁ ∪ P2 ∪ P3 = A := by
    ext x
    simp only [P2, P3, mem_union, mem_sdiff]
    refine ⟨?_, ?_⟩
    · rintro ((hx | hx) | hx)
      · exact (mem_filter.mp hx).1
      · exact hUA hx.1
      · exact hx.1
    · intro hxA
      by_cases h1 : x ∈ A₁
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : x ∈ U
        · exact Or.inl (Or.inr ⟨h2, h1⟩)
        · exact Or.inr ⟨hxA, fun h ↦ h.elim h2 h1⟩
  have hsplit : ∑ a ∈ A, (inDegreeIn D a A : ℝ) =
      ∑ a ∈ A₁, (inDegreeIn D a A : ℝ) + ∑ a ∈ P2, (inDegreeIn D a A : ℝ) +
      ∑ a ∈ P3, (inDegreeIn D a A : ℝ) := by
    rw [← hunion, sum_union hd2, sum_union hd1]
  have hx_sum : (#A₁ : ℝ) + (#P2 : ℝ) + (#P3 : ℝ) = (#A : ℝ) := by
    have hnat : #A₁ + #P2 + #P3 = #A := by
      rw [← card_union_of_disjoint hd1, ← card_union_of_disjoint hd2, hunion]
    exact_mod_cast hnat
  have hs1 : ∑ a ∈ A₁, (inDegreeIn D a A : ℝ) ≤ (#A₁ : ℝ) * ((#A : ℝ) / 2 - s ^ 2 * n) := by
    calc ∑ a ∈ A₁, (inDegreeIn D a A : ℝ)
        ≤ ∑ _a ∈ A₁, ((#A : ℝ) / 2 - s ^ 2 * n) :=
          sum_le_sum fun a ha ↦ (mem_filter.mp ha).2.le
      _ = (#A₁ : ℝ) * ((#A : ℝ) / 2 - s ^ 2 * n) := by rw [sum_const, nsmul_eq_mul]
  have hs2 : ∑ a ∈ P2, (inDegreeIn D a A : ℝ) ≤ (#P2 : ℝ) * ((#A : ℝ) / 2 + 21 * s ^ 4 * n) := by
    calc ∑ a ∈ P2, (inDegreeIn D a A : ℝ)
        ≤ ∑ _a ∈ P2, ((#A : ℝ) / 2 + 21 * s ^ 4 * n) :=
          sum_le_sum fun a ha ↦ hU_in a (mem_sdiff.mp ha).1
      _ = (#P2 : ℝ) * ((#A : ℝ) / 2 + 21 * s ^ 4 * n) := by rw [sum_const, nsmul_eq_mul]
  have hs3 : ∑ a ∈ P3, (inDegreeIn D a A : ℝ) ≤ (#P3 : ℝ) * (#A : ℝ) := by
    calc ∑ a ∈ P3, (inDegreeIn D a A : ℝ)
        ≤ ∑ _a ∈ P3, (#A : ℝ) := sum_le_sum fun a _ ↦ Nat.cast_le.mpr (inDegreeIn_le_card D a A)
      _ = (#P3 : ℝ) * (#A : ℝ) := by rw [sum_const, nsmul_eq_mul]
  have hP2_le : (#P2 : ℝ) ≤ n :=
    (Nat.cast_le (α := ℝ).mpr (card_le_card sdiff_subset)).trans
      ((Nat.cast_le (α := ℝ).mpr (card_le_card hUA)).trans hA_le_n)
  have hP3_le : (#P3 : ℝ) ≤ 12 * s ^ 4 * n := by
    have hsub : P3 ⊆ A \ U := sdiff_subset_sdiff subset_rfl subset_union_left
    exact (Nat.cast_le (α := ℝ).mpr (card_le_card hsub)).trans hAU_card
  have harc_in : (D.arcCountBetween A A : ℝ) = ∑ a ∈ A, (inDegreeIn D a A : ℝ) := by
    exact_mod_cast arcCountBetween_eq_sum_inDegreeIn D A A
  have hterm1 : 60 * s ^ 4 * n ^ 2 < (#A₁ : ℝ) * (s ^ 2 * n) := by
    have hm := mul_lt_mul_of_pos_right hgt (mul_pos (pow_pos hs_pos 2) hn_pos)
    have heq : (60 * s ^ 2 * n) * (s ^ 2 * n) = 60 * s ^ 4 * n ^ 2 := by ring
    linarith only [hm, heq]
  have hterm2 : (#P2 : ℝ) * (21 * s ^ 4 * n) ≤ 21 * s ^ 4 * n ^ 2 :=
    (mul_le_mul_of_nonneg_right hP2_le (by positivity)).trans_eq (by ring)
  have hA_half : (#A : ℝ) / 2 ≤ n / 2 := by linarith only [hA_le_n]
  have hterm3 : (#P3 : ℝ) * ((#A : ℝ) / 2) ≤ 6 * s ^ 4 * n ^ 2 :=
    (mul_le_mul hP3_le hA_half (by positivity) (by positivity)).trans_eq (by ring)
  have hsum_id : ((#A₁ : ℝ) + (#P2 : ℝ) + (#P3 : ℝ)) * ((#A : ℝ) / 2) = (#A : ℝ) ^ 2 / 2 := by
    rw [hx_sum]; ring
  have hs4n2_pos : 0 < s ^ 4 * n ^ 2 := mul_pos hs4_pos (sq_pos_of_pos hn_pos)
  linarith only [harc_lb, harc_in, hsplit, hs1, hs2, hs3,
    hsum_id, hterm1, hterm2, hterm3, hs4n2_pos]

/-- **Claim 2 of Lemma 4.3**: in an `n`-vertex oriented graph `D` with
`σ_{+-}(D) ≥ (3 / 4 - c₀ ε) n` and a 4-partition `(A, B, C, D_part)` satisfying the size and
cross-arc bounds of an `(ε, K)`-nice partition (without requiring `#A ≤ #C`), at most `(δ / 4) n`
vertices in `A` are `δ`-bad, `e(A, B) ≥ #A * #B - (δ / 4) n ^ 2`, and at most `(δ / 8) n`
vertices `b ∈ B` satisfy `d^-(b, A) < #A - δ n`. -/
theorem badVertices_in_A_and_arcCount_AB {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsOriented) {c₀ K ε : ℝ} (hc₀ : 0 ≤ c₀) (hK : 0 ≤ K)
    (hε0 : 0 < ε) (hε_small : ε ≤ (1 / (320000 * (c₀ + K + 1))) ^ 8)
    (hn_large : 100 / Real.sqrt (Real.sqrt (Real.sqrt ε)) ^ 4 + 10 ≤ (Fintype.card V : ℝ))
    (hore : (3 / 4 - c₀ * ε) * (Fintype.card V : ℝ) ≤ (oreSum D : ℝ))
    {A B C D_part : Finset V} (hP : IsPartition4 A B C D_part)
    (hAC_close : |((#A : ℝ) + (#C : ℝ)) - (Fintype.card V : ℝ) / 2| ≤ K * ε * (Fintype.card V : ℝ))
    (hB_close : |(#B : ℝ) - (Fintype.card V : ℝ) / 4| ≤ K * ε * (Fintype.card V : ℝ))
    (hD_close : |(#D_part : ℝ) - (Fintype.card V : ℝ) / 4| ≤ K * ε * (Fintype.card V : ℝ))
    (hAD_CD : (D.arcCountBetween (A ∪ D_part) (C ∪ D_part) : ℝ) ≤
      ε ^ 2 * (Fintype.card V : ℝ) ^ 2) :
    let δ : ℝ := 320 * Real.sqrt (Real.sqrt (Real.sqrt ε))
    let n : ℝ := (Fintype.card V : ℝ)
    (#(A.filter fun v ↦ IsBadVertex D δ A B C D_part v) : ℝ) ≤ (δ / 4) * n ∧
    (#A : ℝ) * (#B : ℝ) - (δ / 4) * n ^ 2 ≤ (D.arcCountBetween A B : ℝ) ∧
    (#(B.filter fun b ↦ (inDegreeIn D b A : ℝ) < (#A : ℝ) - δ * n) : ℝ) ≤ (δ / 8) * n := by
  let hp : ScaleHierarchy c₀ K ε := ⟨hc₀, hK, hε0, hε_small⟩
  let hS : NicePartSym D ε K A B C D_part :=
    ⟨hP, hAC_close, hB_close, hD_close, hAD_CD⟩
  have hsum_nat := hS.part.card_sum
  have hB_le_n : (#B : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_le.mpr (card_le_univ B)
  obtain ⟨hs_pos, hs_le, hs4_le, hs2_le, hε_le, hc₀_eps, hK_eps⟩ := scaleRoot_bounds hp
  have hs4_pos : 0 < scaleRoot ε ^ 4 := pow_pos hs_pos 4
  have hn_pos : 0 < (Fintype.card V : ℝ) := by
    change 100 / scaleRoot ε ^ 4 + 10 ≤ (Fintype.card V : ℝ) at hn_large
    have hdiv : 0 < 100 / scaleRoot ε ^ 4 := div_pos (by norm_num) hs4_pos
    linarith only [hn_large, hdiv]
  by_cases hA_small : (#A : ℝ) ≤ (320 * scaleRoot ε / 4) * (Fintype.card V : ℝ)
  · refine ⟨?_, ?_, ?_⟩
    · exact (Nat.cast_le.mpr (card_filter_le _ _)).trans hA_small
    · have harc0 : (0 : ℝ) ≤ (D.arcCountBetween A B : ℝ) := Nat.cast_nonneg _
      have hB0 : (0 : ℝ) ≤ (#B : ℝ) := Nat.cast_nonneg _
      have hprod : (#A : ℝ) * (#B : ℝ) ≤
          ((320 * scaleRoot ε / 4) * (Fintype.card V : ℝ)) * (Fintype.card V : ℝ) :=
        mul_le_mul hA_small hB_le_n hB0 (by positivity)
      have heq : ((320 * scaleRoot ε / 4) * (Fintype.card V : ℝ)) * (Fintype.card V : ℝ) =
          (320 * Real.sqrt (Real.sqrt (Real.sqrt ε)) / 4) * (Fintype.card V : ℝ) ^ 2 := by
        change ((320 * scaleRoot ε / 4) * (Fintype.card V : ℝ)) * (Fintype.card V : ℝ) =
          (320 * scaleRoot ε / 4) * (Fintype.card V : ℝ) ^ 2
        ring
      linarith only [hprod, heq, harc0]
    · have hemp : B.filter (fun b ↦
          (inDegreeIn D b A : ℝ) < (#A : ℝ) - (320 * scaleRoot ε) * (Fintype.card V : ℝ)) = ∅ := by
        ext b
        simp only [mem_filter, notMem_empty, iff_false, not_and, not_lt]
        intro _
        have : (0 : ℝ) ≤ (inDegreeIn D b A : ℝ) := Nat.cast_nonneg _
        have hpos_sn : 0 < scaleRoot ε * (Fintype.card V : ℝ) := mul_pos hs_pos hn_pos
        linarith only [hA_small, this, hpos_sn]
      change (#(B.filter fun b ↦
        (inDegreeIn D b A : ℝ) < (#A : ℝ) - (320 * scaleRoot ε) * (Fintype.card V : ℝ)) : ℝ) ≤
        (320 * scaleRoot ε / 8) * (Fintype.card V : ℝ)
      rw [hemp, card_empty, Nat.cast_zero]
      positivity
  push Not at hA_small
  obtain ⟨AL, CL, DL, _, _, _, hAL_card, hCL_card, hDL_card, h_out, h_in⟩ :=
    exists_exceptional_sets hε0 hn_pos hS
  have hAL_out : ∀ a ∈ A \ AL, (outDegreeIn D a (C ∪ D_part) : ℝ) < ε * (Fintype.card V : ℝ) :=
    fun a ha ↦ h_out a (mem_union_left _ ha)
  have hCL_in : ∀ c ∈ C \ CL, (inDegreeIn D c (A ∪ D_part) : ℝ) < ε * (Fintype.card V : ℝ) :=
    fun c hc ↦ h_in c (mem_union_left _ hc)
  have hDL_out : ∀ d ∈ D_part \ DL, (outDegreeIn D d (C ∪ D_part) : ℝ) < ε * (Fintype.card V : ℝ) :=
    fun d hd ↦ h_out d (mem_union_right _ hd)
  have hDL_in : ∀ d ∈ D_part \ DL, (inDegreeIn D d (A ∪ D_part) : ℝ) < ε * (Fintype.card V : ℝ) :=
    fun d hd ↦ h_in d (mem_union_right _ hd)
  have hD_diff_ne : (D_part \ DL).Nonempty := by
    rw [← card_pos]
    have hcard_r : (0 : ℝ) < (#(D_part \ DL) : ℝ) := by
      have hge := card_sdiff_real_ge DL D_part
      have hD_lb : (Fintype.card V : ℝ) / 4 - scaleRoot ε ^ 4 * (Fintype.card V : ℝ) ≤
          (#D_part : ℝ) := by
        have h1 := (abs_le.mp hS.card_D_close).1
        have h2 : K * ε * (Fintype.card V : ℝ) ≤ scaleRoot ε ^ 4 * (Fintype.card V : ℝ) :=
          mul_le_mul_of_nonneg_right hK_eps hn_pos.le
        linarith only [h1, h2]
      have hs4_small : scaleRoot ε ^ 4 ≤ 1 / 100 := by
        have h1 : scaleRoot ε ≤ 1 / 10 := by linarith only [hs_le]
        have h2 : scaleRoot ε ^ 2 ≤ 1 / 100 := by
          have hm := mul_le_mul h1 h1 hs_pos.le (by norm_num)
          linarith only [hm, show scaleRoot ε ^ 2 = scaleRoot ε * scaleRoot ε by ring]
        have hm2 := mul_le_mul h2 h2 (sq_nonneg _) (by norm_num)
        linarith only [hm2, show scaleRoot ε ^ 4 = scaleRoot ε ^ 2 * scaleRoot ε ^ 2 by ring]
      have hεn : ε * (Fintype.card V : ℝ) ≤ scaleRoot ε ^ 4 * (Fintype.card V : ℝ) :=
        mul_le_mul_of_nonneg_right hε_le hn_pos.le
      have h3s4 : 3 * (scaleRoot ε ^ 4 * (Fintype.card V : ℝ)) ≤ (Fintype.card V : ℝ) / 20 := by
        have := mul_le_mul_of_nonneg_right hs4_small hn_pos.le
        linarith only [this]
      linarith only [hge, hD_lb, hDL_card, hεn, h3s4, hn_pos]
    exact Nat.cast_pos (α := ℝ).mp hcard_r
  obtain ⟨dstar, hdstar⟩ := hD_diff_ne
  obtain ⟨hdstar_A, hdstar_C⟩ := outDegree_A_and_inDegree_C_of_mem_D_sdiff hD hp hn_large hore hS
    hDL_card hDL_out hDL_in hdstar
  have hD_rev : D.reverse.IsOriented := fun _ _ huv hvu ↦ hD hvu huv
  have hore_rev : (3 / 4 - c₀ * ε) * (Fintype.card V : ℝ) ≤ (oreSum D.reverse : ℝ) := by
    simpa using hore
  have hdstar_outB : (#C : ℝ) / 2 - 16 * scaleRoot ε ^ 4 * (Fintype.card V : ℝ) ≤
      (outDegreeIn D dstar B : ℝ) := by
    have h1 := inDegree_B_of_mem_D_sdiff hD_rev hp hn_large hore_rev hS.reverse_swapAC
      hCL_card (by simpa using hCL_in) (by simpa using hDL_out) hdstar (by simpa using hdstar_C)
    simpa using h1
  let U := outNeighborsIn D dstar A \ AL
  have hUA : U ⊆ A := sdiff_subset.trans (filter_subset _ _)
  have hAU_card : (#(A \ U) : ℝ) ≤ 12 * scaleRoot ε ^ 4 * (Fintype.card V : ℝ) := by
    have hsub : A \ U ⊆ (A \ outNeighborsIn D dstar A) ∪ AL := by
      intro x hx; simp only [U, mem_sdiff, mem_union] at hx ⊢; tauto
    have h1 : (#(A \ U) : ℝ) ≤ (#(A \ outNeighborsIn D dstar A) : ℝ) + (#AL : ℝ) :=
      (Nat.cast_le (α := ℝ).mpr (card_le_card hsub)).trans
        (by exact_mod_cast card_union_le _ _)
    have h2 : (#(A \ outNeighborsIn D dstar A) : ℝ) = (#A : ℝ) - (outDegreeIn D dstar A : ℝ) := by
      have hnat : #(A \ outNeighborsIn D dstar A) + outDegreeIn D dstar A = #A :=
        card_sdiff_add_card_eq_card (filter_subset _ _)
      have hreal : (#(A \ outNeighborsIn D dstar A) : ℝ) + (outDegreeIn D dstar A : ℝ) =
          (#A : ℝ) := by exact_mod_cast hnat
      linarith only [hreal]
    have hεn : ε * (Fintype.card V : ℝ) ≤ scaleRoot ε ^ 4 * (Fintype.card V : ℝ) :=
      mul_le_mul_of_nonneg_right hε_le hn_pos.le
    linarith only [h1, h2, hdstar_A, hAL_card, hεn]
  have hdstar_inAD : (inDegreeIn D dstar (A ∪ D_part) : ℝ) < ε * (Fintype.card V : ℝ) :=
    hDL_in dstar hdstar
  have hU_deg : ∀ a ∈ U,
      (#A : ℝ) / 2 - 21 * scaleRoot ε ^ 4 * (Fintype.card V : ℝ) ≤ (outDegreeIn D a A : ℝ) ∧
      (inDegreeIn D a A : ℝ) ≤ (#A : ℝ) / 2 + 21 * scaleRoot ε ^ 4 * (Fintype.card V : ℝ) :=
    fun a ha ↦ degreeIn_A_of_outNeighbor_dstar hD hp hn_large hore hS hAL_out
      hdstar_C hdstar_inAD hdstar_outB ha
  let A₁ := A.filter (fun a ↦
    (inDegreeIn D a A : ℝ) < (#A : ℝ) / 2 - scaleRoot ε ^ 2 * (Fintype.card V : ℝ))
  have hA₁_card : (#A₁ : ℝ) ≤ 60 * scaleRoot ε ^ 2 * (Fintype.card V : ℝ) :=
    card_small_inDegree_A_le hs_pos hs_le hn_pos hUA hAU_card (by linarith only [hA_small])
      (fun a ha ↦ (hU_deg a ha).1) (fun a ha ↦ (hU_deg a ha).2)
  have harc_DA : (#D_part : ℝ) * (#A : ℝ) - 13 * scaleRoot ε ^ 4 * (Fintype.card V : ℝ) ^ 2 ≤
      (D.arcCountBetween D_part A : ℝ) := by
    have h1 : ∀ d ∈ D_part \ DL,
        (#A : ℝ) - 11 * scaleRoot ε ^ 4 * (Fintype.card V : ℝ) ≤ (outDegreeIn D d A : ℝ) :=
      fun d hd ↦ (outDegree_A_and_inDegree_C_of_mem_D_sdiff hD hp hn_large hore hS
        hDL_card hDL_out hDL_in hd).1
    have hsum_le : ∑ d ∈ D_part \ DL, ((#A : ℝ) - 11 * scaleRoot ε ^ 4 * (Fintype.card V : ℝ)) ≤
        ∑ d ∈ D_part, (outDegreeIn D d A : ℝ) :=
      (sum_le_sum h1).trans
        (sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ ↦ Nat.cast_nonneg _)
    have harc_eq : (D.arcCountBetween D_part A : ℝ) = ∑ d ∈ D_part, (outDegreeIn D d A : ℝ) := by
      exact_mod_cast arcCountBetween_eq_sum_outDegreeIn D D_part A
    rw [sum_const, nsmul_eq_mul] at hsum_le
    have hD_le_n : (#D_part : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_le.mpr (card_le_univ D_part)
    have hs4_le_s : scaleRoot ε ^ 4 ≤ scaleRoot ε := hs4_le.trans hs2_le
    obtain ⟨s, hs_eq⟩ : ∃ s : ℝ, scaleRoot ε = s := ⟨_, rfl⟩
    obtain ⟨n, hn_eq⟩ : ∃ n : ℝ, (Fintype.card V : ℝ) = n := ⟨_, rfl⟩
    simp only [hs_eq, hn_eq] at hsum_le harc_eq hD_le_n hDL_card hε_le ⊢
    simp only [hs_eq, hn_eq] at hA_small hs4_le_s hs4_pos hn_pos
    have hεn : ε * n ≤ s ^ 4 * n := mul_le_mul_of_nonneg_right hε_le hn_pos.le
    have hDdiff_lb : (#D_part : ℝ) - 2 * s ^ 4 * n ≤ (#(D_part \ DL) : ℝ) := by
      have hge := card_sdiff_real_ge DL D_part
      linarith only [hge, hDL_card, hεn]
    have hfac2 : 0 ≤ (#A : ℝ) - 11 * s ^ 4 * n := by
      have : s ^ 4 * n ≤ s * n := mul_le_mul_of_nonneg_right hs4_le_s hn_pos.le
      linarith only [hA_small, this]
    have hmul : ((#D_part : ℝ) - 2 * s ^ 4 * n) * ((#A : ℝ) - 11 * s ^ 4 * n) ≤
        (#(D_part \ DL) : ℝ) * ((#A : ℝ) - 11 * s ^ 4 * n) :=
      mul_le_mul_of_nonneg_right hDdiff_lb hfac2
    have hexp : ((#D_part : ℝ) - 2 * s ^ 4 * n) * ((#A : ℝ) - 11 * s ^ 4 * n) =
        (#D_part : ℝ) * (#A : ℝ) - 11 * (s ^ 4 * n) * (#D_part : ℝ) -
          2 * (s ^ 4 * n) * (#A : ℝ) + 22 * (s ^ 4 * n) ^ 2 := by ring
    have hA_le_n : (#A : ℝ) ≤ n := by
      rw [← hn_eq]; exact Nat.cast_le.mpr (card_le_univ A)
    have ht1 : (s ^ 4 * n) * (#D_part : ℝ) ≤ s ^ 4 * n ^ 2 :=
      (mul_le_mul_of_nonneg_left hD_le_n (mul_nonneg hs4_pos.le hn_pos.le)).trans_eq (by ring)
    have ht2 : (s ^ 4 * n) * (#A : ℝ) ≤ s ^ 4 * n ^ 2 :=
      (mul_le_mul_of_nonneg_left hA_le_n (mul_nonneg hs4_pos.le hn_pos.le)).trans_eq (by ring)
    have hsq : 0 ≤ (s ^ 4 * n) ^ 2 := sq_nonneg _
    linarith only [hsum_le, harc_eq, hmul, hexp, ht1, ht2, hsq]
  let A₂ := A.filter (fun a ↦
    (inDegreeIn D a D_part : ℝ) ≤ (#D_part : ℝ) - scaleRoot ε ^ 2 * (Fintype.card V : ℝ))
  have hA₂_card : (#A₂ : ℝ) ≤ 13 * scaleRoot ε ^ 2 * (Fintype.card V : ℝ) := by
    have hs2_pos : 0 < scaleRoot ε ^ 2 := pow_pos hs_pos 2
    have hdisc := card_inDegreeIn_le_of_arcCountBetween_ge D D_part A hs2_pos hn_pos harc_DA
    have hdiv : 13 * scaleRoot ε ^ 4 / scaleRoot ε ^ 2 = 13 * scaleRoot ε ^ 2 := by
      have : scaleRoot ε ^ 4 = scaleRoot ε ^ 2 * scaleRoot ε ^ 2 := by ring
      rw [this]; field_simp [hs2_pos.ne']
    rwa [hdiv] at hdisc
  let GoodA := U \ (A₁ ∪ A₂)
  have hGoodA_sub : GoodA ⊆ A := sdiff_subset.trans hUA
  have hBadA_card : (#(A \ GoodA) : ℝ) ≤ 74 * scaleRoot ε ^ 2 * (Fintype.card V : ℝ) := by
    have hsub : A \ GoodA ⊆ (A \ U) ∪ A₁ ∪ A₂ := by
      intro x hx; simp only [GoodA, mem_sdiff, mem_union] at hx ⊢; tauto
    have h1 : (#(A \ GoodA) : ℝ) ≤ (#(A \ U) : ℝ) + (#A₁ : ℝ) + (#A₂ : ℝ) := by
      have hcard : #(A \ GoodA) ≤ #(A \ U) + #A₁ + #A₂ :=
        (card_le_card hsub).trans
          ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
      exact_mod_cast hcard
    have h12s4 : 12 * scaleRoot ε ^ 4 ≤ scaleRoot ε ^ 2 := by
      have hs2_small : 12 * scaleRoot ε ^ 2 ≤ 1 := by
        nlinarith only [hs_pos, hs_le]
      have hmul := mul_le_mul_of_nonneg_right hs2_small (sq_nonneg (scaleRoot ε))
      linarith only [hmul,
        show 12 * scaleRoot ε ^ 2 * scaleRoot ε ^ 2 = 12 * scaleRoot ε ^ 4 by ring]
    have hs4n : 12 * scaleRoot ε ^ 4 * (Fintype.card V : ℝ) ≤
        scaleRoot ε ^ 2 * (Fintype.card V : ℝ) :=
      mul_le_mul_of_nonneg_right h12s4 hn_pos.le
    linarith only [h1, hAU_card, hA₁_card, hA₂_card, hs4n]
  have hGoodA_spec : ∀ a ∈ GoodA,
      IsGoodVertex D (320 * scaleRoot ε) A B C D_part a ∧
      (#B : ℝ) - 2 * scaleRoot ε ^ 2 * (Fintype.card V : ℝ) ≤ (outDegreeIn D a B : ℝ) := by
    intro a ha
    have ha_parts := mem_sdiff.mp ha
    have haU : a ∈ U := ha_parts.1
    have ha12 : a ∉ A₁ ∪ A₂ := ha_parts.2
    have haA : a ∈ A := hUA haU
    have ha_outA_raw := (hU_deg a haU).1
    have hnot12 := not_or.mp (mem_union.not.mp ha12)
    have ha_inA : (#A : ℝ) / 2 - scaleRoot ε ^ 2 * (Fintype.card V : ℝ) ≤
        (inDegreeIn D a A : ℝ) := by
      have hnot : ¬ (inDegreeIn D a A : ℝ) <
          (#A : ℝ) / 2 - scaleRoot ε ^ 2 * (Fintype.card V : ℝ) :=
        fun hlt ↦ hnot12.1 (mem_filter.mpr ⟨haA, hlt⟩)
      linarith only [hnot]
    have ha_inD : (#D_part : ℝ) - scaleRoot ε ^ 2 * (Fintype.card V : ℝ) ≤
        (inDegreeIn D a D_part : ℝ) := by
      have hnot : ¬ (inDegreeIn D a D_part : ℝ) ≤
          (#D_part : ℝ) - scaleRoot ε ^ 2 * (Fintype.card V : ℝ) :=
        fun hle ↦ hnot12.2 (mem_filter.mpr ⟨haA, hle⟩)
      linarith only [hnot]
    have hda : D.Adj dstar a := (mem_outNeighborsIn_iff.mp (mem_sdiff.mp haU).1).2
    have hne_ad : a ≠ dstar := fun h ↦ hD.isLoopless a (h ▸ hda)
    have hore_ad : (oreSum D : ℝ) ≤ (D.outDegree a : ℝ) + (D.inDegree dstar : ℝ) := by
      exact_mod_cast oreSum_le hne_ad (hD.not_adj_symm hda)
    have ha_out : (D.outDegree a : ℝ) ≤
        (outDegreeIn D a A : ℝ) + (outDegreeIn D a B : ℝ) + (outDegreeIn D a (C ∪ D_part) : ℝ) := by
      have huniv : A ∪ B ∪ (C ∪ D_part) = univ := by
        rw [← hS.part.union_eq]; ext x; simp only [mem_union]; tauto
      have h1 : D.outDegree a = outDegreeIn D a (A ∪ B ∪ (C ∪ D_part)) := by
        rw [huniv, outDegreeIn_univ]
      have hd2 : Disjoint (A ∪ B) (C ∪ D_part) :=
        disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hS.part.disj_AC, hS.part.disj_AD⟩,
          disjoint_union_right.mpr ⟨hS.part.disj_BC, hS.part.disj_BD⟩⟩
      rw [h1, outDegreeIn_union_of_disjoint D a hd2,
        outDegreeIn_union_of_disjoint D a hS.part.disj_AB]
      push_cast; exact le_rfl
    have ha_outCD_raw := hAL_out a (mem_sdiff.mpr ⟨haA, (mem_sdiff.mp haU).2⟩)
    have hdstar_in : (D.inDegree dstar : ℝ) =
        (inDegreeIn D dstar B : ℝ) + (inDegreeIn D dstar C : ℝ) +
          (inDegreeIn D dstar (A ∪ D_part) : ℝ) := by
      exact_mod_cast inDegree_eq_part_sum D hS.part dstar
    have hdstar_inC : (inDegreeIn D dstar C : ℝ) ≤ (#C : ℝ) :=
      Nat.cast_le.mpr (inDegreeIn_le_card D dstar C)
    have ha_degA : (outDegreeIn D a A : ℝ) + (inDegreeIn D a A : ℝ) ≤ (#A : ℝ) := by
      exact_mod_cast outDegreeIn_add_inDegreeIn_le hD a A
    have hdstar_degB : (outDegreeIn D dstar B : ℝ) + (inDegreeIn D dstar B : ℝ) ≤ (#B : ℝ) := by
      exact_mod_cast outDegreeIn_add_inDegreeIn_le hD dstar B
    have hB_close := hS.card_B_close; have hD_close := hS.card_D_close
    have hs4_le_s : scaleRoot ε ^ 4 ≤ scaleRoot ε := hs4_le.trans hs2_le
    obtain ⟨s, hs_eq⟩ : ∃ s : ℝ, scaleRoot ε = s := ⟨_, rfl⟩
    obtain ⟨n, hn_eq⟩ : ∃ n : ℝ, (Fintype.card V : ℝ) = n := ⟨_, rfl⟩
    simp only [hs_eq, hn_eq] at hore hore_ad hc₀_eps hε_le hK_eps ha_outA_raw ha_inA ha_inD ⊢
    simp only [hs_eq, hn_eq] at ha_outCD_raw hdstar_outB hdstar_inAD hB_close hD_close
    simp only [hs_eq, hn_eq] at hs4_le hs2_le hs4_le_s hn_pos
    have hsum : (#A : ℝ) + (#B : ℝ) + (#C : ℝ) + (#D_part : ℝ) = n := by
      have h : ((#A + #B + #C + #D_part : ℕ) : ℝ) = n := hn_eq ▸ Nat.cast_inj.mpr hsum_nat
      push_cast at h; exact h
    obtain ⟨hB_ub, hD_lb⟩ := card_B_ub_and_D_lb hn_pos.le hK_eps hB_close hD_close
    have hεn : ε * n ≤ s ^ 4 * n := mul_le_mul_of_nonneg_right hε_le hn_pos.le
    have hc₀n : c₀ * ε * n ≤ s ^ 4 * n := mul_le_mul_of_nonneg_right hc₀_eps hn_pos.le
    have hmul_ore : (3 / 4 - c₀ * ε) * n = 3 * n / 4 - c₀ * ε * n := by ring
    have hs_nn : 0 ≤ s := hs_eq ▸ hs_pos.le
    have hs_le' : s ≤ 1 / 320000 := hs_eq ▸ hs_le
    have h21s4_s2 : 21 * s ^ 4 ≤ s ^ 2 := by
      have hs2_tiny : s ^ 2 ≤ 1 / 100 := by
        nlinarith only [hs_nn, hs_le']
      nlinarith only [hs2_tiny, sq_nonneg s]
    have h21s4_s2_n : 21 * s ^ 4 * n ≤ s ^ 2 * n :=
      mul_le_mul_of_nonneg_right h21s4_s2 hn_pos.le
    have ha_outB : (#B : ℝ) - 2 * s ^ 2 * n ≤ (outDegreeIn D a B : ℝ) := by
      linarith only [hore, hore_ad, hc₀n, hmul_ore, ha_out, ha_degA, ha_inA, ha_outCD_raw, hεn,
        hdstar_in, hdstar_degB, hdstar_outB, hdstar_inC, hdstar_inAD, hsum, hB_ub, hD_lb,
        h21s4_s2_n]
    refine ⟨⟨fun _ ↦ ?_,
      fun hb ↦ (disjoint_left.mp hS.part.disj_AB haA hb).elim,
      fun hc ↦ (disjoint_left.mp hS.part.disj_AC haA hc).elim,
      fun hd ↦ (disjoint_left.mp hS.part.disj_AD haA hd).elim⟩, ha_outB⟩
    simp only [hn_eq]
    have hs4n : s ^ 4 * n ≤ s * n := mul_le_mul_of_nonneg_right hs4_le_s hn_pos.le
    have hs2n : s ^ 2 * n ≤ s * n := mul_le_mul_of_nonneg_right hs2_le hn_pos.le
    have hs4n_nn : 0 ≤ s ^ 4 * n := by positivity
    have hs2n_nn : 0 ≤ s ^ 2 * n := by positivity
    have h21 : 21 * s ^ 4 * n = 21 * (s ^ 4 * n) := by ring
    have h2 : 2 * s ^ 2 * n = 2 * (s ^ 2 * n) := by ring
    have h320 : 320 * s * n = 320 * (s * n) := by ring
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      linarith only [ha_outA_raw, ha_inA, ha_outB, ha_inD,
        hs4n, hs2n, hs4n_nn, hs2n_nn, h21, h2, h320]
  have hbadA_le : (#(A.filter fun v ↦ IsBadVertex D (320 * scaleRoot ε) A B C D_part v) : ℝ) ≤
      (320 * scaleRoot ε / 4) * (Fintype.card V : ℝ) := by
    have hsub :
        A.filter (fun v ↦ IsBadVertex D (320 * scaleRoot ε) A B C D_part v) ⊆ A \ GoodA := by
      intro a ha
      simp only [mem_filter] at ha
      exact mem_sdiff.mpr ⟨ha.1, fun hg ↦ ha.2 (hGoodA_spec a hg).1⟩
    have h1 : (#(A.filter fun v ↦ IsBadVertex D (320 * scaleRoot ε) A B C D_part v) : ℝ) ≤
        (#(A \ GoodA) : ℝ) := Nat.cast_le (α := ℝ).mpr (card_le_card hsub)
    have hs2n : scaleRoot ε ^ 2 * (Fintype.card V : ℝ) ≤ scaleRoot ε * (Fintype.card V : ℝ) :=
      mul_le_mul_of_nonneg_right hs2_le hn_pos.le
    linarith only [h1, hBadA_card, hs2n]
  have harc_AB_s2 : (#A : ℝ) * (#B : ℝ) - 76 * scaleRoot ε ^ 2 * (Fintype.card V : ℝ) ^ 2 ≤
      (D.arcCountBetween A B : ℝ) := by
    have h1 : ∑ a ∈ GoodA, ((#B : ℝ) - 2 * scaleRoot ε ^ 2 * (Fintype.card V : ℝ)) ≤
        ∑ a ∈ A, (outDegreeIn D a B : ℝ) :=
      (sum_le_sum fun a ha ↦ (hGoodA_spec a ha).2).trans
        (sum_le_sum_of_subset_of_nonneg hGoodA_sub fun _ _ _ ↦ Nat.cast_nonneg _)
    have harc_eq : (D.arcCountBetween A B : ℝ) = ∑ a ∈ A, (outDegreeIn D a B : ℝ) := by
      exact_mod_cast arcCountBetween_eq_sum_outDegreeIn D A B
    rw [sum_const, nsmul_eq_mul] at h1
    have hA_le_n : (#A : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_le.mpr (card_le_univ A)
    have hA_nn : 0 ≤ (#A : ℝ) := Nat.cast_nonneg _
    have hB_nn : 0 ≤ (#B : ℝ) := Nat.cast_nonneg _
    have hB_close := hS.card_B_close
    have hGoodA_lb : (#A : ℝ) - 74 * scaleRoot ε ^ 2 * (Fintype.card V : ℝ) ≤ (#GoodA : ℝ) := by
      have hnat : #(A \ GoodA) + #GoodA = #A := card_sdiff_add_card_eq_card hGoodA_sub
      have hreal : (#(A \ GoodA) : ℝ) + (#GoodA : ℝ) = (#A : ℝ) := by exact_mod_cast hnat
      linarith only [hreal, hBadA_card]
    have hKεn : K * ε * (Fintype.card V : ℝ) ≤ scaleRoot ε ^ 4 * (Fintype.card V : ℝ) :=
      mul_le_mul_of_nonneg_right hK_eps hn_pos.le
    have hB_lb : (Fintype.card V : ℝ) / 4 - scaleRoot ε ^ 4 * (Fintype.card V : ℝ) ≤ (#B : ℝ) := by
      have h1' := (abs_le.mp hB_close).1
      linarith only [h1', hKεn]
    have hs4_le_s : scaleRoot ε ^ 4 ≤ scaleRoot ε := hs4_le.trans hs2_le
    have hs4n : scaleRoot ε ^ 4 * (Fintype.card V : ℝ) ≤ scaleRoot ε * (Fintype.card V : ℝ) :=
      mul_le_mul_of_nonneg_right hs4_le_s hn_pos.le
    have hs2n : scaleRoot ε ^ 2 * (Fintype.card V : ℝ) ≤ scaleRoot ε * (Fintype.card V : ℝ) :=
      mul_le_mul_of_nonneg_right hs2_le hn_pos.le
    have hsn : 320000 * scaleRoot ε * (Fintype.card V : ℝ) ≤ (Fintype.card V : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right hs_le hn_pos.le
      linarith only [hm]
    have hfac2 : 0 ≤ (#B : ℝ) - 2 * scaleRoot ε ^ 2 * (Fintype.card V : ℝ) := by
      linarith only [hB_lb, hs4n, hs2n, hsn]
    have hmul : ((#A : ℝ) - 74 * scaleRoot ε ^ 2 * (Fintype.card V : ℝ)) *
          ((#B : ℝ) - 2 * scaleRoot ε ^ 2 * (Fintype.card V : ℝ)) ≤
        (#GoodA : ℝ) * ((#B : ℝ) - 2 * scaleRoot ε ^ 2 * (Fintype.card V : ℝ)) :=
      mul_le_mul_of_nonneg_right hGoodA_lb hfac2
    obtain ⟨s, hs_eq⟩ : ∃ s : ℝ, scaleRoot ε = s := ⟨_, rfl⟩
    obtain ⟨n, hn_eq⟩ : ∃ n : ℝ, (Fintype.card V : ℝ) = n := ⟨_, rfl⟩
    simp only [hs_eq, hn_eq] at hmul h1 hA_le_n hB_le_n hn_pos ⊢
    have hexp : ((#A : ℝ) - 74 * s ^ 2 * n) * ((#B : ℝ) - 2 * s ^ 2 * n) =
        (#A : ℝ) * (#B : ℝ) - 2 * (s ^ 2 * n) * (#A : ℝ) -
          74 * (s ^ 2 * n) * (#B : ℝ) + 148 * (s ^ 2 * n) ^ 2 := by ring
    have ht1 : (s ^ 2 * n) * (#A : ℝ) ≤ s ^ 2 * n ^ 2 :=
      (mul_le_mul_of_nonneg_left hA_le_n (by positivity)).trans_eq (by ring)
    have ht2 : (s ^ 2 * n) * (#B : ℝ) ≤ s ^ 2 * n ^ 2 :=
      (mul_le_mul_of_nonneg_left hB_le_n (by positivity)).trans_eq (by ring)
    have hsq : 0 ≤ (s ^ 2 * n) ^ 2 := sq_nonneg _
    linarith only [h1, harc_eq, hmul, hexp, ht1, ht2, hsq]
  have harc_AB_δ : (#A : ℝ) * (#B : ℝ) - (320 * scaleRoot ε / 4) * (Fintype.card V : ℝ) ^ 2 ≤
      (D.arcCountBetween A B : ℝ) := by
    have hn2_nn : 0 ≤ (Fintype.card V : ℝ) ^ 2 := sq_nonneg _
    have hs2_n2 : scaleRoot ε ^ 2 * (Fintype.card V : ℝ) ^ 2 ≤
        scaleRoot ε * (Fintype.card V : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hs2_le hn2_nn
    have hs2_n2_nn : 0 ≤ scaleRoot ε ^ 2 * (Fintype.card V : ℝ) ^ 2 := by positivity
    have h76 : 76 * scaleRoot ε ^ 2 * (Fintype.card V : ℝ) ^ 2 =
        76 * (scaleRoot ε ^ 2 * (Fintype.card V : ℝ) ^ 2) := by ring
    linarith only [harc_AB_s2, hs2_n2, hs2_n2_nn, h76]
  have hB_inA : (#(B.filter fun b ↦
      (inDegreeIn D b A : ℝ) < (#A : ℝ) - (320 * scaleRoot ε) * (Fintype.card V : ℝ)) : ℝ) ≤
      (320 * scaleRoot ε / 8) * (Fintype.card V : ℝ) := by
    have hδ_pos : 0 < 320 * scaleRoot ε := by positivity
    have hdisc := card_inDegreeIn_le_of_arcCountBetween_ge D A B hδ_pos hn_pos harc_AB_s2
    have hsub : B.filter (fun b ↦
          (inDegreeIn D b A : ℝ) < (#A : ℝ) - (320 * scaleRoot ε) * (Fintype.card V : ℝ)) ⊆
        B.filter (fun b ↦
          (inDegreeIn D b A : ℝ) ≤ (#A : ℝ) - (320 * scaleRoot ε) * (Fintype.card V : ℝ)) := by
      intro b hb; simp only [mem_filter] at hb ⊢; exact ⟨hb.1, hb.2.le⟩
    have h1 : (#(B.filter fun b ↦
          (inDegreeIn D b A : ℝ) < (#A : ℝ) - (320 * scaleRoot ε) * (Fintype.card V : ℝ)) : ℝ) ≤
        (76 * scaleRoot ε ^ 2 / (320 * scaleRoot ε)) * (Fintype.card V : ℝ) :=
      (Nat.cast_le (α := ℝ).mpr (card_le_card hsub)).trans hdisc
    have hfrac : 76 * scaleRoot ε ^ 2 / (320 * scaleRoot ε) ≤ 320 * scaleRoot ε / 8 := by
      obtain ⟨s, hs_eq⟩ : ∃ s : ℝ, scaleRoot ε = s := ⟨_, rfl⟩
      simp only [hs_eq] at hδ_pos ⊢
      rw [div_le_div_iff₀ hδ_pos (by norm_num)]
      nlinarith only [sq_nonneg s]
    have hfrac_n := mul_le_mul_of_nonneg_right hfrac hn_pos.le
    linarith only [h1, hfrac_n]
  change (#(A.filter fun v ↦ IsBadVertex D (320 * scaleRoot ε) A B C D_part v) : ℝ) ≤
      (320 * scaleRoot ε / 4) * (Fintype.card V : ℝ) ∧
    (#A : ℝ) * (#B : ℝ) - (320 * scaleRoot ε / 4) * (Fintype.card V : ℝ) ^ 2 ≤
      (D.arcCountBetween A B : ℝ) ∧
    (#(B.filter fun b ↦
      (inDegreeIn D b A : ℝ) < (#A : ℝ) - (320 * scaleRoot ε) * (Fintype.card V : ℝ)) : ℝ) ≤
      (320 * scaleRoot ε / 8) * (Fintype.card V : ℝ)
  exact ⟨hbadA_le, harc_AB_δ, hB_inA⟩

/-- **Bad-vertex counting lemma with prescribed `δ` ceiling (Lemma 4.3)**:
for any `c₀ ≥ 0`, `K ≥ 0`, and `δ_max > 0`, sufficiently small `ε > 0` yields `δ` with
`ε ≤ δ ≤ δ_max` and `n₀ ≥ 10` such that every `n ≥ n₀`-vertex oriented graph `D` with
`σ_{+-}(D) ≥ (3 / 4 - c₀ ε) n` and every `(ε, K)`-nice partition `(A, B, C, D_part)` has at most
`δ * n` `δ`-bad vertices. -/
theorem exists_badVertices_bound_of_nicePartition_le {c₀ K δ_max : ℝ}
    (hc₀ : 0 ≤ c₀) (hK : 0 ≤ K) (hδ_max : 0 < δ_max) :
    ∃ ε₀ > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
      ∃ δ : ℝ, ε ≤ δ ∧ δ ≤ δ_max ∧
        ∃ n₀ : ℕ, 10 ≤ n₀ ∧
          ∀ {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V),
            D.IsOriented → n₀ ≤ Fintype.card V →
            (3 / 4 - c₀ * ε) * (Fintype.card V : ℝ) ≤ (oreSum D : ℝ) →
            ∀ {A B C D_part : Finset V},
              IsNicePartition D ε K A B C D_part →
              ∀ [DecidablePred fun v ↦ IsBadVertex D δ A B C D_part v],
                (#(univ.filter fun v ↦ IsBadVertex D δ A B C D_part v) : ℝ) ≤
                  δ * (Fintype.card V : ℝ) := by
  classical
  let d : ℝ := min δ_max (1 / 1000)
  have hd_pos : 0 < d := lt_min hδ_max (by norm_num)
  let ε₁ : ℝ := (1 / (320000 * (c₀ + K + 1))) ^ 8
  let ε₂ : ℝ := (d / 320) ^ 8
  refine ⟨min ε₁ ε₂, lt_min (by dsimp [ε₁]; positivity) (by dsimp [ε₂]; positivity),
    fun {ε} hε0 hεε₀ ↦ ?_⟩
  have hε_le1 : ε ≤ ε₁ := hεε₀.trans (min_le_left _ _)
  have hε_le2 : ε ≤ ε₂ := hεε₀.trans (min_le_right _ _)
  let hp : ScaleHierarchy c₀ K ε := ⟨hc₀, hK, hε0, hε_le1⟩
  obtain ⟨hs_pos, _, hs4_le, hs2_le, hε_le, _, _⟩ := scaleRoot_bounds hp
  have hε_le_δ : ε ≤ 320 * scaleRoot ε := by
    have : scaleRoot ε ^ 4 ≤ scaleRoot ε := hs4_le.trans hs2_le
    linarith only [hε_le, this, hs_pos]
  have hs_le_d : scaleRoot ε ≤ d / 320 := by
    have hpow : scaleRoot ε ^ 8 ≤ (d / 320) ^ 8 := by
      rw [scaleRoot_pow_eight hp]
      exact hε_le2
    exact (pow_le_pow_iff_left₀ hs_pos.le (by positivity) (by norm_num)).mp hpow
  have hδ_le_max : 320 * scaleRoot ε ≤ δ_max :=
    (by linarith only [hs_le_d] : 320 * scaleRoot ε ≤ d).trans (min_le_left _ _)
  refine ⟨320 * scaleRoot ε, hε_le_δ, hδ_le_max, Nat.ceil (100 / scaleRoot ε ^ 4) + 10, by omega,
    fun {V} _ _ D hD hn₀ hore {A B C D_part} hN instDec ↦ ?_⟩
  have hn_large : 100 / scaleRoot ε ^ 4 + 10 ≤ (Fintype.card V : ℝ) := by
    have h1 : 100 / scaleRoot ε ^ 4 ≤ (Nat.ceil (100 / scaleRoot ε ^ 4) : ℝ) := Nat.le_ceil _
    have h2 : ((Nat.ceil (100 / scaleRoot ε ^ 4) + 10 : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) :=
      Nat.cast_le.mpr hn₀
    push_cast at h2; linarith only [h1, h2]
  have hD_rev : D.reverse.IsOriented := fun _ _ huv hvu ↦ hD hvu huv
  have hore_rev : (3 / 4 - c₀ * ε) * (Fintype.card V : ℝ) ≤ (oreSum D.reverse : ℝ) := by
    simpa using hore
  have hS := NicePartSym.of_isNicePartition hN
  have hS_rev := hS.reverse_swapAC
  have hD_bad := card_badVertices_in_D_le hD hp hn_large hore hS
  obtain ⟨hA_bad, _, hB_inA⟩ := badVertices_in_A_and_arcCount_AB hD hc₀ hK hε0 hε_le1 hn_large hore
    hN.part hN.card_AC_close hN.card_B_close hN.card_D_close hN.arcCount_AD_CD_le
  obtain ⟨hC_bad_rev, _, hB_outC_rev⟩ := badVertices_in_A_and_arcCount_AB hD_rev hc₀ hK hε0 hε_le1
    hn_large hore_rev hS_rev.part hS_rev.card_AC_close hS_rev.card_B_close hS_rev.card_D_close
    hS_rev.arcCount_AD_CD_le
  have hC_bad : (#(C.filter fun v ↦ IsBadVertex D (320 * scaleRoot ε) A B C D_part v) : ℝ) ≤
      (320 * scaleRoot ε / 4) * (Fintype.card V : ℝ) := by
    have hC_eq : C.filter (fun v ↦ IsBadVertex D (320 * scaleRoot ε) A B C D_part v) =
        C.filter (fun v ↦ IsBadVertex D.reverse (320 * scaleRoot ε) C B A D_part v) := by
      ext v; simp [isBadVertex_reverse_swapAC]
    rw [hC_eq]
    exact hC_bad_rev
  have hB_outC : (#(B.filter fun b ↦
      (outDegreeIn D b C : ℝ) < (#C : ℝ) - (320 * scaleRoot ε) * (Fintype.card V : ℝ)) : ℝ) ≤
      (320 * scaleRoot ε / 8) * (Fintype.card V : ℝ) := by
    have hB_eq : B.filter (fun b ↦
          (outDegreeIn D b C : ℝ) < (#C : ℝ) - (320 * scaleRoot ε) * (Fintype.card V : ℝ)) =
        B.filter (fun b ↦
          (inDegreeIn D.reverse b C : ℝ) <
            (#C : ℝ) - (320 * scaleRoot ε) * (Fintype.card V : ℝ)) := by
      ext b; simp [inDegreeIn_reverse]
    rw [hB_eq]
    exact hB_outC_rev
  have hB_bad : (#(B.filter fun v ↦ IsBadVertex D (320 * scaleRoot ε) A B C D_part v) : ℝ) ≤
      (320 * scaleRoot ε / 4) * (Fintype.card V : ℝ) := by
    have hsub : B.filter (fun v ↦ IsBadVertex D (320 * scaleRoot ε) A B C D_part v) ⊆
        B.filter (fun b ↦
          (outDegreeIn D b C : ℝ) < (#C : ℝ) - (320 * scaleRoot ε) * (Fintype.card V : ℝ)) ∪
        B.filter (fun b ↦
          (inDegreeIn D b A : ℝ) < (#A : ℝ) - (320 * scaleRoot ε) * (Fintype.card V : ℝ)) := by
      intro b hb
      simp only [mem_filter, mem_union] at hb ⊢
      by_contra hboth
      push Not at hboth
      apply hb.2
      refine ⟨fun ha ↦ (disjoint_left.mp hN.part.disj_AB ha hb.1).elim,
        fun _ ↦ ⟨hboth.1 hb.1, hboth.2 hb.1⟩,
        fun hc ↦ (disjoint_left.mp hN.part.disj_BC hb.1 hc).elim,
        fun hd ↦ (disjoint_left.mp hN.part.disj_BD hb.1 hd).elim⟩
    have h1 : (#(B.filter fun v ↦ IsBadVertex D (320 * scaleRoot ε) A B C D_part v) : ℝ) ≤
        (#(B.filter fun b ↦
          (outDegreeIn D b C : ℝ) < (#C : ℝ) - (320 * scaleRoot ε) * (Fintype.card V : ℝ)) : ℝ) +
        (#(B.filter fun b ↦
          (inDegreeIn D b A : ℝ) < (#A : ℝ) - (320 * scaleRoot ε) * (Fintype.card V : ℝ)) : ℝ) :=
      (Nat.cast_le (α := ℝ).mpr (card_le_card hsub)).trans
        (by exact_mod_cast card_union_le _ _)
    change (#(B.filter fun b ↦
      (inDegreeIn D b A : ℝ) < (#A : ℝ) - (320 * scaleRoot ε) * (Fintype.card V : ℝ)) : ℝ) ≤
      (320 * scaleRoot ε / 8) * (Fintype.card V : ℝ) at hB_inA
    linarith only [h1, hB_outC, hB_inA]
  let Bad := fun v ↦ IsBadVertex D (320 * scaleRoot ε) A B C D_part v
  have huniv_eq : @Finset.filter _ Bad instDec univ =
      A.filter Bad ∪ B.filter Bad ∪ C.filter Bad ∪ D_part.filter Bad := by
    rw [← hN.part.union_eq]
    ext v; simp only [mem_filter, mem_union]; tauto
  have h1 : #(A.filter Bad ∪ B.filter Bad ∪ C.filter Bad ∪ D_part.filter Bad) ≤
      #(A.filter Bad ∪ B.filter Bad ∪ C.filter Bad) + #(D_part.filter Bad) :=
    card_union_le _ _
  have h2 : #(A.filter Bad ∪ B.filter Bad ∪ C.filter Bad) ≤
      #(A.filter Bad ∪ B.filter Bad) + #(C.filter Bad) :=
    card_union_le _ _
  have h3 : #(A.filter Bad ∪ B.filter Bad) ≤ #(A.filter Bad) + #(B.filter Bad) :=
    card_union_le _ _
  have hnat_tot : #(@Finset.filter _ Bad instDec univ) ≤
      #(A.filter Bad) + #(B.filter Bad) + #(C.filter Bad) + #(D_part.filter Bad) := by
    rw [huniv_eq]; omega
  have htot : (#(@Finset.filter _ Bad instDec univ) : ℝ) ≤
      (#(A.filter Bad) : ℝ) + (#(B.filter Bad) : ℝ) +
      (#(C.filter Bad) : ℝ) + (#(D_part.filter Bad) : ℝ) := by exact_mod_cast hnat_tot
  have hA_bad' : (#(A.filter Bad) : ℝ) ≤ (320 * scaleRoot ε / 4) * (Fintype.card V : ℝ) := by
    convert hA_bad <;> rfl
  have hB_bad' : (#(B.filter Bad) : ℝ) ≤ (320 * scaleRoot ε / 4) * (Fintype.card V : ℝ) := by
    convert hB_bad
  have hC_bad' : (#(C.filter Bad) : ℝ) ≤ (320 * scaleRoot ε / 4) * (Fintype.card V : ℝ) := by
    convert hC_bad
  have hD_bad' : (#(D_part.filter Bad) : ℝ) ≤ (320 * scaleRoot ε / 4) * (Fintype.card V : ℝ) := by
    convert hD_bad
  change (#(@Finset.filter _ Bad instDec univ) : ℝ) ≤ 320 * scaleRoot ε * (Fintype.card V : ℝ)
  linarith only [htot, hA_bad', hB_bad', hC_bad', hD_bad']

/-- **Bad-vertex counting lemma (Lemma 4.3)**:
for any `c₀ ≥ 0`, `K ≥ 0`, and sufficiently small `ε > 0`, there exist `δ` with `ε ≤ δ ≤ 1 / 1000`
and `n₀ ≥ 10` such that for every `n ≥ n₀`-vertex oriented graph `D` with
`σ_{+-}(D) ≥ (3 / 4 - c₀ ε) n` and every `(ε, K)`-nice partition `(A, B, C, D_part)`, at most
`δ * n` vertices of `V(D)` are `δ`-bad. -/
theorem exists_badVertices_bound_of_nicePartition {c₀ K : ℝ} (hc₀ : 0 ≤ c₀) (hK : 0 ≤ K) :
    ∃ ε₀ > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
      ∃ δ : ℝ, ε ≤ δ ∧ δ ≤ 1 / 1000 ∧
        ∃ n₀ : ℕ, 10 ≤ n₀ ∧
          ∀ {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V),
            D.IsOriented → n₀ ≤ Fintype.card V →
            (3 / 4 - c₀ * ε) * (Fintype.card V : ℝ) ≤ (oreSum D : ℝ) →
            ∀ {A B C D_part : Finset V},
              IsNicePartition D ε K A B C D_part →
              ∀ [DecidablePred fun v ↦ IsBadVertex D δ A B C D_part v],
                (#(univ.filter fun v ↦ IsBadVertex D δ A B C D_part v) : ℝ) ≤
                  δ * (Fintype.card V : ℝ) :=
  exists_badVertices_bound_of_nicePartition_le hc₀ hK (by norm_num : (0 : ℝ) < 1 / 1000)

end ABadAndMain

end Papers.arxiv_2511_11302
