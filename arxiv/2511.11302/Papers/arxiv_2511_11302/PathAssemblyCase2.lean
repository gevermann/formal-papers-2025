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

public import Papers.arxiv_2511_11302.PathAssemblyHelpers
public import Papers.arxiv_2511_11302.PathAssemblyPC

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2511_11302.Defs
import Papers.arxiv_2511_11302.PathAssemblyCase1

/-!
# Construction of `P_A` in the Large-`A` Regime (Lemma 4.6, Case 2)

Formalizes Case 2 (`n / 50 < |A₀|`) of Lemma 4.6 of *Ore-type condition for
antidirected Hamilton cycles in oriented graphs* (`arXiv:2511.11302`):

1. **`exists_path_PA_case2`**: partitions `ℬ_A` into `(ℬ₁, ℬ₂, ℬ₃)` covering `ℬ₁` via `(D, A)`,
   `ℬ₃` via `(A, B)`, and `ℬ₂` via `(A, D)`, connects `P₁`, `P*`, `L`, `Q₂`, `Q₃`, and `P₂` first,
   splits the uncovered portion of `A` evenly between `P_AD` and `P_AB`, and assembles an
   even-length alternating path `P_A` in `D.reverse` whose endpoints in `D_clean` are sinks in `D`.

## Main declarations

- `Papers.arxiv_2511_11302.exists_path_PA_case2`

## Source correspondence

- `arXiv:2511.11302`
  `Ore-type_condition_for_antidirected_Hamilton_cycles_in_oriented_graphs.tex`:
  - Section 4 (Lemma 4.6, Case 2, lines 810–822): `exists_path_PA_case2`.

## Formalization Notes

None.
-/

public section

open Finset Function

namespace Papers.arxiv_2511_11302

section Case2Helpers

variable {V : Type*} [DecidableEq V]

private lemma nonempty_sdiff_of_inter_lt {S Y U : Finset V}
    (hSY : S ⊆ Y) (hcard : #(U ∩ Y) < #S) : (S \ U).Nonempty := by
  rw [← card_pos]
  have hsdiff : S \ U = S \ (U ∩ Y) := by
    ext z; simp only [mem_sdiff, mem_inter]
    exact ⟨fun ⟨hS, hU⟩ ↦ ⟨hS, fun ⟨hu, _⟩ ↦ hU hu⟩,
      fun ⟨hS, hUY⟩ ↦ ⟨hS, fun hu ↦ hUY ⟨hu, hSY hS⟩⟩⟩
  rw [hsdiff]
  have h1 := card_le_card_sdiff_add_card (s := S) (t := U ∩ Y)
  omega

private lemma nonempty_sdiff_of_lt_card {S U : Finset V} (hcard : #U < #S) : (S \ U).Nonempty := by
  rw [← card_pos]
  have h1 := card_le_card_sdiff_add_card (s := S) (t := U)
  omega

private lemma commonIn_AB [Fintype V] {D : Digraph V} {c₀ K ε δ₁ : ℝ}
    {A₀ B₀ C₀ D₀ A B C D_clean ℬ_A ℬ_C VP : Finset V}
    (ctx : CleanedPartition D c₀ K ε δ₁ A₀ B₀ C₀ D₀ A B C D_clean ℬ_A ℬ_C VP)
    {b₁ b₂ : V} (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B) :
    (#A : ℝ) - 4 * δ₁ * (Fintype.card V : ℝ) ≤
      (#(inNeighborsIn D b₁ A ∩ inNeighborsIn D b₂ A) : ℝ) := by
  have hb₁_good := ctx.hgood_clean b₁ (mem_union_left _ (mem_union_left _ (mem_union_right _ hb₁)))
  have hb₂_good := ctx.hgood_clean b₂ (mem_union_left _ (mem_union_left _ (mem_union_right _ hb₂)))
  have hb₁_B₀ : b₁ ∈ B₀ := ctx.mem_B₀ hb₁
  have hb₂_B₀ : b₂ ∈ B₀ := ctx.mem_B₀ hb₂
  have h1 : (#A₀ : ℝ) - δ₁ * (Fintype.card V : ℝ) ≤ (inDegreeIn D b₁ A₀ : ℝ) :=
    (hb₁_good.2.1 hb₁_B₀).2
  have h2 : (#A₀ : ℝ) - δ₁ * (Fintype.card V : ℝ) ≤ (inDegreeIn D b₂ A₀ : ℝ) :=
    (hb₂_good.2.1 hb₂_B₀).2
  have hs1 := ctx.inDegreeIn_A₀_le b₁
  have hs2 := ctx.inDegreeIn_A₀_le b₂
  have hA_le := ctx.card_A_le
  have hint : (inDegreeIn D b₁ A : ℝ) + (inDegreeIn D b₂ A : ℝ) ≤
      (#(inNeighborsIn D b₁ A ∩ inNeighborsIn D b₂ A) : ℝ) + (#A : ℝ) := by
    exact_mod_cast card_commonInNeighbors_ge D A b₁ b₂
  linarith

private lemma case2_context_bounds [Fintype V] {D : Digraph V} {c₀ K ε δ₁ : ℝ}
    {A₀ B₀ C₀ D₀ A B C D_clean ℬ_A ℬ_C VP : Finset V}
    (ctx : CleanedPartition D c₀ K ε δ₁ A₀ B₀ C₀ D₀ A B C D_clean ℬ_A ℬ_C VP)
    (hA₀_large : (Fintype.card V : ℝ) / 50 < (#A₀ : ℝ)) :
    let n : ℝ := (Fintype.card V : ℝ)
    0 < n ∧ (200000 : ℝ) ≤ n ∧
    (#(ℬ_A ∪ ℬ_C) : ℝ) ≤ (1 / 10000) * n ∧
    (#ℬ_A : ℝ) ≤ (1 / 10000) * n ∧
    (#ℬ_C : ℝ) ≤ (1 / 10000) * n ∧
    n / 50 - (1 / 10000) * n < (#A : ℝ) ∧
    (#A : ℝ) ≤ 51 * n / 200 ∧
    n / 5 ≤ (#B : ℝ) ∧ n / 5 ≤ (#C : ℝ) ∧ n / 5 ≤ (#D_clean : ℝ) ∧
    4 * δ₁ * n ≤ (4 / 10000) * n := by
  intro n
  have hn_eq : (Fintype.card V : ℝ) = n := rfl
  have hn_pos : 0 < n := Nat.cast_pos.mpr (by have := ctx.hn_big; omega)
  have hn_200k : (200000 : ℝ) ≤ n := Nat.cast_le.mpr ctx.hn_big
  have hℬ_le_n : (#(ℬ_A ∪ ℬ_C) : ℝ) ≤ (1 / 10000) * n := by
    have h := ctx.hℬ_card; rw [hn_eq] at h
    exact h.trans (mul_le_mul_of_nonneg_right ctx.hδ₁_le hn_pos.le)
  have hℬA_le : (#ℬ_A : ℝ) ≤ (1 / 10000) * n :=
    (Nat.cast_le.mpr (card_le_card subset_union_left)).trans hℬ_le_n
  have hℬC_le : (#ℬ_C : ℝ) ≤ (1 / 10000) * n :=
    (Nat.cast_le.mpr (card_le_card subset_union_right)).trans hℬ_le_n
  have hA_lb : n / 50 - (1 / 10000) * n < (#A : ℝ) := by
    have h1 := ctx.card_A₀_le
    have hδ : δ₁ * n ≤ (1 / 10000) * n := mul_le_mul_of_nonneg_right ctx.hδ₁_le hn_pos.le
    rw [hn_eq] at hA₀_large h1; linarith
  have hA_ub : (#A : ℝ) ≤ 51 * n / 200 := by
    have hAC_ub := (abs_le.mp ctx.hN.card_AC_close).2
    rw [hn_eq] at hAC_ub
    have hAC' : (#A₀ : ℝ) ≤ (#C₀ : ℝ) := Nat.cast_le.mpr ctx.hN.card_A_le_C
    have hA_le := ctx.card_A_le
    have hK : K * ε * n ≤ (1 / 100) * n := mul_le_mul_of_nonneg_right ctx.hKε hn_pos.le
    linarith
  have hδ4 : 4 * δ₁ * n ≤ (4 / 10000) * n := by
    have := mul_le_mul_of_nonneg_right ctx.hδ₁_le hn_pos.le; linarith
  exact ⟨hn_pos, hn_200k, hℬ_le_n, hℬA_le, hℬC_le, hA_lb, hA_ub,
    ctx.card_B_bounds.1, ctx.card_C_lb, ctx.card_D_lb, hδ4⟩

private lemma pick_commonOut_avoid [Fintype V] {D : Digraph V} {c₀ K ε δ₁ : ℝ}
    {A₀ B₀ C₀ D₀ A B C D_clean ℬ_A ℬ_C VP : Finset V}
    (ctx : CleanedPartition D c₀ K ε δ₁ A₀ B₀ C₀ D₀ A B C D_clean ℬ_A ℬ_C VP)
    {d₁ d₂ : V} (hd₁ : d₁ ∈ D_clean) (hd₂ : d₂ ∈ D_clean)
    {U : Finset V} (hU : (#U : ℝ) < (#A : ℝ) - 4 * δ₁ * (Fintype.card V : ℝ)) :
    ∃ a ∈ outNeighborsIn D d₁ A ∩ outNeighborsIn D d₂ A, a ∉ U := by
  have hc := ctx.commonOut_DA hd₁ hd₂
  have hpos : #U < #(outNeighborsIn D d₁ A ∩ outNeighborsIn D d₂ A) :=
    Nat.cast_lt (α := ℝ).mp (hU.trans_le hc)
  obtain ⟨a, ha⟩ := nonempty_sdiff_of_lt_card hpos
  rw [mem_sdiff] at ha
  exact ⟨a, ha.1, ha.2⟩

private lemma join_even_rev_and_dual_even_via {D : Digraph V} {k₁ k₂ : ℕ}
    (hk₁ : Even k₁) (hk₂ : Even k₂)
    {P₁ : Fin (k₁ + 1) → V} {P₂ : Fin (k₂ + 1) → V}
    (hP₁ : IsAltPath D.reverse k₁ P₁) (hP₂ : IsAltPath D k₂ P₂)
    (hdisj : Disjoint (univ.image P₁) (univ.image P₂))
    {w₁ w₂ : V} (hw₁₂ : w₁ ≠ w₂)
    (hw₁_P₁ : w₁ ∉ univ.image P₁) (hw₁_P₂ : w₁ ∉ univ.image P₂)
    (hw₂_P₁ : w₂ ∉ univ.image P₁) (hw₂_P₂ : w₂ ∉ univ.image P₂)
    (hadj₁ : D.Adj w₁ (P₁ (Fin.last k₁))) (hadj₂ : D.Adj w₁ w₂) (hadj₃ : D.Adj (P₂ 0) w₂) :
    let M := joinAltPaths (appendVertex (appendVertex P₁ w₁) w₂) P₂
    Odd ((k₁ + 1 + 1) + k₂ + 1) ∧
    IsAltPath D.reverse ((k₁ + 1 + 1) + k₂ + 1) M ∧
    M 0 = P₁ 0 ∧
    M (Fin.last ((k₁ + 1 + 1) + k₂ + 1)) = P₂ (Fin.last k₂) ∧
    univ.image M = insert w₂ (insert w₁ (univ.image P₁)) ∪ univ.image P₂ := by
  intro M
  have h1 : IsAltPath D.reverse (k₁ + 1) (appendVertex P₁ w₁) :=
    hP₁.append_out_of_even hk₁
      (fun j hj ↦ hw₁_P₁ (hj ▸ mem_image_of_mem P₁ (mem_univ j))) hadj₁
  have h2 : IsAltPath D.reverse (k₁ + 1 + 1) (appendVertex (appendVertex P₁ w₁) w₂) :=
    h1.append_in_of_odd hk₁.add_one
      (fun j hj ↦ by
        have hm : appendVertex P₁ w₁ j ∈ univ.image (appendVertex P₁ w₁) :=
          mem_image_of_mem _ (mem_univ j)
        rw [image_appendVertex, mem_insert] at hm
        rcases hm with hmw | hm'
        · exact hw₁₂ (hmw.symm.trans hj)
        · exact hw₂_P₁ (hj ▸ hm'))
      (by simpa [Digraph.reverse_adj] using hadj₂)
  have hdisj_app :
      Disjoint (univ.image (appendVertex (appendVertex P₁ w₁) w₂)) (univ.image P₂) := by
    rw [image_appendVertex, image_appendVertex, disjoint_insert_left, disjoint_insert_left]
    exact ⟨hw₂_P₂, hw₁_P₂, hdisj⟩
  have hM : IsAltPath D.reverse ((k₁ + 1 + 1) + k₂ + 1) M :=
    h2.join_even_with_dual hk₁.add_one.add_one hP₂ hdisj_app (by simpa using hadj₃)
  have hodd : Odd ((k₁ + 1 + 1) + k₂ + 1) := by
    obtain ⟨a, ha⟩ := hk₁
    obtain ⟨b, hb⟩ := hk₂
    refine ⟨a + b + 1, by omega⟩
  refine ⟨hodd, hM, by simp [M], ?_, ?_⟩
  · simp [M]
  · rw [show M = joinAltPaths (appendVertex (appendVertex P₁ w₁) w₂) P₂ from rfl,
      image_joinAltPaths, image_appendVertex, image_appendVertex]

private lemma card_insert_inter_le {a : V} {U Y : Finset V} :
    #(insert a U ∩ Y) ≤ #(U ∩ Y) + 1 := by
  have hsub : insert a U ∩ Y ⊆ insert a (U ∩ Y) := fun x hx ↦ by
    rw [mem_inter, mem_insert] at hx
    rcases hx.1 with rfl | hxU
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_inter.mpr ⟨hxU, hx.2⟩)
  exact (card_le_card hsub).trans (card_insert_le a (U ∩ Y))

private lemma case2_nat_card_combine {p1 p2 l q2 q3 br b1 b2 b3 ba u : ℕ}
    (hp1 : p1 ≤ 10) (hp2 : p2 ≤ 10) (hl : l ≤ 4 * b1 + 3)
    (hq2 : q2 ≤ 4 * b2 + 3) (hq3 : q3 ≤ 4 * b3 + 3) (hbr : br ≤ 4)
    (hb : b1 + b2 + b3 = ba) (hu : u ≤ p1 + p2 + l + q2 + q3 + br) :
    u ≤ 4 * ba + 33 := by
  omega

end Case2Helpers

section Case2LargeA

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma case2_build_M2a_Q23 {D : Digraph V} {c₀ K ε δ₁ : ℝ}
    {A₀ B₀ C₀ D₀ A B C D_clean ℬ_A ℬ_C VP : Finset V}
    (ctx : CleanedPartition D c₀ K ε δ₁ A₀ B₀ C₀ D₀ A B C D_clean ℬ_A ℬ_C VP)
    (hA₀_large : (Fintype.card V : ℝ) / 50 < (#A₀ : ℝ))
    {k₁ k₂ k_star k_C : ℕ}
    {P₁ : Fin (k₁ + 1) → V} {P₂ : Fin (k₂ + 1) → V}
    {Pstar : Fin (k_star + 1) → V} {P_C : Fin (k_C + 1) → V}
    (hP₁ : IsAltPath D k₁ P₁ ∧ Odd k₁ ∧ 1 ≤ k₁ ∧ k₁ + 1 ≤ 10 ∧
      P₁ 0 ∈ D_clean ∧ P₁ (Fin.last k₁) ∈ D_clean)
    (hP₂ : IsAltPath D k₂ P₂ ∧ Odd k₂ ∧ 1 ≤ k₂ ∧ k₂ + 1 ≤ 10 ∧
      P₂ 0 ∈ D_clean ∧ P₂ (Fin.last k₂) ∈ D_clean)
    (hPstar : IsAltPath D k_star Pstar ∧ Even k_star ∧ 2 ≤ k_star ∧
      Pstar 0 ∈ D_clean ∧ Pstar (Fin.last k_star) ∈ D_clean)
    (hPstar_BD : univ.image Pstar ⊆ B ∪ D_clean)
    (hVP_eq : VP = univ.image P₁ ∪ univ.image P₂ ∪ univ.image Pstar)
    (hP_disj12 : Disjoint (univ.image P₁) (univ.image P₂))
    (hP_disj1s : Disjoint (univ.image P₁) (univ.image Pstar))
    (hP_disj2s : Disjoint (univ.image P₂) (univ.image Pstar))
    (hPC : IsAltPath D.reverse k_C P_C ∧ Even k_C ∧ 2 ≤ k_C ∧ k_C ≤ 4 * #ℬ_C + 14 ∧
      Disjoint (univ.image P_C) (VP ∪ ℬ_A ∪ A)) :
    ∃ (k_M2a k_Q23 : ℕ)
      (M₂_a : Fin (k_M2a + 1) → V)
      (M_Q23 : Fin (k_Q23 + 1) → V)
      (Used₅ : Finset V),
      Even k_M2a ∧ 2 ≤ k_M2a ∧ IsAltPath D.reverse k_M2a M₂_a ∧
        M₂_a 0 = P₁ (Fin.last k₁) ∧ M₂_a (Fin.last k_M2a) ∈ A ∧
      Odd k_Q23 ∧ 1 ≤ k_Q23 ∧ IsAltPath D.reverse k_Q23 M_Q23 ∧
        M_Q23 0 ∈ A ∧ M_Q23 (Fin.last k_Q23) ∈ A ∧
      Used₅ = univ.image P_C ∪ univ.image M₂_a ∪ univ.image M_Q23 ∪ univ.image P₂ ∧
      VP ∪ ℬ_A ⊆ univ.image M₂_a ∪ univ.image M_Q23 ∪ univ.image P₂ ∧
      Disjoint (univ.image M₂_a) (univ.image M_Q23) ∧
      Disjoint (univ.image M₂_a) (univ.image P₂ ∪ univ.image P_C) ∧
      Disjoint (univ.image M_Q23) (univ.image P₂ ∪ univ.image P_C) ∧
      Used₅ ⊆ VP ∪ univ.image P_C ∪ A ∪ B ∪ D_clean ∪ ℬ_A ∧
      (#Used₅ : ℝ) ≤ (Fintype.card V : ℝ) / 230 + (4 / 10000) * (Fintype.card V : ℝ) + 29 ∧
      #(Used₅ ∩ A) ≤ 4 * #ℬ_A + 33 := by
  classical
  let n : ℝ := (Fintype.card V : ℝ)
  have hn_eq : (Fintype.card V : ℝ) = n := rfl
  obtain ⟨hn_pos, hn_200k, hℬ_le_n, hℬA_le, hℬC_le, hA_lb, hA_ub,
    hB_lb, hC_lb, hD_lb, hδ4⟩ := case2_context_bounds ctx hA₀_large
  obtain ⟨hAB, hAC, hAD, hBC, hBD, hCD⟩ := ctx.part_clean
  have hℬ_disj_clean := ctx.disj_ℬ_clean
  -- Partition ℬ_A into (ℬ₁, ℬ₂, ℬ₃)
  let ℬ₁ := ℬ_A.filter (fun v ↦ n / 50 < (inDegreeIn D v D₀ : ℝ))
  let ℬ₃ := (ℬ_A \ ℬ₁).filter (fun v ↦ n / 50 < (inDegreeIn D v A₀ : ℝ))
  let ℬ₂ := (ℬ_A \ ℬ₁) \ ℬ₃
  have hℬ₁_sub : ℬ₁ ⊆ ℬ_A := filter_subset _ _
  have hℬ₃_sub : ℬ₃ ⊆ ℬ_A := (filter_subset _ _).trans sdiff_subset
  have hℬ₂_sub : ℬ₂ ⊆ ℬ_A := sdiff_subset.trans sdiff_subset
  have hℬ_union : ℬ₁ ∪ ℬ₂ ∪ ℬ₃ = ℬ_A := by
    ext v; simp only [ℬ₁, ℬ₂, ℬ₃, mem_union, mem_sdiff, mem_filter]; tauto
  have hℬ₁₂ : Disjoint ℬ₁ ℬ₂ :=
    disjoint_left.mpr fun v h1 h2 ↦ (mem_sdiff.mp (mem_sdiff.mp h2).1).2 h1
  have hℬ₁₃ : Disjoint ℬ₁ ℬ₃ :=
    disjoint_left.mpr fun v h1 h3 ↦ (mem_sdiff.mp (mem_filter.mp h3).1).2 h1
  have hℬ₂₃ : Disjoint ℬ₂ ℬ₃ :=
    disjoint_left.mpr fun v h2 h3 ↦ (mem_sdiff.mp h2).2 h3
  have hcard_ℬ123 : #ℬ₁ + #ℬ₂ + #ℬ₃ = #ℬ_A := by
    have h123 : Disjoint (ℬ₁ ∪ ℬ₂) ℬ₃ := disjoint_union_left.mpr ⟨hℬ₁₃, hℬ₂₃⟩
    have h1 := card_union_of_disjoint h123
    have h2 := card_union_of_disjoint hℬ₁₂
    rw [hℬ_union] at h1; omega
  have hsum_ℬ_n : (#ℬ_A : ℝ) + (#ℬ_C : ℝ) ≤ (1 / 10000) * n := by
    have hc := card_union_of_disjoint ctx.hℬ_disj
    have hcr : (#ℬ_A : ℝ) + (#ℬ_C : ℝ) = (#(ℬ_A ∪ ℬ_C) : ℝ) := by exact_mod_cast hc.symm
    linarith
  have hℬ₁_le : (#ℬ₁ : ℝ) ≤ (1 / 10000) * n :=
    (Nat.cast_le.mpr (card_le_card hℬ₁_sub)).trans hℬA_le
  have hℬ₂_deg : ∀ v ∈ ℬ₂, n / 50 < (outDegreeIn D v A₀ : ℝ) := by
    intro v hv
    simp only [ℬ₂, ℬ₃, ℬ₁, mem_sdiff, mem_filter] at hv
    have hsp := ctx.hℬA_spec v hv.1.1
    rw [hn_eq] at hsp
    rcases hsp with h1 | h2 | h3
    · exact h1
    · exact False.elim (hv.2 ⟨hv.1, h2⟩)
    · exact False.elim (hv.1.2 ⟨hv.1.1, h3⟩)
  let Used₀ : Finset V := VP ∪ univ.image P_C
  have hUsed₀_card : (#Used₀ : ℝ) ≤ n / 230 + 4 * (#ℬ_C : ℝ) + 15 := by
    have h1 : (#Used₀ : ℝ) ≤ (#VP : ℝ) + (#(univ.image P_C) : ℝ) := by
      exact_mod_cast card_union_le VP (univ.image P_C)
    have hPC_card : (#(univ.image P_C) : ℝ) ≤ 4 * (#ℬ_C : ℝ) + 15 := by
      have : #(univ.image P_C) ≤ 4 * #ℬ_C + 15 := by
        rw [card_image_of_injective univ hPC.1.injective, card_univ, Fintype.card_fin]; omega
      exact_mod_cast this
    have hVP := ctx.hVP_card; rw [hn_eq] at hVP
    linarith
  have hVP_sub_U₀ : VP ⊆ Used₀ := subset_union_left
  have hPC_sub_U₀ : univ.image P_C ⊆ Used₀ := subset_union_right
  have hP₁_sub_VP : univ.image P₁ ⊆ VP := by
    rw [hVP_eq]; exact subset_union_left.trans subset_union_left
  have hP₂_sub_VP : univ.image P₂ ⊆ VP := by
    rw [hVP_eq]; exact subset_union_right.trans subset_union_left
  have hPs_sub_VP : univ.image Pstar ⊆ VP := by
    rw [hVP_eq]; exact subset_union_right
  have hP₁_sub_U₀ : univ.image P₁ ⊆ Used₀ := hP₁_sub_VP.trans hVP_sub_U₀
  have hP₂_sub_U₀ : univ.image P₂ ⊆ Used₀ := hP₂_sub_VP.trans hVP_sub_U₀
  have hPs_sub_U₀ : univ.image Pstar ⊆ Used₀ := hPs_sub_VP.trans hVP_sub_U₀
  have hUsed₀_disj_ℬA : Disjoint Used₀ ℬ_A := by
    rw [disjoint_union_left]
    refine ⟨disjoint_left.mpr fun v hvVP hvℬ ↦ (mem_sdiff.mp (ctx.hℬA_sub hvℬ)).2 hvVP, ?_⟩
    exact disjoint_of_subset_right (subset_union_right.trans subset_union_left) hPC.2.2.2.2
  have hℬ_disj_part : ∀ {R : Finset V}, R ⊆ ℬ_A → Disjoint R (A ∪ B ∪ C ∪ D_clean) :=
    fun hR ↦ disjoint_of_subset_left (hR.trans subset_union_left) hℬ_disj_clean
  have hℬ_disj_A : ∀ {R : Finset V}, R ⊆ ℬ_A → Disjoint R A := fun hR ↦
    disjoint_of_subset_right
      (subset_union_left.trans (subset_union_left.trans subset_union_left))
      (hℬ_disj_part hR)
  have hℬ_disj_B : ∀ {R : Finset V}, R ⊆ ℬ_A → Disjoint R B := fun hR ↦
    disjoint_of_subset_right
      (subset_union_right.trans (subset_union_left.trans subset_union_left))
      (hℬ_disj_part hR)
  have hℬ_disj_D : ∀ {R : Finset V}, R ⊆ ℬ_A → Disjoint R D_clean := fun hR ↦
    disjoint_of_subset_right subset_union_right (hℬ_disj_part hR)
  -- Step 1: L covering ℬ₁ via (D_clean, A)
  have hD_ne : (D_clean \ Used₀).Nonempty := by
    have h1 : (#D_clean : ℝ) ≤ (#(D_clean \ Used₀) : ℝ) + (#Used₀ : ℝ) := by
      exact_mod_cast card_le_card_sdiff_add_card
    exact card_pos.mp (Nat.cast_pos (α := ℝ).mp (by linarith))
  have h1c_ub : (#ℬ₁ : ℝ) + (#ℬ_C : ℝ) ≤ (1 / 10000) * n := by
    have h1 : (#ℬ₁ : ℝ) ≤ (#ℬ_A : ℝ) := Nat.cast_le.mpr (card_le_card hℬ₁_sub)
    linarith
  obtain ⟨k_L, L, hkL_ev, hkL_2, hkL_ub, hL, hL0, hLlast, hℬ₁_cov, hL_sub, hL_disj⟩ :=
    exists_sinkCover_altChain (D := D) hAD.symm
      (disjoint_union_right.mpr ⟨hℬ_disj_D hℬ₁_sub, hℬ_disj_A hℬ₁_sub⟩)
      (disjoint_of_subset_right hℬ₁_sub hUsed₀_disj_ℬA)
      hD_ne
      (fun r hr ↦ by
        have hrD₀ : n / 50 < (inDegreeIn D r D₀ : ℝ) := (mem_filter.mp hr).2
        have hs := ctx.inDegreeIn_D₀_le r
        have hδ : δ₁ * n ≤ (1 / 10000) * n := mul_le_mul_of_nonneg_right ctx.hδ₁_le hn_pos.le
        rw [hn_eq] at hs
        have h1 : (#ℬ₁ : ℝ) ≤ (#ℬ_A : ℝ) := Nat.cast_le.mpr (card_le_card hℬ₁_sub)
        exact_mod_cast (by linarith : (4 * (#ℬ₁ : ℝ) + (#Used₀ : ℝ) + 4) ≤
          (inDegreeIn D r D_clean : ℝ)))
      (fun d₁ hd₁ d₂ hd₂ ↦ by
        have hc := ctx.commonOut_DA hd₁ hd₂
        rw [hn_eq] at hc
        have h1 : (#ℬ₁ : ℝ) ≤ (#ℬ_A : ℝ) := Nat.cast_le.mpr (card_le_card hℬ₁_sub)
        have hnat : ((4 * #ℬ₁ + #Used₀ + 4 : ℕ) : ℝ) ≤
            (#(outNeighborsIn D d₁ A ∩ outNeighborsIn D d₂ A) : ℝ) := by
          push_cast; linarith
        exact Nat.cast_le.mp hnat)
      (fun a₁ ha₁ a₂ ha₂ ↦ by
        have hc := ctx.commonIn_DA ha₁ ha₂
        rw [hn_eq] at hc
        have h1 : (#ℬ₁ : ℝ) ≤ (#ℬ_A : ℝ) := Nat.cast_le.mpr (card_le_card hℬ₁_sub)
        have hnat : ((4 * #ℬ₁ + #Used₀ + 4 : ℕ) : ℝ) ≤
            (#(inNeighborsIn D a₁ D_clean ∩ inNeighborsIn D a₂ D_clean) : ℝ) := by
          push_cast; linarith
        exact Nat.cast_le.mp hnat)
  have hL_card : (#(univ.image L) : ℝ) ≤ 4 * (#ℬ₁ : ℝ) + 3 := by
    have : #(univ.image L) ≤ 4 * #ℬ₁ + 3 := by
      rw [card_image_of_injective univ hL.injective, card_univ, Fintype.card_fin]; omega
    exact_mod_cast this
  let Used₁ : Finset V := Used₀ ∪ univ.image L
  have hUsed₁_card : (#Used₁ : ℝ) ≤ n / 230 + 4 * (#ℬ₁ : ℝ) + 4 * (#ℬ_C : ℝ) + 18 := by
    have h1 : (#Used₁ : ℝ) ≤ (#Used₀ : ℝ) + (#(univ.image L) : ℝ) := by
      exact_mod_cast card_union_le _ _
    linarith
  -- Step 2: Join P₁_rev -> a₀₁ <- Pstar -> a₀₂ <- L -> a_L into M₂_a
  let P₁_rev : Fin (k₁ + 1) → V := fun i ↦ P₁ i.rev
  have hP₁_rev : IsAltPath D.reverse k₁ P₁_rev := hP₁.1.rev_of_odd hP₁.2.1
  have hP₁_rev_img : univ.image P₁_rev = univ.image P₁ := by
    ext x; simp only [P₁_rev, mem_image, mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.rev, hi⟩, fun ⟨i, hi⟩ ↦ ⟨i.rev, by simpa using hi⟩⟩
  obtain ⟨a₀₁, ha₀₁_in, ha₀₁_notU1⟩ := pick_commonOut_avoid ctx hP₁.2.2.2.2.1 hPstar.2.2.2.1
    (U := Used₁) (by rw [hn_eq]; linarith)
  rw [mem_inter, mem_outNeighborsIn_iff, mem_outNeighborsIn_iff] at ha₀₁_in
  obtain ⟨⟨ha₀₁A, hP₁_a₀₁⟩, ⟨_, hPs_a₀₁⟩⟩ := ha₀₁_in
  let P₁_a₀₁ := appendVertex P₁_rev a₀₁
  have hP₁_a₀₁_path : IsAltPath D.reverse (k₁ + 1) P₁_a₀₁ :=
    hP₁_rev.append_in_of_odd hP₁.2.1
      (fun j h ↦ ha₀₁_notU1 (mem_union_left _
        (hP₁_sub_U₀ (hP₁_rev_img ▸ (h ▸ mem_image_of_mem P₁_rev (mem_univ j))))))
      (by simpa [P₁_rev] using hP₁_a₀₁)
  have hP₁_a₀₁_Pstar_disj : Disjoint (univ.image P₁_a₀₁) (univ.image Pstar) := by
    rw [image_appendVertex, hP₁_rev_img, disjoint_insert_left]
    exact ⟨fun h ↦ ha₀₁_notU1 (mem_union_left _ (hPs_sub_U₀ h)), hP_disj1s⟩
  let M₁ := joinAltPaths P₁_a₀₁ Pstar
  have hM₁ : IsAltPath D.reverse ((k₁ + 1) + k_star + 1) M₁ :=
    hP₁_a₀₁_path.join_even_with_dual hP₁.2.1.add_one hPstar.1 hP₁_a₀₁_Pstar_disj
      (by simpa [P₁_a₀₁] using hPs_a₀₁)
  have hkM₁_odd : Odd ((k₁ + 1) + k_star + 1) := by
    obtain ⟨a, ha⟩ := hP₁.2.1; obtain ⟨b, hb⟩ := hPstar.2.1; refine ⟨a + b + 1, by omega⟩
  have hM₁_img : univ.image M₁ = insert a₀₁ (univ.image P₁) ∪ univ.image Pstar := by
    rw [image_joinAltPaths, image_appendVertex, hP₁_rev_img]
  have hM₁_sub_iU1 : univ.image M₁ ⊆ insert a₀₁ Used₁ := by
    rw [hM₁_img]
    exact union_subset (insert_subset (mem_insert_self _ _)
      (hP₁_sub_U₀.trans (subset_union_left.trans (subset_insert _ _))))
      (hPs_sub_U₀.trans (subset_union_left.trans (subset_insert _ _)))
  obtain ⟨a₀₂, ha₀₂_in, ha₀₂_notU⟩ :=
    pick_commonOut_avoid ctx hPstar.2.2.2.2 hL0
      (U := insert a₀₁ Used₁) (by
        have hci : (#(insert a₀₁ Used₁) : ℝ) ≤ (#Used₁ : ℝ) + 1 := by
          exact_mod_cast card_insert_le a₀₁ Used₁
        rw [hn_eq]; linarith)
  rw [mem_insert, not_or] at ha₀₂_notU
  rw [mem_inter, mem_outNeighborsIn_iff, mem_outNeighborsIn_iff] at ha₀₂_in
  obtain ⟨⟨ha₀₂A, hPs_a₀₂⟩, ⟨_, hL_a₀₂⟩⟩ := ha₀₂_in
  have hM₁_L_disj : Disjoint (univ.image M₁) (univ.image L) := by
    rw [hM₁_img, disjoint_union_left, disjoint_insert_left]
    exact ⟨⟨fun h ↦ ha₀₁_notU1 (mem_union_right _ h),
        (disjoint_of_subset_right hP₁_sub_U₀ hL_disj).symm⟩,
      (disjoint_of_subset_right hPs_sub_U₀ hL_disj).symm⟩
  let M₁_a₀₂ := appendVertex M₁ a₀₂
  have hM₁_a₀₂ : IsAltPath D.reverse (((k₁ + 1) + k_star + 1) + 1) M₁_a₀₂ :=
    hM₁.append_in_of_odd hkM₁_odd
      (fun j h ↦ by
        have hm : a₀₂ ∈ insert a₀₁ Used₁ := hM₁_sub_iU1 (h ▸ mem_image_of_mem M₁ (mem_univ j))
        exact (mem_insert.mp hm).elim ha₀₂_notU.1 ha₀₂_notU.2)
      (by simpa [M₁, P₁_a₀₁] using hPs_a₀₂)
  let M₂ := joinAltPaths M₁_a₀₂ L
  have hM₁_a₀₂_L_disj : Disjoint (univ.image M₁_a₀₂) (univ.image L) := by
    rw [image_appendVertex, disjoint_insert_left]
    exact ⟨fun h ↦ ha₀₂_notU.2 (mem_union_right _ h), hM₁_L_disj⟩
  have hM₂ : IsAltPath D.reverse ((((k₁ + 1) + k_star + 1) + 1) + k_L + 1) M₂ :=
    hM₁_a₀₂.join_even_with_dual hkM₁_odd.add_one hL hM₁_a₀₂_L_disj
      (by simpa [M₁_a₀₂] using hL_a₀₂)
  have hkM₂_odd : Odd ((((k₁ + 1) + k_star + 1) + 1) + k_L + 1) := by
    obtain ⟨a, ha⟩ := hkM₁_odd; obtain ⟨b, hb⟩ := hkL_ev; refine ⟨a + b + 1, by omega⟩
  have hM₂_img : univ.image M₂ =
      insert a₀₂ (insert a₀₁ (univ.image P₁) ∪ univ.image Pstar) ∪ univ.image L := by
    rw [image_joinAltPaths, image_appendVertex, hM₁_img]
  obtain ⟨a_L, haL_in, haL_notU⟩ :=
    pick_commonOut_avoid ctx hLlast hLlast
      (U := insert a₀₂ (insert a₀₁ Used₁)) (by
        have hc1 : (#(insert a₀₂ (insert a₀₁ Used₁)) : ℝ) ≤ (#Used₁ : ℝ) + 2 := by
          have : #(insert a₀₂ (insert a₀₁ Used₁)) ≤ #Used₁ + 2 :=
            (card_insert_le _ _).trans (Nat.add_le_add_right (card_insert_le _ _) 1)
          exact_mod_cast this
        rw [hn_eq]; linarith)
  rw [inter_self, mem_outNeighborsIn_iff] at haL_in
  obtain ⟨haLA, hL_aL⟩ := haL_in
  have hM₂_sub_iU : univ.image M₂ ⊆ insert a₀₂ (insert a₀₁ Used₁) := by
    rw [hM₂_img]
    exact union_subset (insert_subset (mem_insert_self _ _)
      (hM₁_img ▸ hM₁_sub_iU1.trans (subset_insert _ _)))
      ((subset_union_right : univ.image L ⊆ Used₁).trans
        ((subset_insert _ _).trans (subset_insert _ _)))
  let M₂_a := appendVertex M₂ a_L
  have hM₂_a : IsAltPath D.reverse (((((k₁ + 1) + k_star + 1) + 1) + k_L + 1) + 1) M₂_a :=
    hM₂.append_in_of_odd hkM₂_odd
      (fun j h ↦ haL_notU (h ▸ hM₂_sub_iU (mem_image_of_mem M₂ (mem_univ j))))
      (by simpa [M₂] using hL_aL)
  have hkM₂a_ev : Even (((((k₁ + 1) + k_star + 1) + 1) + k_L + 1) + 1) := hkM₂_odd.add_one
  have hM₂_a_img : univ.image M₂_a =
      insert a_L (insert a₀₂ (insert a₀₁ (univ.image P₁) ∪ univ.image Pstar) ∪ univ.image L) := by
    rw [image_appendVertex, hM₂_img]
  let Used₂ : Finset V := insert a_L (insert a₀₂ (insert a₀₁ Used₁))
  have hUsed₂_card : (#Used₂ : ℝ) ≤ n / 230 + 4 * (#ℬ₁ : ℝ) + 4 * (#ℬ_C : ℝ) + 21 := by
    have h1 : #Used₂ ≤ #Used₁ + 3 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right
        ((card_insert_le _ _).trans (Nat.add_le_add_right (card_insert_le _ _) 1)) 1)
    have h1r : (#Used₂ : ℝ) ≤ (#Used₁ : ℝ) + 3 := by exact_mod_cast h1
    linarith
  have hUsed₂_disj_ℬ23 : Disjoint Used₂ (ℬ₂ ∪ ℬ₃) := by
    have h23_sub : ℬ₂ ∪ ℬ₃ ⊆ ℬ_A := union_subset hℬ₂_sub hℬ₃_sub
    have hdisj_U1 : Disjoint Used₁ (ℬ₂ ∪ ℬ₃) := by
      rw [disjoint_union_left]
      refine ⟨disjoint_of_subset_right h23_sub hUsed₀_disj_ℬA, ?_⟩
      rw [disjoint_left]; intro v hvL hv23
      have hL_m := hL_sub hvL
      simp only [mem_union] at hL_m
      rcases hL_m with (hvD | hvA) | hvℬ₁
      · exact disjoint_left.mp (hℬ_disj_D h23_sub) hv23 hvD
      · exact disjoint_left.mp (hℬ_disj_A h23_sub) hv23 hvA
      · exact (mem_union.mp hv23).elim
          (fun h2 ↦ disjoint_left.mp hℬ₁₂ hvℬ₁ h2)
          (fun h3 ↦ disjoint_left.mp hℬ₁₃ hvℬ₁ h3)
    rw [disjoint_insert_left, disjoint_insert_left, disjoint_insert_left]
    refine ⟨fun h ↦ disjoint_left.mp (hℬ_disj_A h23_sub) h haLA,
      fun h ↦ disjoint_left.mp (hℬ_disj_A h23_sub) h ha₀₂A,
      fun h ↦ disjoint_left.mp (hℬ_disj_A h23_sub) h ha₀₁A, hdisj_U1⟩
  -- Step 3: Q₃ covering ℬ₃ via (A, B)
  have hA_ne₂ : (A \ Used₂).Nonempty := by
    have h1 : (#A : ℝ) ≤ (#(A \ Used₂) : ℝ) + (#Used₂ : ℝ) := by
      exact_mod_cast card_le_card_sdiff_add_card
    exact card_pos.mp (Nat.cast_pos (α := ℝ).mp (by linarith))
  have h13c_ub : (#ℬ₁ : ℝ) + (#ℬ₃ : ℝ) + (#ℬ_C : ℝ) ≤ (1 / 10000) * n := by
    have h1 : (#ℬ₁ : ℝ) + (#ℬ₃ : ℝ) ≤ (#ℬ_A : ℝ) := by exact_mod_cast (by omega : #ℬ₁ + #ℬ₃ ≤ #ℬ_A)
    linarith
  obtain ⟨k_Q3, Q₃, hkQ3_ev, hkQ3_2, hkQ3_ub, hQ₃, hQ3_0, hQ3_last, hℬ₃_cov, hQ3_sub, hQ3_disj⟩ :=
    exists_sinkCover_altChain (D := D) hAB
      (disjoint_union_right.mpr ⟨hℬ_disj_A hℬ₃_sub, hℬ_disj_B hℬ₃_sub⟩)
      (disjoint_of_subset_right subset_union_right hUsed₂_disj_ℬ23)
      hA_ne₂
      (fun r hr ↦ by
        have hrA₀ : n / 50 < (inDegreeIn D r A₀ : ℝ) := (mem_filter.mp hr).2
        have hs := ctx.inDegreeIn_A₀_le r
        have hδ : δ₁ * n ≤ (1 / 10000) * n := mul_le_mul_of_nonneg_right ctx.hδ₁_le hn_pos.le
        rw [hn_eq] at hs
        exact_mod_cast (by linarith : (4 * (#ℬ₃ : ℝ) + (#Used₂ : ℝ) + 4) ≤ (inDegreeIn D r A : ℝ)))
      (fun a₁ ha₁ a₂ ha₂ ↦ by
        have hc := ctx.commonOut_AB ha₁ ha₂
        rw [hn_eq] at hc
        have hnat : ((4 * #ℬ₃ + #Used₂ + 4 : ℕ) : ℝ) ≤
            (#(outNeighborsIn D a₁ B ∩ outNeighborsIn D a₂ B) : ℝ) := by
          push_cast; linarith
        exact Nat.cast_le.mp hnat)
      (fun b₁ hb₁ b₂ hb₂ ↦ by
        have hc := commonIn_AB ctx hb₁ hb₂
        rw [hn_eq] at hc
        have hnat : ((4 * #ℬ₃ + #Used₂ + 4 : ℕ) : ℝ) ≤
            (#(inNeighborsIn D b₁ A ∩ inNeighborsIn D b₂ A) : ℝ) := by
          push_cast; linarith
        exact Nat.cast_le.mp hnat)
  have hQ3_card : (#(univ.image Q₃) : ℝ) ≤ 4 * (#ℬ₃ : ℝ) + 3 := by
    have : #(univ.image Q₃) ≤ 4 * #ℬ₃ + 3 := by
      rw [card_image_of_injective univ hQ₃.injective, card_univ, Fintype.card_fin]; omega
    exact_mod_cast this
  let Used₃ : Finset V := Used₂ ∪ univ.image Q₃
  have hUsed₃_card : (#Used₃ : ℝ) ≤
      n / 230 + 4 * (#ℬ₁ : ℝ) + 4 * (#ℬ₃ : ℝ) + 4 * (#ℬ_C : ℝ) + 24 := by
    have h1 : (#Used₃ : ℝ) ≤ (#Used₂ : ℝ) + (#(univ.image Q₃) : ℝ) := by
      exact_mod_cast card_union_le _ _
    linarith
  have hUsed₃_disj_ℬ₂ : Disjoint Used₃ ℬ₂ := by
    rw [disjoint_union_left]
    refine ⟨disjoint_of_subset_right subset_union_left hUsed₂_disj_ℬ23, ?_⟩
    rw [disjoint_left]; intro v hvQ hv2
    have hQ3_m := hQ3_sub hvQ
    simp only [mem_union] at hQ3_m
    rcases hQ3_m with (hvA | hvB) | hv3
    · exact disjoint_left.mp (hℬ_disj_A hℬ₂_sub) hv2 hvA
    · exact disjoint_left.mp (hℬ_disj_B hℬ₂_sub) hv2 hvB
    · exact disjoint_left.mp hℬ₂₃ hv2 hv3
  -- Step 4: Q₂ covering ℬ₂ via (A, D_clean) in D.reverse
  have hA_ne₃ : (A \ Used₃).Nonempty := by
    have h1 : (#A : ℝ) ≤ (#(A \ Used₃) : ℝ) + (#Used₃ : ℝ) := by
      exact_mod_cast card_le_card_sdiff_add_card
    have h123 : (#ℬ₁ : ℝ) + (#ℬ₂ : ℝ) + (#ℬ₃ : ℝ) + (#ℬ_C : ℝ) ≤ (1 / 10000) * n := by
      have : (#ℬ₁ : ℝ) + (#ℬ₂ : ℝ) + (#ℬ₃ : ℝ) = (#ℬ_A : ℝ) := by exact_mod_cast hcard_ℬ123
      linarith
    exact card_pos.mp (Nat.cast_pos (α := ℝ).mp (by linarith))
  have h123c_ub : (#ℬ₁ : ℝ) + (#ℬ₂ : ℝ) + (#ℬ₃ : ℝ) + (#ℬ_C : ℝ) ≤ (1 / 10000) * n := by
    have : (#ℬ₁ : ℝ) + (#ℬ₂ : ℝ) + (#ℬ₃ : ℝ) = (#ℬ_A : ℝ) := by exact_mod_cast hcard_ℬ123
    linarith
  obtain ⟨k_Q2, Q₂, hkQ2_ev, hkQ2_2, hkQ2_ub, hQ₂, hQ2_0, hQ2_last, hℬ₂_cov, hQ2_sub, hQ2_disj⟩ :=
    exists_sinkCover_altChain (D := D.reverse) hAD
      (disjoint_union_right.mpr ⟨hℬ_disj_A hℬ₂_sub, hℬ_disj_D hℬ₂_sub⟩)
      hUsed₃_disj_ℬ₂
      hA_ne₃
      (fun r hr ↦ by
        have hrA₀ := hℬ₂_deg r hr
        have hs := ctx.outDegreeIn_A₀_le r
        have hδ : δ₁ * n ≤ (1 / 10000) * n := mul_le_mul_of_nonneg_right ctx.hδ₁_le hn_pos.le
        rw [hn_eq] at hs
        rw [inDegreeIn_reverse]
        exact_mod_cast (by linarith : (4 * (#ℬ₂ : ℝ) + (#Used₃ : ℝ) + 4) ≤ (outDegreeIn D r A : ℝ)))
      (fun a₁ ha₁ a₂ ha₂ ↦ by
        have hc := ctx.commonIn_DA ha₁ ha₂
        rw [hn_eq] at hc
        have hnat : ((4 * #ℬ₂ + #Used₃ + 4 : ℕ) : ℝ) ≤
            (#(inNeighborsIn D a₁ D_clean ∩ inNeighborsIn D a₂ D_clean) : ℝ) := by
          push_cast; linarith
        simpa only [outNeighborsIn_reverse] using Nat.cast_le.mp hnat)
      (fun d₁ hd₁ d₂ hd₂ ↦ by
        have hc := ctx.commonOut_DA hd₁ hd₂
        rw [hn_eq] at hc
        have hnat : ((4 * #ℬ₂ + #Used₃ + 4 : ℕ) : ℝ) ≤
            (#(outNeighborsIn D d₁ A ∩ outNeighborsIn D d₂ A) : ℝ) := by
          push_cast; linarith
        simpa only [inNeighborsIn_reverse] using Nat.cast_le.mp hnat)
  have hQ2_card : (#(univ.image Q₂) : ℝ) ≤ 4 * (#ℬ₂ : ℝ) + 3 := by
    have : #(univ.image Q₂) ≤ 4 * #ℬ₂ + 3 := by
      rw [card_image_of_injective univ hQ₂.injective, card_univ, Fintype.card_fin]; omega
    exact_mod_cast this
  let Used₄ : Finset V := Used₃ ∪ univ.image Q₂
  have hUsed₄_card : (#Used₄ : ℝ) ≤ n / 230 + (4 / 10000) * n + 27 := by
    have h1 : (#Used₄ : ℝ) ≤ (#Used₃ : ℝ) + (#(univ.image Q₂) : ℝ) := by
      exact_mod_cast card_union_le _ _
    linarith
  -- Step 5: Pick d_tr, a_tr to join Q₂ and Q₃ into M_Q23
  have hdtr_ne : (inNeighborsIn D (Q₂ (Fin.last k_Q2)) D_clean \ Used₄).Nonempty := by
    have hc := ctx.commonIn_DA hQ2_last hQ2_last
    rw [inter_self, hn_eq] at hc
    exact nonempty_sdiff_of_lt_card (Nat.cast_lt (α := ℝ).mp (by linarith))
  obtain ⟨d_tr, hdtr⟩ := hdtr_ne
  rw [mem_sdiff, mem_inNeighborsIn_iff] at hdtr
  obtain ⟨⟨hdtr_D, hdtr_Q2⟩, hdtr_notU4⟩ := hdtr
  have hatr_ne :
      ((outNeighborsIn D d_tr A ∩ outNeighborsIn D (Q₃ 0) A) \ insert d_tr Used₄).Nonempty := by
    have hc := (ctx.commonOut_AD hQ3_0 hdtr_D).1
    rw [inter_comm, hn_eq] at hc
    have hci : (#(insert d_tr Used₄) : ℝ) ≤ (#Used₄ : ℝ) + 1 := by
      exact_mod_cast card_insert_le d_tr Used₄
    exact nonempty_sdiff_of_lt_card (Nat.cast_lt (α := ℝ).mp (by linarith))
  obtain ⟨a_tr, hatr⟩ := hatr_ne
  rw [mem_sdiff, mem_insert, not_or, mem_inter, mem_outNeighborsIn_iff,
    mem_outNeighborsIn_iff] at hatr
  obtain ⟨⟨⟨hatr_A, hdtr_atr⟩, ⟨_, hQ3_atr⟩⟩, hatr_ne_dtr, hatr_notU4⟩ := hatr
  have hQ2_Q3_disj : Disjoint (univ.image Q₂) (univ.image Q₃) :=
    disjoint_of_subset_right subset_union_right hQ2_disj
  let M_Q23 := joinAltPaths (appendVertex (appendVertex Q₂ d_tr) a_tr) Q₃
  obtain ⟨hk_Q23_odd, hM_Q23, hM_Q23_0, hM_Q23_last, hM_Q23_img⟩ :=
    join_even_rev_and_dual_even_via hkQ2_ev hkQ3_ev hQ₂ hQ₃ hQ2_Q3_disj
      (Ne.symm hatr_ne_dtr)
      (fun h ↦ hdtr_notU4 (mem_union_right _ h))
      (fun h ↦ hdtr_notU4 (mem_union_left _ (mem_union_right _ h)))
      (fun h ↦ hatr_notU4 (mem_union_right _ h))
      (fun h ↦ hatr_notU4 (mem_union_left _ (mem_union_right _ h)))
      hdtr_Q2 hdtr_atr hQ3_atr
  let Used₅ : Finset V := insert a_tr (insert d_tr Used₄)
  have hU0_U1 : Used₀ ⊆ Used₁ := subset_union_left
  have hU1_U2 : Used₁ ⊆ Used₂ :=
    (subset_insert _ _).trans ((subset_insert _ _).trans (subset_insert _ _))
  have hU2_U3 : Used₂ ⊆ Used₃ := subset_union_left
  have hU3_U4 : Used₃ ⊆ Used₄ := subset_union_left
  have hU4_U5 : Used₄ ⊆ Used₅ := (subset_insert _ _).trans (subset_insert _ _)
  have hUsed₅_eq :
      Used₅ = univ.image P_C ∪ univ.image M₂_a ∪ univ.image M_Q23 ∪ univ.image P₂ := by
    rw [hM₂_a_img, hM_Q23_img]
    have hVP_split : VP = univ.image P₁ ∪ univ.image P₂ ∪ univ.image Pstar := hVP_eq
    ext x
    simp only [Used₅, Used₄, Used₃, Used₂, Used₁, Used₀, hVP_split, mem_insert, mem_union, or_assoc]
    constructor
    · rintro (h | h | h | h | h | h | h | h | h | h | h | h) <;> simp only [h, true_or, or_true]
    · rintro (h | h | h | h | h | h | h | h | h | h | h | h) <;> simp only [h, true_or, or_true]
  have hVP_BA_cov : VP ∪ ℬ_A ⊆ univ.image M₂_a ∪ univ.image M_Q23 ∪ univ.image P₂ := by
    intro v hv
    rcases mem_union.mp hv with hvVP | hvℬ
    · rw [hVP_eq] at hvVP
      rcases mem_union.mp hvVP with h12 | hs
      · rcases mem_union.mp h12 with h1 | h2
        · rw [hM₂_a_img]
          exact mem_union_left _ (mem_union_left _ (mem_insert_of_mem (mem_union_left _
            (mem_insert_of_mem (mem_union_left _ (mem_insert_of_mem h1))))))
        · exact mem_union_right _ h2
      · rw [hM₂_a_img]
        exact mem_union_left _ (mem_union_left _ (mem_insert_of_mem (mem_union_left _
          (mem_insert_of_mem (mem_union_right _ hs)))))
    · rw [← hℬ_union, mem_union, mem_union] at hvℬ
      rcases hvℬ with (h1 | h2) | h3
      · rw [hM₂_a_img]
        exact mem_union_left _ (mem_union_left _ (mem_insert_of_mem (mem_union_right _
          (hℬ₁_cov h1))))
      · rw [hM_Q23_img]
        exact mem_union_left _ (mem_union_right _ (mem_union_left _
          (mem_insert_of_mem (mem_insert_of_mem (hℬ₂_cov h2)))))
      · rw [hM_Q23_img]
        exact mem_union_left _ (mem_union_right _ (mem_union_right _ (hℬ₃_cov h3)))
  have hM2a_sub_U2 : univ.image M₂_a ⊆ Used₂ := by
    rw [show M₂_a = appendVertex M₂ a_L from rfl, image_appendVertex]
    exact insert_subset (mem_insert_self _ _) (hM₂_sub_iU.trans (subset_insert _ _))
  have hDisj_M2a_MQ23 : Disjoint (univ.image M₂_a) (univ.image M_Q23) := by
    rw [hM_Q23_img, disjoint_union_right, disjoint_insert_right, disjoint_insert_right]
    refine ⟨⟨fun h ↦ hatr_notU4 (hU2_U3.trans hU3_U4 (hM2a_sub_U2 h)),
        fun h ↦ hdtr_notU4 (hU2_U3.trans hU3_U4 (hM2a_sub_U2 h)),
        disjoint_of_subset_left (hM2a_sub_U2.trans hU2_U3) hQ2_disj.symm⟩,
      disjoint_of_subset_left hM2a_sub_U2 hQ3_disj.symm⟩
  have hP2_PC_sub_U0 : univ.image P₂ ∪ univ.image P_C ⊆ Used₀ :=
    union_subset hP₂_sub_U₀ hPC_sub_U₀
  have hP2_PC_sub_U2 : univ.image P₂ ∪ univ.image P_C ⊆ Used₂ :=
    hP2_PC_sub_U0.trans (hU0_U1.trans hU1_U2)
  have hP2_PC_sub_U3 : univ.image P₂ ∪ univ.image P_C ⊆ Used₃ := hP2_PC_sub_U2.trans hU2_U3
  have hVP_disj_PC : Disjoint VP (univ.image P_C) :=
    (disjoint_of_subset_right (subset_union_left.trans subset_union_left) hPC.2.2.2.2).symm
  have hDisj_M2a_P2_PC : Disjoint (univ.image M₂_a) (univ.image P₂ ∪ univ.image P_C) := by
    rw [hM₂_a_img, disjoint_insert_left, disjoint_union_left, disjoint_insert_left,
      disjoint_union_left, disjoint_insert_left]
    refine ⟨fun h ↦ haL_notU (mem_insert_of_mem (mem_insert_of_mem (mem_union_left _
        (hP2_PC_sub_U0 h)))),
      ⟨fun h ↦ ha₀₂_notU.2 (mem_union_left _ (hP2_PC_sub_U0 h)),
        ⟨fun h ↦ ha₀₁_notU1 (mem_union_left _ (hP2_PC_sub_U0 h)),
          disjoint_union_right.mpr ⟨hP_disj12, disjoint_of_subset_left hP₁_sub_VP hVP_disj_PC⟩⟩,
        disjoint_union_right.mpr
          ⟨hP_disj2s.symm, disjoint_of_subset_left hPs_sub_VP hVP_disj_PC⟩⟩,
      disjoint_of_subset_right hP2_PC_sub_U0 hL_disj⟩
  have hDisj_MQ23_P2_PC : Disjoint (univ.image M_Q23) (univ.image P₂ ∪ univ.image P_C) := by
    rw [hM_Q23_img, disjoint_union_left, disjoint_insert_left, disjoint_insert_left]
    exact ⟨⟨fun h ↦ hatr_notU4 (hU3_U4 (hP2_PC_sub_U3 h)),
      fun h ↦ hdtr_notU4 (hU3_U4 (hP2_PC_sub_U3 h)),
      disjoint_of_subset_right hP2_PC_sub_U3 hQ2_disj⟩,
      disjoint_of_subset_right hP2_PC_sub_U2 hQ3_disj⟩
  have hUsed₅_sub : Used₅ ⊆ VP ∪ univ.image P_C ∪ A ∪ B ∪ D_clean ∪ ℬ_A := by
    rw [hUsed₅_eq, hM₂_a_img, hM_Q23_img]
    intro v hv
    have hL' : ∀ x ∈ univ.image L, x ∈ VP ∪ univ.image P_C ∪ A ∪ B ∪ D_clean ∪ ℬ_A := fun x hx ↦ by
      have hm := hL_sub hx
      simp only [mem_union] at hm
      rcases hm with (hD | hA) | h1
      · exact mem_union_left _ (mem_union_right _ hD)
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ hA)))
      · exact mem_union_right _ (hℬ₁_sub h1)
    have hQ2' : ∀ x ∈ univ.image Q₂,
        x ∈ VP ∪ univ.image P_C ∪ A ∪ B ∪ D_clean ∪ ℬ_A := fun x hx ↦ by
      have hm := hQ2_sub hx
      simp only [mem_union] at hm
      rcases hm with (hA | hD) | h2
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ hA)))
      · exact mem_union_left _ (mem_union_right _ hD)
      · exact mem_union_right _ (hℬ₂_sub h2)
    have hQ3' : ∀ x ∈ univ.image Q₃,
        x ∈ VP ∪ univ.image P_C ∪ A ∪ B ∪ D_clean ∪ ℬ_A := fun x hx ↦ by
      have hm := hQ3_sub hx
      simp only [mem_union] at hm
      rcases hm with (hA | hB) | h3
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ hA)))
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ hB))
      · exact mem_union_right _ (hℬ₃_sub h3)
    simp only [mem_union, mem_insert] at hv
    rcases hv with ((hvPC | hvM2) | hvQ23) | h2
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_union_right _ hvPC))))
    · rcases hvM2 with rfl | hvM2'
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ haLA)))
      · rcases hvM2' with (rfl | hvM1) | hvL
        · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ ha₀₂A)))
        · rcases hvM1 with (rfl | h1) | hs
          · exact mem_union_left _ (mem_union_left _ (mem_union_left _
              (mem_union_right _ ha₀₁A)))
          · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
              (mem_union_left _ (by rw [hVP_eq]; exact mem_union_left _ (mem_union_left _ h1))))))
          · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
              (mem_union_left _ (by rw [hVP_eq]; exact mem_union_right _ hs)))))
        · exact hL' v hvL
    · rcases hvQ23 with hvQ2' | hvQ3'
      · rcases hvQ2' with rfl | rfl | hvQ2
        · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ hatr_A)))
        · exact mem_union_left _ (mem_union_right _ hdtr_D)
        · exact hQ2' v hvQ2
      · exact hQ3' v hvQ3'
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_union_left _ (by rw [hVP_eq]; exact mem_union_left _ (mem_union_right _ h2))))))
  have hUsed₅_inter_A : #(Used₅ ∩ A) ≤ 4 * #ℬ_A + 33 := by
    let S₅ : Finset V :=
      univ.image P₁ ∪ univ.image P₂ ∪ univ.image L ∪ univ.image Q₂ ∪ univ.image Q₃ ∪
        {a₀₁, a₀₂, a_L, a_tr}
    have hsub : Used₅ ∩ A ⊆ S₅ := by
      intro v hv
      rw [mem_inter] at hv
      obtain ⟨hvU, hvA⟩ := hv
      rw [hUsed₅_eq, hM₂_a_img, hM_Q23_img] at hvU
      simp only [S₅, mem_union, mem_insert, mem_singleton] at hvU ⊢
      rcases hvU with ((hvPC | hvM2) | hvQ23) | h2
      · exact False.elim (disjoint_left.mp hPC.2.2.2.2 hvPC (mem_union_right _ hvA))
      · rcases hvM2 with rfl | hvM2'
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · rcases hvM2' with (rfl | hvM1) | hvL
          · exact Or.inr (Or.inr (Or.inl rfl))
          · rcases hvM1 with (rfl | h1) | hs
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h1))))
            · exfalso
              rcases mem_union.mp (hPstar_BD hs) with hvB | hvD
              · exact disjoint_left.mp hAB hvA hvB
              · exact disjoint_left.mp hAD hvA hvD
          · exact Or.inl (Or.inl (Or.inl (Or.inr hvL)))
      · rcases hvQ23 with (rfl | rfl | hvQ2) | hvQ3
        · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
        · exact False.elim (disjoint_left.mp hAD hvA hdtr_D)
        · exact Or.inl (Or.inl (Or.inr hvQ2))
        · exact Or.inl (Or.inr hvQ3)
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h2))))
    have hc1 : #(univ.image P₁) ≤ 10 :=
      card_image_le.trans (by rw [card_univ, Fintype.card_fin]; exact hP₁.2.2.2.1)
    have hc2 : #(univ.image P₂) ≤ 10 :=
      card_image_le.trans (by rw [card_univ, Fintype.card_fin]; exact hP₂.2.2.2.1)
    have hcL : #(univ.image L) ≤ 4 * #ℬ₁ + 3 := by
      rw [card_image_of_injective univ hL.injective, card_univ, Fintype.card_fin]
      exact Nat.succ_le_succ hkL_ub
    have hcQ2 : #(univ.image Q₂) ≤ 4 * #ℬ₂ + 3 := by
      rw [card_image_of_injective univ hQ₂.injective, card_univ, Fintype.card_fin]
      exact Nat.succ_le_succ hkQ2_ub
    have hcQ3 : #(univ.image Q₃) ≤ 4 * #ℬ₃ + 3 := by
      rw [card_image_of_injective univ hQ₃.injective, card_univ, Fintype.card_fin]
      exact Nat.succ_le_succ hkQ3_ub
    have hcbr : #({a₀₁, a₀₂, a_L, a_tr} : Finset V) ≤ 4 :=
      (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
        (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))))
    have hu1 := card_union_le
      (univ.image P₁ ∪ univ.image P₂ ∪ univ.image L ∪ univ.image Q₂ ∪ univ.image Q₃)
      ({a₀₁, a₀₂, a_L, a_tr})
    have hu2 := card_union_le
      (univ.image P₁ ∪ univ.image P₂ ∪ univ.image L ∪ univ.image Q₂) (univ.image Q₃)
    have hu3 := card_union_le (univ.image P₁ ∪ univ.image P₂ ∪ univ.image L) (univ.image Q₂)
    have hu4 := card_union_le (univ.image P₁ ∪ univ.image P₂) (univ.image L)
    have hu5 := card_union_le (univ.image P₁) (univ.image P₂)
    have hsubc := card_le_card hsub
    dsimp [S₅] at hsubc
    exact case2_nat_card_combine hc1 hc2 hcL hcQ2 hcQ3 hcbr hcard_ℬ123
      (hsubc.trans (hu1.trans (Nat.add_le_add_right (hu2.trans (Nat.add_le_add_right
        (hu3.trans (Nat.add_le_add_right (hu4.trans (Nat.add_le_add_right hu5 _)) _)) _)) _)))
  have hUsed₅_card : (#Used₅ : ℝ) ≤ (Fintype.card V : ℝ) / 230 +
      (4 / 10000) * (Fintype.card V : ℝ) + 29 := by
    have h1 : #Used₅ ≤ #Used₄ + 2 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right (card_insert_le _ _) 1)
    have h1r : (#Used₅ : ℝ) ≤ (#Used₄ : ℝ) + 2 := by exact_mod_cast h1
    rw [hn_eq]
    linarith
  refine ⟨_, _, M₂_a, M_Q23, Used₅,
    hkM₂a_ev, (by simp only [Nat.add_assoc]; exact Nat.le_add_left 2 _),
    hM₂_a, by simp [M₂_a, M₂, M₁_a₀₂, M₁, P₁_a₀₁, P₁_rev], by simpa [M₂_a] using haLA,
    hk_Q23_odd, Nat.le_add_left 1 _, hM_Q23,
    by simpa [M_Q23] using hQ2_0, by simpa [M_Q23] using hQ3_last,
    hUsed₅_eq, hVP_BA_cov, hDisj_M2a_MQ23, hDisj_M2a_P2_PC, hDisj_MQ23_P2_PC,
    hUsed₅_sub, hUsed₅_card, hUsed₅_inter_A⟩

private lemma case2_build_phaseA {D : Digraph V} {c₀ K ε δ₁ : ℝ}
    {A₀ B₀ C₀ D₀ A B C D_clean ℬ_A ℬ_C VP : Finset V}
    (ctx : CleanedPartition D c₀ K ε δ₁ A₀ B₀ C₀ D₀ A B C D_clean ℬ_A ℬ_C VP)
    (hA₀_large : (Fintype.card V : ℝ) / 50 < (#A₀ : ℝ))
    {k₁ k₂ k_star k_C : ℕ}
    {P₁ : Fin (k₁ + 1) → V} {P₂ : Fin (k₂ + 1) → V}
    {Pstar : Fin (k_star + 1) → V} {P_C : Fin (k_C + 1) → V}
    (hP₁ : IsAltPath D k₁ P₁ ∧ Odd k₁ ∧ 1 ≤ k₁ ∧ k₁ + 1 ≤ 10 ∧
      P₁ 0 ∈ D_clean ∧ P₁ (Fin.last k₁) ∈ D_clean)
    (hP₂ : IsAltPath D k₂ P₂ ∧ Odd k₂ ∧ 1 ≤ k₂ ∧ k₂ + 1 ≤ 10 ∧
      P₂ 0 ∈ D_clean ∧ P₂ (Fin.last k₂) ∈ D_clean)
    (hPstar : IsAltPath D k_star Pstar ∧ Even k_star ∧ 2 ≤ k_star ∧
      Pstar 0 ∈ D_clean ∧ Pstar (Fin.last k_star) ∈ D_clean)
    (hPstar_BD : univ.image Pstar ⊆ B ∪ D_clean)
    (hVP_eq : VP = univ.image P₁ ∪ univ.image P₂ ∪ univ.image Pstar)
    (hP_disj12 : Disjoint (univ.image P₁) (univ.image P₂))
    (hP_disj1s : Disjoint (univ.image P₁) (univ.image Pstar))
    (hP_disj2s : Disjoint (univ.image P₂) (univ.image Pstar))
    (hPC : IsAltPath D.reverse k_C P_C ∧ Even k_C ∧ 2 ≤ k_C ∧ k_C ≤ 4 * #ℬ_C + 14 ∧
      Disjoint (univ.image P_C) (VP ∪ ℬ_A ∪ A)) :
    ∃ (k_M2a k_Q23 k_MP2 : ℕ)
      (M₂_a : Fin (k_M2a + 1) → V)
      (M_Q23 : Fin (k_Q23 + 1) → V)
      (M_P2 : Fin (k_MP2 + 1) → V)
      (Used_A : Finset V),
      Even k_M2a ∧ 2 ≤ k_M2a ∧ IsAltPath D.reverse k_M2a M₂_a ∧
        M₂_a 0 = P₁ (Fin.last k₁) ∧ M₂_a (Fin.last k_M2a) ∈ A ∧
      Odd k_Q23 ∧ 1 ≤ k_Q23 ∧ IsAltPath D.reverse k_Q23 M_Q23 ∧
        M_Q23 0 ∈ A ∧ M_Q23 (Fin.last k_Q23) ∈ A ∧
      Odd k_MP2 ∧ 1 ≤ k_MP2 ∧ IsAltPath D k_MP2 M_P2 ∧
        M_P2 0 ∈ A ∧ M_P2 (Fin.last k_MP2) = P₂ (Fin.last k₂) ∧
      Used_A = univ.image P_C ∪ univ.image M₂_a ∪ univ.image M_Q23 ∪ univ.image M_P2 ∧
      VP ∪ ℬ_A ⊆ univ.image M₂_a ∪ univ.image M_Q23 ∪ univ.image M_P2 ∧
      Disjoint (univ.image M₂_a) (univ.image M_Q23) ∧
      Disjoint (univ.image M₂_a) (univ.image M_P2) ∧
      Disjoint (univ.image M_Q23) (univ.image M_P2) ∧
      Disjoint (univ.image M₂_a ∪ univ.image M_Q23 ∪ univ.image M_P2) (univ.image P_C) ∧
      Used_A ⊆ VP ∪ univ.image P_C ∪ A ∪ B ∪ D_clean ∪ ℬ_A ∧
      (#Used_A : ℝ) ≤ (Fintype.card V : ℝ) / 230 + (4 / 10000) * (Fintype.card V : ℝ) + 31 ∧
      #(Used_A ∩ A) ≤ 4 * #ℬ_A + 34 := by
  classical
  let n : ℝ := (Fintype.card V : ℝ)
  have hn_eq : (Fintype.card V : ℝ) = n := rfl
  obtain ⟨hn_pos, hn_200k, _, _, _, hA_lb, _, _, hC_lb, _, hδ4⟩ :=
    case2_context_bounds ctx hA₀_large
  obtain ⟨hAB, _, _, _, _, _⟩ := ctx.part_clean
  obtain ⟨k_M2a, k_Q23, M₂_a, M_Q23, Used₅,
      hkM₂a_ev, hkM₂a_2, hM₂_a, hM2a_0, hM2a_last,
      hk_Q23_odd, hk_Q23_1, hM_Q23, hMQ23_0, hMQ23_last,
      hUsed₅_eq, hVP_BA_cov₅, hDisj_M2a_MQ23, hDisj_M2a_P2_PC, hDisj_MQ23_P2_PC,
      hUsed₅_sub, hUsed₅_card, hUsed₅_interA⟩ :=
    case2_build_M2a_Q23 ctx hA₀_large hP₁ hP₂ hPstar hPstar_BD hVP_eq
      hP_disj12 hP_disj1s hP_disj2s hPC
  rw [hn_eq] at hUsed₅_card
  obtain ⟨a_fin, ha_fin⟩ :=
    nonempty_sdiff_of_lt_card (Nat.cast_lt (α := ℝ).mp (by linarith : (#Used₅ : ℝ) < (#A : ℝ)))
  rw [mem_sdiff] at ha_fin
  have hbfin_ne :
      ((outNeighborsIn D a_fin B ∩ outNeighborsIn D (P₂ 0) B) \ insert a_fin Used₅).Nonempty := by
    have hc := (ctx.commonOut_AD ha_fin.1 hP₂.2.2.2.2.1).2
    rw [hn_eq] at hc
    have hci : (#(insert a_fin Used₅) : ℝ) ≤ (#Used₅ : ℝ) + 1 := by
      exact_mod_cast card_insert_le a_fin Used₅
    exact nonempty_sdiff_of_lt_card (Nat.cast_lt (α := ℝ).mp (by linarith))
  obtain ⟨b_fin, hbfin⟩ := hbfin_ne
  rw [mem_sdiff, mem_insert, not_or, mem_inter, mem_outNeighborsIn_iff,
    mem_outNeighborsIn_iff] at hbfin
  obtain ⟨⟨⟨hbfin_B, hafin_bfin⟩, ⟨_, hP2_bfin⟩⟩, hbfin_ne_afin, hbfin_notU5⟩ := hbfin
  have hP2_sub_U5 : univ.image P₂ ⊆ Used₅ := by
    rw [hUsed₅_eq]; exact subset_union_right
  have hPC_sub_U5 : univ.image P_C ⊆ Used₅ := by
    rw [hUsed₅_eq]; exact subset_union_left.trans (subset_union_left.trans subset_union_left)
  have hM2a_sub_U5 : univ.image M₂_a ⊆ Used₅ := by
    rw [hUsed₅_eq]; exact (subset_union_right.trans subset_union_left).trans subset_union_left
  have hMQ23_sub_U5 : univ.image M_Q23 ⊆ Used₅ := by
    rw [hUsed₅_eq]; exact subset_union_right.trans subset_union_left
  have hP2_b : IsAltPath D.reverse (k₂ + 1) (prependVertex b_fin P₂) :=
    hP₂.1.prepend_out (fun j h ↦ hbfin_notU5 (h ▸ hP2_sub_U5 (mem_image_of_mem P₂ (mem_univ j))))
      hP2_bfin
  let M_P2 := prependVertex a_fin (prependVertex b_fin P₂)
  have hM_P2 : IsAltPath D ((k₂ + 1) + 1) M_P2 := by
    have hr := hP2_b.prepend_out (u := a_fin) (fun j h ↦ by
      have hm : prependVertex b_fin P₂ j ∈ univ.image (prependVertex b_fin P₂) :=
        mem_image_of_mem _ (mem_univ j)
      rw [image_prependVertex, mem_insert] at hm
      rcases hm with hmb | hm'
      · exact hbfin_ne_afin (hmb.symm.trans h)
      · exact ha_fin.2 (hP2_sub_U5 (h ▸ hm'))) (by simpa [Digraph.reverse_adj] using hafin_bfin)
    simpa [Digraph.reverse_reverse] using hr
  have hkMP2_odd : Odd ((k₂ + 1) + 1) := by
    obtain ⟨a, ha⟩ := hP₂.2.1; refine ⟨a + 1, by omega⟩
  have hM_P2_img : univ.image M_P2 = insert a_fin (insert b_fin (univ.image P₂)) := by
    rw [image_prependVertex, image_prependVertex]
  let Used_A : Finset V := insert b_fin (insert a_fin Used₅)
  have hUsedA_card : (#Used_A : ℝ) ≤ n / 230 + (4 / 10000) * n + 31 := by
    have h1 : #Used_A ≤ #Used₅ + 2 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right (card_insert_le _ _) 1)
    have h1r : (#Used_A : ℝ) ≤ (#Used₅ : ℝ) + 2 := by exact_mod_cast h1
    linarith
  have hUsedA_eq :
      Used_A = univ.image P_C ∪ univ.image M₂_a ∪ univ.image M_Q23 ∪ univ.image M_P2 := by
    rw [hM_P2_img]
    have h5 := hUsed₅_eq
    ext x
    simp only [Used_A, h5, mem_insert, mem_union, or_assoc]
    constructor
    · rintro (h | h | h | h | h | h) <;> simp only [h, true_or, or_true]
    · rintro (h | h | h | h | h | h) <;> simp only [h, true_or, or_true]
  have hVP_BA_cov : VP ∪ ℬ_A ⊆ univ.image M₂_a ∪ univ.image M_Q23 ∪ univ.image M_P2 := by
    intro v hv
    rcases mem_union.mp (hVP_BA_cov₅ hv) with h12 | h2
    · rcases mem_union.mp h12 with h2a | hQ23
      · exact mem_union_left _ (mem_union_left _ h2a)
      · exact mem_union_left _ (mem_union_right _ hQ23)
    · rw [hM_P2_img]
      exact mem_union_right _ (mem_insert_of_mem (mem_insert_of_mem h2))
  have hDisj_M2a_MP2 : Disjoint (univ.image M₂_a) (univ.image M_P2) := by
    rw [hM_P2_img, disjoint_insert_right, disjoint_insert_right]
    exact ⟨fun h ↦ ha_fin.2 (hM2a_sub_U5 h), fun h ↦ hbfin_notU5 (hM2a_sub_U5 h),
      disjoint_of_subset_right subset_union_left hDisj_M2a_P2_PC⟩
  have hDisj_MQ23_MP2 : Disjoint (univ.image M_Q23) (univ.image M_P2) := by
    rw [hM_P2_img, disjoint_insert_right, disjoint_insert_right]
    exact ⟨fun h ↦ ha_fin.2 (hMQ23_sub_U5 h), fun h ↦ hbfin_notU5 (hMQ23_sub_U5 h),
      disjoint_of_subset_right subset_union_left hDisj_MQ23_P2_PC⟩
  have hDisj_all_PC :
      Disjoint (univ.image M₂_a ∪ univ.image M_Q23 ∪ univ.image M_P2) (univ.image P_C) := by
    have hP2_PC_disj : Disjoint (univ.image P₂) (univ.image P_C) :=
      (disjoint_of_subset_right (by
        rw [hVP_eq]; exact (subset_union_right.trans subset_union_left).trans
          (subset_union_left.trans subset_union_left)) hPC.2.2.2.2).symm
    rw [disjoint_union_left, disjoint_union_left]
    refine ⟨⟨disjoint_of_subset_right subset_union_right hDisj_M2a_P2_PC,
        disjoint_of_subset_right subset_union_right hDisj_MQ23_P2_PC⟩, ?_⟩
    rw [hM_P2_img, disjoint_insert_left, disjoint_insert_left]
    exact ⟨fun h ↦ ha_fin.2 (hPC_sub_U5 h), fun h ↦ hbfin_notU5 (hPC_sub_U5 h), hP2_PC_disj⟩
  have hUsedA_sub : Used_A ⊆ VP ∪ univ.image P_C ∪ A ∪ B ∪ D_clean ∪ ℬ_A := by
    intro v hv
    rcases mem_insert.mp hv with rfl | hv1
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ hbfin_B))
    · rcases mem_insert.mp hv1 with rfl | hv5
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ ha_fin.1)))
      · exact hUsed₅_sub hv5
  have hUsedA_inter_A : #(Used_A ∩ A) ≤ 4 * #ℬ_A + 34 := by
    have hsub : Used_A ∩ A ⊆ insert a_fin (Used₅ ∩ A) := fun v hv ↦ by
      rw [mem_inter] at hv
      rcases mem_insert.mp hv.1 with rfl | hv1
      · exact False.elim (disjoint_left.mp hAB hv.2 hbfin_B)
      · rcases mem_insert.mp hv1 with rfl | hv5
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_inter.mpr ⟨hv5, hv.2⟩)
    exact (card_le_card hsub).trans ((card_insert_le _ _).trans (Nat.succ_le_succ hUsed₅_interA))
  refine ⟨_, _, _, M₂_a, M_Q23, M_P2, Used_A,
    hkM₂a_ev, hkM₂a_2, hM₂_a, hM2a_0, hM2a_last,
    hk_Q23_odd, hk_Q23_1, hM_Q23, hMQ23_0, hMQ23_last,
    hkMP2_odd, Nat.le_add_left 1 _, hM_P2, by simpa [M_P2] using ha_fin.1,
    (prependVertex_last a_fin (prependVertex b_fin P₂)).trans (prependVertex_last b_fin P₂),
    hUsedA_eq, hVP_BA_cov, hDisj_M2a_MQ23, hDisj_M2a_MP2, hDisj_MQ23_MP2,
    hDisj_all_PC, hUsedA_sub, hUsedA_card, hUsedA_inter_A⟩

/-- **Case 2 (`|A₀| > n / 50`) of Lemma 4.6**: constructs an even-length alternating path `P_A`
in `D.reverse` starting at `P₁ (Fin.last k₁)` and ending at `P₂ (Fin.last k₂)` that covers
`VP ∪ ℬ_A ∪ A`, stays inside `VP ∪ ℬ_A ∪ A ∪ B ∪ D_clean`, and avoids `P_C`. -/
theorem exists_path_PA_case2
    {D : Digraph V} {c₀ K ε δ₁ : ℝ}
    {A₀ B₀ C₀ D₀ A B C D_clean ℬ_A ℬ_C VP : Finset V}
    (ctx : CleanedPartition D c₀ K ε δ₁ A₀ B₀ C₀ D₀ A B C D_clean ℬ_A ℬ_C VP)
    (hA₀_large : (Fintype.card V : ℝ) / 50 < (#A₀ : ℝ))
    {k₁ k₂ k_star k_C : ℕ}
    {P₁ : Fin (k₁ + 1) → V} {P₂ : Fin (k₂ + 1) → V}
    {Pstar : Fin (k_star + 1) → V} {P_C : Fin (k_C + 1) → V}
    (hP₁ : IsAltPath D k₁ P₁ ∧ Odd k₁ ∧ 1 ≤ k₁ ∧ k₁ + 1 ≤ 10 ∧
      P₁ 0 ∈ D_clean ∧ P₁ (Fin.last k₁) ∈ D_clean)
    (hP₂ : IsAltPath D k₂ P₂ ∧ Odd k₂ ∧ 1 ≤ k₂ ∧ k₂ + 1 ≤ 10 ∧
      P₂ 0 ∈ D_clean ∧ P₂ (Fin.last k₂) ∈ D_clean)
    (hPstar : IsAltPath D k_star Pstar ∧ Even k_star ∧ 2 ≤ k_star ∧
      Pstar 0 ∈ D_clean ∧ Pstar (Fin.last k_star) ∈ D_clean)
    (hPstar_BD : univ.image Pstar ⊆ B ∪ D_clean)
    (hVP_eq : VP = univ.image P₁ ∪ univ.image P₂ ∪ univ.image Pstar)
    (hP_disj12 : Disjoint (univ.image P₁) (univ.image P₂))
    (hP_disj1s : Disjoint (univ.image P₁) (univ.image Pstar))
    (hP_disj2s : Disjoint (univ.image P₂) (univ.image Pstar))
    (hPC : IsAltPath D.reverse k_C P_C ∧ Even k_C ∧ 2 ≤ k_C ∧ k_C ≤ 4 * #ℬ_C + 14 ∧
      Disjoint (univ.image P_C) (VP ∪ ℬ_A ∪ A)) :
    ∃ (k_A : ℕ) (P_A : Fin (k_A + 1) → V),
      Even k_A ∧ 2 ≤ k_A ∧
      IsAltPath D.reverse k_A P_A ∧
      P_A 0 = P₁ (Fin.last k₁) ∧
      P_A (Fin.last k_A) = P₂ (Fin.last k₂) ∧
      VP ∪ ℬ_A ∪ A ⊆ univ.image P_A ∧
      univ.image P_A ⊆ VP ∪ ℬ_A ∪ A ∪ B ∪ D_clean ∧
      Disjoint (univ.image P_A) (univ.image P_C) ∧
      #(univ.image Pstar) + #A ≤ #(univ.image P_A ∩ (B ∪ D_clean)) + 4 * #ℬ_A + 38 := by
  classical
  let n : ℝ := (Fintype.card V : ℝ)
  have hn_eq : (Fintype.card V : ℝ) = n := rfl
  obtain ⟨hn_pos, hn_200k, hℬ_le_n, hℬA_le, hℬC_le, hA_lb, hA_ub,
    hB_lb, hC_lb, hD_lb, hδ4⟩ := case2_context_bounds ctx hA₀_large
  obtain ⟨hAB, hAC, hAD, hBC, hBD, hCD⟩ := ctx.part_clean
  obtain ⟨k_M2a, k_Q23, k_MP2, M₂_a, M_Q23, M_P2, Used_A,
      hk_M2a_ev, hk_M2a_2, hM2a, hM2a_0, hM2a_last,
      hk_Q23_odd, hk_Q23_1, hMQ23, hMQ23_0, hMQ23_last,
      hk_MP2_odd, hk_MP2_1, hMP2, hMP2_0, hMP2_last,
      hUsedA_eq, hVP_BA_cov, hDisj_2a_Q23, hDisj_2a_P2, hDisj_Q23_P2,
      hDisj_all_PC, hUsedA_sub, hUsedA_card, hUsedA_interA⟩ :=
    case2_build_phaseA ctx hA₀_large hP₁ hP₂ hPstar hPstar_BD hVP_eq
      hP_disj12 hP_disj1s hP_disj2s hPC
  rw [hn_eq] at hUsedA_card
  let R_A : Finset V := A \ Used_A
  have hRA_lb : 4 ≤ #R_A := by
    have h1 : #A ≤ #R_A + #(Used_A ∩ A) := by
      have hs : A ⊆ R_A ∪ (Used_A ∩ A) := fun v hv ↦ by
        by_cases hvu : v ∈ Used_A
        · exact mem_union_right _ (mem_inter.mpr ⟨hvu, hv⟩)
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hv, hvu⟩)
      exact (card_le_card hs).trans (card_union_le _ _)
    have hAr : (3800 : ℝ) < (#A : ℝ) - (4 * (#ℬ_A : ℝ) + 34) := by linarith
    have hAnat : 3800 + (4 * #ℬ_A + 34) ≤ #A := Nat.cast_le (α := ℝ).mp (by push_cast; linarith)
    omega
  have hA_le_RA : #A ≤ #R_A + 4 * #ℬ_A + 34 := by
    have h1 : #A ≤ #R_A + #(Used_A ∩ A) := by
      have hs : A ⊆ R_A ∪ (Used_A ∩ A) := fun v hv ↦ by
        by_cases hvu : v ∈ Used_A
        · exact mem_union_right _ (mem_inter.mpr ⟨hvu, hv⟩)
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hv, hvu⟩)
      exact (card_le_card hs).trans (card_union_le _ _)
    omega
  obtain ⟨R₁, hR₁_sub, hR₁_card⟩ := exists_subset_card_eq (Nat.div_le_self #R_A 2)
  let R₂ : Finset V := R_A \ R₁
  have hR₂_card : #R₂ + #R₁ = #R_A := card_sdiff_add_card_eq_card hR₁_sub
  have hR₁_ge2 : 2 ≤ #R₁ := by omega
  have hR₂_ge2 : 2 ≤ #R₂ := by omega
  have hR₁_ub : (#R₁ : ℝ) ≤ 51 * n / 400 := by
    have h1 : #R₁ ≤ #A / 2 := by
      rw [hR₁_card]; exact Nat.div_le_div_right (card_le_card sdiff_subset)
    have h2 : (#R₁ : ℝ) ≤ (#A : ℝ) / 2 := by
      rw [le_div_iff₀ (by norm_num)]
      exact_mod_cast (by omega : #R₁ * 2 ≤ #A)
    linarith
  have hR₂_ub : (#R₂ : ℝ) ≤ 51 * n / 400 + 1 := by
    have h1 : #R₂ ≤ #R₁ + 1 := by omega
    have h2 : (#R₂ : ℝ) ≤ (#R₁ : ℝ) + 1 := by exact_mod_cast h1
    linarith
  have hR₁_A : R₁ ⊆ A := hR₁_sub.trans sdiff_subset
  have hR₂_A : R₂ ⊆ A := sdiff_subset.trans sdiff_subset
  have hDisj_U_R₁ : Disjoint Used_A R₁ :=
    disjoint_of_subset_right hR₁_sub disjoint_sdiff_self_right
  -- Step 1 of Phase B: P_AD covering R₁ on (A, D_clean) in D.reverse
  obtain ⟨k_AD, P_AD, hkAD_ev, hkAD_2, hkAD_eq, hP_AD, hPAD_0, hPAD_last,
      hR₁_cov, hP_AD_sub, hP_AD_disj⟩ :=
    exists_exactCover_altChain (D := D.reverse) hAD hR₁_A hDisj_U_R₁ hR₁_ge2
      (fun a₁ ha₁ a₂ ha₂ ↦ by
        have hc := ctx.commonIn_DA (hR₁_A ha₁) (hR₁_A ha₂)
        rw [hn_eq] at hc
        have hUY : (#(Used_A ∩ D_clean) : ℝ) ≤ (#Used_A : ℝ) :=
          Nat.cast_le.mpr (card_le_card inter_subset_left)
        have hnat : ((#R₁ + #(Used_A ∩ D_clean) + 1 : ℕ) : ℝ) ≤
            (#(inNeighborsIn D a₁ D_clean ∩ inNeighborsIn D a₂ D_clean) : ℝ) := by
          push_cast; linarith
        simpa only [outNeighborsIn_reverse] using Nat.cast_le.mp hnat)
  have hPAD_D_card : #(univ.image P_AD ∩ D_clean) = #R₁ - 1 :=
    card_inter_exactCover_altChain hAD hR₁_A hR₁_ge2 hkAD_eq hP_AD hR₁_cov hP_AD_sub
  let U₁ : Finset V := Used_A ∪ univ.image P_AD
  have hU₁_D_ub : (#(U₁ ∩ D_clean) : ℝ) ≤ n / 230 + (4 / 10000) * n + 51 * n / 400 + 31 := by
    have hsub : U₁ ∩ D_clean ⊆ Used_A ∪ (univ.image P_AD ∩ D_clean) := by
      intro x hx
      rw [mem_inter] at hx
      rcases mem_union.mp hx.1 with hxU | hxP
      · exact mem_union_left _ hxU
      · exact mem_union_right _ (mem_inter.mpr ⟨hxP, hx.2⟩)
    have h1 : (#(U₁ ∩ D_clean) : ℝ) ≤ (#Used_A : ℝ) + (#(univ.image P_AD ∩ D_clean) : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
    have h2 : (#(univ.image P_AD ∩ D_clean) : ℝ) ≤ (#R₁ : ℝ) := by
      rw [hPAD_D_card]; exact_mod_cast Nat.sub_le #R₁ 1
    linarith
  -- Step 2 of Phase B: pick d_AD1, d_AD2 ∈ D_clean and join M₂_a, P_AD, M_Q23 into M_left
  have hdAD1_ne : ((inNeighborsIn D (M₂_a (Fin.last k_M2a)) D_clean ∩
      inNeighborsIn D (P_AD 0) D_clean) \ U₁).Nonempty := by
    have hc := ctx.commonIn_DA hM2a_last (hR₁_A hPAD_0)
    rw [hn_eq] at hc
    exact nonempty_sdiff_of_inter_lt (fun _ h ↦ (mem_inNeighborsIn_iff.mp (mem_inter.mp h).1).1)
      (Nat.cast_lt (α := ℝ).mp (by linarith))
  obtain ⟨d_AD1, hdAD1⟩ := hdAD1_ne
  rw [mem_sdiff, mem_inter, mem_inNeighborsIn_iff, mem_inNeighborsIn_iff] at hdAD1
  obtain ⟨⟨⟨hdAD1_D, hdAD1_M2a⟩, ⟨_, hdAD1_PAD⟩⟩, hdAD1_notU1⟩ := hdAD1
  have hdAD2_ne : ((inNeighborsIn D (P_AD (Fin.last k_AD)) D_clean ∩
      inNeighborsIn D (M_Q23 0) D_clean) \ insert d_AD1 U₁).Nonempty := by
    have hc := ctx.commonIn_DA (hR₁_A hPAD_last) hMQ23_0
    rw [hn_eq] at hc
    have hci : (#((insert d_AD1 U₁) ∩ D_clean) : ℝ) ≤ (#(U₁ ∩ D_clean) : ℝ) + 1 := by
      exact_mod_cast (card_insert_inter_le (a := d_AD1) (U := U₁) (Y := D_clean))
    exact nonempty_sdiff_of_inter_lt (fun _ h ↦ (mem_inNeighborsIn_iff.mp (mem_inter.mp h).1).1)
      (Nat.cast_lt (α := ℝ).mp (by linarith))
  obtain ⟨d_AD2, hdAD2⟩ := hdAD2_ne
  rw [mem_sdiff, mem_insert, not_or, mem_inter, mem_inNeighborsIn_iff,
    mem_inNeighborsIn_iff] at hdAD2
  obtain ⟨⟨⟨hdAD2_D, hdAD2_PAD⟩, ⟨_, hdAD2_Q23⟩⟩, hdAD2_ne1, hdAD2_notU1⟩ := hdAD2
  have hM2a_sub_UA : univ.image M₂_a ⊆ Used_A := by
    rw [hUsedA_eq]; exact subset_union_right.trans (subset_union_left.trans subset_union_left)
  have hMQ23_sub_UA : univ.image M_Q23 ⊆ Used_A := by
    rw [hUsedA_eq]; exact subset_union_right.trans subset_union_left
  have hMP2_sub_UA : univ.image M_P2 ⊆ Used_A := by
    rw [hUsedA_eq]; exact subset_union_right
  have hM2a_PAD_disj : Disjoint (univ.image M₂_a) (univ.image P_AD) :=
    (disjoint_of_subset_right hM2a_sub_UA hP_AD_disj).symm
  let M_left1 := joinViaOutNeighbor M₂_a P_AD d_AD1
  have hM_left1 : IsAltPath D.reverse ((k_M2a + 1) + k_AD + 1) M_left1 :=
    hM2a.joinVia hk_M2a_ev hP_AD hM2a_PAD_disj
      (fun h ↦ hdAD1_notU1 (mem_union_left _ (hM2a_sub_UA h)))
      (fun h ↦ hdAD1_notU1 (mem_union_right _ h))
      (by simpa [Digraph.reverse_adj] using hdAD1_M2a)
      (by simpa [Digraph.reverse_adj] using hdAD1_PAD)
  have hk_left1_ev : Even ((k_M2a + 1) + k_AD + 1) := by
    obtain ⟨a, ha⟩ := hk_M2a_ev; obtain ⟨b, hb⟩ := hkAD_ev; refine ⟨a + b + 1, by omega⟩
  have hM_left1_img : univ.image M_left1 = insert d_AD1 (univ.image M₂_a) ∪ univ.image P_AD :=
    image_joinViaOutNeighbor M₂_a P_AD d_AD1
  have hM_left1_MQ23_disj : Disjoint (univ.image M_left1) (univ.image M_Q23) := by
    rw [hM_left1_img, disjoint_union_left, disjoint_insert_left]
    exact ⟨⟨fun h ↦ hdAD1_notU1 (mem_union_left _ (hMQ23_sub_UA h)), hDisj_2a_Q23⟩,
      disjoint_of_subset_right hMQ23_sub_UA hP_AD_disj⟩
  let M_left := joinViaOutNeighbor M_left1 M_Q23 d_AD2
  have hM_left : IsAltPath D.reverse (((k_M2a + 1) + k_AD + 1 + 1) + k_Q23 + 1) M_left :=
    hM_left1.joinVia hk_left1_ev hMQ23 hM_left1_MQ23_disj
      (fun h ↦ by
        rw [hM_left1_img, mem_union, mem_insert] at h
        rcases h with (rfl | h2a) | hpad
        · exact hdAD2_ne1 rfl
        · exact hdAD2_notU1 (mem_union_left _ (hM2a_sub_UA h2a))
        · exact hdAD2_notU1 (mem_union_right _ hpad))
      (fun h ↦ hdAD2_notU1 (mem_union_left _ (hMQ23_sub_UA h)))
      (by simpa [M_left1, Digraph.reverse_adj] using hdAD2_PAD)
      (by simpa [Digraph.reverse_adj] using hdAD2_Q23)
  have hk_left_odd : Odd (((k_M2a + 1) + k_AD + 1 + 1) + k_Q23 + 1) := by
    obtain ⟨a, ha⟩ := hk_left1_ev; obtain ⟨b, hb⟩ := hk_Q23_odd; refine ⟨a + b + 1, by omega⟩
  have hM_left_img : univ.image M_left =
      insert d_AD2 (insert d_AD1 (univ.image M₂_a) ∪ univ.image P_AD) ∪ univ.image M_Q23 := by
    rw [image_joinViaOutNeighbor, hM_left1_img]
  -- Step 3 of Phase B: P_AB covering R₂ on (A, B) in D
  let U₂ : Finset V := insert d_AD2 (insert d_AD1 U₁)
  have hU₂_B_sub : U₂ ∩ B ⊆ Used_A := by
    intro v hv
    rw [mem_inter] at hv
    have hvB := hv.2
    rcases mem_insert.mp hv.1 with rfl | hv1
    · exact False.elim (disjoint_left.mp hBD hvB hdAD2_D)
    · rcases mem_insert.mp hv1 with rfl | hv2
      · exact False.elim (disjoint_left.mp hBD hvB hdAD1_D)
      · rcases mem_union.mp hv2 with hvU | hvP
        · exact hvU
        · rcases mem_union.mp (hP_AD_sub hvP) with hR | hD
          · exact False.elim (disjoint_left.mp hAB (hR₁_A hR) hvB)
          · exact False.elim (disjoint_left.mp hBD hvB hD)
  have hU₂_disj_R₂ : Disjoint U₂ R₂ := by
    rw [disjoint_insert_left, disjoint_insert_left, disjoint_union_left]
    refine ⟨fun h ↦ disjoint_left.mp hAD (hR₂_A h) hdAD2_D,
      fun h ↦ disjoint_left.mp hAD (hR₂_A h) hdAD1_D,
      (disjoint_sdiff_self_left : Disjoint R_A Used_A).symm.mono_right sdiff_subset, ?_⟩
    rw [disjoint_left]; intro v hvP hvR2
    rcases mem_union.mp (hP_AD_sub hvP) with hR1 | hD
    · exact (mem_sdiff.mp hvR2).2 hR1
    · exact disjoint_left.mp hAD (hR₂_A hvR2) hD
  obtain ⟨k_AB, P_AB, hkAB_ev, hkAB_2, hkAB_eq, hP_AB, hPAB_0, hPAB_last,
      hR₂_cov, hP_AB_sub, hP_AB_disj⟩ :=
    exists_exactCover_altChain (D := D) hAB hR₂_A hU₂_disj_R₂ hR₂_ge2
      (fun a₁ ha₁ a₂ ha₂ ↦ by
        have hc := ctx.commonOut_AB (hR₂_A ha₁) (hR₂_A ha₂)
        rw [hn_eq] at hc
        have hUY : (#(U₂ ∩ B) : ℝ) ≤ (#Used_A : ℝ) := Nat.cast_le.mpr (card_le_card hU₂_B_sub)
        have hnat : ((#R₂ + #(U₂ ∩ B) + 1 : ℕ) : ℝ) ≤
            (#(outNeighborsIn D a₁ B ∩ outNeighborsIn D a₂ B) : ℝ) := by
          push_cast; linarith
        exact Nat.cast_le.mp hnat)
  have hPAB_B_card : #(univ.image P_AB ∩ B) = #R₂ - 1 :=
    card_inter_exactCover_altChain hAB hR₂_A hR₂_ge2 hkAB_eq hP_AB hR₂_cov hP_AB_sub
  -- Step 4 of Phase B: pick b_AB2, b_AB1 ∈ B and assemble P_A
  let U₃ : Finset V := U₂ ∪ univ.image P_AB
  have hU₃_B_ub : (#(U₃ ∩ B) : ℝ) ≤ n / 230 + (4 / 10000) * n + 51 * n / 400 + 32 := by
    have hsub : U₃ ∩ B ⊆ Used_A ∪ (univ.image P_AB ∩ B) := by
      intro v hv
      rw [mem_inter] at hv
      rcases mem_union.mp hv.1 with hv2 | hvP
      · exact mem_union_left _ (hU₂_B_sub (mem_inter.mpr ⟨hv2, hv.2⟩))
      · exact mem_union_right _ (mem_inter.mpr ⟨hvP, hv.2⟩)
    have h1 : (#(U₃ ∩ B) : ℝ) ≤ (#Used_A : ℝ) + (#(univ.image P_AB ∩ B) : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
    have h2 : (#(univ.image P_AB ∩ B) : ℝ) ≤ (#R₂ : ℝ) := by
      rw [hPAB_B_card]; exact_mod_cast Nat.sub_le #R₂ 1
    linarith
  have hbAB2_ne : ((outNeighborsIn D (P_AB (Fin.last k_AB)) B ∩
      outNeighborsIn D (M_P2 0) B) \ U₃).Nonempty := by
    have hc := ctx.commonOut_AB (hR₂_A hPAB_last) hMP2_0
    rw [hn_eq] at hc
    exact nonempty_sdiff_of_inter_lt (fun _ h ↦ (mem_outNeighborsIn_iff.mp (mem_inter.mp h).1).1)
      (Nat.cast_lt (α := ℝ).mp (by linarith))
  obtain ⟨b_AB2, hbAB2⟩ := hbAB2_ne
  rw [mem_sdiff, mem_inter, mem_outNeighborsIn_iff, mem_outNeighborsIn_iff] at hbAB2
  obtain ⟨⟨⟨hbAB2_B, hbAB2_PAB⟩, ⟨_, hbAB2_MP2⟩⟩, hbAB2_notU3⟩ := hbAB2
  have hbAB1_ne : ((outNeighborsIn D (M_left (Fin.last _)) B ∩
      outNeighborsIn D (P_AB 0) B) \ insert b_AB2 U₃).Nonempty := by
    have hM_left_lastA : M_left (Fin.last (((k_M2a + 1) + k_AD + 1 + 1) + k_Q23 + 1)) ∈ A := by
      simpa [M_left] using hMQ23_last
    have hc := ctx.commonOut_AB hM_left_lastA (hR₂_A hPAB_0)
    rw [hn_eq] at hc
    have hci : (#((insert b_AB2 U₃) ∩ B) : ℝ) ≤ (#(U₃ ∩ B) : ℝ) + 1 := by
      exact_mod_cast (card_insert_inter_le (a := b_AB2) (U := U₃) (Y := B))
    exact nonempty_sdiff_of_inter_lt (fun _ h ↦ (mem_outNeighborsIn_iff.mp (mem_inter.mp h).1).1)
      (Nat.cast_lt (α := ℝ).mp (by linarith))
  obtain ⟨b_AB1, hbAB1⟩ := hbAB1_ne
  rw [mem_sdiff, mem_insert, not_or, mem_inter, mem_outNeighborsIn_iff,
    mem_outNeighborsIn_iff] at hbAB1
  obtain ⟨⟨⟨hbAB1_B, hbAB1_left⟩, ⟨_, hbAB1_PAB⟩⟩, hbAB1_ne2, hbAB1_notU3⟩ := hbAB1
  have hPAB_MP2_disj : Disjoint (univ.image P_AB) (univ.image M_P2) :=
    disjoint_of_subset_right (hMP2_sub_UA.trans (subset_union_left.trans
      ((subset_insert _ _).trans (subset_insert _ _)))) hP_AB_disj
  let P_right := joinViaOutNeighbor P_AB M_P2 b_AB2
  have hP_right : IsAltPath D ((k_AB + 1) + k_MP2 + 1) P_right :=
    hP_AB.joinVia hkAB_ev hMP2 hPAB_MP2_disj
      (fun h ↦ hbAB2_notU3 (mem_union_right _ h))
      (fun h ↦ hbAB2_notU3 (mem_union_left _ (mem_insert_of_mem (mem_insert_of_mem
        (mem_union_left _ (hMP2_sub_UA h))))))
      hbAB2_PAB hbAB2_MP2
  have hk_right_odd : Odd ((k_AB + 1) + k_MP2 + 1) := by
    obtain ⟨a, ha⟩ := hkAB_ev; obtain ⟨b, hb⟩ := hk_MP2_odd; refine ⟨a + b + 1, by omega⟩
  have hP_right_img : univ.image P_right = insert b_AB2 (univ.image P_AB) ∪ univ.image M_P2 :=
    image_joinViaOutNeighbor P_AB M_P2 b_AB2
  have hM_left_sub_U2 : univ.image M_left ⊆ U₂ := by
    rw [hM_left_img]
    exact union_subset (insert_subset (mem_insert_self _ _) (union_subset
        (insert_subset (mem_insert_of_mem (mem_insert_self _ _))
          (hM2a_sub_UA.trans (subset_union_left.trans
            ((subset_insert _ _).trans (subset_insert _ _)))))
        (subset_union_right.trans ((subset_insert _ _).trans (subset_insert _ _)))))
      (hMQ23_sub_UA.trans (subset_union_left.trans
        ((subset_insert _ _).trans (subset_insert _ _))))
  let M_left_b1 := appendVertex M_left b_AB1
  have hM_left_b1 : IsAltPath D.reverse ((((k_M2a + 1) + k_AD + 1 + 1) + k_Q23 + 1) + 1)
      M_left_b1 :=
    hM_left.append_in_of_odd hk_left_odd
      (fun j h ↦ hbAB1_notU3 (mem_union_left _
        (hM_left_sub_U2 (h ▸ mem_image_of_mem M_left (mem_univ j)))))
      (by simpa [Digraph.reverse_adj] using hbAB1_left)
  have hM_left_b1_right_disj : Disjoint (univ.image M_left_b1) (univ.image P_right) := by
    rw [image_appendVertex, hP_right_img, disjoint_insert_left, disjoint_union_right,
      disjoint_insert_right]
    refine ⟨?_, ⟨⟨fun h ↦ hbAB2_notU3 (mem_union_left _ (hM_left_sub_U2 h)),
        (disjoint_of_subset_right hM_left_sub_U2 hP_AB_disj).symm⟩, ?_⟩⟩
    · simp only [mem_union, mem_insert, not_or]
      exact ⟨⟨hbAB1_ne2, fun h ↦ hbAB1_notU3 (mem_union_right _ h)⟩,
        fun h ↦ hbAB1_notU3 (mem_union_left _ (mem_insert_of_mem (mem_insert_of_mem
          (mem_union_left _ (hMP2_sub_UA h)))))⟩
    · rw [hM_left_img, disjoint_union_left, disjoint_insert_left, disjoint_union_left,
        disjoint_insert_left]
      exact ⟨⟨fun h ↦ hdAD2_notU1 (mem_union_left _ (hMP2_sub_UA h)),
          ⟨⟨fun h ↦ hdAD1_notU1 (mem_union_left _ (hMP2_sub_UA h)), hDisj_2a_P2⟩,
          disjoint_of_subset_right hMP2_sub_UA hP_AD_disj⟩⟩, hDisj_Q23_P2⟩
  let P_A := joinAltPaths M_left_b1 P_right
  have hP_A : IsAltPath D.reverse
      (((((k_M2a + 1) + k_AD + 1 + 1) + k_Q23 + 1) + 1) + ((k_AB + 1) + k_MP2 + 1) + 1) P_A :=
    hM_left_b1.join_even_with_dual hk_left_odd.add_one hP_right hM_left_b1_right_disj
      (by simpa [M_left_b1, P_right] using hbAB1_PAB)
  have hkA_ev :
      Even (((((k_M2a + 1) + k_AD + 1 + 1) + k_Q23 + 1) + 1) + ((k_AB + 1) + k_MP2 + 1) + 1) := by
    obtain ⟨a, ha⟩ := hk_left_odd; obtain ⟨b, hb⟩ := hk_right_odd; refine ⟨a + b + 2, by omega⟩
  have hP_A_img : univ.image P_A =
      insert b_AB1 (insert d_AD2 (insert d_AD1 (univ.image M₂_a) ∪ univ.image P_AD) ∪
        univ.image M_Q23) ∪ (insert b_AB2 (univ.image P_AB) ∪ univ.image M_P2) := by
    rw [image_joinAltPaths, image_appendVertex, hM_left_img, hP_right_img]
  have hM_sub_PA : univ.image M₂_a ∪ univ.image M_Q23 ∪ univ.image M_P2 ⊆ univ.image P_A := by
    intro v hv
    rw [hP_A_img]
    simp only [mem_union] at hv
    rcases hv with (h2a | hQ23) | hP2
    · exact mem_union_left _ (mem_insert_of_mem (mem_union_left _ (mem_insert_of_mem
        (mem_union_left _ (mem_insert_of_mem h2a)))))
    · exact mem_union_left _ (mem_insert_of_mem (mem_union_right _ hQ23))
    · exact mem_union_right _ (mem_union_right _ hP2)
  have hP_A_cov : VP ∪ ℬ_A ∪ A ⊆ univ.image P_A := by
    intro v hv
    rcases mem_union.mp hv with hvVB | hvA
    · exact hM_sub_PA (hVP_BA_cov hvVB)
    · by_cases hvu : v ∈ Used_A
      · rw [hUsedA_eq] at hvu
        simp only [mem_union] at hvu
        rcases hvu with ((hvPC | h2a) | hQ23) | hP2
        · exact False.elim (disjoint_left.mp hPC.2.2.2.2 hvPC (mem_union_right _ hvA))
        · exact hM_sub_PA (mem_union_left _ (mem_union_left _ h2a))
        · exact hM_sub_PA (mem_union_left _ (mem_union_right _ hQ23))
        · exact hM_sub_PA (mem_union_right _ hP2)
      · have hvR : v ∈ R_A := mem_sdiff.mpr ⟨hvA, hvu⟩
        by_cases h1 : v ∈ R₁
        · rw [hP_A_img]
          exact mem_union_left _ (mem_insert_of_mem (mem_union_left _ (mem_insert_of_mem
            (mem_union_right _ (hR₁_cov h1)))))
        · rw [hP_A_img]
          exact mem_union_right _ (mem_union_left _ (mem_insert_of_mem
            (hR₂_cov (mem_sdiff.mpr ⟨hvR, h1⟩))))
  have hP_A_sub : univ.image P_A ⊆ VP ∪ ℬ_A ∪ A ∪ B ∪ D_clean := by
    have hUA_clean : Used_A \ univ.image P_C ⊆ VP ∪ ℬ_A ∪ A ∪ B ∪ D_clean := by
      intro v hv
      have h1 := hUsedA_sub (mem_sdiff.mp hv).1
      simp only [mem_union] at h1 ⊢
      rcases h1 with ((((hVP | hPC) | hA) | hB) | hD) | hℬ
      · exact Or.inl (Or.inl (Or.inl (Or.inl hVP)))
      · exact False.elim ((mem_sdiff.mp hv).2 hPC)
      · exact Or.inl (Or.inl (Or.inr hA))
      · exact Or.inl (Or.inr hB)
      · exact Or.inr hD
      · exact Or.inl (Or.inl (Or.inl (Or.inr hℬ)))
    have hM_clean : univ.image M₂_a ∪ univ.image M_Q23 ∪ univ.image M_P2 ⊆
        VP ∪ ℬ_A ∪ A ∪ B ∪ D_clean := by
      intro v hv
      refine hUA_clean (mem_sdiff.mpr ⟨?_, fun hPC ↦ disjoint_left.mp hDisj_all_PC hv hPC⟩)
      rw [hUsedA_eq]
      simp only [mem_union] at hv
      rcases hv with (h | h) | h
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ h))
      · exact mem_union_left _ (mem_union_right _ h)
      · exact mem_union_right _ h
    rw [hP_A_img]
    intro v hv
    simp only [mem_union, mem_insert] at hv
    rcases hv with (rfl | (rfl | (rfl | h2a) | hPAD) | hQ23) | ((rfl | hPAB) | hP2)
    · exact mem_union_left _ (mem_union_right _ hbAB1_B)
    · exact mem_union_right _ hdAD2_D
    · exact mem_union_right _ hdAD1_D
    · exact hM_clean (mem_union_left _ (mem_union_left _ h2a))
    · rcases mem_union.mp (hP_AD_sub hPAD) with hR1 | hD
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (hR₁_A hR1)))
      · exact mem_union_right _ hD
    · exact hM_clean (mem_union_left _ (mem_union_right _ hQ23))
    · exact mem_union_left _ (mem_union_right _ hbAB2_B)
    · rcases mem_union.mp (hP_AB_sub hPAB) with hR2 | hB
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (hR₂_A hR2)))
      · exact mem_union_left _ (mem_union_right _ hB)
    · exact hM_clean (mem_union_right _ hP2)
  have hP_A_disj_PC : Disjoint (univ.image P_A) (univ.image P_C) := by
    have hPC_sub_UA : univ.image P_C ⊆ Used_A := by
      rw [hUsedA_eq]; exact subset_union_left.trans (subset_union_left.trans subset_union_left)
    have hPC_sub_U1 : univ.image P_C ⊆ U₁ := hPC_sub_UA.trans subset_union_left
    have hPC_sub_U2 : univ.image P_C ⊆ U₂ :=
      hPC_sub_U1.trans ((subset_insert _ _).trans (subset_insert _ _))
    have hPC_sub_U3 : univ.image P_C ⊆ U₃ := hPC_sub_U2.trans subset_union_left
    rw [hP_A_img, disjoint_union_left, disjoint_insert_left, disjoint_union_left,
      disjoint_insert_left, disjoint_union_left, disjoint_insert_left, disjoint_union_left,
      disjoint_insert_left]
    refine ⟨⟨fun h ↦ hbAB1_notU3 (hPC_sub_U3 h),
        ⟨⟨fun h ↦ hdAD2_notU1 (hPC_sub_U1 h),
          ⟨fun h ↦ hdAD1_notU1 (hPC_sub_U1 h),
            disjoint_of_subset_left (subset_union_left.trans subset_union_left) hDisj_all_PC⟩,
          disjoint_of_subset_right hPC_sub_UA hP_AD_disj⟩,
        disjoint_of_subset_left (subset_union_right.trans subset_union_left) hDisj_all_PC⟩⟩,
      ⟨⟨fun h ↦ hbAB2_notU3 (hPC_sub_U3 h), disjoint_of_subset_right hPC_sub_U2 hP_AB_disj⟩,
        disjoint_of_subset_left subset_union_right hDisj_all_PC⟩⟩
  refine ⟨_, P_A, hkA_ev, by omega, hP_A,
    by simp [P_A, M_left_b1, M_left, M_left1, hM2a_0],
    by simpa [P_A, P_right] using hMP2_last,
    hP_A_cov, hP_A_sub, hP_A_disj_PC, ?_⟩
  -- Cardinality lower bound on univ.image P_A ∩ (B ∪ D_clean)
  have hS1_sub : univ.image Pstar ⊆ univ.image P_A ∩ (B ∪ D_clean) := by
    intro v hv
    refine mem_inter.mpr ⟨hP_A_cov (mem_union_left _ (mem_union_left _ ?_)), hPstar_BD hv⟩
    rw [hVP_eq]; exact mem_union_right _ hv
  have hS2_sub : univ.image P_AD ∩ D_clean ⊆ univ.image P_A ∩ (B ∪ D_clean) := by
    intro v hv
    refine mem_inter.mpr ⟨?_, mem_union_right _ (mem_inter.mp hv).2⟩
    rw [hP_A_img]
    exact mem_union_left _ (mem_insert_of_mem (mem_union_left _ (mem_insert_of_mem
      (mem_union_right _ (mem_inter.mp hv).1))))
  have hS3_sub : univ.image P_AB ∩ B ⊆ univ.image P_A ∩ (B ∪ D_clean) := by
    intro v hv
    refine mem_inter.mpr ⟨?_, mem_union_left _ (mem_inter.mp hv).2⟩
    rw [hP_A_img]
    exact mem_union_right _ (mem_union_left _ (mem_insert_of_mem (mem_inter.mp hv).1))
  have hPs_sub_UA : univ.image Pstar ⊆ Used_A := by
    intro v hv
    have h1 := hVP_BA_cov (mem_union_left _ (by rw [hVP_eq]; exact mem_union_right _ hv))
    rw [hUsedA_eq]
    simp only [mem_union] at h1
    rcases h1 with (h | h) | h
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ h))
    · exact mem_union_left _ (mem_union_right _ h)
    · exact mem_union_right _ h
  have hdisj_12 : Disjoint (univ.image Pstar) (univ.image P_AD ∩ D_clean) :=
    disjoint_left.mpr fun v h1 h2 ↦
      disjoint_left.mp hP_AD_disj (mem_inter.mp h2).1 (hPs_sub_UA h1)
  have hdisj_13 : Disjoint (univ.image Pstar) (univ.image P_AB ∩ B) :=
    disjoint_left.mpr fun v h1 h3 ↦
      disjoint_left.mp hP_AB_disj (mem_inter.mp h3).1
        (mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ (hPs_sub_UA h1))))
  have hdisj_23 : Disjoint (univ.image P_AD ∩ D_clean) (univ.image P_AB ∩ B) :=
    disjoint_left.mpr fun v h2 h3 ↦
      disjoint_left.mp hBD (mem_inter.mp h3).2 (mem_inter.mp h2).2
  have hc := card_le_card (union_subset (union_subset hS1_sub hS2_sub) hS3_sub)
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hdisj_13, hdisj_23⟩),
    card_union_of_disjoint hdisj_12, hPAD_D_card, hPAB_B_card] at hc
  omega

end Case2LargeA

end Papers.arxiv_2511_11302

