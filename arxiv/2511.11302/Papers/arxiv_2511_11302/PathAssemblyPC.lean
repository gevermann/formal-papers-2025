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

public import Papers.arxiv_2511_11302.Defs
public import Papers.arxiv_2511_11302.PathAssemblyHelpers

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2511_11302.Prep

/-!
# Long `(B, D)`-Path `P*`, Partition Cleaning, and Bad-Vertex Path `P_C`

Formalizes the first half of Lemma 4.6 of *Ore-type condition for
antidirected Hamilton cycles in oriented graphs* (`arXiv:2511.11302`):

1. **`exists_long_bipartite_path_BD`**: constructs a long alternating path `P*` of order at least
   `n / 250` between `B₀` and `D₀` consisting solely of `δ₁`-good vertices disjoint from
   `V(P₁) ∪ V(P₂)` with both endpoints in `D₀` as sources.
2. **`CleanedPartition`**: partitions the remaining `δ₁`-bad vertices into `ℬ_A` and `ℬ_C`, removes
   `ℬ_A ∪ ℬ_C` from `(A₀, B₀, C₀, D₀)` to obtain cleaned parts `(A, B, C, D_clean)`, and
   establishes the common-neighbor bounds `(XY)`, `(CD)`, `(DD)`, and `(AD)`.
3. **`exists_path_PC_covering_BC`**: constructs an alternating path `P_C` avoiding
   `V(P₁) ∪ V(P₂) ∪ V(P*) ∪ ℬ_A ∪ A` that covers all of `ℬ_C` and has sink endpoints in `D_clean`.

## Main declarations

- `Papers.arxiv_2511_11302.exists_long_bipartite_path_BD`
- `Papers.arxiv_2511_11302.CleanedPartition`
- `Papers.arxiv_2511_11302.exists_path_PC_covering_BC`

## Source correspondence

- `arXiv:2511.11302`
  `Ore-type_condition_for_antidirected_Hamilton_cycles_in_oriented_graphs.tex`:
  - Section 4 (Lemma 4.6, lines 649–691): `exists_long_bipartite_path_BD`,
    `CleanedPartition`, `(XY)`, `(CD)`, `(DD)`, `(AD)`, and `exists_path_PC_covering_BC`.

## Formalization Notes

None.
-/

public section

open Finset Function

namespace Papers.arxiv_2511_11302

section LongPathAndCleanCtx

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Construct a long bipartite alternating path `P*` between `D₀` and `B₀` on `δ₁`-good vertices
disjoint from `V(P₁) ∪ V(P₂)`, of order `2 * m + 1 ≥ n / 250` and `≤ n / 240`. -/
theorem exists_long_bipartite_path_BD {D : Digraph V} {ε K δ₁ : ℝ}
    {A₀ B₀ C₀ D₀ : Finset V} (hN : IsNicePartition D ε K A₀ B₀ C₀ D₀)
    (hKε : K * ε ≤ 1 / 100) (hδ₁_pos : 0 < δ₁) (hδ₁_le : δ₁ ≤ 1 / 10000)
    (hn_big : 200000 ≤ Fintype.card V)
    {Bad₀ : Finset V}
    (hBad₀_eq : ∀ v, v ∈ Bad₀ ↔ IsBadVertex D δ₁ A₀ B₀ C₀ D₀ v)
    (hBad₀_card : (#Bad₀ : ℝ) ≤ δ₁ * (Fintype.card V : ℝ))
    {k₁ k₂ : ℕ} {P₁ : Fin (k₁ + 1) → V} {P₂ : Fin (k₂ + 1) → V}
    (hk₁ : k₁ + 1 ≤ 10) (hk₂ : k₂ + 1 ≤ 10) :
    let m := Fintype.card V / 500 + 1
    ∃ Pstar : Fin (2 * m + 1) → V,
      Fintype.card V ≤ 250 * (2 * m + 1) ∧
      2 * m + 1 ≤ Fintype.card V / 240 ∧
      IsAltPath D (2 * m) Pstar ∧
      Pstar 0 ∈ D₀ ∧
      Pstar (Fin.last (2 * m)) ∈ D₀ ∧
      univ.image Pstar ⊆ B₀ ∪ D₀ ∧
      (∀ v ∈ univ.image Pstar, IsGoodVertex D δ₁ A₀ B₀ C₀ D₀ v) ∧
      Disjoint (univ.image Pstar) (univ.image P₁ ∪ univ.image P₂) := by
  classical
  intro m
  let n : ℝ := (Fintype.card V : ℝ)
  have hn_eq : (Fintype.card V : ℝ) = n := rfl
  have hn_pos : 0 < n := Nat.cast_pos.mpr (by omega)
  have hn_200k : (200000 : ℝ) ≤ n := Nat.cast_le.mpr hn_big
  let P₁₂ : Finset V := univ.image P₁ ∪ univ.image P₂
  have hP₁₂_card : #P₁₂ ≤ 20 := by
    have h1 : #P₁₂ ≤ #(univ.image P₁) + #(univ.image P₂) := card_union_le _ _
    have h2 : #(univ.image P₁) ≤ 10 :=
      (card_image_le).trans (by rw [card_univ, Fintype.card_fin]; exact hk₁)
    have h3 : #(univ.image P₂) ≤ 10 :=
      (card_image_le).trans (by rw [card_univ, Fintype.card_fin]; exact hk₂)
    omega
  let D_good : Finset V := (D₀ \ Bad₀) \ P₁₂
  let B_good : Finset V := (B₀ \ Bad₀) \ P₁₂
  have hAC_lb : n / 2 - K * ε * n ≤ (#A₀ : ℝ) + (#C₀ : ℝ) := by
    have h := (abs_le.mp hN.card_AC_close).1
    rw [hn_eq] at h
    linarith only [h]
  have hC_lb : n / 5 ≤ (#C₀ : ℝ) := by
    have hAC : (#A₀ : ℝ) ≤ (#C₀ : ℝ) := Nat.cast_le.mpr hN.card_A_le_C
    have hK : K * ε * n ≤ (1 / 100) * n := mul_le_mul_of_nonneg_right hKε hn_pos.le
    linarith
  have hD₀_lb : n / 4 - K * ε * n ≤ (#D₀ : ℝ) := by
    have h := (abs_le.mp hN.card_D_close).1
    rw [hn_eq] at h
    linarith only [h]
  have hB₀_ub : (#B₀ : ℝ) ≤ n / 4 + K * ε * n := by
    have h := (abs_le.mp hN.card_B_close).2
    rw [hn_eq] at h
    linarith only [h]
  have hD₀_ub : (#D₀ : ℝ) ≤ n / 4 + K * ε * n := by
    have h := (abs_le.mp hN.card_D_close).2
    rw [hn_eq] at h
    linarith only [h]
  have hD_good_lb : n / 5 ≤ (#D_good : ℝ) := by
    have h1 : (#D₀ : ℝ) ≤ (#(D₀ \ Bad₀) : ℝ) + (#Bad₀ : ℝ) := by
      exact_mod_cast card_le_card_sdiff_add_card
    have h2 : (#(D₀ \ Bad₀) : ℝ) ≤ (#D_good : ℝ) + (#P₁₂ : ℝ) := by
      exact_mod_cast card_le_card_sdiff_add_card
    have hP : (#P₁₂ : ℝ) ≤ 20 := Nat.cast_le.mpr hP₁₂_card
    have hK : K * ε * n ≤ (1 / 100) * n := mul_le_mul_of_nonneg_right hKε hn_pos.le
    have hδ : δ₁ * n ≤ (1 / 10000) * n := mul_le_mul_of_nonneg_right hδ₁_le hn_pos.le
    rw [hn_eq] at hBad₀_card
    linarith
  have hD_good_ne : D_good.Nonempty := card_pos.mp (Nat.cast_pos (α := ℝ).mp (by linarith))
  have hB_good_ne : B_good.Nonempty := by
    have hB₀_lb : n / 4 - K * ε * n ≤ (#B₀ : ℝ) := by
      have h := (abs_le.mp hN.card_B_close).1
      rw [hn_eq] at h
      linarith only [h]
    have h1 : (#B₀ : ℝ) ≤ (#(B₀ \ Bad₀) : ℝ) + (#Bad₀ : ℝ) := by
      exact_mod_cast card_le_card_sdiff_add_card
    have h2 : (#(B₀ \ Bad₀) : ℝ) ≤ (#B_good : ℝ) + (#P₁₂ : ℝ) := by
      exact_mod_cast card_le_card_sdiff_add_card
    have hP : (#P₁₂ : ℝ) ≤ 20 := Nat.cast_le.mpr hP₁₂_card
    have hK : K * ε * n ≤ (1 / 100) * n := mul_le_mul_of_nonneg_right hKε hn_pos.le
    have hδ : δ₁ * n ≤ (1 / 10000) * n := mul_le_mul_of_nonneg_right hδ₁_le hn_pos.le
    rw [hn_eq] at hBad₀_card
    exact card_pos.mp (Nat.cast_pos (α := ℝ).mp (by linarith))
  have hd_out_good : ∀ d ∈ D_good, n / 12 ≤ (outDegreeIn D d B_good : ℝ) := by
    intro d hd
    have hdD : d ∈ D₀ := (mem_sdiff.mp (mem_sdiff.mp hd).1).1
    have hd_notBad : d ∉ Bad₀ := (mem_sdiff.mp (mem_sdiff.mp hd).1).2
    have hgood : IsGoodVertex D δ₁ A₀ B₀ C₀ D₀ d := by
      by_contra hnb; exact hd_notBad ((hBad₀_eq d).mpr hnb)
    have hdB : (#C₀ : ℝ) / 2 - δ₁ * n ≤ (outDegreeIn D d B₀ : ℝ) := (hgood.2.2.2 hdD).1
    have h1 : (outDegreeIn D d B₀ : ℝ) ≤
        (outDegreeIn D d (B₀ \ Bad₀) : ℝ) + (#Bad₀ : ℝ) := by
      exact_mod_cast outDegreeIn_sdiff_le D d B₀ Bad₀
    have h2 : (outDegreeIn D d (B₀ \ Bad₀) : ℝ) ≤
        (outDegreeIn D d B_good : ℝ) + (#P₁₂ : ℝ) := by
      exact_mod_cast outDegreeIn_sdiff_le D d (B₀ \ Bad₀) P₁₂
    have hP : (#P₁₂ : ℝ) ≤ 20 := Nat.cast_le.mpr hP₁₂_card
    have hδ : δ₁ * n ≤ (1 / 10000) * n := mul_le_mul_of_nonneg_right hδ₁_le hn_pos.le
    rw [hn_eq] at hBad₀_card
    linarith
  let G_bip : SimpleGraph (D_good ⊕ B_good) :=
    { Adj := fun x y ↦ match x, y with
        | Sum.inl d, Sum.inr b => D.Adj d.1 b.1
        | Sum.inr b, Sum.inl d => D.Adj d.1 b.1
        | _, _ => False
      symm := ⟨fun x y h ↦ by cases x <;> cases y <;> exact h⟩
      loopless := ⟨fun x h ↦ by cases x <;> exact h⟩ }
  have : Nonempty (D_good ⊕ B_good) := ⟨Sum.inl ⟨hD_good_ne.choose, hD_good_ne.choose_spec⟩⟩
  have hcard_bip : (Fintype.card (D_good ⊕ B_good) : ℝ) ≤ 3 * n / 5 := by
    simp only [Fintype.card_sum, Fintype.card_coe, Nat.cast_add]
    have hD_le : (#D_good : ℝ) ≤ (#D₀ : ℝ) :=
      Nat.cast_le.mpr (card_le_card (sdiff_subset.trans sdiff_subset))
    have hB_le : (#B_good : ℝ) ≤ (#B₀ : ℝ) :=
      Nat.cast_le.mpr (card_le_card (sdiff_subset.trans sdiff_subset))
    have hK : K * ε * n ≤ (1 / 100) * n := mul_le_mul_of_nonneg_right hKε hn_pos.le
    linarith
  have hedge_bip : (n / 5) * (n / 12) ≤ 2 * (G_bip.edgeFinset.card : ℝ) := by
    have hsum : ∑ d : D_good, outDegreeIn D d.1 B_good ≤ 2 * G_bip.edgeFinset.card := by
      calc ∑ d : D_good, outDegreeIn D d.1 B_good
          ≤ ∑ d : D_good, G_bip.degree (Sum.inl d) := by
            refine sum_le_sum fun d _ ↦ ?_
            let f : {b : V // b ∈ outNeighborsIn D d.1 B_good} → D_good ⊕ B_good :=
              fun b ↦ Sum.inr ⟨b.1, (mem_outNeighborsIn_iff.mp b.2).1⟩
            have hfinj : Function.Injective f := fun a b h ↦ by
              dsimp [f] at h
              exact Subtype.ext (congrArg (Subtype.val : B_good → V) (Sum.inr.inj h))
            have hsub : (outNeighborsIn D d.1 B_good).attach.image f ⊆
                G_bip.neighborFinset (Sum.inl d) := by
              intro z hz
              rcases mem_image.mp hz with ⟨b, _, rfl⟩
              rw [SimpleGraph.mem_neighborFinset]
              exact (mem_outNeighborsIn_iff.mp b.2).2
            calc outDegreeIn D d.1 B_good
                = #((outNeighborsIn D d.1 B_good).attach) := by rw [outDegreeIn_def, card_attach]
              _ = #((outNeighborsIn D d.1 B_good).attach.image f) :=
                  (card_image_of_injective _ hfinj).symm
              _ ≤ #(G_bip.neighborFinset (Sum.inl d)) := card_le_card hsub
              _ = G_bip.degree (Sum.inl d) := by
                  simp [SimpleGraph.degree, SimpleGraph.neighborFinset]
        _ ≤ ∑ x : D_good ⊕ B_good, G_bip.degree x := by
            rw [Fintype.sum_sum_type]
            exact Nat.le_add_right _ _
        _ = 2 * G_bip.edgeFinset.card := G_bip.sum_degrees_eq_twice_card_edges
    have hsum_r : ((∑ d : D_good, outDegreeIn D d.1 B_good : ℕ) : ℝ) ≤
        2 * (G_bip.edgeFinset.card : ℝ) := by exact_mod_cast hsum
    have hlb : (n / 5) * (n / 12) ≤
        ((∑ d : D_good, outDegreeIn D d.1 B_good : ℕ) : ℝ) := by
      push_cast
      calc (n / 5) * (n / 12)
          ≤ (#D_good : ℝ) * (n / 12) := mul_le_mul_of_nonneg_right hD_good_lb (by positivity)
        _ = ∑ _d : D_good, (n / 12) := by
            rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
        _ ≤ ∑ d : D_good, (outDegreeIn D d.1 B_good : ℝ) :=
            sum_le_sum fun d _ ↦ hd_out_good d.1 d.2
    linarith
  obtain ⟨S', hS'_ne, hS'_deg⟩ := exists_subgraph_minDegree_ge_avg G_bip
  have hS'_min : ∀ v ∈ S', 2 * m + 2 ≤ #(S'.filter (fun w ↦ G_bip.Adj v w)) := by
    intro v hv
    have havg := hS'_deg v hv
    have h72 : n / 72 ≤ (G_bip.edgeFinset.card : ℝ) / (Fintype.card (D_good ⊕ B_good) : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
      have hmul : (n / 72) * (Fintype.card (D_good ⊕ B_good) : ℝ) ≤
          (n / 72) * (3 * n / 5) :=
        mul_le_mul_of_nonneg_left hcard_bip (by positivity)
      have hquad : (n / 72) * (3 * n / 5) = (1 / 120) * n ^ 2 := by ring
      have hquad2 : (n / 5) * (n / 12) = (1 / 60) * n ^ 2 := by ring
      linarith
    have hm_r : ((2 * m + 2 : ℕ) : ℝ) ≤ n / 250 + 5 := by
      have hdiv : ((Fintype.card V / 500 : ℕ) : ℝ) ≤ n / 500 := by
        rw [le_div_iff₀ (by norm_num), ← hn_eq]
        exact_mod_cast Nat.div_mul_le_self (Fintype.card V) 500
      dsimp [m]; push_cast; linarith
    exact_mod_cast (by linarith : ((2 * m + 2 : ℕ) : ℝ) ≤
      (#(S'.filter (fun w ↦ G_bip.Adj v w)) : ℝ))
  let U' : Finset V := univ.filter (fun u ↦ ∃ hu : u ∈ D_good, Sum.inl ⟨u, hu⟩ ∈ S')
  let W' : Finset V := univ.filter (fun w ↦ ∃ hw : w ∈ B_good, Sum.inr ⟨w, hw⟩ ∈ S')
  have hU'_sub : U' ⊆ D_good := fun u hu ↦ (mem_filter.mp hu).2.choose
  have hW'_sub : W' ⊆ B_good := fun w hw ↦ (mem_filter.mp hw).2.choose
  have hU'_deg : ∀ u ∈ U', 2 * m + 2 ≤ outDegreeIn D u W' := by
    intro u hu
    obtain ⟨huD, hu_supp⟩ := (mem_filter.mp hu).2
    have hdeg := hS'_min (Sum.inl ⟨u, huD⟩) hu_supp
    have hsub : (S'.filter (fun w ↦ G_bip.Adj (Sum.inl ⟨u, huD⟩) w)).image
        (fun x ↦ match x with | Sum.inl d => d.1 | Sum.inr b => b.1) ⊆ outNeighborsIn D u W' := by
      intro w hw
      rcases mem_image.mp hw with ⟨y, hy, rfl⟩
      rw [mem_filter] at hy
      cases y with
      | inl d => exact False.elim hy.2
      | inr b =>
        rw [mem_outNeighborsIn_iff]
        exact ⟨mem_filter.mpr ⟨mem_univ _, b.2, hy.1⟩, hy.2⟩
    have hinj : Set.InjOn
        (fun x : D_good ⊕ B_good ↦ match x with | Sum.inl d => d.1 | Sum.inr b => b.1)
        (S'.filter (fun w ↦ G_bip.Adj (Sum.inl ⟨u, huD⟩) w)) := by
      intro x hx y hy hxy
      rw [mem_coe, mem_filter] at hx hy
      cases x with
      | inl _ => exact False.elim hx.2
      | inr bx =>
        cases y with
        | inl _ => exact False.elim hy.2
        | inr by' =>
          dsimp at hxy; exact congrArg Sum.inr (Subtype.ext hxy)
    rw [outDegreeIn_def]
    calc 2 * m + 2 ≤ #(S'.filter (fun w ↦ G_bip.Adj (Sum.inl ⟨u, huD⟩) w)) := hdeg
      _ = #((S'.filter (fun w ↦ G_bip.Adj (Sum.inl ⟨u, huD⟩) w)).image
            (fun x ↦ match x with | Sum.inl d => d.1 | Sum.inr b => b.1)) :=
          (card_image_of_injOn hinj).symm
      _ ≤ #(outNeighborsIn D u W') := card_le_card hsub
  have hW'_deg : ∀ w ∈ W', 2 * m + 2 ≤ inDegreeIn D w U' := by
    intro w hw
    obtain ⟨hwB, hw_supp⟩ := (mem_filter.mp hw).2
    have hdeg := hS'_min (Sum.inr ⟨w, hwB⟩) hw_supp
    have hsub : (S'.filter (fun x ↦ G_bip.Adj (Sum.inr ⟨w, hwB⟩) x)).image
        (fun x ↦ match x with | Sum.inl d => d.1 | Sum.inr b => b.1) ⊆ inNeighborsIn D w U' := by
      intro u hu
      rcases mem_image.mp hu with ⟨y, hy, rfl⟩
      rw [mem_filter] at hy
      cases y with
      | inr b => exact False.elim hy.2
      | inl d =>
        rw [mem_inNeighborsIn_iff]
        exact ⟨mem_filter.mpr ⟨mem_univ _, d.2, hy.1⟩, hy.2⟩
    have hinj : Set.InjOn
        (fun x : D_good ⊕ B_good ↦ match x with | Sum.inl d => d.1 | Sum.inr b => b.1)
        (S'.filter (fun x ↦ G_bip.Adj (Sum.inr ⟨w, hwB⟩) x)) := by
      intro x hx y hy hxy
      rw [mem_coe, mem_filter] at hx hy
      cases x with
      | inr _ => exact False.elim hx.2
      | inl dx =>
        cases y with
        | inr _ => exact False.elim hy.2
        | inl dy =>
          dsimp at hxy; exact congrArg Sum.inl (Subtype.ext hxy)
    rw [inDegreeIn_def]
    calc 2 * m + 2 ≤ #(S'.filter (fun x ↦ G_bip.Adj (Sum.inr ⟨w, hwB⟩) x)) := hdeg
      _ = #((S'.filter (fun x ↦ G_bip.Adj (Sum.inr ⟨w, hwB⟩) x)).image
            (fun x ↦ match x with | Sum.inl d => d.1 | Sum.inr b => b.1)) :=
          (card_image_of_injOn hinj).symm
      _ ≤ #(inNeighborsIn D w U') := card_le_card hsub
  have hU'_ne : U'.Nonempty := by
    obtain ⟨x, hx⟩ := hS'_ne
    cases x with
    | inl d => exact ⟨d.1, mem_filter.mpr ⟨mem_univ _, d.2, hx⟩⟩
    | inr b =>
      have hw : b.1 ∈ W' := mem_filter.mpr ⟨mem_univ _, b.2, hx⟩
      have hpos : 0 < #(inNeighborsIn D b.1 U') := by
        have := hW'_deg b.1 hw; rw [inDegreeIn_def] at this; omega
      obtain ⟨u, hu⟩ := card_pos.mp hpos
      exact ⟨u, (mem_inNeighborsIn_iff.mp hu).1⟩
  have hUW_disj : Disjoint U' W' :=
    hN.part.disj_BD.symm.mono
      (hU'_sub.trans (sdiff_subset.trans sdiff_subset))
      (hW'_sub.trans (sdiff_subset.trans sdiff_subset))
  obtain ⟨Pstar, hPstar, hPstar0, hPstar_last, hPstar_sub⟩ :=
    exists_bipartite_altPath hUW_disj hU'_ne (by omega : 1 ≤ m) hU'_deg hW'_deg
  refine ⟨Pstar, by dsimp [m]; omega, by dsimp [m]; omega, hPstar,
    (sdiff_subset.trans sdiff_subset) (hU'_sub hPstar0),
    (sdiff_subset.trans sdiff_subset) (hU'_sub hPstar_last), ?_, ?_, ?_⟩
  · intro v hv
    rcases mem_union.mp (hPstar_sub hv) with hu | hw
    · exact mem_union_right _ ((sdiff_subset.trans sdiff_subset) (hU'_sub hu))
    · exact mem_union_left _ ((sdiff_subset.trans sdiff_subset) (hW'_sub hw))
  · intro v hv
    have hv_good : v ∈ D_good ∪ B_good :=
      union_subset_union hU'_sub hW'_sub (hPstar_sub hv)
    have hnot_bad : v ∉ Bad₀ := by
      rcases mem_union.mp hv_good with hd | hb
      · exact (mem_sdiff.mp (mem_sdiff.mp hd).1).2
      · exact (mem_sdiff.mp (mem_sdiff.mp hb).1).2
    by_contra hnb
    exact hnot_bad ((hBad₀_eq v).mpr hnb)
  · rw [disjoint_left]; intro v hv
    have hv_good : v ∈ D_good ∪ B_good :=
      union_subset_union hU'_sub hW'_sub (hPstar_sub hv)
    rcases mem_union.mp hv_good with hd | hb
    · exact (mem_sdiff.mp hd).2
    · exact (mem_sdiff.mp hb).2

/-- Cleaned partition context after constructing `P*` and removing `ℬ_A ∪ ℬ_C` from
`(A₀, B₀, C₀, D₀)`. -/
structure CleanedPartition (D : Digraph V) (c₀ K ε δ₁ : ℝ)
    (A₀ B₀ C₀ D₀ A B C D_clean ℬ_A ℬ_C VP : Finset V) : Prop where
  hc₀ : 0 ≤ c₀
  hK : 0 ≤ K
  hε0 : 0 < ε
  hδ₁_pos : 0 < δ₁
  hδ₁_le : δ₁ ≤ 1 / 10000
  hKε : K * ε ≤ 1 / 100
  hc₀ε : c₀ * ε ≤ 1 / 100
  hD : D.IsOriented
  hn_big : 200000 ≤ Fintype.card V
  hore : (3 / 4 - c₀ * ε) * (Fintype.card V : ℝ) ≤ (oreSum D : ℝ)
  hN : IsNicePartition D ε K A₀ B₀ C₀ D₀
  hVP_card : (#VP : ℝ) ≤ (Fintype.card V : ℝ) / 230
  hℬA_sub : ℬ_A ⊆ univ \ VP
  hℬC_sub : ℬ_C ⊆ univ \ VP
  hℬ_disj : Disjoint ℬ_A ℬ_C
  hℬ_card : (#(ℬ_A ∪ ℬ_C) : ℝ) ≤ δ₁ * (Fintype.card V : ℝ)
  hℬA_spec : ∀ v ∈ ℬ_A,
    (Fintype.card V : ℝ) / 50 < (outDegreeIn D v A₀ : ℝ) ∨
    (Fintype.card V : ℝ) / 50 < (inDegreeIn D v A₀ : ℝ) ∨
    (Fintype.card V : ℝ) / 50 < (inDegreeIn D v D₀ : ℝ)
  hℬC_spec : ∀ v ∈ ℬ_C,
    (Fintype.card V : ℝ) / 200 < (inDegreeIn D v C₀ : ℝ) ∨
    (Fintype.card V : ℝ) / 200 < (outDegreeIn D v C₀ : ℝ) ∨
    (Fintype.card V : ℝ) / 200 < (outDegreeIn D v D₀ : ℝ)
  hrm_exists : ∃ Bad₀ : Finset V,
    ℬ_A ∪ ℬ_C ⊆ Bad₀ ∧ (#Bad₀ : ℝ) ≤ δ₁ * (Fintype.card V : ℝ) ∧
    A = A₀ \ Bad₀ ∧ B = B₀ \ Bad₀ ∧ C = C₀ \ Bad₀ ∧ D_clean = D₀ \ Bad₀
  hgood_clean : ∀ v ∈ A ∪ B ∪ C ∪ D_clean, IsGoodVertex D δ₁ A₀ B₀ C₀ D₀ v

namespace CleanedPartition

variable {D : Digraph V} {c₀ K ε δ₁ : ℝ}
  {A₀ B₀ C₀ D₀ A B C D_clean ℬ_A ℬ_C VP : Finset V}

theorem mem_A₀ (ctx : CleanedPartition D c₀ K ε δ₁ A₀ B₀ C₀ D₀ A B C D_clean ℬ_A ℬ_C VP)
    {v : V} (hv : v ∈ A) : v ∈ A₀ := by
  rcases ctx.hrm_exists with ⟨_, _, _, hA, _⟩
  rw [hA] at hv
  exact (mem_sdiff.mp hv).1

theorem mem_B₀ (ctx : CleanedPartition D c₀ K ε δ₁ A₀ B₀ C₀ D₀ A B C D_clean ℬ_A ℬ_C VP)
    {v : V} (hv : v ∈ B) : v ∈ B₀ := by
  rcases ctx.hrm_exists with ⟨_, _, _, _, hB, _⟩
  rw [hB] at hv
  exact (mem_sdiff.mp hv).1

theorem mem_C₀ (ctx : CleanedPartition D c₀ K ε δ₁ A₀ B₀ C₀ D₀ A B C D_clean ℬ_A ℬ_C VP)
    {v : V} (hv : v ∈ C) : v ∈ C₀ := by
  rcases ctx.hrm_exists with ⟨_, _, _, _, _, hC, _⟩
  rw [hC] at hv
  exact (mem_sdiff.mp hv).1

theorem mem_D₀ (ctx : CleanedPartition D c₀ K ε δ₁ A₀ B₀ C₀ D₀ A B C D_clean ℬ_A ℬ_C VP)
    {v : V} (hv : v ∈ D_clean) : v ∈ D₀ := by
  rcases ctx.hrm_exists with ⟨_, _, _, _, _, _, hD⟩
  rw [hD] at hv
  exact (mem_sdiff.mp hv).1

theorem notMem_ℬ_of_mem_A (ctx : CleanedPartition D c₀ K ε δ₁ A₀ B₀ C₀ D₀ A B C D_clean ℬ_A ℬ_C VP)
    {v : V} (hv : v ∈ A) : v ∉ ℬ_A ∪ ℬ_C := by
  rcases ctx.hrm_exists with ⟨Bad₀, hsub, _, hA, _⟩
  rw [hA] at hv
  exact fun h ↦ (mem_sdiff.mp hv).2 (hsub h)

theorem card_A_le (ctx : CleanedPartition D c₀ K ε δ₁ A₀ B₀ C₀ D₀ A B C D_clean ℬ_A ℬ_C VP) :
    (#A : ℝ) ≤ (#A₀ : ℝ) := by
  rcases ctx.hrm_exists with ⟨_, _, _, hA, _⟩
  rw [hA]; exact Nat.cast_le.mpr (card_le_card sdiff_subset)

theorem card_B_le (ctx : CleanedPartition D c₀ K ε δ₁ A₀ B₀ C₀ D₀ A B C D_clean ℬ_A ℬ_C VP) :
    (#B : ℝ) ≤ (#B₀ : ℝ) := by
  rcases ctx.hrm_exists with ⟨_, _, _, _, hB, _⟩
  rw [hB]; exact Nat.cast_le.mpr (card_le_card sdiff_subset)

theorem card_C_le (ctx : CleanedPartition D c₀ K ε δ₁ A₀ B₀ C₀ D₀ A B C D_clean ℬ_A ℬ_C VP) :
    (#C : ℝ) ≤ (#C₀ : ℝ) := by
  rcases ctx.hrm_exists with ⟨_, _, _, _, _, hC, _⟩
  rw [hC]; exact Nat.cast_le.mpr (card_le_card sdiff_subset)

theorem card_D_le (ctx : CleanedPartition D c₀ K ε δ₁ A₀ B₀ C₀ D₀ A B C D_clean ℬ_A ℬ_C VP) :
    (#D_clean : ℝ) ≤ (#D₀ : ℝ) := by
  rcases ctx.hrm_exists with ⟨_, _, _, _, _, _, hD⟩
  rw [hD]; exact Nat.cast_le.mpr (card_le_card sdiff_subset)

theorem card_A₀_le (ctx : CleanedPartition D c₀ K ε δ₁ A₀ B₀ C₀ D₀ A B C D_clean ℬ_A ℬ_C VP) :
    (#A₀ : ℝ) ≤ (#A : ℝ) + δ₁ * (Fintype.card V : ℝ) := by
  rcases ctx.hrm_exists with ⟨Bad₀, _, hcard, hA, _⟩
  have h1 : (#A₀ : ℝ) ≤ (#A : ℝ) + (#Bad₀ : ℝ) := by
    rw [hA]; exact_mod_cast card_le_card_sdiff_add_card
  linarith

theorem card_B₀_le (ctx : CleanedPartition D c₀ K ε δ₁ A₀ B₀ C₀ D₀ A B C D_clean ℬ_A ℬ_C VP) :
    (#B₀ : ℝ) ≤ (#B : ℝ) + δ₁ * (Fintype.card V : ℝ) := by
  rcases ctx.hrm_exists with ⟨Bad₀, _, hcard, _, hB, _⟩
  have h1 : (#B₀ : ℝ) ≤ (#B : ℝ) + (#Bad₀ : ℝ) := by
    rw [hB]; exact_mod_cast card_le_card_sdiff_add_card
  linarith

theorem card_C₀_le (ctx : CleanedPartition D c₀ K ε δ₁ A₀ B₀ C₀ D₀ A B C D_clean ℬ_A ℬ_C VP) :
    (#C₀ : ℝ) ≤ (#C : ℝ) + δ₁ * (Fintype.card V : ℝ) := by
  rcases ctx.hrm_exists with ⟨Bad₀, _, hcard, _, _, hC, _⟩
  have h1 : (#C₀ : ℝ) ≤ (#C : ℝ) + (#Bad₀ : ℝ) := by
    rw [hC]; exact_mod_cast card_le_card_sdiff_add_card
  linarith

theorem card_D₀_le (ctx : CleanedPartition D c₀ K ε δ₁ A₀ B₀ C₀ D₀ A B C D_clean ℬ_A ℬ_C VP) :
    (#D₀ : ℝ) ≤ (#D_clean : ℝ) + δ₁ * (Fintype.card V : ℝ) := by
  rcases ctx.hrm_exists with ⟨Bad₀, _, hcard, _, _, _, hD⟩
  have h1 : (#D₀ : ℝ) ≤ (#D_clean : ℝ) + (#Bad₀ : ℝ) := by
    rw [hD]; exact_mod_cast card_le_card_sdiff_add_card
  linarith

theorem outDegreeIn_A₀_le (ctx : CleanedPartition D c₀ K ε δ₁ A₀ B₀ C₀ D₀ A B C D_clean ℬ_A ℬ_C VP)
    (v : V) : (outDegreeIn D v A₀ : ℝ) ≤ (outDegreeIn D v A : ℝ) + δ₁ * (Fintype.card V : ℝ) := by
  rcases ctx.hrm_exists with ⟨Bad₀, _, hcard, hA, _⟩
  have h1 : (outDegreeIn D v A₀ : ℝ) ≤ (outDegreeIn D v A : ℝ) + (#Bad₀ : ℝ) := by
    rw [hA]; exact_mod_cast outDegreeIn_sdiff_le D v A₀ Bad₀
  linarith

theorem inDegreeIn_A₀_le (ctx : CleanedPartition D c₀ K ε δ₁ A₀ B₀ C₀ D₀ A B C D_clean ℬ_A ℬ_C VP)
    (v : V) : (inDegreeIn D v A₀ : ℝ) ≤ (inDegreeIn D v A : ℝ) + δ₁ * (Fintype.card V : ℝ) := by
  rcases ctx.hrm_exists with ⟨Bad₀, _, hcard, hA, _⟩
  have h1 : (inDegreeIn D v A₀ : ℝ) ≤ (inDegreeIn D v A : ℝ) + (#Bad₀ : ℝ) := by
    rw [hA]; exact_mod_cast inDegreeIn_sdiff_le D v A₀ Bad₀
  linarith

theorem outDegreeIn_B₀_le (ctx : CleanedPartition D c₀ K ε δ₁ A₀ B₀ C₀ D₀ A B C D_clean ℬ_A ℬ_C VP)
    (v : V) : (outDegreeIn D v B₀ : ℝ) ≤ (outDegreeIn D v B : ℝ) + δ₁ * (Fintype.card V : ℝ) := by
  rcases ctx.hrm_exists with ⟨Bad₀, _, hcard, _, hB, _⟩
  have h1 : (outDegreeIn D v B₀ : ℝ) ≤ (outDegreeIn D v B : ℝ) + (#Bad₀ : ℝ) := by
    rw [hB]; exact_mod_cast outDegreeIn_sdiff_le D v B₀ Bad₀
  linarith

theorem inDegreeIn_B₀_le (ctx : CleanedPartition D c₀ K ε δ₁ A₀ B₀ C₀ D₀ A B C D_clean ℬ_A ℬ_C VP)
    (v : V) : (inDegreeIn D v B₀ : ℝ) ≤ (inDegreeIn D v B : ℝ) + δ₁ * (Fintype.card V : ℝ) := by
  rcases ctx.hrm_exists with ⟨Bad₀, _, hcard, _, hB, _⟩
  have h1 : (inDegreeIn D v B₀ : ℝ) ≤ (inDegreeIn D v B : ℝ) + (#Bad₀ : ℝ) := by
    rw [hB]; exact_mod_cast inDegreeIn_sdiff_le D v B₀ Bad₀
  linarith

theorem outDegreeIn_C₀_le (ctx : CleanedPartition D c₀ K ε δ₁ A₀ B₀ C₀ D₀ A B C D_clean ℬ_A ℬ_C VP)
    (v : V) : (outDegreeIn D v C₀ : ℝ) ≤ (outDegreeIn D v C : ℝ) + δ₁ * (Fintype.card V : ℝ) := by
  rcases ctx.hrm_exists with ⟨Bad₀, _, hcard, _, _, hC, _⟩
  have h1 : (outDegreeIn D v C₀ : ℝ) ≤ (outDegreeIn D v C : ℝ) + (#Bad₀ : ℝ) := by
    rw [hC]; exact_mod_cast outDegreeIn_sdiff_le D v C₀ Bad₀
  linarith

theorem inDegreeIn_C₀_le (ctx : CleanedPartition D c₀ K ε δ₁ A₀ B₀ C₀ D₀ A B C D_clean ℬ_A ℬ_C VP)
    (v : V) : (inDegreeIn D v C₀ : ℝ) ≤ (inDegreeIn D v C : ℝ) + δ₁ * (Fintype.card V : ℝ) := by
  rcases ctx.hrm_exists with ⟨Bad₀, _, hcard, _, _, hC, _⟩
  have h1 : (inDegreeIn D v C₀ : ℝ) ≤ (inDegreeIn D v C : ℝ) + (#Bad₀ : ℝ) := by
    rw [hC]; exact_mod_cast inDegreeIn_sdiff_le D v C₀ Bad₀
  linarith

theorem outDegreeIn_D₀_le (ctx : CleanedPartition D c₀ K ε δ₁ A₀ B₀ C₀ D₀ A B C D_clean ℬ_A ℬ_C VP)
    (v : V) :
    (outDegreeIn D v D₀ : ℝ) ≤ (outDegreeIn D v D_clean : ℝ) + δ₁ * (Fintype.card V : ℝ) := by
  rcases ctx.hrm_exists with ⟨Bad₀, _, hcard, _, _, _, hD⟩
  have h1 : (outDegreeIn D v D₀ : ℝ) ≤ (outDegreeIn D v D_clean : ℝ) + (#Bad₀ : ℝ) := by
    rw [hD]; exact_mod_cast outDegreeIn_sdiff_le D v D₀ Bad₀
  linarith

theorem inDegreeIn_D₀_le (ctx : CleanedPartition D c₀ K ε δ₁ A₀ B₀ C₀ D₀ A B C D_clean ℬ_A ℬ_C VP)
    (v : V) :
    (inDegreeIn D v D₀ : ℝ) ≤ (inDegreeIn D v D_clean : ℝ) + δ₁ * (Fintype.card V : ℝ) := by
  rcases ctx.hrm_exists with ⟨Bad₀, _, hcard, _, _, _, hD⟩
  have h1 : (inDegreeIn D v D₀ : ℝ) ≤ (inDegreeIn D v D_clean : ℝ) + (#Bad₀ : ℝ) := by
    rw [hD]; exact_mod_cast inDegreeIn_sdiff_le D v D₀ Bad₀
  linarith

theorem part_clean (ctx : CleanedPartition D c₀ K ε δ₁ A₀ B₀ C₀ D₀ A B C D_clean ℬ_A ℬ_C VP) :
    Disjoint A B ∧ Disjoint A C ∧ Disjoint A D_clean ∧
    Disjoint B C ∧ Disjoint B D_clean ∧ Disjoint C D_clean := by
  rcases ctx.hrm_exists with ⟨_, _, _, hA, hB, hC, hD⟩
  rw [hA, hB, hC, hD]
  exact ⟨ctx.hN.part.disj_AB.mono sdiff_subset sdiff_subset,
    ctx.hN.part.disj_AC.mono sdiff_subset sdiff_subset,
    ctx.hN.part.disj_AD.mono sdiff_subset sdiff_subset,
    ctx.hN.part.disj_BC.mono sdiff_subset sdiff_subset,
    ctx.hN.part.disj_BD.mono sdiff_subset sdiff_subset,
    ctx.hN.part.disj_CD.mono sdiff_subset sdiff_subset⟩

theorem disj_ℬ_clean (ctx : CleanedPartition D c₀ K ε δ₁ A₀ B₀ C₀ D₀ A B C D_clean ℬ_A ℬ_C VP) :
    Disjoint (ℬ_A ∪ ℬ_C) (A ∪ B ∪ C ∪ D_clean) := by
  rcases ctx.hrm_exists with ⟨Bad₀, hsub, _, hA, hB, hC, hD⟩
  rw [hA, hB, hC, hD, disjoint_left]
  intro v hv hmem
  have hvB := hsub hv
  simp only [mem_union, mem_sdiff] at hmem
  tauto

theorem card_C_lb (ctx : CleanedPartition D c₀ K ε δ₁ A₀ B₀ C₀ D₀ A B C D_clean ℬ_A ℬ_C VP) :
    (Fintype.card V : ℝ) / 5 ≤ (#C : ℝ) := by
  let n : ℝ := (Fintype.card V : ℝ)
  have hn_eq : (Fintype.card V : ℝ) = n := rfl
  have hn_pos : 0 < n := Nat.cast_pos.mpr (by have := ctx.hn_big; omega)
  have hAC : n / 2 - K * ε * n ≤ (#A₀ : ℝ) + (#C₀ : ℝ) := by
    have h := (abs_le.mp ctx.hN.card_AC_close).1
    rw [hn_eq] at h
    linarith only [h]
  have hAC' : (#A₀ : ℝ) ≤ (#C₀ : ℝ) := Nat.cast_le.mpr ctx.hN.card_A_le_C
  have hK : K * ε * n ≤ (1 / 100) * n := mul_le_mul_of_nonneg_right ctx.hKε hn_pos.le
  have hδ : δ₁ * n ≤ (1 / 10000) * n := mul_le_mul_of_nonneg_right ctx.hδ₁_le hn_pos.le
  have h1 := ctx.card_C₀_le
  rw [hn_eq] at h1
  linarith

theorem card_B_bounds (ctx : CleanedPartition D c₀ K ε δ₁ A₀ B₀ C₀ D₀ A B C D_clean ℬ_A ℬ_C VP) :
    (Fintype.card V : ℝ) / 5 ≤ (#B : ℝ) ∧ (#B : ℝ) ≤ 26 * (Fintype.card V : ℝ) / 100 := by
  let n : ℝ := (Fintype.card V : ℝ)
  have hn_eq : (Fintype.card V : ℝ) = n := rfl
  have hn_pos : 0 < n := Nat.cast_pos.mpr (by have := ctx.hn_big; omega)
  have hB_cl := abs_le.mp ctx.hN.card_B_close
  rw [hn_eq] at hB_cl
  have hK : K * ε * n ≤ (1 / 100) * n := mul_le_mul_of_nonneg_right ctx.hKε hn_pos.le
  have hδ : δ₁ * n ≤ (1 / 10000) * n := mul_le_mul_of_nonneg_right ctx.hδ₁_le hn_pos.le
  have h1 := ctx.card_B₀_le
  have h2 := ctx.card_B_le
  rw [hn_eq] at h1
  exact ⟨by linarith [hB_cl.1], by linarith [hB_cl.2]⟩

theorem card_D_lb (ctx : CleanedPartition D c₀ K ε δ₁ A₀ B₀ C₀ D₀ A B C D_clean ℬ_A ℬ_C VP) :
    (Fintype.card V : ℝ) / 5 ≤ (#D_clean : ℝ) := by
  let n : ℝ := (Fintype.card V : ℝ)
  have hn_eq : (Fintype.card V : ℝ) = n := rfl
  have hn_pos : 0 < n := Nat.cast_pos.mpr (by have := ctx.hn_big; omega)
  have hD_cl := (abs_le.mp ctx.hN.card_D_close).1
  rw [hn_eq] at hD_cl
  have hK : K * ε * n ≤ (1 / 100) * n := mul_le_mul_of_nonneg_right ctx.hKε hn_pos.le
  have hδ : δ₁ * n ≤ (1 / 10000) * n := mul_le_mul_of_nonneg_right ctx.hδ₁_le hn_pos.le
  have h1 := ctx.card_D₀_le
  rw [hn_eq] at h1
  linarith

/-- Property `(XY)` for `(C, D_clean)`: any `d₁, d₂ ∈ D_clean` have at least `#C - 4 * δ₁ * n`
common in-neighbors in `C`. -/
theorem commonIn_CD (ctx : CleanedPartition D c₀ K ε δ₁ A₀ B₀ C₀ D₀ A B C D_clean ℬ_A ℬ_C VP)
    {d₁ d₂ : V} (hd₁ : d₁ ∈ D_clean) (hd₂ : d₂ ∈ D_clean) :
    (#C : ℝ) - 4 * δ₁ * (Fintype.card V : ℝ) ≤
      (#(inNeighborsIn D d₁ C ∩ inNeighborsIn D d₂ C) : ℝ) := by
  have hd₁_good := ctx.hgood_clean d₁ (mem_union_right _ hd₁)
  have hd₂_good := ctx.hgood_clean d₂ (mem_union_right _ hd₂)
  have hd₁_D₀ : d₁ ∈ D₀ := ctx.mem_D₀ hd₁
  have hd₂_D₀ : d₂ ∈ D₀ := ctx.mem_D₀ hd₂
  have h1 : (#C₀ : ℝ) - δ₁ * (Fintype.card V : ℝ) ≤ (inDegreeIn D d₁ C₀ : ℝ) :=
    (hd₁_good.2.2.2 hd₁_D₀).2.2.2
  have h2 : (#C₀ : ℝ) - δ₁ * (Fintype.card V : ℝ) ≤ (inDegreeIn D d₂ C₀ : ℝ) :=
    (hd₂_good.2.2.2 hd₂_D₀).2.2.2
  have hs1 := ctx.inDegreeIn_C₀_le d₁
  have hs2 := ctx.inDegreeIn_C₀_le d₂
  have hC_le := ctx.card_C_le
  have hint : (inDegreeIn D d₁ C : ℝ) + (inDegreeIn D d₂ C : ℝ) ≤
      (#(inNeighborsIn D d₁ C ∩ inNeighborsIn D d₂ C) : ℝ) + (#C : ℝ) := by
    exact_mod_cast card_commonInNeighbors_ge D C d₁ d₂
  linarith

/-- Property `(XY)` for `(B, C)`: any `b₁, b₂ ∈ B` have at least `#C - 4 * δ₁ * n` common
out-neighbors in `C`. -/
theorem commonOut_BC (ctx : CleanedPartition D c₀ K ε δ₁ A₀ B₀ C₀ D₀ A B C D_clean ℬ_A ℬ_C VP)
    {b₁ b₂ : V} (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B) :
    (#C : ℝ) - 4 * δ₁ * (Fintype.card V : ℝ) ≤
      (#(outNeighborsIn D b₁ C ∩ outNeighborsIn D b₂ C) : ℝ) := by
  have hb₁_good := ctx.hgood_clean b₁ (mem_union_left _ (mem_union_left _ (mem_union_right _ hb₁)))
  have hb₂_good := ctx.hgood_clean b₂ (mem_union_left _ (mem_union_left _ (mem_union_right _ hb₂)))
  have hb₁_B₀ : b₁ ∈ B₀ := ctx.mem_B₀ hb₁
  have hb₂_B₀ : b₂ ∈ B₀ := ctx.mem_B₀ hb₂
  have h1 : (#C₀ : ℝ) - δ₁ * (Fintype.card V : ℝ) ≤ (outDegreeIn D b₁ C₀ : ℝ) :=
    (hb₁_good.2.1 hb₁_B₀).1
  have h2 : (#C₀ : ℝ) - δ₁ * (Fintype.card V : ℝ) ≤ (outDegreeIn D b₂ C₀ : ℝ) :=
    (hb₂_good.2.1 hb₂_B₀).1
  have hs1 := ctx.outDegreeIn_C₀_le b₁
  have hs2 := ctx.outDegreeIn_C₀_le b₂
  have hC_le := ctx.card_C_le
  have hint : (outDegreeIn D b₁ C : ℝ) + (outDegreeIn D b₂ C : ℝ) ≤
      (#(outNeighborsIn D b₁ C ∩ outNeighborsIn D b₂ C) : ℝ) + (#C : ℝ) := by
    exact_mod_cast card_commonOutNeighbors_ge D C b₁ b₂
  linarith

/-- Property `(XY)` for `(B, C)` in-neighbors: any `c₁, c₂ ∈ C` have at least `#B - 4 * δ₁ * n`
common in-neighbors in `B`. -/
theorem commonIn_BC (ctx : CleanedPartition D c₀ K ε δ₁ A₀ B₀ C₀ D₀ A B C D_clean ℬ_A ℬ_C VP)
    {c₁ c₂ : V} (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C) :
    (#B : ℝ) - 4 * δ₁ * (Fintype.card V : ℝ) ≤
      (#(inNeighborsIn D c₁ B ∩ inNeighborsIn D c₂ B) : ℝ) := by
  have hc₁_good := ctx.hgood_clean c₁ (mem_union_left _ (mem_union_right _ hc₁))
  have hc₂_good := ctx.hgood_clean c₂ (mem_union_left _ (mem_union_right _ hc₂))
  have hc₁_C₀ : c₁ ∈ C₀ := ctx.mem_C₀ hc₁
  have hc₂_C₀ : c₂ ∈ C₀ := ctx.mem_C₀ hc₂
  have h1 : (#B₀ : ℝ) - δ₁ * (Fintype.card V : ℝ) ≤ (inDegreeIn D c₁ B₀ : ℝ) :=
    (hc₁_good.2.2.1 hc₁_C₀).2.2.2
  have h2 : (#B₀ : ℝ) - δ₁ * (Fintype.card V : ℝ) ≤ (inDegreeIn D c₂ B₀ : ℝ) :=
    (hc₂_good.2.2.1 hc₂_C₀).2.2.2
  have hs1 := ctx.inDegreeIn_B₀_le c₁
  have hs2 := ctx.inDegreeIn_B₀_le c₂
  have hB_le := ctx.card_B_le
  have hint : (inDegreeIn D c₁ B : ℝ) + (inDegreeIn D c₂ B : ℝ) ≤
      (#(inNeighborsIn D c₁ B ∩ inNeighborsIn D c₂ B) : ℝ) + (#B : ℝ) := by
    exact_mod_cast card_commonInNeighbors_ge D B c₁ c₂
  linarith

/-- Property `(XY)` for `(C, D_clean)` out-neighbors: any `c₁, c₂ ∈ C` have at least
`#D_clean - 4 * δ₁ * n` common out-neighbors in `D_clean`. -/
theorem commonOut_CD (ctx : CleanedPartition D c₀ K ε δ₁ A₀ B₀ C₀ D₀ A B C D_clean ℬ_A ℬ_C VP)
    {c₁ c₂ : V} (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C) :
    (#D_clean : ℝ) - 4 * δ₁ * (Fintype.card V : ℝ) ≤
      (#(outNeighborsIn D c₁ D_clean ∩ outNeighborsIn D c₂ D_clean) : ℝ) := by
  have hc₁_good := ctx.hgood_clean c₁ (mem_union_left _ (mem_union_right _ hc₁))
  have hc₂_good := ctx.hgood_clean c₂ (mem_union_left _ (mem_union_right _ hc₂))
  have hc₁_C₀ : c₁ ∈ C₀ := ctx.mem_C₀ hc₁
  have hc₂_C₀ : c₂ ∈ C₀ := ctx.mem_C₀ hc₂
  have h1 : (#D₀ : ℝ) - δ₁ * (Fintype.card V : ℝ) ≤ (outDegreeIn D c₁ D₀ : ℝ) :=
    (hc₁_good.2.2.1 hc₁_C₀).2.2.1
  have h2 : (#D₀ : ℝ) - δ₁ * (Fintype.card V : ℝ) ≤ (outDegreeIn D c₂ D₀ : ℝ) :=
    (hc₂_good.2.2.1 hc₂_C₀).2.2.1
  have hs1 := ctx.outDegreeIn_D₀_le c₁
  have hs2 := ctx.outDegreeIn_D₀_le c₂
  have hD_le := ctx.card_D_le
  have hint : (outDegreeIn D c₁ D_clean : ℝ) + (outDegreeIn D c₂ D_clean : ℝ) ≤
      (#(outNeighborsIn D c₁ D_clean ∩ outNeighborsIn D c₂ D_clean) : ℝ) + (#D_clean : ℝ) := by
    exact_mod_cast card_commonOutNeighbors_ge D D_clean c₁ c₂
  linarith

/-- Property `(CD)`: any `c ∈ C` and `d ∈ D_clean` have at least `#C / 2 - 4 * δ₁ * n` common
in-neighbors in `C`. -/
theorem commonIn_CD_mixed (ctx : CleanedPartition D c₀ K ε δ₁ A₀ B₀ C₀ D₀ A B C D_clean ℬ_A ℬ_C VP)
    {c : V} (hc : c ∈ C) {d : V} (hd : d ∈ D_clean) :
    (#C : ℝ) / 2 - 4 * δ₁ * (Fintype.card V : ℝ) ≤
      (#(inNeighborsIn D c C ∩ inNeighborsIn D d C) : ℝ) := by
  have hc_good := ctx.hgood_clean c (mem_union_left _ (mem_union_right _ hc))
  have hd_good := ctx.hgood_clean d (mem_union_right _ hd)
  have hc_C₀ : c ∈ C₀ := ctx.mem_C₀ hc
  have hd_D₀ : d ∈ D₀ := ctx.mem_D₀ hd
  have h1 : (#C₀ : ℝ) / 2 - δ₁ * (Fintype.card V : ℝ) ≤ (inDegreeIn D c C₀ : ℝ) :=
    (hc_good.2.2.1 hc_C₀).2.1
  have h2 : (#C₀ : ℝ) - δ₁ * (Fintype.card V : ℝ) ≤ (inDegreeIn D d C₀ : ℝ) :=
    (hd_good.2.2.2 hd_D₀).2.2.2
  have hs1 := ctx.inDegreeIn_C₀_le c
  have hs2 := ctx.inDegreeIn_C₀_le d
  have hC_le := ctx.card_C_le
  have hint : (inDegreeIn D c C : ℝ) + (inDegreeIn D d C : ℝ) ≤
      (#(inNeighborsIn D c C ∩ inNeighborsIn D d C) : ℝ) + (#C : ℝ) := by
    exact_mod_cast card_commonInNeighbors_ge D C c d
  linarith

/-- Property `(DD)`: any `d₁, d₂ ∈ D_clean` have at least `#C - #B - 4 * δ₁ * n` common
out-neighbors in `B`. -/
theorem commonOut_DD_B (ctx : CleanedPartition D c₀ K ε δ₁ A₀ B₀ C₀ D₀ A B C D_clean ℬ_A ℬ_C VP)
    {d₁ d₂ : V} (hd₁ : d₁ ∈ D_clean) (hd₂ : d₂ ∈ D_clean) :
    (#C : ℝ) - (#B : ℝ) - 4 * δ₁ * (Fintype.card V : ℝ) ≤
      (#(outNeighborsIn D d₁ B ∩ outNeighborsIn D d₂ B) : ℝ) := by
  have hd₁_good := ctx.hgood_clean d₁ (mem_union_right _ hd₁)
  have hd₂_good := ctx.hgood_clean d₂ (mem_union_right _ hd₂)
  have hd₁_D₀ : d₁ ∈ D₀ := ctx.mem_D₀ hd₁
  have hd₂_D₀ : d₂ ∈ D₀ := ctx.mem_D₀ hd₂
  have h1 : (#C₀ : ℝ) / 2 - δ₁ * (Fintype.card V : ℝ) ≤ (outDegreeIn D d₁ B₀ : ℝ) :=
    (hd₁_good.2.2.2 hd₁_D₀).1
  have h2 : (#C₀ : ℝ) / 2 - δ₁ * (Fintype.card V : ℝ) ≤ (outDegreeIn D d₂ B₀ : ℝ) :=
    (hd₂_good.2.2.2 hd₂_D₀).1
  have hs1 := ctx.outDegreeIn_B₀_le d₁
  have hs2 := ctx.outDegreeIn_B₀_le d₂
  have hC_le := ctx.card_C_le
  have hint : (outDegreeIn D d₁ B : ℝ) + (outDegreeIn D d₂ B : ℝ) ≤
      (#(outNeighborsIn D d₁ B ∩ outNeighborsIn D d₂ B) : ℝ) + (#B : ℝ) := by
    exact_mod_cast card_commonOutNeighbors_ge D B d₁ d₂
  linarith

/-- Property `(XY)` for `(A, B)`: any `a₁, a₂ ∈ A` have at least `#B - 4 * δ₁ * n` common
out-neighbors in `B`. -/
theorem commonOut_AB (ctx : CleanedPartition D c₀ K ε δ₁ A₀ B₀ C₀ D₀ A B C D_clean ℬ_A ℬ_C VP)
    {a₁ a₂ : V} (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) :
    (#B : ℝ) - 4 * δ₁ * (Fintype.card V : ℝ) ≤
      (#(outNeighborsIn D a₁ B ∩ outNeighborsIn D a₂ B) : ℝ) := by
  have ha₁_good := ctx.hgood_clean a₁ (mem_union_left _ (mem_union_left _ (mem_union_left _ ha₁)))
  have ha₂_good := ctx.hgood_clean a₂ (mem_union_left _ (mem_union_left _ (mem_union_left _ ha₂)))
  have ha₁_A₀ : a₁ ∈ A₀ := ctx.mem_A₀ ha₁
  have ha₂_A₀ : a₂ ∈ A₀ := ctx.mem_A₀ ha₂
  have h1 : (#B₀ : ℝ) - δ₁ * (Fintype.card V : ℝ) ≤ (outDegreeIn D a₁ B₀ : ℝ) :=
    (ha₁_good.1 ha₁_A₀).2.2.1
  have h2 : (#B₀ : ℝ) - δ₁ * (Fintype.card V : ℝ) ≤ (outDegreeIn D a₂ B₀ : ℝ) :=
    (ha₂_good.1 ha₂_A₀).2.2.1
  have hs1 := ctx.outDegreeIn_B₀_le a₁
  have hs2 := ctx.outDegreeIn_B₀_le a₂
  have hB_le := ctx.card_B_le
  have hint : (outDegreeIn D a₁ B : ℝ) + (outDegreeIn D a₂ B : ℝ) ≤
      (#(outNeighborsIn D a₁ B ∩ outNeighborsIn D a₂ B) : ℝ) + (#B : ℝ) := by
    exact_mod_cast card_commonOutNeighbors_ge D B a₁ a₂
  linarith

/-- Property `(XY)` for `(D_clean, A)` out-neighbors: any `d₁, d₂ ∈ D_clean` have at least
`#A - 4 * δ₁ * n` common out-neighbors in `A`. -/
theorem commonOut_DA (ctx : CleanedPartition D c₀ K ε δ₁ A₀ B₀ C₀ D₀ A B C D_clean ℬ_A ℬ_C VP)
    {d₁ d₂ : V} (hd₁ : d₁ ∈ D_clean) (hd₂ : d₂ ∈ D_clean) :
    (#A : ℝ) - 4 * δ₁ * (Fintype.card V : ℝ) ≤
      (#(outNeighborsIn D d₁ A ∩ outNeighborsIn D d₂ A) : ℝ) := by
  have hd₁_good := ctx.hgood_clean d₁ (mem_union_right _ hd₁)
  have hd₂_good := ctx.hgood_clean d₂ (mem_union_right _ hd₂)
  have hd₁_D₀ : d₁ ∈ D₀ := ctx.mem_D₀ hd₁
  have hd₂_D₀ : d₂ ∈ D₀ := ctx.mem_D₀ hd₂
  have h1 : (#A₀ : ℝ) - δ₁ * (Fintype.card V : ℝ) ≤ (outDegreeIn D d₁ A₀ : ℝ) :=
    (hd₁_good.2.2.2 hd₁_D₀).2.2.1
  have h2 : (#A₀ : ℝ) - δ₁ * (Fintype.card V : ℝ) ≤ (outDegreeIn D d₂ A₀ : ℝ) :=
    (hd₂_good.2.2.2 hd₂_D₀).2.2.1
  have hs1 := ctx.outDegreeIn_A₀_le d₁
  have hs2 := ctx.outDegreeIn_A₀_le d₂
  have hA_le := ctx.card_A_le
  have hint : (outDegreeIn D d₁ A : ℝ) + (outDegreeIn D d₂ A : ℝ) ≤
      (#(outNeighborsIn D d₁ A ∩ outNeighborsIn D d₂ A) : ℝ) + (#A : ℝ) := by
    exact_mod_cast card_commonOutNeighbors_ge D A d₁ d₂
  linarith

/-- Property `(XY)` for `(D_clean, A)` in-neighbors: any `a₁, a₂ ∈ A` have at least
`#D_clean - 4 * δ₁ * n` common in-neighbors in `D_clean`. -/
theorem commonIn_DA (ctx : CleanedPartition D c₀ K ε δ₁ A₀ B₀ C₀ D₀ A B C D_clean ℬ_A ℬ_C VP)
    {a₁ a₂ : V} (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) :
    (#D_clean : ℝ) - 4 * δ₁ * (Fintype.card V : ℝ) ≤
      (#(inNeighborsIn D a₁ D_clean ∩ inNeighborsIn D a₂ D_clean) : ℝ) := by
  have ha₁_good := ctx.hgood_clean a₁ (mem_union_left _ (mem_union_left _ (mem_union_left _ ha₁)))
  have ha₂_good := ctx.hgood_clean a₂ (mem_union_left _ (mem_union_left _ (mem_union_left _ ha₂)))
  have ha₁_A₀ : a₁ ∈ A₀ := ctx.mem_A₀ ha₁
  have ha₂_A₀ : a₂ ∈ A₀ := ctx.mem_A₀ ha₂
  have h1 : (#D₀ : ℝ) - δ₁ * (Fintype.card V : ℝ) ≤ (inDegreeIn D a₁ D₀ : ℝ) :=
    (ha₁_good.1 ha₁_A₀).2.2.2
  have h2 : (#D₀ : ℝ) - δ₁ * (Fintype.card V : ℝ) ≤ (inDegreeIn D a₂ D₀ : ℝ) :=
    (ha₂_good.1 ha₂_A₀).2.2.2
  have hs1 := ctx.inDegreeIn_D₀_le a₁
  have hs2 := ctx.inDegreeIn_D₀_le a₂
  have hD_le := ctx.card_D_le
  have hint : (inDegreeIn D a₁ D_clean : ℝ) + (inDegreeIn D a₂ D_clean : ℝ) ≤
      (#(inNeighborsIn D a₁ D_clean ∩ inNeighborsIn D a₂ D_clean) : ℝ) + (#D_clean : ℝ) := by
    exact_mod_cast card_commonInNeighbors_ge D D_clean a₁ a₂
  linarith

/-- Property `(AD)`: any `a ∈ A` and `d ∈ D_clean` have at least `#A / 2 - 4 * δ₁ * n` common
out-neighbors in `A` and at least `#C / 2 - 4 * δ₁ * n` common out-neighbors in `B`. -/
theorem commonOut_AD (ctx : CleanedPartition D c₀ K ε δ₁ A₀ B₀ C₀ D₀ A B C D_clean ℬ_A ℬ_C VP)
    {a : V} (ha : a ∈ A) {d : V} (hd : d ∈ D_clean) :
    (#A : ℝ) / 2 - 4 * δ₁ * (Fintype.card V : ℝ) ≤
      (#(outNeighborsIn D a A ∩ outNeighborsIn D d A) : ℝ) ∧
    (#C : ℝ) / 2 - 4 * δ₁ * (Fintype.card V : ℝ) ≤
      (#(outNeighborsIn D a B ∩ outNeighborsIn D d B) : ℝ) := by
  have ha_good := ctx.hgood_clean a (mem_union_left _ (mem_union_left _ (mem_union_left _ ha)))
  have hd_good := ctx.hgood_clean d (mem_union_right _ hd)
  have ha_A₀ : a ∈ A₀ := ctx.mem_A₀ ha
  have hd_D₀ : d ∈ D₀ := ctx.mem_D₀ hd
  refine ⟨?_, ?_⟩
  · have h1 : (#A₀ : ℝ) / 2 - δ₁ * (Fintype.card V : ℝ) ≤ (outDegreeIn D a A₀ : ℝ) :=
      (ha_good.1 ha_A₀).1
    have h2 : (#A₀ : ℝ) - δ₁ * (Fintype.card V : ℝ) ≤ (outDegreeIn D d A₀ : ℝ) :=
      (hd_good.2.2.2 hd_D₀).2.2.1
    have hs1 := ctx.outDegreeIn_A₀_le a
    have hs2 := ctx.outDegreeIn_A₀_le d
    have hA_le := ctx.card_A_le
    have hint : (outDegreeIn D a A : ℝ) + (outDegreeIn D d A : ℝ) ≤
        (#(outNeighborsIn D a A ∩ outNeighborsIn D d A) : ℝ) + (#A : ℝ) := by
      exact_mod_cast card_commonOutNeighbors_ge D A a d
    linarith
  · have h1 : (#B₀ : ℝ) - δ₁ * (Fintype.card V : ℝ) ≤ (outDegreeIn D a B₀ : ℝ) :=
      (ha_good.1 ha_A₀).2.2.1
    have h2 : (#C₀ : ℝ) / 2 - δ₁ * (Fintype.card V : ℝ) ≤ (outDegreeIn D d B₀ : ℝ) :=
      (hd_good.2.2.2 hd_D₀).1
    have hs1 := ctx.outDegreeIn_B₀_le a
    have hs2 := ctx.outDegreeIn_B₀_le d
    have hB_le := ctx.card_B_le
    have hC_le := ctx.card_C_le
    have hint : (outDegreeIn D a B : ℝ) + (outDegreeIn D d B : ℝ) ≤
        (#(outNeighborsIn D a B ∩ outNeighborsIn D d B) : ℝ) + (#B : ℝ) := by
      exact_mod_cast card_commonOutNeighbors_ge D B a d
    linarith

end CleanedPartition

/-- Construct the alternating path `P_C` in `D - VP` covering `ℬ_C` with sink endpoints in
`D_clean` and total order `≤ 4 * #ℬ_C + 15`. -/
theorem exists_path_PC_covering_BC {D : Digraph V} {c₀ K ε δ₁ : ℝ}
    {A₀ B₀ C₀ D₀ A B C D_clean ℬ_A ℬ_C VP : Finset V}
    (ctx : CleanedPartition D c₀ K ε δ₁ A₀ B₀ C₀ D₀ A B C D_clean ℬ_A ℬ_C VP) :
    ∃ (k_C : ℕ) (P_C : Fin (k_C + 1) → V),
      Even k_C ∧ 2 ≤ k_C ∧ k_C ≤ 4 * #ℬ_C + 14 ∧
      IsAltPath D.reverse k_C P_C ∧
      P_C 0 ∈ D_clean ∧ P_C (Fin.last k_C) ∈ D_clean ∧
      ℬ_C ⊆ univ.image P_C ∧
      univ.image P_C ⊆ B ∪ C ∪ D_clean ∪ ℬ_C ∧
      Disjoint (univ.image P_C) (VP ∪ ℬ_A ∪ A) := by
  classical
  let n : ℝ := (Fintype.card V : ℝ)
  have hn_eq : (Fintype.card V : ℝ) = n := rfl
  have hn_pos : 0 < n := Nat.cast_pos.mpr (by have := ctx.hn_big; omega)
  have hn_200k : (200000 : ℝ) ≤ n := Nat.cast_le.mpr ctx.hn_big
  have hℬ_le_n : (#(ℬ_A ∪ ℬ_C) : ℝ) ≤ (1 / 10000) * n := by
    have h := ctx.hℬ_card
    rw [hn_eq] at h
    exact h.trans (mul_le_mul_of_nonneg_right ctx.hδ₁_le hn_pos.le)
  have hℬC_le : (#ℬ_C : ℝ) ≤ (1 / 10000) * n :=
    (Nat.cast_le.mpr (card_le_card subset_union_right)).trans hℬ_le_n
  have hC_lb : n / 5 ≤ (#C : ℝ) := ctx.card_C_lb
  have hB_lb : n / 5 ≤ (#B : ℝ) := ctx.card_B_bounds.1
  have hD_lb : n / 5 ≤ (#D_clean : ℝ) := ctx.card_D_lb
  obtain ⟨hAB, hAC, hAD, hBC, hBD, hCD⟩ := ctx.part_clean
  have hℬ_disj_clean := ctx.disj_ℬ_clean
  let ℬ₁ := ℬ_C.filter (fun v ↦ n / 200 < (outDegreeIn D v D₀ : ℝ))
  let ℬ₂ := (ℬ_C \ ℬ₁).filter (fun v ↦ n / 200 < (outDegreeIn D v C₀ : ℝ))
  let ℬ₃ := (ℬ_C \ ℬ₁) \ ℬ₂
  have hℬ_union : ℬ₁ ∪ ℬ₂ ∪ ℬ₃ = ℬ_C := by
    ext v; simp only [ℬ₁, ℬ₂, ℬ₃, mem_union, mem_sdiff, mem_filter]; tauto
  have hℬ₁₂ : Disjoint ℬ₁ ℬ₂ :=
    disjoint_left.mpr fun v h1 h2 ↦ (mem_sdiff.mp (mem_filter.mp h2).1).2 h1
  have hℬ₁₂_₃ : Disjoint (ℬ₁ ∪ ℬ₂) ℬ₃ :=
    disjoint_left.mpr fun v h1 h2 ↦ by
      simp only [ℬ₃, mem_union, mem_sdiff] at h1 h2; tauto
  have hℬ₃_spec : ∀ v ∈ ℬ₃, n / 200 < (inDegreeIn D v C₀ : ℝ) := by
    intro v hv
    simp only [ℬ₃, ℬ₂, ℬ₁, mem_sdiff, mem_filter] at hv
    have hspec := ctx.hℬC_spec v hv.1.1
    rw [hn_eq] at hspec
    rcases hspec with h1 | h2 | h3
    · exact h1
    · exact False.elim (hv.2 ⟨hv.1, h2⟩)
    · exact False.elim (hv.1.2 ⟨hv.1.1, h3⟩)
  let M_all : Finset V := B ∪ C ∪ D_clean ∪ ℬ_C
  let Used₀ : Finset V := VP ∪ ℬ_A
  have hUsed₀_card : (#Used₀ : ℝ) ≤ n / 230 + (1 / 10000) * n := by
    have h1 : (#Used₀ : ℝ) ≤ (#VP : ℝ) + (#ℬ_A : ℝ) := by exact_mod_cast card_union_le _ _
    have h2 : (#ℬ_A : ℝ) ≤ (#(ℬ_A ∪ ℬ_C) : ℝ) :=
      Nat.cast_le.mpr (card_le_card subset_union_left)
    have hvp := ctx.hVP_card
    rw [hn_eq] at hvp
    linarith [hvp]
  have hdisj_from_Used₀ : ∀ {S : Finset V}, S ⊆ M_all → Disjoint S Used₀ →
      Disjoint S (VP ∪ ℬ_A ∪ A) := by
    intro S hS hdisj
    rw [disjoint_left]; intro v hv hmem
    simp only [mem_union] at hmem
    rcases hmem with (hvVP | hvℬA) | hvA
    · exact disjoint_left.mp hdisj hv (mem_union_left _ hvVP)
    · exact disjoint_left.mp hdisj hv (mem_union_right _ hvℬA)
    · have hvM := hS hv
      simp only [M_all, mem_union] at hvM
      rcases hvM with ((hvB | hvC) | hvD) | hvℬC
      · exact disjoint_left.mp hAB hvA hvB
      · exact disjoint_left.mp hAC hvA hvC
      · exact disjoint_left.mp hAD hvA hvD
      · exact disjoint_left.mp hℬ_disj_clean (mem_union_right _ hvℬC)
          (mem_union_left _ (mem_union_left _ (mem_union_left _ hvA)))
  have hℬ₁_sub : ℬ₁ ⊆ ℬ_C := filter_subset _ _
  have hℬ₂_sub : ℬ₂ ⊆ ℬ_C := (filter_subset _ _).trans sdiff_subset
  have hℬ₃_sub : ℬ₃ ⊆ ℬ_C := sdiff_subset.trans sdiff_subset
  have hUsed₀_disj_ℬC : Disjoint Used₀ ℬ_C := by
    rw [disjoint_left]; intro v hv hvℬC
    rcases mem_union.mp hv with hvVP | hvℬA
    · exact (mem_sdiff.mp (ctx.hℬC_sub hvℬC)).2 hvVP
    · exact disjoint_left.mp ctx.hℬ_disj hvℬA hvℬC
  have hcard_ℬ123 : #ℬ₁ + #ℬ₂ + #ℬ₃ = #ℬ_C := by
    have h1 : #(ℬ₁ ∪ ℬ₂ ∪ ℬ₃) = #(ℬ₁ ∪ ℬ₂) + #ℬ₃ := card_union_of_disjoint hℬ₁₂_₃
    have h2 : #(ℬ₁ ∪ ℬ₂) = #ℬ₁ + #ℬ₂ := card_union_of_disjoint hℬ₁₂
    rw [hℬ_union] at h1; omega
  -- Build L₁ covering ℬ₁ in D.reverse with X = D_clean, Y = C
  have hD_clean_ne : (D_clean \ Used₀).Nonempty := by
    rw [← card_pos]
    have h1 : (#D_clean : ℝ) ≤ (#(D_clean \ Used₀) : ℝ) + (#Used₀ : ℝ) := by
      exact_mod_cast card_le_card_sdiff_add_card
    exact Nat.cast_pos (α := ℝ).mp (by linarith)
  obtain ⟨k₁, L₁, hk₁_ev, hk₁_2, hk₁_ub, hL₁, hL₁0, hL₁last, hℬ₁_cov, hL₁_sub, hL₁_disj⟩ :=
    exists_sinkCover_altChain (D := D.reverse) hCD.symm
      (disjoint_of_subset_left hℬ₁_sub (disjoint_left.mpr fun v hv hDC ↦
        disjoint_left.mp hℬ_disj_clean (mem_union_right _ hv)
          (by simp only [mem_union] at hDC ⊢; tauto)))
      (disjoint_of_subset_right hℬ₁_sub hUsed₀_disj_ℬC)
      hD_clean_ne
      (fun v hv ↦ by
        have hvD₀ : n / 200 < (outDegreeIn D v D₀ : ℝ) := (mem_filter.mp hv).2
        have hs := ctx.outDegreeIn_D₀_le v
        have hδ : δ₁ * n ≤ (1 / 10000) * n := mul_le_mul_of_nonneg_right ctx.hδ₁_le hn_pos.le
        rw [hn_eq] at hs
        have h2 : (#ℬ₁ : ℝ) ≤ (#ℬ_C : ℝ) := Nat.cast_le.mpr (card_le_card hℬ₁_sub)
        rw [inDegreeIn_reverse]
        exact_mod_cast (by linarith : (4 * (#ℬ₁ : ℝ) + (#Used₀ : ℝ) + 4) ≤
          (outDegreeIn D v D_clean : ℝ)))
      (fun d₁ hd₁ d₂ hd₂ ↦ by
        have hc := ctx.commonIn_CD hd₁ hd₂
        rw [hn_eq] at hc
        have h2 : (#ℬ₁ : ℝ) ≤ (#ℬ_C : ℝ) := Nat.cast_le.mpr (card_le_card hℬ₁_sub)
        have hδ : 4 * δ₁ * n ≤ (4 / 10000) * n := by
          have := mul_le_mul_of_nonneg_right ctx.hδ₁_le hn_pos.le; linarith
        have hnat : ((4 * #ℬ₁ + #Used₀ + 4 : ℕ) : ℝ) ≤
            (#(inNeighborsIn D d₁ C ∩ inNeighborsIn D d₂ C) : ℝ) := by
          push_cast; linarith
        simpa only [outNeighborsIn_reverse] using Nat.cast_le.mp hnat)
      (fun c₁ hc₁ c₂ hc₂ ↦ by
        have hc := ctx.commonOut_CD hc₁ hc₂
        rw [hn_eq] at hc
        have h2 : (#ℬ₁ : ℝ) ≤ (#ℬ_C : ℝ) := Nat.cast_le.mpr (card_le_card hℬ₁_sub)
        have hδ : 4 * δ₁ * n ≤ (4 / 10000) * n := by
          have := mul_le_mul_of_nonneg_right ctx.hδ₁_le hn_pos.le; linarith
        have hnat : ((4 * #ℬ₁ + #Used₀ + 4 : ℕ) : ℝ) ≤
            (#(outNeighborsIn D c₁ D_clean ∩ outNeighborsIn D c₂ D_clean) : ℝ) := by
          push_cast; linarith
        simpa only [inNeighborsIn_reverse] using Nat.cast_le.mp hnat)
  have hL₁_card : (#(univ.image L₁) : ℝ) ≤ 4 * (#ℬ₁ : ℝ) + 3 := by
    have h1 : #(univ.image L₁) ≤ 4 * #ℬ₁ + 3 := by
      rw [card_image_of_injective univ hL₁.injective, card_univ, Fintype.card_fin]; omega
    exact_mod_cast h1
  -- Build L₂ covering ℬ₂ in D.reverse with X = C, Y = B
  let Used₁ : Finset V := Used₀ ∪ univ.image L₁
  have hUsed₁_card : (#Used₁ : ℝ) ≤ n / 230 + (1 / 10000) * n + 4 * (#ℬ₁ : ℝ) + 3 := by
    have h1 : (#Used₁ : ℝ) ≤ (#Used₀ : ℝ) + (#(univ.image L₁) : ℝ) := by
      exact_mod_cast card_union_le _ _
    linarith
  have hUsed₁_disj_ℬ₂ : Disjoint Used₁ ℬ₂ := by
    rw [disjoint_union_left]
    refine ⟨disjoint_of_subset_right hℬ₂_sub hUsed₀_disj_ℬC, disjoint_left.mpr fun v hv1 hv2 ↦ ?_⟩
    have hvM := hL₁_sub hv1
    simp only [mem_union] at hvM
    rcases hvM with (hvD | hvC) | hvℬ₁
    · exact disjoint_left.mp hℬ_disj_clean (mem_union_right _ (hℬ₂_sub hv2))
        (mem_union_right _ hvD)
    · exact disjoint_left.mp hℬ_disj_clean (mem_union_right _ (hℬ₂_sub hv2))
        (mem_union_left _ (mem_union_right _ hvC))
    · exact disjoint_left.mp hℬ₁₂ hvℬ₁ hv2
  have hC_ne : (C \ Used₁).Nonempty := by
    rw [← card_pos]
    have h1 : (#C : ℝ) ≤ (#(C \ Used₁) : ℝ) + (#Used₁ : ℝ) := by
      exact_mod_cast card_le_card_sdiff_add_card
    have hℬ₁_le : (#ℬ₁ : ℝ) ≤ (#ℬ_C : ℝ) := Nat.cast_le.mpr (card_le_card hℬ₁_sub)
    exact Nat.cast_pos (α := ℝ).mp (by linarith)
  obtain ⟨k₂, L₂, hk₂_ev, hk₂_2, hk₂_ub, hL₂, hL₂0, hL₂last, hℬ₂_cov, hL₂_sub, hL₂_disj⟩ :=
    exists_sinkCover_altChain (D := D.reverse) hBC.symm
      (disjoint_of_subset_left hℬ₂_sub (disjoint_left.mpr fun v hv hCB ↦
        disjoint_left.mp hℬ_disj_clean (mem_union_right _ hv)
          (by simp only [mem_union] at hCB ⊢; tauto)))
      hUsed₁_disj_ℬ₂
      hC_ne
      (fun v hv ↦ by
        have hvC₀ : n / 200 < (outDegreeIn D v C₀ : ℝ) := (mem_filter.mp hv).2
        have hs := ctx.outDegreeIn_C₀_le v
        have hδ : δ₁ * n ≤ (1 / 10000) * n := mul_le_mul_of_nonneg_right ctx.hδ₁_le hn_pos.le
        rw [hn_eq] at hs
        have h2 : (#ℬ₁ : ℝ) + (#ℬ₂ : ℝ) ≤ (#ℬ_C : ℝ) := by
          exact_mod_cast (by omega : #ℬ₁ + #ℬ₂ ≤ #ℬ_C)
        rw [inDegreeIn_reverse]
        exact_mod_cast (by linarith : (4 * (#ℬ₂ : ℝ) + (#Used₁ : ℝ) + 4) ≤
          (outDegreeIn D v C : ℝ)))
      (fun c₁ hc₁ c₂ hc₂ ↦ by
        have hc := ctx.commonIn_BC hc₁ hc₂
        rw [hn_eq] at hc
        have h2 : (#ℬ₁ : ℝ) + (#ℬ₂ : ℝ) ≤ (#ℬ_C : ℝ) := by
          exact_mod_cast (by omega : #ℬ₁ + #ℬ₂ ≤ #ℬ_C)
        have hδ : 4 * δ₁ * n ≤ (4 / 10000) * n := by
          have := mul_le_mul_of_nonneg_right ctx.hδ₁_le hn_pos.le; linarith
        have hnat : ((4 * #ℬ₂ + #Used₁ + 4 : ℕ) : ℝ) ≤
            (#(inNeighborsIn D c₁ B ∩ inNeighborsIn D c₂ B) : ℝ) := by
          push_cast; linarith
        simpa only [outNeighborsIn_reverse] using Nat.cast_le.mp hnat)
      (fun b₁ hb₁ b₂ hb₂ ↦ by
        have hc := ctx.commonOut_BC hb₁ hb₂
        rw [hn_eq] at hc
        have h2 : (#ℬ₁ : ℝ) + (#ℬ₂ : ℝ) ≤ (#ℬ_C : ℝ) := by
          exact_mod_cast (by omega : #ℬ₁ + #ℬ₂ ≤ #ℬ_C)
        have hδ : 4 * δ₁ * n ≤ (4 / 10000) * n := by
          have := mul_le_mul_of_nonneg_right ctx.hδ₁_le hn_pos.le; linarith
        have hnat : ((4 * #ℬ₂ + #Used₁ + 4 : ℕ) : ℝ) ≤
            (#(outNeighborsIn D b₁ C ∩ outNeighborsIn D b₂ C) : ℝ) := by
          push_cast; linarith
        simpa only [inNeighborsIn_reverse] using Nat.cast_le.mp hnat)
  have hL₂_card : (#(univ.image L₂) : ℝ) ≤ 4 * (#ℬ₂ : ℝ) + 3 := by
    have h1 : #(univ.image L₂) ≤ 4 * #ℬ₂ + 3 := by
      rw [card_image_of_injective univ hL₂.injective, card_univ, Fintype.card_fin]; omega
    exact_mod_cast h1
  -- Build L₃ covering ℬ₃ in D with X = C, Y = D_clean, then extend endpoints to d₃, d₄ ∈ D_clean
  let Used₂ : Finset V := Used₁ ∪ univ.image L₂
  have hUsed₂_card : (#Used₂ : ℝ) ≤
      n / 230 + (1 / 10000) * n + 4 * (#ℬ₁ : ℝ) + 4 * (#ℬ₂ : ℝ) + 6 := by
    have h1 : (#Used₂ : ℝ) ≤ (#Used₁ : ℝ) + (#(univ.image L₂) : ℝ) := by
      exact_mod_cast card_union_le _ _
    linarith
  have hUsed₂_disj_ℬ₃ : Disjoint Used₂ ℬ₃ := by
    have hdisj13 : Disjoint (univ.image L₁) ℬ₃ := by
      rw [disjoint_left]; intro v hv1 hv3
      have hvM := hL₁_sub hv1
      simp only [mem_union] at hvM
      rcases hvM with (hvD | hvC) | hvℬ₁
      · exact disjoint_left.mp hℬ_disj_clean (mem_union_right _ (hℬ₃_sub hv3))
          (mem_union_right _ hvD)
      · exact disjoint_left.mp hℬ_disj_clean (mem_union_right _ (hℬ₃_sub hv3))
          (mem_union_left _ (mem_union_right _ hvC))
      · exact (mem_sdiff.mp (mem_sdiff.mp hv3).1).2 hvℬ₁
    have hdisj23 : Disjoint (univ.image L₂) ℬ₃ := by
      rw [disjoint_left]; intro v hv2 hv3
      have hvM := hL₂_sub hv2
      simp only [mem_union] at hvM
      rcases hvM with (hvC | hvB) | hvℬ₂
      · exact disjoint_left.mp hℬ_disj_clean (mem_union_right _ (hℬ₃_sub hv3))
          (mem_union_left _ (mem_union_right _ hvC))
      · exact disjoint_left.mp hℬ_disj_clean (mem_union_right _ (hℬ₃_sub hv3))
          (mem_union_left _ (mem_union_left _ (mem_union_right _ hvB)))
      · exact (mem_sdiff.mp hv3).2 hvℬ₂
    rw [disjoint_union_left, disjoint_union_left]
    exact ⟨⟨disjoint_of_subset_right hℬ₃_sub hUsed₀_disj_ℬC, hdisj13⟩, hdisj23⟩
  have hC_ne₂ : (C \ Used₂).Nonempty := by
    rw [← card_pos]
    have h1 : (#C : ℝ) ≤ (#(C \ Used₂) : ℝ) + (#Used₂ : ℝ) := by
      exact_mod_cast card_le_card_sdiff_add_card
    have hℬ₁₂_le : (#ℬ₁ : ℝ) + (#ℬ₂ : ℝ) ≤ (#ℬ_C : ℝ) := by
      exact_mod_cast (by omega : #ℬ₁ + #ℬ₂ ≤ #ℬ_C)
    exact Nat.cast_pos (α := ℝ).mp (by linarith)
  obtain ⟨k₃_raw, L₃_raw, hk₃_ev, hk₃_2, hk₃_ub, hL₃_raw, hL₃0, hL₃last, hℬ₃_cov, hL₃_sub,
      hL₃_disj⟩ :=
    exists_sinkCover_altChain (D := D) hCD
      (disjoint_of_subset_left hℬ₃_sub (disjoint_left.mpr fun v hv hCD' ↦
        disjoint_left.mp hℬ_disj_clean (mem_union_right _ hv)
          (by simp only [mem_union] at hCD' ⊢; tauto)))
      hUsed₂_disj_ℬ₃
      hC_ne₂
      (fun v hv ↦ by
        have hvC₀ : n / 200 < (inDegreeIn D v C₀ : ℝ) := hℬ₃_spec v hv
        have hs := ctx.inDegreeIn_C₀_le v
        have hδ : δ₁ * n ≤ (1 / 10000) * n := mul_le_mul_of_nonneg_right ctx.hδ₁_le hn_pos.le
        rw [hn_eq] at hs
        have hsum_ℬ : (#ℬ₁ : ℝ) + (#ℬ₂ : ℝ) + (#ℬ₃ : ℝ) ≤ (#ℬ_C : ℝ) := by
          exact_mod_cast (by omega : #ℬ₁ + #ℬ₂ + #ℬ₃ ≤ #ℬ_C)
        exact_mod_cast (by linarith : (4 * (#ℬ₃ : ℝ) + (#Used₂ : ℝ) + 4) ≤
          (inDegreeIn D v C : ℝ)))
      (fun c₁ hc₁ c₂ hc₂ ↦ by
        have hc := ctx.commonOut_CD hc₁ hc₂
        rw [hn_eq] at hc
        have hsum_ℬ : (#ℬ₁ : ℝ) + (#ℬ₂ : ℝ) + (#ℬ₃ : ℝ) ≤ (#ℬ_C : ℝ) := by
          exact_mod_cast (by omega : #ℬ₁ + #ℬ₂ + #ℬ₃ ≤ #ℬ_C)
        have hδ : 4 * δ₁ * n ≤ (4 / 10000) * n := by
          have := mul_le_mul_of_nonneg_right ctx.hδ₁_le hn_pos.le; linarith
        have hnat : ((4 * #ℬ₃ + #Used₂ + 4 : ℕ) : ℝ) ≤
            (#(outNeighborsIn D c₁ D_clean ∩ outNeighborsIn D c₂ D_clean) : ℝ) := by
          push_cast; linarith
        exact Nat.cast_le.mp hnat)
      (fun d₁ hd₁ d₂ hd₂ ↦ by
        have hc := ctx.commonIn_CD hd₁ hd₂
        rw [hn_eq] at hc
        have hsum_ℬ : (#ℬ₁ : ℝ) + (#ℬ₂ : ℝ) + (#ℬ₃ : ℝ) ≤ (#ℬ_C : ℝ) := by
          exact_mod_cast (by omega : #ℬ₁ + #ℬ₂ + #ℬ₃ ≤ #ℬ_C)
        have hδ : 4 * δ₁ * n ≤ (4 / 10000) * n := by
          have := mul_le_mul_of_nonneg_right ctx.hδ₁_le hn_pos.le; linarith
        have hnat : ((4 * #ℬ₃ + #Used₂ + 4 : ℕ) : ℝ) ≤
            (#(inNeighborsIn D d₁ C ∩ inNeighborsIn D d₂ C) : ℝ) := by
          push_cast; linarith
        exact Nat.cast_le.mp hnat)
  have hL₃_raw_card : (#(univ.image L₃_raw) : ℝ) ≤ 4 * (#ℬ₃ : ℝ) + 3 := by
    have h1 : #(univ.image L₃_raw) ≤ 4 * #ℬ₃ + 3 := by
      rw [card_image_of_injective univ hL₃_raw.injective, card_univ, Fintype.card_fin]; omega
    exact_mod_cast h1
  let Used₃ : Finset V := Used₂ ∪ univ.image L₃_raw
  have hUsed₃_card : (#Used₃ : ℝ) ≤ n / 230 + (5 / 10000) * n + 9 := by
    have h1 : (#Used₃ : ℝ) ≤ (#Used₂ : ℝ) + (#(univ.image L₃_raw) : ℝ) := by
      exact_mod_cast card_union_le _ _
    have hsum_ℬ : (#ℬ₁ : ℝ) + (#ℬ₂ : ℝ) + (#ℬ₃ : ℝ) ≤ (#ℬ_C : ℝ) := by
      exact_mod_cast (by omega : #ℬ₁ + #ℬ₂ + #ℬ₃ ≤ #ℬ_C)
    linarith
  have hc_outD : ∀ c ∈ C, n / 6 ≤ (#(outNeighborsIn D c D_clean) : ℝ) := by
    intro c hc
    have hc_good := ctx.hgood_clean c (mem_union_left _ (mem_union_right _ hc))
    have hc_C₀ : c ∈ C₀ := ctx.mem_C₀ hc
    have h1 : (#D₀ : ℝ) - δ₁ * n ≤ (outDegreeIn D c D₀ : ℝ) := (hc_good.2.2.1 hc_C₀).2.2.1
    have hs := ctx.outDegreeIn_D₀_le c
    rw [hn_eq] at hs
    have hD_le := ctx.card_D_le
    have hδ : δ₁ * n ≤ (1 / 10000) * n := mul_le_mul_of_nonneg_right ctx.hδ₁_le hn_pos.le
    rw [← outDegreeIn_def]
    linarith
  have hd₃_ne : (outNeighborsIn D (L₃_raw 0) D_clean \ Used₃).Nonempty := by
    rw [← card_pos]
    have h1 : (#(outNeighborsIn D (L₃_raw 0) D_clean) : ℝ) ≤
        (#(outNeighborsIn D (L₃_raw 0) D_clean \ Used₃) : ℝ) + (#Used₃ : ℝ) := by
      exact_mod_cast card_le_card_sdiff_add_card
    exact Nat.cast_pos (α := ℝ).mp (by linarith [hc_outD (L₃_raw 0) hL₃0])
  obtain ⟨d₃, hd₃⟩ := hd₃_ne
  rw [mem_sdiff, mem_outNeighborsIn_iff] at hd₃
  obtain ⟨⟨hd₃D, hc₃_d₃⟩, hd₃_notU₃⟩ := hd₃
  have hd₄_ne :
      (outNeighborsIn D (L₃_raw (Fin.last k₃_raw)) D_clean \ insert d₃ Used₃).Nonempty := by
    rw [← card_pos]
    have h1 : (#(outNeighborsIn D (L₃_raw (Fin.last k₃_raw)) D_clean) : ℝ) ≤
        (#(outNeighborsIn D (L₃_raw (Fin.last k₃_raw)) D_clean \ insert d₃ Used₃) : ℝ) +
          (#(insert d₃ Used₃) : ℝ) := by
      exact_mod_cast card_le_card_sdiff_add_card
    have h2 : (#(insert d₃ Used₃) : ℝ) ≤ (#Used₃ : ℝ) + 1 := by
      exact_mod_cast card_insert_le d₃ Used₃
    exact Nat.cast_pos (α := ℝ).mp (by linarith [hc_outD (L₃_raw (Fin.last k₃_raw)) hL₃last])
  obtain ⟨d₄, hd₄⟩ := hd₄_ne
  rw [mem_sdiff, mem_insert, not_or, mem_outNeighborsIn_iff] at hd₄
  obtain ⟨⟨hd₄D, hc₄_d₄⟩, hd₄_ne_d₃, hd₄_notU₃⟩ := hd₄
  let L₃_app := appendVertex L₃_raw d₄
  have hL₃_app : IsAltPath D (k₃_raw + 1) L₃_app :=
    hL₃_raw.append_out_of_even hk₃_ev
      (fun j h ↦ hd₄_notU₃ (mem_union_right _ (h ▸ mem_image_of_mem L₃_raw (mem_univ j)))) hc₄_d₄
  let L₃ := prependVertex d₃ L₃_app
  have hL₃ : IsAltPath D.reverse (k₃_raw + 2) L₃ :=
    hL₃_app.prepend_out
      (fun j h ↦ by
        have hm : L₃_app j ∈ univ.image L₃_app := mem_image_of_mem _ (mem_univ j)
        rw [image_appendVertex, mem_insert] at hm
        rcases hm with hmd | hm'
        · exact hd₄_ne_d₃ (hmd.symm.trans h)
        · exact hd₃_notU₃ (mem_union_right _ (h ▸ hm')))
      (by simpa [L₃_app] using hc₃_d₃)
  have hL₃_img : univ.image L₃ = insert d₃ (insert d₄ (univ.image L₃_raw)) := by
    rw [image_prependVertex, image_appendVertex]
  let Used₄ : Finset V := insert d₄ (insert d₃ Used₃)
  have hUsed₄_card : (#Used₄ : ℝ) ≤ n / 230 + (5 / 10000) * n + 11 := by
    have h1 : #Used₄ ≤ #Used₃ + 2 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right (card_insert_le _ _) 1)
    have h1r : (#Used₄ : ℝ) ≤ (#Used₃ : ℝ) + 2 := by exact_mod_cast h1
    linarith
  have hw₁_ne : ((inNeighborsIn D (L₂ 0) C ∩
      inNeighborsIn D (L₁ (Fin.last k₁)) C) \ Used₄).Nonempty := by
    rw [← card_pos]
    have h1 : (#(inNeighborsIn D (L₂ 0) C ∩ inNeighborsIn D (L₁ (Fin.last k₁)) C) : ℝ) ≤
        (#((inNeighborsIn D (L₂ 0) C ∩ inNeighborsIn D (L₁ (Fin.last k₁)) C) \ Used₄) : ℝ) +
          (#Used₄ : ℝ) := by
      exact_mod_cast card_le_card_sdiff_add_card
    have hc := ctx.commonIn_CD_mixed hL₂0 hL₁last
    rw [hn_eq] at hc
    have hδ : 4 * δ₁ * n ≤ (4 / 10000) * n := by
      have := mul_le_mul_of_nonneg_right ctx.hδ₁_le hn_pos.le; linarith
    exact Nat.cast_pos (α := ℝ).mp (by linarith)
  obtain ⟨w₁, hw₁⟩ := hw₁_ne
  rw [mem_sdiff, mem_inter, mem_inNeighborsIn_iff, mem_inNeighborsIn_iff] at hw₁
  obtain ⟨⟨⟨hw₁C, hw₁_L₂⟩, ⟨_, hw₁_L₁⟩⟩, hw₁_notU₄⟩ := hw₁
  let P₁₂ := joinViaOutNeighbor L₁ L₂ w₁
  have hL₁₂_disj : Disjoint (univ.image L₁) (univ.image L₂) :=
    (disjoint_of_subset_right subset_union_right hL₂_disj).symm
  have hw₁_not_L₁ : w₁ ∉ univ.image L₁ :=
    fun h ↦ hw₁_notU₄ (mem_insert_of_mem (mem_insert_of_mem
      (mem_union_left _ (mem_union_left _ (mem_union_right _ h)))))
  have hw₁_not_L₂ : w₁ ∉ univ.image L₂ :=
    fun h ↦ hw₁_notU₄ (mem_insert_of_mem (mem_insert_of_mem
      (mem_union_left _ (mem_union_right _ h))))
  have hP₁₂ : IsAltPath D.reverse ((k₁ + 1) + k₂ + 1) P₁₂ :=
    hL₁.joinVia hk₁_ev hL₂ hL₁₂_disj hw₁_not_L₁ hw₁_not_L₂ hw₁_L₁ hw₁_L₂
  have hk₁₂_ev : Even ((k₁ + 1) + k₂ + 1) := by
    obtain ⟨a, ha⟩ := hk₁_ev
    obtain ⟨b, hb⟩ := hk₂_ev
    refine ⟨a + b + 1, by omega⟩
  have hP₁₂_img : univ.image P₁₂ = insert w₁ (univ.image L₁) ∪ univ.image L₂ :=
    image_joinViaOutNeighbor L₁ L₂ w₁
  have hw₂_ne : ((inNeighborsIn D (L₂ (Fin.last k₂)) C ∩ inNeighborsIn D d₃ C) \
      insert w₁ Used₄).Nonempty := by
    rw [← card_pos]
    have h1 : (#(inNeighborsIn D (L₂ (Fin.last k₂)) C ∩ inNeighborsIn D d₃ C) : ℝ) ≤
        (#((inNeighborsIn D (L₂ (Fin.last k₂)) C ∩ inNeighborsIn D d₃ C) \ insert w₁ Used₄) : ℝ) +
          (#(insert w₁ Used₄) : ℝ) := by
      exact_mod_cast card_le_card_sdiff_add_card
    have h2 : (#(insert w₁ Used₄) : ℝ) ≤ (#Used₄ : ℝ) + 1 := by
      exact_mod_cast card_insert_le w₁ Used₄
    have hc := ctx.commonIn_CD_mixed hL₂last hd₃D
    rw [hn_eq] at hc
    have hδ : 4 * δ₁ * n ≤ (4 / 10000) * n := by
      have := mul_le_mul_of_nonneg_right ctx.hδ₁_le hn_pos.le; linarith
    exact Nat.cast_pos (α := ℝ).mp (by linarith)
  obtain ⟨w₂, hw₂⟩ := hw₂_ne
  rw [mem_sdiff, mem_insert, not_or, mem_inter, mem_inNeighborsIn_iff, mem_inNeighborsIn_iff] at hw₂
  obtain ⟨⟨⟨hw₂C, hw₂_L₂⟩, ⟨_, hw₂_d₃⟩⟩, hw₂_ne_w₁, hw₂_notU₄⟩ := hw₂
  let P_C := joinViaOutNeighbor P₁₂ L₃ w₂
  have hP₁₂_L₃_disj : Disjoint (univ.image P₁₂) (univ.image L₃) := by
    rw [hP₁₂_img, hL₃_img, disjoint_left]
    intro v hv12 hv3
    simp only [mem_union, mem_insert] at hv12 hv3
    rcases hv3 with rfl | rfl | hv3'
    · rcases hv12 with (rfl | hv1) | hv2
      · exact hw₁_notU₄ (mem_insert_of_mem (mem_insert_self _ _))
      · exact hd₃_notU₃ (mem_union_left _ (mem_union_left _ (mem_union_right _ hv1)))
      · exact hd₃_notU₃ (mem_union_left _ (mem_union_right _ hv2))
    · rcases hv12 with (rfl | hv1) | hv2
      · exact hw₁_notU₄ (mem_insert_self _ _)
      · exact hd₄_notU₃ (mem_union_left _ (mem_union_left _ (mem_union_right _ hv1)))
      · exact hd₄_notU₃ (mem_union_left _ (mem_union_right _ hv2))
    · rcases hv12 with (rfl | hv1) | hv2
      · exact hw₁_notU₄ (mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ hv3')))
      · exact disjoint_left.mp hL₃_disj hv3'
          (mem_union_left _ (mem_union_right _ hv1))
      · exact disjoint_left.mp hL₃_disj hv3' (mem_union_right _ hv2)
  have hw₂_not_P₁₂ : w₂ ∉ univ.image P₁₂ := by
    rw [hP₁₂_img, mem_union, mem_insert, not_or, not_or]
    exact ⟨⟨hw₂_ne_w₁, fun h ↦ hw₂_notU₄ (mem_insert_of_mem (mem_insert_of_mem
        (mem_union_left _ (mem_union_left _ (mem_union_right _ h)))))⟩,
      fun h ↦ hw₂_notU₄ (mem_insert_of_mem (mem_insert_of_mem
        (mem_union_left _ (mem_union_right _ h))))⟩
  have hw₂_not_L₃ : w₂ ∉ univ.image L₃ := by
    rw [hL₃_img, mem_insert, mem_insert, not_or, not_or]
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl; exact hw₂_notU₄ (mem_insert_of_mem (mem_insert_self _ _))
    · rintro rfl; exact hw₂_notU₄ (mem_insert_self _ _)
    · exact fun h ↦ hw₂_notU₄ (mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ h)))
  have hP_C : IsAltPath D.reverse (((k₁ + 1) + k₂ + 1 + 1) + (k₃_raw + 2) + 1) P_C :=
    hP₁₂.joinVia hk₁₂_ev hL₃ hP₁₂_L₃_disj hw₂_not_P₁₂ hw₂_not_L₃
      (by simpa [P₁₂] using hw₂_L₂) (by simpa [L₃] using hw₂_d₃)
  have hkC_ev : Even (((k₁ + 1) + k₂ + 1 + 1) + (k₃_raw + 2) + 1) := by
    obtain ⟨a, ha⟩ := hk₁₂_ev
    obtain ⟨b, hb⟩ := hk₃_ev
    refine ⟨a + b + 2, by omega⟩
  have hP_C_img : univ.image P_C =
      insert w₂ (insert w₁ (univ.image L₁) ∪ univ.image L₂) ∪
        insert d₃ (insert d₄ (univ.image L₃_raw)) := by
    rw [image_joinViaOutNeighbor, hP₁₂_img, hL₃_img]
  have hP_C_sub : univ.image P_C ⊆ B ∪ C ∪ D_clean ∪ ℬ_C := by
    rw [hP_C_img]
    intro v hv
    rcases mem_union.mp hv with hv12 | hv3
    · rcases mem_insert.mp hv12 with rfl | hv12'
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ hw₂C))
      · rcases mem_union.mp hv12' with hv1 | hv2
        · rcases mem_insert.mp hv1 with rfl | hv1'
          · exact mem_union_left _ (mem_union_left _ (mem_union_right _ hw₁C))
          · have hv1M := hL₁_sub hv1'
            simp only [mem_union] at hv1M
            rcases hv1M with (hvD | hvC) | hvℬ₁
            · exact mem_union_left _ (mem_union_right _ hvD)
            · exact mem_union_left _ (mem_union_left _ (mem_union_right _ hvC))
            · exact mem_union_right _ (hℬ₁_sub hvℬ₁)
        · have hv2M := hL₂_sub hv2
          simp only [mem_union] at hv2M
          rcases hv2M with (hvC | hvB) | hvℬ₂
          · exact mem_union_left _ (mem_union_left _ (mem_union_right _ hvC))
          · exact mem_union_left _ (mem_union_left _ (mem_union_left _ hvB))
          · exact mem_union_right _ (hℬ₂_sub hvℬ₂)
    · rcases mem_insert.mp hv3 with rfl | hv3'
      · exact mem_union_left _ (mem_union_right _ hd₃D)
      · rcases mem_insert.mp hv3' with rfl | hv3''
        · exact mem_union_left _ (mem_union_right _ hd₄D)
        · have hv3M := hL₃_sub hv3''
          simp only [mem_union] at hv3M
          rcases hv3M with (hvC | hvD) | hvℬ₃
          · exact mem_union_left _ (mem_union_left _ (mem_union_right _ hvC))
          · exact mem_union_left _ (mem_union_right _ hvD)
          · exact mem_union_right _ (hℬ₃_sub hvℬ₃)
  have hP_C_disj_Used₀ : Disjoint (univ.image P_C) Used₀ := by
    rw [hP_C_img, disjoint_union_left, disjoint_insert_left, disjoint_union_left,
      disjoint_insert_left, disjoint_insert_left, disjoint_insert_left]
    refine ⟨⟨?_, ⟨⟨?_, hL₁_disj⟩, disjoint_of_subset_right subset_union_left hL₂_disj⟩⟩,
      ⟨?_, ⟨?_, disjoint_of_subset_right
        (subset_union_left.trans subset_union_left) hL₃_disj⟩⟩⟩
    · exact fun h ↦ hw₂_notU₄ (mem_insert_of_mem (mem_insert_of_mem
        (mem_union_left _ (mem_union_left _ (mem_union_left _ h)))))
    · exact fun h ↦ hw₁_notU₄ (mem_insert_of_mem (mem_insert_of_mem
        (mem_union_left _ (mem_union_left _ (mem_union_left _ h)))))
    · exact fun h ↦ hd₃_notU₃ (mem_union_left _ (mem_union_left _ (mem_union_left _ h)))
    · exact fun h ↦ hd₄_notU₃ (mem_union_left _ (mem_union_left _ (mem_union_left _ h)))
  refine ⟨((k₁ + 1) + k₂ + 1 + 1) + (k₃_raw + 2) + 1, P_C, hkC_ev, by omega, by omega,
    hP_C, by simpa [P_C, P₁₂] using hL₁0, by simpa [P_C, L₃, L₃_app] using hd₄D,
    ?_, hP_C_sub, hdisj_from_Used₀ hP_C_sub hP_C_disj_Used₀⟩
  intro v hv
  rw [← hℬ_union, mem_union, mem_union] at hv
  rw [hP_C_img]
  rcases hv with (hv₁ | hv₂) | hv₃
  · exact mem_union_left _ (mem_insert_of_mem (mem_union_left _ (mem_insert_of_mem (hℬ₁_cov hv₁))))
  · exact mem_union_left _ (mem_insert_of_mem (mem_union_right _ (hℬ₂_cov hv₂)))
  · exact mem_union_right _ (mem_insert_of_mem (mem_insert_of_mem (hℬ₃_cov hv₃)))

end LongPathAndCleanCtx

end Papers.arxiv_2511_11302
