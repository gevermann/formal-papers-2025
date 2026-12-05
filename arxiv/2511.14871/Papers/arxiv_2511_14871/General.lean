module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saeed Shaebani,
   "On Fair and Tolerant Colorings of Graphs", arXiv:2511.14871,
   https://arxiv.org/abs/2511.14871 (2025-11-21). Original paper copyright (c) 2025
   Saeed Shaebani, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2511_14871.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# General Unboundedness of Fair and Tolerant Colorings

This module formalizes Section 1 (`\label{Q1}`–`\label{Q5}`) and Section 3 (*Concluding Remarks*,
`lines 786–872`) of Saeed Shaebani, *On Fair and Tolerant Colorings of Graphs* (`arXiv:2511.14871`,
`FAT_3rd_Edition_Arxiv.tex`), resolving the boundedness and gap
questions in full generality without connectivity restrictions:

1. **Clique-plus-pendant-edge construction (`cliquePendantEdgeGraph`)**: the `(n + 1)`-vertex
   connected graph `SimpleGraph.cliqueWithPendant (n + 1)` on `Fin ((n + 1) - 1) ⊕ Fin 1` obtained
   from an `n`-clique by adjoining a pendant vertex `Sum.inr 0` adjacent to `Sum.inl ⟨0, _⟩`, with
   exact vertex degrees, minimum degree `1` (`1 ≤ n`), chromatic number `n` (`2 ≤ n`), FAT
   chromatic number `1` (`3 ≤ n`), and sharp threshold contrast
   `(cliquePendantEdgeGraph 2).fatChromaticNumber = 2`.
2. **Simultaneous extremal realization (`exists_chromaticNumber_one_and_fatChromaticNumber_one`)**:
   Theorem 3.1 showing that for every `3 ≤ n`, there exist finite nonempty
   simple graphs `G₁` and `G₂` with `G₁.chromaticNumber = 1`, `G₁.fatChromaticNumber = n`,
   `G₂.chromaticNumber = n`, and `G₂.fatChromaticNumber = 1`.
3. **Full-generality unboundedness and non-comparability**:
   - two-sided unboundedness of both signed differences `χ^FAT(G) - χ(G)` and `χ(G) - χ^FAT(G)`
     over finite nonempty simple graphs;
   - nonexistence of any bounding function `f : ℕ → ℝ` with `χ^FAT(G) ≤ f(χ(G))` or
     `g : ℕ → ℝ` with `χ(G) ≤ g(χ^FAT(G))` across `Type` and arbitrary universes `Type u`;
   - explicit graph sequences where `χ(G_n) = 1` while `χ^FAT(G_n) → +∞`, and where
     `χ^FAT(H_n) = 1` while `χ(H_n) → +∞`.

## Main declarations

* `Papers.arxiv_2511_14871.connected_cliquePendantEdgeGraph`,
  `Papers.arxiv_2511_14871.degree_cliquePendantEdgeGraph_zero`,
  `Papers.arxiv_2511_14871.degree_cliquePendantEdgeGraph_pendant`,
  `Papers.arxiv_2511_14871.minDegree_cliquePendantEdgeGraph`,
  `Papers.arxiv_2511_14871.chromaticNumber_cliquePendantEdgeGraph`,
  `Papers.arxiv_2511_14871.not_isFairTolerantColorable_two_cliquePendantEdgeGraph`,
  `Papers.arxiv_2511_14871.fatChromaticNumber_cliquePendantEdgeGraph`,
  `Papers.arxiv_2511_14871.fatChromaticNumber_cliquePendantEdgeGraph_two`
* `Papers.arxiv_2511_14871.exists_chromaticNumber_one_and_fatChromaticNumber_one`
* `Papers.arxiv_2511_14871.unbounded_above_and_below_fatChromaticNumber_sub_chromaticNumber`,
  `Papers.arxiv_2511_14871.unbounded_above_and_below_chromaticNumber_sub_fatChromaticNumber`
* `Papers.arxiv_2511_14871.not_exists_bound_fatChromaticNumber_of_chromaticNumber_univ`,
  `Papers.arxiv_2511_14871.not_exists_bound_fatChromaticNumber_of_chromaticNumber`,
  `Papers.arxiv_2511_14871.not_exists_bound_chromaticNumber_of_fatChromaticNumber_univ`,
  `Papers.arxiv_2511_14871.not_exists_bound_chromaticNumber_of_fatChromaticNumber`
* `Papers.arxiv_2511_14871.exists_seq_chromaticNumber_one_tendsto_fatChromaticNumber`,
  `Papers.arxiv_2511_14871.exists_seq_fatChromaticNumber_one_tendsto_chromaticNumber`
* `Papers.arxiv_2511_14871.general_intended_domain_witness_three`
-/

public section

namespace Papers.arxiv_2511_14871

open Function SimpleGraph
open scoped Finset

/-! ### 1. Clique-Plus-Pendant-Edge Graph $G_2$ -/

section CliquePendantEdgeGraph

private lemma cliquePendantEdgeGraph_adj_zero_iff {n : ℕ} (hn : 1 ≤ n)
    (v : Fin ((n + 1) - 1) ⊕ Fin 1) :
    (cliquePendantEdgeGraph n).Adj (Sum.inl ⟨0, by omega⟩) v ↔
      v ≠ Sum.inl ⟨0, by omega⟩ := by
  rw [cliquePendantEdgeGraph_def, SimpleGraph.cliqueWithPendant_adj]
  cases v with
  | inl j =>
    simp only [ne_eq, Sum.inl.injEq]
    exact eq_comm.not
  | inr p =>
    simp

private lemma cliquePendantEdgeGraph_adj_pendant_iff {n : ℕ} (hn : 1 ≤ n)
    (v : Fin ((n + 1) - 1) ⊕ Fin 1) :
    (cliquePendantEdgeGraph n).Adj (Sum.inr 0) v ↔ v = Sum.inl ⟨0, by omega⟩ := by
  rw [cliquePendantEdgeGraph_def, SimpleGraph.cliqueWithPendant_adj]
  cases v with
  | inl j =>
    simp [Fin.ext_iff]
  | inr p =>
    simp

/-- For every `n : ℕ`, `cliquePendantEdgeGraph n` is connected. -/
theorem connected_cliquePendantEdgeGraph (n : ℕ) : (cliquePendantEdgeGraph n).Connected := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨fun u v ↦ ?_⟩
    cases u with
    | inl i => exact Fin.elim0 i
    | inr p =>
      cases v with
      | inl j => exact Fin.elim0 j
      | inr q =>
        rw [Subsingleton.elim p q]
  · let v₀ : Fin ((n + 1) - 1) ⊕ Fin 1 := Sum.inl ⟨0, by omega⟩
    have h0 : ∀ v : Fin ((n + 1) - 1) ⊕ Fin 1, (cliquePendantEdgeGraph n).Reachable v₀ v := by
      intro v
      rcases eq_or_ne v v₀ with rfl | hv
      · exact Reachable.refl v₀
      · exact ((cliquePendantEdgeGraph_adj_zero_iff hn v).mpr hv).reachable
    exact ⟨fun u v ↦ (h0 u).symm.trans (h0 v)⟩

/-- For `1 ≤ n`, the universal clique vertex `Sum.inl ⟨0, _⟩` in `cliquePendantEdgeGraph n` has
degree `n`. -/
theorem degree_cliquePendantEdgeGraph_zero {n : ℕ} (hn : 1 ≤ n) :
    (cliquePendantEdgeGraph n).degree (Sum.inl ⟨0, by omega⟩) = n := by
  let v₀ : Fin ((n + 1) - 1) ⊕ Fin 1 := Sum.inl ⟨0, by omega⟩
  have hset : (cliquePendantEdgeGraph n).neighborFinset v₀ = Finset.univ.erase v₀ := by
    ext v
    rw [mem_neighborFinset, cliquePendantEdgeGraph_adj_zero_iff hn]
    simp [v₀]
  rw [← card_neighborFinset_eq_degree, hset, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  omega

/-- For `1 ≤ n`, the pendant vertex `Sum.inr 0` in `cliquePendantEdgeGraph n` has degree `1`
(with unique neighbor `Sum.inl ⟨0, _⟩`). -/
theorem degree_cliquePendantEdgeGraph_pendant {n : ℕ} (hn : 1 ≤ n) :
    (cliquePendantEdgeGraph n).degree (Sum.inr 0) = 1 := by
  have hset : (cliquePendantEdgeGraph n).neighborFinset (Sum.inr 0) =
      {Sum.inl ⟨0, by omega⟩} := by
    ext v
    rw [mem_neighborFinset, cliquePendantEdgeGraph_adj_pendant_iff hn, Finset.mem_singleton]
  rw [← card_neighborFinset_eq_degree, hset, Finset.card_singleton]

/-- For `1 ≤ n`, `cliquePendantEdgeGraph n` has minimum degree `1`. -/
theorem minDegree_cliquePendantEdgeGraph {n : ℕ} (hn : 1 ≤ n) :
    (cliquePendantEdgeGraph n).minDegree = 1 := by
  refine le_antisymm ?_ ?_
  · simpa [degree_cliquePendantEdgeGraph_pendant hn] using
      (cliquePendantEdgeGraph n).minDegree_le_degree (Sum.inr 0)
  · exact (cliquePendantEdgeGraph n).exists_minimal_degree_vertex.elim fun v hv ↦ by
      rw [hv]
      let v₀ : Fin ((n + 1) - 1) ⊕ Fin 1 := Sum.inl ⟨0, by omega⟩
      rcases eq_or_ne v v₀ with heq | hv0
      · rw [heq, degree_cliquePendantEdgeGraph_zero hn]; exact hn
      · have hmem : v₀ ∈ (cliquePendantEdgeGraph n).neighborFinset v := by
          rw [mem_neighborFinset]
          exact ((cliquePendantEdgeGraph_adj_zero_iff hn v).mpr hv0).symm
        rw [← card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨v₀, hmem⟩

/-- For `2 ≤ n`, `cliquePendantEdgeGraph n` has chromatic number `n`. -/
theorem chromaticNumber_cliquePendantEdgeGraph {n : ℕ} (hn : 2 ≤ n) :
    (cliquePendantEdgeGraph n).chromaticNumber = n := by
  refine le_antisymm ?_ ?_
  · let f : Fin ((n + 1) - 1) ⊕ Fin 1 → Fin n :=
      Sum.elim (fun i ↦ ⟨i.val, by omega⟩) (fun _ ↦ ⟨1, by omega⟩)
    refine Colorable.chromaticNumber_le ⟨Coloring.mk f fun {u v} hadj heq ↦ ?_⟩
    rw [cliquePendantEdgeGraph_def, SimpleGraph.cliqueWithPendant_adj] at hadj
    cases u with
    | inl i =>
      cases v with
      | inl j =>
        simp only [f, Sum.elim_inl, Fin.mk.injEq] at heq
        exact hadj (Fin.ext heq)
      | inr p =>
        simp only [f, Sum.elim_inl, Sum.elim_inr, Fin.mk.injEq] at heq
        omega
    | inr p =>
      cases v with
      | inl j =>
        simp only [f, Sum.elim_inr, Sum.elim_inl, Fin.mk.injEq] at heq
        omega
      | inr q =>
        exact hadj
  · let ι : Fin n → Fin ((n + 1) - 1) ⊕ Fin 1 := fun i ↦ Sum.inl ⟨i.val, by omega⟩
    refine le_chromaticNumber_of_pairwise_adj (by simp) ι fun x y hxy ↦ ?_
    dsimp only [ι]
    rw [cliquePendantEdgeGraph_def, SimpleGraph.cliqueWithPendant_adj]
    intro h
    apply hxy
    ext
    exact congrArg Fin.val h

/-- For `3 ≤ n`, `cliquePendantEdgeGraph n` admits no Fair and Tolerant `2`-coloring. -/
theorem not_isFairTolerantColorable_two_cliquePendantEdgeGraph {n : ℕ} (hn : 3 ≤ n) :
    ¬ (cliquePendantEdgeGraph n).IsFairTolerantColorable 2 := by
  rw [isFairTolerantColorable_iff]
  rintro ⟨c, α, β, hc⟩
  set G := cliquePendantEdgeGraph n
  have hconn : G.Connected := connected_cliquePendantEdgeGraph n
  let p : Fin ((n + 1) - 1) ⊕ Fin 1 := Sum.inr 0
  let a₁ : Fin ((n + 1) - 1) ⊕ Fin 1 := Sum.inl ⟨0, by omega⟩
  let a₂ : Fin ((n + 1) - 1) ⊕ Fin 1 := Sum.inl ⟨1, by omega⟩
  let a₃ : Fin ((n + 1) - 1) ⊕ Fin 1 := Sum.inl ⟨2, by omega⟩
  let r : Fin 2 := 1 - c p
  have hne : c p ≠ r := (by decide : ∀ x : Fin 2, x ≠ 1 - x) (c p)
  have hdeg_p : (G.neighborSet p).ncard = 1 := by
    rw [ncard_neighborSet, degree_cliquePendantEdgeGraph_pendant (by omega)]
  have hpos_p : 0 < G.neighborInterCard p (c ⁻¹' {r}) :=
    hc.pos_neighborInterCard_of_ne_of_connected hconn hne
  have hle_p : G.neighborInterCard p (c ⁻¹' {r}) ≤ (G.neighborSet p).ncard :=
    neighborInterCard_le_ncard_neighborSet (hc.neighborSet_finite p) (c ⁻¹' {r})
  have hinter_p : G.neighborInterCard p (c ⁻¹' {r}) = 1 := by omega
  have hα1 : α = 1 := by
    have eq_p := hc.neighborInterCard_of_ne p r hne
    rw [hinter_p, hdeg_p, Nat.cast_one, mul_one] at eq_p
    exact eq_p.symm
  obtain ⟨w, hw_mem, hw_adj⟩ :=
    (neighborInterCard_pos_iff (hc.neighborSet_finite p)).mp hpos_p
  have hwa₁ : w = a₁ := (cliquePendantEdgeGraph_adj_pendant_iff (by omega) w).mp hw_adj
  have hca₁ : c a₁ = r := by
    rw [← hwa₁]
    simpa [Set.mem_preimage, Set.mem_singleton_iff] using hw_mem
  have hall_a₁ : G.neighborSet a₁ ⊆ c ⁻¹' {c p} := by
    rw [← neighborInterCard_eq_ncard_neighborSet_iff (hc.neighborSet_finite a₁)]
    have eq_a₁ := hc.neighborInterCard_of_ne a₁ (c p) (hca₁ ▸ hne.symm)
    rw [hα1, one_mul] at eq_a₁
    exact_mod_cast eq_a₁
  have ha₂_ne : a₂ ≠ a₁ := by
    intro h
    have hval := congrArg Fin.val (Sum.inl.inj h)
    dsimp at hval
    omega
  have ha₃_ne : a₃ ≠ a₁ := by
    intro h
    have hval := congrArg Fin.val (Sum.inl.inj h)
    dsimp at hval
    omega
  have hca₂ : c a₂ = c p :=
    hall_a₁ ((cliquePendantEdgeGraph_adj_zero_iff (by omega) a₂).mpr ha₂_ne)
  have hca₃ : c a₃ = c p :=
    hall_a₁ ((cliquePendantEdgeGraph_adj_zero_iff (by omega) a₃).mpr ha₃_ne)
  have hall_a₂ : G.neighborSet a₂ ⊆ c ⁻¹' {r} := by
    rw [← neighborInterCard_eq_ncard_neighborSet_iff (hc.neighborSet_finite a₂)]
    have eq_a₂ := hc.neighborInterCard_of_ne a₂ r (hca₂ ▸ hne)
    rw [hα1, one_mul] at eq_a₂
    exact_mod_cast eq_a₂
  have hadj_23 : G.Adj a₂ a₃ := by
    dsimp only [G, a₂, a₃]
    rw [cliquePendantEdgeGraph_def, SimpleGraph.cliqueWithPendant_adj]
    intro h
    have hval := congrArg Fin.val h
    dsimp at hval
    omega
  have hca₃_r : c a₃ = r := hall_a₂ hadj_23
  exact hne (hca₃.symm.trans hca₃_r)

/-- For `3 ≤ n`, `cliquePendantEdgeGraph n` has FAT chromatic number `1`. -/
theorem fatChromaticNumber_cliquePendantEdgeGraph {n : ℕ} (hn : 3 ≤ n) :
    (cliquePendantEdgeGraph n).fatChromaticNumber = 1 := by
  have : Nonempty (Fin ((n + 1) - 1) ⊕ Fin 1) := ⟨Sum.inr 0⟩
  have h1 : 1 ≤ (cliquePendantEdgeGraph n).fatChromaticNumber :=
    (cliquePendantEdgeGraph n).one_le_fatChromaticNumber
  have hle2 : (cliquePendantEdgeGraph n).fatChromaticNumber ≤ 2 := by
    have h := fatChromaticNumber_le_degree_add_one_of_connected
      (connected_cliquePendantEdgeGraph n) (Sum.inr 0)
    rw [degree_cliquePendantEdgeGraph_pendant (by omega)] at h
    exact h
  by_contra hne1
  have heq2 : (cliquePendantEdgeGraph n).fatChromaticNumber = 2 := by omega
  exact not_isFairTolerantColorable_two_cliquePendantEdgeGraph hn
    (heq2 ▸ (cliquePendantEdgeGraph n).isFairTolerantColorable_fatChromaticNumber)

/-- Sharpness of the threshold `3 ≤ n`: at `n = 2`, `cliquePendantEdgeGraph 2` is the $3$-vertex
path on `Fin 2 ⊕ Fin 1` and satisfies `(cliquePendantEdgeGraph 2).fatChromaticNumber = 2`. -/
theorem fatChromaticNumber_cliquePendantEdgeGraph_two :
    (cliquePendantEdgeGraph 2).fatChromaticNumber = 2 := by
  refine le_antisymm ?_ ?_
  · have h := fatChromaticNumber_le_degree_add_one_of_connected
      (connected_cliquePendantEdgeGraph 2) (Sum.inr 0)
    rw [degree_cliquePendantEdgeGraph_pendant (by decide)] at h
    exact h
  · let c : Fin 2 ⊕ Fin 1 → Fin 2 :=
      Sum.elim (fun i ↦ if i = 0 then 0 else 1) (fun _ ↦ 1)
    let _ : ∀ r : Fin 2, DecidablePred (· ∈ c ⁻¹' {r}) :=
      fun r w ↦ inferInstanceAs (Decidable (c w = r))
    have hsurj : Surjective c := by
      intro r
      fin_cases r
      · exact ⟨Sum.inl 0, rfl⟩
      · exact ⟨Sum.inr 0, rfl⟩
    have hinter_ne : ∀ (v : Fin 2 ⊕ Fin 1) (r : Fin 2), c v ≠ r →
        #(((cliquePendantEdgeGraph 2).neighborFinset v).filter (· ∈ c ⁻¹' {r})) =
          (cliquePendantEdgeGraph 2).degree v := by decide
    have hinter_same : ∀ v : Fin 2 ⊕ Fin 1,
        #(((cliquePendantEdgeGraph 2).neighborFinset v).filter (· ∈ c ⁻¹' {c v})) = 0 := by decide
    have hc : (cliquePendantEdgeGraph 2).IsFairTolerantColoringWith c 1 0 :=
      IsFairTolerantColoringWith.of_degree hsurj ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
        (fun v r hne ↦ by
          rw [(cliquePendantEdgeGraph 2).neighborInterCard_eq_card_filter v (c ⁻¹' {r}),
            hinter_ne v r hne, one_mul])
        (fun v ↦ by
          rw [(cliquePendantEdgeGraph 2).neighborInterCard_eq_card_filter v (c ⁻¹' {c v}),
            hinter_same v]; simp)
    exact IsFairTolerantColorable.le_fatChromaticNumber ⟨c, 1, 0, hc⟩

end CliquePendantEdgeGraph

/-! ### 2. Main Extremal Realization Without Connectivity Restrictions (Theorem 3.1) -/

section GeneralMainResults

/-- Theorem 3.1: for every integer `n ≥ 3`, there exist finite nonempty simple
graphs `G₁` and `G₂` satisfying `G₁.chromaticNumber = 1`, `G₁.fatChromaticNumber = n`,
`G₂.chromaticNumber = n`, and `G₂.fatChromaticNumber = 1`. -/
theorem exists_chromaticNumber_one_and_fatChromaticNumber_one
    {n : ℕ} (hn : 3 ≤ n) :
    (∃ (V₁ : Type) (_ : Fintype V₁) (_ : Nonempty V₁) (G₁ : SimpleGraph V₁),
      G₁.chromaticNumber = 1 ∧ G₁.fatChromaticNumber = n) ∧
    (∃ (V₂ : Type) (_ : Fintype V₂) (_ : Nonempty V₂) (G₂ : SimpleGraph V₂),
      G₂.chromaticNumber = n ∧ G₂.fatChromaticNumber = 1) := by
  refine ⟨⟨Fin n, inferInstance, ⟨⟨0, by omega⟩⟩, ⊥, ?_, ?_⟩,
    ⟨Fin ((n + 1) - 1) ⊕ Fin 1, inferInstance, ⟨Sum.inr 0⟩, cliquePendantEdgeGraph n,
      chromaticNumber_cliquePendantEdgeGraph (by omega),
      fatChromaticNumber_cliquePendantEdgeGraph hn⟩⟩
  · have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    exact chromaticNumber_bot
  · rw [fatChromaticNumber_bot_fintype, Fintype.card_fin]

/-! ### 3. Full-Generality Unboundedness and Non-Comparability -/

/-- Two-sided unboundedness of `χ^FAT(G) - χ(G)` (Question `\label{Q1}` and Section 3 Concluding
Remark): for every integer `M : ℤ`, there exist finite nonempty simple graphs `G` and `H` with
`M < χ^FAT(G) - χ(G)` and `χ^FAT(H) - χ(H) < -M`. -/
theorem unbounded_above_and_below_fatChromaticNumber_sub_chromaticNumber (M : ℤ) :
    (∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V),
      M < (G.fatChromaticNumber : ℤ) - (G.chromaticNumber.toNat : ℤ)) ∧
    (∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (H : SimpleGraph V),
      (H.fatChromaticNumber : ℤ) - (H.chromaticNumber.toNat : ℤ) < -M) := by
  let n : ℕ := max 3 (M.natAbs + 2)
  have hn3 : 3 ≤ n := le_max_left _ _
  have hnM : M.natAbs + 2 ≤ n := le_max_right _ _
  obtain ⟨⟨V₁, hF₁, hN₁, G₁, hχ₁, hfat₁⟩, ⟨V₂, hF₂, hN₂, G₂, hχ₂, hfat₂⟩⟩ :=
    exists_chromaticNumber_one_and_fatChromaticNumber_one hn3
  refine ⟨⟨V₁, hF₁, hN₁, G₁, ?_⟩, ⟨V₂, hF₂, hN₂, G₂, ?_⟩⟩
  · rw [hfat₁, hχ₁]; simp only [ENat.toNat_one]; omega
  · rw [hfat₂, hχ₂, ENat.toNat_natCast]; omega

/-- Two-sided unboundedness of `χ(G) - χ^FAT(G)` (Question `\label{Q1}` and Section 3 Concluding
Remark): for every integer `M : ℤ`, there exist finite nonempty simple graphs `H` and `G` with
`M < χ(H) - χ^FAT(H)` and `χ(G) - χ^FAT(G) < -M`. -/
theorem unbounded_above_and_below_chromaticNumber_sub_fatChromaticNumber (M : ℤ) :
    (∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (H : SimpleGraph V),
      M < (H.chromaticNumber.toNat : ℤ) - (H.fatChromaticNumber : ℤ)) ∧
    (∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V),
      (G.chromaticNumber.toNat : ℤ) - (G.fatChromaticNumber : ℤ) < -M) := by
  obtain ⟨⟨V₁, hF₁, hN₁, G₁, h₁⟩, ⟨V₂, hF₂, hN₂, H₂, h₂⟩⟩ :=
    unbounded_above_and_below_fatChromaticNumber_sub_chromaticNumber M
  exact ⟨⟨V₂, hF₂, hN₂, H₂, by omega⟩, ⟨V₁, hF₁, hN₁, G₁, by omega⟩⟩

/-- For every universe `u`, there is no function `f : ℕ → ℝ` bounding `G.fatChromaticNumber` in
terms of `G.chromaticNumber` across all finite nonempty simple graphs on `Type u`
(Question `\label{Q2}`). -/
theorem not_exists_bound_fatChromaticNumber_of_chromaticNumber_univ.{u} :
    ¬ ∃ f : ℕ → ℝ, ∀ (V : Type u) [Fintype V] [Nonempty V] (G : SimpleGraph V),
      (G.fatChromaticNumber : ℝ) ≤ f G.chromaticNumber.toNat := by
  rintro ⟨f, hf⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (max 3 (f 1))
  have hn_pos : 1 ≤ n := by
    have h3 : (3 : ℝ) < (n : ℝ) := (le_max_left 3 (f 1)).trans_lt hn
    have hn3 : 3 < n := by exact_mod_cast h3
    omega
  let _ : Nonempty (ULift.{u} (Fin n)) := ⟨ULift.up ⟨0, hn_pos⟩⟩
  have hle := hf (ULift.{u} (Fin n)) ⊥
  rw [fatChromaticNumber_bot_fintype, Fintype.card_ulift, Fintype.card_fin,
    chromaticNumber_bot, ENat.toNat_one] at hle
  linarith [le_max_right 3 (f 1)]

/-- There does not exist `f : ℕ → ℝ` such that
`(G.fatChromaticNumber : ℝ) ≤ f G.chromaticNumber.toNat` holds for every finite nonempty simple
graph `G` (Question `\label{Q2}`). -/
theorem not_exists_bound_fatChromaticNumber_of_chromaticNumber :
    ¬ ∃ f : ℕ → ℝ, ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V),
      (G.fatChromaticNumber : ℝ) ≤ f G.chromaticNumber.toNat :=
  not_exists_bound_fatChromaticNumber_of_chromaticNumber_univ.{0}

/-- For every universe `u`, there is no function `g : ℕ → ℝ` bounding `G.chromaticNumber` in
terms of `G.fatChromaticNumber` across all finite nonempty simple graphs on `Type u`
(Question `\label{Q3}`). -/
theorem not_exists_bound_chromaticNumber_of_fatChromaticNumber_univ.{u} :
    ¬ ∃ g : ℕ → ℝ, ∀ (V : Type u) [Fintype V] [Nonempty V] (G : SimpleGraph V),
      (G.chromaticNumber.toNat : ℝ) ≤ g G.fatChromaticNumber := by
  rintro ⟨g, hg⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (max 3 (g 1))
  have hn3 : 3 ≤ n := by
    have h3 : (3 : ℝ) < (n : ℝ) := (le_max_left 3 (g 1)).trans_lt hn
    have hlt : 3 < n := by exact_mod_cast h3
    omega
  let _ : Nonempty (ULift.{u} (Fin ((n + 1) - 1) ⊕ Fin 1)) := ⟨ULift.up (Sum.inr 0)⟩
  let H : SimpleGraph (ULift.{u} (Fin ((n + 1) - 1) ⊕ Fin 1)) :=
    (cliquePendantEdgeGraph n).comap ULift.down
  let φ : H ≃g cliquePendantEdgeGraph n :=
    { Equiv.ulift with map_rel_iff' := Iff.rfl }
  have hle := hg (ULift.{u} (Fin ((n + 1) - 1) ⊕ Fin 1)) H
  rw [φ.fatChromaticNumber_eq, fatChromaticNumber_cliquePendantEdgeGraph hn3,
    chromaticNumber_congr φ, chromaticNumber_cliquePendantEdgeGraph (by omega),
    ENat.toNat_natCast] at hle
  linarith [le_max_right 3 (g 1)]

/-- There does not exist `g : ℕ → ℝ` such that
`(G.chromaticNumber.toNat : ℝ) ≤ g G.fatChromaticNumber` holds for every finite nonempty simple
graph `G` (Question `\label{Q3}`). -/
theorem not_exists_bound_chromaticNumber_of_fatChromaticNumber :
    ¬ ∃ g : ℕ → ℝ, ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V),
      (G.chromaticNumber.toNat : ℝ) ≤ g G.fatChromaticNumber :=
  not_exists_bound_chromaticNumber_of_fatChromaticNumber_univ.{0}

/-- There exists a sequence of finite nonempty simple graphs `G n`
(`(⊥ : SimpleGraph (Fin (n + 3)))`) whose chromatic numbers equal `1` while
`(G n).fatChromaticNumber` diverges to `+∞` (Question `\label{Q4}`). -/
theorem exists_seq_chromaticNumber_one_tendsto_fatChromaticNumber :
    ∃ (V : ℕ → Type) (_ : ∀ n, Fintype (V n)) (_ : ∀ n, Nonempty (V n))
      (G : ∀ n, SimpleGraph (V n)),
      (∀ n, (G n).chromaticNumber = 1) ∧
        Filter.Tendsto (fun n ↦ (G n).fatChromaticNumber) Filter.atTop Filter.atTop := by
  refine ⟨fun n ↦ Fin (n + 3), fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    fun _ ↦ ⊥, fun _ ↦ chromaticNumber_bot, ?_⟩
  rw [Filter.tendsto_atTop_atTop]
  intro b
  refine ⟨b, fun n hn ↦ ?_⟩
  rw [fatChromaticNumber_bot_fintype, Fintype.card_fin]
  omega

/-- There exists a sequence of finite nonempty simple graphs `H n` (`cliquePendantEdgeGraph (n + 3)`
on `Fin (((n + 3) + 1) - 1) ⊕ Fin 1`) whose FAT chromatic numbers equal `1` while
`(H n).chromaticNumber.toNat` diverges to `+∞` (Question `\label{Q5}`). -/
theorem exists_seq_fatChromaticNumber_one_tendsto_chromaticNumber :
    ∃ (V : ℕ → Type) (_ : ∀ n, Fintype (V n)) (_ : ∀ n, Nonempty (V n))
      (H : ∀ n, SimpleGraph (V n)),
      (∀ n, (H n).fatChromaticNumber = 1) ∧
        Filter.Tendsto (fun n ↦ (H n).chromaticNumber.toNat) Filter.atTop Filter.atTop := by
  refine ⟨fun n ↦ Fin (((n + 3) + 1) - 1) ⊕ Fin 1, fun _ ↦ inferInstance,
    fun _ ↦ ⟨Sum.inr 0⟩, fun n ↦ cliquePendantEdgeGraph (n + 3),
    fun n ↦ fatChromaticNumber_cliquePendantEdgeGraph (by omega), ?_⟩
  rw [Filter.tendsto_atTop_atTop]
  intro b
  refine ⟨b, fun n hn ↦ ?_⟩
  rw [chromaticNumber_cliquePendantEdgeGraph (by omega), ENat.toNat_natCast]
  omega

/-! ### 4. Concrete Intended-Domain Non-Vacuity Witness -/

/-- Concrete intended-domain witness at `n = 3` on `(⊥ : SimpleGraph (Fin 3))` and
`cliquePendantEdgeGraph 3`, together with the sharpness contrast at `n = 2`. -/
theorem general_intended_domain_witness_three :
    (⊥ : SimpleGraph (Fin 3)).chromaticNumber = 1 ∧
      (⊥ : SimpleGraph (Fin 3)).fatChromaticNumber = 3 ∧
      (cliquePendantEdgeGraph 3).Connected ∧
      (cliquePendantEdgeGraph 3).minDegree = 1 ∧
      (cliquePendantEdgeGraph 3).chromaticNumber = 3 ∧
      (cliquePendantEdgeGraph 3).fatChromaticNumber = 1 ∧
      (cliquePendantEdgeGraph 2).chromaticNumber = 2 ∧
      (cliquePendantEdgeGraph 2).fatChromaticNumber = 2 := by
  refine ⟨chromaticNumber_bot, ?_, connected_cliquePendantEdgeGraph 3,
    minDegree_cliquePendantEdgeGraph (by decide),
    chromaticNumber_cliquePendantEdgeGraph (by decide),
    fatChromaticNumber_cliquePendantEdgeGraph (by decide),
    chromaticNumber_cliquePendantEdgeGraph (by decide),
    fatChromaticNumber_cliquePendantEdgeGraph_two⟩
  rw [fatChromaticNumber_bot_fintype, Fintype.card_fin]

end GeneralMainResults

end Papers.arxiv_2511_14871
