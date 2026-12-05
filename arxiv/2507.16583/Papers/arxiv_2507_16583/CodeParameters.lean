module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allison Beemer, Jessalyn Bolkema, "SASH:
   Decoding Community Structure in Graphs", arXiv:2507.16583 (v1),
   https://arxiv.org/abs/2507.16583. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.RestrictedStirling
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Papers.arxiv_2507_16583.CommunityCode

import PaperLib.Combinatorics.Enumerative.StirlingAsymptotics
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Order.Partition.Finpartition

/-!
# Community Code Parameters: Nonlinearity, Cardinalities, Weight Distributions, and Rate

This module formalizes Section II (weight distribution) and Section III (`sec:params`, Lemmas
3.1–3.3, Example 3.4 / Table 1, Remark 3.5, Lemma 3.6, and Corollary 3.7) of Beemer and Bolkema
(`arXiv:2507.16583v1`) under standard Lean axioms.

## Main declarations

* `communityCode_not_add_closed`, `communityCode_not_submodule`: Lemma 3.1 showing that
  `C_{n,m}` is not closed under binary addition and is not a linear code over `ZMod 2` for all
  `3 ≤ n` and `1 ≤ m ≤ n`.
* `bell_eq_sum_choose`, `communityCodeFinset_card_one_eq_sum_stirlingSecond`,
  `communityCodeFinset_card_one_eq_bellNumber`,
  `communityCodeFinset_card_one_eq_alternating_sum`: Lemma 3.2 expressing `|C_{n,1}|` via Mathlib's
  Bell numbers `Nat.bell`, Stirling numbers of the second kind, and the alternating-sum formula.
* `assocBellNumber`, `assocBellNumber_def`, `assocBellNumber_zero`,
  `assocBellNumber_eq_sum_stirlingSecondAssoc`, `assocBellNumber_eq_zero_of_lt`,
  `communityCodeFinset_card_eq_assocBellNumber`,
  `communityCodeFinset_card_eq_sum_stirlingSecondAssoc`, `assocBellNumber_eq_sum_choose`: Lemma 3.3
  defining the `m`-associated Bell number `B_m(n) := ∑_{k=1}^n S_m(n, k)` (with `B_m(0) = 1`),
  identifying `|C_{n,m}| = B_m(n)`, and proving its binomial recurrence.
* `PartitionType`, `partitionType_def`, `instDecidableEqPartitionType`, `PartitionType.ext`,
  `partitionTypeWeight`, `partitionTypeWeight_def`, `partitionTypeWeight_apply`,
  `partitionTypeOfFinpartition`, `partitionTypeOfFinpartition_def`,
  `partitionTypeOfFinpartition_parts`, `hammingNorm_graphUpperEquiv_clusterGraph`: partition types
  built on Mathlib's `Nat.Partition n` and codeword Hamming weights from part sizes.
* `weightDistribution`, `weightDistribution_def`, `weightDistribution_four_one`,
  `weightDistribution_four_two`, `table1_stirlingSecondAssoc_four`,
  `table1_partitionTypes_four`, `partitionTypeWeight_not_injective_twelve`: Section II weight
  distributions for `C_{4,1}` and `C_{4,2}`, Example 3.4 / Table 1 values of `S_m(4, k)` and
  partition-type weights for `n = 4`, and Remark 3.5 exhibiting `{6, 6}` and `{2, 2, 8}` of
  `n = 12` both having weight `30`.
* `codeRate`, `codeRate_def`, `communityCodeFinset_card_one_le_pow`,
  `communityCodeFinset_card_one_le_choose_mul_pow`, `tendsto_codeRate_fixed_m`,
  `tendsto_codeRate_ceil_div`: Lemma 3.6 and Corollary 3.7 proving that the asymptotic rate of
  `C_{n,m}` vanishes as `n → ∞` for fixed `m ≥ 1` and for `m = ⌈n / k⌉₊`.

## Source correspondence

* Section II (`sec:prelims`, weight distribution): `weightDistribution`, `weightDistribution_def`.
* Section III (`sec:params`, Lemma 3.1): `communityCode_not_add_closed`,
  `communityCode_not_submodule`.
* Section III (`sec:params`, Lemma 3.2 `\label{lem:size_m1}`): `bell_eq_sum_choose`,
  `communityCodeFinset_card_one_eq_sum_stirlingSecond`,
  `communityCodeFinset_card_one_eq_bellNumber`,
  `communityCodeFinset_card_one_eq_alternating_sum`.
* Section III (`sec:params`, Lemma 3.3): `assocBellNumber`, `assocBellNumber_def`,
  `assocBellNumber_zero`, `assocBellNumber_eq_sum_stirlingSecondAssoc`,
  `assocBellNumber_eq_zero_of_lt`, `communityCodeFinset_card_eq_assocBellNumber`,
  `communityCodeFinset_card_eq_sum_stirlingSecondAssoc`, `assocBellNumber_eq_sum_choose`.
* Section III (`sec:params`, Example 3.4, Table 1 `\label{tab:ex_wts_size}`):
  `weightDistribution_four_one`, `weightDistribution_four_two`,
  `table1_stirlingSecondAssoc_four`, `table1_partitionTypes_four`.
* Section III (`sec:params`, Remark 3.5): `PartitionType`, `partitionTypeWeight`,
  `partitionTypeOfFinpartition`, `hammingNorm_graphUpperEquiv_clusterGraph`,
  `partitionTypeWeight_not_injective_twelve`.
* Section III (`sec:params`, Lemma 3.6 `\label{lem:rate_to_0}` & Corollary 3.7): `codeRate`,
  `codeRate_def`, `communityCodeFinset_card_one_le_pow`,
  `communityCodeFinset_card_one_le_choose_mul_pow`, `tendsto_codeRate_fixed_m`,
  `tendsto_codeRate_ceil_div`.
-/

public section

namespace Papers.arxiv_2507_16583

open Finset Function
open scoped symmDiff

/-! ### Lemma 3.1: Nonlinearity of `C_{n,m}` -/

private def triangleThreeGraph (n : ℕ) (hn : 3 ≤ n) : SimpleGraph (Fin n) where
  Adj u v :=
    let v0 : Fin n := ⟨0, by omega⟩
    let v1 : Fin n := ⟨1, by omega⟩
    let v2 : Fin n := ⟨2, by omega⟩
    u ≠ v ∧ u ∈ ({v0, v1, v2} : Finset (Fin n)) ∧ v ∈ ({v0, v1, v2} : Finset (Fin n))
  symm := ⟨fun _ _ ⟨hne, hu, hv⟩ ↦ ⟨hne.symm, hv, hu⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private lemma isClusterGraph_triangleThreeGraph (n : ℕ) (hn : 3 ≤ n) :
    IsClusterGraph (triangleThreeGraph n hn) 1 := by
  classical
  rw [isClusterGraph_iff_isP3Free]
  refine ⟨fun u v w ⟨_, hu, _⟩ ⟨_, _, hw⟩ huw ↦ ⟨huw, hu, hw⟩,
    fun u ↦ Finset.card_pos.2 ⟨u, by simp⟩⟩

private lemma isClusterGraph_singleEdge_one {n : ℕ} (a b : Fin n) :
    IsClusterGraph (SimpleGraph.edge a b) 1 := by
  classical
  rw [isClusterGraph_iff_isP3Free]
  refine ⟨fun u v w huv hvw huw ↦ ?_, fun u ↦ Finset.card_pos.2 ⟨u, by simp⟩⟩
  rw [SimpleGraph.edge_adj] at huv hvw
  rcases huv.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hvw.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    simp_all

/-- **Lemma 3.1** (non-closure under addition): for `3 ≤ n` and `1 ≤ m ≤ n`, the community code
`C_{n,m}` is not closed under binary coordinatewise addition. -/
theorem communityCode_not_add_closed {n m : ℕ} (hn : 3 ≤ n) (hm₁ : 1 ≤ m) (hmn : m ≤ n) :
    ¬ ∀ x ∈ communityCode n m, ∀ y ∈ communityCode n m, x + y ∈ communityCode n m := by
  classical
  intro hclosed
  by_cases hm2 : 2 ≤ m
  · have h1 : (1 : Fin (n.choose 2) → ZMod 2) ∈ communityCode n m :=
      one_mem_communityCode hmn
    have h11 : (1 : Fin (n.choose 2) → ZMod 2) + 1 = 0 := by
      ext k
      change (1 : ZMod 2) + 1 = 0
      decide
    have h0 : (0 : Fin (n.choose 2) → ZMod 2) ∈ communityCode n m := h11 ▸ hclosed 1 h1 1 h1
    rw [mem_communityCode_iff, ← graphUpperEquiv_bot n, Equiv.symm_apply_apply,
      isClusterGraph_iff_isP3Free] at h0
    let v0 : Fin n := ⟨0, by omega⟩
    have hdeg := h0.2 v0
    have hsub : ({v : Fin n | v = v0 ∨ (⊥ : SimpleGraph (Fin n)).Adj v0 v} : Finset (Fin n)) =
        {v0} := by
      ext v
      simp
    rw [hsub, Finset.card_singleton] at hdeg
    omega
  · have hm1 : m = 1 := by omega
    subst hm1
    let v0 : Fin n := ⟨0, by omega⟩
    let v1 : Fin n := ⟨1, by omega⟩
    let v2 : Fin n := ⟨2, by omega⟩
    let G : SimpleGraph (Fin n) := triangleThreeGraph n hn
    let G' : SimpleGraph (Fin n) := SimpleGraph.edge v0 v1
    have hG : graphUpperEquiv n G ∈ communityCode n 1 := by
      rw [mem_communityCode_iff, Equiv.symm_apply_apply]
      exact isClusterGraph_triangleThreeGraph n hn
    have hG' : graphUpperEquiv n G' ∈ communityCode n 1 := by
      rw [mem_communityCode_iff, Equiv.symm_apply_apply]
      exact isClusterGraph_singleEdge_one v0 v1
    have hsum : graphUpperEquiv n (G ∆ G') ∈ communityCode n 1 := by
      rw [graphUpperEquiv_symmDiff]
      exact hclosed _ hG _ hG'
    rw [mem_communityCode_iff, Equiv.symm_apply_apply, isClusterGraph_iff_isP3Free] at hsum
    have hv01 : v0 ≠ v1 := by intro h; have := congrArg Fin.val h; dsimp [v0, v1] at this; omega
    have hv02 : v0 ≠ v2 := by intro h; have := congrArg Fin.val h; dsimp [v0, v2] at this; omega
    have hv21 : v2 ≠ v1 := by intro h; have := congrArg Fin.val h; dsimp [v2, v1] at this; omega
    have hadj02 : (G ∆ G').Adj v0 v2 := by
      rw [symmDiff_def, SimpleGraph.sup_adj, SimpleGraph.sdiff_adj]
      left
      refine ⟨⟨hv02, by simp [v0], by simp [v2]⟩, ?_⟩
      simp only [G', SimpleGraph.edge_adj, not_and]
      exact fun h _ ↦ h.elim (fun h1 ↦ hv21 h1.2) (fun h1 ↦ hv01 h1.1)
    have hadj21 : (G ∆ G').Adj v2 v1 := by
      rw [symmDiff_def, SimpleGraph.sup_adj, SimpleGraph.sdiff_adj]
      left
      refine ⟨⟨hv21, by simp [v2], by simp [v1]⟩, ?_⟩
      simp only [G', SimpleGraph.edge_adj, not_and]
      exact fun h _ ↦ h.elim (fun h1 ↦ hv02 h1.1.symm) (fun h1 ↦ hv21 h1.1)
    have hadj01 := hsum.1 v0 v2 v1 hadj02 hadj21 hv01
    rw [symmDiff_def, SimpleGraph.sup_adj, SimpleGraph.sdiff_adj, SimpleGraph.sdiff_adj] at hadj01
    have hG01 : G.Adj v0 v1 := ⟨hv01, by simp [v0], by simp [v1]⟩
    have hG'01 : G'.Adj v0 v1 := by simp [G', SimpleGraph.edge_adj, hv01]
    rcases hadj01 with ⟨_, hnot⟩ | ⟨_, hnot⟩
    · exact hnot hG'01
    · exact hnot hG01

/-- **Lemma 3.1** (nonlinearity): for `3 ≤ n` and `1 ≤ m ≤ n`, `C_{n,m}` is not the underlying
set of any `(ZMod 2)`-submodule of `Fin (n.choose 2) → ZMod 2`. -/
theorem communityCode_not_submodule {n m : ℕ} (hn : 3 ≤ n) (hm₁ : 1 ≤ m) (hmn : m ≤ n) :
    ¬ ∃ V : Submodule (ZMod 2) (Fin (n.choose 2) → ZMod 2), (V : Set _) = communityCode n m := by
  rintro ⟨V, hV⟩
  refine communityCode_not_add_closed hn hm₁ hmn fun x hx y hy ↦ ?_
  rw [← hV, SetLike.mem_coe] at hx hy ⊢
  exact V.add_mem hx hy

/-! ### Partition recursion helpers for Lemmas 3.2 and 3.3 -/

private def mapFinpartition {α β : Type*} [DecidableEq α] [DecidableEq β]
    {t : Finset β} (f : β ↪ α) (Q : Finpartition t) : Finpartition (t.map f) where
  parts := Q.parts.map ⟨Finset.map f, Finset.map_injective f⟩
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint, Finset.coe_map]
    rintro _ ⟨B₁, hB₁, rfl⟩ _ ⟨B₂, hB₂, rfl⟩ hne
    have hBne : B₁ ≠ B₂ := fun h ↦ hne (congrArg (Finset.map f) h)
    exact (Finset.disjoint_map f).2 (Q.disjoint hB₁ hB₂ hBne)
  sup_parts := by
    rw [Finset.sup_map]
    change Q.parts.sup (fun B ↦ B.map f) = t.map f
    ext a
    simp only [Finset.mem_sup, Finset.mem_map]
    constructor
    · rintro ⟨B, hB, b, hb, rfl⟩
      exact ⟨b, Q.le hB hb, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨B, hB, hbB⟩ := Q.exists_mem hb
      exact ⟨B, hB, b, hbB, rfl⟩
  bot_notMem := by
    rw [Finset.mem_map]
    rintro ⟨B, hB, hemp⟩
    change B.map f = ⊥ at hemp
    have hemp' : B = ⊥ := by
      ext b
      simp only [Finset.bot_eq_empty, Finset.notMem_empty, iff_false]
      intro hb
      have hfb : f b ∈ B.map f := Finset.mem_map_of_mem f hb
      rw [hemp] at hfb
      simp at hfb
    exact Q.bot_notMem (hemp' ▸ hB)

private noncomputable def preimageFinpartition {α β : Type*} [DecidableEq α] [DecidableEq β]
    {t : Finset β} (f : β ↪ α) (P : Finpartition (t.map f)) : Finpartition t where
  parts := P.parts.image fun C ↦ C.preimage f (f.injective.injOn)
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint, Finset.coe_image]
    rintro _ ⟨C₁, hC₁, rfl⟩ _ ⟨C₂, hC₂, rfl⟩ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro b hb₁ hb₂
    simp only [id_eq, Finset.mem_preimage] at hb₁ hb₂
    have hCeq := P.eq_of_mem_parts hC₁ hC₂ hb₁ hb₂
    exact hne (congrArg (fun C ↦ C.preimage f (f.injective.injOn)) hCeq)
  sup_parts := by
    ext b
    simp only [Finset.mem_sup, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨C, hC, rfl⟩, hb⟩
      have hb' : f b ∈ C := Finset.mem_preimage.1 hb
      obtain ⟨x, hx, hxeq⟩ := Finset.mem_map.1 (P.le hC hb')
      exact f.injective hxeq ▸ hx
    · intro hb
      obtain ⟨C, hC, hfb⟩ := P.exists_mem (Finset.mem_map_of_mem f hb)
      exact ⟨C.preimage f (f.injective.injOn), ⟨C, hC, rfl⟩, Finset.mem_preimage.2 hfb⟩
  bot_notMem := by
    rw [Finset.bot_eq_empty, Finset.mem_image]
    rintro ⟨C, hC, hemp⟩
    obtain ⟨a, ha⟩ := P.nonempty_of_mem_parts hC
    obtain ⟨b, _, rfl⟩ := Finset.mem_map.1 (P.le hC ha)
    have hb : b ∈ C.preimage f (f.injective.injOn) := Finset.mem_preimage.2 ha
    rw [hemp] at hb
    simp at hb

private noncomputable def finpartitionMapEquiv {α β : Type*} [DecidableEq α] [DecidableEq β]
    {t : Finset β} (f : β ↪ α) : Finpartition t ≃ Finpartition (t.map f) where
  toFun := mapFinpartition f
  invFun := preimageFinpartition f
  left_inv Q := by
    apply Finpartition.ext
    ext B
    simp only [preimageFinpartition, mapFinpartition, Finset.mem_image, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨_, ⟨B', hB', rfl⟩, rfl⟩
      convert hB' using 1
      ext x
      simp
    · intro hB
      refine ⟨B.map f, ⟨B, hB, rfl⟩, ?_⟩
      ext x
      simp
  right_inv P := by
    apply Finpartition.ext
    ext C
    simp only [mapFinpartition, preimageFinpartition, Finset.mem_map, Finset.mem_image,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨_, ⟨C', hC', rfl⟩, rfl⟩
      convert hC' using 1
      ext a
      simp only [Finset.mem_map, Finset.mem_preimage]
      exact ⟨fun ⟨b, hb, hba⟩ ↦ hba ▸ hb, fun ha ↦ by
        obtain ⟨b, _, rfl⟩ := Finset.mem_map.1 (P.le hC' ha)
        exact ⟨b, ha, rfl⟩⟩
    · intro hC
      refine ⟨C.preimage f (f.injective.injOn), ⟨C, hC, rfl⟩, ?_⟩
      ext a
      simp only [Finset.mem_map, Finset.mem_preimage]
      exact ⟨fun ⟨b, hb, hba⟩ ↦ hba ▸ hb, fun ha ↦ by
        obtain ⟨b, _, rfl⟩ := Finset.mem_map.1 (P.le hC ha)
        exact ⟨b, ha, rfl⟩⟩

private lemma card_finpartition_all_ge_map {α β : Type*} [DecidableEq α] [DecidableEq β]
    {t : Finset β} (f : β ↪ α) (m : ℕ) :
    #{Q : Finpartition t | ∀ B ∈ Q.parts, m ≤ B.card} =
      #{P : Finpartition (t.map f) | ∀ C ∈ P.parts, m ≤ C.card} := by
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  let e := finpartitionMapEquiv (t := t) f
  refine Fintype.card_congr
    { toFun := fun ⟨Q, hQ⟩ ↦ ⟨e Q, fun C hC ↦ ?_⟩
      invFun := fun ⟨P, hP⟩ ↦ ⟨e.symm P, fun B hB ↦ ?_⟩
      left_inv := fun ⟨Q, _⟩ ↦ Subtype.ext (e.symm_apply_apply Q)
      right_inv := fun ⟨P, _⟩ ↦ Subtype.ext (e.apply_symm_apply P) }
  · simp only [e, finpartitionMapEquiv, Equiv.coe_fn_mk, mapFinpartition, Finset.mem_map,
      Function.Embedding.coeFn_mk] at hC
    obtain ⟨B, hB, rfl⟩ := hC
    rw [Finset.card_map]
    exact hQ B hB
  · simp only [e, finpartitionMapEquiv, Equiv.coe_fn_symm_mk, preimageFinpartition,
      Finset.mem_image] at hB
    obtain ⟨C, hC, rfl⟩ := hB
    have hmapC : (C.preimage f (f.injective.injOn)).map f = C := by
      ext a
      simp only [Finset.mem_map, Finset.mem_preimage]
      exact ⟨fun ⟨b, hb, hba⟩ ↦ hba ▸ hb, fun ha ↦ by
        obtain ⟨b, _, rfl⟩ := Finset.mem_map.1 (P.le hC ha)
        exact ⟨b, ha, rfl⟩⟩
    rw [← Finset.card_map (f := f), hmapC]
    exact hP C hC

private lemma card_finpartition_all_ge_of_card_eq {α : Type*} [Fintype α] [DecidableEq α]
    {s : Finset α} {k m : ℕ} (hs : s.card = k) :
    #{Q : Finpartition s | ∀ B ∈ Q.parts, m ≤ B.card} =
      #{Q : Finpartition (Finset.univ : Finset (Fin k)) | ∀ B ∈ Q.parts, m ≤ B.card} := by
  let e : {x : α // x ∈ s} ≃ Fin k := Fintype.equivFinOfCardEq (by simpa using hs)
  let f : Fin k ↪ α := e.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hmap : (Finset.univ : Finset (Fin k)).map f = s := by
    ext a
    simp only [Finset.mem_map, Finset.mem_univ, true_and, f, Function.Embedding.trans_apply,
      Equiv.coe_toEmbedding, Function.Embedding.coe_subtype]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e.symm i).2, fun ha ↦ ⟨e ⟨a, ha⟩, by simp⟩⟩
  have h1 := card_finpartition_all_ge_map (t := Finset.univ) f m
  rw [hmap] at h1
  convert h1.symm

private lemma card_filter_part_eq_insert_univ {n m : ℕ} {t : Finset (Fin (n + 1))}
    (htm : m ≤ (insert (0 : Fin (n + 1)) t).card) :
    #{P : Finpartition (Finset.univ : Finset (Fin (n + 1))) |
        (∀ B ∈ P.parts, m ≤ B.card) ∧ P.part 0 = insert 0 t} =
      #{Q : Finpartition ((Finset.univ.erase (0 : Fin (n + 1))) \ t) |
        ∀ B ∈ Q.parts, m ≤ B.card} := by
  symm
  let s₀ : Finset (Fin (n + 1)) := Finset.univ.erase 0
  have hdisj : Disjoint (s₀ \ t) (insert (0 : Fin (n + 1)) t) :=
    Finset.disjoint_insert_right.2 ⟨fun h ↦ by simp [s₀] at h, Finset.sdiff_disjoint⟩
  have hsup : (s₀ \ t) ⊔ insert (0 : Fin (n + 1)) t = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert,
      Finset.mem_univ, iff_true, s₀, Finset.mem_erase]
    by_cases hx0 : x = 0
    · exact Or.inr (Or.inl hx0)
    · by_cases hxt : x ∈ t
      · exact Or.inr (Or.inr hxt)
      · exact Or.inl ⟨⟨hx0, trivial⟩, hxt⟩
  have hsub : s₀ \ t ≤ (Finset.univ : Finset (Fin (n + 1))) := Finset.subset_univ _
  let extT : Finpartition (s₀ \ t) → Finpartition (Finset.univ : Finset (Fin (n + 1))) :=
    fun Q ↦ Q.extend (Finset.insert_ne_empty 0 t) hdisj hsup
  refine Finset.card_bij (fun Q _ ↦ extT Q) (fun Q hQ ↦ ?_)
    (fun Q₁ _ Q₂ _ hEq ↦ (Finpartition.restrict_extend Q₁ _ hdisj hsup hsub).symm.trans
      ((congrArg (fun P ↦ P.restrict hsub) hEq).trans
        (Finpartition.restrict_extend Q₂ _ hdisj hsup hsub)))
    fun P hP ↦ ?_
  · have hQge := (Finset.mem_filter.1 hQ).2
    have hge : ∀ B ∈ (extT Q).parts, m ≤ B.card := fun B hB ↦ by
      rw [Finpartition.extend_parts, Finset.mem_insert] at hB
      rcases hB with rfl | hB
      · exact htm
      · exact hQge B hB
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
      ⟨hge, Finpartition.part_eq_of_mem _
        (by rw [Finpartition.extend_parts]; exact Finset.mem_insert_self _ _)
        (Finset.mem_insert_self 0 t)⟩
  · obtain ⟨hPge, hPa⟩ := (Finset.mem_filter.1 hP).2
    have hPa_mem : insert (0 : Fin (n + 1)) t ∈ P.parts :=
      hPa ▸ P.part_mem.2 (Finset.mem_univ 0)
    have hDst : ∀ {D : Finset (Fin (n + 1))},
        D ∈ P.parts → D ≠ insert 0 t → D ⊆ s₀ \ t := fun hD hDne x hxD ↦ by
      have hxnot := Finset.disjoint_left.1 (P.disjoint hD hPa_mem hDne) hxD
      refine Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨fun hx0 ↦ hxnot ?_, Finset.mem_univ x⟩,
        fun hxt ↦ hxnot (Finset.mem_insert_of_mem hxt)⟩
      rw [hx0]
      exact Finset.mem_insert_self 0 t
    have hQparts : (P.restrict hsub).parts = P.parts.erase (insert 0 t) := by
      ext B
      simp only [Finpartition.parts_restrict, Finset.mem_erase, Finset.mem_image,
        Finset.bot_eq_empty]
      refine ⟨?_, fun ⟨hBne, hB⟩ ↦ ⟨P.ne_empty hB, B, hB, Finset.inter_eq_left.2 (hDst hB hBne)⟩⟩
      rintro ⟨hBne, D, hD, rfl⟩
      rcases eq_or_ne D (insert 0 t) with rfl | hDne
      · refine absurd (Finset.eq_empty_iff_forall_notMem.2 fun x hx ↦ ?_) hBne
        rcases Finset.mem_insert.1 (Finset.mem_inter.1 hx).1 with rfl | hxt
        · have hs0 := (Finset.mem_sdiff.1 (Finset.mem_inter.1 hx).2).1
          simp [s₀] at hs0
        · exact (Finset.mem_sdiff.1 (Finset.mem_inter.1 hx).2).2 hxt
      · change D ∩ (s₀ \ t) ≠ insert 0 t ∧ D ∩ (s₀ \ t) ∈ P.parts
        rw [Finset.inter_eq_left.2 (hDst hD hDne)]
        exact ⟨hDne, hD⟩
    refine ⟨P.restrict hsub, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
      Finpartition.ext (by
        simp only [extT, Finpartition.extend_parts, hQparts, Finset.insert_erase hPa_mem])⟩
    rw [hQparts]
    exact fun B hB ↦ hPge B (Finset.mem_of_mem_erase hB)

private lemma card_finpartition_univ_all_ge_succ (n m : ℕ) (hm : 1 ≤ m) :
    #{P : Finpartition (Finset.univ : Finset (Fin (n + 1))) | ∀ B ∈ P.parts, m ≤ B.card} =
      ∑ k ∈ Finset.range (n + 2 - m), n.choose k *
        #{Q : Finpartition (Finset.univ : Finset (Fin k)) | ∀ B ∈ Q.parts, m ≤ B.card} := by
  let F : Finset (Finpartition (Finset.univ : Finset (Fin (n + 1)))) :=
    {P | ∀ B ∈ P.parts, m ≤ B.card}
  let s₀ : Finset (Fin (n + 1)) := Finset.univ.erase 0
  have hs₀_card : s₀.card = n := by simp [s₀]
  have hmaps : ∀ P ∈ F,
      n - ((P.part 0).erase 0).card ∈ Finset.range (n + 2 - m) := fun P hP ↦ by
    have hge : m ≤ (P.part 0).card :=
      (Finset.mem_filter.1 hP).2 _ (P.part_mem.2 (Finset.mem_univ 0))
    have her : ((P.part 0).erase 0).card + 1 = (P.part 0).card :=
      Finset.card_erase_add_one (P.mem_part (Finset.mem_univ 0))
    have hsub : (P.part 0).erase 0 ⊆ s₀ := Finset.erase_subset_erase 0 (Finset.subset_univ _)
    have hle : ((P.part 0).erase 0).card ≤ n := le_trans (Finset.card_le_card hsub) hs₀_card.le
    exact Finset.mem_range.2 (by omega)
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_lt : k < n + 2 - m := Finset.mem_range.1 hk
  let G_k : Finset (Finpartition (Finset.univ : Finset (Fin (n + 1)))) :=
    F.filter fun P ↦ n - ((P.part 0).erase 0).card = k
  have hmaps_t : ∀ P ∈ G_k, (P.part 0).erase 0 ∈ s₀.powersetCard (n - k) := fun P hP ↦ by
    obtain ⟨hPF, hPk⟩ := Finset.mem_filter.1 hP
    have hsub : (P.part 0).erase 0 ⊆ s₀ := Finset.erase_subset_erase 0 (Finset.subset_univ _)
    have hle : ((P.part 0).erase 0).card ≤ n := le_trans (Finset.card_le_card hsub) hs₀_card.le
    exact Finset.mem_powersetCard.2 ⟨hsub, by omega⟩
  change #G_k = _
  rw [Finset.card_eq_sum_card_fiberwise hmaps_t]
  have hfib : ∀ t ∈ s₀.powersetCard (n - k),
      #{P ∈ G_k | (P.part 0).erase 0 = t} =
        #{Q : Finpartition (Finset.univ : Finset (Fin k)) | ∀ B ∈ Q.parts, m ≤ B.card} := by
    intro t ht
    obtain ⟨hts, htcard⟩ := Finset.mem_powersetCard.1 ht
    have ht0 : (0 : Fin (n + 1)) ∉ t := fun h ↦ by
      have := hts h
      simp [s₀] at this
    have htm : m ≤ (insert (0 : Fin (n + 1)) t).card := by
      rw [Finset.card_insert_of_notMem ht0, htcard]
      omega
    have hfilt : G_k.filter (fun P ↦ (P.part 0).erase 0 = t) =
        Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset (Fin (n + 1))) ↦
          (∀ B ∈ P.parts, m ≤ B.card) ∧ P.part 0 = insert 0 t) := by
      ext P
      simp only [G_k, F, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨hPge, _⟩, rfl⟩
        exact ⟨hPge, (Finset.insert_erase (P.mem_part (Finset.mem_univ 0))).symm⟩
      · rintro ⟨hPge, hP0⟩
        have her : (P.part 0).erase 0 = t := by rw [hP0, Finset.erase_insert ht0]
        exact ⟨⟨hPge, by rw [her, htcard]; omega⟩, her⟩
    rw [hfilt, card_filter_part_eq_insert_univ htm]
    have hsdiff_card : (s₀ \ t).card = k := by
      rw [Finset.card_sdiff_of_subset hts, hs₀_card, htcard]
      omega
    exact card_finpartition_all_ge_of_card_eq hsdiff_card
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_powersetCard, hs₀_card,
    Nat.choose_symm (by omega : k ≤ n), smul_eq_mul]

/-! ### Lemma 3.2: Bell number cardinality for `m = 1` -/

/-- Binomial recurrence `B_n = ∑_{k=0}^{n-1} \binom{n-1}{k} B_k` for `1 ≤ n` (Lemma 3.2). -/
theorem bell_eq_sum_choose {n : ℕ} (hn : 1 ≤ n) :
    n.bell = ∑ k ∈ Finset.range n, (n - 1).choose k * k.bell := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.bell_succ, ← Nat.range_succ_eq_Iic, Nat.add_sub_cancel]
  calc
    ∑ i ∈ Finset.range (m + 1), m.choose i * (m - i).bell
        = ∑ i ∈ Finset.range (m + 1), m.choose (m - i) * (m - i).bell := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Nat.choose_symm (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
    _ = ∑ k ∈ Finset.range (m + 1), m.choose k * k.bell :=
          Finset.sum_range_reflect (fun k ↦ m.choose k * k.bell) (m + 1)

/-- **Lemma 3.2** (Stirling sum): for `1 ≤ n`,
`|C_{n,1}| = ∑_{k=1}^n \genfrac{\{}{\}}{0pt}{}{n}{k}`. -/
theorem communityCodeFinset_card_one_eq_sum_stirlingSecond {n : ℕ} (hn : 1 ≤ n) :
    (communityCodeFinset n 1).card = ∑ k ∈ Finset.Icc 1 n, Nat.stirlingSecond n k := by
  rw [communityCodeFinset_card_eq_card_finpartition]
  have hall := Finpartition.card_filter_all_ge (Finset.univ : Finset (Fin n)) le_rfl
  rw [Finset.card_univ, Fintype.card_fin, Nat.div_one] at hall
  have hcongr : #{P : Finpartition (Finset.univ : Finset (Fin n)) | ∀ B ∈ P.parts, 1 ≤ B.card} =
      ∑ k ∈ Finset.range (n + 1), Nat.stirlingSecondAssoc 1 n k := by
    convert hall
  rw [hcongr]
  have hset : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hset, Finset.sum_insert (by simp)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp [Nat.stirlingSecondAssoc_one_left]

/-- **Lemma 3.2** (Bell number): for every `n`, `|C_{n,1}| = B_n`. -/
theorem communityCodeFinset_card_one_eq_bellNumber (n : ℕ) :
    (communityCodeFinset n 1).card = n.bell := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      rw [communityCodeFinset_card_eq_card_finpartition, Nat.bell_zero]
      have : Unique (Finpartition (Finset.univ : Finset (Fin 0))) := by
        have hemp : (Finset.univ : Finset (Fin 0)) = ⊥ := rfl
        exact hemp ▸ inferInstance
      have huniv : ({P : Finpartition (Finset.univ : Finset (Fin 0)) |
          ∀ B ∈ P.parts, 1 ≤ B.card} : Finset _) = Finset.univ := by
        ext P
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        intro B hB
        exact Finset.card_pos.2 (P.nonempty_of_mem_parts hB)
      rw [huniv, Finset.card_univ, Fintype.card_unique]
    | succ n' =>
      rw [communityCodeFinset_card_eq_card_finpartition,
        card_finpartition_univ_all_ge_succ n' 1 le_rfl, show n' + 2 - 1 = n' + 1 by omega,
        bell_eq_sum_choose (Nat.succ_pos n'), Nat.succ_eq_add_one, Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [← communityCodeFinset_card_eq_card_finpartition, ih k (Finset.mem_range.1 hk)]

/-- **Lemma 3.2** (alternating-sum formula): for `1 ≤ n`,
`|C_{n,1}| = ∑_{k=1}^n ∑_{i=0}^k (-1)^{k-i} i^n / ((k-i)! i!)`. -/
theorem communityCodeFinset_card_one_eq_alternating_sum {n : ℕ} (hn : 1 ≤ n) :
    ((communityCodeFinset n 1).card : ℝ) =
      ∑ k ∈ Finset.Icc 1 n, ∑ i ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ (k - i) * ((i : ℝ) ^ n / (((k - i).factorial : ℝ) * (i.factorial : ℝ))) := by
  rw [communityCodeFinset_card_one_eq_sum_stirlingSecond hn, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Nat.stirlingSecond_eq_sum_range_div_mul_factorial]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm (i.factorial : ℝ)]

/-! ### Lemma 3.3: `m`-associated Bell number cardinality for `m > 1` -/

/-- The `m`-associated Bell number `B_m(n) := ∑_{k=0}^n S_m(n, k)` (with `B_m(0) = 1` and
`B_m(n) = ∑_{k=1}^n S_m(n, k)` for `n ≥ 1`). -/
@[expose] def assocBellNumber (m n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), Nat.stirlingSecondAssoc m n k

theorem assocBellNumber_def (m n : ℕ) :
    assocBellNumber m n = ∑ k ∈ Finset.range (n + 1), Nat.stirlingSecondAssoc m n k :=
  rfl

/-- Base value `B_m(0) = 1`. -/
@[simp, grind =]
theorem assocBellNumber_zero (m : ℕ) : assocBellNumber m 0 = 1 := by
  simp [assocBellNumber]

/-- Sum over positive part counts `B_m(n) = ∑_{k=1}^n S_m(n, k)` for `1 ≤ n` (Lemma 3.3). -/
theorem assocBellNumber_eq_sum_stirlingSecondAssoc {m n : ℕ} (hn : 1 ≤ n) :
    assocBellNumber m n = ∑ k ∈ Finset.Icc 1 n, Nat.stirlingSecondAssoc m n k := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hset : Finset.range (n' + 1 + 1) = insert 0 (Finset.Icc 1 (n' + 1)) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [assocBellNumber_def, hset, Finset.sum_insert (by simp),
    Nat.stirlingSecondAssoc_succ_zero, zero_add]

/-- Vanishing `B_m(n) = 0` for `1 ≤ n < m`. -/
theorem assocBellNumber_eq_zero_of_lt {m n : ℕ} (hn : 1 ≤ n) (hnm : n < m) :
    assocBellNumber m n = 0 := by
  rw [assocBellNumber_def, Finset.sum_eq_zero]
  intro k _
  cases k with
  | zero =>
    obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact Nat.stirlingSecondAssoc_succ_zero m n'
  | succ k' =>
    exact Nat.stirlingSecondAssoc_eq_zero_of_lt_mul (by omega) (by nlinarith)

/-- **Lemma 3.3** (`m`-associated Bell number): for `1 ≤ m`, `|C_{n,m}| = B_m(n)`. -/
theorem communityCodeFinset_card_eq_assocBellNumber {n m : ℕ} (hm : 1 ≤ m) :
    (communityCodeFinset n m).card = assocBellNumber m n := by
  rw [communityCodeFinset_card_eq_card_finpartition]
  have hall := Finpartition.card_filter_all_ge (Finset.univ : Finset (Fin n)) hm
  rw [Finset.card_univ, Fintype.card_fin] at hall
  have hcongr : #{P : Finpartition (Finset.univ : Finset (Fin n)) | ∀ B ∈ P.parts, m ≤ B.card} =
      ∑ k ∈ Finset.range (n / m + 1), Nat.stirlingSecondAssoc m n k := by
    convert hall
  rw [hcongr, assocBellNumber_def]
  have hsub : Finset.range (n / m + 1) ⊆ Finset.range (n + 1) :=
    Finset.range_mono (Nat.succ_le_succ (Nat.div_le_self n m))
  refine Finset.sum_subset hsub fun k hk hknot ↦ ?_
  have hlt : n < k * m := by
    simp only [Finset.mem_range, not_lt] at hknot
    by_contra hle
    push Not at hle
    have := (Nat.le_div_iff_mul_le hm).2 hle
    omega
  exact Nat.stirlingSecondAssoc_eq_zero_of_lt_mul hm hlt

/-- **Lemma 3.3** (associated Stirling sum): for `1 ≤ m ≤ n`,
`|C_{n,m}| = ∑_{k=1}^n S_m(n, k)`. -/
theorem communityCodeFinset_card_eq_sum_stirlingSecondAssoc {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    (communityCodeFinset n m).card = ∑ k ∈ Finset.Icc 1 n, Nat.stirlingSecondAssoc m n k := by
  rw [communityCodeFinset_card_eq_assocBellNumber hm,
    assocBellNumber_eq_sum_stirlingSecondAssoc (le_trans hm hmn)]

/-- Binomial recurrence `B_m(n) = ∑_{k=0}^{n-m} \binom{n-1}{k} B_m(k)` for `1 ≤ m ≤ n`
(Lemma 3.3). -/
theorem assocBellNumber_eq_sum_choose {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    assocBellNumber m n =
      ∑ k ∈ Finset.range (n - m + 1), (n - 1).choose k * assocBellNumber m k := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' (le_trans hm hmn)
  rw [← communityCodeFinset_card_eq_assocBellNumber hm,
    communityCodeFinset_card_eq_card_finpartition,
    card_finpartition_univ_all_ge_succ n' m hm,
    show n' + 1 - m + 1 = n' + 2 - m by omega, Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← communityCodeFinset_card_eq_card_finpartition,
    communityCodeFinset_card_eq_assocBellNumber hm]

/-! ### Partition types and codeword Hamming weights -/

/-- A partition type of `n` with minimum part size `m`: an integer partition `p : Nat.Partition n`
in which every part is at least `m`. -/
@[expose] def PartitionType (n m : ℕ) : Type :=
  {p : Nat.Partition n // ∀ a ∈ p.parts, m ≤ a}

theorem partitionType_def (n m : ℕ) :
    PartitionType n m = {p : Nat.Partition n // ∀ a ∈ p.parts, m ≤ a} :=
  rfl

instance instDecidableEqPartitionType (n m : ℕ) : DecidableEq (PartitionType n m) :=
  inferInstanceAs (DecidableEq {p : Nat.Partition n // ∀ a ∈ p.parts, m ≤ a})

@[ext]
theorem PartitionType.ext {n m : ℕ} {μ₁ μ₂ : PartitionType n m} (h : μ₁.1.parts = μ₂.1.parts) :
    μ₁ = μ₂ :=
  Subtype.ext (Nat.Partition.ext h)

/-- The Hamming weight of a cluster graph with partition type `μ`: `∑_{a ∈ μ} \binom{a}{2}`. -/
@[expose] def partitionTypeWeight {n m : ℕ} (μ : PartitionType n m) : ℕ :=
  (μ.1.parts.map fun a ↦ a.choose 2).sum

theorem partitionTypeWeight_def {n m : ℕ} (μ : PartitionType n m) :
    partitionTypeWeight μ = (μ.1.parts.map fun a ↦ a.choose 2).sum :=
  rfl

@[simp]
theorem partitionTypeWeight_apply {n m : ℕ} (μ : PartitionType n m) :
    partitionTypeWeight μ = (μ.1.parts.map fun a ↦ a.choose 2).sum :=
  rfl

/-- The partition type (integer partition of block sizes) of a vertex partition of `Fin n` whose
blocks all have cardinality at least `m`. -/
@[expose] def partitionTypeOfFinpartition {n m : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (hP : ∀ B ∈ P.parts, m ≤ B.card) :
    PartitionType n m :=
  ⟨{ parts := P.parts.val.map Finset.card
     parts_pos := by
       intro a ha
       obtain ⟨B, hB, rfl⟩ := Multiset.mem_map.1 ha
       exact Finset.card_pos.2 (P.nonempty_of_mem_parts (Finset.mem_def.2 hB))
     parts_sum := by simpa using P.sum_card_parts },
   by
     intro a ha
     obtain ⟨B, hB, rfl⟩ := Multiset.mem_map.1 ha
     exact hP B (Finset.mem_def.2 hB)⟩

theorem partitionTypeOfFinpartition_def {n m : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (hP : ∀ B ∈ P.parts, m ≤ B.card) :
    (partitionTypeOfFinpartition P hP).1.parts = P.parts.val.map Finset.card :=
  rfl

@[simp]
theorem partitionTypeOfFinpartition_parts {n m : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (hP : ∀ B ∈ P.parts, m ≤ B.card) :
    (partitionTypeOfFinpartition P hP).1.parts = P.parts.val.map Finset.card :=
  rfl

/-- The Hamming weight of the codeword corresponding to `clusterGraph P` equals the weight of its
partition type. -/
theorem hammingNorm_graphUpperEquiv_clusterGraph {n m : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (hP : ∀ B ∈ P.parts, m ≤ B.card) :
    hammingNorm (graphUpperEquiv n (clusterGraph P)) =
      partitionTypeWeight (partitionTypeOfFinpartition P hP) := by
  rw [hammingNorm_graphUpperEquiv, edgeFinset_card_clusterGraph, partitionTypeWeight_apply,
    partitionTypeOfFinpartition_parts, Multiset.map_map]
  rfl

/-! ### Weight distribution, Example 3.4 / Table 1, and Remark 3.5 -/

/-- The weight distribution of `C_{n,m}` (Section II): entry `w ∈ Fin (n.choose 2 + 1)` counts
codewords in `C_{n,m}` of Hamming weight `w`. -/
@[expose] noncomputable def weightDistribution (n m : ℕ) (w : Fin (n.choose 2 + 1)) : ℕ :=
  #{c ∈ communityCodeFinset n m | hammingNorm c = w}

theorem weightDistribution_def (n m : ℕ) (w : Fin (n.choose 2 + 1)) :
    weightDistribution n m w = #{c ∈ communityCodeFinset n m | hammingNorm c = w} :=
  rfl

private lemma edgeFinset_card_of_edgeSet_eq {G : SimpleGraph (Fin 4)} [Fintype G.edgeSet]
    {E : Finset (Sym2 (Fin 4))} (hE : G.edgeSet = (E : Set (Sym2 (Fin 4)))) :
    G.edgeFinset.card = E.card := by
  rw [SimpleGraph.edgeFinset_card, ← Set.toFinset_card]
  have hto : G.edgeSet.toFinset = E := by
    ext e
    simp [hE]
  rw [hto]

private lemma edgeFinset_card_twoDisjointEdges_mem {G : SimpleGraph (Fin 4)} [Fintype G.edgeSet]
    (h : G ∈ twoDisjointEdges4Family) : G.edgeFinset.card = 2 := by
  rcases h with rfl | rfl | rfl
  · refine (edgeFinset_card_of_edgeSet_eq (E := {s(0, 1), s(2, 3)}) ?_).trans (by decide)
    ext e; induction e using Sym2.inductionOn with
    | _ x y => fin_cases x <;> fin_cases y <;> simp
  · refine (edgeFinset_card_of_edgeSet_eq (E := {s(0, 2), s(1, 3)}) ?_).trans (by decide)
    ext e; induction e using Sym2.inductionOn with
    | _ x y => fin_cases x <;> fin_cases y <;> simp
  · refine (edgeFinset_card_of_edgeSet_eq (E := {s(0, 3), s(1, 2)}) ?_).trans (by decide)
    ext e; induction e using Sym2.inductionOn with
    | _ x y => fin_cases x <;> fin_cases y <;> simp

private lemma edgeFinset_card_triangleWithIsolated (v : Fin 4)
    [Fintype (triangleWithIsolated v).edgeSet] : (triangleWithIsolated v).edgeFinset.card = 3 := by
  fin_cases v
  · refine (edgeFinset_card_of_edgeSet_eq
      (E := {s(1, 2), s(1, 3), s(2, 3)}) ?_).trans (by decide)
    ext e; induction e using Sym2.inductionOn with
    | _ x y => fin_cases x <;> fin_cases y <;> simp [triangleWithIsolated_adj]
  · refine (edgeFinset_card_of_edgeSet_eq
      (E := {s(0, 2), s(0, 3), s(2, 3)}) ?_).trans (by decide)
    ext e; induction e using Sym2.inductionOn with
    | _ x y => fin_cases x <;> fin_cases y <;> simp [triangleWithIsolated_adj]
  · refine (edgeFinset_card_of_edgeSet_eq
      (E := {s(0, 1), s(0, 3), s(1, 3)}) ?_).trans (by decide)
    ext e; induction e using Sym2.inductionOn with
    | _ x y => fin_cases x <;> fin_cases y <;> simp [triangleWithIsolated_adj]
  · refine (edgeFinset_card_of_edgeSet_eq
      (E := {s(0, 1), s(0, 2), s(1, 2)}) ?_).trans (by decide)
    ext e; induction e using Sym2.inductionOn with
    | _ x y => fin_cases x <;> fin_cases y <;> simp [triangleWithIsolated_adj]

private lemma edgeFinset_card_four_families {G : SimpleGraph (Fin 4)} [Fintype G.edgeSet] :
    (G ∈ completeGraph4Family → G.edgeFinset.card = 6) ∧
    (G ∈ twoDisjointEdges4Family → G.edgeFinset.card = 2) ∧
    (G ∈ triangleIsolated4Family → G.edgeFinset.card = 3) ∧
    (G ∈ singleEdge4Family → G.edgeFinset.card = 1) ∧
    (G ∈ emptyGraph4Family → G.edgeFinset.card = 0) := by
  classical
  refine ⟨fun h ↦ ?_, edgeFinset_card_twoDisjointEdges_mem, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · change G = ⊤ at h
    subst h
    convert SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin 4)
    rw [Fintype.card_fin]
    rfl
  · obtain ⟨v, rfl⟩ := h
    exact edgeFinset_card_triangleWithIsolated v
  · obtain ⟨p, rfl⟩ := h
    simp [SimpleGraph.edgeFinset_card, SimpleGraph.edgeSet_edge_of_ne p.2.ne]
  · change G = ⊥ at h
    subst h
    simp

private lemma card_filter_hammingNorm_four_one_eq_ncard (S : Set (SimpleGraph (Fin 4))) (k : ℕ)
    (hScl : ∀ G ∈ S, IsClusterGraph G 1)
    (hSk : ∀ G ∈ S, ∀ [Fintype G.edgeSet], G.edgeFinset.card = k)
    (hSiff : ∀ G, IsClusterGraph G 1 → ∀ [Fintype G.edgeSet], G.edgeFinset.card = k → G ∈ S) :
    #{c ∈ communityCodeFinset 4 1 | hammingNorm c = k} = S.ncard := by
  classical
  have hset : (Finset.univ.filter (fun c ↦ c ∈ communityCodeFinset 4 1 ∧ hammingNorm c = k) :
      Set (Fin (Nat.choose 4 2) → ZMod 2)) = graphUpperEquiv 4 '' S := by
    ext c
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      mem_communityCodeFinset, mem_communityCode_iff, Set.mem_image]
    constructor
    · rintro ⟨hcl, hnorm⟩
      refine ⟨(graphUpperEquiv 4).symm c, hSiff _ hcl ?_, (graphUpperEquiv 4).apply_symm_apply c⟩
      have hn := hammingNorm_graphUpperEquiv 4 ((graphUpperEquiv 4).symm c)
      rw [Equiv.apply_symm_apply, hnorm] at hn
      exact hn.symm
    · rintro ⟨G, hGS, rfl⟩
      rw [Equiv.symm_apply_apply, hammingNorm_graphUpperEquiv]
      exact ⟨hScl G hGS, hSk G hGS⟩
  have hfilter_eq : (communityCodeFinset 4 1).filter (fun c ↦ hammingNorm c = k) =
      Finset.univ.filter fun c ↦ c ∈ communityCodeFinset 4 1 ∧ hammingNorm c = k := by
    ext c
    simp
  rw [hfilter_eq, ← Set.ncard_coe_finset, hset,
    Set.ncard_image_of_injective _ (graphUpperEquiv 4).injective]

private lemma card_filter_hammingNorm_four_one_empty (k : ℕ)
    (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hk2 : k ≠ 2) (hk3 : k ≠ 3) (hk6 : k ≠ 6) :
    #{c ∈ communityCodeFinset 4 1 | hammingNorm c = k} = 0 := by
  classical
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro c hc hnorm
  rw [mem_communityCodeFinset, mem_communityCode_iff, isClusterGraph_four_one_iff] at hc
  have hcard := hammingNorm_graphUpperEquiv 4 ((graphUpperEquiv 4).symm c)
  rw [Equiv.apply_symm_apply, hnorm] at hcard
  have he := edgeFinset_card_four_families (G := (graphUpperEquiv 4).symm c)
  rcases hc with h | h | h | h | h <;> have := by
    first
    | exact he.1 h
    | exact he.2.1 h
    | exact he.2.2.1 h
    | exact he.2.2.2.1 h
    | exact he.2.2.2.2 h
  all_goals omega

private lemma mem_family_of_edgeFinset_card (S : Set (SimpleGraph (Fin 4))) (k : ℕ)
    (h0 : k = 0 → S = emptyGraph4Family) (h1 : k = 1 → S = singleEdge4Family)
    (h2 : k = 2 → S = twoDisjointEdges4Family) (h3 : k = 3 → S = triangleIsolated4Family)
    (h6 : k = 6 → S = completeGraph4Family)
    (G : SimpleGraph (Fin 4)) (hG : IsClusterGraph G 1) [Fintype G.edgeSet]
    (hcard : G.edgeFinset.card = k) : G ∈ S := by
  rw [isClusterGraph_four_one_iff] at hG
  have he := edgeFinset_card_four_families (G := G)
  rcases hG with hg | hg | hg | hg | hg
  · have hGcard := he.1 hg; subst k; rw [h6 hGcard]; exact hg
  · have hGcard := he.2.1 hg; subst k; rw [h2 hGcard]; exact hg
  · have hGcard := he.2.2.1 hg; subst k; rw [h3 hGcard]; exact hg
  · have hGcard := he.2.2.2.1 hg; subst k; rw [h1 hGcard]; exact hg
  · have hGcard := he.2.2.2.2 hg; subst k; rw [h0 hGcard]; exact hg

private lemma weightDistribution_four_one_eval (w : Fin (Nat.choose 4 2 + 1)) :
    weightDistribution 4 1 w = [1, 6, 3, 4, 0, 0, 1][w.1] := by
  fin_cases w
  · rw [weightDistribution_def,
      card_filter_hammingNorm_four_one_eq_ncard emptyGraph4Family 0
        (fun G h ↦ (isClusterGraph_four_one_iff G).2 (Or.inr (Or.inr (Or.inr (Or.inr h)))))
        (fun G h _ ↦ (edgeFinset_card_four_families (G := G)).2.2.2.2 h)
        (fun G hG _ hc ↦ mem_family_of_edgeFinset_card _ 0
          (fun _ ↦ rfl) (by omega) (by omega) (by omega) (by omega) G hG hc),
      emptyGraph4Family_ncard]
    rfl
  · rw [weightDistribution_def,
      card_filter_hammingNorm_four_one_eq_ncard singleEdge4Family 1
        (fun G h ↦ (isClusterGraph_four_one_iff G).2 (Or.inr (Or.inr (Or.inr (Or.inl h)))))
        (fun G h _ ↦ (edgeFinset_card_four_families (G := G)).2.2.2.1 h)
        (fun G hG _ hc ↦ mem_family_of_edgeFinset_card _ 1
          (by omega) (fun _ ↦ rfl) (by omega) (by omega) (by omega) G hG hc),
      singleEdge4Family_ncard]
    rfl
  · rw [weightDistribution_def,
      card_filter_hammingNorm_four_one_eq_ncard twoDisjointEdges4Family 2
        (fun G h ↦ (isClusterGraph_four_one_iff G).2 (Or.inr (Or.inl h)))
        (fun G h _ ↦ (edgeFinset_card_four_families (G := G)).2.1 h)
        (fun G hG _ hc ↦ mem_family_of_edgeFinset_card _ 2
          (by omega) (by omega) (fun _ ↦ rfl) (by omega) (by omega) G hG hc),
      twoDisjointEdges4Family_ncard]
    rfl
  · rw [weightDistribution_def,
      card_filter_hammingNorm_four_one_eq_ncard triangleIsolated4Family 3
        (fun G h ↦ (isClusterGraph_four_one_iff G).2 (Or.inr (Or.inr (Or.inl h))))
        (fun G h _ ↦ (edgeFinset_card_four_families (G := G)).2.2.1 h)
        (fun G hG _ hc ↦ mem_family_of_edgeFinset_card _ 3
          (by omega) (by omega) (by omega) (fun _ ↦ rfl) (by omega) G hG hc),
      triangleIsolated4Family_ncard]
    rfl
  · rw [weightDistribution_def,
      card_filter_hammingNorm_four_one_empty 4
        (by omega) (by omega) (by omega) (by omega) (by omega)]
    rfl
  · rw [weightDistribution_def,
      card_filter_hammingNorm_four_one_empty 5
        (by omega) (by omega) (by omega) (by omega) (by omega)]
    rfl
  · rw [weightDistribution_def,
      card_filter_hammingNorm_four_one_eq_ncard completeGraph4Family 6
        (fun G h ↦ (isClusterGraph_four_one_iff G).2 (Or.inl h))
        (fun G h _ ↦ (edgeFinset_card_four_families (G := G)).1 h)
        (fun G hG _ hc ↦ mem_family_of_edgeFinset_card _ 6
          (by omega) (by omega) (by omega) (by omega) (fun _ ↦ rfl) G hG hc),
      completeGraph4Family_ncard]
    rfl

/-- **Example 3.4**: the weight distribution vector of `C_{4,1}` is `(1, 6, 3, 4, 0, 0, 1)`. -/
theorem weightDistribution_four_one :
    List.ofFn (weightDistribution 4 1) = [1, 6, 3, 4, 0, 0, 1] := by
  refine List.ext_getElem (by decide) fun i hi1 hi2 ↦ ?_
  rw [List.getElem_ofFn]
  exact weightDistribution_four_one_eval ⟨i, hi1⟩

private lemma mem_communityCodeFinset_four_two_iff (c : Fin (Nat.choose 4 2) → ZMod 2) :
    c ∈ communityCodeFinset 4 2 ↔
      c ∈ communityCodeFinset 4 1 ∧ (hammingNorm c = 2 ∨ hammingNorm c = 6) := by
  classical
  simp only [mem_communityCodeFinset, mem_communityCode_iff, isClusterGraph_four_two_iff,
    isClusterGraph_four_one_iff]
  set G := (graphUpperEquiv 4).symm c
  have hcard := hammingNorm_graphUpperEquiv 4 G
  rw [Equiv.apply_symm_apply] at hcard
  have he := edgeFinset_card_four_families (G := G)
  constructor
  · rintro (h | h)
    · exact ⟨Or.inl h, Or.inr (hcard.trans (he.1 h))⟩
    · exact ⟨Or.inr (Or.inl h), Or.inl (hcard.trans (he.2.1 h))⟩
  · rintro ⟨h1 | h2 | h3 | h4 | h5, hw⟩
    · exact Or.inl h1
    · exact Or.inr h2
    · have := he.2.2.1 h3; omega
    · have := he.2.2.2.1 h4; omega
    · have := he.2.2.2.2 h5; omega

private lemma weightDistribution_four_two_eval (w : Fin (Nat.choose 4 2 + 1)) :
    weightDistribution 4 2 w = [0, 0, 3, 0, 0, 0, 1][w.1] := by
  have h2 : weightDistribution 4 2 ⟨2, by decide⟩ = weightDistribution 4 1 ⟨2, by decide⟩ := by
    rw [weightDistribution_def, weightDistribution_def]
    congr 1
    ext c
    simp only [Finset.mem_filter, mem_communityCodeFinset_four_two_iff]
    exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, Or.inl h2⟩, h2⟩⟩
  have h6 : weightDistribution 4 2 ⟨6, by decide⟩ = weightDistribution 4 1 ⟨6, by decide⟩ := by
    rw [weightDistribution_def, weightDistribution_def]
    congr 1
    ext c
    simp only [Finset.mem_filter, mem_communityCodeFinset_four_two_iff]
    exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, Or.inr h2⟩, h2⟩⟩
  have hzero : ∀ w : Fin (Nat.choose 4 2 + 1), w.1 ≠ 2 → w.1 ≠ 6 →
      weightDistribution 4 2 w = 0 := by
    intro w hw2 hw6
    rw [weightDistribution_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro c hc hnorm
    have := ((mem_communityCodeFinset_four_two_iff c).1 hc).2
    omega
  fin_cases w
  · rw [hzero _ (by decide) (by decide)]; rfl
  · rw [hzero _ (by decide) (by decide)]; rfl
  · rw [h2, weightDistribution_four_one_eval]; rfl
  · rw [hzero _ (by decide) (by decide)]; rfl
  · rw [hzero _ (by decide) (by decide)]; rfl
  · rw [hzero _ (by decide) (by decide)]; rfl
  · rw [h6, weightDistribution_four_one_eval]; rfl

/-- **Example 3.4**: the weight distribution vector of `C_{4,2}` is `(0, 0, 3, 0, 0, 0, 1)`. -/
theorem weightDistribution_four_two :
    List.ofFn (weightDistribution 4 2) = [0, 0, 3, 0, 0, 0, 1] := by
  refine List.ext_getElem (by decide) fun i hi1 hi2 ↦ ?_
  rw [List.getElem_ofFn]
  exact weightDistribution_four_two_eval ⟨i, hi1⟩

/-- **Example 3.4 / Table 1**: exact values of `S_m(4, k)` for
`m ∈ {1, 2, 3, 4}` and `k ∈ {1, 2, 3, 4}`. -/
theorem table1_stirlingSecondAssoc_four :
    (Nat.stirlingSecondAssoc 1 4 1 = 1 ∧ Nat.stirlingSecondAssoc 1 4 2 = 7 ∧
      Nat.stirlingSecondAssoc 1 4 3 = 6 ∧ Nat.stirlingSecondAssoc 1 4 4 = 1) ∧
    (Nat.stirlingSecondAssoc 2 4 1 = 1 ∧ Nat.stirlingSecondAssoc 2 4 2 = 3 ∧
      Nat.stirlingSecondAssoc 2 4 3 = 0 ∧ Nat.stirlingSecondAssoc 2 4 4 = 0) ∧
    (Nat.stirlingSecondAssoc 3 4 1 = 1 ∧ Nat.stirlingSecondAssoc 3 4 2 = 0 ∧
      Nat.stirlingSecondAssoc 3 4 3 = 0 ∧ Nat.stirlingSecondAssoc 3 4 4 = 0) ∧
    (Nat.stirlingSecondAssoc 4 4 1 = 1 ∧ Nat.stirlingSecondAssoc 4 4 2 = 0 ∧
      Nat.stirlingSecondAssoc 4 4 3 = 0 ∧ Nat.stirlingSecondAssoc 4 4 4 = 0) := by
  simp only [Nat.stirlingSecondAssoc_one_left]
  refine ⟨by decide, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · exact Nat.stirlingSecondAssoc_one_right_of_le (r := 2) (n := 4) (by decide) (by decide)
  · rw [Nat.stirlingSecondAssoc_two_left]; decide
  · exact Nat.stirlingSecondAssoc_eq_zero_of_lt_mul
      (r := 2) (n := 4) (k := 3) (by decide) (by decide)
  · exact Nat.stirlingSecondAssoc_eq_zero_of_lt_mul
      (r := 2) (n := 4) (k := 4) (by decide) (by decide)
  · exact Nat.stirlingSecondAssoc_one_right_of_le (r := 3) (n := 4) (by decide) (by decide)
  · exact Nat.stirlingSecondAssoc_eq_zero_of_lt_mul
      (r := 3) (n := 4) (k := 2) (by decide) (by decide)
  · exact Nat.stirlingSecondAssoc_eq_zero_of_lt_mul
      (r := 3) (n := 4) (k := 3) (by decide) (by decide)
  · exact Nat.stirlingSecondAssoc_eq_zero_of_lt_mul
      (r := 3) (n := 4) (k := 4) (by decide) (by decide)
  · exact Nat.stirlingSecondAssoc_one_right_of_le (r := 4) (n := 4) (by decide) (by decide)
  · exact Nat.stirlingSecondAssoc_eq_zero_of_lt_mul
      (r := 4) (n := 4) (k := 2) (by decide) (by decide)
  · exact Nat.stirlingSecondAssoc_eq_zero_of_lt_mul
      (r := 4) (n := 4) (k := 3) (by decide) (by decide)
  · exact Nat.stirlingSecondAssoc_eq_zero_of_lt_mul
      (r := 4) (n := 4) (k := 4) (by decide) (by decide)

/-- **Example 3.4 / Table 1**: the five partition types of `n = 4`
in `PartitionType 4 1` (`{4}`, `{1, 3}`, `{2, 2}`, `{1, 1, 2}`, `{1, 1, 1, 1}`) have codeword
weights `6, 3, 2, 1, 0` respectively, and only `{4}` and `{2, 2}` belong to `PartitionType 4 2`. -/
theorem table1_partitionTypes_four :
    (partitionTypeWeight (⟨Nat.Partition.ofSums 4 {4} rfl, by decide⟩ : PartitionType 4 1) = 6 ∧
      partitionTypeWeight
        (⟨Nat.Partition.ofSums 4 {1, 3} rfl, by decide⟩ : PartitionType 4 1) = 3 ∧
      partitionTypeWeight
        (⟨Nat.Partition.ofSums 4 {2, 2} rfl, by decide⟩ : PartitionType 4 1) = 2 ∧
      partitionTypeWeight
        (⟨Nat.Partition.ofSums 4 {1, 1, 2} rfl, by decide⟩ : PartitionType 4 1) = 1 ∧
      partitionTypeWeight
        (⟨Nat.Partition.ofSums 4 {1, 1, 1, 1} rfl, by decide⟩ : PartitionType 4 1) = 0) ∧
    ((∀ a ∈ (Nat.Partition.ofSums 4 {4} rfl).parts, 2 ≤ a) ∧
      (∀ a ∈ (Nat.Partition.ofSums 4 {2, 2} rfl).parts, 2 ≤ a) ∧
      ¬ (∀ a ∈ (Nat.Partition.ofSums 4 {1, 3} rfl).parts, 2 ≤ a) ∧
      ¬ (∀ a ∈ (Nat.Partition.ofSums 4 {1, 1, 2} rfl).parts, 2 ≤ a) ∧
      ¬ (∀ a ∈ (Nat.Partition.ofSums 4 {1, 1, 1, 1} rfl).parts, 2 ≤ a)) := by
  decide

/-- **Remark 3.5**: the partition type weight map is not injective; for `n = 12` and `m = 2`,
the distinct partition types `{6, 6}` and `{2, 2, 8}` both have codeword weight `30`. -/
theorem partitionTypeWeight_not_injective_twelve :
    ∃ μ₁ μ₂ : PartitionType 12 2,
      μ₁ ≠ μ₂ ∧ partitionTypeWeight μ₁ = 30 ∧ partitionTypeWeight μ₂ = 30 := by
  refine ⟨⟨Nat.Partition.ofSums 12 {6, 6} rfl, by decide⟩,
    ⟨Nat.Partition.ofSums 12 {2, 2, 8} rfl, by decide⟩, ?_, by decide, by decide⟩
  intro h
  have hparts : (Nat.Partition.ofSums 12 {6, 6} rfl).parts =
      (Nat.Partition.ofSums 12 {2, 2, 8} rfl).parts :=
    congrArg (fun μ : PartitionType 12 2 ↦ μ.1.parts) h
  revert hparts
  decide

/-! ### Lemma 3.6 and Corollary 3.7: Asymptotic rate -/

/-- The rate `log_2 |C_{n,m}| / \binom{n}{2}` of the community code `C_{n,m}`. -/
@[expose] noncomputable def codeRate (n m : ℕ) : ℝ :=
  Real.logb 2 ((communityCodeFinset n m).card : ℝ) / (n.choose 2 : ℝ)

theorem codeRate_def (n m : ℕ) :
    codeRate n m = Real.logb 2 ((communityCodeFinset n m).card : ℝ) / (n.choose 2 : ℝ) :=
  rfl

/-- Combinatorial upper bound `|C_{n,1}| ≤ n^n`: each partition `P` of `Fin n` is uniquely
determined by the map sending each vertex to the minimum element of its block. -/
theorem communityCodeFinset_card_one_le_pow (n : ℕ) :
    (communityCodeFinset n 1).card ≤ n ^ n := by
  rw [communityCodeFinset_card_eq_card_finpartition]
  let rep : Finpartition (Finset.univ : Finset (Fin n)) → (Fin n → Fin n) := fun P x ↦
    (P.part x).min' (P.nonempty_of_mem_parts (P.part_mem.2 (Finset.mem_univ x)))
  have hinj : Injective rep := by
    intro P Q hPQ
    have hpart : ∀ x : Fin n, P.part x = Q.part x := fun x ↦ by
      ext y
      rw [P.mem_part_iff_part_eq_part (Finset.mem_univ y) (Finset.mem_univ x),
        Q.mem_part_iff_part_eq_part (Finset.mem_univ y) (Finset.mem_univ x)]
      constructor
      · intro hP
        have hrep : rep Q y = rep Q x := by
          rw [← congrFun hPQ y, ← congrFun hPQ x]
          dsimp [rep]
          simp [hP]
        have hyQ := Finset.min'_mem (Q.part y)
          (Q.nonempty_of_mem_parts (Q.part_mem.2 (Finset.mem_univ y)))
        have hxQ := Finset.min'_mem (Q.part x)
          (Q.nonempty_of_mem_parts (Q.part_mem.2 (Finset.mem_univ x)))
        change rep Q y ∈ Q.part y at hyQ
        change rep Q x ∈ Q.part x at hxQ
        rw [hrep] at hyQ
        exact Q.eq_of_mem_parts (Q.part_mem.2 (Finset.mem_univ y))
          (Q.part_mem.2 (Finset.mem_univ x)) hyQ hxQ
      · intro hQ
        have hrep : rep P y = rep P x := by
          rw [congrFun hPQ y, congrFun hPQ x]
          dsimp [rep]
          simp [hQ]
        have hyP := Finset.min'_mem (P.part y)
          (P.nonempty_of_mem_parts (P.part_mem.2 (Finset.mem_univ y)))
        have hxP := Finset.min'_mem (P.part x)
          (P.nonempty_of_mem_parts (P.part_mem.2 (Finset.mem_univ x)))
        change rep P y ∈ P.part y at hyP
        change rep P x ∈ P.part x at hxP
        rw [hrep] at hyP
        exact P.eq_of_mem_parts (P.part_mem.2 (Finset.mem_univ y))
          (P.part_mem.2 (Finset.mem_univ x)) hyP hxP
    exact Finpartition.ext_of_part fun x _ ↦ hpart x
  calc
    #{P : Finpartition (Finset.univ : Finset (Fin n)) | ∀ B ∈ P.parts, 1 ≤ B.card}
        ≤ #(Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin n)))) :=
          Finset.card_filter_le _ _
    _ = Fintype.card (Finpartition (Finset.univ : Finset (Fin n))) := Finset.card_univ
    _ ≤ Fintype.card (Fin n → Fin n) := Fintype.card_le_of_injective rep hinj
    _ = n ^ n := by simp

/-- Paper upper bound `|C_{n,1}| ≤ \binom{n+2}{2} n^n` (Equation `(9)`). -/
theorem communityCodeFinset_card_one_le_choose_mul_pow (n : ℕ) :
    (communityCodeFinset n 1).card ≤ (n + 2).choose 2 * n ^ n := by
  have hpos : 1 ≤ (n + 2).choose 2 := Nat.choose_pos (by omega)
  calc
    (communityCodeFinset n 1).card ≤ 1 * n ^ n := by
      simpa using communityCodeFinset_card_one_le_pow n
    _ ≤ (n + 2).choose 2 * n ^ n := Nat.mul_le_mul_right _ hpos

private lemma codeRate_nonneg_and_le_one {n m : ℕ} (hm : 1 ≤ m) :
    0 ≤ codeRate n m ∧ codeRate n m ≤ codeRate n 1 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [codeRate]
  · by_cases hmn : m ≤ n
    · have hmem : (1 : Fin (n.choose 2) → ZMod 2) ∈ communityCodeFinset n m :=
        (mem_communityCodeFinset n m 1).2 (one_mem_communityCode hmn)
      have hcard_pos : 1 ≤ (communityCodeFinset n m).card := Finset.card_pos.2 ⟨1, hmem⟩
      have hcard_real : (1 : ℝ) ≤ ((communityCodeFinset n m).card : ℝ) := by
        exact_mod_cast hcard_pos
      have hlog_nonneg : 0 ≤ Real.logb 2 ((communityCodeFinset n m).card : ℝ) :=
        Real.logb_nonneg (by norm_num) hcard_real
      have hanti : (communityCodeFinset n m).card ≤ (communityCodeFinset n 1).card := by
        refine Finset.card_le_card fun w hw ↦ ?_
        rw [mem_communityCodeFinset] at hw ⊢
        exact communityCode_antitone n hm hw
      have hcard1_pos : (0 : ℝ) < ((communityCodeFinset n 1).card : ℝ) := by
        exact_mod_cast lt_of_lt_of_le hcard_pos hanti
      have hlog_le : Real.logb 2 ((communityCodeFinset n m).card : ℝ) ≤
          Real.logb 2 ((communityCodeFinset n 1).card : ℝ) :=
        (Real.logb_le_logb (by norm_num) (by linarith) hcard1_pos).2 (by exact_mod_cast hanti)
      exact ⟨div_nonneg hlog_nonneg (Nat.cast_nonneg _),
        div_le_div_of_nonneg_right hlog_le (Nat.cast_nonneg _)⟩
    · have hemp : communityCodeFinset n m = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro w hw
        obtain ⟨P, hP, _⟩ := (mem_communityCodeFinset n m w).1 hw
        have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
        have huniv_ne : (Finset.univ : Finset (Fin n)) ≠ ⊥ := by
          rw [Finset.bot_eq_empty, ← Finset.nonempty_iff_ne_empty, Finset.univ_nonempty_iff]
          exact Fin.pos_iff_nonempty.1 hn_pos
        obtain ⟨B, hB⟩ := P.parts_nonempty huniv_ne
        have hBm := hP B hB
        have hBle : B.card ≤ n := by simpa using Finset.card_le_univ B
        exact hmn (le_trans hBm hBle)
      have hzero : codeRate n m = 0 := by simp [codeRate, hemp]
      rw [hzero]
      have h1le : 1 ≤ n := Nat.pos_of_ne_zero hn0
      have hmem1 : (1 : Fin (n.choose 2) → ZMod 2) ∈ communityCodeFinset n 1 :=
        (mem_communityCodeFinset n 1 1).2 (one_mem_communityCode h1le)
      have hcard1 : (1 : ℝ) ≤ ((communityCodeFinset n 1).card : ℝ) := by
        exact_mod_cast Finset.card_pos.2 ⟨1, hmem1⟩
      exact ⟨le_rfl, div_nonneg (Real.logb_nonneg (by norm_num) hcard1) (Nat.cast_nonneg _)⟩

private lemma tendsto_codeRate_one :
    Filter.Tendsto (fun n ↦ codeRate n 1) Filter.atTop (nhds 0) := by
  have hlog_div : Filter.Tendsto (fun n : ℕ ↦ Real.logb 2 (n : ℝ) / (n : ℝ))
      Filter.atTop (nhds 0) :=
    (Real.isLittleO_logb_id_atTop (b := 2)).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hratio : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) * ((n : ℝ) / ((n : ℝ) - 1)))
      Filter.atTop (nhds 2) := by
    have hsub : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) - 1) / (n : ℝ)) Filter.atTop (nhds 1) := by
      have h1 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) - (n : ℝ)⁻¹) Filter.atTop (nhds 1) := by
        simpa using tendsto_const_nhds.sub
          ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop)
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      field_simp [hn0]
    have hinv : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) - 1)) Filter.atTop (nhds 1) := by
      simpa [inv_div] using hsub.inv₀ one_ne_zero
    simpa using hinv.const_mul (2 : ℝ)
  have hupper_tendsto : Filter.Tendsto
      (fun n : ℕ ↦ (2 : ℝ) * ((n : ℝ) / ((n : ℝ) - 1)) * (Real.logb 2 (n : ℝ) / (n : ℝ)))
      Filter.atTop (nhds 0) := by
    simpa using hratio.mul hlog_div
  refine squeeze_zero' (Filter.Eventually.of_forall fun n ↦ (codeRate_nonneg_and_le_one le_rfl).1)
    ?_ hupper_tendsto
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hmem1 : (1 : Fin (n.choose 2) → ZMod 2) ∈ communityCodeFinset n 1 :=
    (mem_communityCodeFinset n 1 1).2 (one_mem_communityCode (by omega))
  have hcard_pos : (0 : ℝ) < ((communityCodeFinset n 1).card : ℝ) := by
    exact_mod_cast Finset.card_pos.2 ⟨1, hmem1⟩
  have hpow_le : ((communityCodeFinset n 1).card : ℝ) ≤ (n : ℝ) ^ n := by
    exact_mod_cast communityCodeFinset_card_one_le_pow n
  have hlog_le : Real.logb 2 ((communityCodeFinset n 1).card : ℝ) ≤
      (n : ℝ) * Real.logb 2 (n : ℝ) := by
    calc
      Real.logb 2 ((communityCodeFinset n 1).card : ℝ)
          ≤ Real.logb 2 ((n : ℝ) ^ n) :=
            (Real.logb_le_logb (by norm_num) hcard_pos (by positivity)).2 hpow_le
      _ = (n : ℝ) * Real.logb 2 (n : ℝ) := Real.logb_pow 2 (n : ℝ) n
  have hchoose : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    have hdiv2 : 2 ∣ n * (n - 1) :=
      Nat.dvd_iff_mod_eq_zero.2 (Nat.even_iff.1 (Nat.even_mul_pred_self n))
    rw [Nat.choose_two_right, Nat.cast_div hdiv2 (by norm_num), Nat.cast_mul,
      Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_ofNat]
  have hchoose_pos : (0 : ℝ) < (n.choose 2 : ℝ) := by
    rw [hchoose]
    positivity
  calc
    codeRate n 1 = Real.logb 2 ((communityCodeFinset n 1).card : ℝ) / (n.choose 2 : ℝ) := rfl
    _ ≤ ((n : ℝ) * Real.logb 2 (n : ℝ)) / ((n : ℝ) * ((n : ℝ) - 1) / 2) := by
      rw [← hchoose]
      exact div_le_div_of_nonneg_right hlog_le hchoose_pos.le
    _ = (2 : ℝ) * ((n : ℝ) / ((n : ℝ) - 1)) * (Real.logb 2 (n : ℝ) / (n : ℝ)) := by
      field_simp [hn_pos.ne', hn1_pos.ne']

/-- **Lemma 3.6**: for any fixed integer `m ≥ 1`, the asymptotic rate of
`C_{n,m}` approaches `0` as `n → ∞`. -/
theorem tendsto_codeRate_fixed_m (m : ℕ) (hm : 1 ≤ m) :
    Filter.Tendsto (fun n ↦ codeRate n m) Filter.atTop (nhds 0) :=
  squeeze_zero'
    (Filter.Eventually.of_forall fun _ ↦ (codeRate_nonneg_and_le_one hm).1)
    (Filter.Eventually.of_forall fun _ ↦ (codeRate_nonneg_and_le_one hm).2)
    tendsto_codeRate_one

/-- **Corollary 3.7**: for any fixed positive real number `k > 0`, the asymptotic rate of
`C_{n, ⌈n / k⌉₊}` approaches `0` as `n → ∞`. -/
theorem tendsto_codeRate_ceil_div (k : ℝ) (hk : 0 < k) :
    Filter.Tendsto (fun n ↦ codeRate n ⌈(n : ℝ) / k⌉₊) Filter.atTop (nhds 0) := by
  refine squeeze_zero' ?_ ?_ tendsto_codeRate_one
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by omega))
    have hm : 1 ≤ ⌈(n : ℝ) / k⌉₊ := Nat.ceil_pos.2 (div_pos hn_pos hk)
    exact (codeRate_nonneg_and_le_one hm).1
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by omega))
    have hm : 1 ≤ ⌈(n : ℝ) / k⌉₊ := Nat.ceil_pos.2 (div_pos hn_pos hk)
    exact (codeRate_nonneg_and_le_one hm).2

end Papers.arxiv_2507_16583
