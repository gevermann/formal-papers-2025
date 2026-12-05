module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel M. Kane, Anthony Ostuni, Kewen Wu,
   "Symmetric Distributions from Shallow Circuits", arXiv:2511.14127,
   https://arxiv.org/abs/2511.14127. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_14127.Defs

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hypergraph Peeling, Slice Distributions, and Sub-cube Restrictions

This module proves the two hypergraph structural peeling lemmas used in Sections 3.1 and 3.3
(from Kane–Ostuni–Wu 2024, Corollaries 4.8 and 4.11), together with reusable helper APIs for
Hamming slices (`sliceUniform`) and coordinate-subset restrictions (`restrictFuncSub`).

## Main definitions

- `indepSetFactor`, `neighborhoodTimeBound`, `neighborhoodRatioBound`: explicit constants for
  hypergraph independent-set and bounded-neighborhood peeling.
- `weightSlice`, `sliceUniform`: uniform distribution on strings of fixed Hamming weight.
- `restrictFuncSub`: restriction of a Boolean map by fixing a subset `S` via `ρ : S → Bool`.

## Main results

- `hypergraph_exists_indepSet`: hypergraph independent-set peeling after edge deletion
  (`[kane2024locality, Cor. 4.8]`).
- `hypergraph_exists_neighborhoods`: Lemma 3.9 (`lem:neighborhoods`,
  `[kane2024locality, Cor. 4.11]`).
- `eq_weightDist_bind_sliceUniform_of_isSymmetric`: decomposition of symmetric distributions into
  a mixture of Hamming slices.
- `outputDist_eq_uniform_bind_restrictFuncSub`, `marginal_outputDist_isProduct_of_nonAdjacent`:
  conditioning and product-marginal properties of restricted local functions.
-/

open scoped BigOperators NNReal ENNReal
open Cslib Cslib.BitString Cslib.Probability.PMF

namespace Papers.arxiv_2511_14127

public section

/-! ### Helper incidence and greedy independent-set bounds -/

private theorem Hypergraph.sum_card_verts_inter_eq_sum_card_incident
    {V E : Type*} [Fintype E] [DecidableEq V]
    (G : Hypergraph V E) (U : Finset V) :
    ∑ e : E, (G.verts e ∩ U).card = ∑ v ∈ U, (G.incident v).card := by
  classical
  calc
    ∑ e : E, (G.verts e ∩ U).card
        = ∑ e : E, ∑ v ∈ U, if v ∈ G.verts e then 1 else 0 := by
            congr 1; ext e
            rw [← Finset.card_filter]
            congr 1; ext v
            simp [Finset.mem_inter, and_comm]
    _ = ∑ v ∈ U, ∑ e : E, if v ∈ G.verts e then 1 else 0 := Finset.sum_comm
    _ = ∑ v ∈ U, (G.incident v).card := by
            congr 1; ext v
            rw [Hypergraph.card_incident_eq_sum]

private theorem Hypergraph.card_neighborhood_inter_le
    {V E : Type*} [Fintype E] [DecidableEq V]
    (G : Hypergraph V E) (U : Finset V) {v : V} {d B : ℕ}
    (hv : (G.incident v).card ≤ d)
    (hB : ∀ e ∈ G.incident v, (G.verts e ∩ U).card ≤ B) :
    (G.neighborhood v ∩ U).card ≤ 1 + d * B := by
  have hsub : G.neighborhood v ∩ U ⊆
      insert v ((G.incident v).biUnion (fun e => G.verts e ∩ U)) := by
    intro w hw
    rw [Finset.mem_inter, Hypergraph.mem_neighborhood_iff] at hw
    rcases hw with ⟨rfl | ⟨e, hve, hwe⟩, hwU⟩
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨e, (G.mem_incident_iff v e).mpr hve, Finset.mem_inter.mpr ⟨hwe, hwU⟩⟩)
  calc
    (G.neighborhood v ∩ U).card
        ≤ (insert v ((G.incident v).biUnion (fun e => G.verts e ∩ U))).card :=
          Finset.card_le_card hsub
    _ ≤ 1 + ((G.incident v).biUnion (fun e => G.verts e ∩ U)).card := by
          have := Finset.card_insert_le v ((G.incident v).biUnion (fun e => G.verts e ∩ U))
          omega
    _ ≤ 1 + ∑ e ∈ G.incident v, (G.verts e ∩ U).card := by
          gcongr; exact Finset.card_biUnion_le
    _ ≤ 1 + ∑ _e ∈ G.incident v, B := by
          gcongr with e he; exact hB e he
    _ = 1 + (G.incident v).card * B := by simp
    _ ≤ 1 + d * B := by gcongr

private theorem Hypergraph.card_neighborhood_le
    {V E : Type*} [Fintype E] [DecidableEq V]
    (G : Hypergraph V E) {v : V} {d B : ℕ}
    (hv : (G.incident v).card ≤ d)
    (hB : ∀ e ∈ G.incident v, (G.verts e).card ≤ B) :
    (G.neighborhood v).card ≤ 1 + d * B := by
  calc
    (G.neighborhood v).card
        ≤ 1 + ((G.incident v).biUnion G.verts).card := G.card_neighborhood_le_add_biUnion v
    _ ≤ 1 + ∑ e ∈ G.incident v, (G.verts e).card := by
          gcongr; exact Finset.card_biUnion_le
    _ ≤ 1 + ∑ _e ∈ G.incident v, B := by
          gcongr with e he; exact hB e he
    _ = 1 + (G.incident v).card * B := by simp
    _ ≤ 1 + d * B := by gcongr

private theorem Hypergraph.exists_greedy_indepSet
    {V E : Type*} [Fintype E] [DecidableEq V]
    (G : Hypergraph V E) (W : Finset V) {M : ℕ}
    (hM : ∀ v ∈ W, (G.neighborhood v ∩ W).card ≤ M) :
    ∃ I ⊆ W, (∀ u ∈ I, ∀ v ∈ I, u ≠ v → ¬G.Adjacent u v) ∧ W.card ≤ M * I.card := by
  classical
  have key : ∀ (k : ℕ) (U : Finset V), U.card ≤ k →
      (∀ v ∈ U, (G.neighborhood v ∩ U).card ≤ M) →
      ∃ I ⊆ U, (∀ u ∈ I, ∀ v ∈ I, u ≠ v → ¬G.Adjacent u v) ∧ U.card ≤ M * I.card := by
    intro k
    induction k with
    | zero =>
      intro U hU _
      have hEmpty : U = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hU)
      subst hEmpty
      exact ⟨∅, le_rfl, by simp, by simp⟩
    | succ k ih =>
      intro U hU hMU
      by_cases hne : U.Nonempty
      · obtain ⟨v, hv⟩ := hne
        let U' : Finset V := U \ G.neighborhood v
        have hv_mem : v ∈ G.neighborhood v ∩ U :=
          Finset.mem_inter.mpr ⟨G.self_mem_neighborhood v, hv⟩
        have hsplit : U.card = U'.card + (G.neighborhood v ∩ U).card := by
          have hdisj : Disjoint U' (G.neighborhood v ∩ U) := by
            rw [Finset.disjoint_left]
            intro w hw1 hw2
            exact (Finset.mem_sdiff.mp hw1).2 (Finset.mem_inter.mp hw2).1
          have hunion : U' ∪ (G.neighborhood v ∩ U) = U := by
            ext w
            simp only [U', Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
            tauto
          rw [← Finset.card_union_of_disjoint hdisj, hunion]
        have hpos : 1 ≤ (G.neighborhood v ∩ U).card := Finset.card_pos.mpr ⟨v, hv_mem⟩
        have hU'_le : U'.card ≤ k := by omega
        have hMU' : ∀ w ∈ U', (G.neighborhood w ∩ U').card ≤ M := by
          intro w hw
          have hwU : w ∈ U := (Finset.mem_sdiff.mp hw).1
          exact le_trans (Finset.card_le_card (Finset.inter_subset_inter_left Finset.sdiff_subset))
            (hMU w hwU)
        obtain ⟨I', hI'sub, hI'ind, hI'card⟩ := ih U' hU'_le hMU'
        have hv_notin : v ∉ I' := fun h =>
          (Finset.mem_sdiff.mp (hI'sub h)).2 (G.self_mem_neighborhood v)
        refine ⟨insert v I', Finset.insert_subset hv (hI'sub.trans Finset.sdiff_subset), ?_, ?_⟩
        · intro a ha b hb hab
          rcases Finset.mem_insert.mp ha with rfl | ha' <;>
            rcases Finset.mem_insert.mp hb with rfl | hb'
          · exact absurd rfl hab
          · intro hadj
            exact (Finset.mem_sdiff.mp (hI'sub hb')).2 ((G.mem_neighborhood_iff a b).mpr hadj)
          · intro hadj
            exact (Finset.mem_sdiff.mp (hI'sub ha')).2
              ((G.mem_neighborhood_iff b a).mpr (Hypergraph.adjacent_symm hadj))
          · exact hI'ind a ha' b hb' hab
        · rw [Finset.card_insert_of_notMem hv_notin, hsplit, Nat.mul_add, Nat.mul_one]
          have hnb := hMU v hv
          omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        subst hne
        exact ⟨∅, le_rfl, by simp, by simp⟩
  exact key W.card W le_rfl hM

private theorem Hypergraph.deleteEdges_deleteEdges
    {V E : Type*} [DecidableEq E] (G : Hypergraph V E) (S₁ S₂ : Finset E) :
    (G.deleteEdges S₁).deleteEdges S₂ = G.deleteEdges (S₁ ∪ S₂) := by
  ext e v
  simp only [Hypergraph.deleteEdges_verts, Finset.mem_union]
  by_cases h1 : e ∈ S₁ <;> by_cases h2 : e ∈ S₂ <;> simp [h1, h2]

/-! ### Hypergraph independent-set peeling (`[kane2024locality, Cor. 4.8]`) -/

/-- Explicit inverse-density factor `α_d(C)` for hypergraph independent-set peeling. -/
noncomputable def indepSetFactor : ℕ → ℝ → ℝ
  | 0, _ => 1
  | d + 1, C => 24 * ((d + 1 : ℕ) : ℝ) ^ 2 * C * indepSetFactor d (2 * C)

theorem indepSetFactor_ge_one (d : ℕ) {C : ℝ} (hC : 1 ≤ C) : 1 ≤ indepSetFactor d C := by
  induction d generalizing C with
  | zero => simp [indepSetFactor]
  | succ d ih =>
    simp only [indepSetFactor]
    have hih := ih (show 1 ≤ 2 * C by linarith)
    have hd1 : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos d
    have hd2 : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) ^ 2 := one_le_pow₀ hd1
    have h1 : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) ^ 2 * C := by nlinarith
    have h2 : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) ^ 2 * C * indepSetFactor d (2 * C) := by nlinarith
    nlinarith

theorem indepSetFactor_pos (d : ℕ) {C : ℝ} (hC : 1 ≤ C) : 0 < indepSetFactor d C :=
  lt_of_lt_of_le zero_lt_one (indepSetFactor_ge_one d hC)

/-- Upper bound `indepSetFactor d C ≤ 24^d * (d!)^2 * 2^(d*(d-1)/2) * C^d`. -/
theorem indepSetFactor_le (d : ℕ) {C : ℝ} (hC : 1 ≤ C) :
    indepSetFactor d C ≤
      (24 : ℝ) ^ d * ((d.factorial : ℝ) ^ 2) * (2 : ℝ) ^ (d * (d - 1) / 2) * C ^ d := by
  induction d generalizing C with
  | zero => simp [indepSetFactor]
  | succ d ih =>
    simp only [indepSetFactor]
    have hih := ih (show 1 ≤ 2 * C by linarith)
    have hC0 : 0 ≤ C := by linarith
    have hmul :
        24 * ((d + 1 : ℕ) : ℝ) ^ 2 * C * indepSetFactor d (2 * C) ≤
        24 * ((d + 1 : ℕ) : ℝ) ^ 2 * C *
          ((24 : ℝ) ^ d * ((d.factorial : ℝ) ^ 2) * (2 : ℝ) ^ (d * (d - 1) / 2) * (2 * C) ^ d) := by
      gcongr
    refine le_trans hmul (le_of_eq ?_)
    have hfac : (((d + 1).factorial : ℕ) : ℝ) = ((d + 1 : ℕ) : ℝ) * (d.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hexp : (d + 1) * ((d + 1) - 1) / 2 = d * (d - 1) / 2 + d := by
      have hsub : (d + 1) - 1 = d := Nat.add_sub_cancel d 1
      rw [hsub]
      cases d with
      | zero => simp
      | succ k =>
        have hsubk : (k + 1) - 1 = k := Nat.add_sub_cancel k 1
        rw [hsubk]
        have h2 : (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
        rw [h2, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
    rw [hfac, hexp, pow_add, mul_pow, pow_succ, pow_succ, mul_pow]
    ring

/-- Subset version of `[kane2024locality, Cor. 4.8]`: for any vertex subset `U` in which every
vertex has degree at most `d`, we can delete an edge set `S` and find a pairwise non-adjacent
subset `I ⊆ U` in `G \ S` with `|S| ≤ |I| / C` and `|I| ≥ |U| / indepSetFactor d C`. -/
theorem hypergraph_exists_indepSet_on
    {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Hypergraph V E) (U : Finset V) {d : ℕ}
    (hdeg : ∀ v ∈ U, (G.incident v).card ≤ d) {C : ℝ} (hC : 1 ≤ C) :
    ∃ (S : Finset E) (I : Finset V), I ⊆ U ∧
      (∀ u ∈ I, ∀ v ∈ I, u ≠ v → ¬(G.deleteEdges S).Adjacent u v) ∧
      (S.card : ℝ) ≤ (I.card : ℝ) / C ∧
      (U.card : ℝ) / indepSetFactor d C ≤ (I.card : ℝ) := by
  classical
  induction d generalizing G U C with
  | zero =>
    refine ⟨∅, U, le_rfl, ?_, by simp only [Finset.card_empty, CharP.cast_eq_zero]; positivity,
      by simp [indepSetFactor]⟩
    intro u hu v hv huv hadj
    rcases hadj with rfl | ⟨e, hue, _⟩
    · exact huv rfl
    · simp only [Hypergraph.deleteEdges_verts, Finset.notMem_empty, ↓reduceIte] at hue
      have h0 : (G.incident u).card = 0 := Nat.eq_zero_of_le_zero (hdeg u hu)
      have hpos : 0 < (G.incident u).card :=
        Finset.card_pos.mpr ⟨e, (G.mem_incident_iff u e).mpr hue⟩
      omega
  | succ d ih =>
    have hC_pos : 0 < C := by linarith
    have h2C : 1 ≤ 2 * C := by linarith
    have hα_ge1 : 1 ≤ indepSetFactor d (2 * C) := indepSetFactor_ge_one d h2C
    have hα_pos : 0 < indepSetFactor d (2 * C) := lt_of_lt_of_le zero_lt_one hα_ge1
    let B_real : ℝ := 4 * ((d + 1 : ℕ) : ℝ) * C * indepSetFactor d (2 * C)
    have hB_ge4 : 4 ≤ B_real := by
      have hd1 : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos d
      have h1 : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) * C := by nlinarith
      have h2 : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) * C * indepSetFactor d (2 * C) := by nlinarith
      simp only [B_real]; nlinarith
    let B : ℕ := Nat.ceil B_real
    have hB_ge : B_real ≤ (B : ℝ) := Nat.le_ceil B_real
    have hB_le : (B : ℝ) ≤ B_real + 1 := (Nat.ceil_lt_add_one (by linarith)).le
    have hB_pos : (0 : ℝ) < (B : ℝ) := by linarith
    let S₀ : Finset E := Finset.univ.filter (fun e : E => B < (G.verts e ∩ U).card)
    have hS₀_card : (S₀.card : ℝ) ≤ (U.card : ℝ) / (4 * C * indepSetFactor d (2 * C)) := by
      have hcnt : B * S₀.card ≤ (d + 1) * U.card := by
        calc
          B * S₀.card = ∑ _e ∈ S₀, B := by simp [Nat.mul_comm]
          _ ≤ ∑ e ∈ S₀, (G.verts e ∩ U).card :=
                Finset.sum_le_sum (fun e he => le_of_lt (Finset.mem_filter.mp he).2)
          _ ≤ ∑ e : E, (G.verts e ∩ U).card :=
                Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
          _ = ∑ v ∈ U, (G.incident v).card := G.sum_card_verts_inter_eq_sum_card_incident U
          _ ≤ ∑ _v ∈ U, (d + 1) := Finset.sum_le_sum (fun v hv => hdeg v hv)
          _ = (d + 1) * U.card := by simp [Nat.mul_comm]
      have hcnt_r : (B : ℝ) * (S₀.card : ℝ) ≤ ((d + 1 : ℕ) : ℝ) * (U.card : ℝ) := by
        exact_mod_cast hcnt
      have h1 : (S₀.card : ℝ) ≤ ((d + 1 : ℕ) : ℝ) * (U.card : ℝ) / (B : ℝ) :=
        (le_div_iff₀ hB_pos).mpr (by linarith)
      have h2 : ((d + 1 : ℕ) : ℝ) * (U.card : ℝ) / (B : ℝ) ≤
          ((d + 1 : ℕ) : ℝ) * (U.card : ℝ) / B_real :=
        div_le_div_of_nonneg_left (by positivity) (by linarith) hB_ge
      have h3 : ((d + 1 : ℕ) : ℝ) * (U.card : ℝ) / B_real =
          (U.card : ℝ) / (4 * C * indepSetFactor d (2 * C)) := by
        simp only [B_real]
        have hdne : ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp
      linarith
    let U₁ : Finset V := U.filter (fun v => ∃ e ∈ S₀, v ∈ G.verts e)
    let W : Finset V := U \ U₁
    have hsplit_U : U₁.card + W.card = U.card := by
      have hsub : U₁ ⊆ U := Finset.filter_subset _ _
      rw [Finset.card_sdiff_of_subset hsub]
      have := Finset.card_le_card hsub
      omega
    by_cases hU₁ : 2 * U₁.card ≤ U.card
    · -- Case 1: `|W| ≥ |U| / 2`, and every edge touching `W` has `≤ B` vertices in `U`.
      have hW_ge : (U.card : ℝ) / 2 ≤ (W.card : ℝ) := by
        have : U.card ≤ 2 * W.card := by omega
        have hr : (U.card : ℝ) ≤ 2 * (W.card : ℝ) := by exact_mod_cast this
        linarith
      have hnb_W : ∀ v ∈ W, (G.neighborhood v ∩ W).card ≤ 1 + (d + 1) * B := by
        intro v hv
        have hvU : v ∈ U := (Finset.mem_sdiff.mp hv).1
        have hvnotU₁ : v ∉ U₁ := (Finset.mem_sdiff.mp hv).2
        refine G.card_neighborhood_inter_le W (hdeg v hvU) ?_
        intro e he
        have henotS₀ : e ∉ S₀ := fun heS₀ =>
          hvnotU₁ (Finset.mem_filter.mpr ⟨hvU, e, heS₀, (G.mem_incident_iff v e).mp he⟩)
        have hleB : (G.verts e ∩ U).card ≤ B := by
          simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at henotS₀
          exact henotS₀
        exact le_trans
          (Finset.card_le_card (Finset.inter_subset_inter_left Finset.sdiff_subset)) hleB
      obtain ⟨I, hIW, hIind, hIcard⟩ := G.exists_greedy_indepSet W hnb_W
      refine ⟨∅, I, hIW.trans Finset.sdiff_subset, ?_,
        by simp only [Finset.card_empty, CharP.cast_eq_zero]; positivity, ?_⟩
      · intro u hu v hv huv hadj
        apply hIind u hu v hv huv
        rcases hadj with rfl | ⟨e, hue, hve⟩
        · exact Or.inl rfl
        · simp only [Hypergraph.deleteEdges_verts, Finset.notMem_empty, ↓reduceIte] at hue hve
          exact Or.inr ⟨e, hue, hve⟩
      · have hM_le : ((1 + (d + 1) * B : ℕ) : ℝ) ≤
            12 * ((d + 1 : ℕ) : ℝ) ^ 2 * C * indepSetFactor d (2 * C) := by
          have h1 : ((1 + (d + 1) * B : ℕ) : ℝ) = 1 + ((d + 1 : ℕ) : ℝ) * (B : ℝ) := by
            push_cast; ring
          rw [h1]
          have hB2 : (B : ℝ) ≤ 2 * B_real := by linarith
          have hd1 : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos d
          have h4 : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) * B_real := by nlinarith
          simp only [B_real] at hB2 h4 ⊢
          nlinarith
        have hIcard_r : (W.card : ℝ) ≤ ((1 + (d + 1) * B : ℕ) : ℝ) * (I.card : ℝ) := by
          exact_mod_cast hIcard
        have hfact : indepSetFactor (d + 1) C =
            24 * ((d + 1 : ℕ) : ℝ) ^ 2 * C * indepSetFactor d (2 * C) := rfl
        rw [hfact, div_le_iff₀ (by positivity)]
        nlinarith [Nat.cast_nonneg (α := ℝ) I.card]
    · -- Case 2: `|U₁| > |U| / 2`; delete `S₀` and recurse to max degree `d` on `U₁`.
      push Not at hU₁
      have hU₁_ge : (U.card : ℝ) / 2 ≤ (U₁.card : ℝ) := by
        have hr : (U.card : ℝ) < 2 * (U₁.card : ℝ) := by exact_mod_cast hU₁
        linarith
      have hdeg' : ∀ v ∈ U₁, ((G.deleteEdges S₀).incident v).card ≤ d := by
        intro v hv
        obtain ⟨hvU, e₀, he₀S₀, hve₀⟩ := Finset.mem_filter.mp hv
        have he₀_inc : e₀ ∈ G.incident v := (G.mem_incident_iff v e₀).mpr hve₀
        have hsub : (G.deleteEdges S₀).incident v ⊆ (G.incident v).erase e₀ := by
          intro e he
          rw [Hypergraph.incident_deleteEdges, Finset.mem_sdiff] at he
          exact Finset.mem_erase.mpr ⟨fun h => he.2 (h ▸ he₀S₀), he.1⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem he₀_inc] at hle
        have hdv := hdeg v hvU
        have hpos : 1 ≤ (G.incident v).card := Finset.card_pos.mpr ⟨e₀, he₀_inc⟩
        omega
      obtain ⟨S₁, I, hIU₁, hIind, hS₁_le, hI_ge⟩ := ih (G.deleteEdges S₀) U₁ hdeg' h2C
      have hI_ge_U : (U.card : ℝ) / (2 * indepSetFactor d (2 * C)) ≤ (I.card : ℝ) := by
        have h1 : (U.card : ℝ) / (2 * indepSetFactor d (2 * C)) =
            ((U.card : ℝ) / 2) / indepSetFactor d (2 * C) := by ring
        rw [h1]
        exact le_trans (div_le_div_of_nonneg_right hU₁_ge hα_pos.le) hI_ge
      refine ⟨S₀ ∪ S₁, I, hIU₁.trans (Finset.filter_subset _ _), ?_, ?_, ?_⟩
      · intro u hu v hv huv hadj
        rw [← Hypergraph.deleteEdges_deleteEdges] at hadj
        exact hIind u hu v hv huv hadj
      · have hS₀_le_I : (S₀.card : ℝ) ≤ (I.card : ℝ) / (2 * C) := by
          have h1 : (U.card : ℝ) / (4 * C * indepSetFactor d (2 * C)) =
              ((U.card : ℝ) / (2 * indepSetFactor d (2 * C))) / (2 * C) := by ring
          rw [h1] at hS₀_card
          exact le_trans hS₀_card (div_le_div_of_nonneg_right hI_ge_U (by positivity))
        have hunion_r : ((S₀ ∪ S₁).card : ℝ) ≤ (S₀.card : ℝ) + (S₁.card : ℝ) := by
          exact_mod_cast Finset.card_union_le S₀ S₁
        have hhalf : (I.card : ℝ) / (2 * C) + (I.card : ℝ) / (2 * C) = (I.card : ℝ) / C := by ring
        linarith
      · have hfac_ge : 2 * indepSetFactor d (2 * C) ≤ indepSetFactor (d + 1) C := by
          simp only [indepSetFactor]
          have hd1 : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) ^ 2 :=
            one_le_pow₀ (by exact_mod_cast Nat.succ_pos d)
          have h1 : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) ^ 2 * C := by nlinarith
          nlinarith
        exact le_trans
          (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hfac_ge) hI_ge_U

/-- `[kane2024locality, Cor. 4.8]`: for any hypergraph `G` on `V` with maximum degree at most `d`
and any `C ≥ 1`, we can delete an edge set `S` to obtain an independent vertex set `I` of size
`|I| ≥ |V| / indepSetFactor d C` with `|S| ≤ |I| / C`. -/
theorem hypergraph_exists_indepSet
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Hypergraph V E) {d : ℕ} (hdeg : G.MaxDegreeLe d) {C : ℝ} (hC : 1 ≤ C) :
    ∃ (S : Finset E) (I : Finset V),
      (∀ u ∈ I, ∀ v ∈ I, u ≠ v → ¬(G.deleteEdges S).Adjacent u v) ∧
      (S.card : ℝ) ≤ (I.card : ℝ) / C ∧
      (Fintype.card V : ℝ) / indepSetFactor d C ≤ (I.card : ℝ) := by
  obtain ⟨S, I, _, hInd, hS, hI⟩ :=
    hypergraph_exists_indepSet_on G Finset.univ (fun v _ => hdeg v) hC
  exact ⟨S, I, hInd, hS, by simpa using hI⟩

/-! ### Lemma 3.9 (`lem:neighborhoods`, `[kane2024locality, Cor. 4.11]`) -/

/-- Auxiliary neighborhood-size and inverse-density bounds for the two-stage induction of
`hypergraph_exists_neighborhoods`. -/
noncomputable def neighborhoodBounds (d : ℕ) :
    ℕ → (ℕ → ℕ) → ℝ → ℕ × ℝ
  | 0, _, _ => (1, 1)
  | d₁ + 1, F, δ =>
    let prev := neighborhoodBounds d d₁ (fun t => 2 * F t) (δ / 2)
    let T₁ := prev.1
    let C₁ := prev.2
    let B : ℕ := Nat.ceil (4 * (d : ℝ) * C₁ * (F T₁ : ℝ) / δ) + 1
    let t₀ : ℕ := 1 + (d₁ + 1) * B
    (max T₁ t₀, max (2 * C₁) (2 * indepSetFactor (d * t₀) (F t₀)))

private theorem neighborhoodBounds_pos (d d₁ : ℕ) (F : ℕ → ℕ) (hF1 : ∀ t, 1 ≤ F t)
    {δ : ℝ} (hδ : 0 < δ) :
    1 ≤ (neighborhoodBounds d d₁ F δ).1 ∧ 1 ≤ (neighborhoodBounds d d₁ F δ).2 := by
  induction d₁ generalizing F δ with
  | zero => simp [neighborhoodBounds]
  | succ d₁ ih =>
    have hF' : ∀ t, 1 ≤ 2 * F t := fun t => by have := hF1 t; omega
    have hprev := ih (fun t => 2 * F t) hF' (by linarith : 0 < δ / 2)
    simp only [neighborhoodBounds]
    refine ⟨le_trans hprev.1 (le_max_left _ _), ?_⟩
    exact le_trans (by linarith [hprev.2]) (le_max_left _ _)

private theorem hypergraph_exists_neighborhoods_on
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Hypergraph V E) {d d₁ : ℕ} (hdegG : G.MaxDegreeLe d)
    (U : Finset V) (hdegU : ∀ v ∈ U, (G.incident v).card ≤ d₁)
    (F : ℕ → ℕ) (hFmono : Monotone F) (hF1 : ∀ t, 1 ≤ F t)
    {δ : ℝ} (hδ : 0 < δ) (hdens : δ * (Fintype.card V : ℝ) ≤ (U.card : ℝ)) :
    ∃ (S : Finset E) (R : Finset V) (t : ℕ),
      R ⊆ U ∧ 1 ≤ t ∧ t ≤ (neighborhoodBounds d d₁ F δ).1 ∧
      (∀ v ∈ R, ((G.deleteEdges S).neighborhood v).card ≤ t) ∧
      (∀ u ∈ R, ∀ v ∈ R, u ≠ v →
        (G.deleteEdges S).NonAdjacent ((G.deleteEdges S).neighborhood u)
          ((G.deleteEdges S).neighborhood v)) ∧
      (S.card : ℝ) ≤ (R.card : ℝ) / (F t : ℝ) ∧
      (U.card : ℝ) / (neighborhoodBounds d d₁ F δ).2 ≤ (R.card : ℝ) := by
  classical
  induction d₁ generalizing G U F δ with
  | zero =>
    refine ⟨∅, U, 1, le_rfl, le_rfl, by simp [neighborhoodBounds], ?_, ?_,
      by simp only [Finset.card_empty, CharP.cast_eq_zero]; positivity,
      by simp [neighborhoodBounds]⟩
    · intro v hv
      have hinc : (G.deleteEdges ∅).incident v = ∅ := by
        rw [Hypergraph.incident_deleteEdges, Finset.sdiff_empty]
        exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hdegU v hv))
      simp [Hypergraph.neighborhood_eq_singleton_of_incident_empty hinc]
    · intro u hu v hv huv x hx y hy hadj
      have hincu : (G.deleteEdges ∅).incident u = ∅ := by
        rw [Hypergraph.incident_deleteEdges, Finset.sdiff_empty]
        exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hdegU u hu))
      have hincv : (G.deleteEdges ∅).incident v = ∅ := by
        rw [Hypergraph.incident_deleteEdges, Finset.sdiff_empty]
        exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hdegU v hv))
      simp only [Hypergraph.neighborhood_eq_singleton_of_incident_empty hincu,
        Hypergraph.neighborhood_eq_singleton_of_incident_empty hincv, Finset.mem_singleton] at hx hy
      subst hx; subst hy
      rcases hadj with rfl | ⟨e, hue, _⟩
      · exact huv rfl
      · have hmem : e ∈ (G.deleteEdges ∅).incident x :=
          ((G.deleteEdges ∅).mem_incident_iff x e).mpr hue
        rw [hincu] at hmem
        exact Finset.notMem_empty e hmem
  | succ d₁ ih =>
    let F' : ℕ → ℕ := fun t => 2 * F t
    have hF'mono : Monotone F' := fun a b hab => Nat.mul_le_mul_left 2 (hFmono hab)
    have hF'1 : ∀ t, 1 ≤ F' t := fun t => by have := hF1 t; dsimp [F']; omega
    let prev := neighborhoodBounds d d₁ F' (δ / 2)
    let T₁ : ℕ := prev.1
    let C₁ : ℝ := prev.2
    have hprev_pos : 1 ≤ T₁ ∧ 1 ≤ C₁ := neighborhoodBounds_pos d d₁ F' hF'1 (by linarith)
    have hC₁_pos : 0 < C₁ := by linarith [hprev_pos.2]
    let B : ℕ := Nat.ceil (4 * (d : ℝ) * C₁ * (F T₁ : ℝ) / δ) + 1
    let t₀ : ℕ := 1 + (d₁ + 1) * B
    have hT_eq : (neighborhoodBounds d (d₁ + 1) F δ).1 = max T₁ t₀ := rfl
    have hC_eq : (neighborhoodBounds d (d₁ + 1) F δ).2 =
        max (2 * C₁) (2 * indepSetFactor (d * t₀) (F t₀)) := rfl
    have hB_pos : (0 : ℝ) < (B : ℝ) := by positivity
    have hB_ge : 4 * (d : ℝ) * C₁ * (F T₁ : ℝ) / δ ≤ (B : ℝ) := by
      have h1 := Nat.le_ceil (4 * (d : ℝ) * C₁ * (F T₁ : ℝ) / δ)
      have h2 : ((Nat.ceil (4 * (d : ℝ) * C₁ * (F T₁ : ℝ) / δ) : ℕ) : ℝ) ≤ (B : ℝ) := by
        simp only [B]; push_cast; linarith
      linarith
    let S_B : Finset E := Finset.univ.filter (fun e : E => B < (G.verts e).card)
    have hSB_card : (S_B.card : ℝ) ≤ (U.card : ℝ) / (4 * C₁ * (F T₁ : ℝ)) := by
      have hcnt : B * S_B.card ≤ d * Fintype.card V := by
        calc
          B * S_B.card = ∑ _e ∈ S_B, B := by simp [Nat.mul_comm]
          _ ≤ ∑ e ∈ S_B, (G.verts e).card :=
                Finset.sum_le_sum (fun e he => le_of_lt (Finset.mem_filter.mp he).2)
          _ ≤ ∑ e : E, (G.verts e).card :=
                Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
          _ = ∑ v : V, (G.incident v).card := by
                simpa using G.sum_card_verts_inter_eq_sum_card_incident Finset.univ
          _ ≤ ∑ _v : V, d := Finset.sum_le_sum (fun v _ => hdegG v)
          _ = d * Fintype.card V := by simp [Nat.mul_comm]
      have hcnt_r : (B : ℝ) * (S_B.card : ℝ) ≤ (d : ℝ) * (Fintype.card V : ℝ) := by
        exact_mod_cast hcnt
      have hFT₁_pos : (0 : ℝ) < (F T₁ : ℝ) := by exact_mod_cast hF1 T₁
      have h1 : (B : ℝ) * (S_B.card : ℝ) * δ ≤ (d : ℝ) * (U.card : ℝ) := by
        have := mul_le_mul_of_nonneg_left hdens (Nat.cast_nonneg (α := ℝ) d)
        nlinarith
      have h2 : 4 * (d : ℝ) * C₁ * (F T₁ : ℝ) ≤ (B : ℝ) * δ := (div_le_iff₀ hδ).mp hB_ge
      by_cases hd0 : d = 0
      · subst hd0
        have hS0 : S_B.card = 0 := by
          have : (B : ℝ) * (S_B.card : ℝ) ≤ 0 := by simpa using hcnt_r
          have : (S_B.card : ℝ) = 0 := by nlinarith [Nat.cast_nonneg (α := ℝ) S_B.card]
          exact_mod_cast this
        rw [hS0, Nat.cast_zero]
        positivity
      · have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
        rw [le_div_iff₀ (by positivity)]
        have h3 : 4 * (d : ℝ) * C₁ * (F T₁ : ℝ) * (S_B.card : ℝ) ≤ (d : ℝ) * (U.card : ℝ) := by
          nlinarith [Nat.cast_nonneg (α := ℝ) S_B.card]
        nlinarith
    let U₁ : Finset V := U.filter (fun v => ∃ e ∈ S_B, v ∈ G.verts e)
    let W : Finset V := U \ U₁
    have hsplit_U : U₁.card + W.card = U.card := by
      have hsub : U₁ ⊆ U := Finset.filter_subset _ _
      rw [Finset.card_sdiff_of_subset hsub]
      have := Finset.card_le_card hsub
      omega
    by_cases hU₁ : U.card ≤ 2 * U₁.card
    · -- Case 1: ≥ half of `U` hits `S_B`; delete `S_B` and recurse on `U₁` with degree `≤ d₁`.
      have hU₁_ge : (U.card : ℝ) / 2 ≤ (U₁.card : ℝ) := by
        have hr : (U.card : ℝ) ≤ 2 * (U₁.card : ℝ) := by exact_mod_cast hU₁
        linarith
      have hdens' : (δ / 2) * (Fintype.card V : ℝ) ≤ (U₁.card : ℝ) := by linarith
      have hdegG' : (G.deleteEdges S_B).MaxDegreeLe d := fun v => by
        rw [Hypergraph.incident_deleteEdges]
        exact le_trans (Finset.card_le_card Finset.sdiff_subset) (hdegG v)
      have hdegU₁ : ∀ v ∈ U₁, ((G.deleteEdges S_B).incident v).card ≤ d₁ := by
        intro v hv
        obtain ⟨hvU, e₀, he₀S, hve₀⟩ := Finset.mem_filter.mp hv
        have he₀_inc : e₀ ∈ G.incident v := (G.mem_incident_iff v e₀).mpr hve₀
        have hsub : (G.deleteEdges S_B).incident v ⊆ (G.incident v).erase e₀ := by
          intro e he
          rw [Hypergraph.incident_deleteEdges, Finset.mem_sdiff] at he
          exact Finset.mem_erase.mpr ⟨fun h => he.2 (h ▸ he₀S), he.1⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem he₀_inc] at hle
        have hdv := hdegU v hvU
        have hpos : 1 ≤ (G.incident v).card := Finset.card_pos.mpr ⟨e₀, he₀_inc⟩
        omega
      obtain ⟨S₁, R, t, hRU₁, ht1, htT₁, hRnb, hRnonadj, hS₁_le, hR_ge⟩ :=
        ih (G.deleteEdges S_B) hdegG' U₁ hdegU₁ F' hF'mono hF'1 (by linarith) hdens'
      have hR_ge_U : (U.card : ℝ) / (2 * C₁) ≤ (R.card : ℝ) := by
        have h1 : (U.card : ℝ) / (2 * C₁) = ((U.card : ℝ) / 2) / C₁ := by ring
        rw [h1]
        exact le_trans (div_le_div_of_nonneg_right hU₁_ge (by linarith [hprev_pos.2])) hR_ge
      refine ⟨S_B ∪ S₁, R, t, hRU₁.trans (Finset.filter_subset _ _), ht1,
        by rw [hT_eq]; exact le_trans htT₁ (le_max_left _ _), ?_, ?_, ?_, ?_⟩
      · intro v hv
        rw [← Hypergraph.deleteEdges_deleteEdges]
        exact hRnb v hv
      · intro u hu v hv huv
        rw [← Hypergraph.deleteEdges_deleteEdges]
        exact hRnonadj u hu v hv huv
      · have hFt_le : (F t : ℝ) ≤ (F T₁ : ℝ) := by exact_mod_cast hFmono htT₁
        have hFt_pos : (0 : ℝ) < (F t : ℝ) := by exact_mod_cast hF1 t
        have hSB_le_R : (S_B.card : ℝ) ≤ (R.card : ℝ) / (2 * (F t : ℝ)) := by
          have h1 : (U.card : ℝ) / (4 * C₁ * (F T₁ : ℝ)) =
              ((U.card : ℝ) / (2 * C₁)) / (2 * (F T₁ : ℝ)) := by ring
          rw [h1] at hSB_card
          calc
            (S_B.card : ℝ) ≤ ((U.card : ℝ) / (2 * C₁)) / (2 * (F T₁ : ℝ)) := hSB_card
            _ ≤ (R.card : ℝ) / (2 * (F T₁ : ℝ)) :=
                  div_le_div_of_nonneg_right hR_ge_U (by positivity)
            _ ≤ (R.card : ℝ) / (2 * (F t : ℝ)) :=
                  div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by linarith)
        have hS₁_le' : (S₁.card : ℝ) ≤ (R.card : ℝ) / (2 * (F t : ℝ)) := by
          simpa [F', Nat.cast_mul, Nat.cast_ofNat] using hS₁_le
        have hunion_r : ((S_B ∪ S₁).card : ℝ) ≤ (S_B.card : ℝ) + (S₁.card : ℝ) := by
          exact_mod_cast Finset.card_union_le S_B S₁
        have hhalf : (R.card : ℝ) / (2 * (F t : ℝ)) + (R.card : ℝ) / (2 * (F t : ℝ)) =
            (R.card : ℝ) / (F t : ℝ) := by ring
        linarith
      · rw [hC_eq]
        exact le_trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _)
          (by linarith [hprev_pos.2]) (le_max_left _ _)) hR_ge_U
    · -- Case 2: at least half of `U` lies in `W = U \ U₁`, so every `v ∈ W` has `|N(v)| ≤ t₀`.
      push Not at hU₁
      have hW_ge : (U.card : ℝ) / 2 ≤ (W.card : ℝ) := by
        have : U.card ≤ 2 * W.card := by omega
        have hr : (U.card : ℝ) ≤ 2 * (W.card : ℝ) := by exact_mod_cast this
        linarith
      have hnb_le : ∀ v ∈ W, (G.neighborhood v).card ≤ t₀ := by
        intro v hv
        have hvU : v ∈ U := (Finset.mem_sdiff.mp hv).1
        have hvnot : v ∉ U₁ := (Finset.mem_sdiff.mp hv).2
        refine G.card_neighborhood_le (hdegU v hvU) ?_
        intro e he
        have henot : e ∉ S_B := fun heS =>
          hvnot (Finset.mem_filter.mpr ⟨hvU, e, heS, (G.mem_incident_iff v e).mp he⟩)
        simp only [S_B, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at henot
        exact henot
      -- Build auxiliary hypergraph `H` on `V` whose edges connect vertices whose neighborhoods
      -- intersect the same edge `e` of `G`.
      let H : Hypergraph V E :=
        { verts := fun e => W.filter (fun v => ∃ w ∈ G.neighborhood v, w ∈ G.verts e) }
      have hdegH : ∀ v ∈ W, (H.incident v).card ≤ d * t₀ := by
        intro v hv
        have hsub : H.incident v ⊆ (G.neighborhood v).biUnion G.incident := by
          intro e he
          rw [Hypergraph.mem_incident_iff] at he
          obtain ⟨_, w, hwN, hwe⟩ := Finset.mem_filter.mp he
          exact Finset.mem_biUnion.mpr ⟨w, hwN, (G.mem_incident_iff w e).mpr hwe⟩
        calc
          (H.incident v).card ≤ ((G.neighborhood v).biUnion G.incident).card :=
            Finset.card_le_card hsub
          _ ≤ ∑ w ∈ G.neighborhood v, (G.incident w).card := Finset.card_biUnion_le
          _ ≤ ∑ _w ∈ G.neighborhood v, d := Finset.sum_le_sum (fun w _ => hdegG w)
          _ = (G.neighborhood v).card * d := by simp
          _ ≤ t₀ * d := Nat.mul_le_mul_right d (hnb_le v hv)
          _ = d * t₀ := Nat.mul_comm _ _
      have hFt₀_ge1 : (1 : ℝ) ≤ (F t₀ : ℝ) := by exact_mod_cast hF1 t₀
      obtain ⟨S, R, hRW, hRind, hS_le, hR_ge⟩ :=
        hypergraph_exists_indepSet_on H W hdegH hFt₀_ge1
      have hα_pos : 0 < indepSetFactor (d * t₀) (F t₀) := indepSetFactor_pos _ hFt₀_ge1
      refine ⟨S, R, t₀, hRW.trans Finset.sdiff_subset, by omega,
        by rw [hT_eq]; exact le_max_right _ _, ?_, ?_, hS_le, ?_⟩
      · intro v hv
        exact le_trans (Finset.card_le_card (G.neighborhood_deleteEdges_subset S v))
          (hnb_le v (hRW hv))
      · intro u hu v hv huv x hx y hy hadj
        have hxG : x ∈ G.neighborhood u := G.neighborhood_deleteEdges_subset S u hx
        have hyG : y ∈ G.neighborhood v := G.neighborhood_deleteEdges_subset S v hy
        have huW : u ∈ W := hRW hu
        have hvW : v ∈ W := hRW hv
        have hnotadj := hRind u hu v hv huv
        rcases hadj with rfl | ⟨e, hxe, hye⟩
        · -- `x = y` lies in both `(G \ S).neighborhood u` and `(G \ S).neighborhood v`.
          by_cases hxu : x = u
          · subst hxu
            have hne : x ≠ v := huv
            rw [Hypergraph.mem_neighborhood_iff] at hy
            rcases hy with hEq | ⟨e, hve, hxe⟩
            · exact hne hEq.symm
            · simp only [Hypergraph.deleteEdges_verts] at hve hxe
              split_ifs at hve hxe with heS
              · exact absurd hve (Finset.notMem_empty _)
              · apply hnotadj
                refine Or.inr ⟨e, ?_, ?_⟩
                · simp only [Hypergraph.deleteEdges_verts, heS, ↓reduceIte, H, Finset.mem_filter]
                  exact ⟨huW, x, G.self_mem_neighborhood x, hxe⟩
                · simp only [Hypergraph.deleteEdges_verts, heS, ↓reduceIte, H, Finset.mem_filter]
                  exact ⟨hvW, v, G.self_mem_neighborhood v, hve⟩
          · rw [Hypergraph.mem_neighborhood_iff] at hx
            rcases hx with hEq | ⟨e, hue, hxe⟩
            · exact hxu hEq.symm
            · simp only [Hypergraph.deleteEdges_verts] at hue hxe
              split_ifs at hue hxe with heS
              · exact absurd hue (Finset.notMem_empty _)
              · apply hnotadj
                refine Or.inr ⟨e, ?_, ?_⟩
                · simp only [Hypergraph.deleteEdges_verts, heS, ↓reduceIte, H, Finset.mem_filter]
                  exact ⟨huW, u, G.self_mem_neighborhood u, hue⟩
                · simp only [Hypergraph.deleteEdges_verts, heS, ↓reduceIte, H, Finset.mem_filter]
                  exact ⟨hvW, x, hyG, hxe⟩
        · -- Some edge `e ∉ S` contains both `x ∈ G.neighborhood u` and `y ∈ G.neighborhood v`.
          simp only [Hypergraph.deleteEdges_verts] at hxe hye
          split_ifs at hxe hye with heS
          · exact absurd hxe (Finset.notMem_empty _)
          · apply hnotadj
            refine Or.inr ⟨e, ?_, ?_⟩
            · simp only [Hypergraph.deleteEdges_verts, heS, ↓reduceIte, H, Finset.mem_filter]
              exact ⟨huW, x, hxG, hxe⟩
            · simp only [Hypergraph.deleteEdges_verts, heS, ↓reduceIte, H, Finset.mem_filter]
              exact ⟨hvW, y, hyG, hye⟩
      · have hR_ge_U : (U.card : ℝ) / (2 * indepSetFactor (d * t₀) (F t₀)) ≤ (R.card : ℝ) := by
          have h1 : (U.card : ℝ) / (2 * indepSetFactor (d * t₀) (F t₀)) =
              ((U.card : ℝ) / 2) / indepSetFactor (d * t₀) (F t₀) := by ring
          rw [h1]
          exact le_trans (div_le_div_of_nonneg_right hW_ge hα_pos.le) hR_ge
        rw [hC_eq]
        exact le_trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
          (le_max_right _ _)) hR_ge_U

/-- Lemma 3.9 (`lem:neighborhoods`, `[kane2024locality, Cor. 4.11]`): for any hypergraph `G` on `V`
with maximum degree at most `d` and any monotone function `F : ℕ → ℕ` with `1 ≤ F 0`, there exist
constants `T, C` (depending only on `d` and `F`) such that some edge set `S` and vertex set `R`
satisfy `|R| ≥ |V| / C`, every `v ∈ R` has neighborhood of size `≤ t ≤ T` in `G \ S`, these
neighborhoods are pairwise non-adjacent in `G \ S`, and `|S| ≤ |R| / F t`. -/
theorem hypergraph_exists_neighborhoods (d : ℕ) (F : ℕ → ℕ)
    (hFmono : Monotone F) (hF1 : ∀ t, 1 ≤ F t) :
    ∃ (T : ℕ) (C : ℝ), 1 ≤ T ∧ 1 ≤ C ∧
    ∀ {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      (G : Hypergraph V E), G.MaxDegreeLe d →
      ∃ (S : Finset E) (R : Finset V) (t : ℕ),
        1 ≤ t ∧ t ≤ T ∧
        (∀ v ∈ R, ((G.deleteEdges S).neighborhood v).card ≤ t) ∧
        (∀ u ∈ R, ∀ v ∈ R, u ≠ v →
          (G.deleteEdges S).NonAdjacent ((G.deleteEdges S).neighborhood u)
            ((G.deleteEdges S).neighborhood v)) ∧
        (S.card : ℝ) ≤ (R.card : ℝ) / (F t : ℝ) ∧
        (Fintype.card V : ℝ) / C ≤ (R.card : ℝ) := by
  have hpos := neighborhoodBounds_pos d d F hF1 zero_lt_one
  refine ⟨(neighborhoodBounds d d F 1).1, (neighborhoodBounds d d F 1).2, hpos.1, hpos.2, ?_⟩
  intro V E _ _ _ _ G hdeg
  obtain ⟨S, R, t, _, ht1, htT, hnb, hnonadj, hS, hR⟩ :=
    hypergraph_exists_neighborhoods_on G hdeg Finset.univ (fun v _ => hdeg v) F hFmono hF1
      zero_lt_one (by simp)
  exact ⟨S, R, t, ht1, htT, hnb, hnonadj, hS, by simpa using hR⟩

/-! ### Hamming-weight slices and symmetric decomposition -/

/-- The finite set of `n`-bit strings of exact Hamming weight `k`. -/
def weightSlice (n k : ℕ) : Finset (BitString n) :=
  Finset.univ.filter (fun x : BitString n => weight x = k)

theorem card_weightSlice (n k : ℕ) : (weightSlice n k).card = n.choose k := by
  simpa [weightSlice, Fintype.card_fin] using card_filter_weight_eq (ι := Fin n) k

theorem weightSlice_nonempty {n k : ℕ} (hk : k ≤ n) : (weightSlice n k).Nonempty := by
  rw [← Finset.card_pos, card_weightSlice]
  exact Nat.choose_pos hk

/-- The uniform distribution `D_k` over `n`-bit strings of Hamming weight `k`. -/
noncomputable def sliceUniform (n k : ℕ) (hk : k ≤ n) : PMF (BitString n) :=
  uniformOfFinset (weightSlice n k) (weightSlice_nonempty hk)

theorem sliceUniform_apply {n k : ℕ} (hk : k ≤ n) (x : BitString n) :
    sliceUniform n k hk x = if weight x = k then ((n.choose k : ℝ≥0∞))⁻¹ else 0 := by
  simp [sliceUniform, uniformOfFinset_apply, weightSlice, ← card_weightSlice]

theorem isSymmetric_sliceUniform {n k : ℕ} (hk : k ≤ n) : IsSymmetric (sliceUniform n k hk) := by
  rw [isSymmetric_iff_apply_eq_of_weight_eq]
  intro x y hxy
  simp [sliceUniform_apply, hxy]

/-- Every symmetric distribution `D` on `BitString n` is the mixture of `sliceUniform n k`
weighted by `weightDist D`. -/
theorem eq_weightDist_bind_sliceUniform_of_isSymmetric {n : ℕ} {D : PMF (BitString n)}
    (hD : IsSymmetric D) :
    D = (weightDist D).bind (fun k => sliceUniform n k.1 (Nat.lt_succ_iff.mp k.isLt)) := by
  classical
  ext x
  rw [_root_.PMF.bind_apply, tsum_fintype, Finset.sum_eq_single (weightFin x)]
  · rw [sliceUniform_apply]
    simp only [weightFin_val, ↓reduceIte]
    have hwd : weightDist D (weightFin x) = (n.choose (weight x) : ℝ≥0∞) * D x := by
      rw [weightDist_apply]
      have hfilt : (∑ y : BitString n,
            if weightFin x = weightFin y then D y else 0) =
          ∑ y ∈ weightSlice n (weight x), D y := by
        rw [weightSlice, Finset.sum_filter]
        congr 1; ext y
        have hiff : weightFin x = weightFin y ↔ weight y = weight x := by
          simp [weightFin_val, Fin.ext_iff, eq_comm]
        split_ifs <;> simp_all
      rw [hfilt]
      have hconst : ∀ y ∈ weightSlice n (weight x), D y = D x := fun y hy =>
        (isSymmetric_iff_apply_eq_of_weight_eq D).mp hD y x (Finset.mem_filter.mp hy).2
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, card_weightSlice]
    change D x = weightDist D (weightFin x) * ((n.choose (weight x) : ℝ≥0∞))⁻¹
    rw [hwd]
    have hch_ne0 : (n.choose (weight x) : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (weight_le_length x)).ne'
    have hch_top : (n.choose (weight x) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [mul_comm, ← mul_assoc, ENNReal.inv_mul_cancel hch_ne0 hch_top, one_mul]
  · intro k _ hkx
    rw [sliceUniform_apply]
    have hne : weight x ≠ (k : ℕ) := fun h => hkx (Fin.ext (by simp [weightFin_val, h]))
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Coordinate-subset restrictions and independence of non-adjacent outputs -/

/-- Restrict `f : BitString m → BitString n` by fixing inputs in `S` to `ρ : S → Bool`, keeping
ambient domain `BitString m`. -/
def restrictFuncSub {m n : ℕ} (f : BitString m → BitString n) (S : Finset (Fin m))
    (ρ : S → Bool) : BitString m → BitString n :=
  fun x => f (fun j => if h : j ∈ S then ρ ⟨j, h⟩ else x j)

theorem restrictFuncSub_eq_restrictFunc {m n : ℕ} (f : BitString m → BitString n)
    (S : Finset (Fin m)) (ρ : S → Bool) :
    restrictFuncSub f S ρ = restrictFunc f S (fun j => if h : j ∈ S then ρ ⟨j, h⟩ else false) := by
  ext x i
  simp only [restrictFuncSub, restrictFunc_apply]
  congr 1; ext j
  by_cases hj : j ∈ S <;> simp [hj]

theorem isLocal_restrictFuncSub {m n d : ℕ} {f : BitString m → BitString n} (hf : IsLocal d f)
    (S : Finset (Fin m)) (ρ : S → Bool) : IsLocal d (restrictFuncSub f S ρ) := by
  rw [restrictFuncSub_eq_restrictFunc]
  exact isLocal_restrictFunc hf S _

theorem depInputs_restrictFuncSub_subset {m n : ℕ} (f : BitString m → BitString n)
    (S : Finset (Fin m)) (ρ : S → Bool) (i : Fin n) :
    depInputs (restrictFuncSub f S ρ) i ⊆ depInputs f i \ S := by
  rw [restrictFuncSub_eq_restrictFunc]
  exact depInputs_restrictFunc_subset f S _ i

/-- `outputDist f` is the uniform mixture over `ρ : S → Bool` of
`outputDist (restrictFuncSub f S ρ)`. -/
theorem outputDist_eq_uniform_bind_restrictFuncSub {m n : ℕ} (f : BitString m → BitString n)
    (S : Finset (Fin m)) :
    outputDist f =
      (uniformOfFintype (S → Bool)).bind (fun ρ => outputDist (restrictFuncSub f S ρ)) := by
  classical
  -- First show `uniformOfFintype (BitString m)` equals sampling `ρ : S → Bool` and `x : BitString
  -- m`
  -- and combining them into `fun j => if h : j ∈ S then ρ ⟨j, h⟩ else x j`.
  have hunif : uniformOfFintype (BitString m) =
      (uniformOfFintype (S → Bool)).bind (fun ρ =>
        (uniformOfFintype (BitString m)).map (fun x j => if h : j ∈ S then ρ ⟨j, h⟩ else x j)) := by
    ext z
    rw [uniformOfFintype_apply, _root_.PMF.bind_apply, tsum_fintype]
    let ρ₀ : S → Bool := fun j => z j.1
    rw [Finset.sum_eq_single ρ₀]
    · rw [uniformOfFintype_apply, _root_.PMF.map_apply, tsum_fintype]
      have hfilt : (∑ x : BitString m,
            @ite ℝ≥0∞ (z = fun j => if h : j ∈ S then ρ₀ ⟨j, h⟩ else x j)
              (Classical.propDecidable _) (uniformOfFintype (BitString m) x) 0) =
          ((Finset.univ.filter (fun x : BitString m => ∀ j, j ∉ S → x j = z j)).card : ℝ≥0∞) *
            ((Fintype.card (BitString m) : ℝ≥0∞))⁻¹ := by
        rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
        congr 1; ext x
        have hiff : (z = fun j => if h : j ∈ S then ρ₀ ⟨j, h⟩ else x j) ↔
            ∀ j, j ∉ S → x j = z j := by
          constructor
          · intro heq j hj
            have := congrFun heq j
            simpa [hj] using this.symm
          · intro h
            ext j
            by_cases hj : j ∈ S
            · simp [hj, ρ₀]
            · simp [hj, h j hj]
        split_ifs with h1 h2 h3
        · exact uniformOfFintype_apply x
        · exact absurd (hiff.mp h1) h2
        · exact absurd (hiff.mpr h3) h1
        · rfl
      rw [hfilt]
      have hcard : (Finset.univ.filter (fun x : BitString m => ∀ j, j ∉ S → x j = z j)).card =
          Fintype.card (S → Bool) := by
        let e : (S → Bool) ≃ {x : BitString m // ∀ j, j ∉ S → x j = z j} :=
          { toFun := fun a => ⟨fun j => if h : j ∈ S then a ⟨j, h⟩ else z j,
              fun j hj => by simp [hj]⟩
            invFun := fun x j => x.1 j.1
            left_inv := fun a => by ext ⟨j, hj⟩; simp [hj]
            right_inv := fun x => by
              ext j; by_cases hj : j ∈ S
              · simp [hj]
              · simp [hj, x.2 j hj] }
        rw [← Fintype.card_subtype]
        exact (Fintype.card_congr e).symm
      rw [hcard, ← mul_assoc]
      have hne0 : (Fintype.card (S → Bool) : ℝ≥0∞) ≠ 0 := by
        exact_mod_cast (Fintype.card_pos (α := S → Bool)).ne'
      have htop : (Fintype.card (S → Bool) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      rw [ENNReal.inv_mul_cancel hne0 htop, one_mul]
    · intro ρ _ hρ
      have hzero : ((uniformOfFintype (BitString m)).map
          (fun x j => if h : j ∈ S then ρ ⟨j, h⟩ else x j)) z = 0 := by
        rw [_root_.PMF.map_apply, tsum_fintype]
        refine Finset.sum_eq_zero (fun x _ => ?_)
        have hne : z ≠ fun j => if h : j ∈ S then ρ ⟨j, h⟩ else x j := by
          intro heq
          apply hρ
          ext ⟨j, hj⟩
          have := congrFun heq j
          simpa [ρ₀, hj] using this.symm
        simp [hne]
      simp [hzero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [outputDist_eq_bind_of_uniform_eq _ _ hunif]
  congr 1
  funext ρ
  exact outputDist_comp _ f

/-- If output coordinates in `I` have pairwise disjoint `depInputs`, then
`marginal (outputDist g) I` is a product distribution. -/
theorem marginal_outputDist_isProduct_of_pairwise_disjoint {m n : ℕ}
    (g : BitString m → BitString n) (I : Finset (Fin n))
    (hdisj : ∀ u ∈ I, ∀ v ∈ I, u ≠ v → Disjoint (depInputs g u) (depInputs g v)) :
    IsProductDist (marginal (outputDist g) I) := by
  classical
  -- Each coordinate `i : I` depends only on `depInputs g i.1`; factor `BitString m` across the
  -- pairwise disjoint blocks `depInputs g i.1` (`i : I`) plus the remaining inputs `R`.
  let R : Finset (Fin m) := Finset.univ \ I.biUnion (depInputs g)
  let e : BitString m ≃ (∀ i : I, depInputs g i.1 → Bool) × (R → Bool) :=
    { toFun := fun x => (fun i j => x j.1, fun j => x j.1)
      invFun := fun p j =>
        if h : ∃ i : I, j ∈ depInputs g i.1 then
          p.1 (Classical.choose h) ⟨j, Classical.choose_spec h⟩
        else
          p.2 ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, by
            rw [Finset.mem_biUnion]; rintro ⟨i, hi, hji⟩; exact h ⟨⟨i, hi⟩, hji⟩⟩⟩
      left_inv := fun x => by
        ext j
        by_cases h : ∃ i : I, j ∈ depInputs g i.1
        · simp [h]
        · simp [h]
      right_inv := fun ⟨a, b⟩ => by
        refine Prod.ext ?_ ?_
        · funext i j
          have hex : ∃ k : I, j.1 ∈ depInputs g k.1 := ⟨i, j.2⟩
          have hch : Classical.choose hex = i := by
            by_contra hne
            have hne1 : (Classical.choose hex).1 ≠ i.1 := fun heq => hne (Subtype.ext heq)
            exact Finset.disjoint_left.mp (hdisj _ (Classical.choose hex).2 _ i.2 hne1)
              (Classical.choose_spec hex) j.2
          simp only [hex, ↓reduceDIte]
          have hdep : ∀ (k : I) (hk : j.1 ∈ depInputs g k.1), k = i → a k ⟨j.1, hk⟩ = a i j := by
            rintro k hk rfl; rfl
          exact hdep (Classical.choose hex) (Classical.choose_spec hex) hch
        · funext j
          have hnot : ¬∃ k : I, j.1 ∈ depInputs g k.1 := by
            rintro ⟨k, hk⟩
            exact (Finset.mem_sdiff.mp j.2).2 (Finset.mem_biUnion.mpr ⟨k.1, k.2, hk⟩)
          simp [hnot] }
  -- Local evaluation of output bit `i` from `depInputs g i.1 → Bool`.
  let eval_i : ∀ i : I, (depInputs g i.1 → Bool) → Bool := fun i a =>
    g (fun j => if h : j ∈ depInputs g i.1 then a ⟨j, h⟩ else false) i.1
  have heval_eq : ∀ (x : BitString m) (i : I), g x i.1 = eval_i i (fun j => x j.1) := fun x i =>
    eq_of_eq_on_depInputs g (fun j hj => by simp [hj])
  have hcoord : ∀ (i : I) (b : Bool),
      coordMarginal (marginal (outputDist g) I) i b =
        ((Finset.univ.filter (fun a : depInputs g i.1 → Bool => eval_i i a = b)).card : ℝ≥0∞) *
          ((Fintype.card (depInputs g i.1 → Bool) : ℝ≥0∞))⁻¹ := by
    intro i b
    have hcomp : coordMarginal (marginal (outputDist g) I) i =
        (uniformOfFintype (BitString m)).map (fun x => eval_i i (fun j => x j.1)) := by
      simp only [coordMarginal_marginal, coordMarginal_outputDist]
      congr 1; ext x; exact heval_eq x i
    rw [hcomp, _root_.PMF.map_apply, tsum_fintype]
    let e_i : BitString m ≃ (depInputs g i.1 → Bool) × ({j : Fin m // j ∉ depInputs g i.1} →
      Bool) :=
      { toFun := fun x => (fun j => x j.1, fun j => x j.1)
        invFun := fun p j => if h : j ∈ depInputs g i.1 then p.1 ⟨j, h⟩ else p.2 ⟨j, h⟩
        left_inv := fun x => by ext j; by_cases h : j ∈ depInputs g i.1 <;> simp [h]
        right_inv := fun ⟨a, c⟩ => by
          ext j
          · simp [j.2]
          · simp [j.2] }
    have hsum : (∑ x : BitString m,
          @ite ℝ≥0∞ (b = eval_i i (fun j => x j.1)) (Classical.propDecidable _)
            (uniformOfFintype (BitString m) x) 0) =
        ∑ p : (depInputs g i.1 → Bool) × ({j : Fin m // j ∉ depInputs g i.1} → Bool),
          if b = eval_i i p.1 then ((Fintype.card (BitString m) : ℝ≥0∞))⁻¹ else 0 := by
      refine Fintype.sum_equiv e_i _ _ (fun x => ?_)
      simp only [e_i, Equiv.coe_fn_mk, uniformOfFintype_apply]
    rw [hsum, Fintype.sum_prod_type]
    have hinner : ∀ a : depInputs g i.1 → Bool,
        (∑ _c : {j : Fin m // j ∉ depInputs g i.1} → Bool,
          if b = eval_i i a then ((Fintype.card (BitString m) : ℝ≥0∞))⁻¹ else 0) =
        if eval_i i a = b then ((Fintype.card (depInputs g i.1 → Bool) : ℝ≥0∞))⁻¹ else 0 := by
      intro a
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hcard_prod : Fintype.card (BitString m) =
          Fintype.card (depInputs g i.1 → Bool) *
            Fintype.card ({j : Fin m // j ∉ depInputs g i.1} → Bool) := by
        rw [Fintype.card_congr e_i, Fintype.card_prod]
      by_cases h : eval_i i a = b
      · simp only [h, ↓reduceIte, hcard_prod, Nat.cast_mul,
          ENNReal.mul_inv (Or.inl (by exact_mod_cast (Fintype.card_pos (α :=
            depInputs g i.1 → Bool)).ne'))
            (Or.inl (ENNReal.natCast_ne_top _))]
        have hne0 : (Fintype.card ({j : Fin m // j ∉ depInputs g i.1} → Bool) : ℝ≥0∞) ≠ 0 := by
          exact_mod_cast (Fintype.card_pos (α := {j : Fin m // j ∉ depInputs g i.1} → Bool)).ne'
        have htop : (Fintype.card ({j : Fin m // j ∉ depInputs g i.1} → Bool) : ℝ≥0∞) ≠ ⊤ :=
          ENNReal.natCast_ne_top _
        rw [mul_comm ((Fintype.card (depInputs g i.1 → Bool) : ℝ≥0∞)⁻¹), ← mul_assoc,
          ENNReal.mul_inv_cancel hne0 htop, one_mul]
      · have h' : b ≠ eval_i i a := Ne.symm h
        simp [h, h']
    simp_rw [hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  -- Now compare `marginal (outputDist g) I y` with `pi (coordMarginal ...) y`.
  rw [isProductDist_iff]
  ext y
  rw [pi_apply]
  simp_rw [hcoord, Finset.prod_mul_distrib]
  rw [marginal_outputDist, _root_.PMF.map_apply, tsum_fintype]
  have hsum : (∑ x : BitString m,
        @ite ℝ≥0∞ (y = I.restrict (g x)) (Classical.propDecidable _)
          (uniformOfFintype (BitString m) x) 0) =
      ∑ p : (∀ i : I, depInputs g i.1 → Bool) × (R → Bool),
        if y = fun i => eval_i i (p.1 i) then ((Fintype.card (BitString m) : ℝ≥0∞))⁻¹ else 0 := by
    refine Fintype.sum_equiv e _ _ (fun x => ?_)
    have hres : I.restrict (g x) = fun i => eval_i i (fun j => x j.1) := by
      ext i; exact heval_eq x i
    simp only [e, Equiv.coe_fn_mk, uniformOfFintype_apply, hres]
  simp only [Function.comp_apply]
  rw [hsum, Fintype.sum_prod_type]
  have hcard_e : Fintype.card (BitString m) =
      (∏ i : I, Fintype.card (depInputs g i.1 → Bool)) * Fintype.card (R → Bool) := by
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_pi]
  have hinner : ∀ a : ∀ i : I, depInputs g i.1 → Bool,
      (∑ _b : R → Bool,
        if y = fun i => eval_i i (a i) then ((Fintype.card (BitString m) : ℝ≥0∞))⁻¹ else 0) =
      (∏ i : I, if eval_i i (a i) = y i then (1 : ℝ≥0∞) else 0) *
        (∏ i : I, ((Fintype.card (depInputs g i.1 → Bool) : ℝ≥0∞))⁻¹) := by
    intro a
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hiff : (y = fun i => eval_i i (a i)) ↔ ∀ i : I, eval_i i (a i) = y i := by
      simp [funext_iff, eq_comm]
    by_cases h : ∀ i : I, eval_i i (a i) = y i
    · have hprod1 : (∏ i : I, if eval_i i (a i) = y i then (1 : ℝ≥0∞) else 0) = 1 :=
        Finset.prod_eq_one (fun i _ => by simp [h i])
      rw [ite_eq_left_iff.mpr (fun hc => absurd (hiff.mpr h) hc), hprod1, one_mul, hcard_e,
        Nat.cast_mul, Nat.cast_prod]
      have hne0_p : (∏ i : I, (Fintype.card (depInputs g i.1 → Bool) : ℝ≥0∞)) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro i _; exact_mod_cast (Fintype.card_pos (α := depInputs g i.1 → Bool)).ne'
      have htop_p : (∏ i : I, (Fintype.card (depInputs g i.1 → Bool) : ℝ≥0∞)) ≠ ⊤ :=
        ENNReal.prod_ne_top (fun i _ => ENNReal.natCast_ne_top _)
      have hne0_r : (Fintype.card (R → Bool) : ℝ≥0∞) ≠ 0 := by
        exact_mod_cast (Fintype.card_pos (α := R → Bool)).ne'
      have htop_r : (Fintype.card (R → Bool) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      rw [ENNReal.mul_inv (Or.inl hne0_p) (Or.inl htop_p),
        mul_comm ((∏ i : I, (Fintype.card (depInputs g i.1 → Bool) : ℝ≥0∞))⁻¹),
        ← mul_assoc, ENNReal.mul_inv_cancel hne0_r htop_r, one_mul, ENNReal.prod_inv_distrib]
      intro i _ j _ _; exact Or.inr (ENNReal.natCast_ne_top _)
    · have hprod0 : (∏ i : I, if eval_i i (a i) = y i then (1 : ℝ≥0∞) else 0) = 0 := by
        push Not at h
        obtain ⟨i₀, hi₀⟩ := h
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
      rw [ite_eq_right_iff.mpr (fun hc => absurd (hiff.mp hc) h), hprod0, zero_mul, mul_zero]
  simp_rw [hinner, ← Finset.sum_mul]
  rw [← Fintype.prod_sum (fun i a => if eval_i i a = y i then (1 : ℝ≥0∞) else 0)]
  congr 1
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- If `I` is pairwise non-adjacent in `(depHypergraph f).deleteEdges S`, then for every
restriction `ρ : S → Bool`, `marginal (outputDist (restrictFuncSub f S ρ)) I` is a product
distribution. -/
theorem marginal_outputDist_restrictFuncSub_isProduct {m n : ℕ}
    (f : BitString m → BitString n) (S : Finset (Fin m)) (ρ : S → Bool) (I : Finset (Fin n))
    (hI : ∀ u ∈ I, ∀ v ∈ I, u ≠ v → ¬((depHypergraph f).deleteEdges S).Adjacent u v) :
    IsProductDist (marginal (outputDist (restrictFuncSub f S ρ)) I) := by
  refine marginal_outputDist_isProduct_of_pairwise_disjoint (restrictFuncSub f S ρ) I ?_
  intro u hu v hv huv
  rw [Finset.disjoint_left]
  intro j hju hjv
  have hju' := depInputs_restrictFuncSub_subset f S ρ u hju
  have hjv' := depInputs_restrictFuncSub_subset f S ρ v hjv
  obtain ⟨hju_f, hjS⟩ := Finset.mem_sdiff.mp hju'
  obtain ⟨hjv_f, _⟩ := Finset.mem_sdiff.mp hjv'
  apply hI u hu v hv huv
  refine Or.inr ⟨j, ?_, ?_⟩
  · simp [Hypergraph.deleteEdges_verts, depHypergraph_verts, hjS, mem_depOutputs_iff,
      (mem_depInputs_iff f u j).mp hju_f]
  · simp [Hypergraph.deleteEdges_verts, depHypergraph_verts, hjS, mem_depOutputs_iff,
      (mem_depInputs_iff f v j).mp hjv_f]

/-- For a `d`-local function `g`, every coordinate marginal probability `Pr[g(x)_i = true]` is an
integer multiple of `2^(-d)`. -/
theorem exists_coordMarginal_outputDist_eq_dyadic {m n d : ℕ}
    {g : BitString m → BitString n} (hg : IsLocal d g) (i : Fin n) :
    ∃ a : Fin (2 ^ d + 1),
      (coordMarginal (outputDist g) i true).toReal = (a : ℝ) / (2 : ℝ) ^ d := by
  classical
  let D := depInputs g i
  have hDcard : D.card ≤ d := hg i
  let eval_i : (D → Bool) → Bool := fun a =>
    g (fun j => if h : j ∈ D then a ⟨j, h⟩ else false) i
  let cnt : ℕ := (Finset.univ.filter (fun a : D → Bool => eval_i a = true)).card
  have hcardD : Fintype.card (D → Bool) = 2 ^ D.card := by simp
  have hcnt_le : cnt ≤ 2 ^ D.card := by
    calc
      cnt ≤ Fintype.card (D → Bool) := Finset.card_le_univ _
      _ = 2 ^ D.card := hcardD
  let a : ℕ := cnt * 2 ^ (d - D.card)
  have ha_le : a ≤ 2 ^ d := by
    calc
      a ≤ 2 ^ D.card * 2 ^ (d - D.card) := Nat.mul_le_mul_right _ hcnt_le
      _ = 2 ^ d := by rw [← pow_add, Nat.add_sub_of_le hDcard]
  refine ⟨⟨a, Nat.lt_succ_of_le ha_le⟩, ?_⟩
  have heq : ∀ x : BitString m, g x i = eval_i (fun j => x j.1) := fun x =>
    eq_of_eq_on_depInputs g (fun j hj => by simp [D, hj])
  have hcm : coordMarginal (outputDist g) i true =
      (cnt : ℝ≥0∞) * ((Fintype.card (D → Bool) : ℝ≥0∞))⁻¹ := by
    rw [coordMarginal_outputDist, _root_.PMF.map_apply, tsum_fintype]
    let e_i : BitString m ≃ (D → Bool) × ({j : Fin m // j ∉ D} → Bool) :=
      { toFun := fun x => (fun j => x j.1, fun j => x j.1)
        invFun := fun p j => if h : j ∈ D then p.1 ⟨j, h⟩ else p.2 ⟨j, h⟩
        left_inv := fun x => by ext j; by_cases h : j ∈ D <;> simp [h]
        right_inv := fun ⟨p₁, p₂⟩ => by ext j <;> simp [j.2] }
    have hsum : (∑ x : BitString m,
          @ite ℝ≥0∞ (true = g x i) (Classical.propDecidable _)
            (uniformOfFintype (BitString m) x) 0) =
        ∑ p : (D → Bool) × ({j : Fin m // j ∉ D} → Bool),
          if true = eval_i p.1 then ((Fintype.card (BitString m) : ℝ≥0∞))⁻¹ else 0 := by
      refine Fintype.sum_equiv e_i _ _ (fun x => ?_)
      simp only [e_i, Equiv.coe_fn_mk, uniformOfFintype_apply, heq x]
    rw [hsum, Fintype.sum_prod_type]
    have hcard_prod : Fintype.card (BitString m) =
        Fintype.card (D → Bool) * Fintype.card ({j : Fin m // j ∉ D} → Bool) := by
      rw [Fintype.card_congr e_i, Fintype.card_prod]
    have hinner : ∀ p₁ : D → Bool,
        (∑ _p₂ : {j : Fin m // j ∉ D} → Bool,
          if true = eval_i p₁ then ((Fintype.card (BitString m) : ℝ≥0∞))⁻¹ else 0) =
        if eval_i p₁ = true then ((Fintype.card (D → Bool) : ℝ≥0∞))⁻¹ else 0 := by
      intro p₁
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      by_cases h : eval_i p₁ = true
      · simp only [h, ↓reduceIte, hcard_prod, Nat.cast_mul,
          ENNReal.mul_inv (Or.inl (by exact_mod_cast (Fintype.card_pos (α := D → Bool)).ne'))
            (Or.inl (ENNReal.natCast_ne_top _))]
        have hne0 : (Fintype.card ({j : Fin m // j ∉ D} → Bool) : ℝ≥0∞) ≠ 0 := by
          exact_mod_cast (Fintype.card_pos (α := {j : Fin m // j ∉ D} → Bool)).ne'
        have htop : (Fintype.card ({j : Fin m // j ∉ D} → Bool) : ℝ≥0∞) ≠ ⊤ :=
          ENNReal.natCast_ne_top _
        rw [mul_comm ((Fintype.card (D → Bool) : ℝ≥0∞)⁻¹), ← mul_assoc,
          ENNReal.mul_inv_cancel hne0 htop, one_mul]
      · simp [h]
    simp_rw [hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rfl
  rw [hcm, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]
  have hcardD : Fintype.card (D → Bool) = 2 ^ D.card := by simp
  rw [hcardD, Nat.cast_pow, Nat.cast_ofNat]
  simp only [a, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hpow : (2 : ℝ) ^ d = (2 : ℝ) ^ D.card * (2 : ℝ) ^ (d - D.card) := by
    rw [← pow_add, Nat.add_sub_of_le hDcard]
  rw [hpow]
  field_simp

end

end Papers.arxiv_2511_14127
