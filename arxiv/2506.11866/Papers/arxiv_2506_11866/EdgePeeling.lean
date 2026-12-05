module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Grzesik, Marek Skrzypczyk,
   "Antidirected paths in oriented graphs", arXiv:2506.11866, https://arxiv.org/abs/2506.11866.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_11866.PseudoSemidegree

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stein–Zárate-Guerén Edge-Peeling Lemma

This module formalizes the Stein–Zárate-Guerén edge-peeling lemma under standard Lean axioms:
every finite digraph `G` on `n` vertices with strictly more than `c * n` arcs (`c ≥ 0`) contains
a nonempty spanning subdigraph `H ≤ G` satisfying `c / 2 < Digraph.minPseudoSemidegree H`.

## Main declarations

- `Papers.arxiv_2506_11866.exists_le_minPseudoSemidegree_gt_of_arcCount_gt`

## Source correspondence

- `new_main.tex`:
  - Section 1 (lines 98–99): `exists_le_minPseudoSemidegree_gt_of_arcCount_gt`.

## Formalization Notes

None.
-/

public section

open Finset Function Digraph

namespace Papers.arxiv_2506_11866

section EdgePeeling

/-- Deleting all outgoing arcs at a vertex `v` from `H` yields a spanning subdigraph `H' ≤ H`
whose out-degree at `v` becomes `0`, whose out-degrees elsewhere do not increase, and whose total
arc count decreases by `H.outDegree v`. -/
private def eraseOutVert {V : Type*} (H : Digraph V) (v : V) : Digraph V where
  Adj x y := H.Adj x y ∧ x ≠ v

private theorem eraseOutVert_le {V : Type*} (H : Digraph V) (v : V) :
    eraseOutVert H v ≤ H := fun _ _ h ↦ h.1

private theorem eraseOutVert_arcCount_add {V : Type*} [Fintype V] (H : Digraph V) (v : V) :
    (eraseOutVert H v).arcCount + H.outDegree v = H.arcCount := by
  classical
  rw [← Digraph.sum_outDegree_eq_arcCount, ← Digraph.sum_outDegree_eq_arcCount]
  have hout_v : (eraseOutVert H v).outDegree v = 0 := by
    rw [Digraph.outDegree_eq_zero_iff]
    intro w hw
    exact hw.2 rfl
  have hout_ne : ∀ u : V, u ≠ v → (eraseOutVert H v).outDegree u = H.outDegree u := by
    intro u hu
    rw [Digraph.outDegree_def, Digraph.outDegree_def]
    congr 1; ext w
    simp [eraseOutVert, hu]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v),
    ← Finset.add_sum_erase Finset.univ (fun u ↦ H.outDegree u) (Finset.mem_univ v), hout_v,
    zero_add, add_comm (H.outDegree v)]
  congr 1
  exact Finset.sum_congr rfl fun u hu ↦ hout_ne u (Finset.mem_erase.mp hu).1

private theorem eraseOutVert_outDegree_eq_zero {V : Type*} [Fintype V] (H : Digraph V) (v : V) :
    (eraseOutVert H v).outDegree v = 0 := by
  rw [Digraph.outDegree_eq_zero_iff]
  intro w hw
  exact hw.2 rfl

private theorem eraseOutVert_outDegree_mono {V : Type*} [Fintype V] (H : Digraph V) (v u : V) :
    (eraseOutVert H v).outDegree u ≤ H.outDegree u :=
  Digraph.outDegree_mono (eraseOutVert_le H v) u

private theorem eraseOutVert_inDegree_mono {V : Type*} [Fintype V] (H : Digraph V) (v u : V) :
    (eraseOutVert H v).inDegree u ≤ H.inDegree u :=
  Digraph.inDegree_mono (eraseOutVert_le H v) u

/-- Deleting all incoming arcs at a vertex `v` from `H`. -/
private def eraseInVert {V : Type*} (H : Digraph V) (v : V) : Digraph V where
  Adj x y := H.Adj x y ∧ y ≠ v

private theorem eraseInVert_le {V : Type*} (H : Digraph V) (v : V) :
    eraseInVert H v ≤ H := fun _ _ h ↦ h.1

private theorem eraseInVert_reverse {V : Type*} (H : Digraph V) (v : V) :
    (eraseInVert H v).reverse = eraseOutVert H.reverse v := rfl

private theorem eraseInVert_arcCount_add {V : Type*} [Fintype V] (H : Digraph V) (v : V) :
    (eraseInVert H v).arcCount + H.inDegree v = H.arcCount := by
  have h := eraseOutVert_arcCount_add H.reverse v
  rw [← eraseInVert_reverse, Digraph.arcCount_reverse, Digraph.outDegree_reverse,
    Digraph.arcCount_reverse] at h
  exact h

/-- Strong-induction helper for the Stein–Zárate-Guerén edge-peeling lemma using the invariant
`(c / 2) * (#{v | 0 < H.outDegree v} + #{v | 0 < H.inDegree v}) < H.arcCount`. -/
private theorem exists_le_minPseudoSemidegree_gt_aux {V : Type*} [Fintype V] {c : ℝ}
    (hc : 0 ≤ c) :
    ∀ (m : ℕ) (H : Digraph V), H.arcCount = m →
      (c / 2) * ((({v : V | 0 < H.outDegree v}.ncard : ℝ)) +
        (({v : V | 0 < H.inDegree v}.ncard : ℝ))) < (H.arcCount : ℝ) →
      ∃ H' ≤ H, H' ≠ ⊥ ∧ c / 2 < (minPseudoSemidegree H' : ℝ) := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro H hm hinv
    have hH_ne : H ≠ ⊥ := by
      rintro rfl
      simp only [Digraph.outDegree_bot, Digraph.inDegree_bot, lt_self_iff_false,
        Set.ofPred_false, Set.ncard_empty, Nat.cast_zero, add_zero, mul_zero,
        Digraph.arcCount_bot] at hinv
    by_cases hgood : c / 2 < (minPseudoSemidegree H : ℝ)
    · exact ⟨H, le_rfl, hH_ne, hgood⟩
    · have hnot : ¬ HasPseudoSemidegreeAtLeast H (⌊c / 2⌋₊ + 1) := by
        intro hps
        have hlt := (real_lt_minPseudoSemidegree_iff (by positivity : 0 ≤ c / 2)).mpr ⟨hH_ne, hps⟩
        exact hgood hlt
      simp only [hasPseudoSemidegreeAtLeast_iff, not_forall, not_and, not_or, not_le] at hnot
      obtain ⟨v, hv⟩ := hnot
      have hbad : (0 < H.outDegree v ∧ (H.outDegree v : ℝ) ≤ c / 2) ∨
          (0 < H.inDegree v ∧ (H.inDegree v : ℝ) ≤ c / 2) := by
        by_cases h1 : H.outDegree v = 0 ∨ ⌊c / 2⌋₊ + 1 ≤ H.outDegree v
        · have h2 := hv h1
          have hin_pos : 0 < H.inDegree v := Nat.pos_of_ne_zero h2.1
          have hin_le : (H.inDegree v : ℝ) ≤ c / 2 := by
            have : H.inDegree v ≤ ⌊c / 2⌋₊ := Nat.lt_succ_iff.mp h2.2
            exact (Nat.cast_le.mpr this).trans (Nat.floor_le (by positivity))
          exact .inr ⟨hin_pos, hin_le⟩
        · push Not at h1
          have hout_pos : 0 < H.outDegree v := Nat.pos_of_ne_zero h1.1
          have hout_le : (H.outDegree v : ℝ) ≤ c / 2 := by
            have : H.outDegree v ≤ ⌊c / 2⌋₊ := Nat.lt_succ_iff.mp h1.2
            exact (Nat.cast_le.mpr this).trans (Nat.floor_le (by positivity))
          exact .inl ⟨hout_pos, hout_le⟩
      rcases hbad with ⟨hout_pos, hout_le⟩ | ⟨hin_pos, hin_le⟩
      · let H₁ := eraseOutVert H v
        have harc_eq := eraseOutVert_arcCount_add H v
        have hm₁ : H₁.arcCount < m := by
          have harc' : H₁.arcCount + H.outDegree v = H.arcCount := harc_eq
          omega
        have hout_sub : {w : V | 0 < H₁.outDegree w} ⊆ {w : V | 0 < H.outDegree w} \ {v} := by
          intro w hw
          refine ⟨lt_of_lt_of_le hw (eraseOutVert_outDegree_mono H v w), ?_⟩
          rintro rfl
          have hw0 : H₁.outDegree w = 0 := eraseOutVert_outDegree_eq_zero H w
          change 0 < H₁.outDegree w at hw
          omega
        have hout_card : {w : V | 0 < H₁.outDegree w}.ncard + 1 ≤
            {w : V | 0 < H.outDegree w}.ncard := by
          have hv_mem : v ∈ {w : V | 0 < H.outDegree w} := hout_pos
          have hle := Set.ncard_le_ncard hout_sub (Set.toFinite _)
          rw [Set.ncard_sdiff_singleton_of_mem hv_mem] at hle
          have hpos : 0 < {w : V | 0 < H.outDegree w}.ncard :=
            (Set.ncard_pos (Set.toFinite _)).mpr ⟨v, hv_mem⟩
          omega
        have hin_card : {w : V | 0 < H₁.inDegree w}.ncard ≤
            {w : V | 0 < H.inDegree w}.ncard :=
          Set.ncard_le_ncard
            (fun w hw ↦ lt_of_lt_of_le hw (eraseOutVert_inDegree_mono H v w))
            (Set.toFinite _)
        have hinv₁ : (c / 2) * (({w : V | 0 < H₁.outDegree w}.ncard : ℝ) +
            ({w : V | 0 < H₁.inDegree w}.ncard : ℝ)) < (H₁.arcCount : ℝ) := by
          have hout_real : ({w : V | 0 < H₁.outDegree w}.ncard : ℝ) + 1 ≤
              ({w : V | 0 < H.outDegree w}.ncard : ℝ) := by exact_mod_cast hout_card
          have hin_real : ({w : V | 0 < H₁.inDegree w}.ncard : ℝ) ≤
              ({w : V | 0 < H.inDegree w}.ncard : ℝ) := by exact_mod_cast hin_card
          have harc_real : (H₁.arcCount : ℝ) + (H.outDegree v : ℝ) = (H.arcCount : ℝ) := by
            exact_mod_cast harc_eq
          have hc2 : 0 ≤ c / 2 := by positivity
          have hmul : (c / 2) * (({w : V | 0 < H₁.outDegree w}.ncard : ℝ) +
              ({w : V | 0 < H₁.inDegree w}.ncard : ℝ) + 1) ≤
              (c / 2) * (({w : V | 0 < H.outDegree w}.ncard : ℝ) +
                ({w : V | 0 < H.inDegree w}.ncard : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith) hc2
          linarith
        obtain ⟨H', hH'le, hH'ne, hH'deg⟩ := ih H₁.arcCount hm₁ H₁ rfl hinv₁
        exact ⟨H', hH'le.trans (eraseOutVert_le H v), hH'ne, hH'deg⟩
      · let H₁ := eraseInVert H v
        have harc_eq := eraseInVert_arcCount_add H v
        have hm₁ : H₁.arcCount < m := by
          have harc' : H₁.arcCount + H.inDegree v = H.arcCount := harc_eq
          omega
        have hin_v0 : H₁.inDegree v = 0 := by
          rw [← Digraph.outDegree_reverse, eraseInVert_reverse, eraseOutVert_outDegree_eq_zero]
        have hin_sub : {w : V | 0 < H₁.inDegree w} ⊆ {w : V | 0 < H.inDegree w} \ {v} := by
          intro w hw
          refine ⟨lt_of_lt_of_le hw (Digraph.inDegree_mono (eraseInVert_le H v) w), ?_⟩
          rintro rfl
          change 0 < H₁.inDegree w at hw
          omega
        have hin_card : {w : V | 0 < H₁.inDegree w}.ncard + 1 ≤
            {w : V | 0 < H.inDegree w}.ncard := by
          have hv_mem : v ∈ {w : V | 0 < H.inDegree w} := hin_pos
          have hle := Set.ncard_le_ncard hin_sub (Set.toFinite _)
          rw [Set.ncard_sdiff_singleton_of_mem hv_mem] at hle
          have hpos : 0 < {w : V | 0 < H.inDegree w}.ncard :=
            (Set.ncard_pos (Set.toFinite _)).mpr ⟨v, hv_mem⟩
          omega
        have hout_card : {w : V | 0 < H₁.outDegree w}.ncard ≤
            {w : V | 0 < H.outDegree w}.ncard :=
          Set.ncard_le_ncard
            (fun w hw ↦ lt_of_lt_of_le hw (Digraph.outDegree_mono (eraseInVert_le H v) w))
            (Set.toFinite _)
        have hinv₁ : (c / 2) * (({w : V | 0 < H₁.outDegree w}.ncard : ℝ) +
            ({w : V | 0 < H₁.inDegree w}.ncard : ℝ)) < (H₁.arcCount : ℝ) := by
          have hout_real : ({w : V | 0 < H₁.outDegree w}.ncard : ℝ) ≤
              ({w : V | 0 < H.outDegree w}.ncard : ℝ) := by exact_mod_cast hout_card
          have hin_real : ({w : V | 0 < H₁.inDegree w}.ncard : ℝ) + 1 ≤
              ({w : V | 0 < H.inDegree w}.ncard : ℝ) := by exact_mod_cast hin_card
          have harc_real : (H₁.arcCount : ℝ) + (H.inDegree v : ℝ) = (H.arcCount : ℝ) := by
            exact_mod_cast harc_eq
          have hc2 : 0 ≤ c / 2 := by positivity
          have hmul : (c / 2) * (({w : V | 0 < H₁.outDegree w}.ncard : ℝ) +
              ({w : V | 0 < H₁.inDegree w}.ncard : ℝ) + 1) ≤
              (c / 2) * (({w : V | 0 < H.outDegree w}.ncard : ℝ) +
                ({w : V | 0 < H.inDegree w}.ncard : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith) hc2
          linarith
        obtain ⟨H', hH'le, hH'ne, hH'deg⟩ := ih H₁.arcCount hm₁ H₁ rfl hinv₁
        exact ⟨H', hH'le.trans (eraseInVert_le H v), hH'ne, hH'deg⟩

/-- **Stein–Zárate-Guerén edge-peeling lemma**: every finite digraph `G` on `n` vertices with
strictly more than `c * n` arcs (`c ≥ 0`) contains a nonempty spanning subdigraph `H ≤ G` with
`minPseudoSemidegree H > c / 2`. -/
theorem exists_le_minPseudoSemidegree_gt_of_arcCount_gt {V : Type*} [Fintype V]
    {G : Digraph V} {c : ℝ} (hc : 0 ≤ c) (harc : c * (Fintype.card V : ℝ) < (G.arcCount : ℝ)) :
    ∃ H ≤ G, H ≠ ⊥ ∧ c / 2 < (minPseudoSemidegree H : ℝ) := by
  have hout_le : ({v : V | 0 < G.outDegree v}.ncard : ℝ) ≤ (Fintype.card V : ℝ) := by
    have h := Set.ncard_le_ncard (Set.subset_univ {v : V | 0 < G.outDegree v}) (Set.toFinite _)
    rw [Set.ncard_univ, Nat.card_eq_fintype_card] at h
    exact_mod_cast h
  have hin_le : ({v : V | 0 < G.inDegree v}.ncard : ℝ) ≤ (Fintype.card V : ℝ) := by
    have h := Set.ncard_le_ncard (Set.subset_univ {v : V | 0 < G.inDegree v}) (Set.toFinite _)
    rw [Set.ncard_univ, Nat.card_eq_fintype_card] at h
    exact_mod_cast h
  have hmul : (c / 2) * (({v : V | 0 < G.outDegree v}.ncard : ℝ) +
      ({v : V | 0 < G.inDegree v}.ncard : ℝ)) ≤ c * (Fintype.card V : ℝ) := by
    calc
      (c / 2) * (({v : V | 0 < G.outDegree v}.ncard : ℝ) +
          ({v : V | 0 < G.inDegree v}.ncard : ℝ))
          ≤ (c / 2) * ((Fintype.card V : ℝ) + (Fintype.card V : ℝ)) :=
            mul_le_mul_of_nonneg_left (add_le_add hout_le hin_le) (by positivity)
      _ = c * (Fintype.card V : ℝ) := by ring
  exact exists_le_minPseudoSemidegree_gt_aux hc G.arcCount G rfl (hmul.trans_lt harc)

end EdgePeeling

end Papers.arxiv_2506_11866
