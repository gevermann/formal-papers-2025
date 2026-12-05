module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emile Anand, "Rankwidth of Graphs with
   Balanced Separations: Expansion for Dense Graphs", arXiv:2511.13528,
   https://arxiv.org/abs/2511.13528. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Papers.arxiv_2511_13528.NeighborhoodVC
public import Papers.arxiv_2511_13528.TreewidthBounds

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Maximal Well-Behaved Separations, Compression, and Lifting (`arXiv:2511.13528`, §4 & Thm 1.1)

Formalizes Section 4 (`\label{sec: proof_approach}`, `main.tex:228–466`) and the unconditional
`r = 1` case of Theorem 1.1 (`\label{thm:main}`, `main.tex:109–112`) of Emile Anand,
*Rankwidth of Graphs with Balanced Separations: Expansion for Dense Graphs* (`arXiv:2511.13528`):

* **Claim 4.1 (`\label{claim:rank-tangle existence}`, `main.tex:242–279`)**:
  `claim_4_1_of_bounded_minBalCutRank` and `claim_4_1_rank_tangle_existence`, proving that any
  rank-tangle `τ` of order `72 * r` (`1 ≤ r`) under low minimum balanced cutrank orients a
  maximal low-cutrank separation `(X, Y)` (`cutrank G X Y < 70 * r`, `X ∈ τ`) that is
  `(3 * |Y|, 1 / 7)`-well-behaved, together with `not_claim_4_1_of_isLiteralRankTangle` showing
  the necessity of Robertson–Seymour's co-singleton exclusion in Definition 2.4.
* **Claim 4.2 (`\label{claim:findingH}`, `main.tex:284–291`)**: `claim_4_2_findingH`,
  representative compression of `X` preserving `cutrank`.
* **Lemma 4.3 (`\label{lemma: splitting Y reduction}`, `main.tex:295–308`)**:
  `lemma_4_3_splitting_Y`, forming `H' = G[Y ∪ X**]` (`2 * |X**| < |Y|`) so every balanced cut
  of `H'` splits `Y` non-trivially.
* **Lemmas 4.4–4.7 (`main.tex:312–399`)**: Frobenius rank inequality (`lemma_4_4_frobenius_rank`),
  $2 \times 2$ block-matrix rank inequality (`lemma_4_5_matrix_block_rank`), two-set cutrank
  partition inequality (`lemma_4_6_cutrank_block_inequality`), and the `71 * r - 2` diagonal-block
  sum bound (`lemma_4_7_second_condition`).
* **Lemma 4.8 (`\label{lemma: x>18y}`, `main.tex:403–415`)**: `lemma_4_8_card_gt_eighteen_mul`,
  proving `18 * |Y| < |X|` (and `18 * |Y| ≤ |X|`) for every `(3 * |Y|, 1 / 7)`-well-behaved
  separation of cutrank `≤ 70 * r` (`1 ≤ r`).
* **Lemma 4.9 (`\label{lemma:cutrank<r implies cutrank<70r}`, `main.tex:420–457`)**:
  `lemma_4_9_lifting_balanced_cuts`, proving that both lifted partitions
  `P₁ = (X ∪ (A' ∩ Y), B' ∩ Y)` and `P₂ = (X ∪ (B' ∩ Y), A' ∩ Y)` have cutrank
  `≤ 71 * r - 2 < 72 * r`.
* **Refutation of the `< 70 * r` lifting threshold (`main.tex:420, 464`) & joint non-vacuity**:
  `not_lifted_cutrank_lt_seventy_mul` constructs a finite simple graph `G` at `r = 2` satisfying
  every hypothesis of `IsRankTangle G (72 * r) τ`,
  `IsWellBehavedSeparation G r (3 * |Y|) (1 / 7) X Y`, Claim 4.2, and Lemma 4.3
  (`cutrank G X Y = 139 < 70 * r`, `cutrank H' A' B' = 1 < r`), for which both lifted partitions
  have `cutrank = 140 = 70 * r` (so neither satisfies `< 70 * r`).
* **Theorem 1.1 at `r = 1` (`main.tex:109–112`)**: `thm_main_r_eq_one` proves Theorem 1.1
  unconditionally for `r = 1` (`1 ≤ graphRankwidth G → ∃ U, 1 ≤ minBalCutRank (G.induce U)`).

All proofs use standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2511_13528

open PaperLib
open _root_.SimpleGraph
open scoped Matrix

section Section4_1_MaximalWellBehaved

variable {V : Type*}

/-- **Source-note counterexample on Claim 4.1 under literal Definition 2.4 (`main.tex:163–165,
242–245`)**: on `(⊥ : SimpleGraph (Fin 4))` at `r = 1`, `τ = {S | 0 ∉ S}` satisfies
`IsLiteralRankTangle G 72 τ` and every induced subgraph has `minBalCutRank = 0 < 1`, yet no
separation `(X, Y)` with `X ∈ τ` is `(3 * |Y|, 1 / 7)`-well-behaved. -/
theorem not_claim_4_1_of_isLiteralRankTangle :
    let G : SimpleGraph (Fin 4) := ⊥
    let τ : Set (Set (Fin 4)) := {S | (0 : Fin 4) ∉ S}
    IsLiteralRankTangle G 72 τ ∧
    (∀ U : Set (Fin 4), minBalCutRank (G.induce U) < 1) ∧
    ¬ ∃ X Y : Set (Fin 4), IsVertexBipartition X Y ∧ cutrank G X Y < 70 ∧ X ∈ τ ∧
      IsWellBehavedSeparation G 1 (3 * (Y.ncard : ℝ)) (1 / 7) X Y := by
  dsimp only
  obtain ⟨_, _, hlit, _, _⟩ := not_le_rankwidth_of_isLiteralRankTangle
  refine ⟨?_, ?_, ?_⟩
  · -- Same literal tangle `{S | 0 ∉ S}` on `⊥ : SimpleGraph (Fin 4)`.
    refine ⟨fun X Y hXY _ ↦ ?_, fun S₁ h₁ S₂ h₂ S₃ h₃ huniv ↦ ?_⟩
    · by_cases h0 : (0 : Fin 4) ∈ X
      · exact Or.inr ⟨fun hn ↦ hn h0, fun h0Y ↦ Set.disjoint_left.mp hXY.1 h0 h0Y⟩
      · exact Or.inl ⟨h0, fun hnY ↦ (hXY.2 ▸ Set.mem_univ (0 : Fin 4)).elim h0 hnY⟩
    · have h0 : (0 : Fin 4) ∈ S₁ ∪ S₂ ∪ S₃ := huniv ▸ Set.mem_univ 0
      rcases h0 with (h0 | h0) | h0 <;> [exact h₁ h0; exact h₂ h0; exact h₃ h0]
  · intro U
    have hle := minBalCutRank_induce_le_rankwidth (⊥ : SimpleGraph (Fin 4)) U
    change minBalCutRank ((⊥ : SimpleGraph (Fin 4)).induce U) ≤
      (⊥ : SimpleGraph (Fin 4)).rankwidth at hle
    rw [SimpleGraph.rankwidth_bot] at hle
    omega
  · rintro ⟨X, Y, hXY, _, hXτ, hwb⟩
    rw [isWellBehavedSeparation_three_mul_one_seventh_iff] at hwb
    have h0Y : (0 : Fin 4) ∈ Y := (hXY.2 ▸ Set.mem_univ 0).resolve_left hXτ
    have hY_ge1 : 1 ≤ Y.ncard := (Set.ncard_pos (Set.toFinite Y)).mpr ⟨0, h0Y⟩
    have hX_le4 : X.ncard ≤ 4 := (Set.ncard_le_card X).trans (by simp)
    have hrk_XY : cutrank (⊥ : SimpleGraph (Fin 4)) X Y ≤ 70 * 1 := by
      rw [cutrank_eq_cutRank_of_bipartition _ hXY]
      have h0 : (⊥ : SimpleGraph (Fin 4)).cutRank X = 0 :=
        SimpleGraph.cutRank_eq_zero_iff.mpr fun _ _ _ _ h ↦ h
      omega
    have h60 := hwb.2 X ∅ (Set.disjoint_empty X) (Set.union_empty X) hrk_XY (by omega)
    change 60 * 1 ≤ PaperLib.SimpleGraph.cutRankPair (⊥ : SimpleGraph (Fin 4)) (X ∪ Y) ∅ at h60
    rw [PaperLib.SimpleGraph.cutRankPair_empty_right] at h60
    omega

/-- Amplification helper for Claim 4.1 (`main.tex:252–276`): iterating `m` steps of balanced
low-rank splitting of `G[Y_i]` against a rank-tangle `τ` of order `72 * r`. -/
private lemma amplify_tangle_side [Finite V] {G : SimpleGraph V} {r : ℕ} {τ : Set (Set V)}
    (hτ : IsRankTangle G (72 * r) τ) :
    ∀ (m : ℕ) {X₀ Y₀ : Set V},
      m ≤ 8 →
      IsVertexBipartition X₀ Y₀ →
      X₀ ∈ τ →
      cutrank G X₀ Y₀ < (60 + (8 - m)) * r →
      (∀ U : Set V, U ⊆ Y₀ → 2 ≤ U.ncard → minBalCutRank (G.induce U) < r) →
      ∃ Xm Ym : Set V,
        IsVertexBipartition Xm Ym ∧
        Xm ∈ τ ∧
        cutrank G Xm Ym < 68 * r ∧
        3 ^ m * Ym.ncard ≤ 2 ^ m * Y₀.ncard := by
  intro m
  induction m with
  | zero =>
    intro X₀ Y₀ _ hXY₀ hX₀ hrk₀ _
    exact ⟨X₀, Y₀, hXY₀, hX₀, by simpa using hrk₀, by simp⟩
  | succ m ih =>
    intro X₀ Y₀ hm_le hXY₀ hX₀ hrk₀ hmbc
    have hY₀_ge2 : 2 ≤ Y₀.ncard := by
      rw [hXY₀.eq_compl_right]
      exact hτ.two_le_compl_ncard hX₀
    have hmbc₀ : minBalCutRank (G.induce Y₀) < r := hmbc Y₀ Set.Subset.rfl hY₀_ge2
    obtain ⟨U₁sub, U₂sub, hbal_sub, hrk_sub⟩ :=
      PaperLib.SimpleGraph.exists_isBalancedBipartition_cutRankPair_eq (G.induce Y₀)
        (by rwa [Nat.card_coe_set_eq])
    let U₁ : Set V := Subtype.val '' U₁sub
    let U₂ : Set V := Subtype.val '' U₂sub
    have hd_U12 : Disjoint U₁ U₂ :=
      Set.disjoint_image_of_injective Subtype.val_injective hbal_sub.1
    have hun_U12 : U₁ ∪ U₂ = Y₀ := by
      ext v
      simp only [U₁, U₂, Set.mem_union, Set.mem_image, Subtype.exists]
      refine ⟨?_, fun hvY₀ ↦ ?_⟩
      · rintro (⟨x, hx, _, rfl⟩ | ⟨x, hx, _, rfl⟩) <;> exact hx
      · rcases (hbal_sub.2.1 ▸ Set.mem_univ (⟨v, hvY₀⟩ : Y₀)) with h1 | h2
        · exact Or.inl ⟨v, hvY₀, h1, rfl⟩
        · exact Or.inr ⟨v, hvY₀, h2, rfl⟩
    have hU₁_bal : 3 * U₁.ncard ≤ 2 * Y₀.ncard := by
      rw [Set.ncard_image_of_injective _ Subtype.val_injective]
      simpa [Nat.card_coe_set_eq] using hbal_sub.2.2.1
    have hU₂_bal : 3 * U₂.ncard ≤ 2 * Y₀.ncard := by
      rw [Set.ncard_image_of_injective _ Subtype.val_injective]
      simpa [Nat.card_coe_set_eq] using hbal_sub.2.2.2
    have hrk_U12 : cutrank G U₁ U₂ < r := by
      have heq := PaperLib.SimpleGraph.cutRankPair_induce_eq G Y₀ U₁sub U₂sub
      change PaperLib.SimpleGraph.cutRankPair G U₁ U₂ < r
      change PaperLib.SimpleGraph.minBalancedCutRank (G.induce Y₀) < r at hmbc₀
      rw [← heq, hrk_sub]
      exact hmbc₀
    have hb₁ : IsVertexBipartition (X₀ ∪ U₁) U₂ := by
      refine ⟨(hXY₀.1.mono_right (hun_U12 ▸ Set.subset_union_right)).union_left hd_U12, ?_⟩
      rw [Set.union_assoc, hun_U12, hXY₀.2]
    have hb₂ : IsVertexBipartition (X₀ ∪ U₂) U₁ := by
      refine ⟨(hXY₀.1.mono_right (hun_U12 ▸ Set.subset_union_left)).union_left hd_U12.symm, ?_⟩
      rw [Set.union_assoc, Set.union_comm U₂ U₁, hun_U12, hXY₀.2]
    have hrk₁ : cutrank G (X₀ ∪ U₁) U₂ < (60 + (8 - m)) * r := by
      have h1 := PaperLib.SimpleGraph.cutRankPair_union_left_le G X₀ U₁ U₂
      have h2 := PaperLib.SimpleGraph.cutRankPair_mono G (Set.Subset.rfl : X₀ ⊆ X₀)
        (show U₂ ⊆ Y₀ from hun_U12 ▸ Set.subset_union_right)
      change PaperLib.SimpleGraph.cutRankPair G X₀ Y₀ < (60 + (8 - (m + 1))) * r at hrk₀
      change PaperLib.SimpleGraph.cutRankPair G U₁ U₂ < r at hrk_U12
      change PaperLib.SimpleGraph.cutRankPair G (X₀ ∪ U₁) U₂ < (60 + (8 - m)) * r
      have hstep : 60 + (8 - (m + 1)) + 1 = 60 + (8 - m) := by omega
      have hmul : (60 + (8 - (m + 1))) * r + r = (60 + (8 - m)) * r := by
        calc (60 + (8 - (m + 1))) * r + r = (60 + (8 - (m + 1)) + 1) * r := by ring
          _ = (60 + (8 - m)) * r := by rw [hstep]
      omega
    have hrk₂ : cutrank G (X₀ ∪ U₂) U₁ < (60 + (8 - m)) * r := by
      have h1 := PaperLib.SimpleGraph.cutRankPair_union_left_le G X₀ U₂ U₁
      have h2 := PaperLib.SimpleGraph.cutRankPair_mono G (Set.Subset.rfl : X₀ ⊆ X₀)
        (show U₁ ⊆ Y₀ from hun_U12 ▸ Set.subset_union_left)
      have hsym := PaperLib.SimpleGraph.cutRankPair_symm G U₂ U₁
      change PaperLib.SimpleGraph.cutRankPair G X₀ Y₀ < (60 + (8 - (m + 1))) * r at hrk₀
      change PaperLib.SimpleGraph.cutRankPair G U₁ U₂ < r at hrk_U12
      change PaperLib.SimpleGraph.cutRankPair G (X₀ ∪ U₂) U₁ < (60 + (8 - m)) * r
      have hstep : 60 + (8 - (m + 1)) + 1 = 60 + (8 - m) := by omega
      have hmul : (60 + (8 - (m + 1))) * r + r = (60 + (8 - m)) * r := by
        calc (60 + (8 - (m + 1))) * r + r = (60 + (8 - (m + 1)) + 1) * r := by ring
          _ = (60 + (8 - m)) * r := by rw [hstep]
      omega
    have h72 : (60 + (8 - m)) * r ≤ 72 * r := Nat.mul_le_mul_right r (by omega)
    have horient : X₀ ∪ U₁ ∈ τ ∨ X₀ ∪ U₂ ∈ τ := by
      rcases hτ.2.1 _ _ hb₁ (hrk₁.trans_le h72) with ⟨h1, _⟩ | ⟨_, hU₂_in⟩
      · exact Or.inl h1
      · rcases hτ.2.1 _ _ hb₂ (hrk₂.trans_le h72) with ⟨h2, _⟩ | ⟨_, hU₁_in⟩
        · exact Or.inr h2
        · exfalso
          have huniv : X₀ ∪ U₁ ∪ U₂ = Set.univ := by rw [Set.union_assoc, hun_U12, hXY₀.2]
          exact hτ.2.2.1 X₀ hX₀ U₁ hU₁_in U₂ hU₂_in huniv
    rcases horient with h1_in | h2_in
    · obtain ⟨Xm, Ym, hbm, hXm, hrkm, hcardm⟩ :=
        ih (by omega) hb₁ h1_in hrk₁
          (fun U hU ↦ hmbc U (hU.trans (hun_U12 ▸ Set.subset_union_right)))
      refine ⟨Xm, Ym, hbm, hXm, hrkm, ?_⟩
      calc 3 ^ (m + 1) * Ym.ncard = 3 * (3 ^ m * Ym.ncard) := by ring
        _ ≤ 3 * (2 ^ m * U₂.ncard) := Nat.mul_le_mul_left 3 hcardm
        _ = 2 ^ m * (3 * U₂.ncard) := by ring
        _ ≤ 2 ^ m * (2 * Y₀.ncard) := Nat.mul_le_mul_left _ hU₂_bal
        _ = 2 ^ (m + 1) * Y₀.ncard := by ring
    · obtain ⟨Xm, Ym, hbm, hXm, hrkm, hcardm⟩ :=
        ih (by omega) hb₂ h2_in hrk₂
          (fun U hU ↦ hmbc U (hU.trans (hun_U12 ▸ Set.subset_union_left)))
      refine ⟨Xm, Ym, hbm, hXm, hrkm, ?_⟩
      calc 3 ^ (m + 1) * Ym.ncard = 3 * (3 ^ m * Ym.ncard) := by ring
        _ ≤ 3 * (2 ^ m * U₁.ncard) := Nat.mul_le_mul_left 3 hcardm
        _ = 2 ^ m * (3 * U₁.ncard) := by ring
        _ ≤ 2 ^ m * (2 * Y₀.ncard) := Nat.mul_le_mul_left _ hU₁_bal
        _ = 2 ^ (m + 1) * Y₀.ncard := by ring

/-- **Claim 4.1 (bounded-scale form)**: if `1 ≤ r`, `τ` is a rank-tangle of order `72 * r` on `G`,
and at a maximal-`|X|` (and subject to that, minimal-`cutrank`) element `X ∈ τ` with
`cutrank G X Xᶜ < 70 * r`, every subset `U` of size `2 ≤ U.ncard ≤ 19 * Xᶜ.ncard` has
`minBalCutRank (G.induce U) < r`, then `(X, Xᶜ)` is `(3 * |Xᶜ|, 1 / 7)`-well-behaved. -/
theorem claim_4_1_of_bounded_minBalCutRank [Finite V] {G : SimpleGraph V} {r : ℕ}
    {τ : Set (Set V)} (hr : 1 ≤ r) (hτ : IsRankTangle G (72 * r) τ)
    (hmbc : ∀ U : Set V, 2 ≤ U.ncard →
      (∀ S ∈ τ, G.cutRank S < 70 * r → U.ncard ≤ 19 * (Sᶜ : Set V).ncard) →
      minBalCutRank (G.induce U) < r) :
    ∃ X Y : Set V,
      IsVertexBipartition X Y ∧
      cutrank G X Y < 70 * r ∧
      X ∈ τ ∧
      IsWellBehavedSeparation G r (3 * (Y.ncard : ℝ)) (1 / 7) X Y ∧
      (∀ X' Y' : Set V, IsVertexBipartition X' Y' → cutrank G X' Y' < 70 * r → X' ∈ τ →
        X'.ncard ≤ X.ncard ∧ (X'.ncard = X.ncard → cutrank G X Y ≤ cutrank G X' Y')) := by
  classical
  have hemp_in : (∅ : Set V) ∈ τ := hτ.empty_mem (by omega)
  let Cand : Set (Set V) := {S : Set V | S ∈ τ ∧ G.cutRank S < 70 * r}
  have hCand_ne : Cand.Nonempty := ⟨∅, hemp_in, by simp; omega⟩
  have hCand_fin : Cand.Finite := Set.toFinite Cand
  let maxCard : ℕ := sSup (Set.ncard '' Cand)
  have hmax_mem : maxCard ∈ Set.ncard '' Cand :=
    Set.Nonempty.csSup_mem (hCand_ne.image _) (hCand_fin.image _)
  obtain ⟨X₁, hX₁_cand, hX₁_card⟩ := hmax_mem
  let P_rk : ℕ → Prop := fun k ↦ ∃ S ∈ Cand, S.ncard = maxCard ∧ G.cutRank S = k
  obtain ⟨X, hX_cand, hX_card, hX_rk⟩ :=
    Nat.sInf_mem (s := {k : ℕ | P_rk k}) ⟨G.cutRank X₁, X₁, hX₁_cand, hX₁_card, rfl⟩
  let Y : Set V := Xᶜ
  have hXY : IsVertexBipartition X Y := ⟨disjoint_compl_right, Set.union_compl_self X⟩
  have hrk_XY : cutrank G X Y < 70 * r := by
    rw [cutrank_eq_cutRank_of_bipartition G hXY]
    exact hX_cand.2
  have hmax_prop : ∀ X' Y' : Set V, IsVertexBipartition X' Y' →
      cutrank G X' Y' < 70 * r → X' ∈ τ →
      X'.ncard ≤ X.ncard ∧ (X'.ncard = X.ncard → cutrank G X Y ≤ cutrank G X' Y') := by
    intro X' Y' hX'Y' hrk' hX'τ
    rw [cutrank_eq_cutRank_of_bipartition G hX'Y'] at hrk' ⊢
    rw [cutrank_eq_cutRank_of_bipartition G hXY]
    have hX'_cand : X' ∈ Cand := ⟨hX'τ, hrk'⟩
    have hle_max : X'.ncard ≤ maxCard :=
      le_csSup (hCand_fin.image Set.ncard).bddAbove ⟨X', hX'_cand, rfl⟩
    refine ⟨hX_card ▸ hle_max, fun heq_card ↦ ?_⟩
    rw [hX_rk]
    exact Nat.sInf_le ⟨X', hX'_cand, hX_card ▸ heq_card, rfl⟩
  refine ⟨X, Y, hXY, hrk_XY, hX_cand.1, ?_, hmax_prop⟩
  rw [isWellBehavedSeparation_three_mul_one_seventh_iff]
  refine ⟨hXY, fun A B hdAB hunAB _ hA_le ↦ ?_⟩
  by_contra hlt60
  push Not at hlt60
  have hd_B_AY : Disjoint B (A ∪ Y) :=
    hdAB.symm.union_right (hXY.1.mono_left (hunAB ▸ Set.subset_union_right))
  have hun_B_AY : B ∪ (A ∪ Y) = Set.univ := by
    rw [← Set.union_assoc, Set.union_comm B A, hunAB, hXY.2]
  have hb_B : IsVertexBipartition B (A ∪ Y) := ⟨hd_B_AY, hun_B_AY⟩
  have hrk_B : cutrank G B (A ∪ Y) < 60 * r := by
    change PaperLib.SimpleGraph.cutRankPair G (A ∪ Y) B < 60 * r at hlt60
    change PaperLib.SimpleGraph.cutRankPair G B (A ∪ Y) < 60 * r
    rwa [PaperLib.SimpleGraph.cutRankPair_symm]
  have hB_in : B ∈ τ := by
    rcases hτ.2.1 B (A ∪ Y) hb_B (hrk_B.trans_le (by omega)) with ⟨hB, _⟩ | ⟨_, hAY⟩
    · exact hB
    · exfalso
      have huniv : X ∪ (A ∪ Y) ∪ X = Set.univ := by
        have hA_sub : A ⊆ X := hunAB ▸ Set.subset_union_left
        ext v
        have hv : v ∈ X ∪ Y := hXY.2 ▸ Set.mem_univ v
        simp only [Set.mem_union, Set.mem_univ, iff_true]
        rcases hv with hvX | hvY
        · exact Or.inl (Or.inl hvX)
        · exact Or.inl (Or.inr (Or.inr hvY))
      exact hτ.2.2.1 X hX_cand.1 (A ∪ Y) hAY X hX_cand.1 huniv
  have hAY_card : (A ∪ Y).ncard = A.ncard + Y.ncard :=
    Set.ncard_union_eq (hXY.1.mono_left (hunAB ▸ Set.subset_union_left))
      (Set.toFinite _) (Set.toFinite _)
  have hmbc_sub : ∀ U : Set V, U ⊆ A ∪ Y → 2 ≤ U.ncard → minBalCutRank (G.induce U) < r := by
    intro U hU hU2
    refine hmbc U hU2 fun S hSτ hSrk ↦ ?_
    have hS_le_X : S.ncard ≤ X.ncard := (hmax_prop S Sᶜ
      ⟨disjoint_compl_right, Set.union_compl_self S⟩
      (by rwa [cutrank_eq_cutRank_of_bipartition G ⟨disjoint_compl_right, Set.union_compl_self S⟩])
      hSτ).1
    have hsum_X := hXY.ncard_add_ncard
    have hsum_S := Set.ncard_add_ncard_compl S
    have hY_le_Sc : Y.ncard ≤ (Sᶜ : Set V).ncard := by omega
    have hU_le : U.ncard ≤ (A ∪ Y).ncard := Set.ncard_le_ncard hU (Set.toFinite _)
    omega
  obtain ⟨X₈, Y₈, hb₈, hX₈_in, hrk₈, hcard₈⟩ :=
    amplify_tangle_side hτ 8 (by omega) hb_B hB_in (by simpa using hrk_B) hmbc_sub
  have hY_ge2 : 2 ≤ Y.ncard := hτ.two_le_compl_ncard hX_cand.1
  have h6561 : (3 ^ 8 : ℕ) = 6561 := by norm_num
  have h256 : (2 ^ 8 : ℕ) = 256 := by norm_num
  rw [h6561, h256, hAY_card] at hcard₈
  have hY₈_lt : Y₈.ncard < Y.ncard := by omega
  have hsum₈ := hb₈.ncard_add_ncard
  have hsum_XY := hXY.ncard_add_ncard
  have hX₈_gt : X.ncard < X₈.ncard := by omega
  have hX₈_le := (hmax_prop X₈ Y₈ hb₈ (hrk₈.trans_le (by omega)) hX₈_in).1
  omega

/-- **Claim 4.1 (`\label{claim:rank-tangle existence}`, `main.tex:242–279`)**: Under `1 ≤ r`,
a rank-tangle `τ` of order `72 * r`, and `minBalCutRank (G.induce U) < r` on every induced
subgraph of size at least `2`, there exists a separation `(X, Y)` with `cutrank G X Y < 70 * r`,
`X ∈ τ`, and `IsWellBehavedSeparation G r (3 * |Y|) (1 / 7) X Y`, maximizing `|X|` (and subject
to this, minimizing `cutrank G X Y`). -/
theorem claim_4_1_rank_tangle_existence [Finite V] {G : SimpleGraph V} {r : ℕ}
    {τ : Set (Set V)} (hr : 1 ≤ r) (hτ : IsRankTangle G (72 * r) τ)
    (hmbc : ∀ U : Set V, 2 ≤ U.ncard → minBalCutRank (G.induce U) < r) :
    ∃ X Y : Set V,
      IsVertexBipartition X Y ∧
      cutrank G X Y < 70 * r ∧
      X ∈ τ ∧
      IsWellBehavedSeparation G r (3 * (Y.ncard : ℝ)) (1 / 7) X Y ∧
      (∀ X' Y' : Set V, IsVertexBipartition X' Y' → cutrank G X' Y' < 70 * r → X' ∈ τ →
        X'.ncard ≤ X.ncard ∧ (X'.ncard = X.ncard → cutrank G X Y ≤ cutrank G X' Y')) :=
  claim_4_1_of_bounded_minBalCutRank hr hτ fun U hU2 _ ↦ hmbc U hU2

end Section4_1_MaximalWellBehaved

/-! ### Section 4.2: Representative Compression, Splitting `Y`, and Block-Matrix Inequalities -/

section Section4_2_CompressionAndBlocks

variable {V : Type*}

/-- **Claim 4.2 (`\label{claim:findingH}`, `main.tex:284–291`)**: For any vertex bipartition
`(X, Y)` of `G`, there exists a vertex subset `VH = Xstar ∪ Y` obtained by deleting `X \ Xstar`
from `X` (`X ∩ VH = Xstar`) such that every `v ∈ X` shares its `Y`-neighborhood with some
`v' ∈ Xstar`, `Xstar.ncard ≤ 2 ^ cutrank G X Y`, and `cutrank G Xstar Y = cutrank G X Y`. -/
theorem claim_4_2_findingH [Finite V] (G : SimpleGraph V) {X Y : Set V}
    (hXY : IsVertexBipartition X Y) :
    ∃ (Xstar VH : Set V),
      Xstar ⊆ X ∧
      VH = Xstar ∪ Y ∧
      X ∩ VH = Xstar ∧
      Xstar.ncard ≤ 2 ^ cutrank G X Y ∧
      (∀ v ∈ X, ∃ v' ∈ Xstar, G.neighborSet v ∩ Y = G.neighborSet v' ∩ Y) ∧
      cutrank G Xstar Y = cutrank G X Y := by
  obtain ⟨Xstar, hsub, hcard, hrep, hrk⟩ :=
    PaperLib.SimpleGraph.exists_subset_forall_neighborSet_inter_eq G X Y
  refine ⟨Xstar, Xstar ∪ Y, hsub, rfl, ?_, hcard, hrep, hrk⟩
  ext v
  simp only [Set.mem_inter_iff, Set.mem_union]
  refine ⟨fun ⟨hvX, hv⟩ ↦ hv.resolve_right fun hvY ↦ Set.disjoint_left.mp hXY.1 hvX hvY,
    fun hv ↦ ⟨hsub hv, Or.inl hv⟩⟩

/-- **Lemma 4.3 (`\label{lemma: splitting Y reduction}`, `main.tex:295–308`)**: Given
`IsVertexBipartition X Y` with `cutrank G X Y < 70 * r`, representative subset `Xstar ⊆ X` with
`cutrank G Xstar Y = cutrank G X Y`, and any subset `Xstar2 ⊆ Xstar` satisfying
`2 * Xstar2.ncard < Y.ncard`, `2 ≤ (Y ∪ Xstar2).ncard`, and
`minBalCutRank (G.induce (Y ∪ Xstar2)) < r`, the induced subgraph `H' = G.induce (Y ∪ Xstar2)`
admits a balanced partition `(A', B')` that splits `Y` (`A' ∩ Y ≠ ∅` and `B' ∩ Y ≠ ∅`), has
`cutrank H' A' B' < r`, and satisfies
`cutrank G Xstar2 Y ≤ cutrank G Xstar Y = cutrank G X Y < 70 * r`. -/
theorem lemma_4_3_splitting_Y [Finite V] {G : SimpleGraph V} {r : ℕ} {X Y Xstar Xstar2 : Set V}
    (hXY : IsVertexBipartition X Y) (hrk_XY : cutrank G X Y < 70 * r)
    (hXstar : Xstar ⊆ X) (hrk_star : cutrank G Xstar Y = cutrank G X Y)
    (hXstar2 : Xstar2 ⊆ Xstar) (hcard_lt : 2 * Xstar2.ncard < Y.ncard)
    (hcard_ge2 : 2 ≤ (Y ∪ Xstar2).ncard)
    (hmbc : minBalCutRank (G.induce (Y ∪ Xstar2)) < r) :
    let UH' : Set V := Y ∪ Xstar2
    let H' := G.induce UH'
    ∃ A' B' : Set UH',
      IsBalancedPartition A' B' ∧
      ((Subtype.val '' A') ∩ Y).Nonempty ∧
      ((Subtype.val '' B') ∩ Y).Nonempty ∧
      cutrank H' A' B' < r ∧
      UH' ∩ Xstar = Xstar2 ∧
      cutrank G Xstar2 Y ≤ cutrank G Xstar Y ∧
      cutrank G Xstar Y = cutrank G X Y ∧
      cutrank G X Y < 70 * r := by
  intro UH' H'
  obtain ⟨A', B', hbal, hrk_eq⟩ :=
    PaperLib.SimpleGraph.exists_isBalancedBipartition_cutRankPair_eq H'
      (by rwa [Nat.card_coe_set_eq])
  have hd_YX2 : Disjoint Y Xstar2 :=
    hXY.1.symm.mono_right (hXstar2.trans hXstar)
  have hUH'_card : UH'.ncard = Y.ncard + Xstar2.ncard :=
    Set.ncard_union_eq hd_YX2 (Set.toFinite _) (Set.toFinite _)
  have hsplit : ∀ {Side Other : Set UH'},
      Disjoint Side Other → Side ∪ Other = Set.univ →
      3 * Other.ncard ≤ 2 * Nat.card UH' →
      ((Subtype.val '' Side) ∩ Y).Nonempty := by
    intro Side Other hdS huS hOther_le
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hY_sub : Y ⊆ Subtype.val '' Other := by
      intro y hy
      have hy_U : (⟨y, Or.inl hy⟩ : UH') ∈ Side ∪ Other := huS ▸ Set.mem_univ _
      rcases hy_U with hS | hO
      · exfalso
        have hmem : y ∈ (Subtype.val '' Side) ∩ Y := ⟨⟨⟨y, Or.inl hy⟩, hS, rfl⟩, hy⟩
        rw [hemp] at hmem
        exact hmem
      · exact ⟨⟨y, Or.inl hy⟩, hO, rfl⟩
    have hY_le_Other : Y.ncard ≤ Other.ncard := by
      rw [← Set.ncard_image_of_injective Other Subtype.val_injective]
      exact Set.ncard_le_ncard hY_sub (Set.toFinite _)
    rw [Nat.card_coe_set_eq, hUH'_card] at hOther_le
    omega
  have hinter_Xstar : UH' ∩ Xstar = Xstar2 := by
    ext v
    simp only [UH', Set.mem_inter_iff, Set.mem_union]
    refine ⟨fun ⟨hvU, hvXs⟩ ↦ hvU.resolve_left fun hvY ↦
      Set.disjoint_left.mp hXY.1 (hXstar hvXs) hvY,
      fun hvX2 ↦ ⟨Or.inr hvX2, hXstar2 hvX2⟩⟩
  refine ⟨A', B', hbal,
    hsplit hbal.1 hbal.2.1 hbal.2.2.2,
    hsplit hbal.1.symm (Set.union_comm A' B' ▸ hbal.2.1) hbal.2.2.1,
    hrk_eq.trans_lt hmbc, hinter_Xstar,
    PaperLib.SimpleGraph.cutRankPair_mono G hXstar2 Set.Subset.rfl,
    hrk_star, hrk_XY⟩

/-- **Lemma 4.4 (`\label{lemma: matrix block inequality}`, `main.tex:312–314`)**: Frobenius's rank
inequality `(U * V).rank + (V * W).rank ≤ V.rank + (U * V * W).rank` over any field `K`. -/
theorem lemma_4_4_frobenius_rank {K l m n p : Type*} [Field K] [Fintype m] [Fintype n]
    [Fintype p] (U : Matrix l m K) (V : Matrix m n K) (W : Matrix n p K) :
    (U * V).rank + (V * W).rank ≤ V.rank + (U * V * W).rank :=
  _root_.Matrix.rank_mul_add_rank_mul_le U V W

/-- **Lemma 4.5 (`\label{lemma: matrix block rank inequality}`, `main.tex:316–322`)**: For any
$2 \times 2$ block matrix `M = Matrix.fromBlocks A B C D` over `ZMod 2`,
`A.rank + D.rank ≤ (Matrix.fromBlocks A B C D).rank + B.rank`. -/
theorem lemma_4_5_matrix_block_rank {m₁ m₂ n₁ n₂ : Type*} [Finite m₁] [Finite m₂]
    [Fintype n₁] [Fintype n₂]
    (A : Matrix m₁ n₁ (ZMod 2)) (B : Matrix m₁ n₂ (ZMod 2))
    (C : Matrix m₂ n₁ (ZMod 2)) (D : Matrix m₂ n₂ (ZMod 2)) :
    A.rank + D.rank ≤ (Matrix.fromBlocks A B C D).rank + B.rank :=
  PaperLib.Matrix.rank_add_rank_le_rank_fromBlocks_add A B C D

/-- **Lemma 4.6 (`\label{helper lemma}`, `main.tex:355–368`)**: For disjoint `A, B : Set V`
covering `X` and `Y`,
`cutrank G (A ∩ X) (A ∩ Y) + cutrank G (B ∩ X) (B ∩ Y) ≤ cutrank G X Y + cutrank G A B`
(and hence `cutrank G (A ∩ X) (A ∩ Y) + cutrank G (B ∩ X) (B ∩ Y) - cutrank G A B ≤
cutrank G X Y`). -/
theorem lemma_4_6_cutrank_block_inequality [Finite V] (G : SimpleGraph V) {X Y A B : Set V}
    (hdisj : Disjoint A B) (hX : X ⊆ A ∪ B) (hY : Y ⊆ A ∪ B) :
    cutrank G (A ∩ X) (A ∩ Y) + cutrank G (B ∩ X) (B ∩ Y) ≤
      cutrank G X Y + cutrank G A B ∧
    cutrank G (A ∩ X) (A ∩ Y) + cutrank G (B ∩ X) (B ∩ Y) - cutrank G A B ≤
      cutrank G X Y := by
  have h := PaperLib.SimpleGraph.cutRankPair_inter_add_le G hdisj hX hY
  change cutrank G (A ∩ X) (A ∩ Y) + cutrank G (B ∩ X) (B ∩ Y) ≤
    cutrank G X Y + cutrank G A B at h
  exact ⟨h, by omega⟩

/-- **Lemma 4.7 (`\label{lemma: second_condition}`, `main.tex:370–399`)**: For `1 ≤ r`,
`Xstar2 ⊆ X` with `cutrank G X Y < 70 * r`, `UH' = Y ∪ Xstar2`, `H' = G.induce UH'`, and any
balanced partition `(A', B')` of `H'` with `cutrank H' A' B' < r`,
`cutrank G (AV ∩ Xstar2) (AV ∩ Y) + cutrank G (BV ∩ Xstar2) (BV ∩ Y) ≤ 71 * r - 2`,
where `AV = Subtype.val '' A'` and `BV = Subtype.val '' B'`. -/
theorem lemma_4_7_second_condition [Finite V] {G : SimpleGraph V} {r : ℕ}
    {X Y Xstar2 : Set V} (hr : 1 ≤ r) (hXstar2 : Xstar2 ⊆ X) (hrk_XY : cutrank G X Y < 70 * r)
    {A' B' : Set ↥(Y ∪ Xstar2)} (hbal : IsBalancedPartition A' B')
    (hrk_AB : cutrank (G.induce (Y ∪ Xstar2)) A' B' < r) :
    let AV : Set V := Subtype.val '' A'
    let BV : Set V := Subtype.val '' B'
    cutrank G (AV ∩ Xstar2) (AV ∩ Y) + cutrank G (BV ∩ Xstar2) (BV ∩ Y) ≤ 71 * r - 2 := by
  intro AV BV
  have hd_AB : Disjoint AV BV :=
    Set.disjoint_image_of_injective Subtype.val_injective hbal.1
  have hun_AB : AV ∪ BV = Y ∪ Xstar2 := by
    ext v
    simp only [AV, BV, Set.mem_union, Set.mem_image, Subtype.exists]
    constructor
    · rintro (⟨x, hx, _, rfl⟩ | ⟨x, hx, _, rfl⟩) <;> exact hx
    · intro hv
      rcases (hbal.2.1 ▸ Set.mem_univ (⟨v, hv⟩ : ↥(Y ∪ Xstar2))) with hA | hB
      · exact Or.inl ⟨v, hv, hA, rfl⟩
      · exact Or.inr ⟨v, hv, hB, rfl⟩
  have h1 := (lemma_4_6_cutrank_block_inequality G hd_AB
    (hun_AB.symm ▸ (Set.subset_union_right : Xstar2 ⊆ Y ∪ Xstar2))
    (hun_AB.symm ▸ (Set.subset_union_left : Y ⊆ Y ∪ Xstar2))).1
  have hrk_X2Y : cutrank G Xstar2 Y ≤ 70 * r - 1 := by
    have hm := PaperLib.SimpleGraph.cutRankPair_mono G hXstar2 (Set.Subset.rfl : Y ⊆ Y)
    change cutrank G Xstar2 Y ≤ cutrank G X Y at hm
    omega
  have hrk_AVBV : cutrank G AV BV ≤ r - 1 := by
    have heq := PaperLib.SimpleGraph.cutRankPair_induce_eq G (Y ∪ Xstar2) A' B'
    change cutrank (G.induce (Y ∪ Xstar2)) A' B' = cutrank G AV BV at heq
    omega
  omega

/-- **Lemma 4.8 (`\label{lemma: x>18y}`, `main.tex:403–415`)**: If `1 ≤ r` and `(X, Y)` is a
`(3 * |Y|, 1 / 7)`-well-behaved separation of `G` with `cutrank G X Y ≤ 70 * r`, then
`18 * Y.ncard < X.ncard` (and hence `18 * Y.ncard ≤ X.ncard`). -/
theorem lemma_4_8_card_gt_eighteen_mul [Finite V] {G : SimpleGraph V} {r : ℕ} {X Y : Set V}
    (hr : 1 ≤ r) (hrk : cutrank G X Y ≤ 70 * r)
    (hwb : IsWellBehavedSeparation G r (3 * (Y.ncard : ℝ)) (1 / 7) X Y) :
    18 * Y.ncard < X.ncard ∧ 18 * Y.ncard ≤ X.ncard := by
  rw [isWellBehavedSeparation_three_mul_one_seventh_iff] at hwb
  have hgt : 18 * Y.ncard < X.ncard := by
    by_contra hle
    push Not at hle
    have h60 := hwb.2 X ∅ (Set.disjoint_empty X) (Set.union_empty X) hrk hle
    change 60 * r ≤ PaperLib.SimpleGraph.cutRankPair G (X ∪ Y) ∅ at h60
    rw [PaperLib.SimpleGraph.cutRankPair_empty_right] at h60
    omega
  exact ⟨hgt, hgt.le⟩

end Section4_2_CompressionAndBlocks

/-! ### Section 4.3: Lifting Balanced Cuts, `< 70r` Refutation, and `r = 1` Main Theorem -/

section Section4_3_LiftingAndMain

variable {V W : Type*}

/-- **Lemma 4.9 (`\label{lemma:cutrank<r implies cutrank<70r}`, `main.tex:420–457`)**: For
`1 ≤ r`, `IsVertexBipartition X Y` with `cutrank G X Y < 70 * r`, any `Xstar2 : Set V`, and a
balanced partition `(A', B')` of `H' = G.induce (Y ∪ Xstar2)` with `cutrank H' A' B' < r`, both
lifted partitions `P₁ = (X ∪ (AV ∩ Y), BV ∩ Y)` and `P₂ = (X ∪ (BV ∩ Y), AV ∩ Y)` of `V` have
cutrank at most `71 * r - 2` (and hence `< 72 * r`). -/
theorem lemma_4_9_lifting_balanced_cuts [Finite V] {G : SimpleGraph V} {r : ℕ}
    {X Y Xstar2 : Set V} (hr : 1 ≤ r) (hXY : IsVertexBipartition X Y)
    (hrk_XY : cutrank G X Y < 70 * r)
    {A' B' : Set ↥(Y ∪ Xstar2)} (hbal : IsBalancedPartition A' B')
    (hrk_AB : cutrank (G.induce (Y ∪ Xstar2)) A' B' < r) :
    let AV : Set V := Subtype.val '' A'
    let BV : Set V := Subtype.val '' B'
    IsVertexBipartition (X ∪ (AV ∩ Y)) (BV ∩ Y) ∧
    IsVertexBipartition (X ∪ (BV ∩ Y)) (AV ∩ Y) ∧
    cutrank G (X ∪ (AV ∩ Y)) (BV ∩ Y) ≤ 71 * r - 2 ∧
    cutrank G (X ∪ (AV ∩ Y)) (BV ∩ Y) < 72 * r ∧
    cutrank G (X ∪ (BV ∩ Y)) (AV ∩ Y) ≤ 71 * r - 2 ∧
    cutrank G (X ∪ (BV ∩ Y)) (AV ∩ Y) < 72 * r := by
  intro AV BV
  have hd_AB : Disjoint AV BV :=
    Set.disjoint_image_of_injective Subtype.val_injective hbal.1
  have hun_Y : (AV ∩ Y) ∪ (BV ∩ Y) = Y := by
    ext v
    simp only [AV, BV, Set.mem_union, Set.mem_inter_iff, Set.mem_image, Subtype.exists]
    constructor
    · rintro (⟨_, hy⟩ | ⟨_, hy⟩) <;> exact hy
    · intro hvY
      rcases (hbal.2.1 ▸ Set.mem_univ (⟨v, Or.inl hvY⟩ : ↥(Y ∪ Xstar2))) with hA | hB
      · exact Or.inl ⟨⟨v, Or.inl hvY, hA, rfl⟩, hvY⟩
      · exact Or.inr ⟨⟨v, Or.inl hvY, hB, rfl⟩, hvY⟩
  have hb₁ : IsVertexBipartition (X ∪ (AV ∩ Y)) (BV ∩ Y) := by
    refine ⟨(hXY.1.mono_right Set.inter_subset_right).union_left
      (hd_AB.mono Set.inter_subset_left Set.inter_subset_left), ?_⟩
    rw [Set.union_assoc, hun_Y, hXY.2]
  have hb₂ : IsVertexBipartition (X ∪ (BV ∩ Y)) (AV ∩ Y) := by
    refine ⟨(hXY.1.mono_right Set.inter_subset_right).union_left
      (hd_AB.symm.mono Set.inter_subset_left Set.inter_subset_left), ?_⟩
    rw [Set.union_assoc, Set.union_comm (BV ∩ Y) (AV ∩ Y), hun_Y, hXY.2]
  have hrk_AVBV : cutrank G AV BV ≤ r - 1 := by
    have heq := PaperLib.SimpleGraph.cutRankPair_induce_eq G (Y ∪ Xstar2) A' B'
    change cutrank (G.induce (Y ∪ Xstar2)) A' B' = cutrank G AV BV at heq
    omega
  have hP₁ : cutrank G (X ∪ (AV ∩ Y)) (BV ∩ Y) ≤ 71 * r - 2 := by
    have h1 := PaperLib.SimpleGraph.cutRankPair_union_left_le G X (AV ∩ Y) (BV ∩ Y)
    have h2 := PaperLib.SimpleGraph.cutRankPair_mono G (Set.Subset.rfl : X ⊆ X)
      (Set.inter_subset_right : BV ∩ Y ⊆ Y)
    have h3 := PaperLib.SimpleGraph.cutRankPair_mono G
      (Set.inter_subset_left : AV ∩ Y ⊆ AV) (Set.inter_subset_left : BV ∩ Y ⊆ BV)
    change cutrank G (X ∪ (AV ∩ Y)) (BV ∩ Y) ≤
      cutrank G X (BV ∩ Y) + cutrank G (AV ∩ Y) (BV ∩ Y) at h1
    change cutrank G X (BV ∩ Y) ≤ cutrank G X Y at h2
    change cutrank G (AV ∩ Y) (BV ∩ Y) ≤ cutrank G AV BV at h3
    omega
  have hP₂ : cutrank G (X ∪ (BV ∩ Y)) (AV ∩ Y) ≤ 71 * r - 2 := by
    have h1 := PaperLib.SimpleGraph.cutRankPair_union_left_le G X (BV ∩ Y) (AV ∩ Y)
    have h2 := PaperLib.SimpleGraph.cutRankPair_mono G (Set.Subset.rfl : X ⊆ X)
      (Set.inter_subset_right : AV ∩ Y ⊆ Y)
    have h3 := PaperLib.SimpleGraph.cutRankPair_mono G
      (Set.inter_subset_left : BV ∩ Y ⊆ BV) (Set.inter_subset_left : AV ∩ Y ⊆ AV)
    have hsym := PaperLib.SimpleGraph.cutRankPair_symm G BV AV
    change cutrank G (X ∪ (BV ∩ Y)) (AV ∩ Y) ≤
      cutrank G X (AV ∩ Y) + cutrank G (BV ∩ Y) (AV ∩ Y) at h1
    change cutrank G X (AV ∩ Y) ≤ cutrank G X Y at h2
    change cutrank G (BV ∩ Y) (AV ∩ Y) ≤ cutrank G BV AV at h3
    change cutrank G BV AV = cutrank G AV BV at hsym
    omega
  exact ⟨hb₁, hb₂, hP₁, by omega, hP₂, by omega⟩

/-- Pushing a rank-tangle `τ₀` of order `k` forward along an induced graph embedding `f : K₀ ↪g G`
yields a rank-tangle of order `k` on `G`. -/
theorem isRankTangle_pushforward_of_embedding [Finite W] [Finite V]
    {K₀ : SimpleGraph W} {G : SimpleGraph V} (f : K₀ ↪g G) {k : ℕ} {τ₀ : Set (Set W)}
    (hτ₀ : IsRankTangle K₀ k τ₀) :
    IsRankTangle G k {S : Set V | G.cutRank S < k ∧ f ⁻¹' S ∈ τ₀} := by
  refine ⟨fun S hS ↦ hS.1, ?_, ?_, ?_⟩
  · intro X Y hXY hrk
    rw [cutrank_eq_cutRank_of_bipartition G hXY] at hrk
    have hrkY : G.cutRank Y < k := by
      rwa [hXY.eq_compl_right, SimpleGraph.cutRank_compl_set]
    have hb₀ : IsVertexBipartition (f ⁻¹' X) (f ⁻¹' Y) :=
      ⟨hXY.1.preimage f, by rw [← Set.preimage_union, hXY.2, Set.preimage_univ]⟩
    have hrk₀ : cutrank K₀ (f ⁻¹' X) (f ⁻¹' Y) < k := by
      rw [cutrank_eq_cutRank_of_bipartition K₀ hb₀]
      exact (f.cutRank_preimage_le X).trans_lt hrk
    rcases hτ₀.2.1 _ _ hb₀ hrk₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨⟨hrk, h1⟩, fun hY ↦ h2 hY.2⟩
    · exact Or.inr ⟨fun hX ↦ h1 hX.2, ⟨hrkY, h2⟩⟩
  · intro S₁ h₁ S₂ h₂ S₃ h₃ huniv
    have hu₀ : (f ⁻¹' S₁) ∪ (f ⁻¹' S₂) ∪ (f ⁻¹' S₃) = Set.univ := by
      rw [← Set.preimage_union, ← Set.preimage_union, huniv, Set.preimage_univ]
    exact hτ₀.2.2.1 _ h₁.2 _ h₂.2 _ h₃.2 hu₀
  · intro v ⟨_, hv₀⟩
    by_cases hv_img : v ∈ Set.range f
    · obtain ⟨w, rfl⟩ := hv_img
      have hpre : f ⁻¹' (({f w} : Set V)ᶜ) = ({w} : Set W)ᶜ := by
        ext z
        simp [f.injective.eq_iff]
      exact hτ₀.2.2.2 w (hpre ▸ hv₀)
    · have hpre : f ⁻¹' (({v} : Set V)ᶜ) = Set.univ := by
        ext z
        simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_univ,
          iff_true]
        exact fun heq ↦ hv_img ⟨z, heq⟩
      exact hτ₀.not_univ_mem (hpre ▸ hv₀)

/-- Square rectangular grids `rectGridGraph M M` (`2 ≤ M`) have no `K_{5, 5}` subgraph since every
vertex has at most `4` grid neighbors. -/
private lemma isEmpty_copy_k55_rectGridGraph (M : ℕ) :
    IsEmpty (Copy (completeBipartiteGraph (Fin 5) (Fin 5))
      (PaperLib.SimpleGraph.rectGridGraph M M)) := by
  refine ⟨fun c ↦ ?_⟩
  let u := c (Sum.inl 0)
  let N₁ : Set (Fin M × Fin M) := {v | v.1.val + 1 = u.1.val ∧ v.2 = u.2}
  let N₂ : Set (Fin M × Fin M) := {v | u.1.val + 1 = v.1.val ∧ v.2 = u.2}
  let N₃ : Set (Fin M × Fin M) := {v | v.1 = u.1 ∧ v.2.val + 1 = u.2.val}
  let N₄ : Set (Fin M × Fin M) := {v | v.1 = u.1 ∧ u.2.val + 1 = v.2.val}
  have hsub1 : N₁.ncard ≤ 1 := Set.ncard_le_one_iff_subsingleton.mpr fun a ha b hb ↦ by
    dsimp only [N₁, Set.mem_ofPred_eq] at ha hb
    exact Prod.ext (Fin.ext (by omega)) (ha.2.trans hb.2.symm)
  have hsub2 : N₂.ncard ≤ 1 := Set.ncard_le_one_iff_subsingleton.mpr fun a ha b hb ↦ by
    dsimp only [N₂, Set.mem_ofPred_eq] at ha hb
    exact Prod.ext (Fin.ext (by omega)) (ha.2.trans hb.2.symm)
  have hsub3 : N₃.ncard ≤ 1 := Set.ncard_le_one_iff_subsingleton.mpr fun a ha b hb ↦ by
    dsimp only [N₃, Set.mem_ofPred_eq] at ha hb
    exact Prod.ext (ha.1.trans hb.1.symm) (Fin.ext (by omega))
  have hsub4 : N₄.ncard ≤ 1 := Set.ncard_le_one_iff_subsingleton.mpr fun a ha b hb ↦ by
    dsimp only [N₄, Set.mem_ofPred_eq] at ha hb
    exact Prod.ext (ha.1.trans hb.1.symm) (Fin.ext (by omega))
  have hnb_sub : (PaperLib.SimpleGraph.rectGridGraph M M).neighborSet u ⊆
      N₁ ∪ N₂ ∪ N₃ ∪ N₄ := by
    intro v hv
    rw [mem_neighborSet, PaperLib.SimpleGraph.rectGridGraph_adj] at hv
    rcases hv with ⟨h1, hL | hR⟩ | ⟨h2, hL | hR⟩
    · exact Or.inr ⟨h1.symm, hL⟩
    · exact Or.inl (Or.inr ⟨h1.symm, hR⟩)
    · exact Or.inl (Or.inl (Or.inr ⟨hL, h2.symm⟩))
    · exact Or.inl (Or.inl (Or.inl ⟨hR, h2.symm⟩))
  have hdeg4 : ((PaperLib.SimpleGraph.rectGridGraph M M).neighborSet u).ncard ≤ 4 := by
    have h := (Set.ncard_le_ncard hnb_sub (Set.toFinite _)).trans
      ((Set.ncard_union_le _ _).trans (Nat.add_le_add_right
        ((Set.ncard_union_le _ _).trans (Nat.add_le_add_right (Set.ncard_union_le _ _) _)) _))
    omega
  have h5_sub : Set.range (fun i : Fin 5 ↦ c (Sum.inr i)) ⊆
      (PaperLib.SimpleGraph.rectGridGraph M M).neighborSet u := by
    rintro _ ⟨i, rfl⟩
    exact c.toHom.map_rel (Or.inl ⟨rfl, rfl⟩)
  have h5_le := Set.ncard_le_ncard h5_sub (Set.toFinite _)
  rw [Set.ncard_range_of_injective (f := fun i : Fin 5 ↦ c (Sum.inr i))
    (fun i j h ↦ Sum.inr_injective (c.injective h)), Nat.card_fin] at h5_le
  omega

/-- Identity-submatrix rank lower bound: if `f : Fin d → R` and `g : Fin d → C` satisfy
`M (f i) (g j) = if i = j then 1 else 0`, then `d ≤ M.rank`. -/
private lemma le_rank_of_identity_submatrix {R C K : Type*} [Field K] [Fintype C]
    {d : ℕ} (M : Matrix R C K) (f : Fin d → R) (g : Fin d → C)
    (hid : ∀ i j : Fin d, M (f i) (g j) = if i = j then 1 else 0) :
    d ≤ M.rank := by
  classical
  have hsub : M.submatrix f g = (1 : Matrix (Fin d) (Fin d) K) := by
    ext i j
    rw [Matrix.submatrix_apply, hid, Matrix.one_apply]
  have hrk := Matrix.rank_submatrix_le M f g
  rwa [hsub, Matrix.rank_one, Fintype.card_fin] at hrk

/-- Explicit counterexample graph `G` at `r = 2` (`70 * r = 140`, `72 * r = 144`) witnessing both
joint non-vacuity of all Section 4 predicates (`IsRankTangle`, `IsWellBehavedSeparation`, Claim 4.2,
Lemma 4.3, Lemma 4.7, Lemma 4.8, Lemma 4.9) AND refuting the `< 70 * r` bound on the lifted
partitions `P₁, P₂` needed at `main.tex:464`. -/
private abbrev CEGridSize : ℕ := 12 * 2 ^ 144 + 2

private abbrev CEGridIdx : Type := Fin CEGridSize × Fin CEGridSize

private abbrev CEYIdx : Type := CEGridIdx ⊕ CEGridIdx

private abbrev CEXIdx : Type := Fin 139 × CEYIdx

private abbrev CEVtx : Type := CEXIdx ⊕ CEYIdx

private def ceAnchor (j : Fin 139) : CEGridIdx :=
  (⟨j.val + 1, by
    have : j.val < 139 := j.isLt
    have : 140 < CEGridSize := by
      dsimp only [CEGridSize]
      have : 12 ≤ 2 ^ 144 := by norm_num
      omega
    omega⟩, ⟨0, by dsimp [CEGridSize]; positivity⟩)

private def ceBridge : CEGridIdx :=
  (⟨0, by dsimp [CEGridSize]; positivity⟩, ⟨0, by dsimp [CEGridSize]; positivity⟩)

private lemma ceAnchor_injective : Function.Injective ceAnchor := by
  intro i j h
  have h1 := congrArg (fun p : CEGridIdx ↦ p.1.val) h
  dsimp [ceAnchor] at h1
  exact Fin.ext (by omega)

private lemma ceAnchor_ne_ceBridge (j : Fin 139) : ceAnchor j ≠ ceBridge := by
  intro h
  have h1 := congrArg (fun p : CEGridIdx ↦ p.1.val) h
  dsimp [ceAnchor, ceBridge] at h1
  omega

private def ceGraph : SimpleGraph CEVtx where
  Adj
    | .inl _, .inl _ => False
    | .inl (j, _), .inr (.inl p) | .inr (.inl p), .inl (j, _) => p = ceAnchor j
    | .inl (j, _), .inr (.inr q) | .inr (.inr q), .inl (j, _) => q = ceAnchor j
    | .inr (.inl p₁), .inr (.inl p₂) =>
        (PaperLib.SimpleGraph.rectGridGraph CEGridSize CEGridSize).Adj p₁ p₂
    | .inr (.inr q₁), .inr (.inr q₂) =>
        (PaperLib.SimpleGraph.rectGridGraph CEGridSize CEGridSize).Adj q₁ q₂
    | .inr (.inl p), .inr (.inr q) | .inr (.inr q), .inr (.inl p) =>
        p = ceBridge ∧ q = ceBridge
  symm := ⟨fun u v h ↦ by
    rcases u with ⟨j₁, _⟩ | (p₁ | q₁) <;> rcases v with ⟨j₂, _⟩ | (p₂ | q₂) <;>
      simp_all [adj_comm]⟩
  loopless := ⟨fun u h ↦ by
    rcases u with ⟨j, _⟩ | (p | q) <;> simp at h⟩

/-- **Refutation of the `< 70 * r` Lifting Bound (`main.tex:420, 464`) & Section 4 Joint
Non-Vacuity**: at `r = 2`, there exist a finite simple graph `G`, a rank-tangle `τ` of order
`72 * r = 144`, a `(3 * |Y|, 1 / 7)`-well-behaved separation `(X, Y)` with `X ∈ τ` and
`cutrank G X Y = 139 < 70 * r`, a representative subset `Xstar ⊆ X` from Claim 4.2, a subset
`Xstar2 ⊆ Xstar` with `2 * Xstar2.ncard < Y.ncard`, and a balanced partition `(A', B')` of
`H' = G.induce (Y ∪ Xstar2)` splitting `Y` with `cutrank H' A' B' = 1 < r`, for which **both**
lifted partitions `P₁ = (X ∪ (AV ∩ Y), BV ∩ Y)` and `P₂ = (X ∪ (BV ∩ Y), AV ∩ Y)` have
`cutrank = 140 = 70 * r` (so neither satisfies `< 70 * r`). -/
theorem not_lifted_cutrank_lt_seventy_mul :
    ∃ (V₀ : Type) (_ : Fintype V₀) (r : ℕ) (G : SimpleGraph V₀) (τ : Set (Set V₀))
      (X Y Xstar Xstar2 : Set V₀)
      (A' B' : Set ↥(Y ∪ Xstar2)),
      1 ≤ r ∧
      IsRankTangle G (72 * r) τ ∧
      IsVertexBipartition X Y ∧
      X ∈ τ ∧
      cutrank G X Y < 70 * r ∧
      IsWellBehavedSeparation G r (3 * (Y.ncard : ℝ)) (1 / 7) X Y ∧
      Xstar ⊆ X ∧
      (∀ v ∈ X, ∃ v' ∈ Xstar, G.neighborSet v ∩ Y = G.neighborSet v' ∩ Y) ∧
      cutrank G Xstar Y = cutrank G X Y ∧
      Xstar2 ⊆ Xstar ∧
      2 * Xstar2.ncard < Y.ncard ∧
      IsBalancedPartition A' B' ∧
      ((Subtype.val '' A') ∩ Y).Nonempty ∧
      ((Subtype.val '' B') ∩ Y).Nonempty ∧
      cutrank (G.induce (Y ∪ Xstar2)) A' B' < r ∧
      ¬ (cutrank G (X ∪ ((Subtype.val '' A') ∩ Y)) ((Subtype.val '' B') ∩ Y) < 70 * r ∨
         cutrank G (X ∪ ((Subtype.val '' B') ∩ Y)) ((Subtype.val '' A') ∩ Y) < 70 * r) := by
  classical
  let K₀ := PaperLib.SimpleGraph.rectGridGraph CEGridSize CEGridSize
  have hM2 : 2 ≤ CEGridSize := by dsimp [CEGridSize]; omega
  have htw_K₀ : CEGridSize ≤ K₀.treewidth :=
    PaperLib.SimpleGraph.le_treewidth_rectGridGraph hM2
  have hrw_K₀ : 144 ≤ K₀.rankwidth := by
    by_contra hlt
    have hrw143 : K₀.rankwidth ≤ 143 := by omega
    have hgw :=
      PaperLib.SimpleGraph.treewidth_le_of_rankwidth_le_of_isEmpty_copy_completeBipartiteGraph
        (t := 5) (by omega) hrw143 (isEmpty_copy_k55_rectGridGraph CEGridSize)
    have h12 : 3 * (5 - 1) * 2 ^ 143 < CEGridSize := by
      dsimp only [CEGridSize]
      have : 2 ^ 143 ≤ 2 ^ 144 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    omega
  obtain ⟨τ₀, hτ₀⟩ := exists_isRankTangle_of_le_rankwidth (G := K₀) (k := 144) (by omega) hrw_K₀
  let embL : K₀ ↪g ceGraph :=
    { toFun := fun p ↦ Sum.inr (Sum.inl p)
      inj' := Sum.inr_injective.comp Sum.inl_injective
      map_rel_iff' := Iff.rfl }
  let τ : Set (Set CEVtx) := {S | ceGraph.cutRank S < 144 ∧ embL ⁻¹' S ∈ τ₀}
  have hτ : IsRankTangle ceGraph (72 * 2) τ := by
    simpa using isRankTangle_pushforward_of_embedding embL hτ₀
  let X : Set CEVtx := Set.range Sum.inl
  let Y : Set CEVtx := Set.range Sum.inr
  have hXY : IsVertexBipartition X Y := by
    refine ⟨Set.disjoint_left.mpr ?_, ?_⟩
    · rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
      cases hy
    · ext u
      rcases u with x | y
      · exact iff_of_true (Or.inl ⟨x, rfl⟩) trivial
      · exact iff_of_true (Or.inr ⟨y, rfl⟩) trivial
  -- `cutrank ceGraph X Y = 139`
  have hrk_XY_139 : cutrank ceGraph X Y = 139 := by
    apply le_antisymm
    · -- All rows in `X` lie in the span of `139` representative rows `(j, inl ceBridge)`.
      let y₀ : CEYIdx := Sum.inl ceBridge
      let Xrep : Set CEVtx := Set.range fun j : Fin 139 ↦ Sum.inl (j, y₀)
      have hXrep_sub : Xrep ⊆ X := by rintro _ ⟨j, rfl⟩; exact ⟨(j, y₀), rfl⟩
      have hrep : ∀ v ∈ X, ∃ v' ∈ Xrep, ceGraph.neighborSet v ∩ Y = ceGraph.neighborSet v' ∩ Y := by
        rintro _ ⟨⟨j, w⟩, rfl⟩
        refine ⟨Sum.inl (j, y₀), ⟨j, rfl⟩, ?_⟩
        ext z
        rcases z with _ | (p | q) <;> simp [ceGraph, Y]
      have heq_rk :=
        PaperLib.SimpleGraph.cutRankPair_eq_of_forall_exists_neighborSet_inter_eq ceGraph
          hXrep_sub hrep
      have hcard_rep : Xrep.ncard = 139 := by
        dsimp only [Xrep]
        rw [Set.ncard_range_of_injective (f := fun j : Fin 139 ↦ Sum.inl (j, y₀))
          (fun j₁ j₂ h ↦ (Prod.mk.inj (Sum.inl.inj h)).1), Nat.card_fin]
      let _ : Fintype Xrep := Fintype.ofFinite Xrep
      let _ : Fintype Y := Fintype.ofFinite Y
      change PaperLib.SimpleGraph.cutRankPair ceGraph X Y ≤ 139
      rw [← heq_rk]
      change PaperLib.SimpleGraph.cutRankPairOver (ZMod 2) ceGraph Xrep Y ≤ 139
      rw [PaperLib.SimpleGraph.cutRankPairOver_eq_rank]
      exact (Matrix.rank_le_card_height _).trans (by rw [Xrep.fintypeCard_eq_ncard, hcard_rep])
    · let _ : Fintype Y := Fintype.ofFinite Y
      change 139 ≤ PaperLib.SimpleGraph.cutRankPairOver (ZMod 2) ceGraph X Y
      rw [PaperLib.SimpleGraph.cutRankPairOver_eq_rank]
      let y₀ : CEYIdx := Sum.inl ceBridge
      refine le_rank_of_identity_submatrix _
        (fun j : Fin 139 ↦ ⟨Sum.inl (j, y₀), ⟨(j, y₀), rfl⟩⟩)
        (fun j : Fin 139 ↦ ⟨Sum.inr (Sum.inl (ceAnchor j)), ⟨Sum.inl (ceAnchor j), rfl⟩⟩) ?_
      intro i j
      simp [PaperLib.SimpleGraph.cutMatrixPair_apply, ceGraph, ceAnchor_injective.eq_iff, eq_comm]
  have hX_in_τ : X ∈ τ := by
    refine ⟨?_, ?_⟩
    · rw [← cutrank_eq_cutRank_of_bipartition ceGraph hXY, hrk_XY_139]
      omega
    · have hpre_emp : embL ⁻¹' X = ∅ := by
        ext p
        simp [embL, X]
      rw [hpre_emp]
      exact hτ₀.empty_mem (by omega)
  -- `(3 * |Y|, 1 / 7)`-well-behavedness of `(X, Y)` at `r = 2` (`60 * r = 120`):
  have hwb : IsWellBehavedSeparation ceGraph 2 (3 * (Y.ncard : ℝ)) (1 / 7) X Y := by
    rw [isWellBehavedSeparation_three_mul_one_seventh_iff]
    refine ⟨hXY, fun A B hdAB hunAB _ hA_le ↦ ?_⟩
    have hY_card : Y.ncard = Fintype.card CEYIdx := by
      rw [Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card]
    -- Count blocks `X_j = {Sum.inl (j, w) | w : CEYIdx}` completely contained in `A`.
    let FullA : Finset (Fin 139) := Finset.univ.filter fun j : Fin 139 ↦
      ∀ w : CEYIdx, Sum.inl (j, w) ∈ A
    have hFullA_le : FullA.card * Fintype.card CEYIdx ≤ A.ncard := by
      let Sfull : Set CEVtx := {v | ∃ j ∈ FullA, ∃ w : CEYIdx, v = Sum.inl (j, w)}
      have hS_sub : Sfull ⊆ A := by
        rintro _ ⟨j, hj, w, rfl⟩
        exact (Finset.mem_filter.mp hj).2 w
      have hS_card : Sfull.ncard = FullA.card * Fintype.card CEYIdx := by
        let e : (↥FullA × CEYIdx) → CEVtx := fun p ↦ Sum.inl (p.1.1, p.2)
        have he_inj : Function.Injective e := fun p₁ p₂ h ↦ by
          obtain ⟨h1, h2⟩ := Prod.mk.inj (Sum.inl.inj h)
          exact Prod.ext (Subtype.ext h1) h2
        have hS_eq : Sfull = Set.range e := by
          ext v
          simp only [Sfull, e, Set.mem_ofPred_eq, Set.mem_range, Prod.exists, Subtype.exists]
          exact ⟨fun ⟨j, hj, w, hv⟩ ↦ ⟨j, hj, w, hv.symm⟩,
            fun ⟨j, hj, w, hv⟩ ↦ ⟨j, hj, w, hv.symm⟩⟩
        rw [hS_eq, Set.ncard_range_of_injective he_inj, Nat.card_prod,
          Nat.card_eq_fintype_card, Fintype.card_coe, Nat.card_eq_fintype_card]
      rw [← hS_card]
      exact Set.ncard_le_ncard hS_sub (Set.toFinite A)
    have hCY_pos : 0 < Fintype.card CEYIdx := by
      have : Nonempty CEGridIdx := ⟨ceBridge⟩
      have : Nonempty CEYIdx := ⟨Sum.inl ceBridge⟩
      exact Fintype.card_pos
    have hFullA_18 : FullA.card ≤ 18 := by
      rw [hY_card] at hA_le
      nlinarith
    let RemB : Finset (Fin 139) := Finset.univ \ FullA
    have hRemB_ge : 120 ≤ RemB.card := by
      have hdiff := Finset.card_sdiff_add_card_inter Finset.univ FullA
      rw [Finset.card_univ, Fintype.card_fin, Finset.univ_inter] at hdiff
      dsimp only [RemB]
      omega
    obtain ⟨Sub120, hSub_sub, hSub_card⟩ := Finset.exists_subset_card_eq hRemB_ge
    let emb120 : Fin 120 ≃ Sub120 := (Fintype.equivFinOfCardEq (by simp [hSub_card])).symm
    have hex_B : ∀ k : Fin 120, ∃ w : CEYIdx, Sum.inl ((emb120 k).1, w) ∈ B := by
      intro k
      have hk_rem : (emb120 k).1 ∈ RemB := hSub_sub (emb120 k).2
      have hk_not : ¬ ∀ w : CEYIdx, Sum.inl ((emb120 k).1, w) ∈ A :=
        (Finset.mem_sdiff.mp hk_rem).2 ∘ fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      push Not at hk_not
      obtain ⟨w, hw_notA⟩ := hk_not
      have hw_X : Sum.inl ((emb120 k).1, w) ∈ A ∪ B := hunAB.symm ▸ ⟨((emb120 k).1, w), rfl⟩
      exact ⟨w, hw_X.resolve_left hw_notA⟩
    let _ : Fintype B := Fintype.ofFinite B
    change 60 * 2 ≤ PaperLib.SimpleGraph.cutRankPairOver (ZMod 2) ceGraph (A ∪ Y) B
    rw [PaperLib.SimpleGraph.cutRankPairOver_eq_rank]
    refine le_rank_of_identity_submatrix _
      (fun k : Fin 120 ↦ ⟨Sum.inr (Sum.inl (ceAnchor (emb120 k).1)),
        Or.inr ⟨Sum.inl (ceAnchor (emb120 k).1), rfl⟩⟩)
      (fun k : Fin 120 ↦ ⟨Sum.inl ((emb120 k).1, (hex_B k).choose),
        (hex_B k).choose_spec⟩) ?_
    intro i j
    have hinj_emb : (emb120 i).1 = (emb120 j).1 ↔ i = j :=
      ⟨fun h ↦ emb120.injective (Subtype.ext h), fun h ↦ h ▸ rfl⟩
    simp [PaperLib.SimpleGraph.cutMatrixPair_apply, ceGraph, ceAnchor_injective.eq_iff, hinj_emb]
  obtain ⟨Xstar, _, hXstar_sub, _, _, _, hrep_star, hrk_star⟩ :=
    claim_4_2_findingH ceGraph hXY
  let Xstar2 : Set CEVtx := ∅
  have hY_pos : 0 < Y.ncard := by
    rw [Set.ncard_range_of_injective Sum.inr_injective]
    have : Nonempty CEYIdx := ⟨Sum.inl ceBridge⟩
    exact Nat.card_pos
  have h2X2_lt : 2 * Xstar2.ncard < Y.ncard := by simpa [Xstar2] using hY_pos
  let UH' : Set CEVtx := Y ∪ Xstar2
  let A' : Set UH' := {u : UH' | ∃ p : CEGridIdx, u.1 = Sum.inr (Sum.inl p)}
  let B' : Set UH' := {u : UH' | ∃ q : CEGridIdx, u.1 = Sum.inr (Sum.inr q)}
  have hd_A'B' : Disjoint A' B' := by
    rw [Set.disjoint_left]
    rintro u ⟨p, hp⟩ ⟨q, hq⟩
    rw [hp] at hq
    cases Sum.inr.inj hq
  have hun_A'B' : A' ∪ B' = Set.univ := by
    ext ⟨v, hv⟩
    simp only [UH', Xstar2, Set.union_empty] at hv
    obtain ⟨y, rfl⟩ := hv
    rcases y with p | q
    · exact iff_of_true (Or.inl ⟨p, rfl⟩) trivial
    · exact iff_of_true (Or.inr ⟨q, rfl⟩) trivial
  have hA'_card : A'.ncard = Nat.card CEGridIdx := by
    let fA : CEGridIdx → UH' := fun p ↦ ⟨Sum.inr (Sum.inl p), Or.inl ⟨Sum.inl p, rfl⟩⟩
    have hfA_inj : Function.Injective fA := fun p₁ p₂ h ↦
      Sum.inl.inj (Sum.inr.inj (Subtype.ext_iff.mp h))
    have hA_eq : A' = Set.range fA := by
      ext ⟨v, hv⟩
      simp only [A', fA, Set.mem_ofPred_eq, Set.mem_range, Subtype.ext_iff]
      exact ⟨fun ⟨p, hp⟩ ↦ ⟨p, hp.symm⟩, fun ⟨p, hp⟩ ↦ ⟨p, hp.symm⟩⟩
    rw [hA_eq, Set.ncard_range_of_injective hfA_inj]
  have hB'_card : B'.ncard = Nat.card CEGridIdx := by
    let fB : CEGridIdx → UH' := fun q ↦ ⟨Sum.inr (Sum.inr q), Or.inl ⟨Sum.inr q, rfl⟩⟩
    have hfB_inj : Function.Injective fB := fun q₁ q₂ h ↦
      Sum.inr.inj (Sum.inr.inj (Subtype.ext_iff.mp h))
    have hB_eq : B' = Set.range fB := by
      ext ⟨v, hv⟩
      simp only [B', fB, Set.mem_ofPred_eq, Set.mem_range, Subtype.ext_iff]
      exact ⟨fun ⟨q, hq⟩ ↦ ⟨q, hq.symm⟩, fun ⟨q, hq⟩ ↦ ⟨q, hq.symm⟩⟩
    rw [hB_eq, Set.ncard_range_of_injective hfB_inj]
  have hUH'_card : Nat.card UH' = 2 * Nat.card CEGridIdx := by
    have hsum : A'.ncard + B'.ncard = Nat.card UH' := by
      rw [← Set.ncard_union_eq hd_A'B' (Set.toFinite _) (Set.toFinite _), hun_A'B',
        Set.ncard_univ]
    omega
  have hbal_A'B' : IsBalancedPartition A' B' :=
    ⟨hd_A'B', hun_A'B', by rw [hA'_card, hUH'_card]; omega, by rw [hB'_card, hUH'_card]; omega⟩
  have hA'_ne : ((Subtype.val '' A') ∩ Y).Nonempty :=
    ⟨Sum.inr (Sum.inl ceBridge),
      ⟨⟨Sum.inr (Sum.inl ceBridge), Or.inl ⟨Sum.inl ceBridge, rfl⟩⟩, ⟨ceBridge, rfl⟩, rfl⟩,
      ⟨Sum.inl ceBridge, rfl⟩⟩
  have hB'_ne : ((Subtype.val '' B') ∩ Y).Nonempty :=
    ⟨Sum.inr (Sum.inr ceBridge),
      ⟨⟨Sum.inr (Sum.inr ceBridge), Or.inl ⟨Sum.inr ceBridge, rfl⟩⟩, ⟨ceBridge, rfl⟩, rfl⟩,
      ⟨Sum.inr ceBridge, rfl⟩⟩
  -- `cutrank H' A' B' ≤ 1 < 2` because only the single bridge edge crosses `(A', B')`.
  have hrk_H'_lt : cutrank (ceGraph.induce UH') A' B' < 2 := by
    have heq := PaperLib.SimpleGraph.cutRankPair_induce_eq ceGraph UH' A' B'
    change cutrank (ceGraph.induce UH') A' B' =
      cutrank ceGraph (Subtype.val '' A') (Subtype.val '' B') at heq
    rw [heq]
    let bL_set : Set CEVtx := {Sum.inr (Sum.inl ceBridge)}
    have hbL_sub : bL_set ⊆ Subtype.val '' A' := by
      rintro _ rfl
      exact ⟨⟨Sum.inr (Sum.inl ceBridge), Or.inl ⟨Sum.inl ceBridge, rfl⟩⟩, ⟨ceBridge, rfl⟩, rfl⟩
    let _ : Fintype ↥(Subtype.val '' B') := Fintype.ofFinite _
    let _ : Fintype bL_set := Fintype.ofFinite _
    -- Every vertex of `A'` other than `b_L` has empty neighborhood in `B'`:
    -- Wait: if `B'` is non-isolated at `b_R`, `A' \ {b_L}` has ZERO edges to `B'`, so
    -- `cutrank (A') (B') ≤ cutrank bL_set B' + cutrank (A' \ bL_set) B' ≤ 1 + 0 = 1`!
    have hsplit_A' : Subtype.val '' A' = bL_set ∪ ((Subtype.val '' A') \ bL_set) :=
      (Set.union_sdiff_cancel hbL_sub).symm
    have hu := PaperLib.SimpleGraph.cutRankPair_union_left_le ceGraph
      bL_set ((Subtype.val '' A') \ bL_set) (Subtype.val '' B')
    rw [← hsplit_A'] at hu
    have h_bL_le1 : PaperLib.SimpleGraph.cutRankPair ceGraph bL_set (Subtype.val '' B') ≤ 1 := by
      change PaperLib.SimpleGraph.cutRankPairOver (ZMod 2) ceGraph bL_set (Subtype.val '' B') ≤ 1
      rw [PaperLib.SimpleGraph.cutRankPairOver_eq_rank]
      exact (Matrix.rank_le_card_height _).trans
        (by rw [bL_set.fintypeCard_eq_ncard, Set.ncard_singleton])
    have h_rest_0 :
        PaperLib.SimpleGraph.cutRankPair ceGraph
          ((Subtype.val '' A') \ bL_set) (Subtype.val '' B') = 0 := by
      change PaperLib.SimpleGraph.cutRankPairOver (ZMod 2) ceGraph
        ((Subtype.val '' A') \ bL_set) (Subtype.val '' B') = 0
      rw [PaperLib.SimpleGraph.cutRankPairOver_eq_rank]
      have hz : PaperLib.SimpleGraph.cutMatrixPair (ZMod 2) ceGraph
          ((Subtype.val '' A') \ bL_set) (Subtype.val '' B') = 0 := by
        ext ⟨u, ⟨⟨w, ⟨p, hp⟩, hw⟩, hnot_bL⟩⟩ ⟨v, ⟨z, ⟨q, hq⟩, hz⟩⟩
        have hu_eq : u = Sum.inr (Sum.inl p) := hw.symm.trans hp
        have hv_eq : v = Sum.inr (Sum.inr q) := hz.symm.trans hq
        have hp_ne : p ≠ ceBridge := fun heq ↦ hnot_bL (by simp [bL_set, hu_eq, heq])
        simp [PaperLib.SimpleGraph.cutMatrixPair_apply, ceGraph, hu_eq, hv_eq, hp_ne]
      rw [hz, Matrix.rank_zero]
    change cutrank ceGraph (Subtype.val '' A') (Subtype.val '' B') ≤ _ at hu
    omega
  -- Both lifted partitions have `cutrank ≥ 140` via a `140 × 140` identity submatrix!
  have hP₁_ge140 :
      140 ≤ cutrank ceGraph (X ∪ ((Subtype.val '' A') ∩ Y)) ((Subtype.val '' B') ∩ Y) := by
    let P₁L := X ∪ ((Subtype.val '' A') ∩ Y)
    let P₁R := (Subtype.val '' B') ∩ Y
    let _ : Fintype P₁R := Fintype.ofFinite P₁R
    change 140 ≤ PaperLib.SimpleGraph.cutRankPairOver (ZMod 2) ceGraph P₁L P₁R
    rw [PaperLib.SimpleGraph.cutRankPairOver_eq_rank]
    let y₀ : CEYIdx := Sum.inl ceBridge
    let rowF : Fin 140 → P₁L := fun i ↦
      if hi : i.val < 139 then
        ⟨Sum.inl (⟨i.val, hi⟩, y₀), Or.inl ⟨(⟨i.val, hi⟩, y₀), rfl⟩⟩
      else
        ⟨Sum.inr (Sum.inl ceBridge), Or.inr ⟨⟨⟨Sum.inr (Sum.inl ceBridge),
          Or.inl ⟨Sum.inl ceBridge, rfl⟩⟩, ⟨ceBridge, rfl⟩, rfl⟩, ⟨Sum.inl ceBridge, rfl⟩⟩⟩
    let colF : Fin 140 → P₁R := fun j ↦
      if hj : j.val < 139 then
        ⟨Sum.inr (Sum.inr (ceAnchor ⟨j.val, hj⟩)),
          ⟨⟨Sum.inr (Sum.inr (ceAnchor ⟨j.val, hj⟩)),
            Or.inl ⟨Sum.inr (ceAnchor ⟨j.val, hj⟩), rfl⟩⟩, ⟨ceAnchor ⟨j.val, hj⟩, rfl⟩, rfl⟩,
          ⟨Sum.inr (ceAnchor ⟨j.val, hj⟩), rfl⟩⟩
      else
        ⟨Sum.inr (Sum.inr ceBridge),
          ⟨⟨Sum.inr (Sum.inr ceBridge), Or.inl ⟨Sum.inr ceBridge, rfl⟩⟩, ⟨ceBridge, rfl⟩, rfl⟩,
          ⟨Sum.inr ceBridge, rfl⟩⟩
    refine le_rank_of_identity_submatrix _ rowF colF ?_
    intro i j
    by_cases hi : i.val < 139 <;> by_cases hj : j.val < 139
    · have hij_iff : (⟨i.val, hi⟩ : Fin 139) = ⟨j.val, hj⟩ ↔ i = j :=
        ⟨fun h ↦ Fin.ext (Fin.mk.inj h), fun h ↦ by cases h; rfl⟩
      simp [rowF, colF, hi, hj, PaperLib.SimpleGraph.cutMatrixPair_apply, ceGraph,
        ceAnchor_injective.eq_iff, eq_comm, hij_iff]
    · have hne : i ≠ j := fun h ↦ hj (h ▸ hi)
      simp [rowF, colF, hi, hj, hne, PaperLib.SimpleGraph.cutMatrixPair_apply, ceGraph,
        (ceAnchor_ne_ceBridge ⟨i.val, hi⟩).symm]
    · have hne : i ≠ j := fun h ↦ hi (h.symm ▸ hj)
      simp [rowF, colF, hi, hj, hne, PaperLib.SimpleGraph.cutMatrixPair_apply, ceGraph,
        ceAnchor_ne_ceBridge ⟨j.val, hj⟩]
    · have hij : i = j := Fin.ext (by omega)
      simp [rowF, colF, hj, hij, PaperLib.SimpleGraph.cutMatrixPair_apply, ceGraph]
  have hP₂_ge140 :
      140 ≤ cutrank ceGraph (X ∪ ((Subtype.val '' B') ∩ Y)) ((Subtype.val '' A') ∩ Y) := by
    let P₂L := X ∪ ((Subtype.val '' B') ∩ Y)
    let P₂R := (Subtype.val '' A') ∩ Y
    let _ : Fintype P₂R := Fintype.ofFinite P₂R
    change 140 ≤ PaperLib.SimpleGraph.cutRankPairOver (ZMod 2) ceGraph P₂L P₂R
    rw [PaperLib.SimpleGraph.cutRankPairOver_eq_rank]
    let y₀ : CEYIdx := Sum.inl ceBridge
    let rowF : Fin 140 → P₂L := fun i ↦
      if hi : i.val < 139 then
        ⟨Sum.inl (⟨i.val, hi⟩, y₀), Or.inl ⟨(⟨i.val, hi⟩, y₀), rfl⟩⟩
      else
        ⟨Sum.inr (Sum.inr ceBridge), Or.inr ⟨⟨⟨Sum.inr (Sum.inr ceBridge),
          Or.inl ⟨Sum.inr ceBridge, rfl⟩⟩, ⟨ceBridge, rfl⟩, rfl⟩, ⟨Sum.inr ceBridge, rfl⟩⟩⟩
    let colF : Fin 140 → P₂R := fun j ↦
      if hj : j.val < 139 then
        ⟨Sum.inr (Sum.inl (ceAnchor ⟨j.val, hj⟩)),
          ⟨⟨Sum.inr (Sum.inl (ceAnchor ⟨j.val, hj⟩)),
            Or.inl ⟨Sum.inl (ceAnchor ⟨j.val, hj⟩), rfl⟩⟩, ⟨ceAnchor ⟨j.val, hj⟩, rfl⟩, rfl⟩,
          ⟨Sum.inl (ceAnchor ⟨j.val, hj⟩), rfl⟩⟩
      else
        ⟨Sum.inr (Sum.inl ceBridge),
          ⟨⟨Sum.inr (Sum.inl ceBridge), Or.inl ⟨Sum.inl ceBridge, rfl⟩⟩, ⟨ceBridge, rfl⟩, rfl⟩,
          ⟨Sum.inl ceBridge, rfl⟩⟩
    refine le_rank_of_identity_submatrix _ rowF colF ?_
    intro i j
    by_cases hi : i.val < 139 <;> by_cases hj : j.val < 139
    · have hij_iff : (⟨i.val, hi⟩ : Fin 139) = ⟨j.val, hj⟩ ↔ i = j :=
        ⟨fun h ↦ Fin.ext (Fin.mk.inj h), fun h ↦ by cases h; rfl⟩
      simp [rowF, colF, hi, hj, PaperLib.SimpleGraph.cutMatrixPair_apply, ceGraph,
        ceAnchor_injective.eq_iff, eq_comm, hij_iff]
    · have hne : i ≠ j := fun h ↦ hj (h ▸ hi)
      simp [rowF, colF, hi, hj, hne, PaperLib.SimpleGraph.cutMatrixPair_apply, ceGraph,
        (ceAnchor_ne_ceBridge ⟨i.val, hi⟩).symm]
    · have hne : i ≠ j := fun h ↦ hi (h.symm ▸ hj)
      simp [rowF, colF, hi, hj, hne, PaperLib.SimpleGraph.cutMatrixPair_apply, ceGraph,
        ceAnchor_ne_ceBridge ⟨j.val, hj⟩]
    · have hij : i = j := Fin.ext (by omega)
      simp [rowF, colF, hj, hij, PaperLib.SimpleGraph.cutMatrixPair_apply, ceGraph]
  exact ⟨CEVtx, inferInstance, 2, ceGraph, τ, X, Y, Xstar, Xstar2, A', B', by omega, hτ, hXY,
    hX_in_τ, by rw [hrk_XY_139]; omega, hwb, hXstar_sub, hrep_star, hrk_star, Set.empty_subset _,
    h2X2_lt, hbal_A'B', hA'_ne, hB'_ne, hrk_H'_lt, by omega⟩

/-- **Theorem 1.1 at `r = 1` (`\label{thm:main}`, `main.tex:109–112`)**: For every finite simple
graph `G`, if `72 * 1 ≤ graphRankwidth G` (in fact `1 ≤ graphRankwidth G` suffices), then `G`
contains an induced subgraph `G.induce U` with `1 ≤ minBalCutRank (G.induce U)`. -/
theorem thm_main_r_eq_one [Finite V] (G : SimpleGraph V) (hrw : 1 ≤ graphRankwidth G) :
    ∃ U : Set V, 1 ≤ minBalCutRank (G.induce U) := by
  have hne_bot : G ≠ ⊥ := fun hbot ↦ by
    change 1 ≤ G.rankwidth at hrw
    rw [hbot, SimpleGraph.rankwidth_bot] at hrw
    omega
  have hex_adj : ∃ u v : V, G.Adj u v := by
    by_contra hnone
    push Not at hnone
    exact hne_bot (SimpleGraph.ext (funext₂ fun u v ↦ propext (iff_of_false (hnone u v) id)))
  obtain ⟨u, v, huv⟩ := hex_adj
  let U : Set V := {u, v}
  have hU_card : U.ncard = 2 := Set.ncard_pair huv.ne
  refine ⟨U, ?_⟩
  obtain ⟨A, B, hbal, heq⟩ :=
    PaperLib.SimpleGraph.exists_isBalancedBipartition_cutRankPair_eq (G.induce U)
      (by rw [Nat.card_coe_set_eq, hU_card])
  change 1 ≤ PaperLib.SimpleGraph.minBalancedCutRank (G.induce U)
  rw [← heq,
    PaperLib.SimpleGraph.cutRankPair_eq_cutRank_of_isCompl (G.induce U) hbal.1 hbal.2.1]
  by_contra h0
  have hr0 : (G.induce U).cutRank A = 0 := by omega
  obtain ⟨hA_lo, hA_hi, _, _⟩ :=
    (PaperLib.SimpleGraph.isBalancedBipartition_iff_lower_and_upper.mp hbal).2.2
  rw [Nat.card_coe_set_eq, hU_card] at hA_lo hA_hi
  have hA1 : A.ncard = 1 := by omega
  let uU : U := ⟨u, Set.mem_insert u {v}⟩
  let vU : U := ⟨v, Set.mem_insert_of_mem u (Set.mem_singleton v)⟩
  have hneU : uU ≠ vU := Subtype.coe_ne_coe.mp huv.ne
  by_cases huA : uU ∈ A <;> by_cases hvA : vU ∈ A
  · have hpair : ({uU, vU} : Set U) ⊆ A := by rintro x (rfl | rfl) <;> assumption
    have hc := Set.ncard_le_ncard hpair (Set.toFinite A)
    rw [Set.ncard_pair hneU, hA1] at hc
    omega
  · exact SimpleGraph.cutRank_eq_zero_iff.mp hr0 uU huA vU hvA huv
  · exact SimpleGraph.cutRank_eq_zero_iff.mp hr0 vU hvA uU huA huv.symm
  · obtain ⟨x, hxA⟩ := Set.nonempty_of_ncard_ne_zero (by omega : A.ncard ≠ 0)
    rcases x.2 with hxu | hxv
    · exact huA ((show x = uU from Subtype.ext hxu) ▸ hxA)
    · exact hvA ((show x = vU from Subtype.ext (Set.mem_singleton_iff.mp hxv)) ▸ hxA)

end Section4_3_LiftingAndMain

end Papers.arxiv_2511_13528
