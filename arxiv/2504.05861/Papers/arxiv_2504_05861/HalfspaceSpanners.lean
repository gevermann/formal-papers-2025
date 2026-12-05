module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sujoy Bhore, Timothy M. Chan, Zhengcheng
   Huang, Shakhar Smorodinsky, Csaba D. Toth, "Sparse Bounded Hop-Spanners for Geometric
   Intersection Graphs", arXiv:2504.05861, https://arxiv.org/abs/2504.05861. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05861.Defs

import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2504_05861.Elementary
import Papers.arxiv_2504_05861.HalfspaceVC
import Papers.arxiv_2504_05861.ShallowCutting

/-!
# Sections 2.4, 3.1 & 3.2: Point–Halfspace and Ball Hop-Spanners

This module proves all point–halfspace and ball spanner theorems of Bhore–Chan–Huang–Smorodinsky–
Toth (`arXiv:2504.05861`):

* `thm_3hop_halfspace` (`thm:3hop:halfspace`, `main.tex:508`): 3-hop spanners of size
  `O^*(n^{(3⌊D/2⌋ - 2) / (2⌊D/2⌋ - 1)})` for `n` points and `n` halfspaces in `ℝ^D` (`D ≥ 2`).
* `cor_3hop_ball` (`cor:3hop:ball`, `main.tex:564`): 3-hop spanners of size
  `O^*(n^{(3⌊d/2⌋ + 1) / (2⌊d/2⌋ + 1)})` for bipartite intersection graphs of `n` red and `n`
  blue balls in `ℝ^d` (including explicit `O^*(n^{4/3})` for `d = 3` and `O^*(n^{7/5})` for
  `d ∈ {4, 5}`).
* `thm_2hop_halfspace` (`thm:2hop:halfspace`, `main.tex:632`): 2-hop spanners of size
  `O^*(n^{(3⌊D/2⌋ - 2) / (2⌊D/2⌋ - 1)})` when the point side forms a clique.
* `thm_2hop_fat_halfspace` (`thm:2hop:fat:halfspace`, `main.tex:725`): 2-hop spanners of the same
  size for intersection graphs of `n` fat objects in `ℝ^d` whose intersection relation is realized
  by points and halfspaces in `ℝ^D`.
* `cor_2hop_ball` (`cor:2hop:ball`, `main.tex:736`): 2-hop spanners of size
  `O^*(n^{(3⌊d/2⌋ + 1) / (2⌊d/2⌋ + 1)})` for intersection graphs of `n` balls in `ℝ^d`
  (including explicit `O^*(n^{4/3})` for `d = 3` and `O^*(n^{7/5})` for `d ∈ {4, 5}`).

## Main results

* `thm_3hop_halfspace`, `cor_3hop_ball`, `thm_2hop_halfspace`, `thm_2hop_fat_halfspace`,
  `cor_2hop_ball`.
-/

public section

namespace Papers.arxiv_2504_05861

open SimpleGraph

/-! ### 1. Shared Graph & Chunk-Partition Helpers -/

/-- Partition any finset `A` into chunks of size at most `B` (`1 ≤ B`), yielding at most
`A.card / B + 1` chunks. -/
lemma exists_finset_chunks {α : Type*} (A : Finset α) {B : ℕ}
    (hB : 1 ≤ B) :
    ∃ chunks : List (Finset α),
      (∀ c ∈ chunks, c ⊆ A ∧ c.card ≤ B) ∧
      (∀ a ∈ A, ∃ c ∈ chunks, a ∈ c) ∧
      chunks.length ≤ A.card / B + 1 := by
  classical
  have hrec : ∀ (n : ℕ) (S : Finset α), S.card = n →
      ∃ chunks : List (Finset α),
        (∀ c ∈ chunks, c ⊆ S ∧ c.card ≤ B) ∧
        (∀ a ∈ S, ∃ c ∈ chunks, a ∈ c) ∧
        chunks.length ≤ n / B + 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro S hS
      by_cases hle : n ≤ B
      · refine ⟨[S], fun c hc ↦ ?_, fun a ha ↦ ⟨S, by simp, ha⟩, by simp⟩
        rw [List.mem_singleton] at hc; subst hc; exact ⟨Finset.Subset.rfl, by omega⟩
      · push Not at hle
        obtain ⟨C, hCS, hCcard⟩ := Finset.exists_subset_card_eq (by omega : B ≤ S.card)
        let R := S \ C
        have hRcard : R.card = n - B := by
          have := Finset.card_sdiff_add_card_eq_card hCS
          dsimp only [R]; omega
        obtain ⟨rest, hrest_sub, hrest_cov, hrest_len⟩ := ih (n - B) (by omega) R hRcard
        refine ⟨C :: rest, ?_, ?_, ?_⟩
        · intro c hc
          rw [List.mem_cons] at hc
          rcases hc with rfl | hcr
          · exact ⟨hCS, by omega⟩
          · exact ⟨(hrest_sub c hcr).1.trans Finset.sdiff_subset, (hrest_sub c hcr).2⟩
        · intro a ha
          by_cases haC : a ∈ C
          · exact ⟨C, List.mem_cons_self, haC⟩
          · obtain ⟨c, hcr, hac⟩ := hrest_cov a (Finset.mem_sdiff.mpr ⟨ha, haC⟩)
            exact ⟨c, List.mem_cons_of_mem C hcr, hac⟩
        · simp only [List.length_cons]
          have hdiv : (n - B) / B + 1 = n / B := by
            have h1 : n = (n - B) + B := by omega
            conv_rhs => rw [h1, Nat.add_div_right _ (by omega : 0 < B)]
          omega
  exact hrec A.card A rfl

/-- Union of a list of subgraphs of `G`, bounding edge count by the sum of individual edge counts
and preserving hop distances whenever every edge of `G` is covered by at least one piece. -/
lemma isHopSpanner_list_sup {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (Hs : List (SimpleGraph V))
    (hsub : ∀ H ∈ Hs, H ≤ G)
    (hcov : ∀ u v : V, G.Adj u v →
      ∃ H ∈ Hs, ∃ p : H.Walk u v, p.length ≤ k) :
    ∃ H : SimpleGraph V,
      IsHopSpanner G k H ∧
      H.edgeSet.ncard ≤ (Hs.map fun H ↦ H.edgeSet.ncard).sum := by
  classical
  let Htot : SimpleGraph V := Hs.foldr (· ⊔ ·) ⊥
  have hmem_le : ∀ (L : List (SimpleGraph V)) (H : SimpleGraph V),
      H ∈ L → H ≤ L.foldr (· ⊔ ·) ⊥ := by
    intro L H hH
    induction L with
    | nil => exact (List.not_mem_nil hH).elim
    | cons A rest ih =>
      rw [List.foldr_cons]
      rcases List.mem_cons.mp hH with rfl | hrest
      · exact le_sup_left
      · exact (ih hrest).trans le_sup_right
  have htot_le : ∀ (L : List (SimpleGraph V)),
      (∀ H ∈ L, H ≤ G) → L.foldr (· ⊔ ·) ⊥ ≤ G := by
    intro L hL
    induction L with
    | nil => exact bot_le
    | cons A rest ih =>
      rw [List.foldr_cons]
      exact sup_le (hL A List.mem_cons_self) (ih fun H hH ↦ hL H (List.mem_cons_of_mem A hH))
  have hcard_le : ∀ (L : List (SimpleGraph V)),
      (L.foldr (· ⊔ ·) ⊥).edgeSet.ncard ≤ (L.map fun H ↦ H.edgeSet.ncard).sum := by
    intro L
    induction L with
    | nil => simp
    | cons A rest ih =>
      rw [List.foldr_cons, List.map_cons, List.sum_cons, SimpleGraph.edgeSet_sup]
      exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)
  refine ⟨Htot, ?_, hcard_le Hs⟩
  rw [isHopSpanner_iff_walk]
  refine ⟨htot_le Hs hsub, fun u v huv ↦ ?_⟩
  obtain ⟨H, hH, p, hp⟩ := hcov u v huv
  exact ⟨p.map (SimpleGraph.Hom.ofLE (hmem_le Hs H hH)), by simpa using hp⟩

/-- Lifting a spanner on `A ⊕ B` (subsets `A ⊆ U`, `B ⊆ V`) into a subgraph of `U ⊕ V` with no
extra edges. -/
lemma lift_bipartite_spanner {U V : Type*}
    {G : SimpleGraph (U ⊕ V)} {A : Finset U} {B : Finset V} {k : ℕ}
    {Hsub : SimpleGraph (A ⊕ B)}
    (hle : ∀ x y : A ⊕ B, Hsub.Adj x y → G.Adj (Sum.map Subtype.val Subtype.val x)
      (Sum.map Subtype.val Subtype.val y)) :
    ∃ H : SimpleGraph (U ⊕ V),
      H ≤ G ∧
      H.edgeSet.ncard ≤ Hsub.edgeSet.ncard ∧
      ∀ (x y : A ⊕ B), (∃ p : Hsub.Walk x y, p.length ≤ k) →
        ∃ p : H.Walk (Sum.map Subtype.val Subtype.val x) (Sum.map Subtype.val Subtype.val y),
          p.length ≤ k := by
  classical
  let f : A ⊕ B → U ⊕ V := Sum.map Subtype.val Subtype.val
  let H : SimpleGraph (U ⊕ V) := Hsub.map f
  have hHG : H ≤ G := by
    intro u v huv
    obtain ⟨_, x, y, hxy, rfl, rfl⟩ := huv
    exact hle x y hxy
  have hcard : H.edgeSet.ncard ≤ Hsub.edgeSet.ncard := by
    have hsub : H.edgeSet ⊆ Sym2.map f '' Hsub.edgeSet := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        obtain ⟨_, x, y, hxy, rfl, rfl⟩ := he
        exact ⟨s(x, y), hxy, rfl⟩
    exact (Set.ncard_le_ncard hsub ((Set.toFinite _).image _)).trans
      (Set.ncard_image_le (Set.toFinite _))
  refine ⟨H, hHG, hcard, fun x y ⟨p, hp⟩ ↦ ?_⟩
  let hom : Hsub →g H :=
    { toFun := f
      map_rel' := fun {a b} hab ↦ ⟨(hle a b hab).ne, a, b, hab, rfl, rfl⟩ }
  exact ⟨p.map hom, by simpa using hp⟩

/-- 3-hop spanner for a biclique `A × B` inside a bipartite graph `G` on `U ⊕ V`: two stars
(at most `A.card + B.card` edges) cover every `(inl a, inr b)` and `(inr b, inl a)` in `≤ 3`
hops. -/
private lemma exists_biclique_threeHop_piece {U V : Type*}
    {G : SimpleGraph (U ⊕ V)} (A : Finset U) (B : Finset V)
    (hbic : ∀ a ∈ A, ∀ b ∈ B, G.Adj (Sum.inl a) (Sum.inr b)) :
    ∃ H : SimpleGraph (U ⊕ V),
      H ≤ G ∧
      H.edgeSet.ncard ≤ A.card + B.card ∧
      ∀ a ∈ A, ∀ b ∈ B,
        (∃ p : H.Walk (Sum.inl a) (Sum.inr b), p.length ≤ 3) ∧
        (∃ p : H.Walk (Sum.inr b) (Sum.inl a), p.length ≤ 3) := by
  classical
  by_cases hA : A.Nonempty
  · by_cases hB : B.Nonempty
    · obtain ⟨a₀, ha₀⟩ := hA
      obtain ⟨b₀, hb₀⟩ := hB
      let E : Finset (Sym2 (U ⊕ V)) :=
        (A.image fun a ↦ s(Sum.inl a, Sum.inr b₀)) ∪
        (B.image fun b ↦ s(Sum.inl a₀, Sum.inr b))
      let H : SimpleGraph (U ⊕ V) := SimpleGraph.fromEdgeSet (E : Set (Sym2 (U ⊕ V)))
      have hE_sub : ∀ e ∈ E, e ∈ G.edgeSet := by
        intro e he
        rcases Finset.mem_union.mp he with h1 | h2
        · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h1; exact hbic a ha b₀ hb₀
        · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h2; exact hbic a₀ ha₀ b hb
      have hHG : H ≤ G := fun x y hxy ↦ hE_sub s(x, y) (Finset.mem_coe.mp hxy.1)
      have hcard : H.edgeSet.ncard ≤ A.card + B.card := by
        have hsub : H.edgeSet ⊆ (E : Set (Sym2 (U ⊕ V))) := fun e he ↦ by
          induction e using Sym2.ind with | _ x y => exact he.1
        calc H.edgeSet.ncard ≤ (E : Set (Sym2 (U ⊕ V))).ncard :=
              Set.ncard_le_ncard hsub (Finset.finite_toSet E)
          _ = E.card := Set.ncard_coe_finset E
          _ ≤ (A.image fun a ↦ s(Sum.inl a, Sum.inr b₀)).card +
              (B.image fun b ↦ s(Sum.inl a₀, Sum.inr b)).card := Finset.card_union_le _ _
          _ ≤ A.card + B.card := add_le_add Finset.card_image_le Finset.card_image_le
      refine ⟨H, hHG, hcard, fun a ha b hb ↦ ?_⟩
      have h1 : H.Adj (Sum.inl a) (Sum.inr b₀) :=
        ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩),
          (hbic a ha b₀ hb₀).ne⟩
      have h2 : H.Adj (Sum.inr b₀) (Sum.inl a₀) :=
        ⟨by
          change s(Sum.inr b₀, Sum.inl a₀) ∈ (E : Set (Sym2 (U ⊕ V)))
          rw [Sym2.eq_swap]
          exact Finset.mem_coe.mpr
            (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a₀, ha₀, rfl⟩)),
          (hbic a₀ ha₀ b₀ hb₀).symm.ne⟩
      have h3 : H.Adj (Sum.inl a₀) (Sum.inr b) :=
        ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, hb, rfl⟩),
          (hbic a₀ ha₀ b hb).ne⟩
      let w : H.Walk (Sum.inl a) (Sum.inr b) := Walk.cons h1 (Walk.cons h2 (Walk.cons h3 .nil))
      exact ⟨⟨w, by simp [w]⟩, ⟨w.reverse, by simp [w]⟩⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hB
      exact ⟨⊥, bot_le, by simp, fun _ _ b hb ↦ (hB ▸ hb |> Finset.notMem_empty _).elim⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hA
    exact ⟨⊥, bot_le, by simp, fun a ha _ _ ↦ (hA ▸ ha |> Finset.notMem_empty _).elim⟩

/-- 2-hop spanner for a biclique `A × B` inside a one-sided clique graph `G` on `U ⊕ V` (where `A`
is a clique in `G`): one star centered at `a₀ ∈ A` (`≤ A.card + B.card` edges) covers every
`(inl a, inr b)` and `(inr b, inl a)` in `≤ 2` hops. -/
lemma exists_biclique_twoHop_piece {U V : Type*}
    {G : SimpleGraph (U ⊕ V)} (A : Finset U) (B : Finset V)
    (hclique : ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ ≠ a₂ → G.Adj (Sum.inl a₁) (Sum.inl a₂))
    (hbic : ∀ a ∈ A, ∀ b ∈ B, G.Adj (Sum.inl a) (Sum.inr b)) :
    ∃ H : SimpleGraph (U ⊕ V),
      H ≤ G ∧
      H.edgeSet.ncard ≤ A.card + B.card ∧
      ∀ a ∈ A, ∀ b ∈ B,
        (∃ p : H.Walk (Sum.inl a) (Sum.inr b), p.length ≤ 2) ∧
        (∃ p : H.Walk (Sum.inr b) (Sum.inl a), p.length ≤ 2) := by
  classical
  by_cases hA : A.Nonempty
  · obtain ⟨a₀, ha₀⟩ := hA
    let E : Finset (Sym2 (U ⊕ V)) :=
      ((A.erase a₀).image fun a ↦ s(Sum.inl a, Sum.inl a₀)) ∪
      (B.image fun b ↦ s(Sum.inl a₀, Sum.inr b))
    let H : SimpleGraph (U ⊕ V) := SimpleGraph.fromEdgeSet (E : Set (Sym2 (U ⊕ V)))
    have hE_sub : ∀ e ∈ E, e ∈ G.edgeSet := by
      intro e he
      rcases Finset.mem_union.mp he with h1 | h2
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h1
        exact hclique a (Finset.mem_of_mem_erase ha) a₀ ha₀ (Finset.ne_of_mem_erase ha)
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h2; exact hbic a₀ ha₀ b hb
    have hHG : H ≤ G := fun x y hxy ↦ hE_sub s(x, y) (Finset.mem_coe.mp hxy.1)
    have hcard : H.edgeSet.ncard ≤ A.card + B.card := by
      have hsub : H.edgeSet ⊆ (E : Set (Sym2 (U ⊕ V))) := fun e he ↦ by
        induction e using Sym2.ind with | _ x y => exact he.1
      calc H.edgeSet.ncard ≤ (E : Set (Sym2 (U ⊕ V))).ncard :=
            Set.ncard_le_ncard hsub (Finset.finite_toSet E)
        _ = E.card := Set.ncard_coe_finset E
        _ ≤ ((A.erase a₀).image fun a ↦ s(Sum.inl a, Sum.inl a₀)).card +
            (B.image fun b ↦ s(Sum.inl a₀, Sum.inr b)).card := Finset.card_union_le _ _
        _ ≤ (A.erase a₀).card + B.card := add_le_add Finset.card_image_le Finset.card_image_le
        _ ≤ A.card + B.card := Nat.add_le_add_right (Finset.card_erase_le) _
    refine ⟨H, hHG, hcard, fun a ha b hb ↦ ?_⟩
    have h2 : H.Adj (Sum.inl a₀) (Sum.inr b) :=
      ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, hb, rfl⟩), (hbic a₀ ha₀ b hb).ne⟩
    by_cases hae : a = a₀
    · subst hae
      exact ⟨⟨h2.toWalk, by simp⟩, ⟨h2.symm.toWalk, by simp⟩⟩
    · have h1 : H.Adj (Sum.inl a) (Sum.inl a₀) :=
        ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, Finset.mem_erase.mpr ⟨hae, ha⟩, rfl⟩),
          (hclique a ha a₀ ha₀ hae).ne⟩
      let w : H.Walk (Sum.inl a) (Sum.inr b) := Walk.cons h1 (Walk.cons h2 .nil)
      exact ⟨⟨w, by simp [w]⟩, ⟨w.reverse, by simp [w]⟩⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hA
    exact ⟨⊥, bot_le, by simp, fun a ha _ _ ↦ (hA ▸ ha |> Finset.notMem_empty _).elim⟩

/-! ### 2. Shared Asymmetric Recurrence Parameter Choice -/

/-- Choosing the constant branching parameter `r ≥ 2` for the point–halfspace shallow-cutting
recurrence so that the recursive contraction factor `(K0 * (Nat.log 2 r + 1)^D) * r^{-((k+1)ε/2)}`
is at most `1 / 2`. -/
lemma exists_contraction_r (D K0 : ℕ) (hD : 2 ≤ D) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℕ, 2 ≤ r ∧
      ((K0 : ℝ) * ((Nat.log 2 r + 1 : ℕ) : ℝ) ^ D) *
        (r : ℝ) ^ (-((((D / 2 : ℕ) : ℝ) + 1) * ε / 2)) ≤ 1 / 2 := by
  let k : ℕ := D / 2
  let δ : ℝ := ((k : ℝ) + 1) * ε / 2
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  -- Choose `s : ℕ` large enough that `r = 2 ^ s` beats `2 * K0 * (s + 1) ^ D` via `2^{δ s}`!
  -- Using `Real.add_one_le_exp`: `2^{δ s / (D + 1)} ≥ 1 + (δ * log 2 / (D + 1)) * s`, so raising
  -- to the `(D + 1)`-th power gives `2^{δ s} ≥ ((δ * log 2 / (D + 1)) * s)^{D + 1}`!
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c : ℝ := δ * Real.log 2 / ((D + 1 : ℕ) : ℝ)
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  let s : ℕ := Nat.ceil ((2 * (K0 : ℝ) + 2) * (2 / c) ^ (D + 1)) + 2
  have hs_ge2 : 2 ≤ s := by dsimp only [s]; omega
  let r : ℕ := 2 ^ s
  have hr_ge2 : 2 ≤ r := by
    have : 2 ^ 1 ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) (by omega)
    simpa [r] using this
  refine ⟨r, hr_ge2, ?_⟩
  have hlogr : Nat.log 2 r = s := Nat.log_pow (by norm_num) s
  rw [hlogr]
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  rw [Real.rpow_neg hr_pos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hr_pos _)]
  -- Show `2 * K0 * (s + 1)^D ≤ (2^s)^δ`.
  have hbase : (c * (s : ℝ)) ^ (D + 1) ≤ (r : ℝ) ^ δ := by
    have h1 : c * (s : ℝ) ≤ Real.exp (c * (s : ℝ)) := by
      linarith [Real.add_one_le_exp (c * (s : ℝ))]
    have hpow : (c * (s : ℝ)) ^ (D + 1) ≤ Real.exp (c * (s : ℝ)) ^ (D + 1) :=
      pow_le_pow_left₀ (by positivity) h1 (D + 1)
    have hexp_eq : Real.exp (c * (s : ℝ)) ^ (D + 1) = (r : ℝ) ^ δ := by
      rw [← Real.exp_nat_mul]
      have harg : ((D + 1 : ℕ) : ℝ) * (c * (s : ℝ)) = δ * Real.log (r : ℝ) := by
        have hrR : (r : ℝ) = (2 : ℝ) ^ s := by dsimp only [r]; push_cast; rfl
        rw [hrR, Real.log_pow]
        dsimp only [c]
        field_simp [(show ((D + 1 : ℕ) : ℝ) ≠ 0 by positivity)]
      rw [harg, mul_comm, ← Real.rpow_def_of_pos hr_pos]
    exact hpow.trans_eq hexp_eq
  have hs_le : ((s + 1 : ℕ) : ℝ) ≤ 2 * (s : ℝ) := by
    have : s + 1 ≤ 2 * s := by omega
    exact_mod_cast this
  have hs_big : (2 * (K0 : ℝ) + 2) * (2 / c) ^ (D + 1) ≤ (s : ℝ) :=
    (Nat.le_ceil _).trans (by dsimp only [s]; push_cast; linarith)
  have h1 : (2 * (K0 : ℝ) + 2) * (2 * (s : ℝ)) ^ D ≤ (c * (s : ℝ)) ^ (D + 1) := by
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
    have hmul := mul_le_mul_of_nonneg_right hs_big (pow_nonneg hc_pos.le (D + 1))
    have hpow_cancel : (2 / c) ^ (D + 1) * c ^ (D + 1) = (2 : ℝ) ^ (D + 1) := by
      rw [← mul_pow, div_mul_cancel₀ _ hc_pos.ne']
    have hdiv : (2 * (K0 : ℝ) + 2) * (2 / c) ^ (D + 1) * c ^ (D + 1) ≤
        (s : ℝ) * c ^ (D + 1) := by simpa [mul_assoc] using hmul
    rw [mul_assoc, hpow_cancel] at hdiv
    have h2D : (2 : ℝ) ^ D ≤ (2 : ℝ) ^ (D + 1) :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_succ D)
    have h1a : (2 * (K0 : ℝ) + 2) * (2 : ℝ) ^ D ≤ (s : ℝ) * c ^ (D + 1) := by
      have hnn : 0 ≤ 2 * (K0 : ℝ) + 2 := by positivity
      exact (mul_le_mul_of_nonneg_left h2D hnn).trans hdiv
    have hmul_s : (2 * (K0 : ℝ) + 2) * (2 : ℝ) ^ D * (s : ℝ) ^ D ≤
        (s : ℝ) * c ^ (D + 1) * (s : ℝ) ^ D :=
      mul_le_mul_of_nonneg_right h1a (pow_nonneg hs_pos.le D)
    calc (2 * (K0 : ℝ) + 2) * (2 * (s : ℝ)) ^ D
        = (2 * (K0 : ℝ) + 2) * (2 : ℝ) ^ D * (s : ℝ) ^ D := by rw [mul_pow]; ring
      _ ≤ (s : ℝ) * c ^ (D + 1) * (s : ℝ) ^ D := hmul_s
      _ = (c * (s : ℝ)) ^ (D + 1) := by rw [mul_pow, pow_succ (s : ℝ)]; ring
  have h2 : (K0 : ℝ) * ((s + 1 : ℕ) : ℝ) ^ D ≤ (1 / 2 : ℝ) * (c * (s : ℝ)) ^ (D + 1) := by
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) hs_le D
    have h3 : (2 * (K0 : ℝ)) * ((s + 1 : ℕ) : ℝ) ^ D ≤
        (2 * (K0 : ℝ) + 2) * (2 * (s : ℝ)) ^ D := by
      have hK : 2 * (K0 : ℝ) ≤ 2 * (K0 : ℝ) + 2 := by linarith
      exact mul_le_mul hK hpow (by positivity) (by positivity)
    linarith
  linarith [h2.trans (mul_le_mul_of_nonneg_left hbase (by norm_num : (0 : ℝ) ≤ 1 / 2))]

/-- Key exponent balance inequalities for `k = D / 2 ≥ 1`, `α = (2k-2)/(2k-1) + ε/2`,
`β = k/(2k-1) + ε/2`. -/
lemma halfspace_exponent_identities {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    let α : ℝ := (2 * (k : ℝ) - 2) / (2 * (k : ℝ) - 1) + ε / 2
    let β : ℝ := (k : ℝ) / (2 * (k : ℝ) - 1) + ε / 2
    0 < α ∧ 0 < β ∧
    α + β = (3 * (k : ℝ) - 2) / (2 * (k : ℝ) - 1) + ε ∧
    (∀ M N : ℝ, 1 ≤ M → 1 ≤ N → N ≤ M ^ 2 → N ≤ M ^ α * N ^ β) ∧
    (∀ M N : ℝ, 1 ≤ M → 1 ≤ N → M ≤ N ^ k → M ≤ M ^ α * N ^ β) ∧
    (∀ r : ℝ, 0 < r → (r ^ k) ^ (-α) * r ^ (-β) = r ^ (-((k : ℝ) + 1) * ε / 2 - (k : ℝ))) := by
  intro α β
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hden_pos : 0 < 2 * (k : ℝ) - 1 := by linarith
  have hα_pos : 0 < α := by
    dsimp only [α]
    have : 0 ≤ (2 * (k : ℝ) - 2) / (2 * (k : ℝ) - 1) := div_nonneg (by linarith) hden_pos.le
    linarith
  have hβ_pos : 0 < β := by dsimp only [β]; positivity
  refine ⟨hα_pos, hβ_pos, ?_, ?_, ?_, ?_⟩
  · dsimp only [α, β]; field_simp [hden_pos.ne']; ring
  · intro M N hM hN hNM2
    have hM_pos : 0 < M := by linarith
    have hN_pos : 0 < N := by linarith
    have h1 : N ^ ((1 : ℝ) / 2) ≤ M := by
      have := Real.rpow_le_rpow hN_pos.le hNM2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_natCast M 2, ← Real.rpow_mul hM_pos.le] at this
      simpa using this
    have hα0 : (2 * (k : ℝ) - 2) / (2 * (k : ℝ) - 1) ≤ α := by dsimp only [α]; linarith
    have hβ0 : (k : ℝ) / (2 * (k : ℝ) - 1) ≤ β := by dsimp only [β]; linarith
    have hα0_nn : 0 ≤ (2 * (k : ℝ) - 2) / (2 * (k : ℝ) - 1) := div_nonneg (by linarith) hden_pos.le
    calc N = N ^ (1 : ℝ) := (Real.rpow_one N).symm
      _ = N ^ ((1 / 2 : ℝ) * ((2 * (k : ℝ) - 2) / (2 * (k : ℝ) - 1)) +
              (k : ℝ) / (2 * (k : ℝ) - 1)) := by
          congr 1; field_simp [hden_pos.ne']; ring
      _ = (N ^ ((1 : ℝ) / 2)) ^ ((2 * (k : ℝ) - 2) / (2 * (k : ℝ) - 1)) *
            N ^ ((k : ℝ) / (2 * (k : ℝ) - 1)) := by
          rw [Real.rpow_add hN_pos, Real.rpow_mul hN_pos.le]
      _ ≤ M ^ ((2 * (k : ℝ) - 2) / (2 * (k : ℝ) - 1)) *
            N ^ ((k : ℝ) / (2 * (k : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (Real.rpow_nonneg hN_pos.le _) h1 hα0_nn)
            (Real.rpow_nonneg hN_pos.le _)
      _ ≤ M ^ α * N ^ β :=
          mul_le_mul (Real.rpow_le_rpow_of_exponent_le hM hα0)
            (Real.rpow_le_rpow_of_exponent_le hN hβ0)
            (Real.rpow_nonneg hN_pos.le _) (Real.rpow_nonneg hM_pos.le _)
  · intro M N hM hN hMNk
    have hM_pos : 0 < M := by linarith
    have hN_pos : 0 < N := by linarith
    have h1 : M ^ ((1 : ℝ) / (k : ℝ)) ≤ N := by
      have := Real.rpow_le_rpow hM_pos.le hMNk (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
      rw [← Real.rpow_natCast N k, ← Real.rpow_mul hN_pos.le,
        mul_one_div_cancel (by positivity : (k : ℝ) ≠ 0), Real.rpow_one] at this
      exact this
    have hα0 : (2 * (k : ℝ) - 2) / (2 * (k : ℝ) - 1) ≤ α := by dsimp only [α]; linarith
    have hβ0 : (k : ℝ) / (2 * (k : ℝ) - 1) ≤ β := by dsimp only [β]; linarith
    have hβ0_nn : 0 ≤ (k : ℝ) / (2 * (k : ℝ) - 1) := by positivity
    calc M = M ^ (1 : ℝ) := (Real.rpow_one M).symm
      _ = M ^ ((2 * (k : ℝ) - 2) / (2 * (k : ℝ) - 1) +
              (1 / (k : ℝ)) * ((k : ℝ) / (2 * (k : ℝ) - 1))) := by
          congr 1; field_simp [hden_pos.ne', (show (k : ℝ) ≠ 0 by positivity)]; ring
      _ = M ^ ((2 * (k : ℝ) - 2) / (2 * (k : ℝ) - 1)) *
            (M ^ ((1 : ℝ) / (k : ℝ))) ^ ((k : ℝ) / (2 * (k : ℝ) - 1)) := by
          rw [Real.rpow_add hM_pos, Real.rpow_mul hM_pos.le]
      _ ≤ M ^ ((2 * (k : ℝ) - 2) / (2 * (k : ℝ) - 1)) *
            N ^ ((k : ℝ) / (2 * (k : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (Real.rpow_nonneg hM_pos.le _) h1 hβ0_nn)
            (Real.rpow_nonneg hM_pos.le _)
      _ ≤ M ^ α * N ^ β :=
          mul_le_mul (Real.rpow_le_rpow_of_exponent_le hM hα0)
            (Real.rpow_le_rpow_of_exponent_le hN hβ0)
            (Real.rpow_nonneg hN_pos.le _) (Real.rpow_nonneg hM_pos.le _)
  · intro r hr
    rw [← Real.rpow_natCast r k, ← Real.rpow_mul hr.le, ← Real.rpow_add hr]
    congr 1
    dsimp only [α, β]
    have hfrac : -((k : ℝ) * ((2 * (k : ℝ) - 2) / (2 * (k : ℝ) - 1))) -
        (k : ℝ) / (2 * (k : ℝ) - 1) = -(k : ℝ) := by
      have h1 : (-(k : ℝ) * (2 * (k : ℝ) - 2) - (k : ℝ)) / (2 * (k : ℝ) - 1) = -(k : ℝ) := by
        rw [div_eq_iff hden_pos.ne']; ring
      calc -((k : ℝ) * ((2 * (k : ℝ) - 2) / (2 * (k : ℝ) - 1))) - (k : ℝ) / (2 * (k : ℝ) - 1)
          = (-(k : ℝ) * (2 * (k : ℝ) - 2) - (k : ℝ)) / (2 * (k : ℝ) - 1) := by ring
        _ = -(k : ℝ) := h1
    linarith

/-! ### 3. Theorem 2.6: 3-Hop Spanners for Points and Halfspaces (`main.tex:508`) -/

/-- Step 1 of the asymmetric halfspace 3-hop spanner: using a `(1 / tnet)`-net `Nnet ⊆ Fin m`,
build a subgraph `H1 ≤ G` of at most `n + 2 * m * NnetBound` edges covering every incidence `(i, j)`
with a deep halfspace `j` (containing `≥ m / tnet` points) in `≤ 3` hops. -/
private lemma exists_deep_threeHop_piece {D m n : ℕ} (hm1 : 1 ≤ m)
    (P : Fin m → (Fin D → ℝ)) (S : Fin n → Halfspace D)
    {tnet : ℝ} (htnet_ge1 : 1 ≤ tnet) :
    let NnetBound : ℝ := 8 * tnet * ((D + 1 : ℝ) * Real.log (48 * tnet) + Real.log 8) + 2
    ∃ H1 : SimpleGraph (Fin m ⊕ Fin n),
      H1 ≤ (bipartiteGraph fun i j ↦ P i ∈ (S j).toSet) ∧
      (H1.edgeSet.ncard : ℝ) ≤ (n : ℝ) + 2 * (m : ℝ) * NnetBound ∧
      ∀ (i : Fin m) (j : Fin n),
        (m : ℝ) / tnet ≤ (({i' : Fin m | P i' ∈ (S j).toSet}).ncard : ℝ) →
        P i ∈ (S j).toSet →
          (∃ p : H1.Walk (Sum.inl i) (Sum.inr j), p.length ≤ 3) ∧
          (∃ p : H1.Walk (Sum.inr j) (Sum.inl i), p.length ≤ 3) := by
  classical
  intro NnetBound
  let G := bipartiteGraph fun i : Fin m ↦ fun j : Fin n ↦ P i ∈ (S j).toSet
  obtain ⟨Nnet, hNnet_card, hNnet_hit⟩ := exists_halfspace_epsNet hm1 P htnet_ge1
  let isDeep : Fin n → Prop := fun j ↦
    (m : ℝ) / tnet ≤ (({i : Fin m | P i ∈ (S j).toSet}).ncard : ℝ)
  let deepFin : Finset (Fin n) := Finset.univ.filter isDeep
  have hdeep_hit : ∀ j ∈ deepFin, ∃ i ∈ Nnet, P i ∈ (S j).toSet := fun j hj ↦
    hNnet_hit (S j) (Finset.mem_filter.mp hj).2
  let eDeep : Finset (Sym2 (Fin m ⊕ Fin n)) :=
    deepFin.attach.image fun ⟨j, hj⟩ ↦ s(Sum.inl (Classical.choose (hdeep_hit j hj)), Sum.inr j)
  let hasPath2 : Fin m × Fin m → Prop := fun q ↦
    q.1 ≠ q.2 ∧ ∃ j : Fin n, P q.1 ∈ (S j).toSet ∧ P q.2 ∈ (S j).toSet
  let pairsNet : Finset (Fin m × Fin m) := ((Finset.univ : Finset (Fin m)) ×ˢ Nnet).filter
    hasPath2
  let eP1 : Finset (Sym2 (Fin m ⊕ Fin n)) :=
    pairsNet.attach.image fun ⟨q, hq⟩ ↦
      s(Sum.inl q.1, Sum.inr (Classical.choose (Finset.mem_filter.mp hq).2.2))
  let eP2 : Finset (Sym2 (Fin m ⊕ Fin n)) :=
    pairsNet.attach.image fun ⟨q, hq⟩ ↦
      s(Sum.inl q.2, Sum.inr (Classical.choose (Finset.mem_filter.mp hq).2.2))
  let E1 : Finset (Sym2 (Fin m ⊕ Fin n)) := eDeep ∪ (eP1 ∪ eP2)
  let H1 : SimpleGraph (Fin m ⊕ Fin n) :=
    SimpleGraph.fromEdgeSet (E1 : Set (Sym2 (Fin m ⊕ Fin n)))
  have hE1_sub : ∀ e ∈ E1, e ∈ G.edgeSet := by
    intro e he
    rcases Finset.mem_union.mp he with h | h
    · obtain ⟨⟨j, hj⟩, _, rfl⟩ := Finset.mem_image.mp h
      exact (Classical.choose_spec (hdeep_hit j hj)).2
    · rcases Finset.mem_union.mp h with h1 | h2
      · obtain ⟨⟨q, hq⟩, _, rfl⟩ := Finset.mem_image.mp h1
        exact (Classical.choose_spec (Finset.mem_filter.mp hq).2.2).1
      · obtain ⟨⟨q, hq⟩, _, rfl⟩ := Finset.mem_image.mp h2
        exact (Classical.choose_spec (Finset.mem_filter.mp hq).2.2).2
  have hH1_le : H1 ≤ G := fun x y hxy ↦ hE1_sub s(x, y) (Finset.mem_coe.mp hxy.1)
  have hH1_card : (H1.edgeSet.ncard : ℝ) ≤ (n : ℝ) + 2 * (m : ℝ) * NnetBound := by
    have hsub : H1.edgeSet ⊆ (E1 : Set (Sym2 (Fin m ⊕ Fin n))) := fun e he ↦ by
      induction e using Sym2.ind with | _ x y => exact he.1
    have hnc : H1.edgeSet.ncard ≤ n + 2 * (m * Nnet.card) := by
      calc H1.edgeSet.ncard ≤ E1.card := (Set.ncard_le_ncard hsub
            (Finset.finite_toSet E1)).trans_eq (Set.ncard_coe_finset E1)
        _ ≤ eDeep.card + (eP1.card + eP2.card) :=
            (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
        _ ≤ deepFin.card + (pairsNet.card + pairsNet.card) :=
            add_le_add (Finset.card_image_le.trans (by simp))
              (add_le_add (Finset.card_image_le.trans (by simp))
                (Finset.card_image_le.trans (by simp)))
        _ ≤ n + 2 * (m * Nnet.card) := by
            have hd : deepFin.card ≤ n := by simpa using Finset.card_le_univ deepFin
            have hp : pairsNet.card ≤ m * Nnet.card :=
              (Finset.card_filter_le _ _).trans (by simp [Finset.card_product])
            omega
    have hncR : (H1.edgeSet.ncard : ℝ) ≤ (n : ℝ) + 2 * ((m : ℝ) * (Nnet.card : ℝ)) := by
      exact_mod_cast hnc
    have hNle : (Nnet.card : ℝ) ≤ NnetBound := by dsimp only [NnetBound]; linarith
    have hmul := mul_le_mul_of_nonneg_left hNle (Nat.cast_nonneg (α := ℝ) m)
    linarith
  refine ⟨H1, hH1_le, hH1_card, fun i j hj_deep hij ↦ ?_⟩
  have hjmem : j ∈ deepFin := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_deep⟩
  let p0 := Classical.choose (hdeep_hit j hjmem)
  have hp0N : p0 ∈ Nnet := (Classical.choose_spec (hdeep_hit j hjmem)).1
  have hp0S : P p0 ∈ (S j).toSet := (Classical.choose_spec (hdeep_hit j hjmem)).2
  have hstep3 : H1.Adj (Sum.inl p0) (Sum.inr j) :=
    ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨j, hjmem⟩, Finset.mem_attach _ _, rfl⟩),
      by simp⟩
  by_cases hip0 : i = p0
  · subst hip0; exact ⟨⟨hstep3.toWalk, by simp⟩, ⟨hstep3.symm.toWalk, by simp⟩⟩
  · have hqmem : (i, p0) ∈ pairsNet := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i, hp0N⟩, hip0, j, hij, hp0S⟩
    let jmid := Classical.choose (Finset.mem_filter.mp hqmem).2.2
    have hstep1 : H1.Adj (Sum.inl i) (Sum.inr jmid) :=
      ⟨Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨⟨(i, p0), hqmem⟩, Finset.mem_attach _ _, rfl⟩)), by simp⟩
    have hstep2 : H1.Adj (Sum.inr jmid) (Sum.inl p0) :=
      ⟨by
        change s(Sum.inr jmid, Sum.inl p0) ∈ (E1 : Set (Sym2 (Fin m ⊕ Fin n)))
        rw [Sym2.eq_swap]
        exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨⟨(i, p0), hqmem⟩, Finset.mem_attach _ _, rfl⟩))),
        by simp⟩
    let w : H1.Walk (Sum.inl i) (Sum.inr j) :=
      Walk.cons hstep1 (Walk.cons hstep2 (Walk.cons hstep3 .nil))
    exact ⟨⟨w, by simp [w]⟩, ⟨w.reverse, by simp [w]⟩⟩

/-- Double-counting bound (Step 4): if every halfspace `S' j` (`1 ≤ ns`) contains `< m / r^{k+1}`
points of `P`, then the set `Q` of points contained in `> ns / r` halfspaces has size
`|Q| ≤ M / r^k` whenever `m ≤ M`. -/
lemma deep_points_card_le_of_shallow_halfspaces {D m ns k r : ℕ} {M : ℝ}
    (hns_pos : 1 ≤ ns) (hr_pos : (0 : ℝ) < (r : ℝ)) (hmM : (m : ℝ) ≤ M)
    (P : Fin m → (Fin D → ℝ)) (S' : Fin ns → Halfspace D)
    (hshal : ∀ j : Fin ns, (({i : Fin m | P i ∈ (S' j).toSet}).ncard : ℝ) <
      (m : ℝ) / (r : ℝ) ^ (k + 1)) :
    let Plow : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦
      (({j : Fin ns | P i ∈ (S' j).toSet}).ncard : ℝ) ≤ (ns : ℝ) / (r : ℝ)
    ((Finset.univ \ Plow).card : ℝ) ≤ M / (r : ℝ) ^ k := by
  classical
  intro Plow
  let Q : Finset (Fin m) := Finset.univ \ Plow
  let tnet : ℝ := (r : ℝ) ^ (k + 1)
  let inc := ((Finset.univ : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin ns))).filter
    fun p ↦ P p.1 ∈ (S' p.2).toSet
  have hlow : (Q.card : ℝ) * ((ns : ℝ) / (r : ℝ)) ≤ (inc.card : ℝ) := by
    have h1 : ∑ i ∈ Q, ((Finset.univ.filter fun j : Fin ns ↦ P i ∈ (S' j).toSet).card : ℝ) ≤
        (inc.card : ℝ) := by
      have hnat : ∑ i ∈ Q, (Finset.univ.filter fun j : Fin ns ↦ P i ∈ (S' j).toSet).card ≤
          inc.card := by
        have hbi : (Q.biUnion fun i ↦
            (Finset.univ.filter fun j : Fin ns ↦ P i ∈ (S' j).toSet).image
              fun j ↦ (i, j)) ⊆ inc := by
          intro p hp
          obtain ⟨i, _, hp2⟩ := Finset.mem_biUnion.mp hp
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
        calc ∑ i ∈ Q, (Finset.univ.filter fun j : Fin ns ↦ P i ∈ (S' j).toSet).card
            = ∑ i ∈ Q, ((Finset.univ.filter fun j : Fin ns ↦ P i ∈ (S' j).toSet).image
                fun j ↦ (i, j)).card := Finset.sum_congr rfl fun i _ ↦
                (Finset.card_image_of_injective _ (fun j₁ j₂ h ↦ (Prod.mk.inj h).2)).symm
          _ = (Q.biUnion fun i ↦ (Finset.univ.filter fun j : Fin ns ↦
                P i ∈ (S' j).toSet).image fun j ↦ (i, j)).card :=
              (Finset.card_biUnion fun i₁ _ i₂ _ hne ↦ by
                rw [Function.onFun, Finset.disjoint_left]; intro p h1 h2
                obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
                obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2
                exact hne (Prod.mk.inj heq).1.symm).symm
          _ ≤ inc.card := Finset.card_le_card hbi
      exact_mod_cast hnat
    have h2 : (Q.card : ℝ) * ((ns : ℝ) / (r : ℝ)) ≤
        ∑ i ∈ Q, ((Finset.univ.filter fun j : Fin ns ↦ P i ∈ (S' j).toSet).card : ℝ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hnot : i ∉ Plow := (Finset.mem_sdiff.mp hi).2
      have hgt : (ns : ℝ) / (r : ℝ) < (({j : Fin ns | P i ∈ (S' j).toSet}).ncard : ℝ) := by
        by_contra hle; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, not_lt.mp hle⟩)
      have hce : ({j : Fin ns | P i ∈ (S' j).toSet}).ncard =
          (Finset.univ.filter fun j : Fin ns ↦ P i ∈ (S' j).toSet).card := by
        rw [Set.ncard_eq_toFinset_card']; congr 1; ext j; simp
      rw [hce] at hgt; exact hgt.le
    exact h2.trans h1
  have hhi : (inc.card : ℝ) ≤ (ns : ℝ) * ((m : ℝ) / tnet) := by
    have h1 : inc.card = ∑ j : Fin ns,
        (Finset.univ.filter fun i : Fin m ↦ P i ∈ (S' j).toSet).card := by
      have heq : inc = (Finset.univ : Finset (Fin ns)).biUnion fun j ↦
          (Finset.univ.filter fun i : Fin m ↦ P i ∈ (S' j).toSet).image fun i ↦ (i, j) := by
        ext ⟨i, j⟩; simp [inc]
      rw [heq, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun j _ ↦
          Finset.card_image_of_injective _ (fun i₁ i₂ h ↦ (Prod.mk.inj h).1)
      · intro j₁ _ j₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]; intro p h1 h2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2
        exact hne (Prod.mk.inj heq).2.symm
    rw [h1, Nat.cast_sum]
    calc ∑ j : Fin ns, ((Finset.univ.filter fun i : Fin m ↦ P i ∈ (S' j).toSet).card : ℝ)
        ≤ ∑ _j : Fin ns, ((m : ℝ) / tnet) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hlt : (({i : Fin m | P i ∈ (S' j).toSet}).ncard : ℝ) < (m : ℝ) / tnet := hshal j
          have hce : ({i : Fin m | P i ∈ (S' j).toSet}).ncard =
              (Finset.univ.filter fun i : Fin m ↦ P i ∈ (S' j).toSet).card := by
            rw [Set.ncard_eq_toFinset_card']; congr 1; ext i; simp
          rw [hce] at hlt; exact hlt.le
      _ = (ns : ℝ) * ((m : ℝ) / tnet) := by simp
  have hnsR : (0 : ℝ) < (ns : ℝ) := Nat.cast_pos.mpr hns_pos
  have hcomb : (Q.card : ℝ) * ((ns : ℝ) / (r : ℝ)) ≤ (ns : ℝ) * ((m : ℝ) / tnet) :=
    hlow.trans hhi
  have hcancel : (Q.card : ℝ) ≤ (r : ℝ) * ((m : ℝ) / tnet) := by
    have hmul : (Q.card : ℝ) * (ns : ℝ) ≤ (ns : ℝ) * ((r : ℝ) * ((m : ℝ) / tnet)) := by
      have := mul_le_mul_of_nonneg_right hcomb hr_pos.le
      have h1 : (Q.card : ℝ) * ((ns : ℝ) / (r : ℝ)) * (r : ℝ) = (Q.card : ℝ) * (ns : ℝ) := by
        rw [mul_assoc, div_mul_cancel₀ _ hr_pos.ne']
      linarith
    exact le_of_mul_le_mul_right (by linarith) hnsR
  calc (Q.card : ℝ) ≤ (r : ℝ) * ((m : ℝ) / tnet) := hcancel
    _ = (m : ℝ) / (r : ℝ) ^ k := by
        dsimp only [tnet]
        calc (r : ℝ) * ((m : ℝ) / (r : ℝ) ^ (k + 1))
            = ((m : ℝ) / (r : ℝ) ^ k) * ((r : ℝ) / (r : ℝ)) := by rw [pow_succ]; ring
          _ = (m : ℝ) / (r : ℝ) ^ k := by rw [div_self hr_pos.ne', mul_one]
    _ ≤ M / (r : ℝ) ^ k := div_le_div_of_nonneg_right hmM (by positivity)

/-- Asymmetric 3-hop spanner theorem for `m` points and `n` halfspaces in `ℝ^D` (`D ≥ 2`) under
parameter upper bounds `1 ≤ M`, `1 ≤ N`, `N ≤ M^2`, `M ≤ N^{⌊D/2⌋}`. -/
private theorem exists_threeHopSpanner_halfspace_asym (D : ℕ) (hD : 2 ≤ D) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (m n : ℕ) (M N : ℝ),
        1 ≤ M → 1 ≤ N → N ≤ M ^ 2 → M ≤ N ^ (D / 2) →
        (m : ℝ) ≤ M → (n : ℝ) ≤ N →
        ∀ (P : Fin m → (Fin D → ℝ)) (S : Fin n → Halfspace D),
          ∃ H : SimpleGraph (Fin m ⊕ Fin n),
            IsHopSpanner (bipartiteGraph fun i j ↦ P i ∈ (S j).toSet) 3 H ∧
            (H.edgeSet.ncard : ℝ) ≤
              C * M ^ ((2 * ((D / 2 : ℕ) : ℝ) - 2) / (2 * ((D / 2 : ℕ) : ℝ) - 1) + ε / 2) *
                  N ^ (((D / 2 : ℕ) : ℝ) / (2 * ((D / 2 : ℕ) : ℝ) - 1) + ε / 2) := by
  classical
  let k : ℕ := D / 2
  have hk : 1 ≤ k := by dsimp only [k]; omega
  let α : ℝ := (2 * (k : ℝ) - 2) / (2 * (k : ℝ) - 1) + ε / 2
  let β : ℝ := (k : ℝ) / (2 * (k : ℝ) - 1) + ε / 2
  obtain ⟨hα_pos, hβ_pos, _, hN_le_pow, hM_le_pow, hr_pow_id⟩ :=
    halfspace_exponent_identities hk hε
  obtain ⟨Ccut, hCcut_pos, hcut⟩ := exists_shallow_cutting D (by omega)
  let K0 : ℕ := Ccut + 6
  obtain ⟨r, hr2, hr_contract⟩ := exists_contraction_r D K0 hD hε
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  let Lr : ℕ := Nat.log 2 r + 1
  let Smax : ℕ := K0 * r ^ k * Lr ^ D
  let tnet : ℝ := (r : ℝ) ^ (k + 1)
  have htnet_ge1 : 1 ≤ tnet := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ r))
  let NnetBound : ℝ := 8 * tnet * ((D + 1 : ℝ) * Real.log (48 * tnet) + Real.log 8) + 2
  have hNnet_pos : 0 < NnetBound := by
    have h1 : 0 ≤ Real.log (48 * tnet) := Real.log_nonneg (by linarith)
    have h2 : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
    dsimp only [NnetBound]; positivity
  -- Constant `C` large enough to absorb all base cases and `r`-dependent linear additive work!
  let Ar : ℝ := 2 * NnetBound + (Smax : ℝ) + 4
  have hAr_pos : 0 < Ar := by dsimp only [Ar]; positivity
  let C : ℝ := 8 * Ar + 16 * (Smax : ℝ) + 4 * ((4 * (r : ℝ) ^ k) ^ 2 + 1) +
    4 * (4 * (r : ℝ)) ^ (k + 1) + 16
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  have hC_ge_1 : 1 ≤ C := by
    have h1 : 0 ≤ 8 * Ar + 16 * (Smax : ℝ) + 4 * ((4 * (r : ℝ) ^ k) ^ 2 + 1) +
        4 * (4 * (r : ℝ)) ^ (k + 1) := by positivity
    dsimp only [C]; linarith
  have hC_ge_2Ar : 2 * Ar ≤ C / 2 := by
    have h1 : 0 ≤ 16 * (Smax : ℝ) + 4 * ((4 * (r : ℝ) ^ k) ^ 2 + 1) +
        4 * (4 * (r : ℝ)) ^ (k + 1) := by positivity
    dsimp only [C]; linarith
  have hC_ge_3S : 3 * (Smax : ℝ) ≤ C / 2 := by
    have h1 : 0 ≤ 8 * Ar + 4 * ((4 * (r : ℝ) ^ k) ^ 2 + 1) +
        4 * (4 * (r : ℝ)) ^ (k + 1) := by positivity
    dsimp only [C]; linarith
  have hC_ge_base1 : 2 * (4 * (r : ℝ) ^ k) ^ 2 + 1 ≤ C := by
    have h1 : 0 ≤ 8 * Ar + 16 * (Smax : ℝ) + 4 * (4 * (r : ℝ)) ^ (k + 1) := by positivity
    have h2 : 0 ≤ (4 * (r : ℝ) ^ k) ^ 2 := by positivity
    dsimp only [C]; linarith
  have hC_ge_base2 : (4 * (r : ℝ)) ^ (k + 1) ≤ C := by
    have h1 : 0 ≤ 8 * Ar + 16 * (Smax : ℝ) + 4 * ((4 * (r : ℝ) ^ k) ^ 2 + 1) := by positivity
    have h2 : 0 ≤ (4 * (r : ℝ)) ^ (k + 1) := by positivity
    dsimp only [C]; linarith
  refine ⟨C, hC_pos, ?_⟩
  -- Prove by strong induction on `B_N := Nat.floor N`!
  have hind : ∀ (BN : ℕ) (m n : ℕ) (M N : ℝ),
      Nat.floor N = BN →
      1 ≤ M → 1 ≤ N → N ≤ M ^ 2 → M ≤ N ^ k →
      (m : ℝ) ≤ M → (n : ℝ) ≤ N →
      ∀ (P : Fin m → (Fin D → ℝ)) (S : Fin n → Halfspace D),
        ∃ H : SimpleGraph (Fin m ⊕ Fin n),
          IsHopSpanner (bipartiteGraph fun i j ↦ P i ∈ (S j).toSet) 3 H ∧
          (H.edgeSet.ncard : ℝ) ≤ C * M ^ α * N ^ β := by
    intro BN
    induction BN using Nat.strong_induction_on with
    | ind BN ih =>
      intro m n M N hBN hM1 hN1 hNM2 hMNk hmM hnN P S
      let G := bipartiteGraph fun i : Fin m ↦ fun j : Fin n ↦ P i ∈ (S j).toSet
      have hM_pos : 0 < M := by linarith
      have hN_pos : 0 < N := by linarith
      have hpow_ge1 : 1 ≤ M ^ α * N ^ β :=
        one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hM1 hα_pos.le)
          (Real.one_le_rpow hN1 hβ_pos.le)
      -- Base cases: `m = 0`, `n = 0`, `M ≤ 4 * r^k`, or `N ≤ 4 * r`.
      by_cases hbase : m = 0 ∨ n = 0 ∨ M ≤ 4 * (r : ℝ) ^ k ∨ N ≤ 4 * (r : ℝ)
      · obtain ⟨H, hHspan, hHcard⟩ := lem_easy_3hop G (fun _ _ h ↦ by simp [G] at h)
        refine ⟨H, hHspan, ?_⟩
        have hHcardR : (H.edgeSet.ncard : ℝ) ≤ 2 * (m : ℝ) ^ 2 + (n : ℝ) := by
          have h1 : H.edgeSet.ncard ≤ 2 * m ^ 2 + n := by simpa using hHcard
          exact_mod_cast h1
        rcases hbase with rfl | rfl | hMsmall | hNsmall
        · have : (H.edgeSet.ncard : ℝ) ≤ N := by
            simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
              mul_zero, zero_add] at hHcardR
            exact hHcardR.trans hnN
          calc (H.edgeSet.ncard : ℝ) ≤ N := this
            _ ≤ M ^ α * N ^ β := hN_le_pow M N hM1 hN1 hNM2
            _ ≤ C * (M ^ α * N ^ β) := le_mul_of_one_le_left (by positivity) hC_ge_1
            _ = C * M ^ α * N ^ β := by ring
        · have : (H.edgeSet.ncard : ℝ) = 0 := by
            have h0 : H.edgeSet = ∅ := by
              ext e; induction e using Sym2.ind with
              | _ x y =>
                simp only [mem_edgeSet, Set.mem_empty_iff_false, iff_false]
                intro hxy
                have hg := hHspan.1 hxy
                rcases x with _ | v <;> rcases y with _ | w <;> simp [G] at hg
                · exact Fin.elim0 w
                · exact Fin.elim0 v
            rw [h0]; simp
          rw [this]; positivity
        · have hm2 : (m : ℝ) ^ 2 ≤ (4 * (r : ℝ) ^ k) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (hmM.trans hMsmall) 2
          have hbound : 2 * (m : ℝ) ^ 2 + (n : ℝ) ≤ C * N := by
            calc 2 * (m : ℝ) ^ 2 + (n : ℝ)
                ≤ 2 * (4 * (r : ℝ) ^ k) ^ 2 + N := by linarith
              _ ≤ 2 * (4 * (r : ℝ) ^ k) ^ 2 * N + N := by
                  have := le_mul_of_one_le_right (by positivity : 0 ≤ 2 * (4 * (r : ℝ) ^ k) ^ 2) hN1
                  linarith
              _ = (2 * (4 * (r : ℝ) ^ k) ^ 2 + 1) * N := by ring
              _ ≤ C * N := mul_le_mul_of_nonneg_right hC_ge_base1 hN_pos.le
          calc (H.edgeSet.ncard : ℝ) ≤ C * N := hHcardR.trans hbound
            _ ≤ C * (M ^ α * N ^ β) := mul_le_mul_of_nonneg_left (hN_le_pow M N hM1 hN1 hNM2)
                hC_pos.le
            _ = C * M ^ α * N ^ β := by ring
        · have hM_le : M ≤ (4 * (r : ℝ)) ^ k := hMNk.trans (pow_le_pow_left₀ hN_pos.le hNsmall k)
          have hbound : (H.edgeSet.ncard : ℝ) ≤ (m : ℝ) * (n : ℝ) := by
            -- Direct edge count of bipartite graph `H ≤ G`: at most `m * n`!
            have hsub : H.edgeSet ⊆
                (((Finset.univ : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin n))).image
                  fun p ↦ s(Sum.inl p.1, Sum.inr p.2) : Set (Sym2 (Fin m ⊕ Fin n))) := by
              intro e he
              induction e using Sym2.ind with
              | _ x y =>
                have hg := hHspan.1 he
                rcases x with u | v <;> rcases y with u' | v' <;> simp [G] at hg
                · exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(u, v'), Finset.mem_univ _, rfl⟩)
                · exact Finset.mem_coe.mpr (Finset.mem_image.mpr
                    ⟨(u', v), Finset.mem_univ _, Sym2.eq_swap⟩)
            have hnc : H.edgeSet.ncard ≤ m * n :=
              (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans
                (by rw [Set.ncard_coe_finset]
                    exact Finset.card_image_le.trans (by simp))
            exact_mod_cast hnc
          have hmn : (m : ℝ) * (n : ℝ) ≤ (4 * (r : ℝ)) ^ (k + 1) := by
            calc (m : ℝ) * (n : ℝ) ≤ M * N := mul_le_mul hmM hnN (Nat.cast_nonneg _) hM_pos.le
              _ ≤ (4 * (r : ℝ)) ^ k * (4 * (r : ℝ)) :=
                  mul_le_mul hM_le hNsmall hN_pos.le (by positivity)
              _ = (4 * (r : ℝ)) ^ (k + 1) := by rw [pow_succ]
          calc (H.edgeSet.ncard : ℝ) ≤ (4 * (r : ℝ)) ^ (k + 1) := hbound.trans hmn
            _ ≤ C := hC_ge_base2
            _ ≤ C * (M ^ α * N ^ β) := le_mul_of_one_le_right hC_pos.le hpow_ge1
            _ = C * M ^ α * N ^ β := by ring
      -- Recursive case: `1 ≤ m`, `1 ≤ n`, `4 * r^k < M`, `4 * r < N`!
      push Not at hbase
      obtain ⟨hm0, hn0, hMbig, hNbig⟩ := hbase
      have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      -- Step 1: `(1 / tnet)`-net piece `H1` covering all deep halfspaces (`≥ m / tnet` points)!
      let isDeep : Fin n → Prop := fun j ↦
        (m : ℝ) / tnet ≤ (({i : Fin m | P i ∈ (S j).toSet}).ncard : ℝ)
      obtain ⟨H1, hH1_le, hH1_card, hH1_cov⟩ := exists_deep_threeHop_piece hm1 P S htnet_ge1
      -- Step 2: restrict to the shallow halfspaces `Sshal := Finset.univ.filter (¬ isDeep ·)`.
      let Sshal : Finset (Fin n) := Finset.univ.filter fun j ↦ ¬ isDeep j
      by_cases hSshal_empty : Sshal = ∅
      · refine ⟨H1, ?_, ?_⟩
        · rw [isHopSpanner_iff_walk]
          refine ⟨hH1_le, fun x y hxy ↦ ?_⟩
          rcases x with i | j <;> rcases y with i' | j'
          · exact hxy.elim
          · have hxy' : P i ∈ (S j').toSet := hxy
            have hd : isDeep j' := by
              by_contra hnot
              have : j' ∈ Sshal := Finset.mem_filter.mpr ⟨Finset.mem_univ j', hnot⟩
              rw [hSshal_empty] at this; exact Finset.notMem_empty _ this
            exact (hH1_cov i j' hd hxy').1
          · have hxy' : P i' ∈ (S j).toSet := hxy
            have hd : isDeep j := by
              by_contra hnot
              have : j ∈ Sshal := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnot⟩
              rw [hSshal_empty] at this; exact Finset.notMem_empty _ this
            exact (hH1_cov i' j hd hxy').2
          · exact hxy.elim
        · have h1 : (H1.edgeSet.ncard : ℝ) ≤ N + 2 * NnetBound * M := by
            have hmN : (m : ℝ) * NnetBound ≤ M * NnetBound :=
              mul_le_mul_of_nonneg_right hmM hNnet_pos.le
            linarith [hH1_card, hnN]
          have h2 : N + 2 * NnetBound * M ≤ Ar * (M + N) := by
            have hAr1 : 1 ≤ Ar := by
              have : 0 ≤ 2 * NnetBound + (Smax : ℝ) := by positivity
              dsimp only [Ar]; linarith
            have hAr2 : 2 * NnetBound ≤ Ar := by
              have : 0 ≤ (Smax : ℝ) + 4 := by positivity
              dsimp only [Ar]; linarith
            have hA : 2 * NnetBound * M ≤ Ar * M := mul_le_mul_of_nonneg_right hAr2 hM_pos.le
            have hB : N ≤ Ar * N := le_mul_of_one_le_left hN_pos.le hAr1
            linarith
          have h3 : M + N ≤ 2 * (M ^ α * N ^ β) := by
            linarith [hM_le_pow M N hM1 hN1 hMNk, hN_le_pow M N hM1 hN1 hNM2]
          calc (H1.edgeSet.ncard : ℝ) ≤ Ar * (M + N) := h1.trans h2
            _ ≤ Ar * (2 * (M ^ α * N ^ β)) := mul_le_mul_of_nonneg_left h3 hAr_pos.le
            _ = (2 * Ar) * (M ^ α * N ^ β) := by ring
            _ ≤ C * (M ^ α * N ^ β) :=
                mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _ = C * M ^ α * N ^ β := by ring
      -- `Sshal` is nonempty (`1 ≤ ns ≤ n`).
      let ns : ℕ := Sshal.card
      have hns_pos : 1 ≤ ns := Nat.pos_of_ne_zero (Finset.card_ne_zero.mpr
        (Finset.nonempty_iff_ne_empty.mpr hSshal_empty))
      have hns_le : ns ≤ n := by simpa [ns] using Finset.card_le_univ Sshal
      let eS : Fin ns ≃ Sshal := Sshal.equivFin.symm
      let S' : Fin ns → Halfspace D := fun j ↦ S (eS j).1
      -- Step 3: apply Matoušek's Shallow Cutting Lemma to `(P, S')` with parameter `r`!
      obtain ⟨tcut, vSimp, Kconf, htcut_le, hcut_cov, hcut_conf, hcut_nonconf⟩ :=
        hcut hns_pos hr2 P S'
      -- Partition `Plow` disjointly across the `tcut` cells (assign each `i` to the FIRST covering
      -- `ℓ`).
      let Plow : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦
        (({j : Fin ns | P i ∈ (S' j).toSet}).ncard : ℝ) ≤ (ns : ℝ) / (r : ℝ)
      let cellOf : (i : Fin m) → i ∈ Plow → Fin tcut := fun i hi ↦
        Classical.choose (hcut_cov i (Finset.mem_filter.mp hi).2)
      let Pcell : Fin tcut → Finset (Fin m) := fun ℓ ↦
        Finset.univ.filter fun i ↦ ∃ hi : i ∈ Plow, cellOf i hi = ℓ
      have hPcell_hull : ∀ (ℓ : Fin tcut) (i : Fin m), i ∈ Pcell ℓ →
          P i ∈ convexHull ℝ (Set.range (vSimp ℓ)) := by
        intro ℓ i hi
        obtain ⟨hiP, rfl⟩ := (Finset.mem_filter.mp hi).2
        exact Classical.choose_spec (hcut_cov i (Finset.mem_filter.mp hiP).2)
      have hPcell_disj : (Set.univ : Set (Fin tcut)).PairwiseDisjoint Pcell := by
        intro ℓ₁ _ ℓ₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro i h1 h2
        obtain ⟨_, heq1⟩ := (Finset.mem_filter.mp h1).2
        obtain ⟨_, heq2⟩ := (Finset.mem_filter.mp h2).2
        exact hne (heq1.symm.trans heq2)
      have hPcell_sum : ∑ ℓ : Fin tcut, (Pcell ℓ).card ≤ m := by
        rw [← Finset.card_biUnion (fun ℓ₁ _ ℓ₂ _ hne ↦ hPcell_disj (Set.mem_univ _)
          (Set.mem_univ _) hne)]
        exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
      -- Step 4: bound the remaining deep points `Q := Finset.univ \ Plow`: `|Q| ≤ M / r^k`!
      let Q : Finset (Fin m) := Finset.univ \ Plow
      have hQ_card : (Q.card : ℝ) ≤ M / (r : ℝ) ^ k :=
        deep_points_card_le_of_shallow_halfspaces hns_pos hr_pos hmM P S' fun j ↦
          not_le.mp (Finset.mem_filter.mp (eS j).2).2
      -- Step 5: define child bounds `M' = M / r^k` and `N' = N / r`, and solve EVERY subproblem!
      let M' : ℝ := M / (r : ℝ) ^ k
      let N' : ℝ := N / (r : ℝ)
      have hM'4 : 4 < M' := by dsimp only [M']; rw [lt_div_iff₀ (by positivity)]; linarith
      have hN'4 : 4 < N' := by dsimp only [N']; rw [lt_div_iff₀ hr_pos]; linarith
      have hM'1 : 1 ≤ M' := by linarith
      have hN'1 : 1 ≤ N' := by linarith
      have hM'N'k : M' ≤ N' ^ k := by
        dsimp only [M', N']; rw [div_pow]; exact div_le_div_of_nonneg_right hMNk (by positivity)
      have hBN_lt : Nat.floor N' < BN := by
        have h1 : (Nat.floor N' : ℝ) ≤ N' := Nat.floor_le (by linarith)
        have h2 : N' + 1 < N := by
          dsimp only [N']
          have hr_ge2R : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
          rw [div_add_one hr_pos.ne', div_lt_iff₀ hr_pos]
          have hNr : N ≤ N * ((r : ℝ) - 1) := le_mul_of_one_le_right hN_pos.le (by linarith)
          linarith
        have h3 : ((Nat.floor N' + 1 : ℕ) : ℝ) ≤ N := by push_cast; linarith
        have h4 : Nat.floor N' + 1 ≤ Nat.floor N := Nat.le_floor h3
        omega
      -- Helper to solve ANY subproblem `(A ⊆ Fin m, B ⊆ Fin n)` with `|A| ≤ M'`, `|B| ≤ N'`!
      let subCost : ℝ := if N' ≤ M' ^ 2 then C * M' ^ α * N' ^ β else 3 * N'
      have hsubCost_nn : 0 ≤ subCost := by dsimp only [subCost]; split_ifs <;> positivity
      have hsolve_sub : ∀ (A : Finset (Fin m)) (B : Finset (Fin n)),
          (A.card : ℝ) ≤ M' → (B.card : ℝ) ≤ N' →
          ∃ H : SimpleGraph (Fin m ⊕ Fin n),
            H ≤ G ∧
            (H.edgeSet.ncard : ℝ) ≤ subCost ∧
            ∀ a ∈ A, ∀ b ∈ B, P a ∈ (S b).toSet →
              (∃ p : H.Walk (Sum.inl a) (Sum.inr b), p.length ≤ 3) ∧
              (∃ p : H.Walk (Sum.inr b) (Sum.inl a), p.length ≤ 3) := by
        intro A B hAM' hBN'
        let eA : Fin A.card ≃ A := A.equivFin.symm
        let eB : Fin B.card ≃ B := B.equivFin.symm
        let PA : Fin A.card → (Fin D → ℝ) := fun i ↦ P (eA i).1
        let SB : Fin B.card → Halfspace D := fun j ↦ S (eB j).1
        have hsub_fin : ∃ H0 : SimpleGraph (Fin A.card ⊕ Fin B.card),
            IsHopSpanner (bipartiteGraph fun i j ↦ PA i ∈ (SB j).toSet) 3 H0 ∧
            (H0.edgeSet.ncard : ℝ) ≤ subCost := by
          dsimp only [subCost]
          by_cases hcond : N' ≤ M' ^ 2
          · simp only [hcond, ↓reduceIte]
            exact ih (Nat.floor N') hBN_lt A.card B.card M' N' rfl hM'1 hN'1 hcond hM'N'k
              hAM' hBN' PA SB
          · simp only [hcond, ↓reduceIte]
            push Not at hcond
            obtain ⟨H0, h0s, h0c⟩ := lem_easy_3hop
              (bipartiteGraph fun i : Fin A.card ↦ fun j : Fin B.card ↦ PA i ∈ (SB j).toSet)
              (fun _ _ h ↦ by simp at h)
            refine ⟨H0, h0s, ?_⟩
            have h0cR : (H0.edgeSet.ncard : ℝ) ≤ 2 * (A.card : ℝ) ^ 2 + (B.card : ℝ) := by
              have h1 : H0.edgeSet.ncard ≤ 2 * A.card ^ 2 + B.card := by simpa using h0c
              exact_mod_cast h1
            have hA2 : (A.card : ℝ) ^ 2 ≤ M' ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hAM' 2
            linarith
        obtain ⟨H0, h0span, h0card⟩ := hsub_fin
        let isoE : (Fin A.card ⊕ Fin B.card) ≃ (A ⊕ B) := Equiv.sumCongr eA eB
        let Hsub : SimpleGraph (A ⊕ B) := H0.map isoE
        have hHsub_le : ∀ x y : A ⊕ B, Hsub.Adj x y →
            G.Adj (Sum.map Subtype.val Subtype.val x) (Sum.map Subtype.val Subtype.val y) := by
          intro x y hxy
          obtain ⟨_, u, v, huv, rfl, rfl⟩ := hxy
          have hg := h0span.1 huv
          rcases u with i | j <;> rcases v with i' | j'
          · exact hg.elim
          · exact hg
          · exact hg
          · exact hg.elim
        obtain ⟨H, hHG, hHcard, hHwalk⟩ := lift_bipartite_spanner (k := 3) hHsub_le
        have hHsub_card : Hsub.edgeSet.ncard ≤ H0.edgeSet.ncard := by
          have hs : Hsub.edgeSet ⊆ Sym2.map isoE '' H0.edgeSet := by
            intro e he; induction e using Sym2.ind with
            | _ x y => obtain ⟨_, u, v, huv, rfl, rfl⟩ := he; exact ⟨s(u, v), huv, rfl⟩
          exact (Set.ncard_le_ncard hs ((Set.toFinite _).image _)).trans
            (Set.ncard_image_le (Set.toFinite _))
        refine ⟨H, hHG, ((by exact_mod_cast (hHcard.trans hHsub_card)) : _ ≤ _).trans h0card,
          fun a ha b hb hab ↦ ?_⟩
        rw [isHopSpanner_iff_walk] at h0span
        have hadj : (bipartiteGraph fun i j ↦ PA i ∈ (SB j).toSet).Adj
            (Sum.inl (eA.symm ⟨a, ha⟩)) (Sum.inr (eB.symm ⟨b, hb⟩)) := by
          simpa [PA, SB] using hab
        obtain ⟨p1, hp1⟩ := h0span.2 _ _ hadj
        obtain ⟨p2, hp2⟩ := h0span.2 _ _ hadj.symm
        let hom0 : H0 →g Hsub :=
          { toFun := isoE
            map_rel' := fun {u v} huv ↦ ⟨isoE.injective.ne huv.ne, u, v, huv, rfl, rfl⟩ }
        have hw1 := hHwalk (Sum.inl ⟨a, ha⟩) (Sum.inr ⟨b, hb⟩)
          ⟨(p1.map hom0).copy (by change isoE _ = _; simp [isoE])
            (by change isoE _ = _; simp [isoE]), by simpa using hp1⟩
        have hw2 := hHwalk (Sum.inr ⟨b, hb⟩) (Sum.inl ⟨a, ha⟩)
          ⟨(p2.map hom0).copy (by change isoE _ = _; simp [isoE])
            (by change isoE _ = _; simp [isoE]), by simpa using hp2⟩
        exact ⟨hw1, hw2⟩
      -- Step 6: subdivide each cell `Pcell ℓ` into chunks of size `≤ ⌊M'⌋` and build:
      -- (a) recursive subproblem spanner for `(chunk, Kconf ℓ)` + (b) biclique star for `(chunk,
      -- S'_ℓ)`.
      let BM : ℕ := Nat.floor M'
      have hBM_pos : 1 ≤ BM := Nat.le_floor (by simpa using hM'1)
      have hBM_ge_half : M' / 2 ≤ (BM : ℝ) := by
        have hlt := Nat.lt_floor_add_one M'; linarith
      have hBM_le : (BM : ℝ) ≤ M' := Nat.floor_le (by linarith)
      have hchunks_cell : ∀ ℓ : Fin tcut,
          ∃ chunks : List (Finset (Fin m)),
            (∀ c ∈ chunks, c ⊆ Pcell ℓ ∧ c.card ≤ BM) ∧
            (∀ i ∈ Pcell ℓ, ∃ c ∈ chunks, i ∈ c) ∧
            chunks.length ≤ (Pcell ℓ).card / BM + 1 :=
        fun ℓ ↦ exists_finset_chunks (Pcell ℓ) hBM_pos
      choose cellChunks hch_sub hch_cov hch_len using hchunks_cell
      -- Collect all cell-level recursive pieces and biclique pieces!
      let cellConfS : Fin tcut → Finset (Fin n) := fun ℓ ↦ (Kconf ℓ).image fun j ↦ (eS j).1
      have hcellConf_le : ∀ ℓ : Fin tcut, ((cellConfS ℓ).card : ℝ) ≤ N' := fun ℓ ↦ by
        have h1 : ((cellConfS ℓ).card : ℝ) ≤ ((Kconf ℓ).card : ℝ) := by
          exact_mod_cast Finset.card_image_le
        have h2 : ((Kconf ℓ).card : ℝ) < (ns : ℝ) / (r : ℝ) := hcut_conf ℓ
        have h3 : (ns : ℝ) / (r : ℝ) ≤ N / (r : ℝ) :=
          div_le_div_of_nonneg_right ((by exact_mod_cast hns_le : (ns : ℝ) ≤ (n : ℝ)).trans hnN)
            hr_pos.le
        exact h1.trans (h2.le.trans h3)
      let cellContainS : Fin tcut → Finset (Fin n) := fun ℓ ↦
        (Finset.univ.filter fun j : Fin ns ↦ j ∉ Kconf ℓ ∧
          ∀ i : Fin m, P i ∈ convexHull ℝ (Set.range (vSimp ℓ)) → P i ∈ (S' j).toSet).image
          fun j ↦ (eS j).1
      -- Build for each cell `ℓ` a list of recursive graphs and a list of biclique graphs.
      have hcell_rec_ex : ∀ ℓ : Fin tcut,
          ∃ (Hrec Hbic : List (SimpleGraph (Fin m ⊕ Fin n))),
            Hrec.length = (cellChunks ℓ).length ∧
            Hbic.length = (cellChunks ℓ).length ∧
            (∀ H ∈ Hrec, H ≤ G ∧ (H.edgeSet.ncard : ℝ) ≤ subCost) ∧
            (∀ H ∈ Hbic, H ≤ G ∧ (H.edgeSet.ncard : ℝ) ≤ (BM : ℝ) + (n : ℝ)) ∧
            ∀ i ∈ Pcell ℓ, ∀ j : Fin ns, P i ∈ (S' j).toSet →
              (∃ H ∈ Hrec ++ Hbic,
                (∃ p : H.Walk (Sum.inl i) (Sum.inr (eS j).1), p.length ≤ 3) ∧
                (∃ p : H.Walk (Sum.inr (eS j).1) (Sum.inl i), p.length ≤ 3)) := by
        intro ℓ
        have hpair : ∀ c ∈ cellChunks ℓ,
            ∃ H1 H2 : SimpleGraph (Fin m ⊕ Fin n),
              (H1 ≤ G ∧ (H1.edgeSet.ncard : ℝ) ≤ subCost) ∧
              (H2 ≤ G ∧ (H2.edgeSet.ncard : ℝ) ≤ (BM : ℝ) + (n : ℝ)) ∧
              (∀ i ∈ c, ∀ j : Fin ns, P i ∈ (S' j).toSet →
                (j ∈ Kconf ℓ →
                  (∃ p : H1.Walk (Sum.inl i) (Sum.inr (eS j).1), p.length ≤ 3) ∧
                  (∃ p : H1.Walk (Sum.inr (eS j).1) (Sum.inl i), p.length ≤ 3)) ∧
                (j ∉ Kconf ℓ →
                  (∃ p : H2.Walk (Sum.inl i) (Sum.inr (eS j).1), p.length ≤ 3) ∧
                  (∃ p : H2.Walk (Sum.inr (eS j).1) (Sum.inl i), p.length ≤ 3))) := by
          intro c hc
          have hcM' : (c.card : ℝ) ≤ M' :=
            ((by exact_mod_cast (hch_sub ℓ c hc).2 : (c.card : ℝ) ≤ (BM : ℝ))).trans hBM_le
          obtain ⟨Hr, hHrG, hHrcard, hHrcov⟩ := hsolve_sub c (cellConfS ℓ) hcM' (hcellConf_le ℓ)
          obtain ⟨Hb, hHbG, hHbcard, hHbcov⟩ := exists_biclique_threeHop_piece (G := G) c
            (cellContainS ℓ) (fun i hi b hb ↦ by
              obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
              exact (Finset.mem_filter.mp hj).2.2 i (hPcell_hull ℓ i ((hch_sub ℓ c hc).1 hi)))
          refine ⟨Hr, Hb, ⟨hHrG, hHrcard⟩, ⟨hHbG, ?_⟩, fun i hi j hij ↦ ⟨fun hjK ↦ ?_,
            fun hjK ↦ ?_⟩⟩
          · have h1 : (Hb.edgeSet.ncard : ℝ) ≤ (c.card : ℝ) + ((cellContainS ℓ).card : ℝ) := by
              exact_mod_cast hHbcard
            have h2 : (c.card : ℝ) ≤ (BM : ℝ) := by exact_mod_cast (hch_sub ℓ c hc).2
            have h3 : ((cellContainS ℓ).card : ℝ) ≤ (n : ℝ) := by
              exact_mod_cast (by simpa using Finset.card_le_univ (cellContainS ℓ))
            linarith
          · exact hHrcov i hi (eS j).1 (Finset.mem_image_of_mem _ hjK) hij
          · have hmem_cont : (eS j).1 ∈ cellContainS ℓ := by
              refine Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjK, ?_⟩,
                rfl⟩
              rcases hcut_nonconf ℓ j hjK with hall | hnone
              · exact hall
              · exact (hnone i (hPcell_hull ℓ i ((hch_sub ℓ c hc).1 hi)) hij).elim
            exact hHbcov i hi (eS j).1 hmem_cont
        -- Map `cellChunks ℓ` through `Classical.choose`!
        let Hrec : List (SimpleGraph (Fin m ⊕ Fin n)) :=
          (cellChunks ℓ).attach.map fun ⟨c, hc⟩ ↦ Classical.choose (hpair c hc)
        let Hbic : List (SimpleGraph (Fin m ⊕ Fin n)) :=
          (cellChunks ℓ).attach.map fun ⟨c,
            hc⟩ ↦ Classical.choose (Classical.choose_spec (hpair c hc))
        refine ⟨Hrec, Hbic, (List.length_map _).trans List.length_attach,
          (List.length_map _).trans List.length_attach, ?_, ?_, ?_⟩
        · intro H hH
          obtain ⟨⟨c, hc⟩, _, rfl⟩ := List.mem_map.mp hH
          exact (Classical.choose_spec (Classical.choose_spec (hpair c hc))).1
        · intro H hH
          obtain ⟨⟨c, hc⟩, _, rfl⟩ := List.mem_map.mp hH
          exact (Classical.choose_spec (Classical.choose_spec (hpair c hc))).2.1
        · intro i hi j hij
          obtain ⟨c, hc, hic⟩ := hch_cov ℓ i hi
          have hsp := (Classical.choose_spec (Classical.choose_spec (hpair c hc))).2.2 i hic j hij
          by_cases hjK : j ∈ Kconf ℓ
          · exact ⟨Classical.choose (hpair c hc), List.mem_append_left _ (List.mem_map.mpr
              ⟨⟨c, hc⟩, List.mem_attach _ _, rfl⟩), hsp.1 hjK⟩
          · exact ⟨Classical.choose (Classical.choose_spec (hpair c hc)),
              List.mem_append_right _ (List.mem_map.mpr ⟨⟨c, hc⟩, List.mem_attach _ _, rfl⟩),
              hsp.2 hjK⟩
      choose cellHrec cellHbic hcellHrec_len hcellHbic_len hcellHrec_bd hcellHbic_bd hcell_cov
        using hcell_rec_ex
      -- Step 7: partition `Sshal` into chunks of size `≤ ⌊N'⌋` and solve `(Q, chunk)` recursively!
      let BN' : ℕ := Nat.floor N'
      have hBN'_pos : 1 ≤ BN' := Nat.le_floor (by simpa using hN'1)
      have hBN'_le : (BN' : ℝ) ≤ N' := Nat.floor_le (by linarith)
      have hBN'_ge_half : N' / 2 ≤ (BN' : ℝ) := by
        have hlt := Nat.lt_floor_add_one N'; linarith
      obtain ⟨Qchunks, hQch_sub, hQch_cov, hQch_len⟩ := exists_finset_chunks Sshal hBN'_pos
      have hQrec_each : ∀ B ∈ Qchunks,
          ∃ H : SimpleGraph (Fin m ⊕ Fin n),
            H ≤ G ∧ (H.edgeSet.ncard : ℝ) ≤ subCost ∧
            ∀ i ∈ Q, ∀ b ∈ B, P i ∈ (S b).toSet →
              (∃ p : H.Walk (Sum.inl i) (Sum.inr b), p.length ≤ 3) ∧
              (∃ p : H.Walk (Sum.inr b) (Sum.inl i), p.length ≤ 3) := fun B hB ↦
        hsolve_sub Q B hQ_card (((by exact_mod_cast (hQch_sub B hB).2 : (B.card : ℝ) ≤
          (BN' : ℝ))).trans hBN'_le)
      let HQ : List (SimpleGraph (Fin m ⊕ Fin n)) :=
        Qchunks.attach.map fun ⟨B, hB⟩ ↦ Classical.choose (hQrec_each B hB)
      -- Step 8: assemble the full list `Hall` of pieces and take their union!
      let allRec : List (SimpleGraph (Fin m ⊕ Fin n)) :=
        ((Finset.univ : Finset (Fin tcut)).toList.flatMap cellHrec) ++ HQ
      let allBic : List (SimpleGraph (Fin m ⊕ Fin n)) :=
        (Finset.univ : Finset (Fin tcut)).toList.flatMap cellHbic
      let Hall : List (SimpleGraph (Fin m ⊕ Fin n)) := H1 :: (allRec ++ allBic)
      -- Count total chunks `Nchunks := ∑ ℓ, (cellChunks ℓ).length ≤ tcut + 2 * r^k`!
      have hNchunks_le : ((Finset.univ : Finset (Fin tcut)).toList.flatMap cellHrec).length ≤
          tcut + 2 * r ^ k := by
        have hlen_eq : ((Finset.univ : Finset (Fin tcut)).toList.flatMap cellHrec).length =
            ∑ ℓ : Fin tcut, (cellChunks ℓ).length := by
          rw [List.length_flatMap]
          have hmap : ((Finset.univ : Finset (Fin tcut)).toList.map fun ℓ ↦ (cellHrec ℓ).length) =
              ((Finset.univ : Finset (Fin tcut)).toList.map fun ℓ ↦ (cellChunks ℓ).length) :=
            List.map_congr_left fun ℓ _ ↦ hcellHrec_len ℓ
          rw [hmap, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
          rfl
        rw [hlen_eq]
        have hsum_div : ∑ ℓ : Fin tcut, (Pcell ℓ).card / BM ≤ 2 * r ^ k := by
          have h1 : (∑ ℓ : Fin tcut, (Pcell ℓ).card / BM) * BM ≤ m := by
            rw [Finset.sum_mul]
            exact (Finset.sum_le_sum fun ℓ _ ↦
              Nat.div_mul_le_self (Pcell ℓ).card BM).trans hPcell_sum
          have h1R : ((∑ ℓ : Fin tcut, (Pcell ℓ).card / BM : ℕ) : ℝ) * (M' / 2) ≤ M := by
            calc ((∑ ℓ : Fin tcut, (Pcell ℓ).card / BM : ℕ) : ℝ) * (M' / 2)
                ≤ ((∑ ℓ : Fin tcut, (Pcell ℓ).card / BM : ℕ) : ℝ) * (BM : ℝ) :=
                  mul_le_mul_of_nonneg_left hBM_ge_half (Nat.cast_nonneg _)
              _ ≤ (m : ℝ) := by exact_mod_cast h1
              _ ≤ M := hmM
          have h2R : ((∑ ℓ : Fin tcut, (Pcell ℓ).card / BM : ℕ) : ℝ) ≤ 2 * (r : ℝ) ^ k := by
            refine le_of_mul_le_mul_right ?_ (show 0 < M' / 2 by linarith)
            calc ((∑ ℓ : Fin tcut, (Pcell ℓ).card / BM : ℕ) : ℝ) * (M' / 2) ≤ M := h1R
              _ = (2 * (r : ℝ) ^ k) * (M' / 2) := by
                  dsimp only [M']
                  calc M = M * ((r : ℝ) ^ k / (r : ℝ) ^ k) := by
                          rw [div_self (pow_pos hr_pos k).ne', mul_one]
                    _ = (2 * (r : ℝ) ^ k) * (M / (r : ℝ) ^ k / 2) := by ring
          exact_mod_cast h2R
        calc ∑ ℓ : Fin tcut, (cellChunks ℓ).length
            ≤ ∑ ℓ : Fin tcut, ((Pcell ℓ).card / BM + 1) := Finset.sum_le_sum fun ℓ _ ↦ hch_len ℓ
          _ = (∑ ℓ : Fin tcut, (Pcell ℓ).card / BM) + tcut := by simp [Finset.sum_add_distrib]
          _ ≤ tcut + 2 * r ^ k := by omega
      have hHQ_len : HQ.length ≤ 2 * r + 1 := by
        have h1 : Sshal.card / BN' ≤ 2 * r := by
          have hmul : (Sshal.card / BN') * BN' ≤ n :=
            (Nat.div_mul_le_self _ _).trans hns_le
          have h1R : ((Sshal.card / BN' : ℕ) : ℝ) * (N' / 2) ≤ N := by
            calc ((Sshal.card / BN' : ℕ) : ℝ) * (N' / 2)
                ≤ ((Sshal.card / BN' : ℕ) : ℝ) * (BN' : ℝ) :=
                  mul_le_mul_of_nonneg_left hBN'_ge_half (Nat.cast_nonneg _)
              _ ≤ (n : ℝ) := by exact_mod_cast hmul
              _ ≤ N := hnN
          have h2R : ((Sshal.card / BN' : ℕ) : ℝ) ≤ 2 * (r : ℝ) := by
            refine le_of_mul_le_mul_right ?_ (show 0 < N' / 2 by linarith)
            calc ((Sshal.card / BN' : ℕ) : ℝ) * (N' / 2) ≤ N := h1R
              _ = (2 * (r : ℝ)) * (N' / 2) := by
                  dsimp only [N']
                  calc N = N * ((r : ℝ) / (r : ℝ)) := by rw [div_self hr_pos.ne', mul_one]
                    _ = (2 * (r : ℝ)) * (N / (r : ℝ) / 2) := by ring
          exact_mod_cast h2R
        have : HQ.length = Qchunks.length := (List.length_map _).trans List.length_attach
        omega
      have hallRec_len : allRec.length ≤ Smax := by
        have hr_le_rk : r ≤ r ^ k := by
          calc r = r ^ 1 := (pow_one r).symm
            _ ≤ r ^ k := Nat.pow_le_pow_right (by omega) hk
        have hLrD : 1 ≤ Lr ^ D := Nat.one_le_pow D Lr (by dsimp only [Lr]; omega)
        have h1 : allRec.length ≤ tcut + 2 * r ^ k + (2 * r + 1) := by
          simp only [allRec, List.length_append]; omega
        have h2 : 2 * r ^ k + (2 * r + 1) ≤ 6 * r ^ k := by
          have : 1 ≤ r ^ k := Nat.one_le_pow k r (by omega)
          omega
        have h3 : tcut + 6 * r ^ k ≤ Smax := by
          have h6 : 6 * r ^ k ≤ 6 * r ^ k * Lr ^ D := Nat.le_mul_of_pos_right _ hLrD
          have htcut_le' : tcut ≤ Ccut * r ^ k * Lr ^ D := htcut_le
          calc tcut + 6 * r ^ k
              ≤ Ccut * r ^ k * Lr ^ D + 6 * r ^ k * Lr ^ D := Nat.add_le_add htcut_le' h6
            _ = (Ccut + 6) * r ^ k * Lr ^ D := by ring
            _ = Smax := rfl
        exact h1.trans (by rw [add_assoc]; exact (Nat.add_le_add_left h2 tcut).trans h3)
      have hallBic_len : allBic.length ≤ Smax := by
        have heq : allBic.length =
          ((Finset.univ : Finset (Fin tcut)).toList.flatMap cellHrec).length := by
          simp only [allBic, List.length_flatMap]
          congr 1
          exact List.map_congr_left fun ℓ _ ↦ (hcellHbic_len ℓ).trans (hcellHrec_len ℓ).symm
        rw [heq]
        have : allRec.length = ((Finset.univ : Finset (Fin tcut)).toList.flatMap cellHrec).length +
            HQ.length := List.length_append
        omega
      -- Apply `isHopSpanner_list_sup` to `Hall`!
      obtain ⟨Htot, hHtot_span, hHtot_card⟩ := isHopSpanner_list_sup (G := G) (k := 3) Hall
        (fun H hH ↦ by
          rw [List.mem_cons] at hH
          rcases hH with rfl | hH
          · exact hH1_le
          · rcases List.mem_append.mp hH with hr | hb
            · rcases List.mem_append.mp hr with hc | hq
              · obtain ⟨ℓ, _, hHℓ⟩ := List.mem_flatMap.mp hc
                exact (hcellHrec_bd ℓ H hHℓ).1
              · obtain ⟨⟨B, hB⟩, _, rfl⟩ := List.mem_map.mp hq
                exact (Classical.choose_spec (hQrec_each B hB)).1
            · obtain ⟨ℓ, _, hHℓ⟩ := List.mem_flatMap.mp hb
              exact (hcellHbic_bd ℓ H hHℓ).1)
        (fun u v huv ↦ by
          rcases u with i | j <;> rcases v with i' | j'
          · exact huv.elim
          · have huv' : P i ∈ (S j').toSet := huv
            by_cases hdj : isDeep j'
            · exact ⟨H1, List.mem_cons_self, (hH1_cov i j' hdj huv').1⟩
            · have hj'S : j' ∈ Sshal := Finset.mem_filter.mpr ⟨Finset.mem_univ j', hdj⟩
              by_cases hiP : i ∈ Plow
              · let ℓ := cellOf i hiP
                have hiℓ : i ∈ Pcell ℓ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiP, rfl⟩
                obtain ⟨H, hH, hpath, _⟩ := hcell_cov ℓ i hiℓ (eS.symm ⟨j', hj'S⟩)
                  (by simpa [S'] using huv')
                have hj'eq : (eS (eS.symm ⟨j', hj'S⟩)).1 = j' := by simp
                rw [hj'eq] at hpath
                refine ⟨H, List.mem_cons_of_mem H1 ?_, hpath⟩
                rcases List.mem_append.mp hH with hr | hb
                · exact List.mem_append_left _ (List.mem_append_left _
                    (List.mem_flatMap.mpr ⟨ℓ, Finset.mem_toList.mpr (Finset.mem_univ ℓ), hr⟩))
                · exact List.mem_append_right _
                    (List.mem_flatMap.mpr ⟨ℓ, Finset.mem_toList.mpr (Finset.mem_univ ℓ), hb⟩)
              · have hiQ : i ∈ Q := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiP⟩
                obtain ⟨B, hB, hj'B⟩ := hQch_cov j' hj'S
                exact ⟨Classical.choose (hQrec_each B hB),
                  List.mem_cons_of_mem H1 (List.mem_append_left _ (List.mem_append_right _
                    (List.mem_map.mpr ⟨⟨B, hB⟩, List.mem_attach _ _, rfl⟩))),
                  ((Classical.choose_spec (hQrec_each B hB)).2.2 i hiQ j' hj'B huv').1⟩
          · have huv' : P i' ∈ (S j).toSet := huv
            by_cases hdj : isDeep j
            · exact ⟨H1, List.mem_cons_self, (hH1_cov i' j hdj huv').2⟩
            · have hjS : j ∈ Sshal := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hdj⟩
              by_cases hiP : i' ∈ Plow
              · let ℓ := cellOf i' hiP
                have hiℓ : i' ∈ Pcell ℓ := Finset.mem_filter.mpr ⟨Finset.mem_univ i', hiP, rfl⟩
                obtain ⟨H, hH, _, hpath⟩ := hcell_cov ℓ i' hiℓ (eS.symm ⟨j, hjS⟩)
                  (by simpa [S'] using huv')
                have hjeq : (eS (eS.symm ⟨j, hjS⟩)).1 = j := by simp
                rw [hjeq] at hpath
                refine ⟨H, List.mem_cons_of_mem H1 ?_, hpath⟩
                rcases List.mem_append.mp hH with hr | hb
                · exact List.mem_append_left _ (List.mem_append_left _
                    (List.mem_flatMap.mpr ⟨ℓ, Finset.mem_toList.mpr (Finset.mem_univ ℓ), hr⟩))
                · exact List.mem_append_right _
                    (List.mem_flatMap.mpr ⟨ℓ, Finset.mem_toList.mpr (Finset.mem_univ ℓ), hb⟩)
              · have hiQ : i' ∈ Q := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i', hiP⟩
                obtain ⟨B, hB, hjB⟩ := hQch_cov j hjS
                exact ⟨Classical.choose (hQrec_each B hB),
                  List.mem_cons_of_mem H1 (List.mem_append_left _ (List.mem_append_right _
                    (List.mem_map.mpr ⟨⟨B, hB⟩, List.mem_attach _ _, rfl⟩))),
                  ((Classical.choose_spec (hQrec_each B hB)).2.2 i' hiQ j hjB huv').2⟩
          · exact huv.elim)
      -- Step 9: sum the edge bounds cleanly!
      refine ⟨Htot, hHtot_span, ?_⟩
      have hlist_bound : ∀ (L : List (SimpleGraph (Fin m ⊕ Fin n))) (B : ℝ),
          (∀ H ∈ L, (H.edgeSet.ncard : ℝ) ≤ B) →
          ((L.map fun H ↦ H.edgeSet.ncard).sum : ℝ) ≤ (L.length : ℝ) * B := by
        intro L B hLB
        induction L with
        | nil => simp
        | cons A rest ihL =>
          simp only [List.map_cons, List.sum_cons, Nat.cast_add, List.length_cons, Nat.cast_add,
            Nat.cast_one]
          have hA := hLB A List.mem_cons_self
          have hr := ihL fun H hH ↦ hLB H (List.mem_cons_of_mem A hH)
          linarith
      have hrec_sum : ((allRec.map fun H ↦ H.edgeSet.ncard).sum : ℝ) ≤
          (Smax : ℝ) * subCost := by
        have h1 := hlist_bound allRec subCost fun H hH ↦ by
          rcases List.mem_append.mp hH with hc | hq
          · obtain ⟨ℓ, _, hHℓ⟩ := List.mem_flatMap.mp hc; exact (hcellHrec_bd ℓ H hHℓ).2
          · obtain ⟨⟨B, hB⟩, _, rfl⟩ := List.mem_map.mp hq
            exact (Classical.choose_spec (hQrec_each B hB)).2.1
        exact h1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hallRec_len) hsubCost_nn)
      have hbic_sum : ((allBic.map fun H ↦ H.edgeSet.ncard).sum : ℝ) ≤
          (Smax : ℝ) * ((BM : ℝ) + (n : ℝ)) := by
        have h1 := hlist_bound allBic ((BM : ℝ) + (n : ℝ)) fun H hH ↦ by
          obtain ⟨ℓ, _, hHℓ⟩ := List.mem_flatMap.mp hH; exact (hcellHbic_bd ℓ H hHℓ).2
        exact h1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hallBic_len) (by positivity))
      -- Bound `(Smax : ℝ) * subCost ≤ (C / 2) * M^α * N^β`!
      have hrec_main : (Smax : ℝ) * subCost ≤ (C / 2) * (M ^ α * N ^ β) := by
        dsimp only [subCost]
        split_ifs with hcond
        · -- Contraction! `Smax * (M'^α * N'^β) ≤ (1 / 2) * M^α * N^β`!
          have hpow_ratio : M' ^ α * N' ^ β =
              ((r : ℝ) ^ k) ^ (-α) * (r : ℝ) ^ (-β) * (M ^ α * N ^ β) := by
            dsimp only [M', N']
            rw [Real.div_rpow hM_pos.le (by positivity), Real.div_rpow hN_pos.le hr_pos.le,
              Real.rpow_neg (by positivity), Real.rpow_neg hr_pos.le]
            ring
          have hfactor : (Smax : ℝ) * (((r : ℝ) ^ k) ^ (-α) * (r : ℝ) ^ (-β)) ≤ 1 / 2 := by
            rw [hr_pow_id (r : ℝ) hr_pos]
            have hSmaxR : (Smax : ℝ) = ((K0 : ℝ) * (Lr : ℝ) ^ D) * (r : ℝ) ^ (k : ℝ) := by
              dsimp only [Smax]; rw [Real.rpow_natCast]; push_cast; ring
            rw [hSmaxR, mul_assoc, ← Real.rpow_add hr_pos]
            have hexp : (k : ℝ) + (-((k : ℝ) + 1) * ε / 2 - (k : ℝ)) =
                -((((D / 2 : ℕ) : ℝ) + 1) * ε / 2) := by dsimp only [k]; ring
            rw [hexp]
            exact hr_contract
          calc (Smax : ℝ) * (C * M' ^ α * N' ^ β)
              = C * ((Smax : ℝ) * (((r : ℝ) ^ k) ^ (-α) * (r : ℝ) ^ (-β))) * (M ^ α * N ^ β) := by
                rw [mul_assoc C, hpow_ratio]; ring
            _ ≤ C * (1 / 2) * (M ^ α * N ^ β) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfactor hC_pos.le)
                  (by positivity)
            _ = (C / 2) * (M ^ α * N ^ β) := by ring
        · -- `N' > M'^2` ⇒ `subCost = 3 * N' ≤ 3 * N ≤ 3 * M^α * N^β`, and `3 * Smax ≤ C / 2`!
          have hN'le : N' ≤ N := div_le_self hN_pos.le (by exact_mod_cast (by omega : 1 ≤ r))
          calc (Smax : ℝ) * (3 * N') = (3 * (Smax : ℝ)) * N' := by ring
            _ ≤ (3 * (Smax : ℝ)) * N := mul_le_mul_of_nonneg_left hN'le (by positivity)
            _ ≤ (C / 2) * (M ^ α * N ^ β) :=
                mul_le_mul hC_ge_3S (hN_le_pow M N hM1 hN1 hNM2) hN_pos.le
                  (div_nonneg hC_pos.le (by norm_num))
      -- Bound additive work `H1 + allBic ≤ (C / 2) * M^α * N^β`!
      have hadd_main : (H1.edgeSet.ncard : ℝ) + ((allBic.map fun H ↦ H.edgeSet.ncard).sum : ℝ) ≤
          (C / 2) * (M ^ α * N ^ β) := by
        have hBM_M : (BM : ℝ) ≤ M / (r : ℝ) ^ k := hBM_le
        have hSBM : (Smax : ℝ) * (BM : ℝ) ≤ (Smax : ℝ) * M := by
          have : M / (r : ℝ) ^ k ≤ M := div_le_self hM_pos.le
            (one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ r)))
          exact mul_le_mul_of_nonneg_left (hBM_M.trans this) (Nat.cast_nonneg _)
        have h1 : (H1.edgeSet.ncard : ℝ) + ((allBic.map fun H ↦ H.edgeSet.ncard).sum : ℝ) ≤
            (N + 2 * NnetBound * M) + ((Smax : ℝ) * M + (Smax : ℝ) * N) := by
          have hSn : (Smax : ℝ) * (n : ℝ) ≤ (Smax : ℝ) * N :=
            mul_le_mul_of_nonneg_left hnN (Nat.cast_nonneg _)
          have hmN : (m : ℝ) * NnetBound ≤ M * NnetBound :=
            mul_le_mul_of_nonneg_right hmM hNnet_pos.le
          linarith [hH1_card, hbic_sum, hSBM, hSn, hnN, hmN]
        have h2 : (N + 2 * NnetBound * M) + ((Smax : ℝ) * M + (Smax : ℝ) * N) ≤ Ar * (M + N) := by
          have hAr_M : 2 * NnetBound + (Smax : ℝ) ≤ Ar := by dsimp only [Ar]; linarith
          have hAr_N : 1 + (Smax : ℝ) ≤ Ar := by
            have : 0 ≤ 2 * NnetBound := by positivity
            dsimp only [Ar]; linarith
          have hAM := mul_le_mul_of_nonneg_right hAr_M hM_pos.le
          have hAN := mul_le_mul_of_nonneg_right hAr_N hN_pos.le
          linarith
        have h3 : M + N ≤ 2 * (M ^ α * N ^ β) := by
          linarith [hM_le_pow M N hM1 hN1 hMNk, hN_le_pow M N hM1 hN1 hNM2]
        calc (H1.edgeSet.ncard : ℝ) + ((allBic.map fun H ↦ H.edgeSet.ncard).sum : ℝ)
            ≤ Ar * (M + N) := h1.trans h2
          _ ≤ Ar * (2 * (M ^ α * N ^ β)) := mul_le_mul_of_nonneg_left h3 hAr_pos.le
          _ = (2 * Ar) * (M ^ α * N ^ β) := by ring
          _ ≤ (C / 2) * (M ^ α * N ^ β) :=
              mul_le_mul_of_nonneg_right hC_ge_2Ar (by positivity)
      have htot_sum : (Htot.edgeSet.ncard : ℝ) ≤
          (H1.edgeSet.ncard : ℝ) + ((allRec.map fun H ↦ H.edgeSet.ncard).sum : ℝ) +
          ((allBic.map fun H ↦ H.edgeSet.ncard).sum : ℝ) := by
        have hnat : Htot.edgeSet.ncard ≤ H1.edgeSet.ncard +
            (allRec.map fun H ↦ H.edgeSet.ncard).sum +
            (allBic.map fun H ↦ H.edgeSet.ncard).sum := by
          dsimp only [Hall] at hHtot_card
          rw [List.map_cons, List.sum_cons, List.map_append, List.sum_append,
            ← add_assoc] at hHtot_card
          exact hHtot_card
        have hR : (Htot.edgeSet.ncard : ℝ) ≤
            ((H1.edgeSet.ncard + (allRec.map fun H ↦ H.edgeSet.ncard).sum +
              (allBic.map fun H ↦ H.edgeSet.ncard).sum : ℕ) : ℝ) :=
          Nat.cast_le.mpr hnat
        simpa only [Nat.cast_add, Nat.cast_list_sum, List.map_map, Function.comp_def] using hR
      calc (Htot.edgeSet.ncard : ℝ)
          ≤ ((H1.edgeSet.ncard : ℝ) + ((allBic.map fun H ↦ H.edgeSet.ncard).sum : ℝ)) +
              ((allRec.map fun H ↦ H.edgeSet.ncard).sum : ℝ) := by linarith
        _ ≤ (C / 2) * (M ^ α * N ^ β) + (C / 2) * (M ^ α * N ^ β) :=
            add_le_add hadd_main (hrec_sum.trans hrec_main)
        _ = C * M ^ α * N ^ β := by ring
  exact fun m n M N hM1 hN1 hNM2 hMNk hmM hnN P S ↦
    hind (Nat.floor N) m n M N rfl hM1 hN1 hNM2 hMNk hmM hnN P S

/-- **Theorem 2.6** (`thm:3hop:halfspace`, `main.tex:508-513`): for every dimension `D ≥ 2` and
every `ε > 0`, there exists `C > 0` such that the incidence graph `G[P, S]` of any `n` points `P`
and `n` halfspaces `S` in `ℝ^D` admits a 3-hop spanner with at most
`C * n ^ ((3 * ⌊D/2⌋ - 2) / (2 * ⌊D/2⌋ - 1) + ε)` edges. -/
theorem thm_3hop_halfspace (D : ℕ) (hD : 2 ≤ D) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (P : Fin n → (Fin D → ℝ)) (S : Fin n → Halfspace D),
      ∃ H : SimpleGraph (Fin n ⊕ Fin n),
        IsHopSpanner (bipartiteGraph fun i j ↦ P i ∈ (S j).toSet) 3 H ∧
        (H.edgeSet.ncard : ℝ) ≤
          C * (n : ℝ) ^ ((3 * ((D / 2 : ℕ) : ℝ) - 2) / (2 * ((D / 2 : ℕ) : ℝ) - 1) + ε) := by
  obtain ⟨C, hC, hasym⟩ := exists_threeHopSpanner_halfspace_asym D hD hε
  refine ⟨C, hC, fun n P S ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨⊥, ?_, ?_⟩
    · rw [isHopSpanner_iff_walk]
      refine ⟨bot_le, fun x _ _ ↦ ?_⟩
      rcases x with i | j
      · exact Fin.elim0 i
      · exact Fin.elim0 j
    · simp only [edgeSet_bot, Set.ncard_empty, Nat.cast_zero]
      positivity
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hnk : (n : ℝ) ≤ (n : ℝ) ^ (D / 2) := by
      calc (n : ℝ) = (n : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (n : ℝ) ^ (D / 2) := pow_le_pow_right₀ hn1 (by omega)
    obtain ⟨H, hHspan, hHcard⟩ := hasym n n (n : ℝ) (n : ℝ) hn1 hn1 hn2 hnk le_rfl le_rfl P S
    refine ⟨H, hHspan, ?_⟩
    have hadd := (halfspace_exponent_identities (k := D / 2) (by omega) hε).2.2.1
    rw [mul_assoc, ← Real.rpow_add (by positivity), hadd] at hHcard
    exact hHcard

end Papers.arxiv_2504_05861
