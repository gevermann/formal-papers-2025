module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walid Ben-Ameur, Harmender Gahlawat,
   Alessandro Maddaloni, "Hunting a rabbit: complexity, approximability and some
   characterizations", arXiv:2502.15982, https://arxiv.org/abs/2502.15982, DOI:
   https://doi.org/10.1016/j.tcs.2026.115946. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15982.TwoStepHunting
public import TauCeti.Combinatorics.Digraph.Menger

import Papers.arxiv_2502_15982.PolyHelpers
import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.FinCases

/-!
# Bounded-Time Complexity: Symmetry and 2-to-3 Reduction (`arXiv:2502.15982`, Section 5.2)

Formalizes the strategy reversal symmetry and 2-to-3 hunting reduction equivalence of Section 5.2:
- `isBoundedWinningStrategy_reverse` and `isBoundedWinningStrategy_three_reverse` (Lemma 5.8);
- `boundedHuntingNumber_sum_completeGraph_three_iff` (Proposition 5.9 equivalence:
  `h(G, 2) ≤ k ↔ h(G ⊕g K_k, 3) ≤ k` for `k ≥ 4`).

The NP-completeness reduction for Proposition 5.9, Lemma 5.10, and Theorem 5.11 live in
`BoundedTimeNPComplete.lean`, and Proposition 5.12 lives in `LayeredCutApproximation.lean`.
-/

public section

namespace Papers.arxiv_2502_15982

open Computability

section SymmetryAndSumHelpers

/-- **Lemma 5.8**: Strategy reversal symmetry. If `W 0, ..., W (l - 1)` is a winning strategy on
symmetric digraph `D` within `l` rounds, then `W (l - 1), ..., W 0` is also winning. -/
theorem isBoundedWinningStrategy_reverse {V : Type*} {D : Digraph V} (hD : D.IsSymmetric)
    {k l : ℕ} (hl : 1 ≤ l) {W : ℕ → Set V}
    (hW : ∀ t < l, (W t).Finite ∧ (W t).ncard ≤ k)
    (hR : rabbitTerritory D Set.univ W (l - 1) = ∅) :
    let Wrev : ℕ → Set V := fun t ↦ if t < l then W (l - 1 - t) else ∅
    (∀ t < l, (Wrev t).Finite ∧ (Wrev t).ncard ≤ k) ∧
      rabbitTerritory D Set.univ Wrev (l - 1) = ∅ := by
  intro Wrev
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · simpa [Wrev, ht] using hW (l - 1 - t) (by omega)
  · by_contra hne
    obtain ⟨v, hv⟩ :=
      (rabbitTerritory_nonempty_iff_exists_finiteEscapeWalk D Set.univ Wrev (l - 1)).mp
        (Set.nonempty_iff_ne_empty.mpr hne)
    rw [isFiniteEscapeWalk_iff] at hv
    obtain ⟨-, hvW, hvA⟩ := hv
    let vrev : ℕ → V := fun t ↦ v (l - 1 - t)
    have hwalk : IsFiniteEscapeWalk D Set.univ W (l - 1) vrev := by
      refine isFiniteEscapeWalk_iff.mpr ⟨Set.mem_univ _, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
      · have hlt : l - 1 - t < l := by omega
        have hnot := hvW (l - 1 - t) (by omega)
        simp only [Wrev, hlt, ↓reduceIte] at hnot
        rwa [show l - 1 - (l - 1 - t) = t by omega] at hnot
      · have hadj := hvA (l - 1 - (t + 1)) (by omega)
        have heq : l - 1 - (t + 1) + 1 = l - 1 - t := by omega
        rw [heq] at hadj
        exact hD hadj
    have hmem := (rabbitTerritory_nonempty_iff_exists_finiteEscapeWalk D Set.univ W (l - 1)).mpr
      ⟨vrev, hwalk⟩
    rw [hR] at hmem
    exact Set.not_nonempty_empty hmem

/-- Explicit `l = 3` corollary of strategy reversal symmetry (Lemma 5.8). -/
lemma isBoundedWinningStrategy_three_reverse {V : Type*} {D : Digraph V} (hD : D.IsSymmetric)
    {k : ℕ} {W : ℕ → Set V} (hW : ∀ t < 3, (W t).Finite ∧ (W t).ncard ≤ k)
    (hR : rabbitTerritory D Set.univ W 2 = ∅) :
    let Wrev : ℕ → Set V := fun t ↦ if t < 3 then W (2 - t) else ∅
    (∀ t < 3, (Wrev t).Finite ∧ (Wrev t).ncard ≤ k) ∧
      rabbitTerritory D Set.univ Wrev 2 = ∅ :=
  isBoundedWinningStrategy_reverse hD (l := 3) (by decide) hW hR

private lemma preimage_inl_rabbitTerritory_sum {V U : Type*} (G : SimpleGraph V)
    (H : SimpleGraph U) (W : ℕ → Set (V ⊕ U)) (t : ℕ) :
    Sum.inl ⁻¹' rabbitTerritory (G ⊕g H).toDigraph Set.univ W t =
      rabbitTerritory G.toDigraph Set.univ (fun s ↦ Sum.inl ⁻¹' W s) t := by
  induction t with
  | zero => ext x; simp
  | succ t ih =>
    ext x
    simp only [rabbitTerritory_succ, Set.mem_preimage, Set.mem_sdiff,
      Digraph.mem_outImage_iff, SimpleGraph.toDigraph_adj]
    constructor
    · rintro ⟨⟨y | y, hy, hadj⟩, hxW⟩
      · refine ⟨⟨y, ?_, SimpleGraph.sum_adj_inl.mp hadj⟩, hxW⟩
        rw [← ih]; exact hy
      · exact (SimpleGraph.not_adj_sum_inl_inr x y hadj.symm).elim
    · rintro ⟨⟨y, hy, hadj⟩, hxW⟩
      refine ⟨⟨.inl y, ?_, SimpleGraph.sum_adj_inl.mpr hadj⟩, hxW⟩
      change y ∈ Sum.inl ⁻¹' rabbitTerritory (G ⊕g H).toDigraph Set.univ W t
      rw [ih]; exact hy

private lemma preimage_inr_rabbitTerritory_sum {V U : Type*} (G : SimpleGraph V)
    (H : SimpleGraph U) (W : ℕ → Set (V ⊕ U)) (t : ℕ) :
    Sum.inr ⁻¹' rabbitTerritory (G ⊕g H).toDigraph Set.univ W t =
      rabbitTerritory H.toDigraph Set.univ (fun s ↦ Sum.inr ⁻¹' W s) t := by
  induction t with
  | zero => ext x; simp
  | succ t ih =>
    ext x
    simp only [rabbitTerritory_succ, Set.mem_preimage, Set.mem_sdiff,
      Digraph.mem_outImage_iff, SimpleGraph.toDigraph_adj]
    constructor
    · rintro ⟨⟨y | y, hy, hadj⟩, hxW⟩
      · exact (SimpleGraph.not_adj_sum_inl_inr y x hadj).elim
      · refine ⟨⟨y, ?_, SimpleGraph.sum_adj_inr.mp hadj⟩, hxW⟩
        rw [← ih]; exact hy
    · rintro ⟨⟨y, hy, hadj⟩, hxW⟩
      refine ⟨⟨.inr y, ?_, SimpleGraph.sum_adj_inr.mpr hadj⟩, hxW⟩
      change y ∈ Sum.inr ⁻¹' rabbitTerritory (G ⊕g H).toDigraph Set.univ W t
      rw [ih]; exact hy

private lemma rabbitTerritory_sum_eq_empty_iff {V U : Type*} (G : SimpleGraph V)
    (H : SimpleGraph U) (W : ℕ → Set (V ⊕ U)) (t : ℕ) :
    rabbitTerritory (G ⊕g H).toDigraph Set.univ W t = ∅ ↔
      rabbitTerritory G.toDigraph Set.univ (fun s ↦ Sum.inl ⁻¹' W s) t = ∅ ∧
        rabbitTerritory H.toDigraph Set.univ (fun s ↦ Sum.inr ⁻¹' W s) t = ∅ := by
  rw [← preimage_inl_rabbitTerritory_sum G H W t, ← preimage_inr_rabbitTerritory_sum G H W t]
  constructor
  · intro h; simp [h]
  · rintro ⟨hL, hR⟩
    ext (x | x)
    · simpa using Set.eq_empty_iff_forall_notMem.mp hL x
    · simpa using Set.eq_empty_iff_forall_notMem.mp hR x

private lemma ncard_sum_eq {V U : Type*} [Finite V] [Finite U] (S : Set (V ⊕ U)) :
    S.ncard = (Sum.inl ⁻¹' S).ncard + (Sum.inr ⁻¹' S).ncard := by
  have hdisj : Disjoint (Sum.inl '' (Sum.inl ⁻¹' S)) (Sum.inr '' (Sum.inr ⁻¹' S)) :=
    Set.disjoint_left.mpr fun _ ⟨_, _, a⟩ ⟨_, _, b⟩ ↦ by cases a.trans b.symm
  have hS : S = Sum.inl '' (Sum.inl ⁻¹' S) ∪ Sum.inr '' (Sum.inr ⁻¹' S) := by
    ext (x | x) <;> simp
  conv_lhs => rw [hS, Set.ncard_union_eq hdisj,
    Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective]

private lemma rabbitTerritory_mono_strategy {V : Type*} (D : Digraph V) (S : Set V)
    {W₁ W₂ : ℕ → Set V} {t : ℕ} (h : ∀ s ≤ t, W₂ s ⊆ W₁ s) :
    rabbitTerritory D S W₁ t ⊆ rabbitTerritory D S W₂ t := by
  induction t with
  | zero =>
    rw [rabbitTerritory_zero, rabbitTerritory_zero]
    exact Set.sdiff_subset_sdiff_right (h 0 le_rfl)
  | succ t ih =>
    rw [rabbitTerritory_succ, rabbitTerritory_succ]
    exact Set.sdiff_subset_sdiff
      (D.outImage_mono (ih fun s hs ↦ h s (Nat.le_succ_of_le hs))) (h (t + 1) le_rfl)

private lemma rabbitTerritory_succ_shift {V : Type*} (D : Digraph V) (S : Set V)
    (W : ℕ → Set V) (t : ℕ) :
    rabbitTerritory D S W (t + 1) =
      rabbitTerritory D (D.outImage (S \ W 0)) (fun s ↦ W (s + 1)) t := by
  induction t with
  | zero => rw [rabbitTerritory_succ, rabbitTerritory_zero, rabbitTerritory_zero]
  | succ t ih => rw [rabbitTerritory_succ, ih, rabbitTerritory_succ]

end SymmetryAndSumHelpers

section TwoToThreeReduction

private lemma outImage_completeGraph_eq_univ {k : ℕ} {S : Set (Fin k)} (hS : 2 ≤ S.ncard) :
    (⊤ : SimpleGraph (Fin k)).toDigraph.outImage S = Set.univ := by
  have hcard : 1 < (Set.toFinite S).toFinset.card := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]; omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard
  rw [Set.Finite.mem_toFinset] at ha hb
  ext x
  simp only [Digraph.mem_outImage_iff, SimpleGraph.toDigraph_adj, SimpleGraph.top_adj,
    Set.mem_univ, iff_true]
  by_cases hxa : a = x
  · exact ⟨b, hb, fun hbx ↦ hab (hxa.trans hbx.symm)⟩
  · exact ⟨a, ha, hxa⟩

private lemma outImage_completeGraph_singleton {k : ℕ} (v : Fin k) :
    (⊤ : SimpleGraph (Fin k)).toDigraph.outImage {v} = {v}ᶜ := by
  ext x
  simp [SimpleGraph.toDigraph_adj, ne_comm]

private lemma sum_completeGraph_min_claim {V : Type*} [Finite V] (G : SimpleGraph V) {k : ℕ}
    (hk : 4 ≤ k) {W' : ℕ → Set (V ⊕ Fin k)}
    (hW' : ∀ t < 3, (W' t).ncard ≤ k)
    (hwin : rabbitTerritory (G ⊕g (⊤ : SimpleGraph (Fin k))).toDigraph Set.univ W' 2 = ∅)
    (hmin : ∀ W'' : ℕ → Set (V ⊕ Fin k), (∀ t < 3, (W'' t).ncard ≤ k) →
      rabbitTerritory (G ⊕g (⊤ : SimpleGraph (Fin k))).toDigraph Set.univ W'' 2 = ∅ →
      (W' 0).ncard + (W' 1).ncard + (W' 2).ncard ≤
        (W'' 0).ncard + (W'' 1).ncard + (W'' 2).ncard) :
    let C : ℕ → Set (Fin k) := fun t ↦ Sum.inr ⁻¹' W' t
    (∃ i : Fin 3, (C i.1).ncard = k) ∨
      (((C 0).ncard = 0 ∧ (C 1).ncard = k - 1 ∧ (C 2).ncard = k - 1) ∨
        ((C 0).ncard = k - 1 ∧ (C 1).ncard = k - 1 ∧ (C 2).ncard = 0)) ∨
      ((C 0).ncard = k - 1 ∧ (C 1).ncard = k - 2 ∧ (C 2).ncard = k - 1) := by
  classical
  let T := (⊤ : SimpleGraph (Fin k))
  let A : ℕ → Set V := fun t ↦ Sum.inl ⁻¹' W' t
  let C : ℕ → Set (Fin k) := fun t ↦ Sum.inr ⁻¹' W' t
  let RC : ℕ → Set (Fin k) := rabbitTerritory T.toDigraph Set.univ C
  have hRG_win : rabbitTerritory G.toDigraph Set.univ A 2 = ∅ :=
    ((rabbitTerritory_sum_eq_empty_iff G T W' 2).mp hwin).1
  have hRC_win : RC 2 = ∅ := ((rabbitTerritory_sum_eq_empty_iff G T W' 2).mp hwin).2
  have hC_le : ∀ t < 3, (C t).ncard ≤ k := fun t ht ↦ by
    have := ncard_sum_eq (W' t); have := hW' t ht; dsimp only [C]; omega
  have hC_min : ∀ C'' : ℕ → Set (Fin k), (∀ t < 3, C'' t ⊆ C t) →
      rabbitTerritory T.toDigraph Set.univ C'' 2 = ∅ → ∀ t < 3, C'' t = C t := by
    intro C'' hsub hwinC'' t ht
    let W'' : ℕ → Set (V ⊕ Fin k) := fun s ↦ Sum.inl '' A s ∪ Sum.inr '' C'' s
    have hdisj : ∀ s, Disjoint (Sum.inl '' A s) (Sum.inr '' C'' s) := fun s ↦
      Set.disjoint_left.mpr fun _ ⟨_, _, a⟩ ⟨_, _, b⟩ ↦ by cases a.trans b.symm
    have hW''_inl : ∀ s, Sum.inl ⁻¹' W'' s = A s := fun s ↦ by
      ext x; simp [W'']
    have hW''_inr : ∀ s, Sum.inr ⁻¹' W'' s = C'' s := fun s ↦ by
      ext x; simp [W'']
    have hW''_card : ∀ s < 3, (W'' s).ncard ≤ (W' s).ncard := fun s hs ↦ by
      rw [ncard_sum_eq, hW''_inl s, hW''_inr s, ncard_sum_eq (W' s)]
      have hc := Set.ncard_le_ncard (hsub s hs) (Set.toFinite _)
      dsimp only [A, C] at hc ⊢
      omega
    have hW''_win : rabbitTerritory (G ⊕g T).toDigraph Set.univ W'' 2 = ∅ := by
      rw [rabbitTerritory_sum_eq_empty_iff]
      refine ⟨?_, ?_⟩
      · simpa [hW''_inl] using hRG_win
      · simpa [hW''_inr] using hwinC''
    have hle := hmin W'' (fun s hs ↦ (hW''_card s hs).trans (hW' s hs)) hW''_win
    have hc0 := hW''_card 0 (by decide)
    have hc1 := hW''_card 1 (by decide)
    have hc2 := hW''_card 2 (by decide)
    have hfin : ∀ s < 3, (C'' s).ncard = (C s).ncard := fun s hs ↦ by
      have e0 := ncard_sum_eq (W'' 0); have e1 := ncard_sum_eq (W'' 1)
      have e2 := ncard_sum_eq (W'' 2)
      have f0 := ncard_sum_eq (W' 0); have f1 := ncard_sum_eq (W' 1)
      have f2 := ncard_sum_eq (W' 2)
      rw [hW''_inl 0, hW''_inr 0] at e0
      rw [hW''_inl 1, hW''_inr 1] at e1
      rw [hW''_inl 2, hW''_inr 2] at e2
      have c0 := Set.ncard_le_ncard (hsub 0 (by decide)) (Set.toFinite _)
      have c1 := Set.ncard_le_ncard (hsub 1 (by decide)) (Set.toFinite _)
      have c2 := Set.ncard_le_ncard (hsub 2 (by decide)) (Set.toFinite _)
      dsimp only [A, C] at e0 e1 e2 c0 c1 c2 ⊢
      rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2) with rfl | rfl | rfl <;> omega
    exact Set.eq_of_subset_of_ncard_le (hsub t ht) (hfin t ht).ge (Set.toFinite _)
  by_cases h1 : ∃ i : Fin 3, (C i.1).ncard = k
  · exact Or.inl h1
  right
  have hC_lt : ∀ t < 3, (C t).ncard < k := fun t ht ↦
    lt_of_le_of_ne (hC_le t ht) fun h ↦ h1 ⟨⟨t, ht⟩, h⟩
  have hRC0_ne2 : (RC 0).ncard ≥ 2 → C 0 = ∅ := fun h2 ↦ by
    let C'' : ℕ → Set (Fin k) := fun t ↦ if t = 0 then ∅ else C t
    have hout0 : T.toDigraph.outImage (RC 0) = Set.univ := outImage_completeGraph_eq_univ h2
    have hout0'' : T.toDigraph.outImage (rabbitTerritory T.toDigraph Set.univ C'' 0) =
        Set.univ := by
      have hsub : RC 0 ⊆ rabbitTerritory T.toDigraph Set.univ C'' 0 :=
        rabbitTerritory_mono_strategy T.toDigraph Set.univ fun s _ ↦ by
          dsimp [C'']; split_ifs <;> simp
      exact Set.eq_univ_iff_forall.mpr fun x ↦
        T.toDigraph.outImage_mono hsub (hout0 ▸ Set.mem_univ x)
    have hRC1'' : rabbitTerritory T.toDigraph Set.univ C'' 1 = RC 1 := by
      dsimp [RC]; rw [rabbitTerritory_succ, rabbitTerritory_succ, hout0'', hout0]; simp [C'']
    have hRC2'' : rabbitTerritory T.toDigraph Set.univ C'' 2 = ∅ := by
      have h2' := hRC_win
      dsimp [RC] at h2'
      rw [rabbitTerritory_succ, hRC1'', show C'' 2 = C 2 by simp [C'']]
      rw [rabbitTerritory_succ] at h2'
      exact h2'
    have heq := hC_min C'' (fun t _ ↦ by dsimp [C'']; split_ifs <;> simp) hRC2'' 0 (by decide)
    simpa [C''] using heq.symm
  have hRC1_le : (RC 1).ncard ≤ 1 := by
    by_contra h2
    push Not at h2
    let C'' : ℕ → Set (Fin k) := fun t ↦ if t = 2 then C 2 else ∅
    have hout1 : T.toDigraph.outImage (RC 1) = Set.univ := outImage_completeGraph_eq_univ h2
    have hRC0'' : rabbitTerritory T.toDigraph Set.univ C'' 0 = Set.univ := by simp [C'']
    have hout0'' : T.toDigraph.outImage (rabbitTerritory T.toDigraph Set.univ C'' 0) =
        Set.univ := by
      rw [hRC0'']
      exact outImage_completeGraph_eq_univ (by rw [Set.ncard_univ, Nat.card_fin]; omega)
    have hRC1'' : rabbitTerritory T.toDigraph Set.univ C'' 1 = Set.univ := by
      rw [rabbitTerritory_succ, hout0'']; simp [C'']
    have hout1'' : T.toDigraph.outImage (rabbitTerritory T.toDigraph Set.univ C'' 1) =
        Set.univ := by
      rw [hRC1'']
      exact outImage_completeGraph_eq_univ (by rw [Set.ncard_univ, Nat.card_fin]; omega)
    have hRC2'' : rabbitTerritory T.toDigraph Set.univ C'' 2 = ∅ := by
      have hsub : RC 2 = T.toDigraph.outImage (RC 1) \ C 2 := by
        dsimp [RC]; rw [rabbitTerritory_succ]
      rw [hout1] at hsub
      rw [rabbitTerritory_succ, hout1'', show C'' 2 = C 2 by simp [C''], ← hsub]
      exact hRC_win
    have hC_sub'' : ∀ t < 3, C'' t ⊆ C t := fun t _ ↦ by
      dsimp [C'']; split_ifs with ht <;> simp [ht]
    have hC0_e : C 0 = ∅ := by
      have heq := hC_min C'' hC_sub'' hRC2'' 0 (by decide)
      simpa [C''] using heq.symm
    have hC1_e : C 1 = ∅ := by
      have heq := hC_min C'' hC_sub'' hRC2'' 1 (by decide)
      simpa [C''] using heq.symm
    have hRC1_univ : RC 1 = Set.univ := by
      have h0 : RC 0 = Set.univ := by
        dsimp [RC]; rw [rabbitTerritory_zero, hC0_e, Set.sdiff_empty]
      have ho0 : T.toDigraph.outImage (RC 0) = Set.univ := by
        rw [h0]; exact outImage_completeGraph_eq_univ (by rw [Set.ncard_univ, Nat.card_fin]; omega)
      dsimp [RC]; rw [rabbitTerritory_succ]; change T.toDigraph.outImage (RC 0) \ C 1 = Set.univ
      rw [ho0, hC1_e, Set.sdiff_empty]
    have ho1 : T.toDigraph.outImage (RC 1) = Set.univ := by
      rw [hRC1_univ]
      exact outImage_completeGraph_eq_univ (by rw [Set.ncard_univ, Nat.card_fin]; omega)
    have hC2_univ : C 2 = Set.univ := by
      have h2' := hRC_win
      dsimp [RC] at h2'
      rw [rabbitTerritory_succ] at h2'
      change T.toDigraph.outImage (RC 1) \ C 2 = ∅ at h2'
      rw [ho1] at h2'
      exact Set.eq_univ_of_univ_subset (Set.sdiff_eq_empty.mp h2')
    have hC2_card : (C 2).ncard = k := by rw [hC2_univ, Set.ncard_univ, Nat.card_fin]
    exact (hC_lt 2 (by decide)).ne hC2_card
  have hC0_cases : (C 0).ncard = 0 ∨ (C 0).ncard = k - 1 := by
    by_cases h0 : (C 0).ncard = k - 1
    · exact Or.inr h0
    · have hrc0_card : (RC 0).ncard = k - (C 0).ncard := by
        have hc := Set.ncard_add_ncard_compl (C 0)
        simp only [Nat.card_fin] at hc
        have h0' : RC 0 = (C 0)ᶜ := by ext x; simp [RC]
        rw [h0']; omega
      have hlt0 := hC_lt 0 (by decide)
      have he := hRC0_ne2 (by omega)
      left; simp [he]
  rcases hC0_cases with hC0_0 | hC0_km1
  · left; left
    have hC0_e : C 0 = ∅ := (Set.ncard_eq_zero (hs := Set.toFinite _)).mp hC0_0
    have hRC0 : RC 0 = Set.univ := by
      dsimp [RC]; rw [rabbitTerritory_zero, hC0_e, Set.sdiff_empty]
    have ho0 : T.toDigraph.outImage (RC 0) = Set.univ := by
      rw [hRC0]; exact outImage_completeGraph_eq_univ (by rw [Set.ncard_univ, Nat.card_fin]; omega)
    have hRC1 : RC 1 = (C 1)ᶜ := by
      dsimp [RC]; rw [rabbitTerritory_succ]; change T.toDigraph.outImage (RC 0) \ C 1 = (C 1)ᶜ
      rw [ho0]; ext x; simp
    have hRC1_card : (RC 1).ncard = k - (C 1).ncard := by
      have hc := Set.ncard_add_ncard_compl (C 1)
      simp only [Nat.card_fin] at hc
      rw [hRC1]; omega
    have hlt1 := hC_lt 1 (by decide)
    have hC1_km1 : (C 1).ncard = k - 1 := by omega
    have hRC1_one : (RC 1).ncard = 1 := by omega
    obtain ⟨v, hv⟩ := Set.ncard_eq_one.mp hRC1_one
    have ho1 : T.toDigraph.outImage (RC 1) = {v}ᶜ := by
      rw [hv]; exact outImage_completeGraph_singleton v
    have hsub2 : {v}ᶜ ⊆ C 2 := by
      have h2' := hRC_win
      dsimp [RC] at h2'; rw [rabbitTerritory_succ] at h2'
      change T.toDigraph.outImage (RC 1) \ C 2 = ∅ at h2'
      rw [ho1] at h2'
      exact Set.sdiff_eq_empty.mp h2'
    have hcard_compl : ({v}ᶜ : Set (Fin k)).ncard = k - 1 := by
      rw [Set.ncard_compl, Set.ncard_singleton, Nat.card_fin]
    have hle2 := hcard_compl ▸ Set.ncard_le_ncard hsub2 (Set.toFinite _)
    have hlt2 := hC_lt 2 (by decide)
    dsimp only [C] at hC0_0 hC1_km1 hle2 hlt2 ⊢
    exact ⟨hC0_0, hC1_km1, by omega⟩
  · have hRC0_card : (RC 0).ncard = 1 := by
      have hc := Set.ncard_add_ncard_compl (C 0)
      simp only [Nat.card_fin] at hc
      have h0 : RC 0 = (C 0)ᶜ := by ext x; simp [RC]
      rw [h0]; omega
    obtain ⟨u, hu⟩ := Set.ncard_eq_one.mp hRC0_card
    have ho0 : T.toDigraph.outImage (RC 0) = {u}ᶜ := by
      rw [hu]; exact outImage_completeGraph_singleton u
    have hRC1_eq : RC 1 = {u}ᶜ \ C 1 := by
      dsimp [RC]; rw [rabbitTerritory_succ]; change T.toDigraph.outImage (RC 0) \ C 1 = _
      rw [ho0]
    by_cases hRC1_e : RC 1 = ∅
    · left; right
      have hsub1 : {u}ᶜ ⊆ C 1 := Set.sdiff_eq_empty.mp (hRC1_eq ▸ hRC1_e)
      have hcard_compl : ({u}ᶜ : Set (Fin k)).ncard = k - 1 := by
        rw [Set.ncard_compl, Set.ncard_singleton, Nat.card_fin]
      have hle1 := hcard_compl ▸ Set.ncard_le_ncard hsub1 (Set.toFinite _)
      have hlt1 := hC_lt 1 (by decide)
      let C'' : ℕ → Set (Fin k) := fun t ↦ if t = 2 then ∅ else C t
      have hRC2'' : rabbitTerritory T.toDigraph Set.univ C'' 2 = ∅ := by
        have h1 : rabbitTerritory T.toDigraph Set.univ C'' 1 = RC 1 := by
          dsimp [RC]; rw [rabbitTerritory_succ, rabbitTerritory_succ]
          have h0 : rabbitTerritory T.toDigraph Set.univ C'' 0 =
              rabbitTerritory T.toDigraph Set.univ C 0 := by
            simp [C'']
          rw [h0]; simp [C'']
        rw [rabbitTerritory_succ, h1, hRC1_e, Digraph.outImage_empty, Set.empty_sdiff]
      have hC2_e : C 2 = ∅ :=
        (hC_min C'' (fun t _ ↦ by dsimp [C'']; split_ifs <;> simp) hRC2'' 2 (by decide)).symm
      dsimp only [C] at hC0_km1 hle1 hlt1 hC2_e ⊢
      exact ⟨hC0_km1, by omega, by simp [hC2_e]⟩
    · right
      have hRC1_pos : 0 < (RC 1).ncard := (Set.ncard_pos (Set.toFinite _)).mpr
        (Set.nonempty_iff_ne_empty.mpr hRC1_e)
      have hRC1_one : (RC 1).ncard = 1 := by omega
      obtain ⟨v, hv⟩ := Set.ncard_eq_one.mp hRC1_one
      have hv_mem : v ∈ {u}ᶜ \ C 1 := by rw [← hRC1_eq, hv]; exact Set.mem_singleton v
      have huv : u ≠ v := fun h ↦ by subst h; simp at hv_mem
      have ho1 : T.toDigraph.outImage (RC 1) = {v}ᶜ := by
        rw [hv]; exact outImage_completeGraph_singleton v
      have hsub2 : {v}ᶜ ⊆ C 2 := by
        have h2' := hRC_win
        dsimp [RC] at h2'; rw [rabbitTerritory_succ] at h2'
        change T.toDigraph.outImage (RC 1) \ C 2 = ∅ at h2'
        rw [ho1] at h2'
        exact Set.sdiff_eq_empty.mp h2'
      have hcard_compl : ({v}ᶜ : Set (Fin k)).ncard = k - 1 := by
        rw [Set.ncard_compl, Set.ncard_singleton, Nat.card_fin]
      have hle2 := hcard_compl ▸ Set.ncard_le_ncard hsub2 (Set.toFinite _)
      have hlt2 := hC_lt 2 (by decide)
      have hu_nin : u ∉ C 1 := by
        let C'' : ℕ → Set (Fin k) := fun t ↦ if t = 1 then C 1 \ {u} else C t
        have hRC1'' : rabbitTerritory T.toDigraph Set.univ C'' 1 = RC 1 := by
          have h0 : rabbitTerritory T.toDigraph Set.univ C'' 0 = RC 0 := by simp [RC, C'']
          rw [rabbitTerritory_succ, h0, ho0]
          ext x
          simp only [C'', ↓reduceIte, Set.mem_sdiff, Set.mem_compl_iff, Set.mem_singleton_iff,
            hRC1_eq, not_and, not_not]
          tauto
        have hRC2'' : rabbitTerritory T.toDigraph Set.univ C'' 2 = ∅ := by
          have h2' := hRC_win
          dsimp [RC] at h2' ⊢
          rw [rabbitTerritory_succ] at h2'
          change T.toDigraph.outImage (RC 1) \ C 2 = ∅ at h2'
          rw [rabbitTerritory_succ, hRC1'']
          simpa [C''] using h2'
        have heq := hC_min C'' (fun t _ ↦ by
          dsimp [C'']; by_cases ht1 : t = 1
          · subst ht1; simp [Set.sdiff_subset]
          · simp [ht1]) hRC2'' 1 (by decide)
        intro huC1
        have hmem' : u ∈ C'' 1 := heq.symm ▸ huC1
        simp [C''] at hmem'
      have hsub_C1 : ({u}ᶜ \ {v} : Set (Fin k)) ⊆ C 1 := fun x hx ↦ by
        by_contra hxC1
        have hxRC1 : x ∈ RC 1 := by rw [hRC1_eq]; exact ⟨hx.1, hxC1⟩
        rw [hv, Set.mem_singleton_iff] at hxRC1
        exact hx.2 hxRC1
      have hC1_sub : C 1 ⊆ ({u}ᶜ \ {v} : Set (Fin k)) := fun x hx ↦
        ⟨fun hxu ↦ hu_nin (hxu ▸ hx), fun hxv ↦ hv_mem.2 (hxv ▸ hx)⟩
      have hC1_eq : C 1 = ({u}ᶜ \ {v} : Set (Fin k)) := Set.Subset.antisymm hC1_sub hsub_C1
      have hC1_card : (C 1).ncard = k - 2 := by
        rw [hC1_eq, Set.ncard_sdiff (Set.singleton_subset_iff.mpr (by simpa using huv.symm)),
          Set.ncard_compl, Set.ncard_singleton, Set.ncard_singleton, Nat.card_fin]
        omega
      dsimp only [C] at hC0_km1 hC1_card hle2 hlt2 ⊢
      exact ⟨hC0_km1, hC1_card, by omega⟩

private lemma two_step_of_sum_case1_zero {V : Type*} [Finite V] (G : SimpleGraph V) {k : ℕ}
    {W' : ℕ → Set (V ⊕ Fin k)} (hW' : ∀ t < 3, (W' t).ncard ≤ k)
    (hwin : rabbitTerritory (G ⊕g (⊤ : SimpleGraph (Fin k))).toDigraph Set.univ W' 2 = ∅)
    (hC0 : (Sum.inr ⁻¹' W' 0).ncard = k) :
    boundedHuntingNumber G.toDigraph 2 ≤ k := by
  let A : ℕ → Set V := fun t ↦ Sum.inl ⁻¹' W' t
  have hRG := ((rabbitTerritory_sum_eq_empty_iff G (⊤ : SimpleGraph (Fin k)) W' 2).mp hwin).1
  have hA_le : ∀ t < 3, (A t).ncard + (Sum.inr ⁻¹' W' t).ncard ≤ k := fun t ht ↦ by
    simpa [ncard_sum_eq] using hW' t ht
  have hA0_e : A 0 = ∅ := by
    have := hA_le 0 (by decide)
    exact (Set.ncard_eq_zero (hs := Set.toFinite _)).mp (by omega)
  have hRG0 : rabbitTerritory G.toDigraph Set.univ A 0 = Set.univ := by simp [hA0_e]
  have hRG1 : rabbitTerritory G.toDigraph Set.univ A 1 =
      G.toDigraph.outImage Set.univ \ A 1 := by
    simp [rabbitTerritory_succ, hRG0]
  have hRG2 : G.toDigraph.outImage (G.toDigraph.outImage Set.univ \ A 1) ⊆ A 2 := by
    have hRG' := hRG
    rw [rabbitTerritory_succ] at hRG'
    change G.toDigraph.outImage (rabbitTerritory G.toDigraph Set.univ A 1) \ A 2 = ∅ at hRG'
    rw [← hRG1]
    exact Set.sdiff_eq_empty.mp hRG'
  rw [boundedHuntingNumber_two_le_iff]
  refine ⟨A 1, by have := hA_le 1 (by decide); omega, ?_⟩
  have hsub : G.toDigraph.outImage (A 1)ᶜ ⊆ A 2 := by
    rintro y ⟨x, hxA1, hadj⟩
    have hxU : x ∈ G.toDigraph.outImage Set.univ :=
      ⟨y, Set.mem_univ y, (SimpleGraph.toDigraph_adj G y x).mpr
        ((SimpleGraph.toDigraph_adj G x y).mp hadj).symm⟩
    exact hRG2 ⟨x, ⟨hxU, hxA1⟩, hadj⟩
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by have := hA_le 2 (by decide); omega)

private lemma two_step_of_sum_case1_one {V : Type*} [Finite V] (G : SimpleGraph V) {k : ℕ}
    {W' : ℕ → Set (V ⊕ Fin k)} (hW' : ∀ t < 3, (W' t).ncard ≤ k)
    (hwin : rabbitTerritory (G ⊕g (⊤ : SimpleGraph (Fin k))).toDigraph Set.univ W' 2 = ∅)
    (hC1 : (Sum.inr ⁻¹' W' 1).ncard = k) :
    boundedHuntingNumber G.toDigraph 2 ≤ k := by
  let A : ℕ → Set V := fun t ↦ Sum.inl ⁻¹' W' t
  have hRG := ((rabbitTerritory_sum_eq_empty_iff G (⊤ : SimpleGraph (Fin k)) W' 2).mp hwin).1
  have hA_le : ∀ t < 3, (A t).ncard + (Sum.inr ⁻¹' W' t).ncard ≤ k := fun t ht ↦ by
    simpa [ncard_sum_eq] using hW' t ht
  have hA1_e : A 1 = ∅ := by
    have := hA_le 1 (by decide)
    exact (Set.ncard_eq_zero (hs := Set.toFinite _)).mp (by omega)
  let R₀ : Set V := (A 0)ᶜ
  let R₁ : Set V := G.toDigraph.outImage R₀
  let V₀ : Set V := {v | ∃ u, G.Adj v u}
  have hRG0 : rabbitTerritory G.toDigraph Set.univ A 0 = R₀ := by ext x; simp [R₀]
  have hRG1 : rabbitTerritory G.toDigraph Set.univ A 1 = R₁ := by
    simp [R₁, rabbitTerritory_succ, hRG0, hA1_e]
  have hRG2 : G.toDigraph.outImage R₁ ⊆ A 2 := by
    have hRG' := hRG
    rw [rabbitTerritory_succ] at hRG'
    change G.toDigraph.outImage (rabbitTerritory G.toDigraph Set.univ A 1) \ A 2 = ∅ at hRG'
    rw [hRG1] at hRG'
    exact Set.sdiff_eq_empty.mp hRG'
  have hOut_card : (G.toDigraph.outImage R₁).ncard ≤ k :=
    (Set.ncard_le_ncard hRG2 (Set.toFinite _)).trans (by have := hA_le 2 (by decide); omega)
  have hR₁_V₀ : R₁ ⊆ V₀ := by
    rintro y ⟨x, _, hadj⟩
    exact ⟨x, ((SimpleGraph.toDigraph_adj G x y).mp hadj).symm⟩
  have hR₀V₀_Out : R₀ ∩ V₀ ⊆ G.toDigraph.outImage R₁ := by
    rintro v ⟨hvR₀, u, huv⟩
    have huR₁ : u ∈ R₁ := ⟨v, hvR₀, (SimpleGraph.toDigraph_adj G v u).mpr huv⟩
    exact ⟨u, huR₁, (SimpleGraph.toDigraph_adj G u v).mpr huv.symm⟩
  have hV₀_sub : V₀ ⊆ A 0 ∪ (R₀ ∩ V₀) := fun v hv ↦ by
    by_cases hvA : v ∈ A 0
    · exact Or.inl hvA
    · exact Or.inr ⟨hvA, hv⟩
  have hV₀_card : V₀.ncard ≤ 2 * k := by
    have h1 := Set.ncard_le_ncard hV₀_sub (Set.toFinite _)
    have h2 := Set.ncard_union_le (A 0) (R₀ ∩ V₀)
    have h3 := Set.ncard_le_ncard hR₀V₀_Out (Set.toFinite _)
    have hA0 := hA_le 0 (by decide)
    omega
  rw [boundedHuntingNumber_two_le_iff]
  by_cases hR₁_le : R₁.ncard ≤ k
  · refine ⟨A 0, by have := hA_le 0 (by decide); omega, ?_⟩
    simpa [R₁, R₀] using hR₁_le
  · refine ⟨G.toDigraph.outImage R₁, hOut_card, ?_⟩
    have hsub : G.toDigraph.outImage (G.toDigraph.outImage R₁)ᶜ ⊆ V₀ \ R₁ := by
      rintro x ⟨y, hy, hadj⟩
      have hxy := (SimpleGraph.toDigraph_adj G y x).mp hadj
      refine ⟨⟨y, hxy.symm⟩, fun hxR₁ ↦
        hy ⟨x, hxR₁, (SimpleGraph.toDigraph_adj G x y).mpr hxy.symm⟩⟩
    have hdiff_card : (V₀ \ R₁).ncard = V₀.ncard - R₁.ncard := by
      have := Set.ncard_sdiff hR₁_V₀
      omega
    have hnc := Set.ncard_le_ncard hsub (Set.toFinite _)
    omega

private lemma two_step_of_sum_case2 {V : Type*} [Finite V] (G : SimpleGraph V) {k : ℕ}
    (hk : 1 ≤ k) {W' : ℕ → Set (V ⊕ Fin k)} (hW' : ∀ t < 3, (W' t).ncard ≤ k)
    (hwin : rabbitTerritory (G ⊕g (⊤ : SimpleGraph (Fin k))).toDigraph Set.univ W' 2 = ∅)
    (hC0 : (Sum.inr ⁻¹' W' 0).ncard = 0)
    (hC1 : (Sum.inr ⁻¹' W' 1).ncard = k - 1)
    (hC2 : (Sum.inr ⁻¹' W' 2).ncard = k - 1) :
    boundedHuntingNumber G.toDigraph 2 ≤ k := by
  let A : ℕ → Set V := fun t ↦ Sum.inl ⁻¹' W' t
  have hRG := ((rabbitTerritory_sum_eq_empty_iff G (⊤ : SimpleGraph (Fin k)) W' 2).mp hwin).1
  have hA_le : ∀ t < 3, (A t).ncard + (Sum.inr ⁻¹' W' t).ncard ≤ k := fun t ht ↦ by
    simpa [ncard_sum_eq] using hW' t ht
  have hA0_le : (A 0).ncard ≤ k := by have := hA_le 0 (by decide); omega
  have hA1_le : (A 1).ncard ≤ 1 := by have := hA_le 1 (by decide); omega
  have hA2_le : (A 2).ncard ≤ 1 := by have := hA_le 2 (by decide); omega
  let J : Set V := (A 0)ᶜ
  let R₁ : Set V := G.toDigraph.outImage J \ A 1
  have hRG0 : rabbitTerritory G.toDigraph Set.univ A 0 = J := by ext x; simp [J]
  have hRG1 : rabbitTerritory G.toDigraph Set.univ A 1 = R₁ := by
    simp [R₁, rabbitTerritory_succ, hRG0]
  have hR₁_A2 : G.toDigraph.outImage R₁ ⊆ A 2 := by
    have hRG' := hRG
    rw [rabbitTerritory_succ] at hRG'
    change G.toDigraph.outImage (rabbitTerritory G.toDigraph Set.univ A 1) \ A 2 = ∅ at hRG'
    rw [hRG1] at hRG'
    exact Set.sdiff_eq_empty.mp hRG'
  have hbad : ∀ ⦃p q a b : V⦄, p ∈ R₁ → q ∈ R₁ → a ≠ b → G.Adj p a → G.Adj q b → False := by
    intro p q a b hp hq hab hpa hqb
    have ha : a ∈ A 2 := hR₁_A2 ⟨p, hp, (SimpleGraph.toDigraph_adj G p a).mpr hpa⟩
    have hb : b ∈ A 2 := hR₁_A2 ⟨q, hq, (SimpleGraph.toDigraph_adj G q b).mpr hqb⟩
    have hpair : ({a, b} : Set V).ncard ≤ (A 2).ncard :=
      Set.ncard_le_ncard (Set.insert_subset ha (Set.singleton_subset_iff.mpr hb)) (Set.toFinite _)
    rw [Set.ncard_pair hab] at hpair
    omega
  have hbad2 : ∀ ⦃x y : V⦄, x ∈ G.toDigraph.outImage J → y ∈ G.toDigraph.outImage J →
      G.Adj x y → x ∈ A 1 ∨ y ∈ A 1 := by
    intro x y hx hy hxy
    by_contra hnot
    push Not at hnot
    exact hbad ⟨hx, hnot.1⟩ ⟨hy, hnot.2⟩ hxy.symm.ne hxy hxy.symm
  have hbad3 : ∀ ⦃x y z : V⦄, x ∈ G.toDigraph.outImage J → y ∈ G.toDigraph.outImage J →
      z ∈ G.toDigraph.outImage J → x ≠ y → y ≠ z → x ≠ z →
      (x ∉ A 1 ∧ y ∉ A 1 → False) → (x ∉ A 1 ∧ z ∉ A 1 → False) →
      (y ∉ A 1 ∧ z ∉ A 1 → False) → False := by
    intro x y z _ _ _ hxy hyz hxz h1 h2 h3
    by_cases hx : x ∈ A 1 <;> by_cases hy : y ∈ A 1 <;> by_cases hz : z ∈ A 1
    · have hc : ({x, y} : Set V).ncard ≤ (A 1).ncard :=
        Set.ncard_le_ncard (Set.insert_subset hx (Set.singleton_subset_iff.mpr hy))
          (Set.toFinite _)
      rw [Set.ncard_pair hxy] at hc; omega
    · have hc : ({x, y} : Set V).ncard ≤ (A 1).ncard :=
        Set.ncard_le_ncard (Set.insert_subset hx (Set.singleton_subset_iff.mpr hy))
          (Set.toFinite _)
      rw [Set.ncard_pair hxy] at hc; omega
    · have hc : ({x, z} : Set V).ncard ≤ (A 1).ncard :=
        Set.ncard_le_ncard (Set.insert_subset hx (Set.singleton_subset_iff.mpr hz))
          (Set.toFinite _)
      rw [Set.ncard_pair hxz] at hc; omega
    · exact h3 ⟨hy, hz⟩
    · have hc : ({y, z} : Set V).ncard ≤ (A 1).ncard :=
        Set.ncard_le_ncard (Set.insert_subset hy (Set.singleton_subset_iff.mpr hz))
          (Set.toFinite _)
      rw [Set.ncard_pair hyz] at hc; omega
    · exact h2 ⟨hx, hz⟩
    · exact h1 ⟨hx, hy⟩
    · exact h1 ⟨hx, hy⟩
  have hno_disj : ∀ ⦃u₁ v₁ u₂ v₂ : V⦄, u₁ ∈ J → v₁ ∈ J → u₂ ∈ J → v₂ ∈ J →
      G.Adj u₁ v₁ → G.Adj u₂ v₂ → u₁ = u₂ ∨ u₁ = v₂ ∨ v₁ = u₂ ∨ v₁ = v₂ := by
    intro u₁ v₁ u₂ v₂ hu₁ hv₁ hu₂ hv₂ h1 h2
    by_contra hdisj
    push Not at hdisj
    have ho₁ : u₁ ∈ G.toDigraph.outImage J :=
      ⟨v₁, hv₁, (SimpleGraph.toDigraph_adj G v₁ u₁).mpr h1.symm⟩
    have ho₂ : v₁ ∈ G.toDigraph.outImage J :=
      ⟨u₁, hu₁, (SimpleGraph.toDigraph_adj G u₁ v₁).mpr h1⟩
    have ho₃ : u₂ ∈ G.toDigraph.outImage J :=
      ⟨v₂, hv₂, (SimpleGraph.toDigraph_adj G v₂ u₂).mpr h2.symm⟩
    have ho₄ : v₂ ∈ G.toDigraph.outImage J :=
      ⟨u₂, hu₂, (SimpleGraph.toDigraph_adj G u₂ v₂).mpr h2⟩
    rcases hbad2 ho₁ ho₂ h1 with hA | hA <;> rcases hbad2 ho₃ ho₄ h2 with hB | hB
    · have hc : ({u₁, u₂} : Set V).ncard ≤ (A 1).ncard :=
        Set.ncard_le_ncard (Set.insert_subset hA (Set.singleton_subset_iff.mpr hB))
          (Set.toFinite _)
      rw [Set.ncard_pair hdisj.1] at hc; omega
    · have hc : ({u₁, v₂} : Set V).ncard ≤ (A 1).ncard :=
        Set.ncard_le_ncard (Set.insert_subset hA (Set.singleton_subset_iff.mpr hB))
          (Set.toFinite _)
      rw [Set.ncard_pair hdisj.2.1] at hc; omega
    · have hc : ({v₁, u₂} : Set V).ncard ≤ (A 1).ncard :=
        Set.ncard_le_ncard (Set.insert_subset hA (Set.singleton_subset_iff.mpr hB))
          (Set.toFinite _)
      rw [Set.ncard_pair hdisj.2.2.1] at hc; omega
    · have hc : ({v₁, v₂} : Set V).ncard ≤ (A 1).ncard :=
        Set.ncard_le_ncard (Set.insert_subset hA (Set.singleton_subset_iff.mpr hB))
          (Set.toFinite _)
      rw [Set.ncard_pair hdisj.2.2.2] at hc; omega
  have hno_tri : ∀ ⦃a b c : V⦄, a ∈ J → b ∈ J → c ∈ J →
      G.Adj a b → G.Adj b c → G.Adj a c → False := by
    intro a b c ha hb hc hab hbc hac
    have hoa : a ∈ G.toDigraph.outImage J :=
      ⟨b, hb, (SimpleGraph.toDigraph_adj G b a).mpr hab.symm⟩
    have hob : b ∈ G.toDigraph.outImage J :=
      ⟨a, ha, (SimpleGraph.toDigraph_adj G a b).mpr hab⟩
    have hoc : c ∈ G.toDigraph.outImage J :=
      ⟨a, ha, (SimpleGraph.toDigraph_adj G a c).mpr hac⟩
    exact hbad3 hoa hob hoc hab.ne hbc.ne hac.ne
      (fun ⟨h1, h2⟩ ↦ (hbad2 hoa hob hab).elim h1 h2)
      (fun ⟨h1, h2⟩ ↦ (hbad2 hoa hoc hac).elim h1 h2)
      (fun ⟨h1, h2⟩ ↦ (hbad2 hob hoc hbc).elim h1 h2)
  have hcross_other : ∀ ⦃v w c z : V⦄, v ∈ A 0 → w ∈ J → c ∈ J → z ∈ J →
      G.Adj v w → G.Adj c z → w ≠ c → w ≠ z → False := by
    intro v w c z hv hw hc hz hvw hcz hwc hwz
    have hov : v ∈ G.toDigraph.outImage J :=
      ⟨w, hw, (SimpleGraph.toDigraph_adj G w v).mpr hvw.symm⟩
    have hoc : c ∈ G.toDigraph.outImage J :=
      ⟨z, hz, (SimpleGraph.toDigraph_adj G z c).mpr hcz.symm⟩
    have hoz : z ∈ G.toDigraph.outImage J :=
      ⟨c, hc, (SimpleGraph.toDigraph_adj G c z).mpr hcz⟩
    have hvc : v ≠ c := fun h ↦ hc (h ▸ hv)
    have hvz : v ≠ z := fun h ↦ hz (h ▸ hv)
    exact hbad3 hov hoc hoz hvc hcz.ne hvz
      (fun ⟨h1, h2⟩ ↦ hbad ⟨hov, h1⟩ ⟨hoc, h2⟩ hwz hvw hcz)
      (fun ⟨h1, h2⟩ ↦ hbad ⟨hov, h1⟩ ⟨hoz, h2⟩ hwc hvw hcz.symm)
      (fun ⟨h1, h2⟩ ↦ (hbad2 hoc hoz hcz).elim h1 h2)
  have hcross_pair : ∀ ⦃v₁ v₂ c z : V⦄, v₁ ∈ A 0 → v₂ ∈ A 0 → c ∈ J → z ∈ J →
      G.Adj v₁ c → G.Adj v₂ z → G.Adj c z → False := by
    intro v₁ v₂ c z hv₁ hv₂ hc hz h1c h2z hcz
    have ho1 : v₁ ∈ G.toDigraph.outImage J :=
      ⟨c, hc, (SimpleGraph.toDigraph_adj G c v₁).mpr h1c.symm⟩
    have ho2 : v₂ ∈ G.toDigraph.outImage J :=
      ⟨z, hz, (SimpleGraph.toDigraph_adj G z v₂).mpr h2z.symm⟩
    have hoc : c ∈ G.toDigraph.outImage J :=
      ⟨z, hz, (SimpleGraph.toDigraph_adj G z c).mpr hcz.symm⟩
    have hoz : z ∈ G.toDigraph.outImage J :=
      ⟨c, hc, (SimpleGraph.toDigraph_adj G c z).mpr hcz⟩
    have hnot_A1 : ∀ v ∈ A 0, v ∈ A 1 → False := fun v hv hv1 ↦ by
      have hcA : c ∉ A 1 := fun hc1 ↦ by
        have hvc : v ≠ c := fun h ↦ hc (h ▸ hv)
        have hpair : ({v, c} : Set V).ncard ≤ (A 1).ncard :=
          Set.ncard_le_ncard (Set.insert_subset hv1 (Set.singleton_subset_iff.mpr hc1))
            (Set.toFinite _)
        rw [Set.ncard_pair hvc] at hpair; omega
      have hzA : z ∉ A 1 := fun hz1 ↦ by
        have hvz : v ≠ z := fun h ↦ hz (h ▸ hv)
        have hpair : ({v, z} : Set V).ncard ≤ (A 1).ncard :=
          Set.ncard_le_ncard (Set.insert_subset hv1 (Set.singleton_subset_iff.mpr hz1))
            (Set.toFinite _)
        rw [Set.ncard_pair hvz] at hpair; omega
      exact (hbad2 hoc hoz hcz).elim hcA hzA
    by_cases hA1 : v₁ ∈ A 1
    · exact hnot_A1 v₁ hv₁ hA1
    · by_cases hA2 : v₂ ∈ A 1
      · exact hnot_A1 v₂ hv₂ hA2
      · exact hbad ⟨ho1, hA1⟩ ⟨ho2, hA2⟩ hcz.ne h1c h2z
  by_cases hJ_ind : ∀ u ∈ J, ∀ v ∈ J, ¬ G.Adj u v
  · rw [boundedHuntingNumber_two_le_iff]
    refine ⟨A 0, hA0_le, ?_⟩
    have hsub : G.toDigraph.outImage J ⊆ A 0 := by
      rintro y ⟨x, hxJ, hadj⟩
      by_contra hy
      exact hJ_ind x hxJ y hy ((SimpleGraph.toDigraph_adj G x y).mp hadj)
    simpa [J] using (Set.ncard_le_ncard hsub (Set.toFinite _)).trans hA0_le
  · push Not at hJ_ind
    obtain ⟨c₀, hc₀, z₀, hz₀, hc₀z₀⟩ := hJ_ind
    have hstar_all : ∀ ⦃c z x : V⦄, c ∈ J → z ∈ J → x ∈ J → G.Adj c z → x ≠ z →
        G.Adj x c → ∀ u ∈ J, ∀ v ∈ J, G.Adj u v → u = c ∨ v = c := by
      intro c z x hc hz hx hcz hxz hxc u hu v hv huv
      by_contra hnc
      push Not at hnc
      have hdisj := hno_disj hu hv hc hz huv hcz
      rcases hdisj with huc | rfl | hvc | rfl
      · exact hnc.1 huc
      · by_cases hvx : v = x
        · exact hno_tri hx hc hz hxc hcz (hvx ▸ huv.symm)
        · rcases hno_disj hx hc hz hv hxc huv with h1 | h1 | h1 | h1
          · exact hxz h1
          · exact hvx h1.symm
          · exact hcz.ne h1
          · exact hnc.2 h1.symm
      · exact hnc.2 hvc
      · by_cases hux : u = x
        · exact hno_tri hx hc hz hxc hcz (hux ▸ huv)
        · rcases hno_disj hx hc hu hz hxc huv with h1 | h1 | h1 | h1
          · exact hux h1.symm
          · exact hxz h1
          · exact hnc.1 h1.symm
          · exact hcz.ne h1
    have hex_center : ∃ c ∈ J,
        (∀ x ∈ J, ∀ y ∈ J, G.Adj x y → x = c ∨ y = c) ∧
        (∀ v ∈ A 0, ∀ w ∈ J, G.Adj v w → w = c) := by
      by_cases hstar : ∃ x ∈ J, x ≠ z₀ ∧ G.Adj x c₀
      · obtain ⟨x, hxJ, hxz, hxc⟩ := hstar
        refine ⟨c₀, hc₀, hstar_all hc₀ hz₀ hxJ hc₀z₀ hxz hxc, fun v hv w hw hvw ↦ ?_⟩
        by_contra hwc
        by_cases hwz : w = z₀
        · subst hwz
          exact hcross_other hv hz₀ hc₀ hxJ hvw hxc.symm hwc (Ne.symm hxz)
        · exact hcross_other hv hw hc₀ hz₀ hvw hc₀z₀ hwc hwz
      · by_cases hstar2 : ∃ x ∈ J, x ≠ c₀ ∧ G.Adj x z₀
        · obtain ⟨x, hxJ, hxc, hxz⟩ := hstar2
          refine ⟨z₀, hz₀, hstar_all hz₀ hc₀ hxJ hc₀z₀.symm hxc hxz, fun v hv w hw hvw ↦ ?_⟩
          by_contra hwz
          by_cases hwc : w = c₀
          · subst hwc
            exact hcross_other hv hc₀ hz₀ hxJ hvw hxz.symm hwz (Ne.symm hxc)
          · exact hcross_other hv hw hc₀ hz₀ hvw hc₀z₀ hwc hwz
        · have hall_edge : ∀ u ∈ J, ∀ v ∈ J, G.Adj u v →
              (u = c₀ ∧ v = z₀) ∨ (u = z₀ ∧ v = c₀) := by
            intro u hu v hv huv
            rcases hno_disj hu hv hc₀ hz₀ huv hc₀z₀ with huc | huz | hvc | hvz
            · by_cases hvz : v = z₀
              · exact Or.inl ⟨huc, hvz⟩
              · exact False.elim (hstar ⟨v, hv, hvz, huc ▸ huv.symm⟩)
            · by_cases hvc : v = c₀
              · exact Or.inr ⟨huz, hvc⟩
              · exact False.elim (hstar2 ⟨v, hv, hvc, huz ▸ huv.symm⟩)
            · by_cases huz : u = z₀
              · exact Or.inr ⟨huz, hvc⟩
              · exact False.elim (hstar ⟨u, hu, huz, hvc ▸ huv⟩)
            · by_cases huc : u = c₀
              · exact Or.inl ⟨huc, hvz⟩
              · exact False.elim (hstar2 ⟨u, hu, huc, hvz ▸ huv⟩)
          have hcross_only : ∀ v ∈ A 0, ∀ w ∈ J, G.Adj v w → w = c₀ ∨ w = z₀ :=
            fun v hv w hw hvw ↦ by
              by_contra hnot
              push Not at hnot
              exact hcross_other hv hw hc₀ hz₀ hvw hc₀z₀ hnot.1 hnot.2
          by_cases hhit_z : ∃ v ∈ A 0, G.Adj v z₀
          · obtain ⟨v₀, hv₀, hv₀z⟩ := hhit_z
            refine ⟨z₀, hz₀, fun u hu v hv huv ↦ ?_, fun v hv w hw hvw ↦ ?_⟩
            · rcases hall_edge u hu v hv huv with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> tauto
            · rcases hcross_only v hv w hw hvw with rfl | rfl
              · exact False.elim (hcross_pair hv hv₀ hc₀ hz₀ hvw hv₀z hc₀z₀)
              · rfl
          · push Not at hhit_z
            refine ⟨c₀, hc₀, fun u hu v hv huv ↦ ?_, fun v hv w hw hvw ↦ ?_⟩
            · rcases hall_edge u hu v hv huv with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> tauto
            · rcases hcross_only v hv w hw hvw with rfl | rfl
              · rfl
              · exact False.elim (hhit_z v hv hvw)
    obtain ⟨c, hcJ, hJ_star, hA_star⟩ := hex_center
    rw [boundedHuntingNumber_two_le_iff]
    by_cases hA0_empty : A 0 = ∅
    · refine ⟨{c}, by rw [Set.ncard_singleton]; exact hk, ?_⟩
      have hsub : G.toDigraph.outImage ({c}ᶜ) ⊆ {c} := by
        rintro y ⟨x, hx, hadj⟩
        by_contra hy
        have hxJ : x ∈ J := by simp [J, hA0_empty]
        have hyJ : y ∈ J := by simp [J, hA0_empty]
        rcases hJ_star x hxJ y hyJ ((SimpleGraph.toDigraph_adj G x y).mp hadj) with rfl | rfl
        · exact hx rfl
        · exact hy rfl
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by rw [Set.ncard_singleton]; exact hk)
    · obtain ⟨v₀, hv₀⟩ := Set.nonempty_iff_ne_empty.mpr hA0_empty
      let W₁ : Set V := insert c (A 0 \ {v₀})
      have hc_nin : c ∉ A 0 \ {v₀} := fun h ↦ hcJ h.1
      have hW₁_card : W₁.ncard ≤ k := by
        have hv_sub : ({v₀} : Set V) ⊆ A 0 := Set.singleton_subset_iff.mpr hv₀
        rw [Set.ncard_insert_of_notMem hc_nin, Set.ncard_sdiff hv_sub, Set.ncard_singleton]
        have hpos : 0 < (A 0).ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨v₀, hv₀⟩
        omega
      refine ⟨W₁, hW₁_card, ?_⟩
      have hsub : G.toDigraph.outImage W₁ᶜ ⊆ W₁ := by
        rintro y ⟨x, hx, hadj⟩
        by_contra hy
        have hadjG := (SimpleGraph.toDigraph_adj G x y).mp hadj
        have hcompl : ∀ z, z ∈ W₁ᶜ → (z ∈ J ∧ z ≠ c) ∨ z = v₀ := fun z hz ↦ by
          by_cases hzA : z ∈ A 0
          · right; by_contra hzv; exact hz (Or.inr ⟨hzA, hzv⟩)
          · left; exact ⟨hzA, fun hzc ↦ hz (Or.inl hzc)⟩
        rcases hcompl x hx with ⟨hxJ, hxc⟩ | rfl
        · rcases hcompl y hy with ⟨hyJ, hyc⟩ | hy0
          · rcases hJ_star x hxJ y hyJ hadjG with rfl | rfl <;> contradiction
          · subst hy0; exact hxc (hA_star y hv₀ x hxJ hadjG.symm)
        · rcases hcompl y hy with ⟨hyJ, hyc⟩ | hvv
          · exact hyc (hA_star x hv₀ y hyJ hadjG)
          · rw [hvv] at hadjG; exact G.loopless.irrefl x hadjG
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans hW₁_card

private lemma two_step_of_sum_case3 {V : Type*} [Finite V] (G : SimpleGraph V) {k : ℕ}
    (hk : 4 ≤ k) {W' : ℕ → Set (V ⊕ Fin k)} (hW' : ∀ t < 3, (W' t).ncard ≤ k)
    (hwin : rabbitTerritory (G ⊕g (⊤ : SimpleGraph (Fin k))).toDigraph Set.univ W' 2 = ∅)
    (hC0 : (Sum.inr ⁻¹' W' 0).ncard = k - 1)
    (hC1 : (Sum.inr ⁻¹' W' 1).ncard = k - 2)
    (hC2 : (Sum.inr ⁻¹' W' 2).ncard = k - 1) :
    boundedHuntingNumber G.toDigraph 2 ≤ k := by
  classical
  let A : ℕ → Set V := fun t ↦ Sum.inl ⁻¹' W' t
  have hRG := ((rabbitTerritory_sum_eq_empty_iff G (⊤ : SimpleGraph (Fin k)) W' 2).mp hwin).1
  have hA_le : ∀ t < 3, (A t).ncard + (Sum.inr ⁻¹' W' t).ncard ≤ k := fun t ht ↦ by
    simpa [ncard_sum_eq] using hW' t ht
  have hA0_le : (A 0).ncard ≤ 1 := by have := hA_le 0 (by decide); omega
  have hA1_le : (A 1).ncard ≤ 2 := by have := hA_le 1 (by decide); omega
  have hA2_le : (A 2).ncard ≤ 1 := by have := hA_le 2 (by decide); omega
  let _ := Fintype.ofFinite V
  let f : V → ℕ := fun x ↦
    (if x ∈ A 0 then 1 else 0) + (if x ∈ A 1 then 1 else 0) + (if x ∈ A 2 then 1 else 0)
  have hsum_V : ∑ x : V, f x = (A 0).ncard + (A 1).ncard + (A 2).ncard := by
    have hcard : ∀ S : Set V, ∑ x : V, (if x ∈ S then 1 else 0) = S.ncard := fun S ↦ by
      rw [← Finset.card_filter, ← Set.ncard_coe_finset]
      congr 1; ext x; simp
    simp only [f, Finset.sum_add_distrib, hcard]
  obtain ⟨M, hM, hM_eq⟩ := exists_subgraph_isMatching_encard_eq_matchingNum G
  let _ : Fintype M.edgeSet := Fintype.ofFinite _
  let pts : Sym2 V → Finset V := fun e ↦ Finset.univ.filter (· ∈ e)
  have hpts_disj : (M.edgeFinset : Set (Sym2 V)).PairwiseDisjoint pts :=
    fun e₁ he₁ e₂ he₂ hne ↦ by
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      have hv1' : v ∈ e₁ := by simpa [pts] using hv1
      have hv2' : v ∈ e₂ := by simpa [pts] using hv2
      have h1 : M.Adj v (Sym2.Mem.other hv1') :=
        (SimpleGraph.Subgraph.mem_edgeSet).mp
          ((Sym2.other_spec hv1').symm ▸ (M.coe_edgeFinset ▸ he₁))
      have h2 : M.Adj v (Sym2.Mem.other hv2') :=
        (SimpleGraph.Subgraph.mem_edgeSet).mp
          ((Sym2.other_spec hv2').symm ▸ (M.coe_edgeFinset ▸ he₂))
      have hw : Sym2.Mem.other hv1' = Sym2.Mem.other hv2' := hM.eq_of_adj_left h1 h2
      exact hne ((Sym2.other_spec hv1').symm.trans (hw ▸ Sym2.other_spec hv2'))
  have hpts_ge2 : ∀ e ∈ M.edgeFinset, 2 ≤ ∑ x ∈ pts e, f x := fun e he ↦ by
    induction e using Sym2.ind with | _ u v =>
    have hadjM : M.Adj u v := (SimpleGraph.Subgraph.mem_edgeSet).mp ((M.mem_edgeFinset).mp he)
    have hadj : G.Adj u v := M.adj_sub hadjM
    have huv : u ≠ v := hadj.ne
    have hpts_eq : pts s(u, v) = {u, v} := by
      ext x; simp [pts]
    rw [hpts_eq, Finset.sum_pair huv]
    have h1 : u ∈ A 0 ∨ v ∈ A 1 ∨ u ∈ A 2 := by
      by_contra hnot
      push Not at hnot
      let walk : ℕ → V := fun t ↦ if t = 1 then v else u
      have hw : IsFiniteEscapeWalk G.toDigraph Set.univ A 2 walk := by
        refine isFiniteEscapeWalk_iff.mpr ⟨Set.mem_univ _, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
        · rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl <;>
            simp [walk, hnot.1, hnot.2.1, hnot.2.2]
        · rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
          · simpa [walk] using (SimpleGraph.toDigraph_adj G u v).mpr hadj
          · simpa [walk] using (SimpleGraph.toDigraph_adj G v u).mpr hadj.symm
      have hmem :=
        (rabbitTerritory_nonempty_iff_exists_finiteEscapeWalk G.toDigraph Set.univ A 2).mpr
          ⟨walk, hw⟩
      rw [hRG] at hmem
      exact Set.not_nonempty_empty hmem
    have h2 : v ∈ A 0 ∨ u ∈ A 1 ∨ v ∈ A 2 := by
      by_contra hnot
      push Not at hnot
      let walk : ℕ → V := fun t ↦ if t = 1 then u else v
      have hw : IsFiniteEscapeWalk G.toDigraph Set.univ A 2 walk := by
        refine isFiniteEscapeWalk_iff.mpr ⟨Set.mem_univ _, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
        · rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl <;>
            simp [walk, hnot.1, hnot.2.1, hnot.2.2]
        · rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
          · simpa [walk] using (SimpleGraph.toDigraph_adj G v u).mpr hadj.symm
          · simpa [walk] using (SimpleGraph.toDigraph_adj G u v).mpr hadj
      have hmem :=
        (rabbitTerritory_nonempty_iff_exists_finiteEscapeWalk G.toDigraph Set.univ A 2).mpr
          ⟨walk, hw⟩
      rw [hRG] at hmem
      exact Set.not_nonempty_empty hmem
    dsimp [f]
    rcases h1 with h | h | h <;> rcases h2 with g | g | g <;> simp [h, g] <;> omega
  have hM_card : 2 * M.edgeFinset.card ≤ 4 := by
    calc 2 * M.edgeFinset.card
        = ∑ _ ∈ M.edgeFinset, 2 := by simp [mul_comm]
      _ ≤ ∑ e ∈ M.edgeFinset, ∑ x ∈ pts e, f x := Finset.sum_le_sum hpts_ge2
      _ = ∑ x ∈ M.edgeFinset.biUnion pts, f x := (Finset.sum_biUnion hpts_disj).symm
      _ ≤ ∑ x : V, f x := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      _ = (A 0).ncard + (A 1).ncard + (A 2).ncard := hsum_V
      _ ≤ 4 := by omega
  have hmatch : G.matchingNum.toNat ≤ 2 := by
    have heq : M.edgeSet.ncard = M.edgeFinset.card := M.ncard_edgeSet_eq_card_edgeFinset
    rw [Set.ncard_def, hM_eq] at heq
    omega
  have hineq := boundedHuntingNumber_two_inequalities G
  omega

/-- **Proposition 5.9**: For every finite simple graph `G` and `k ≥ 4`,
`h(G, 2) ≤ k ↔ h(G ⊕g K_k, 3) ≤ k`. -/
theorem boundedHuntingNumber_sum_completeGraph_three_iff {V : Type*} [Finite V]
    (G : SimpleGraph V) {k : ℕ} (hk : 4 ≤ k) :
    boundedHuntingNumber G.toDigraph 2 ≤ k ↔
      boundedHuntingNumber (G ⊕g (⊤ : SimpleGraph (Fin k))).toDigraph 3 ≤ k := by
  classical
  let T := (⊤ : SimpleGraph (Fin k))
  constructor
  · intro h2
    rw [boundedHuntingNumber_le_iff G.toDigraph (by decide),
      isBoundedWinningStrategy_iff_last (by decide)] at h2
    obtain ⟨W, hW, hR⟩ := h2
    rw [boundedHuntingNumber_le_iff (G ⊕g T).toDigraph (by decide),
      isBoundedWinningStrategy_iff_last (by decide)]
    let W' : ℕ → Set (V ⊕ Fin k) := fun t ↦ if t < 2 then Sum.inl '' W t else Set.range Sum.inr
    refine ⟨W', fun t ht ↦ ⟨Set.toFinite _, ?_⟩, ?_⟩
    · by_cases ht2 : t < 2
      · simp only [W', ht2, ↓reduceIte, Set.ncard_image_of_injective _ Sum.inl_injective]
        exact (hW t ht2).2
      · simp only [W', ht2, ↓reduceIte, Set.ncard_range_of_injective Sum.inr_injective,
          Nat.card_fin, le_rfl]
    · rw [rabbitTerritory_sum_eq_empty_iff]
      refine ⟨?_, ?_⟩
      · have hinl : ∀ s, Sum.inl ⁻¹' W' s = if s < 2 then W s else ∅ := fun s ↦ by
          dsimp only [W']; split_ifs <;> ext x <;> simp
        have heq1 : rabbitTerritory G.toDigraph Set.univ (fun s ↦ Sum.inl ⁻¹' W' s) 1 = ∅ := by
          rw [← hR]
          exact rabbitTerritory_eq_of_agree G.toDigraph Set.univ fun s hs ↦ by
            simp [hinl s, show s < 2 by omega]
        exact rabbitTerritory_empty_of_le (by decide : 1 ≤ 2) heq1
      · have hinr : ∀ s, Sum.inr ⁻¹' W' s = if s < 2 then ∅ else Set.univ := fun s ↦ by
          dsimp only [W']; split_ifs <;> ext x <;> simp
        have hr2 : Sum.inr ⁻¹' W' 2 = Set.univ := by rw [hinr]; simp
        simp [rabbitTerritory_succ, hr2]
  · intro h3
    rw [boundedHuntingNumber_le_iff (G ⊕g T).toDigraph (by decide),
      isBoundedWinningStrategy_iff_last (by decide)] at h3
    let P : ℕ → Prop := fun m ↦ ∃ W' : ℕ → Set (V ⊕ Fin k),
      (∀ t < 3, (W' t).ncard ≤ k) ∧
      rabbitTerritory (G ⊕g T).toDigraph Set.univ W' 2 = ∅ ∧
      (W' 0).ncard + (W' 1).ncard + (W' 2).ncard = m
    have hexP : ∃ m, P m := by
      obtain ⟨W', hW', hR'⟩ := h3
      exact ⟨(W' 0).ncard + (W' 1).ncard + (W' 2).ncard,
        W', fun t ht ↦ (hW' t ht).2, hR', rfl⟩
    obtain ⟨W', hW', hwin', hsum'⟩ := Nat.find_spec hexP
    have hmin : ∀ W'' : ℕ → Set (V ⊕ Fin k), (∀ t < 3, (W'' t).ncard ≤ k) →
        rabbitTerritory (G ⊕g T).toDigraph Set.univ W'' 2 = ∅ →
        (W' 0).ncard + (W' 1).ncard + (W' 2).ncard ≤
          (W'' 0).ncard + (W'' 1).ncard + (W'' 2).ncard := fun W'' hW'' hwin'' ↦ by
      rw [hsum']
      exact Nat.find_min' hexP ⟨W'', hW'', hwin'', rfl⟩
    have hclaim := sum_completeGraph_min_claim G hk hW' hwin' hmin
    rcases hclaim with ⟨i, hi⟩ | (⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩) | ⟨h0, h1, h2⟩
    · fin_cases i
      · exact two_step_of_sum_case1_zero G hW' hwin' hi
      · exact two_step_of_sum_case1_one G hW' hwin' hi
      · have hrev := isBoundedWinningStrategy_three_reverse
          (G ⊕g T).isSymmetric_toDigraph
          (fun t ht ↦ ⟨Set.toFinite _, hW' t ht⟩) hwin'
        exact two_step_of_sum_case1_zero G (fun t ht ↦ (hrev.1 t ht).2) hrev.2 (by simpa using hi)
    · exact two_step_of_sum_case2 G (by omega) hW' hwin' h0 h1 h2
    · have hrev := isBoundedWinningStrategy_three_reverse
        (G ⊕g T).isSymmetric_toDigraph
        (fun t ht ↦ ⟨Set.toFinite _, hW' t ht⟩) hwin'
      exact two_step_of_sum_case2 G (by omega) (fun t ht ↦ (hrev.1 t ht).2) hrev.2
        (by simpa using h2) (by simpa using h1) (by simpa using h0)
    · exact two_step_of_sum_case3 G hk hW' hwin' h0 h1 h2

end TwoToThreeReduction

end Papers.arxiv_2502_15982
