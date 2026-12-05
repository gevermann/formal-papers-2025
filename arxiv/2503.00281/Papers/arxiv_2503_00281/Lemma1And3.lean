module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianqi Zhou, Zhongyi Zhang, Jiong Guo, "An
   FPT Constant-Factor Approximation Algorithm for Correlation Clustering", arXiv:2503.00281,
   https://arxiv.org/abs/2503.00281. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_00281.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lemmas 1 and 3 and Source Counterexample (`arXiv:2503.00281`, Section 3.2)

This module proves Lemma 1 (`lem:3-mistake`) and repaired Lemma 3 (`lem:largecase`) of
Jianqi Zhou, Zhongyi Zhang, and Jiong Guo, *An FPT Constant-Factor Approximation Algorithm for
Correlation Clustering* (`arXiv:2503.00281`), together with a concrete counterexample showing why
the hypothesis `C_B' ≠ B` (stated in the prose at `main.tex:312` but omitted from the formal
statement of Lemma 3 at `main.tex:315-317`) is necessary.

## Main results

* `Papers.arxiv_2503_00281.card_negEdgesWithin_good_le_mistakes_of_clean`: sharp triangle-charging
  bound on negative edges between good vertices inside a `δ`-clean cluster.
* `Papers.arxiv_2503_00281.card_negEdgesWithin_good_le_two_mul_opt` and
  `Papers.arxiv_2503_00281.card_negEdgesWithin_cluster_le_three_mul_opt`: Lemma 1
  (`lem:3-mistake`).
* `Papers.arxiv_2503_00281.card_badCluster_gt_of_posNeighbors_gt`: repaired Lemma 3
  (`lem:largecase`) under `IsDeltaClean δ B C_B'`.
* `Papers.arxiv_2503_00281.lemma3_literal_counterexample`: concrete counterexample on `Fin 134`
  with `δ = 1 / 65` refuting literal Lemma 3 when `C_B' = B`.
-/

public section

namespace Papers.arxiv_2503_00281

section Lemma1

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Core triangle-charging bound for Lemma 1**: for any `δ`-clean cluster `C ⊇ B` in a
good-complete signed graph `H`, if `0 ≤ δ` and `|B| + 4 * δ * |C| ≤ |C|` (covering `δ ≤ 1 / 5`
with `|C| > (1 / δ) |B|`, as well as `B = ∅` with `δ ≤ 1 / 4`), then the number of negative edges
between good vertices in `C \ B` is at most `H.mistakes 𝒪` for any clustering `𝒪`. -/
theorem card_negEdgesWithin_good_le_mistakes_of_clean (H : SignedGraph V)
    [DecidableRel H.pos.Adj] [DecidableRel H.neg.Adj] {B C : Finset V} {δ : ℝ}
    (hH : H.IsGoodComplete B) (hBC : B ⊆ C) (hclean : H.IsDeltaClean δ B C)
    (hδ_nonneg : 0 ≤ δ) (hsize : (B.card : ℝ) + 4 * δ * (C.card : ℝ) ≤ (C.card : ℝ))
    (𝒪 : Clustering V) :
    (H.negEdgesWithin (C \ B)).card ≤ H.mistakes 𝒪 := by
  classical
  have hgood := (H.isDeltaClean_of_subset hBC hclean).1
  by_cases hC0 : C.card = 0
  · have hCe : C = ∅ := Finset.card_eq_zero.mp hC0
    subst hCe
    have hsub : H.negEdgesWithin (∅ \ B) = ∅ := by
      ext e
      simp only [SignedGraph.mem_negEdgesWithin, Finset.empty_sdiff, Finset.notMem_empty,
        iff_false, not_and]
      intro _ hmem
      induction e using Sym2.ind with
      | _ u v => exact hmem u (Sym2.mem_mk_left u v)
    rw [hsub, Finset.card_empty]
    exact Nat.zero_le _
  have hCpos : (0 : ℝ) < (C.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hC0)
  let G := C \ B
  let negAll := H.negEdgesWithin G
  let negMist := negAll.filter fun e =>
    Sym2.lift ⟨fun u v => decide (𝒪.part u = 𝒪.part v), fun _ _ => by simp [eq_comm]⟩ e = true
  let negSep := negAll.filter fun e =>
    Sym2.lift ⟨fun u v => decide (𝒪.part u ≠ 𝒪.part v), fun _ _ => by simp [ne_comm]⟩ e = true
  have hpart_neg : negAll.card = negMist.card + negSep.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext e
      simp only [negMist, negSep, Finset.mem_union, Finset.mem_filter]
      induction e using Sym2.ind with
      | _ u v =>
        simp only [Sym2.lift_mk, decide_eq_true_eq]
        tauto
    · rw [Finset.disjoint_left]
      intro e h1 h2
      simp only [negMist, negSep, Finset.mem_filter] at h1 h2
      induction e using Sym2.ind with
      | _ u v =>
        simp only [Sym2.lift_mk, decide_eq_true_eq] at h1 h2
        exact h2.2 h1.2
  have hnegMist_le : negMist.card ≤ H.negMistakes 𝒪 := by
    rw [H.negMistakes_eq_card_filter 𝒪]
    refine Finset.card_le_card fun e he => ?_
    simp only [negMist, negAll, SignedGraph.mem_negEdgesWithin, Finset.mem_filter] at he ⊢
    exact ⟨he.1.1, he.2⟩
  let posMist := H.pos.edgeFinset.filter fun e =>
    Sym2.lift ⟨fun u v => decide (𝒪.part u ≠ 𝒪.part v), fun _ _ => by simp [ne_comm]⟩ e = true
  have hposMist_eq : posMist.card = H.posMistakes 𝒪 := (H.posMistakes_eq_card_filter 𝒪).symm
  let T : Finset (Sym2 V × V) :=
    (negSep ×ˢ G).filter fun p => ∀ u ∈ p.1, H.pos.Adj u p.2
  -- Lower bound on `T.card`: each `e ∈ negSep` has at least `|C| - |B| - 2 * δ * |C|` witnesses.
  have hT_lower : ((C.card : ℝ) - (B.card : ℝ) - 2 * δ * (C.card : ℝ)) * (negSep.card : ℝ) ≤
      (T.card : ℝ) := by
    have hT_eq : T.card =
        ∑ e ∈ negSep, (G.filter fun w => ∀ u ∈ e, H.pos.Adj u w).card := by
      have hbi : T = negSep.biUnion fun e =>
          (G.filter fun w => ∀ u ∈ e, H.pos.Adj u w).image (fun w => (e, w)) := by
        ext ⟨e, w⟩
        simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image,
          Prod.mk.injEq]
        constructor
        · rintro ⟨⟨he, hw⟩, hadj⟩
          exact ⟨e, he, w, ⟨hw, hadj⟩, rfl, rfl⟩
        · rintro ⟨e', he', w', ⟨hw', hadj'⟩, rfl, rfl⟩
          exact ⟨⟨he', hw'⟩, hadj'⟩
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.card_image_of_injective]
        intro a b hab
        exact (Prod.mk.inj hab).2
      · intro e₁ _ e₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro p hp₁ hp₂
        simp only [Finset.mem_image] at hp₁ hp₂
        rcases hp₁ with ⟨_, _, rfl⟩
        rcases hp₂ with ⟨_, _, heq⟩
        exact hne (Prod.mk.inj heq).1.symm
    rw [hT_eq, Nat.cast_sum]
    have hper : ∀ e ∈ negSep,
        ((C.card : ℝ) - (B.card : ℝ) - 2 * δ * (C.card : ℝ)) ≤
          ((G.filter fun w => ∀ u ∈ e, H.pos.Adj u w).card : ℝ) := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        simp only [negSep, negAll, SignedGraph.mem_negEdgesWithin, Finset.mem_filter,
          SimpleGraph.mem_edgeFinset, Sym2.lift_mk, decide_eq_true_eq] at he
        have huv : H.neg.Adj u v := he.1.1
        have huG : u ∈ G := he.1.2 u (Sym2.mem_mk_left u v)
        have hvG : v ∈ G := he.1.2 v (Sym2.mem_mk_right u v)
        have huB : u ∉ B := (Finset.mem_sdiff.mp huG).2
        have hvB : v ∉ B := (Finset.mem_sdiff.mp hvG).2
        have hcover : G ⊆ (G.filter fun w => ∀ a ∈ s(u, v), H.pos.Adj a w) ∪
            ((H.negNeighbors u ∩ C) ∪ (H.negNeighbors v ∩ C)) := by
          intro w hwG
          by_cases hwu : w = u
          · subst hwu
            exact Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_inter.mpr
                ⟨(H.mem_negNeighbors).mpr huv.symm, (Finset.mem_sdiff.mp hwG).1⟩))
          by_cases hwv : w = v
          · subst hwv
            exact Finset.mem_union_right _ (Finset.mem_union_left _
              (Finset.mem_inter.mpr ⟨(H.mem_negNeighbors).mpr huv, (Finset.mem_sdiff.mp hwG).1⟩))
          have hwB : w ∉ B := (Finset.mem_sdiff.mp hwG).2
          have hwC : w ∈ C := (Finset.mem_sdiff.mp hwG).1
          rcases hH.good_adj u w huB hwB (Ne.symm hwu) with hpuw | hnuw
          · rcases hH.good_adj v w hvB hwB (Ne.symm hwv) with hpvw | hnvw
            · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwG, ?_⟩)
              intro a ha
              rcases Sym2.mem_iff.mp ha with rfl | rfl
              · exact hpuw
              · exact hpvw
            · exact Finset.mem_union_right _ (Finset.mem_union_right _
                (Finset.mem_inter.mpr ⟨(H.mem_negNeighbors).mpr hnvw, hwC⟩))
          · exact Finset.mem_union_right _ (Finset.mem_union_left _
              (Finset.mem_inter.mpr ⟨(H.mem_negNeighbors).mpr hnuw, hwC⟩))
        have hcard_le : G.card ≤ (G.filter fun w => ∀ a ∈ s(u, v), H.pos.Adj a w).card +
            (H.negNeighbors u ∩ C).card + (H.negNeighbors v ∩ C).card := by
          have h1 := Finset.card_le_card hcover
          have h2 := Finset.card_union_le (G.filter fun w => ∀ a ∈ s(u, v), H.pos.Adj a w)
            ((H.negNeighbors u ∩ C) ∪ (H.negNeighbors v ∩ C))
          have h3 := Finset.card_union_le (H.negNeighbors u ∩ C) (H.negNeighbors v ∩ C)
          omega
        have hGcard : G.card + B.card = C.card := Finset.card_sdiff_add_card_eq_card hBC
        have hgu : ((H.negNeighbors u ∩ C).card : ℝ) ≤ δ * (C.card : ℝ) := (hgood u huG).neg_le
        have hgv : ((H.negNeighbors v ∩ C).card : ℝ) ≤ δ * (C.card : ℝ) := (hgood v hvG).neg_le
        have hcast1 : (G.card : ℝ) + (B.card : ℝ) = (C.card : ℝ) := by exact_mod_cast hGcard
        have hcast2 : (G.card : ℝ) ≤ ((G.filter fun w => ∀ a ∈ s(u, v), H.pos.Adj a w).card : ℝ) +
            ((H.negNeighbors u ∩ C).card : ℝ) + ((H.negNeighbors v ∩ C).card : ℝ) := by
          exact_mod_cast hcard_le
        linarith
    calc ((C.card : ℝ) - (B.card : ℝ) - 2 * δ * (C.card : ℝ)) * (negSep.card : ℝ)
        = ∑ _e ∈ negSep, ((C.card : ℝ) - (B.card : ℝ) - 2 * δ * (C.card : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ e ∈ negSep, ((G.filter fun w => ∀ u ∈ e, H.pos.Adj u w).card : ℝ) :=
          Finset.sum_le_sum hper
  have hex_mist : ∀ p ∈ T, ∃ f ∈ posMist, ∃ a ∈ p.1, f = s(a, p.2) := by
    intro ⟨e, w⟩ hp
    simp only [T, Finset.mem_filter, Finset.mem_product] at hp
    induction e using Sym2.ind with
    | _ u v =>
      simp only [negSep, Finset.mem_filter, Sym2.lift_mk, decide_eq_true_eq] at hp
      have hpuw : H.pos.Adj u w := hp.2 u (Sym2.mem_mk_left u v)
      have hpvw : H.pos.Adj v w := hp.2 v (Sym2.mem_mk_right u v)
      by_cases h1 : 𝒪.part u = 𝒪.part w
      · have h2 : 𝒪.part v ≠ 𝒪.part w := fun h => hp.1.1.2 (h1.trans h.symm)
        refine ⟨s(v, w), ?_, v, Sym2.mem_mk_right u v, rfl⟩
        simp only [posMist, Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk,
          decide_eq_true_eq]
        exact ⟨hpvw, h2⟩
      · refine ⟨s(u, w), ?_, u, Sym2.mem_mk_left u v, rfl⟩
        simp only [posMist, Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk,
          decide_eq_true_eq]
        exact ⟨hpuw, h1⟩
  have hT_upper : (T.card : ℝ) ≤ (2 * δ * (C.card : ℝ)) * (posMist.card : ℝ) := by
    let hit (f : Sym2 V) : Finset (Sym2 V × V) :=
      T.filter fun p => ∃ a ∈ p.1, f = s(a, p.2)
    have hcover : T ⊆ posMist.biUnion hit := by
      intro p hp
      obtain ⟨f, hf, hfa⟩ := hex_mist p hp
      exact Finset.mem_biUnion.mpr ⟨f, hf, Finset.mem_filter.mpr ⟨hp, hfa⟩⟩
    have hcard_le : T.card ≤ ∑ f ∈ posMist, (hit f).card :=
      (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    have hhit_le : ∀ f ∈ posMist, ((hit f).card : ℝ) ≤ 2 * δ * (C.card : ℝ) := by
      intro f _
      induction f using Sym2.ind with
      | _ x y =>
        by_cases hxG : x ∈ G
        · by_cases hyG : y ∈ G
          · let S₁ := (H.negNeighbors x ∩ C).image fun z => (s(x, z), y)
            let S₂ := (H.negNeighbors y ∩ C).image fun z => (s(y, z), x)
            have hsub : hit s(x, y) ⊆ S₁ ∪ S₂ := by
              intro ⟨e, w⟩ hmem
              simp only [hit, T, negSep, negAll, SignedGraph.mem_negEdgesWithin, Finset.mem_filter,
                Finset.mem_product, SimpleGraph.mem_edgeFinset] at hmem
              obtain ⟨a, ha, hfeq⟩ := hmem.2
              induction e using Sym2.ind with
              | _ u v =>
                have hadj : H.neg.Adj u v := hmem.1.1.1.1.1
                have huC : u ∈ C :=
                  (Finset.mem_sdiff.mp (hmem.1.1.1.1.2 u (Sym2.mem_mk_left u v))).1
                have hvC : v ∈ C :=
                  (Finset.mem_sdiff.mp (hmem.1.1.1.1.2 v (Sym2.mem_mk_right u v))).1
                rcases Sym2.mem_iff.mp ha with rfl | rfl
                · rcases Sym2.eq_iff.mp hfeq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact Finset.mem_union_left _ (Finset.mem_image.mpr
                      ⟨v, Finset.mem_inter.mpr ⟨(H.mem_negNeighbors).mpr hadj, hvC⟩, rfl⟩)
                  · exact Finset.mem_union_right _ (Finset.mem_image.mpr
                      ⟨v, Finset.mem_inter.mpr ⟨(H.mem_negNeighbors).mpr hadj, hvC⟩, rfl⟩)
                · rcases Sym2.eq_iff.mp hfeq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact Finset.mem_union_left _ (Finset.mem_image.mpr
                      ⟨u, Finset.mem_inter.mpr ⟨(H.mem_negNeighbors).mpr hadj.symm, huC⟩,
                        Prod.ext (Sym2.eq_swap) rfl⟩)
                  · exact Finset.mem_union_right _ (Finset.mem_image.mpr
                      ⟨u, Finset.mem_inter.mpr ⟨(H.mem_negNeighbors).mpr hadj.symm, huC⟩,
                        Prod.ext (Sym2.eq_swap) rfl⟩)
            have hle : (hit s(x, y)).card ≤
                (H.negNeighbors x ∩ C).card + (H.negNeighbors y ∩ C).card := by
              calc (hit s(x, y)).card
                  ≤ (S₁ ∪ S₂).card := Finset.card_le_card hsub
                _ ≤ S₁.card + S₂.card := Finset.card_union_le S₁ S₂
                _ ≤ (H.negNeighbors x ∩ C).card + (H.negNeighbors y ∩ C).card :=
                    Nat.add_le_add Finset.card_image_le Finset.card_image_le
            have hcast : ((hit s(x, y)).card : ℝ) ≤
                ((H.negNeighbors x ∩ C).card : ℝ) + ((H.negNeighbors y ∩ C).card : ℝ) := by
              exact_mod_cast hle
            linarith [(hgood x hxG).neg_le, (hgood y hyG).neg_le]
          · have hemp : hit s(x, y) = ∅ := by
              ext ⟨e, w⟩
              simp only [hit, T, negSep, negAll, SignedGraph.mem_negEdgesWithin, Finset.mem_filter,
                Finset.mem_product, Finset.notMem_empty, iff_false]
              intro hmem
              obtain ⟨a, ha, hfeq⟩ := hmem.2
              have heG := hmem.1.1.1.1.2
              have hwG := hmem.1.1.2
              rcases Sym2.eq_iff.mp hfeq with ⟨_, h2⟩ | ⟨_, h2⟩
              · exact hyG (h2 ▸ hwG)
              · exact hyG (h2 ▸ heG a ha)
            rw [hemp, Finset.card_empty, Nat.cast_zero]
            positivity
        · have hemp : hit s(x, y) = ∅ := by
            ext ⟨e, w⟩
            simp only [hit, T, negSep, negAll, SignedGraph.mem_negEdgesWithin, Finset.mem_filter,
              Finset.mem_product, Finset.notMem_empty, iff_false]
            intro hmem
            obtain ⟨a, ha, hfeq⟩ := hmem.2
            have heG := hmem.1.1.1.1.2
            have hwG := hmem.1.1.2
            rcases Sym2.eq_iff.mp hfeq with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hxG (h1 ▸ heG a ha)
            · exact hxG (h1 ▸ hwG)
          rw [hemp, Finset.card_empty, Nat.cast_zero]
          positivity
    calc (T.card : ℝ)
        ≤ ∑ f ∈ posMist, ((hit f).card : ℝ) := by exact_mod_cast hcard_le
      _ ≤ ∑ _f ∈ posMist, (2 * δ * (C.card : ℝ)) := Finset.sum_le_sum hhit_le
      _ = (2 * δ * (C.card : ℝ)) * (posMist.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hsep_le : negSep.card ≤ posMist.card := by
    by_cases hδ0 : δ = 0
    · subst hδ0
      have hT0 : (T.card : ℝ) ≤ 0 := by simpa using hT_upper
      have hlow : ((C.card : ℝ) - (B.card : ℝ)) * (negSep.card : ℝ) ≤ 0 := by linarith
      by_cases hBC_lt : (B.card : ℝ) < (C.card : ℝ)
      · have hns0 : (negSep.card : ℝ) ≤ 0 := by nlinarith
        have hns : negSep.card = 0 := by exact_mod_cast le_antisymm hns0 (Nat.cast_nonneg _)
        rw [hns]
        exact Nat.zero_le _
      · have hB_eq : B.card = C.card :=
          le_antisymm (Finset.card_le_card hBC) (by exact_mod_cast le_of_not_gt hBC_lt)
        have hG0 : G.card = 0 := by
          have hsc : G.card + B.card = C.card := Finset.card_sdiff_add_card_eq_card hBC
          omega
        have hGe : G = ∅ := Finset.card_eq_zero.mp hG0
        have hns0 : negSep = ∅ := by
          ext e
          simp only [negSep, negAll, SignedGraph.mem_negEdgesWithin, Finset.mem_filter,
            Finset.notMem_empty, iff_false]
          rintro ⟨⟨_, hGmem⟩, _⟩
          induction e using Sym2.ind with
          | _ u v =>
            have : u ∈ G := hGmem u (Sym2.mem_mk_left u v)
            rw [hGe] at this
            exact Finset.notMem_empty _ this
        rw [hns0, Finset.card_empty]
        exact Nat.zero_le _
    · have hδpos : 0 < δ := lt_of_le_of_ne hδ_nonneg (Ne.symm hδ0)
      have h2δ_pos : 0 < 2 * δ * (C.card : ℝ) := by positivity
      have hcoeff : 2 * δ * (C.card : ℝ) ≤ (C.card : ℝ) - (B.card : ℝ) - 2 * δ * (C.card : ℝ) := by
        linarith
      have hmul : (2 * δ * (C.card : ℝ)) * (negSep.card : ℝ) ≤
          (2 * δ * (C.card : ℝ)) * (posMist.card : ℝ) := by
        calc (2 * δ * (C.card : ℝ)) * (negSep.card : ℝ)
            ≤ ((C.card : ℝ) - (B.card : ℝ) - 2 * δ * (C.card : ℝ)) * (negSep.card : ℝ) :=
              mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg _)
          _ ≤ (T.card : ℝ) := hT_lower
          _ ≤ (2 * δ * (C.card : ℝ)) * (posMist.card : ℝ) := hT_upper
      have hreal : (negSep.card : ℝ) ≤ (posMist.card : ℝ) := le_of_mul_le_mul_left hmul h2δ_pos
      exact_mod_cast hreal
  rw [H.mistakes_eq_add 𝒪]
  change negAll.card ≤ H.posMistakes 𝒪 + H.negMistakes 𝒪
  omega

/-- **Lemma 1 (`lem:3-mistake`), Part 1** (`arXiv:2503.00281`, Section 3.2):
If `C ⊇ B` is a `δ`-clean cluster with `0 < δ ≤ 1 / 5` and `|C| > (1 / δ) |B|`, then the number of
negative edges between two good vertices in `C \ B` is at most `2 * m_ℍ(OPT(ℍ))`. -/
theorem card_negEdgesWithin_good_le_two_mul_opt (H : SignedGraph V)
    [DecidableRel H.pos.Adj] [DecidableRel H.neg.Adj] {B C : Finset V} {δ : ℝ}
    (hH : H.IsGoodComplete B) (hBC : B ⊆ C) (hclean : H.IsDeltaClean δ B C)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 5) (hC_gt : (1 / δ) * (B.card : ℝ) < (C.card : ℝ)) :
    (H.negEdgesWithin (C \ B)).card ≤ 2 * H.optMistakesRespecting B := by
  obtain ⟨𝒪, _, h𝒪⟩ := H.exists_optClusteringRespecting B
  rw [← h𝒪]
  have hB_lt : (B.card : ℝ) < δ * (C.card : ℝ) := by
    have := mul_lt_mul_of_pos_left hC_gt hδ_pos
    field_simp at this
    linarith
  have hsize : (B.card : ℝ) + 4 * δ * (C.card : ℝ) ≤ (C.card : ℝ) := by
    have hCnn : (0 : ℝ) ≤ (C.card : ℝ) := Nat.cast_nonneg _
    nlinarith
  have h1 := card_negEdgesWithin_good_le_mistakes_of_clean H hH hBC hclean hδ_pos.le hsize 𝒪
  omega

/-- Negative edges between `B` and `C \ B` are bounded by `m_ℍ(𝒪)` for any `B`-respecting
clustering `𝒪` under the hypotheses of Lemma 1 Part 2. -/
theorem card_negEdgesBetween_bad_good_le_mistakes (H : SignedGraph V)
    [DecidableRel H.pos.Adj] [DecidableRel H.neg.Adj] {B C : Finset V} {δ : ℝ}
    (hH : H.IsGoodComplete B) (hBC : B ⊆ C) (hclean : H.IsDeltaClean δ B C)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 5) (hC_gt : (1 / δ) * (B.card : ℝ) < (C.card : ℝ))
    (hbal : (H.negEdgesBetween B (C \ B)).card ≤ (H.posEdgesBetween B (C \ B)).card)
    {𝒪 : Clustering V} (h𝒪 : IsRespecting B 𝒪) :
    (H.negEdgesBetween B (C \ B)).card ≤ H.mistakes 𝒪 := by
  by_cases hBe : B = ∅
  · subst hBe
    simp
  have hBne : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr hBe
  obtain ⟨Cstar, hCstar_mem, hBCstar⟩ := (isRespecting_iff_exists_subset hBne 𝒪).mp h𝒪
  have hgood := (H.isDeltaClean_of_subset hBC hclean).1
  let G := C \ B
  let Cin := G ∩ Cstar
  let Cout := G \ Cstar
  have hG_eq : G = Cout ∪ Cin := (Finset.sdiff_union_inter G Cstar).symm
  have hdisj_oi : Disjoint Cout Cin := Finset.disjoint_sdiff_inter G Cstar
  have hdisj_io : Disjoint Cin Cout := hdisj_oi.symm
  have hB_lt : (B.card : ℝ) < δ * (C.card : ℝ) := by
    have := mul_lt_mul_of_pos_left hC_gt hδ_pos
    field_simp at this
    linarith
  have hGcard : G.card + B.card = C.card := Finset.card_sdiff_add_card_eq_card hBC
  have hio_card : Cin.card + Cout.card = G.card := by
    rw [add_comm, ← Finset.card_union_of_disjoint hdisj_oi, ← hG_eq]
  have hpos_io_le : (H.posEdgesBetween Cin Cout).card ≤ H.posMistakes 𝒪 := by
    refine H.card_posEdgesBetween_le_posMistakes 𝒪 fun u hu v hv => ?_
    have huC : u ∈ Cstar := (Finset.mem_inter.mp hu).2
    have hvC : v ∉ Cstar := (Finset.mem_sdiff.mp hv).2
    rw [𝒪.part_eq_of_mem hCstar_mem huC]
    intro heq
    exact hvC (heq ▸ 𝒪.mem_part (Finset.mem_univ v))
  have hneg_in_le : (H.negEdgesBetween B Cin).card ≤ H.negMistakes 𝒪 := by
    refine H.card_negEdgesBetween_le_negMistakes 𝒪 ?_ fun b hb u hu => ?_
    · exact Finset.disjoint_left.mpr fun x hxB hx =>
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx).1).2 hxB
    · rw [𝒪.part_eq_of_mem hCstar_mem (hBCstar hb),
        𝒪.part_eq_of_mem hCstar_mem (Finset.mem_inter.mp hu).2]
  have hpos_out_le : (H.posEdgesBetween B Cout).card + (H.posEdgesBetween Cin Cout).card ≤
      H.posMistakes 𝒪 := by
    have hdisj_BCin : Disjoint B Cin :=
      Finset.disjoint_left.mpr fun x hxB hx =>
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx).1).2 hxB
    have hsum : (H.posEdgesBetween (B ∪ Cin) Cout).card =
        (H.posEdgesBetween B Cout).card + (H.posEdgesBetween Cin Cout).card := by
      rw [H.card_posEdgesBetween_eq_sum_left, Finset.sum_union hdisj_BCin,
        ← H.card_posEdgesBetween_eq_sum_left, ← H.card_posEdgesBetween_eq_sum_left]
    rw [← hsum]
    refine H.card_posEdgesBetween_le_posMistakes 𝒪 fun u hu v hv => ?_
    have huC : u ∈ Cstar := by
      rcases Finset.mem_union.mp hu with hb | hi
      · exact hBCstar hb
      · exact (Finset.mem_inter.mp hi).2
    have hvC : v ∉ Cstar := (Finset.mem_sdiff.mp hv).2
    rw [𝒪.part_eq_of_mem hCstar_mem huC]
    intro heq
    exact hvC (heq ▸ 𝒪.mem_part (Finset.mem_univ v))
  have hpos_io_lb : ∀ u ∈ Cout, ((Cin.card : ℝ) - δ * (C.card : ℝ)) ≤
      ((H.posNeighbors u ∩ Cin).card : ℝ) := by
    intro u hu
    have huG : u ∈ G := (Finset.mem_sdiff.mp hu).1
    have huB : u ∉ B := (Finset.mem_sdiff.mp huG).2
    have hsub : Cin ⊆ (H.posNeighbors u ∩ Cin) ∪ (H.negNeighbors u ∩ C) := by
      intro w hw
      have hwG : w ∈ G := (Finset.mem_inter.mp hw).1
      have hwB : w ∉ B := (Finset.mem_sdiff.mp hwG).2
      have hwC : w ∈ C := (Finset.mem_sdiff.mp hwG).1
      have hne : u ≠ w := fun h => (Finset.mem_sdiff.mp hu).2 (h ▸ (Finset.mem_inter.mp hw).2)
      rcases hH.good_adj u w huB hwB hne with hp | hn
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(H.mem_posNeighbors).mpr hp, hw⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(H.mem_negNeighbors).mpr hn, hwC⟩)
    have hcard : Cin.card ≤ (H.posNeighbors u ∩ Cin).card + (H.negNeighbors u ∩ C).card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hcast : (Cin.card : ℝ) ≤
        ((H.posNeighbors u ∩ Cin).card : ℝ) + ((H.negNeighbors u ∩ C).card : ℝ) := by
      exact_mod_cast hcard
    linarith [(hgood u huG).neg_le]
  have hpos_oi_lb : ∀ v ∈ Cin, ((Cout.card : ℝ) - δ * (C.card : ℝ)) ≤
      ((H.posNeighbors v ∩ Cout).card : ℝ) := by
    intro v hv
    have hvG : v ∈ G := (Finset.mem_inter.mp hv).1
    have hvB : v ∉ B := (Finset.mem_sdiff.mp hvG).2
    have hsub : Cout ⊆ (H.posNeighbors v ∩ Cout) ∪ (H.negNeighbors v ∩ C) := by
      intro w hw
      have hwG : w ∈ G := (Finset.mem_sdiff.mp hw).1
      have hwB : w ∉ B := (Finset.mem_sdiff.mp hwG).2
      have hwC : w ∈ C := (Finset.mem_sdiff.mp hwG).1
      have hne : v ≠ w := fun h => (Finset.mem_sdiff.mp hw).2 (h ▸ (Finset.mem_inter.mp hv).2)
      rcases hH.good_adj v w hvB hwB hne with hp | hn
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(H.mem_posNeighbors).mpr hp, hw⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(H.mem_negNeighbors).mpr hn, hwC⟩)
    have hcard : Cout.card ≤ (H.posNeighbors v ∩ Cout).card + (H.negNeighbors v ∩ C).card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hcast : (Cout.card : ℝ) ≤
        ((H.posNeighbors v ∩ Cout).card : ℝ) + ((H.negNeighbors v ∩ C).card : ℝ) := by
      exact_mod_cast hcard
    linarith [(hgood v hvG).neg_le]
  have hCnn : (0 : ℝ) ≤ (C.card : ℝ) := Nat.cast_nonneg _
  have hcastG : (Cin.card : ℝ) + (Cout.card : ℝ) + (B.card : ℝ) = (C.card : ℝ) := by
    exact_mod_cast (by omega : Cin.card + Cout.card + B.card = C.card)
  rw [H.mistakes_eq_add 𝒪]
  by_cases hcmp : Cout.card ≤ Cin.card
  · have hcin_ge : (B.card : ℝ) ≤ (Cin.card : ℝ) - δ * (C.card : ℝ) := by
      have hcmpR : (Cout.card : ℝ) ≤ (Cin.card : ℝ) := by exact_mod_cast hcmp
      nlinarith
    have hE_ge : (Cout.card : ℝ) * (B.card : ℝ) ≤ ((H.posEdgesBetween Cin Cout).card : ℝ) := by
      rw [H.card_posEdgesBetween_eq_sum_right, Nat.cast_sum]
      calc (Cout.card : ℝ) * (B.card : ℝ)
          = ∑ _u ∈ Cout, (B.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ u ∈ Cout, ((H.posNeighbors u ∩ Cin).card : ℝ) :=
            Finset.sum_le_sum fun u hu => hcin_ge.trans (hpos_io_lb u hu)
    have hnout_le : (H.negEdgesBetween B Cout).card ≤ (H.posEdgesBetween Cin Cout).card := by
      have h1 := H.card_negEdgesBetween_le B Cout
      have h2 : (B.card * Cout.card : ℝ) ≤ ((H.posEdgesBetween Cin Cout).card : ℝ) := by linarith
      have h3 : B.card * Cout.card ≤ (H.posEdgesBetween Cin Cout).card := by exact_mod_cast h2
      omega
    have hsplit_neg : (H.negEdgesBetween B G).card =
        (H.negEdgesBetween B Cout).card + (H.negEdgesBetween B Cin).card := by
      rw [hG_eq, H.card_negEdgesBetween_union_right B Cout Cin hdisj_oi]
    change (H.negEdgesBetween B G).card ≤ H.posMistakes 𝒪 + H.negMistakes 𝒪
    omega
  · have hcout_ge : (B.card : ℝ) ≤ (Cout.card : ℝ) - δ * (C.card : ℝ) := by
      have hcmpR : (Cin.card : ℝ) ≤ (Cout.card : ℝ) := by exact_mod_cast (le_of_not_ge hcmp)
      nlinarith
    have hE_ge : (Cin.card : ℝ) * (B.card : ℝ) ≤ ((H.posEdgesBetween Cin Cout).card : ℝ) := by
      rw [H.card_posEdgesBetween_eq_sum_left, Nat.cast_sum]
      calc (Cin.card : ℝ) * (B.card : ℝ)
          = ∑ _v ∈ Cin, (B.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ v ∈ Cin, ((H.posNeighbors v ∩ Cout).card : ℝ) :=
            Finset.sum_le_sum fun v hv => hcout_ge.trans (hpos_oi_lb v hv)
    have hpin_le : (H.posEdgesBetween B Cin).card ≤ (H.posEdgesBetween Cin Cout).card := by
      have h1 := H.card_posEdgesBetween_le B Cin
      have h2 : (B.card * Cin.card : ℝ) ≤ ((H.posEdgesBetween Cin Cout).card : ℝ) := by linarith
      have h3 : B.card * Cin.card ≤ (H.posEdgesBetween Cin Cout).card := by exact_mod_cast h2
      omega
    have hsplit_pos : (H.posEdgesBetween B G).card =
        (H.posEdgesBetween B Cout).card + (H.posEdgesBetween B Cin).card := by
      rw [hG_eq, H.card_posEdgesBetween_union_right B Cout Cin hdisj_oi]
    have hbalG : (H.negEdgesBetween B G).card ≤ (H.posEdgesBetween B G).card := hbal
    change (H.negEdgesBetween B G).card ≤ H.posMistakes 𝒪 + H.negMistakes 𝒪
    omega

/-- **Lemma 1 (`lem:3-mistake`), Part 2** (`arXiv:2503.00281`, Section 3.2):
If `C ⊇ B` is a `δ`-clean cluster with `0 < δ ≤ 1 / 5`, `|C| > (1 / δ) |B|`, and
`|E^+(B, C \ B)| ≥ |E^-(B, C \ B)|`, then the number of negative edges inside `C` is at most
`3 * m_ℍ(OPT(ℍ))`. -/
theorem card_negEdgesWithin_cluster_le_three_mul_opt (H : SignedGraph V)
    [DecidableRel H.pos.Adj] [DecidableRel H.neg.Adj] {B C : Finset V} {δ : ℝ}
    (hH : H.IsGoodComplete B) (hBC : B ⊆ C) (hclean : H.IsDeltaClean δ B C)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 5) (hC_gt : (1 / δ) * (B.card : ℝ) < (C.card : ℝ))
    (hbal : (H.negEdgesBetween B (C \ B)).card ≤ (H.posEdgesBetween B (C \ B)).card) :
    (H.negEdgesWithin C).card ≤ 3 * H.optMistakesRespecting B := by
  obtain ⟨𝒪, h𝒪_resp, h𝒪_opt⟩ := H.exists_optClusteringRespecting B
  rw [← h𝒪_opt, H.card_negEdgesWithin_split hBC]
  have hB0 : (H.negEdgesWithin B).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SignedGraph.mem_negEdgesWithin, SimpleGraph.mem_edgeFinset] at he
      exact H.not_neg_adj_of_pos
        (hH.bad_pos u (he.2 u (Sym2.mem_mk_left u v)) v (he.2 v (Sym2.mem_mk_right u v)) he.1.ne)
        he.1
  have hB_lt : (B.card : ℝ) < δ * (C.card : ℝ) := by
    have := mul_lt_mul_of_pos_left hC_gt hδ_pos
    field_simp at this
    linarith
  have hsize : (B.card : ℝ) + 4 * δ * (C.card : ℝ) ≤ (C.card : ℝ) := by
    have hCnn : (0 : ℝ) ≤ (C.card : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hgood_le := card_negEdgesWithin_good_le_mistakes_of_clean H hH hBC hclean hδ_pos.le hsize 𝒪
  have hbg_le := card_negEdgesBetween_bad_good_le_mistakes H hH hBC hclean hδ_pos hδ_le hC_gt hbal
    h𝒪_resp
  omega

end Lemma1

section Lemma3

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Repaired Lemma 3 (`lem:largecase`)** (`arXiv:2503.00281`, Section 3.2):
If `C_B' ⊇ B` is `δ`-clean (equivalently, contains at least one good vertex in `OPT'(ℍ)`) and
`|N^+(B)| > 2 |B|^2 + (2 / δ) |B|`, then `|C_B'| > (2 / δ) |B|`. -/
theorem card_badCluster_gt_of_posNeighbors_gt (H : SignedGraph V)
    [DecidableRel H.pos.Adj] [DecidableRel H.neg.Adj] {B C_B' : Finset V} {δ : ℝ}
    (hδ_pos : 0 < δ) (hBC : B ⊆ C_B') (hclean : H.IsDeltaClean δ B C_B')
    (hN_gt : 2 * (B.card : ℝ) ^ 2 + (2 / δ) * (B.card : ℝ) < ((H.posNeighborsSet B).card : ℝ)) :
    (2 / δ) * (B.card : ℝ) < (C_B'.card : ℝ) := by
  have hBgood := (H.isDeltaClean_of_subset hBC hclean).2
  have hN_split : (H.posNeighborsSet B).card ≤
      C_B'.card + (H.posEdgesBetween B ((Finset.univ \ C_B') \ B)).card := by
    have h1 : (H.posNeighborsSet B).card =
        (H.posNeighborsSet B \ C_B').card + (H.posNeighborsSet B ∩ C_B').card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter _ _),
        Finset.sdiff_union_inter]
    have h2 : (H.posNeighborsSet B ∩ C_B').card ≤ C_B'.card :=
      Finset.card_le_card Finset.inter_subset_right
    have h3 : (H.posNeighborsSet B \ C_B').card ≤
        (H.posEdgesBetween B ((Finset.univ \ C_B') \ B)).card := by
      have hex : ∀ v ∈ H.posNeighborsSet B \ C_B', ∃ b ∈ B, H.pos.Adj b v := fun v hv =>
        ((H.mem_posNeighborsSet).mp (Finset.mem_sdiff.mp hv).1).1
      classical
      let f : V → V × V := fun v =>
        if hv : v ∈ H.posNeighborsSet B \ C_B' then ((hex v hv).choose, v) else (v, v)
      refine Finset.card_le_card_of_injOn f ?_ ?_
      · intro v hv
        have hv' : v ∈ H.posNeighborsSet B \ C_B' := Finset.mem_coe.mp hv
        dsimp only [f]
        simp only [hv', ↓reduceDIte]
        simp only [Finset.mem_coe, SignedGraph.mem_posEdgesBetween,
          Finset.mem_sdiff, Finset.mem_univ, true_and]
        have hvN := Finset.mem_sdiff.mp hv'
        have hvB : v ∉ B := ((H.mem_posNeighborsSet).mp hvN.1).2
        exact ⟨(hex v hv').choose_spec.1, ⟨hvN.2, hvB⟩, (hex v hv').choose_spec.2⟩
      · intro v₁ hv₁ v₂ hv₂ heq
        have h1' : v₁ ∈ H.posNeighborsSet B \ C_B' := Finset.mem_coe.mp hv₁
        have h2' : v₂ ∈ H.posNeighborsSet B \ C_B' := Finset.mem_coe.mp hv₂
        dsimp only [f] at heq
        simp only [h1', h2', ↓reduceDIte] at heq
        exact (Prod.mk.inj heq).2
    omega
  have hcast : ((H.posNeighborsSet B).card : ℝ) ≤
      (C_B'.card : ℝ) + ((H.posEdgesBetween B ((Finset.univ \ C_B') \ B)).card : ℝ) := by
    exact_mod_cast hN_split
  have hbound : ((H.posNeighborsSet B).card : ℝ) ≤
      (1 + δ * (B.card : ℝ)) * (C_B'.card : ℝ) := by
    linarith [hBgood.pos_le]
  by_contra hle
  push Not at hle
  have hcoeff_nn : 0 ≤ 1 + δ * (B.card : ℝ) := by positivity
  have hmul : (1 + δ * (B.card : ℝ)) * (C_B'.card : ℝ) ≤
      (1 + δ * (B.card : ℝ)) * ((2 / δ) * (B.card : ℝ)) :=
    mul_le_mul_of_nonneg_left hle hcoeff_nn
  have hsimp : (1 + δ * (B.card : ℝ)) * ((2 / δ) * (B.card : ℝ)) =
      2 * (B.card : ℝ) ^ 2 + (2 / δ) * (B.card : ℝ) := by
    field_simp
    ring
  linarith

/-- Concrete star-with-negative-leaves signed graph on `Fin 134` with bad set `B = {0}`:
vertex `0` has positive edges to all `133` good vertices `1, ..., 133`, and all pairs of distinct
good vertices have negative edges. -/
def lemma3CounterexampleGraph : SignedGraph (Fin 134) where
  pos :=
    { Adj := fun u v => (u = 0 ∧ v ≠ 0) ∨ (u ≠ 0 ∧ v = 0)
      symm := ⟨fun _ _ h => by rcases h with ⟨rfl, hv⟩ | ⟨hu, rfl⟩ <;> simp [*]⟩
      loopless := ⟨fun _ h => by
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact h2 h1
        · exact h1 h2⟩ }
  neg :=
    { Adj := fun u v => u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v
      symm := ⟨fun _ _ ⟨hu, hv, hne⟩ => ⟨hv, hu, hne.symm⟩⟩
      loopless := ⟨fun _ ⟨_, _, hne⟩ => hne rfl⟩ }
  disjoint := by
    rw [disjoint_iff]
    ext u v
    simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false]
    rintro ⟨⟨h1, _⟩ | ⟨_, h2⟩, hu, hv, _⟩
    · exact hu h1
    · exact hv h2

instance instDecidableRelLemma3Pos : DecidableRel lemma3CounterexampleGraph.pos.Adj :=
  fun u v => inferInstanceAs (Decidable ((u = 0 ∧ v ≠ 0) ∨ (u ≠ 0 ∧ v = 0)))

instance instDecidableRelLemma3Neg : DecidableRel lemma3CounterexampleGraph.neg.Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v))

/-- **Counterexample to literal Lemma 3 (`lem:largecase`)**
(`arXiv:2503.00281`, `main.tex:315-317`):
On the reduced signed graph `lemma3CounterexampleGraph` (`Fin 134`, `B = {0}`, `δ = 1 / 65`),
`|N^+(B)| = 133 > 2|B|^2 + (2/δ)|B| = 132`, yet in *every* `B`-respecting clustering `𝒪'`
satisfying Lemma 2 (`lem:optprime`), the cluster containing `B` must equal `B` itself, so
`|C_B'| = 1 ≤ 130 = (2/δ)|B|`. Thus the omitted condition `C_B' ≠ B` (stated in the prose at
`main.tex:312`) is strictly necessary. -/
theorem lemma3_literal_counterexample :
    let H := lemma3CounterexampleGraph
    let B : Finset (Fin 134) := {0}
    H.IsReducedGraph B ∧
    2 * (B.card : ℝ) ^ 2 + (2 / deltaParam) * (B.card : ℝ) < ((H.posNeighborsSet B).card : ℝ) ∧
    ∀ 𝒪' : Clustering (Fin 134),
      IsRespecting B 𝒪' →
      (∀ C ∈ 𝒪'.parts, 2 ≤ C.card → (C \ B).Nonempty → H.IsDeltaClean deltaParam B C) →
      𝒪'.part 0 = B ∧ ((𝒪'.part 0).card : ℝ) ≤ (2 / deltaParam) * (B.card : ℝ) := by
  intro H B
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro u v hu hv huv
      exact Or.inr ⟨by simpa [B] using hu, by simpa [B] using hv, huv⟩
    · intro u hu v hv huv
      simp only [B, Finset.mem_singleton] at hu hv
      exact absurd (hu.trans hv.symm) huv
    · intro v _
      exact Or.inr fun b hb ⟨_, hb0, _⟩ => hb0 (by simpa [B] using hb)
  · have hN : H.posNeighborsSet B = Finset.univ \ B := by
      ext v
      simp [H, B, lemma3CounterexampleGraph]
    have hcard : (H.posNeighborsSet B).card = 133 := by
      rw [hN, Finset.card_sdiff_of_subset (Finset.subset_univ B)]
      simp [B]
    have hBcard : B.card = 1 := Finset.card_singleton 0
    rw [hcard, hBcard, deltaParam_eq]
    norm_num
  · intro 𝒪' _ hclean
    let C := 𝒪'.part 0
    have hCmem : C ∈ 𝒪'.parts := 𝒪'.part_mem.mpr (Finset.mem_univ 0)
    have h0C : (0 : Fin 134) ∈ C := 𝒪'.mem_part (Finset.mem_univ 0)
    have hBC : B ⊆ C := Finset.singleton_subset_iff.mpr h0C
    have hCB_eq : C = B := by
      by_contra hne
      have hgood_ne : (C \ B).Nonempty := by
        rw [Finset.sdiff_nonempty]
        intro hCB
        exact hne (Finset.Subset.antisymm hCB hBC)
      have hcard2 : 2 ≤ C.card := by
        obtain ⟨v, hv⟩ := hgood_ne
        have hvC : v ∈ C := (Finset.mem_sdiff.mp hv).1
        have hv0 : v ≠ 0 := by simpa [B] using (Finset.mem_sdiff.mp hv).2
        have hsub : ({0, v} : Finset (Fin 134)) ⊆ C := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact h0C
          · exact (Finset.mem_singleton.mp hx') ▸ hvC
        calc 2 = ({0, v} : Finset (Fin 134)).card := (Finset.card_pair hv0.symm).symm
          _ ≤ C.card := Finset.card_le_card hsub
      have hCclean := hclean C hCmem hcard2 hgood_ne
      obtain ⟨hvg, hBg⟩ := H.isDeltaClean_of_subset hBC hCclean
      let m := (C \ B).card
      have hm_eq : m + 1 = C.card := by
        have := Finset.card_sdiff_add_card_eq_card hBC
        simpa [B] using this
      have hpos_out : (H.posEdgesBetween B ((Finset.univ \ C) \ B)).card = 133 - m := by
        rw [H.card_posEdgesBetween_eq_sum_left]
        simp only [B, Finset.sum_singleton]
        have heq : H.posNeighbors 0 ∩ ((Finset.univ \ C) \ {0}) = Finset.univ \ C := by
          ext x
          simp only [Finset.mem_inter, SignedGraph.mem_posNeighbors, Finset.mem_sdiff,
            Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨_, hxC, _⟩; exact hxC
          · intro hxC
            have hx0 : x ≠ 0 := fun h => hxC (h ▸ h0C)
            exact ⟨Or.inl ⟨rfl, hx0⟩, hxC, hx0⟩
        rw [heq, Finset.card_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ,
          Fintype.card_fin]
        omega
      obtain ⟨v, hv⟩ := hgood_ne
      have hv0 : v ≠ 0 := by simpa [B] using (Finset.mem_sdiff.mp hv).2
      have hneg_in : (H.negNeighbors v ∩ C).card = m - 1 := by
        have heq : H.negNeighbors v ∩ C = (C \ B).erase v := by
          ext x
          simp only [Finset.mem_inter, SignedGraph.mem_negNeighbors, Finset.mem_erase,
            Finset.mem_sdiff, Finset.mem_singleton, H, B, lemma3CounterexampleGraph]
          constructor
          · rintro ⟨⟨_, hx0, hvx⟩, hxC⟩
            exact ⟨Ne.symm hvx, hxC, hx0⟩
          · rintro ⟨hxv, hxC, hx0⟩
            exact ⟨⟨hv0, hx0, Ne.symm hxv⟩, hxC⟩
        rw [heq, Finset.card_erase_of_mem hv]
      have h1 : ((133 - m : ℕ) : ℝ) ≤ deltaParam * (B.card : ℝ) * (C.card : ℝ) := by
        simpa [hpos_out] using hBg.pos_le
      have h2 : ((m - 1 : ℕ) : ℝ) ≤ deltaParam * (C.card : ℝ) := by
        simpa [hneg_in] using (hvg v hv).neg_le
      have hm_pos : 1 ≤ m := Finset.card_pos.mpr ⟨v, hv⟩
      have hm_le : m ≤ 133 := by
        have hCle : C.card ≤ 134 := (Finset.card_le_univ C).trans_eq (Fintype.card_fin 134)
        omega
      have hB1 : (B.card : ℝ) = 1 := by simp [B]
      have hC_cast : (C.card : ℝ) = (m : ℝ) + 1 := by exact_mod_cast hm_eq.symm
      have h133_cast : ((133 - m : ℕ) : ℝ) = 133 - (m : ℝ) := by
        rw [Nat.cast_sub hm_le]; norm_num
      have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub hm_pos]; norm_num
      rw [hB1, hC_cast, h133_cast, deltaParam_eq] at h1
      rw [hC_cast, hm1_cast, deltaParam_eq] at h2
      linarith
    refine ⟨hCB_eq, ?_⟩
    change (C.card : ℝ) ≤ (2 / deltaParam) * (B.card : ℝ)
    rw [hCB_eq]
    have hB1 : B.card = 1 := Finset.card_singleton 0
    rw [hB1, deltaParam_eq]
    norm_num

end Lemma3

end Papers.arxiv_2503_00281
