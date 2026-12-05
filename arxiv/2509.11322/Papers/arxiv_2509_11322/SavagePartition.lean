module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Ramya, Pratik Shastri, "Lower bounds for
   planar Arithmetic Circuits", arXiv:2509.11322, https://arxiv.org/abs/2509.11322. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_11322.ForestPartition
public import Papers.arxiv_2509_11322.LiptonTarjan

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Savage Multi-Part Planar Partition Theorem

This module proves Savage's multi-part planar partition theorem (`Theorem partitionthm3`,
`prelims.tex:176-186`) and its underlying planar partition tree via a two-weight Lipton–Tarjan
separator.

## Main results

* `planar_two_weight_separator`: simultaneous `(5/6, 3/4)` vertex-and-subset planar separator.
* `planar_partition_tree`: `p`-leaf planar partition tree with `|S_α| ≤ 60 √n` for every node.
* `savage_partition`: Savage's multi-part planar partition theorem (`Theorem partitionthm3`).
-/

public section

namespace Papers.arxiv_2509_11322

open Finset

/-! ### 1. Exact Telescoping Arithmetic and 2-Weight Planar Separator -/

private lemma planar_telescope_const :
    2 * Real.sqrt 2 * (1 + Real.sqrt (2 / 3)) + 60 * Real.sqrt (5 / 6) ≤ 60 := by
  have hsq2 : Real.sqrt 2 ≤ 17 / 12 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hsq23 : Real.sqrt (2 / 3) ≤ 9 / 11 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hsq56 : Real.sqrt (5 / 6) ≤ 21 / 23 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hnn2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hnn23 : 0 ≤ Real.sqrt (2 / 3) := Real.sqrt_nonneg _
  nlinarith

/-- Two-weight planar separator: for any planar graph `G` on `n` vertices and any `V' ⊆ Fin n`,
there is a partition `(A, B, C)` with no edge between `A` and `B`, `|A|, |B| ≤ 5n / 6`,
`|V' ∩ A|, |V' ∩ B| ≤ 3 |V'| / 4`, and `|C| ≤ 2 √2 (1 + √(2/3)) √n`. -/
theorem planar_two_weight_separator {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsPlanarGraph G)
    (V' : Finset (Fin n)) :
    ∃ A B C : Finset (Fin n),
      Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧ A ∪ B ∪ C = Finset.univ ∧
      (A.card : ℝ) ≤ 5 * (n : ℝ) / 6 ∧ (B.card : ℝ) ≤ 5 * (n : ℝ) / 6 ∧
      ((V' ∩ A).card : ℝ) ≤ 3 * (V'.card : ℝ) / 4 ∧
      ((V' ∩ B).card : ℝ) ≤ 3 * (V'.card : ℝ) / 4 ∧
      (C.card : ℝ) ≤ 2 * Real.sqrt 2 * (1 + Real.sqrt (2 / 3)) * Real.sqrt n ∧
      ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v := by
  classical
  by_cases hn0 : n = 0
  · subst hn0
    have hV0 : V' = ∅ := Finset.eq_empty_of_isEmpty V'
    refine ⟨∅, ∅, ∅, Finset.disjoint_empty_left _, Finset.disjoint_empty_left _,
      Finset.disjoint_empty_left _, by ext x; exact Fin.elim0 x, by simp, by simp,
      by simp [hV0], by simp [hV0], by simp, fun u => Fin.elim0 u⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let w₁ : Fin n → ℝ := fun _ => 1 / (n : ℝ)
  have hw₁_sum : ∑ _v : Fin n, w₁ _v ≤ 1 := by
    simp only [w₁, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_one_div, div_self (ne_of_gt hn_pos)]
  obtain ⟨X, Y, C₁, hXY, hXC₁, hYC₁, hcov₁, hXw, hYw, hC₁_bd, hno₁⟩ :=
    liptonTarjan_separator G hG w₁ (fun _ => by positivity) hw₁_sum
  have hX_card : (X.card : ℝ) ≤ 2 * (n : ℝ) / 3 := by
    simp only [w₁, Finset.sum_const, nsmul_eq_mul] at hXw
    rw [mul_one_div] at hXw
    rw [div_le_iff₀ hn_pos] at hXw; linarith
  have hY_card : (Y.card : ℝ) ≤ 2 * (n : ℝ) / 3 := by
    simp only [w₁, Finset.sum_const, nsmul_eq_mul] at hYw
    rw [mul_one_div] at hYw
    rw [div_le_iff₀ hn_pos] at hYw; linarith
  have hC₁_big : (C₁.card : ℝ) ≤ 2 * Real.sqrt 2 * (1 + Real.sqrt (2 / 3)) * Real.sqrt n := by
    have hnn : 0 ≤ 2 * Real.sqrt 2 * Real.sqrt (2 / 3) * Real.sqrt n := by positivity
    linarith
  -- Helper: if one side `P` has `|V' ∩ P| > 3 |V'| / 4`, split `P` with `V'`-weights and merge
  -- the complementary side `Q` into the lighter half of `P`.
  have hsplit_heavy : ∀ (P Q : Finset (Fin n)),
      Disjoint P Q → Disjoint P C₁ → Disjoint Q C₁ → P ∪ Q ∪ C₁ = Finset.univ →
      (P.card : ℝ) ≤ 2 * (n : ℝ) / 3 → (Q.card : ℝ) ≤ 2 * (n : ℝ) / 3 →
      3 * (V'.card : ℝ) / 4 < ((V' ∩ P).card : ℝ) →
      (∀ u ∈ P, ∀ v ∈ Q, ¬ G.Adj u v) →
      ∃ A B C : Finset (Fin n),
        Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧ A ∪ B ∪ C = Finset.univ ∧
        (A.card : ℝ) ≤ 5 * (n : ℝ) / 6 ∧ (B.card : ℝ) ≤ 5 * (n : ℝ) / 6 ∧
        ((V' ∩ A).card : ℝ) ≤ 3 * (V'.card : ℝ) / 4 ∧
        ((V' ∩ B).card : ℝ) ≤ 3 * (V'.card : ℝ) / 4 ∧
        (C.card : ℝ) ≤ 2 * Real.sqrt 2 * (1 + Real.sqrt (2 / 3)) * Real.sqrt n ∧
        ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v := by
    intro P Q hPQ hPC₁ hQC₁ hcovPQ hP_card hQ_card hP_heavy hnoPQ
    have hVP_pos : (0 : ℝ) < ((V' ∩ P).card : ℝ) := by
      have : (0 : ℝ) ≤ 3 * (V'.card : ℝ) / 4 := by positivity
      linarith
    let eP : {v : Fin n // v ∈ P} ≃ Fin P.card :=
      Fintype.equivFinOfCardEq (Fintype.card_coe _)
    let GP : SimpleGraph (Fin P.card) := G.comap fun x => (eP.symm x).val
    have hGP_pl : IsPlanarGraph GP :=
      isPlanarGraph_of_emb
        ⟨fun x => (eP.symm x).val, fun a b h => eP.symm.injective (Subtype.ext h)⟩
        (fun _ _ hab => hab) hG
    let w₂ : Fin P.card → ℝ := fun x =>
      if (eP.symm x).val ∈ V' then 1 / ((V' ∩ P).card : ℝ) else 0
    have hw₂_nn : ∀ x, 0 ≤ w₂ x := fun x => by dsimp [w₂]; split_ifs <;> positivity
    have hw₂_sum : ∑ x : Fin P.card, w₂ x ≤ 1 := by
      have hbi : (Finset.univ.filter fun x : Fin P.card => (eP.symm x).val ∈ V').card =
          (V' ∩ P).card :=
        Finset.card_bij (fun x _ => (eP.symm x).val)
          (fun x hx => Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hx).2, (eP.symm x).property⟩)
          (fun _ _ _ _ h => eP.symm.injective (Subtype.ext h))
          (fun v hv => by
            obtain ⟨hv1, hv2⟩ := Finset.mem_inter.mp hv
            exact ⟨eP ⟨v, hv2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hv1⟩,
              by simp⟩)
      have hsum : ∑ x : Fin P.card, w₂ x =
          ((Finset.univ.filter fun x : Fin P.card => (eP.symm x).val ∈ V').card : ℝ) /
            ((V' ∩ P).card : ℝ) := by
        simp only [w₂, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
      rw [hsum, hbi, div_self (ne_of_gt hVP_pos)]
    obtain ⟨A', B', C₂', hAB', hAC₂', hBC₂', hcov₂', hA'w, hB'w, hC₂'_bd, hno₂'⟩ :=
      liptonTarjan_separator GP hGP_pl w₂ hw₂_nn hw₂_sum
    let f_img : Fin P.card → Fin n := fun x => (eP.symm x).val
    have hf_inj : Function.Injective f_img := fun a b h => eP.symm.injective (Subtype.ext h)
    have hdisj_img : ∀ U₁ U₂ : Finset (Fin P.card), Disjoint U₁ U₂ →
        Disjoint (U₁.image f_img) (U₂.image f_img) := fun U₁ U₂ hU =>
      Finset.disjoint_left.mpr fun z h1 h2 => by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp h2
        exact Finset.disjoint_left.mp hU ha (hf_inj hab.symm ▸ hb)
    let P₁ := A'.image f_img
    let P₂ := B'.image f_img
    let C₂ := C₂'.image f_img
    have hsubP : ∀ U : Finset (Fin P.card), U.image f_img ⊆ P := fun U v hv => by
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv; exact (eP.symm x).property
    have hP12_union : P₁ ∪ P₂ ∪ C₂ = P := by
      ext v
      simp only [Finset.mem_union, P₁, P₂, C₂, Finset.mem_image, f_img]
      constructor
      · rintro ((⟨x, _, rfl⟩ | ⟨x, _, rfl⟩) | ⟨x, _, rfl⟩) <;> exact (eP.symm x).property
      · intro hv
        have hm : eP ⟨v, hv⟩ ∈ A' ∪ B' ∪ C₂' := by rw [hcov₂']; exact Finset.mem_univ _
        rcases Finset.mem_union.mp hm with h1 | h3
        · rcases Finset.mem_union.mp h1 with h1' | h2'
          · exact Or.inl (Or.inl ⟨_, h1', by simp⟩)
          · exact Or.inl (Or.inr ⟨_, h2', by simp⟩)
        · exact Or.inr ⟨_, h3, by simp⟩
    have hV_eq : ∀ U : Finset (Fin P.card),
        ∑ x ∈ U, w₂ x = ((V' ∩ U.image f_img).card : ℝ) / ((V' ∩ P).card : ℝ) := by
      intro U
      have hcard : (U.filter fun x => (eP.symm x).val ∈ V').card = (V' ∩ U.image f_img).card :=
        Finset.card_bij (fun x _ => f_img x)
          (fun x hx => by
            obtain ⟨hxU, hxV⟩ := Finset.mem_filter.mp hx
            exact Finset.mem_inter.mpr ⟨hxV, Finset.mem_image_of_mem f_img hxU⟩)
          (fun _ _ _ _ h => hf_inj h)
          (fun v hv => by
            obtain ⟨hvV, hvI⟩ := Finset.mem_inter.mp hv
            obtain ⟨x, hxU, rfl⟩ := Finset.mem_image.mp hvI
            exact ⟨x, Finset.mem_filter.mpr ⟨hxU, hvV⟩, rfl⟩)
      simp only [w₂, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div, hcard]
    have hVP1 : ((V' ∩ P₁).card : ℝ) ≤ 2 * ((V' ∩ P).card : ℝ) / 3 := by
      rw [hV_eq A', div_le_iff₀ hVP_pos] at hA'w; linarith
    have hVP2 : ((V' ∩ P₂).card : ℝ) ≤ 2 * ((V' ∩ P).card : ℝ) / 3 := by
      rw [hV_eq B', div_le_iff₀ hVP_pos] at hB'w; linarith
    have hVQ_le : ((V' ∩ Q).card : ℝ) + ((V' ∩ P).card : ℝ) ≤ (V'.card : ℝ) := by
      have hsub : (V' ∩ Q) ∪ (V' ∩ P) ⊆ V' :=
        Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
      have hdisj : Disjoint (V' ∩ Q) (V' ∩ P) :=
        Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hPQ.symm
      have hnat : (V' ∩ Q).card + (V' ∩ P).card ≤ V'.card := by
        rw [← Finset.card_union_of_disjoint hdisj]; exact Finset.card_le_card hsub
      exact_mod_cast hnat
    have hC12_bd : ((C₁ ∪ C₂).card : ℝ) ≤
        2 * Real.sqrt 2 * (1 + Real.sqrt (2 / 3)) * Real.sqrt n := by
      have hC₂_le : (C₂.card : ℝ) ≤ 2 * Real.sqrt 2 * Real.sqrt (2 / 3) * Real.sqrt n := by
        have hc2 : (C₂.card : ℝ) ≤ (C₂'.card : ℝ) := by exact_mod_cast Finset.card_image_le
        calc (C₂.card : ℝ) ≤ (C₂'.card : ℝ) := hc2
          _ ≤ 2 * Real.sqrt 2 * Real.sqrt P.card := hC₂'_bd
          _ ≤ 2 * Real.sqrt 2 * Real.sqrt (2 * (n : ℝ) / 3) := by gcongr
          _ = 2 * Real.sqrt 2 * Real.sqrt (2 / 3) * Real.sqrt n := by
              rw [show 2 * (n : ℝ) / 3 = (2 / 3 : ℝ) * (n : ℝ) by ring,
                Real.sqrt_mul (by norm_num)]
              ring
      have hun : ((C₁ ∪ C₂).card : ℝ) ≤ (C₁.card : ℝ) + (C₂.card : ℝ) := by
        exact_mod_cast Finset.card_union_le C₁ C₂
      linarith
    have hVP_le : ((V' ∩ P).card : ℝ) ≤ (V'.card : ℝ) := by
      exact_mod_cast Finset.card_le_card Finset.inter_subset_left
    have hP12_sum : (P₁.card : ℝ) + (P₂.card : ℝ) + (Q.card : ℝ) ≤ (n : ℝ) := by
      have hd1 : Disjoint P₁ P₂ := hdisj_img A' B' hAB'
      have hd2 : Disjoint (P₁ ∪ P₂) Q :=
        Finset.disjoint_union_left.mpr
          ⟨Disjoint.mono_left (hsubP A') hPQ, Disjoint.mono_left (hsubP B') hPQ⟩
      have hnat : P₁.card + P₂.card + Q.card ≤ n := by
        rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2]
        simpa [Fintype.card_fin] using Finset.card_le_card (Finset.subset_univ (P₁ ∪ P₂ ∪ Q))
      exact_mod_cast hnat
    have hnoP12 : ∀ u ∈ P₁, ∀ v ∈ P₂, ¬ G.Adj u v := by
      intro u hu v hv huv
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
      exact hno₂' a ha b hb huv
    have hfinish : ∀ (S₁ S₂ : Finset (Fin n)),
        S₁ ⊆ P → S₂ ⊆ P → Disjoint S₁ S₂ → Disjoint S₁ C₂ → Disjoint S₂ C₂ →
        S₁ ∪ S₂ ∪ C₂ = P →
        S₁.card ≤ S₂.card →
        ((V' ∩ S₁).card : ℝ) ≤ 2 * ((V' ∩ P).card : ℝ) / 3 →
        ((V' ∩ S₂).card : ℝ) ≤ 2 * ((V' ∩ P).card : ℝ) / 3 →
        (S₁.card : ℝ) + (S₂.card : ℝ) + (Q.card : ℝ) ≤ (n : ℝ) →
        (∀ u ∈ S₁, ∀ v ∈ S₂, ¬ G.Adj u v) →
        ∃ A B C : Finset (Fin n),
          Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧ A ∪ B ∪ C = Finset.univ ∧
          (A.card : ℝ) ≤ 5 * (n : ℝ) / 6 ∧ (B.card : ℝ) ≤ 5 * (n : ℝ) / 6 ∧
          ((V' ∩ A).card : ℝ) ≤ 3 * (V'.card : ℝ) / 4 ∧
          ((V' ∩ B).card : ℝ) ≤ 3 * (V'.card : ℝ) / 4 ∧
          (C.card : ℝ) ≤ 2 * Real.sqrt 2 * (1 + Real.sqrt (2 / 3)) * Real.sqrt n ∧
          ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v := by
      intro S₁ S₂ hS₁P hS₂P hS12 hS1C₂ hS2C₂ hcovS hle_card hVS₁ hVS₂ hsumS hnoS
      have hS1Q : Disjoint S₁ Q := Disjoint.mono_left hS₁P hPQ
      have hS2Q : Disjoint S₂ Q := Disjoint.mono_left hS₂P hPQ
      refine ⟨S₁ ∪ Q, S₂, C₁ ∪ C₂,
        Finset.disjoint_union_left.mpr ⟨hS12, hS2Q.symm⟩,
        Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_right.mpr ⟨Disjoint.mono_left hS₁P hPC₁, hS1C₂⟩,
           Finset.disjoint_union_right.mpr ⟨hQC₁, Disjoint.mono_right (hsubP C₂') hPQ.symm⟩⟩,
        Finset.disjoint_union_right.mpr ⟨Disjoint.mono_left hS₂P hPC₁, hS2C₂⟩,
        ?_, ?_, ?_, ?_, ?_, hC12_bd, ?_⟩
      · ext v
        simp only [Finset.mem_union, Finset.mem_univ, iff_true]
        have hm : v ∈ P ∪ Q ∪ C₁ := by rw [hcovPQ]; exact Finset.mem_univ _
        rcases Finset.mem_union.mp hm with hPQv | hC1v
        · rcases Finset.mem_union.mp hPQv with hPv | hQv
          · rw [← hcovS] at hPv
            rcases Finset.mem_union.mp hPv with h12 | hC2v
            · rcases Finset.mem_union.mp h12 with h1 | h2
              · exact Or.inl (Or.inl (Or.inl h1))
              · exact Or.inl (Or.inr h2)
            · exact Or.inr (Or.inr hC2v)
          · exact Or.inl (Or.inl (Or.inr hQv))
        · exact Or.inr (Or.inl hC1v)
      · have hcard_un : ((S₁ ∪ Q).card : ℝ) = (S₁.card : ℝ) + (Q.card : ℝ) := by
          exact_mod_cast Finset.card_union_of_disjoint hS1Q
        have hle' : (S₁.card : ℝ) ≤ (S₂.card : ℝ) := by exact_mod_cast hle_card
        linarith
      · have hle' : (S₂.card : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast Finset.card_le_card hS₂P
        linarith
      · have hVun : ((V' ∩ (S₁ ∪ Q)).card : ℝ) =
            ((V' ∩ S₁).card : ℝ) + ((V' ∩ Q).card : ℝ) := by
          rw [Finset.inter_union_distrib_left]
          exact_mod_cast Finset.card_union_of_disjoint
            (Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hS1Q)
        linarith
      · linarith
      · intro u hu v hv hab
        rcases Finset.mem_union.mp hu with hS1u | hQu
        · exact hnoS u hS1u v hv hab
        · exact hnoPQ v (hS₂P hv) u hQu hab.symm
    by_cases h12 : P₁.card ≤ P₂.card
    · exact hfinish P₁ P₂ (hsubP A') (hsubP B') (hdisj_img A' B' hAB')
        (hdisj_img A' C₂' hAC₂') (hdisj_img B' C₂' hBC₂') hP12_union h12 hVP1 hVP2
        hP12_sum hnoP12
    · exact hfinish P₂ P₁ (hsubP B') (hsubP A') (hdisj_img B' A' hAB'.symm)
        (hdisj_img B' C₂' hBC₂') (hdisj_img A' C₂' hAC₂')
        (by rw [Finset.union_comm P₂ P₁]; exact hP12_union) (by omega) hVP2 hVP1
        (by linarith) (fun u hu v hv hab => hnoP12 v hv u hu hab.symm)
  by_cases hX_ok : ((V' ∩ X).card : ℝ) ≤ 3 * (V'.card : ℝ) / 4
  · by_cases hY_ok : ((V' ∩ Y).card : ℝ) ≤ 3 * (V'.card : ℝ) / 4
    · exact ⟨X, Y, C₁, hXY, hXC₁, hYC₁, hcov₁, by linarith, by linarith, hX_ok, hY_ok,
        hC₁_big, hno₁⟩
    · push Not at hY_ok
      exact hsplit_heavy Y X hXY.symm hYC₁ hXC₁ (by rw [Finset.union_comm Y X]; exact hcov₁)
        hY_card hX_card hY_ok (fun u hu v hv hab => hno₁ v hv u hu hab.symm)
  · push Not at hX_ok
    exact hsplit_heavy X Y hXY hXC₁ hYC₁ hcov₁ hX_card hY_card hX_ok hno₁

/-! ### 2. Planar Partition Tree and Savage's Theorem (`Theorem partitionthm3`) -/

private abbrev PNodeRec (n : ℕ) := Finset (Fin n) × Finset (Fin n) × Finset (Fin n) × Finset (Fin n)

private inductive PAugTree (n : ℕ) : Type
  | leaf (verts W U S : Finset (Fin n)) : PAugTree n
  | node (verts W U S : Finset (Fin n)) (left right : PAugTree n) : PAugTree n

private def PAugTree.toPartitionTree {n : ℕ} : PAugTree n → PartitionTree (Fin n)
  | .leaf vs _ _ _ => .leaf vs
  | .node vs _ _ _ l r => .node vs l.toPartitionTree r.toPartitionTree

private def PAugTree.rootV {n : ℕ} : PAugTree n → Finset (Fin n)
  | .leaf vs _ _ _ => vs
  | .node vs _ _ _ _ _ => vs

private def PAugTree.leafData {n : ℕ} : PAugTree n → List (PNodeRec n)
  | .leaf vs W U S => [(vs, W, U, S)]
  | .node _ _ _ _ l r => l.leafData ++ r.leafData

private def PAugTree.nodeData {n : ℕ} : PAugTree n → List (PNodeRec n)
  | .leaf vs W U S => [(vs, W, U, S)]
  | .node vs W U S l r => (vs, W, U, S) :: (l.nodeData ++ r.nodeData)

private def PAugTree.splitLeaf {n : ℕ} :
    PAugTree n → ℕ → PNodeRec n → PNodeRec n → PAugTree n
  | .leaf vs W U S, idx, lNew, rNew =>
      if idx = 0 then
        .node vs W U S
          (.leaf lNew.1 lNew.2.1 lNew.2.2.1 lNew.2.2.2)
          (.leaf rNew.1 rNew.2.1 rNew.2.2.1 rNew.2.2.2)
      else .leaf vs W U S
  | .node vs W U S l r, idx, lNew, rNew =>
      if idx < l.leafData.length then
        .node vs W U S (l.splitLeaf idx lNew rNew) r
      else
        .node vs W U S l (r.splitLeaf (idx - l.leafData.length) lNew rNew)

private lemma PAugTree.toPartitionTree_rootVerts {n : ℕ} (T : PAugTree n) :
    T.toPartitionTree.rootVerts = T.rootV := by
  cases T <;> rfl

private lemma PAugTree.toPartitionTree_leaves {n : ℕ} (T : PAugTree n) :
    T.toPartitionTree.leaves = T.leafData.map Prod.fst := by
  induction T with
  | leaf _ _ _ _ => rfl
  | node _ _ _ _ l r ihl ihr =>
    simp only [toPartitionTree, PartitionTree.leaves_node, leafData, List.map_append, ihl, ihr]

private lemma PAugTree.toPartitionTree_allNodes {n : ℕ} (T : PAugTree n) :
    T.toPartitionTree.allNodes = T.nodeData.map Prod.fst := by
  induction T with
  | leaf _ _ _ _ => rfl
  | node _ _ _ _ l r ihl ihr =>
    simp only [toPartitionTree, PartitionTree.allNodes_node, nodeData, List.map_cons,
      List.map_append, ihl, ihr]

private lemma PAugTree.splitLeaf_rootV {n : ℕ} (T : PAugTree n) (idx : ℕ)
    (lNew rNew : PNodeRec n) : (T.splitLeaf idx lNew rNew).rootV = T.rootV := by
  cases T <;> simp only [splitLeaf] <;> split_ifs <;> rfl

private lemma PAugTree.splitLeaf_leafData_length {n : ℕ} (T : PAugTree n) {idx : ℕ}
    (hidx : idx < T.leafData.length) (lNew rNew : PNodeRec n) :
    (T.splitLeaf idx lNew rNew).leafData.length = T.leafData.length + 1 := by
  induction T generalizing idx with
  | leaf _ _ _ _ =>
    have h0 : idx = 0 := by simp [leafData] at hidx; omega
    simp [splitLeaf, h0, leafData]
  | node _ _ _ _ l r ihl ihr =>
    simp only [leafData, List.length_append] at hidx
    simp only [splitLeaf]
    split_ifs with hlt
    · simp only [leafData, List.length_append, ihl hlt]; omega
    · have hidx' : idx - l.leafData.length < r.leafData.length := by omega
      simp only [leafData, List.length_append, ihr hidx']; omega

private lemma PAugTree.splitLeaf_mem_leafData {n : ℕ} (T : PAugTree n) {idx : ℕ}
    (hidx : idx < T.leafData.length) (lNew rNew x : PNodeRec n) :
    x ∈ (T.splitLeaf idx lNew rNew).leafData → x = lNew ∨ x = rNew ∨ x ∈ T.leafData := by
  induction T generalizing idx with
  | leaf _ _ _ _ =>
    have h0 : idx = 0 := by simp [leafData] at hidx; omega
    simp only [splitLeaf, h0, ↓reduceIte, leafData, List.mem_append, List.mem_singleton]
    rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  | node _ _ _ _ l r ihl ihr =>
    simp only [leafData, List.length_append] at hidx
    simp only [splitLeaf]
    split_ifs with hlt
    · simp only [leafData, List.mem_append]
      rintro (hx | hx)
      · rcases ihl hlt hx with rfl | rfl | hx'
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl hx'))
      · exact Or.inr (Or.inr (Or.inr hx))
    · simp only [leafData, List.mem_append]
      rintro (hx | hx)
      · exact Or.inr (Or.inr (Or.inl hx))
      · rcases ihr (by omega) hx with rfl | rfl | hx'
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr hx'))

private lemma PAugTree.splitLeaf_mem_nodeData {n : ℕ} (T : PAugTree n) {idx : ℕ}
    (hidx : idx < T.leafData.length) (lNew rNew x : PNodeRec n) :
    x ∈ (T.splitLeaf idx lNew rNew).nodeData → x = lNew ∨ x = rNew ∨ x ∈ T.nodeData := by
  induction T generalizing idx with
  | leaf _ _ _ _ =>
    have h0 : idx = 0 := by simp [leafData] at hidx; omega
    simp only [splitLeaf, h0, ↓reduceIte, nodeData, List.mem_cons, List.mem_append,
      List.not_mem_nil, or_false]
    rintro (h | h | h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  | node _ _ _ _ l r ihl ihr =>
    simp only [leafData, List.length_append] at hidx
    simp only [splitLeaf]
    split_ifs with hlt
    · simp only [nodeData, List.mem_cons, List.mem_append]
      rintro (rfl | hx | hx)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · rcases ihl hlt hx with rfl | rfl | hx'
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inl hx')))
      · exact Or.inr (Or.inr (Or.inr (Or.inr hx)))
    · simp only [nodeData, List.mem_cons, List.mem_append]
      rintro (rfl | hx | hx)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hx)))
      · rcases ihr (by omega) hx with rfl | rfl | hx'
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inr hx')))

private lemma PAugTree.splitLeaf_isValid {n : ℕ} (T : PAugTree n) {idx : ℕ}
    (hidx : idx < T.leafData.length) (lNew rNew : PNodeRec n) (hV : T.toPartitionTree.IsValid)
    (hdisj : Disjoint lNew.1 rNew.1) (hunion : lNew.1 ∪ rNew.1 = T.leafData[idx].1) :
    (T.splitLeaf idx lNew rNew).toPartitionTree.IsValid := by
  induction T generalizing idx with
  | leaf vs W U S =>
    have h0 : idx = 0 := by simp [leafData] at hidx; omega
    subst h0
    exact ⟨hdisj, hunion, trivial, trivial⟩
  | node vs W U S l r ihl ihr =>
    obtain ⟨hd, hu, hvl, hvr⟩ := hV
    rw [toPartitionTree_rootVerts, toPartitionTree_rootVerts] at hd hu
    simp only [splitLeaf]
    split_ifs with hlt
    · simp only [toPartitionTree, PartitionTree.isValid_node, toPartitionTree_rootVerts,
        splitLeaf_rootV]
      refine ⟨hd, hu, ihl hlt hvl ?_, hvr⟩
      simpa [leafData, List.getElem_append_left hlt] using hunion
    · simp only [toPartitionTree, PartitionTree.isValid_node, toPartitionTree_rootVerts,
        splitLeaf_rootV]
      have hidx' : idx - l.leafData.length < r.leafData.length := by
        simp only [leafData, List.length_append] at hidx; omega
      refine ⟨hd, hu, hvl, ihr hidx' hvr ?_⟩
      simpa [leafData, List.getElem_append_right (Nat.le_of_not_lt hlt)] using hunion

private lemma PAugTree.leafData_sub_nodeData {n : ℕ} (T : PAugTree n)
    {x : PNodeRec n} (hx : x ∈ T.leafData) : x ∈ T.nodeData := by
  induction T with
  | leaf _ _ _ _ => exact hx
  | node _ _ _ _ l r ihl ihr =>
    simp only [leafData, List.mem_append] at hx
    simp only [nodeData, List.mem_cons, List.mem_append]
    rcases hx with h | h
    · exact Or.inr (Or.inl (ihl h))
    · exact Or.inr (Or.inr (ihr h))

private lemma exists_finset_split_inter_card {V : Type*} [DecidableEq V]
    (Z V' : Finset V) (k : ℕ) (hk : k ≤ (V' ∩ Z).card) :
    ∃ Z₀ Z₁ : Finset V, Disjoint Z₀ Z₁ ∧ Z₀ ∪ Z₁ = Z ∧ (V' ∩ Z₀).card = k := by
  obtain ⟨Z₀, hZ₀_sub, hZ₀_card⟩ := Finset.exists_subset_card_eq hk
  refine ⟨Z₀, Z \ Z₀, Finset.disjoint_sdiff,
    Finset.union_sdiff_of_subset (hZ₀_sub.trans Finset.inter_subset_right), ?_⟩
  have hEq : V' ∩ Z₀ = Z₀ :=
    Finset.inter_eq_right.mpr (hZ₀_sub.trans Finset.inter_subset_left)
  rw [hEq, hZ₀_card]

lemma partitionTree_sum_leaves_inter {V : Type*} [Fintype V] [DecidableEq V]
    (T : PartitionTree V) (hV : T.IsValid) (V' : Finset V) :
    (T.leaves.map fun vs => (V' ∩ vs).card).sum = (V' ∩ T.rootVerts).card := by
  induction T with
  | leaf vs => simp
  | node vs l r ihl ihr =>
    obtain ⟨hd, hu, hvl, hvr⟩ := hV
    simp only [PartitionTree.leaves_node, List.map_append, List.sum_append, ihl hvl, ihr hvr]
    change (V' ∩ l.rootVerts).card + (V' ∩ r.rootVerts).card = (V' ∩ vs).card
    rw [← hu, Finset.inter_union_distrib_left,
      Finset.card_union_of_disjoint (Disjoint.mono Finset.inter_subset_right
        Finset.inter_subset_right hd)]

/-- **Planar partition tree**: for any planar graph `G` on `n` vertices, `V' ⊆ Fin n`, and
`1 ≤ p ≤ |V'|`, there exists a valid `p`-leaf `PartitionTree` whose every leaf satisfies
`|V'| / (4p) ≤ |V' ∩ V_α| ≤ 4|V'| / p` and whose every node `V_α` admits a separator `S_α` of
size `≤ 60 √n` with no edge between `V_α \ S_α` and `V \ (V_α ∪ S_α)`. -/
theorem planar_partition_tree {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsPlanarGraph G)
    (V' : Finset (Fin n)) (p : ℕ) (hp1 : 1 ≤ p) (hpp : p ≤ V'.card) :
    ∃ T : PartitionTree (Fin n),
      T.rootVerts = Finset.univ ∧
      T.IsValid ∧
      T.numLeaves = p ∧
      (∀ vs ∈ T.leaves,
        (V'.card : ℝ) / (4 * (p : ℝ)) ≤ ((V' ∩ vs).card : ℝ) ∧
        ((V' ∩ vs).card : ℝ) ≤ 4 * (V'.card : ℝ) / (p : ℝ)) ∧
      (∀ vs ∈ T.allNodes, ∃ S : Finset (Fin n),
        (S.card : ℝ) ≤ 60 * Real.sqrt n ∧
        ∀ a ∈ vs \ S, ∀ b ∈ Finset.univ \ (vs ∪ S), ¬ G.Adj a b) := by
  classical
  let PInv (T : PAugTree n) : Prop :=
    T.rootV = Finset.univ ∧
    T.toPartitionTree.IsValid ∧
    (∀ β ∈ T.leafData, ∀ γ ∈ T.leafData, (V' ∩ β.1).card ≤ 4 * (V' ∩ γ.1).card) ∧
    (∀ x ∈ T.nodeData,
      Disjoint x.2.1 x.2.2.1 ∧
      x.2.1 ∪ x.2.2.1 = x.1 ∧
      x.2.2.1 ⊆ x.2.2.2 ∧
      (x.2.2.2.card : ℝ) + 60 * Real.sqrt x.2.1.card ≤ 60 * Real.sqrt n ∧
      ∀ a ∈ x.1 \ x.2.2.2, ∀ b ∈ Finset.univ \ (x.1 ∪ x.2.2.2), ¬ G.Adj a b)
  have hex_aug : ∀ m : ℕ, 1 ≤ m → m ≤ V'.card →
      ∃ T : PAugTree n, T.leafData.length = m ∧ PInv T := by
    intro m
    induction m with
    | zero => intro h; omega
    | succ m ih =>
      intro _ hmV
      by_cases hm0 : m = 0
      · subst hm0
        refine ⟨.leaf Finset.univ Finset.univ ∅ ∅, rfl, rfl, trivial, ?_, ?_⟩
        · intro β hβ γ hγ
          simp only [PAugTree.leafData, List.mem_singleton] at hβ hγ
          subst hβ; subst hγ; omega
        · intro x hx
          simp only [PAugTree.nodeData, List.mem_singleton] at hx
          subst hx
          refine ⟨Finset.disjoint_empty_right _, Finset.union_empty _, Finset.empty_subset _,
            ?_, fun _ _ b hb => by simp at hb⟩
          simp [Fintype.card_fin]
      · have hmpos : 1 ≤ m := by omega
        obtain ⟨T, hTlen, hroot, hvalid, hbal, hnodes⟩ := ih hmpos (by omega)
        have hm_pos : 0 < T.leafData.length := by omega
        obtain ⟨iMax, _, hiMax⟩ := Finset.exists_max_image
          (Finset.univ : Finset (Fin T.leafData.length))
          (fun i => (V' ∩ T.leafData[i.val].1).card)
          ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
        let α := T.leafData[iMax.val]
        let Vα := α.1
        let Wα := α.2.1
        let Uα := α.2.2.1
        let Sα := α.2.2.2
        have hα_mem : α ∈ T.leafData := List.getElem_mem iMax.isLt
        obtain ⟨hWU_disj, hWU_union, hU_sub_S, hS_tel, hsep_α⟩ :=
          hnodes α (T.leafData_sub_nodeData hα_mem)
        have hWU_union' : Wα ∪ Uα = Vα := hWU_union
        have hVα_ge2 : 2 ≤ (V' ∩ Vα).card := by
          have hsum_eq : (T.leafData.map fun x => (V' ∩ x.1).card).sum = V'.card := by
            have := partitionTree_sum_leaves_inter T.toPartitionTree hvalid V'
            rw [T.toPartitionTree_leaves, List.map_map, T.toPartitionTree_rootVerts, hroot,
              Finset.inter_univ] at this
            exact this
          have hsum_le : V'.card ≤ T.leafData.length * (V' ∩ Vα).card := by
            rw [← hsum_eq]
            calc (T.leafData.map fun x => (V' ∩ x.1).card).sum
                ≤ (T.leafData.map fun x => (V' ∩ x.1).card).length * (V' ∩ Vα).card :=
                  List.sum_le_length_nsmul _ _ fun k hk => by
                    obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp hk
                    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hβ
                    exact hiMax ⟨j, hj⟩ (Finset.mem_univ _)
              _ = T.leafData.length * (V' ∩ Vα).card := by simp
          rw [hTlen] at hsum_le
          by_contra hlt
          have : (V' ∩ Vα).card ≤ 1 := by omega
          nlinarith
        -- Apply `planar_two_weight_separator` on the induced planar graph `G[Wα]`.
        let eW : {v : Fin n // v ∈ Wα} ≃ Fin Wα.card :=
          Fintype.equivFinOfCardEq (Fintype.card_coe _)
        let GW : SimpleGraph (Fin Wα.card) := G.comap fun x => (eW.symm x).val
        have hGW_pl : IsPlanarGraph GW :=
          isPlanarGraph_of_emb
            ⟨fun x => (eW.symm x).val, fun a b h => eW.symm.injective (Subtype.ext h)⟩
            (fun _ _ hab => hab) hG
        let V'_W : Finset (Fin Wα.card) := Finset.univ.filter fun x => (eW.symm x).val ∈ V'
        obtain ⟨A', B', C', hAB', hAC', hBC', hcov', hA'_card, hB'_card, hV'A', hV'B',
          hC'_bd, hno'⟩ := planar_two_weight_separator GW hGW_pl V'_W
        let f_img : Fin Wα.card → Fin n := fun x => (eW.symm x).val
        have hf_inj : Function.Injective f_img := fun a b h => eW.symm.injective (Subtype.ext h)
        have hdisj_img : ∀ X Y : Finset (Fin Wα.card), Disjoint X Y →
            Disjoint (X.image f_img) (Y.image f_img) := fun X Y hXY =>
          Finset.disjoint_left.mpr fun z h1 h2 => by
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h1
            obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp h2
            exact Finset.disjoint_left.mp hXY ha (hf_inj hab.symm ▸ hb)
        let A := A'.image f_img
        let B := B'.image f_img
        let C := C'.image f_img
        have hA_sub : A ⊆ Wα := fun x hx => by
          obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx; exact (eW.symm y).property
        have hB_sub : B ⊆ Wα := fun x hx => by
          obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx; exact (eW.symm y).property
        have hAB : Disjoint A B := hdisj_img A' B' hAB'
        have hAC : Disjoint A C := hdisj_img A' C' hAC'
        have hBC : Disjoint B C := hdisj_img B' C' hBC'
        have hABC_union : A ∪ B ∪ C = Wα := by
          ext x
          simp only [Finset.mem_union, A, B, C, Finset.mem_image, f_img]
          constructor
          · rintro ((⟨y, _, rfl⟩ | ⟨y, _, rfl⟩) | ⟨y, _, rfl⟩) <;> exact (eW.symm y).property
          · intro hx
            have hm : eW ⟨x, hx⟩ ∈ A' ∪ B' ∪ C' := by rw [hcov']; exact Finset.mem_univ _
            rcases Finset.mem_union.mp hm with h1 | h3
            · rcases Finset.mem_union.mp h1 with h1' | h2'
              · exact Or.inl (Or.inl ⟨_, h1', by simp⟩)
              · exact Or.inl (Or.inr ⟨_, h2', by simp⟩)
            · exact Or.inr ⟨_, h3, by simp⟩
        have hV'W_card : V'_W.card = (V' ∩ Wα).card :=
          Finset.card_bij (fun x _ => f_img x)
            (fun x hx => Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hx).2, (eW.symm x).property⟩)
            (fun _ _ _ _ h => hf_inj h)
            (fun v hv => by
              obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hv
              exact ⟨eW ⟨v, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using h1⟩,
                by simp [f_img]⟩)
        have hV'_img : ∀ U : Finset (Fin Wα.card), (V' ∩ U.image f_img).card = (V'_W ∩ U).card := by
          intro U
          symm
          refine Finset.card_bij (fun x _ => f_img x) ?_ (fun _ _ _ _ h => hf_inj h) ?_
          · intro x hx
            obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hx
            exact Finset.mem_inter.mpr
              ⟨(Finset.mem_filter.mp h1).2, Finset.mem_image_of_mem f_img h2⟩
          · intro v hv
            obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hv
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h2
            exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, hx⟩, rfl⟩
        have hV'W_le : (V' ∩ Wα).card ≤ (V' ∩ Vα).card :=
          Finset.card_le_card
            (Finset.inter_subset_inter_left (hWU_union' ▸ Finset.subset_union_left))
        have ha_le : 4 * (V' ∩ A).card ≤ 3 * (V' ∩ Vα).card := by
          have hreal : ((V' ∩ A).card : ℝ) ≤ 3 * ((V' ∩ Vα).card : ℝ) / 4 := by
            rw [hV'_img A']
            have hwle : ((V' ∩ Wα).card : ℝ) ≤ ((V' ∩ Vα).card : ℝ) := by exact_mod_cast hV'W_le
            rw [hV'W_card] at hV'A'
            linarith
          have h4 : (4 * (V' ∩ A).card : ℝ) ≤ (3 * (V' ∩ Vα).card : ℝ) := by linarith
          exact_mod_cast h4
        have hb_le : 4 * (V' ∩ B).card ≤ 3 * (V' ∩ Vα).card := by
          have hreal : ((V' ∩ B).card : ℝ) ≤ 3 * ((V' ∩ Vα).card : ℝ) / 4 := by
            rw [hV'_img B']
            have hwle : ((V' ∩ Wα).card : ℝ) ≤ ((V' ∩ Vα).card : ℝ) := by exact_mod_cast hV'W_le
            rw [hV'W_card] at hV'B'
            linarith
          have h4 : (4 * (V' ∩ B).card : ℝ) ≤ (3 * (V' ∩ Vα).card : ℝ) := by linarith
          exact_mod_cast h4
        let Z : Finset (Fin n) := Uα ∪ C
        have hdisj_AZ : Disjoint A Z :=
          Finset.disjoint_union_right.mpr ⟨Disjoint.mono_left hA_sub hWU_disj, hAC⟩
        have hdisj_BZ : Disjoint B Z :=
          Finset.disjoint_union_right.mpr ⟨Disjoint.mono_left hB_sub hWU_disj, hBC⟩
        have hABZ_union : A ∪ B ∪ Z = Vα := by
          rw [← hWU_union', ← hABC_union]
          ext x
          simp only [Z, Finset.mem_union]
          constructor
          · rintro ((h | h) | (h | h))
            · exact Or.inl (Or.inl (Or.inl h))
            · exact Or.inl (Or.inl (Or.inr h))
            · exact Or.inr h
            · exact Or.inl (Or.inr h)
          · rintro (((h | h) | h) | h)
            · exact Or.inl (Or.inl h)
            · exact Or.inl (Or.inr h)
            · exact Or.inr (Or.inr h)
            · exact Or.inr (Or.inl h)
        have hcard_ABZ : (V' ∩ A).card + (V' ∩ B).card + (V' ∩ Z).card = (V' ∩ Vα).card := by
          have h1 : V' ∩ Vα = (V' ∩ (A ∪ B)) ∪ (V' ∩ Z) := by
            rw [← hABZ_union, Finset.inter_union_distrib_left]
          have h2 : V' ∩ (A ∪ B) = (V' ∩ A) ∪ (V' ∩ B) := Finset.inter_union_distrib_left _ _ _
          rw [h1, Finset.card_union_of_disjoint (Disjoint.mono Finset.inter_subset_right
            Finset.inter_subset_right (Finset.disjoint_union_left.mpr ⟨hdisj_AZ, hdisj_BZ⟩)),
            h2, Finset.card_union_of_disjoint
              (Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hAB)]
        let t := 3 * (V' ∩ Vα).card / 4
        let k0 := min (V' ∩ Z).card (t - (V' ∩ A).card)
        obtain ⟨U₀, U₁, hU01_disj, hU01_union, hU0_card⟩ :=
          exists_finset_split_inter_card Z V' k0 (min_le_left _ _)
        have hU1_card : (V' ∩ U₁).card = (V' ∩ Z).card - k0 := by
          have : (V' ∩ U₀).card + (V' ∩ U₁).card = (V' ∩ Z).card := by
            rw [← Finset.card_union_of_disjoint (Disjoint.mono Finset.inter_subset_right
              Finset.inter_subset_right hU01_disj), ← Finset.inter_union_distrib_left, hU01_union]
          omega
        let V₀ := A ∪ U₀
        let V₁ := B ∪ U₁
        let S_new := Sα ∪ C
        have hV0_card : (V' ∩ V₀).card = (V' ∩ A).card + k0 := by
          have hd : Disjoint A U₀ :=
            Disjoint.mono_right (hU01_union ▸ Finset.subset_union_left) hdisj_AZ
          rw [Finset.inter_union_distrib_left,
            Finset.card_union_of_disjoint (Disjoint.mono Finset.inter_subset_right
              Finset.inter_subset_right hd), hU0_card]
        have hV1_card : (V' ∩ V₁).card = (V' ∩ B).card + ((V' ∩ Z).card - k0) := by
          have hd : Disjoint B U₁ :=
            Disjoint.mono_right (hU01_union ▸ Finset.subset_union_right) hdisj_BZ
          rw [Finset.inter_union_distrib_left,
            Finset.card_union_of_disjoint (Disjoint.mono Finset.inter_subset_right
              Finset.inter_subset_right hd), hU1_card]
        have hV0_le : 4 * (V' ∩ V₀).card ≤ 3 * (V' ∩ Vα).card := by omega
        have hV1_le : 4 * (V' ∩ V₁).card ≤ 3 * (V' ∩ Vα).card := by omega
        have hV0_ge : (V' ∩ Vα).card ≤ 4 * (V' ∩ V₀).card := by omega
        have hV1_ge : (V' ∩ Vα).card ≤ 4 * (V' ∩ V₁).card := by omega
        have hV01_disj : Disjoint V₀ V₁ := by
          refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨hAB, ?_⟩,
            Finset.disjoint_union_right.mpr ⟨?_, hU01_disj⟩⟩
          · exact Disjoint.mono_right (hU01_union ▸ Finset.subset_union_right) hdisj_AZ
          · exact (Disjoint.mono_right (hU01_union ▸ Finset.subset_union_left) hdisj_BZ).symm
        have hV01_union : V₀ ∪ V₁ = Vα := by
          rw [← hABZ_union, ← hU01_union]
          ext x
          simp only [V₀, V₁, Finset.mem_union]
          constructor
          · rintro ((h | h) | (h | h))
            · exact Or.inl (Or.inl h)
            · exact Or.inr (Or.inl h)
            · exact Or.inl (Or.inr h)
            · exact Or.inr (Or.inr h)
          · rintro ((h | h) | (h | h))
            · exact Or.inl (Or.inl h)
            · exact Or.inr (Or.inl h)
            · exact Or.inl (Or.inr h)
            · exact Or.inr (Or.inr h)
        have hC_bd : (C.card : ℝ) ≤
            2 * Real.sqrt 2 * (1 + Real.sqrt (2 / 3)) * Real.sqrt Wα.card := by
          have hc_le : (C.card : ℝ) ≤ (C'.card : ℝ) := by exact_mod_cast Finset.card_image_le
          exact hc_le.trans hC'_bd
        have hA_card : (A.card : ℝ) ≤ 5 * (Wα.card : ℝ) / 6 := by
          have : (A.card : ℝ) ≤ (A'.card : ℝ) := by exact_mod_cast Finset.card_image_le
          exact this.trans hA'_card
        have hB_card : (B.card : ℝ) ≤ 5 * (Wα.card : ℝ) / 6 := by
          have : (B.card : ℝ) ≤ (B'.card : ℝ) := by exact_mod_cast Finset.card_image_le
          exact this.trans hB'_card
        have htel_step : ∀ P : Finset (Fin n), (P.card : ℝ) ≤ 5 * (Wα.card : ℝ) / 6 →
            (S_new.card : ℝ) + 60 * Real.sqrt P.card ≤ 60 * Real.sqrt n := by
          intro P hP
          have hSun : (S_new.card : ℝ) ≤ (Sα.card : ℝ) + (C.card : ℝ) := by
            exact_mod_cast Finset.card_union_le Sα C
          have hsqP : Real.sqrt P.card ≤ Real.sqrt (5 / 6) * Real.sqrt Wα.card := by
            calc Real.sqrt P.card ≤ Real.sqrt (5 * (Wα.card : ℝ) / 6) := Real.sqrt_le_sqrt hP
              _ = Real.sqrt ((5 / 6 : ℝ) * (Wα.card : ℝ)) := by ring_nf
              _ = Real.sqrt (5 / 6) * Real.sqrt Wα.card := Real.sqrt_mul (by norm_num) _
          have hconst := planar_telescope_const
          have hsqW_nn : 0 ≤ Real.sqrt Wα.card := Real.sqrt_nonneg _
          have hmul : (2 * Real.sqrt 2 * (1 + Real.sqrt (2 / 3)) + 60 * Real.sqrt (5 / 6)) *
              Real.sqrt Wα.card ≤ 60 * Real.sqrt Wα.card := by nlinarith
          have htel' : (Sα.card : ℝ) + 60 * Real.sqrt Wα.card ≤ 60 * Real.sqrt n := hS_tel
          nlinarith
        have hno_AB : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := by
          intro a ha b hb hab
          obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
          obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
          exact hno' a' ha' b' hb' hab
        have hno_BA : ∀ a ∈ B, ∀ b ∈ A, ¬ G.Adj a b :=
          fun a ha b hb hab => hno_AB b hb a ha hab.symm
        have hsep_child : ∀ (P Q : Finset (Fin n)), P ⊆ Wα →
            (∀ a ∈ P, ∀ b ∈ Q, ¬ G.Adj a b) → ∀ U_c : Finset (Fin n), U_c ⊆ Z →
            Wα \ (P ∪ C) ⊆ Q →
            ∀ a ∈ (P ∪ U_c) \ S_new, ∀ b ∈ Finset.univ \ ((P ∪ U_c) ∪ S_new), ¬ G.Adj a b := by
          intro P Q hP_sub hno U_c hUc_sub hQ_eq a ha b hb hab
          obtain ⟨haPU, haS⟩ := Finset.mem_sdiff.mp ha
          obtain ⟨_, hbS⟩ := Finset.mem_sdiff.mp hb
          have haSα : a ∉ Sα := fun h => haS (Finset.mem_union_left _ h)
          have haC : a ∉ C := fun h => haS (Finset.mem_union_right _ h)
          have hbPU : b ∉ P ∪ U_c := fun h => hbS (Finset.mem_union_left _ h)
          have hbSα : b ∉ Sα := fun h => hbS (Finset.mem_union_right _ (Finset.mem_union_left _ h))
          have hbC : b ∉ C := fun h => hbS (Finset.mem_union_right _ (Finset.mem_union_right _ h))
          have haP : a ∈ P := by
            rcases Finset.mem_union.mp haPU with hP | hU
            · exact hP
            · rcases Finset.mem_union.mp (hUc_sub hU) with hUα | hC'
              · exact absurd (hU_sub_S hUα) haSα
              · exact absurd hC' haC
          have ha_in_Vα : a ∈ Vα := hWU_union' ▸ Finset.mem_union_left _ (hP_sub haP)
          by_cases hbVα : b ∈ Vα
          · have hbWα : b ∈ Wα := by
              rw [← hWU_union'] at hbVα
              rcases Finset.mem_union.mp hbVα with hW | hU
              · exact hW
              · exact absurd (hU_sub_S hU) hbSα
            have hbP : b ∉ P := fun h => hbPU (Finset.mem_union_left _ h)
            have hbQ : b ∈ Q := hQ_eq (Finset.mem_sdiff.mpr ⟨hbWα,
              fun h => (Finset.mem_union.mp h).elim hbP hbC⟩)
            exact hno a haP b hbQ hab
          · exact hsep_α a (Finset.mem_sdiff.mpr ⟨ha_in_Vα, haSα⟩)
              b (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
                fun h => (Finset.mem_union.mp h).elim hbVα hbSα⟩) hab
        let lNew : PNodeRec n := (V₀, A, U₀, S_new)
        let rNew : PNodeRec n := (V₁, B, U₁, S_new)
        let T' := T.splitLeaf iMax.val lNew rNew
        refine ⟨T', by rw [PAugTree.splitLeaf_leafData_length T iMax.isLt, hTlen],
          by rw [PAugTree.splitLeaf_rootV]; exact hroot,
          T.splitLeaf_isValid iMax.isLt lNew rNew hvalid hV01_disj hV01_union, ?_, ?_⟩
        · intro β hβ γ hγ
          have hβ_le : (V' ∩ β.1).card ≤ (V' ∩ Vα).card := by
            rcases T.splitLeaf_mem_leafData iMax.isLt lNew rNew β hβ with rfl | rfl | hβ'
            · change (V' ∩ V₀).card ≤ (V' ∩ Vα).card; omega
            · change (V' ∩ V₁).card ≤ (V' ∩ Vα).card; omega
            · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hβ'
              exact hiMax ⟨j, hj⟩ (Finset.mem_univ _)
          rcases T.splitLeaf_mem_leafData iMax.isLt lNew rNew γ hγ with rfl | rfl | hγ'
          · exact hβ_le.trans hV0_ge
          · exact hβ_le.trans hV1_ge
          · exact hβ_le.trans (hbal α hα_mem γ hγ')
        · intro x hx
          rcases T.splitLeaf_mem_nodeData iMax.isLt lNew rNew x hx with rfl | rfl | hx'
          · refine ⟨Disjoint.mono_right (hU01_union ▸ Finset.subset_union_left) hdisj_AZ, rfl,
              ?_, htel_step A hA_card,
              hsep_child A B hA_sub hno_AB U₀ (hU01_union ▸ Finset.subset_union_left) (by
                intro z hz
                obtain ⟨hzW, hzAC⟩ := Finset.mem_sdiff.mp hz
                rw [← hABC_union] at hzW
                rcases Finset.mem_union.mp hzW with hAB' | hC'
                · rcases Finset.mem_union.mp hAB' with hA' | hB'
                  · exact absurd (Finset.mem_union_left _ hA') hzAC
                  · exact hB'
                · exact absurd (Finset.mem_union_right _ hC') hzAC)⟩
            intro z hz
            rcases Finset.mem_union.mp ((hU01_union ▸ Finset.subset_union_left) hz) with hU | hC'
            · exact Finset.mem_union_left _ (hU_sub_S hU)
            · exact Finset.mem_union_right _ hC'
          · refine ⟨Disjoint.mono_right (hU01_union ▸ Finset.subset_union_right) hdisj_BZ, rfl,
              ?_, htel_step B hB_card,
              hsep_child B A hB_sub hno_BA U₁ (hU01_union ▸ Finset.subset_union_right) (by
                intro z hz
                obtain ⟨hzW, hzBC⟩ := Finset.mem_sdiff.mp hz
                rw [← hABC_union] at hzW
                rcases Finset.mem_union.mp hzW with hAB' | hC'
                · rcases Finset.mem_union.mp hAB' with hA' | hB'
                  · exact hA'
                  · exact absurd (Finset.mem_union_left _ hB') hzBC
                · exact absurd (Finset.mem_union_right _ hC') hzBC)⟩
            intro z hz
            rcases Finset.mem_union.mp ((hU01_union ▸ Finset.subset_union_right) hz) with hU | hC'
            · exact Finset.mem_union_left _ (hU_sub_S hU)
            · exact Finset.mem_union_right _ hC'
          · exact hnodes x hx'
  obtain ⟨T, hTlen, hroot, hvalid, hbal, hnodes⟩ := hex_aug p hp1 hpp
  refine ⟨T.toPartitionTree, by rw [T.toPartitionTree_rootVerts, hroot], hvalid,
    by rw [← PartitionTree.leaves_length, T.toPartitionTree_leaves, List.length_map, hTlen],
    ?_, ?_⟩
  · intro vs hvs
    rw [T.toPartitionTree_leaves, List.mem_map] at hvs
    obtain ⟨β, hβ, rfl⟩ := hvs
    have hsum_eq : (T.leafData.map fun x => (V' ∩ x.1).card).sum = V'.card := by
      have := partitionTree_sum_leaves_inter T.toPartitionTree hvalid V'
      rw [T.toPartitionTree_leaves, List.map_map, T.toPartitionTree_rootVerts, hroot,
        Finset.inter_univ] at this
      exact this
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlo_nat : V'.card ≤ 4 * p * (V' ∩ β.1).card := by
      rw [← hsum_eq, ← hTlen]
      calc (T.leafData.map fun x => (V' ∩ x.1).card).sum
          ≤ (T.leafData.map fun x => (V' ∩ x.1).card).length * (4 * (V' ∩ β.1).card) :=
            List.sum_le_length_nsmul _ _ fun k hk => by
              obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hk
              exact hbal γ hγ β hβ
        _ = 4 * T.leafData.length * (V' ∩ β.1).card := by simp; ring
    have hhi_nat : p * (V' ∩ β.1).card ≤ 4 * V'.card := by
      rw [← hsum_eq, ← hTlen]
      have hsum4 : T.leafData.length * (V' ∩ β.1).card ≤
          (T.leafData.map fun x => 4 * (V' ∩ x.1).card).sum := by
        have : ∀ l : List (PNodeRec n),
            (∀ x ∈ l, (V' ∩ β.1).card ≤ 4 * (V' ∩ x.1).card) →
            l.length * (V' ∩ β.1).card ≤ (l.map fun x => 4 * (V' ∩ x.1).card).sum := by
          intro l
          induction l with
          | nil => intro _; simp
          | cons a tl ih =>
            intro hall
            have ha := hall a List.mem_cons_self
            have htl := ih fun x hx => hall x (List.mem_cons_of_mem _ hx)
            simp only [List.length_cons, List.map_cons, List.sum_cons]
            nlinarith
        exact this T.leafData fun x hx => hbal β hβ x hx
      have hpull : (T.leafData.map fun x => 4 * (V' ∩ x.1).card).sum =
          4 * (T.leafData.map fun x => (V' ∩ x.1).card).sum := by
        induction T.leafData with
        | nil => simp
        | cons a tl ih => simp [ih, mul_add]
      omega
    constructor
    · rw [div_le_iff₀ (by positivity)]
      have : (V'.card : ℝ) ≤ (4 * p * (V' ∩ β.1).card : ℝ) := by exact_mod_cast hlo_nat
      linarith
    · rw [le_div_iff₀ hp_pos]
      have : (p * (V' ∩ β.1).card : ℝ) ≤ (4 * V'.card : ℝ) := by exact_mod_cast hhi_nat
      linarith
  · intro vs hvs
    rw [T.toPartitionTree_allNodes, List.mem_map] at hvs
    obtain ⟨x, hx, rfl⟩ := hvs
    obtain ⟨_, _, _, htel, hsep⟩ := hnodes x hx
    have hsq_nn : 0 ≤ 60 * Real.sqrt x.2.1.card := by positivity
    exact ⟨x.2.2.2, by linarith, hsep⟩

/-- **Savage's Multi-Part Planar Partition Theorem** (`Theorem partitionthm3`,
`prelims.tex:176-186`): partitions `Fin n` into `p` pairwise disjoint sets `V_1, ..., V_p` with
`|V'| / (4p) ≤ |V' ∩ V_i| ≤ 4|V'| / p` and separators `S_i` of size `≤ 60 √n` with no edge joining
`V_i \ S_i` and `V \ (V_i ∪ S_i)`. -/
theorem savage_partition {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsPlanarGraph G)
    (V' : Finset (Fin n)) (p : ℕ) (hp1 : 1 ≤ p) (hpp : p ≤ V'.card) :
    ∃ (part sep : Fin p → Finset (Fin n)),
      (∀ i j : Fin p, i ≠ j → Disjoint (part i) (part j)) ∧
      Finset.univ.biUnion part = Finset.univ ∧
      (∀ i : Fin p,
        (V'.card : ℝ) / (4 * (p : ℝ)) ≤ ((V' ∩ part i).card : ℝ) ∧
        ((V' ∩ part i).card : ℝ) ≤ 4 * (V'.card : ℝ) / (p : ℝ)) ∧
      (∀ i : Fin p,
        ((sep i).card : ℝ) ≤ 60 * Real.sqrt n ∧
        ∀ a ∈ part i \ sep i, ∀ b ∈ Finset.univ \ (part i ∪ sep i), ¬ G.Adj a b) := by
  classical
  obtain ⟨T, hroot, hvalid, hnum, hleaves, hnodes⟩ := planar_partition_tree G hG V' p hp1 hpp
  have hlen : T.leaves.length = p := (PartitionTree.leaves_length T).trans hnum
  have hleaves_part : ∀ U : PartitionTree (Fin n), U.IsValid →
      (∀ i j : Fin U.leaves.length, i ≠ j → Disjoint U.leaves[i.val] U.leaves[j.val]) ∧
      Finset.univ.biUnion (fun i : Fin U.leaves.length => U.leaves[i.val]) = U.rootVerts := by
    intro U
    induction U with
    | leaf vs =>
      intro _
      refine ⟨fun i j hij => absurd (Fin.ext (by
        have hi := i.isLt; have hj := j.isLt
        simp only [PartitionTree.leaves_leaf, List.length_singleton] at hi hj; omega)) hij, ?_⟩
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, PartitionTree.rootVerts_leaf]
      constructor
      · rintro ⟨i, hi⟩
        have hi0 : i.val = 0 := by
          have := i.isLt
          simp only [PartitionTree.leaves_leaf, List.length_singleton] at this; omega
        simpa [hi0] using hi
      · intro hx
        exact ⟨⟨0, by simp⟩, by simpa using hx⟩
    | node vs l r ihl ihr =>
      rintro ⟨hd, hu, hvl, hvr⟩
      obtain ⟨hdisjl, hcovl⟩ := ihl hvl
      obtain ⟨hdisjr, hcovr⟩ := ihr hvr
      have hsub_l : ∀ i : Fin l.leaves.length, l.leaves[i.val] ⊆ l.rootVerts := fun i x hx => by
        rw [← hcovl]; exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩
      have hsub_r : ∀ i : Fin r.leaves.length, r.leaves[i.val] ⊆ r.rootVerts := fun i x hx => by
        rw [← hcovr]; exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩
      constructor
      · intro i j hij
        simp only [PartitionTree.leaves_node] at i j ⊢
        have hi_lt : i.val < l.leaves.length + r.leaves.length := List.length_append ▸ i.isLt
        have hj_lt : j.val < l.leaves.length + r.leaves.length := List.length_append ▸ j.isLt
        by_cases hi : i.val < l.leaves.length <;> by_cases hj : j.val < l.leaves.length
        · rw [List.getElem_append_left hi, List.getElem_append_left hj]
          exact hdisjl ⟨i.val, hi⟩ ⟨j.val, hj⟩ fun h =>
            hij (Fin.ext (by simpa using congrArg Fin.val h))
        · rw [List.getElem_append_left hi, List.getElem_append_right (Nat.le_of_not_lt hj)]
          exact Disjoint.mono (hsub_l ⟨i.val, hi⟩)
            (hsub_r ⟨j.val - l.leaves.length, by omega⟩) hd
        · rw [List.getElem_append_right (Nat.le_of_not_lt hi), List.getElem_append_left hj]
          exact (Disjoint.mono (hsub_l ⟨j.val, hj⟩)
            (hsub_r ⟨i.val - l.leaves.length, by omega⟩) hd).symm
        · rw [List.getElem_append_right (Nat.le_of_not_lt hi),
            List.getElem_append_right (Nat.le_of_not_lt hj)]
          exact hdisjr ⟨i.val - l.leaves.length, by omega⟩ ⟨j.val - l.leaves.length, by omega⟩
            fun h => hij (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      · change (Finset.univ.biUnion fun i : Fin (l.leaves ++ r.leaves).length =>
            (l.leaves ++ r.leaves)[i.val]) = vs
        rw [← hu, ← hcovl, ← hcovr]
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · rintro ⟨i, hi⟩
          have hi_lt : i.val < l.leaves.length + r.leaves.length := List.length_append ▸ i.isLt
          by_cases hlt : i.val < l.leaves.length
          · rw [List.getElem_append_left hlt] at hi
            exact Or.inl ⟨⟨i.val, hlt⟩, hi⟩
          · rw [List.getElem_append_right (Nat.le_of_not_lt hlt)] at hi
            exact Or.inr ⟨⟨i.val - l.leaves.length, by omega⟩, hi⟩
        · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
          · refine ⟨⟨i.val, by rw [List.length_append]; omega⟩, ?_⟩
            rw [List.getElem_append_left i.isLt]
            exact hi
          · refine ⟨⟨l.leaves.length + j.val, by rw [List.length_append]; omega⟩, ?_⟩
            rw [List.getElem_append_right (Nat.le_add_right _ _)]
            simpa [Nat.add_sub_cancel_left] using hj
  have hleaves_sub_nodes : ∀ (U : PartitionTree (Fin n)) (vs : Finset (Fin n)),
      vs ∈ U.leaves → vs ∈ U.allNodes := by
    intro U vs
    induction U with
    | leaf _ => exact id
    | node _ l r ihl ihr =>
      intro h
      simp only [PartitionTree.leaves_node, List.mem_append] at h
      simp only [PartitionTree.allNodes_node, List.mem_cons, List.mem_append]
      exact h.elim (fun h1 => Or.inr (Or.inl (ihl h1))) (fun h2 => Or.inr (Or.inr (ihr h2)))
  obtain ⟨hdisj, hcov⟩ := hleaves_part T hvalid
  let part (i : Fin p) : Finset (Fin n) := T.leaves[i.val]'(hlen.symm ▸ i.isLt)
  have hex_sep : ∀ i : Fin p, ∃ S : Finset (Fin n),
      (S.card : ℝ) ≤ 60 * Real.sqrt n ∧
      ∀ a ∈ part i \ S, ∀ b ∈ Finset.univ \ (part i ∪ S), ¬ G.Adj a b := fun i =>
    hnodes (part i) (hleaves_sub_nodes T _ (List.getElem_mem _))
  choose sep hsep_card hsep_adj using hex_sep
  refine ⟨part, sep, ?_, ?_, ?_, fun i => ⟨hsep_card i, hsep_adj i⟩⟩
  · intro i j hij
    exact hdisj ⟨i.val, hlen.symm ▸ i.isLt⟩ ⟨j.val, hlen.symm ▸ j.isLt⟩
      (fun h => hij (Fin.ext (by simpa using congrArg Fin.val h)))
  · rw [← hroot, ← hcov]
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, part]
    constructor
    · rintro ⟨i, hi⟩; exact ⟨⟨i.val, hlen.symm ▸ i.isLt⟩, hi⟩
    · rintro ⟨i, hi⟩; exact ⟨⟨i.val, hlen ▸ i.isLt⟩, hi⟩
  · intro i; exact hleaves (part i) (List.getElem_mem _)


end Papers.arxiv_2509_11322
