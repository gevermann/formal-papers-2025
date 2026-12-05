module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruv Mubayi, Nicholas Spanier,
   "$K_4^-$-free triple systems without large stars in the complement", arXiv:2504.06076 (v1),
   https://arxiv.org/abs/2504.06076v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_06076.StepQPlus

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Repaired Section 7.7.1 Concentration Bounds for $X_1$

This module formalizes, in Lean with standard axioms, the Section 7.7.1 deterministic heavy-pair
gap bound and exponential one-step concentration bound for
$X_1 = |O_i(A, B, x) \setminus (C_{i+1}^1 \cup Y_{i+1})|$ in Dhruv Mubayi and Nicholas Spanier,
*"$K_4^-$-free triple systems without large stars in the complement"* (`arXiv:2504.06076v1`).

## Main declarations

- **Deterministic heavy-pair gap bound**: `xLight_sub_x1Count_le_of_eventN`.
- **Exponential $X_1$ concentration on $\mathcal{N}_{i+1}$**:
  `stepCoin_not_x1_bounds_inter_eventN_le`,
  `stepCoin_not_x1_bounds_inter_eventN_le_of_stepGoodState`.
- **Combined polynomial one-step corollary**: `stepCoin_not_x1_bounds_and_eventN_le`.

## Source correspondence

- Section 7.6, Lemma 12 (`\label{Q event lemma}`, `main.tex` lines 1151–1160) & Section 7.7.1
  (`main.tex` lines 1209–1231): `xLight_sub_x1Count_le_of_eventN`,
  `stepCoin_not_x1_bounds_inter_eventN_le`.

## Formalization Notes

- In `arXiv:2504.06076v1`, Section 7.7.1 (`main.tex` lines 1218–1230) conditions on
  $\mathcal{N}_i^+$ (`main.tex` line 515), which fails at step `1` with probability tending to `1`
  (`tendsto_prob_eventNPlusOrig_step_one_zero` in `Process.lean`). Using the heavy-pair filtration
  from `LightClosure.lean`, `xLight` concentrates exponentially around its mean (`StepQPlus.lean`),
  while on $\mathcal{N}_{i+1}$ the omitted heavy-pair difference `xLight - x1Count` is bounded
  deterministically by `55 σ q_i^2 √N n + 8 σ^4 q_i^2 n^2` (`xLight_sub_x1Count_le_of_eventN`),
  yielding an `O(exp(-c n log^3 N))` tail on $\mathcal{N}_{i+1}$
  (`stepCoin_not_x1_bounds_inter_eventN_le`) that survives the $N^{2n+1}$ union bound in
  Section 7.6.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2504_06076

/-! ### Section 7.7.1: Repaired `X_1` Concentration Bound -/

section X1Step

private theorem log_ge_of_ceil_exp {C : ℝ} {N : ℕ} (h : Nat.ceil (Real.exp C) ≤ N) :
    C ≤ Real.log (N : ℝ) := by
  simpa using Real.log_le_log (Real.exp_pos C) ((Nat.le_ceil _).trans (by exact_mod_cast h))

private noncomputable def omittedLinks (N i : ℕ) (st : NibbleState N) (A B : Finset (Fin N))
    (x : Fin N) (n : ℕ) (z : StepCoin st) : Finset (Finset (Fin N)) :=
  (linkEdgesBetween st.openEdges A B x).filter
    (fun f ↦ f ∈ closedOne st.picked st.openEdges (gammaFromCoin st z) ∧
      f ∉ closedOneLight N i st A B x n (gammaFromCoin st z))

private noncomputable def omittedType1 (N i : ℕ) (st : NibbleState N) (A B : Finset (Fin N))
    (x : Fin N) (n : ℕ) (z : StepCoin st) : Finset (Finset (Fin N)) :=
  ((heavyPairsPicked N i st A B n).filter (fun P ↦ x ∈ P)).biUnion fun P ↦
    linkEdgesBetween st.openEdges
        ((pairSetNeighbors st.picked P ∩ (A ∪ B)) ∩ A)
        (((P.erase x).biUnion fun w ↦ pairNeighbors (gammaFromCoin st z) x w) ∩ B) x ∪
      linkEdgesBetween st.openEdges
        (((P.erase x).biUnion fun w ↦ pairNeighbors (gammaFromCoin st z) x w) ∩ A)
        ((pairSetNeighbors st.picked P ∩ (A ∪ B)) ∩ B) x

private noncomputable def omittedType2 (N i : ℕ) (st : NibbleState N) (A B : Finset (Fin N))
    (x : Fin N) (n : ℕ) : Finset (Finset (Fin N)) :=
  (heavyPairsPicked N i st A B n).biUnion fun P ↦
    (pairSetNeighbors st.picked P ∩ (A ∪ B)).biUnion fun u ↦
      P.biUnion fun v ↦ ({({x, u, v} : Finset (Fin N))} : Finset (Finset (Fin N)))

private theorem omittedLinks_subset {N i n : ℕ} {st : NibbleState N} (hst : IsValidState N st)
    {A B : Finset (Fin N)} {x : Fin N} {z : StepCoin st} :
    omittedLinks N i st A B x n z ⊆
      omittedType1 N i st A B x n z ∪ omittedType2 N i st A B x n := by
  intro f hf
  rw [omittedLinks] at hf
  rcases mem_filter.mp hf with ⟨hf_link, hfC1, hf_notL⟩
  rcases mem_linkEdgesBetween_iff.mp hf_link with ⟨hfO, hf3, a, haA, b, hbB, rfl⟩
  rcases (mem_closedOne_iff.mp hfC1).2 with ⟨e, he⟩
  rcases mem_inter.mp he with ⟨he_sHat, heG⟩
  rcases mem_sHat_iff.mp he_sHat with ⟨_, g, hgP, htr⟩
  have hcond_fail : ¬ (x ∈ e → g ∩ e ∉ heavyPairsPicked N i st A B n) := fun hc ↦
    hf_notL (mem_closedOneLight_iff.mpr ⟨hfO, e, mem_inter.mpr ⟨
      mem_sHatLight_iff.mpr ⟨he_sHat, g, hgP, htr, hc⟩, heG⟩⟩)
  push Not at hcond_fail
  rcases hcond_fail with ⟨hxe, hP_heavy⟩
  obtain ⟨w, hw_not, hun_eq, hwe, hwg, hge_card⟩ :=
    k4Minus_fourth_vertex_of_tripleEdge hf3 htr
  have hg3 : #g = 3 := mem_allTriples_iff.mp (hst.picked_subset hgP)
  have he3 : #e = 3 := (isK4MinusTriple_iff.mp htr).2.1
  obtain ⟨u, hu⟩ := (card_eq_one (s := g \ (g ∩ e))).mp
    (by rw [card_sdiff_of_subset inter_subset_left, hg3, hge_card])
  rcases mem_sdiff.mp (hu ▸ mem_singleton_self u) with ⟨hug, hu_not_P⟩
  have hu_not_e : u ∉ e := fun hue ↦ hu_not_P (mem_inter.mpr ⟨hug, hue⟩)
  have hins_uP : insert u (g ∩ e) = g := by
    refine eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hug, inter_subset_left⟩) ?_
    rw [card_insert_of_notMem hu_not_P, hge_card, hg3]
  have hu_in_un : u ∈ ({x, a, b} : Finset (Fin N)) ∪ e ∪ g := subset_union_right hug
  rw [hun_eq] at hu_in_un
  have hu_in_ab : u ∈ A ∪ B := by
    simp only [mem_insert, mem_singleton] at hu_in_un
    rcases hu_in_un with rfl | rfl | rfl | rfl
    · exact absurd hxe hu_not_e
    · exact mem_union_left B haA
    · exact mem_union_right A hbB
    · exact absurd hwe hu_not_e
  have hu_mem : u ∈ pairSetNeighbors st.picked (g ∩ e) ∩ (A ∪ B) :=
    mem_inter.mpr ⟨mem_pairSetNeighbors_iff.mpr ⟨hu_not_P, hins_uP.symm ▸ hgP⟩, hu_in_ab⟩
  have he_sub4 : e ⊆ {x, a, b, w} := fun t ht ↦
    hun_eq ▸ subset_union_left (subset_union_right ht)
  have ha_or_b : (u = a ∧ e = {x, b, w}) ∨ (u = b ∧ e = {x, a, w}) := by
    have hu_ab : u = a ∨ u = b := by
      simp only [mem_insert, mem_singleton] at hu_in_un
      rcases hu_in_un with rfl | rfl | rfl | rfl
      · exact absurd hxe hu_not_e
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hwe hu_not_e
    rcases hu_ab with rfl | rfl
    · left; refine ⟨rfl, ?_⟩
      have he_sub3 : e ⊆ ({x, b, w} : Finset (Fin N)) := fun t ht ↦ by
        have ht4 := he_sub4 ht
        simp only [mem_insert, mem_singleton] at ht4 ⊢
        rcases ht4 with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd ht hu_not_e
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      have hxb : x ≠ b := (card_tripleEdge_eq_three_iff.mp hf3).2.1
      have hxw : x ≠ w := fun h ↦ hw_not (by simp [h])
      have hbw : b ≠ w := fun h ↦ hw_not (by simp [h])
      have h3 : #({x, b, w} : Finset (Fin N)) = 3 := by
        rw [← tripleEdge_def, card_tripleEdge_eq_three_iff]; exact ⟨hxb, hxw, hbw⟩
      exact eq_of_subset_of_card_le he_sub3 (by rw [h3, he3])
    · right; refine ⟨rfl, ?_⟩
      have he_sub3 : e ⊆ ({x, a, w} : Finset (Fin N)) := fun t ht ↦ by
        have ht4 := he_sub4 ht
        simp only [mem_insert, mem_singleton] at ht4 ⊢
        rcases ht4 with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact absurd ht hu_not_e
        · exact Or.inr (Or.inr rfl)
      have hxa : x ≠ a := (card_tripleEdge_eq_three_iff.mp hf3).1
      have hxw : x ≠ w := fun h ↦ hw_not (by simp [h])
      have haw : a ≠ w := fun h ↦ hw_not (by simp [h])
      have h3 : #({x, a, w} : Finset (Fin N)) = 3 := by
        rw [← tripleEdge_def, card_tripleEdge_eq_three_iff]; exact ⟨hxa, hxw, haw⟩
      exact eq_of_subset_of_card_le he_sub3 (by rw [h3, he3])
  rcases ha_or_b with ⟨rfl, he_eq⟩ | ⟨rfl, he_eq⟩
  · by_cases hbP : b ∈ g ∩ e
    · refine mem_union_right _ ?_
      rw [omittedType2]
      exact mem_biUnion.mpr ⟨g ∩ e, hP_heavy, mem_biUnion.mpr ⟨u, hu_mem,
        mem_biUnion.mpr ⟨b, hbP, mem_singleton_self _⟩⟩⟩
    · have hxw : x ≠ w := fun h ↦ hw_not (by simp [h])
      have hxb : x ≠ b := (card_tripleEdge_eq_three_iff.mp hf3).2.1
      have hwb : w ≠ b := fun h ↦ hw_not (by simp [h])
      have hwP : w ∈ g ∩ e := mem_inter.mpr ⟨hwg, hwe⟩
      have hxP : x ∈ g ∩ e := by
        by_contra hx_not_P
        have hP_sub : g ∩ e ⊆ ({w} : Finset (Fin N)) := fun t ht ↦ by
          have hte : t ∈ e := (mem_inter.mp ht).2
          rw [he_eq] at hte
          simp only [mem_insert, mem_singleton] at hte
          rcases hte with rfl | rfl | rfl
          · exact absurd ht hx_not_P
          · exact absurd ht hbP
          · exact mem_singleton_self _
        have hc := (card_le_card hP_sub).trans_eq (card_singleton w)
        exact absurd (hge_card ▸ hc) (by decide)
      have hwP' : w ∈ (g ∩ e).erase x := mem_erase.mpr ⟨hxw.symm, hwP⟩
      have he_eq' : ({x, w, b} : Finset (Fin N)) = e := by
        rw [he_eq, Finset.pair_comm w b]
      have hb_pn : b ∈ pairNeighbors (gammaFromCoin st z) x w :=
        mem_pairNeighbors_iff.mpr ⟨hxw, hxb.symm, hwb.symm, he_eq'.symm ▸ heG⟩
      refine mem_union_left _ ?_
      rw [omittedType1]
      refine mem_biUnion.mpr ⟨g ∩ e, mem_filter.mpr ⟨hP_heavy, hxP⟩, mem_union_left _ ?_⟩
      exact mem_linkEdgesBetween_iff.mpr ⟨hfO, hf3, u, mem_inter.mpr ⟨hu_mem, haA⟩,
        b, mem_inter.mpr ⟨mem_biUnion.mpr ⟨w, hwP', hb_pn⟩, hbB⟩, rfl⟩
  · by_cases haP : a ∈ g ∩ e
    · refine mem_union_right _ ?_
      rw [omittedType2]
      refine mem_biUnion.mpr ⟨g ∩ e, hP_heavy, mem_biUnion.mpr ⟨u, hu_mem,
        mem_biUnion.mpr ⟨a, haP, ?_⟩⟩⟩
      rw [Finset.pair_comm a u]
      exact mem_singleton_self _
    · have hxw : x ≠ w := fun h ↦ hw_not (by simp [h])
      have hxa : x ≠ a := (card_tripleEdge_eq_three_iff.mp hf3).1
      have hwa : w ≠ a := fun h ↦ hw_not (by simp [h])
      have hwP : w ∈ g ∩ e := mem_inter.mpr ⟨hwg, hwe⟩
      have hxP : x ∈ g ∩ e := by
        by_contra hx_not_P
        have hP_sub : g ∩ e ⊆ ({w} : Finset (Fin N)) := fun t ht ↦ by
          have hte : t ∈ e := (mem_inter.mp ht).2
          rw [he_eq] at hte
          simp only [mem_insert, mem_singleton] at hte
          rcases hte with rfl | rfl | rfl
          · exact absurd ht hx_not_P
          · exact absurd ht haP
          · exact mem_singleton_self _
        have hc := (card_le_card hP_sub).trans_eq (card_singleton w)
        exact absurd (hge_card ▸ hc) (by decide)
      have hwP' : w ∈ (g ∩ e).erase x := mem_erase.mpr ⟨hxw.symm, hwP⟩
      have he_eq' : ({x, w, a} : Finset (Fin N)) = e := by
        rw [he_eq, Finset.pair_comm w a]
      have ha_pn : a ∈ pairNeighbors (gammaFromCoin st z) x w :=
        mem_pairNeighbors_iff.mpr ⟨hxw, hxa.symm, hwa.symm, he_eq'.symm ▸ heG⟩
      refine mem_union_left _ ?_
      rw [omittedType1]
      refine mem_biUnion.mpr ⟨g ∩ e, mem_filter.mpr ⟨hP_heavy, hxP⟩, mem_union_right _ ?_⟩
      exact mem_linkEdgesBetween_iff.mpr ⟨hfO, hf3, a,
        mem_inter.mpr ⟨mem_biUnion.mpr ⟨w, hwP', ha_pn⟩, haA⟩,
        u, mem_inter.mpr ⟨hu_mem, hbB⟩, rfl⟩

/-- Deterministic heavy-pair gap bound on `eventN N (i + 1) (coinToNextState st z)`:
`xLight N i st A B x n z - x1Count st A B x z ≤
  55 * σ * q_i^2 * √N * n + 8 * σ^4 * q_i^2 * n^2`. -/
theorem xLight_sub_x1Count_le_of_eventN {Cmin : ℝ} (hCmin : 0 < Cmin) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ ⦃β : ℝ⦄, β ∈ Set.Icc (0 : ℝ) betaZero →
      ∀ ⦃n i : ℕ⦄, Cmin * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) ≤ (n : ℝ) →
      i ≤ stepCount β N →
      ∀ ⦃st : NibbleState N⦄, IsValidState N st → eventPPair N i st →
      eventQPlus β n N i st →
      ∀ ⦃A B : Finset (Fin N)⦄, Disjoint A B → #A = n → #B = n → ∀ x : Fin N, x ∉ A ∪ B →
      ∀ ⦃z : StepCoin st⦄, eventN N (i + 1) (coinToNextState st z) →
        xLight N i st A B x n z - x1Count st A B x z ≤
          55 * sigmaParam N * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) * (n : ℝ) +
          8 * (sigmaParam N) ^ 4 * (qTraj N i) ^ 2 * (n : ℝ) ^ 2 := by
  obtain ⟨N₁, hN₁⟩ := sum_card_pairSetNeighbors_heavyPairsPicked_le hCmin
  obtain ⟨N₂, hN₂⟩ := card_heavyPairsPicked_le hCmin
  obtain ⟨N₃, hN₃⟩ := rpow_neg_sub_inv_200_le_qTraj
  obtain ⟨N₄, hN₄⟩ := const_mul_log_le_rpow_of_large (1 / Cmin) (1 / 10 : ℝ) (by norm_num) 10
  obtain ⟨N₅, hN₅⟩ := const_mul_log_le_rpow_of_large (8 : ℝ) (1 / 10 : ℝ) (by norm_num) 2
  refine ⟨max (max N₁ N₂) (max N₃ (max N₄ N₅)) + 33,
      fun N hN β hβ n i hn hi st hst hPP hQP A B hAB hA hB x hx z hNnext ↦ ?_⟩
  have hN33 : 33 ≤ N := by omega
  have hN_pos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 2 ≤ N))
  have hlog_ge1 : 1 ≤ Real.log (N : ℝ) := by
    have hexp : Real.exp 1 ≤ (N : ℝ) :=
      Real.exp_one_lt_d9.le.trans (by linarith [show (33 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN33])
    simpa using Real.log_le_log (Real.exp_pos 1) hexp
  have hn_pos_r : 0 < (n : ℝ) := lt_of_lt_of_le (by positivity) hn
  have hs_pos : 0 < sParamBeta β (n : ℝ) N := sParamBeta_pos β hn_pos_r (by omega)
  have h_s_le_n : sParamBeta β (n : ℝ) N ≤ (n : ℝ) := by
    rw [sParamBeta_def, sParam_def]
    exact (mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg n)
        (pow_nonneg (sigmaParam_nonneg N) 4))
      (pow_le_one₀ (qTraj_nonneg N _) (qTraj_le_one N _))).trans
      (mul_le_of_le_one_right (Nat.cast_nonneg n)
        (pow_le_one₀ (sigmaParam_nonneg N) (sigmaParam_lt_one (by omega)).le))
  have hN1_le : N₁ ≤ N := by omega
  have hN2_le : N₂ ≤ N := by omega
  have hN3_le : N₃ ≤ N := by omega
  have hN4_le : N₄ ≤ N := by omega
  have hN5_le : N₅ ≤ N := by omega
  have hsum_heavy := hN₁ hN1_le hβ hn h_s_le_n hi hPP hAB hA hB
  have hcard_heavy := hN₂ hN2_le hβ hn h_s_le_n hi hPP hAB hA hB
  have hqI_le_qi : qTraj N (stepCount β N) ≤ qTraj N i := antitone_qTraj N hi
  have hqI_sq_le : (qTraj N (stepCount β N)) ^ 2 ≤ (qTraj N i) ^ 2 :=
    pow_le_pow_left₀ (qTraj_nonneg N _) hqI_le_qi 2
  have h_sqrt_n : Cmin * (N : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) := by
    have h1 : Real.sqrt (N : ℝ) ≤ Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) :=
      Real.sqrt_le_sqrt (le_mul_of_one_le_right hN_pos.le hlog_ge1)
    rw [Real.sqrt_eq_rpow] at h1
    exact (mul_le_mul_of_nonneg_left h1 hCmin.le).trans hn
  have hqi := hN₃ hN3_le hβ hi
  have hqI := hN₃ hN3_le hβ le_rfl
  have hqI2 : (N : ℝ) ^ (-2 * β - 1 / 100) ≤ (qTraj N (stepCount β N)) ^ 2 := by
    have hp := pow_le_pow_left₀ (Real.rpow_nonneg hN_pos.le _) hqI 2
    rw [← Real.rpow_natCast ((N : ℝ) ^ (-β - 1 / 200)) 2, ← Real.rpow_mul hN_pos.le] at hp
    exact hp.trans_eq' (by congr 1; ring)
  have hqi2 : (N : ℝ) ^ (-2 * β - 1 / 100) ≤ (qTraj N i) ^ 2 := by
    have hp := pow_le_pow_left₀ (Real.rpow_nonneg hN_pos.le _) hqi 2
    rw [← Real.rpow_natCast ((N : ℝ) ^ (-β - 1 / 200)) 2, ← Real.rpow_mul hN_pos.le] at hp
    exact hp.trans_eq' (by congr 1; ring)
  have hβ_le : β ≤ 1 / 100 := by linarith [betaZero_def ▸ hβ.2]
  have h_1_le_s : 1 ≤ sParamBeta β (n : ℝ) N := by
    have hlog10 := hN₄ hN4_le
    have hlog8 : (Real.log (N : ℝ)) ^ 8 ≤ Cmin * (N : ℝ) ^ (1 / 10 : ℝ) := by
      have hpow : (Real.log (N : ℝ)) ^ 8 ≤ (Real.log (N : ℝ)) ^ 10 :=
        pow_le_pow_right₀ hlog_ge1 (by norm_num)
      have h2 := mul_le_mul_of_nonneg_left hlog10 hCmin.le
      rw [← mul_assoc, mul_one_div_cancel hCmin.ne', one_mul] at h2
      exact hpow.trans h2
    have h_exp : (N : ℝ) ^ (1 / 10 : ℝ) ≤
        (N : ℝ) ^ (-2 * β - 1 / 100) * (N : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hN_pos]
      exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith [hβ.1])
    have hσ4 : (sigmaParam N) ^ 4 = ((Real.log (N : ℝ)) ^ 8)⁻¹ := by
      rw [sigmaParam_def, one_div, inv_pow, ← pow_mul]
    rw [sParamBeta_def, sParam_def, hσ4,
      show (n : ℝ) * ((Real.log (N : ℝ)) ^ 8)⁻¹ * (qTraj N (stepCount β N)) ^ 2 =
        ((qTraj N (stepCount β N)) ^ 2 * (n : ℝ)) / (Real.log (N : ℝ)) ^ 8 by ring,
      one_le_div (pow_pos hlog_pos 8)]
    calc (Real.log (N : ℝ)) ^ 8 ≤ Cmin * (N : ℝ) ^ (1 / 10 : ℝ) := hlog8
      _ ≤ Cmin * ((N : ℝ) ^ (-2 * β - 1 / 100) * (N : ℝ) ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left h_exp hCmin.le
      _ = (N : ℝ) ^ (-2 * β - 1 / 100) * (Cmin * (N : ℝ) ^ (1 / 2 : ℝ)) := by ring
      _ ≤ (qTraj N (stepCount β N)) ^ 2 * (n : ℝ) :=
          mul_le_mul hqI2 h_sqrt_n (by positivity) (pow_nonneg (qTraj_nonneg N _) 2)
  have h8_le_σq2N : 8 ≤ sigmaParam N * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) := by
    have hlog2 := hN₅ hN5_le
    have h_exp : (N : ℝ) ^ (1 / 10 : ℝ) ≤
        (N : ℝ) ^ (-2 * β - 1 / 100) * (N : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hN_pos]
      exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith [hβ.1])
    rw [sigmaParam_def,
      show 1 / (Real.log (N : ℝ)) ^ 2 * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) =
        ((qTraj N i) ^ 2 * Real.sqrt (N : ℝ)) / (Real.log (N : ℝ)) ^ 2 by ring,
      le_div_iff₀ (pow_pos hlog_pos 2)]
    calc 8 * (Real.log (N : ℝ)) ^ 2 ≤ (N : ℝ) ^ (1 / 10 : ℝ) := hlog2
      _ ≤ (N : ℝ) ^ (-2 * β - 1 / 100) * (N : ℝ) ^ (1 / 2 : ℝ) := h_exp
      _ ≤ (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) := by
          rw [Real.sqrt_eq_rpow]
          exact mul_le_mul_of_nonneg_right hqi2 (Real.rpow_nonneg hN_pos.le _)
  let s_ceil := Nat.ceil (sParamBeta β (n : ℝ) N)
  have hs_ceil_le_n : s_ceil ≤ n := Nat.ceil_le.mpr h_s_le_n
  have hs_ceil_le_2s : (s_ceil : ℝ) ≤ 2 * sParamBeta β (n : ℝ) N :=
    (Nat.ceil_lt_add_one hs_pos.le).le.trans (by linarith)
  have hdiff_le_omitted : xLight N i st A B x n z - x1Count st A B x z ≤
      (#(omittedLinks N i st A B x n z) : ℝ) := by
    rw [xLight_def, x1Count_def, sdiff_eq_filter]
    have hsub : (linkEdgesBetween st.openEdges A B x).filter
          (fun f ↦ f ∉ closedOneLight N i st A B x n (gammaFromCoin st z) ∪ yFromCoin st z) ⊆
        ((linkEdgesBetween st.openEdges A B x).filter
          (fun f ↦ f ∉ closedOne st.picked st.openEdges (gammaFromCoin st z) ∪ yFromCoin st z)) ∪
          omittedLinks N i st A B x n z := by
      intro f hf
      rcases mem_filter.mp hf with ⟨hf_link, hf_notL⟩
      by_cases hfC1 : f ∈ closedOne st.picked st.openEdges (gammaFromCoin st z)
      · refine mem_union_right _ ?_
        rw [omittedLinks]
        exact mem_filter.mpr ⟨hf_link, hfC1, fun hL ↦ hf_notL (mem_union_left _ hL)⟩
      · refine mem_union_left _ (mem_filter.mpr ⟨hf_link, fun hU ↦ ?_⟩)
        rcases mem_union.mp hU with hC1 | hY
        · exact hfC1 hC1
        · exact hf_notL (mem_union_right _ hY)
    have h1 : #((linkEdgesBetween st.openEdges A B x).filter
          (fun f ↦ f ∉ closedOneLight N i st A B x n (gammaFromCoin st z) ∪ yFromCoin st z)) ≤
        #((linkEdgesBetween st.openEdges A B x).filter
          (fun f ↦ f ∉ closedOne st.picked st.openEdges (gammaFromCoin st z) ∪ yFromCoin st z)) +
          #(omittedLinks N i st A B x n z) := (card_le_card hsub).trans (card_union_le _ _)
    have h1R : (#((linkEdgesBetween st.openEdges A B x).filter
          (fun f ↦ f ∉ closedOneLight N i st A B x n (gammaFromCoin st z) ∪
            yFromCoin st z)) : ℝ) ≤
        (#((linkEdgesBetween st.openEdges A B x).filter
          (fun f ↦ f ∉ closedOne st.picked st.openEdges (gammaFromCoin st z) ∪
            yFromCoin st z)) : ℝ) +
          (#(omittedLinks N i st A B x n z) : ℝ) := by exact_mod_cast h1
    linarith
  have hOmitted₂_le : (#(omittedType2 N i st A B x n) : ℝ) ≤ 8 * (n : ℝ) := by
    have hnat : #(omittedType2 N i st A B x n) ≤ ∑ P ∈ heavyPairsPicked N i st A B n,
        #(pairSetNeighbors st.picked P ∩ (A ∪ B)) * 2 := by
      rw [omittedType2]
      refine card_biUnion_le.trans (sum_le_sum fun P hP ↦ ?_)
      refine card_biUnion_le.trans ?_
      refine (sum_le_sum (g := fun _ ↦ 2) fun u _ ↦ card_biUnion_le.trans ?_).trans_eq ?_
      · refine (sum_le_sum (g := fun _ ↦ 1) fun v _ ↦ (card_singleton _).le).trans ?_
        rw [sum_const, smul_eq_mul, mul_one]
        exact (mem_heavyPairsPicked_iff.mp hP).1.le
      · rw [sum_const, smul_eq_mul]
    have hR : (#(omittedType2 N i st A B x n) : ℝ) ≤ ∑ P ∈ heavyPairsPicked N i st A B n,
        (#(pairSetNeighbors st.picked P ∩ (A ∪ B)) : ℝ) * 2 := by exact_mod_cast hnat
    have h2 : ∑ P ∈ heavyPairsPicked N i st A B n,
        (#(pairSetNeighbors st.picked P ∩ (A ∪ B)) : ℝ) * 2 =
        (∑ P ∈ heavyPairsPicked N i st A B n,
          (#(pairSetNeighbors st.picked P ∩ (A ∪ B)) : ℝ)) * 2 := by
      rw [← sum_mul]
    linarith [hR, h2, hsum_heavy]
  have hOmitted₂_le' : (#(omittedType2 N i st A B x n) : ℝ) ≤
      sigmaParam N * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) * (n : ℝ) := by
    calc (#(omittedType2 N i st A B x n) : ℝ) ≤ 8 * (n : ℝ) := hOmitted₂_le
      _ ≤ (sigmaParam N * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ)) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right h8_le_σq2N (Nat.cast_nonneg n)
      _ = sigmaParam N * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) * (n : ℝ) := by ring
  have hlink_pair_le : ∀ {S_E S_G A_0 B_0 : Finset (Fin N)},
      S_E ⊆ A_0 → S_G ⊆ B_0 → Disjoint A_0 B_0 → #A_0 = n → x ∉ A_0 ∪ B_0 →
      (#S_G : ℝ) ≤ 2 * qTraj N i * sigmaParam N * Real.sqrt (N : ℝ) →
      (#(linkEdgesBetween st.openEdges S_E S_G x) : ℝ) ≤
        qTraj N i * (#S_E : ℝ) * (2 * qTraj N i * sigmaParam N * Real.sqrt (N : ℝ)) +
        qTraj N i * (2 * sParamBeta β (n : ℝ) N) *
          (2 * qTraj N i * sigmaParam N * Real.sqrt (N : ℝ)) +
        (#S_E : ℝ) * (2 * sParamBeta β (n : ℝ) N) := by
    intro S_E S_G A_0 B_0 hSE_sub hSG_sub hdisj0 hA0_card hx0 hSG_le
    have hdisj_SG : Disjoint S_E S_G := Disjoint.mono hSE_sub hSG_sub hdisj0
    have hx_SG : x ∉ S_E ∪ S_G := fun h ↦ hx0 (union_subset_union hSE_sub hSG_sub h)
    by_cases hG_small : #S_G < s_ceil
    · have h1 : #(linkEdgesBetween st.openEdges S_E S_G x) ≤ #S_E * #S_G :=
        card_linkEdgesBetween_le_mul st.openEdges S_E S_G x
      have h1R : (#(linkEdgesBetween st.openEdges S_E S_G x) : ℝ) ≤ (#S_E : ℝ) * (#S_G : ℝ) := by
        exact_mod_cast h1
      have hG_le : (#S_G : ℝ) ≤ 2 * sParamBeta β (n : ℝ) N :=
        (by exact_mod_cast hG_small.le : (#S_G : ℝ) ≤ (s_ceil : ℝ)).trans hs_ceil_le_2s
      have hmul : (#S_E : ℝ) * (#S_G : ℝ) ≤ (#S_E : ℝ) * (2 * sParamBeta β (n : ℝ) N) :=
        mul_le_mul_of_nonneg_left hG_le (Nat.cast_nonneg _)
      have hn1 : 0 ≤ qTraj N i * (#S_E : ℝ) * (2 * qTraj N i * sigmaParam N * Real.sqrt (N : ℝ)) +
          qTraj N i * (2 * sParamBeta β (n : ℝ) N) *
            (2 * qTraj N i * sigmaParam N * Real.sqrt (N : ℝ)) := by
        have hσ := sigmaParam_nonneg N
        have hq := qTraj_nonneg N i
        positivity
      linarith
    · have hG_ge : s_ceil ≤ #S_G := not_lt.mp hG_small
      have hG_s : sParamBeta β (n : ℝ) N ≤ (#S_G : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hG_ge)
      by_cases hE_small : #S_E < s_ceil
      · obtain ⟨S_E', hSE_sub', hSE'_sub_A0, hSE'_card⟩ :=
          Finset.exists_subsuperset_card_eq hSE_sub hE_small.le (hA0_card.symm ▸ hs_ceil_le_n)
        have hdisj' : Disjoint S_E' S_G := Disjoint.mono hSE'_sub_A0 hSG_sub hdisj0
        have hx' : x ∉ S_E' ∪ S_G := fun h ↦ hx0 (union_subset_union hSE'_sub_A0 hSG_sub h)
        have hEs' : sParamBeta β (n : ℝ) N ≤ (#S_E' : ℝ) := by
          rw [hSE'_card]; exact Nat.le_ceil _
        have hmono : linkEdgesBetween st.openEdges S_E S_G x ⊆
            linkEdgesBetween st.openEdges S_E' S_G x := by
          intro e he
          rcases mem_linkEdgesBetween_iff.mp he with ⟨heO, he3, u, hu, v, hv, rfl⟩
          exact mem_linkEdgesBetween_iff.mpr ⟨heO, he3, u, hSE_sub' hu, v, hv, rfl⟩
        have hQ := hQP S_E' S_G x hdisj' hEs' hG_s hx'
        have hle1 : (#(linkEdgesBetween st.openEdges S_E S_G x) : ℝ) ≤
            qTraj N i * (#S_E' : ℝ) * (#S_G : ℝ) :=
          (Nat.cast_le.mpr (card_le_card hmono)).trans hQ
        have hle2 : qTraj N i * (#S_E' : ℝ) * (#S_G : ℝ) ≤
            qTraj N i * (2 * sParamBeta β (n : ℝ) N) *
              (2 * qTraj N i * sigmaParam N * Real.sqrt (N : ℝ)) := by
          rw [hSE'_card]
          have hq := qTraj_nonneg N i
          exact mul_le_mul (mul_le_mul_of_nonneg_left hs_ceil_le_2s hq) hSG_le
            (Nat.cast_nonneg _) (by positivity)
        have hnn : 0 ≤ qTraj N i * (#S_E : ℝ) *
              (2 * qTraj N i * sigmaParam N * Real.sqrt (N : ℝ)) +
            (#S_E : ℝ) * (2 * sParamBeta β (n : ℝ) N) := by
          have hσ := sigmaParam_nonneg N
          have hq := qTraj_nonneg N i
          positivity
        linarith
      · have hE_ge : s_ceil ≤ #S_E := not_lt.mp hE_small
        have hE_s : sParamBeta β (n : ℝ) N ≤ (#S_E : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast hE_ge)
        have hQ := hQP S_E S_G x hdisj_SG hE_s hG_s hx_SG
        have hle2 : qTraj N i * (#S_E : ℝ) * (#S_G : ℝ) ≤
            qTraj N i * (#S_E : ℝ) * (2 * qTraj N i * sigmaParam N * Real.sqrt (N : ℝ)) := by
          have hq := qTraj_nonneg N i
          exact mul_le_mul_of_nonneg_left hSG_le (by positivity)
        have hnn : 0 ≤ qTraj N i * (2 * sParamBeta β (n : ℝ) N) *
            (2 * qTraj N i * sigmaParam N * Real.sqrt (N : ℝ)) +
            (#S_E : ℝ) * (2 * sParamBeta β (n : ℝ) N) := by
          have hσ := sigmaParam_nonneg N
          have hq := qTraj_nonneg N i
          positivity
        linarith
  have hOmitted₁_le : (#(omittedType1 N i st A B x n z) : ℝ) ≤
      54 * sigmaParam N * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) * (n : ℝ) +
      8 * (sigmaParam N) ^ 4 * (qTraj N i) ^ 2 * (n : ℝ) ^ 2 := by
    let Omitted₁_sub := (heavyPairsPicked N i st A B n).filter (fun P ↦ x ∈ P)
    have hSG_bound : ∀ P ∈ Omitted₁_sub,
        (#((P.erase x).biUnion fun w ↦ pairNeighbors (gammaFromCoin st z) x w) : ℝ) ≤
          2 * qTraj N i * sigmaParam N * Real.sqrt (N : ℝ) := by
      intro P hP
      rcases mem_filter.mp hP with ⟨hP_heavy, hxP⟩
      have hP2 : #P = 2 := (mem_heavyPairsPicked_iff.mp hP_heavy).1
      have hPerase1 : #(P.erase x) = 1 := by rw [card_erase_of_mem hxP, hP2]
      obtain ⟨w, hw⟩ := card_eq_one.mp hPerase1
      rw [hw, singleton_biUnion]
      have hle := (hNnext x w).2
      simpa [coinToNextState_lastGamma, Nat.add_sub_cancel] using hle
    have hP_term : ∀ P ∈ Omitted₁_sub,
        (#(linkEdgesBetween st.openEdges
              ((pairSetNeighbors st.picked P ∩ (A ∪ B)) ∩ A)
              (((P.erase x).biUnion fun w ↦ pairNeighbors (gammaFromCoin st z) x w) ∩ B) x ∪
            linkEdgesBetween st.openEdges
              (((P.erase x).biUnion fun w ↦ pairNeighbors (gammaFromCoin st z) x w) ∩ A)
              ((pairSetNeighbors st.picked P ∩ (A ∪ B)) ∩ B) x) : ℝ) ≤
          (#(pairSetNeighbors st.picked P ∩ (A ∪ B)) : ℝ) *
            (2 * (qTraj N i) ^ 2 * sigmaParam N * Real.sqrt (N : ℝ) +
              2 * sParamBeta β (n : ℝ) N) +
          8 * (qTraj N i) ^ 2 * sigmaParam N * Real.sqrt (N : ℝ) * sParamBeta β (n : ℝ) N := by
      intro P hP
      have hSG_le := hSG_bound P hP
      have hSG_B : (#(((P.erase x).biUnion fun w ↦ pairNeighbors (gammaFromCoin st z) x w) ∩ B) :
            ℝ) ≤ 2 * qTraj N i * sigmaParam N * Real.sqrt (N : ℝ) :=
        (Nat.cast_le.mpr (card_le_card inter_subset_left)).trans hSG_le
      have hSG_A : (#(((P.erase x).biUnion fun w ↦ pairNeighbors (gammaFromCoin st z) x w) ∩ A) :
            ℝ) ≤ 2 * qTraj N i * sigmaParam N * Real.sqrt (N : ℝ) :=
        (Nat.cast_le.mpr (card_le_card inter_subset_left)).trans hSG_le
      have h1 := hlink_pair_le (S_E := (pairSetNeighbors st.picked P ∩ (A ∪ B)) ∩ A)
        (S_G := ((P.erase x).biUnion fun w ↦ pairNeighbors (gammaFromCoin st z) x w) ∩ B)
        inter_subset_right inter_subset_right hAB hA hx hSG_B
      have h2_raw := hlink_pair_le (S_E := (pairSetNeighbors st.picked P ∩ (A ∪ B)) ∩ B)
        (S_G := ((P.erase x).biUnion fun w ↦ pairNeighbors (gammaFromCoin st z) x w) ∩ A)
        inter_subset_right inter_subset_right hAB.symm hB (by rwa [Finset.union_comm]) hSG_A
      have h2 : (#(linkEdgesBetween st.openEdges
            (((P.erase x).biUnion fun w ↦ pairNeighbors (gammaFromCoin st z) x w) ∩ A)
            ((pairSetNeighbors st.picked P ∩ (A ∪ B)) ∩ B) x) : ℝ) ≤
          qTraj N i * (#((pairSetNeighbors st.picked P ∩ (A ∪ B)) ∩ B) : ℝ) *
            (2 * qTraj N i * sigmaParam N * Real.sqrt (N : ℝ)) +
          qTraj N i * (2 * sParamBeta β (n : ℝ) N) *
            (2 * qTraj N i * sigmaParam N * Real.sqrt (N : ℝ)) +
          (#((pairSetNeighbors st.picked P ∩ (A ∪ B)) ∩ B) : ℝ) *
            (2 * sParamBeta β (n : ℝ) N) := by
        rwa [← linkEdgesBetween_comm]
      have hSE_split : (#((pairSetNeighbors st.picked P ∩ (A ∪ B)) ∩ A) : ℝ) +
          (#((pairSetNeighbors st.picked P ∩ (A ∪ B)) ∩ B) : ℝ) =
          (#(pairSetNeighbors st.picked P ∩ (A ∪ B)) : ℝ) := by
        have hdisj_AB : Disjoint ((pairSetNeighbors st.picked P ∩ (A ∪ B)) ∩ A)
            ((pairSetNeighbors st.picked P ∩ (A ∪ B)) ∩ B) :=
          Disjoint.mono inter_subset_right inter_subset_right hAB
        have hun : ((pairSetNeighbors st.picked P ∩ (A ∪ B)) ∩ A) ∪
            ((pairSetNeighbors st.picked P ∩ (A ∪ B)) ∩ B) =
            pairSetNeighbors st.picked P ∩ (A ∪ B) := by
          ext t; simp only [mem_union, mem_inter]; tauto
        have hcard_eq : #((pairSetNeighbors st.picked P ∩ (A ∪ B)) ∩ A) +
            #((pairSetNeighbors st.picked P ∩ (A ∪ B)) ∩ B) =
            #(pairSetNeighbors st.picked P ∩ (A ∪ B)) := by
          rw [← card_union_of_disjoint hdisj_AB, hun]
        exact_mod_cast hcard_eq
      have h_un : (#(linkEdgesBetween st.openEdges
              ((pairSetNeighbors st.picked P ∩ (A ∪ B)) ∩ A)
              (((P.erase x).biUnion fun w ↦ pairNeighbors (gammaFromCoin st z) x w) ∩ B) x ∪
            linkEdgesBetween st.openEdges
              (((P.erase x).biUnion fun w ↦ pairNeighbors (gammaFromCoin st z) x w) ∩ A)
              ((pairSetNeighbors st.picked P ∩ (A ∪ B)) ∩ B) x) : ℝ) ≤
          (#(linkEdgesBetween st.openEdges
              ((pairSetNeighbors st.picked P ∩ (A ∪ B)) ∩ A)
              (((P.erase x).biUnion fun w ↦ pairNeighbors (gammaFromCoin st z) x w) ∩ B) x) : ℝ) +
          (#(linkEdgesBetween st.openEdges
              (((P.erase x).biUnion fun w ↦ pairNeighbors (gammaFromCoin st z) x w) ∩ A)
              ((pairSetNeighbors st.picked P ∩ (A ∪ B)) ∩ B) x) : ℝ) := by
        exact_mod_cast card_union_le _ _
      calc _ ≤ _ := h_un
        _ ≤ _ := add_le_add h1 h2
        _ = (#(pairSetNeighbors st.picked P ∩ (A ∪ B)) : ℝ) *
              (2 * (qTraj N i) ^ 2 * sigmaParam N * Real.sqrt (N : ℝ) +
                2 * sParamBeta β (n : ℝ) N) +
            8 * (qTraj N i) ^ 2 * sigmaParam N * Real.sqrt (N : ℝ) *
              sParamBeta β (n : ℝ) N := by
            rw [← hSE_split]; ring
    have hO1_card : (#(omittedType1 N i st A B x n z) : ℝ) ≤ ∑ P ∈ Omitted₁_sub,
        (#(linkEdgesBetween st.openEdges
              ((pairSetNeighbors st.picked P ∩ (A ∪ B)) ∩ A)
              (((P.erase x).biUnion fun w ↦ pairNeighbors (gammaFromCoin st z) x w) ∩ B) x ∪
            linkEdgesBetween st.openEdges
              (((P.erase x).biUnion fun w ↦ pairNeighbors (gammaFromCoin st z) x w) ∩ A)
              ((pairSetNeighbors st.picked P ∩ (A ∪ B)) ∩ B) x) : ℝ) := by
      rw [omittedType1]
      exact_mod_cast (card_biUnion_le (s := Omitted₁_sub) (t := fun P ↦
        linkEdgesBetween st.openEdges
            ((pairSetNeighbors st.picked P ∩ (A ∪ B)) ∩ A)
            (((P.erase x).biUnion fun w ↦ pairNeighbors (gammaFromCoin st z) x w) ∩ B) x ∪
          linkEdgesBetween st.openEdges
            (((P.erase x).biUnion fun w ↦ pairNeighbors (gammaFromCoin st z) x w) ∩ A)
            ((pairSetNeighbors st.picked P ∩ (A ∪ B)) ∩ B) x))
    have hsum_sub : (∑ P ∈ Omitted₁_sub, (#(pairSetNeighbors st.picked P ∩ (A ∪ B)) : ℝ)) ≤
        4 * (n : ℝ) := by
      refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦
        Nat.cast_nonneg _).trans hsum_heavy
    have hcard_sub : (#Omitted₁_sub : ℝ) ≤ 4 / ((sigmaParam N) ^ 4 * (qTraj N i) ^ 2) :=
      (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans hcard_heavy
    have hsum_term1 :
        (∑ P ∈ Omitted₁_sub,
          (#(pairSetNeighbors st.picked P ∩ (A ∪ B)) : ℝ) *
            (2 * (qTraj N i) ^ 2 * sigmaParam N * Real.sqrt (N : ℝ) +
              2 * sParamBeta β (n : ℝ) N)) ≤
        4 * (n : ℝ) * (2 * (qTraj N i) ^ 2 * sigmaParam N * Real.sqrt (N : ℝ) +
            2 * sParamBeta β (n : ℝ) N) := by
      rw [← sum_mul]
      refine mul_le_mul_of_nonneg_right hsum_sub ?_
      have hσ := sigmaParam_nonneg N
      have hq := qTraj_nonneg N i
      have hs := hs_pos.le
      positivity
    have hsum_term2 :
        (∑ _P ∈ Omitted₁_sub,
          8 * (qTraj N i) ^ 2 * sigmaParam N * Real.sqrt (N : ℝ) * sParamBeta β (n : ℝ) N) ≤
        (4 / ((sigmaParam N) ^ 4 * (qTraj N i) ^ 2)) *
          (8 * (qTraj N i) ^ 2 * sigmaParam N * Real.sqrt (N : ℝ) * sParamBeta β (n : ℝ) N) := by
      rw [sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right hcard_sub ?_
      have hσ := sigmaParam_nonneg N
      have hq := qTraj_nonneg N i
      have hs := hs_pos.le
      positivity
    have h_s_le_qi : sParamBeta β (n : ℝ) N ≤ (sigmaParam N) ^ 4 * (qTraj N i) ^ 2 * (n : ℝ) := by
      rw [sParamBeta_def, sParam_def]
      have hσ4 := pow_nonneg (sigmaParam_nonneg N) 4
      calc (n : ℝ) * (sigmaParam N) ^ 4 * (qTraj N (stepCount β N)) ^ 2
          = (n : ℝ) * ((sigmaParam N) ^ 4 * (qTraj N (stepCount β N)) ^ 2) := by ring
        _ ≤ (n : ℝ) * ((sigmaParam N) ^ 4 * (qTraj N i) ^ 2) := by gcongr
        _ = (sigmaParam N) ^ 4 * (qTraj N i) ^ 2 * (n : ℝ) := by ring
    have h_part1 : 4 * (n : ℝ) * (2 * (qTraj N i) ^ 2 * sigmaParam N * Real.sqrt (N : ℝ) +
          2 * sParamBeta β (n : ℝ) N) ≤
        8 * sigmaParam N * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) * (n : ℝ) +
          8 * (sigmaParam N) ^ 4 * (qTraj N i) ^ 2 * (n : ℝ) ^ 2 := by
      have h1 : 4 * (n : ℝ) * (2 * sParamBeta β (n : ℝ) N) ≤
          8 * (sigmaParam N) ^ 4 * (qTraj N i) ^ 2 * (n : ℝ) ^ 2 := by
        calc 4 * (n : ℝ) * (2 * sParamBeta β (n : ℝ) N)
            ≤ 4 * (n : ℝ) * (2 * ((sigmaParam N) ^ 4 * (qTraj N i) ^ 2 * (n : ℝ))) := by gcongr
          _ = 8 * (sigmaParam N) ^ 4 * (qTraj N i) ^ 2 * (n : ℝ) ^ 2 := by ring
      linarith
    have h_part2 : (4 / ((sigmaParam N) ^ 4 * (qTraj N i) ^ 2)) *
          (8 * (qTraj N i) ^ 2 * sigmaParam N * Real.sqrt (N : ℝ) * sParamBeta β (n : ℝ) N) ≤
        32 * sigmaParam N * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) * (n : ℝ) := by
      have hσ_pos : 0 < sigmaParam N := sigmaParam_pos (by omega)
      have hq_pos : 0 < qTraj N i := qTraj_pos N i
      have hmul : (4 / ((sigmaParam N) ^ 4 * (qTraj N i) ^ 2)) *
            (8 * (qTraj N i) ^ 2 * sigmaParam N * Real.sqrt (N : ℝ) * sParamBeta β (n : ℝ) N) ≤
          (4 / ((sigmaParam N) ^ 4 * (qTraj N i) ^ 2)) *
            (8 * (qTraj N i) ^ 2 * sigmaParam N * Real.sqrt (N : ℝ) *
              ((sigmaParam N) ^ 4 * (qTraj N i) ^ 2 * (n : ℝ))) := by
        gcongr
      refine hmul.trans_eq ?_
      field_simp [hσ_pos.ne', hq_pos.ne']
      ring
    have htot := hO1_card.trans (Finset.sum_le_sum hP_term)
    rw [Finset.sum_add_distrib] at htot
    linarith [htot, hsum_term1, hsum_term2, h_part1, h_part2,
      show (0 : ℝ) ≤ 14 * sigmaParam N * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) * (n : ℝ) by
        have hσ := sigmaParam_nonneg N; have hq := qTraj_nonneg N i; positivity]
  have hO_all : (#(omittedLinks N i st A B x n z) : ℝ) ≤
      (#(omittedType1 N i st A B x n z) : ℝ) + (#(omittedType2 N i st A B x n) : ℝ) := by
    have h1 := (card_le_card (omittedLinks_subset (i := i) (n := n) hst
      (A := A) (B := B) (x := x) (z := z))).trans (card_union_le _ _)
    exact_mod_cast h1
  linarith

/-- Exponential one-step tail bound on `X_1` intersected with `eventN N (i + 1)` for a fixed
disjoint pair `(A, B)` of size `n` and root `x ∉ A ∪ B`, yielding `2 * exp(-(1/1376) n (log N)^3)`
so that it survives the `N^{2n+1}` union bound over valid triples. -/
theorem stepCoin_not_x1_bounds_inter_eventN_le {Cmin : ℝ} (hCmin : 0 < Cmin) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ ⦃β : ℝ⦄, β ∈ Set.Icc (0 : ℝ) betaZero →
      ∀ ⦃δ : ℝ⦄, δ ∈ Set.Icc (0 : ℝ) 1 →
      ∀ ⦃n i : ℕ⦄, Cmin * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) ≤ (n : ℝ) →
      i ≤ stepCount β N →
      ∀ ⦃st : NibbleState N⦄, IsValidState N st → eventP N i st → eventPPair N i st →
      eventQ δ n N (stepCount β N) i st → eventQPlus β n N i st →
      ∀ ⦃A B : Finset (Fin N)⦄, Disjoint A B → #A = n → #B = n → ∀ x : Fin N, x ∉ A ∪ B →
        (stepCoinMeasure N i st).real
          {z | ¬ (
              (#(linkEdgesBetween st.openEdges A B x) : ℝ) *
                  (qTraj N (i + 1) / qTraj N i - 8 * (sigmaParam N) ^ (3 / 2 : ℝ) * qTraj N i) -
                55 * sigmaParam N * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) * (n : ℝ) ≤
                  x1Count st A B x z ∧
              x1Count st A B x z ≤
                (#(linkEdgesBetween st.openEdges A B x) : ℝ) *
                  (qTraj N (i + 1) / qTraj N i)) ∧
            eventN N (i + 1) (coinToNextState st z)} ≤
          2 * Real.exp (-(1 / 1376 : ℝ) * (n : ℝ) * (Real.log (N : ℝ)) ^ 3) := by
  obtain ⟨N₁, hN₁⟩ := integral_xLight_bounds hCmin
  obtain ⟨N₂, hN₂⟩ := prob_xLight_ge_add_le hCmin
  obtain ⟨N₃, hN₃⟩ := prob_xLight_le_sub_le hCmin
  obtain ⟨N₄, hN₄⟩ := xLight_sub_x1Count_le_of_eventN hCmin
  obtain ⟨N₅, hN₅⟩ := rpow_neg_sub_inv_200_le_qTraj
  obtain ⟨N₆, hN₆⟩ := const_mul_log_le_rpow_of_large (1 / Cmin) (1 / 10 : ℝ) (by norm_num) 10
  refine ⟨max (max (max N₁ N₂) (max N₃ N₄))
      (max N₅ (max N₆ (Nat.ceil (Real.exp 32) + 33))),
      fun N hN β hβ δ hδ n i hn hi st hst hP hPP hQ hQP A B hAB hA hB x hx ↦ ?_⟩
  have hN33 : 33 ≤ N := by
    have := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
    omega
  have hN_pos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 2 ≤ N))
  have hlog_ge32 : 32 ≤ Real.log (N : ℝ) :=
    log_ge_of_ceil_exp (C := 32) (by
      have := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
      omega)
  have hσ_pos : 0 < sigmaParam N := sigmaParam_pos (by omega)
  have hq_pos : 0 < qTraj N i := qTraj_pos N i
  have hpi_pos : 0 < piTraj N i := piTraj_pos (by omega) i
  have h_s_le_n : sParamBeta β (n : ℝ) N ≤ (n : ℝ) := by
    rw [sParamBeta_def, sParam_def]
    exact (mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg n)
        (pow_nonneg (sigmaParam_nonneg N) 4))
      (pow_le_one₀ (qTraj_nonneg N _) (qTraj_le_one N _))).trans
      (mul_le_of_le_one_right (Nat.cast_nonneg n)
        (pow_le_one₀ (sigmaParam_nonneg N) (sigmaParam_lt_one (by omega)).le))
  have hN1_le : N₁ ≤ N :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hN
  have hN2_le : N₂ ≤ N :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hN
  have hN3_le : N₃ ≤ N :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hN
  have hN4_le : N₄ ≤ N :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hN
  have hN5_le : N₅ ≤ N :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN6_le : N₆ ≤ N :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN
  have h_int := hN₁ hN1_le hβ hn h_s_le_n hi hst hP hPP hAB hA hB x
  have h_q_bounds := hQ A B x hAB hA hB hx
  have h_tau_half : 1 / 2 ≤ tauTraj δ N (stepCount β N) i :=
    half_le_tauTraj hδ.1 hδ.2 (by omega) hi
  have hL_ge : (1 / 2 : ℝ) * qTraj N i * (n : ℝ) ^ 2 ≤
      (#(linkEdgesBetween st.openEdges A B x) : ℝ) := by
    have h1 := h_q_bounds.1
    have h2 : (1 / 2 : ℝ) * qTraj N i * (n : ℝ) ^ 2 ≤
        tauTraj δ N (stepCount β N) i * qTraj N i * (n : ℝ) ^ 2 := by
      gcongr
    exact h2.trans h1
  have hL_le : (#(linkEdgesBetween st.openEdges A B x) : ℝ) ≤ qTraj N i * (n : ℝ) ^ 2 :=
    h_q_bounds.2
  have hn_pos : 0 < (n : ℝ) := lt_of_lt_of_le (by positivity) hn
  set L := (#(linkEdgesBetween st.openEdges A B x) : ℝ)
  set t_up : ℝ := L * (4 * (sigmaParam N) ^ (3 / 2 : ℝ) * qTraj N i)
  set t_dn : ℝ := L * ((1 / 2 : ℝ) * (sigmaParam N) ^ (3 / 2 : ℝ) * qTraj N i)
  have ht_up_nn : 0 ≤ t_up := by positivity
  have ht_dn_nn : 0 ≤ t_dn := by positivity
  have h_sigma_32_gap : 8 * (sigmaParam N) ^ 4 * (qTraj N i) ^ 2 * (n : ℝ) ^ 2 ≤
      (1 / 2 : ℝ) * (sigmaParam N) ^ (3 / 2 : ℝ) * qTraj N i * L := by
    have hσ_52 : (sigmaParam N) ^ (5 / 2 : ℝ) ≤ 1 / 32 := by
      rw [sigmaParam_def, one_div, Real.inv_rpow (pow_nonneg hlog_pos.le 2),
        ← Real.rpow_natCast (Real.log (N : ℝ)) 2, ← Real.rpow_mul hlog_pos.le]
      have h5 : ((2 : ℕ) : ℝ) * (5 / 2) = (5 : ℕ) := by norm_num
      rw [h5, Real.rpow_natCast, inv_eq_one_div, one_div_le (pow_pos hlog_pos 5) (by norm_num)]
      have hlog5 : (32 : ℝ) ^ 5 ≤ (Real.log (N : ℝ)) ^ 5 :=
        pow_le_pow_left₀ (by norm_num) hlog_ge32 5
      linarith [show (32 : ℝ) ≤ 32 ^ 5 by norm_num]
    have hσ_split : (sigmaParam N) ^ 4 =
        (sigmaParam N) ^ (3 / 2 : ℝ) * (sigmaParam N) ^ (5 / 2 : ℝ) := by
      rw [← Real.rpow_natCast (sigmaParam N) 4, ← Real.rpow_add hσ_pos]
      congr 1; norm_num
    have hq_n2_le : qTraj N i * (n : ℝ) ^ 2 ≤ 2 * L := by linarith [hL_ge]
    have hcoef_le : 8 * (sigmaParam N) ^ (5 / 2 : ℝ) * (sigmaParam N) ^ (3 / 2 : ℝ) * qTraj N i ≤
        8 * (1 / 32 : ℝ) * (sigmaParam N) ^ (3 / 2 : ℝ) * qTraj N i := by gcongr
    calc 8 * (sigmaParam N) ^ 4 * (qTraj N i) ^ 2 * (n : ℝ) ^ 2
        = (8 * (sigmaParam N) ^ (5 / 2 : ℝ) * (sigmaParam N) ^ (3 / 2 : ℝ) * qTraj N i) *
            (qTraj N i * (n : ℝ) ^ 2) := by rw [hσ_split]; ring
      _ ≤ (8 * (1 / 32 : ℝ) * (sigmaParam N) ^ (3 / 2 : ℝ) * qTraj N i) * (2 * L) :=
          mul_le_mul hcoef_le hq_n2_le (by positivity) (by positivity)
      _ = (1 / 2 : ℝ) * (sigmaParam N) ^ (3 / 2 : ℝ) * qTraj N i * L := by ring
  let E_up : Set (StepCoin st) :=
    {z | (∫ u, xLight N i st A B x n u ∂(stepCoinMeasure N i st)) + t_up ≤
      xLight N i st A B x n z}
  let E_dn : Set (StepCoin st) :=
    {z | xLight N i st A B x n z ≤
      (∫ u, xLight N i st A B x n u ∂(stepCoinMeasure N i st)) - t_dn}
  have hBad_sub :
      {z : StepCoin st | ¬ (
          L * (qTraj N (i + 1) / qTraj N i - 8 * (sigmaParam N) ^ (3 / 2 : ℝ) * qTraj N i) -
            55 * sigmaParam N * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) * (n : ℝ) ≤
              x1Count st A B x z ∧
          x1Count st A B x z ≤ L * (qTraj N (i + 1) / qTraj N i)) ∧
        eventN N (i + 1) (coinToNextState st z)} ⊆ E_up ∪ E_dn := by
    intro z ⟨hz_not, hzN⟩
    by_cases hzUp : (∫ u, xLight N i st A B x n u ∂(stepCoinMeasure N i st)) + t_up ≤
        xLight N i st A B x n z
    · exact Or.inl hzUp
    push Not at hzUp
    by_cases hzDn : xLight N i st A B x n z ≤
        (∫ u, xLight N i st A B x n u ∂(stepCoinMeasure N i st)) - t_dn
    · exact Or.inr hzDn
    push Not at hzDn
    exfalso
    apply hz_not
    have h_upper : x1Count st A B x z ≤ L * (qTraj N (i + 1) / qTraj N i) := by
      have h1 := x1Count_le_xLight N i st A B x n z
      have h2 := h_int.2
      have heq : L * (qTraj N (i + 1) / qTraj N i -
          4 * (sigmaParam N) ^ (3 / 2 : ℝ) * qTraj N i) + t_up =
          L * (qTraj N (i + 1) / qTraj N i) := by ring
      linarith
    have h_lower :
        L * (qTraj N (i + 1) / qTraj N i - 8 * (sigmaParam N) ^ (3 / 2 : ℝ) * qTraj N i) -
          55 * sigmaParam N * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) * (n : ℝ) ≤
          x1Count st A B x z := by
      have h_gap := hN₄ hN4_le hβ hn hi hst hPP hQP hAB hA hB x hx hzN
      have h1 := h_int.1
      have heq : L * (qTraj N (i + 1) / qTraj N i -
          7 * (sigmaParam N) ^ (3 / 2 : ℝ) * qTraj N i) -
          t_dn - (1 / 2 : ℝ) * (sigmaParam N) ^ (3 / 2 : ℝ) * qTraj N i * L =
          L * (qTraj N (i + 1) / qTraj N i - 8 * (sigmaParam N) ^ (3 / 2 : ℝ) * qTraj N i) := by
        ring
      linarith
    exact ⟨h_lower, h_upper⟩
  have hlog_ge1 : 1 ≤ Real.log (N : ℝ) := by linarith
  have h_sqrt_n : Cmin * (N : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) := by
    have h1 : Real.sqrt (N : ℝ) ≤ Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) :=
      Real.sqrt_le_sqrt (le_mul_of_one_le_right hN_pos.le hlog_ge1)
    rw [Real.sqrt_eq_rpow] at h1
    exact (mul_le_mul_of_nonneg_left h1 hCmin.le).trans hn
  have hCmin_le : (Real.log (N : ℝ)) ^ 10 ≤ Cmin * (N : ℝ) ^ (1 / 10 : ℝ) := by
    have hlog10 := hN₆ hN6_le
    have h1 := mul_le_mul_of_nonneg_left hlog10 hCmin.le
    rwa [← mul_assoc, mul_one_div_cancel hCmin.ne', one_mul] at h1
  have hi_beta0 : i ≤ stepCount betaZero N :=
    hi.trans (Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le hN_ge1 hβ.2))
  have hsqrt_pi : Real.sqrt (sigmaParam N) * piTraj N i ≤ 1 :=
    sqrt_sigmaParam_mul_piTraj_le_one betaZero_lt_one.le (by omega) hi_beta0
  have hσ2_pi : (sigmaParam N) ^ 2 * piTraj N i ≤ (sigmaParam N) ^ (3 / 2 : ℝ) := by
    have hσ_eq : (sigmaParam N) ^ 2 =
        (sigmaParam N) ^ (3 / 2 : ℝ) * Real.sqrt (sigmaParam N) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hσ_pos,
        show (3 / 2 : ℝ) + 1 / 2 = (2 : ℕ) by norm_num, Real.rpow_natCast]
    rw [hσ_eq, mul_assoc]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hσ_pos.le _) hsqrt_pi
  have hσ_3_2 : (sigmaParam N) ^ (3 / 2 : ℝ) = 1 / (Real.log (N : ℝ)) ^ 3 := by
    rw [sigmaParam_def, one_div, Real.inv_rpow (pow_nonneg hlog_pos.le 2),
      ← Real.rpow_natCast (Real.log (N : ℝ)) 2, ← Real.rpow_mul hlog_pos.le]
    have h3 : ((2 : ℕ) : ℝ) * (3 / 2) = (3 : ℕ) := by norm_num
    rw [h3, Real.rpow_natCast, one_div]
  have h_E_up_le : (stepCoinMeasure N i st).real E_up ≤
      Real.exp (-(1 / 1376 : ℝ) * (n : ℝ) * (Real.log (N : ℝ)) ^ 3) := by
    have htail := hN₂ hN2_le hβ hn h_s_le_n hi hst hP hQP hAB hA hB x hx ht_up_nn
    have hden_pos : 0 < 80 * (sigmaParam N) ^ 5 * (qTraj N i) ^ 4 * piTraj N i * (n : ℝ) ^ 3 := by
      positivity
    have ht_sq_low : 4 * (sigmaParam N) ^ 3 * (qTraj N i) ^ 4 * (n : ℝ) ^ 4 ≤ t_up ^ 2 := by
      have h1 : 2 * (sigmaParam N) ^ (3 / 2 : ℝ) * (qTraj N i) ^ 2 * (n : ℝ) ^ 2 ≤ t_up := by
        have hmul := mul_le_mul_of_nonneg_right hL_ge
          (by positivity : 0 ≤ 4 * (sigmaParam N) ^ (3 / 2 : ℝ) * qTraj N i)
        exact hmul.trans_eq' (by ring)
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      have hσ_sq : ((sigmaParam N) ^ (3 / 2 : ℝ)) ^ 2 = (sigmaParam N) ^ 3 := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hσ_pos.le]; norm_num
      have hrew : (2 * (sigmaParam N) ^ (3 / 2 : ℝ) * (qTraj N i) ^ 2 * (n : ℝ) ^ 2) ^ 2 =
          4 * (sigmaParam N) ^ 3 * (qTraj N i) ^ 4 * (n : ℝ) ^ 4 := by
        rw [mul_pow, mul_pow, mul_pow, hσ_sq]; ring
      rwa [hrew] at h2
    have hfrac_low : (1 / 20 : ℝ) * (n : ℝ) * (Real.log (N : ℝ)) ^ 3 ≤
        t_up ^ 2 / (80 * (sigmaParam N) ^ 5 * (qTraj N i) ^ 4 * piTraj N i * (n : ℝ) ^ 3) := by
      have h1 : (4 * (sigmaParam N) ^ 3 * (qTraj N i) ^ 4 * (n : ℝ) ^ 4) /
          (80 * (sigmaParam N) ^ 5 * (qTraj N i) ^ 4 * piTraj N i * (n : ℝ) ^ 3) ≤
          t_up ^ 2 / (80 * (sigmaParam N) ^ 5 * (qTraj N i) ^ 4 * piTraj N i * (n : ℝ) ^ 3) :=
        div_le_div_of_nonneg_right ht_sq_low hden_pos.le
      have h2 : (4 * (sigmaParam N) ^ 3 * (qTraj N i) ^ 4 * (n : ℝ) ^ 4) /
          (80 * (sigmaParam N) ^ 5 * (qTraj N i) ^ 4 * piTraj N i * (n : ℝ) ^ 3) =
          (1 / 20 : ℝ) * (n : ℝ) / ((sigmaParam N) ^ 2 * piTraj N i) := by
        field_simp [hσ_pos.ne', hq_pos.ne', hpi_pos.ne', hn_pos.ne']; ring
      have h3 : (1 / 20 : ℝ) * (n : ℝ) * (Real.log (N : ℝ)) ^ 3 ≤
          (1 / 20 : ℝ) * (n : ℝ) / ((sigmaParam N) ^ 2 * piTraj N i) := by
        rw [le_div_iff₀ (by positivity)]
        calc (1 / 20 : ℝ) * (n : ℝ) * (Real.log (N : ℝ)) ^ 3 *
              ((sigmaParam N) ^ 2 * piTraj N i)
            ≤ (1 / 20 : ℝ) * (n : ℝ) * (Real.log (N : ℝ)) ^ 3 *
                (sigmaParam N) ^ (3 / 2 : ℝ) := by
              gcongr
          _ = (1 / 20 : ℝ) * (n : ℝ) := by
              rw [hσ_3_2]; field_simp [(pow_pos hlog_pos 3).ne']
      exact h3.trans (h2 ▸ h1)
    refine htail.trans (Real.exp_le_exp.mpr ?_)
    have hn_log3_nn : 0 ≤ (n : ℝ) * (Real.log (N : ℝ)) ^ 3 := by positivity
    rw [neg_div]
    linarith [hfrac_low]
  have h_E_dn_le : (stepCoinMeasure N i st).real E_dn ≤
      Real.exp (-(1 / 1376 : ℝ) * (n : ℝ) * (Real.log (N : ℝ)) ^ 3) := by
    have htail := hN₃ hN3_le hβ hn h_s_le_n hi hst hP hQP hAB hA hB x hx ht_dn_nn
    have ht_dn_low : (1 / 4 : ℝ) * (sigmaParam N) ^ (3 / 2 : ℝ) *
        (qTraj N i) ^ 2 * (n : ℝ) ^ 2 ≤ t_dn := by
      have h1 := mul_le_mul_of_nonneg_right hL_ge
        (by positivity : 0 ≤ (1 / 2 : ℝ) * (sigmaParam N) ^ (3 / 2 : ℝ) * qTraj N i)
      exact h1.trans_eq' (by ring)
    have h1_le_zHeavy : 1 ≤ zHeavy N i n := by
      have hlog8 : (Real.log (N : ℝ)) ^ 8 ≤ Cmin * (N : ℝ) ^ (1 / 10 : ℝ) :=
        (pow_le_pow_right₀ hlog_ge1 (by norm_num : 8 ≤ 10)).trans hCmin_le
      have hqi := hN₅ hN5_le hβ hi
      have hqi2 : (N : ℝ) ^ (-2 * β - 1 / 100) ≤ (qTraj N i) ^ 2 := by
        have hp := pow_le_pow_left₀ (Real.rpow_nonneg hN_pos.le _) hqi 2
        rw [← Real.rpow_natCast ((N : ℝ) ^ (-β - 1 / 200)) 2, ← Real.rpow_mul hN_pos.le] at hp
        exact hp.trans_eq' (by congr 1; ring)
      have hβ_le : β ≤ 1 / 100 := by linarith [betaZero_def ▸ hβ.2]
      have h_exp : (N : ℝ) ^ (1 / 10 : ℝ) ≤
          (N : ℝ) ^ (-2 * β - 1 / 100) * (N : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hN_pos]
        exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith [hβ.1])
      have hσ4 : (sigmaParam N) ^ 4 = ((Real.log (N : ℝ)) ^ 8)⁻¹ := by
        rw [sigmaParam_def, one_div, inv_pow, ← pow_mul]
      rw [zHeavy_def, hσ4,
        show ((Real.log (N : ℝ)) ^ 8)⁻¹ * (qTraj N i) ^ 2 * (n : ℝ) =
          ((qTraj N i) ^ 2 * (n : ℝ)) / (Real.log (N : ℝ)) ^ 8 by ring,
        one_le_div (pow_pos hlog_pos 8)]
      calc (Real.log (N : ℝ)) ^ 8 ≤ Cmin * (N : ℝ) ^ (1 / 10 : ℝ) := hlog8
        _ ≤ Cmin * ((N : ℝ) ^ (-2 * β - 1 / 100) * (N : ℝ) ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left h_exp hCmin.le
        _ = (N : ℝ) ^ (-2 * β - 1 / 100) * (Cmin * (N : ℝ) ^ (1 / 2 : ℝ)) := by ring
        _ ≤ (qTraj N i) ^ 2 * (n : ℝ) :=
            mul_le_mul hqi2 h_sqrt_n (by positivity) (pow_nonneg (qTraj_nonneg N i) 2)
    have hmax_le : max 3 (6 * zHeavy N i n) ≤ 6 * zHeavy N i n :=
      max_le (by linarith) le_rfl
    have htdn_pos : 0 < t_dn := lt_of_lt_of_le (by positivity) ht_dn_low
    have hden_pos : 0 < 2 * (40 * (sigmaParam N) ^ 5 * (qTraj N i) ^ 4 * piTraj N i * (n : ℝ) ^ 3 +
        max 3 (6 * zHeavy N i n) * t_dn) := by positivity
    have hterm1 : 40 * (sigmaParam N) ^ 5 * (qTraj N i) ^ 4 * piTraj N i * (n : ℝ) ^ 3 ≤
        40 * (sigmaParam N) ^ (9 / 2 : ℝ) * (qTraj N i) ^ 4 * (n : ℝ) ^ 3 := by
      have h5 : (sigmaParam N) ^ 5 * piTraj N i =
          (sigmaParam N) ^ 3 * ((sigmaParam N) ^ 2 * piTraj N i) := by ring
      have h5' : (sigmaParam N) ^ (9 / 2 : ℝ) =
          (sigmaParam N) ^ 3 * (sigmaParam N) ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_natCast (sigmaParam N) 3, ← Real.rpow_add hσ_pos]; congr 1; norm_num
      have hmul := mul_le_mul_of_nonneg_left hσ2_pi (pow_nonneg hσ_pos.le 3)
      rw [← h5, ← h5'] at hmul
      calc 40 * (sigmaParam N) ^ 5 * (qTraj N i) ^ 4 * piTraj N i * (n : ℝ) ^ 3
          = 40 * ((sigmaParam N) ^ 5 * piTraj N i) * (qTraj N i) ^ 4 * (n : ℝ) ^ 3 := by ring
        _ ≤ 40 * (sigmaParam N) ^ (9 / 2 : ℝ) * (qTraj N i) ^ 4 * (n : ℝ) ^ 3 := by gcongr
    have hterm2 : max 3 (6 * zHeavy N i n) * t_dn ≤ 6 * zHeavy N i n * t_dn :=
      mul_le_mul_of_nonneg_right hmax_le ht_dn_nn
    have ht_dn_up : t_dn ≤
        (1 / 2 : ℝ) * (sigmaParam N) ^ (3 / 2 : ℝ) * (qTraj N i) ^ 2 * (n : ℝ) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right hL_le
        (by positivity : 0 ≤ (1 / 2 : ℝ) * (sigmaParam N) ^ (3 / 2 : ℝ) * qTraj N i)
      exact hmul.trans_eq (by ring)
    have hterm2' : 6 * zHeavy N i n * t_dn ≤
        3 * (sigmaParam N) ^ (11 / 2 : ℝ) * (qTraj N i) ^ 4 * (n : ℝ) ^ 3 := by
      have hσ_11 : (sigmaParam N) ^ (11 / 2 : ℝ) =
          (sigmaParam N) ^ 4 * (sigmaParam N) ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_natCast (sigmaParam N) 4, ← Real.rpow_add hσ_pos]; congr 1; norm_num
      have h6z_nn : 0 ≤ 6 * ((sigmaParam N) ^ 4 * (qTraj N i) ^ 2 * (n : ℝ)) := by positivity
      calc 6 * zHeavy N i n * t_dn
          = 6 * ((sigmaParam N) ^ 4 * (qTraj N i) ^ 2 * (n : ℝ)) * t_dn := by
            rw [zHeavy_def]
        _ ≤ 6 * ((sigmaParam N) ^ 4 * (qTraj N i) ^ 2 * (n : ℝ)) *
              ((1 / 2 : ℝ) * (sigmaParam N) ^ (3 / 2 : ℝ) * (qTraj N i) ^ 2 * (n : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left ht_dn_up h6z_nn
        _ = 3 * ((sigmaParam N) ^ 4 * (sigmaParam N) ^ (3 / 2 : ℝ)) *
              (qTraj N i) ^ 4 * (n : ℝ) ^ 3 := by ring
        _ = 3 * (sigmaParam N) ^ (11 / 2 : ℝ) * (qTraj N i) ^ 4 * (n : ℝ) ^ 3 := by rw [← hσ_11]
    have hσ_11_le : (sigmaParam N) ^ (11 / 2 : ℝ) ≤ (sigmaParam N) ^ (9 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hσ_pos (sigmaParam_lt_one (by omega)).le (by norm_num)
    have h_den_up : 2 * (40 * (sigmaParam N) ^ 5 * (qTraj N i) ^ 4 * piTraj N i * (n : ℝ) ^ 3 +
          max 3 (6 * zHeavy N i n) * t_dn) ≤
        86 * (sigmaParam N) ^ (9 / 2 : ℝ) * (qTraj N i) ^ 4 * (n : ℝ) ^ 3 := by
      have h1 : 3 * (sigmaParam N) ^ (11 / 2 : ℝ) * (qTraj N i) ^ 4 * (n : ℝ) ^ 3 ≤
          3 * (sigmaParam N) ^ (9 / 2 : ℝ) * (qTraj N i) ^ 4 * (n : ℝ) ^ 3 := by gcongr
      linarith
    have h_num_low :
        (1 / 16 : ℝ) * (sigmaParam N) ^ 3 * (qTraj N i) ^ 4 * (n : ℝ) ^ 4 ≤ t_dn ^ 2 := by
      have hs := pow_le_pow_left₀ (by positivity) ht_dn_low 2
      have hσ_sq : ((sigmaParam N) ^ (3 / 2 : ℝ)) ^ 2 = (sigmaParam N) ^ 3 := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hσ_pos.le]; norm_num
      have hrew : ((1 / 4 : ℝ) * (sigmaParam N) ^ (3 / 2 : ℝ) *
          (qTraj N i) ^ 2 * (n : ℝ) ^ 2) ^ 2 =
          (1 / 16 : ℝ) * (sigmaParam N) ^ 3 * (qTraj N i) ^ 4 * (n : ℝ) ^ 4 := by
        rw [mul_pow, mul_pow, mul_pow, hσ_sq]; ring
      rwa [hrew] at hs
    have hfrac_low : (1 / 1376 : ℝ) * (n : ℝ) * (Real.log (N : ℝ)) ^ 3 ≤
        t_dn ^ 2 / (2 * (40 * (sigmaParam N) ^ 5 * (qTraj N i) ^ 4 * piTraj N i * (n : ℝ) ^ 3 +
          max 3 (6 * zHeavy N i n) * t_dn)) := by
      have h1 : ((1 / 16 : ℝ) * (sigmaParam N) ^ 3 * (qTraj N i) ^ 4 * (n : ℝ) ^ 4) /
          (86 * (sigmaParam N) ^ (9 / 2 : ℝ) * (qTraj N i) ^ 4 * (n : ℝ) ^ 3) ≤
          t_dn ^ 2 / (2 * (40 * (sigmaParam N) ^ 5 * (qTraj N i) ^ 4 * piTraj N i * (n : ℝ) ^ 3 +
            max 3 (6 * zHeavy N i n) * t_dn)) :=
        div_le_div₀ (by positivity) h_num_low hden_pos h_den_up
      have hσ_diff : (sigmaParam N) ^ (9 / 2 : ℝ) =
          (sigmaParam N) ^ 3 * (sigmaParam N) ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_natCast (sigmaParam N) 3, ← Real.rpow_add hσ_pos]; congr 1; norm_num
      have h2 : ((1 / 16 : ℝ) * (sigmaParam N) ^ 3 * (qTraj N i) ^ 4 * (n : ℝ) ^ 4) /
          (86 * (sigmaParam N) ^ (9 / 2 : ℝ) * (qTraj N i) ^ 4 * (n : ℝ) ^ 3) =
          (1 / 1376 : ℝ) * (n : ℝ) * (Real.log (N : ℝ)) ^ 3 := by
        rw [hσ_diff, hσ_3_2]
        have h3ne : (sigmaParam N) ^ 3 ≠ 0 := (pow_pos hσ_pos 3).ne'
        have hq4ne : (qTraj N i) ^ 4 ≠ 0 := (pow_pos hq_pos 4).ne'
        have hn3ne : (n : ℝ) ^ 3 ≠ 0 := (pow_pos hn_pos 3).ne'
        have hl3ne : (Real.log (N : ℝ)) ^ 3 ≠ 0 := (pow_pos hlog_pos 3).ne'
        field_simp [h3ne, hq4ne, hn3ne, hl3ne]; ring
      exact h2 ▸ h1
    refine htail.trans (Real.exp_le_exp.mpr ?_)
    rw [neg_div]
    linarith [hfrac_low]
  calc (stepCoinMeasure N i st).real
        {z | ¬ (
            L * (qTraj N (i + 1) / qTraj N i - 8 * (sigmaParam N) ^ (3 / 2 : ℝ) * qTraj N i) -
              55 * sigmaParam N * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) * (n : ℝ) ≤
                x1Count st A B x z ∧
            x1Count st A B x z ≤ L * (qTraj N (i + 1) / qTraj N i)) ∧
          eventN N (i + 1) (coinToNextState st z)}
      ≤ (stepCoinMeasure N i st).real (E_up ∪ E_dn) :=
        measureReal_mono hBad_sub (measure_ne_top _ _)
    _ ≤ (stepCoinMeasure N i st).real E_up + (stepCoinMeasure N i st).real E_dn :=
        measureReal_union_le E_up E_dn
    _ ≤ 2 * Real.exp (-(1 / 1376 : ℝ) * (n : ℝ) * (Real.log (N : ℝ)) ^ 3) := by
        linarith [h_E_up_le, h_E_dn_le]

/-- Convenience wrapper for `stepCoin_not_x1_bounds_inter_eventN_le` assuming the bundled
step-`i` invariant `StepGoodState δ β n N i st`. -/
theorem stepCoin_not_x1_bounds_inter_eventN_le_of_stepGoodState {Cmin : ℝ} (hCmin : 0 < Cmin) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ ⦃β : ℝ⦄, β ∈ Set.Icc (0 : ℝ) betaZero →
      ∀ ⦃δ : ℝ⦄, δ ∈ Set.Icc (0 : ℝ) 1 →
      ∀ ⦃n i : ℕ⦄, Cmin * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) ≤ (n : ℝ) →
      i ≤ stepCount β N →
      ∀ ⦃st : NibbleState N⦄, StepGoodState δ β n N i st →
      ∀ ⦃A B : Finset (Fin N)⦄, Disjoint A B → #A = n → #B = n → ∀ x : Fin N, x ∉ A ∪ B →
        (stepCoinMeasure N i st).real
          {z | ¬ (
              (#(linkEdgesBetween st.openEdges A B x) : ℝ) *
                  (qTraj N (i + 1) / qTraj N i - 8 * (sigmaParam N) ^ (3 / 2 : ℝ) * qTraj N i) -
                55 * sigmaParam N * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) * (n : ℝ) ≤
                  x1Count st A B x z ∧
              x1Count st A B x z ≤
                (#(linkEdgesBetween st.openEdges A B x) : ℝ) *
                  (qTraj N (i + 1) / qTraj N i)) ∧
            eventN N (i + 1) (coinToNextState st z)} ≤
          2 * Real.exp (-(1 / 1376 : ℝ) * (n : ℝ) * (Real.log (N : ℝ)) ^ 3) := by
  obtain ⟨N₀, hN₀⟩ := stepCoin_not_x1_bounds_inter_eventN_le hCmin
  refine ⟨N₀, fun N hN β hβ δ hδ n i hn hi st hgood A B hAB hA hB x hx ↦ ?_⟩
  rcases hgood.1 with ⟨hst, _, hP, hPP, _, hQP, hQ⟩
  exact hN₀ hN hβ hδ hn hi hst hP hPP hQ hQP hAB hA hB x hx

/-- Combined polynomial-tail corollary bounding the joint failure of the `X_1` sandwich or
`eventN N (i + 1)` by `(N : ℝ) ^ (-(K : ℝ))`. -/
theorem stepCoin_not_x1_bounds_and_eventN_le {Cmin β : ℝ} (hCmin : 0 < Cmin)
    (hβ0 : 0 < β) (hβ1 : β ≤ betaZero) (K : ℕ) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ ⦃δ : ℝ⦄, δ ∈ Set.Icc (0 : ℝ) 1 →
      ∀ ⦃n i : ℕ⦄, Cmin * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) ≤ (n : ℝ) →
      i < stepCount β N →
      ∀ ⦃st : NibbleState N⦄, StepGoodState δ β n N i st →
      ∀ ⦃A B : Finset (Fin N)⦄, Disjoint A B → #A = n → #B = n → ∀ x : Fin N, x ∉ A ∪ B →
        (stepCoinMeasure N i st).real
          {z | ¬ (
              (#(linkEdgesBetween st.openEdges A B x) : ℝ) *
                  (qTraj N (i + 1) / qTraj N i - 8 * (sigmaParam N) ^ (3 / 2 : ℝ) * qTraj N i) -
                55 * sigmaParam N * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) * (n : ℝ) ≤
                  x1Count st A B x z ∧
              x1Count st A B x z ≤
                (#(linkEdgesBetween st.openEdges A B x) : ℝ) *
                  (qTraj N (i + 1) / qTraj N i) ∧
              eventN N (i + 1) (coinToNextState st z))} ≤
          (N : ℝ) ^ (-(K : ℝ)) := by
  obtain ⟨N₁, hN₁⟩ := stepCoin_not_x1_bounds_inter_eventN_le_of_stepGoodState hCmin
  obtain ⟨N₂, hN₂⟩ := stepCoin_not_eventN_le_rpow hβ0 hβ1 (K + 1)
  obtain ⟨N₃, hN₃⟩ := eventually_exp_neg_log_rpow_le_rpow_neg
    (c := 1 / 1376) (a := 3) (by norm_num) (by norm_num) (K + 1)
  obtain ⟨N₄, hN₄⟩ := const_mul_log_le_rpow_of_large (1 / Cmin) (1 / 2 : ℝ) (by norm_num) 1
  refine ⟨max (max N₁ N₂) (max N₃ N₄) + 4,
      fun N hN δ hδ n i hn hi st hgood A B hAB hA hB x hx ↦ ?_⟩
  have hN4 : 4 ≤ N := by omega
  have hN_pos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog_ge1 : 1 ≤ Real.log (N : ℝ) := by
    have hexp : Real.exp 1 ≤ (N : ℝ) :=
      Real.exp_one_lt_d9.le.trans (by linarith [show (4 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN4])
    simpa using Real.log_le_log (Real.exp_pos 1) hexp
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by
    have hN4_le : N₄ ≤ N := by omega
    have h1 := mul_le_mul_of_nonneg_left (hN₄ hN4_le) hCmin.le
    rw [← mul_assoc, mul_one_div_cancel hCmin.ne', one_mul, pow_one, ← Real.sqrt_eq_rpow] at h1
    have h2 : Real.sqrt (N : ℝ) ≤ Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) :=
      Real.sqrt_le_sqrt (le_mul_of_one_le_right hN_pos.le hlog_ge1)
    exact hlog_ge1.trans (h1.trans ((mul_le_mul_of_nonneg_left h2 hCmin.le).trans hn))
  let P_x1 : StepCoin st → Prop := fun z ↦
    (#(linkEdgesBetween st.openEdges A B x) : ℝ) *
        (qTraj N (i + 1) / qTraj N i - 8 * (sigmaParam N) ^ (3 / 2 : ℝ) * qTraj N i) -
      55 * sigmaParam N * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) * (n : ℝ) ≤
        x1Count st A B x z ∧
    x1Count st A B x z ≤
      (#(linkEdgesBetween st.openEdges A B x) : ℝ) * (qTraj N (i + 1) / qTraj N i)
  have hsub : {z : StepCoin st | ¬ (P_x1 z ∧ eventN N (i + 1) (coinToNextState st z))} ⊆
      {z : StepCoin st | ¬ P_x1 z ∧ eventN N (i + 1) (coinToNextState st z)} ∪
        {z : StepCoin st | ¬ eventN N (i + 1) (coinToNextState st z)} := by
    intro z hz
    rw [Set.mem_ofPred_eq] at hz
    by_cases hN_z : eventN N (i + 1) (coinToNextState st z)
    · exact Or.inl ⟨fun hp ↦ hz ⟨hp, hN_z⟩, hN_z⟩
    · exact Or.inr hN_z
  have hset_eq : {z : StepCoin st | ¬ (
        (#(linkEdgesBetween st.openEdges A B x) : ℝ) *
            (qTraj N (i + 1) / qTraj N i - 8 * (sigmaParam N) ^ (3 / 2 : ℝ) * qTraj N i) -
          55 * sigmaParam N * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) * (n : ℝ) ≤
            x1Count st A B x z ∧
        x1Count st A B x z ≤
          (#(linkEdgesBetween st.openEdges A B x) : ℝ) * (qTraj N (i + 1) / qTraj N i) ∧
        eventN N (i + 1) (coinToNextState st z))} =
      {z : StepCoin st | ¬ (P_x1 z ∧ eventN N (i + 1) (coinToNextState st z))} := by
    ext z; simp only [Set.mem_ofPred_eq, P_x1, and_assoc]
  rw [hset_eq]
  have hN1_le : N₁ ≤ N := by omega
  have hN2_le : N₂ ≤ N := by omega
  have hN3_le : N₃ ≤ N := by omega
  have hb1 := hN₁ hN1_le ⟨hβ0.le, hβ1⟩ hδ hn hi.le hgood hAB hA hB x hx
  have hb2 := hN₂ hN2_le hδ.1 hi hgood
  have hexp_le : Real.exp (-(1 / 1376 : ℝ) * (n : ℝ) * (Real.log (N : ℝ)) ^ 3) ≤
      (N : ℝ) ^ (-((K + 1 : ℕ) : ℝ)) := by
    have hlog_nn : 0 ≤ (Real.log (N : ℝ)) ^ 3 := by positivity
    have hexp1 : Real.exp (-(1 / 1376 : ℝ) * (n : ℝ) * (Real.log (N : ℝ)) ^ 3) ≤
        Real.exp (-(1 / 1376 : ℝ) * (Real.log (N : ℝ)) ^ (3 : ℝ)) := by
      rw [Real.rpow_ofNat]
      refine Real.exp_le_exp.mpr ?_
      nlinarith [mul_le_mul_of_nonneg_right hn_ge1 hlog_nn]
    exact hexp1.trans (hN₃ hN3_le)
  have h_inv : (N : ℝ) ^ (-((K + 1 : ℕ) : ℝ)) = (N : ℝ)⁻¹ * (N : ℝ) ^ (-(K : ℝ)) := by
    rw [show -((K + 1 : ℕ) : ℝ) = (-1 : ℝ) + -(K : ℝ) by push_cast; ring,
      Real.rpow_add hN_pos, Real.rpow_neg_one]
  have h3_inv : 3 * (N : ℝ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hN_pos]; exact_mod_cast (by omega : 3 ≤ N)
  calc (stepCoinMeasure N i st).real
        {z | ¬ (P_x1 z ∧ eventN N (i + 1) (coinToNextState st z))}
      ≤ (stepCoinMeasure N i st).real
          {z | ¬ P_x1 z ∧ eventN N (i + 1) (coinToNextState st z)} +
        (stepCoinMeasure N i st).real
          {z | ¬ eventN N (i + 1) (coinToNextState st z)} :=
        (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _)
    _ ≤ 2 * (N : ℝ) ^ (-((K + 1 : ℕ) : ℝ)) + (N : ℝ) ^ (-((K + 1 : ℕ) : ℝ)) := by
        linarith [hb1, hb2, hexp_le]
    _ = (3 * (N : ℝ)⁻¹) * (N : ℝ) ^ (-(K : ℝ)) := by rw [h_inv]; ring
    _ ≤ (N : ℝ) ^ (-(K : ℝ)) :=
        mul_le_of_le_one_left (Real.rpow_nonneg hN_pos.le _) h3_inv

end X1Step

end Papers.arxiv_2504_06076
