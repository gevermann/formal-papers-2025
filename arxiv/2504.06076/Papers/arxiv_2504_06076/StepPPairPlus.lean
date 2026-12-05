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

public import Papers.arxiv_2504_06076.StepNP

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# One-Step High-Probability Bounds for $\widetilde{\mathcal{P}}_{i+1}$ and $\mathcal{P}_{i+1}^+$

This module formalizes, in Lean with standard axioms, the one-step conditional high-probability
bounds on $\neg \widetilde{\mathcal{P}}_{i+1}$ (`¬ eventPPair`) and $\neg \mathcal{P}_{i+1}^+$
(`¬ eventPPlus`, Section 7.3) for Dhruv Mubayi and Nicholas Spanier,
*"$K_4^-$-free triple systems without large stars in the complement"* (`arXiv:2504.06076v1`).

## Main declarations

- **Section 7.2a (`¬ eventPPair`)**:
  `stepCoin_not_eventPPair_le`, `stepCoin_not_eventPPair_le_rpow`,
  `cond_real_not_eventPPair_le`, `cond_real_not_eventPPair_le_rpow`.
- **Section 7.3 (`¬ eventPPlus`)**:
  `setU_coinToNextState_sdiff_subset`, `setU_subset_inter_pairNeighbors`,
  `eventPPlus_of_eventPPair`, `stepCoin_not_eventPPlus_le`,
  `stepCoin_not_eventPPlus_le_rpow`, `cond_real_not_eventPPlus_le`,
  `cond_real_not_eventPPlus_le_rpow`.

## Source correspondence

- Section 5 (`main.tex` line 515 repair) & Section 7.2 (`main.tex` lines 729–751):
  `stepCoin_not_eventPPair_le`, `cond_real_not_eventPPair_le`.
- Section 7.3 (`main.tex` lines 948–990): `setU_coinToNextState_sdiff_subset`,
  `stepCoin_not_eventPPlus_le`, `cond_real_not_eventPPlus_le`.

## Formalization Notes

None in Section 7.3 beyond the transposed upper-tail Chernoff denominator from Theorem 6 (repaired
and documented with a counterexample in `Concentration.lean`).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2504_06076

/-! ### 1. Section 7.2a: One-Step Bound on `¬ eventPPair N (i + 1)` -/

section BoundEventPPair

private lemma pairNeighbors_union {V : Type*} [DecidableEq V]
    (F₁ F₂ : Finset (Finset V)) (u v : V) :
    pairNeighbors (F₁ ∪ F₂) u v = pairNeighbors F₁ u v ∪ pairNeighbors F₂ u v := by
  ext w; simp only [mem_union, mem_pairNeighbors_iff]; tauto

private lemma prod_eq_zero_or_one_of_bernoulliCoord {J : Type*}
    (K : Finset J) (z : J → Bool) :
    (∏ j ∈ K, bernoulliCoord j z = 0) ∨ (∏ j ∈ K, bernoulliCoord j z = 1) := by
  classical
  induction K using Finset.induction_on with
  | empty => exact Or.inr Finset.prod_empty
  | @insert j K₀ hj ih =>
    rw [Finset.prod_insert hj]
    rcases bernoulliCoord_eq_zero_or_one j z with h0 | h1 <;> rcases ih with hK0 | hK1
    · exact Or.inl (by simp [h0, hK0])
    · exact Or.inl (by simp [h0, hK1])
    · exact Or.inl (by simp [h1, hK0])
    · exact Or.inr (by simp [h1, hK1])

private lemma two_lt_log_of_nine_le {N : ℕ} (hN : 9 ≤ N) : 2 < Real.log (N : ℝ) := by
  have hexp2 : Real.exp 2 < (N : ℝ) := by
    have h1 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_one_lt_three, Real.exp_pos 1,
      show (9 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN]
  simpa using Real.log_lt_log (Real.exp_pos 2) hexp2

private lemma three_mul_log_sq_le_log_pow_nine {N : ℕ} (hN : 33 ≤ N) :
    3 * (Real.log (N : ℝ)) ^ 2 ≤ (Real.log (N : ℝ)) ^ 9 := by
  have h3 : 3 ≤ Real.log (N : ℝ) := by
    have hN33 : (33 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hexp3 : Real.exp 3 < (N : ℝ) := by
      have h1 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add, ← Real.exp_add]; norm_num
      nlinarith [Real.exp_one_lt_three, Real.exp_pos 1]
    simpa using (Real.log_lt_log (Real.exp_pos 3) hexp3).le
  have hlog_ge3 : 3 ≤ (Real.log (N : ℝ)) ^ 7 := h3.trans (le_self_pow₀ (by linarith) (by omega))
  calc
    3 * (Real.log (N : ℝ)) ^ 2 ≤ (Real.log (N : ℝ)) ^ 7 * (Real.log (N : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_right hlog_ge3 (sq_nonneg _)
    _ = (Real.log (N : ℝ)) ^ 9 := by ring

private lemma mem_inter_pairNeighbors_next_picked {N : ℕ} {st : NibbleState N}
    {z : StepCoin st} {u₁ v₁ u₂ v₂ w : Fin N}
    (hne : ({u₁, v₁} : Finset (Fin N)) ≠ {u₂, v₂})
    (hw_next : w ∈ pairNeighbors (coinToNextState st z).picked u₁ v₁ ∩
      pairNeighbors (coinToNextState st z).picked u₂ v₂)
    (hw_old : w ∉ pairNeighbors st.picked u₁ v₁ ∩ pairNeighbors st.picked u₂ v₂) :
    (w ∈ pairNeighbors st.picked u₁ v₁ ∧ w ∈ pairNeighbors (gammaFromCoin st z) u₂ v₂) ∨
    (w ∈ pairNeighbors (gammaFromCoin st z) u₁ v₁ ∧ w ∈ pairNeighbors st.picked u₂ v₂) ∨
    (w ∈ pairNeighbors (gammaFromCoin st z) u₁ v₁ ∧
      w ∈ pairNeighbors (gammaFromCoin st z) u₂ v₂ ∧
      tripleEdge u₁ v₁ w ≠ tripleEdge u₂ v₂ w) := by
  rw [coinToNextState_picked] at hw_next
  rcases mem_inter.mp hw_next with ⟨h1, h2⟩
  rw [pairNeighbors_union, mem_union] at h1 h2
  have hdisj : tripleEdge u₁ v₁ w ≠ tripleEdge u₂ v₂ w := by
    intro heq
    have hw1 : w ≠ u₁ ∧ w ≠ v₁ := by
      rcases h1 with h1' | h1'
      · exact ⟨(mem_pairNeighbors_iff.mp h1').2.1, (mem_pairNeighbors_iff.mp h1').2.2.1⟩
      · exact ⟨(mem_pairNeighbors_iff.mp h1').2.1, (mem_pairNeighbors_iff.mp h1').2.2.1⟩
    have hw2 : w ≠ u₂ ∧ w ≠ v₂ := by
      rcases h2 with h2' | h2'
      · exact ⟨(mem_pairNeighbors_iff.mp h2').2.1, (mem_pairNeighbors_iff.mp h2').2.2.1⟩
      · exact ⟨(mem_pairNeighbors_iff.mp h2').2.1, (mem_pairNeighbors_iff.mp h2').2.2.1⟩
    apply hne
    have hx_eq : ∀ x : Fin N, x = u₁ ∨ x = v₁ ∨ x = w ↔ x = u₂ ∨ x = v₂ ∨ x = w := fun x ↦ by
      simpa [tripleEdge_def, mem_insert, mem_singleton] using Finset.ext_iff.mp heq x
    ext x
    simp only [mem_insert, mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · rcases (hx_eq x).mp (Or.inl rfl) with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd h hw1.1.symm
      · rcases (hx_eq x).mp (Or.inr (Or.inl rfl)) with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd h hw1.2.symm
    · rintro (rfl | rfl)
      · rcases (hx_eq x).mpr (Or.inl rfl) with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd h hw2.1.symm
      · rcases (hx_eq x).mpr (Or.inr (Or.inl rfl)) with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd h hw2.2.symm
  rcases h1 with h1p | h1g <;> rcases h2 with h2p | h2g
  · exact absurd (mem_inter.mpr ⟨h1p, h2p⟩) hw_old
  · exact Or.inl ⟨h1p, h2g⟩
  · exact Or.inr (Or.inl ⟨h1g, h2p⟩)
  · exact Or.inr (Or.inr ⟨h1g, h2g, hdisj⟩)

private lemma tripleEdge_cross_impossible {N : ℕ} {u₁ v₁ u₂ v₂ w α : Fin N}
    (huv1 : u₁ ≠ v₁)
    (hne : ({u₁, v₁} : Finset (Fin N)) ≠ {u₂, v₂})
    (hw1 : w ≠ u₁) (hw2 : w ≠ v₁)
    (heq : tripleEdge u₁ v₁ α = tripleEdge u₂ v₂ w) : False := by
  apply hne; ext x
  have hmem_u1 : u₁ ∈ tripleEdge u₂ v₂ w := heq ▸ (by simp [tripleEdge_def])
  have hmem_v1 : v₁ ∈ tripleEdge u₂ v₂ w := heq ▸ (by simp [tripleEdge_def])
  simp only [mem_tripleEdge_iff] at hmem_u1 hmem_v1
  rcases hmem_u1 with rfl | rfl | rfl <;> rcases hmem_v1 with rfl | rfl | rfl
  · exact absurd rfl huv1
  · simp only [mem_insert, mem_singleton]
  · exact absurd rfl hw2.symm
  · simp only [mem_insert, mem_singleton]; tauto
  · exact absurd rfl huv1
  · exact absurd rfl hw2.symm
  · exact absurd rfl hw1.symm
  · exact absurd rfl hw1.symm
  · exact absurd rfl hw1.symm

private lemma stepCoin_not_eventPPair_type1 {N i : ℕ} (hN : 9 ≤ N)
    {st : NibbleState N} (u₁ v₁ u₂ v₂ : Fin N)
    (huv1 : u₁ ≠ v₁) (huv2 : u₂ ≠ v₂)
    (hne : ({u₁, v₁} : Finset (Fin N)) ≠ {u₂, v₂}) :
    (stepCoinMeasure N i st).real
        {z | (Real.log (N : ℝ)) ^ 2 <
          (#((Finset.univ : Finset (Fin N)).filter fun w ↦
            w ∈ pairNeighbors (gammaFromCoin st z) u₁ v₁ ∧
            w ∈ pairNeighbors (gammaFromCoin st z) u₂ v₂ ∧
            tripleEdge u₁ v₁ w ≠ tripleEdge u₂ v₂ w) : ℝ)} ≤
      Real.exp (-(Real.log (N : ℝ)) ^ 2 / 4) := by
  classical
  have hN3 : 3 ≤ N := by omega
  let L : Finset (Fin N) := Finset.univ.filter fun w ↦
    w ≠ u₁ ∧ w ≠ v₁ ∧ w ≠ u₂ ∧ w ≠ v₂ ∧
    tripleEdge u₁ v₁ w ∈ st.openEdges ∧ tripleEdge u₂ v₂ w ∈ st.openEdges ∧
    tripleEdge u₁ v₁ w ≠ tripleEdge u₂ v₂ w
  let S : Fin N → Finset (↥st.openEdges ⊕ ↥st.openEdges) := fun w ↦
    if hw : w ∈ L then
      let hw' := (mem_filter.mp hw).2
      {Sum.inl ⟨tripleEdge u₁ v₁ w, hw'.2.2.2.2.1⟩,
       Sum.inl ⟨tripleEdge u₂ v₂ w, hw'.2.2.2.2.2.1⟩}
    else ∅
  have hS_disj : (L : Set (Fin N)).PairwiseDisjoint S := by
    intro α hα w hw haw
    change Disjoint (S α) (S w)
    rw [disjoint_left]
    intro j hj1 hj2
    have hα' := (mem_filter.mp hα).2
    have hw' := (mem_filter.mp hw).2
    rw [show S α = {Sum.inl ⟨tripleEdge u₁ v₁ α, hα'.2.2.2.2.1⟩,
        Sum.inl ⟨tripleEdge u₂ v₂ α, hα'.2.2.2.2.2.1⟩} from dite_eq_left hα] at hj1
    rw [show S w = {Sum.inl ⟨tripleEdge u₁ v₁ w, hw'.2.2.2.2.1⟩,
        Sum.inl ⟨tripleEdge u₂ v₂ w, hw'.2.2.2.2.2.1⟩} from dite_eq_left hw] at hj2
    simp only [mem_insert, mem_singleton] at hj1 hj2
    have hinj_1 : tripleEdge u₁ v₁ α = tripleEdge u₁ v₁ w → α = w := fun heq ↦ by
      have hmem : α ∈ tripleEdge u₁ v₁ w := heq ▸ (by simp [tripleEdge_def])
      simp only [mem_tripleEdge_iff] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact absurd rfl hα'.1
      · exact absurd rfl hα'.2.1
      · rfl
    have hinj_2 : tripleEdge u₂ v₂ α = tripleEdge u₂ v₂ w → α = w := fun heq ↦ by
      have hmem : α ∈ tripleEdge u₂ v₂ w := heq ▸ (by simp [tripleEdge_def])
      simp only [mem_tripleEdge_iff] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact absurd rfl hα'.2.2.1
      · exact absurd rfl hα'.2.2.2.1
      · rfl
    rcases hj1 with rfl | rfl <;> rcases hj2 with hEq | hEq
    · exact haw (hinj_1 (congrArg Subtype.val (Sum.inl.inj hEq)))
    · exact tripleEdge_cross_impossible huv1 hne hw'.1 hw'.2.1
        (congrArg Subtype.val (Sum.inl.inj hEq))
    · exact tripleEdge_cross_impossible huv2 hne.symm hw'.2.2.1 hw'.2.2.2.1
        (congrArg Subtype.val (Sum.inl.inj hEq))
    · exact haw (hinj_2 (congrArg Subtype.val (Sum.inl.inj hEq)))
  let ind : Fin N → StepCoin st → ℝ := fun w z ↦
    if hw : w ∈ L then ∏ j ∈ S w, bernoulliCoord j z else 0
  have hindep_sub : iIndepFun (fun (w : ↥L) z ↦ ind w.1 z) (stepCoinMeasure N i st) := by
    rw [stepCoinMeasure_def]
    exact iIndepFun_comp_disjoint_coords_bernoulli (stepCoinParam N i st) S hS_disj ind
      fun w hw z z' hzz ↦ by
        simp only [ind, dite_eq_left hw]
        exact Finset.prod_congr rfl fun j hj ↦ by
          simp only [bernoulliCoord_apply, hzz j hj]
  have hmean_w : ∀ w : ↥L,
      (stepCoinMeasure N i st)[ind w.1] = (probParam N) ^ 2 := fun w ↦ by
    have hwL : w.1 ∈ L := w.2
    have hw' := (mem_filter.mp hwL).2
    have h12 : (Sum.inl ⟨tripleEdge u₁ v₁ w.1, hw'.2.2.2.2.1⟩ :
          ↥st.openEdges ⊕ ↥st.openEdges) ≠
        Sum.inl ⟨tripleEdge u₂ v₂ w.1, hw'.2.2.2.2.2.1⟩ := fun heq ↦
      hw'.2.2.2.2.2.2 (congrArg Subtype.val (Sum.inl.inj heq))
    have hind_eq : (fun z : StepCoin st ↦ ind w.1 z) = fun z ↦
        ∏ j ∈ ({Sum.inl ⟨tripleEdge u₁ v₁ w.1, hw'.2.2.2.2.1⟩,
          Sum.inl ⟨tripleEdge u₂ v₂ w.1, hw'.2.2.2.2.2.1⟩} :
            Finset (↥st.openEdges ⊕ ↥st.openEdges)), bernoulliCoord j z := by
      funext z; simp only [ind, dite_eq_left hwL, S]
    change (stepCoinMeasure N i st)[fun z ↦ ind w.1 z] = (probParam N) ^ 2
    rw [hind_eq, stepCoinMeasure_def, integral_prod_bernoulliCoord,
      Finset.prod_pair h12, coe_stepCoinParam_inl hN3, coe_stepCoinParam_inl hN3, sq]
  have hsum_mean : ∑ w : ↥L, (stepCoinMeasure N i st)[ind w.1] ≤
      (sigmaParam N) ^ 2 := by
    simp_rw [hmean_w, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    have hL_le : (#L : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (card_filter_le Finset.univ _).trans_eq (card_fin N)
    have h1 := mul_le_mul_of_nonneg_right hL_le (sq_nonneg (probParam N))
    have hN_ne : (N : ℝ) ≠ 0 := by positivity
    have halg : (N : ℝ) * (probParam N) ^ 2 = (sigmaParam N) ^ 2 := by
      rw [probParam_def, div_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
      field_simp [hN_ne]
    exact h1.trans_eq halg
  have hsum_mean_le_1 : ∑ w : ↥L, (stepCoinMeasure N i st)[ind w.1] ≤ 1 := by
    have hσ1 := (sigmaParam_lt_one hN3).le
    have hσ0 := sigmaParam_nonneg N
    exact hsum_mean.trans (by nlinarith)
  set μ_up : ℝ := 1
  set t : ℝ := (Real.log (N : ℝ)) ^ 2 - 1
  have hlog_gt2 : 2 < Real.log (N : ℝ) := two_lt_log_of_nine_le hN
  have ht_nn : 0 ≤ t := by dsimp [t]; nlinarith
  have hcher := (chernoff_bernoulli_upper_of_mean_le hindep_sub (s := Finset.univ)
    (fun _ _ ↦ Measurable.of_discrete.aemeasurable)
    (fun w _ ↦ Filter.Eventually.of_forall fun z ↦ by
      simp only [ind, dite_eq_left w.2]
      exact prod_eq_zero_or_one_of_bernoulliCoord (S w.1) z)
    hsum_mean_le_1 ht_nn).2
  have hset_sub : ({z : StepCoin st | (Real.log (N : ℝ)) ^ 2 <
        (#((Finset.univ : Finset (Fin N)).filter fun w ↦
          w ∈ pairNeighbors (gammaFromCoin st z) u₁ v₁ ∧
          w ∈ pairNeighbors (gammaFromCoin st z) u₂ v₂ ∧
          tripleEdge u₁ v₁ w ≠ tripleEdge u₂ v₂ w) : ℝ)} : Set _) ⊆
      {z | μ_up + t ≤ ∑ w : ↥L, ind w.1 z} := by
    intro z hz
    simp only [Set.mem_ofPred_eq] at hz ⊢
    have hfilt_sub : (Finset.univ : Finset (Fin N)).filter (fun w ↦
          w ∈ pairNeighbors (gammaFromCoin st z) u₁ v₁ ∧
          w ∈ pairNeighbors (gammaFromCoin st z) u₂ v₂ ∧
          tripleEdge u₁ v₁ w ≠ tripleEdge u₂ v₂ w) ⊆
        L.filter (fun w ↦ ind w z = 1) := by
      intro w hw
      rcases mem_filter.mp hw with ⟨_, hw1, hw2, hte⟩
      rcases mem_pairNeighbors_iff.mp hw1 with ⟨_, hwu1, hwv1, h1g⟩
      rcases mem_pairNeighbors_iff.mp hw2 with ⟨_, hwu2, hwv2, h2g⟩
      rcases mem_gammaFromCoin_iff.mp h1g with ⟨he1O, hz1⟩
      rcases mem_gammaFromCoin_iff.mp h2g with ⟨he2O, hz2⟩
      have hwL : w ∈ L := mem_filter.mpr ⟨mem_univ w, hwu1, hwv1, hwu2, hwv2,
        by simpa [tripleEdge_def] using he1O, by simpa [tripleEdge_def] using he2O, hte⟩
      refine mem_filter.mpr ⟨hwL, ?_⟩
      simp only [ind, dite_eq_left hwL, S]
      refine Finset.prod_eq_one fun j hj ↦ ?_
      rcases mem_insert.mp hj with rfl | hj'
      · simp [bernoulliCoord_apply, tripleEdge_def, hz1]
      · rw [mem_singleton.mp hj']; simp [bernoulliCoord_apply, tripleEdge_def, hz2]
    have hcard_le : (#((Finset.univ : Finset (Fin N)).filter fun w ↦
          w ∈ pairNeighbors (gammaFromCoin st z) u₁ v₁ ∧
          w ∈ pairNeighbors (gammaFromCoin st z) u₂ v₂ ∧
          tripleEdge u₁ v₁ w ≠ tripleEdge u₂ v₂ w) : ℝ) ≤
        ∑ w : ↥L, ind w.1 z := by
      have h1 : (#((Finset.univ : Finset (Fin N)).filter fun w ↦
            w ∈ pairNeighbors (gammaFromCoin st z) u₁ v₁ ∧
            w ∈ pairNeighbors (gammaFromCoin st z) u₂ v₂ ∧
            tripleEdge u₁ v₁ w ≠ tripleEdge u₂ v₂ w) : ℝ) ≤
          (#(L.filter fun w ↦ ind w z = 1) : ℝ) := by
        exact_mod_cast card_le_card hfilt_sub
      rw [Finset.sum_coe_sort L (fun w ↦ ind w z)]
      have hsum_ge : (#(L.filter fun w ↦ ind w z = 1) : ℝ) ≤ ∑ w ∈ L, ind w z := by
        rw [card_filter, Nat.cast_sum]
        refine Finset.sum_le_sum fun w hw ↦ ?_
        by_cases heq1 : ind w z = 1
        · rw [ite_eq_left heq1, heq1]; norm_num
        · rw [ite_eq_right heq1, Nat.cast_zero]
          dsimp only [ind]; rw [dite_eq_left hw]
          exact Finset.prod_nonneg fun j _ ↦ (bernoulliCoord_mem_Icc j z).1
      exact h1.trans hsum_ge
    have heq_rhs : μ_up + t = (Real.log (N : ℝ)) ^ 2 := by dsimp [μ_up, t]; ring
    linarith
  refine (measureReal_mono hset_sub).trans (hcher.trans (Real.exp_le_exp.mpr ?_))
  have hL2 : 4 < (Real.log (N : ℝ)) ^ 2 := by nlinarith
  dsimp [μ_up, t]
  have hden_pos : 0 < 2 * (1 + ((Real.log (N : ℝ)) ^ 2 - 1)) := by linarith
  rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 4)]
  nlinarith [sq_nonneg ((Real.log (N : ℝ)) ^ 2 - 2)]

/-- Single-coordinate Chernoff tail bound on `#(F.filter fun w ↦ w ≠ u₂ ∧ w ≠ v₂ ∧
tripleEdge u₂ v₂ w ∈ gammaFromCoin st z)` whenever `#F ≤ 2 π_i √N`. -/
private lemma stepCoin_filter_tripleEdge_mem_gamma_le {β : ℝ} (hβ : β ≤ 1) {N i : ℕ}
    (hN : 33 ≤ N) (hi : i ≤ stepCount β N) {st : NibbleState N}
    (F : Finset (Fin N)) (u₂ v₂ : Fin N)
    (hF : (#F : ℝ) ≤ 2 * piTraj N i * Real.sqrt (N : ℝ)) :
    (stepCoinMeasure N i st).real
        {z | (Real.log (N : ℝ)) ^ 2 <
          (#(F.filter fun w ↦
            w ≠ u₂ ∧ w ≠ v₂ ∧ tripleEdge u₂ v₂ w ∈ gammaFromCoin st z) : ℝ)} ≤
      Real.exp (-(Real.log (N : ℝ)) ^ 2 / 4) := by
  classical
  have hN3 : 3 ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hN27 : 27 ≤ N := by omega
  let L : Finset (Fin N) := F.filter fun w ↦
    w ≠ u₂ ∧ w ≠ v₂ ∧ tripleEdge u₂ v₂ w ∈ st.openEdges
  let blk : Fin N → Finset (↥st.openEdges ⊕ ↥st.openEdges) := fun w ↦
    if hw : w ∈ L then
      {Sum.inl ⟨tripleEdge u₂ v₂ w, (mem_filter.mp hw).2.2.2⟩}
    else ∅
  have hdisj_blk : (L : Set (Fin N)).PairwiseDisjoint blk := by
    intro w₁ hw₁ w₂ hw₂ hne
    change Disjoint (blk w₁) (blk w₂)
    rw [disjoint_left]
    intro j hj1 hj2
    have hw1' := (mem_filter.mp hw₁).2
    have hw2' := (mem_filter.mp hw₂).2
    rw [show blk w₁ = {Sum.inl ⟨tripleEdge u₂ v₂ w₁, hw1'.2.2⟩} from dite_eq_left hw₁] at hj1
    rw [show blk w₂ = {Sum.inl ⟨tripleEdge u₂ v₂ w₂, hw2'.2.2⟩} from dite_eq_left hw₂] at hj2
    have hteq : tripleEdge u₂ v₂ w₁ = tripleEdge u₂ v₂ w₂ :=
      congrArg Subtype.val
        (Sum.inl.inj ((mem_singleton.mp hj1).symm.trans (mem_singleton.mp hj2)))
    have hmem : w₁ ∈ tripleEdge u₂ v₂ w₂ := hteq ▸ (by simp [tripleEdge_def])
    simp only [mem_tripleEdge_iff] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact hw1'.1 rfl
    · exact hw1'.2.1 rfl
    · exact hne rfl
  let coord : Fin N → StepCoin st → ℝ := fun w z ↦
    if hw : w ∈ L then
      bernoulliCoord (Sum.inl ⟨tripleEdge u₂ v₂ w, (mem_filter.mp hw).2.2.2⟩) z
    else 0
  have hindep_sub : iIndepFun (fun (w : ↥L) z ↦ coord w.1 z) (stepCoinMeasure N i st) := by
    rw [stepCoinMeasure_def]
    exact iIndepFun_comp_disjoint_coords_bernoulli (stepCoinParam N i st) blk hdisj_blk coord
      fun w hw z z' hzz ↦ by
        simp only [coord, dite_eq_left hw, bernoulliCoord_apply]
        have hmem_blk : Sum.inl ⟨tripleEdge u₂ v₂ w, (mem_filter.mp hw).2.2.2⟩ ∈ blk w := by
          simp [blk, hw]
        rw [hzz _ hmem_blk]
  have hmean_w : ∀ w : ↥L, (stepCoinMeasure N i st)[coord w.1] = probParam N := fun w ↦ by
    simp only [coord, dite_eq_left w.2, stepCoinMeasure_def, integral_bernoulliCoord,
      coe_stepCoinParam_inl hN3]
  have hsum_mean : ∑ w : ↥L, (stepCoinMeasure N i st)[coord w.1] ≤ 1 := by
    simp_rw [hmean_w, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    have hL_card : (#L : ℝ) ≤ (#F : ℝ) := by exact_mod_cast card_filter_le _ _
    have hL_le : (#L : ℝ) ≤ 2 * piTraj N i * Real.sqrt (N : ℝ) := hL_card.trans hF
    have h1 := mul_le_mul_of_nonneg_right hL_le (probParam_nonneg N)
    have hσ0 := sigmaParam_nonneg N
    have hsqrt_σ : Real.sqrt (sigmaParam N) ≤ 1 / 2 := by
      rw [Real.sqrt_le_iff]
      exact ⟨by norm_num, by linarith [six_mul_sigmaParam_le_half hN]⟩
    have hpi_σ := sqrt_sigmaParam_mul_piTraj_le_one hβ hN27 hi
    calc
      (#L : ℝ) * probParam N
        ≤ 2 * piTraj N i * Real.sqrt (N : ℝ) * probParam N := h1
      _ = 2 * piTraj N i * (probParam N * Real.sqrt (N : ℝ)) := by ring
      _ = 2 * piTraj N i * sigmaParam N := by rw [probParam_mul_sqrt hN1]
      _ = 2 * Real.sqrt (sigmaParam N) * (Real.sqrt (sigmaParam N) * piTraj N i) := by
          have hsq : Real.sqrt (sigmaParam N) * Real.sqrt (sigmaParam N) = sigmaParam N :=
            Real.mul_self_sqrt hσ0
          calc
            2 * piTraj N i * sigmaParam N
              = 2 * piTraj N i * (Real.sqrt (sigmaParam N) * Real.sqrt (sigmaParam N)) := by
                  rw [hsq]
            _ = 2 * Real.sqrt (sigmaParam N) * (Real.sqrt (sigmaParam N) * piTraj N i) := by ring
      _ ≤ 2 * (1 / 2) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_σ zero_le_two) hpi_σ
            (mul_nonneg (Real.sqrt_nonneg _) (piTraj_nonneg N i)) (by norm_num)
      _ = 1 := by norm_num
  set μ_up : ℝ := 1
  set t : ℝ := (Real.log (N : ℝ)) ^ 2 - 1
  have hlog_gt2 : 2 < Real.log (N : ℝ) := two_lt_log_of_nine_le (by omega)
  have ht_nn : 0 ≤ t := by dsimp [t]; nlinarith
  have hcher := (chernoff_bernoulli_upper_of_mean_le hindep_sub (s := Finset.univ)
    (fun _ _ ↦ Measurable.of_discrete.aemeasurable)
    (fun w _ ↦ Filter.Eventually.of_forall fun z ↦ by
      simp only [coord, dite_eq_left w.2]
      exact bernoulliCoord_eq_zero_or_one _ z)
    hsum_mean ht_nn).2
  have hset_sub : ({z : StepCoin st | (Real.log (N : ℝ)) ^ 2 <
        (#(F.filter fun w ↦
          w ≠ u₂ ∧ w ≠ v₂ ∧ tripleEdge u₂ v₂ w ∈ gammaFromCoin st z) : ℝ)} : Set _) ⊆
      {z | μ_up + t ≤ ∑ w : ↥L, coord w.1 z} := by
    intro z hz
    simp only [Set.mem_ofPred_eq] at hz ⊢
    have hfilt_sub : (F.filter fun w ↦
          w ≠ u₂ ∧ w ≠ v₂ ∧ tripleEdge u₂ v₂ w ∈ gammaFromCoin st z) ⊆
        L.filter (fun w ↦ coord w z = 1) := by
      intro w hw
      rcases mem_filter.mp hw with ⟨hwF, hwu2, hwv2, h2g⟩
      rcases mem_gammaFromCoin_iff.mp h2g with ⟨he2O, hz2⟩
      have hwL : w ∈ L := mem_filter.mpr ⟨hwF, hwu2, hwv2, he2O⟩
      refine mem_filter.mpr ⟨hwL, ?_⟩
      simp only [coord, dite_eq_left hwL, bernoulliCoord_apply, hz2, ↓reduceIte]
    have hcard_le : (#(F.filter fun w ↦
          w ≠ u₂ ∧ w ≠ v₂ ∧ tripleEdge u₂ v₂ w ∈ gammaFromCoin st z) : ℝ) ≤
        ∑ w : ↥L, coord w.1 z := by
      have h1 : (#(F.filter fun w ↦
            w ≠ u₂ ∧ w ≠ v₂ ∧ tripleEdge u₂ v₂ w ∈ gammaFromCoin st z) : ℝ) ≤
          (#(L.filter fun w ↦ coord w z = 1) : ℝ) := by
        exact_mod_cast card_le_card hfilt_sub
      rw [Finset.sum_coe_sort L (fun w ↦ coord w z)]
      have hsum_ge : (#(L.filter fun w ↦ coord w z = 1) : ℝ) ≤ ∑ w ∈ L, coord w z := by
        rw [card_filter, Nat.cast_sum]
        refine Finset.sum_le_sum fun w hw ↦ ?_
        by_cases heq1 : coord w z = 1
        · rw [ite_eq_left heq1, heq1]; norm_num
        · rw [ite_eq_right heq1, Nat.cast_zero]
          dsimp only [coord]; rw [dite_eq_left hw]
          exact (bernoulliCoord_mem_Icc _ z).1
      exact h1.trans hsum_ge
    have heq_rhs : μ_up + t = (Real.log (N : ℝ)) ^ 2 := by dsimp [μ_up, t]; ring
    linarith
  refine (measureReal_mono hset_sub).trans (hcher.trans (Real.exp_le_exp.mpr ?_))
  have hL2 : 4 < (Real.log (N : ℝ)) ^ 2 := by nlinarith
  dsimp [μ_up, t]
  have hden_pos : 0 < 2 * (1 + ((Real.log (N : ℝ)) ^ 2 - 1)) := by linarith
  rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 4)]
  nlinarith [sq_nonneg ((Real.log (N : ℝ)) ^ 2 - 2)]

private lemma stepCoin_not_eventPPair_type2 {β : ℝ} (hβ : β ≤ 1) {N i : ℕ}
    (hN : 33 ≤ N) (hi : i ≤ stepCount β N) {st : NibbleState N} (u₁ v₁ u₂ v₂ : Fin N)
    (hdeg : (#(pairNeighbors st.picked u₁ v₁) : ℝ) ≤ 2 * piTraj N i * Real.sqrt (N : ℝ)) :
    (stepCoinMeasure N i st).real
        {z | (Real.log (N : ℝ)) ^ 2 <
          (#((pairNeighbors st.picked u₁ v₁).filter fun w ↦
            w ∈ pairNeighbors (gammaFromCoin st z) u₂ v₂) : ℝ)} ≤
      Real.exp (-(Real.log (N : ℝ)) ^ 2 / 4) := by
  refine (measureReal_mono ?_).trans
    (stepCoin_filter_tripleEdge_mem_gamma_le hβ hN hi (pairNeighbors st.picked u₁ v₁) u₂ v₂ hdeg)
  intro z hz
  simp only [Set.mem_ofPred_eq] at hz ⊢
  refine hz.trans_le ?_
  exact_mod_cast card_le_card fun w hw ↦ by
    rcases mem_filter.mp hw with ⟨hwP, hwG⟩
    rcases mem_pairNeighbors_iff.mp hwG with ⟨_, hwu2, hwv2, h2g⟩
    exact mem_filter.mpr ⟨hwP, hwu2, hwv2, by simpa [tripleEdge_def] using h2g⟩

private lemma stepCoin_rpow_of_exp_log_sq_le {β : ℝ} {E : ∀ M, ℕ → NibbleState M → Prop}
    (hstep : ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ ⦃δ : ℝ⦄, 0 ≤ δ → ∀ ⦃n i : ℕ⦄, i < stepCount β N →
      ∀ ⦃st : NibbleState N⦄, StepGoodState δ β n N i st →
        (stepCoinMeasure N i st).real {z | E N (i + 1) (coinToNextState st z)} ≤
          3 * (N : ℝ) ^ 4 * Real.exp (-(Real.log (N : ℝ)) ^ 2 / 4))
    (K : ℕ) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ ⦃δ : ℝ⦄, 0 ≤ δ → ∀ ⦃n i : ℕ⦄, i < stepCount β N →
      ∀ ⦃st : NibbleState N⦄, StepGoodState δ β n N i st →
        (stepCoinMeasure N i st).real {z | E N (i + 1) (coinToNextState st z)} ≤
          (N : ℝ) ^ (-(K : ℝ)) := by
  obtain ⟨N₁, hN₁⟩ := hstep
  obtain ⟨N₂, hN₂⟩ := eventually_exp_neg_log_rpow_le_rpow_neg
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 : ℝ) < 2) (K + 5)
  refine ⟨max N₁ (max N₂ 3), fun N hN δ hδ n i hi st hgood ↦ ?_⟩
  have hN1 : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN2 : N₂ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN3 : 3 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hNpos : 0 < (N : ℝ) := by positivity
  have hexp := hN₂ hN2
  rw [show -(1 / 4 : ℝ) * (Real.log (N : ℝ)) ^ (2 : ℝ) = -(Real.log (N : ℝ)) ^ 2 / 4 by
    rw [Real.rpow_two]; ring] at hexp
  have hbd : 3 * (N : ℝ) ^ 4 * Real.exp (-(Real.log (N : ℝ)) ^ 2 / 4) ≤
      3 * (N : ℝ) ^ (4 : ℝ) * (N : ℝ) ^ (-((K + 5 : ℕ) : ℝ)) := by
    rw [show (N : ℝ) ^ (4 : ℝ) = (N : ℝ) ^ (4 : ℕ) from Real.rpow_natCast (N : ℝ) 4]
    exact mul_le_mul_of_nonneg_left hexp (by positivity)
  have heq : 3 * (N : ℝ) ^ (4 : ℝ) * (N : ℝ) ^ (-((K + 5 : ℕ) : ℝ)) =
      (3 * (N : ℝ)⁻¹) * (N : ℝ) ^ (-(K : ℝ)) := by
    rw [mul_assoc, ← Real.rpow_add hNpos,
      show (4 : ℝ) + -((K + 5 : ℕ) : ℝ) = -(K : ℝ) + (-1 : ℝ) by push_cast; ring,
      Real.rpow_add hNpos, Real.rpow_neg_one]; ring
  have h3N : 3 * (N : ℝ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hNpos]; exact_mod_cast hN3
  exact (hN₁ hN1 hδ hi hgood).trans (hbd.trans (heq.le.trans (mul_le_of_le_one_left
    (Real.rpow_nonneg hNpos.le _) h3N)))

private lemma cond_real_of_stepCoin_le {β : ℝ} (E : ∀ M, ℕ → NibbleState M → Prop)
    (ε : ℕ → ℕ → ℝ) (hε : ∀ N i, 0 ≤ ε N i)
    (hstep : ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ ⦃δ : ℝ⦄, 0 ≤ δ → ∀ ⦃n i : ℕ⦄, i < stepCount β N →
      ∀ ⦃st : NibbleState N⦄, StepGoodState δ β n N i st →
        (stepCoinMeasure N i st).real {z | E N (i + 1) (coinToNextState st z)} ≤ ε N i) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ ⦃δ : ℝ⦄, 0 ≤ δ → ∀ ⦃n i : ℕ⦄,
      ∀ (hi : i < stepCount β N),
      ((nibbleMeasure N (stepCount β N))[|{traj | goodUpTo δ β n N i traj}]).real
          {traj | E N (i + 1) (traj ⟨i + 1, Nat.succ_lt_succ hi⟩)} ≤ ε N i := by
  obtain ⟨N₁, hN₁⟩ := hstep
  refine ⟨N₁, fun N hN δ hδ n i hi ↦ ?_⟩
  exact (cond_real_step_le_of_validTrajectory (N := N) (I := stepCount β N) (i := i) hi
    (A := {traj | goodUpTo δ β n N i traj})
    (fun traj₁ traj₂ h ↦ goodUpTo_depends_le traj₁ traj₂ h)
    (P_st := fun st ↦ StepGoodState δ β n N i st)
    (fun traj htr_val hA ↦ stepGoodState_of_goodUpTo hi.le htr_val hA)
    (B := fun _ st' ↦ E N (i + 1) st')
    (hε N i)
    (fun st _ hgood ↦ hN₁ hN hδ hi hgood)).2

/-- Explicit exponential one-step upper bound on `stepCoinMeasure N i st` for
`¬ eventPPair N (i + 1)`. -/
theorem stepCoin_not_eventPPair_le {β : ℝ} (hβ1 : β ≤ betaZero) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ ⦃δ : ℝ⦄, 0 ≤ δ → ∀ ⦃n i : ℕ⦄, i < stepCount β N →
      ∀ ⦃st : NibbleState N⦄, StepGoodState δ β n N i st →
        (stepCoinMeasure N i st).real {z | ¬ eventPPair N (i + 1) (coinToNextState st z)} ≤
          3 * (N : ℝ) ^ 4 * Real.exp (-(Real.log (N : ℝ)) ^ 2 / 4) := by
  refine ⟨33, fun N hN _ _ _ i hi st hgood ↦ ?_⟩
  have hN9 : 9 ≤ N := by omega
  have hβ_le1 : β ≤ 1 := hβ1.trans betaZero_lt_one.le
  rcases hgood.1 with ⟨_hst, _hN_i, _hP_i, hPPair_i, _⟩
  have hdeg := hgood.2
  have hsub : ({z : StepCoin st | ¬ eventPPair N (i + 1) (coinToNextState st z)} : Set _) ⊆
      ⋃ q : (Fin N × Fin N) × (Fin N × Fin N),
        if q.1.1 ≠ q.1.2 ∧ q.2.1 ≠ q.2.2 ∧ ({q.1.1, q.1.2} : Finset (Fin N)) ≠ {q.2.1, q.2.2}
        then
          ({z | (Real.log (N : ℝ)) ^ 2 <
              (#((pairNeighbors st.picked q.1.1 q.1.2).filter fun w ↦
                w ∈ pairNeighbors (gammaFromCoin st z) q.2.1 q.2.2) : ℝ)} ∪
           {z | (Real.log (N : ℝ)) ^ 2 <
              (#((pairNeighbors st.picked q.2.1 q.2.2).filter fun w ↦
                w ∈ pairNeighbors (gammaFromCoin st z) q.1.1 q.1.2) : ℝ)} ∪
           {z | (Real.log (N : ℝ)) ^ 2 <
              (#((Finset.univ : Finset (Fin N)).filter fun w ↦
                w ∈ pairNeighbors (gammaFromCoin st z) q.1.1 q.1.2 ∧
                w ∈ pairNeighbors (gammaFromCoin st z) q.2.1 q.2.2 ∧
                tripleEdge q.1.1 q.1.2 w ≠ tripleEdge q.2.1 q.2.2 w) : ℝ)})
        else ∅ := by
    intro z hz
    simp only [Set.mem_ofPred_eq, eventPPair_def, not_forall, not_le] at hz
    rcases hz with ⟨u₁, v₁, u₂, v₂, huv1, huv2, hne, hlt⟩
    refine Set.mem_iUnion.mpr ⟨((u₁, v₁), (u₂, v₂)), ?_⟩
    rw [ite_eq_left ⟨huv1, huv2, hne⟩]
    set S_old := pairNeighbors st.picked u₁ v₁ ∩ pairNeighbors st.picked u₂ v₂
    set S_new := pairNeighbors (coinToNextState st z).picked u₁ v₁ ∩
      pairNeighbors (coinToNextState st z).picked u₂ v₂
    set T₁ := (pairNeighbors st.picked u₁ v₁).filter fun w ↦
      w ∈ pairNeighbors (gammaFromCoin st z) u₂ v₂
    set T₂ := (pairNeighbors st.picked u₂ v₂).filter fun w ↦
      w ∈ pairNeighbors (gammaFromCoin st z) u₁ v₁
    set T₃ := (Finset.univ : Finset (Fin N)).filter fun w ↦
      w ∈ pairNeighbors (gammaFromCoin st z) u₁ v₁ ∧
      w ∈ pairNeighbors (gammaFromCoin st z) u₂ v₂ ∧
      tripleEdge u₁ v₁ w ≠ tripleEdge u₂ v₂ w
    have hS_sub : S_new ⊆ S_old ∪ (T₁ ∪ T₂ ∪ T₃) := fun w hw ↦ by
      by_cases hw_old : w ∈ S_old
      · exact mem_union_left _ hw_old
      · rcases mem_inter_pairNeighbors_next_picked hne hw hw_old with h1 | h2 | h3
        · exact mem_union_right _ (mem_union_left _ (mem_union_left _
            (mem_filter.mpr ⟨h1.1, h1.2⟩)))
        · exact mem_union_right _ (mem_union_left _ (mem_union_right _
            (mem_filter.mpr ⟨h2.2, h2.1⟩)))
        · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ w, h3⟩))
    have hcard_le : (#S_new : ℝ) ≤
        (#S_old : ℝ) + ((#T₁ : ℝ) + (#T₂ : ℝ) + (#T₃ : ℝ)) := by
      have h1 : #S_new ≤ #S_old + (#T₁ + #T₂ + #T₃) :=
        (card_le_card hS_sub).trans ((card_union_le _ _).trans
          (Nat.add_le_add_left ((card_union_le _ _).trans
            (Nat.add_le_add_right (card_union_le _ _) _)) _))
      exact_mod_cast h1
    have hS_old_le : (#S_old : ℝ) ≤ (i : ℝ) * (Real.log (N : ℝ)) ^ 9 :=
      hPPair_i u₁ v₁ u₂ v₂ huv1 huv2 hne
    have h9 : ((i + 1 : ℕ) : ℝ) * (Real.log (N : ℝ)) ^ 9 =
        (i : ℝ) * (Real.log (N : ℝ)) ^ 9 + (Real.log (N : ℝ)) ^ 9 := by
      push_cast; ring
    have h32_le_9 := three_mul_log_sq_le_log_pow_nine hN
    have hdiff_gt : 3 * (Real.log (N : ℝ)) ^ 2 < (#T₁ : ℝ) + (#T₂ : ℝ) + (#T₃ : ℝ) := by
      linarith
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnot
    linarith
  refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le _).trans ?_)
  have hterm : ∀ q : (Fin N × Fin N) × (Fin N × Fin N),
      (stepCoinMeasure N i st).real
          (if q.1.1 ≠ q.1.2 ∧ q.2.1 ≠ q.2.2 ∧ ({q.1.1, q.1.2} : Finset (Fin N)) ≠ {q.2.1, q.2.2}
          then
            ({z | (Real.log (N : ℝ)) ^ 2 <
                (#((pairNeighbors st.picked q.1.1 q.1.2).filter fun w ↦
                  w ∈ pairNeighbors (gammaFromCoin st z) q.2.1 q.2.2) : ℝ)} ∪
             {z | (Real.log (N : ℝ)) ^ 2 <
                (#((pairNeighbors st.picked q.2.1 q.2.2).filter fun w ↦
                  w ∈ pairNeighbors (gammaFromCoin st z) q.1.1 q.1.2) : ℝ)} ∪
             {z | (Real.log (N : ℝ)) ^ 2 <
                (#((Finset.univ : Finset (Fin N)).filter fun w ↦
                  w ∈ pairNeighbors (gammaFromCoin st z) q.1.1 q.1.2 ∧
                  w ∈ pairNeighbors (gammaFromCoin st z) q.2.1 q.2.2 ∧
                  tripleEdge q.1.1 q.1.2 w ≠ tripleEdge q.2.1 q.2.2 w) : ℝ)})
          else ∅) ≤
        3 * Real.exp (-(Real.log (N : ℝ)) ^ 2 / 4) := by
    rintro ⟨⟨u₁, v₁⟩, ⟨u₂, v₂⟩⟩
    split_ifs with hq
    · rcases hq with ⟨huv1, huv2, hne⟩
      refine (measureReal_union_le _ _).trans ?_
      refine (add_le_add (measureReal_union_le _ _) le_rfl).trans ?_
      have hb1 := stepCoin_not_eventPPair_type2 hβ_le1 hN hi.le u₁ v₁ u₂ v₂ (hdeg u₁ v₁)
      have hb2 := stepCoin_not_eventPPair_type2 hβ_le1 hN hi.le u₂ v₂ u₁ v₁ (hdeg u₂ v₂)
      have hb3 := stepCoin_not_eventPPair_type1 (i := i) hN9 (st := st) u₁ v₁ u₂ v₂ huv1 huv2 hne
      linarith
    · rw [measureReal_empty]; positivity
  calc
    ∑ q : (Fin N × Fin N) × (Fin N × Fin N), _
      ≤ ∑ _q : (Fin N × Fin N) × (Fin N × Fin N),
          (3 * Real.exp (-(Real.log (N : ℝ)) ^ 2 / 4)) := Finset.sum_le_sum fun q _ ↦ hterm q
    _ = 3 * (N : ℝ) ^ 4 * Real.exp (-(Real.log (N : ℝ)) ^ 2 / 4) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

/-- Polynomial-tail form of `stepCoin_not_eventPPair_le` for any `K : ℕ`. -/
theorem stepCoin_not_eventPPair_le_rpow {β : ℝ} (hβ1 : β ≤ betaZero) (K : ℕ) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ ⦃δ : ℝ⦄, 0 ≤ δ → ∀ ⦃n i : ℕ⦄, i < stepCount β N →
      ∀ ⦃st : NibbleState N⦄, StepGoodState δ β n N i st →
        (stepCoinMeasure N i st).real {z | ¬ eventPPair N (i + 1) (coinToNextState st z)} ≤
          (N : ℝ) ^ (-(K : ℝ)) :=
  stepCoin_rpow_of_exp_log_sq_le (E := fun M j st ↦ ¬ eventPPair M j st)
    (stepCoin_not_eventPPair_le hβ1) K

/-- Conditional probability bound on `nibbleMeasure` for `¬ eventPPair N (i + 1)` given
`goodUpTo δ β n N i`. -/
theorem cond_real_not_eventPPair_le {β : ℝ} (hβ1 : β ≤ betaZero) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ ⦃δ : ℝ⦄, 0 ≤ δ → ∀ ⦃n i : ℕ⦄,
      ∀ (hi : i < stepCount β N),
      ((nibbleMeasure N (stepCount β N))[|{traj | goodUpTo δ β n N i traj}]).real
          {traj | ¬ eventPPair N (i + 1) (traj ⟨i + 1, Nat.succ_lt_succ hi⟩)} ≤
        3 * (N : ℝ) ^ 4 * Real.exp (-(Real.log (N : ℝ)) ^ 2 / 4) :=
  cond_real_of_stepCoin_le (fun M j st ↦ ¬ eventPPair M j st)
    (fun N _ ↦ 3 * (N : ℝ) ^ 4 * Real.exp (-(Real.log (N : ℝ)) ^ 2 / 4))
    (fun _ _ ↦ by positivity) (stepCoin_not_eventPPair_le hβ1)

/-- Polynomial-tail conditional probability bound on `nibbleMeasure` for `¬ eventPPair N (i + 1)`
given `goodUpTo δ β n N i`. -/
theorem cond_real_not_eventPPair_le_rpow {β : ℝ} (hβ1 : β ≤ betaZero) (K : ℕ) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ ⦃δ : ℝ⦄, 0 ≤ δ → ∀ ⦃n i : ℕ⦄,
      ∀ (hi : i < stepCount β N),
      ((nibbleMeasure N (stepCount β N))[|{traj | goodUpTo δ β n N i traj}]).real
          {traj | ¬ eventPPair N (i + 1) (traj ⟨i + 1, Nat.succ_lt_succ hi⟩)} ≤
        (N : ℝ) ^ (-(K : ℝ)) :=
  cond_real_of_stepCoin_le (fun M j st ↦ ¬ eventPPair M j st)
    (fun N _ ↦ (N : ℝ) ^ (-(K : ℝ)))
    (fun N _ ↦ Real.rpow_nonneg (Nat.cast_nonneg N) _) (stepCoin_not_eventPPair_le_rpow hβ1 K)

end BoundEventPPair

/-! ### 2. Section 7.3: Decomposition and One-Step Bound on `¬ eventPPlus N (i + 1)` -/

section BoundEventPPlus

/-- Step-increment decomposition for `setU`: every new vertex
`z ∈ setU (coinToNextState st c) x u v w \ setU st x u v w` falls into one of the three pieces
`U₁ = {z ∈ R_i(x, uv) ∩ S_i(u, xw) | xvz ∈ Γ_{i+1}}`,
`U₂ = {z ∈ S_i(x, uv) ∩ R_i(u, xw) | uwz ∈ Γ_{i+1}}`, or
`U₃ = {z ∈ R_i(x, uv) ∩ R_i(u, xw) | xvz, uwz ∈ Γ_{i+1}}`. -/
theorem setU_coinToNextState_sdiff_subset {N : ℕ} {st : NibbleState N}
    (c : StepCoin st) (x u v w : Fin N) :
    setU (coinToNextState st c) x u v w \ setU st x u v w ⊆
      ((setR st x u v ∩ setS st u x w).filter
          fun z ↦ tripleEdge x v z ∈ gammaFromCoin st c) ∪
      ((setS st x u v ∩ setR st u x w).filter
          fun z ↦ tripleEdge u w z ∈ gammaFromCoin st c) ∪
      ((setR st x u v ∩ setR st u x w).filter
          fun z ↦ tripleEdge x v z ∈ gammaFromCoin st c ∧
            tripleEdge u w z ∈ gammaFromCoin st c) := by
  intro z hz
  rcases mem_sdiff.mp hz with ⟨hz_next, hz_old⟩
  rcases mem_setU_iff.mp hz_next with ⟨hz_not, hxuv, hxuw, hxuz, hxvz_next, huwz_next⟩
  have hsub_open : (coinToNextState st c).openEdges ⊆ st.openEdges := by
    rw [coinToNextState_openEdges]; exact sdiff_subset
  have hxuv_O : tripleEdge x u v ∈ st.openEdges := hsub_open hxuv
  have hxuw_O : tripleEdge x u w ∈ st.openEdges := hsub_open hxuw
  have hxuz_O : tripleEdge x u z ∈ st.openEdges := hsub_open hxuz
  have huxz_O : tripleEdge u x z ∈ st.openEdges := by
    rwa [tripleEdge_comm12] at hxuz_O
  have hz_not_uvx : z ∉ ({u, v, x} : Finset (Fin N)) := by
    intro h; apply hz_not
    simp only [mem_insert, mem_singleton] at h ⊢; tauto
  have hz_not_xwu : z ∉ ({x, w, u} : Finset (Fin N)) := by
    intro h; apply hz_not
    simp only [mem_insert, mem_singleton] at h ⊢; tauto
  rw [coinToNextState_picked, mem_union] at hxvz_next huwz_next
  rcases hxvz_next with hxvz_P | hxvz_G <;> rcases huwz_next with huwz_P | huwz_G
  · exact absurd (mem_setU_iff.mpr ⟨hz_not, hxuv_O, hxuw_O, hxuz_O, hxvz_P, huwz_P⟩) hz_old
  · refine mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_inter.mpr ⟨?_, ?_⟩, huwz_G⟩))
    · exact mem_setS_iff.mpr ⟨hz_not_uvx, Or.inl ⟨hxuz_O, hxvz_P⟩⟩
    · exact mem_setR_iff.mpr ⟨hz_not_xwu, huxz_O, gammaFromCoin_subset st c huwz_G⟩
  · refine mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_inter.mpr ⟨?_, ?_⟩, hxvz_G⟩))
    · exact mem_setR_iff.mpr ⟨hz_not_uvx, hxuz_O, gammaFromCoin_subset st c hxvz_G⟩
    · exact mem_setS_iff.mpr ⟨hz_not_xwu, Or.inl ⟨huxz_O, huwz_P⟩⟩
  · refine mem_union_right _ (mem_filter.mpr ⟨mem_inter.mpr ⟨?_, ?_⟩, hxvz_G, huwz_G⟩)
    · exact mem_setR_iff.mpr ⟨hz_not_uvx, hxuz_O, gammaFromCoin_subset st c hxvz_G⟩
    · exact mem_setR_iff.mpr ⟨hz_not_xwu, huxz_O, gammaFromCoin_subset st c huwz_G⟩

/-- Structural inclusion: on any valid state `st`, every element of `setU st x u v w` lies in
`pairNeighbors st.picked x v ∩ pairNeighbors st.picked u w`, and when `setU st x u v w` is
nonempty we also have `x ≠ v`, `u ≠ w`, and `{x, v} ≠ {u, w}`. -/
theorem setU_subset_inter_pairNeighbors {N : ℕ} {st : NibbleState N}
    (hst : IsValidState N st) (x u v w : Fin N) :
    setU st x u v w ⊆ pairNeighbors st.picked x v ∩ pairNeighbors st.picked u w := by
  intro z hz
  rcases mem_setU_iff.mp hz with ⟨hz_not, hxuv_O, hxuw_O, _, hxvz_P, huwz_P⟩
  rcases card_tripleEdge_eq_three_iff.mp (mem_allTriples_iff.mp (hst.openEdges_subset hxuv_O)) with
    ⟨_, hxv, _⟩
  rcases card_tripleEdge_eq_three_iff.mp (mem_allTriples_iff.mp (hst.openEdges_subset hxuw_O)) with
    ⟨_, _, huw⟩
  simp only [mem_insert, mem_singleton, not_or] at hz_not
  exact mem_inter.mpr
    ⟨mem_pairNeighbors_iff.mpr ⟨hxv, hz_not.1, hz_not.2.2.1,
       by simpa [tripleEdge_def] using hxvz_P⟩,
     mem_pairNeighbors_iff.mpr ⟨huw, hz_not.2.1, hz_not.2.2.2,
       by simpa [tripleEdge_def] using huwz_P⟩⟩

/-- Deterministic implication `\widetilde{\mathcal{P}}_i \Rightarrow \mathcal{P}_i^+` on any valid
nibble state `st`. -/
theorem eventPPlus_of_eventPPair {N i : ℕ} {st : NibbleState N}
    (hst : IsValidState N st) (hPPair : eventPPair N i st) :
    eventPPlus N i st := by
  rw [eventPPlus_def]
  intro x u v w
  by_cases hne_U : (setU st x u v w).Nonempty
  · obtain ⟨z₀, hz₀⟩ := hne_U
    rcases mem_setU_iff.mp hz₀ with ⟨_, hxuv_O, hxuw_O, _⟩
    rcases card_tripleEdge_eq_three_iff.mp (mem_allTriples_iff.mp (hst.openEdges_subset hxuv_O))
      with ⟨hxu, hxv, huv⟩
    rcases card_tripleEdge_eq_three_iff.mp (mem_allTriples_iff.mp (hst.openEdges_subset hxuw_O))
      with ⟨_, _, huw⟩
    have hpair_ne : ({x, v} : Finset (Fin N)) ≠ {u, w} := fun heq ↦ by
      have hu_mem : u ∈ ({x, v} : Finset (Fin N)) := heq ▸ mem_insert_self u {w}
      rcases mem_insert.mp hu_mem with hux | huv'
      · exact hxu hux.symm
      · exact huv (mem_singleton.mp huv')
    have hcard : (#(setU st x u v w) : ℝ) ≤
        (#(pairNeighbors st.picked x v ∩ pairNeighbors st.picked u w) : ℝ) := by
      exact_mod_cast card_le_card (setU_subset_inter_pairNeighbors hst x u v w)
    exact hcard.trans (hPPair x v u w hxv huw hpair_ne)
  · rw [not_nonempty_iff_eq_empty.mp hne_U, card_empty, CharP.cast_eq_zero]
    have hlog_nn : 0 ≤ Real.log (N : ℝ) := by
      rcases Nat.eq_zero_or_pos N with rfl | hN_pos
      · simp
      · exact Real.log_nonneg (by exact_mod_cast hN_pos)
    exact mul_nonneg (Nat.cast_nonneg i) (pow_nonneg hlog_nn 9)

/-- Explicit exponential one-step upper bound on `stepCoinMeasure N i st` for
`¬ eventPPlus N (i + 1)` proved via the three-piece decomposition `U₁⁺`, `U₂⁺`, `U₃⁺` using
`eventP N i st` and `eventPPlus N i st`. -/
theorem stepCoin_not_eventPPlus_le {β : ℝ} (hβ1 : β ≤ betaZero) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ ⦃δ : ℝ⦄, 0 ≤ δ → ∀ ⦃n i : ℕ⦄, i < stepCount β N →
      ∀ ⦃st : NibbleState N⦄, StepGoodState δ β n N i st →
        (stepCoinMeasure N i st).real {z | ¬ eventPPlus N (i + 1) (coinToNextState st z)} ≤
          3 * (N : ℝ) ^ 4 * Real.exp (-(Real.log (N : ℝ)) ^ 2 / 4) := by
  refine ⟨33, fun N hN _ _ _ i hi st hgood ↦ ?_⟩
  have hN9 : 9 ≤ N := by omega
  have hβ_le1 : β ≤ 1 := hβ1.trans betaZero_lt_one.le
  rcases hgood.1 with ⟨hst, _hN_i, hP_i, _hPPair_i, hPPlus_i, _⟩
  have hsub : ({c : StepCoin st | ¬ eventPPlus N (i + 1) (coinToNextState st c)} : Set _) ⊆
      ⋃ q : (Fin N × Fin N) × (Fin N × Fin N),
        if tripleEdge q.1.1 q.1.2 q.2.1 ∈ st.openEdges ∧
           tripleEdge q.1.1 q.1.2 q.2.2 ∈ st.openEdges
        then
          ({c | (Real.log (N : ℝ)) ^ 2 <
              (#((setS st q.1.2 q.1.1 q.2.2).filter fun z ↦
                z ≠ q.1.1 ∧ z ≠ q.2.1 ∧ tripleEdge q.1.1 q.2.1 z ∈ gammaFromCoin st c) : ℝ)} ∪
           {c | (Real.log (N : ℝ)) ^ 2 <
              (#((setS st q.1.1 q.1.2 q.2.1).filter fun z ↦
                z ≠ q.1.2 ∧ z ≠ q.2.2 ∧ tripleEdge q.1.2 q.2.2 z ∈ gammaFromCoin st c) : ℝ)} ∪
           {c | (Real.log (N : ℝ)) ^ 2 <
              (#((Finset.univ : Finset (Fin N)).filter fun z ↦
                z ∈ pairNeighbors (gammaFromCoin st c) q.1.1 q.2.1 ∧
                z ∈ pairNeighbors (gammaFromCoin st c) q.1.2 q.2.2 ∧
                tripleEdge q.1.1 q.2.1 z ≠ tripleEdge q.1.2 q.2.2 z) : ℝ)})
        else ∅ := by
    intro c hc
    simp only [Set.mem_ofPred_eq, eventPPlus_def, not_forall, not_le] at hc
    rcases hc with ⟨x, u, v, w, hlt⟩
    have hne_U : (setU (coinToNextState st c) x u v w).Nonempty := by
      refine card_pos.mp ?_
      have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
      have hpos : (0 : ℝ) < (#(setU (coinToNextState st c) x u v w) : ℝ) :=
        (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hlog_nn 9)).trans_lt hlt
      exact_mod_cast hpos
    obtain ⟨z₀, hz₀⟩ := hne_U
    rcases mem_setU_iff.mp hz₀ with ⟨_, hxuv_next, hxuw_next, _⟩
    have hsub_open : (coinToNextState st c).openEdges ⊆ st.openEdges := by
      rw [coinToNextState_openEdges]; exact sdiff_subset
    have hxuv_O : tripleEdge x u v ∈ st.openEdges := hsub_open hxuv_next
    have hxuw_O : tripleEdge x u w ∈ st.openEdges := hsub_open hxuw_next
    rcases card_tripleEdge_eq_three_iff.mp (mem_allTriples_iff.mp (hst.openEdges_subset hxuv_O))
      with ⟨hxu, hxv, huv⟩
    rcases card_tripleEdge_eq_three_iff.mp (mem_allTriples_iff.mp (hst.openEdges_subset hxuw_O))
      with ⟨_, _, huw⟩
    refine Set.mem_iUnion.mpr ⟨((x, u), (v, w)), ?_⟩
    rw [ite_eq_left ⟨hxuv_O, hxuw_O⟩]
    set U_old := setU st x u v w
    set U_new := setU (coinToNextState st c) x u v w
    set U1p := (setS st u x w).filter fun z ↦
      z ≠ x ∧ z ≠ v ∧ tripleEdge x v z ∈ gammaFromCoin st c
    set U2p := (setS st x u v).filter fun z ↦
      z ≠ u ∧ z ≠ w ∧ tripleEdge u w z ∈ gammaFromCoin st c
    set U3p := (Finset.univ : Finset (Fin N)).filter fun z ↦
      z ∈ pairNeighbors (gammaFromCoin st c) x v ∧
      z ∈ pairNeighbors (gammaFromCoin st c) u w ∧
      tripleEdge x v z ≠ tripleEdge u w z
    have hU_sub : U_new ⊆ U_old ∪ (U1p ∪ U2p ∪ U3p) := fun z hz ↦ by
      by_cases hz_old : z ∈ U_old
      · exact mem_union_left _ hz_old
      · have hsd := setU_coinToNextState_sdiff_subset c x u v w (mem_sdiff.mpr ⟨hz, hz_old⟩)
        rcases mem_union.mp hsd with h12 | h3
        · rcases mem_union.mp h12 with h1 | h2
          · rcases mem_filter.mp h1 with ⟨hzRS, hxvzG⟩
            rcases mem_inter.mp hzRS with ⟨hzR, hzS⟩
            have hz_not := (mem_setR_iff.mp hzR).1
            simp only [mem_insert, mem_singleton, not_or] at hz_not
            exact mem_union_right _ (mem_union_left _ (mem_union_left _
              (mem_filter.mpr ⟨hzS, hz_not.2.2, hz_not.2.1, hxvzG⟩)))
          · rcases mem_filter.mp h2 with ⟨hzSR, huwzG⟩
            rcases mem_inter.mp hzSR with ⟨hzS, hzR⟩
            have hz_not := (mem_setR_iff.mp hzR).1
            simp only [mem_insert, mem_singleton, not_or] at hz_not
            exact mem_union_right _ (mem_union_left _ (mem_union_right _
              (mem_filter.mpr ⟨hzS, hz_not.2.2, hz_not.2.1, huwzG⟩)))
        · rcases mem_filter.mp h3 with ⟨hzRR, hxvzG, huwzG⟩
          rcases mem_inter.mp hzRR with ⟨hzR1, hzR2⟩
          have hz_not1 := (mem_setR_iff.mp hzR1).1
          have hz_not2 := (mem_setR_iff.mp hzR2).1
          simp only [mem_insert, mem_singleton, not_or] at hz_not1 hz_not2
          have hpn1 : z ∈ pairNeighbors (gammaFromCoin st c) x v :=
            mem_pairNeighbors_iff.mpr ⟨hxv, hz_not1.2.2, hz_not1.2.1,
              by simpa [tripleEdge_def] using hxvzG⟩
          have hpn2 : z ∈ pairNeighbors (gammaFromCoin st c) u w :=
            mem_pairNeighbors_iff.mpr ⟨huw, hz_not2.2.2, hz_not2.2.1,
              by simpa [tripleEdge_def] using huwzG⟩
          have hte_ne : tripleEdge x v z ≠ tripleEdge u w z := fun heq ↦ by
            have hu_mem : u ∈ tripleEdge x v z := heq.symm ▸ (by simp [tripleEdge_def])
            rcases mem_tripleEdge_iff.mp hu_mem with hux | huv' | huz
            · exact hxu hux.symm
            · exact huv huv'
            · exact hz_not1.1 huz.symm
          exact mem_union_right _ (mem_union_right _
            (mem_filter.mpr ⟨mem_univ z, hpn1, hpn2, hte_ne⟩))
    have hcard_le : (#U_new : ℝ) ≤
        (#U_old : ℝ) + ((#U1p : ℝ) + (#U2p : ℝ) + (#U3p : ℝ)) := by
      have h1 : #U_new ≤ #U_old + (#U1p + #U2p + #U3p) :=
        (card_le_card hU_sub).trans ((card_union_le _ _).trans
          (Nat.add_le_add_left ((card_union_le _ _).trans
            (Nat.add_le_add_right (card_union_le _ _) _)) _))
      exact_mod_cast h1
    have hU_old_le : (#U_old : ℝ) ≤ (i : ℝ) * (Real.log (N : ℝ)) ^ 9 := hPPlus_i x u v w
    have h9 : ((i + 1 : ℕ) : ℝ) * (Real.log (N : ℝ)) ^ 9 =
        (i : ℝ) * (Real.log (N : ℝ)) ^ 9 + (Real.log (N : ℝ)) ^ 9 := by
      push_cast; ring
    have h32_le_9 := three_mul_log_sq_le_log_pow_nine hN
    have hdiff_gt : 3 * (Real.log (N : ℝ)) ^ 2 < (#U1p : ℝ) + (#U2p : ℝ) + (#U3p : ℝ) := by
      linarith
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnot
    linarith
  refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le _).trans ?_)
  have hterm : ∀ q : (Fin N × Fin N) × (Fin N × Fin N),
      (stepCoinMeasure N i st).real
          (if tripleEdge q.1.1 q.1.2 q.2.1 ∈ st.openEdges ∧
              tripleEdge q.1.1 q.1.2 q.2.2 ∈ st.openEdges
          then
            ({c | (Real.log (N : ℝ)) ^ 2 <
                (#((setS st q.1.2 q.1.1 q.2.2).filter fun z ↦
                  z ≠ q.1.1 ∧ z ≠ q.2.1 ∧ tripleEdge q.1.1 q.2.1 z ∈ gammaFromCoin st c) : ℝ)} ∪
             {c | (Real.log (N : ℝ)) ^ 2 <
                (#((setS st q.1.1 q.1.2 q.2.1).filter fun z ↦
                  z ≠ q.1.2 ∧ z ≠ q.2.2 ∧ tripleEdge q.1.2 q.2.2 z ∈ gammaFromCoin st c) : ℝ)} ∪
             {c | (Real.log (N : ℝ)) ^ 2 <
                (#((Finset.univ : Finset (Fin N)).filter fun z ↦
                  z ∈ pairNeighbors (gammaFromCoin st c) q.1.1 q.2.1 ∧
                  z ∈ pairNeighbors (gammaFromCoin st c) q.1.2 q.2.2 ∧
                  tripleEdge q.1.1 q.2.1 z ≠ tripleEdge q.1.2 q.2.2 z) : ℝ)})
          else ∅) ≤
        3 * Real.exp (-(Real.log (N : ℝ)) ^ 2 / 4) := by
    rintro ⟨⟨x, u⟩, ⟨v, w⟩⟩
    split_ifs with hq
    · rcases hq with ⟨hxuv_O, hxuw_O⟩
      have hc_xuv : #(tripleEdge x u v) = 3 :=
        mem_allTriples_iff.mp (hst.openEdges_subset hxuv_O)
      have hc_xuw : #(tripleEdge x u w) = 3 :=
        mem_allTriples_iff.mp (hst.openEdges_subset hxuw_O)
      have hc_uxw : #(tripleEdge u x w) = 3 := by rwa [tripleEdge_comm12]
      rcases card_tripleEdge_eq_three_iff.mp hc_xuv with ⟨hxu, hxv, huv⟩
      rcases card_tripleEdge_eq_three_iff.mp hc_xuw with ⟨_, _, huw⟩
      have hpair_ne : ({x, v} : Finset (Fin N)) ≠ {u, w} := fun heq ↦ by
        have hu_mem : u ∈ ({x, v} : Finset (Fin N)) := heq ▸ mem_insert_self u {w}
        rcases mem_insert.mp hu_mem with hux | huv'
        · exact hxu hux.symm
        · exact huv (mem_singleton.mp huv')
      have hq_mul : 2 * qTraj N i * piTraj N i * Real.sqrt (N : ℝ) ≤
          2 * piTraj N i * Real.sqrt (N : ℝ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right zero_le_two (qTraj_le_one N i))
            (piTraj_nonneg N i))
          (Real.sqrt_nonneg (N : ℝ))
      have hS1_le : (#(setS st u x w) : ℝ) ≤ 2 * piTraj N i * Real.sqrt (N : ℝ) :=
        ((hP_i u x w hc_uxw).2.1).trans hq_mul
      have hS2_le : (#(setS st x u v) : ℝ) ≤ 2 * piTraj N i * Real.sqrt (N : ℝ) :=
        ((hP_i x u v hc_xuv).2.1).trans hq_mul
      refine (measureReal_union_le _ _).trans ?_
      refine (add_le_add (measureReal_union_le _ _) le_rfl).trans ?_
      have hb1 := stepCoin_filter_tripleEdge_mem_gamma_le (st := st) hβ_le1 hN hi.le
        (setS st u x w) x v hS1_le
      have hb2 := stepCoin_filter_tripleEdge_mem_gamma_le (st := st) hβ_le1 hN hi.le
        (setS st x u v) u w hS2_le
      have hb3 := stepCoin_not_eventPPair_type1 (i := i) hN9 (st := st) x v u w hxv huw hpair_ne
      linarith
    · rw [measureReal_empty]; positivity
  calc
    ∑ q : (Fin N × Fin N) × (Fin N × Fin N), _
      ≤ ∑ _q : (Fin N × Fin N) × (Fin N × Fin N),
          (3 * Real.exp (-(Real.log (N : ℝ)) ^ 2 / 4)) := Finset.sum_le_sum fun q _ ↦ hterm q
    _ = 3 * (N : ℝ) ^ 4 * Real.exp (-(Real.log (N : ℝ)) ^ 2 / 4) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

/-- Polynomial-tail form of `stepCoin_not_eventPPlus_le` for any `K : ℕ`. -/
theorem stepCoin_not_eventPPlus_le_rpow {β : ℝ} (hβ1 : β ≤ betaZero) (K : ℕ) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ ⦃δ : ℝ⦄, 0 ≤ δ → ∀ ⦃n i : ℕ⦄, i < stepCount β N →
      ∀ ⦃st : NibbleState N⦄, StepGoodState δ β n N i st →
        (stepCoinMeasure N i st).real {z | ¬ eventPPlus N (i + 1) (coinToNextState st z)} ≤
          (N : ℝ) ^ (-(K : ℝ)) :=
  stepCoin_rpow_of_exp_log_sq_le (E := fun M j st ↦ ¬ eventPPlus M j st)
    (stepCoin_not_eventPPlus_le hβ1) K

/-- Conditional probability bound on `nibbleMeasure` for `¬ eventPPlus N (i + 1)` given
`goodUpTo δ β n N i`. -/
theorem cond_real_not_eventPPlus_le {β : ℝ} (hβ1 : β ≤ betaZero) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ ⦃δ : ℝ⦄, 0 ≤ δ → ∀ ⦃n i : ℕ⦄,
      ∀ (hi : i < stepCount β N),
      ((nibbleMeasure N (stepCount β N))[|{traj | goodUpTo δ β n N i traj}]).real
          {traj | ¬ eventPPlus N (i + 1) (traj ⟨i + 1, Nat.succ_lt_succ hi⟩)} ≤
        3 * (N : ℝ) ^ 4 * Real.exp (-(Real.log (N : ℝ)) ^ 2 / 4) :=
  cond_real_of_stepCoin_le (fun M j st ↦ ¬ eventPPlus M j st)
    (fun N _ ↦ 3 * (N : ℝ) ^ 4 * Real.exp (-(Real.log (N : ℝ)) ^ 2 / 4))
    (fun _ _ ↦ by positivity) (stepCoin_not_eventPPlus_le hβ1)

/-- Polynomial-tail conditional probability bound on `nibbleMeasure` for `¬ eventPPlus N (i + 1)`
given `goodUpTo δ β n N i`. -/
theorem cond_real_not_eventPPlus_le_rpow {β : ℝ} (hβ1 : β ≤ betaZero) (K : ℕ) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ ⦃δ : ℝ⦄, 0 ≤ δ → ∀ ⦃n i : ℕ⦄,
      ∀ (hi : i < stepCount β N),
      ((nibbleMeasure N (stepCount β N))[|{traj | goodUpTo δ β n N i traj}]).real
          {traj | ¬ eventPPlus N (i + 1) (traj ⟨i + 1, Nat.succ_lt_succ hi⟩)} ≤
        (N : ℝ) ^ (-(K : ℝ)) :=
  cond_real_of_stepCoin_le (fun M j st ↦ ¬ eventPPlus M j st)
    (fun N _ ↦ (N : ℝ) ^ (-(K : ℝ)))
    (fun N _ ↦ Real.rpow_nonneg (Nat.cast_nonneg N) _) (stepCoin_not_eventPPlus_le_rpow hβ1 K)

end BoundEventPPlus

end Papers.arxiv_2504_06076
