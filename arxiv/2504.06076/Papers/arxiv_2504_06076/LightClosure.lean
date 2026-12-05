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
# Heavy-Pair Filtration and Light Closure Expectation Bounds

This module formalizes, in Lean with standard axioms, the heavy-pair filtration on picked triples
and the filtered light-closure observable `xLight` (together with its Lemma 13 deterministic bounds
and one-step expectation bounds) used in Sections 7.5 and 7.7.1 of Dhruv Mubayi and Nicholas
Spanier, *"$K_4^-$-free triple systems without large stars in the complement"*
(`arXiv:2504.06076v1`).

## Main declarations

- **Heavy pairs and Lemma 13 bounds**: `zHeavy`, `heavyPairsPicked`,
  `card_and_sum_heavyPairsPicked_le`, `card_heavyPairsPicked_le`,
  `sum_card_pairSetNeighbors_heavyPairsPicked_le`.
- **Light closure and expectation bounds**: `sHatLight`, `sHatOmitted`, `closedOneLight`,
  `x1Count`, `xLight`, `x1Count_le_xLight`, `antitone_xLight`,
  `k4Minus_fourth_vertex_of_tripleEdge`, `card_sHatOmitted_le`,
  `prob_notMem_closedOneLight_union_y_eq`, `integral_xLight_bounds`.

## Source correspondence

- Section 7.5 (`main.tex` lines 1076–1115) & Section 7.7.1 (`main.tex` lines 1209–1231):
  `sHatLight`, `closedOneLight`, `x1Count`, `xLight`, `integral_xLight_bounds`.
- Lemma 13 (`\label{Intersecting Sets Lemma}`, `main.tex` lines 1387–1414): applied to bound
  `heavyPairsPicked` in `card_and_sum_heavyPairsPicked_le`.

## Formalization Notes

- In `arXiv:2504.06076v1`, Sections 7.5 and 7.7.1 (`main.tex` lines 1097–1109, 1218–1230) invoke
  $\mathcal{N}_i^+$ (`main.tex` line 515), which fails at step `1` with probability tending to `1`
  because of singleton subsets $A = \{w\}$ (`tendsto_prob_eventNPlusOrig_step_one_zero` in
  `Process.lean`). We replace $\mathcal{N}_i^+$ by filtering out heavy pairs (`heavyPairsPicked`)
  under `eventPPair` ($\widetilde{\mathcal{P}}_i$): omitting heavy pairs in `sHatLight` yields
  bounded coordinate sensitivity for `xLight` while altering one-step survival expectations by at
  most $\sigma^{3/2} q_i$ per link edge (`integral_xLight_bounds`).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2504_06076

/-! ### 1. Heavy-Pair Set in `E_i` and Lemma 13 Deterministic Bounds -/

section HeavyPairs

/-- Heavy-pair degree threshold `z_heavy = σ^4 q_i^2 m`. -/
noncomputable def zHeavy (N i m : ℕ) : ℝ :=
  (sigmaParam N) ^ 4 * (qTraj N i) ^ 2 * (m : ℝ)

/-- Definitional unfolding of `zHeavy`. -/
theorem zHeavy_def (N i m : ℕ) :
    zHeavy N i m = (sigmaParam N) ^ 4 * (qTraj N i) ^ 2 * (m : ℝ) := rfl

/-- Positivity of `zHeavy N i m` for `N ≥ 2` and `m > 0`. -/
theorem zHeavy_pos {N i m : ℕ} (hN : 2 ≤ N) (hm : 0 < m) : 0 < zHeavy N i m := by
  rw [zHeavy_def]
  have hσ := sigmaParam_pos hN
  have hq := qTraj_pos N i
  positivity

/-- Heavy pairs `P ⊆ Fin N` of size `2` whose picked neighbors in `A ∪ B` reach `zHeavy`. -/
noncomputable def heavyPairsPicked (N i : ℕ) (st : NibbleState N)
    (A B : Finset (Fin N)) (m : ℕ) : Finset (Finset (Fin N)) := by
  classical
  exact ((Finset.univ : Finset (Fin N)).powersetCard 2).filter
    (fun P ↦ zHeavy N i m ≤ (#(pairSetNeighbors st.picked P ∩ (A ∪ B)) : ℝ))

/-- Definitional unfolding of `heavyPairsPicked`. -/
theorem heavyPairsPicked_def (N i : ℕ) (st : NibbleState N)
    (A B : Finset (Fin N)) (m : ℕ) :
    heavyPairsPicked N i st A B m = by
      classical
      exact ((Finset.univ : Finset (Fin N)).powersetCard 2).filter
        (fun P ↦ zHeavy N i m ≤ (#(pairSetNeighbors st.picked P ∩ (A ∪ B)) : ℝ)) := rfl

/-- Membership characterization for `heavyPairsPicked`. -/
@[simp, grind =]
theorem mem_heavyPairsPicked_iff {N i : ℕ} {st : NibbleState N}
    {A B : Finset (Fin N)} {m : ℕ} {P : Finset (Fin N)} :
    P ∈ heavyPairsPicked N i st A B m ↔
      #P = 2 ∧ zHeavy N i m ≤ (#(pairSetNeighbors st.picked P ∩ (A ∪ B)) : ℝ) := by
  classical
  simp [heavyPairsPicked_def, mem_powersetCard]

/-- Polynomial domination `c * (log N)^k ≤ N^ε` for `ε > 0` and sufficiently large `N`. -/
theorem const_mul_log_le_rpow_of_large (c ε : ℝ) (hε : 0 < ε) (k : ℕ) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → c * (Real.log (N : ℝ)) ^ k ≤ (N : ℝ) ^ ε := by
  obtain ⟨N₀, hN₀⟩ := eventually_log_rpow_le_rpow (a := (k : ℝ)) hε c
  exact ⟨N₀, fun N hN ↦ by simpa [Real.rpow_natCast] using hN₀ hN⟩

private theorem heavyPairs_sq_condition {Cmin : ℝ} (hCmin : 0 < Cmin) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ ⦃β : ℝ⦄, β ∈ Set.Icc (0 : ℝ) betaZero →
      ∀ ⦃n m i : ℕ⦄, Cmin * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) ≤ (n : ℝ) →
      sParamBeta β (n : ℝ) N ≤ (m : ℝ) → i ≤ stepCount β N →
      4 * ((2 * m : ℕ) : ℝ) * ((stepCount β N : ℝ) * (Real.log (N : ℝ)) ^ 9) ≤
        (zHeavy N i m) ^ 2 := by
  obtain ⟨N₁, hN₁⟩ := rpow_neg_sub_inv_200_le_qTraj
  obtain ⟨N₂, hN₂⟩ := const_mul_log_le_rpow_of_large (16 / Cmin) (1 / 10) (by norm_num) 33
  refine ⟨max (max N₁ N₂) 33, fun N hN β hβ n m i hn hm hi ↦ ?_⟩
  have hN33 : 33 ≤ N := (le_max_right _ _).trans hN
  have hN_pos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hlog_ge1 : 1 ≤ Real.log (N : ℝ) := by
    have hexp : Real.exp 1 ≤ (N : ℝ) :=
      Real.exp_one_lt_d9.le.trans (by linarith [show (33 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN33])
    simpa using Real.log_le_log (Real.exp_pos 1) hexp
  have hI_le : (stepCount β N : ℝ) ≤ 2 * (N : ℝ) ^ β :=
    stepCount_le_two_mul_rpow hβ.1 (by omega)
  have hqi := hN₁ ((le_max_left _ _).trans ((le_max_left _ _).trans hN)) hβ hi
  have hqI := hN₁ ((le_max_left _ _).trans ((le_max_left _ _).trans hN)) hβ le_rfl
  have hlog33 := hN₂ ((le_max_right _ _).trans ((le_max_left _ _).trans hN))
  have hn_pos : 0 < (n : ℝ) := lt_of_lt_of_le (by positivity) hn
  have hm_pos : 0 < (m : ℝ) :=
    lt_of_lt_of_le (sParamBeta_pos β hn_pos (by omega)) hm
  have hsq_m : (zHeavy N i m) ^ 2 =
      (sigmaParam N) ^ 8 * (qTraj N i) ^ 4 * (m : ℝ) * (m : ℝ) := by
    rw [zHeavy_def]; ring
  have hs_le_m : (sigmaParam N) ^ 4 * (qTraj N (stepCount β N)) ^ 2 * (n : ℝ) ≤ (m : ℝ) := by
    rw [sParamBeta_def, sParam_def] at hm; linarith
  have h_lhs_le : 4 * ((2 * m : ℕ) : ℝ) * ((stepCount β N : ℝ) * (Real.log (N : ℝ)) ^ 9) ≤
      16 * (N : ℝ) ^ β * (Real.log (N : ℝ)) ^ 9 * (m : ℝ) := by
    push_cast
    have hmul := mul_le_mul_of_nonneg_left hI_le
      (by positivity : 0 ≤ 8 * (m : ℝ) * (Real.log (N : ℝ)) ^ 9)
    linarith
  have h_rhs_ge : (sigmaParam N) ^ 12 * (qTraj N i) ^ 4 * (qTraj N (stepCount β N)) ^ 2 *
      (n : ℝ) * (m : ℝ) ≤ (zHeavy N i m) ^ 2 := by
    rw [hsq_m]
    have hmul := mul_le_mul_of_nonneg_left hs_le_m
      (mul_nonneg (pow_nonneg (sigmaParam_nonneg N) 8) (pow_nonneg (qTraj_nonneg N i) 4))
    have hmul2 := mul_le_mul_of_nonneg_right hmul (Nat.cast_nonneg m)
    exact hmul2.trans_eq' (by ring)
  have hq4 : (N : ℝ) ^ (-4 * β - 1 / 50) ≤ (qTraj N i) ^ 4 := by
    have hp := pow_le_pow_left₀ (Real.rpow_nonneg hN_pos.le _) hqi 4
    rw [← Real.rpow_natCast ((N : ℝ) ^ (-β - 1 / 200)) 4, ← Real.rpow_mul hN_pos.le] at hp
    exact hp.trans_eq' (by congr 1; ring)
  have hqI2 : (N : ℝ) ^ (-2 * β - 1 / 100) ≤ (qTraj N (stepCount β N)) ^ 2 := by
    have hp := pow_le_pow_left₀ (Real.rpow_nonneg hN_pos.le _) hqI 2
    rw [← Real.rpow_natCast ((N : ℝ) ^ (-β - 1 / 200)) 2, ← Real.rpow_mul hN_pos.le] at hp
    exact hp.trans_eq' (by congr 1; ring)
  have hn_ge : Cmin * (N : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) := by
    have h1 : Real.sqrt (N : ℝ) ≤ Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) :=
      Real.sqrt_le_sqrt (le_mul_of_one_le_right hN_pos.le hlog_ge1)
    rw [Real.sqrt_eq_rpow] at h1
    exact (mul_le_mul_of_nonneg_left h1 hCmin.le).trans hn
  have h16log : 16 * (Real.log (N : ℝ)) ^ 33 ≤ Cmin * (N : ℝ) ^ (1 / 10 : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hlog33 hCmin.le
    rwa [← mul_assoc, mul_div_cancel₀ _ hCmin.ne'] at hmul
  have hβ_le : β ≤ 1 / 100 := by linarith [betaZero_def ▸ hβ.2]
  have h_rpow_le : (N : ℝ) ^ (1 / 10 + β) ≤
      (N : ℝ) ^ (-4 * β - 1 / 50) * (N : ℝ) ^ (-2 * β - 1 / 100) * (N : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
    exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith [hβ.1])
  have h_core : 16 * (N : ℝ) ^ β * (Real.log (N : ℝ)) ^ 33 ≤
      (qTraj N i) ^ 4 * (qTraj N (stepCount β N)) ^ 2 * (n : ℝ) := by
    calc 16 * (N : ℝ) ^ β * (Real.log (N : ℝ)) ^ 33
        = 16 * (Real.log (N : ℝ)) ^ 33 * (N : ℝ) ^ β := by ring
      _ ≤ Cmin * (N : ℝ) ^ (1 / 10 : ℝ) * (N : ℝ) ^ β :=
          mul_le_mul_of_nonneg_right h16log (Real.rpow_nonneg hN_pos.le _)
      _ = Cmin * (N : ℝ) ^ (1 / 10 + β) := by rw [mul_assoc, ← Real.rpow_add hN_pos]
      _ ≤ Cmin * ((N : ℝ) ^ (-4 * β - 1 / 50) * (N : ℝ) ^ (-2 * β - 1 / 100) *
            (N : ℝ) ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left h_rpow_le hCmin.le
      _ = (N : ℝ) ^ (-4 * β - 1 / 50) * (N : ℝ) ^ (-2 * β - 1 / 100) *
            (Cmin * (N : ℝ) ^ (1 / 2 : ℝ)) := by ring
      _ ≤ (qTraj N i) ^ 4 * (qTraj N (stepCount β N)) ^ 2 * (n : ℝ) := by
          have hmul12 := mul_le_mul hq4 hqI2 (Real.rpow_nonneg hN_pos.le _)
            (pow_nonneg (qTraj_nonneg N i) 4)
          exact mul_le_mul hmul12 hn_ge (by positivity)
            (mul_nonneg (pow_nonneg (qTraj_nonneg N i) 4) (pow_nonneg (qTraj_nonneg N _) 2))
  have h_div : 16 * (N : ℝ) ^ β * (Real.log (N : ℝ)) ^ 9 ≤
      (sigmaParam N) ^ 12 * (qTraj N i) ^ 4 * (qTraj N (stepCount β N)) ^ 2 * (n : ℝ) := by
    have hσ12 : (sigmaParam N) ^ 12 = ((Real.log (N : ℝ)) ^ 24)⁻¹ := by
      rw [sigmaParam_def, one_div, inv_pow, ← pow_mul]
    rw [hσ12, show ((Real.log (N : ℝ)) ^ 24)⁻¹ * (qTraj N i) ^ 4 *
        (qTraj N (stepCount β N)) ^ 2 * (n : ℝ) =
      ((qTraj N i) ^ 4 * (qTraj N (stepCount β N)) ^ 2 * (n : ℝ)) /
        (Real.log (N : ℝ)) ^ 24 by ring,
      le_div_iff₀ (pow_pos hlog_pos 24)]
    exact h_core.trans_eq' (by ring)
  exact h_lhs_le.trans ((mul_le_mul_of_nonneg_right h_div hm_pos.le).trans h_rhs_ge)

/-- Combined cardinality and degree-sum bounds on `heavyPairsPicked`:
1. `#(heavyPairsPicked N i st A B m) ≤ 4 / (σ^4 * q_i^2)`, and
2. `∑ P ∈ heavyPairsPicked N i st A B m, #(pairSetNeighbors st.picked P ∩ (A ∪ B)) ≤ 4 * m`. -/
theorem card_and_sum_heavyPairsPicked_le {Cmin : ℝ} (hCmin : 0 < Cmin) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ ⦃β : ℝ⦄, β ∈ Set.Icc (0 : ℝ) betaZero →
      ∀ ⦃n m i : ℕ⦄, Cmin * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) ≤ (n : ℝ) →
      sParamBeta β (n : ℝ) N ≤ (m : ℝ) → i ≤ stepCount β N →
      ∀ ⦃st : NibbleState N⦄, eventPPair N i st →
      ∀ ⦃A B : Finset (Fin N)⦄, Disjoint A B → #A = m → #B = m →
        (#(heavyPairsPicked N i st A B m) : ℝ) ≤ 4 / ((sigmaParam N) ^ 4 * (qTraj N i) ^ 2) ∧
        (∑ P ∈ heavyPairsPicked N i st A B m,
          (#(pairSetNeighbors st.picked P ∩ (A ∪ B)) : ℝ)) ≤ 4 * (m : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := heavyPairs_sq_condition hCmin
  refine ⟨max N₀ 33, fun N hN β hβ n m i hn hm hi st hPP A B hAB hA hB ↦ ?_⟩
  have hN33 : 33 ≤ N := (le_max_right _ _).trans hN
  have hn_pos : 0 < (n : ℝ) := by
    have hN_pos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 2 ≤ N))
    exact lt_of_lt_of_le (by positivity) hn
  have hm_pos : 0 < m := by
    have : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (sParamBeta_pos β hn_pos (by omega)) hm
    exact_mod_cast this
  have hcard_U : #(A ∪ B) = 2 * m := by
    rw [card_union_of_disjoint hAB, hA, hB]; omega
  let y : ℝ := (stepCount β N : ℝ) * (Real.log (N : ℝ)) ^ 9
  have hsq : 4 * (#(A ∪ B) : ℝ) * y ≤ (zHeavy N i m) ^ 2 := by
    rw [hcard_U]; exact hN₀ ((le_max_left _ _).trans hN) hβ hn hm hi
  have hz_pos : 0 < zHeavy N i m := zHeavy_pos (by omega) hm_pos
  have hinter : ∀ P₁ ∈ heavyPairsPicked N i st A B m, ∀ P₂ ∈ heavyPairsPicked N i st A B m,
      P₁ ≠ P₂ →
      (#((pairSetNeighbors st.picked P₁ ∩ (A ∪ B)) ∩
        (pairSetNeighbors st.picked P₂ ∩ (A ∪ B))) : ℝ) ≤ y := by
    intro P₁ hP₁ P₂ hP₂ hne
    rcases mem_heavyPairsPicked_iff.mp hP₁ with ⟨hP₁_card, _⟩
    rcases mem_heavyPairsPicked_iff.mp hP₂ with ⟨hP₂_card, _⟩
    obtain ⟨u₁, v₁, hu₁v₁, rfl⟩ := card_eq_two.mp hP₁_card
    obtain ⟨u₂, v₂, hu₂v₂, rfl⟩ := card_eq_two.mp hP₂_card
    rw [pairSetNeighbors_pair _ hu₁v₁, pairSetNeighbors_pair _ hu₂v₂]
    have hsub : (pairNeighbors st.picked u₁ v₁ ∩ (A ∪ B)) ∩
        (pairNeighbors st.picked u₂ v₂ ∩ (A ∪ B)) ⊆
        pairNeighbors st.picked u₁ v₁ ∩ pairNeighbors st.picked u₂ v₂ :=
      Finset.inter_subset_inter inter_subset_left inter_subset_left
    have hcard_le : (#((pairNeighbors st.picked u₁ v₁ ∩ (A ∪ B)) ∩
        (pairNeighbors st.picked u₂ v₂ ∩ (A ∪ B))) : ℝ) ≤
        (#(pairNeighbors st.picked u₁ v₁ ∩ pairNeighbors st.picked u₂ v₂) : ℝ) :=
      Nat.cast_le.mpr (card_le_card hsub)
    have hPP_le := hPP u₁ v₁ u₂ v₂ hu₁v₁ hu₂v₂ hne
    have hi_le : (i : ℝ) * (Real.log (N : ℝ)) ^ 9 ≤ y := by
      dsimp only [y]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (by positivity)
    exact hcard_le.trans (hPP_le.trans hi_le)
  obtain ⟨hcard, hsum⟩ := intersecting_sets_card_and_sum_le_of_sq
    (heavyPairsPicked N i st A B m) (A ∪ B) (fun P ↦ pairSetNeighbors st.picked P ∩ (A ∪ B))
    (fun _ _ ↦ inter_subset_right) hz_pos hsq
    (fun P hP ↦ (mem_heavyPairsPicked_iff.mp hP).2) hinter
  have h2U : 2 * (#(A ∪ B) : ℝ) = 4 * (m : ℝ) := by rw [hcard_U]; push_cast; ring
  have h2Uz : 2 * (#(A ∪ B) : ℝ) / zHeavy N i m = 4 / ((sigmaParam N) ^ 4 * (qTraj N i) ^ 2) := by
    rw [h2U, zHeavy_def]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    field_simp [hm_ne]
  exact ⟨h2Uz ▸ hcard, h2U ▸ hsum⟩

/-- Upper bound `#(heavyPairsPicked N i st A B m) ≤ 4 / (σ^4 * q_i^2)` on heavy vertex pairs. -/
theorem card_heavyPairsPicked_le {Cmin : ℝ} (hCmin : 0 < Cmin) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ ⦃β : ℝ⦄, β ∈ Set.Icc (0 : ℝ) betaZero →
      ∀ ⦃n m i : ℕ⦄, Cmin * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) ≤ (n : ℝ) →
      sParamBeta β (n : ℝ) N ≤ (m : ℝ) → i ≤ stepCount β N →
      ∀ ⦃st : NibbleState N⦄, eventPPair N i st →
      ∀ ⦃A B : Finset (Fin N)⦄, Disjoint A B → #A = m → #B = m →
        (#(heavyPairsPicked N i st A B m) : ℝ) ≤ 4 / ((sigmaParam N) ^ 4 * (qTraj N i) ^ 2) := by
  obtain ⟨N₀, hN₀⟩ := card_and_sum_heavyPairsPicked_le hCmin
  exact ⟨N₀, fun _ hN _ hβ _ _ _ hn hm hi _ hPP _ _ hAB hA hB ↦
    (hN₀ hN hβ hn hm hi hPP hAB hA hB).1⟩

/-- Degree-sum bound `∑ P ∈ heavyPairsPicked ..., #(pairSetNeighbors st.picked P ∩ (A ∪ B)) ≤ 4 m`
over heavy vertex pairs. -/
theorem sum_card_pairSetNeighbors_heavyPairsPicked_le {Cmin : ℝ} (hCmin : 0 < Cmin) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ ⦃β : ℝ⦄, β ∈ Set.Icc (0 : ℝ) betaZero →
      ∀ ⦃n m i : ℕ⦄, Cmin * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) ≤ (n : ℝ) →
      sParamBeta β (n : ℝ) N ≤ (m : ℝ) → i ≤ stepCount β N →
      ∀ ⦃st : NibbleState N⦄, eventPPair N i st →
      ∀ ⦃A B : Finset (Fin N)⦄, Disjoint A B → #A = m → #B = m →
        (∑ P ∈ heavyPairsPicked N i st A B m,
          (#(pairSetNeighbors st.picked P ∩ (A ∪ B)) : ℝ)) ≤ 4 * (m : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := card_and_sum_heavyPairsPicked_le hCmin
  exact ⟨N₀, fun _ hN _ hβ _ _ _ hn hm hi _ hPP _ _ hAB hA hB ↦
    (hN₀ hN hβ hn hm hi hPP hAB hA hB).2⟩

end HeavyPairs

/-! ### 2. Light Closure `closedOneLight` and Expectation Bounds for `xLight` -/

section LightClosure

/-- Light triggering subset of `sHat st.picked st.openEdges f`, omitting `e` containing `x` whose
witness pair `g ∩ e` is heavy in `A ∪ B`. -/
noncomputable def sHatLight (N i : ℕ) (st : NibbleState N) (A B : Finset (Fin N))
    (x : Fin N) (m : ℕ) (f : Finset (Fin N)) : Finset (Finset (Fin N)) := by
  classical
  exact (sHat st.picked st.openEdges f).filter
    (fun e ↦ ∃ g ∈ st.picked, IsK4MinusTriple f e g ∧
      (x ∈ e → g ∩ e ∉ heavyPairsPicked N i st A B m))

/-- Definitional unfolding of `sHatLight`. -/
theorem sHatLight_def (N i : ℕ) (st : NibbleState N) (A B : Finset (Fin N))
    (x : Fin N) (m : ℕ) (f : Finset (Fin N)) :
    sHatLight N i st A B x m f = by
      classical
      exact (sHat st.picked st.openEdges f).filter
        (fun e ↦ ∃ g ∈ st.picked, IsK4MinusTriple f e g ∧
          (x ∈ e → g ∩ e ∉ heavyPairsPicked N i st A B m)) := rfl

/-- Membership characterization for `sHatLight`. -/
@[simp, grind =]
theorem mem_sHatLight_iff {N i : ℕ} {st : NibbleState N} {A B : Finset (Fin N)}
    {x : Fin N} {m : ℕ} {f e : Finset (Fin N)} :
    e ∈ sHatLight N i st A B x m f ↔
      e ∈ sHat st.picked st.openEdges f ∧
        ∃ g ∈ st.picked, IsK4MinusTriple f e g ∧
          (x ∈ e → g ∩ e ∉ heavyPairsPicked N i st A B m) := by
  classical
  simp [sHatLight_def]

/-- Inclusion `sHatLight N i st A B x m f ⊆ sHat st.picked st.openEdges f`. -/
theorem sHatLight_subset_sHat (N i : ℕ) (st : NibbleState N) (A B : Finset (Fin N))
    (x : Fin N) (m : ℕ) (f : Finset (Fin N)) :
    sHatLight N i st A B x m f ⊆ sHat st.picked st.openEdges f := by
  intro _ he; exact (mem_sHatLight_iff.mp he).1

/-- Complement `sHat st.picked st.openEdges f \ sHatLight ... f` of omitted triggering edges. -/
noncomputable def sHatOmitted (N i : ℕ) (st : NibbleState N) (A B : Finset (Fin N))
    (x : Fin N) (m : ℕ) (f : Finset (Fin N)) : Finset (Finset (Fin N)) :=
  sHat st.picked st.openEdges f \ sHatLight N i st A B x m f

/-- Definitional unfolding of `sHatOmitted`. -/
theorem sHatOmitted_def (N i : ℕ) (st : NibbleState N) (A B : Finset (Fin N))
    (x : Fin N) (m : ℕ) (f : Finset (Fin N)) :
    sHatOmitted N i st A B x m f =
      sHat st.picked st.openEdges f \ sHatLight N i st A B x m f := rfl

/-- Membership characterization for `sHatOmitted`. -/
theorem mem_sHatOmitted_iff {N i : ℕ} {st : NibbleState N} {A B : Finset (Fin N)}
    {x : Fin N} {m : ℕ} {f e : Finset (Fin N)} :
    e ∈ sHatOmitted N i st A B x m f ↔
      e ∈ sHat st.picked st.openEdges f ∧ e ∉ sHatLight N i st A B x m f :=
  mem_sdiff

/-- Partition identity `#(sHatLight ... f) + #(sHatOmitted ... f) = #(sHat ... f)`. -/
theorem card_sHatLight_add_sHatOmitted (N i : ℕ) (st : NibbleState N) (A B : Finset (Fin N))
    (x : Fin N) (m : ℕ) (f : Finset (Fin N)) :
    #(sHatLight N i st A B x m f) + #(sHatOmitted N i st A B x m f) =
      #(sHat st.picked st.openEdges f) := by
  rw [add_comm, sHatOmitted_def]
  exact card_sdiff_add_card_eq_card (sHatLight_subset_sHat N i st A B x m f)

/-- Light closure `C^{1,\mathrm{light}}_{i+1}` triggered only by edges in `sHatLight`. -/
noncomputable def closedOneLight (N i : ℕ) (st : NibbleState N) (A B : Finset (Fin N))
    (x : Fin N) (m : ℕ) (Γ : Finset (Finset (Fin N))) : Finset (Finset (Fin N)) := by
  classical
  exact st.openEdges.filter (fun f ↦ (sHatLight N i st A B x m f ∩ Γ).Nonempty)

/-- Definitional unfolding of `closedOneLight`. -/
theorem closedOneLight_def (N i : ℕ) (st : NibbleState N) (A B : Finset (Fin N))
    (x : Fin N) (m : ℕ) (Γ : Finset (Finset (Fin N))) :
    closedOneLight N i st A B x m Γ = by
      classical
      exact st.openEdges.filter (fun f ↦ (sHatLight N i st A B x m f ∩ Γ).Nonempty) := rfl

/-- Membership characterization for `closedOneLight`. -/
@[simp, grind =]
theorem mem_closedOneLight_iff {N i : ℕ} {st : NibbleState N} {A B : Finset (Fin N)}
    {x : Fin N} {m : ℕ} {Γ : Finset (Finset (Fin N))} {f : Finset (Fin N)} :
    f ∈ closedOneLight N i st A B x m Γ ↔
      f ∈ st.openEdges ∧ (sHatLight N i st A B x m f ∩ Γ).Nonempty := by
  classical
  simp [closedOneLight_def]

/-- Inclusion `closedOneLight N i st A B x m Γ ⊆ closedOne st.picked st.openEdges Γ`. -/
theorem closedOneLight_subset_closedOne (N i : ℕ) (st : NibbleState N) (A B : Finset (Fin N))
    (x : Fin N) (m : ℕ) (Γ : Finset (Finset (Fin N))) :
    closedOneLight N i st A B x m Γ ⊆ closedOne st.picked st.openEdges Γ := by
  intro f hf
  rcases mem_closedOneLight_iff.mp hf with ⟨hfO, e, he⟩
  rcases mem_inter.mp he with ⟨heL, heG⟩
  exact mem_closedOne_iff.mpr
    ⟨hfO, e, mem_inter.mpr ⟨sHatLight_subset_sHat N i st A B x m f heL, heG⟩⟩

/-- Actual `X_1(z) = |O_i(A, B, x) \ (C^1_{i+1} ∪ Y_{i+1})|` on `StepCoin st`. -/
noncomputable def x1Count {N : ℕ} (st : NibbleState N) (A B : Finset (Fin N)) (x : Fin N)
    (z : StepCoin st) : ℝ :=
  (#(linkEdgesBetween st.openEdges A B x \
    (closedOne st.picked st.openEdges (gammaFromCoin st z) ∪ yFromCoin st z)) : ℝ)

/-- Definitional unfolding of `x1Count`. -/
theorem x1Count_def {N : ℕ} (st : NibbleState N) (A B : Finset (Fin N)) (x : Fin N)
    (z : StepCoin st) :
    x1Count st A B x z =
      (#(linkEdgesBetween st.openEdges A B x \
        (closedOne st.picked st.openEdges (gammaFromCoin st z) ∪ yFromCoin st z)) : ℝ) := rfl

/-- Filtered variable `X^{\mathrm{light}}_1(z) = |O_i(A, B, x) \ (C^{1,\mathrm{light}}_{i+1} ∪
Y_{i+1})|` on `StepCoin st`. -/
noncomputable def xLight (N i : ℕ) (st : NibbleState N) (A B : Finset (Fin N)) (x : Fin N)
    (m : ℕ) (z : StepCoin st) : ℝ := by
  classical
  exact (#((linkEdgesBetween st.openEdges A B x).filter
    (fun f ↦ f ∉ closedOneLight N i st A B x m (gammaFromCoin st z) ∪ yFromCoin st z)) : ℝ)

/-- Definitional unfolding of `xLight`. -/
theorem xLight_def (N i : ℕ) (st : NibbleState N) (A B : Finset (Fin N)) (x : Fin N)
    (m : ℕ) (z : StepCoin st) :
    xLight N i st A B x m z = by
      classical
      exact (#((linkEdgesBetween st.openEdges A B x).filter
        (fun f ↦ f ∉ closedOneLight N i st A B x m (gammaFromCoin st z) ∪
          yFromCoin st z)) : ℝ) := rfl

/-- Pointwise dominance `x1Count st A B x z ≤ xLight N i st A B x m z`. -/
theorem x1Count_le_xLight (N i : ℕ) (st : NibbleState N) (A B : Finset (Fin N)) (x : Fin N)
    (m : ℕ) (z : StepCoin st) :
    x1Count st A B x z ≤ xLight N i st A B x m z := by
  classical
  rw [x1Count_def, xLight_def]
  refine Nat.cast_le.mpr (card_le_card fun f hf ↦ ?_)
  rcases mem_sdiff.mp hf with ⟨hf_link, hf_not⟩
  refine mem_filter.mpr ⟨hf_link, fun hmem ↦ hf_not ?_⟩
  rcases mem_union.mp hmem with hC1L | hY
  · exact mem_union_left _ (closedOneLight_subset_closedOne N i st A B x m _ hC1L)
  · exact mem_union_right _ hY

/-- Coordinatewise antitonicity of `xLight` on `StepCoin st`. -/
theorem antitone_xLight (N i : ℕ) (st : NibbleState N) (A B : Finset (Fin N)) (x : Fin N)
    (m : ℕ) : Antitone (xLight N i st A B x m) := by
  classical
  intro z₁ z₂ hz
  rw [xLight_def, xLight_def]
  refine Nat.cast_le.mpr (card_le_card fun f hf ↦ ?_)
  rcases mem_filter.mp hf with ⟨hf_link, hf_not⟩
  refine mem_filter.mpr ⟨hf_link, fun hmem ↦ hf_not ?_⟩
  rcases mem_union.mp hmem with hC1 | hY
  · rcases mem_closedOneLight_iff.mp hC1 with ⟨hfO, e, he⟩
    rcases mem_inter.mp he with ⟨heL, heG⟩
    rcases mem_gammaFromCoin_iff.mp heG with ⟨heO, hz1⟩
    have hz2 : z₂ (Sum.inl ⟨e, heO⟩) = true := Bool.le_iff_imp.mp (hz _) hz1
    exact mem_union_left _ (mem_closedOneLight_iff.mpr
      ⟨hfO, e, mem_inter.mpr ⟨heL, mem_gammaFromCoin_iff.mpr ⟨heO, hz2⟩⟩⟩)
  · rcases mem_yFromCoin_iff.mp hY with ⟨hfO, hz1⟩
    have hz2 : z₂ (Sum.inr ⟨f, hfO⟩) = true := Bool.le_iff_imp.mp (hz _) hz1
    exact mem_union_right _ (mem_yFromCoin_iff.mpr ⟨hfO, hz2⟩)

/-- Fourth-vertex decomposition for any $K_4^-$ triple `({x, a, b}, e, g)` on a `3`-vertex base
`{x, a, b}`: there is a unique fourth vertex `w ∉ {x, a, b}` with `w ∈ e`, `w ∈ g`, and
`#(g ∩ e) = 2`. -/
theorem k4Minus_fourth_vertex_of_tripleEdge {V : Type*} [DecidableEq V]
    {x a b : V} (hxab : #{x, a, b} = 3) {e g : Finset V}
    (htr : IsK4MinusTriple ({x, a, b} : Finset V) e g) :
    ∃ w : V, w ∉ ({x, a, b} : Finset V) ∧
      ({x, a, b} : Finset V) ∪ e ∪ g = {x, a, b, w} ∧
      w ∈ e ∧ w ∈ g ∧ #(g ∩ e) = 2 := by
  obtain ⟨_hfc, hec, hgc, hfe, hfg, heg, hun⟩ := isK4MinusTriple_iff.mp htr
  have hsub : ({x, a, b} : Finset V) ⊆ {x, a, b} ∪ e ∪ g :=
    subset_union_left.trans subset_union_left
  obtain ⟨w, hw⟩ := (card_eq_one (s := ({x, a, b} ∪ e ∪ g) \ {x, a, b})).mp
    (by rw [card_sdiff_of_subset hsub, hun, hxab])
  rcases mem_sdiff.mp (hw ▸ mem_singleton_self w) with ⟨hw_un, hw_not⟩
  have h_un_eq : ({x, a, b} : Finset V) ∪ e ∪ g = {x, a, b, w} := by
    refine eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_
    · by_cases hzx : z ∈ ({x, a, b} : Finset V)
      · simp only [mem_insert, mem_singleton] at hzx ⊢; tauto
      · have hzw : z = w := mem_singleton.mp (hw ▸ mem_sdiff.mpr ⟨hz, hzx⟩)
        simp [hzw]
    · have h4 : #({x, a, b, w} : Finset V) = 4 := by
        have hins : ({x, a, b, w} : Finset V) = insert w {x, a, b} := by
          ext z; simp only [mem_insert, mem_singleton]; tauto
        rw [hins, card_insert_of_notMem hw_not, hxab]
      rw [hun, h4]
  have hwe : w ∈ e := by
    by_contra hw_not_e
    have he_sub : e ⊆ {x, a, b} := fun z hz ↦ by
      have hz_un : z ∈ ({x, a, b} : Finset V) ∪ e ∪ g := subset_union_left (subset_union_right hz)
      rw [h_un_eq] at hz_un
      simp only [mem_insert, mem_singleton] at hz_un ⊢
      rcases hz_un with rfl | rfl | rfl | rfl
      exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), absurd hz hw_not_e]
    exact hfe (eq_of_subset_of_card_le he_sub (by rw [hec, hxab])).symm
  have hwg : w ∈ g := by
    by_contra hw_not_g
    have hg_sub : g ⊆ {x, a, b} := fun z hz ↦ by
      have hz_un : z ∈ ({x, a, b} : Finset V) ∪ e ∪ g := subset_union_right hz
      rw [h_un_eq] at hz_un
      simp only [mem_insert, mem_singleton] at hz_un ⊢
      rcases hz_un with rfl | rfl | rfl | rfl
      exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), absurd hz hw_not_g]
    exact hfg (eq_of_subset_of_card_le hg_sub (by rw [hgc, hxab])).symm
  have hge_card : #(g ∩ e) = 2 := by
    have hge_un : g ∪ e ⊆ {x, a, b} ∪ e ∪ g :=
      union_subset subset_union_right (subset_union_right.trans subset_union_left)
    have hcard_ge_un := card_le_card hge_un
    rw [hun] at hcard_ge_un
    have hcu := card_union_add_card_inter g e
    rw [hgc, hec] at hcu
    have hlt : #(g ∩ e) < 3 := by
      by_contra! h3
      have heq_ge : g = e := eq_of_subset_of_card_le
        (fun z hz ↦ (mem_inter.mp ((eq_of_subset_of_card_le inter_subset_left
          (by rw [hgc]; exact h3)).symm ▸ hz)).2) (by rw [hgc, hec])
      exact heg heq_ge.symm
    omega
  exact ⟨w, hw_not, h_un_eq, hwe, hwg, hge_card⟩

/-- Each link edge `f ∈ linkEdgesBetween st.openEdges A B x` omits at most
`4 * #(heavyPairsPicked N i st A B m)` triggering edges from `sHat`. -/
theorem card_sHatOmitted_le {N i : ℕ} {st : NibbleState N}
    {A B : Finset (Fin N)} {x : Fin N} {m : ℕ} {f : Finset (Fin N)}
    (hf : f ∈ linkEdgesBetween st.openEdges A B x) :
    #(sHatOmitted N i st A B x m f) ≤ 4 * #(heavyPairsPicked N i st A B m) := by
  classical
  rcases mem_linkEdgesBetween_iff.mp hf with ⟨_, hf3, a, _, b, _, rfl⟩
  let S_w : Finset (Fin N) := (heavyPairsPicked N i st A B m).biUnion id
  let cand : Finset (Finset (Fin N)) :=
    S_w.biUnion fun w ↦ ({({x, a, w} : Finset (Fin N)), ({x, b, w} : Finset (Fin N))} :
      Finset (Finset (Fin N)))
  have hsub : sHatOmitted N i st A B x m {x, a, b} ⊆ cand := by
    intro e he
    rcases mem_sHatOmitted_iff.mp he with ⟨he_sHat, he_not⟩
    rcases mem_sHat_iff.mp he_sHat with ⟨_, g, hgP, htr⟩
    have hnot_cond : ¬ (x ∈ e → g ∩ e ∉ heavyPairsPicked N i st A B m) := fun hc ↦
      he_not (mem_sHatLight_iff.mpr ⟨he_sHat, g, hgP, htr, hc⟩)
    push Not at hnot_cond
    rcases hnot_cond with ⟨hxe, hge_heavy⟩
    obtain ⟨w, hw_not, hun_eq, hwe, hwg, _⟩ :=
      k4Minus_fourth_vertex_of_tripleEdge hf3 htr
    have hw_Sw : w ∈ S_w := mem_biUnion.mpr ⟨g ∩ e, hge_heavy, mem_inter.mpr ⟨hwg, hwe⟩⟩
    have he_sub : e ⊆ {x, a, b, w} := fun z hz ↦
      hun_eq ▸ subset_union_left (subset_union_right hz)
    have he_card : #e = 3 := (isK4MinusTriple_iff.mp htr).2.1
    have h_or : e = {x, a, w} ∨ e = {x, b, w} := by
      have ha_or_b : a ∈ e ∨ b ∈ e := by
        by_contra hnone; push Not at hnone
        have he_sub2 : e ⊆ ({x, w} : Finset (Fin N)) := fun z hz ↦ by
          have hz4 := he_sub hz
          simp only [mem_insert, mem_singleton] at hz4
          rcases hz4 with rfl | rfl | rfl | rfl
          · simp
          · exact absurd hz hnone.1
          · exact absurd hz hnone.2
          · simp
        have hc := (card_le_card he_sub2).trans card_le_two
        omega
      rcases ha_or_b with hae | hbe
      · left
        have hsub3 : ({x, a, w} : Finset (Fin N)) ⊆ e := fun z hz ↦ by
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> assumption
        have hxa : x ≠ a := (card_tripleEdge_eq_three_iff.mp hf3).1
        have hxw : x ≠ w := fun h ↦ hw_not (by simp [h])
        have haw : a ≠ w := fun h ↦ hw_not (by simp [h])
        have h3 : #({x, a, w} : Finset (Fin N)) = 3 := by
          rw [← tripleEdge_def, card_tripleEdge_eq_three_iff]; exact ⟨hxa, hxw, haw⟩
        exact (eq_of_subset_of_card_le hsub3 (by rw [h3, he_card])).symm
      · right
        have hsub3 : ({x, b, w} : Finset (Fin N)) ⊆ e := fun z hz ↦ by
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> assumption
        have hxb : x ≠ b := (card_tripleEdge_eq_three_iff.mp hf3).2.1
        have hxw : x ≠ w := fun h ↦ hw_not (by simp [h])
        have hbw : b ≠ w := fun h ↦ hw_not (by simp [h])
        have h3 : #({x, b, w} : Finset (Fin N)) = 3 := by
          rw [← tripleEdge_def, card_tripleEdge_eq_three_iff]; exact ⟨hxb, hxw, hbw⟩
        exact (eq_of_subset_of_card_le hsub3 (by rw [h3, he_card])).symm
    refine mem_biUnion.mpr ⟨w, hw_Sw, ?_⟩
    rcases h_or with rfl | rfl <;> simp
  have hcand_le : #cand ≤ 4 * #(heavyPairsPicked N i st A B m) := by
    have h1 : #cand ≤ S_w.card * 2 :=
      card_biUnion_le.trans ((sum_le_sum fun _ _ ↦ card_le_two).trans_eq
        (by rw [sum_const, smul_eq_mul]))
    have h2 : #S_w ≤ #(heavyPairsPicked N i st A B m) * 2 := by
      refine card_biUnion_le.trans ?_
      refine (sum_le_sum fun P hP ↦ ?_).trans_eq (by rw [sum_const, smul_eq_mul])
      exact (mem_heavyPairsPicked_iff.mp hP).1.le
    omega
  exact (card_le_card hsub).trans hcand_le

/-- Exact survival probability for `f ∉ closedOneLight ... ∪ yFromCoin` on `StepCoin st`. -/
theorem prob_notMem_closedOneLight_union_y_eq {N i : ℕ} (hN : 3 ≤ N)
    {st : NibbleState N} {A B : Finset (Fin N)} {x : Fin N} {m : ℕ}
    {f : Finset (Fin N)} (hf : f ∈ st.openEdges) :
    (stepCoinMeasure N i st).real
        {z | f ∉ closedOneLight N i st A B x m (gammaFromCoin st z) ∪ yFromCoin st z} =
      (1 - probParam N) ^ #(sHatLight N i st A B x m f) *
        (1 - pHatParam N i #(sHat st.picked st.openEdges f)) := by
  classical
  let emb : ↥(sHatLight N i st A B x m f) ↪ ↥st.openEdges ⊕ ↥st.openEdges :=
    ⟨fun e ↦ Sum.inl ⟨e.1, sHat_subset st.picked st.openEdges f
        (sHatLight_subset_sHat N i st A B x m f e.2)⟩,
      fun a b h ↦ by dsimp at h; exact Subtype.ext (Subtype.mk.inj (Sum.inl.inj h))⟩
  let S_inl : Finset (↥st.openEdges ⊕ ↥st.openEdges) :=
    (sHatLight N i st A B x m f).attach.map emb
  let K : Finset (↥st.openEdges ⊕ ↥st.openEdges) := insert (Sum.inr ⟨f, hf⟩) S_inl
  have hnot_mem : Sum.inr ⟨f, hf⟩ ∉ S_inl := by
    simp only [S_inl, mem_map, mem_attach, true_and, not_exists, emb]
    intro e hEq; cases hEq
  have hset : ({z : StepCoin st |
        f ∉ closedOneLight N i st A B x m (gammaFromCoin st z) ∪ yFromCoin st z} : Set _) =
      {z : StepCoin st | ∀ j ∈ K, z j = false} := by
    ext z; constructor
    · intro hz j hj
      rw [Set.mem_ofPred_eq, mem_union, not_or] at hz
      rcases mem_insert.mp hj with rfl | hjS
      · exact Bool.eq_false_iff.mpr fun h ↦ hz.2 (mem_yFromCoin_iff.mpr ⟨hf, h⟩)
      · rcases mem_map.mp hjS with ⟨e, _, rfl⟩
        exact Bool.eq_false_iff.mpr fun h ↦ hz.1 (mem_closedOneLight_iff.mpr ⟨hf, e.1,
          mem_inter.mpr ⟨e.2, mem_gammaFromCoin_iff.mpr
            ⟨sHat_subset st.picked st.openEdges f
              (sHatLight_subset_sHat N i st A B x m f e.2), h⟩⟩⟩)
    · intro hz
      rw [Set.mem_ofPred_eq, mem_union, not_or]
      refine ⟨fun hC1 ↦ ?_, fun hY ↦ ?_⟩
      · rcases (mem_closedOneLight_iff.mp hC1).2 with ⟨e, he⟩
        rcases mem_inter.mp he with ⟨heL, heG⟩
        rcases mem_gammaFromCoin_iff.mp heG with ⟨_, hzG⟩
        have hff := hz (emb ⟨e, heL⟩)
          (mem_insert_of_mem (mem_map.mpr ⟨⟨e, heL⟩, mem_attach _ _, rfl⟩))
        change z (Sum.inl ⟨e, _⟩) = false at hff
        rw [hff] at hzG; exact Bool.false_ne_true hzG
      · rcases mem_yFromCoin_iff.mp hY with ⟨_, hzY⟩
        have hff := hz (Sum.inr ⟨f, hf⟩) (mem_insert_self _ _)
        rw [hff] at hzY; exact Bool.false_ne_true hzY
  rw [hset, stepCoinMeasure_def, bernoulliPiMeasure_real_forall_false,
    Finset.prod_insert hnot_mem, coe_stepCoinParam_inr hN, Finset.prod_map]
  have hprod_S : ∏ e ∈ (sHatLight N i st A B x m f).attach,
      (1 - (stepCoinParam N i st (emb e) : ℝ)) =
      (1 - probParam N) ^ #(sHatLight N i st A B x m f) := by
    trans ∏ _e ∈ (sHatLight N i st A B x m f).attach, (1 - probParam N)
    · refine Finset.prod_congr rfl fun e _ ↦ ?_
      change 1 - (stepCoinParam N i st
        (Sum.inl ⟨e.1, sHat_subset st.picked st.openEdges f
          (sHatLight_subset_sHat N i st A B x m f e.2)⟩) : ℝ) = _
      rw [coe_stepCoinParam_inl hN]
    · rw [Finset.prod_const, card_attach]
  rw [hprod_S, mul_comm]

/-- Linearity-of-expectation decomposition of `xLight` over `linkEdgesBetween st.openEdges A B x`.
-/
theorem integral_xLight_eq_sum {N i : ℕ} (st : NibbleState N)
    (A B : Finset (Fin N)) (x : Fin N) (m : ℕ) :
    ∫ z, xLight N i st A B x m z ∂(stepCoinMeasure N i st) =
      ∑ f ∈ linkEdgesBetween st.openEdges A B x,
        (stepCoinMeasure N i st).real
          {z | f ∉ closedOneLight N i st A B x m (gammaFromCoin st z) ∪ yFromCoin st z} := by
  classical
  have hpt : ∀ z : StepCoin st, xLight N i st A B x m z =
      ∑ f ∈ linkEdgesBetween st.openEdges A B x,
        ({w : StepCoin st |
          f ∉ closedOneLight N i st A B x m (gammaFromCoin st w) ∪ yFromCoin st w} :
          Set _).indicator 1 z := fun z ↦ by
    rw [xLight_def, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    by_cases hf : f ∉ closedOneLight N i st A B x m (gammaFromCoin st z) ∪ yFromCoin st z
    · rw [ite_eq_left hf, Set.indicator_of_mem hf, Pi.one_apply]
    · rw [ite_eq_right hf, Set.indicator_of_notMem hf]
  simp_rw [hpt]
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  exact Finset.sum_congr rfl fun f _ ↦
    integral_indicator_one (DiscreteMeasurableSpace.forall_measurableSet _)

/-- Linearity-of-expectation decomposition of `x1Count` over `linkEdgesBetween st.openEdges A B x`.
-/
theorem integral_x1Count_eq_sum {N i : ℕ} (st : NibbleState N)
    (A B : Finset (Fin N)) (x : Fin N) :
    ∫ z, x1Count st A B x z ∂(stepCoinMeasure N i st) =
      ∑ f ∈ linkEdgesBetween st.openEdges A B x,
        (stepCoinMeasure N i st).real
          {z | f ∉ closedOne st.picked st.openEdges (gammaFromCoin st z) ∪ yFromCoin st z} := by
  classical
  have hpt : ∀ z : StepCoin st, x1Count st A B x z =
      ∑ f ∈ linkEdgesBetween st.openEdges A B x,
        ({w : StepCoin st |
          f ∉ closedOne st.picked st.openEdges (gammaFromCoin st w) ∪ yFromCoin st w} :
          Set _).indicator 1 z := fun z ↦ by
    rw [x1Count_def, sdiff_eq_filter, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    by_cases hf : f ∉ closedOne st.picked st.openEdges (gammaFromCoin st z) ∪ yFromCoin st z
    · rw [ite_eq_left hf, Set.indicator_of_mem hf, Pi.one_apply]
    · rw [ite_eq_right hf, Set.indicator_of_notMem hf]
  simp_rw [hpt]
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  exact Finset.sum_congr rfl fun f _ ↦
    integral_indicator_one (DiscreteMeasurableSpace.forall_measurableSet _)

private lemma inv_one_sub_pow_le_one_add {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (k : ℕ) (hk : p * (k : ℝ) ≤ 1 / 2) :
    ((1 - p) ^ k)⁻¹ ≤ 1 + 2 * p * (k : ℝ) := by
  have hbern_all : ∀ m : ℕ, 1 - p * (m : ℝ) ≤ (1 - p) ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ j ih =>
      have h1p : 0 ≤ 1 - p := by linarith
      have hstep : 1 - p * ((j + 1 : ℕ) : ℝ) ≤ (1 - p * (j : ℝ)) * (1 - p) := by
        push_cast
        have hj : 0 ≤ p ^ 2 * (j : ℝ) := by positivity
        nlinarith
      exact hstep.trans ((mul_le_mul_of_nonneg_right ih h1p).trans_eq (pow_succ (1 - p) j).symm)
  have hbern : 1 - p * (k : ℝ) ≤ (1 - p) ^ k := hbern_all k
  have hpos : 0 < (1 - p) ^ k := by linarith
  rw [inv_le_iff_one_le_mul₀' hpos]
  have hpk0 : 0 ≤ p * (k : ℝ) := mul_nonneg hp0 (Nat.cast_nonneg k)
  calc (1 : ℝ) ≤ 1 + p * (k : ℝ) - 2 * (p * (k : ℝ)) ^ 2 := by nlinarith
    _ = (1 - p * (k : ℝ)) * (1 + 2 * p * (k : ℝ)) := by ring
    _ ≤ (1 - p) ^ k * (1 + 2 * p * (k : ℝ)) :=
        mul_le_mul_of_nonneg_right hbern (by positivity)

private lemma prob_notMem_closedOneLight_eq_mul_inv {N i : ℕ} (hN : 3 ≤ N)
    {st : NibbleState N} {A B : Finset (Fin N)} {x : Fin N} {m : ℕ}
    {f : Finset (Fin N)} (hf : f ∈ st.openEdges)
    (hs : (#(sHat st.picked st.openEdges f) : ℝ) ≤
      6 * Real.sqrt (N : ℝ) * qTraj N i * (piTraj N i + Real.sqrt (sigmaParam N))) :
    (stepCoinMeasure N i st).real
        {z | f ∉ closedOneLight N i st A B x m (gammaFromCoin st z) ∪ yFromCoin st z} =
      (stepCoinMeasure N i st).real
          {z | f ∉ closedOne st.picked st.openEdges (gammaFromCoin st z) ∪ yFromCoin st z} *
        ((1 - probParam N) ^ #(sHatOmitted N i st A B x m f))⁻¹ := by
  have hp_lt : probParam N < 1 := probParam_lt_one hN
  have h1p_pos : 0 < 1 - probParam N := sub_pos.mpr hp_lt
  rw [prob_notMem_closedOneLight_union_y_eq hN hf, prob_notMem_closedOne_union_y_eq hN hf hs,
    ← one_sub_pHatParam_mul_pow hN hs]
  have hsplit : (1 - probParam N) ^ #(sHat st.picked st.openEdges f) =
      (1 - probParam N) ^ #(sHatLight N i st A B x m f) *
        (1 - probParam N) ^ #(sHatOmitted N i st A B x m f) := by
    rw [← pow_add, card_sHatLight_add_sHatOmitted]
  have hne : (1 - probParam N) ^ #(sHatOmitted N i st A B x m f) ≠ 0 :=
    (pow_pos h1p_pos _).ne'
  rw [hsplit]
  field_simp [hne]

/-- Two-sided one-step expectation sandwich for `xLight` under `eventP` and `eventPPair`:
`|O_i(A, B, x)| * (q_{i+1}/q_i - 7 σ^{3/2} q_i) ≤ E[xLight] ≤
 |O_i(A, B, x)| * (q_{i+1}/q_i - 4 σ^{3/2} q_i)`. -/
theorem integral_xLight_bounds {Cmin : ℝ} (hCmin : 0 < Cmin) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ ⦃β : ℝ⦄, β ∈ Set.Icc (0 : ℝ) betaZero →
      ∀ ⦃n m i : ℕ⦄, Cmin * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) ≤ (n : ℝ) →
      sParamBeta β (n : ℝ) N ≤ (m : ℝ) → i ≤ stepCount β N →
      ∀ ⦃st : NibbleState N⦄, IsValidState N st → eventP N i st → eventPPair N i st →
      ∀ ⦃A B : Finset (Fin N)⦄, Disjoint A B → #A = m → #B = m →
      ∀ x : Fin N,
        (#(linkEdgesBetween st.openEdges A B x) : ℝ) *
            (qTraj N (i + 1) / qTraj N i - 7 * (sigmaParam N) ^ (3 / 2 : ℝ) * qTraj N i) ≤
          ∫ z, xLight N i st A B x m z ∂(stepCoinMeasure N i st) ∧
        ∫ z, xLight N i st A B x m z ∂(stepCoinMeasure N i st) ≤
          (#(linkEdgesBetween st.openEdges A B x) : ℝ) *
            (qTraj N (i + 1) / qTraj N i - 4 * (sigmaParam N) ^ (3 / 2 : ℝ) * qTraj N i) := by
  obtain ⟨N₁, hN₁⟩ := prob_notMem_closedOne_union_y_sub_div_mem_Icc (β := betaZero)
    betaZero_pos.le (by rw [betaZero_def]; norm_num)
  obtain ⟨N₂, hN₂⟩ := card_heavyPairsPicked_le hCmin
  obtain ⟨N₃, hN₃⟩ := qTraj_pow_mul_sqrt_ge
  obtain ⟨N₄, hN₄⟩ := const_mul_log_le_rpow_of_large (32 : ℝ) (3 / 20 : ℝ) (by norm_num) 9
  refine ⟨max (max N₁ N₂) (max N₃ N₄) + 33, fun N hN β hβ n m i hn hm hi st hst hP hPP
      A B hAB hA hB x ↦ ?_⟩
  have hN33 : 33 ≤ N := by omega
  have hN_pos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hi_beta0 : i ≤ stepCount betaZero N :=
    hi.trans (Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le hN_ge1 hβ.2))
  have hp_le_half : probParam N ≤ 1 / 2 := by
    have hsqrt : 2 ≤ Real.sqrt (N : ℝ) :=
      Real.le_sqrt_of_sq_le (by exact_mod_cast (by omega : 4 ≤ N))
    rw [probParam_def]
    exact div_le_of_le_mul₀ (by positivity) (by norm_num)
      ((sigmaParam_lt_one (by omega)).le.trans (by linarith))
  have hheavy := hN₂ (by omega) hβ hn hm hi hPP hAB hA hB
  have hq3 := hN₃ (by omega) hβ hi (j := 3) (by decide)
  have hN4 : N₄ ≤ N := by omega
  have hlog9 := hN₄ hN4
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 2 ≤ N))
  have hσ_pos : 0 < sigmaParam N := sigmaParam_pos (by omega)
  have hq_pos : 0 < qTraj N i := qTraj_pos N i
  have hσ_le1 : sigmaParam N ≤ 1 := (sigmaParam_lt_one (by omega)).le
  have hσ_3_2_le1 : (sigmaParam N) ^ (3 / 2 : ℝ) ≤ 1 :=
    Real.rpow_le_one hσ_pos.le hσ_le1 (by norm_num)
  have hp_omitted_le : ∀ ⦃f : Finset (Fin N)⦄, f ∈ linkEdgesBetween st.openEdges A B x →
      probParam N * (#(sHatOmitted N i st A B x m f) : ℝ) ≤
        (1 / 2 : ℝ) * (sigmaParam N) ^ (3 / 2 : ℝ) * qTraj N i := by
    intro f hf
    have hcard_om : (#(sHatOmitted N i st A B x m f) : ℝ) ≤
        16 / ((sigmaParam N) ^ 4 * (qTraj N i) ^ 2) := by
      have h1 : (#(sHatOmitted N i st A B x m f) : ℝ) ≤
          4 * (#(heavyPairsPicked N i st A B m) : ℝ) := by
        exact_mod_cast card_sHatOmitted_le hf
      exact h1.trans ((mul_le_mul_of_nonneg_left hheavy (by norm_num)).trans_eq (by ring))
    have hstep : probParam N * (16 / ((sigmaParam N) ^ 4 * (qTraj N i) ^ 2)) =
        16 / ((sigmaParam N) ^ 3 * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ)) := by
      rw [probParam_def]; field_simp [hσ_pos.ne', hq_pos.ne']
    have hdiv : 32 * (Real.log (N : ℝ)) ^ 9 ≤ (qTraj N i) ^ 3 * Real.sqrt (N : ℝ) :=
      hlog9.trans (hq3.1.trans hq3.2)
    have hσ_9_2 : (sigmaParam N) ^ (9 / 2 : ℝ) = ((Real.log (N : ℝ)) ^ 9)⁻¹ := by
      rw [sigmaParam_def, one_div, Real.inv_rpow (by positivity), ← Real.rpow_natCast
        (Real.log (N : ℝ)) 2, ← Real.rpow_mul hlog_pos.le]
      have h9 : ((2 : ℕ) : ℝ) * (9 / 2) = (9 : ℕ) := by norm_num
      rw [h9, Real.rpow_natCast]
    have h32 : 32 ≤ (sigmaParam N) ^ (9 / 2 : ℝ) * ((qTraj N i) ^ 3 * Real.sqrt (N : ℝ)) := by
      rw [hσ_9_2, inv_mul_eq_div, le_div_iff₀ (pow_pos hlog_pos 9)]
      exact hdiv.trans_eq (by ring)
    have hpow_9_2 : (sigmaParam N) ^ (9 / 2 : ℝ) =
        (sigmaParam N) ^ 3 * (sigmaParam N) ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast (sigmaParam N) 3, ← Real.rpow_add hσ_pos]
      congr 1; norm_num
    have hmain : 16 / ((sigmaParam N) ^ 3 * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ)) ≤
        (1 / 2 : ℝ) * (sigmaParam N) ^ (3 / 2 : ℝ) * qTraj N i := by
      rw [div_le_iff₀ (by positivity)]
      rw [hpow_9_2] at h32
      calc (16 : ℝ) ≤ (1 / 2 : ℝ) * ((sigmaParam N) ^ 3 * (sigmaParam N) ^ (3 / 2 : ℝ) *
            ((qTraj N i) ^ 3 * Real.sqrt (N : ℝ))) := by linarith
        _ = (1 / 2) * (sigmaParam N) ^ (3 / 2 : ℝ) * qTraj N i *
            ((sigmaParam N) ^ 3 * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ)) := by ring
    exact (mul_le_mul_of_nonneg_left hcard_om (probParam_nonneg N)).trans (hstep ▸ hmain)
  have hlower : (#(linkEdgesBetween st.openEdges A B x) : ℝ) *
      (qTraj N (i + 1) / qTraj N i - 7 * (sigmaParam N) ^ (3 / 2 : ℝ) * qTraj N i) ≤
      ∫ z, xLight N i st A B x m z ∂(stepCoinMeasure N i st) := by
    have h_ex_le : ∫ z, x1Count st A B x z ∂(stepCoinMeasure N i st) ≤
        ∫ z, xLight N i st A B x m z ∂(stepCoinMeasure N i st) :=
      integral_mono Integrable.of_finite Integrable.of_finite (x1Count_le_xLight N i st A B x m)
    refine le_trans ?_ h_ex_le
    rw [integral_x1Count_eq_sum]
    rw [show (#(linkEdgesBetween st.openEdges A B x) : ℝ) *
        (qTraj N (i + 1) / qTraj N i - 7 * (sigmaParam N) ^ (3 / 2 : ℝ) * qTraj N i) =
      ∑ _f ∈ linkEdgesBetween st.openEdges A B x,
        (qTraj N (i + 1) / qTraj N i - 7 * (sigmaParam N) ^ (3 / 2 : ℝ) * qTraj N i) by
      rw [sum_const, nsmul_eq_mul]]
    refine Finset.sum_le_sum fun f hf ↦ ?_
    have hfO : f ∈ st.openEdges := (mem_linkEdgesBetween_iff.mp hf).1
    have hmem := hN₁ (by omega) hi_beta0 hst hP hfO
    linarith [hmem.1]
  have hupper : ∫ z, xLight N i st A B x m z ∂(stepCoinMeasure N i st) ≤
      (#(linkEdgesBetween st.openEdges A B x) : ℝ) *
        (qTraj N (i + 1) / qTraj N i - 4 * (sigmaParam N) ^ (3 / 2 : ℝ) * qTraj N i) := by
    rw [integral_xLight_eq_sum]
    rw [show (#(linkEdgesBetween st.openEdges A B x) : ℝ) *
        (qTraj N (i + 1) / qTraj N i - 4 * (sigmaParam N) ^ (3 / 2 : ℝ) * qTraj N i) =
      ∑ _f ∈ linkEdgesBetween st.openEdges A B x,
        (qTraj N (i + 1) / qTraj N i - 4 * (sigmaParam N) ^ (3 / 2 : ℝ) * qTraj N i) by
      rw [sum_const, nsmul_eq_mul]]
    refine Finset.sum_le_sum fun f hf ↦ ?_
    have hfO : f ∈ st.openEdges := (mem_linkEdgesBetween_iff.mp hf).1
    have hs_le : (#(sHat st.picked st.openEdges f) : ℝ) ≤
        6 * Real.sqrt (N : ℝ) * qTraj N i * (piTraj N i + Real.sqrt (sigmaParam N)) := by
      refine (card_sHat_le hst hP hfO).trans ?_
      have hnn : 0 ≤ 6 * Real.sqrt (N : ℝ) * qTraj N i := by positivity
      calc 6 * qTraj N i * piTraj N i * Real.sqrt (N : ℝ)
          = (6 * Real.sqrt (N : ℝ) * qTraj N i) * piTraj N i := by ring
        _ ≤ (6 * Real.sqrt (N : ℝ) * qTraj N i) * (piTraj N i + Real.sqrt (sigmaParam N)) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.sqrt_nonneg _)) hnn
        _ = 6 * Real.sqrt (N : ℝ) * qTraj N i * (piTraj N i + Real.sqrt (sigmaParam N)) := by ring
    rw [prob_notMem_closedOneLight_eq_mul_inv (by omega) hfO hs_le]
    have hmem := hN₁ (by omega) hi_beta0 hst hP hfO
    set p_f := (stepCoinMeasure N i st).real
      {z | f ∉ closedOne st.picked st.openEdges (gammaFromCoin st z) ∪ yFromCoin st z}
    have hpf_le1 : p_f ≤ 1 := measureReal_le_one
    have hpf_nn : 0 ≤ p_f := measureReal_nonneg
    have hpk_le : probParam N * (#(sHatOmitted N i st A B x m f) : ℝ) ≤
        (1 / 2 : ℝ) * (sigmaParam N) ^ (3 / 2 : ℝ) * qTraj N i := hp_omitted_le hf
    have hpk_half : probParam N * (#(sHatOmitted N i st A B x m f) : ℝ) ≤ 1 / 2 :=
      hpk_le.trans (by nlinarith [qTraj_le_one N i, hσ_3_2_le1])
    have hinv := inv_one_sub_pow_le_one_add (probParam_nonneg N) hp_le_half
      #(sHatOmitted N i st A B x m f) hpk_half
    have hmul : p_f * ((1 - probParam N) ^ #(sHatOmitted N i st A B x m f))⁻¹ ≤
        p_f * (1 + 2 * probParam N * (#(sHatOmitted N i st A B x m f) : ℝ)) :=
      mul_le_mul_of_nonneg_left hinv hpf_nn
    have hrem : p_f * (2 * probParam N * (#(sHatOmitted N i st A B x m f) : ℝ)) ≤
        (sigmaParam N) ^ (3 / 2 : ℝ) * qTraj N i := by
      have h2 : 2 * probParam N * (#(sHatOmitted N i st A B x m f) : ℝ) ≤
          (sigmaParam N) ^ (3 / 2 : ℝ) * qTraj N i := by linarith
      exact (mul_le_mul_of_nonneg_left h2 hpf_nn).trans
        (mul_le_of_le_one_left (by positivity) hpf_le1)
    linarith [hmem.2]
  exact ⟨hlower, hupper⟩

end LightClosure

end Papers.arxiv_2504_06076
